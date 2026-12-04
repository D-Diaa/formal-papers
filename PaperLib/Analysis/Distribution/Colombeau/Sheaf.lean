module

public import PaperLib.Analysis.Distribution.Colombeau.Distribution
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Analysis.Distribution.Restriction

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Distribution.Order
import TauCeti.Analysis.Distribution.Regularization
import TauCeti.Analysis.Distribution.TestFunction.Convergence
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Sheaf Property and Distributional Embedding for Special Colombeau Algebras

This module establishes the sheaf property of the presheaf `Ω ↦ SpecialColombeau 𝕜 Ω F` and the
canonical linear embedding `𝓓'(Ω, ℝ) ↪ SpecialColombeau ℝ Ω ℝ` of Schwartz distributions by
mollification and sheaf gluing.

All results are proved under standard Lean axioms.

## Main declarations

* `Colombeau.eq_zero_of_restrict_eq_zero`, `Colombeau.eq_of_restrict_eq`: sheaf separation on
  arbitrary open covers without finite-dimensionality assumptions.
* `Colombeau.existsUnique_gluing`: sheaf gluing on open covers in finite-dimensional real normed
  spaces via smooth partitions of unity.
* `Colombeau.exists_testFunction_integral_eq_one`, `Colombeau.mollifyKernel`,
  `Colombeau.mollifyKernel_def`, `Colombeau.mollifyKernel_apply`,
  `Colombeau.mollifyKernel_apply_pos`, `Colombeau.mollifyKernel_of_nonpos`,
  `Colombeau.integral_mollifyKernel`: normalized smooth compactly supported mollifier kernels and
  scale-invariance of their Haar integrals.
* `Colombeau.mollifyCutoff`, `Colombeau.mollifyCutoff_def`, `Colombeau.mollifyCutoff_add`,
  `Colombeau.mollifyCutoff_smul`, `Colombeau.mollifyCutoff_isSmoothWeakAssociated`,
  `Colombeau.IsSmoothWeakAssociated.restrict`: compact-cutoff mollification of distributions and
  its weak distributional association and restriction compatibility.
* `Colombeau.embedDist`, `Colombeau.embedDist_isSmoothWeakAssociated`,
  `Colombeau.embedDist_injective`: canonical `ℝ`-linear injective embedding of `𝓓'(Ω, ℝ)` into
  `SpecialColombeau ℝ Ω ℝ`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology

namespace Colombeau

section Sheaf

private def compactsPreimage {E : Type*} [TopologicalSpace E] (U : Opens E)
    (K : Set E) (hKc : IsCompact K) (hKU : K ⊆ U) : Compacts U :=
  ⟨((↑) : U → E) ⁻¹' K,
    U.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hKc
      (by rwa [Subtype.range_val])⟩

private lemma iteratedFDerivWithin_restrictCLM_eq (𝕜 : Type*) [NormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {U Ω : Opens E} (h : U ≤ Ω) (f : SmoothMap Ω F) (n : ℕ) {x : E} (hx : x ∈ U) :
    iteratedFDerivWithin ℝ n f.extend Ω x =
      iteratedFDerivWithin ℝ n (SmoothMap.restrictCLM 𝕜 h f).extend U x := by
  have hcongr :
      iteratedFDerivWithin ℝ n (SmoothMap.restrictCLM 𝕜 h f).extend U x =
        iteratedFDerivWithin ℝ n f.extend U x :=
    iteratedFDerivWithin_congr (fun y hy ↦ by
      rw [(SmoothMap.restrictCLM 𝕜 h f).extend_apply_of_mem hy, SmoothMap.restrictCLM_apply,
        f.extend_apply_of_mem (h hy)]) hx n
  rw [hcongr, iteratedFDerivWithin_of_isOpen n U.isOpen hx,
    iteratedFDerivWithin_of_isOpen n Ω.isOpen (h hx)]

private lemma smoothMap_sum_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {ι : Type*} (S : Finset ι)
    (g : ι → SmoothMap Ω F) (x : Ω) : (∑ i ∈ S, g i) x = ∑ i ∈ S, g i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Sheaf separation (locality) for `SpecialColombeau`: if the restrictions of `u` to an open
cover `{U i}` of `Ω` all vanish, then `u = 0`. No finite-dimensionality assumption on `E` is
needed. -/
theorem eq_zero_of_restrict_eq_zero (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {Ω : Opens E} {ι : Type*} {U : ι → Opens E}
    (hU : ∀ i, U i ≤ Ω) (hcov : (Ω : Set E) ⊆ ⋃ i, (U i : Set E))
    {u : SpecialColombeau 𝕜 Ω F} (hu : ∀ i, liftSmoothMapRestrict 𝕜 (hU i) u = 0) :
    u = 0 := by
  classical
  obtain ⟨u₀, hu₀, rfl⟩ := exists_rep u
  rw [mk_eq_zero_iff, isNegligible_iff]
  rintro ⟨K, n⟩ q
  rw [SmoothMap.seminormFamily_apply]
  by_cases hKne : (K : Set Ω).Nonempty
  · let KE : Set E := ((↑) : Ω → E) '' (K : Set Ω)
    have hKE : IsCompact KE := K.isCompact.image continuous_subtype_val
    have hpt : ∀ y : KE, ∃ (i : ι) (r : ℝ), 0 < r ∧ closedBall y.1 r ⊆ (U i : Set E) := by
      rintro ⟨y, ⟨x, _, rfl⟩⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov x.2)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (U i).isOpen x.1 hi
      exact ⟨i, δ / 2, half_pos hδ, (closedBall_subset_ball (half_lt_self hδ)).trans hball⟩
    choose iOf rOf hrOf hballOf using hpt
    obtain ⟨s, hs⟩ := hKE.elim_finite_subcover (fun y : KE ↦ ball y.1 (rOf y))
      (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrOf ⟨x, hx⟩)⟩
    have hs_ne : s.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hKne
      obtain ⟨y₀, hy₀s, _⟩ := mem_iUnion₂.mp (hs ⟨x₀, hx₀, rfl⟩)
      exact ⟨y₀, hy₀s⟩
    let Ksub : ∀ y : KE, Compacts (U (iOf y)) := fun y ↦
      compactsPreimage (U (iOf y)) (KE ∩ closedBall y.1 (rOf y))
        (hKE.inter_right isClosed_closedBall) (inter_subset_right.trans (hballOf y))
    have hneg : ∀ y : KE, ∃ C > (0 : ℝ), ∃ ε₀ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        SmoothMap.seminorm 𝕜 (Ksub y) n (SmoothMap.restrictCLM 𝕜 (hU (iOf y)) (u₀ ε)) ≤
          C * ε ^ q := fun y ↦ by
      have h0 := hu (iOf y)
      rw [liftSmoothMapRestrict_mk, mk_eq_zero_iff, isNegligible_iff] at h0
      exact h0 (Ksub y, n) q
    choose Cy hCy εy hεy hbd using hneg
    let C : ℝ := ∑ y ∈ s, Cy y
    have hC : 0 < C := Finset.sum_pos (fun y _ ↦ hCy y) hs_ne
    let ε₀ : ℝ := s.inf' hs_ne εy
    have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hs_ne).mpr fun y _ ↦ (hεy y).1
    have hε₀_le : ε₀ ≤ 1 := (Finset.inf'_le εy hs_ne.choose_spec).trans (hεy _).2
    refine ⟨C, hC, ε₀, ⟨hε₀_pos, hε₀_le⟩, fun ε hε ↦ ?_⟩
    refine SmoothMap.seminorm_le_bound 𝕜 K n (u₀ ε)
      (mul_nonneg hC.le (pow_nonneg hε.1.le q)) fun x hx ↦ ?_
    obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hs ⟨x, hx, rfl⟩)
    have hxy_cl : x.1 ∈ closedBall y.1 (rOf y) := ball_subset_closedBall hxy
    have hxU : x.1 ∈ U (iOf y) := hballOf y hxy_cl
    have hxKsub : (⟨x.1, hxU⟩ : U (iOf y)) ∈ Ksub y := ⟨⟨x, hx, rfl⟩, hxy_cl⟩
    calc ‖iteratedFDerivWithin ℝ n (u₀ ε).extend Ω x.1‖
        = ‖iteratedFDerivWithin ℝ n
            (SmoothMap.restrictCLM 𝕜 (hU (iOf y)) (u₀ ε)).extend (U (iOf y)) x.1‖ := by
          rw [iteratedFDerivWithin_restrictCLM_eq 𝕜 (hU (iOf y)) (u₀ ε) n hxU]
      _ ≤ SmoothMap.seminorm 𝕜 (Ksub y) n (SmoothMap.restrictCLM 𝕜 (hU (iOf y)) (u₀ ε)) :=
          SmoothMap.le_seminorm 𝕜 (Ksub y) n _ hxKsub
      _ ≤ Cy y * ε ^ q := hbd y ε ⟨hε.1, hε.2.trans (Finset.inf'_le εy hys)⟩
      _ ≤ C * ε ^ q := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun z _ ↦ (hCy z).le) hys) (pow_nonneg hε.1.le q)
  · refine ⟨1, one_pos, 1, ⟨zero_lt_one, le_rfl⟩, fun ε hε ↦ ?_⟩
    rw [show SmoothMap.seminorm 𝕜 K n (u₀ ε) = 0 from le_antisymm
      (SmoothMap.seminorm_le_bound 𝕜 K n _ le_rfl fun x hx ↦ (hKne ⟨x, hx⟩).elim)
      (apply_nonneg _ _)]
    exact mul_nonneg zero_le_one (pow_nonneg hε.1.le q)

/-- Sheaf separation (equality from agreement on an open cover) for `SpecialColombeau`: if `u` and
`v` agree on every member of an open cover `{U i}` of `Ω`, then `u = v`. -/
theorem eq_of_restrict_eq (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {Ω : Opens E} {ι : Type*} {U : ι → Opens E}
    (hU : ∀ i, U i ≤ Ω) (hcov : (Ω : Set E) ⊆ ⋃ i, (U i : Set E))
    {u v : SpecialColombeau 𝕜 Ω F}
    (huv : ∀ i, liftSmoothMapRestrict 𝕜 (hU i) u = liftSmoothMapRestrict 𝕜 (hU i) v) :
    u = v := by
  rw [← sub_eq_zero]
  refine eq_zero_of_restrict_eq_zero 𝕜 hU hcov fun i ↦ ?_
  rw [map_sub, huv i, sub_self]

private lemma exists_finset_open_nhds_fintsupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Opens E} {ι : Type*}
    (ψ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) Ω univ) (K : Compacts Ω) :
    ∃ (S : Finset ι) (W : Set E), IsOpen W ∧ ((↑) '' (K : Set Ω)) ⊆ W ∧ W ⊆ Ω ∧
      ∀ x ∈ W, ∀ hx : x ∈ Ω, ψ.finsupport ⟨x, hx⟩ ⊆ S ∧
        ∀ i ∉ S, ⟨x, hx⟩ ∉ tsupport (ψ i) := by
  classical
  by_cases hKne : (K : Set Ω).Nonempty
  · have hpt : ∀ x : K, ∃ Wx : Set Ω, IsOpen Wx ∧ x.1 ∈ Wx ∧
        ∀ y ∈ Wx, ψ.fintsupport y ⊆ ψ.fintsupport x.1 := fun x ↦ by
      obtain ⟨Wx, hWx_sub, hWx_open, hxW⟩ :=
        _root_.mem_nhds_iff.mp (ψ.eventually_fintsupport_subset x.1)
      exact ⟨Wx, hWx_open, hxW, hWx_sub⟩
    choose Wx hWx_open hxW hWx_sub using hpt
    obtain ⟨t, ht⟩ := K.isCompact.elim_finite_subcover Wx hWx_open fun y hy ↦
      mem_iUnion.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
    let S : Finset ι := t.biUnion fun x ↦ ψ.fintsupport x.1
    let WΩ : Set Ω := ⋃ x ∈ t, Wx x
    refine ⟨S, ((↑) : Ω → E) '' WΩ,
      Ω.isOpen.isOpenEmbedding_subtypeVal.isOpenMap WΩ (isOpen_biUnion fun x _ ↦ hWx_open x),
      image_mono ht, Subtype.coe_image_subset (Ω : Set E) WΩ, ?_⟩
    rintro x ⟨y, hy, rfl⟩ hyΩ
    obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.mp hy
    have hsub : ψ.fintsupport ⟨y.1, hyΩ⟩ ⊆ S :=
      (hWx_sub z y hyz).trans (Finset.subset_biUnion_of_mem (fun x : K ↦ ψ.fintsupport x.1) hzt)
    refine ⟨(ψ.finsupport_subset_fintsupport _).trans hsub, fun i hiS hi_supp ↦ hiS ?_⟩
    exact hsub ((ψ.mem_fintsupport_iff ⟨y.1, hyΩ⟩ i).mpr hi_supp)
  · refine ⟨∅, ∅, isOpen_empty, ?_, empty_subset _, fun _ hx ↦ False.elim hx⟩
    simp [Set.not_nonempty_iff_eq_empty.mp hKne]

private lemma smoothPartition_contDiffOn_extend {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Opens E} {ι : Type*}
    (ψ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) Ω univ) (i : ι) :
    ContDiffOn ℝ ∞ (Function.extend Subtype.val (ψ i) (0 : E → ℝ)) Ω := by
  have : IsManifold 𝓘(ℝ, E) ∞ Ω := IsManifold.mk' 𝓘(ℝ, E) ∞ Ω
  intro x hx
  have heq : (fun y : Ω ↦ Function.extend Subtype.val (ψ i) (0 : E → ℝ) y.1) = (ψ i : Ω → ℝ) :=
    funext fun y ↦ Subtype.val_injective.extend_apply (ψ i) 0 y
  exact (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp
    (show ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ _ ⟨x, hx⟩ by
      rw [heq]; exact (ψ i).contMDiff ⟨x, hx⟩))).contDiffWithinAt

private lemma piece_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {ι : Type*}
    {U : ι → Opens E} (hU : ∀ i, U i ≤ Ω)
    (ψ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) Ω univ)
    (hψ_sub : ψ.IsSubordinate (fun i ↦ ((↑) : Ω → E) ⁻¹' (U i : Set E)))
    (ψMap : ι → SmoothMap Ω ℝ) (hψMap : ∀ i (x : Ω), ψMap i x = ψ i x)
    (f : ∀ i, SmoothMap (U i) F) (i : ι) :
    ContDiffOn ℝ ∞ (fun x ↦ (ψMap i).extend x • (f i).extend x) Ω := by
  let O₂ : Set E := ((↑) : Ω → E) '' (tsupport (ψ i : Ω → ℝ))ᶜ
  have hO₂ : IsOpen O₂ :=
    Ω.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (isClosed_tsupport _).isOpen_compl
  have h1 : ContDiffOn ℝ ∞ (fun x ↦ (ψMap i).extend x • (f i).extend x) (U i) :=
    ((ψMap i).contDiffOn_extend.mono (hU i)).smul (f i).contDiffOn_extend
  have h2 : ContDiffOn ℝ ∞ (fun x ↦ (ψMap i).extend x • (f i).extend x) O₂ :=
    (contDiffOn_const (c := (0 : F))).congr fun x ⟨y, hy, hyx⟩ ↦ by
      rw [← hyx, (ψMap i).extend_coe, hψMap i y, image_eq_zero_of_notMem_tsupport hy, zero_smul]
  intro x hx
  by_cases hmem : ⟨x, hx⟩ ∈ tsupport (ψ i : Ω → ℝ)
  · exact (h1.contDiffAt ((U i).isOpen.mem_nhds (hψ_sub i hmem))).contDiffWithinAt
  · exact (h2.contDiffAt (hO₂.mem_nhds ⟨⟨x, hx⟩, hmem, rfl⟩)).contDiffWithinAt

private lemma iteratedFDerivWithin_eq_zero_of_eventuallyEq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens E} (f : E → F) {x : E} (hx : x ∈ U) (n : ℕ)
    (h : f =ᶠ[𝓝 x] fun _ ↦ (0 : F)) :
    iteratedFDerivWithin ℝ n f U x = 0 := by
  rw [iteratedFDerivWithin_of_isOpen n U.isOpen hx, (h.iteratedFDeriv ℝ n).self_of_nhds]
  cases n <;> simp

private lemma gluing_piece_moderate (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {Ω : Opens E} {ι : Type*} {U : ι → Opens E} (hU : ∀ i, U i ≤ Ω)
    (ψ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) Ω univ)
    (hψ_sub : ψ.IsSubordinate (fun i ↦ ((↑) : Ω → E) ⁻¹' (U i : Set E)))
    (ψMap : ι → SmoothMap Ω ℝ) (hψMap : ∀ i (x : Ω), ψMap i x = ψ i x)
    (f : ∀ i, ℝ → SmoothMap (U i) F)
    (hf : ∀ i, IsModerate (SmoothMap.seminormFamily 𝕜 (U i) F) (f i))
    (piece : ι → ℝ → SmoothMap Ω F)
    (hpiece_eq : ∀ (i : ι) (ε : ℝ) {x : E}, x ∈ Ω →
      (piece i ε).extend x = (ψMap i).extend x • (f i ε).extend x)
    (i : ι) : IsModerate (SmoothMap.seminormFamily 𝕜 Ω F) (piece i) := by
  classical
  rw [isModerate_iff]
  rintro ⟨K, n⟩
  rw [SmoothMap.seminormFamily_apply]
  let Ki : Compacts (U i) := compactsPreimage (U i)
    (((↑) : Ω → E) '' ((K : Set Ω) ∩ tsupport (ψ i : Ω → ℝ)))
    ((K.isCompact.inter_right (isClosed_tsupport _)).image continuous_subtype_val)
    (image_subset_iff.mpr fun _ ⟨_, hy⟩ ↦ hψ_sub i hy)
  choose Nm Cm hCm εm hεm hbdm using fun m : ℕ ↦ isModerate_iff.mp (hf i) (Ki, n - m)
  let sR := Finset.range (n + 1)
  have hsR : sR.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  let N : ℕ := sR.sup Nm
  let Mψ : ℝ := ∑ m ∈ sR, (n.choose m : ℝ) * SmoothMap.seminorm ℝ K m (ψMap i) * Cm m + 1
  have hMψ : 0 < Mψ := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun m _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (hCm m).le) one_pos
  let ε₀ : ℝ := sR.inf' hsR εm
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hsR).mpr fun m _ ↦ (hεm m).1
  have hε₀_le : ε₀ ≤ 1 := (Finset.inf'_le εm hsR.choose_spec).trans (hεm _).2
  refine ⟨N, Mψ, hMψ, ε₀, ⟨hε₀_pos, hε₀_le⟩, fun ε hε ↦ ?_⟩
  refine SmoothMap.seminorm_le_bound 𝕜 K n (piece i ε)
    (mul_nonneg hMψ.le (zpow_nonneg hε.1.le _)) fun x hx ↦ ?_
  by_cases hxi : x ∈ tsupport (ψ i : Ω → ℝ)
  · have hxU : x.1 ∈ U i := hψ_sub i hxi
    have hcongr_U : iteratedFDerivWithin ℝ n (piece i ε).extend Ω x.1 =
        iteratedFDerivWithin ℝ n (fun y ↦ (ψMap i).extend y • (f i ε).extend y) (U i) x.1 := by
      rw [iteratedFDerivWithin_congr (fun y hy ↦ hpiece_eq i ε hy) x.2 n,
        iteratedFDerivWithin_of_isOpen n Ω.isOpen x.2,
        iteratedFDerivWithin_of_isOpen n (U i).isOpen hxU]
    rw [hcongr_U]
    refine (norm_iteratedFDerivWithin_smul_le ((ψMap i).contDiffOn_extend.mono (hU i))
      (f i ε).contDiffOn_extend (U i).isOpen.uniqueDiffOn hxU (mod_cast le_top)).trans ?_
    calc ∑ m ∈ sR, (n.choose m : ℝ) * ‖iteratedFDerivWithin ℝ m (ψMap i).extend (U i) x.1‖ *
          ‖iteratedFDerivWithin ℝ (n - m) (f i ε).extend (U i) x.1‖
        ≤ ∑ m ∈ sR, (n.choose m : ℝ) * SmoothMap.seminorm ℝ K m (ψMap i) *
            (Cm m * ε ^ (-(N : ℤ))) := Finset.sum_le_sum fun m hm ↦ by
          have hψ_le : ‖iteratedFDerivWithin ℝ m (ψMap i).extend (U i) x.1‖ ≤
              SmoothMap.seminorm ℝ K m (ψMap i) := by
            rw [iteratedFDerivWithin_of_isOpen m (U i).isOpen hxU,
              ← iteratedFDerivWithin_of_isOpen m Ω.isOpen x.2]
            exact SmoothMap.le_seminorm ℝ K m (ψMap i) hx
          have hf_le : ‖iteratedFDerivWithin ℝ (n - m) (f i ε).extend (U i) x.1‖ ≤
              Cm m * ε ^ (-(N : ℤ)) := by
            have hxKi : (⟨x.1, hxU⟩ : U i) ∈ Ki := ⟨x, ⟨hx, hxi⟩, rfl⟩
            refine ((SmoothMap.le_seminorm 𝕜 Ki (n - m) (f i ε) hxKi).trans
              (hbdm m ε ⟨hε.1, hε.2.trans (Finset.inf'_le εm hm)⟩)).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (hCm m).le
            rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
            exact inv_anti₀ (pow_pos hε.1 N)
              (pow_le_pow_of_le_one hε.1.le (hε.2.trans hε₀_le) (Finset.le_sup hm))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hψ_le (Nat.cast_nonneg _)) hf_le
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
      _ = (∑ m ∈ sR, (n.choose m : ℝ) * SmoothMap.seminorm ℝ K m (ψMap i) * Cm m) *
            ε ^ (-(N : ℤ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
      _ ≤ Mψ * ε ^ (-(N : ℤ)) :=
          mul_le_mul_of_nonneg_right (by dsimp [Mψ]; linarith) (zpow_nonneg hε.1.le _)
  · have hO₂ : IsOpen (((↑) : Ω → E) '' (tsupport (ψ i : Ω → ℝ))ᶜ) :=
      Ω.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (isClosed_tsupport _).isOpen_compl
    have hzero_ev : (piece i ε).extend =ᶠ[𝓝 x.1] fun _ ↦ (0 : F) := by
      filter_upwards [hO₂.mem_nhds ⟨x, hxi, rfl⟩] with y ⟨z, hz, hyz⟩
      rw [← hyz, hpiece_eq i ε z.2, (ψMap i).extend_coe, hψMap i z,
        image_eq_zero_of_notMem_tsupport hz, zero_smul]
    rw [iteratedFDerivWithin_eq_zero_of_eventuallyEq_zero _ x.2 n hzero_ev, norm_zero]
    exact mul_nonneg hMψ.le (zpow_nonneg hε.1.le _)

private lemma gluing_restrict_sub_negligible (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {Ω : Opens E} {ι : Type*} {U : ι → Opens E} (hU : ∀ i, U i ≤ Ω)
    (ψ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) Ω univ)
    (hψ_sub : ψ.IsSubordinate (fun i ↦ ((↑) : Ω → E) ⁻¹' (U i : Set E)))
    (ψMap : ι → SmoothMap Ω ℝ) (hψMap : ∀ i (x : Ω), ψMap i x = ψ i x)
    (f : ∀ i, ℝ → SmoothMap (U i) F)
    (hdiff_neg : ∀ i j, IsNegligible (SmoothMap.seminormFamily 𝕜 (U i ⊓ U j) F)
      (fun ε ↦ SmoothMap.restrictCLM 𝕜 (inf_le_left : U i ⊓ U j ≤ U i) (f i ε) -
        SmoothMap.restrictCLM 𝕜 (inf_le_right : U i ⊓ U j ≤ U j) (f j ε)))
    (j i : ι) :
    IsNegligible (SmoothMap.seminormFamily 𝕜 (U j) F)
      (fun ε ↦ SmoothMap.restrictCLM 𝕜 (hU j)
          (SmoothMap.ofContDiffOn (fun y ↦ (ψMap i).extend y • (f i ε).extend y)
            (piece_contDiffOn hU ψ hψ_sub ψMap hψMap (fun k ↦ f k ε) i)) -
        SmoothMap.ofContDiffOn (fun y ↦ (ψMap i).extend y • (f j ε).extend y)
          (((ψMap i).contDiffOn_extend.mono (hU j)).smul (f j ε).contDiffOn_extend)) := by
  classical
  rw [isNegligible_iff]
  rintro ⟨K', m⟩ r
  rw [SmoothMap.seminormFamily_apply]
  let K'Ω : Compacts Ω := K'.map (Set.inclusion (hU j))
    (continuous_subtype_val.subtype_mk fun x ↦ hU j x.2)
  let Uij : Opens E := U i ⊓ U j
  let Kij : Compacts Uij := compactsPreimage Uij
    (((↑) : Ω → E) '' ((K'Ω : Set Ω) ∩ tsupport (ψ i : Ω → ℝ)))
    ((K'Ω.isCompact.inter_right (isClosed_tsupport _)).image continuous_subtype_val)
    (image_subset_iff.mpr fun _ ⟨⟨z, _, hzw⟩, hy⟩ ↦ ⟨hψ_sub i hy, hzw ▸ z.2⟩)
  choose Ck hCk εk hεk hbdk using fun k : ℕ ↦
    isNegligible_iff.mp (hdiff_neg i j) (Kij, m - k) r
  let sR := Finset.range (m + 1)
  have hsR : sR.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
  let Ctot : ℝ := ∑ k ∈ sR, (m.choose k : ℝ) * SmoothMap.seminorm ℝ K'Ω k (ψMap i) * Ck k + 1
  have hCtot : 0 < Ctot := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (hCk k).le) one_pos
  let ε₁ : ℝ := sR.inf' hsR εk
  refine ⟨Ctot, hCtot, ε₁, ⟨(Finset.lt_inf'_iff hsR).mpr fun k _ ↦ (hεk k).1,
    (Finset.inf'_le εk hsR.choose_spec).trans (hεk _).2⟩, fun ε hε ↦ ?_⟩
  refine SmoothMap.seminorm_le_bound 𝕜 K' m _ (mul_nonneg hCtot.le (pow_nonneg hε.1.le r))
    fun x hx ↦ ?_
  let dε : SmoothMap (U j) F := SmoothMap.restrictCLM 𝕜 (hU j)
    (SmoothMap.ofContDiffOn (fun y ↦ (ψMap i).extend y • (f i ε).extend y)
      (piece_contDiffOn hU ψ hψ_sub ψMap hψMap (fun k ↦ f k ε) i)) -
    SmoothMap.ofContDiffOn (fun y ↦ (ψMap i).extend y • (f j ε).extend y)
      (((ψMap i).contDiffOn_extend.mono (hU j)).smul (f j ε).contDiffOn_extend)
  change ‖iteratedFDerivWithin ℝ m dε.extend (U j) x.1‖ ≤ Ctot * ε ^ r
  by_cases hxi : (⟨x.1, hU j x.2⟩ : Ω) ∈ tsupport (ψ i : Ω → ℝ)
  · have hxij : x.1 ∈ (Uij : Set E) := ⟨hψ_sub i hxi, x.2⟩
    let diffε : SmoothMap Uij F :=
      SmoothMap.restrictCLM 𝕜 inf_le_left (f i ε) - SmoothMap.restrictCLM 𝕜 inf_le_right (f j ε)
    have hcongr_ij : iteratedFDerivWithin ℝ m dε.extend (U j) x.1 =
        iteratedFDerivWithin ℝ m (fun y ↦ (ψMap i).extend y • diffε.extend y) Uij x.1 := by
      rw [iteratedFDerivWithin_of_isOpen m (U j).isOpen x.2,
        iteratedFDerivWithin_of_isOpen m Uij.isOpen hxij]
      refine (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ m).self_of_nhds
      filter_upwards [Uij.isOpen.mem_nhds hxij] with y hy
      rw [dε.extend_apply_of_mem hy.2, sub_apply, SmoothMap.restrictCLM_apply,
        SmoothMap.ofContDiffOn_apply, SmoothMap.ofContDiffOn_apply, diffε.extend_apply_of_mem hy,
        sub_apply, SmoothMap.restrictCLM_apply, SmoothMap.restrictCLM_apply,
        (ψMap i).extend_apply_of_mem (hU j hy.2), (f i ε).extend_apply_of_mem hy.1,
        (f j ε).extend_apply_of_mem hy.2, smul_sub]
    rw [hcongr_ij]
    refine (norm_iteratedFDerivWithin_smul_le
      ((ψMap i).contDiffOn_extend.mono (inf_le_left.trans (hU i))) diffε.contDiffOn_extend
      Uij.isOpen.uniqueDiffOn hxij (mod_cast le_top)).trans ?_
    calc ∑ k ∈ sR, (m.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k (ψMap i).extend Uij x.1‖ *
          ‖iteratedFDerivWithin ℝ (m - k) diffε.extend Uij x.1‖
        ≤ ∑ k ∈ sR, (m.choose k : ℝ) * SmoothMap.seminorm ℝ K'Ω k (ψMap i) *
            (Ck k * ε ^ r) := Finset.sum_le_sum fun k hk ↦ by
          have hψ_le : ‖iteratedFDerivWithin ℝ k (ψMap i).extend Uij x.1‖ ≤
              SmoothMap.seminorm ℝ K'Ω k (ψMap i) := by
            have hxK'Ω : (⟨x.1, hU j x.2⟩ : Ω) ∈ K'Ω := ⟨x, hx, rfl⟩
            rw [iteratedFDerivWithin_of_isOpen k Uij.isOpen hxij,
              ← iteratedFDerivWithin_of_isOpen k Ω.isOpen (hU j x.2)]
            exact SmoothMap.le_seminorm ℝ K'Ω k (ψMap i) hxK'Ω
          have hd_le : ‖iteratedFDerivWithin ℝ (m - k) diffε.extend Uij x.1‖ ≤ Ck k * ε ^ r := by
            have hxKij : (⟨x.1, hxij⟩ : Uij) ∈ Kij :=
              ⟨⟨x.1, hU j x.2⟩, ⟨⟨x, hx, rfl⟩, hxi⟩, rfl⟩
            exact (SmoothMap.le_seminorm 𝕜 Kij (m - k) diffε hxKij).trans
              (hbdk k ε ⟨hε.1, hε.2.trans (Finset.inf'_le εk hk)⟩)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hψ_le (Nat.cast_nonneg _)) hd_le
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
      _ = (∑ k ∈ sR, (m.choose k : ℝ) * SmoothMap.seminorm ℝ K'Ω k (ψMap i) * Ck k) * ε ^ r := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      _ ≤ Ctot * ε ^ r := mul_le_mul_of_nonneg_right (by dsimp [Ctot]; linarith)
          (pow_nonneg hε.1.le r)
  · have hO₂ : IsOpen (((↑) : Ω → E) '' (tsupport (ψ i : Ω → ℝ))ᶜ) :=
      Ω.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (isClosed_tsupport _).isOpen_compl
    have hzero_ev : dε.extend =ᶠ[𝓝 x.1] fun _ ↦ (0 : F) := by
      filter_upwards [(hO₂.inter (U j).isOpen).mem_nhds ⟨⟨⟨x.1, hU j x.2⟩, hxi, rfl⟩, x.2⟩] with
        y ⟨⟨z, hz, hyz⟩, hyj⟩
      have hy0 : (ψMap i).extend y = 0 := by
        rw [← hyz, (ψMap i).extend_coe, hψMap i z, image_eq_zero_of_notMem_tsupport hz]
      rw [dε.extend_apply_of_mem hyj, sub_apply, SmoothMap.restrictCLM_apply,
        SmoothMap.ofContDiffOn_apply, SmoothMap.ofContDiffOn_apply]
      change (ψMap i).extend y • (f i ε).extend y - (ψMap i).extend y • (f j ε).extend y = 0
      rw [hy0, zero_smul, zero_smul, sub_self]
    rw [iteratedFDerivWithin_eq_zero_of_eventuallyEq_zero _ x.2 m hzero_ev, norm_zero]
    exact mul_nonneg hCtot.le (pow_nonneg hε.1.le r)

/-- Sheaf gluing for `SpecialColombeau`: in a finite-dimensional real normed space `E`, any
pairwise-compatible family of local generalized functions on an open cover `{U i}` of `Ω` glues to
a unique generalized function on `Ω`. -/
theorem existsUnique_gluing (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {Ω : Opens E} {ι : Type*} {U : ι → Opens E}
    (hU : ∀ i, U i ≤ Ω) (hcov : (Ω : Set E) ⊆ ⋃ i, (U i : Set E))
    (u : ∀ i, SpecialColombeau 𝕜 (U i) F)
    (hcompat : ∀ i j,
      liftSmoothMapRestrict 𝕜 (inf_le_left : U i ⊓ U j ≤ U i) (u i) =
        liftSmoothMapRestrict 𝕜 (inf_le_right : U i ⊓ U j ≤ U j) (u j)) :
    ∃! g : SpecialColombeau 𝕜 Ω F, ∀ i, liftSmoothMapRestrict 𝕜 (hU i) g = u i := by
  classical
  have : IsManifold 𝓘(ℝ, E) ∞ Ω := IsManifold.mk' 𝓘(ℝ, E) ∞ Ω
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  have : SigmaCompactSpace Ω := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨ψ, hψ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ
    (fun i ↦ ((↑) : Ω → E) ⁻¹' (U i : Set E))
    (fun i ↦ (U i).isOpen.preimage continuous_subtype_val) fun x _ ↦ by simpa using hcov x.2
  let ψMap : ι → SmoothMap Ω ℝ := fun i ↦
    SmoothMap.ofContDiffOn (Function.extend Subtype.val (ψ i) (0 : E → ℝ))
      (smoothPartition_contDiffOn_extend ψ i)
  have hψMap : ∀ i (x : Ω), ψMap i x = ψ i x := fun i x ↦
    Subtype.val_injective.extend_apply (ψ i) 0 x
  choose f hf hfu using fun i ↦ exists_rep (u i)
  let piece : ι → ℝ → SmoothMap Ω F := fun i ε ↦
    SmoothMap.ofContDiffOn (fun x ↦ (ψMap i).extend x • (f i ε).extend x)
      (piece_contDiffOn hU ψ hψ_sub ψMap hψMap (fun k ↦ f k ε) i)
  have hpiece_eq : ∀ (i : ι) (ε : ℝ) {x : E} (hx : x ∈ Ω),
      (piece i ε).extend x = (ψMap i).extend x • (f i ε).extend x := fun i ε {x} hx ↦
    (piece i ε).extend_apply_of_mem hx
  let gFun : ℝ → E → F := fun ε x ↦ ∑ᶠ i, (piece i ε).extend x
  have hgFun_eq_sum : ∀ {ε : ℝ} {S : Finset ι} {y : E} (hyΩ : y ∈ Ω),
      (∀ i ∉ S, ⟨y, hyΩ⟩ ∉ tsupport (ψ i : Ω → ℝ)) →
      gFun ε y = ∑ i ∈ S, (piece i ε) ⟨y, hyΩ⟩ := fun {ε S y} hyΩ hS ↦ by
    dsimp only [gFun]
    rw [finsum_eq_sum_of_support_subset _ fun i hi ↦ by_contra fun hiS ↦ hi (by
      rw [hpiece_eq i ε hyΩ, (ψMap i).extend_apply_of_mem hyΩ, hψMap i ⟨y, hyΩ⟩,
        image_eq_zero_of_notMem_tsupport (hS i hiS), zero_smul])]
    exact Finset.sum_congr rfl fun i _ ↦ (piece i ε).extend_apply_of_mem hyΩ
  have hgFun_smooth : ∀ ε : ℝ, ContDiffOn ℝ ∞ (gFun ε) Ω := fun ε x hx ↦ by
    obtain ⟨Wx, hWx_sub, hWx_open, hxW⟩ :=
      _root_.mem_nhds_iff.mp (ψ.eventually_fintsupport_subset ⟨x, hx⟩)
    let W : Set E := ((↑) : Ω → E) '' Wx
    have hW_nhds : W ∈ 𝓝 x :=
      (Ω.isOpen.isOpenEmbedding_subtypeVal.isOpenMap Wx hWx_open).mem_nhds ⟨⟨x, hx⟩, hxW, rfl⟩
    have hW_eq : EqOn (gFun ε) (fun y ↦ ∑ i ∈ ψ.fintsupport ⟨x, hx⟩, (piece i ε).extend y) W :=
      fun y ⟨y', hy', hyy'⟩ ↦ by
        rw [← hyy', hgFun_eq_sum y'.2 fun i hiS hmem ↦
          hiS (hWx_sub hy' ((ψ.mem_fintsupport_iff y' i).mpr hmem))]
        exact Finset.sum_congr rfl fun i _ ↦ ((piece i ε).extend_apply_of_mem y'.2).symm
    have hsum_sm : ContDiffOn ℝ ∞
        (fun y ↦ ∑ i ∈ ψ.fintsupport ⟨x, hx⟩, (piece i ε).extend y) W :=
      ContDiffOn.sum fun i _ ↦ (piece i ε).contDiffOn_extend.mono fun y ⟨y', _, hy_eq⟩ ↦
        hy_eq ▸ y'.2
    exact ((hsum_sm.contDiffAt hW_nhds).congr_of_eventuallyEq
      (eventually_of_mem hW_nhds hW_eq)).contDiffWithinAt
  let g₀ : ℝ → SmoothMap Ω F := fun ε ↦ SmoothMap.ofContDiffOn (gFun ε) (hgFun_smooth ε)
  have hpiece_mod : ∀ i : ι, IsModerate (SmoothMap.seminormFamily 𝕜 Ω F) (piece i) :=
    gluing_piece_moderate 𝕜 hU ψ hψ_sub ψMap hψMap f hf piece hpiece_eq
  have hg₀_mod : IsModerate (SmoothMap.seminormFamily 𝕜 Ω F) g₀ := by
    rw [isModerate_iff]; rintro ⟨K, n⟩; rw [SmoothMap.seminormFamily_apply]
    obtain ⟨S, W, hW_open, hKW, hWΩ, hWS⟩ := exists_finset_open_nhds_fintsupport ψ K
    have hS_mod : IsModerate (SmoothMap.seminormFamily 𝕜 Ω F) (fun ε ↦ ∑ i ∈ S, piece i ε) := by
      rw [show (fun ε ↦ ∑ i ∈ S, piece i ε) = ∑ i ∈ S, piece i by ext ε x; simp]
      exact (mem_moderateSubmodule_iff _).mp
        ((moderateSubmodule (SmoothMap.seminormFamily 𝕜 Ω F)).sum_mem
          fun i _ ↦ (mem_moderateSubmodule_iff _).mpr (hpiece_mod i))
    obtain ⟨N, C, hC, ε₀, hε₀, hbd⟩ := isModerate_iff.mp hS_mod (K, n)
    refine ⟨N, C, hC, ε₀, hε₀, fun ε hε ↦ SmoothMap.seminorm_le_bound 𝕜 K n (g₀ ε)
      (mul_nonneg hC.le (zpow_nonneg hε.1.le _)) fun x hx ↦ ?_⟩
    have heq_W : EqOn (g₀ ε).extend (∑ i ∈ S, piece i ε).extend W := fun y hy ↦ by
      have hyΩ : y ∈ Ω := hWΩ hy
      rw [(g₀ ε).extend_apply_of_mem hyΩ, SmoothMap.ofContDiffOn_apply,
        (∑ i ∈ S, piece i ε).extend_apply_of_mem hyΩ, smoothMap_sum_apply]
      exact hgFun_eq_sum hyΩ fun i hiS ↦ (hWS y hy hyΩ).2 i hiS
    rw [iteratedFDerivWithin_of_isOpen n Ω.isOpen x.2, (Filter.EventuallyEq.iteratedFDeriv ℝ
      (eventually_of_mem (hW_open.mem_nhds (hKW ⟨x, hx, rfl⟩)) heq_W) n).self_of_nhds,
      ← iteratedFDerivWithin_of_isOpen n Ω.isOpen x.2]
    exact (SmoothMap.le_seminorm 𝕜 K n (∑ i ∈ S, piece i ε) hx).trans (hbd ε hε)
  have hdiff_neg : ∀ i j, IsNegligible (SmoothMap.seminormFamily 𝕜 (U i ⊓ U j) F)
      (fun ε ↦ SmoothMap.restrictCLM 𝕜 (inf_le_left : U i ⊓ U j ≤ U i) (f i ε) -
        SmoothMap.restrictCLM 𝕜 (inf_le_right : U i ⊓ U j ≤ U j) (f j ε)) := fun i j ↦ by
    have hcomp := hcompat i j
    rwa [← hfu i, ← hfu j, liftSmoothMapRestrict_mk, liftSmoothMapRestrict_mk, mk_eq_mk_iff] at
      hcomp
  let g : SpecialColombeau 𝕜 Ω F := mk g₀ hg₀_mod
  have hg_res : ∀ j, liftSmoothMapRestrict 𝕜 (hU j) g = u j := fun j ↦ by
    rw [← hfu j, liftSmoothMapRestrict_mk, mk_eq_mk_iff, isNegligible_iff]
    rintro ⟨K, n⟩ q; rw [SmoothMap.seminormFamily_apply]
    obtain ⟨S, W, hW_open, hKW, hWΩ, hWS⟩ := exists_finset_open_nhds_fintsupport ψ
      (K.map (Set.inclusion (hU j)) (continuous_subtype_val.subtype_mk fun x ↦ hU j x.2))
    have hterm_neg := gluing_restrict_sub_negligible 𝕜 hU ψ hψ_sub ψMap hψMap f hdiff_neg j
    let term : ι → ℝ → SmoothMap (U j) F := fun i ε ↦
      SmoothMap.restrictCLM 𝕜 (hU j) (piece i ε) -
        SmoothMap.ofContDiffOn (fun y ↦ (ψMap i).extend y • (f j ε).extend y)
          (((ψMap i).contDiffOn_extend.mono (hU j)).smul (f j ε).contDiffOn_extend)
    have hsum_neg : IsNegligible (SmoothMap.seminormFamily 𝕜 (U j) F)
        (fun ε ↦ ∑ i ∈ S, term i ε) := by
      rw [show (fun ε ↦ ∑ i ∈ S, term i ε) = ∑ i ∈ S, term i by ext ε x; simp]
      exact (mem_negligibleSubmodule_iff _).mp
        ((negligibleSubmodule (SmoothMap.seminormFamily 𝕜 (U j) F)).sum_mem
          fun i _ ↦ (mem_negligibleSubmodule_iff _).mpr (hterm_neg i))
    obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := isNegligible_iff.mp hsum_neg (K, n) q
    refine ⟨C, hC, ε₀, hε₀, fun ε hε ↦ SmoothMap.seminorm_le_bound 𝕜 K n _
      (mul_nonneg hC.le (pow_nonneg hε.1.le q)) fun x hx ↦ ?_⟩
    have heq_W : EqOn (SmoothMap.restrictCLM 𝕜 (hU j) (g₀ ε) - f j ε).extend
        (∑ i ∈ S, term i ε).extend (W ∩ (U j : Set E)) := fun y ⟨hy1, hy2⟩ ↦ by
      have hyΩ : y ∈ Ω := hWΩ hy1
      rw [(SmoothMap.restrictCLM 𝕜 (hU j) (g₀ ε) - f j ε).extend_apply_of_mem hy2,
        (∑ i ∈ S, term i ε).extend_apply_of_mem hy2, smoothMap_sum_apply]
      change (SmoothMap.restrictCLM 𝕜 (hU j) (g₀ ε) - f j ε) ⟨y, hy2⟩ =
        ∑ i ∈ S, (term i ε) ⟨y, hy2⟩
      simp only [sub_apply, SmoothMap.restrictCLM_apply, SmoothMap.ofContDiffOn_apply, term]
      have hfin : gFun ε y = ∑ i ∈ S, (piece i ε) ⟨y, hU j hy2⟩ :=
        hgFun_eq_sum (hU j hy2) fun i hiS ↦ (hWS y hy1 hyΩ).2 i hiS
      have hfsum : (f j ε) ⟨y, hy2⟩ = ∑ i ∈ S, (ψMap i).extend y • (f j ε).extend y := by
        simp_rw [(ψMap _).extend_apply_of_mem hyΩ, hψMap _ ⟨y, hyΩ⟩, ← Finset.sum_smul,
          ψ.sum_finsupport' ⟨y, hyΩ⟩ (mem_univ _) (hWS y hy1 hyΩ).1, one_smul,
          (f j ε).extend_apply_of_mem hy2]
      dsimp only [g₀]
      rw [SmoothMap.ofContDiffOn_apply, hfin, hfsum, Finset.sum_sub_distrib]
    have hxW : x.1 ∈ W ∩ (U j : Set E) := ⟨hKW ⟨⟨x.1, hU j x.2⟩, ⟨x, hx, rfl⟩, rfl⟩, x.2⟩
    change ‖iteratedFDerivWithin ℝ n (SmoothMap.restrictCLM 𝕜 (hU j) (g₀ ε) - f j ε).extend
      (U j) x.1‖ ≤ C * ε ^ q
    rw [iteratedFDerivWithin_of_isOpen n (U j).isOpen x.2, (Filter.EventuallyEq.iteratedFDeriv ℝ
      (eventually_of_mem ((hW_open.inter (U j).isOpen).mem_nhds hxW) heq_W) n).self_of_nhds,
      ← iteratedFDerivWithin_of_isOpen n (U j).isOpen x.2]
    exact (SmoothMap.le_seminorm 𝕜 K n (∑ i ∈ S, term i ε) hx).trans (hbd ε hε)
  exact ⟨g, hg_res, fun g' hg' ↦ eq_of_restrict_eq 𝕜 hU hcov fun j ↦
    (hg' j).trans (hg_res j).symm⟩

end Sheaf

section DistributionalEmbedding

open scoped Convolution NNReal Pointwise

/-- Every finite-dimensional real normed space equipped with an additive Haar measure admits a
smooth compactly supported test function of integral `1`. -/
theorem exists_testFunction_integral_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ ρ : 𝓓((⊤ : Opens E), ℝ), ∫ x, ρ x ∂μ = 1 := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  exact ⟨⟨b.normed μ, b.contDiff_normed, b.hasCompactSupport_normed, subset_univ _⟩,
    b.integral_normed⟩

/-- Rescaled mollifier kernel `ρ_ε(x) = ε^(-dim E) ρ(ε⁻¹ x)` for `ε > 0` (and `0` for `ε ≤ 0`),
packaged as a test function in `𝓓((⊤ : Opens E), ℝ)`. -/
def mollifyKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : 𝓓((⊤ : Opens E), ℝ)) (ε : ℝ) : 𝓓((⊤ : Opens E), ℝ) :=
  if hε : 0 < ε then
    ⟨fun x ↦ ε⁻¹ ^ Module.finrank ℝ E * ρ (ε⁻¹ • x),
      contDiff_const.mul (ρ.contDiff.comp (contDiff_const.smul contDiff_id)),
      (ρ.hasCompactSupport.comp_homeomorph
        (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε.ne'))).mul_left,
      subset_univ _⟩
  else 0

/-- Pointwise formula defining `Colombeau.mollifyKernel`. -/
theorem mollifyKernel_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : 𝓓((⊤ : Opens E), ℝ)) (ε : ℝ) :
    (mollifyKernel ρ ε : E → ℝ) =
      fun x ↦ if 0 < ε then ε⁻¹ ^ Module.finrank ℝ E * ρ (ε⁻¹ • x) else 0 := by
  ext x; by_cases hε : 0 < ε <;> simp [mollifyKernel, hε]

/-- Pointwise evaluation of `Colombeau.mollifyKernel`. -/
@[simp, grind =]
theorem mollifyKernel_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : 𝓓((⊤ : Opens E), ℝ)) (ε : ℝ) (x : E) :
    mollifyKernel ρ ε x =
      if 0 < ε then ε⁻¹ ^ Module.finrank ℝ E * ρ (ε⁻¹ • x) else 0 := by
  by_cases hε : 0 < ε <;> simp [mollifyKernel, hε]

/-- Evaluation of `Colombeau.mollifyKernel` at positive scale `ε > 0`. -/
theorem mollifyKernel_apply_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : 𝓓((⊤ : Opens E), ℝ)) {ε : ℝ} (hε : 0 < ε) (x : E) :
    mollifyKernel ρ ε x = ε⁻¹ ^ Module.finrank ℝ E * ρ (ε⁻¹ • x) := by
  simp [hε]

/-- `Colombeau.mollifyKernel` vanishes for non-positive scale `ε ≤ 0`. -/
theorem mollifyKernel_of_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : 𝓓((⊤ : Opens E), ℝ)) {ε : ℝ} (hε : ε ≤ 0) :
    mollifyKernel ρ ε = 0 := by
  ext x; simp [not_lt_of_ge hε]

/-- Rescaling preserves the Haar integral of a mollifier kernel for `ε > 0`. -/
theorem integral_mollifyKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ρ : 𝓓((⊤ : Opens E), ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x, mollifyKernel ρ ε x ∂μ = ∫ x, ρ x ∂μ := by
  simp_rw [mollifyKernel_apply_pos ρ hε]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg μ (ρ : E → ℝ) ε⁻¹ (hR := (inv_pos.mpr hε).le),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hε.ne')), one_mul]

private def reflectTestFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓓((⊤ : Opens E), ℝ)) : 𝓓((⊤ : Opens E), ℝ) :=
  ⟨fun x ↦ φ (-x), φ.contDiff.comp contDiff_neg,
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.neg E), subset_univ _⟩

private lemma reflectTestFunction_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) : reflectTestFunction φ x = φ (-x) := rfl

private def extendSmulDistribution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (χ : 𝓓(Ω, ℝ)) : 𝓓'(Ω, ℝ) →L[ℝ] 𝓓'((⊤ : Opens E), ℝ) :=
  (TestFunction.cutoffCLM (Ω := (⊤ : Opens E)) (U := Ω) (F := ℝ) χ.contDiff
    (inter_subset_left.trans χ.tsupport_subset)).precompCompactConvergenceCLM ℝ

private lemma extendSmulDistribution_monoCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (χ : 𝓓(Ω, ℝ)) (T : 𝓓'(Ω, ℝ)) (φ : 𝓓(Ω, ℝ)) :
    extendSmulDistribution χ T (TestFunction.monoCLM ℝ φ) =
      Distribution.smulLeftCLM χ.contDiff T φ := by
  classical
  dsimp only [extendSmulDistribution]
  rw [ContinuousLinearMap.precompCompactConvergenceCLM_apply, Distribution.smulLeftCLM_apply]
  refine congrArg T (TestFunction.ext fun x ↦ ?_)
  dsimp only [ContinuousLinearMap.coe_coe]
  rw [TestFunction.cutoffCLM_apply, TestFunction.smulLeftCLM_apply, TestFunction.monoCLM_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, le_top⟩ h]

private def cutoffTranslate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (χ : 𝓓(Ω, ℝ)) (κ : 𝓓((⊤ : Opens E), ℝ)) (x : E) : 𝓓(Ω, ℝ) :=
  TestFunction.cutoffCLM (Ω := (⊤ : Opens E)) (U := Ω) (F := ℝ) χ.contDiff
    (inter_subset_left.trans χ.tsupport_subset)
    (TauCeti.translateTestFunction (Omega := (⊤ : Opens E)) (V := (⊤ : Opens E)) (h := x)
      (mapsTo_univ _ _) κ)

private lemma cutoffTranslate_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (χ : 𝓓(Ω, ℝ)) (κ : 𝓓((⊤ : Opens E), ℝ)) (x z : E) :
    cutoffTranslate χ κ x z = χ z * κ (z - x) := by
  simp [cutoffTranslate, TestFunction.cutoffCLM_apply, TauCeti.translateTestFunction_apply]

private lemma translatePairing_top_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : 𝓓'((⊤ : Opens E), F))
    (κ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    S.translatePairing κ x =
      S (TauCeti.translateTestFunction (Omega := (⊤ : Opens E)) (V := (⊤ : Opens E))
        (h := x) (mapsTo_univ _ _) κ) :=
  Distribution.translatePairing_eq S fun z ↦ TauCeti.translateTestFunction_apply _ κ z

private lemma translatePairing_smul_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : 𝓓'((⊤ : Opens E), ℝ)) (c : ℝ) (κ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    S.translatePairing (c • κ) x = c • S.translatePairing κ x := by
  rw [translatePairing_top_eq,
    show TauCeti.translateTestFunction (Omega := (⊤ : Opens E)) (V := (⊤ : Opens E)) (h := x)
        (mapsTo_univ _ _) (c • κ) =
      c • TauCeti.translateTestFunction (Omega := (⊤ : Opens E)) (V := (⊤ : Opens E)) (h := x)
        (mapsTo_univ _ _) κ from
      TestFunction.ext fun y ↦ by simp [TauCeti.translateTestFunction_apply],
    map_smul, ← translatePairing_top_eq]

private lemma translatePairing_extendSmulDistribution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Opens E} (T : 𝓓'(Ω, ℝ)) (χ : 𝓓(Ω, ℝ))
    (κ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    (extendSmulDistribution χ T).translatePairing κ x = T (cutoffTranslate χ κ x) := by
  rw [translatePairing_top_eq]; rfl

private def mollifyCutoffFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (T : 𝓓'(Ω, ℝ)) (χ : 𝓓(Ω, ℝ)) (ρ : 𝓓((⊤ : Opens E), ℝ)) (ε : ℝ) :
    SmoothMap Ω ℝ :=
  SmoothMap.ofContDiff
    ((extendSmulDistribution χ T).translatePairing (reflectTestFunction (mollifyKernel ρ ε)))
    (contDiffOn_univ.mp
      (((extendSmulDistribution χ T).contDiffOn_translatePairing _).mono
        fun _ _ ↦ mapsTo_univ _ _))

private lemma mollifyCutoffFun_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (T : 𝓓'(Ω, ℝ)) (χ : 𝓓(Ω, ℝ)) (ρ : 𝓓((⊤ : Opens E), ℝ)) (ε : ℝ) (x : Ω) :
    mollifyCutoffFun T χ ρ ε x =
      (extendSmulDistribution χ T).translatePairing (reflectTestFunction (mollifyKernel ρ ε))
        x.1 := rfl

private lemma norm_le_of_reflect_mollifyKernel_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : 𝓓((⊤ : Opens E), ℝ)} {R ε : ℝ} {z : E}
    (hρ_sub : tsupport (ρ : E → ℝ) ⊆ closedBall (0 : E) R) (hε : 0 < ε)
    (hz : reflectTestFunction (mollifyKernel ρ ε) z ≠ 0) : ‖z‖ ≤ ε * R := by
  rw [reflectTestFunction_apply, mollifyKernel_apply_pos ρ hε, smul_neg] at hz
  have hball : -(ε⁻¹ • z) ∈ closedBall (0 : E) R :=
    hρ_sub (subset_tsupport _ (right_ne_zero_of_mul hz))
  rw [mem_closedBall_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le]
    at hball
  calc ‖z‖ = ε * (ε⁻¹ * ‖z‖) := by field_simp [hε.ne']
    _ ≤ ε * R := mul_le_mul_of_nonneg_left hball hε.le

private def iterLineDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {n : ℕ}, 𝓓((⊤ : Opens E), ℝ) → (Fin n → E) → 𝓓((⊤ : Opens E), ℝ)
  | 0, ρ, _ => ρ
  | _ + 1, ρ, m => iterLineDeriv (∂_{m 0} ρ) (Fin.tail m)

private def iterNegLineDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {n : ℕ}, 𝓓((⊤ : Opens E), ℝ) → (Fin n → E) → 𝓓((⊤ : Opens E), ℝ)
  | 0, κ, _ => κ
  | _ + 1, κ, m => iterNegLineDeriv (-∂_{m 0} κ) (Fin.tail m)

private lemma iterNegLineDeriv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (c : ℝ) (κ : 𝓓((⊤ : Opens E), ℝ)) (m : Fin n → E) :
    iterNegLineDeriv (c • κ) m = c • iterNegLineDeriv κ m := by
  induction n generalizing κ with
  | zero => simp [iterNegLineDeriv]
  | succ n ih =>
    dsimp only [iterNegLineDeriv]
    rw [TestFunction.lineDerivOp_eq_lineDerivCLM (𝕜 := ℝ), map_smul,
      ← TestFunction.lineDerivOp_eq_lineDerivCLM (𝕜 := ℝ), ← smul_neg]
    exact ih (-∂_{m 0} κ) (Fin.tail m)

private lemma translatePairing_neg_lineDerivOp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : 𝓓'((⊤ : Opens E), ℝ)) (κ : 𝓓((⊤ : Opens E), ℝ)) (v x : E) :
    (∂_{v} S).translatePairing κ x = S.translatePairing (-∂_{v} κ) x := by
  let φ : 𝓓((⊤ : Opens E), ℝ) := TauCeti.translateTestFunction (Omega := (⊤ : Opens E))
    (V := (⊤ : Opens E)) (h := x) (mapsTo_univ _ _) κ
  rw [translatePairing_top_eq (∂_{v} S) κ x, Distribution.lineDerivOp_apply_apply]
  refine (Distribution.translatePairing_eq S (φ := -∂_{v} φ) fun y ↦ ?_).symm
  change -(∂_{v} φ) y = -(∂_{v} κ) (y - x)
  rw [TestFunction.lineDerivOp_apply, TestFunction.lineDerivOp_apply,
    TauCeti.lineDeriv_translateTestFunction]

private lemma iteratedFDeriv_translatePairing {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : 𝓓'((⊤ : Opens E), ℝ)) (κ : 𝓓((⊤ : Opens E), ℝ))
    (n : ℕ) (x : E) (m : Fin n → E) :
    iteratedFDeriv ℝ n (S.translatePairing κ) x m =
      S.translatePairing (iterNegLineDeriv κ m) x := by
  induction n generalizing κ x with
  | zero => simp [iteratedFDeriv_zero_apply, iterNegLineDeriv]
  | succ n ih =>
    have hS : ContDiff ℝ ∞ (S.translatePairing κ) :=
      contDiffOn_univ.mp ((S.contDiffOn_translatePairing κ).mono fun _ _ ↦ mapsTo_univ _ _)
    rw [iteratedFDeriv_succ_apply_left, ← hS.iteratedFDeriv_fderiv_apply (by simp) (m 0) x,
      show (fun y ↦ fderiv ℝ (S.translatePairing κ) y (m 0)) =
          S.translatePairing (-∂_{m 0} κ) from
        funext fun y ↦ by
          rw [Distribution.fderiv_translatePairing_apply S κ (mapsTo_univ _ _) (m 0),
            translatePairing_neg_lineDerivOp]]
    exact ih (-∂_{m 0} κ) x (Fin.tail m)

private lemma neg_lineDerivOp_reflect_mollifyKernel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ : 𝓓((⊤ : Opens E), ℝ)) {ε : ℝ} (hε : 0 < ε) (v : E) :
    -∂_{v} (reflectTestFunction (mollifyKernel ρ ε)) =
      ε⁻¹ • reflectTestFunction (mollifyKernel (∂_{v} ρ) ε) := by
  ext x
  change -(∂_{v} (reflectTestFunction (mollifyKernel ρ ε))) x =
    ε⁻¹ * reflectTestFunction (mollifyKernel (∂_{v} ρ) ε) x
  rw [reflectTestFunction_apply, mollifyKernel_apply_pos _ hε, smul_neg,
    TestFunction.lineDerivOp_apply_eq_fderiv, TestFunction.lineDerivOp_apply_eq_fderiv]
  let g : E →L[ℝ] E := (-ε⁻¹) • ContinuousLinearMap.id ℝ E
  have hg : ∀ y, g y = -(ε⁻¹ • y) := fun y ↦ by simp [g, neg_smul]
  have hfun : (reflectTestFunction (mollifyKernel ρ ε) : E → ℝ) =
      fun y ↦ ε⁻¹ ^ Module.finrank ℝ E * ((ρ : E → ℝ) ∘ g) y := by
    ext y; simp [reflectTestFunction_apply, mollifyKernel_apply_pos ρ hε, hg]
  have hρx := (ρ.contDiff.differentiable (by simp) (g x)).hasFDerivAt.comp x g.hasFDerivAt
  rw [hfun, (hρx.const_mul (ε⁻¹ ^ Module.finrank ℝ E)).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hg, map_neg, map_smul]; ring

private lemma iterNegLineDeriv_reflect_mollifyKernel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (ρ : 𝓓((⊤ : Opens E), ℝ)) {ε : ℝ} (hε : 0 < ε)
    (m : Fin n → E) :
    iterNegLineDeriv (reflectTestFunction (mollifyKernel ρ ε)) m =
      (ε⁻¹ ^ n) • reflectTestFunction (mollifyKernel (iterLineDeriv ρ m) ε) := by
  induction n generalizing ρ with
  | zero => simp [iterNegLineDeriv, iterLineDeriv]
  | succ n ih =>
    dsimp only [iterNegLineDeriv, iterLineDeriv]
    rw [neg_lineDerivOp_reflect_mollifyKernel ρ hε (m 0), iterNegLineDeriv_smul,
      ih (∂_{m 0} ρ) (Fin.tail m), smul_smul, ← pow_succ']

private lemma exists_bound_translatePairing_mollifyKernel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Opens E} (T : 𝓓'(Ω, ℝ)) (χ : 𝓓(Ω, ℝ))
    (σ : 𝓓((⊤ : Opens E), ℝ)) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x : E,
      ‖(extendSmulDistribution χ T).translatePairing
        (reflectTestFunction (mollifyKernel σ ε)) x‖ ≤
          C * ε⁻¹ ^ (Module.finrank ℝ E + N) := by
  let Kχ : Compacts E := ⟨tsupport χ, χ.hasCompactSupport.isCompact⟩
  obtain ⟨N, CT, hCT, hT⟩ := T.exists_norm_apply_le (K := Kχ) χ.tsupport_subset
  obtain ⟨Bχ, hBχ, hχbd⟩ := χ.hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff
    (χ.contDiff.of_le (mod_cast le_top : (N : ℕ∞ω) ≤ ∞))
  obtain ⟨Bσ, hBσ, hσbd⟩ := σ.hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff
    (σ.contDiff.of_le (mod_cast le_top : (N : ℕ∞ω) ≤ ∞))
  refine ⟨N, CT * (2 ^ N * (Bχ * Bσ)), by positivity, fun ε hε x ↦ ?_⟩
  have hεinv : 0 ≤ ε⁻¹ := (inv_pos.mpr hε.1).le
  let φ : 𝓓(Ω, ℝ) := cutoffTranslate χ (reflectTestFunction (mollifyKernel σ ε)) x
  have hφ_supp : tsupport φ ⊆ (Kχ : Set E) := by
    rw [show (φ : E → ℝ) = fun y ↦ χ y * reflectTestFunction (mollifyKernel σ ε) (y - x) from
      funext (cutoffTranslate_apply χ _ x)]
    exact tsupport_mul_subset_left
  let fσ : E → ℝ := fun z ↦ ε⁻¹ ^ Module.finrank ℝ E * σ (ε⁻¹ • (x - z))
  have hfσ_eq : (φ : E → ℝ) = fun y ↦ ContinuousLinearMap.lsmul ℝ ℝ (χ y) (fσ y) := by
    ext y
    rw [cutoffTranslate_apply, reflectTestFunction_apply, mollifyKernel_apply_pos σ hε.1, neg_sub]
    rfl
  have hfσ_cd : ContDiff ℝ N fσ := contDiff_const.mul
    ((σ.contDiff.of_le (mod_cast le_top : (N : ℕ∞ω) ≤ ∞)).comp
      ((contDiff_const.smul (contDiff_const.sub contDiff_id)).of_le
        (mod_cast le_top : (N : ℕ∞ω) ≤ ∞)))
  have hfσ_bd : ∀ p ≤ N, ∀ y,
      ‖iteratedFDeriv ℝ p fσ y‖ ≤ ε⁻¹ ^ Module.finrank ℝ E * (ε⁻¹ ^ N * Bσ) := fun p hp y ↦ by
    let σt : E → ℝ := fun w ↦ σ (ε⁻¹ • x + w)
    have hσt_cd : ContDiff ℝ N σt :=
      (σ.contDiff.of_le (mod_cast le_top : (N : ℕ∞ω) ≤ ∞)).comp (contDiff_const.add contDiff_id)
    have hσt_bd : ∀ q ≤ N, ∀ w, ‖iteratedFDeriv ℝ q σt w‖ ≤ Bσ := fun q hq w ↦ by
      rw [show iteratedFDeriv ℝ q σt w = iteratedFDeriv ℝ q (σ : E → ℝ) (ε⁻¹ • x + w) from
        iteratedFDeriv_comp_add_left q (ε⁻¹ • x) w]
      exact hσbd q hq _
    have hc1 : 1 ≤ ‖(-ε⁻¹ : ℝ)‖ := by
      rw [norm_neg, Real.norm_of_nonneg hεinv]; exact (one_le_inv₀ hε.1).mpr hε.2
    let g : E → ℝ := fun z ↦ σt ((-ε⁻¹) • z)
    have hg_cd : ContDiffAt ℝ p g y :=
      ((hσt_cd.comp (contDiff_const.smul contDiff_id)).of_le (by exact_mod_cast hp)).contDiffAt
    have hfσ_sm : fσ = (ε⁻¹ ^ Module.finrank ℝ E) • g := by
      ext z; simp [fσ, σt, g, sub_eq_add_neg, neg_smul]
    rw [hfσ_sm, iteratedFDeriv_const_smul_apply hg_cd, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hεinv _)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hεinv _)
    have hbd_g := hσt_cd.norm_iteratedFDeriv_comp_const_smul_le hσt_bd hc1 hp y
    rwa [norm_neg, Real.norm_of_nonneg hεinv] at hbd_g
  let M : ℝ := 2 ^ N * (Bχ * Bσ) * ε⁻¹ ^ (Module.finrank ℝ E + N)
  have hφ_bd : ∀ i ≤ N, ∀ y, ‖iteratedFDeriv ℝ i φ y‖ ≤ M := fun i hi y ↦ by
    rw [hfσ_eq]
    refine (ContinuousLinearMap.norm_iteratedFDeriv_le_two_pow_mul_of_bilinear
      (ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le
      (χ.contDiff.of_le (mod_cast le_top : (N : ℕ∞ω) ≤ ∞)) hfσ_cd hχbd hfσ_bd hi y).trans ?_
    have h2 : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ one_le_two hi
    calc (2 : ℝ) ^ i * (Bχ * (ε⁻¹ ^ Module.finrank ℝ E * (ε⁻¹ ^ N * Bσ)))
        = (2 : ℝ) ^ i * (Bχ * Bσ) * ε⁻¹ ^ (Module.finrank ℝ E + N) := by rw [pow_add]; ring
      _ ≤ M := by dsimp [M]; gcongr
  rw [translatePairing_extendSmulDistribution]
  refine (hT φ hφ_supp M (by positivity) hφ_bd).trans_eq ?_
  dsimp [M]; ring

private lemma mollifyCutoffFun_moderate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Opens E} (T : 𝓓'(Ω, ℝ)) (χ : 𝓓(Ω, ℝ))
    (ρ : 𝓓((⊤ : Opens E), ℝ)) :
    IsModerate (SmoothMap.seminormFamily ℝ Ω ℝ) (mollifyCutoffFun T χ ρ) := by
  classical
  rw [isModerate_iff]
  rintro ⟨K, n⟩
  rw [SmoothMap.seminormFamily_apply]
  let b := Module.finBasis ℝ E
  let d : ℕ := Module.finrank ℝ E
  let Idx := Fin n → Fin d
  let evalBasis : (E [×n]→L[ℝ] ℝ) →L[ℝ] Idx → ℝ :=
    ContinuousLinearMap.pi fun idx ↦
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) ℝ (fun l ↦ b (idx l))
  have hinj : Injective evalBasis := fun _ _ h ↦
    ContinuousMultilinearMap.toMultilinearMap_injective <|
      Module.Basis.ext_multilinear (fun _ ↦ b) fun idx ↦ congrFun h idx
  have hfin : FiniteDimensional ℝ (E [×n]→L[ℝ] ℝ) :=
    Module.Finite.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  obtain ⟨Cb, -, hCb⟩ := evalBasis.toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr hinj)
  have hCb_bd : ∀ M : E [×n]→L[ℝ] ℝ, ‖M‖ ≤ Cb * ‖evalBasis M‖ :=
    ZeroHomClass.bound_of_antilipschitz evalBasis.toLinearMap hCb
  choose Nidx Cidx hCidx hbd_idx using fun idx : Idx ↦
    exists_bound_translatePairing_mollifyKernel T χ (iterLineDeriv ρ fun l ↦ b (idx l))
  let Ntot : ℕ := n + d + Finset.univ.sup Nidx
  let Ctot : ℝ := (Cb : ℝ) * (∑ idx : Idx, Cidx idx + 1) + 1
  have hsum_nn : 0 ≤ ∑ idx : Idx, Cidx idx := Finset.sum_nonneg fun idx _ ↦ hCidx idx
  have hCtot : 0 < Ctot := by positivity
  refine ⟨Ntot, Ctot, hCtot, 1, ⟨zero_lt_one, le_rfl⟩, fun ε hε ↦
    SmoothMap.seminorm_le_bound ℝ K n _ (mul_nonneg hCtot.le (zpow_nonneg hε.1.le _))
      fun x hx ↦ ?_⟩
  let fε :=
    (extendSmulDistribution χ T).translatePairing (reflectTestFunction (mollifyKernel ρ ε))
  have hcongr : iteratedFDerivWithin ℝ n (mollifyCutoffFun T χ ρ ε).extend Ω x.1 =
      iteratedFDeriv ℝ n fε x.1 := by
    rw [SmoothMap.iteratedFDerivWithin_extend_eq_of_eqOn (mollifyCutoffFun T χ ρ ε)
      (fun _ ↦ rfl) n x.2, iteratedFDerivWithin_of_isOpen n Ω.isOpen x.2]
  change ‖iteratedFDerivWithin ℝ n (mollifyCutoffFun T χ ρ ε).extend Ω x.1‖ ≤
    Ctot * ε ^ (-(Ntot : ℤ))
  rw [hcongr]
  have hεinv : 0 ≤ ε⁻¹ := (inv_pos.mpr hε.1).le
  have hε1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε.1).mpr hε.2
  have heval_le : ‖evalBasis (iteratedFDeriv ℝ n fε x.1)‖ ≤
      (∑ idx : Idx, Cidx idx + 1) * ε⁻¹ ^ Ntot := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (pow_nonneg hεinv _))]
    intro idx
    change ‖iteratedFDeriv ℝ n fε x.1 (fun l ↦ b (idx l))‖ ≤ _
    rw [iteratedFDeriv_translatePairing,
      iterNegLineDeriv_reflect_mollifyKernel ρ hε.1 (fun l ↦ b (idx l)),
      translatePairing_smul_kernel, norm_smul, Real.norm_of_nonneg (pow_nonneg hεinv _)]
    have hN_le : n + (d + Nidx idx) ≤ Ntot := by
      have := Finset.le_sup (f := Nidx) (Finset.mem_univ idx); dsimp [Ntot]; omega
    calc ε⁻¹ ^ n * ‖(extendSmulDistribution χ T).translatePairing
            (reflectTestFunction (mollifyKernel (iterLineDeriv ρ (fun l ↦ b (idx l))) ε)) x.1‖
        ≤ ε⁻¹ ^ n * (Cidx idx * ε⁻¹ ^ (d + Nidx idx)) :=
          mul_le_mul_of_nonneg_left (hbd_idx idx ε hε x.1) (pow_nonneg hεinv _)
      _ = Cidx idx * ε⁻¹ ^ (n + (d + Nidx idx)) := by rw [pow_add]; ring
      _ ≤ (∑ idx' : Idx, Cidx idx' + 1) * ε⁻¹ ^ Ntot := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ hε1 hN_le) (pow_nonneg hεinv _) (by linarith)
          linarith [Finset.single_le_sum (fun i _ ↦ hCidx i) (Finset.mem_univ idx)]
  calc ‖iteratedFDeriv ℝ n fε x.1‖
      ≤ (Cb : ℝ) * ‖evalBasis (iteratedFDeriv ℝ n fε x.1)‖ := hCb_bd _
    _ ≤ (Cb : ℝ) * ((∑ idx : Idx, Cidx idx + 1) * ε⁻¹ ^ Ntot) :=
        mul_le_mul_of_nonneg_left heval_le Cb.coe_nonneg
    _ ≤ Ctot * ε⁻¹ ^ Ntot := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp [Ctot]; linarith) (pow_nonneg hεinv _)
    _ = Ctot * ε ^ (-(Ntot : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]

/-- Mollification of a cutoff distribution `(χ • T) * ρ_ε` on `Ω` as a special Colombeau
generalized function in `SpecialColombeau ℝ Ω ℝ`. -/
def mollifyCutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Opens E} (T : 𝓓'(Ω, ℝ)) (χ : 𝓓(Ω, ℝ)) (ρ : 𝓓((⊤ : Opens E), ℝ)) :
    SpecialColombeau ℝ Ω ℝ :=
  mk (mollifyCutoffFun T χ ρ) (mollifyCutoffFun_moderate T χ ρ)

/-- Representative form of `Colombeau.mollifyCutoff` evaluated inside `Ω`:
`(χ • T) * ρ_ε(x) = T (z ↦ χ z * ρ_ε(x - z))`. -/
theorem mollifyCutoff_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Opens E} (T : 𝓓'(Ω, ℝ)) (χ : 𝓓(Ω, ℝ))
    (ρ : 𝓓((⊤ : Opens E), ℝ)) :
    ∃ (u₀ : ℝ → SmoothMap Ω ℝ) (hu₀ : IsModerate (SmoothMap.seminormFamily ℝ Ω ℝ) u₀),
      mollifyCutoff T χ ρ = mk u₀ hu₀ ∧
        ∀ (ε : ℝ) (x : Ω) (φ : 𝓓(Ω, ℝ)),
          (∀ z, φ z = χ z * mollifyKernel ρ ε (x.1 - z)) → u₀ ε x = T φ := by
  refine ⟨mollifyCutoffFun T χ ρ, mollifyCutoffFun_moderate T χ ρ, rfl, fun ε x φ hφ ↦ ?_⟩
  rw [mollifyCutoffFun_apply, translatePairing_extendSmulDistribution]
  congr 1; ext z; rw [cutoffTranslate_apply, reflectTestFunction_apply, neg_sub, hφ]

/-- Compact-cutoff mollification is additive in the distribution `T`. -/
theorem mollifyCutoff_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Opens E} (T₁ T₂ : 𝓓'(Ω, ℝ)) (χ : 𝓓(Ω, ℝ))
    (ρ : 𝓓((⊤ : Opens E), ℝ)) :
    mollifyCutoff (T₁ + T₂) χ ρ = mollifyCutoff T₁ χ ρ + mollifyCutoff T₂ χ ρ := by
  rw [mollifyCutoff, mollifyCutoff, mollifyCutoff, ← mk_add]
  congr 1; ext ε x
  simp only [Pi.add_apply, add_apply, mollifyCutoffFun_apply, map_add,
    Distribution.translatePairing_add]

/-- Compact-cutoff mollification commutes with real scalar multiplication of `T`. -/
theorem mollifyCutoff_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Opens E} (c : ℝ) (T : 𝓓'(Ω, ℝ)) (χ : 𝓓(Ω, ℝ))
    (ρ : 𝓓((⊤ : Opens E), ℝ)) :
    mollifyCutoff (c • T) χ ρ = c • mollifyCutoff T χ ρ := by
  rw [mollifyCutoff, mollifyCutoff, ← mk_smul]
  congr 1; ext ε x
  simp only [Pi.smul_apply, smul_apply, mollifyCutoffFun_apply, map_smul,
    Distribution.translatePairing_smul]

private lemma tsupport_conv_reflect_mollifyKernel_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] (μ : Measure E)
    (φ ρ : 𝓓((⊤ : Opens E), ℝ)) {R : ℝ} (hR_nn : 0 ≤ R)
    (hρ_sub : tsupport (ρ : E → ℝ) ⊆ closedBall (0 : E) R) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    tsupport ((φ : E → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
      (reflectTestFunction (mollifyKernel ρ ε) : E → ℝ)) ⊆
      tsupport (φ : E → ℝ) + closedBall (0 : E) R := by
  refine closure_minimal (fun x hx ↦ ?_)
    (φ.hasCompactSupport.isCompact.add (isCompact_closedBall (0 : E) R)).isClosed
  rcases support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)
    (f := (φ : E → ℝ)) (g := (reflectTestFunction (mollifyKernel ρ ε) : E → ℝ)) hx with
    ⟨y, hy, z, hz, rfl⟩
  refine ⟨y, subset_tsupport _ hy, z, ?_, rfl⟩
  rw [mem_closedBall_zero_iff]
  exact (norm_le_of_reflect_mollifyKernel_ne_zero hρ_sub hε.1 hz).trans
    (by simpa using mul_le_mul_of_nonneg_right hε.2 hR_nn)

/-- For any compactly supported smooth cutoff `χ : 𝓓(Ω, ℝ)` and mollifier
`ρ : 𝓓((⊤ : Opens E), ℝ)` of Haar integral `1`, `mollifyCutoff T χ ρ` is weakly associated with
`Distribution.smulLeftCLM χ.contDiff T`. -/
theorem mollifyCutoff_isSmoothWeakAssociated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Opens E}
    (T : 𝓓'(Ω, ℝ)) (χ : 𝓓(Ω, ℝ)) {ρ : 𝓓((⊤ : Opens E), ℝ)} (hρ : ∫ x, ρ x ∂μ = 1) :
    IsSmoothWeakAssociated μ (mollifyCutoff T χ ρ) (Distribution.smulLeftCLM χ.contDiff T) := by
  classical
  rw [mollifyCutoff, isSmoothWeakAssociated_iff μ]
  intro φ
  let S : 𝓓'((⊤ : Opens E), ℝ) := extendSmulDistribution χ T
  let φTop : 𝓓((⊤ : Opens E), ℝ) := TestFunction.monoCLM ℝ φ
  obtain ⟨R₀, hR₀⟩ := ρ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0
  have hρ_sub : tsupport (ρ : E → ℝ) ⊆ closedBall (0 : E) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
  let K : Set E := tsupport (φTop : E → ℝ) + closedBall (0 : E) R
  have hKc : IsCompact K := φTop.hasCompactSupport.isCompact.add (isCompact_closedBall (0 : E) R)
  have hlsmul_flip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by ext; simp
  let ψ : ℝ → 𝓓((⊤ : Opens E), ℝ) := fun ε ↦
    if hε : ε ∈ Ioc (0 : ℝ) 1 then
      let κ : 𝓓((⊤ : Opens E), ℝ) := reflectTestFunction (mollifyKernel ρ ε)
      ⟨(φTop : E → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (κ : E → ℝ),
        κ.hasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
          φTop.continuous.locallyIntegrable κ.contDiff,
        HasCompactSupport.of_support_subset_isCompact hKc ((subset_tsupport _).trans
          (tsupport_conv_reflect_mollifyKernel_subset μ φTop ρ (le_max_right R₀ 0) hρ_sub hε)),
        subset_univ _⟩
    else 0
  have hψ_supp : ∀ ε, tsupport (ψ ε : E → ℝ) ⊆ K := fun ε ↦ by
    dsimp [ψ]
    split_ifs with hε
    · exact tsupport_conv_reflect_mollifyKernel_subset μ φTop ρ (le_max_right R₀ 0) hρ_sub hε
    · simp
  have hψ_tend : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 φTop) := by
    refine TestFunction.tendsto_of_tendstoUniformly_iteratedFDeriv hKc (subset_univ _)
      hψ_supp fun k _ ↦ ?_
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    let Cρ : ℝ := ∫ z, |ρ z| ∂μ + 1
    have hCρ_pos : 0 < Cρ :=
      add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ abs_nonneg _) one_pos
    have hk_uc : UniformContinuous (iteratedFDeriv ℝ k (φTop : E → ℝ)) :=
      (φTop.hasCompactSupport.iteratedFDeriv k).uniformContinuous_of_continuous
        (φTop.contDiff.continuous_iteratedFDeriv (by simp))
    obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.mp hk_uc (η / (2 * Cρ)) (by positivity)
    let ε₀ : ℝ := min 1 (δ / (2 * (R + 1)))
    have hε₀ : 0 < ε₀ := lt_min zero_lt_one (by positivity)
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε x
    have hε_Ioc : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
    let κ : 𝓓((⊤ : Opens E), ℝ) := reflectTestFunction (mollifyKernel ρ ε)
    have hψ_eq : (ψ ε : E → ℝ) = (κ : E → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
        (φTop : E → ℝ) := by
      have h1 : (ψ ε : E → ℝ) =
          (φTop : E → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (κ : E → ℝ) := by
        dsimp [ψ]; rw [dite_eq_left hε_Ioc]; rfl
      rw [h1, ← MeasureTheory.convolution_flip, hlsmul_flip]
    have hL : (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E) ℝ ℝ).comp
        (ContinuousLinearMap.lsmul ℝ ℝ) = ContinuousLinearMap.lsmul ℝ ℝ := by ext a m; simp
    have hderiv_ψ : iteratedFDeriv ℝ k (ψ ε : E → ℝ) x =
        ∫ z, ρ z • iteratedFDeriv ℝ k (φTop : E → ℝ) (x + ε • z) ∂μ := by
      rw [hψ_eq, φTop.hasCompactSupport.iteratedFDeriv_convolution_right
        (ContinuousLinearMap.lsmul ℝ ℝ) κ.continuous.locallyIntegrable φTop.contDiff
        (mod_cast le_top), hL, convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply]
      rw [← integral_neg_eq_self _ μ]
      have hneg : (fun t ↦ κ (-t) • iteratedFDeriv ℝ k (φTop : E → ℝ) (x - -t)) =
          fun t ↦ (ε⁻¹ ^ Module.finrank ℝ E) •
            (ρ (ε⁻¹ • t) • iteratedFDeriv ℝ k (φTop : E → ℝ) (x + t)) := by
        ext t
        rw [reflectTestFunction_apply, mollifyKernel_apply_pos ρ hε.1, neg_neg, sub_neg_eq_add,
          smul_smul]
      rw [integral_congr_ae (ae_of_all _ fun t ↦ congrFun hneg t), integral_smul]
      have hpt : (fun t ↦ ρ (ε⁻¹ • t) • iteratedFDeriv ℝ k (φTop : E → ℝ) (x + ε • (ε⁻¹ • t))) =
          fun t ↦ ρ (ε⁻¹ • t) • iteratedFDeriv ℝ k (φTop : E → ℝ) (x + t) := by
        ext t; rw [smul_inv_smul₀ hε.1.ne']
      rw [← hpt, Measure.integral_comp_smul_of_nonneg μ
        (fun t ↦ ρ t • iteratedFDeriv ℝ k (φTop : E → ℝ) (x + ε • t)) ε⁻¹
        (hR := (inv_pos.mpr hε.1).le), smul_smul,
        mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hε.1.ne')), one_smul]
    have hderiv_φ : iteratedFDeriv ℝ k (φTop : E → ℝ) x =
        ∫ z, ρ z • iteratedFDeriv ℝ k (φTop : E → ℝ) x ∂μ := by
      rw [integral_smul_const, hρ, one_smul]
    rw [dist_comm, dist_eq_norm, hderiv_ψ, hderiv_φ]
    have hint1 : Integrable (fun z ↦ ρ z • iteratedFDeriv ℝ k (φTop : E → ℝ) (x + ε • z)) μ :=
      Continuous.integrable_of_hasCompactSupport
        (ρ.continuous.smul ((φTop.contDiff.continuous_iteratedFDeriv (by simp)).comp
          (continuous_const.add (continuous_const.smul continuous_id))))
        ρ.hasCompactSupport.smul_right
    have hint2 : Integrable (fun z ↦ ρ z • iteratedFDeriv ℝ k (φTop : E → ℝ) x) μ :=
      (ρ.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport).smul_const _
    rw [← integral_sub hint1 hint2]
    have hpt_le : ∀ z : E,
        ‖ρ z • iteratedFDeriv ℝ k (φTop : E → ℝ) (x + ε • z) -
            ρ z • iteratedFDeriv ℝ k (φTop : E → ℝ) x‖ ≤ |ρ z| * (η / (2 * Cρ)) := fun z ↦ by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      by_cases hz : ρ z = 0
      · simp [hz]
      · have hz_ball : ‖z‖ ≤ R := by simpa using hρ_sub (subset_tsupport _ hz)
        have hdist : dist (x + ε • z) x < δ := by
          rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hε.1.le]
          calc ε * ‖z‖ ≤ (δ / (2 * (R + 1))) * R :=
                mul_le_mul (hε.2.trans (min_le_right _ _)) hz_ball (norm_nonneg z) (by positivity)
            _ < δ := by
                rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
                nlinarith [le_max_right R₀ 0]
        exact mul_le_mul_of_nonneg_left
          (by simpa [dist_eq_norm] using (hδε hdist).le) (abs_nonneg _)
    calc ‖∫ z, ρ z • iteratedFDeriv ℝ k (φTop : E → ℝ) (x + ε • z) -
            ρ z • iteratedFDeriv ℝ k (φTop : E → ℝ) x ∂μ‖
        ≤ ∫ z, |ρ z| * (η / (2 * Cρ)) ∂μ := norm_integral_le_of_norm_le
          (((ρ.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport).abs).mul_const _)
          (ae_of_all _ hpt_le)
      _ = (∫ z, |ρ z| ∂μ) * (η / (2 * Cρ)) := integral_mul_const _ _
      _ ≤ Cρ * (η / (2 * Cρ)) := by gcongr; linarith
      _ = η / 2 := by field_simp [hCρ_pos.ne']
      _ < η := half_lt_self hη
  have hev_eq : (fun ε ↦ ∫ x, φ x • (mollifyCutoffFun T χ ρ ε).extend x ∂μ) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε ↦ S (ψ ε) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    let κ : 𝓓((⊤ : Opens E), ℝ) := reflectTestFunction (mollifyKernel ρ ε)
    have hψ_def : (ψ ε : E → ℝ) = (φTop : E → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
        (κ : E → ℝ) := by dsimp [ψ]; rw [dite_eq_left hε]; rfl
    rw [Distribution.apply_eq_integral_smul_translatePairing S κ
      (φTop.continuous.integrable_of_hasCompactSupport φTop.hasCompactSupport)
      φTop.hasCompactSupport (fun _ _ ↦ mapsTo_univ _ _) hψ_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · dsimp only
      rw [(mollifyCutoffFun T χ ρ ε).extend_apply_of_mem hx, mollifyCutoffFun_apply]
      dsimp only [φTop]
      rw [TestFunction.monoCLM_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, le_top⟩ h]
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)
      simp [φTop, TestFunction.monoCLM_apply, hφ0]
  rw [← extendSmulDistribution_monoCLM χ T φ]
  exact (S.continuous.continuousAt.tendsto.comp hψ_tend).congr' hev_eq.symm

/-- Restriction preserves weak distributional association: if `u` is weakly associated with `w` on
`Ω`, then `liftSmoothMapRestrict ℝ hU u` is weakly associated with `Distribution.restrictCLM w` on
`U ≤ Ω`. -/
theorem IsSmoothWeakAssociated.restrict {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {U Ω : Opens E} (hU : U ≤ Ω) {u : SpecialColombeau ℝ Ω F} {w : 𝓓'(Ω, F)}
    (hu : IsSmoothWeakAssociated μ u w) :
    IsSmoothWeakAssociated μ (liftSmoothMapRestrict ℝ hU u) (Distribution.restrictCLM w) := by
  classical
  obtain ⟨u₀, hu₀, rfl⟩ := exists_rep u
  rw [liftSmoothMapRestrict_mk, isSmoothWeakAssociated_iff μ]
  rw [isSmoothWeakAssociated_iff μ] at hu
  intro φ
  have heq : (fun ε ↦ ∫ x, φ x • (SmoothMap.restrictCLM ℝ hU (u₀ ε)).extend x ∂μ) =
      fun ε ↦ ∫ x, (TestFunction.monoCLM ℝ φ : 𝓓(Ω, ℝ)) x • (u₀ ε).extend x ∂μ := by
    ext ε
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hmono : (TestFunction.monoCLM ℝ φ : 𝓓(Ω, ℝ)) x = φ x := by
      rw [TestFunction.monoCLM_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, hU⟩ h]
    by_cases hx : x ∈ U
    · change φ x • (SmoothMap.restrictCLM ℝ hU (u₀ ε)).extend x =
        (TestFunction.monoCLM ℝ φ : 𝓓(Ω, ℝ)) x • (u₀ ε).extend x
      rw [(SmoothMap.restrictCLM ℝ hU (u₀ ε)).extend_apply_of_mem hx, SmoothMap.restrictCLM_apply,
        (u₀ ε).extend_apply_of_mem (hU hx), hmono]
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)
      simp [hφ0, hmono]
  rw [heq, Distribution.restrictCLM_apply]
  exact hu (TestFunction.monoCLM ℝ φ)

private lemma liftSmoothMapRestrict_mollifyCutoff_eq_of_eqOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ω V : Opens E} (hV : V ≤ Ω)
    (T : 𝓓'(Ω, ℝ)) (ρ : 𝓓((⊤ : Opens E), ℝ)) {χ₁ χ₂ : 𝓓(Ω, ℝ)} {O : Set E}
    (hO : IsOpen O) (hVO : (V : Set E) ⊆ O) (hχ : EqOn χ₁ χ₂ O) :
    liftSmoothMapRestrict ℝ hV (mollifyCutoff T χ₁ ρ) =
      liftSmoothMapRestrict ℝ hV (mollifyCutoff T χ₂ ρ) := by
  rw [mollifyCutoff, mollifyCutoff, liftSmoothMapRestrict_mk, liftSmoothMapRestrict_mk,
    mk_eq_mk_iff, isNegligible_iff]
  rintro ⟨K, n⟩ q; rw [SmoothMap.seminormFamily_apply]
  let KE : Set E := ((↑) : V → E) '' (K : Set V)
  obtain ⟨δ, hδ, hδO⟩ := (K.isCompact.image continuous_subtype_val).exists_cthickening_subset_open
    hO ((Subtype.coe_image_subset (V : Set E) _).trans hVO)
  obtain ⟨R₀, hR₀⟩ := ρ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0
  have hρ_sub : tsupport (ρ : E → ℝ) ⊆ closedBall (0 : E) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
  let ε₀ : ℝ := min 1 (δ / (2 * (R + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  refine ⟨1, one_pos, ε₀, ⟨hε₀_pos, min_le_left _ _⟩, fun ε hε ↦
    SmoothMap.seminorm_le_bound ℝ K n _ (mul_nonneg zero_le_one (pow_nonneg hε.1.le q))
      fun x hx ↦ ?_⟩
  have hxKE : x.1 ∈ KE := ⟨x, hx, rfl⟩
  let κ : 𝓓((⊤ : Opens E), ℝ) := reflectTestFunction (mollifyKernel ρ ε)
  let diffε : SmoothMap V ℝ :=
    SmoothMap.restrictCLM ℝ hV (mollifyCutoffFun T χ₁ ρ ε) -
      SmoothMap.restrictCLM ℝ hV (mollifyCutoffFun T χ₂ ρ ε)
  have heq_ball : EqOn diffε.extend (fun _ ↦ (0 : ℝ)) (ball x.1 (δ / 2) ∩ (V : Set E)) := by
    intro y hy
    rw [diffε.extend_apply_of_mem hy.2]; dsimp only [diffε]
    rw [sub_apply, SmoothMap.restrictCLM_apply, SmoothMap.restrictCLM_apply]
    change (mollifyCutoffFun T χ₁ ρ ε) ⟨y, hV hy.2⟩ - (mollifyCutoffFun T χ₂ ρ ε) ⟨y, hV hy.2⟩ = 0
    rw [mollifyCutoffFun_apply, mollifyCutoffFun_apply,
      translatePairing_extendSmulDistribution, translatePairing_extendSmulDistribution]
    have hφ_eq : cutoffTranslate χ₁ κ y = cutoffTranslate χ₂ κ y := by
      ext z; rw [cutoffTranslate_apply, cutoffTranslate_apply]
      by_cases hκz : κ (z - y) = 0
      · simp [hκz]
      · have hzy : dist z y < δ / 2 := by
          rw [dist_eq_norm]
          calc ‖z - y‖ ≤ ε * R := norm_le_of_reflect_mollifyKernel_ne_zero hρ_sub hε.1 hκz
            _ ≤ (δ / (2 * (R + 1))) * R :=
              mul_le_mul_of_nonneg_right (hε.2.trans (min_le_right _ _)) (le_max_right R₀ 0)
            _ < δ / 2 := by
              rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith
        have hzx : dist z x.1 ≤ δ :=
          (dist_triangle z y x.1).trans (by linarith [mem_ball.mp hy.1])
        rw [hχ (hδO (mem_cthickening_of_dist_le z x.1 δ KE hxKE hzx))]
    rw [hφ_eq, sub_self]
  have hnbhd : ball x.1 (δ / 2) ∩ (V : Set E) ∈ 𝓝 x.1 :=
    (isOpen_ball.inter V.isOpen).mem_nhds ⟨mem_ball_self (half_pos hδ), x.2⟩
  change ‖iteratedFDerivWithin ℝ n diffε.extend V x.1‖ ≤ 1 * ε ^ q
  rw [iteratedFDerivWithin_eq_zero_of_eventuallyEq_zero diffε.extend x.2 n
    (eventually_of_mem hnbhd heq_ball), norm_zero]
  exact mul_nonneg zero_le_one (pow_nonneg hε.1.le q)

private lemma exists_localCoverData {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Opens E) (x : Ω) :
    ∃ (r : ℝ) (χ : 𝓓(Ω, ℝ)), 0 < r ∧ ball x.1 r ⊆ Ω ∧
      ∀ᶠ y in 𝓝ˢ (closedBall x.1 (r / 2)), χ y = 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x.1 x.2
  obtain ⟨χ, -, hχ1, -⟩ := TestFunction.exists_cutoff_tsupport_subset (n := (⊤ : ℕ∞))
    (isCompact_closedBall x.1 (r / 2)) isOpen_ball
    (closedBall_subset_ball (half_lt_self hr)) hball
  exact ⟨r, χ, hr, hball, hχ1⟩

private def localCoverOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Opens E) (x : Ω) : Opens E :=
  ⟨ball x.1 ((exists_localCoverData Ω x).choose / 2), isOpen_ball⟩

private def localCoverCutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Opens E) (x : Ω) : 𝓓(Ω, ℝ) :=
  (exists_localCoverData Ω x).choose_spec.choose

private lemma localCoverOpen_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Opens E) (x : Ω) : localCoverOpen Ω x ≤ Ω :=
  have hspec := (exists_localCoverData Ω x).choose_spec.choose_spec
  (ball_subset_ball (half_le_self hspec.1.le)).trans hspec.2.1

private lemma localCoverOpen_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Opens E) :
    (Ω : Set E) ⊆ ⋃ x : Ω, (localCoverOpen Ω x : Set E) := fun y hy ↦
  mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self
    (half_pos (exists_localCoverData Ω ⟨y, hy⟩).choose_spec.choose_spec.1)⟩

private lemma localCoverCutoff_one_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Opens E) (x : Ω) :
    ∃ O : Set E, IsOpen O ∧ (localCoverOpen Ω x : Set E) ⊆ O ∧
      ∀ y ∈ O, localCoverCutoff Ω x y = 1 :=
  ⟨interior {y | localCoverCutoff Ω x y = 1}, isOpen_interior,
    ball_subset_closedBall.trans (subset_interior_iff_mem_nhdsSet.mpr
      (exists_localCoverData Ω x).choose_spec.choose_spec.2.2),
    fun _ hy ↦ interior_subset hy⟩

private lemma exists_glued_mollification {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (ρ : 𝓓((⊤ : Opens E), ℝ)) (hρ : ∫ x, ρ x ∂μ = 1) (T : 𝓓'(Ω, ℝ)) :
    ∃ g : SpecialColombeau ℝ Ω ℝ,
      (∀ x : Ω, liftSmoothMapRestrict ℝ (localCoverOpen_le Ω x) g =
        liftSmoothMapRestrict ℝ (localCoverOpen_le Ω x)
          (mollifyCutoff T (localCoverCutoff Ω x) ρ)) ∧
      IsSmoothWeakAssociated μ g T := by
  classical
  let U := localCoverOpen Ω
  let χ := localCoverCutoff Ω
  let hU := localCoverOpen_le Ω
  let u : ∀ x : Ω, SpecialColombeau ℝ (U x) ℝ := fun x ↦
    liftSmoothMapRestrict ℝ (hU x) (mollifyCutoff T (χ x) ρ)
  have hcompat : ∀ i j : Ω,
      liftSmoothMapRestrict ℝ (inf_le_left : U i ⊓ U j ≤ U i) (u i) =
        liftSmoothMapRestrict ℝ (inf_le_right : U i ⊓ U j ≤ U j) (u j) := fun i j ↦ by
    dsimp [u]; rw [liftSmoothMapRestrict_comp, liftSmoothMapRestrict_comp]
    obtain ⟨Oi, hOi_open, hi_sub, hi_one⟩ := localCoverCutoff_one_nhds Ω i
    obtain ⟨Oj, hOj_open, hj_sub, hj_one⟩ := localCoverCutoff_one_nhds Ω j
    exact liftSmoothMapRestrict_mollifyCutoff_eq_of_eqOn
      (inf_le_left.trans (hU i)) T ρ (hOi_open.inter hOj_open)
      (subset_inter (inf_le_left.trans hi_sub) (inf_le_right.trans hj_sub))
      fun y hy ↦ by rw [hi_one y hy.1, hj_one y hy.2]
  obtain ⟨g, hg_res, -⟩ := existsUnique_gluing ℝ hU (localCoverOpen_cover Ω) u hcompat
  refine ⟨g, hg_res, ?_⟩
  obtain ⟨g₀, hg₀, rfl⟩ := exists_rep g
  rw [isSmoothWeakAssociated_iff μ]
  intro φ
  obtain ⟨s, ψ, hψ_supp, hψ_sum, -⟩ :=
    φ.exists_sum_subordinate (fun x : Ω ↦ (U x : Set E)) (fun x ↦ (U x).isOpen)
      fun x hx ↦ localCoverOpen_cover Ω (φ.tsupport_subset hx)
  have hpiece : ∀ i : s,
      Tendsto (fun ε ↦ ∫ y, ψ i y • (g₀ ε).extend y ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (T (ψ i))) := by
    intro i
    let ψloc : 𝓓(U i.1, ℝ) := ⟨ψ i, (ψ i).contDiff, (ψ i).hasCompactSupport, hψ_supp i⟩
    have hassoc_loc : IsSmoothWeakAssociated μ (u i.1)
        (Distribution.restrictCLM (Distribution.smulLeftCLM (χ i.1).contDiff T)) :=
      (mollifyCutoff_isSmoothWeakAssociated μ T (χ i.1) hρ).restrict μ (hU i.1)
    rw [← hg_res i.1, liftSmoothMapRestrict_mk, isSmoothWeakAssociated_iff μ] at hassoc_loc
    have ht := hassoc_loc ψloc
    have heq_int : (fun ε ↦ ∫ y, ψloc y • (SmoothMap.restrictCLM ℝ (hU i.1) (g₀ ε)).extend y ∂μ) =
        fun ε ↦ ∫ y, ψ i y • (g₀ ε).extend y ∂μ := by
      ext ε; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ U i.1
      · change ψ i y • (SmoothMap.restrictCLM ℝ (hU i.1) (g₀ ε)).extend y =
          ψ i y • (g₀ ε).extend y
        rw [(SmoothMap.restrictCLM ℝ (hU i.1) (g₀ ε)).extend_apply_of_mem hy,
          SmoothMap.restrictCLM_apply, (g₀ ε).extend_apply_of_mem (hU i.1 hy)]
      · have hy0 : ψ i y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hψ_supp i hm)
        change ψ i y • _ = ψ i y • _; rw [hy0, zero_smul, zero_smul]
    have hlim_eq : Distribution.restrictCLM (Distribution.smulLeftCLM (χ i.1).contDiff T) ψloc =
        T (ψ i) := by
      rw [Distribution.restrictCLM_apply, Distribution.smulLeftCLM_apply]
      congr 1; ext y
      rw [TestFunction.smulLeftCLM_apply, TestFunction.monoCLM_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, hU i.1⟩ h]
      by_cases hy : y ∈ U i.1
      · obtain ⟨O, -, hO_sub, hO_one⟩ := localCoverCutoff_one_nhds Ω i.1
        change χ i.1 y • ψ i y = ψ i y; rw [hO_one y (hO_sub hy), one_smul]
      · have hy0 : ψ i y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hψ_supp i hm)
        change χ i.1 y • ψ i y = ψ i y; rw [hy0, smul_zero]
    rwa [heq_int, hlim_eq] at ht
  have hsum_int : (fun ε ↦ ∫ y, φ y • (g₀ ε).extend y ∂μ) =
      fun ε ↦ ∑ i : s, ∫ y, ψ i y • (g₀ ε).extend y ∂μ := by
    ext ε
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      (ψ i).integrable_smul ((g₀ ε).contDiffOn_extend.continuousOn.locallyIntegrableOn
        Ω.isOpen.measurableSet)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [← Finset.sum_smul, ← sum_apply, hψ_sum]
  rw [hsum_int, ← hψ_sum, map_sum]
  exact tendsto_finsetSum Finset.univ fun i _ ↦ hpiece i

/-- Canonical `ℝ`-linear embedding of classical Schwartz distributions `𝓓'(Ω, ℝ)` into the
special Colombeau algebra `SpecialColombeau ℝ Ω ℝ` by mollification with a normalized kernel `ρ`
and sheaf gluing. -/
def embedDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (ρ : 𝓓((⊤ : Opens E), ℝ)) (hρ : ∫ x, ρ x ∂μ = 1) :
    𝓓'(Ω, ℝ) →ₗ[ℝ] SpecialColombeau ℝ Ω ℝ where
  toFun T := (exists_glued_mollification ρ hρ T).choose
  map_add' T₁ T₂ := by
    refine eq_of_restrict_eq ℝ (localCoverOpen_le Ω) (localCoverOpen_cover Ω) fun x ↦ ?_
    rw [(exists_glued_mollification ρ hρ (T₁ + T₂)).choose_spec.1 x, map_add,
      (exists_glued_mollification ρ hρ T₁).choose_spec.1 x,
      (exists_glued_mollification ρ hρ T₂).choose_spec.1 x, mollifyCutoff_add, map_add]
  map_smul' c T := by
    refine eq_of_restrict_eq ℝ (localCoverOpen_le Ω) (localCoverOpen_cover Ω) fun x ↦ ?_
    rw [(exists_glued_mollification ρ hρ (c • T)).choose_spec.1 x, RingHom.id_apply, map_smul,
      (exists_glued_mollification ρ hρ T).choose_spec.1 x, mollifyCutoff_smul, map_smul]

/-- Every distribution `T : 𝓓'(Ω, ℝ)` is weakly associated with its Colombeau embedding
`embedDist ρ hρ T`. -/
theorem embedDist_isSmoothWeakAssociated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (ρ : 𝓓((⊤ : Opens E), ℝ)) (hρ : ∫ x, ρ x ∂μ = 1) (T : 𝓓'(Ω, ℝ)) :
    IsSmoothWeakAssociated μ (embedDist ρ hρ T) T :=
  (exists_glued_mollification ρ hρ T).choose_spec.2

/-- The canonical distributional embedding
`embedDist ρ hρ : 𝓓'(Ω, ℝ) →ₗ[ℝ] SpecialColombeau ℝ Ω ℝ` is injective. -/
theorem embedDist_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (ρ : 𝓓((⊤ : Opens E), ℝ)) (hρ : ∫ x, ρ x ∂μ = 1) :
    Function.Injective (embedDist (Ω := Ω) ρ hρ) := by
  intro T₁ T₂ h
  have h1 := embedDist_isSmoothWeakAssociated ρ hρ T₁
  rw [h] at h1
  exact h1.unique μ (embedDist_isSmoothWeakAssociated ρ hρ T₂)

end DistributionalEmbedding

end Colombeau

end
