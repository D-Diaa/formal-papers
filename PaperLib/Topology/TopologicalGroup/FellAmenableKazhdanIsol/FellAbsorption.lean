/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Action.FellWeakContainmentDual.MatrixCoeffContainment
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Fell's Absorption Principle and Weak Containment in the Left-Regular Representation

For a locally compact Hausdorff topological group $G$ with left Haar measure $\mu$ (inner regular
on sets of finite measure) and any strongly continuous unitary representation $\pi$ of $G$ on a
complex Hilbert space $H$, Fell's absorption principle establishes a unitary equivalence
$$
  \pi \otimes \lambda_G \;\cong\; 1_H \otimes \lambda_G,
$$
where $\lambda_G = \mu.\mathrm{leftRegular}\;\mathbb{C}\;\mathbb{C}\;2$ is the left-regular
representation on $L^2(G, \mu)$ and $1_H$ is the trivial representation on $H$.

The intertwining unitary operator $W$ on $H \widehat{\otimes} L^2(G, \mu)$ is constructed without
separability or vector-valued measurability assumptions as the strong Cauchy limit of finite Borel
partition approximants $v \otimes f \mapsto \sum_j \pi(x_j^{-1})v \otimes (1_{E_j} f)$ on compactly
supported $L^2$-functions.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* None (operates on `MeasureTheory.Measure.leftRegular`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.tensorRep`, and
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.WeaklyContained`).

## Main results

* `PaperLib.RepresentationTheory.FellUnitaryDualTop.isUnitary_leftRegular`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.isStronglyContinuousRep_leftRegular`: unitarity
  and strong continuity of the left-regular representation `μ.leftRegular ℂ ℂ 2`.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.fellAbsorption_unitarilyEquiv`: Fell's
  absorption principle `π ⊗ λ_G ≅ 1_H ⊗ λ_G`.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_trivial_tensorRep`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_trivial_tensor_leftRegular`:
  weak containment of trivial amplifications `1_H ⊗ σ ≺ σ` and `1_H ⊗ λ_G ≺ λ_G`.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_tensorRep_leftRegular` and
  `weaklyContained_leftRegular_of_trivialWeaklyInRegular` (in the same namespace): weak containment
  of `π ⊗ λ_G` in `λ_G`, and of every strongly continuous unitary `π` when `1_G ≺ λ_G`.
* `isUnitarilyEquivRep_tensorRep_leftRegular_hilbertSum` (in
  `PaperLib.RepresentationTheory.FellUnitaryDualTop`): multiplicity form identifying `π ⊗ λ_G` with
  a finite Hilbert direct sum of copies of `λ_G`.

## References

* B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, New Mathematical
  Monographs 11, Cambridge University Press, 2008, Appendix F.
* J. M. G. Fell, *Weak containment and induced representations of groups*, Canad. J. Math. **14**
  (1962), 237--268.
* J. Dixmier, *C\*-Algebras*, North-Holland, 1977, Chapter 18.

## Tags

Fell absorption, left-regular representation, weak containment, unitary equivalence, Hilbert tensor
product
-/

public section

universe u

open Filter MeasureTheory Set Topology
open RepresentationTheory.FellUnitaryDualTop
open scoped ENNReal InnerProductSpace TensorProduct

namespace PaperLib.RepresentationTheory.FellUnitaryDualTop

/-! ### Left-regular representation compatibility -/

section LeftRegularCompat

/-- The left-regular representation on $L^2(G, \mu)$ is unitary for any left-invariant measure. -/
theorem isUnitary_leftRegular {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] :
    (μ.leftRegular ℂ ℂ 2).IsUnitary :=
  μ.isUnitary_leftRegular

/-- The left-regular representation on $L^2(G, \mu)$ is strongly continuous for any left Haar
measure that is inner regular on sets of finite measure. -/
theorem isStronglyContinuousRep_leftRegular {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] :
    IsStronglyContinuousRep (μ.leftRegular ℂ ℂ 2) := by
  rw [isStronglyContinuousRep_iff]
  intro f
  exact μ.continuous_leftRegular_apply 2 (by norm_num) f

end LeftRegularCompat

/-! ### Indicator restrictions on $L^2(G, \mu)$ and compactly supported functions -/

section RestrictLp

private lemma eq_of_norm_sub_le_mul {E : Type*} [NormedAddCommGroup E] {x y : E}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ δ : ℝ, 0 < δ → ‖x - y‖ ≤ δ * C) : x = y := by
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  have h1 := h (ε / (C + 1)) (by positivity)
  have h2 : ε / (C + 1) * C ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  linarith

private lemma norm_sub_le_three {E : Type*} [NormedAddCommGroup E] (x y z : E) :
    ‖x - y - z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
  (norm_sub_le (x - y) z).trans (by linarith [norm_sub_le x y])

private lemma norm_sub_le_four {E : Type*} [NormedAddCommGroup E] (a b c d e : E) :
    ‖a - e‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ + ‖d - e‖ := by
  have h1 : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by simpa using norm_add_le (a - b) (b - c)
  have h2 : ‖c - e‖ ≤ ‖c - d‖ + ‖d - e‖ := by simpa using norm_add_le (c - d) (d - e)
  have h3 : ‖a - e‖ ≤ ‖a - c‖ + ‖c - e‖ := by simpa using norm_add_le (a - c) (c - e)
  linarith

private lemma coeFn_finset_sum_lp {G : Type u} [MeasurableSpace G] (μ : Measure G)
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℂ 2 μ) :
    (↑(∑ i ∈ s, f i) : G → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : G → ℂ) x := by
  classical
  refine Finset.induction_on s ?_ ?_
  · filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx; exact hx
  · intro a t ha ih
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ t, f i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

section RestrictLpCore

variable {G : Type u} [MeasurableSpace G] (μ : Measure G)

private noncomputable def restrictLp (E : Set G) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ := by
  classical
  exact if hE : MeasurableSet E then
    ((Lp.memLp f).indicator hE.nullMeasurableSet).toLp (E.indicator f)
  else 0

private lemma coeFn_restrictLp {E : Set G} (hE : MeasurableSet E) (f : Lp ℂ 2 μ) :
    (restrictLp μ E f : G → ℂ) =ᵐ[μ] E.indicator f := by
  dsimp only [restrictLp]; split_ifs; exact MemLp.coeFn_toLp _

private lemma restrictLp_add {E : Set G} (hE : MeasurableSet E) (f g : Lp ℂ 2 μ) :
    restrictLp μ E (f + g) = restrictLp μ E f + restrictLp μ E g := by
  apply Lp.ext
  filter_upwards [coeFn_restrictLp μ hE (f + g), coeFn_restrictLp μ hE f,
    coeFn_restrictLp μ hE g, Lp.coeFn_add f g,
    Lp.coeFn_add (restrictLp μ E f) (restrictLp μ E g)] with x hfg hf hg hadd1 hadd2
  rw [hfg, hadd2]
  change E.indicator (↑(f + g)) x = (restrictLp μ E f : G → ℂ) x + (restrictLp μ E g : G → ℂ) x
  rw [hf, hg]
  by_cases hmem : x ∈ E
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hadd1]; rfl
  · simp [hmem]

private lemma restrictLp_smul {E : Set G} (hE : MeasurableSet E) (c : ℂ) (f : Lp ℂ 2 μ) :
    restrictLp μ E (c • f) = c • restrictLp μ E f := by
  apply Lp.ext
  filter_upwards [coeFn_restrictLp μ hE (c • f), coeFn_restrictLp μ hE f,
    Lp.coeFn_smul c f, Lp.coeFn_smul c (restrictLp μ E f)] with x hcf hf hsm1 hsm2
  rw [hcf, hsm2]
  change E.indicator (↑(c • f)) x = c • (restrictLp μ E f : G → ℂ) x
  rw [hf]
  by_cases hmem : x ∈ E
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hsm1]; rfl
  · simp [hmem]

private lemma restrictLp_empty (f : Lp ℂ 2 μ) : restrictLp μ ∅ f = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_restrictLp μ MeasurableSet.empty f, Lp.coeFn_zero ℂ 2 μ] with x hx h0
  rw [hx, h0]; simp

private lemma restrictLp_restrictLp {E₁ E₂ : Set G} (hE₁ : MeasurableSet E₁)
    (hE₂ : MeasurableSet E₂) (f : Lp ℂ 2 μ) :
    restrictLp μ E₁ (restrictLp μ E₂ f) = restrictLp μ (E₁ ∩ E₂) f := by
  apply Lp.ext
  filter_upwards [coeFn_restrictLp μ hE₁ (restrictLp μ E₂ f), coeFn_restrictLp μ hE₂ f,
    coeFn_restrictLp μ (hE₁.inter hE₂) f] with x h12 h2 hinter
  rw [h12, hinter]; by_cases h1 : x ∈ E₁ <;> by_cases h2' : x ∈ E₂ <;> simp [h1, h2', h2]

private lemma restrictLp_eq_of_subset {E₁ E₂ : Set G} (hE₁ : MeasurableSet E₁)
    (hE₂ : MeasurableSet E₂) (hsub : E₁ ⊆ E₂) {f : Lp ℂ 2 μ} (hf : restrictLp μ E₁ f = f) :
    restrictLp μ E₂ f = f := by
  rw [← hf, restrictLp_restrictLp μ hE₂ hE₁, Set.inter_eq_right.mpr hsub, hf]

private lemma norm_restrictLp_le {E : Set G} (hE : MeasurableSet E) (f : Lp ℂ 2 μ) :
    ‖restrictLp μ E f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
  calc
    eLpNorm (restrictLp μ E f) 2 μ = eLpNorm (E.indicator f) 2 μ :=
      eLpNorm_congr_ae (coeFn_restrictLp μ hE f)
    _ ≤ eLpNorm f 2 μ := eLpNorm_mono ((Lp.aestronglyMeasurable f).indicator hE) fun x ↦ by
      by_cases hx : x ∈ E <;> simp [hx]

private lemma inner_restrictLp_disjoint {E₁ E₂ : Set G} (hE₁ : MeasurableSet E₁)
    (hE₂ : MeasurableSet E₂) (hdisj : Disjoint E₁ E₂) (f g : Lp ℂ 2 μ) :
    ⟪restrictLp μ E₁ f, restrictLp μ E₂ g⟫_ℂ = 0 := by
  rw [L2.inner_def]
  have hzero : (fun x ↦ ⟪(restrictLp μ E₁ f : G → ℂ) x, (restrictLp μ E₂ g : G → ℂ) x⟫_ℂ) =ᵐ[μ]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [coeFn_restrictLp μ hE₁ f, coeFn_restrictLp μ hE₂ g] with x h1 h2
    rw [h1, h2]
    by_cases hx : x ∈ E₁
    · simp [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hx)]
    · simp [Set.indicator_of_notMem hx]
  rw [integral_congr_ae hzero, integral_zero]

private lemma sum_restrictLp {ι : Type*} [Fintype ι] (E : ι → Set G)
    (hE : ∀ j, MeasurableSet (E j)) (hdisj : Pairwise fun i j ↦ Disjoint (E i) (E j))
    (f : Lp ℂ 2 μ) : ∑ j : ι, restrictLp μ (E j) f = restrictLp μ (⋃ j, E j) f := by
  apply Lp.ext
  have hsum_ae : (↑(∑ j : ι, restrictLp μ (E j) f) : G → ℂ) =ᵐ[μ]
      fun x ↦ ∑ j : ι, (E j).indicator f x := by
    have h1 := coeFn_finset_sum_lp μ (Finset.univ : Finset ι) (fun j ↦ restrictLp μ (E j) f)
    have h2 : ∀ᵐ x ∂μ, ∀ j : ι, (restrictLp μ (E j) f : G → ℂ) x = (E j).indicator f x :=
      ae_all_iff.mpr fun j ↦ coeFn_restrictLp μ (hE j) f
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1]; exact Finset.sum_congr rfl fun j _ ↦ hx2 j
  filter_upwards [hsum_ae, coeFn_restrictLp μ (MeasurableSet.iUnion hE) f] with x h1 h2
  rw [h1, h2]
  by_cases hx : x ∈ ⋃ j, E j
  · rw [Set.indicator_of_mem hx]
    rcases Set.mem_iUnion.mp hx with ⟨j₀, hj₀⟩
    rw [Finset.sum_eq_single j₀]
    · exact Set.indicator_of_mem hj₀ _
    · intro j _ hne; exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hne.symm) hj₀) _
    · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
  · rw [Set.indicator_of_notMem hx]
    exact Finset.sum_eq_zero fun j _ ↦
      Set.indicator_of_notMem (fun hmem ↦ hx (Set.mem_iUnion.mpr ⟨j, hmem⟩)) _

end RestrictLpCore

private lemma leftRegular_restrictLp {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (g : G) {E : Set G}
    (hE : MeasurableSet E) (f : Lp ℂ 2 μ) :
    μ.leftRegular ℂ ℂ 2 g (restrictLp μ E f) =
      restrictLp μ ((g⁻¹ * ·) ⁻¹' E) (μ.leftRegular ℂ ℂ 2 g f) := by
  apply Lp.ext
  have h1 := μ.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) (p := 2) g (restrictLp μ E f)
  have h2 := μ.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) (p := 2) g f
  have h3 := coeFn_restrictLp μ (hE.preimage (measurable_const_mul g⁻¹)) (μ.leftRegular ℂ ℂ 2 g f)
  have h4 : (fun x ↦ (restrictLp μ E f : G → ℂ) (g⁻¹ * x)) =ᵐ[μ] fun x ↦ E.indicator f (g⁻¹ * x) :=
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (coeFn_restrictLp μ hE f)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  rw [hx1, hx4, hx3]
  by_cases hmem : g⁻¹ * x ∈ E
  · have hmem' : x ∈ (g⁻¹ * ·) ⁻¹' E := hmem
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', hx2]
  · have hmem' : x ∉ (g⁻¹ * ·) ⁻¹' E := hmem
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']

private noncomputable def compactlySupportedLp {G : Type u} [TopologicalSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {f | ∃ K : Set G, IsCompact K ∧ restrictLp μ K f = f}
  zero_mem' := ⟨∅, isCompact_empty, restrictLp_empty μ 0⟩
  add_mem' := by
    rintro f g ⟨K₁, hK₁, hf⟩ ⟨K₂, hK₂, hg⟩
    refine ⟨K₁ ∪ K₂, hK₁.union hK₂, ?_⟩
    rw [restrictLp_add μ (hK₁.union hK₂).isClosed.measurableSet,
      restrictLp_eq_of_subset μ hK₁.isClosed.measurableSet
        (hK₁.union hK₂).isClosed.measurableSet Set.subset_union_left hf,
      restrictLp_eq_of_subset μ hK₂.isClosed.measurableSet
        (hK₁.union hK₂).isClosed.measurableSet Set.subset_union_right hg]
  smul_mem' := fun c f ⟨K, hK, hf⟩ ↦ ⟨K, hK, by rw [restrictLp_smul μ hK.isClosed.measurableSet,
    hf]⟩

private lemma dense_compactlySupportedLp {G : Type u} [TopologicalSpace G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] :
    Dense (compactlySupportedLp μ : Set (Lp ℂ 2 μ)) := by
  refine (CompactlySupportedContinuousMap.denseRange_toLp (X := G) (E := ℂ) (by norm_num) μ ℂ).mono
    ?_
  rintro _ ⟨f, rfl⟩
  refine ⟨tsupport f, f.hasCompactSupport, ?_⟩
  apply Lp.ext
  have h1 := coeFn_restrictLp μ f.hasCompactSupport.isClosed.measurableSet
    (CompactlySupportedContinuousMap.toLp 2 μ ℂ f)
  have h2 := CompactlySupportedContinuousMap.coeFn_toLp (p := 2) (μ := μ) ℂ f
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]
  by_cases hx : x ∈ tsupport f
  · rw [Set.indicator_of_mem hx, hx2]
  · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]

end RestrictLp

/-! ### Finite Borel partitions and strongly continuous unitary multiplication operators -/

section MulOp

private structure CompactPartition (G : Type u) [MeasurableSpace G] (K : Set G) where
  card : ℕ
  sets : Fin card → Set G
  pts : Fin card → G
  measurable : ∀ j, MeasurableSet (sets j)
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (sets i) (sets j)
  iUnion_eq : (⋃ j, sets j) = K

private lemma exists_compactPartition {G : Type u} [TopologicalSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {H : Type*} [NormedAddCommGroup H]
    {K : Set G} (hK : IsCompact K) {r : ℕ} (F : Fin r → G → H)
    (hF : ∀ i, Continuous (F i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : CompactPartition G K,
      ∀ (j : Fin P.card) (y : G), y ∈ P.sets j → ∀ i : Fin r, ‖F i y - F i (P.pts j)‖ < δ := by
  classical
  let V : G → Set G := fun x ↦ ⋂ i : Fin r, (F i) ⁻¹' Metric.ball (F i x) δ
  have hV_open : ∀ x, IsOpen (V x) := fun x ↦
    isOpen_iInter_of_finite fun i ↦ Metric.isOpen_ball.preimage (hF i)
  have hcov : K ⊆ ⋃ x ∈ K, V x := fun x hx ↦
    Set.mem_biUnion hx (Set.mem_iInter.mpr fun i ↦ by simp [Metric.mem_ball, hδ])
  obtain ⟨s, _, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image (fun x _ ↦ hV_open x) hcov
  let sf : Finset G := hs_fin.toFinset
  let e : Fin (Fintype.card sf) ≃ sf := (Fintype.equivFin sf).symm
  let pts : Fin (Fintype.card sf) → G := fun j ↦ (e j : G)
  let U : Fin (Fintype.card sf) → Set G := fun j ↦ V (pts j)
  let sets : Fin (Fintype.card sf) → Set G := fun j ↦
    (K ∩ U j) \ ⋃ (i : Fin (Fintype.card sf)) (_ : i < j), U i
  have hsets_meas : ∀ j, MeasurableSet (sets j) := fun j ↦
    (hK.isClosed.measurableSet.inter (hV_open (pts j)).measurableSet).diff
      (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ (hV_open (pts i)).measurableSet)
  have hsets_disj : Pairwise fun i j ↦ Disjoint (sets i) (sets j) := fun i j hne ↦ by
    change Disjoint (sets i) (sets j); rw [Set.disjoint_left]; intro y hyi hyj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hyj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hyi.1.2⟩⟩)
    · exact hyi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hgt, hyj.1.2⟩⟩)
  have hsets_union : (⋃ j, sets j) = K := by
    apply Set.Subset.antisymm
      (Set.iUnion_subset fun j ↦ Set.sdiff_subset.trans Set.inter_subset_left)
    intro y hyK
    have hyU : ∃ j : Fin (Fintype.card sf), y ∈ U j := by
      obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs_cov hyK)
      exact ⟨e.symm ⟨x, hs_fin.mem_toFinset.mpr hxs⟩, by simpa [U, pts] using hyx⟩
    let t : Finset (Fin (Fintype.card sf)) := Finset.univ.filter fun j ↦ y ∈ U j
    have ht : t.Nonempty := by
      rcases hyU with ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    refine Set.mem_iUnion.mpr ⟨t.min' ht, ⟨hyK, (Finset.mem_filter.mp (t.min'_mem ht)).2⟩, ?_⟩
    intro hmem; rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨hlt, hyi⟩
    exact absurd (t.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyi⟩)) (not_le.mpr hlt)
  exact ⟨⟨Fintype.card sf, sets, pts, hsets_meas, hsets_disj, hsets_union⟩, fun j y hy i ↦ by
    simpa [Metric.mem_ball, dist_eq_norm] using Set.mem_iInter.mp hy.1.2 i⟩

private lemma norm_sum_sq_of_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι] (z : ι → E)
    (horth : ∀ i j : ι, i ≠ j → ⟪z i, z j⟫_ℂ = 0) :
    ‖∑ j : ι, z j‖ ^ 2 = ∑ j : ι, ‖z j‖ ^ 2 := by
  have hin : ⟪∑ i : ι, z i, ∑ j : ι, z j⟫_ℂ = ∑ j : ι, ⟪z j, z j⟫_ℂ := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · intro j _ hne; exact horth i j hne.symm
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  have hre := congrArg (RCLike.re (K := ℂ)) hin
  rw [inner_self_eq_norm_sq, map_sum] at hre
  exact hre.trans (Finset.sum_congr rfl fun j _ ↦ inner_self_eq_norm_sq (z j))

private lemma norm_sum_tmul_restrictLp_le {G : Type u} [MeasurableSpace G] (μ : Measure G)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*} [Fintype ι]
    (E : ι → Set G) (hE : ∀ j, MeasurableSet (E j))
    (hdisj : Pairwise fun i j ↦ Disjoint (E i) (E j)) (u : ι → H) (f : Lp ℂ 2 μ)
    {C : ℝ} (hC : 0 ≤ C) (hu : ∀ j, (E j).Nonempty → ‖u j‖ ≤ C) :
    ‖∑ j : ι, HilbertTensor.tmul ℂ (u j) (restrictLp μ (E j) f)‖ ≤ C * ‖f‖ := by
  let z : ι → HilbertTensor ℂ H (Lp ℂ 2 μ) :=
    fun j ↦ HilbertTensor.tmul ℂ (u j) (restrictLp μ (E j) f)
  have hnorm_z := norm_sum_sq_of_orthogonal z fun i j hne ↦ by
    simp only [z, HilbertTensor.inner_tmul,
      inner_restrictLp_disjoint μ (hE i) (hE j) (hdisj hne), mul_zero]
  have hnorm_r := norm_sum_sq_of_orthogonal (fun j ↦ restrictLp μ (E j) f) fun i j hne ↦
    inner_restrictLp_disjoint μ (hE i) (hE j) (hdisj hne) f f
  have hsq : ‖∑ j : ι, z j‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := calc
    ‖∑ j : ι, z j‖ ^ 2 = ∑ j : ι, ‖u j‖ ^ 2 * ‖restrictLp μ (E j) f‖ ^ 2 := by
      rw [hnorm_z]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [z, HilbertTensor.norm_tmul, mul_pow]
    _ ≤ ∑ j : ι, C ^ 2 * ‖restrictLp μ (E j) f‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
      by_cases hne : (E j).Nonempty
      · exact mul_le_mul_of_nonneg_right
          (sq_le_sq' (by linarith [norm_nonneg (u j)]) (hu j hne)) (sq_nonneg _)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, restrictLp_empty]; simp
    _ = C ^ 2 * ‖restrictLp μ (⋃ j, E j) f‖ ^ 2 := by
      rw [← Finset.mul_sum, ← hnorm_r, sum_restrictLp μ E hE hdisj f]
    _ ≤ C ^ 2 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg (restrictLp μ (⋃ j, E j) f), norm_nonneg f])
        (norm_restrictLp_le μ (MeasurableSet.iUnion hE) f)) (sq_nonneg C)
    _ = (C * ‖f‖) ^ 2 := by ring
  nlinarith [norm_nonneg (∑ j : ι, z j), mul_nonneg hC (norm_nonneg f)]

private noncomputable def partApprox {G : Type u} [MeasurableSpace G] (μ : Measure G)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G → H ≃ₗᵢ[ℂ] H) {K : Set G} (P : CompactPartition G K) (v : H) (f : Lp ℂ 2 μ) :
    HilbertTensor ℂ H (Lp ℂ 2 μ) :=
  ∑ j : Fin P.card, HilbertTensor.tmul ℂ (U (P.pts j) v) (restrictLp μ (P.sets j) f)

section CompactLimit

variable {G : Type u} [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma restrictLp_refine_right {K : Set G} (hK : IsCompact K) (Q : CompactPartition G K)
    {E : Set G} (hE : MeasurableSet E) {f : Lp ℂ 2 μ} (hf : restrictLp μ K f = f) :
    restrictLp μ E f = ∑ l : Fin Q.card, restrictLp μ (E ∩ Q.sets l) f := by
  have hdisj : Pairwise fun l₁ l₂ : Fin Q.card ↦ Disjoint (E ∩ Q.sets l₁) (E ∩ Q.sets l₂) :=
    fun _ _ hne ↦ (Q.pairwiseDisjoint hne).mono Set.inter_subset_right Set.inter_subset_right
  rw [sum_restrictLp μ _ (fun l ↦ hE.inter (Q.measurable l)) hdisj f, ← Set.inter_iUnion,
    Q.iUnion_eq, ← restrictLp_restrictLp μ hE hK.isClosed.measurableSet, hf]

private lemma norm_partApprox_sub_le (U : G → H ≃ₗᵢ[ℂ] H) {K₁ K₂ : Set G}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) {f : Lp ℂ 2 μ} (hf₁ : restrictLp μ K₁ f = f)
    (hf₂ : restrictLp μ K₂ f = f) (P : CompactPartition G K₁) (Q : CompactPartition G K₂)
    (v : H) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hP : ∀ j, ∀ y ∈ P.sets j, ‖U y v - U (P.pts j) v‖ ≤ δ₁)
    (hQ : ∀ l, ∀ y ∈ Q.sets l, ‖U y v - U (Q.pts l) v‖ ≤ δ₂) :
    ‖partApprox μ U P v f - partApprox μ U Q v f‖ ≤ (δ₁ + δ₂) * ‖f‖ := by
  have hP_sum : partApprox μ U P v f =
      ∑ p : Fin P.card × Fin Q.card, HilbertTensor.tmul ℂ (U (P.pts p.1) v)
        (restrictLp μ (P.sets p.1 ∩ Q.sets p.2) f) := by
    rw [partApprox, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [restrictLp_refine_right μ hK₂ Q (P.measurable j) hf₂]
    simp only [← HilbertTensor.tmulRight_apply, map_sum]
  have hQ_sum : partApprox μ U Q v f =
      ∑ p : Fin P.card × Fin Q.card, HilbertTensor.tmul ℂ (U (Q.pts p.2) v)
        (restrictLp μ (P.sets p.1 ∩ Q.sets p.2) f) := by
    rw [partApprox, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [restrictLp_refine_right μ hK₁ P (Q.measurable l) hf₁]
    simp_rw [Set.inter_comm (Q.sets l), ← HilbertTensor.tmulRight_apply, map_sum]
  rw [show partApprox μ U P v f - partApprox μ U Q v f =
      ∑ p : Fin P.card × Fin Q.card, HilbertTensor.tmul ℂ (U (P.pts p.1) v - U (Q.pts p.2) v)
        (restrictLp μ (P.sets p.1 ∩ Q.sets p.2) f) by
    rw [hP_sum, hQ_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by simp only [← HilbertTensor.tmulLeft_apply, map_sub]]
  have hdisj : Pairwise fun p₁ p₂ : Fin P.card × Fin Q.card ↦
      Disjoint (P.sets p₁.1 ∩ Q.sets p₁.2) (P.sets p₂.1 ∩ Q.sets p₂.2) := fun p₁ p₂ hne ↦ by
    by_cases h1 : p₁.1 = p₂.1
    · exact (Q.pairwiseDisjoint fun h2 ↦ hne (Prod.ext h1 h2)).mono
        Set.inter_subset_right Set.inter_subset_right
    · exact (P.pairwiseDisjoint h1).mono Set.inter_subset_left Set.inter_subset_left
  refine norm_sum_tmul_restrictLp_le μ _
    (fun p : Fin P.card × Fin Q.card ↦ (P.measurable p.1).inter (Q.measurable p.2))
    hdisj _ f (add_nonneg hδ₁ hδ₂) fun p ⟨z, hz1, hz2⟩ ↦ ?_
  calc
    ‖U (P.pts p.1) v - U (Q.pts p.2) v‖
        = ‖(U (P.pts p.1) v - U z v) + (U z v - U (Q.pts p.2) v)‖ := by abel_nf
    _ ≤ ‖U z v - U (P.pts p.1) v‖ + ‖U z v - U (Q.pts p.2) v‖ := by
      rw [← norm_sub_rev (U (P.pts p.1) v)]; exact norm_add_le _ _
    _ ≤ δ₁ + δ₂ := add_le_add (hP p.1 z hz1) (hQ p.2 z hz2)

omit [TopologicalSpace G] [T2Space G] [BorelSpace G] in
private lemma inner_partApprox (U : G → H ≃ₗᵢ[ℂ] H) {K : Set G} (P : CompactPartition G K)
    (v₁ v₂ : H) {f₁ f₂ : Lp ℂ 2 μ} (hf₁ : restrictLp μ K f₁ = f₁) (hf₂ : restrictLp μ K f₂ = f₂) :
    ⟪partApprox μ U P v₁ f₁, partApprox μ U P v₂ f₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ * ⟪f₁, f₂⟫_ℂ := by
  have hsum : ⟪partApprox μ U P v₁ f₁, partApprox μ U P v₂ f₂⟫_ℂ =
      ∑ j : Fin P.card, ⟪v₁, v₂⟫_ℂ *
        ⟪restrictLp μ (P.sets j) f₁, restrictLp μ (P.sets j) f₂⟫_ℂ := by
    rw [partApprox, partApprox, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [HilbertTensor.inner_tmul, (U (P.pts j)).inner_map_map]
    · intro l _ hne
      rw [HilbertTensor.inner_tmul,
        inner_restrictLp_disjoint μ (P.measurable j) (P.measurable l)
          (P.pairwiseDisjoint hne.symm), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ j)).elim
  rw [hsum, ← Finset.mul_sum]; congr 1
  have hinner_r : ∑ j : Fin P.card, ⟪restrictLp μ (P.sets j) f₁, restrictLp μ (P.sets j) f₂⟫_ℂ =
      ⟪∑ j : Fin P.card, restrictLp μ (P.sets j) f₁,
        ∑ l : Fin P.card, restrictLp μ (P.sets l) f₂⟫_ℂ := by
    symm; rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · intro l _ hne
      exact inner_restrictLp_disjoint μ (P.measurable j) (P.measurable l)
        (P.pairwiseDisjoint hne.symm) f₁ f₂
    · intro hnot; exact (hnot (Finset.mem_univ j)).elim
  rw [hinner_r, sum_restrictLp μ P.sets P.measurable P.pairwiseDisjoint f₁,
    sum_restrictLp μ P.sets P.measurable P.pairwiseDisjoint f₂, P.iUnion_eq, hf₁, hf₂]

private lemma exists_mulOpCompact (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) (v : H) (f : compactlySupportedLp μ) :
    ∃ w : HilbertTensor ℂ H (Lp ℂ 2 μ),
      ∀ (K : Set G) (_ : IsCompact K), restrictLp μ K f.1 = f.1 →
        ∀ (δ : ℝ), 0 ≤ δ → ∀ (P : CompactPartition G K),
          (∀ j, ∀ y ∈ P.sets j, ‖U y v - U (P.pts j) v‖ ≤ δ) →
          ‖w - partApprox μ U P v f.1‖ ≤ δ * ‖f.1‖ := by
  rcases f.2 with ⟨K₀, hK₀, hf₀⟩
  have hpart : ∀ n : ℕ, ∃ P : CompactPartition G K₀,
      ∀ (j : Fin P.card) (y : G), y ∈ P.sets j → ‖U y v - U (P.pts j) v‖ ≤ ((n : ℝ) + 1)⁻¹ :=
    fun n ↦ by
      obtain ⟨P, hP⟩ := exists_compactPartition hK₀ (fun (_ : Fin 1) g ↦ U g v)
        (fun _ ↦ hU v) (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
      exact ⟨P, fun j y hy ↦ (hP j y hy 0).le⟩
  choose P hP using hpart
  let seq : ℕ → HilbertTensor ℂ H (Lp ℂ 2 μ) := fun n ↦ partApprox μ U (P n) v f.1
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (‖f.1‖ + 1) / ε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    have hbd : ∀ k : ℕ, N ≤ k → ((k : ℝ) + 1)⁻¹ < ε / (2 * (‖f.1‖ + 1)) := fun k hk ↦ by
      have h1 : 2 * (‖f.1‖ + 1) / ε < (k : ℝ) + 1 := by
        have : (N : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith
      rw [inv_lt_comm₀ (by positivity) (by positivity)]
      simpa [div_eq_mul_inv, mul_comm] using h1
    have hsum : ((m : ℝ) + 1)⁻¹ + ((n : ℝ) + 1)⁻¹ < ε / (‖f.1‖ + 1) := by
      have : ε / (2 * (‖f.1‖ + 1)) + ε / (2 * (‖f.1‖ + 1)) = ε / (‖f.1‖ + 1) := by field_simp; ring
      linarith [hbd m hm, hbd n hn]
    calc
      ‖seq m - seq n‖ ≤ (((m : ℝ) + 1)⁻¹ + ((n : ℝ) + 1)⁻¹) * ‖f.1‖ :=
        norm_partApprox_sub_le μ U hK₀ hK₀ hf₀ hf₀ (P m) (P n) v
          (by positivity) (by positivity) (hP m) (hP n)
      _ ≤ (ε / (‖f.1‖ + 1)) * ‖f.1‖ := mul_le_mul_of_nonneg_right hsum.le (norm_nonneg _)
      _ < (ε / (‖f.1‖ + 1)) * (‖f.1‖ + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨w, fun K hK hf δ hδ Q hQ ↦ ?_⟩
  have htend_rhs : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ + δ) * ‖f.1‖) atTop
      (𝓝 ((0 + δ) * ‖f.1‖)) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp).add tendsto_const_nhds).mul
      tendsto_const_nhds
  rw [zero_add] at htend_rhs
  exact le_of_tendsto_of_tendsto (hw.sub tendsto_const_nhds).norm htend_rhs
    (Eventually.of_forall fun n ↦
      norm_partApprox_sub_le μ U hK₀ hK hf₀ hf (P n) Q v (by positivity) hδ (hP n) hQ)

private noncomputable def mulOpCompact (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) (v : H) (f : compactlySupportedLp μ) :
    HilbertTensor ℂ H (Lp ℂ 2 μ) :=
  (exists_mulOpCompact μ U hU v f).choose

private lemma norm_mulOpCompact_sub_partApprox_le (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) (v : H) (f : compactlySupportedLp μ)
    {K : Set G} (hK : IsCompact K) (hf : restrictLp μ K f.1 = f.1) {δ : ℝ} (hδ : 0 ≤ δ)
    (P : CompactPartition G K) (hP : ∀ j, ∀ y ∈ P.sets j, ‖U y v - U (P.pts j) v‖ ≤ δ) :
    ‖mulOpCompact μ U hU v f - partApprox μ U P v f.1‖ ≤ δ * ‖f.1‖ :=
  (exists_mulOpCompact μ U hU v f).choose_spec K hK hf δ hδ P hP

private lemma mulOpCompact_add_left (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) (v₁ v₂ : H) (f : compactlySupportedLp μ) :
    mulOpCompact μ U hU (v₁ + v₂) f = mulOpCompact μ U hU v₁ f + mulOpCompact μ U hU v₂ f := by
  rcases f.2 with ⟨K, hK, hf⟩
  refine eq_of_norm_sub_le_mul (C := 3 * ‖f.1‖) (by positivity) fun δ hδ ↦ ?_
  obtain ⟨P, hP⟩ := exists_compactPartition hK
    ![fun g ↦ U g (v₁ + v₂), fun g ↦ U g v₁, fun g ↦ U g v₂]
    (fun i ↦ by fin_cases i <;> exact hU _) hδ
  have h0 := norm_mulOpCompact_sub_partApprox_le μ U hU (v₁ + v₂) f hK hf hδ.le P
    (fun j y hy ↦ (hP j y hy 0).le)
  have h1 := norm_mulOpCompact_sub_partApprox_le μ U hU v₁ f hK hf hδ.le P
    (fun j y hy ↦ (hP j y hy 1).le)
  have h2 := norm_mulOpCompact_sub_partApprox_le μ U hU v₂ f hK hf hδ.le P
    (fun j y hy ↦ (hP j y hy 2).le)
  have hp : partApprox μ U P (v₁ + v₂) f.1 = partApprox μ U P v₁ f.1 + partApprox μ U P v₂ f.1 := by
    simp only [partApprox, map_add, HilbertTensor.add_tmul, Finset.sum_add_distrib]
  let a := mulOpCompact μ U hU (v₁ + v₂) f - partApprox μ U P (v₁ + v₂) f.1
  let b := mulOpCompact μ U hU v₁ f - partApprox μ U P v₁ f.1
  let c := mulOpCompact μ U hU v₂ f - partApprox μ U P v₂ f.1
  rw [show mulOpCompact μ U hU (v₁ + v₂) f - (mulOpCompact μ U hU v₁ f + mulOpCompact μ U hU v₂ f)
    = a - b - c by dsimp [a, b, c]; rw [hp]; abel]
  linarith [norm_sub_le_three a b c]

private lemma mulOpCompact_smul_left (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) (c : ℂ) (v : H) (f : compactlySupportedLp μ) :
    mulOpCompact μ U hU (c • v) f = c • mulOpCompact μ U hU v f := by
  rcases f.2 with ⟨K, hK, hf⟩
  refine eq_of_norm_sub_le_mul (C := (1 + ‖c‖) * ‖f.1‖) (by positivity) fun δ hδ ↦ ?_
  obtain ⟨P, hP⟩ := exists_compactPartition hK ![fun g ↦ U g (c • v), fun g ↦ U g v]
    (fun i ↦ by fin_cases i <;> exact hU _) hδ
  have h0 := norm_mulOpCompact_sub_partApprox_le μ U hU (c • v) f hK hf hδ.le P
    (fun j y hy ↦ (hP j y hy 0).le)
  have h1 := norm_mulOpCompact_sub_partApprox_le μ U hU v f hK hf hδ.le P
    (fun j y hy ↦ (hP j y hy 1).le)
  have hp : partApprox μ U P (c • v) f.1 = c • partApprox μ U P v f.1 := by
    simp only [partApprox, map_smul, HilbertTensor.smul_tmul', Finset.smul_sum]
  let a := mulOpCompact μ U hU (c • v) f - partApprox μ U P (c • v) f.1
  let b := mulOpCompact μ U hU v f - partApprox μ U P v f.1
  rw [show mulOpCompact μ U hU (c • v) f - c • mulOpCompact μ U hU v f = a - c • b by
    dsimp [a, b]; rw [hp, smul_sub]; abel]
  have ht := (norm_sub_le a (c • b)).trans (by rw [norm_smul c b])
  have hc1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
  linarith

private lemma mulOpCompact_add_right (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) (v : H) (f₁ f₂ : compactlySupportedLp μ) :
    mulOpCompact μ U hU v (f₁ + f₂) = mulOpCompact μ U hU v f₁ + mulOpCompact μ U hU v f₂ := by
  rcases f₁.2 with ⟨K₁, hK₁, hf₁⟩; rcases f₂.2 with ⟨K₂, hK₂, hf₂⟩
  let K := K₁ ∪ K₂; have hK : IsCompact K := hK₁.union hK₂
  have hf₁' := restrictLp_eq_of_subset μ hK₁.isClosed.measurableSet hK.isClosed.measurableSet
    Set.subset_union_left hf₁
  have hf₂' := restrictLp_eq_of_subset μ hK₂.isClosed.measurableSet hK.isClosed.measurableSet
    Set.subset_union_right hf₂
  have hf12' : restrictLp μ K (f₁ + f₂).1 = (f₁ + f₂).1 := by
    change restrictLp μ K (f₁.1 + f₂.1) = f₁.1 + f₂.1
    rw [restrictLp_add μ hK.isClosed.measurableSet, hf₁', hf₂']
  refine eq_of_norm_sub_le_mul (C := ‖(f₁ + f₂).1‖ + ‖f₁.1‖ + ‖f₂.1‖) (by positivity) fun δ hδ ↦ ?_
  obtain ⟨P, hP⟩ := exists_compactPartition hK (fun (_ : Fin 1) g ↦ U g v) (fun _ ↦ hU v) hδ
  have h0 := norm_mulOpCompact_sub_partApprox_le μ U hU v (f₁ + f₂) hK hf12' hδ.le P
    (fun j y hy ↦ (hP j y hy 0).le)
  have h1 := norm_mulOpCompact_sub_partApprox_le μ U hU v f₁ hK hf₁' hδ.le P
    (fun j y hy ↦ (hP j y hy 0).le)
  have h2 := norm_mulOpCompact_sub_partApprox_le μ U hU v f₂ hK hf₂' hδ.le P
    (fun j y hy ↦ (hP j y hy 0).le)
  have hp : partApprox μ U P v (f₁ + f₂).1 = partApprox μ U P v f₁.1 + partApprox μ U P v f₂.1 := by
    change ∑ j, HilbertTensor.tmul ℂ (U (P.pts j) v) (restrictLp μ (P.sets j) (f₁.1 + f₂.1)) =
      (∑ j, HilbertTensor.tmul ℂ (U (P.pts j) v) (restrictLp μ (P.sets j) f₁.1)) +
      (∑ j, HilbertTensor.tmul ℂ (U (P.pts j) v) (restrictLp μ (P.sets j) f₂.1))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [restrictLp_add μ (P.measurable j),
      HilbertTensor.tmul_add]
  let a := mulOpCompact μ U hU v (f₁ + f₂) - partApprox μ U P v (f₁ + f₂).1
  let b := mulOpCompact μ U hU v f₁ - partApprox μ U P v f₁.1
  let c := mulOpCompact μ U hU v f₂ - partApprox μ U P v f₂.1
  rw [show mulOpCompact μ U hU v (f₁ + f₂) - (mulOpCompact μ U hU v f₁ + mulOpCompact μ U hU v f₂)
    = a - b - c by dsimp only [a, b, c]; rw [hp]; abel]
  linarith [norm_sub_le_three a b c]

private lemma mulOpCompact_smul_right (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) (v : H) (c : ℂ) (f : compactlySupportedLp μ) :
    mulOpCompact μ U hU v (c • f) = c • mulOpCompact μ U hU v f := by
  rcases f.2 with ⟨K, hK, hf⟩
  have hcf : restrictLp μ K (c • f).1 = (c • f).1 := by
    change restrictLp μ K (c • f.1) = c • f.1; rw [restrictLp_smul μ hK.isClosed.measurableSet, hf]
  refine eq_of_norm_sub_le_mul (C := ‖(c • f).1‖ + ‖c‖ * ‖f.1‖) (by positivity) fun δ hδ ↦ ?_
  obtain ⟨P, hP⟩ := exists_compactPartition hK (fun (_ : Fin 1) g ↦ U g v) (fun _ ↦ hU v) hδ
  have h0 := norm_mulOpCompact_sub_partApprox_le μ U hU v (c • f) hK hcf hδ.le P
    (fun j y hy ↦ (hP j y hy 0).le)
  have h1 := norm_mulOpCompact_sub_partApprox_le μ U hU v f hK hf hδ.le P
    (fun j y hy ↦ (hP j y hy 0).le)
  have hp : partApprox μ U P v (c • f).1 = c • partApprox μ U P v f.1 := by
    change ∑ j, HilbertTensor.tmul ℂ (U (P.pts j) v) (restrictLp μ (P.sets j) (c • f.1)) = _
    simp only [partApprox, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [restrictLp_smul μ (P.measurable j), HilbertTensor.tmul_smul]
  let a := mulOpCompact μ U hU v (c • f) - partApprox μ U P v (c • f).1
  let b := mulOpCompact μ U hU v f - partApprox μ U P v f.1
  rw [show mulOpCompact μ U hU v (c • f) - c • mulOpCompact μ U hU v f = a - c • b by
    dsimp only [a, b]; rw [hp, smul_sub]; abel]
  have ht := (norm_sub_le a (c • b)).trans (by rw [norm_smul c b])
  have hc1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
  linarith

private lemma inner_mulOpCompact (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) (v₁ v₂ : H) (f₁ f₂ : compactlySupportedLp μ) :
    ⟪mulOpCompact μ U hU v₁ f₁, mulOpCompact μ U hU v₂ f₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ * ⟪f₁.1, f₂.1⟫_ℂ := by
  rcases f₁.2 with ⟨K₁, hK₁, hf₁⟩; rcases f₂.2 with ⟨K₂, hK₂, hf₂⟩
  let K := K₁ ∪ K₂; have hK : IsCompact K := hK₁.union hK₂
  have hf₁' := restrictLp_eq_of_subset μ hK₁.isClosed.measurableSet hK.isClosed.measurableSet
    Set.subset_union_left hf₁
  have hf₂' := restrictLp_eq_of_subset μ hK₂.isClosed.measurableSet hK.isClosed.measurableSet
    Set.subset_union_right hf₂
  refine eq_of_norm_sub_le_mul
    (C := ‖mulOpCompact μ U hU v₁ f₁‖ * ‖f₂.1‖ + ‖f₁.1‖ * (‖v₂‖ * ‖f₂.1‖)) (by positivity)
    fun δ hδ ↦ ?_
  obtain ⟨P, hP⟩ := exists_compactPartition hK ![fun g ↦ U g v₁, fun g ↦ U g v₂]
    (fun i ↦ by fin_cases i <;> exact hU _) hδ
  have h1 := norm_mulOpCompact_sub_partApprox_le μ U hU v₁ f₁ hK hf₁' hδ.le P
    (fun j y hy ↦ (hP j y hy 0).le)
  have h2 := norm_mulOpCompact_sub_partApprox_le μ U hU v₂ f₂ hK hf₂' hδ.le P
    (fun j y hy ↦ (hP j y hy 1).le)
  have hnorm_p2 : ‖partApprox μ U P v₂ f₂.1‖ = ‖v₂‖ * ‖f₂.1‖ := by
    have hre := congrArg (RCLike.re (K := ℂ)) (inner_partApprox μ U P v₂ v₂ hf₂' hf₂')
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re] at hre
    nlinarith [norm_nonneg (partApprox μ U P v₂ f₂.1),
      mul_nonneg (norm_nonneg v₂) (norm_nonneg f₂.1)]
  rw [← inner_partApprox μ U P v₁ v₂ hf₁' hf₂']
  let x₁ := mulOpCompact μ U hU v₁ f₁; let x₂ := mulOpCompact μ U hU v₂ f₂
  let p₁ := partApprox μ U P v₁ f₁.1; let p₂ := partApprox μ U P v₂ f₂.1
  rw [show ⟪x₁, x₂⟫_ℂ - ⟪p₁, p₂⟫_ℂ = ⟪x₁, x₂ - p₂⟫_ℂ + ⟪x₁ - p₁, p₂⟫_ℂ by
    rw [inner_sub_right, inner_sub_left]; ring]
  have ht := (norm_add_le ⟪x₁, x₂ - p₂⟫_ℂ ⟪x₁ - p₁, p₂⟫_ℂ).trans
    (add_le_add (norm_inner_le_norm x₁ (x₂ - p₂)) (norm_inner_le_norm (x₁ - p₁) p₂))
  have hb1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg x₁)
  have hb2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ‖v₂‖ * ‖f₂.1‖)
  change ‖⟪x₁, x₂ - p₂⟫_ℂ + ⟪x₁ - p₁, p₂⟫_ℂ‖ ≤ δ * (‖x₁‖ * ‖f₂.1‖ + ‖f₁.1‖ * (‖v₂‖ * ‖f₂.1‖))
  rw [hnorm_p2] at ht; linarith

private lemma norm_mulOpCompact (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) (v : H) (f : compactlySupportedLp μ) :
    ‖mulOpCompact μ U hU v f‖ = ‖v‖ * ‖f.1‖ := by
  have hre := congrArg (RCLike.re (K := ℂ)) (inner_mulOpCompact μ U hU v v f f)
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re] at hre
  nlinarith [norm_nonneg (mulOpCompact μ U hU v f), mul_nonneg (norm_nonneg v) (norm_nonneg f.1)]

end CompactLimit

section ExtendMulOp

variable {G : Type u} [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
  [μ.InnerRegularCompactLTTop] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def mulOpOnLp (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) (v : H) :
    Lp ℂ 2 μ →L[ℂ] HilbertTensor ℂ H (Lp ℂ 2 μ) :=
  (LinearMap.mkContinuous
    { toFun := mulOpCompact μ U hU v, map_add' := mulOpCompact_add_right μ U hU v
      map_smul' := mulOpCompact_smul_right μ U hU v }
    ‖v‖ (fun f ↦ by rw [LinearMap.coe_mk, AddHom.coe_mk, norm_mulOpCompact]; rfl)).extend
    (compactlySupportedLp μ).subtypeL

private lemma mulOpOnLp_compact (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) (v : H) (f : compactlySupportedLp μ) :
    mulOpOnLp μ U hU v f.1 = mulOpCompact μ U hU v f :=
  ContinuousLinearMap.extend_eq _ (dense_compactlySupportedLp μ).denseRange_val ⟨rfl⟩ f

private lemma mulOpOnLp_add_left (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) (v₁ v₂ : H) (f : Lp ℂ 2 μ) :
    mulOpOnLp μ U hU (v₁ + v₂) f = mulOpOnLp μ U hU v₁ f + mulOpOnLp μ U hU v₂ f :=
  congrFun ((dense_compactlySupportedLp μ).denseRange_val.equalizer
    (mulOpOnLp μ U hU (v₁ + v₂)).continuous
    ((mulOpOnLp μ U hU v₁).continuous.add (mulOpOnLp μ U hU v₂).continuous) <|
    funext fun g ↦ by
      change mulOpOnLp μ U hU (v₁ + v₂) g.1 = mulOpOnLp μ U hU v₁ g.1 + mulOpOnLp μ U hU v₂ g.1
      rw [mulOpOnLp_compact, mulOpOnLp_compact, mulOpOnLp_compact, mulOpCompact_add_left]) f

private lemma mulOpOnLp_smul_left (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) (c : ℂ) (v : H) (f : Lp ℂ 2 μ) :
    mulOpOnLp μ U hU (c • v) f = c • mulOpOnLp μ U hU v f :=
  congrFun ((dense_compactlySupportedLp μ).denseRange_val.equalizer
    (mulOpOnLp μ U hU (c • v)).continuous ((mulOpOnLp μ U hU v).continuous.const_smul c) <|
    funext fun g ↦ by
      change mulOpOnLp μ U hU (c • v) g.1 = c • mulOpOnLp μ U hU v g.1
      rw [mulOpOnLp_compact, mulOpOnLp_compact, mulOpCompact_smul_left]) f

private lemma inner_mulOpOnLp (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) (v₁ v₂ : H) (f₁ f₂ : Lp ℂ 2 μ) :
    ⟪mulOpOnLp μ U hU v₁ f₁, mulOpOnLp μ U hU v₂ f₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ * ⟪f₁, f₂⟫_ℂ := by
  have hstep1 : ∀ f₁' : compactlySupportedLp μ,
      ⟪mulOpOnLp μ U hU v₁ f₁'.1, mulOpOnLp μ U hU v₂ f₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ * ⟪f₁'.1, f₂⟫_ℂ :=
    fun f₁' ↦ congrFun ((dense_compactlySupportedLp μ).denseRange_val.equalizer
      (continuous_const.inner (mulOpOnLp μ U hU v₂).continuous)
      (continuous_const.mul (continuous_const.inner continuous_id)) <|
      funext fun g ↦ by
        change ⟪mulOpOnLp μ U hU v₁ f₁'.1, mulOpOnLp μ U hU v₂ g.1⟫_ℂ = ⟪v₁, v₂⟫_ℂ * ⟪f₁'.1, g.1⟫_ℂ
        rw [mulOpOnLp_compact, mulOpOnLp_compact, inner_mulOpCompact]) f₂
  exact congrFun ((dense_compactlySupportedLp μ).denseRange_val.equalizer
    ((mulOpOnLp μ U hU v₁).continuous.inner continuous_const)
    (continuous_const.mul (continuous_id.inner continuous_const)) <| funext hstep1) f₁

private noncomputable def mulOpAlg (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) :
    (H ⊗[ℂ] Lp ℂ 2 μ) →ₗᵢ[ℂ] HilbertTensor ℂ H (Lp ℂ 2 μ) := by
  let L : H ⊗[ℂ] Lp ℂ 2 μ →ₗ[ℂ] HilbertTensor ℂ H (Lp ℂ 2 μ) := TensorProduct.lift
    { toFun := fun v ↦ (mulOpOnLp μ U hU v).toLinearMap
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun f ↦ mulOpOnLp_add_left μ U hU v₁ v₂ f
      map_smul' := fun c v ↦ LinearMap.ext fun f ↦ mulOpOnLp_smul_left μ U hU c v f }
  have hinner : ∀ a b : H ⊗[ℂ] Lp ℂ 2 μ, ⟪L a, L b⟫_ℂ = ⟪a, b⟫_ℂ := fun a ↦ by
    refine TensorProduct.inductionOn (motive := fun x ↦ ∀ b, ⟪L x, L b⟫_ℂ = ⟪x, b⟫_ℂ) a ?_ ?_
    · intro v₁ f₁ b
      refine TensorProduct.inductionOn (motive := fun y ↦ ⟪L (v₁ ⊗ₜ[ℂ] f₁), L y⟫_ℂ =
          ⟪v₁ ⊗ₜ[ℂ] f₁, y⟫_ℂ) b ?_ ?_
      · intro v₂ f₂
        change ⟪mulOpOnLp μ U hU v₁ f₁, mulOpOnLp μ U hU v₂ f₂⟫_ℂ = ⟪v₁ ⊗ₜ[ℂ] f₁, v₂ ⊗ₜ[ℂ] f₂⟫_ℂ
        rw [inner_mulOpOnLp, TensorProduct.inner_tmul]
      · intro b₁ b₂ hb₁ hb₂; simp only [map_add, inner_add_right, hb₁, hb₂]
    · intro a₁ a₂ ha₁ ha₂ b; simp only [map_add, inner_add_left, ha₁ b, ha₂ b]
  refine ⟨L, fun a ↦ ?_⟩
  have hre := congrArg (RCLike.re (K := ℂ)) (hinner a a)
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
  nlinarith [norm_nonneg (L a), norm_nonneg a]

private noncomputable def mulOp (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) :
    HilbertTensor ℂ H (Lp ℂ 2 μ) →ₗᵢ[ℂ] HilbertTensor ℂ H (Lp ℂ 2 μ) := by
  let extCLM : HilbertTensor ℂ H (Lp ℂ 2 μ) →L[ℂ] HilbertTensor ℂ H (Lp ℂ 2 μ) :=
    (mulOpAlg μ U hU).toContinuousLinearMap.extend (UniformSpace.Completion.toComplL (S := ℂ))
  refine ⟨extCLM.toLinearMap, fun x ↦ ?_⟩
  exact congrFun (UniformSpace.Completion.denseRange_coe.equalizer extCLM.continuous.norm
    continuous_norm <| funext fun a ↦ by
      change ‖extCLM (UniformSpace.Completion.toComplL (S := ℂ) a)‖ =
        ‖(a : HilbertTensor ℂ H (Lp ℂ 2 μ))‖
      rw [ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
        (UniformSpace.Completion.isUniformInducing_coe _) a]
      change ‖mulOpAlg μ U hU a‖ = ‖(a : HilbertTensor ℂ H (Lp ℂ 2 μ))‖
      rw [(mulOpAlg μ U hU).norm_map, UniformSpace.Completion.norm_coe]) x

private lemma norm_mulOp_tmul_sub_partApprox_le (U : G → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v : H, Continuous fun g : G ↦ U g v) (v : H) (f : Lp ℂ 2 μ) {K : Set G}
    (hK : IsCompact K) (hf : restrictLp μ K f = f) {δ : ℝ} (hδ : 0 ≤ δ)
    (P : CompactPartition G K) (hP : ∀ j, ∀ y ∈ P.sets j, ‖U y v - U (P.pts j) v‖ ≤ δ) :
    ‖mulOp μ U hU (HilbertTensor.tmul ℂ v f) - partApprox μ U P v f‖ ≤ δ * ‖f‖ := by
  have htmul : mulOp μ U hU (HilbertTensor.tmul ℂ v f) = mulOpCompact μ U hU v ⟨f, K, hK, hf⟩ := by
    rw [HilbertTensor.tmul_def]
    change ((mulOpAlg μ U hU).toContinuousLinearMap.extend
        (UniformSpace.Completion.toComplL (S := ℂ)))
      (UniformSpace.Completion.toComplL (S := ℂ) (v ⊗ₜ[ℂ] f)) =
      mulOpCompact μ U hU v ⟨f, K, hK, hf⟩
    rw [ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
      (UniformSpace.Completion.isUniformInducing_coe _)]
    exact mulOpOnLp_compact μ U hU v ⟨f, K, hK, hf⟩
  rw [htmul]; exact norm_mulOpCompact_sub_partApprox_le μ U hU v ⟨f, K, hK, hf⟩ hK hf hδ P hP

omit [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] in
private lemma continuous_tmul_right (v : H) :
    Continuous fun g : Lp ℂ 2 μ ↦ HilbertTensor.tmul ℂ v g :=
  (HilbertTensor.tmulRight ℂ v).continuous.congr fun g ↦ HilbertTensor.tmulRight_apply v g

private lemma mulOp_id (z : HilbertTensor ℂ H (Lp ℂ 2 μ)) :
    mulOp μ (fun _ : G ↦ LinearIsometryEquiv.refl ℂ H) (fun _ ↦ continuous_const) z = z := by
  let U : G → H ≃ₗᵢ[ℂ] H := fun _ ↦ LinearIsometryEquiv.refl ℂ H
  have hclm : (mulOp μ U (fun _ ↦ continuous_const)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ _ := by
    apply HilbertTensor.hom_ext; intro v f
    exact congrFun ((dense_compactlySupportedLp μ).denseRange_val.equalizer
      ((mulOp μ U (fun _ ↦ continuous_const)).continuous.comp (continuous_tmul_right μ v))
      (continuous_tmul_right μ v) <| funext fun ⟨g, K, hK, hfg⟩ ↦ by
        obtain ⟨P, _⟩ := exists_compactPartition hK (fun (_ : Fin 1) _ ↦ v)
          (fun _ ↦ continuous_const) zero_lt_one
        have hbd := norm_mulOp_tmul_sub_partApprox_le μ U (fun _ ↦ continuous_const)
          v g hK hfg le_rfl P (fun _ _ _ ↦ by simp [U])
        have hp : partApprox μ U P v g = HilbertTensor.tmul ℂ v g := by
          simp only [partApprox, U, LinearIsometryEquiv.coe_refl, id_eq,
            ← HilbertTensor.tmulRight_apply, ← map_sum]
          rw [sum_restrictLp μ P.sets P.measurable P.pairwiseDisjoint g, P.iUnion_eq, hfg,
            HilbertTensor.tmulRight_apply]
        rw [hp, zero_mul] at hbd; exact sub_eq_zero.mp (norm_le_zero_iff.mp hbd)) f
  exact DFunLike.congr_fun hclm z

private lemma mulOp_comp_tmul_compact (U₁ U₂ : G → H ≃ₗᵢ[ℂ] H)
    (hU₁ : ∀ v : H, Continuous fun g : G ↦ U₁ g v)
    (hU₂ : ∀ v : H, Continuous fun g : G ↦ U₂ g v)
    (hU₁₂ : ∀ v : H, Continuous fun g : G ↦ U₁ g (U₂ g v))
    (v : H) {g : Lp ℂ 2 μ} {K : Set G} (hK : IsCompact K) (hfg : restrictLp μ K g = g) :
    mulOp μ U₁ hU₁ (mulOp μ U₂ hU₂ (HilbertTensor.tmul ℂ v g)) =
      mulOp μ (fun x ↦ (U₂ x).trans (U₁ x)) hU₁₂ (HilbertTensor.tmul ℂ v g) := by
  let U₁₂ : G → H ≃ₗᵢ[ℂ] H := fun x ↦ (U₂ x).trans (U₁ x)
  refine eq_of_norm_sub_le_mul (C := 5 * ‖g‖) (by positivity) fun δ hδ ↦ ?_
  obtain ⟨P, hP⟩ := exists_compactPartition hK (fun (_ : Fin 1) x ↦ U₂ x v) (fun _ ↦ hU₂ v) hδ
  have h1 : ‖mulOp μ U₁ hU₁ (mulOp μ U₂ hU₂ (HilbertTensor.tmul ℂ v g)) -
      ∑ j : Fin P.card, mulOp μ U₁ hU₁ (HilbertTensor.tmul ℂ (U₂ (P.pts j) v)
        (restrictLp μ (P.sets j) g))‖ ≤ δ * ‖g‖ := by
    rw [← map_sum, ← map_sub, (mulOp μ U₁ hU₁).norm_map]
    exact norm_mulOp_tmul_sub_partApprox_le μ U₂ hU₂ v g hK hfg hδ.le P
      (fun j y hy ↦ (hP j y hy 0).le)
  let δ' : ℝ := δ / ((P.card : ℝ) + 1)
  have hδ' : 0 < δ' := by positivity
  have hδ'_le : δ' ≤ δ := div_le_self hδ.le (by linarith)
  let F : Fin (P.card + 2) → G → H := fun i x ↦
    if h : i.1 < P.card then U₁ x (U₂ (P.pts ⟨i.1, h⟩) v)
    else if i.1 = P.card then U₂ x v else U₁₂ x v
  obtain ⟨Q, hQ⟩ := exists_compactPartition hK F (fun i ↦ by
    dsimp [F]; split_ifs <;> [exact hU₁ _; exact hU₂ _; exact hU₁₂ _]) hδ'
  let S₂ := ∑ p : Fin P.card × Fin Q.card, HilbertTensor.tmul ℂ (U₁ (Q.pts p.2) (U₂ (P.pts p.1) v))
    (restrictLp μ (P.sets p.1 ∩ Q.sets p.2) g)
  have h2 : ‖(∑ j : Fin P.card, mulOp μ U₁ hU₁ (HilbertTensor.tmul ℂ (U₂ (P.pts j) v)
        (restrictLp μ (P.sets j) g))) - S₂‖ ≤ δ * ‖g‖ := by
    dsimp only [S₂]; rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have heach : ∀ j : Fin P.card,
        ‖mulOp μ U₁ hU₁ (HilbertTensor.tmul ℂ (U₂ (P.pts j) v) (restrictLp μ (P.sets j) g)) -
          ∑ l : Fin Q.card, HilbertTensor.tmul ℂ (U₁ (Q.pts l) (U₂ (P.pts j) v))
            (restrictLp μ (P.sets j ∩ Q.sets l) g)‖ ≤ δ' * ‖g‖ := fun j ↦ by
      have hsupp_j : restrictLp μ K (restrictLp μ (P.sets j) g) = restrictLp μ (P.sets j) g := by
        rw [restrictLp_restrictLp μ hK.isClosed.measurableSet (P.measurable j),
          Set.inter_eq_right.mpr ((Set.subset_iUnion P.sets j).trans P.iUnion_eq.subset)]
      have hpa : partApprox μ U₁ Q (U₂ (P.pts j) v) (restrictLp μ (P.sets j) g) =
          ∑ l : Fin Q.card, HilbertTensor.tmul ℂ (U₁ (Q.pts l) (U₂ (P.pts j) v))
            (restrictLp μ (P.sets j ∩ Q.sets l) g) := Finset.sum_congr rfl fun l _ ↦ by
        rw [restrictLp_restrictLp μ (Q.measurable l) (P.measurable j), Set.inter_comm]
      rw [← hpa]
      refine (norm_mulOp_tmul_sub_partApprox_le μ U₁ hU₁ (U₂ (P.pts j) v)
        (restrictLp μ (P.sets j) g) hK hsupp_j hδ'.le Q fun l y hy ↦ by
          simpa [F, j.2] using (hQ l y hy ⟨j.1, by omega⟩).le).trans
        (mul_le_mul_of_nonneg_left (norm_restrictLp_le μ (P.measurable j) g) hδ'.le)
    calc
      ∑ j : Fin P.card, _ ≤ ∑ _j : Fin P.card, (δ' * ‖g‖) := Finset.sum_le_sum fun j _ ↦ heach j
      _ = (P.card : ℝ) * δ' * ‖g‖ := by simp [mul_assoc]
      _ ≤ δ * ‖g‖ := by
        have : (P.card : ℝ) * δ' ≤ δ := by
          dsimp [δ']; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        nlinarith [norm_nonneg g]
  have h3 : ‖S₂ - partApprox μ U₁₂ Q v g‖ ≤ 2 * δ * ‖g‖ := by
    have hpa12 : partApprox μ U₁₂ Q v g =
        ∑ p : Fin P.card × Fin Q.card, HilbertTensor.tmul ℂ (U₁₂ (Q.pts p.2) v)
          (restrictLp μ (P.sets p.1 ∩ Q.sets p.2) g) := by
      rw [partApprox, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [restrictLp_refine_right μ hK P (Q.measurable l) hfg]
      simp_rw [Set.inter_comm (Q.sets l), ← HilbertTensor.tmulRight_apply, map_sum]
    dsimp only [S₂]; rw [hpa12, ← Finset.sum_sub_distrib]
    have hsub : ∀ p : Fin P.card × Fin Q.card,
        HilbertTensor.tmul ℂ (U₁ (Q.pts p.2) (U₂ (P.pts p.1) v))
          (restrictLp μ (P.sets p.1 ∩ Q.sets p.2) g) -
        HilbertTensor.tmul ℂ (U₁₂ (Q.pts p.2) v) (restrictLp μ (P.sets p.1 ∩ Q.sets p.2) g) =
        HilbertTensor.tmul ℂ (U₁ (Q.pts p.2) (U₂ (P.pts p.1) v) - U₁₂ (Q.pts p.2) v)
          (restrictLp μ (P.sets p.1 ∩ Q.sets p.2) g) :=
      fun p ↦ by simp only [← HilbertTensor.tmulLeft_apply, map_sub]
    simp_rw [hsub]
    have hdisj : Pairwise fun p₁ p₂ : Fin P.card × Fin Q.card ↦
        Disjoint (P.sets p₁.1 ∩ Q.sets p₁.2) (P.sets p₂.1 ∩ Q.sets p₂.2) := fun p₁ p₂ hne ↦ by
      by_cases h1' : p₁.1 = p₂.1
      · exact (Q.pairwiseDisjoint fun h2' ↦ hne (Prod.ext h1' h2')).mono
          Set.inter_subset_right Set.inter_subset_right
      · exact (P.pairwiseDisjoint h1').mono Set.inter_subset_left Set.inter_subset_left
    refine norm_sum_tmul_restrictLp_le μ _
      (fun p : Fin P.card × Fin Q.card ↦ (P.measurable p.1).inter (Q.measurable p.2))
      hdisj _ g (by positivity) fun p ⟨z, hz1, hz2⟩ ↦ ?_
    rw [show U₁ (Q.pts p.2) (U₂ (P.pts p.1) v) - U₁₂ (Q.pts p.2) v =
        U₁ (Q.pts p.2) (U₂ (P.pts p.1) v - U₂ (Q.pts p.2) v) by simp [U₁₂, map_sub],
      (U₁ (Q.pts p.2)).norm_map]
    have hQ2 : ‖U₂ z v - U₂ (Q.pts p.2) v‖ ≤ δ :=
      (show ‖U₂ z v - U₂ (Q.pts p.2) v‖ < δ' by
        simpa [F] using hQ p.2 z hz2 ⟨P.card, by omega⟩).le.trans hδ'_le
    calc
      ‖U₂ (P.pts p.1) v - U₂ (Q.pts p.2) v‖
          = ‖(U₂ (P.pts p.1) v - U₂ z v) + (U₂ z v - U₂ (Q.pts p.2) v)‖ := by abel_nf
      _ ≤ ‖U₂ z v - U₂ (P.pts p.1) v‖ + ‖U₂ z v - U₂ (Q.pts p.2) v‖ := by
        rw [← norm_sub_rev (U₂ (P.pts p.1) v)]; exact norm_add_le _ _
      _ ≤ 2 * δ := by linarith [(hP p.1 z hz1 0).le]
  have h4 : ‖partApprox μ U₁₂ Q v g - mulOp μ U₁₂ hU₁₂ (HilbertTensor.tmul ℂ v g)‖ ≤ δ * ‖g‖ := by
    rw [norm_sub_rev]
    exact norm_mulOp_tmul_sub_partApprox_le μ U₁₂ hU₁₂ v g hK hfg hδ.le Q fun l y hy ↦
      (show ‖U₁₂ y v - U₁₂ (Q.pts l) v‖ < δ' by
        simpa [F] using hQ l y hy ⟨P.card + 1, by omega⟩).le.trans hδ'_le
  linarith [norm_sub_le_four (mulOp μ U₁ hU₁ (mulOp μ U₂ hU₂ (HilbertTensor.tmul ℂ v g)))
    (∑ j : Fin P.card, mulOp μ U₁ hU₁ (HilbertTensor.tmul ℂ (U₂ (P.pts j) v)
      (restrictLp μ (P.sets j) g))) S₂ (partApprox μ U₁₂ Q v g)
    (mulOp μ U₁₂ hU₁₂ (HilbertTensor.tmul ℂ v g))]

private lemma mulOp_comp (U₁ U₂ : G → H ≃ₗᵢ[ℂ] H)
    (hU₁ : ∀ v : H, Continuous fun g : G ↦ U₁ g v) (hU₂ : ∀ v : H, Continuous fun g : G ↦ U₂ g v)
    (hU₁₂ : ∀ v : H, Continuous fun g : G ↦ U₁ g (U₂ g v)) (z : HilbertTensor ℂ H (Lp ℂ 2 μ)) :
    mulOp μ U₁ hU₁ (mulOp μ U₂ hU₂ z) = mulOp μ (fun g ↦ (U₂ g).trans (U₁ g)) hU₁₂ z := by
  let U₁₂ : G → H ≃ₗᵢ[ℂ] H := fun g ↦ (U₂ g).trans (U₁ g)
  have hclm : (mulOp μ U₁ hU₁).toContinuousLinearMap.comp
      (mulOp μ U₂ hU₂).toContinuousLinearMap = (mulOp μ U₁₂ hU₁₂).toContinuousLinearMap := by
    apply HilbertTensor.hom_ext; intro v f
    exact congrFun ((dense_compactlySupportedLp μ).denseRange_val.equalizer
      (((mulOp μ U₁ hU₁).continuous.comp (mulOp μ U₂ hU₂).continuous).comp
        (continuous_tmul_right μ v))
      ((mulOp μ U₁₂ hU₁₂).continuous.comp (continuous_tmul_right μ v)) <|
      funext fun ⟨g, K, hK, hfg⟩ ↦ mulOp_comp_tmul_compact μ U₁ U₂ hU₁ hU₂ hU₁₂ v hK hfg) f
  exact DFunLike.congr_fun hclm z

end ExtendMulOp

private noncomputable def unitaryOfRep {G : Type u} [Group G] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (g : G) : H ≃ₗᵢ[ℂ] H :=
  { toLinearEquiv := LinearEquiv.ofLinearMap (π g).toLinearMap (π g⁻¹).toLinearMap
      (by ext x; change (π g * π g⁻¹) x = x; rw [← map_mul]; simp)
      (by ext x; change (π g⁻¹ * π g) x = x; rw [← map_mul]; simp)
    norm_map' := fun x ↦ hπ.norm_map g x }

end MulOp

/-! ### Fell's absorption principle -/

section FellAbsorption

/-- **Fell's absorption principle**: for any strongly continuous unitary representation $\pi$ of a
locally compact Hausdorff topological group $G$ on a Hilbert space $H$, the inner tensor product
$\pi \otimes \lambda_G$ is unitarily equivalent to $1_H \otimes \lambda_G$. -/
theorem fellAbsorption_unitarilyEquiv {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hc : IsStronglyContinuousRep π) :
    IsUnitarilyEquivRep (tensorRep π (μ.leftRegular ℂ ℂ 2))
      (tensorRep (ContRepresentation.trivial ℂ G H) (μ.leftRegular ℂ ℂ 2)) := by
  let U : G → H ≃ₗᵢ[ℂ] H := fun x ↦ unitaryOfRep hπ x⁻¹
  let Uinv : G → H ≃ₗᵢ[ℂ] H := fun x ↦ unitaryOfRep hπ x
  have hU : ∀ v : H, Continuous fun x : G ↦ U x v := fun v ↦
    ((isStronglyContinuousRep_iff π).mp hc v).comp continuous_inv
  have hUinv : ∀ v : H, Continuous fun x : G ↦ Uinv x v := fun v ↦
    (isStronglyContinuousRep_iff π).mp hc v
  let W_fwd := mulOp μ U hU; let W_bwd := mulOp μ Uinv hUinv
  have hleft : ∀ z, W_bwd (W_fwd z) = z := fun z ↦ by
    have hcomp := mulOp_comp μ Uinv U hUinv hU (fun v ↦ by
      rw [show (fun x : G ↦ Uinv x (U x v)) = fun _ ↦ v from funext fun x ↦ by
        change (π x * π x⁻¹) v = v; rw [← map_mul]; simp]; exact continuous_const) z
    have htr : (fun x : G ↦ (U x).trans (Uinv x)) =
        fun _ : G ↦ LinearIsometryEquiv.refl ℂ H := funext fun x ↦ by
      ext v; change (π x * π x⁻¹) v = v; rw [← map_mul]; simp
    simpa [W_fwd, W_bwd, htr, mulOp_id] using hcomp
  have hright : ∀ z, W_fwd (W_bwd z) = z := fun z ↦ by
    have hcomp := mulOp_comp μ U Uinv hU hUinv (fun v ↦ by
      rw [show (fun x : G ↦ U x (Uinv x v)) = fun _ ↦ v from funext fun x ↦ by
        change (π x⁻¹ * π x) v = v; rw [← map_mul]; simp]; exact continuous_const) z
    have htr : (fun x : G ↦ (Uinv x).trans (U x)) =
        fun _ : G ↦ LinearIsometryEquiv.refl ℂ H := funext fun x ↦ by
      ext v; change (π x⁻¹ * π x) v = v; rw [← map_mul]; simp
    simpa [W_fwd, W_bwd, htr, mulOp_id] using hcomp
  let W : HilbertTensor ℂ H (Lp ℂ 2 μ) ≃ₗᵢ[ℂ] HilbertTensor ℂ H (Lp ℂ 2 μ) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap W_fwd.toLinearMap W_bwd.toLinearMap
        (LinearMap.ext hright) (LinearMap.ext hleft)
      norm_map' := W_fwd.norm_map }
  rw [isUnitarilyEquivRep_iff]
  refine ⟨W, fun g z ↦ ?_⟩
  let lg := μ.leftRegular ℂ ℂ 2 g
  let ρg := tensorRep (ContRepresentation.trivial ℂ G H) (μ.leftRegular ℂ ℂ 2) g
  have hclm : (W.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (tensorRep π (μ.leftRegular ℂ ℂ 2) g)) =
      ρg.comp W.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply HilbertTensor.hom_ext; intro v f
    change W_fwd (tensorRep π (μ.leftRegular ℂ ℂ 2) g (HilbertTensor.tmul ℂ v f)) =
      ρg (W_fwd (HilbertTensor.tmul ℂ v f))
    rw [tensorRep_apply_tmul]
    exact congrFun ((dense_compactlySupportedLp μ).denseRange_val.equalizer
      (W_fwd.continuous.comp ((continuous_tmul_right μ (π g v)).comp lg.continuous))
      (ρg.continuous.comp (W_fwd.continuous.comp (continuous_tmul_right μ v))) <|
      funext fun ⟨h, K, hK, hfh⟩ ↦ by
        change W_fwd (HilbertTensor.tmul ℂ (π g v) (lg h)) = ρg (W_fwd (HilbertTensor.tmul ℂ v h))
        refine eq_of_norm_sub_le_mul (C := 2 * ‖h‖) (by positivity) fun δ hδ ↦ ?_
        obtain ⟨P, hP⟩ := exists_compactPartition hK (fun (_ : Fin 1) x ↦ U x v) (fun _ ↦ hU v) hδ
        have hK_shift : IsCompact ((g⁻¹ * ·) ⁻¹' K) :=
          (Homeomorph.mulLeft g⁻¹).isCompact_preimage.mpr hK
        have hfh_shift : restrictLp μ ((g⁻¹ * ·) ⁻¹' K) (lg h) = lg h := by
          rw [← leftRegular_restrictLp μ g hK.isClosed.measurableSet h, hfh]
        let P' : CompactPartition G ((g⁻¹ * ·) ⁻¹' K) :=
          { card := P.card, sets := fun j ↦ (g⁻¹ * ·) ⁻¹' P.sets j, pts := fun j ↦ g * P.pts j
            measurable := fun j ↦ (P.measurable j).preimage (measurable_const_mul g⁻¹)
            pairwiseDisjoint := fun i j hne ↦ (P.pairwiseDisjoint hne).preimage _
            iUnion_eq := by rw [← Set.preimage_iUnion, P.iUnion_eq] }
        have hU_shift : ∀ x : G, U x (π g v) = U (g⁻¹ * x) v := fun x ↦ by
          change π x⁻¹ (π g v) = π (g⁻¹ * x)⁻¹ v
          have hmul : π x⁻¹ (π g v) = (π x⁻¹ * π g) v := rfl
          rw [hmul, ← map_mul, mul_inv_rev, inv_inv]
        have hL := norm_mulOp_tmul_sub_partApprox_le μ U hU (π g v) (lg h)
          hK_shift hfh_shift hδ.le P' fun j y hy ↦ by
            rw [hU_shift y, hU_shift (g * P.pts j), inv_mul_cancel_left]
            exact (hP j (g⁻¹ * y) hy 0).le
        rw [μ.norm_leftRegular_apply] at hL
        have htriv_unit := isUnitary_tensorRep (ContRepresentation.isUnitary_trivial (𝕜 := ℂ)
          (G := G) (V := H)) (isUnitary_leftRegular μ)
        have hR : ‖ρg (W_fwd (HilbertTensor.tmul ℂ v h)) -
            partApprox μ U P' (π g v) (lg h)‖ ≤ δ * ‖h‖ := by
          have hpa_eq : ρg (partApprox μ U P v h) = partApprox μ U P' (π g v) (lg h) := by
            simp only [ρg, partApprox, map_sum, tensorRep_apply_tmul,
              ContRepresentation.trivial_apply, P']
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hU_shift (g * P.pts j), inv_mul_cancel_left,
              leftRegular_restrictLp μ g (P.measurable j) h]
          rw [← hpa_eq, ← map_sub, htriv_unit.norm_map]
          exact norm_mulOp_tmul_sub_partApprox_le μ U hU v h hK hfh hδ.le P
            (fun j y hy ↦ (hP j y hy 0).le)
        have htri : ‖W_fwd (HilbertTensor.tmul ℂ (π g v) (lg h)) -
            ρg (W_fwd (HilbertTensor.tmul ℂ v h))‖ ≤
            ‖W_fwd (HilbertTensor.tmul ℂ (π g v) (lg h)) - partApprox μ U P' (π g v) (lg h)‖ +
            ‖ρg (W_fwd (HilbertTensor.tmul ℂ v h)) - partApprox μ U P' (π g v) (lg h)‖ := by
          simpa [sub_sub_sub_cancel_right] using norm_sub_le
            (W_fwd (HilbertTensor.tmul ℂ (π g v) (lg h)) - partApprox μ U P' (π g v) (lg h))
            (ρg (W_fwd (HilbertTensor.tmul ℂ v h)) - partApprox μ U P' (π g v) (lg h))
        linarith) f
  exact DFunLike.congr_fun hclm z

end FellAbsorption

/-! ### Weak containment consequences and multiplicity form -/

section WeakContainmentConsequences

private lemma isUnitarilyEquivRep_tensorRep_trivial_right
    {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) :
    IsUnitarilyEquivRep (tensorRep π (ContRepresentation.trivial ℂ G ℂ)) π := by
  rw [tensorRep_eq_hilbertTensor, isUnitarilyEquivRep_iff]
  obtain ⟨U, hU⟩ := ContRepresentation.isUnitarilyEquiv_hilbertTensor_trivial_right π
  exact ⟨U, hU⟩

private lemma mem_span_tmul_exists_fin_sum {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {z : HilbertTensor ℂ H K}
    (hz : z ∈ Submodule.span ℂ {w : HilbertTensor ℂ H K | ∃ v u, HilbertTensor.tmul ℂ v u = w}) :
    ∃ (m : ℕ) (v : Fin m → H) (u : Fin m → K),
      z = ∑ k : Fin m, HilbertTensor.tmul ℂ (v k) (u k) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨v, u, rfl⟩; exact ⟨1, fun _ ↦ v, fun _ ↦ u, by simp⟩
  · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  · rintro _ _ _ _ ⟨m₁, v₁, u₁, rfl⟩ ⟨m₂, v₂, u₂, rfl⟩
    refine ⟨m₁ + m₂, Fin.append v₁ v₂, Fin.append u₁ u₂, ?_⟩
    rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  · rintro c _ _ ⟨m, v, u, rfl⟩
    exact ⟨m, fun k ↦ c • v k, u, by simp only [HilbertTensor.smul_tmul', Finset.smul_sum]⟩

/-- For any inner product spaces $H, K$ and unitary representation $\sigma$ of $G$ on $K$, the
amplification $1_H \otimes \sigma$ is weakly contained in $\sigma$. -/
theorem weaklyContained_trivial_tensorRep {G H K : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {σ : ContRepresentation ℂ G K} (hσ : σ.IsUnitary) :
    WeaklyContained (tensorRep (ContRepresentation.trivial ℂ G H) σ) σ := by
  classical
  rw [weaklyContained_iff]; intro ξ C _ ε hε
  have hunit := isUnitary_tensorRep
    (ContRepresentation.isUnitary_trivial (𝕜 := ℂ) (G := G) (V := H)) hσ
  let δ : ℝ := min 1 (ε / (2 * ‖ξ‖ + 2))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨ξ₀, hξ₀_span, hξ₀_dist⟩ := Metric.mem_closure_iff.mp (HilbertTensor.dense_span_tmul ξ)
    δ hδ
  rw [dist_eq_norm] at hξ₀_dist
  obtain ⟨m, v, u, rfl⟩ := mem_span_tmul_exists_fin_sum hξ₀_span
  let S : Submodule ℂ H := Submodule.span ℂ (Set.range v)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  obtain ⟨bset, b, _⟩ := exists_orthonormalBasis ℂ S
  let e : Fin (Fintype.card bset) ≃ bset := (Fintype.equivFin bset).symm
  let w : Fin (Fintype.card bset) → K := fun j ↦ ∑ k : Fin m, ⟪(b (e j) : H), v k⟫_ℂ • u k
  have hrewrite : (∑ k : Fin m, HilbertTensor.tmul ℂ (v k) (u k)) =
      ∑ j : Fin (Fintype.card bset), HilbertTensor.tmul ℂ (b (e j) : H) (w j) := by
    have hv : ∀ k : Fin m, v k =
        ∑ j : Fin (Fintype.card bset), ⟪(b (e j) : H), v k⟫_ℂ • (b (e j) : H) := fun k ↦ by
      have hcoe := congrArg (Subtype.val : S → H)
        (b.sum_repr' ⟨v k, Submodule.subset_span ⟨k, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hcoe
      exact hcoe.symm.trans (Equiv.sum_comp e fun i : bset ↦ ⟪(b i : H), v k⟫_ℂ • (b i : H)).symm
    calc
      ∑ k : Fin m, HilbertTensor.tmul ℂ (v k) (u k)
          = ∑ k : Fin m, ∑ j : Fin (Fintype.card bset),
              HilbertTensor.tmul ℂ (⟪(b (e j) : H), v k⟫_ℂ • (b (e j) : H)) (u k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          conv_lhs => rw [hv k]
          simp only [← HilbertTensor.tmulLeft_apply, map_sum]
      _ = ∑ j : Fin (Fintype.card bset), ∑ k : Fin m,
            HilbertTensor.tmul ℂ (b (e j) : H) (⟪(b (e j) : H), v k⟫_ℂ • u k) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
          HilbertTensor.smul_tmul _ _ _
      _ = ∑ j : Fin (Fintype.card bset), HilbertTensor.tmul ℂ (b (e j) : H) (w j) :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [w, ← HilbertTensor.tmulRight_apply, map_sum]
  have hdiag : ∀ g : G,
      diagMatrixCoeff (tensorRep (ContRepresentation.trivial ℂ G H) σ)
        (∑ k : Fin m, HilbertTensor.tmul ℂ (v k) (u k)) g =
      ∑ j : Fin (Fintype.card bset), diagMatrixCoeff σ (w j) g := fun g ↦ by
    rw [hrewrite, diagMatrixCoeff_apply, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [tensorRep_apply_tmul, ContRepresentation.trivial_apply, HilbertTensor.inner_tmul]
      have h1 : ⟪(b (e j) : H), (b (e j) : H)⟫_ℂ = 1 := by
        change ⟪b (e j), b (e j)⟫_ℂ = 1
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 (e j)]; simp
      rw [h1, one_mul, diagMatrixCoeff_apply]
    · intro l _ hne
      rw [tensorRep_apply_tmul, ContRepresentation.trivial_apply, HilbertTensor.inner_tmul]
      have h0 : ⟪(b (e j) : H), (b (e l) : H)⟫_ℂ = 0 := by
        change ⟪b (e j), b (e l)⟫_ℂ = 0
        exact b.orthonormal.2 (fun heq ↦ hne.symm (e.injective heq))
      rw [h0, zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ j)).elim
  refine ⟨Fintype.card bset, w, fun g _ ↦ ?_⟩
  rw [← hdiag g, diagMatrixCoeff_apply, diagMatrixCoeff_apply]
  let ξ₀ := ∑ k : Fin m, HilbertTensor.tmul ℂ (v k) (u k)
  let ρ := tensorRep (ContRepresentation.trivial ℂ G H) σ
  have hdiff : ⟪ρ g ξ, ξ⟫_ℂ - ⟪ρ g ξ₀, ξ₀⟫_ℂ = ⟪ρ g (ξ - ξ₀), ξ⟫_ℂ + ⟪ρ g ξ₀, ξ - ξ₀⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring
  have hnorm_ξ₀ : ‖ξ₀‖ ≤ ‖ξ‖ + δ := by
    have : ‖ξ₀‖ - ‖ξ‖ ≤ ‖ξ - ξ₀‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le ξ₀ ξ
    linarith
  have hδ1 : δ ≤ 1 := min_le_left _ _; have hδ2 : δ ≤ ε / (2 * ‖ξ‖ + 2) := min_le_right _ _
  calc
    ‖⟪ρ g ξ, ξ⟫_ℂ - ⟪ρ g ξ₀, ξ₀⟫_ℂ‖ ≤ ‖ρ g (ξ - ξ₀)‖ * ‖ξ‖ + ‖ρ g ξ₀‖ * ‖ξ - ξ₀‖ := by
      rw [hdiff]
      exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ = ‖ξ - ξ₀‖ * (‖ξ‖ + ‖ξ₀‖) := by rw [hunit.norm_map, hunit.norm_map]; ring
    _ < δ * (2 * ‖ξ‖ + 1) := (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hξ₀_dist (by positivity))
    _ ≤ (ε / (2 * ‖ξ‖ + 2)) * (2 * ‖ξ‖ + 2) :=
      (mul_le_mul_of_nonneg_right hδ2 (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- For any inner product space $H$, $1_H \otimes \lambda_G$ is weakly contained in $\lambda_G$. -/
theorem weaklyContained_trivial_tensor_leftRegular {G : Type u} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    WeaklyContained (tensorRep (ContRepresentation.trivial ℂ G H) (μ.leftRegular ℂ ℂ 2))
      (μ.leftRegular ℂ ℂ 2) :=
  weaklyContained_trivial_tensorRep (isUnitary_leftRegular μ)

/-- By Fell's absorption principle, $\pi \otimes \lambda_G \prec \lambda_G$ for every strongly
continuous unitary representation $\pi$ on a Hilbert space $H$. -/
theorem weaklyContained_tensorRep_leftRegular {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hc : IsStronglyContinuousRep π) :
    WeaklyContained (tensorRep π (μ.leftRegular ℂ ℂ 2)) (μ.leftRegular ℂ ℂ 2) :=
  (IsUnitarilyEquivRep.weaklyContained_left_iff (fellAbsorption_unitarilyEquiv μ hπ hc)).mpr
    (weaklyContained_trivial_tensor_leftRegular μ)

/-- **Fell's weak-containment absorption corollary**: if the trivial representation $1_G$ is weakly
contained in $\lambda_G$, then *every* strongly continuous unitary representation $\pi$ of $G$ on a
Hilbert space $H$ is weakly contained in $\lambda_G$. -/
theorem weaklyContained_leftRegular_of_trivialWeaklyInRegular
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    (h1 : WeaklyContained (ContRepresentation.trivial ℂ G ℂ) (μ.leftRegular ℂ ℂ 2))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hc : IsStronglyContinuousRep π) :
    WeaklyContained π (μ.leftRegular ℂ ℂ 2) := by
  have h_id : WeaklyContained π (tensorRep π (ContRepresentation.trivial ℂ G ℂ)) :=
    weaklyContained_of_isUnitarilyEquivRep (isUnitarilyEquivRep_tensorRep_trivial_right π).symm
  have h_ten : WeaklyContained (tensorRep π (ContRepresentation.trivial ℂ G ℂ))
      (tensorRep π (μ.leftRegular ℂ ℂ 2)) :=
    weaklyContained_tensorRep hπ hπ ContRepresentation.isUnitary_trivial
      (isUnitary_leftRegular μ) (WeaklyContained.refl π) h1
  exact (h_id.trans h_ten).trans (weaklyContained_tensorRep_leftRegular μ hπ hc)

/-- Multiplicity form of Fell's absorption principle: if $H$ has a finite orthonormal basis indexed
by $\iota$, then $\pi \otimes \lambda_G$ is unitarily equivalent to the $\iota$-fold Hilbert direct
sum of copies of $\lambda_G$. -/
theorem isUnitarilyEquivRep_tensorRep_leftRegular_hilbertSum
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    {H ι : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : OrthonormalBasis ι ℂ H)
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hc : IsStronglyContinuousRep π) :
    IsUnitarilyEquivRep
      (tensorRep π (μ.leftRegular ℂ ℂ 2))
      (ContRepresentation.hilbertSum (fun _ : ι ↦ μ.leftRegular ℂ ℂ 2)
        (fun _ ↦ isUnitary_leftRegular μ)) := by
  classical
  refine (fellAbsorption_unitarilyEquiv μ hπ hc).trans ?_
  let K := Lp ℂ 2 μ
  let L_alg : (H ⊗[ℂ] K) →ₗ[ℂ] lp (fun _ : ι ↦ K) 2 :=
    TensorProduct.lift
      { toFun := fun v ↦
          { toFun := fun f ↦
              ⟨fun i ↦ b.repr v i • f,
                (memℓp_gen_iff (by norm_num)).mpr (hasSum_fintype _).summable⟩
            map_add' := fun f₁ f₂ ↦ by apply lp.ext; funext i; exact smul_add (b.repr v i) f₁ f₂
            map_smul' := fun c f ↦ by
              apply lp.ext; funext i; exact smul_comm (b.repr v i) c f }
        map_add' := fun v₁ v₂ ↦ LinearMap.ext fun f ↦ by
          apply lp.ext; funext i
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, lp.coeFn_add,
            Pi.add_apply, map_add, PiLp.add_apply, add_smul]
        map_smul' := fun c v ↦ LinearMap.ext fun f ↦ by
          apply lp.ext; funext i
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, lp.coeFn_smul,
            Pi.smul_apply, map_smul, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul] }
  have hL_tmul : ∀ (v : H) (f : K) (i : ι), (L_alg (v ⊗ₜ[ℂ] f)) i = b.repr v i • f :=
    fun _ _ _ ↦ rfl
  have hinner_alg : ∀ x y : H ⊗[ℂ] K, ⟪L_alg x, L_alg y⟫_ℂ = ⟪x, y⟫_ℂ := fun x ↦ by
    refine TensorProduct.inductionOn (motive := fun a ↦ ∀ y, ⟪L_alg a, L_alg y⟫_ℂ = ⟪a, y⟫_ℂ) x
      ?_ ?_
    · intro v₁ f₁ y
      refine TensorProduct.inductionOn (motive := fun c ↦ ⟪L_alg (v₁ ⊗ₜ[ℂ] f₁), L_alg c⟫_ℂ =
          ⟪v₁ ⊗ₜ[ℂ] f₁, c⟫_ℂ) y ?_ ?_
      · intro v₂ f₂
        rw [lp.inner_eq_tsum, tsum_fintype, TensorProduct.inner_tmul]
        have hterm : ∀ i : ι, ⟪(L_alg (v₁ ⊗ₜ[ℂ] f₁)) i, (L_alg (v₂ ⊗ₜ[ℂ] f₂)) i⟫_ℂ =
            ⟪b.repr v₁ i, b.repr v₂ i⟫_ℂ * ⟪f₁, f₂⟫_ℂ := fun i ↦ by
          rw [hL_tmul, hL_tmul, inner_smul_left, inner_smul_right]; simp [mul_comm, mul_assoc]
        simp_rw [hterm, ← Finset.sum_mul]
        congr 1
        rw [← b.repr.inner_map_map v₁ v₂, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by simp
      · intro y₁ y₂ hy₁ hy₂; simp only [map_add, inner_add_right, hy₁, hy₂]
    · intro x₁ x₂ hx₁ hx₂ y; simp only [map_add, inner_add_left, hx₁ y, hx₂ y]
  let L_iso : (H ⊗[ℂ] K) →ₗᵢ[ℂ] lp (fun _ : ι ↦ K) 2 :=
    ⟨L_alg, fun x ↦ by
      have hre := congrArg (RCLike.re (K := ℂ)) (hinner_alg x x)
      rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
      nlinarith [norm_nonneg (L_alg x), norm_nonneg x]⟩
  let Φ_clm : HilbertTensor ℂ H K →L[ℂ] lp (fun _ : ι ↦ K) 2 :=
    L_iso.toContinuousLinearMap.extend (UniformSpace.Completion.toComplL (S := ℂ))
  have hΦ_tmul : ∀ (v : H) (f : K), Φ_clm (HilbertTensor.tmul ℂ v f) = L_alg (v ⊗ₜ[ℂ] f) :=
    fun v f ↦ by
      rw [HilbertTensor.tmul_def]
      exact ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
        (UniformSpace.Completion.isUniformInducing_coe _) (v ⊗ₜ[ℂ] f)
  have hΦ_norm : ∀ z : HilbertTensor ℂ H K, ‖Φ_clm z‖ = ‖z‖ := fun z ↦
    congrFun (UniformSpace.Completion.denseRange_coe.equalizer Φ_clm.continuous.norm
      continuous_norm <| funext fun a ↦ by
        change ‖Φ_clm (UniformSpace.Completion.toComplL (S := ℂ) a)‖ = ‖(a : HilbertTensor ℂ H K)‖
        rw [ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
          (UniformSpace.Completion.isUniformInducing_coe _) a]
        change ‖L_iso a‖ = ‖(a : HilbertTensor ℂ H K)‖
        rw [L_iso.norm_map, UniformSpace.Completion.norm_coe]) z
  let Ψ_clm : lp (fun _ : ι ↦ K) 2 →L[ℂ] HilbertTensor ℂ H K :=
    ∑ i : ι, (HilbertTensor.tmulRight ℂ (b i)).comp (lp.evalCLM ℂ (fun _ : ι ↦ K) 2 i)
  have hΨ_apply : ∀ y : lp (fun _ : ι ↦ K) 2,
      Ψ_clm y = ∑ i : ι, HilbertTensor.tmul ℂ (b i) (y i) := fun y ↦ by
    simp [Ψ_clm, HilbertTensor.tmulRight_apply]
  have hΦΨ : ∀ y : lp (fun _ : ι ↦ K) 2, Φ_clm (Ψ_clm y) = y := fun y ↦ by
    apply lp.ext; funext j
    rw [hΨ_apply, map_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [hΦ_tmul, hL_tmul, b.repr_self, PiLp.single_apply]; simp
    · intro i _ hne
      rw [hΦ_tmul, hL_tmul, b.repr_self, PiLp.single_apply]; simp [hne.symm]
    · intro hnot; exact (hnot (Finset.mem_univ j)).elim
  have hΨΦ : ∀ z : HilbertTensor ℂ H K, Ψ_clm (Φ_clm z) = z := fun z ↦ by
    have hclm : Ψ_clm.comp Φ_clm = ContinuousLinearMap.id ℂ _ := by
      apply HilbertTensor.hom_ext; intro v f
      change Ψ_clm (Φ_clm (HilbertTensor.tmul ℂ v f)) = HilbertTensor.tmul ℂ v f
      rw [hΨ_apply]
      simp_rw [hΦ_tmul, hL_tmul, ← HilbertTensor.smul_tmul, ← HilbertTensor.tmulLeft_apply,
        ← map_sum, HilbertTensor.tmulLeft_apply]
      congr 1; exact b.sum_repr v
    exact DFunLike.congr_fun hclm z
  let Φ : HilbertTensor ℂ H K ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ K) 2 :=
    { toLinearEquiv := LinearEquiv.ofLinearMap Φ_clm.toLinearMap Ψ_clm.toLinearMap
        (LinearMap.ext hΦΨ) (LinearMap.ext hΨΦ)
      norm_map' := hΦ_norm }
  rw [isUnitarilyEquivRep_iff]
  refine ⟨Φ, fun g z ↦ ?_⟩
  have hclm : (Φ.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (tensorRep (ContRepresentation.trivial ℂ G H) (μ.leftRegular ℂ ℂ 2) g)) =
      (ContRepresentation.hilbertSum (fun _ : ι ↦ μ.leftRegular ℂ ℂ 2)
        (fun _ ↦ isUnitary_leftRegular μ) g).comp
        Φ.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply HilbertTensor.hom_ext; intro v f
    change Φ_clm (tensorRep (ContRepresentation.trivial ℂ G H) (μ.leftRegular ℂ ℂ 2) g
      (HilbertTensor.tmul ℂ v f)) =
      ContRepresentation.hilbertSum (fun _ : ι ↦ μ.leftRegular ℂ ℂ 2)
        (fun _ ↦ isUnitary_leftRegular μ) g (Φ_clm (HilbertTensor.tmul ℂ v f))
    rw [tensorRep_apply_tmul, ContRepresentation.trivial_apply, hΦ_tmul, hΦ_tmul]
    apply lp.ext; funext i
    rw [ContRepresentation.hilbertSum_apply_apply, hL_tmul, hL_tmul, map_smul]
  exact DFunLike.congr_fun hclm z

/-- Non-vacuity witness on $G = \mathbb{Z}/2\mathbb{Z}$ with discrete topology and counting Haar
measure: Fell's absorption principle and its weak-containment corollary hold for the sign
character. -/
private theorem fellAbsorption_zmodTwo_signChar_witness :
    let G := Multiplicative (ZMod 2)
    let _ : TopologicalSpace G := ⊥
    let _ : MeasurableSpace G := ⊤
    let _ : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
    let μ : Measure G := Measure.count
    let χ : G → ℂ := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else -1
    ∃ (signChar : ContRepresentation ℂ G ℂ) (_ : signChar.IsUnitary),
      (∀ g : G, signChar g 1 = χ g) ∧
      IsUnitarilyEquivRep
        (tensorRep signChar (μ.leftRegular ℂ ℂ 2))
        (tensorRep (ContRepresentation.trivial ℂ G ℂ) (μ.leftRegular ℂ ℂ 2)) ∧
      WeaklyContained signChar (μ.leftRegular ℂ ℂ 2) := by
  classical
  intro G _ _ _ μ χ
  have : DiscreteTopology G := ⟨rfl⟩
  have : BorelSpace G :=
    ⟨(eq_top_iff.mpr fun s _ ↦ MeasurableSpace.measurableSet_generateFrom trivial).symm⟩
  have : IsTopologicalGroup G := {}
  have : LocallyCompactSpace G := inferInstance
  have : T2Space G := inferInstance
  have hcount_inv : μ.IsMulLeftInvariant := ⟨fun g ↦ by
    ext s _
    let h1 := Set.toFinite ((g * ·) ⁻¹' s); let h2 := Set.toFinite s
    rw [Measure.map_apply (measurable_const_mul g) MeasurableSet.of_discrete,
      Measure.count_apply_finite _ h1, Measure.count_apply_finite _ h2]
    congr 1
    exact Finset.card_bij (fun x _ ↦ g * x)
      (fun x hx ↦ h2.mem_toFinset.mpr (h1.mem_toFinset.mp hx))
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun y hy ↦ ⟨g⁻¹ * y, h1.mem_toFinset.mpr (by simpa using h2.mem_toFinset.mp hy),
        mul_inv_cancel_left g y⟩)⟩
  have hcount_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.count_apply_finite Set.univ (Set.toFinite _)]; exact ENNReal.natCast_lt_top _⟩
  have hcount_openpos : μ.IsOpenPosMeasure := ⟨fun U _ ⟨x, hx⟩ ↦ by
    rw [Measure.count_apply_finite _ (Set.toFinite _)]
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩)⟩
  have hcount_haar : μ.IsHaarMeasure := {}
  have hcount_ir : μ.InnerRegularCompactLTTop :=
    ⟨fun s _ r hr ↦ ⟨s, Set.Subset.rfl, (Set.toFinite s).isCompact, hr⟩⟩
  have hχ_mul : ∀ g h : G, χ (g * h) = χ g * χ h := fun g h ↦ by
    change (if Multiplicative.toAdd g + Multiplicative.toAdd h = 0 then (1 : ℂ) else -1) =
      (if Multiplicative.toAdd g = 0 then (1 : ℂ) else -1) *
      (if Multiplicative.toAdd h = 0 then (1 : ℂ) else -1)
    have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hval (Multiplicative.toAdd g) with ha | ha <;>
      rcases hval (Multiplicative.toAdd h) with hb | hb <;> simp [ha, hb, h10, h11]
  have hχ_norm : ∀ g : G, ‖χ g‖ = 1 := fun g ↦ by dsimp [χ]; split_ifs <;> simp
  let signChar : ContRepresentation ℂ G ℂ := ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ χ g • ContinuousLinearMap.id ℂ ℂ
      map_one' := by ext; simp [χ]
      map_mul' := fun g h ↦ by ext; change χ (g * h) * 1 = χ g * (χ h * 1); rw [hχ_mul]; ring }
  have hsign : signChar.IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g z ↦ by
      change ‖χ g • z‖ = ‖z‖; rw [norm_smul, hχ_norm, one_mul]
  have hsign_cont : IsStronglyContinuousRep signChar := by
    rw [isStronglyContinuousRep_iff]; intro _; exact continuous_of_discreteTopology
  have h1_weak : WeaklyContained (ContRepresentation.trivial ℂ G ℂ) (μ.leftRegular ℂ ℂ 2) := by
    let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    let f₀ : Lp ℂ 2 μ := (memLp_const c).toLp (fun _ : G ↦ c)
    have hf₀_ae : (f₀ : G → ℂ) =ᵐ[μ] fun _ ↦ c := MemLp.coeFn_toLp _
    have hf₀_inv : ∀ g : G, μ.leftRegular ℂ ℂ 2 g f₀ = f₀ := fun g ↦ by
      apply Lp.ext
      have h1 := μ.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) (p := 2) g f₀
      have h2 := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp hf₀_ae
      filter_upwards [h1, h2, hf₀_ae] with x hx1 hx2 hx3
      change (f₀ : G → ℂ) (g⁻¹ * x) = c at hx2; rw [hx1, hx2, hx3]
    have hinner_f₀ : ⟪f₀, f₀⟫_ℂ = 1 := by
      rw [L2.inner_def, integral_congr_ae (by filter_upwards [hf₀_ae] with x hx; rw [hx]),
        integral_const, Measure.real_def, Measure.count_apply_finite Set.univ (Set.toFinite _)]
      have hcard : (Set.toFinite (Set.univ : Set G)).toFinset.card = 2 := by
        rw [Set.Finite.toFinset_univ]; decide
      rw [hcard, Nat.cast_ofNat, ENNReal.toReal_ofNat, Complex.real_smul, RCLike.inner_apply]
      simp only [c, Complex.conj_ofReal]; norm_cast
      rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [weaklyContained_iff]; intro ξ C _ ε hε
    refine ⟨1, fun _ ↦ ξ • f₀, fun g _ ↦ ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      diagMatrixCoeff_apply, ContRepresentation.trivial_apply,
      map_smul, hf₀_inv g, inner_smul_left, inner_smul_right, hinner_f₀, mul_one]
    rw [RCLike.inner_apply, mul_comm, sub_self, norm_zero]; exact hε
  refine ⟨signChar, hsign, fun g ↦ by change χ g * 1 = χ g; ring,
    fellAbsorption_unitarilyEquiv μ hsign hsign_cont,
    weaklyContained_leftRegular_of_trivialWeaklyInRegular μ h1_weak hsign hsign_cont⟩

end WeakContainmentConsequences

end PaperLib.RepresentationTheory.FellUnitaryDualTop
