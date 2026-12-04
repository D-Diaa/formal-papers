/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.ParabolicStages

import PaperLib.Topology.LocallyCompactGroupLie.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Iterated Weil Stage Measures and Double-Coset Combinatorics

This module constructs iterated Weil quotient measures on $R \backslash G$ from quotient measures
on $(R \cap T) \backslash T$ and $T \backslash G$, and develops the locally profinite
$(T, K)$-double-coset topology and smooth slice/extension decompositions used in Mackey's subgroup
induction-in-stages theorem.

## Main declarations

* `ContRepresentation.stageEmbed`, `ContRepresentation.stageEmbed_mk`: canonical right-coset map
  $((R \cap T) \backslash T) \times G \to R \backslash G$.
* `ContRepresentation.exists_stageQuotientMeasure`: Riesz–Markov construction of a
  right-$G$-invariant
  quotient measure $\nu_G$ on $R \backslash G$ satisfying Weil's iterated integral identity over
  $T \backslash G$ and $(R \cap T) \backslash T$.
* `ContRepresentation.conjOpenSubgroup`, `ContRepresentation.dcoset`,
  `ContRepresentation.dcosetQ`, `ContRepresentation.stabSubgroup`: conjugate open subgroups,
  $(T, K)$-double cosets, and slice stabilizer subgroups $T \cap g_0 K g_0^{-1}$.
* `ContRepresentation.sliceSmooth`, `ContRepresentation.extSmooth`,
  `ContRepresentation.smooth_dcoset_decomp`: smooth slice restriction, extension by zero off a
  double coset, and finite $(T, K)$-double-coset decomposition of functions in
  $C_c^\infty(R \backslash G, \chi)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise CompactlySupported

namespace ContRepresentation

universe u

/-! ### Iterated Weil stage measures on $R \backslash G$ -/

section StageMeasure

private lemma exists_isCompact_subset_image_openQuotient {X Y : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenQuotientMap f) {K : Set Y} (hK : IsCompact K) :
    ∃ C : Set X, IsCompact C ∧ K ⊆ f '' C := by
  have hcov (y : Y) : ∃ C : Set X, IsCompact C ∧ y ∈ interior (f '' C) := by
    obtain ⟨x, rfl⟩ := hf.surjective y
    obtain ⟨C, hC, hnhds⟩ := exists_compact_mem_nhds x
    obtain ⟨U, hUC, hUo, hxU⟩ := mem_nhds_iff.mp hnhds
    exact ⟨C, hC, mem_interior.mpr ⟨f '' U, Set.image_mono hUC, hf.isOpenMap U hUo, ⟨x, hxU, rfl⟩⟩⟩
  choose C hCc hCi using hcov
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun y ↦ interior (f '' C y))
    (fun _ ↦ isOpen_interior) (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hCi y⟩)
  refine ⟨⋃ y ∈ s, C y, s.isCompact_biUnion fun y _ ↦ hCc y, fun y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hs hy); obtain ⟨hzs, hyz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨x, hxC, rfl⟩ := interior_subset hyz; exact ⟨x, Set.mem_biUnion hzs hxC, rfl⟩

private lemma isOpenPosMeasure_of_hasRightInvariantQuotientMeasure {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    {R : Subgroup G} [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    {ν : Measure (Quotient (QuotientGroup.rightRel R))}
    (hν : HasRightInvariantQuotientMeasure R ν) : ν.IsOpenPosMeasure := by
  let Q := Quotient (QuotientGroup.rightRel R)
  have hq : IsOpenQuotientMap (Quotient.mk'' : G → Q) := isOpenQuotientMap_rightCosetMk R
  have _ : SecondCountableTopology Q := hq.secondCountableTopology
  refine ⟨fun U hU ⟨q₀, hq₀⟩ hU0 ↦ ?_⟩
  obtain ⟨g₀, rfl⟩ := hq.surjective q₀
  have hcov : (⋃ g : G, (rightCosetMul R g) ⁻¹' U) = Set.univ := by
    ext q; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    obtain ⟨g, rfl⟩ := hq.surjective q
    exact ⟨g⁻¹ * g₀, by simpa [rightCosetMul_mk, mul_assoc] using hq₀⟩
  obtain ⟨t, ht_cnt, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun g : G ↦ (rightCosetMul R g) ⁻¹' U)
    (fun g ↦ hU.preimage (rightCosetHomeomorph R g).continuous)
  rw [hcov] at ht_cov
  refine hν.1 (Measure.measure_univ_eq_zero.mp (ht_cov ▸ (measure_biUnion_null_iff ht_cnt).mpr
    fun g _ ↦ ?_))
  have hm : Measurable (rightCosetMul R g) := (rightCosetHomeomorph R g).continuous.measurable
  have hmap := congrArg (fun m : Measure Q ↦ m U) (hν.2.2 g)
  rw [Measure.map_apply hm hU.measurableSet] at hmap; exact hmap.trans hU0

/-- Canonical right-coset stage map $((R \cap T) \backslash T) \times G \to R \backslash G$
sending $((R \cap T) t, g)$ to $R (t g)$. -/
def stageEmbed {G : Type u} [Group G] (T R : Subgroup G) :
    Quotient (QuotientGroup.rightRel (R.subgroupOf T)) → G →
      Quotient (QuotientGroup.rightRel R) :=
  fun q g ↦ Quotient.lift (fun t : T ↦ (Quotient.mk'' (t.1 * g) :
      Quotient (QuotientGroup.rightRel R))) (fun a b hab ↦ by
    change QuotientGroup.rightRel (R.subgroupOf T) a b at hab
    rw [QuotientGroup.rightRel_apply] at hab
    refine Quotient.sound' (QuotientGroup.rightRel_apply.mpr ?_)
    have hba : b.1 * a.1⁻¹ ∈ R := hab
    rwa [show b.1 * g * (a.1 * g)⁻¹ = b.1 * a.1⁻¹ by group]) q

/-- Evaluation of `stageEmbed` on a quotient class in $(R \cap T) \backslash T$. -/
@[simp, grind =]
theorem stageEmbed_mk {G : Type u} [Group G] (T R : Subgroup G) (t : T) (g : G) :
    stageEmbed T R (Quotient.mk'' t) g = Quotient.mk'' (t.1 * g) := rfl

/-- Left multiplication of the group argument in `stageEmbed` by $t_0 \in T$ shifts the coset
argument on $(R \cap T) \backslash T$ by right translation by $t_0$. -/
theorem stageEmbed_mul_left {G : Type u} [Group G] (T R : Subgroup G)
    (q : Quotient (QuotientGroup.rightRel (R.subgroupOf T))) (t₀ : T) (g : G) :
    stageEmbed T R q (t₀.1 * g) = stageEmbed T R (rightCosetMul (R.subgroupOf T) t₀ q) g := by
  induction q using Quotient.inductionOn' with
  | h t => simp [stageEmbed_mk, rightCosetMul_mk, mul_assoc]

/-- Right multiplication of the group argument in `stageEmbed` by $g_0 \in G$ intertwines with
right translation by $g_0$ on $R \backslash G$. -/
theorem stageEmbed_mul_right {G : Type u} [Group G] (T R : Subgroup G)
    (q : Quotient (QuotientGroup.rightRel (R.subgroupOf T))) (g g₀ : G) :
    stageEmbed T R q (g * g₀) = rightCosetMul R g₀ (stageEmbed T R q g) := by
  induction q using Quotient.inductionOn' with
  | h t => simp [stageEmbed_mk, rightCosetMul_mk, mul_assoc]

private lemma continuous_stageEmbed_uncurry {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (T R : Subgroup G) :
    Continuous (fun p : G × Quotient (QuotientGroup.rightRel (R.subgroupOf T)) ↦
      stageEmbed T R p.2 p.1) := by
  have hoq : IsOpenQuotientMap (Prod.map (id : G → G)
      (Quotient.mk'' : T → Quotient (QuotientGroup.rightRel (R.subgroupOf T)))) :=
    IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_rightCosetMk (R.subgroupOf T))
  rw [← hoq.continuous_comp_iff]
  change Continuous (fun p : G × T ↦ (Quotient.mk'' (p.2.1 * p.1) : _))
  exact continuous_quotient_mk'.comp ((continuous_subtype_val.comp continuous_snd).mul
      continuous_fst)

/-- Right-coset translation invariance of Bochner integrals against a right-invariant quotient
measure. -/
theorem integral_rightCosetMul_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : Subgroup G)
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    {ν : Measure (Quotient (QuotientGroup.rightRel R))}
    (hν : HasRightInvariantQuotientMeasure R ν) (g₀ : G)
    (φ : Quotient (QuotientGroup.rightRel R) → ℝ) :
    ∫ q, φ (rightCosetMul R g₀ q) ∂ν = ∫ q, φ q ∂ν := by
  have hme : ∫ y, φ y ∂(ν.map (rightCosetMul R g₀)) = ∫ x, φ (rightCosetMul R g₀ x) ∂ν :=
    (rightCosetHomeomorph R g₀).measurableEmbedding.integral_map (μ := ν) (g := φ)
  rw [hν.2.2 g₀] at hme; exact hme.symm

/-- Iterates a right-$T$-invariant quotient measure $\nu_T$ on $(R \cap T) \backslash T$ with a
right-$G$-invariant quotient measure $\nu_{T\backslash G}$ on $T \backslash G$ via Riesz–Markov to
produce a right-$G$-invariant quotient measure $\nu_G$ on $R \backslash G$. -/
theorem exists_stageQuotientMeasure {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    {T : Subgroup G} (hT_closed : IsClosed (T : Set G))
    {R : Subgroup G} (hRT : R ≤ T)
    [T2Space (Quotient (QuotientGroup.rightRel (R.subgroupOf T)))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel (R.subgroupOf T)))]
    [BorelSpace (Quotient (QuotientGroup.rightRel (R.subgroupOf T)))]
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    [T2Space (Quotient (QuotientGroup.rightRel T))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel T))]
    [BorelSpace (Quotient (QuotientGroup.rightRel T))]
    {νT : Measure (Quotient (QuotientGroup.rightRel (R.subgroupOf T)))}
    [IsFiniteMeasureOnCompacts νT]
    (hνT : HasRightInvariantQuotientMeasure (R.subgroupOf T) νT)
    {νTG : Measure (Quotient (QuotientGroup.rightRel T))} [IsFiniteMeasureOnCompacts νTG]
    (hνTG : HasRightInvariantQuotientMeasure T νTG) :
    ∃ νG : Measure (Quotient (QuotientGroup.rightRel R)),
      IsFiniteMeasureOnCompacts νG ∧
      HasRightInvariantQuotientMeasure R νG ∧
      ∀ (F : C_c(Quotient (QuotientGroup.rightRel R), ℝ))
        (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
        (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R q g) ∂νT) →
        ∫ x, F x ∂νG = ∫ y, Φ y ∂νTG := by
  let QRT := Quotient (QuotientGroup.rightRel (R.subgroupOf T))
  let QR := Quotient (QuotientGroup.rightRel R)
  let QT := Quotient (QuotientGroup.rightRel T)
  have hqR : IsOpenQuotientMap (Quotient.mk'' : G → QR) := isOpenQuotientMap_rightCosetMk R
  have hqT : IsOpenQuotientMap (Quotient.mk'' : G → QT) := isOpenQuotientMap_rightCosetMk T
  have hqRT : IsOpenQuotientMap (Quotient.mk'' : T → QRT) :=
    isOpenQuotientMap_rightCosetMk (R.subgroupOf T)
  have _ : LocallyCompactSpace QR := hqR.locallyCompactSpace
  have _ : LocallyCompactSpace QT := hqT.locallyCompactSpace
  have _ : SecondCountableTopology T := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : νT.IsOpenPosMeasure := isOpenPosMeasure_of_hasRightInvariantQuotientMeasure hνT
  have _ : νTG.IsOpenPosMeasure := isOpenPosMeasure_of_hasRightInvariantQuotientMeasure hνTG
  have hcl_T := hT_closed.isClosedEmbedding_subtypeVal
  have hfiber_supp (F : C_c(QR, ℝ)) {S : Set G} (hS : IsCompact S) :
      ∃ K : Set QRT, IsCompact K ∧ ∀ g ∈ S, ∀ q : QRT, q ∉ K → F (stageEmbed T R q g) = 0 := by
    obtain ⟨C, hC, hcov⟩ :=
      exists_isCompact_subset_image_openQuotient hqR F.hasCompactSupport.isCompact
    refine ⟨Quotient.mk'' '' (Subtype.val ⁻¹' (C * S⁻¹)),
      (hcl_T.isCompact_preimage (hC.mul hS.inv)).image hqRT.continuous, fun g hg q hqK ↦ ?_⟩
    by_contra hne; obtain ⟨t, rfl⟩ := hqRT.surjective q
    obtain ⟨c, hcC, hcg⟩ := hcov (subset_tsupport F hne)
    have hr : t.1 * g * c⁻¹ ∈ R := QuotientGroup.rightRel_apply.mp (Quotient.exact' hcg)
    let t' : T := ⟨(t.1 * g * c⁻¹)⁻¹ * t.1, T.mul_mem (T.inv_mem (hRT hr)) t.2⟩
    refine hqK ⟨t', ⟨c, hcC, g⁻¹, Set.inv_mem_inv.mpr hg,
        by change c * g⁻¹ = (t.1 * g * c⁻¹)⁻¹ * t.1; group⟩,
      Quotient.sound' (QuotientGroup.rightRel_apply.mpr ?_)⟩
    change t.1 * t'.1⁻¹ ∈ R
    rwa [show t.1 * t'.1⁻¹ = t.1 * g * c⁻¹ by change t.1 * ((t.1 * g * c⁻¹)⁻¹ * t.1)⁻¹ = _; group]
  have hfiber_int (F : C_c(QR, ℝ)) (g : G) : Integrable (fun q : QRT ↦ F (stageEmbed T R q g)) νT
      := by
    obtain ⟨K, hK, hK0⟩ := hfiber_supp F isCompact_singleton
    refine (F.continuous.comp ((continuous_stageEmbed_uncurry T R).comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun q hq ↦ ?_)
    by_contra hqK; exact hq (hK0 g rfl q hqK)
  let push : C_c(QR, ℝ) → C_c(QT, ℝ) := fun F ↦
    ⟨⟨Quotient.lift (fun g : G ↦ ∫ q, F (stageEmbed T R q g) ∂νT) fun a b hab ↦ by
        obtain ⟨t₀, ht₀⟩ : ∃ t₀ : T, b = t₀.1 * a :=
          ⟨⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp hab⟩, (inv_mul_cancel_right b a).symm⟩
        rw [ht₀]; simp_rw [stageEmbed_mul_left]
        exact (integral_rightCosetMul_eq (R.subgroupOf T) hνT t₀
          fun q ↦ F (stageEmbed T R q a)).symm,
      hqT.isQuotientMap.continuous_iff.mpr <| continuous_iff_continuousAt.mpr fun g₀ ↦ by
        obtain ⟨S, hS_comp, hS_nhds⟩ := exists_compact_mem_nhds g₀
        obtain ⟨K, hK, hK0⟩ := hfiber_supp F hS_comp
        have hcont_fn : ContinuousOn (Function.uncurry fun (g : G) (q : QRT) ↦
            F (stageEmbed T R q g)) (S ×ˢ Set.univ) :=
          (F.continuous.comp (continuous_stageEmbed_uncurry T R)).continuousOn
        exact (continuousOn_integral_of_compact_support (μ := νT) hK hcont_fn
          fun g q hg hq ↦ hK0 g hg q hq).continuousAt hS_nhds⟩, by
      obtain ⟨C, hC, hcov⟩ :=
        exists_isCompact_subset_image_openQuotient hqR F.hasCompactSupport.isCompact
      refine HasCompactSupport.of_support_subset_isCompact (hC.image hqT.continuous) fun y hy ↦ ?_
      obtain ⟨g, rfl⟩ := hqT.surjective y; by_contra hnot; apply hy
      change ∫ q, F (stageEmbed T R q g) ∂νT = 0
      refine integral_eq_zero_of_ae (Eventually.of_forall fun q ↦ ?_)
      by_contra hne; obtain ⟨t, rfl⟩ := hqRT.surjective q
      obtain ⟨c, hcC, hcg⟩ := hcov (subset_tsupport F hne)
      have hr : t.1 * g * c⁻¹ ∈ R := QuotientGroup.rightRel_apply.mp (Quotient.exact' hcg)
      refine hnot ⟨c, hcC, Quotient.sound' (QuotientGroup.rightRel_apply.mpr ?_)⟩
      rw [show g * c⁻¹ = t.1⁻¹ * (t.1 * g * c⁻¹) by group]
      exact T.mul_mem (T.inv_mem t.2) (hRT hr)⟩
  have hpush_mk (F : C_c(QR, ℝ)) (g : G) : push F (Quotient.mk'' g) =
      ∫ q, F (stageEmbed T R q g) ∂νT := rfl
  let Λ : C_c(QR, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun F ↦ ∫ y, push F y ∂νTG
      map_add' := fun F₁ F₂ ↦ by
        rw [show push (F₁ + F₂) = push F₁ + push F₂ by
          ext y; obtain ⟨g, rfl⟩ := hqT.surjective y
          exact integral_add (hfiber_int F₁ g) (hfiber_int F₂ g)]
        exact integral_add
          ((push F₁).continuous.integrable_of_hasCompactSupport (push F₁).hasCompactSupport)
          ((push F₂).continuous.integrable_of_hasCompactSupport (push F₂).hasCompactSupport)
      map_smul' := fun c F ↦ by
        rw [show push (c • F) = c • push F by
          ext y; obtain ⟨g, rfl⟩ := hqT.surjective y; exact integral_const_mul c _]
        exact integral_const_mul c _
      monotone' := fun F₁ F₂ hle ↦
        integral_mono
          ((push F₁).continuous.integrable_of_hasCompactSupport (push F₁).hasCompactSupport)
          ((push F₂).continuous.integrable_of_hasCompactSupport (push F₂).hasCompactSupport)
          fun y ↦ by
            obtain ⟨g, rfl⟩ := hqT.surjective y
            exact integral_mono (hfiber_int F₁ g) (hfiber_int F₂ g) fun q ↦ hle _ }
  let νG : Measure QR := RealRMK.rieszMeasure Λ
  have _ : νG.Regular := RealRMK.regular_rieszMeasure Λ
  refine ⟨νG, inferInstance, ⟨?_, inferInstance, fun g₀ ↦ ?_⟩, fun F Φ hΦ ↦ ?_⟩
  · intro h0
    obtain ⟨F0, hF0_cs, hF0_nn, hF0_1⟩ := exists_continuous_nonneg_pos (Quotient.mk'' (1 : G) : QR)
    let F0c : C_c(QR, ℝ) := ⟨F0, hF0_cs⟩
    have hphi_pos : push F0c (Quotient.mk'' (1 : G)) ≠ 0 := by
      rw [hpush_mk]; obtain ⟨K, hK, hK0⟩ := hfiber_supp F0c isCompact_singleton
      refine ne_of_gt <| (F0.continuous.comp ((continuous_stageEmbed_uncurry T R).comp
        (continuous_const.prodMk continuous_id))).integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (x := Quotient.mk'' (1 : T))
        (HasCompactSupport.of_support_subset_isCompact hK fun q hq ↦ by
          by_contra hqK; exact hq (hK0 1 rfl q hqK)) (fun _ ↦ hF0_nn _) ?_
      change F0 (stageEmbed T R (Quotient.mk'' (1 : T)) 1) ≠ 0; simpa [stageEmbed_mk] using hF0_1
    have hpos : 0 < ∫ y, push F0c y ∂νTG :=
      (push F0c).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (push F0c).hasCompactSupport
        (fun y ↦ by obtain ⟨g, rfl⟩ := hqT.surjective y; exact integral_nonneg fun _ ↦ hF0_nn _)
        hphi_pos
    have h1 := RealRMK.integral_rieszMeasure Λ F0c
    rw [show RealRMK.rieszMeasure Λ = 0 from h0, integral_zero_measure] at h1
    change (0 : ℝ) = ∫ y, push F0c y ∂νTG at h1; linarith
  · have _ : (νG.map (rightCosetMul R g₀)).Regular :=
      Measure.Regular.map (μ := νG) (rightCosetHomeomorph R g₀)
    refine Measure.ext_of_integral_eq_on_compactlySupported fun F ↦ ?_
    rw [show (rightCosetMul R g₀ : _ → _) = (rightCosetHomeomorph R g₀).toMeasurableEquiv from rfl,
      integral_map_equiv (rightCosetHomeomorph R g₀).toMeasurableEquiv F,
      RealRMK.integral_rieszMeasure Λ F]
    let F' : C_c(QR, ℝ) :=
      ⟨⟨fun x ↦ F (rightCosetHomeomorph R g₀ x),
        F.continuous.comp (rightCosetHomeomorph R g₀).continuous⟩,
       F.hasCompactSupport.comp_homeomorph (rightCosetHomeomorph R g₀)⟩
    have h1 : ∫ x, F ((rightCosetHomeomorph R g₀).toMeasurableEquiv x) ∂νG = Λ F' :=
      RealRMK.integral_rieszMeasure Λ F'
    rw [h1]
    change ∫ y, push F' y ∂νTG = ∫ y, push F y ∂νTG
    rw [show (fun y ↦ push F' y) = (fun y ↦ push F (rightCosetMul T g₀ y)) by
      funext y; obtain ⟨g, rfl⟩ := hqT.surjective y; rw [rightCosetMul_mk, hpush_mk, hpush_mk]
      exact integral_congr_ae (Eventually.of_forall fun q ↦ by
        change F (rightCosetMul R g₀ (stageEmbed T R q g)) = F (stageEmbed T R q (g * g₀))
        rw [stageEmbed_mul_right])]
    exact integral_rightCosetMul_eq T hνTG g₀ (push F)
  · rw [RealRMK.integral_rieszMeasure Λ F]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      obtain ⟨g, rfl⟩ := hqT.surjective y; rw [hpush_mk, hΦ g])

end StageMeasure

/-! ### Locally profinite $(T, K)$-double cosets and smooth slice decompositions -/

section DoubleCosets

/-- Every $f \in C_c^\infty(R \backslash G, \chi)$ on a locally profinite group $G$ is
right-invariant under some compact open subgroup $K \le G$. -/
theorem exists_compact_openSubgroup_rightInv {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {R : Subgroup G} {χ : R →* ℂ} (f : compactEquivSmoothSubmodule R χ) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ ∀ (g : G) (k : K), f.1 (g * k.1) = f.1 g := by
  obtain ⟨hlc, hL, C, hC, hs⟩ := mem_compactEquivSmoothSubmodule_iff.mp f.2
  obtain ⟨K₀, hK₀_comp, _⟩ :=
    TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
      (G := G) Filter.univ_mem
  obtain ⟨V, hVo, h1V, hV⟩ := hlc.exists_isOpen_forall_mem_mul_right_eq
    (hC.mul (isCompact_iff_compactSpace.mpr hK₀_comp)) (1 : G) continuous_id.continuousAt
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
      (G := G) ((hVo.inter K₀.isOpen).mem_nhds ⟨h1V, K₀.one_mem⟩)
  refine ⟨K, isCompact_iff_compactSpace.mpr hK_comp, fun g k ↦ ?_⟩
  by_cases hg : g ∈ (R : Set G) * C
  · obtain ⟨r, hr, c, hc, rfl⟩ := hg
    rw [mul_assoc, hL ⟨r, hr⟩, hL ⟨r, hr⟩]
    simpa using congrArg (χ ⟨r, hr⟩ * ·)
      (hV k.1 (hK_sub k.2).1 c ⟨c, hc, 1, K₀.one_mem, mul_one c⟩)
  · by_cases hgk : g * k.1 ∈ (R : Set G) * C
    · obtain ⟨r, hr, c, hc, hrc⟩ := hgk
      have hg_eq : g = r * (c * k.1⁻¹) := by
        calc g = (g * k.1) * k.1⁻¹ := (mul_inv_cancel_right g k.1).symm
          _ = r * (c * k.1⁻¹) := by rw [← hrc, mul_assoc]
      rw [← hrc, hg_eq, hL ⟨r, hr⟩, hL ⟨r, hr⟩]
      have hEq := hV k.1 (hK_sub k.2).1 (c * k.1⁻¹) ⟨c, hc, k.1⁻¹, K₀.inv_mem (hK_sub k.2).2, rfl⟩
      dsimp only [id_eq] at hEq; rw [inv_mul_cancel_right, mul_one] at hEq
      exact congrArg (χ ⟨r, hr⟩ * ·) hEq
    · rw [show f.1 g = 0 by by_contra hne; exact hg (hs hne),
        show f.1 (g * k.1) = 0 by by_contra hne; exact hgk (hs hne)]

private lemma isLocallyConstant_of_rightInv_openSubgroup {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {K : OpenSubgroup G} {f : G → ℂ}
    (hinv : ∀ (g : G) (k : K), f (g * k.1) = f g) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_eventually_eq f).mpr fun g ↦
    Filter.mem_of_superset (((Homeomorph.mulLeft g).isOpenMap _ K.isOpen).mem_nhds
      ⟨1, K.one_mem, mul_one g⟩) fun x ⟨k, hk, hgk⟩ ↦ by
      change f x = f g; have hgk' : g * k = x := hgk; rw [← hgk']; exact hinv g ⟨k, hk⟩

/-- Conjugate open subgroup $g K g^{-1}$ of an open subgroup $K \le G$. -/
def conjOpenSubgroup {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g : G) (K : OpenSubgroup G) : OpenSubgroup G where
  carrier := {x : G | g⁻¹ * x * g ∈ K}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb ↦ by
    change g⁻¹ * (a * b) * g ∈ K
    rw [show g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) by group]; exact K.mul_mem ha hb
  inv_mem' := fun {a} ha ↦ by
    change g⁻¹ * a⁻¹ * g ∈ K; rw [show g⁻¹ * a⁻¹ * g = (g⁻¹ * a * g)⁻¹ by group]; exact K.inv_mem ha
  isOpen' := K.isOpen.preimage ((continuous_const.mul continuous_id).mul continuous_const)

/-- Membership in `conjOpenSubgroup g K` is equivalent to $g^{-1} x g \in K$. -/
@[simp, grind =]
theorem mem_conjOpenSubgroup_iff {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g : G) (K : OpenSubgroup G) (x : G) :
    x ∈ conjOpenSubgroup g K ↔ g⁻¹ * x * g ∈ K := Iff.rfl

/-- Conjugating a compact open subgroup $K \le G$ by $g \in G$ yields a compact subgroup. -/
theorem isCompact_conjOpenSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (g : G) {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) :
    IsCompact ((conjOpenSubgroup g K : Subgroup G) : Set G) := by
  rw [show ((conjOpenSubgroup g K : Subgroup G) : Set G) = (fun k ↦ g * k * g⁻¹) '' (K : Set G) by
    ext x; refine ⟨fun hx ↦ ⟨g⁻¹ * x * g, hx, by group⟩, fun ⟨k, hk, hx⟩ ↦ ?_⟩
    rw [← hx]; change g⁻¹ * (g * k * g⁻¹) * g ∈ K; simpa [mul_assoc] using hk]
  exact hK.image ((continuous_const.mul continuous_id).mul continuous_const)

/-- The $(T, K)$-double coset $T g_0 K \subseteq G$. -/
def dcoset {G : Type u} [Group G] [TopologicalSpace G]
    (T : Subgroup G) (K : OpenSubgroup G) (g₀ : G) : Set G :=
  {x : G | ∃ (t : T) (k : K), x = t.1 * g₀ * k.1}

/-- Membership criterion for the $(T, K)$-double coset `dcoset T K g₀`. -/
@[simp, grind =]
theorem mem_dcoset_iff {G : Type u} [Group G] [TopologicalSpace G]
    (T : Subgroup G) (K : OpenSubgroup G) (g₀ x : G) :
    x ∈ dcoset T K g₀ ↔ ∃ (t : T) (k : K), x = t.1 * g₀ * k.1 := Iff.rfl

/-- Quotient image of $T g_0 K$ inside $T \backslash G$. -/
def dcosetQ {G : Type u} [Group G] [TopologicalSpace G]
    (T : Subgroup G) (K : OpenSubgroup G) (g₀ : G) :
    Set (Quotient (QuotientGroup.rightRel T)) :=
  (Quotient.mk'' : G → Quotient (QuotientGroup.rightRel T)) '' ((g₀ * ·) '' (K : Set G))

/-- A coset $T x$ belongs to `dcosetQ T K g₀` if and only if $x \in T g_0 K$. -/
@[simp, grind =]
theorem mem_dcosetQ_mk_iff {G : Type u} [Group G] [TopologicalSpace G]
    (T : Subgroup G) (K : OpenSubgroup G) (g₀ x : G) :
    (Quotient.mk'' x : Quotient (QuotientGroup.rightRel T)) ∈ dcosetQ T K g₀ ↔
      x ∈ dcoset T K g₀ := by
  refine ⟨fun ⟨_, ⟨k, hk, rfl⟩, hq⟩ ↦ ?_, fun ⟨t, k, hx⟩ ↦ ?_⟩
  · exact ⟨⟨x * (g₀ * k)⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact' hq)⟩,
      ⟨k, hk⟩, by group⟩
  · rw [hx]
    refine ⟨g₀ * k.1, ⟨k.1, k.2, rfl⟩, Quotient.sound' (QuotientGroup.rightRel_apply.mpr ?_)⟩
    rw [show t.1 * g₀ * k.1 * (g₀ * k.1)⁻¹ = t.1 by group]; exact t.2

/-- The quotient image `dcosetQ T K g₀` of a $(T, K)$-double coset is open in $T \backslash G$. -/
theorem isOpen_dcosetQ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (T : Subgroup G) (K : OpenSubgroup G) (g₀ : G) : IsOpen (dcosetQ T K g₀) :=
  (isOpenQuotientMap_rightCosetMk T).isOpenMap _ ((Homeomorph.mulLeft g₀).isOpenMap _ K.isOpen)

private lemma isCompact_dcosetQ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (T : Subgroup G) {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) (g₀ : G) :
    IsCompact (dcosetQ T K g₀) :=
  (hK.image (continuous_const.mul continuous_id)).image continuous_quotient_mk'

/-- Two $(T, K)$-double cosets coincide whenever the representative of one belongs to the other. -/
theorem dcoset_eq_of_mem {G : Type u} [Group G] [TopologicalSpace G]
    {T : Subgroup G} {K : OpenSubgroup G} {g₁ g₂ : G} (h : g₁ ∈ dcoset T K g₂) :
    dcoset T K g₁ = dcoset T K g₂ := by
  obtain ⟨t₀, k₀, rfl⟩ := h; ext x
  refine ⟨fun ⟨t, k, hx⟩ ↦ ⟨t * t₀, k₀ * k, by rw [hx]; simp [mul_assoc]⟩,
    fun ⟨t, k, hx⟩ ↦ ⟨t * t₀⁻¹, k₀⁻¹ * k, ?_⟩⟩
  rw [hx]; change t.1 * g₂ * k.1 = (t.1 * t₀.1⁻¹) * (t₀.1 * g₂ * k₀.1) * (k₀.1⁻¹ * k.1); group

private lemma dcoset_eq_or_disjoint {G : Type u} [Group G] [TopologicalSpace G]
    (T : Subgroup G) (K : OpenSubgroup G) (g₁ g₂ : G) :
    dcoset T K g₁ = dcoset T K g₂ ∨ Disjoint (dcoset T K g₁) (dcoset T K g₂) := by
  by_cases h : (dcoset T K g₁ ∩ dcoset T K g₂).Nonempty
  · obtain ⟨_, hx₁, hx₂⟩ := h
    exact Or.inl ((dcoset_eq_of_mem hx₁).symm.trans (dcoset_eq_of_mem hx₂))
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

/-- Open stabilizer subgroup $T \cap g_0 K g_0^{-1}$ of $T$. -/
def stabSubgroup {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (T : Subgroup G) (K : OpenSubgroup G) (g₀ : G) : OpenSubgroup T where
  carrier := {t : T | g₀⁻¹ * t.1 * g₀ ∈ K}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb ↦ by
    change g₀⁻¹ * (a.1 * b.1) * g₀ ∈ K
    rw [show g₀⁻¹ * (a.1 * b.1) * g₀ = (g₀⁻¹ * a.1 * g₀) * (g₀⁻¹ * b.1 * g₀) by group]
    exact K.mul_mem ha hb
  inv_mem' := fun {a} ha ↦ by
    change g₀⁻¹ * a.1⁻¹ * g₀ ∈ K
    rw [show g₀⁻¹ * a.1⁻¹ * g₀ = (g₀⁻¹ * a.1 * g₀)⁻¹ by group]; exact K.inv_mem ha
  isOpen' := K.isOpen.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)

/-- An element $t \in T$ belongs to `stabSubgroup T K g₀` if and only if $g_0^{-1} t g_0 \in K$. -/
@[simp, grind =]
theorem mem_stabSubgroup_iff {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (T : Subgroup G) (K : OpenSubgroup G) (g₀ : G) (t : T) :
    t ∈ stabSubgroup T K g₀ ↔ g₀⁻¹ * t.1 * g₀ ∈ K := Iff.rfl

/-- For a closed subgroup $T \le G$ and compact open subgroup $K \le G$, the slice stabilizer
`stabSubgroup T K g₀` is compact in $T$. -/
theorem isCompact_stabSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {T : Subgroup G} (hT_closed : IsClosed (T : Set G))
    {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) (g₀ : G) :
    IsCompact ((stabSubgroup T K g₀ : Subgroup T) : Set T) :=
  hT_closed.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_conjOpenSubgroup g₀ hK)

/-- Changing double-coset representative $g_0' = t_0 g_0 k_0$ conjugates `stabSubgroup T K g₀'`
into `stabSubgroup T K g₀` by $t_0^{-1} (\cdot) t_0$. -/
theorem stabSubgroup_conj_mem {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {T : Subgroup G} {K : OpenSubgroup G} {g₀ g₀' : G} {t₀ : T} {k₀ : K}
    (hg : g₀' = t₀.1 * g₀ * k₀.1) (v' : stabSubgroup T K g₀') :
    t₀⁻¹ * v'.1 * t₀ ∈ stabSubgroup T K g₀ := by
  let u : G := v'.1.1; have hv' : g₀'⁻¹ * u * g₀' ∈ K := v'.2; rw [hg] at hv'
  change g₀⁻¹ * (t₀.1⁻¹ * u * t₀.1) * g₀ ∈ K
  rw [show g₀⁻¹ * (t₀.1⁻¹ * u * t₀.1) * g₀ =
    k₀.1 * ((t₀.1 * g₀ * k₀.1)⁻¹ * u * (t₀.1 * g₀ * k₀.1)) * k₀.1⁻¹ by group]
  exact K.mul_mem (K.mul_mem k₀.2 hv') (K.inv_mem k₀.2)

private lemma exists_finset_dcoset_dedup {G : Type u} [Group G] [TopologicalSpace G]
    (T : Subgroup G) (K : OpenSubgroup G) (s : Finset G) :
    ∃ J ⊆ s, (∀ g₁ ∈ J, ∀ g₂ ∈ J, g₁ ≠ g₂ → Disjoint (dcoset T K g₁) (dcoset T K g₂)) ∧
      (⋃ g ∈ J, dcoset T K g) = ⋃ g ∈ s, dcoset T K g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨J, hJs, hJ_disj, hJ_eq⟩ := ih
    by_cases hex : ∃ g ∈ J, dcoset T K a = dcoset T K g
    · obtain ⟨g, hgJ, hag⟩ := hex
      refine ⟨J, hJs.trans (Finset.subset_insert a s), hJ_disj, ?_⟩
      rw [Finset.set_biUnion_insert, ← hJ_eq, hag]
      exact (Set.union_eq_right.mpr (Set.subset_biUnion_of_mem hgJ)).symm
    · refine ⟨insert a J, Finset.insert_subset_insert a hJs, fun g₁ hg₁ g₂ hg₂ hne ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hg₁ with rfl | hg₁J <;>
          rcases Finset.mem_insert.mp hg₂ with rfl | hg₂J
        · exact absurd rfl hne
        · exact (dcoset_eq_or_disjoint T K g₁ g₂).resolve_left fun hEq ↦ hex ⟨g₂, hg₂J, hEq⟩
        · exact ((dcoset_eq_or_disjoint T K g₂ g₁).resolve_left
            fun hEq ↦ hex ⟨g₁, hg₁J, hEq⟩).symm
        · exact hJ_disj g₁ hg₁J g₂ hg₂J hne
      · rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, hJ_eq]

/-- Any set of the form $T \cdot C$ with $C \subseteq G$ compact is covered by finitely many
pairwise disjoint $(T, K)$-double cosets. -/
theorem exists_finset_dcoset_cover {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (T : Subgroup G) (K : OpenSubgroup G) {C : Set G} (hC : IsCompact C) :
    ∃ J : Finset G, (∀ g₁ ∈ J, ∀ g₂ ∈ J, g₁ ≠ g₂ → Disjoint (dcoset T K g₁) (dcoset T K g₂)) ∧
      (T : Set G) * C ⊆ ⋃ g₀ ∈ J, dcoset T K g₀ := by
  classical
  obtain ⟨s, hs⟩ := (hC.image continuous_quotient_mk').elim_finite_subcover
    (fun g : G ↦ dcosetQ T K g) (fun g ↦ isOpen_dcosetQ T K g) fun y ⟨c, _, hcy⟩ ↦
      Set.mem_iUnion.mpr ⟨c, hcy ▸ (mem_dcosetQ_mk_iff T K c c).mpr ⟨1, 1, by simp⟩⟩
  obtain ⟨J, _, hJ_disj, hJ_eq⟩ := exists_finset_dcoset_dedup T K s
  refine ⟨J, hJ_disj, fun x ⟨t, ht, c, hc, htc⟩ ↦ ?_⟩
  rw [hJ_eq]; obtain ⟨g, hgs, hcg⟩ := Set.mem_iUnion₂.mp (hs ⟨c, hc, rfl⟩)
  obtain ⟨t', k', hck⟩ := (mem_dcosetQ_mk_iff T K g c).mp hcg
  exact Set.mem_biUnion hgs ⟨⟨t, ht⟩ * t', k', by rw [← htc, hck]; simp [mul_assoc]⟩

/-- Every $(T, K)$-double coset with $K$ compact open refines into finitely many pairwise disjoint
$(T, K')$-double cosets for any open subgroup $K' \subseteq K$. -/
theorem exists_finset_dcoset_refine {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (T : Subgroup G) {K K' : OpenSubgroup G}
    (hK : IsCompact (K : Set G)) (hKK' : (K' : Set G) ⊆ (K : Set G)) (g₀ : G) :
    ∃ A : Finset K,
      (∀ k₁ ∈ A, ∀ k₂ ∈ A, k₁ ≠ k₂ → Disjoint (dcoset T K' (g₀ * k₁.1)) (dcoset T K' (g₀ * k₂.1))) ∧
      dcoset T K g₀ = ⋃ k ∈ A, dcoset T K' (g₀ * k.1) := by
  classical
  obtain ⟨s, hs⟩ := (isCompact_dcosetQ T hK g₀).elim_finite_subcover
    (fun k : K ↦ dcosetQ T K' (g₀ * k.1)) (fun k ↦ isOpen_dcosetQ T K' (g₀ * k.1))
    fun y ⟨_, ⟨k, hk, hx⟩, hy⟩ ↦ Set.mem_iUnion.mpr ⟨⟨k, hk⟩, by
      rw [← hy, ← hx]; exact (mem_dcosetQ_mk_iff T K' _ _).mpr ⟨1, 1, by simp⟩⟩
  obtain ⟨J, hJs, hJ_disj, hJ_eq⟩ :=
    exists_finset_dcoset_dedup T K' (s.image fun k : K ↦ g₀ * k.1)
  let A : Finset K := s.filter fun k ↦ g₀ * k.1 ∈ J
  have hJA : J = A.image (fun k : K ↦ g₀ * k.1) := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨k, hks, rfl⟩ := Finset.mem_image.mp (hJs hx)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hks, hx⟩, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hk).2
  refine ⟨A, fun k₁ hk₁ k₂ hk₂ hne ↦ hJ_disj _ (hJA ▸ Finset.mem_image_of_mem _ hk₁) _
    (hJA ▸ Finset.mem_image_of_mem _ hk₂) (fun hEq ↦ hne (Subtype.ext (mul_left_cancel hEq))),
    Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨k, hks, hxk⟩ := Set.mem_iUnion₂.mp (hs ((mem_dcosetQ_mk_iff T K g₀ x).mpr hx))
    have hmem : x ∈ ⋃ y ∈ J, dcoset T K' y := hJ_eq.symm ▸
      Set.mem_biUnion (Finset.mem_image_of_mem _ hks) ((mem_dcosetQ_mk_iff T K' _ _).mp hxk)
    rwa [hJA, Finset.set_biUnion_finset_image] at hmem
  · exact Set.iUnion₂_subset fun k _ _ ⟨t, k', hEq⟩ ↦
      ⟨t, ⟨k.1 * k'.1, K.mul_mem k.2 (hKK' k'.2)⟩, by rw [hEq]; simp [mul_assoc]⟩

/-- Extension of a function $\varphi : T \to \mathbb{C}$ to $T g_0 K$ by right-$K$-invariance and
zero outside $T g_0 K$. -/
noncomputable def extFun {G : Type u} [Group G] [TopologicalSpace G]
    (T : Subgroup G) (K : OpenSubgroup G) (g₀ : G) (φ : T → ℂ) (x : G) : ℂ := by
  classical exact if h : x ∈ dcoset T K g₀ then φ h.choose else 0

/-- On the double coset $T g_0 K$, `extFun T K g₀ φ` evaluates `t.1 * g₀ * k.1` to `φ t` whenever
`φ` is right-invariant under `stabSubgroup T K g₀`. -/
theorem extFun_apply_mul {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Subgroup G} {K : OpenSubgroup G} {g₀ : G} {φ : T → ℂ}
    (hφ : ∀ (t : T) (v : stabSubgroup T K g₀), φ (t * v.1) = φ t) (t : T) (k : K) :
    extFun T K g₀ φ (t.1 * g₀ * k.1) = φ t := by
  classical
  have hmem : t.1 * g₀ * k.1 ∈ dcoset T K g₀ := ⟨t, k, rfl⟩
  simp only [extFun, dite_eq_left_of_eq_true (eq_true hmem)]
  obtain ⟨k', hk'⟩ := hmem.choose_spec
  have hv : t⁻¹ * hmem.choose ∈ stabSubgroup T K g₀ := by
    change g₀⁻¹ * (t.1⁻¹ * hmem.choose.1) * g₀ ∈ K
    rw [show g₀⁻¹ * (t.1⁻¹ * hmem.choose.1) * g₀ = k.1 * k'.1⁻¹ by
      calc g₀⁻¹ * (t.1⁻¹ * hmem.choose.1) * g₀
          = g₀⁻¹ * t.1⁻¹ * (hmem.choose.1 * g₀ * k'.1) * k'.1⁻¹ := by group
        _ = g₀⁻¹ * t.1⁻¹ * (t.1 * g₀ * k.1) * k'.1⁻¹ := by rw [← hk']
        _ = k.1 * k'.1⁻¹ := by group]
    exact K.mul_mem k.2 (K.inv_mem k'.2)
  rw [show hmem.choose = t * (⟨t⁻¹ * hmem.choose, hv⟩ : stabSubgroup T K g₀).1 by
    change hmem.choose = t * (t⁻¹ * hmem.choose); group, hφ t ⟨t⁻¹ * hmem.choose, hv⟩]

/-- Outside the double coset $T g_0 K$, `extFun T K g₀ φ` vanishes. -/
theorem extFun_apply_of_notMem {G : Type u} [Group G] [TopologicalSpace G]
    {T : Subgroup G} {K : OpenSubgroup G} {g₀ : G} {φ : T → ℂ} {x : G}
    (hx : x ∉ dcoset T K g₀) : extFun T K g₀ φ x = 0 := by
  classical simp only [extFun, dite_eq_right_of_eq_false (eq_false hx)]

/-- Pointwise evaluation of a finite sum in `compactEquivSmoothSubmodule R χ`. -/
theorem coe_finset_sum_smooth {G : Type u} [Group G] [TopologicalSpace G]
    {R : Subgroup G} {χ : R →* ℂ} {ι : Type*} (s : Finset ι)
    (F : ι → compactEquivSmoothSubmodule R χ) (x : G) :
    (∑ i ∈ s, F i).1 x = ∑ i ∈ s, (F i).1 x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih

section SmoothSlice

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Smooth slice restriction $f \mapsto (t \mapsto f(t g_0))$ from
$C_c^\infty(R \backslash G, \chi)$ to $C_c^\infty((R \cap T) \backslash T, \chi|_T)$. -/
def sliceSmooth {T : Subgroup G} (hT_closed : IsClosed (T : Set G))
    {R : Subgroup G} (hRT : R ≤ T) {χ : R →* ℂ} (g₀ : G) :
    compactEquivSmoothSubmodule R χ →ₗ[ℂ]
      compactEquivSmoothSubmodule (R.subgroupOf T)
        (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom) where
  toFun f :=
    ⟨fun t ↦ f.1 (t.1 * g₀),
      f.2.1.comp_continuous (continuous_subtype_val.mul continuous_const),
      fun r t ↦ by
        change f.1 ((r.1.1 * t.1) * g₀) = χ ⟨r.1.1, r.2⟩ * f.1 (t.1 * g₀)
        rw [mul_assoc, f.2.2.1 ⟨r.1.1, r.2⟩ (t.1 * g₀)],
      by
        obtain ⟨C, hC, hs⟩ := f.2.2.2
        refine ⟨Subtype.val ⁻¹' (C * {g₀⁻¹}),
          hT_closed.isClosedEmbedding_subtypeVal.isCompact_preimage (hC.mul isCompact_singleton),
          fun t ht ↦ ?_⟩
        obtain ⟨r, hr, c, hc, hrc⟩ := hs ht
        have hrc' : r * c = t.1 * g₀ := hrc
        exact ⟨⟨r, hRT hr⟩, hr, ⟨r⁻¹ * t.1, T.mul_mem (T.inv_mem (hRT hr)) t.2⟩,
          ⟨c, hc, g₀⁻¹, rfl, by calc c * g₀⁻¹ = (r⁻¹ * (r * c)) * g₀⁻¹ := by group
            _ = (r⁻¹ * (t.1 * g₀)) * g₀⁻¹ := by rw [hrc']
            _ = r⁻¹ * t.1 := by group⟩,
          by ext; change r * (r⁻¹ * t.1) = t.1; group⟩⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Pointwise evaluation of `sliceSmooth` at $t \in T$ equals $f(t g_0)$. -/
@[grind =]
theorem sliceSmooth_apply {T : Subgroup G} (hT_closed : IsClosed (T : Set G))
    {R : Subgroup G} (hRT : R ≤ T) {χ : R →* ℂ} (g₀ : G)
    (f : compactEquivSmoothSubmodule R χ) (t : T) :
    (sliceSmooth hT_closed hRT g₀ f).1 t = f.1 (t.1 * g₀) := rfl

/-- If $f \in C_c^\infty(R \backslash G, \chi)$ is right-$K$-invariant, then `sliceSmooth` at
$g_0$ is right-invariant under `stabSubgroup T K g₀`. -/
theorem sliceSmooth_stabInv {T : Subgroup G} (hT_closed : IsClosed (T : Set G))
    {R : Subgroup G} (hRT : R ≤ T) {χ : R →* ℂ} {K : OpenSubgroup G} (g₀ : G)
    {f : compactEquivSmoothSubmodule R χ} (hfK : ∀ (g : G) (k : K), f.1 (g * k.1) = f.1 g)
    (t : T) (v : stabSubgroup T K g₀) :
    (sliceSmooth hT_closed hRT g₀ f).1 (t * v.1) = (sliceSmooth hT_closed hRT g₀ f).1 t := by
  rw [sliceSmooth_apply, sliceSmooth_apply]
  change f.1 (t.1 * v.1.1 * g₀) = f.1 (t.1 * g₀)
  rw [mul_assoc, show v.1.1 * g₀ = g₀ * (g₀⁻¹ * v.1.1 * g₀) by group, ← mul_assoc]
  exact hfK (t.1 * g₀) ⟨g₀⁻¹ * v.1.1 * g₀, v.2⟩

/-- Extension of a stabilizer-invariant smooth slice
$\varphi \in C_c^\infty((R \cap T) \backslash T, \chi|_T)^{T \cap g_0 K g_0^{-1}}$ to an element of
$C_c^\infty(R \backslash G, \chi)$ supported in $T g_0 K$. -/
noncomputable def extSmooth {T R : Subgroup G} (hRT : R ≤ T) (χ : R →* ℂ)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g₀ : G)
    (φ : compactEquivSmoothSubmodule (R.subgroupOf T)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom))
    (hφ : ∀ (t : T) (v : stabSubgroup T K g₀), φ.1 (t * v.1) = φ.1 t) :
    compactEquivSmoothSubmodule R χ :=
  ⟨extFun T K g₀ φ.1, by
    have hright (x : G) (k : K) : extFun T K g₀ φ.1 (x * k.1) = extFun T K g₀ φ.1 x := by
      by_cases hx : x ∈ dcoset T K g₀
      · obtain ⟨t, k₀, rfl⟩ := hx
        rw [mul_assoc, show k₀.1 * k.1 = (k₀ * k).1 from rfl,
          extFun_apply_mul hφ t (k₀ * k), extFun_apply_mul hφ t k₀]
      · rw [extFun_apply_of_notMem fun ⟨t, k₀, hEq⟩ ↦ hx ⟨t, k₀ * k⁻¹, by
            calc x = (x * k.1) * k.1⁻¹ := (mul_inv_cancel_right x k.1).symm
              _ = t.1 * g₀ * (k₀ * k⁻¹).1 := by rw [hEq]; simp [mul_assoc]⟩,
          extFun_apply_of_notMem hx]
    refine ⟨isLocallyConstant_of_rightInv_openSubgroup hright, fun r x ↦ ?_, ?_⟩
    · by_cases hx : x ∈ dcoset T K g₀
      · obtain ⟨t, k, rfl⟩ := hx
        rw [show r.1 * (t.1 * g₀ * k.1) = (⟨r.1, hRT r.2⟩ * t).1 * g₀ * k.1 by simp [mul_assoc],
          extFun_apply_mul hφ _ k, extFun_apply_mul hφ t k]
        exact φ.2.2.1 ⟨⟨r.1, hRT r.2⟩, r.2⟩ t
      · rw [extFun_apply_of_notMem fun ⟨t, k, hEq⟩ ↦ hx ⟨⟨r.1, hRT r.2⟩⁻¹ * t, k, by
            calc x = r.1⁻¹ * (r.1 * x) := (inv_mul_cancel_left r.1 x).symm
              _ = (⟨r.1, hRT r.2⟩⁻¹ * t).1 * g₀ * k.1 := by rw [hEq]; simp [mul_assoc]⟩,
          extFun_apply_of_notMem hx, mul_zero]
    · obtain ⟨CT, hCT, hsT⟩ := φ.2.2.2
      refine ⟨(Subtype.val '' CT) * {g₀} * (K : Set G),
        ((hCT.image continuous_subtype_val).mul isCompact_singleton).mul hK, fun x hx ↦ ?_⟩
      have hmem : x ∈ dcoset T K g₀ := by by_contra hnot; exact hx (extFun_apply_of_notMem hnot)
      obtain ⟨t, k, rfl⟩ := hmem
      have hφt : φ.1 t ≠ 0 := by rwa [Function.mem_support, extFun_apply_mul hφ t k] at hx
      obtain ⟨r, hr, c, hc, hrc⟩ := hsT hφt
      have hrc' : r.1 * c.1 = t.1 := congrArg Subtype.val hrc
      exact ⟨r.1, hr, c.1 * g₀ * k.1, ⟨c.1 * g₀, ⟨c.1, ⟨c, hc, rfl⟩, g₀, rfl, rfl⟩,
        k.1, k.2, rfl⟩, by change r.1 * (c.1 * g₀ * k.1) = t.1 * g₀ * k.1; rw [← hrc']; group⟩⟩

/-- Underlying function of `extSmooth` is `extFun`. -/
@[simp, grind =]
theorem coe_extSmooth {T R : Subgroup G} (hRT : R ≤ T) (χ : R →* ℂ)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g₀ : G)
    (φ : compactEquivSmoothSubmodule (R.subgroupOf T)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom))
    (hφ : ∀ (t : T) (v : stabSubgroup T K g₀), φ.1 (t * v.1) = φ.1 t) :
    (extSmooth hRT χ K hK g₀ φ hφ).1 = extFun T K g₀ φ.1 := rfl

/-- Decomposition of any right-$K$-invariant $f \in C_c^\infty(R \backslash G, \chi)$ as a finite
sum of double-coset slice extensions across pairwise disjoint $(T, K)$-double cosets. -/
theorem smooth_dcoset_decomp {T : Subgroup G} (hT_closed : IsClosed (T : Set G))
    {R : Subgroup G} (hRT : R ≤ T) {χ : R →* ℂ} {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    {f : compactEquivSmoothSubmodule R χ} (hfK : ∀ (g : G) (k : K), f.1 (g * k.1) = f.1 g)
    {J : Finset G} (hdisj : ∀ g₁ ∈ J, ∀ g₂ ∈ J, g₁ ≠ g₂ → Disjoint (dcoset T K g₁) (dcoset T K g₂))
    (hcov : Function.support f.1 ⊆ ⋃ g₀ ∈ J, dcoset T K g₀) :
    f = ∑ g₀ ∈ J, extSmooth hRT χ K hK g₀ (sliceSmooth hT_closed hRT g₀ f)
      (sliceSmooth_stabInv hT_closed hRT g₀ hfK) := by
  refine Subtype.ext <| funext fun x ↦ ?_
  rw [coe_finset_sum_smooth]; simp_rw [coe_extSmooth]
  by_cases hfx : f.1 x = 0
  · rw [hfx]; symm; refine Finset.sum_eq_zero fun g₀ _ ↦ ?_
    by_cases hx : x ∈ dcoset T K g₀
    · obtain ⟨t, k, rfl⟩ := hx
      rw [extFun_apply_mul (sliceSmooth_stabInv hT_closed hRT g₀ hfK) t k, sliceSmooth_apply]
      rwa [← hfK (t.1 * g₀) k]
    · exact extFun_apply_of_notMem hx
  · obtain ⟨g₀, hg₀J, hxg₀⟩ := Set.mem_iUnion₂.mp (hcov hfx)
    rw [Finset.sum_eq_single g₀
      (fun g₁ hg₁ hne ↦ extFun_apply_of_notMem
        (Set.disjoint_left.mp (hdisj g₀ hg₀J g₁ hg₁ hne.symm) hxg₀))
      (fun hnot ↦ absurd hg₀J hnot)]
    obtain ⟨t, k, rfl⟩ := hxg₀
    rw [extFun_apply_mul (sliceSmooth_stabInv hT_closed hRT g₀ hfK) t k, sliceSmooth_apply]
    exact hfK (t.1 * g₀) k

end SmoothSlice

end DoubleCosets

end ContRepresentation
