module

public import PaperLib.Topology.LocallyCompactGroupLie.QuotientInd
public import TauCeti.MeasureTheory.Group.ModularCharacter

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Weil Quotient Measures on Right-Coset Spaces

This module develops Weil's quotient integral formula, uniqueness up to positive scaling
(`ContRepresentation.hasRightInvariantQuotientMeasure_eq_smul`), and Riesz–Markov existence
(`ContRepresentation.exists_hasRightInvariantQuotientMeasure`) of right-invariant Borel quotient
measures on $R \backslash G$ for closed unimodular subgroups $R \le G$ of a second-countable
locally compact Hausdorff unimodular topological group $G$.

## Main declarations

* `ContRepresentation.hasRightInvariantQuotientMeasure_eq_smul`: uniqueness up to positive scaling
  of right-invariant Borel quotient measures on $R \backslash G$ for any closed subgroup $R \le G$.
* `ContRepresentation.exists_hasRightInvariantQuotientMeasure`: Weil's Riesz–Markov construction of
  a right-invariant Borel quotient measure on $R \backslash G$ when $G$ and $R$ are unimodular.
-/

@[expose] public section

open Filter MeasureTheory Set Topology ComplexConjugate
open scoped ENNReal NNReal Pointwise InnerProductSpace CompactlySupported symmDiff

namespace ContRepresentation

universe u v
/-! ### Weil quotient integral formula, uniqueness, and existence -/

section WeilQuotientTheory

/-- Every compact subset of the target of an open quotient map from a locally compact space is
covered by the image of a compact subset of the source. -/
private lemma exists_isCompact_subset_image_of_isOpenQuotientMap {X Y : Type*}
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
  obtain ⟨x, hxC, rfl⟩ := interior_subset hyz
  exact ⟨x, Set.mem_biUnion hzs hxC, rfl⟩

/-- Compact-support continuous $R$-averaging
$P_R(f)(\dot g) = \int_R f(r g)\,d\mu_R^{\mathrm{r}}(r)$ using a right Haar measure on $R$. -/
private lemma weil_avg_exists_and_surj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    {R : Subgroup G} (hR_closed : IsClosed (R : Set G))
    [MeasurableSpace R] [BorelSpace R]
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    (μRr : Measure R) [μRr.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μRr]
    [μRr.IsOpenPosMeasure] :
    ∃ avg : C_c(G, ℝ) → C_c(Quotient (QuotientGroup.rightRel R), ℝ),
      (∀ (f : C_c(G, ℝ)) (g : G), avg f (Quotient.mk'' g) = ∫ r : R, f (r.1 * g) ∂μRr) ∧
      (∀ f₁ f₂ : C_c(G, ℝ), avg (f₁ + f₂) = avg f₁ + avg f₂) ∧
      (∀ (c : ℝ) (f : C_c(G, ℝ)), avg (c • f) = c • avg f) ∧
      (∀ F : C_c(Quotient (QuotientGroup.rightRel R), ℝ),
        ∃ f : C_c(G, ℝ), avg f = F ∧ ((∀ y, 0 ≤ F y) → ∀ g, 0 ≤ f g)) := by
  let Q := Quotient (QuotientGroup.rightRel R)
  let q : G → Q := Quotient.mk''
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_rightCosetMk R
  have _ : LocallyCompactSpace Q := hq.locallyCompactSpace
  have hcl_R : Topology.IsClosedEmbedding (Subtype.val : R → G) :=
    hR_closed.isClosedEmbedding_subtypeVal
  have hq_mul (r : R) (g : G) : q (r.1 * g) = q g :=
    Quotient.sound' (QuotientGroup.rightRel_apply.mpr (by
      rw [_root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]; exact R.inv_mem r.2))
  have hsupp_R (f : C_c(G, ℝ)) {S : Set G} (hS : IsCompact S) :
      IsCompact (Subtype.val ⁻¹' (tsupport f * S⁻¹)) :=
    hcl_R.isCompact_preimage (f.hasCompactSupport.isCompact.mul hS.inv)
  have havg_cont (f : C_c(G, ℝ)) : Continuous fun g : G ↦ ∫ r : R, f (r.1 * g) ∂μRr := by
    rw [continuous_iff_continuousAt]; intro g₀
    obtain ⟨t, ht_comp, ht_nhds⟩ := exists_compact_mem_nhds g₀
    have hcont_fn : ContinuousOn (Function.uncurry fun (g : G) (r : R) ↦ f (r.1 * g))
        (t ×ˢ Set.univ) :=
      (f.continuous.comp ((continuous_subtype_val.comp continuous_snd).mul
        continuous_fst)).continuousOn
    exact (continuousOn_integral_of_compact_support (μ := μRr) (hsupp_R f ht_comp) hcont_fn
      fun g r hg hr ↦ by
        by_contra hne
        exact hr ⟨r.1 * g, subset_tsupport f hne, g⁻¹, Set.inv_mem_inv.mpr hg,
          by group⟩).continuousAt ht_nhds
  let avg : C_c(G, ℝ) → C_c(Q, ℝ) := fun f ↦
    ⟨⟨Quotient.lift (fun g : G ↦ ∫ r : R, f (r.1 * g) ∂μRr) fun a b hab ↦ by
        obtain ⟨s, hs⟩ : ∃ s : R, b = s.1 * a :=
          ⟨⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp hab⟩, (inv_mul_cancel_right b a).symm⟩
        rw [hs]; simp_rw [← mul_assoc]
        exact (integral_mul_right_eq_self (μ := μRr) (fun r : R ↦ f (r.1 * a)) s).symm,
      hq.isQuotientMap.continuous_iff.mpr (havg_cont f)⟩,
     HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.image hq.continuous)
       fun y hy ↦ by
         obtain ⟨g, rfl⟩ := hq.surjective y; by_contra hnot
         exact hy (by
           change ∫ r : R, f (r.1 * g) ∂μRr = 0
           simp [show ∀ r : R, f (r.1 * g) = 0 from fun r ↦ by
             by_contra hne; exact hnot ⟨r.1 * g, subset_tsupport f hne, hq_mul r g⟩])⟩
  have havg_mk (f : C_c(G, ℝ)) (g : G) : avg f (q g) = ∫ r : R, f (r.1 * g) ∂μRr := rfl
  have havg_int (f : C_c(G, ℝ)) (g : G) : Integrable (fun r : R ↦ f (r.1 * g)) μRr :=
    (f.continuous.comp (continuous_subtype_val.mul
      continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hsupp_R f isCompact_singleton)
        fun r hr ↦ ⟨r.1 * g, subset_tsupport f hr, g⁻¹, rfl, by group⟩)
  refine ⟨avg, havg_mk,
    fun f₁ f₂ ↦ by
      ext y; obtain ⟨g, rfl⟩ := hq.surjective y
      exact integral_add (havg_int f₁ g) (havg_int f₂ g),
    fun c f ↦ by
      ext y; obtain ⟨g, rfl⟩ := hq.surjective y
      exact integral_const_mul c _,
    fun F ↦ ?_⟩
  obtain ⟨C, hC, hcov⟩ :=
    exists_isCompact_subset_image_of_isOpenQuotientMap hq F.hasCompactSupport.isCompact
  obtain ⟨h0, hh0_eq, hh0_cs, _, hh0_icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hC isOpen_univ (Set.subset_univ C)
  let h : C_c(G, ℝ) := ⟨h0, hasCompactSupport_def.mpr hh0_cs⟩
  have hpos (g : G) (hg : q g ∈ tsupport F) : 0 < avg h (q g) := by
    obtain ⟨c, hcC, hcg⟩ := hcov hg
    obtain ⟨s, hs⟩ : ∃ s : R, c = s.1 * g :=
      ⟨⟨c * g⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact' hcg.symm)⟩,
        (inv_mul_cancel_right c g).symm⟩
    refine (h.continuous.comp (continuous_subtype_val.mul
      continuous_const)).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := s)
      (HasCompactSupport.of_support_subset_isCompact (hsupp_R h isCompact_singleton)
        fun r hr ↦ ⟨r.1 * g, subset_tsupport h hr, g⁻¹, rfl, by group⟩)
      (fun r ↦ (hh0_icc _).1) ?_
    rw [← hs, show h c = 1 from hh0_eq hcC]; exact one_ne_zero
  classical
  let fFun : G → ℝ := fun g ↦ if avg h (q g) = 0 then 0 else F (q g) * h g / avg h (q g)
  have hf_cont : Continuous fFun := by
    let U₁ : Set G := (fun g ↦ avg h (q g)) ⁻¹' {x : ℝ | 0 < x}
    let U₂ : Set G := (q ⁻¹' tsupport F)ᶜ
    have hU₁ : IsOpen U₁ := isOpen_lt continuous_const ((avg h).continuous.comp hq.continuous)
    have hU₂ : IsOpen U₂ := ((isClosed_tsupport F).preimage hq.continuous).isOpen_compl
    rw [continuous_iff_continuousAt]; intro g
    by_cases hg : q g ∈ tsupport F
    · have hne : avg h (q g) ≠ 0 := ne_of_gt (hpos g hg)
      exact (((F.continuous.comp hq.continuous).mul h.continuous).continuousAt.div
        ((avg h).continuous.comp hq.continuous).continuousAt hne).congr
        (by filter_upwards [hU₁.mem_nhds (hpos g hg)] with x hx
            have hxne : avg h (q x) ≠ 0 := ne_of_gt hx
            simp [fFun, hxne])
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (by filter_upwards [hU₂.mem_nhds hg] with x hx
            simp [fFun, image_eq_zero_of_notMem_tsupport hx])
  refine ⟨⟨⟨fFun, hf_cont⟩, HasCompactSupport.of_support_subset_isCompact
    h.hasCompactSupport.isCompact
    fun g hg ↦ subset_tsupport h fun hh0 ↦ hg (by simp [fFun, hh0])⟩, ?_, fun hFnn g ↦ ?_⟩
  · ext y; obtain ⟨g, rfl⟩ := hq.surjective y; rw [havg_mk]
    by_cases hqg : q g ∈ tsupport F
    · have hne : avg h (q g) ≠ 0 := ne_of_gt (hpos g hqg)
      have hrg (r : R) : fFun (r.1 * g) = (F (q g) / avg h (q g)) * h (r.1 * g) := by
        simp only [fFun, hq_mul r g, hne, ↓reduceIte]; ring
      change ∫ r : R, fFun (r.1 * g) ∂μRr = F (q g)
      simp_rw [hrg, integral_const_mul, ← havg_mk]; exact div_mul_cancel₀ _ hne
    · have hF0 : F (q g) = 0 := image_eq_zero_of_notMem_tsupport hqg
      have hrg (r : R) : fFun (r.1 * g) = 0 := by simp [fFun, hq_mul r g, hF0]
      change ∫ r : R, fFun (r.1 * g) ∂μRr = F (q g); simp [hrg, hF0]
  · change 0 ≤ fFun g; dsimp only [fFun]; split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hFnn (q g)) (hh0_icc g).1)
        (by rw [havg_mk]; exact integral_nonneg fun r ↦ (hh0_icc _).1)

/-- **Weil's integral identity for right-invariant quotient measures**: for any right-invariant
Radon quotient measure $\nu$ on $R \backslash G$ and any right Haar measure $\mu_R^{\mathrm{r}}$ on
the closed subgroup $R$, there exists $c > 0$ such that
$\int_{R \backslash G} \bigl(\int_R f(r g)\,d\mu_R^{\mathrm{r}}(r)\bigr)\,d\nu(\dot g) =
c \int_G f(g)\,d\mu_G^{\mathrm{r}}(g)$ for all $f \in C_c(G, \mathbb{R})$. -/
private lemma weil_integral_eq_smul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {R : Subgroup G} (hR_closed : IsClosed (R : Set G))
    [MeasurableSpace R] [BorelSpace R]
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    {ν : Measure (Quotient (QuotientGroup.rightRel R))} [IsFiniteMeasureOnCompacts ν]
    (hν : HasRightInvariantQuotientMeasure R ν)
    (μRr : Measure R) [μRr.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μRr]
    [μRr.IsOpenPosMeasure]
    (μGr : Measure G) [μGr.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μGr]
    [μGr.IsOpenPosMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ f : C_c(G, ℝ),
      ∫ q, (Quotient.lift (fun g : G ↦ ∫ r : R, f (r.1 * g) ∂μRr) fun a b hab ↦ by
        obtain ⟨s, hs⟩ : ∃ s : R, b = s.1 * a :=
          ⟨⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp hab⟩, (inv_mul_cancel_right b a).symm⟩
        rw [hs]; simp_rw [← mul_assoc]
        exact (integral_mul_right_eq_self (μ := μRr) (fun r : R ↦ f (r.1 * a)) s).symm) q ∂ν =
      (c : ℝ) * ∫ g, f g ∂μGr := by
  let Q := Quotient (QuotientGroup.rightRel R)
  have hq : IsOpenQuotientMap (Quotient.mk'' : G → Q) := isOpenQuotientMap_rightCosetMk R
  have _ : LocallyCompactSpace Q := hq.locallyCompactSpace
  have _ : SecondCountableTopology Q := hq.secondCountableTopology
  have _ : SigmaCompactSpace Q := inferInstance
  have _ : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  obtain ⟨avg, havg_mk, havg_add, havg_smul, havg_surj⟩ :=
    weil_avg_exists_and_surj hR_closed μRr
  have havg_eq_lift (f : C_c(G, ℝ)) (y : Q) : avg f y =
      Quotient.lift (fun g : G ↦ ∫ r : R, f (r.1 * g) ∂μRr) (fun a b hab ↦ by
        obtain ⟨s, hs⟩ : ∃ s : R, b = s.1 * a :=
          ⟨⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp hab⟩, (inv_mul_cancel_right b a).symm⟩
        rw [hs]; simp_rw [← mul_assoc]
        exact (integral_mul_right_eq_self (μ := μRr) (fun r : R ↦ f (r.1 * a)) s).symm) y := by
    obtain ⟨g, rfl⟩ := hq.surjective y
    exact havg_mk f g
  let Λ : C_c(G, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ y, avg f y ∂ν
      map_add' := fun f₁ f₂ ↦ by
        rw [havg_add]
        exact integral_add
          ((avg f₁).continuous.integrable_of_hasCompactSupport (avg f₁).hasCompactSupport)
          ((avg f₂).continuous.integrable_of_hasCompactSupport (avg f₂).hasCompactSupport)
      map_smul' := fun c f ↦ by
        rw [havg_smul]
        exact integral_const_mul c _
      monotone' := fun f₁ f₂ hle ↦ by
        refine integral_mono
          ((avg f₁).continuous.integrable_of_hasCompactSupport (avg f₁).hasCompactSupport)
          ((avg f₂).continuous.integrable_of_hasCompactSupport (avg f₂).hasCompactSupport)
          fun y ↦ ?_
        obtain ⟨g, rfl⟩ := hq.surjective y
        rw [havg_mk, havg_mk]
        refine integral_mono
          ((f₁.continuous.comp (continuous_subtype_val.mul
            continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact
              (hR_closed.isClosedEmbedding_subtypeVal.isCompact_preimage
                (f₁.hasCompactSupport.isCompact.mul isCompact_singleton.inv))
              fun r hr ↦ ⟨r.1 * g, subset_tsupport f₁ hr, g⁻¹, rfl, by group⟩))
          ((f₂.continuous.comp (continuous_subtype_val.mul
            continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact
              (hR_closed.isClosedEmbedding_subtypeVal.isCompact_preimage
                (f₂.hasCompactSupport.isCompact.mul isCompact_singleton.inv))
              fun r hr ↦ ⟨r.1 * g, subset_tsupport f₂ hr, g⁻¹, rfl, by group⟩))
          fun r ↦ hle (r.1 * g) }
  let μΛ : Measure G := RealRMK.rieszMeasure Λ
  have _ : μΛ.Regular := RealRMK.regular_rieszMeasure Λ
  have hμΛ_right : μΛ.IsMulRightInvariant := by
    refine ⟨fun g₀ ↦ ?_⟩
    have _ : (μΛ.map (· * g₀)).Regular :=
      Measure.Regular.map (μ := μΛ) (Homeomorph.mulRight g₀)
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    rw [show (· * g₀ : G → G) = (Homeomorph.mulRight g₀).toMeasurableEquiv from rfl,
      integral_map_equiv (Homeomorph.mulRight g₀).toMeasurableEquiv f,
      RealRMK.integral_rieszMeasure Λ f]
    let f' : C_c(G, ℝ) :=
      ⟨⟨fun g ↦ f (g * g₀), f.continuous.comp (continuous_mul_const g₀)⟩,
       f.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight g₀)⟩
    have h1 : ∫ g, f ((Homeomorph.mulRight g₀).toMeasurableEquiv g) ∂μΛ = Λ f' :=
      RealRMK.integral_rieszMeasure Λ f'
    rw [h1]
    change ∫ y, avg f' y ∂ν = ∫ y, avg f y ∂ν
    have hcomp : (fun y ↦ avg f' y) = (fun y ↦ avg f (rightCosetMul R g₀ y)) := by
      funext y; obtain ⟨g, rfl⟩ := hq.surjective y
      rw [rightCosetMul_mk, havg_mk, havg_mk]
      exact integral_congr_ae (Eventually.of_forall fun r ↦ by
        change f (r.1 * g * g₀) = f (r.1 * (g * g₀)); rw [mul_assoc])
    rw [hcomp]
    have hme : ∫ y, avg f y ∂(ν.map (rightCosetMul R g₀)) =
        ∫ x, avg f (rightCosetMul R g₀ x) ∂ν :=
      (rightCosetHomeomorph R g₀).measurableEmbedding.integral_map (μ := ν) (g := avg f)
    rw [hν.2.2 g₀] at hme
    exact hme.symm
  have hμΛ_ne : μΛ ≠ 0 := by
    intro h0
    have hopenPos : ν.IsOpenPosMeasure := by
      refine ⟨fun U hU ⟨q₀, hq₀⟩ ↦ ?_⟩
      obtain ⟨g₀, rfl⟩ := hq.surjective q₀
      intro hU0
      have hcov : (⋃ g : G, (rightCosetMul R g) ⁻¹' U) = Set.univ := by
        ext q; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
        obtain ⟨g, rfl⟩ := hq.surjective q
        exact ⟨g⁻¹ * g₀, by simpa [rightCosetMul_mk, mul_assoc] using hq₀⟩
      have htrans_zero (g : G) : ν ((rightCosetMul R g) ⁻¹' U) = 0 := by
        have hm : Measurable (rightCosetMul R g) :=
          (rightCosetHomeomorph R g).continuous.measurable
        have hmap := congrArg (fun m : Measure Q ↦ m U) (hν.2.2 g)
        rw [Measure.map_apply hm hU.measurableSet] at hmap
        exact hmap.trans hU0
      obtain ⟨t, ht_cnt, ht_cov⟩ :=
        TopologicalSpace.isOpen_iUnion_countable (fun g : G ↦ (rightCosetMul R g) ⁻¹' U)
          (fun g ↦ hU.preimage (rightCosetHomeomorph R g).continuous)
      rw [hcov] at ht_cov
      have huniv0 : ν Set.univ = 0 := by
        rw [← ht_cov]
        exact (measure_biUnion_null_iff ht_cnt).mpr fun g _ ↦ htrans_zero g
      exact hν.1 (Measure.measure_univ_eq_zero.mp huniv0)
    obtain ⟨F0, hF0_cs, hF0_nn, hF0_1⟩ := exists_continuous_nonneg_pos (Quotient.mk'' (1 : G) : Q)
    have hpos : 0 < ∫ y, (⟨F0, hF0_cs⟩ : C_c(Q, ℝ)) y ∂ν :=
      F0.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hF0_cs hF0_nn hF0_1
    obtain ⟨f, hf_avg, _⟩ := havg_surj ⟨F0, hF0_cs⟩
    have h1 := RealRMK.integral_rieszMeasure Λ f
    rw [show RealRMK.rieszMeasure Λ = 0 from h0, integral_zero_measure] at h1
    change (0 : ℝ) = ∫ y, avg f y ∂ν at h1
    rw [hf_avg] at h1
    linarith
  -- Both `μΛ.inv` and `μGr.inv` are left Haar measures on `G`!
  have _ : μΛ.inv.IsMulLeftInvariant := inferInstance
  have _ : μGr.inv.IsMulLeftInvariant := inferInstance
  have _ : μΛ.inv.Regular := Measure.Regular.map (μ := μΛ) (Homeomorph.inv G)
  have _ : μGr.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μGr
  have _ : μGr.inv.Regular := Measure.Regular.map (μ := μGr) (Homeomorph.inv G)
  have _ : μΛ.inv.IsOpenPosMeasure := by
    refine ⟨fun U hU ⟨g₀, hg₀⟩ ↦ ?_⟩
    intro h0
    have hinv_zero : μΛ (Inv.inv ⁻¹' U) = 0 := by
      rwa [Measure.inv_apply] at h0
    have hUinv_open : IsOpen (Inv.inv ⁻¹' U) := hU.preimage continuous_inv
    have hcov : (⋃ g : G, (· * g) ⁻¹' (Inv.inv ⁻¹' U)) = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
      exact ⟨x⁻¹ * g₀⁻¹, by simpa [mul_assoc] using hg₀⟩
    have htrans_zero (g : G) : μΛ ((· * g) ⁻¹' (Inv.inv ⁻¹' U)) = 0 := by
      have hm : Measurable (· * g : G → G) := (continuous_mul_const g).measurable
      have hmap := congrArg (fun m : Measure G ↦ m (Inv.inv ⁻¹' U)) (map_mul_right_eq_self μΛ g)
      rw [Measure.map_apply hm hUinv_open.measurableSet] at hmap
      exact hmap.trans hinv_zero
    obtain ⟨t, ht_cnt, ht_cov⟩ :=
      TopologicalSpace.isOpen_iUnion_countable (fun g : G ↦ (· * g) ⁻¹' (Inv.inv ⁻¹' U))
        (fun g ↦ hUinv_open.preimage (continuous_mul_const g))
    rw [hcov] at ht_cov
    have huniv0 : μΛ Set.univ = 0 := by
      rw [← ht_cov]
      exact (measure_biUnion_null_iff ht_cnt).mpr fun g _ ↦ htrans_zero g
    exact hμΛ_ne (Measure.measure_univ_eq_zero.mp huniv0)
  have _ : μΛ.inv.IsHaarMeasure := {}
  have _ : μGr.inv.IsHaarMeasure := {}
  have hhaar := Measure.isMulLeftInvariant_eq_smul_of_regular μΛ.inv μGr.inv
  let c : ℝ≥0 := Measure.haarScalarFactor μΛ.inv μGr.inv
  have hc_pos : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure μΛ.inv μGr.inv
  have hμΛ_eq : μΛ = (c : ℝ≥0∞) • μGr := by
    ext s hs
    have h1 := congrArg (fun m : Measure G ↦ m (Inv.inv ⁻¹' s)) hhaar
    simp only [Measure.inv_apply, smul_apply, inv_preimage, inv_inv] at h1
    rw [smul_apply, h1]
    rfl
  refine ⟨c, hc_pos, fun f ↦ ?_⟩
  have h1 := RealRMK.integral_rieszMeasure Λ f
  rw [show RealRMK.rieszMeasure Λ = (c : ℝ≥0∞) • μGr from hμΛ_eq, integral_smul_measure,
    ENNReal.coe_toReal, smul_eq_mul] at h1
  change (c : ℝ) * ∫ g, f g ∂μGr = ∫ y, avg f y ∂ν at h1
  rw [h1]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ (havg_eq_lift f y).symm)

/-- **Uniqueness of right-invariant quotient measures**: on $R \backslash G$ (for any closed
subgroup $R$ of a second-countable locally compact Hausdorff group $G$), any two right-invariant
Borel quotient measures finite on compacts differ by a positive scalar multiple. -/
theorem hasRightInvariantQuotientMeasure_eq_smul {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {R : Subgroup G} (hR_closed : IsClosed (R : Set G))
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    {ν₁ ν₂ : Measure (Quotient (QuotientGroup.rightRel R))}
    [IsFiniteMeasureOnCompacts ν₁] [IsFiniteMeasureOnCompacts ν₂]
    (hν₁ : HasRightInvariantQuotientMeasure R ν₁)
    (hν₂ : HasRightInvariantQuotientMeasure R ν₂) :
    ∃ c : ℝ≥0, 0 < c ∧ ν₂ = (c : ℝ≥0∞) • ν₁ := by
  let Q := Quotient (QuotientGroup.rightRel R)
  have hq : IsOpenQuotientMap (Quotient.mk'' : G → Q) := isOpenQuotientMap_rightCosetMk R
  have _ : LocallyCompactSpace Q := hq.locallyCompactSpace
  have _ : SecondCountableTopology Q := hq.secondCountableTopology
  have _ : SigmaCompactSpace Q := inferInstance
  have _ : ν₁.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν₁
  have _ : ν₂.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν₂
  have _ : LocallyCompactSpace R := hR_closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : MeasurableSpace R := borel R
  have _ : BorelSpace R := ⟨rfl⟩
  let μRr : Measure R := (Measure.haar : Measure R).inv
  let μGr : Measure G := (Measure.haar : Measure G).inv
  obtain ⟨avg, havg_mk, _, _, havg_surj⟩ := weil_avg_exists_and_surj hR_closed μRr
  obtain ⟨c₁, hc₁, hW₁⟩ := weil_integral_eq_smul hR_closed hν₁ μRr μGr
  obtain ⟨c₂, hc₂, hW₂⟩ := weil_integral_eq_smul hR_closed hν₂ μRr μGr
  refine ⟨c₂ / c₁, div_pos hc₂ hc₁, ?_⟩
  have _ : (((c₂ / c₁ : ℝ≥0) : ℝ≥0∞) • ν₁).Regular := Measure.Regular.smul ENNReal.coe_ne_top
  refine Measure.ext_of_integral_eq_on_compactlySupported fun F ↦ ?_
  obtain ⟨f, rfl, _⟩ := havg_surj F
  have heq (ν : Measure Q) :
      ∫ y, avg f y ∂ν = ∫ q, (Quotient.lift (fun g : G ↦ ∫ r : R, f (r.1 * g) ∂μRr) fun a b hab ↦ by
        obtain ⟨s, hs⟩ : ∃ s : R, b = s.1 * a :=
          ⟨⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp hab⟩, (inv_mul_cancel_right b a).symm⟩
        rw [hs]; simp_rw [← mul_assoc]
        exact (integral_mul_right_eq_self (μ := μRr) (fun r : R ↦ f (r.1 * a)) s).symm) q ∂ν :=
    integral_congr_ae (Eventually.of_forall fun y ↦ by
      obtain ⟨g, rfl⟩ := hq.surjective y; exact havg_mk f g)
  rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul, heq ν₂, heq ν₁, hW₂ f, hW₁ f,
    NNReal.coe_div]
  have hc₁_ne : (c₁ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc₁.ne'
  field_simp

/-- Existence of a right-invariant Borel quotient measure on $R \backslash G$ for any closed
unimodular subgroup $R$ of a second-countable locally compact Hausdorff unimodular group $G$. -/
theorem exists_hasRightInvariantQuotientMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (hG_uni : ∀ g : G, Measure.modularCharacter g = 1)
    (R : Subgroup G) (hR_closed : IsClosed (R : Set G))
    [LocallyCompactSpace R] [MeasurableSpace R] [BorelSpace R]
    (hR_uni : ∀ r : R, Measure.modularCharacter r = 1)
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))] :
    ∃ ν : Measure (Quotient (QuotientGroup.rightRel R)),
      IsFiniteMeasureOnCompacts ν ∧ HasRightInvariantQuotientMeasure R ν := by
  have _ : SecondCountableTopology R := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let μG : Measure G := Measure.haar
  let μR : Measure R := Measure.haar
  have _ : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μG
  have _ : μR.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μR
  have hμG_r : μG.IsMulRightInvariant := by
    have h := Measure.isMulRightInvariant_withDensity_modularCharacter μG
    have hd : (μG.withDensity fun x : G ↦ (Measure.modularCharacter x : ℝ≥0∞)) = μG := by
      have hf : (fun x : G ↦ (Measure.modularCharacter x : ℝ≥0∞)) = 1 :=
        funext fun x ↦ by rw [hG_uni x, ENNReal.coe_one]; rfl
      rw [hf, withDensity_one]
    rwa [hd] at h
  have hμR_r : μR.IsMulRightInvariant := by
    have h := Measure.isMulRightInvariant_withDensity_modularCharacter μR
    have hd : (μR.withDensity fun x : R ↦ (Measure.modularCharacter x : ℝ≥0∞)) = μR := by
      have hf : (fun x : R ↦ (Measure.modularCharacter x : ℝ≥0∞)) = 1 :=
        funext fun x ↦ by rw [hR_uni x, ENNReal.coe_one]; rfl
      rw [hf, withDensity_one]
    rwa [hd] at h
  have hμR_inv : μR.IsInvInvariant := by
    have h := Measure.inv_eq_withDensity_modularCharacter μR
    have hd : (μR.withDensity fun x : R ↦ (Measure.modularCharacter x : ℝ≥0∞)) = μR := by
      have hf : (fun x : R ↦ (Measure.modularCharacter x : ℝ≥0∞)) = 1 :=
        funext fun x ↦ by rw [hR_uni x, ENNReal.coe_one]; rfl
      rw [hf, withDensity_one]
    exact ⟨by rwa [hd] at h⟩
  let Q := Quotient (QuotientGroup.rightRel R)
  let q : G → Q := Quotient.mk''
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_rightCosetMk R
  have _ : LocallyCompactSpace Q := hq.locallyCompactSpace
  have hcl_R : Topology.IsClosedEmbedding (Subtype.val : R → G) :=
    hR_closed.isClosedEmbedding_subtypeVal
  have hsupp_R (f : C_c(G, ℝ)) {S : Set G} (hS : IsCompact S) :
      IsCompact (Subtype.val ⁻¹' (tsupport f * S⁻¹)) :=
    hcl_R.isCompact_preimage (f.hasCompactSupport.isCompact.mul hS.inv)
  obtain ⟨avg, havg_mk, havg_add, havg_smul, havg_surj⟩ :=
    weil_avg_exists_and_surj hR_closed μR
  have hker_zero (f : C_c(G, ℝ)) (hf0 : avg f = 0) : ∫ g, f g ∂μG = 0 := by
    obtain ⟨u0, hu0_eq, hu0_cs, _, _⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (f.hasCompactSupport.isCompact.image hq.continuous) isOpen_univ (Set.subset_univ _)
    obtain ⟨h, hh_avg, _⟩ := havg_surj ⟨u0, hasCompactSupport_def.mpr hu0_cs⟩
    have hprod_cs (a b : C_c(G, ℝ)) :
        HasCompactSupport (fun p : G × R ↦ a p.1 * b (p.2.1 * p.1)) :=
      HasCompactSupport.of_support_subset_isCompact
        (a.hasCompactSupport.isCompact.prod (hsupp_R b a.hasCompactSupport.isCompact))
        fun ⟨g, r⟩ hne ↦ ⟨subset_tsupport a (fun h0 ↦ hne (by simp [h0])),
          ⟨r.1 * g, subset_tsupport b (fun h0 ↦ hne (by simp [h0])), g⁻¹,
            Set.inv_mem_inv.mpr (subset_tsupport a (fun h0 ↦ hne (by simp [h0]))), by group⟩⟩
    have hprod_cs2 : HasCompactSupport (Function.uncurry fun (g : G) (r : R) ↦ f (r.1 * g) * h g) :=
      HasCompactSupport.of_support_subset_isCompact (hprod_cs h f).isCompact fun ⟨g, r⟩ hne ↦
        subset_tsupport _ (by simpa [mul_comm] using hne)
    calc ∫ g, f g ∂μG
        = ∫ g, f g * avg h (q g) ∂μG := integral_congr_ae (Eventually.of_forall fun g ↦ by
            dsimp only
            by_cases hg : g ∈ tsupport f
            · have hu : avg h (q g) = 1 := by rw [hh_avg]; exact hu0_eq ⟨g, hg, rfl⟩
              rw [hu, mul_one]
            · have hfzero : f g = 0 := image_eq_zero_of_notMem_tsupport hg
              rw [hfzero, zero_mul])
      _ = ∫ g, ∫ r : R, f g * h (r.1 * g) ∂μR ∂μG := by
            refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
            dsimp only
            rw [show q g = Quotient.mk'' g from rfl, havg_mk, integral_const_mul]
      _ = ∫ r : R, ∫ g, f g * h (r.1 * g) ∂μG ∂μR :=
            integral_integral_swap_of_hasCompactSupport
              ((f.continuous.comp continuous_fst).mul (h.continuous.comp
                ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)))
              (hprod_cs f h)
      _ = ∫ r : R, ∫ g, f (r.1⁻¹ * g) * h g ∂μG ∂μR :=
            integral_congr_ae (Eventually.of_forall fun r ↦ by
              simpa [← mul_assoc] using integral_mul_left_eq_self (μ := μG)
                (fun g ↦ f (r.1⁻¹ * g) * h g) r.1)
      _ = ∫ r : R, ∫ g, f (r.1 * g) * h g ∂μG ∂μR := by
            simpa using integral_inv_eq_self (μ := μR)
              (fun r : R ↦ ∫ g, f (r.1 * g) * h g ∂μG)
      _ = ∫ g, (∫ r : R, f (r.1 * g) * h g ∂μR) ∂μG :=
            (integral_integral_swap_of_hasCompactSupport
              ((f.continuous.comp
                ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)).mul
                (h.continuous.comp continuous_fst)) hprod_cs2).symm
      _ = ∫ g, avg f (q g) * h g ∂μG := by
            refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
            dsimp only
            rw [integral_mul_const, show q g = Quotient.mk'' g from rfl, havg_mk]
      _ = 0 := by simp [hf0]
  have havg_eq (f₁ f₂ : C_c(G, ℝ)) (h : avg f₁ = avg f₂) : ∫ g, f₁ g ∂μG = ∫ g, f₂ g ∂μG := by
    have h0 := hker_zero (f₁ + (-1 : ℝ) • f₂) (by rw [havg_add, havg_smul, h]; ext x; simp)
    have hadd : ∫ g, f₁ g + (-1 : ℝ) * f₂ g ∂μG =
        ∫ g, f₁ g ∂μG + ∫ g, (-1 : ℝ) * f₂ g ∂μG :=
      integral_add (f₁.continuous.integrable_of_hasCompactSupport f₁.hasCompactSupport)
        ((f₂.continuous.integrable_of_hasCompactSupport f₂.hasCompactSupport).const_mul (-1 : ℝ))
    have hsm : ∫ g, (-1 : ℝ) * f₂ g ∂μG = (-1 : ℝ) * ∫ g, f₂ g ∂μG := integral_const_mul (-1 : ℝ) _
    change ∫ g, f₁ g + (-1 : ℝ) * f₂ g ∂μG = 0 at h0
    linarith [hadd, hsm]
  let Λ : C_c(Q, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun F ↦ ∫ g, (havg_surj F).choose g ∂μG
      map_add' := fun F₁ F₂ ↦ by
        rw [havg_eq _ ((havg_surj F₁).choose + (havg_surj F₂).choose)
          (by rw [havg_add, (havg_surj F₁).choose_spec.1, (havg_surj F₂).choose_spec.1,
            (havg_surj (F₁ + F₂)).choose_spec.1])]
        exact integral_add
          ((havg_surj F₁).choose.continuous.integrable_of_hasCompactSupport
            (havg_surj F₁).choose.hasCompactSupport)
          ((havg_surj F₂).choose.continuous.integrable_of_hasCompactSupport
            (havg_surj F₂).choose.hasCompactSupport)
      map_smul' := fun c F ↦ by
        rw [havg_eq _ (c • (havg_surj F).choose)
          (by rw [havg_smul, (havg_surj F).choose_spec.1, (havg_surj (c • F)).choose_spec.1])]
        exact integral_const_mul c _
      monotone' := fun F₁ F₂ hle ↦ by
        change ∫ g, (havg_surj F₁).choose g ∂μG ≤ ∫ g, (havg_surj F₂).choose g ∂μG
        have hsub : 0 ≤ F₂ - F₁ := sub_nonneg.mpr hle
        have hs := (havg_surj (F₂ - F₁)).choose_spec
        have heq := havg_eq (havg_surj F₂).choose
          ((havg_surj F₁).choose + (havg_surj (F₂ - F₁)).choose)
          (by rw [havg_add, (havg_surj F₁).choose_spec.1, (havg_surj F₂).choose_spec.1, hs.1,
            add_sub_cancel])
        have hadd : ∫ g, (havg_surj F₁).choose g + (havg_surj (F₂ - F₁)).choose g ∂μG =
            ∫ g, (havg_surj F₁).choose g ∂μG + ∫ g, (havg_surj (F₂ - F₁)).choose g ∂μG :=
          integral_add
            ((havg_surj F₁).choose.continuous.integrable_of_hasCompactSupport
              (havg_surj F₁).choose.hasCompactSupport)
            ((havg_surj (F₂ - F₁)).choose.continuous.integrable_of_hasCompactSupport
              (havg_surj (F₂ - F₁)).choose.hasCompactSupport)
        have hnn : 0 ≤ ∫ g, (havg_surj (F₂ - F₁)).choose g ∂μG :=
          integral_nonneg fun g ↦ hs.2 (fun y ↦ hsub y) g
        change ∫ g, (havg_surj F₂).choose g ∂μG =
          ∫ g, (havg_surj F₁).choose g + (havg_surj (F₂ - F₁)).choose g ∂μG at heq
        linarith }
  have hΛ_avg (f : C_c(G, ℝ)) : Λ (avg f) = ∫ g, f g ∂μG :=
    havg_eq (havg_surj (avg f)).choose f (havg_surj (avg f)).choose_spec.1
  let ν : Measure Q := RealRMK.rieszMeasure Λ
  have _ : ν.Regular := RealRMK.regular_rieszMeasure Λ
  refine ⟨ν, inferInstance, ?_, inferInstance, fun g₀ ↦ ?_⟩
  · intro h0
    obtain ⟨f0, hf0_cs, hf0_nn, hf0_1⟩ := exists_continuous_nonneg_pos (1 : G)
    have hpos : 0 < ∫ g, (⟨f0, hf0_cs⟩ : C_c(G, ℝ)) g ∂μG :=
      f0.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hf0_cs hf0_nn hf0_1
    have h1 := RealRMK.integral_rieszMeasure Λ (avg ⟨f0, hf0_cs⟩)
    rw [hΛ_avg ⟨f0, hf0_cs⟩, show RealRMK.rieszMeasure Λ = 0 from h0, integral_zero_measure] at h1
    linarith
  · have _ : (ν.map (rightCosetMul R g₀)).Regular :=
      Measure.Regular.map (μ := ν) (rightCosetHomeomorph R g₀)
    refine Measure.ext_of_integral_eq_on_compactlySupported fun F ↦ ?_
    rw [show (rightCosetMul R g₀ : _ → _) = (rightCosetHomeomorph R g₀).toMeasurableEquiv from rfl,
      integral_map_equiv (rightCosetHomeomorph R g₀).toMeasurableEquiv F,
      RealRMK.integral_rieszMeasure Λ F]
    let F' : C_c(Q, ℝ) :=
      ⟨⟨fun x ↦ F (rightCosetHomeomorph R g₀ x),
        F.continuous.comp (rightCosetHomeomorph R g₀).continuous⟩,
       F.hasCompactSupport.comp_homeomorph (rightCosetHomeomorph R g₀)⟩
    have h1 : ∫ x, F ((rightCosetHomeomorph R g₀).toMeasurableEquiv x) ∂ν = Λ F' :=
      RealRMK.integral_rieszMeasure Λ F'
    obtain ⟨f, hf_avg, _⟩ := havg_surj F
    let f' : C_c(G, ℝ) :=
      ⟨⟨fun g ↦ f (g * g₀), f.continuous.comp (continuous_id.mul continuous_const)⟩,
       f.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight g₀)⟩
    have hf'_avg : avg f' = F' := by
      ext y; obtain ⟨g, rfl⟩ := hq.surjective y
      rw [show q g = Quotient.mk'' g from rfl, havg_mk]
      change ∫ r : R, f (r.1 * g * g₀) ∂μR = F (Quotient.mk'' (g * g₀))
      rw [← hf_avg, havg_mk]
      exact integral_congr_ae (Eventually.of_forall fun r ↦ by dsimp only; rw [mul_assoc])
    rw [h1, ← hf_avg, ← hf'_avg, hΛ_avg f, hΛ_avg f']
    exact integral_mul_right_eq_self (μ := μG) f g₀

end WeilQuotientTheory

end ContRepresentation
