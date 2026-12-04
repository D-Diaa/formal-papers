module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RatnerCompanionPillars
public import PaperLib.Dynamics.Homogeneous.RatnerRigidity

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.DiagonalRigidity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Ratner Applications: Connected Upgrades, SL(2, ℝ) Horocycle Rigidity, and Margulis–Oppenheim

Derives the major geometric and arithmetic `@[megatheorem_corollary]` consequences of Ratner's
measure classification, orbit-closure, and unipotent equidistribution theorems together with
Borel–Harish-Chandra:

1. **Ratner upgrades**: orbit-closure measure uniqueness and connected-component Ratner measure
   classification.
2. **Dani–Smillie, Hedlund, and Furstenberg horocycle theorems on `SL(2, ℝ) ⧸ Γ`**: horocycle
   ergodic measure classification, orbit-closure / equidistribution dichotomy, and cocompact
   minimality / unique ergodicity.
3. **Margulis's resolution of the Oppenheim conjecture**: density of `Q(ℤ³ \ {0})` for every
   nondegenerate, indefinite, irrational ternary quadratic form `Q`, together with the concrete
   `x₀² + √2 x₁² - x₂²` witness.

These consequences are exported via `Dynamics.ratner_measureClassification_connected` and
`Dynamics.ratner_horocycle_and_oppenheim_corollaries`.

## Main declarations

- `Dynamics.ratner_measureClassification_connected`: connected-component Ratner measure
  classification (`@[megatheorem_corollary]`).
- `Dynamics.ratner_horocycle_and_oppenheim_corollaries`: cohesive `@[megatheorem_corollary]`
  exporting orbit-closure measure uniqueness, Dani–Smillie horocycle rigidity, Hedlund minimality,
  Furstenberg unique ergodicity, and Margulis's resolution of the Oppenheim conjecture (including
  the concrete `x₀² + √2 x₁² - x₂²` witness).
-/

public section

open BoundedContinuousFunction Filter MeasureTheory Module Set Topology
open scoped ContDiff ENNReal Manifold Matrix MatrixGroups Matrix.Norms.Operator NNReal Pointwise

namespace Dynamics

/-! ### 1. Under standard Lean axioms, structural lemmas for orbits, horocycles, and
`upperParabolicSubgroup` -/
section StandardAxiomsStructuralHelpers

private lemma secondCountable_sl (n : ℕ) : SecondCountableTopology SL(n, ℝ) :=
  have _ : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  (⟨rfl⟩ : Topology.IsInducing (fun g : SL(n, ℝ) ↦ g.1)).secondCountableTopology

private lemma locallyCompact_sl (n : ℕ) : LocallyCompactSpace SL(n, ℝ) :=
  have _ : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) := Pi.locallyCompactSpace_of_finite
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

private lemma orbit_top_quotient_eq_univ' {G : Type*} [Group G] (Γ : Subgroup G) (x : G ⧸ Γ) :
    MulAction.orbit (⊤ : Subgroup G) x = univ := ext fun y ↦ by
  simp only [MulAction.mem_orbit_iff, mem_univ, iff_true]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x; obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨⟨h * g⁻¹, Subgroup.mem_top _⟩,
    by change QuotientGroup.mk (h * g⁻¹ * g) = QuotientGroup.mk h; rw [inv_mul_cancel_right]⟩

private lemma exists_pullback_smulInvariant_closed_orbit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {Γ L : Subgroup G} {g : G} [T2Space (G ⧸ Γ)] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (hL_cl : IsClosed (L : Set G))
    (horb_cl : IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)))
    {ν : Measure (G ⧸ Γ)} (hprob : IsProbabilityMeasure ν)
    (hinvL : SMulInvariantMeasure L (G ⧸ Γ) ν)
    (hcompl0 : ν (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ))ᶜ = 0) :
    ∃ (μL : @Measure (L ⧸ orbitStabilizerSubgroup L Γ g)
        (borel (L ⧸ orbitStabilizerSubgroup L Γ g))),
      @IsProbabilityMeasure _ (borel _) μL ∧
      @SMulInvariantMeasure L (L ⧸ orbitStabilizerSubgroup L Γ g) _ (borel _) μL ∧
      @Measure.map _ _ (borel _) _ (homogeneousOrbitMap L Γ g) μL = ν := by
  have _ : LocallyCompactSpace (G ⧸ Γ) := QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
  have _ : LocallyCompactSpace L := hL_cl.locallyCompactSpace
  have _ : SecondCountableTopology L := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : SigmaCompactSpace L := sigmaCompactSpace_of_locallyCompact_secondCountable
  let Q := L ⧸ orbitStabilizerSubgroup L Γ g
  let O := MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)
  let e : Q ≃ₜ O := homogeneousOrbitHomeomorphOfIsClosed horb_cl
  let _ : MeasurableSpace Q := borel Q; have _ : BorelSpace Q := ⟨rfl⟩
  have hval_me : MeasurableEmbedding (Subtype.val : O → G ⧸ Γ) :=
    horb_cl.isClosedEmbedding_subtypeVal.measurableEmbedding
  let μL : Measure Q := Measure.map e.symm (Measure.comap Subtype.val ν)
  have hμL_apply {A : Set Q} (hA : MeasurableSet A) :
      μL A = ν ((Subtype.val : O → G ⧸ Γ) '' (e.symm ⁻¹' A)) := by
    rw [Measure.map_apply e.symm.continuous.measurable hA, Measure.comap_apply Subtype.val
      hval_me.injective (fun _ hs ↦ hval_me.measurableSet_image.mpr hs) _
      (hA.preimage e.symm.continuous.measurable)]
  have he_smul (l : L) (z : O) : e.symm (l • z) = l • e.symm z := e.injective <| by
    rw [Homeomorph.apply_symm_apply, show e (l • e.symm z) = l • e (e.symm z) from
      homogeneousOrbitHomeomorphOfIsClosed_smul horb_cl l (e.symm z), Homeomorph.apply_symm_apply]
  refine ⟨μL, ⟨by
    rw [hμL_apply MeasurableSet.univ, preimage_univ, image_univ, Subtype.range_val]
    have hadd := measure_add_measure_compl horb_cl.measurableSet (μ := ν)
    rwa [hcompl0, add_zero, hprob.measure_univ] at hadd⟩, ⟨fun l A hA ↦ by
    rw [hμL_apply (hA.preimage (continuous_const_smul l).measurable), hμL_apply hA,
      show (Subtype.val : O → G ⧸ Γ) '' (e.symm ⁻¹' ((l • ·) ⁻¹' A)) =
        (l • · : G ⧸ Γ → G ⧸ Γ) ⁻¹' ((Subtype.val : O → G ⧸ Γ) '' (e.symm ⁻¹' A)) from
        ext fun x ↦ ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨l • z, by simpa [he_smul] using hz, rfl⟩,
          by rintro ⟨w, hw, hwx⟩; obtain ⟨l', hl'⟩ := w.2
             have hxO : x ∈ (O : Set (G ⧸ Γ)) := ⟨l⁻¹ * l', by
               change (l⁻¹ * l' : L) • (QuotientGroup.mk g : G ⧸ Γ) = x
               rw [mul_smul, show l' • _ = (w : G ⧸ Γ) from hl', (hwx : _ = l • x),
                 inv_smul_smul]⟩
             refine ⟨⟨x, hxO⟩, ?_, rfl⟩
             have hlw : l • (⟨x, hxO⟩ : O) = w := Subtype.ext (hwx : (w : G ⧸ Γ) = l • x).symm
             simpa only [mem_preimage, ← he_smul, hlw] using hw⟩]
    exact hinvL.measure_preimage_smul l
      (hval_me.measurableSet_image.mpr (hA.preimage e.symm.continuous.measurable))⟩,
    Measure.ext fun B hB ↦ ?_⟩
  have hf_m := (continuous_homogeneousOrbitMap L Γ g).measurable
  rw [Measure.map_apply hf_m hB, hμL_apply (hB.preimage hf_m),
    show (Subtype.val : O → G ⧸ Γ) '' (e.symm ⁻¹' (homogeneousOrbitMap L Γ g ⁻¹' B)) =
      B ∩ (O : Set (G ⧸ Γ)) from ext fun x ↦
      ⟨by rintro ⟨z, hz, rfl⟩; have hz' : homogeneousOrbitMap L Γ g (e.symm z) ∈ B := hz
          rw [← coe_homogeneousOrbitHomeomorphOfIsClosed_apply horb_cl,
            Homeomorph.apply_symm_apply] at hz'; exact ⟨hz', z.2⟩,
       by rintro ⟨hxB, hxO⟩; refine ⟨⟨x, hxO⟩, ?_, rfl⟩
          change homogeneousOrbitMap L Γ g (e.symm ⟨x, hxO⟩) ∈ B
          rw [← coe_homogeneousOrbitHomeomorphOfIsClosed_apply horb_cl,
            Homeomorph.apply_symm_apply]; exact hxB⟩]
  have hdiff0 : ν (B \ (O : Set (G ⧸ Γ))) = 0 := measure_mono_null (fun _ h ↦ h.2) hcompl0
  have hsplit := measure_inter_add_sdiff B horb_cl.measurableSet (μ := ν)
  rwa [hdiff0, add_zero] at hsplit

private lemma eq_of_smulInvariant_probabilityMeasure_closed_orbit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {Γ L : Subgroup G} [DiscreteTopology Γ] [T2Space (G ⧸ Γ)]
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (hL_cl : IsClosed (L : Set G)) {x : G ⧸ Γ} (horb_cl : IsClosed (MulAction.orbit L x))
    {ν₁ ν₂ : Measure (G ⧸ Γ)} (hprob₁ : IsProbabilityMeasure ν₁)
    (hinv₁ : SMulInvariantMeasure L (G ⧸ Γ) ν₁) (hcompl₁ : ν₁ (MulAction.orbit L x)ᶜ = 0)
    (hprob₂ : IsProbabilityMeasure ν₂) (hinv₂ : SMulInvariantMeasure L (G ⧸ Γ) ν₂)
    (hcompl₂ : ν₂ (MulAction.orbit L x)ᶜ = 0) : ν₁ = ν₂ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨μ₁, _, _, hm₁⟩ :=
    exists_pullback_smulInvariant_closed_orbit hL_cl horb_cl hprob₁ hinv₁ hcompl₁
  obtain ⟨μ₂, _, _, hm₂⟩ :=
    exists_pullback_smulInvariant_closed_orbit hL_cl horb_cl hprob₂ hinv₂ hcompl₂
  have _ : LocallyCompactSpace L := hL_cl.locallyCompactSpace
  have _ : SecondCountableTopology L := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : DiscreteTopology (orbitStabilizerSubgroup L Γ g) :=
    discreteTopology_orbitStabilizerSubgroup L Γ g
  let _ : MeasurableSpace (L ⧸ orbitStabilizerSubgroup L Γ g) := borel _
  have _ : BorelSpace (L ⧸ orbitStabilizerSubgroup L Γ g) := ⟨rfl⟩
  rw [← hm₁, ← hm₂, (eq_of_smulInvariant_probabilityMeasure_quotient : μ₁ = μ₂)]

private lemma not_exists_shiftOne_invariant_prob {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Λ : Subgroup G} {μQ : @Measure (G ⧸ Λ) (borel (G ⧸ Λ))}
    (hprob : @IsProbabilityMeasure _ (borel _) μQ)
    (hinv : @SMulInvariantMeasure G (G ⧸ Λ) _ (borel _) μQ)
    (φ : G ⧸ Λ → ℝ) (hφ_cont : Continuous φ) (g₁ : G)
    (hshift : ∀ y : G ⧸ Λ, φ (g₁ • y) = 1 + φ y) : False := by
  let _ : MeasurableSpace (G ⧸ Λ) := borel (G ⧸ Λ); have _ : BorelSpace (G ⧸ Λ) := ⟨rfl⟩
  let ν : Measure ℝ := Measure.map φ μQ
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [Measure.map_apply hφ_cont.measurable MeasurableSet.univ, preimage_univ, hprob.measure_univ]⟩
  have hν_inv : Measure.map (fun t : ℝ ↦ 1 + t) ν = ν := by
    have hm : Measure.map (fun x : G ⧸ Λ ↦ g₁ • x) μQ = μQ := Measure.ext fun E hE ↦ by
      rw [Measure.map_apply (continuous_const_smul g₁).measurable hE,
        hinv.measure_preimage_smul g₁ hE]
    rw [Measure.map_map (continuous_const_add 1).measurable hφ_cont.measurable,
      show ((1 + ·) ∘ φ) = φ ∘ (g₁ • ·) from funext fun y ↦ (hshift y).symm,
      ← Measure.map_map hφ_cont.measurable (continuous_const_smul g₁).measurable, hm]
  have hstep (a : ℝ) : ν (Ico (a + 1) (a + 2)) = ν (Ico a (a + 1)) := by
    conv_lhs => rw [← hν_inv]
    rw [Measure.map_apply (continuous_const_add 1).measurable measurableSet_Ico,
      show (1 + ·) ⁻¹' Ico (a + 1) (a + 2) = Ico a (a + 1) from
        ext fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩]
  have hsh (k : ℤ) : ν (Ico (k : ℝ) ((k : ℝ) + 1)) = ν (Ico (0 : ℝ) 1) := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show ((↑(n : ℕ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
        show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, hstep]; simpa using ih
    | pred n ih =>
      have h1 := hstep (-(n : ℝ) - 1)
      rw [show -(n : ℝ) - 1 + 1 = -(n : ℝ) by ring,
        show -(n : ℝ) - 1 + 2 = -(n : ℝ) + 1 by ring] at h1
      rw [show ((-(n : ℤ) - 1 : ℤ) : ℝ) = -(n : ℝ) - 1 by push_cast; ring,
        show -(n : ℝ) - 1 + 1 = -(n : ℝ) by ring, ← h1]; simpa using ih
  have huniv : (⋃ k : ℤ, Ico (k : ℝ) ((k : ℝ) + 1)) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Ico (k : ℝ) ((k : ℝ) + 1)) :=
    fun i j hij ↦ Set.disjoint_iff.mpr fun _ ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩ ↦ hij <| by
      have h1 : i < j + 1 := Int.cast_lt (R := ℝ).mp (by push_cast; exact hi1.trans_lt hj2)
      have h2 : j < i + 1 := Int.cast_lt (R := ℝ).mp (by push_cast; exact hj1.trans_lt hi2)
      omega
  have hsum : (1 : ℝ≥0∞) = ∑' _k : ℤ, ν (Ico (0 : ℝ) 1) := by
    rw [← hν_prob.measure_univ, ← huniv, measure_iUnion hdisj fun _ ↦ measurableSet_Ico]
    exact tsum_congr hsh
  by_cases h0 : ν (Ico (0 : ℝ) 1) = 0
  · rw [h0] at hsum; simp at hsum
  · exact ENNReal.top_ne_one
      ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℤ) h0).symm.trans hsum.symm)

private lemma not_exists_smulInvariant_prob_upperParabolic
    {Λ : Subgroup upperParabolicSubgroup} [DiscreteTopology Λ]
    {μP : @Measure (upperParabolicSubgroup ⧸ Λ) (borel (upperParabolicSubgroup ⧸ Λ))}
    (hprob : @IsProbabilityMeasure _ (borel _) μP)
    (hinv : @SMulInvariantMeasure upperParabolicSubgroup
      (upperParabolicSubgroup ⧸ Λ) _ (borel _) μP) : False := by
  have hp00 (a b : upperParabolicSubgroup) : (a * b).1.1 0 0 = a.1.1 0 0 * b.1.1 0 0 := by
    change (a.1.1 * b.1.1) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, (mem_upperParabolicSubgroup_iff.mp b.2).1, mul_zero,
      add_zero]
  have hp01 (a b : upperParabolicSubgroup) :
      (a * b).1.1 0 1 = a.1.1 0 0 * b.1.1 0 1 + a.1.1 0 1 * b.1.1 1 1 := by
    change (a.1.1 * b.1.1) 0 1 = _; rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hpdet (p : upperParabolicSubgroup) : p.1.1 0 0 * p.1.1 1 1 = 1 := by
    have hd := p.1.2; rw [Matrix.det_fin_two, (mem_upperParabolicSubgroup_iff.mp p.2).1] at hd
    linarith
  have hinv00 (p : upperParabolicSubgroup) : (p⁻¹).1.1 0 0 = (p.1.1 0 0)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by
      have h := hp00 p p⁻¹; rw [mul_inv_cancel] at h; simpa using h.symm)
  have hcent (i j : Fin 2) : Continuous fun p : upperParabolicSubgroup ↦ p.1.1 i j :=
    (continuous_apply_apply i j).comp
      ((continuous_subtype_val : Continuous fun g : SL(2, ℝ) ↦ g.1).comp
        (continuous_subtype_val : Continuous fun q : upperParabolicSubgroup ↦ q.1))
  by_cases hdiag : ∀ γ ∈ Λ, γ.1.1 0 0 = 1
  · let φ : upperParabolicSubgroup ⧸ Λ → ℝ :=
      Quotient.lift (fun p : upperParabolicSubgroup ↦ Real.log (p.1.1 0 0)) fun a b hab ↦ by
        rw [show b.1.1 0 0 = (a * (a⁻¹ * b)).1.1 0 0 by rw [mul_inv_cancel_left], hp00,
          hdiag _ (QuotientGroup.leftRel_apply.mp hab), mul_one]
    refine not_exists_shiftOne_invariant_prob hprob hinv φ (continuous_quot_lift _
      (continuous_iff_continuousAt.mpr fun p ↦ ContinuousAt.log (hcent 0 0).continuousAt
        (mem_upperParabolicSubgroup_iff.mp p.2).2.ne'))
      ⟨sl2Geodesic 1, sl2Geodesic_mem_upperParabolicSubgroup 1⟩ fun y ↦ ?_
    induction y using QuotientGroup.induction_on with | H p =>
    change Real.log ((⟨sl2Geodesic 1, _⟩ * p).1.1 0 0) = 1 + Real.log (p.1.1 0 0)
    rw [hp00, show (sl2Geodesic 1).1 0 0 = Real.exp 1 by simp,
      Real.log_mul (Real.exp_pos 1).ne' (mem_upperParabolicSubgroup_iff.mp p.2).2.ne', Real.log_exp]
  · push Not at hdiag; obtain ⟨γ₁, hγ₁Λ, hγ₁ne⟩ := hdiag
    obtain ⟨γ₀, hγ₀Λ, hγ₀gt⟩ : ∃ γ₀ ∈ Λ, 1 < γ₀.1.1 0 0 := by
      rcases lt_or_gt_of_ne hγ₁ne with hlt | hgt
      · refine ⟨γ₁⁻¹, Λ.inv_mem hγ₁Λ, ?_⟩
        rw [hinv00]; exact one_lt_inv_iff₀.mpr ⟨(mem_upperParabolicSubgroup_iff.mp γ₁.2).2, hlt⟩
      · exact ⟨γ₁, hγ₁Λ, hgt⟩
    let a₀ : ℝ := γ₀.1.1 0 0; have ha₀1 : a₀ ^ 2 - 1 ≠ 0 := by nlinarith
    let c : ℝ := γ₀.1.1 0 1 * a₀ / (a₀ ^ 2 - 1)
    let f (p : upperParabolicSubgroup) : ℝ := p.1.1 0 1 * p.1.1 0 0 - c * (p.1.1 0 0 ^ 2 - 1)
    have hf_mul (p q : upperParabolicSubgroup) : f (p * q) = p.1.1 0 0 ^ 2 * f q + f p := by
      dsimp only [f]; rw [hp00, hp01]; linear_combination (p.1.1 0 1 * p.1.1 0 0) * hpdet q
    have hf_γ₀ : f γ₀ = 0 := by
      change γ₀.1.1 0 1 * a₀ - γ₀.1.1 0 1 * a₀ / (a₀ ^ 2 - 1) * (a₀ ^ 2 - 1) = 0
      rw [div_mul_cancel₀ _ ha₀1, sub_self]
    have hf_γ₀inv : f γ₀⁻¹ = 0 := by
      have h := hf_mul γ₀⁻¹ γ₀; rw [inv_mul_cancel, hf_γ₀, mul_zero, zero_add] at h
      simpa [f] using h.symm
    have hf_conj (γ : upperParabolicSubgroup) (k : ℕ) :
        f (γ₀⁻¹ ^ k * γ * γ₀ ^ k) = (a₀⁻¹ ^ 2) ^ k * f γ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show γ₀⁻¹ ^ (k + 1) * γ * γ₀ ^ (k + 1) = γ₀⁻¹ * (γ₀⁻¹ ^ k * γ * γ₀ ^ k) * γ₀ by
          rw [pow_succ', pow_succ]; group, hf_mul, hf_γ₀, mul_zero, zero_add, hf_mul, hf_γ₀inv,
          add_zero, hinv00, ih, pow_succ']; ring
    have hno_u (γ : upperParabolicSubgroup) (hγΛ : γ ∈ Λ) (hγ00 : γ.1.1 0 0 = 1) : γ = 1 := by
      by_contra hγne
      let seq (k : ℕ) : Λ := (⟨γ₀, hγ₀Λ⟩ : Λ)⁻¹ ^ k * ⟨γ, hγΛ⟩ * ⟨γ₀, hγ₀Λ⟩ ^ k
      have hseq_ne (k : ℕ) : seq k ≠ 1 := fun h1 ↦ hγne <| congrArg Subtype.val <| by
        calc (⟨γ, hγΛ⟩ : Λ) = (⟨γ₀, hγ₀Λ⟩ : Λ) ^ k * seq k * (⟨γ₀, hγ₀Λ⟩ : Λ)⁻¹ ^ k := by
              dsimp only [seq]; group
          _ = 1 := by rw [h1, mul_one, inv_pow, mul_inv_cancel]
      have hseq00 (k : ℕ) : (seq k).1.1.1 0 0 = 1 := by
        induction k with
        | zero => simpa [seq] using hγ00
        | succ k ih =>
          have hst : (seq (k + 1)).1 = γ₀⁻¹ * (seq k).1 * γ₀ := by
            simp only [seq, Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv]
            rw [pow_succ', pow_succ]; group
          rw [hst, hp00, hp00, hinv00, ih, mul_one, inv_mul_cancel₀ (zero_lt_one.trans hγ₀gt).ne']
      have hlim_mat :
          Tendsto (fun k : ℕ ↦ ((seq k).1.1 : Matrix (Fin 2) (Fin 2) ℝ)) atTop
            (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
        refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
        fin_cases i <;> fin_cases j
        · simp [hseq00]
        · have h01 (k : ℕ) :
              ((seq k).1.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = (a₀⁻¹ ^ 2) ^ k * f γ := by
            have hc := hf_conj γ k; dsimp only [f] at hc
            have h0 := hseq00 k; change (γ₀⁻¹ ^ k * γ * γ₀ ^ k).1.1 0 0 = 1 at h0
            rw [h0] at hc; simpa [seq] using hc
          have hlt : a₀⁻¹ ^ 2 < 1 := by
            have h1 : a₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ₀gt
            have h0 : 0 < a₀⁻¹ := inv_pos.mpr (zero_lt_one.trans hγ₀gt); nlinarith
          simpa [h01] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg a₀⁻¹) hlt).mul_const (f γ)
        · simp [fun k ↦ (mem_upperParabolicSubgroup_iff.mp (seq k).1.2).1]
        · have h11 (k : ℕ) : ((seq k).1.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by
            have hd := hpdet (seq k).1; rw [hseq00 k, one_mul] at hd; exact hd
          simp [h11]
      have hlim_sl : Tendsto (fun k : ℕ ↦ (seq k).1.1) atTop (𝓝 (1 : SL(2, ℝ))) :=
        Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.tendsto_nhds_iff.mpr hlim_mat
      have hlim_up :
          Tendsto (fun k : ℕ ↦ (seq k).1) atTop (𝓝 (1 : upperParabolicSubgroup)) :=
        Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hlim_sl
      have hlim_Λ : Tendsto seq atTop (𝓝 (1 : Λ)) :=
        Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hlim_up
      obtain ⟨N, hN⟩ := tendsto_atTop'.mp hlim_Λ _
        ((isOpen_discrete ({(1 : Λ)} : Set Λ)).mem_nhds rfl)
      exact hseq_ne N (hN N le_rfl)
    have hf_zero (γ : upperParabolicSubgroup) (hγΛ : γ ∈ Λ) : f γ = 0 := by
      have hcomm : γ₀ * γ * γ₀⁻¹ * γ⁻¹ = 1 := hno_u _ (Λ.mul_mem (Λ.mul_mem (Λ.mul_mem hγ₀Λ hγΛ)
        (Λ.inv_mem hγ₀Λ)) (Λ.inv_mem hγΛ)) <| by
        rw [hp00, hp00, hp00, hinv00, hinv00]
        have h1 := (mem_upperParabolicSubgroup_iff.mp γ₀.2).2.ne'
        have h2 := (mem_upperParabolicSubgroup_iff.mp γ.2).2.ne'; field_simp
      have hγc : γ₀ * γ = γ * γ₀ := by
        calc γ₀ * γ = (γ₀ * γ * γ₀⁻¹ * γ⁻¹) * (γ * γ₀) := by group
          _ = γ * γ₀ := by rw [hcomm, one_mul]
      have hfeq := congrArg f hγc; rw [hf_mul, hf_mul, hf_γ₀, mul_zero, zero_add, add_zero] at hfeq
      exact (mul_eq_zero.mp (by linear_combination hfeq : (a₀ ^ 2 - 1) * f γ = 0)).resolve_left ha₀1
    let ψ : upperParabolicSubgroup ⧸ Λ → ℝ := Quotient.lift f fun a b hab ↦ by
      rw [show b = a * (a⁻¹ * b) by group, hf_mul, hf_zero _ (QuotientGroup.leftRel_apply.mp hab),
        mul_zero, zero_add]
    have hψ_c : Continuous ψ := continuous_quot_lift _
      (((hcent 0 1).mul (hcent 0 0)).sub
        (continuous_const.mul (((hcent 0 0).pow 2).sub continuous_const)))
    let u₁ : upperParabolicSubgroup :=
      ⟨sl2UpperHorocycle 1, sl2UpperHorocycle_mem_upperParabolicSubgroup 1⟩
    refine not_exists_shiftOne_invariant_prob hprob hinv ψ hψ_c u₁ fun y ↦ ?_
    induction y using QuotientGroup.induction_on with | H p =>
    change f (u₁ * p) = 1 + f p; rw [hf_mul]; simp [f, u₁]; ring

private lemma exists_pos_period_of_smulInvariant_prob_sl2UpperHorocycle
    {Λ : Subgroup sl2UpperHorocycleSubgroup}
    {μU : @Measure (sl2UpperHorocycleSubgroup ⧸ Λ) (borel (sl2UpperHorocycleSubgroup ⧸ Λ))}
    (hprob : @IsProbabilityMeasure _ (borel _) μU)
    (hinv : @SMulInvariantMeasure sl2UpperHorocycleSubgroup
      (sl2UpperHorocycleSubgroup ⧸ Λ) _ (borel _) μU) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      (⟨sl2UpperHorocycle t₀, mem_sl2UpperHorocycleSubgroup_iff.mpr ⟨t₀, rfl⟩⟩ :
        sl2UpperHorocycleSubgroup) ∈ Λ := by
  have hne : Λ ≠ ⊥ := fun hbot ↦ by
    let φ : sl2UpperHorocycleSubgroup ⧸ Λ → ℝ :=
      Quotient.lift (fun u : sl2UpperHorocycleSubgroup ↦ u.1.1 0 1) fun a b hab ↦ by
        have hm := QuotientGroup.leftRel_apply.mp hab
        rw [hbot, Subgroup.mem_bot] at hm; rw [inv_mul_eq_one.mp hm]
    refine not_exists_shiftOne_invariant_prob hprob hinv φ
      (continuous_quot_lift _ ((continuous_apply_apply 0 1).comp
        ((continuous_subtype_val : Continuous fun g : SL(2, ℝ) ↦ g.1).comp continuous_subtype_val)))
      ⟨sl2UpperHorocycle 1, mem_sl2UpperHorocycleSubgroup_iff.mpr ⟨1, rfl⟩⟩ fun y ↦ ?_
    induction y using QuotientGroup.induction_on with | H u =>
    obtain ⟨s, hs⟩ := mem_sl2UpperHorocycleSubgroup_iff.mp u.2
    change (sl2UpperHorocycle 1 * u.1).1 0 1 = 1 + u.1.1 0 1
    rw [← hs, ← sl2UpperHorocycle_add]; simp
  obtain ⟨u, huΛ, hu1⟩ : ∃ u ∈ Λ, u ≠ 1 := by
    by_contra! h; exact hne ((Subgroup.eq_bot_iff_forall Λ).mpr h)
  obtain ⟨t, ht⟩ := mem_sl2UpperHorocycleSubgroup_iff.mp u.2
  have ht0 : t ≠ 0 := by rintro rfl; exact hu1 (Subtype.ext (by simpa using ht.symm))
  rcases lt_or_gt_of_ne ht0 with hlt | hgt
  · exact ⟨-t, neg_pos.mpr hlt, (Subtype.ext (by simp [← ht, sl2UpperHorocycle_inv]) :
      u⁻¹ = ⟨sl2UpperHorocycle (-t), _⟩) ▸ Λ.inv_mem huΛ⟩
  · exact ⟨t, hgt, (Subtype.ext ht.symm : u = ⟨sl2UpperHorocycle t, _⟩) ▸ huΛ⟩

private lemma sl2_closed_connected_orbit_dichotomy
    {Γ L : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]
    [MeasurableSpace (SL(2, ℝ) ⧸ Γ)] [BorelSpace (SL(2, ℝ) ⧸ Γ)]
    (hUL : sl2UpperHorocycleSubgroup ≤ L) (hL_cl : IsClosed (L : Set SL(2, ℝ)))
    (hL_conn : IsConnected (L : Set SL(2, ℝ))) {g : SL(2, ℝ)}
    (horb_cl : IsClosed (MulAction.orbit L (QuotientGroup.mk g : SL(2, ℝ) ⧸ Γ)))
    {ν : Measure (SL(2, ℝ) ⧸ Γ)} (hprob : IsProbabilityMeasure ν)
    (hinvL : SMulInvariantMeasure L (SL(2, ℝ) ⧸ Γ) ν)
    (hcompl0 : ν (MulAction.orbit L (QuotientGroup.mk g : SL(2, ℝ) ⧸ Γ))ᶜ = 0) :
    (L = sl2UpperHorocycleSubgroup ∧ ∃ t₀ : ℝ, 0 < t₀ ∧
      sl2UpperHorocycle t₀ • (QuotientGroup.mk g : SL(2, ℝ) ⧸ Γ) = QuotientGroup.mk g) ∨
    L = ⊤ := by
  have _ : IsClosed (Γ : Set SL(2, ℝ)) := Subgroup.isClosed_of_discreteTopology
  have _ : T2Space (SL(2, ℝ) ⧸ Γ) := QuotientGroup.instT2Space
  have _ : LocallyCompactSpace SL(2, ℝ) := locallyCompact_sl 2
  have _ : SecondCountableTopology SL(2, ℝ) := secondCountable_sl 2
  obtain ⟨μL, hp, hi, _⟩ :=
    exists_pullback_smulInvariant_closed_orbit hL_cl horb_cl hprob hinvL hcompl0
  have _ : DiscreteTopology (orbitStabilizerSubgroup L Γ g) :=
    discreteTopology_orbitStabilizerSubgroup L Γ g
  rcases eq_sl2UpperHorocycle_or_upperParabolic_or_top_of_le hL_cl hL_conn hUL with rfl | rfl | rfl
  · obtain ⟨t₀, ht₀, hm⟩ := exists_pos_period_of_smulInvariant_prob_sl2UpperHorocycle hp hi
    exact Or.inl ⟨rfl, t₀, ht₀, by
      rwa [orbitStabilizerSubgroup_eq_stabilizer, MulAction.mem_stabilizer_iff] at hm⟩
  · exact absurd (not_exists_smulInvariant_prob_upperParabolic hp hi) (by tauto)
  · exact Or.inr rfl
end StandardAxiomsStructuralHelpers

/-! ### 2. Cohesive Ratner upgrades, `SL(2, ℝ)` horocycle rigidity, and Margulis–Oppenheim -/
section RatnerApplicationsCorollaries

/-- **Connected-Component Ratner Measure Classification**: if `U ≤ G` is a connected subgroup
generated by `Ad`-unipotent elements, then every `U`-ergodic probability measure `ν` on `G ⧸ Γ` is
homogeneous for a closed *connected* subgroup `L₀ ≤ G` containing `U`. -/
@[megatheorem_corollary]
theorem ratner_measureClassification_connected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [ConnectedSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (U : Subgroup G) (hU_conn : IsConnected (U : Set G)) (hU : IsAdUnipotentGenerated I U)
    (ν : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν] [ErgodicSMul U (G ⧸ Γ) ν] :
    ∃ (L₀ : Subgroup G) (g : G),
      U ≤ L₀ ∧ IsClosed (L₀ : Set G) ∧ IsConnected (L₀ : Set G) ∧
      IsClosed (MulAction.orbit L₀ (QuotientGroup.mk g : G ⧸ Γ)) ∧
      SMulInvariantMeasure L₀ (G ⧸ Γ) ν ∧
      ν (MulAction.orbit L₀ (QuotientGroup.mk g : G ⧸ Γ))ᶜ = 0 ∧
      ν.support = MulAction.orbit L₀ (QuotientGroup.mk g : G ⧸ Γ) := by
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have _ : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have _ : T2Space (G ⧸ Γ) := QuotientGroup.instT2Space
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  obtain ⟨L, g₀, hUL, hL_cl, horb_cl, hinvL, hsupp⟩ :=
    PaperLib.Dynamics.smulInvariantMeasure_and_support_eq_orbit_of_ergodic_adUnipotent
      (I := I) Γ U hU ν
  have _ : LocallyCompactSpace L := hL_cl.locallyCompactSpace
  have _ : SecondCountableTopology L := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : SigmaCompactSpace L := sigmaCompactSpace_of_locallyCompact_secondCountable
  have _ : LocallyCompactSpace (G ⧸ Γ) := QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
  have _ : LocallyConnectedSpace L := by
    obtain ⟨dL⟩ :=
      TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed
        (I := I) hL_cl
    let _ := dL.chartedSpace
    exact ChartedSpace.locallyConnectedSpace
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) L).toSubmodule L
  let K : Subgroup L := Subgroup.connectedComponentOfOne L; let L₀ : Subgroup G := K.map L.subtype
  have hK_open : IsOpen (K : Set L) := isOpen_connectedComponent
  have hK_normal : K.Normal := ⟨fun k hk l ↦ by
    have hconj : Continuous fun x : L ↦ l * x * l⁻¹ :=
      (continuous_const_mul l).mul continuous_const
    have hsub := hconj.image_connectedComponent_subset (1 : L)
    rw [show l * (1 : L) * l⁻¹ = 1 by simp] at hsub; exact hsub ⟨k, hk, rfl⟩⟩
  have hL₀_cl : IsClosed (L₀ : Set G) :=
    hL_cl.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hL₀_conn : IsConnected (L₀ : Set G) :=
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hUL₀ : U ≤ L₀ := fun u hu ↦ by
    have hU_sub : (Subtype.val : L → G) ⁻¹' (U : Set G) ⊆ connectedComponent (1 : L) :=
      IsPreconnected.subset_connectedComponent
        (Topology.IsInducing.subtypeVal.isPreconnected_image.mp <| by
          convert hU_conn.isPreconnected using 1
          exact image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hUL))
        (by change (1 : G) ∈ U; exact U.one_mem)
    exact ⟨⟨u, hUL hu⟩, hU_sub hu, rfl⟩
  have hL₀_le : L₀ ≤ L := by rintro _ ⟨l, _, rfl⟩; exact l.2
  have hinvL₀ : SMulInvariantMeasure L₀ (G ⧸ Γ) ν :=
    ⟨fun l s hs ↦ hinvL.measure_preimage_smul ⟨l.1, hL₀_le l.2⟩ hs⟩
  let O := MulAction.orbit L (QuotientGroup.mk g₀ : G ⧸ Γ)
  let e := homogeneousOrbitHomeomorphOfIsClosed horb_cl
  have hL₀_sub (l : L) : MulAction.orbit L₀ (QuotientGroup.mk ((l : G) * g₀) : G ⧸ Γ) ⊆ O := by
    rintro _ ⟨a, rfl⟩; exact ⟨⟨a.1, hL₀_le a.2⟩ * l,
      by change QuotientGroup.mk ((a.1 * (l : G)) * g₀) = _; rw [mul_assoc]; rfl⟩
  have hL₀_open (l : L) : IsOpen ((Subtype.val : O → G ⧸ Γ) ⁻¹'
      MulAction.orbit L₀ (QuotientGroup.mk ((l : G) * g₀) : G ⧸ Γ)) := by
    rw [← e.isOpen_preimage, ← (QuotientGroup.isQuotientMap_mk _).isOpen_preimage]
    have hpre : (QuotientGroup.mk (s := orbitStabilizerSubgroup L Γ g₀)) ⁻¹' (e ⁻¹'
        ((Subtype.val : O → G ⧸ Γ) ⁻¹' MulAction.orbit L₀ (QuotientGroup.mk ((l : G) * g₀)))) =
        ⋃ γ : orbitStabilizerSubgroup L Γ g₀, (fun x : L ↦ x * (l * γ.1)⁻¹) ⁻¹' (K : Set L) := by
      ext x; simp only [mem_preimage, mem_iUnion, SetLike.mem_coe, MulAction.mem_orbit_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨a, ⟨k, hkK, rfl⟩⟩, ha⟩
        have hmk : (QuotientGroup.mk ((x : G) * g₀) : G ⧸ Γ) =
            QuotientGroup.mk ((k : G) * ((l : G) * g₀)) := by
          simpa [e, homogeneousOrbitHomeomorphOfIsClosed_mk, mul_assoc] using ha.symm
        exact ⟨⟨(k * l)⁻¹ * x, mk_mul_eq_mk_mul_iff_mem_orbitStabilizerSubgroup.mp
          (by simpa [mul_assoc] using hmk.symm)⟩, by
          rw [show x * (l * ((k * l)⁻¹ * x))⁻¹ = k by group]; exact hkK⟩
      · rintro ⟨γ, hγK⟩
        refine ⟨⟨(x * (l * γ.1)⁻¹ : L).1, ⟨x * (l * γ.1)⁻¹, hγK, rfl⟩⟩, ?_⟩
        change QuotientGroup.mk (((x * (l * γ.1)⁻¹ : L) : G) * ((l : G) * g₀)) =
          (e (QuotientGroup.mk x) : G ⧸ Γ)
        rw [coe_homogeneousOrbitHomeomorphOfIsClosed_apply, homogeneousOrbitMap_mk,
          QuotientGroup.eq,
          show (((x * (l * γ.1)⁻¹ : L) : G) * ((l : G) * g₀))⁻¹ * ((x : G) * g₀) =
            g₀⁻¹ * (γ.1 : G) * g₀ by simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group]
        exact mem_orbitStabilizerSubgroup_iff.mp γ.2
    rw [hpre]; exact isOpen_iUnion fun _ ↦ hK_open.preimage (continuous_mul_const _)
  have hL₀_orb_cl (l : L) :
      IsClosed (MulAction.orbit L₀ (QuotientGroup.mk ((l : G) * g₀) : G ⧸ Γ)) := by
    have hcl_in_O : IsClosed ((Subtype.val : O → G ⧸ Γ) ⁻¹'
        MulAction.orbit L₀ (QuotientGroup.mk ((l : G) * g₀) : G ⧸ Γ)) := by
      rw [← isOpen_compl_iff, show ((Subtype.val : O → G ⧸ Γ) ⁻¹'
          MulAction.orbit L₀ (QuotientGroup.mk ((l : G) * g₀) : G ⧸ Γ))ᶜ =
          ⋃ (l' : L) (_ : QuotientGroup.mk ((l' : G) * g₀) ∉
            MulAction.orbit L₀ (QuotientGroup.mk ((l : G) * g₀) : G ⧸ Γ)),
            (Subtype.val : O → G ⧸ Γ) ⁻¹' MulAction.orbit L₀ (QuotientGroup.mk ((l' : G) * g₀)) by
        ext ⟨z, l', rfl⟩; simp only [mem_compl_iff, mem_preimage, mem_iUnion]
        refine ⟨fun hnot ↦ ⟨l', hnot, ⟨1, one_smul _ _⟩⟩, fun ⟨_, hnot, a, ha⟩ ⟨b, hb⟩ ↦ hnot ?_⟩
        dsimp only at ha hb
        exact ⟨a⁻¹ * b, by dsimp only; rw [mul_smul, hb, ← ha, inv_smul_smul]⟩]
      exact isOpen_iUnion fun l' ↦ isOpen_iUnion fun _ ↦ hL₀_open l'
    have himg := horb_cl.isClosedEmbedding_subtypeVal.isClosedMap _ hcl_in_O
    rwa [Subtype.image_preimage_coe, inter_eq_right.mpr (hL₀_sub l)] at himg
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense L
  have hcov : O = ⋃ d ∈ D, MulAction.orbit L₀ (QuotientGroup.mk ((d : G) * g₀) : G ⧸ Γ) :=
    ext fun z ↦ ⟨by
      rintro ⟨l, rfl⟩
      have hopen : IsOpen ((l * ·) '' (K : Set L)) := by
        rw [show (l * ·) '' (K : Set L) = (l⁻¹ * ·) ⁻¹' (K : Set L) from ext fun x ↦
          ⟨by rintro ⟨k, hk, rfl⟩; simpa [mul_assoc] using hk, fun hx ↦ ⟨l⁻¹ * x, hx, by group⟩⟩]
        exact hK_open.preimage (continuous_const_mul l⁻¹)
      obtain ⟨d, ⟨k, hkK, hlkd⟩, hdD⟩ :=
        hD_dense.inter_open_nonempty _ hopen ⟨l, 1, K.one_mem, mul_one l⟩
      let k' : L := l * k⁻¹ * l⁻¹
      refine mem_iUnion₂.mpr ⟨d, hdD,
        ⟨k'.1, ⟨k', hK_normal.conj_mem k⁻¹ (K.inv_mem hkK) l, rfl⟩⟩, ?_⟩
      change QuotientGroup.mk ((k' : G) * ((d : G) * g₀)) = QuotientGroup.mk ((l : G) * g₀)
      rw [← mul_assoc, ← Subgroup.coe_mul,
        show k' * d = l by dsimp only [k']; rw [← hlkd]; group],
      fun h ↦ by rcases mem_iUnion₂.mp h with ⟨d, _, hmem⟩; exact hL₀_sub d hmem⟩
  have hνO : ν O = 1 := by
    have hadd := measure_add_measure_compl horb_cl.measurableSet (μ := ν)
    have hO0 : ν Oᶜ = 0 := by
      rw [show O = ν.support from hsupp.symm]; exact Measure.measure_compl_support
    rwa [hO0, add_zero, measure_univ] at hadd
  obtain ⟨d, _, hd_ne⟩ : ∃ d ∈ D,
      ν (MulAction.orbit L₀ (QuotientGroup.mk ((d : G) * g₀) : G ⧸ Γ)) ≠ 0 := by
    by_contra! hall
    exact one_ne_zero (hνO.symm.trans (hcov ▸ (measure_biUnion_null_iff hD_count).mpr hall))
  let g : G := (d : G) * g₀; let O₀ := MulAction.orbit L₀ (QuotientGroup.mk g : G ⧸ Γ)
  have hO₀_cl : IsClosed O₀ := hL₀_orb_cl d
  have hO₀_inv (u : U) : (u • · : G ⧸ Γ → G ⧸ Γ) ⁻¹' O₀ = O₀ := ext fun y ↦ by
    simp only [mem_preimage, O₀, MulAction.mem_orbit_iff]
    exact ⟨by rintro ⟨a, ha⟩; exact ⟨⟨u.1, hUL₀ u.2⟩⁻¹ * a, by
                rw [mul_smul, ha]; change u.1⁻¹ • (u.1 • y) = y; rw [inv_smul_smul]⟩,
           by rintro ⟨a, ha⟩; exact ⟨⟨u.1, hUL₀ u.2⟩ * a, by rw [mul_smul, ha]; rfl⟩⟩
  have hO₀_c0 : ν O₀ᶜ = 0 := ae_eq_univ.mp <|
    (Filter.eventuallyEmptyOrUniv_iff'.mp (ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq
      (G := U) (μ := ν) hO₀_cl.measurableSet fun u ↦ by rw [hO₀_inv u])).resolve_left
      (by rwa [ae_eq_empty])
  refine ⟨L₀, g, hUL₀, hL₀_cl, hL₀_conn, hO₀_cl, hinvL₀, hO₀_c0, subset_antisymm
    (fun y hy ↦ by_contra fun hn ↦
      ((Measure.mem_support_iff_forall y).mp hy O₀ᶜ (hO₀_cl.isOpen_compl.mem_nhds hn)).ne' hO₀_c0)
    (hsupp.symm ▸ hL₀_sub d)⟩

/-- **Cohesive Ratner Orbit-Closure Uniqueness, `SL(2, ℝ)` Horocycle Rigidity, and
Margulis–Oppenheim Theorem**:
1. **Orbit-closure measure uniqueness**: every orbit-closure homogeneous measure from Ratner's
   orbit-closure theorem is the unique `L`-invariant probability measure supported on `L • x`.
2. **Dani–Smillie horocycle rigidity** on `SL(2, ℝ) ⧸ Γ`: every horocycle-ergodic probability
   measure is either the unique `SL(2, ℝ)`-invariant probability measure `m` or the unique invariant
   measure on a closed periodic horocycle orbit; every horocycle orbit is either closed and periodic
   or dense and equidistributed toward `m`.
3. **Hedlund minimality and Furstenberg unique ergodicity** for cocompact lattices `Γ ≤ SL(2, ℝ)`.
4. **Margulis–Oppenheim theorem and `√2` witness**: for every nondegenerate, indefinite, irrational
   ternary real quadratic form `Q`, `Q(ℤ³ \ {0})` is dense in `ℝ`, and in particular
   `x₀² + √2 x₁² - x₂²` is dense on `ℤ³ \ {0}`. -/
@[megatheorem_corollary]
theorem ratner_horocycle_and_oppenheim_corollaries :
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {G : Type*} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
        [MeasurableSpace G] [BorelSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
        [ConnectedSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
        {Γ : Subgroup G}, Γ.IsMeasureLattice μ →
        ∀ [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
          {U : Subgroup G}, IsAdUnipotentOneParamGenerated I U → ∀ x : G ⧸ Γ,
      ∃ (L : Subgroup G) (ν : Measure (G ⧸ Γ)),
        U ≤ L ∧ IsClosed (L : Set G) ∧ IsConnected (L : Set G) ∧
        closure (MulAction.orbit U x) = MulAction.orbit L x ∧
        IsProbabilityMeasure ν ∧ SMulInvariantMeasure L (G ⧸ Γ) ν ∧
        ν (MulAction.orbit L x)ᶜ = 0 ∧ ν.support = MulAction.orbit L x ∧
        ∀ ν' : Measure (G ⧸ Γ), IsProbabilityMeasure ν' → SMulInvariantMeasure L (G ⧸ Γ) ν' →
          ν' (MulAction.orbit L x)ᶜ = 0 → ν' = ν) ∧
    (∀ {μ : Measure SL(2, ℝ)} [μ.IsHaarMeasure] [μ.Regular]
        {Γ : Subgroup SL(2, ℝ)}, Γ.IsMeasureLattice μ →
        ∀ [MeasurableSpace (SL(2, ℝ) ⧸ Γ)] [BorelSpace (SL(2, ℝ) ⧸ Γ)]
          {m : Measure (SL(2, ℝ) ⧸ Γ)} [IsProbabilityMeasure m]
          [SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ Γ) m],
      (∀ (ν : Measure (SL(2, ℝ) ⧸ Γ)) [IsProbabilityMeasure ν]
          [ErgodicSMul sl2UpperHorocycleSubgroup (SL(2, ℝ) ⧸ Γ) ν],
        ν = m ∨
          ∃ (x : SL(2, ℝ) ⧸ Γ) (t₀ : ℝ), 0 < t₀ ∧ sl2UpperHorocycle t₀ • x = x ∧
            IsClosed (MulAction.orbit sl2UpperHorocycleSubgroup x) ∧
            ν (MulAction.orbit sl2UpperHorocycleSubgroup x)ᶜ = 0 ∧
            ν.support = MulAction.orbit sl2UpperHorocycleSubgroup x ∧
            ∀ ν' : Measure (SL(2, ℝ) ⧸ Γ), IsProbabilityMeasure ν' →
              SMulInvariantMeasure sl2UpperHorocycleSubgroup (SL(2, ℝ) ⧸ Γ) ν' →
              ν' (MulAction.orbit sl2UpperHorocycleSubgroup x)ᶜ = 0 → ν' = ν) ∧
      (∀ x : SL(2, ℝ) ⧸ Γ,
        (IsClosed (MulAction.orbit sl2UpperHorocycleSubgroup x) ∧
          ∃ t₀ : ℝ, 0 < t₀ ∧ sl2UpperHorocycle t₀ • x = x) ∨
        (Dense (MulAction.orbit sl2UpperHorocycleSubgroup x) ∧
          ∀ ψ : BoundedContinuousFunction (SL(2, ℝ) ⧸ Γ) ℝ,
            Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (sl2UpperHorocycle t • x))
              atTop (𝓝 (∫ y, ψ y ∂m)))) ∧
      (Γ.IsCocompactLattice →
        (∀ x : SL(2, ℝ) ⧸ Γ, Dense (MulAction.orbit sl2UpperHorocycleSubgroup x)) ∧
        (∀ (ν : Measure (SL(2, ℝ) ⧸ Γ)) [IsProbabilityMeasure ν]
          [SMulInvariantMeasure sl2UpperHorocycleSubgroup (SL(2, ℝ) ⧸ Γ) ν], ν = m))) ∧
    ((∀ Q : QuadraticForm ℝ (Fin 3 → ℝ),
      (QuadraticMap.associated (R := ℝ) Q).SeparatingLeft →
      (∃ u : Fin 3 → ℝ, 0 < Q u) →
      (∃ v : Fin 3 → ℝ, Q v < 0) →
      IsIrrationalQuadraticForm Q →
      Dense (Q '' {v : Fin 3 → ℝ | ∃ z : Fin 3 → ℤ, z ≠ 0 ∧ v = fun i ↦ (z i : ℝ)})) ∧
    Dense (sqrtTwoDiagForm ''
      {v : Fin 3 → ℝ | ∃ z : Fin 3 → ℤ, z ≠ 0 ∧ v = fun i ↦ (z i : ℝ)})) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ _ H _ I _ G _ _ _ _ _ _ _ _ _ μ _ _ Γ hΓ _ _ U hU x
    have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    have _ : DiscreteTopology Γ := hΓ.discreteTopology
    have _ : IsClosed (Γ : Set G) := hΓ.isClosed
    have _ : T2Space (G ⧸ Γ) := QuotientGroup.instT2Space
    have _ : LocallyCompactSpace H := I.locallyCompactSpace
    have _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
    obtain ⟨L, ν, hUL, hL_cl, hL_conn, hcl, hprob, hinvL, hcompl0⟩ :=
      PaperLib.Dynamics.ratner_orbitClosure hΓ hU x
    have hsupp := PaperLib.Dynamics.support_eq_orbit_of_smulInvariantMeasure_of_compl_eq_zero
      (hcl ▸ isClosed_closure) hprob hinvL hcompl0
    exact ⟨L, ν, hUL, hL_cl, hL_conn, hcl, hprob, hinvL, hcompl0, hsupp, fun ν' hp' hi' hc' ↦
      eq_of_smulInvariant_probabilityMeasure_closed_orbit hL_cl (hcl ▸ isClosed_closure)
        hp' hi' hc' hprob hinvL hcompl0⟩
  · intro μ _ _ Γ hΓ _ _ m _ _
    have _ : DiscreteTopology Γ := hΓ.discreteTopology
    have _ : IsClosed (Γ : Set SL(2, ℝ)) := hΓ.isClosed
    have _ : T2Space (SL(2, ℝ) ⧸ Γ) := QuotientGroup.instT2Space
    have _ : ConnectedSpace SL(2, ℝ) := connectedSpace_specialLinearGroup 2
    have _ : LocallyCompactSpace SL(2, ℝ) := locallyCompact_sl 2
    have _ : SecondCountableTopology SL(2, ℝ) := secondCountable_sl 2
    have hdich : ∀ x : SL(2, ℝ) ⧸ Γ,
        (IsClosed (MulAction.orbit sl2UpperHorocycleSubgroup x) ∧
          ∃ t₀ : ℝ, 0 < t₀ ∧ sl2UpperHorocycle t₀ • x = x) ∨
        (Dense (MulAction.orbit sl2UpperHorocycleSubgroup x) ∧
          ∀ ψ : BoundedContinuousFunction (SL(2, ℝ) ⧸ Γ) ℝ,
            Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (sl2UpperHorocycle t • x))
              atTop (𝓝 (∫ y, ψ y ∂m))) := fun x ↦ by
      have hcont_hom : Continuous sl2UpperHorocycleHom :=
        (show (sl2UpperHorocycleHom : Multiplicative ℝ → SL(2, ℝ)) =
          sl2UpperHorocycle ∘ Multiplicative.toAdd from funext sl2UpperHorocycleHom_def) ▸
          continuous_sl2UpperHorocycle.comp
            (continuous_id : Continuous (Multiplicative.toAdd : _ → ℝ))
      have hunip (t : Multiplicative ℝ) :
          IsAdUnipotent 𝓘(ℝ, slLieModel 2) (sl2UpperHorocycleHom t) :=
        isAdUnipotent_sl_of_isNilpotent_sub_one ⟨2, by ext i j; fin_cases i <;> fin_cases j <;>
          simp [sl2UpperHorocycleHom_def, Matrix.mul_apply, Fin.sum_univ_two, pow_two]⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨L, ν, hUL, hL_cl, hL_conn, hcl, hprob, hinvL, _, hcompl0, _, _, hequid⟩ :=
        ratner_unipotentEquidistribution (I := 𝓘(ℝ, slLieModel 2)) hΓ sl2UpperHorocycleHom
          hcont_hom hunip (QuotientGroup.mk g)
      rw [← sl2UpperHorocycleSubgroup_def] at hUL hcl
      rcases sl2_closed_connected_orbit_dichotomy hUL hL_cl hL_conn (hcl ▸ isClosed_closure)
          hprob hinvL hcompl0 with ⟨rfl, hper⟩ | rfl
      · exact Or.inl ⟨hcl ▸ isClosed_closure, hper⟩
      · right; have _ : IsProbabilityMeasure ν := hprob
        have _ : SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ Γ) ν :=
          ⟨fun k s hs ↦ hinvL.measure_preimage_smul ⟨k, Subgroup.mem_top k⟩ hs⟩
        have hνm : ν = m := eq_of_smulInvariant_probabilityMeasure_quotient
        refine ⟨dense_iff_closure_eq.mpr (hcl.trans (orbit_top_quotient_eq_univ' Γ _)), fun ψ ↦ ?_⟩
        simpa [hνm, sl2UpperHorocycleHom_def] using hequid ψ
    refine ⟨fun ν _ _ ↦ ?_, hdich, fun hΓc ↦ ?_⟩
    · obtain ⟨L, g, hUL, hL_cl, hL_conn, horb_cl, hinvL, hcompl0, hsupp⟩ :=
        ratner_measureClassification_connected (I := 𝓘(ℝ, slLieModel 2)) Γ sl2UpperHorocycleSubgroup
          isConnected_sl2UpperHorocycleSubgroup
          (isAdUnipotentGenerated_of_oneParam 𝓘(ℝ, slLieModel 2)
            isAdUnipotentOneParamGenerated_sl2UpperHorocycleSubgroup) ν
      rcases sl2_closed_connected_orbit_dichotomy hUL hL_cl hL_conn horb_cl ‹_› hinvL hcompl0 with
        ⟨rfl, t₀, ht₀, hper⟩ | rfl
      · exact Or.inr ⟨QuotientGroup.mk g, t₀, ht₀, hper, horb_cl, hcompl0, hsupp,
          fun ν' hp' hi' hc' ↦
            eq_of_smulInvariant_probabilityMeasure_closed_orbit isClosed_sl2UpperHorocycleSubgroup
              horb_cl hp' hi' hc' ‹_› hinvL hcompl0⟩
      · left; have _ : SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ Γ) ν :=
          ⟨fun k s hs ↦ hinvL.measure_preimage_smul ⟨k, Subgroup.mem_top k⟩ hs⟩
        exact eq_of_smulInvariant_probabilityMeasure_quotient
    · have hhed : ∀ x : SL(2, ℝ) ⧸ Γ, Dense (MulAction.orbit sl2UpperHorocycleSubgroup x) :=
        fun x ↦ by
          rcases hdich x with ⟨_, t₀, ht₀, hper⟩ | ⟨hd, _⟩
          · exact absurd hper (not_periodic_sl2UpperHorocycle_of_isCocompactLattice hΓc x ht₀.ne')
          · exact hd
      refine ⟨hhed, fun ν _ hinv ↦ ?_⟩
      have _ : CompactSpace (SL(2, ℝ) ⧸ Γ) := hΓc.compactSpace_quotient
      have _ : SecondCountableTopology (SL(2, ℝ) ⧸ Γ) :=
        QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology
      have _ : TopologicalSpace.MetrizableSpace (SL(2, ℝ) ⧸ Γ) :=
        TopologicalSpace.metrizableSpace_of_t3_secondCountable _
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_
      let F (k : ℕ) (x : SL(2, ℝ) ⧸ Γ) : ℝ :=
        ((k : ℝ) + 1)⁻¹ * ∫ t in (0 : ℝ)..((k : ℝ) + 1), ψ (sl2UpperHorocycle t • x)
      have hpt (x : SL(2, ℝ) ⧸ Γ) : Tendsto (fun k : ℕ ↦ F k x) atTop (𝓝 (∫ y, ψ y ∂m)) := by
        rcases hdich x with ⟨_, t₀, ht₀, hper⟩ | ⟨_, heq⟩
        · exact absurd hper (not_periodic_sl2UpperHorocycle_of_isCocompactLattice hΓc x ht₀.ne')
        · exact (heq ψ).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hF_m (k : ℕ) : AEStronglyMeasurable (F k) ν := by
        let μI := volume.restrict (Ioc 0 ((k : ℝ) + 1))
        have _ : IsFiniteMeasure μI := ⟨by simp [μI]⟩
        have hc : Continuous (fun p : (SL(2, ℝ) ⧸ Γ) × ℝ ↦ ψ (sl2UpperHorocycle p.2 • p.1)) :=
          ψ.continuous.comp ((continuous_sl2UpperHorocycle.comp continuous_snd).smul continuous_fst)
        rw [show F k = fun x ↦ ((k : ℝ) + 1)⁻¹ * ∫ t, ψ (sl2UpperHorocycle t • x) ∂μI from
          funext fun x ↦ by
            dsimp only [F, μI]; rw [intervalIntegral.integral_of_le (by positivity)]]
        exact (AEStronglyMeasurable.integral_prod_right' (μ := ν) (ν := μI)
          hc.aestronglyMeasurable).const_mul _
      have hF_b (k : ℕ) (x : SL(2, ℝ) ⧸ Γ) : ‖F k x‖ ≤ ‖ψ‖ := by
        have hp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hp)]
        have hi : |∫ t in (0 : ℝ)..((k : ℝ) + 1), ψ (sl2UpperHorocycle t • x)| ≤
            ‖ψ‖ * ((k : ℝ) + 1) := by
          simpa [Real.norm_eq_abs, abs_of_pos hp] using
            intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (k : ℝ) + 1)
              fun _ _ ↦ ψ.norm_coe_le_norm _
        calc _ ≤ ((k : ℝ) + 1)⁻¹ * (‖ψ‖ * ((k : ℝ) + 1)) := by gcongr
          _ = ‖ψ‖ := by field_simp
      have hlim_dct : Tendsto (fun k : ℕ ↦ ∫ x, F k x ∂ν) atTop (𝓝 (∫ y, ψ y ∂m)) := by
        simpa [MeasureTheory.integral_const, probReal_univ] using
          tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖ψ‖) (Eventually.of_forall hF_m)
            (Eventually.of_forall fun k ↦ ae_of_all _ (hF_b k)) (integrable_const ‖ψ‖)
            (ae_of_all _ hpt)
      have hconst_F (k : ℕ) : ∫ x, F k x ∂ν = ∫ x, ψ x ∂ν := by
        have hp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        let μI := volume.restrict (Ioc 0 ((k : ℝ) + 1))
        have _ : IsFiniteMeasure μI := ⟨by simp [μI]⟩
        have hc : Continuous (fun p : ℝ × (SL(2, ℝ) ⧸ Γ) ↦ ψ (sl2UpperHorocycle p.1 • p.2)) :=
          ψ.continuous.comp ((continuous_sl2UpperHorocycle.comp continuous_fst).smul continuous_snd)
        have hinv_t (t : ℝ) : ∫ x, ψ (sl2UpperHorocycle t • x) ∂ν = ∫ x, ψ x ∂ν := by
          let ut : sl2UpperHorocycleSubgroup :=
            ⟨sl2UpperHorocycle t, mem_sl2UpperHorocycleSubgroup_iff.mpr ⟨t, rfl⟩⟩
          have hm : Measure.map (fun x : SL(2, ℝ) ⧸ Γ ↦ ut • x) ν = ν := Measure.ext fun E hE ↦ by
            rw [Measure.map_apply (continuous_const_smul ut).measurable hE,
              hinv.measure_preimage_smul ut hE]
          conv_rhs => rw [← hm]
          exact (integral_map (continuous_const_smul ut).aemeasurable
            ψ.continuous.aestronglyMeasurable).symm
        simp_rw [show ∀ x, F k x = ((k : ℝ) + 1)⁻¹ * ∫ t, ψ (sl2UpperHorocycle t • x) ∂μI from
          fun x ↦ by dsimp only [F, μI]; rw [intervalIntegral.integral_of_le hp.le]]
        rw [integral_const_mul, (integral_integral_swap (Integrable.of_bound hc.aestronglyMeasurable
          ‖ψ‖ (ae_of_all _ fun _ ↦ ψ.norm_coe_le_norm _))).symm]
        simp_rw [hinv_t]
        rw [MeasureTheory.integral_const, smul_eq_mul,
          show μI.real univ = (k : ℝ) + 1 by simp [μI, Measure.real, Real.volume_Ioc, hp.le]]
        field_simp
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hconst_F k).symm) hlim_dct
  · have hmain : ∀ Q : QuadraticForm ℝ (Fin 3 → ℝ),
        (QuadraticMap.associated (R := ℝ) Q).SeparatingLeft →
        (∃ u : Fin 3 → ℝ, 0 < Q u) →
        (∃ v : Fin 3 → ℝ, Q v < 0) →
        IsIrrationalQuadraticForm Q →
        Dense (Q '' {v : Fin 3 → ℝ | ∃ z : Fin 3 → ℤ, z ≠ 0 ∧ v = fun i ↦ (z i : ℝ)}) := by
      intro Q hnondeg hpos hneg hirr
      obtain ⟨c₀, g₀, hc₀, hQ_split⟩ := exists_sl3_scale_splitFormQ0 Q hnondeg hpos hneg
      obtain ⟨μSL, _, _, hΓ3⟩ := (pglIntSubgroup_and_specialLinearIntSubgroup_lattice (n := 3)
        (by omega)).2.2.2
      have _ : ConnectedSpace SL(3, ℝ) := connectedSpace_specialLinearGroup 3
      have _ : LocallyCompactSpace SL(3, ℝ) := locallyCompact_sl 3
      have _ : SecondCountableTopology SL(3, ℝ) := secondCountable_sl 3
      let _ : MeasurableSpace (SL(3, ℝ) ⧸ specialLinearIntSubgroup 3) := borel _
      have _ : BorelSpace (SL(3, ℝ) ⧸ specialLinearIntSubgroup 3) := ⟨rfl⟩
      let x₀ : SL(3, ℝ) ⧸ specialLinearIntSubgroup 3 := QuotientGroup.mk g₀
      obtain ⟨L, ν, hHL, hL_cl, hL_conn, hcl, hprob, hinvL, hcompl0⟩ :=
        PaperLib.Dynamics.ratner_orbitClosure (I := 𝓘(ℝ, slLieModel 3)) hΓ3
          isAdUnipotentOneParamGenerated_soSplitConnectedSubgroup x₀
      rcases eq_soSplitConnectedSubgroup_or_top_of_le hL_cl hL_conn hHL with rfl | rfl
      · exfalso
        obtain ⟨μH, hμH_p, hμH_i, _⟩ := exists_pullback_smulInvariant_closed_orbit
          isClosed_soSplitConnectedSubgroup (hcl ▸ isClosed_closure) hprob hinvL hcompl0
        let Λ := orbitStabilizerSubgroup soSplitConnectedSubgroup (specialLinearIntSubgroup 3) g₀
        let spinOnto : SL(2, ℝ) →* soSplitConnectedSubgroup :=
          sl2SpinHom.codRestrict soSplitConnectedSubgroup fun A ↦
            mem_soSplitConnectedSubgroup_iff.mpr ⟨A, rfl⟩
        have hspin_c : Continuous spinOnto := continuous_sl2SpinHom.subtype_mk _
        have hspin_s : Function.Surjective spinOnto := fun h ↦ by
          obtain ⟨A, hA⟩ := mem_soSplitConnectedSubgroup_iff.mp h.2; exact ⟨A, Subtype.ext hA⟩
        have _ : LocallyCompactSpace SL(2, ℝ) := locallyCompact_sl 2
        have _ : SecondCountableTopology SL(2, ℝ) := secondCountable_sl 2
        have _ : SigmaCompactSpace SL(2, ℝ) := sigmaCompactSpace_of_locallyCompact_secondCountable
        have _ : LocallyCompactSpace soSplitConnectedSubgroup :=
          isClosed_soSplitConnectedSubgroup.locallyCompactSpace
        let Γ₂ : Subgroup SL(2, ℝ) := Λ.comap spinOnto
        let qMap : SL(2, ℝ) ⧸ Γ₂ → soSplitConnectedSubgroup ⧸ Λ :=
          Quotient.lift (fun A ↦ QuotientGroup.mk (spinOnto A)) fun _ _ hAB ↦
            QuotientGroup.eq.mpr (by
              rw [← map_inv, ← map_mul]; exact QuotientGroup.leftRel_apply.mp hAB)
        have hq_bij : Function.Bijective qMap := ⟨fun x₁ x₂ hx ↦ by
          obtain ⟨A₁, rfl⟩ := QuotientGroup.mk_surjective x₁
          obtain ⟨A₂, rfl⟩ := QuotientGroup.mk_surjective x₂
          exact QuotientGroup.eq.mpr (by
            change spinOnto (A₁⁻¹ * A₂) ∈ Λ; rw [map_mul, map_inv]; exact QuotientGroup.eq.mp hx),
          fun y ↦ by obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
                     obtain ⟨A, rfl⟩ := hspin_s h; exact ⟨QuotientGroup.mk A, rfl⟩⟩
        have hq_open : IsOpenMap qMap := fun U hUo ↦ by
          rw [show qMap '' U = QuotientGroup.mk '' (spinOnto '' (QuotientGroup.mk ⁻¹' U)) from
            ext fun y ↦ ⟨by rintro ⟨x, hxU, rfl⟩; obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
                            exact ⟨spinOnto A, ⟨A, hxU, rfl⟩, rfl⟩,
                         by rintro ⟨_, ⟨A, hAU, rfl⟩, rfl⟩; exact ⟨QuotientGroup.mk A, hAU, rfl⟩⟩]
          exact QuotientGroup.isOpenMap_coe _
            ((spinOnto.isOpenMap_of_sigmaCompact hspin_s hspin_c) _
              (hUo.preimage QuotientGroup.continuous_mk))
        let qHomeo : SL(2, ℝ) ⧸ Γ₂ ≃ₜ soSplitConnectedSubgroup ⧸ Λ :=
          (Equiv.ofBijective qMap hq_bij).toHomeomorphOfContinuousOpen
            (continuous_quot_lift _ (QuotientGroup.continuous_mk.comp hspin_c)) hq_open
        let _ : MeasurableSpace (soSplitConnectedSubgroup ⧸ Λ) := borel _
        have _ : BorelSpace (soSplitConnectedSubgroup ⧸ Λ) := ⟨rfl⟩
        let _ : MeasurableSpace (SL(2, ℝ) ⧸ Γ₂) := borel _
        have _ : BorelSpace (SL(2, ℝ) ⧸ Γ₂) := ⟨rfl⟩
        have _ : MeasurableConstSMul SL(2, ℝ) (SL(2, ℝ) ⧸ Γ₂) :=
          ⟨fun A ↦ (continuous_const_smul A).measurable⟩
        let ν₂ : Measure (SL(2, ℝ) ⧸ Γ₂) := Measure.map qHomeo.symm μH
        have _ : IsProbabilityMeasure ν₂ := ⟨by
          rw [Measure.map_apply qHomeo.symm.continuous.measurable MeasurableSet.univ, preimage_univ,
            hμH_p.measure_univ]⟩
        have hqSmul (A : SL(2, ℝ)) (z : soSplitConnectedSubgroup ⧸ Λ) :
            qHomeo.symm (spinOnto A • z) = A • qHomeo.symm z := qHomeo.injective <| by
          rw [Homeomorph.apply_symm_apply]
          obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (qHomeo.symm z)
          rw [show qHomeo (A • qHomeo.symm z) = spinOnto A • qHomeo (qHomeo.symm z) by
            rw [← hB]; change QuotientGroup.mk (spinOnto (A * B)) = _; rw [map_mul]; rfl,
            Homeomorph.apply_symm_apply]
        have _ : SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ Γ₂) ν₂ := ⟨fun A E hE ↦ by
          rw [Measure.map_apply qHomeo.symm.continuous.measurable
                (hE.preimage (continuous_const_smul A).measurable),
            Measure.map_apply qHomeo.symm.continuous.measurable hE,
            show qHomeo.symm ⁻¹' ((A • ·) ⁻¹' E) = (spinOnto A • ·) ⁻¹' (qHomeo.symm ⁻¹' E) by
              ext z; simp [hqSmul]]
          exact hμH_i.measure_preimage_smul (spinOnto A)
            (hE.preimage qHomeo.symm.continuous.measurable)⟩
        let M : Matrix (Fin 3) (Fin 3) ℝ := g₀.1ᵀ * splitFormQ0Matrix * g₀.1
        have hM_symm : M.IsSymm := by
          simp [M, Matrix.IsSymm, Matrix.transpose_mul, transpose_splitFormQ0Matrix,
            Matrix.mul_assoc]
        have hM_ne : M ≠ 0 := fun h0 ↦ by
          have hd := congrArg Matrix.det h0; simp [M, Matrix.det_mul, g₀.2] at hd
        let S : Set (Matrix (Fin 3) (Fin 3) ℚ) :=
          {γQ | ∃ A ∈ Γ₂, γQ.map (Rat.cast : ℚ → ℝ) = (g₀⁻¹ * sl2SpinHom A * g₀).1}
        have hM_inv : ∀ γQ ∈ S, (γQ.map Rat.cast)ᵀ * M * γQ.map Rat.cast = M := by
          rintro γQ ⟨A, _, hγQ⟩; rw [hγQ]
          have hg : g₀.1 * (g₀⁻¹ * sl2SpinHom A * g₀).1 = (sl2SpinHom A).1 * g₀.1 := by
            rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul]
            exact congrArg Subtype.val
              (by group : g₀ * (g₀⁻¹ * sl2SpinHom A * g₀) = sl2SpinHom A * g₀)
          calc _ = (g₀.1 * (g₀⁻¹ * sl2SpinHom A * g₀).1)ᵀ * splitFormQ0Matrix *
                  (g₀.1 * (g₀⁻¹ * sl2SpinHom A * g₀).1) := by
                    simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
            _ = g₀.1ᵀ * ((sl2SpinHom A).1ᵀ * splitFormQ0Matrix * (sl2SpinHom A).1) * g₀.1 := by
                  rw [hg]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = M := by rw [transpose_sl2SpinHom_mul_splitFormQ0Matrix A]
        have huniq (M' : Matrix (Fin 3) (Fin 3) ℝ) (hM's : M'.IsSymm)
            (hM'i : ∀ γQ ∈ S, (γQ.map Rat.cast)ᵀ * M' * γQ.map Rat.cast = M') :
            ∃ r : ℝ, M' = r • M := by
          let B : Matrix (Fin 3) (Fin 3) ℝ := g₀⁻¹.1ᵀ * M' * g₀⁻¹.1
          have hB_s : B.IsSymm := by
            simp [B, Matrix.IsSymm, Matrix.transpose_mul, hM's.eq, Matrix.mul_assoc]
          have hB_i (A : SL(2, ℝ)) (hA : A ∈ Γ₂) :
              (sl2SpinHom A).1ᵀ * B * (sl2SpinHom A).1 = B := by
            obtain ⟨γZ, hγZ⟩ :=
              (mem_specialLinearIntSubgroup_iff _).mp (mem_orbitStabilizerSubgroup_iff.mp hA)
            let γQ : Matrix (Fin 3) (Fin 3) ℚ := γZ.1.map (Int.cast : ℤ → ℚ)
            have hγQc : γQ.map (Rat.cast : ℚ → ℝ) = (g₀⁻¹ * sl2SpinHom A * g₀).1 := by
              have hγZ' : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γZ).1 =
                  (g₀⁻¹ * sl2SpinHom A * g₀).1 := congrArg Subtype.val hγZ
              rw [← hγZ']; ext i j; simp [γQ, Matrix.SpecialLinearGroup.map_apply_coe]
            have hinvγ := hM'i γQ ⟨A, hA, hγQc⟩; rw [hγQc] at hinvγ
            have hcomm : g₀⁻¹.1 * (sl2SpinHom A).1 = (g₀⁻¹ * sl2SpinHom A * g₀).1 * g₀⁻¹.1 := by
              rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul]
              exact congrArg Subtype.val
                (by group : g₀⁻¹ * sl2SpinHom A = g₀⁻¹ * sl2SpinHom A * g₀ * g₀⁻¹)
            calc _ = (g₀⁻¹.1 * (sl2SpinHom A).1)ᵀ * M' * (g₀⁻¹.1 * (sl2SpinHom A).1) := by
                    simp only [B, Matrix.transpose_mul, Matrix.mul_assoc]
              _ = g₀⁻¹.1ᵀ * ((g₀⁻¹ * sl2SpinHom A * g₀).1ᵀ * M' *
                    (g₀⁻¹ * sl2SpinHom A * g₀).1) * g₀⁻¹.1 := by
                    rw [hcomm]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
              _ = B := by rw [hinvγ]
          have hBeq := eq_smul_splitFormQ0Matrix_of_smulInvariantMeasure (ν := ν₂) hB_s hB_i
          have hg0i : g₀⁻¹.1 * g₀.1 = 1 := by
            rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
              Matrix.SpecialLinearGroup.coe_one]
          refine ⟨B 1 1, ?_⟩
          calc M' = (g₀⁻¹.1 * g₀.1)ᵀ * M' * (g₀⁻¹.1 * g₀.1) := by
                  rw [hg0i, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
            _ = g₀.1ᵀ * B * g₀.1 := by simp only [B, Matrix.transpose_mul, Matrix.mul_assoc]
            _ = g₀.1ᵀ * (B 1 1 • splitFormQ0Matrix) * g₀.1 := by rw [← hBeq]
            _ = B 1 1 • M := by simp only [M, Matrix.mul_smul, Matrix.smul_mul]
        obtain ⟨c₁, N, _, _, hM_rat⟩ :=
          exists_rat_symm_of_real_invariant hM_symm hM_ne S hM_inv huniq
        let Q₀ : QuadraticForm ℚ (Fin 3 → ℚ) := (Matrix.toBilin' N).toQuadraticMap
        let Q₁ : QuadraticForm ℝ (Fin 3 → ℝ) := (c₀ * c₁) • realifyQuadraticForm Q₀
        have hQv (v : Fin 3 → ℝ) : Q v = c₀ * dotProduct v (M.mulVec v) := by
          rw [hQ_split v, splitFormQ0_eq_dotProduct_mulVec]; congr 1
          calc (g₀.1.mulVec v) ⬝ᵥ (splitFormQ0Matrix.mulVec (g₀.1.mulVec v))
              = (splitFormQ0Matrix.mulVec (g₀.1.mulVec v)) ⬝ᵥ (g₀.1.mulVec v) := dotProduct_comm _ _
            _ = (splitFormQ0Matrix.mulVec (g₀.1.mulVec v) ᵥ* g₀.1) ⬝ᵥ v :=
                  Matrix.dotProduct_mulVec _ _ _
            _ = (g₀.1ᵀ.mulVec (splitFormQ0Matrix.mulVec (g₀.1.mulVec v))) ⬝ᵥ v := by
                  rw [Matrix.mulVec_transpose]
            _ = v ⬝ᵥ (M.mulVec v) := by
                  rw [dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        have hrat_eq (z : Fin 3 → ℚ) : Q (fun i ↦ (z i : ℝ)) = Q₁ (fun i ↦ (z i : ℝ)) := by
          rw [hQv, hM_rat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc]
          simp only [Q₁, smul_apply, smul_eq_mul, realifyQuadraticForm_apply_ratCast, Q₀,
            LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply']
          congr 1; simp [dotProduct, Matrix.mulVec]
        have hassoc_eq :
            QuadraticMap.associated (R := ℝ) Q = QuadraticMap.associated (R := ℝ) Q₁ := by
          refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
          let hb := Pi.basisFun ℝ (Fin 3); rw [← hb.sum_repr u, ← hb.sum_repr v]
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ ↦ congrArg _
            (Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_)
          have hpol (F : QuadraticForm ℝ (Fin 3 → ℝ)) (x y : Fin 3 → ℝ) :
              2 * QuadraticMap.associated (R := ℝ) F x y = F (x + y) - F x - F y := by
            rw [← QuadraticMap.associated_eq_self_apply ℝ F (x + y),
              ← QuadraticMap.associated_eq_self_apply ℝ F x,
              ← QuadraticMap.associated_eq_self_apply ℝ F y]
            simp only [map_add, LinearMap.add_apply]
            rw [QuadraticMap.associated_isSymm ℝ F y x]; ring
          have he (k : Fin 3) : (Pi.single k (1 : ℝ) : Fin 3 → ℝ) =
              fun m ↦ ((Pi.single k (1 : ℚ) : Fin 3 → ℚ) m : ℝ) := by
            ext m; simp only [Pi.single_apply]; split_ifs <;> simp
          have he2 : (Pi.single j (1 : ℝ) + Pi.single i 1 : Fin 3 → ℝ) =
              fun m ↦ (((Pi.single j (1 : ℚ) + Pi.single i 1 : Fin 3 → ℚ) m : ℚ) : ℝ) := by
            ext m; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> simp
          have h1 := hpol Q (Pi.single j 1) (Pi.single i 1)
          have h2 := hpol Q₁ (Pi.single j 1) (Pi.single i 1)
          have ha1 := hrat_eq (Pi.single j 1); rw [← he j] at ha1
          have ha2 := hrat_eq (Pi.single i 1); rw [← he i] at ha2
          have ha3 := hrat_eq (Pi.single j 1 + Pi.single i 1); rw [← he2] at ha3
          simp only [hb, Pi.basisFun_apply]; linarith
        exact isIrrationalQuadraticForm_iff.mp hirr (c₀ * c₁) Q₀ (QuadraticMap.ext fun v ↦ by
          rw [← QuadraticMap.associated_eq_self_apply ℝ Q v, hassoc_eq,
            QuadraticMap.associated_eq_self_apply ℝ Q₁ v])
      · have hdense : Dense (MulAction.orbit soSplitConnectedSubgroup x₀) :=
          dense_iff_closure_eq.mpr (hcl.trans (orbit_top_quotient_eq_univ' _ x₀))
        rw [Metric.dense_iff]; intro r ε hε
        let g₁ : SL(3, ℝ) := ⟨Matrix.of fun
          | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => r / (2 * c₀) | 2, 2 => 1 | _, _ => 0, by
          rw [Matrix.det_fin_three]; simp⟩
        let e₀ : Fin 3 → ℝ := Pi.single 0 1
        let evalQ (g : SL(3, ℝ)) : ℝ := c₀ * splitFormQ0 (g.1.mulVec e₀)
        have hev₁ : evalQ g₁ = r := by
          have hv : g₁.1.mulVec e₀ = fun | 0 => 1 | 1 => 0 | 2 => r / (2 * c₀) := by
            ext i; fin_cases i <;> simp [g₁, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [show evalQ g₁ = c₀ * splitFormQ0 (g₁.1.mulVec e₀) from rfl, hv, splitFormQ0_apply]
          field_simp; ring
        have hev_c : Continuous evalQ := by
          have hc (i : Fin 3) : Continuous fun g : SL(3, ℝ) ↦ g.1.mulVec e₀ i :=
            continuous_finsetSum Finset.univ fun j _ ↦ ((continuous_apply_apply i j).comp
              (continuous_subtype_val : Continuous fun g : SL(3, ℝ) ↦ g.1)).mul continuous_const
          refine continuous_const.mul ?_; simp_rw [splitFormQ0_apply]
          exact ((continuous_const.mul (hc 0)).mul (hc 2)).add ((hc 1).pow 2)
        obtain ⟨_, ⟨w, hwW, rfl⟩, h, hh⟩ := hdense.inter_open_nonempty
          (QuotientGroup.mk '' (evalQ ⁻¹' Metric.ball r ε))
          (QuotientGroup.isOpenMap_coe _ (Metric.isOpen_ball.preimage hev_c))
          ⟨QuotientGroup.mk g₁, g₁, by simp [hev₁, hε], rfl⟩
        obtain ⟨γ, hγ⟩ := (mem_specialLinearIntSubgroup_iff _).mp
          (QuotientGroup.eq.mp (hh : (QuotientGroup.mk ((h : SL(3, ℝ)) * g₀) :
            SL(3, ℝ) ⧸ specialLinearIntSubgroup 3) = QuotientGroup.mk w))
        let z : Fin 3 → ℤ := γ.1.mulVec (Pi.single 0 1)
        have hz_ne : z ≠ 0 := fun h0 ↦ by
          have hinv := congrArg γ⁻¹.1.mulVec h0
          rw [Matrix.mulVec_mulVec, show γ⁻¹.1 * γ.1 = 1 by
            rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
              Matrix.SpecialLinearGroup.coe_one],
            Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
          simpa using congrFun hinv 0
        have hQz : Q (fun i ↦ (z i : ℝ)) = evalQ w := by
          have hw_eq : (h : SL(3, ℝ)) * g₀ *
              Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ = w := by
            rw [hγ]; simp only [smul_eq_mul]; group
          have hcast : (fun i ↦ (z i : ℝ)) =
              (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1.mulVec e₀ := by
            ext i; simp [z, e₀, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.mulVec, dotProduct,
              Pi.single_apply]
          rw [hQ_split, hcast, Matrix.mulVec_mulVec,
            ← splitFormQ0_mulVec_of_mem_soSplitConnectedSubgroup h.2, Matrix.mulVec_mulVec,
            ← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc,
            hw_eq]
        exact ⟨evalQ w, hwW, ⟨fun i ↦ (z i : ℝ), ⟨z, hz_ne, rfl⟩, hQz⟩⟩
    refine ⟨hmain, hmain sqrtTwoDiagForm ?_
      ⟨Pi.single 0 1, by simp [sqrtTwoDiagForm_apply]⟩
      ⟨Pi.single 2 1, by simp [sqrtTwoDiagForm_apply]⟩ isIrrationalQuadraticForm_sqrtTwo⟩
    intro x hx
    have hassoc (u v : Fin 3 → ℝ) : QuadraticMap.associated (R := ℝ) sqrtTwoDiagForm u v =
        u 0 * v 0 + Real.sqrt 2 * u 1 * v 1 - u 2 * v 2 := by
      have hp : sqrtTwoDiagForm (u + v) - sqrtTwoDiagForm u - sqrtTwoDiagForm v =
          2 * QuadraticMap.associated (R := ℝ) sqrtTwoDiagForm u v := by
        rw [← QuadraticMap.associated_eq_self_apply ℝ sqrtTwoDiagForm (u + v),
          ← QuadraticMap.associated_eq_self_apply ℝ sqrtTwoDiagForm u,
          ← QuadraticMap.associated_eq_self_apply ℝ sqrtTwoDiagForm v]
        simp only [map_add, LinearMap.add_apply]; rw [QuadraticMap.associated_isSymm ℝ _ v u]; ring
      have hval : sqrtTwoDiagForm (u + v) - sqrtTwoDiagForm u - sqrtTwoDiagForm v =
          2 * (u 0 * v 0 + Real.sqrt 2 * u 1 * v 1 - u 2 * v 2) := by
        simp [sqrtTwoDiagForm_apply]; ring
      linarith
    have h0 := (hassoc x (Pi.single 0 1)).symm.trans (hx (Pi.single 0 1))
    have h1 := (hassoc x (Pi.single 1 1)).symm.trans (hx (Pi.single 1 1))
    have h2 := (hassoc x (Pi.single 2 1)).symm.trans (hx (Pi.single 2 1))
    simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add, sub_zero, zero_sub, neg_eq_zero] at h0 h1 h2
    have hx1 : x 1 = 0 := (mul_eq_zero.mp h1).resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i; fin_cases i <;> simp [h0, hx1, h2]

end RatnerApplicationsCorollaries

end Dynamics
