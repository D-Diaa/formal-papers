module

public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.PlancherelEquiv

import Mathlib.Data.Rat.Cast.CharZero

/-!
# Measure Reweighting, Column Maps, and Fiberwise Contractions on `HSSpace`

Auxiliary machinery for `PlancherelSurjective.lean`:
- equivalent-measure reweighting isometry `reweightIso : HSSpace he μPl ≃ₗᵢ[ℂ] HSSpace he ν`,
- column insertion/extraction maps `colFiber`, `colFiberAdj`, `colMap`, `colMapAdj` between the
  direct-integral representation space and the Hilbert–Schmidt coordinate space `HSSpace`,
- construction of fiberwise contractions `exists_contraction_of_rat_bilinear_bound` from
  rational-Gaussian bilinear bounds.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open _root_.TopologicalGroup
open PaperLib.TopologicalGroup.DirectIntegralPlancherel
open PaperLib.TopologicalGroup.PlancherelUnitary
open PaperLib.TopologicalGroup.PlancherelEquiv
open scoped CompactlySupported ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise

namespace PaperLib

namespace TopologicalGroup

namespace PlancherelColumns

universe u v w

/-! ### Part 1: Equivalent-measure reweighting isometry on `HSSpace` -/

section Reweight

variable {X : Type w} [MeasurableSpace X]
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]

private lemma integrable_iff_withDensity_pos {μPl : Measure X} {w : X → ℝ}
    (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x) {g : X → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) :
    Integrable g (μPl.withDensity fun x ↦ ENNReal.ofReal (w x)) ↔
      Integrable (fun x ↦ w x * g x) μPl := by
  let ν := μPl.withDensity fun x ↦ ENNReal.ofReal (w x)
  have hw_en : Measurable (fun x : X ↦ ENNReal.ofReal (w x)) :=
    ENNReal.continuous_ofReal.measurable.comp hw_meas
  have hwg_nn (x : X) : 0 ≤ w x * g x := mul_nonneg (hw_pos x).le (hg_nn x)
  have hlint : ∫⁻ x, ENNReal.ofReal (g x) ∂ν = ∫⁻ x, ENNReal.ofReal (w x * g x) ∂μPl := by
    have h := lintegral_withDensity_eq_lintegral_mul μPl hw_en
      (ENNReal.continuous_ofReal.measurable.comp hg_meas)
    simp only [Function.comp_apply] at h
    rw [show ν = μPl.withDensity fun x ↦ ENNReal.ofReal (w x) from rfl, h]
    exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (hw_pos x).le).symm
  have h1 : (∫⁻ x, ‖g x‖ₑ ∂ν) = ∫⁻ x, ENNReal.ofReal (g x) ∂ν :=
    lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hg_nn x)
  have h2 : (∫⁻ x, ‖w x * g x‖ₑ ∂μPl) = ∫⁻ x, ENNReal.ofReal (w x * g x) ∂μPl :=
    lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hwg_nn x)
  constructor
  · intro h
    refine ⟨(hw_meas.mul hg_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, h2, ← hlint, ← h1]
    exact hasFiniteIntegral_iff_eNorm.mp h.2
  · intro h
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, h1, hlint, ← h2]
    exact hasFiniteIntegral_iff_eNorm.mp h.2

private lemma integral_withDensity_pos_eq {μPl : Measure X} {w : X → ℝ}
    (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x) {g : X → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) :
    ∫ x, g x ∂(μPl.withDensity fun x ↦ ENNReal.ofReal (w x)) =
      ∫ x, w x * g x ∂μPl := by
  have hw_en : Measurable (fun x : X ↦ ENNReal.ofReal (w x)) :=
    ENNReal.continuous_ofReal.measurable.comp hw_meas
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hg_meas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ mul_nonneg (hw_pos x).le (hg_nn x))
      (hw_meas.mul hg_meas).aestronglyMeasurable]
  congr 1
  have h := lintegral_withDensity_eq_lintegral_mul μPl hw_en
    (ENNReal.continuous_ofReal.measurable.comp hg_meas)
  simp only [Function.comp_apply] at h
  rw [h]
  exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (hw_pos x).le).symm

lemma isSquareIntegrableSection_reweightFwd {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) {μPl : Measure X} {w : X → ℝ}
    (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    {s : ∀ x : X, FiberSpace.{w, v} (gsSupportPair e) x}
    (hs : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) μPl s) :
    IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e))
      (μPl.withDensity fun x ↦ ENNReal.ofReal (w x))
      (fun x ↦ (Real.sqrt (w x) : ℂ)⁻¹ • s x) := by
  have heP := hsBasis he
  have hmeas_sec : IsMeasurableSection (fiberBasis.{w, v} (gsSupportPair e))
      (fun x ↦ (Real.sqrt (w x) : ℂ)⁻¹ • s x) := by
    intro p
    have h1 : (fun x ↦ ⟪fiberBasis.{w, v} (gsSupportPair e) p x,
        (Real.sqrt (w x) : ℂ)⁻¹ • s x⟫_ℂ) =
        fun x ↦ (Real.sqrt (w x) : ℂ)⁻¹ * ⟪fiberBasis.{w, v} (gsSupportPair e) p x, s x⟫_ℂ :=
      funext fun x ↦ inner_smul_right _ _ _
    rw [h1]
    exact ((Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp hw_meas)).inv).mul (hs.1 p)
  refine ⟨hmeas_sec, ?_⟩
  rw [integrable_iff_withDensity_pos hw_meas hw_pos
    ((heP.measurable_norm hmeas_sec).pow_const 2) (fun _ ↦ sq_nonneg _)]
  have heq : (fun x ↦ w x * ‖(Real.sqrt (w x) : ℂ)⁻¹ • s x‖ ^ 2) =
      fun x ↦ ‖s x‖ ^ 2 := by
    funext x
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, inv_pow, Real.sq_sqrt (hw_pos x).le, ← mul_assoc, mul_inv_cancel₀ (hw_pos x).ne',
      one_mul]
  rw [heq]
  exact hs.2

private lemma isSquareIntegrableSection_reweightBwd {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) {μPl : Measure X} {w : X → ℝ}
    (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    {t : ∀ x : X, FiberSpace.{w, v} (gsSupportPair e) x}
    (ht : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e))
      (μPl.withDensity fun x ↦ ENNReal.ofReal (w x)) t) :
    IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) μPl
      (fun x ↦ (Real.sqrt (w x) : ℂ) • t x) := by
  have heP := hsBasis he
  have hmeas_sec : IsMeasurableSection (fiberBasis.{w, v} (gsSupportPair e))
      (fun x ↦ (Real.sqrt (w x) : ℂ) • t x) := by
    intro p
    have h1 : (fun x ↦ ⟪fiberBasis.{w, v} (gsSupportPair e) p x,
        (Real.sqrt (w x) : ℂ) • t x⟫_ℂ) =
        fun x ↦ (Real.sqrt (w x) : ℂ) * ⟪fiberBasis.{w, v} (gsSupportPair e) p x, t x⟫_ℂ :=
      funext fun x ↦ inner_smul_right _ _ _
    rw [h1]
    exact (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp hw_meas)).mul (ht.1 p)
  refine ⟨hmeas_sec, ?_⟩
  have heq : (fun x ↦ ‖(Real.sqrt (w x) : ℂ) • t x‖ ^ 2) =
      fun x ↦ w x * ‖t x‖ ^ 2 := by
    funext x
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hw_pos x).le]
  rw [heq]
  exact (integrable_iff_withDensity_pos hw_meas hw_pos
    ((heP.measurable_norm ht.1).pow_const 2) (fun _ ↦ sq_nonneg _)).mp ht.2

/-- Linear isometry equivalence `HSSpace he μPl ≃ₗᵢ[ℂ] HSSpace he ν` for an equivalent density
measure `ν = μPl.withDensity (ENNReal.ofReal ∘ w)` with `w > 0`. -/
noncomputable def reweightIso {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) {μPl : Measure X} {w : X → ℝ}
    (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x) :
    HSSpace he μPl ≃ₗᵢ[ℂ] HSSpace he (μPl.withDensity fun x ↦ ENNReal.ofReal (w x)) where
  toFun := Quotient.lift
    (fun s ↦ DirectIntegralL2.mk (hsBasis he) (μPl.withDensity fun x ↦ ENNReal.ofReal (w x))
      (fun x ↦ (Real.sqrt (w x) : ℂ)⁻¹ • s.1 x)
      (isSquareIntegrableSection_reweightFwd he hw_meas hw_pos s.2))
    (fun s₁ s₂ h ↦ by
      change DirectIntegralL2.mk _ _ _ _ = DirectIntegralL2.mk _ _ _ _
      rw [DirectIntegralL2.mk_eq_mk_iff, ae_iff_ae_withDensity_pos hw_meas hw_pos]
      exact h.mono fun x hx ↦ by rw [hx])
  invFun := Quotient.lift
    (fun t ↦ DirectIntegralL2.mk (hsBasis he) μPl
      (fun x ↦ (Real.sqrt (w x) : ℂ) • t.1 x)
      (isSquareIntegrableSection_reweightBwd he hw_meas hw_pos t.2))
    (fun t₁ t₂ h ↦ by
      change DirectIntegralL2.mk _ _ _ _ = DirectIntegralL2.mk _ _ _ _
      rw [DirectIntegralL2.mk_eq_mk_iff]
      change ∀ᵐ x ∂(μPl.withDensity fun x ↦ ENNReal.ofReal (w x)), t₁.1 x = t₂.1 x at h
      rw [ae_iff_ae_withDensity_pos hw_meas hw_pos] at h
      exact h.mono fun x hx ↦ by rw [hx])
  left_inv := fun a ↦ Quotient.inductionOn a fun s ↦ by
    change DirectIntegralL2.mk (hsBasis he) μPl _ _ = DirectIntegralL2.mk (hsBasis he) μPl s.1 s.2
    rw [DirectIntegralL2.mk_eq_mk_iff]
    refine Eventually.of_forall fun x ↦ ?_
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hw_pos x))),
      one_smul]
  right_inv := fun b ↦ Quotient.inductionOn b fun t ↦ by
    let ν := μPl.withDensity fun x ↦ ENNReal.ofReal (w x)
    change DirectIntegralL2.mk (hsBasis he) ν _ _ = DirectIntegralL2.mk (hsBasis he) ν t.1 t.2
    rw [DirectIntegralL2.mk_eq_mk_iff]
    refine Eventually.of_forall fun x ↦ ?_
    rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hw_pos x))),
      one_smul]
  map_add' := fun a b ↦ Quotient.inductionOn₂ a b fun s₁ s₂ ↦ by
    let ν := μPl.withDensity fun x ↦ ENNReal.ofReal (w x)
    change DirectIntegralL2.mk (hsBasis he) ν _ _ =
      DirectIntegralL2.mk (hsBasis he) ν _ _ + DirectIntegralL2.mk (hsBasis he) ν _ _
    rw [DirectIntegralL2.mk_add, DirectIntegralL2.mk_eq_mk_iff]
    exact Eventually.of_forall fun x ↦ smul_add _ _ _
  map_smul' := fun c a ↦ Quotient.inductionOn a fun s ↦ by
    let ν := μPl.withDensity fun x ↦ ENNReal.ofReal (w x)
    change DirectIntegralL2.mk (hsBasis he) ν _ _ =
      c • DirectIntegralL2.mk (hsBasis he) ν _ _
    rw [DirectIntegralL2.mk_smul, DirectIntegralL2.mk_eq_mk_iff]
    exact Eventually.of_forall fun x ↦ by
      change (Real.sqrt (w x) : ℂ)⁻¹ • (c • s.1 x) = c • ((Real.sqrt (w x) : ℂ)⁻¹ • s.1 x)
      exact smul_comm _ _ _
  norm_map' := fun a ↦ Quotient.inductionOn a fun s ↦ by
    let ν := μPl.withDensity fun x ↦ ENNReal.ofReal (w x)
    let hs' := isSquareIntegrableSection_reweightFwd he hw_meas hw_pos s.2
    change ‖DirectIntegralL2.mk (hsBasis he) ν
        (fun x ↦ (Real.sqrt (w x) : ℂ)⁻¹ • s.1 x) hs'‖ =
      ‖DirectIntegralL2.mk (hsBasis he) μPl s.1 s.2‖
    rw [norm_mk, norm_mk]
    congr 1
    rw [integral_withDensity_pos_eq hw_meas hw_pos
      (((hsBasis he).measurable_norm hs'.1).pow_const 2) (fun _ ↦ sq_nonneg _)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, inv_pow, Real.sq_sqrt (hw_pos x).le, ← mul_assoc, mul_inv_cancel₀ (hw_pos x).ne',
      one_mul]

lemma reweightIso_mk {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) {μPl : Measure X} {w : X → ℝ}
    (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    {s : ∀ x : X, FiberSpace.{w, v} (gsSupportPair e) x}
    (hs : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) μPl s)
    (hs' : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e))
      (μPl.withDensity fun x ↦ ENNReal.ofReal (w x))
      (fun x ↦ (Real.sqrt (w x) : ℂ)⁻¹ • s x)) :
    reweightIso he hw_meas hw_pos (DirectIntegralL2.mk (hsBasis he) μPl s hs) =
      DirectIntegralL2.mk (hsBasis he) (μPl.withDensity fun x ↦ ENNReal.ofReal (w x))
        (fun x ↦ (Real.sqrt (w x) : ℂ)⁻¹ • s x) hs' := by rfl

lemma reweightIso_decomposableOp {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) {μPl : Measure X} {w : X → ℝ}
    (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (Tf : ∀ x : X, FiberSpace.{w, v} (gsSupportPair e) x →L[ℂ]
      FiberSpace.{w, v} (gsSupportPair e) x)
    (hTf_μ : IsBoundedMeasurableOpField (fiberBasis.{w, v} (gsSupportPair e)) μPl Tf)
    (hTf_ν : IsBoundedMeasurableOpField (fiberBasis.{w, v} (gsSupportPair e))
      (μPl.withDensity fun x ↦ ENNReal.ofReal (w x)) Tf)
    (a : HSSpace he μPl) :
    reweightIso he hw_meas hw_pos (decomposableOp (hsBasis he) μPl Tf hTf_μ a) =
      decomposableOp (hsBasis he) (μPl.withDensity fun x ↦ ENNReal.ofReal (w x)) Tf hTf_ν
        (reweightIso he hw_meas hw_pos a) := by
  let ν := μPl.withDensity fun x ↦ ENNReal.ofReal (w x)
  refine Quotient.inductionOn a fun s ↦ ?_
  change reweightIso he hw_meas hw_pos
      (decomposableOp (hsBasis he) μPl Tf hTf_μ (DirectIntegralL2.mk (hsBasis he) μPl s.1 s.2)) =
    decomposableOp (hsBasis he) ν Tf hTf_ν
      (reweightIso he hw_meas hw_pos (DirectIntegralL2.mk (hsBasis he) μPl s.1 s.2))
  have hTs := hTf_μ.isSquareIntegrableSection_apply (hsBasis he) s.2
  rw [decomposableOp_mk, reweightIso_mk he hw_meas hw_pos hTs
      (isSquareIntegrableSection_reweightFwd he hw_meas hw_pos hTs),
    reweightIso_mk he hw_meas hw_pos s.2
      (isSquareIntegrableSection_reweightFwd he hw_meas hw_pos s.2),
    decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
  exact Eventually.of_forall fun x ↦ ((Tf x).map_smul _ _).symm

end Reweight

/-! ### Part 2: Column maps `VSpace → HSSpace`, adjoints, and density -/

section Columns

variable {X : Type w} [MeasurableSpace X]
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]

/-- Fiberwise column insertion `ξ ↦ (i, k) ↦ δ_{k, j} · 1_{x ∈ E_j} · ξ_i`, corresponding to the
rank-one operator `v ↦ ⟪gsVec e j x, v⟫_ℂ • (fiberEquiv he x).symm ξ`. -/
noncomputable def colFiber {e : ℕ → ∀ x : X, H x} (_he : IsFundamentalMeasurableSeq e)
    (j : ℕ) (x : X) :
    FiberSpace.{w, v} (gsSupport e) x →L[ℂ] FiberSpace.{w, v} (gsSupportPair e) x :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦
        @dite _ (x ∈ gsSupport e j) (Classical.propDecidable _)
          (fun hxj ↦
            FiberSpace.ofLp
              (⟨fun p ↦ if (Nat.unpair p).2 = j then ξ.val (Nat.unpair p).1 else 0, by
                change Memℓp _ 2
                rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
                have hsum := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp ξ.val.2
                simp only [ENNReal.toReal_ofNat] at hsum ⊢
                have hpair : Summable (fun p : ℕ ↦
                    ‖if (Nat.unpair p).2 = j then ξ.val (Nat.unpair p).1 else (0 : ℂ)‖ ^
                      (2 : ℝ)) := by
                  let f : ℕ → ℝ := fun p ↦
                    ‖if (Nat.unpair p).2 = j then ξ.val (Nat.unpair p).1 else (0 : ℂ)‖ ^ (2 : ℝ)
                  refine summable_of_sum_le (fun _ ↦ by positivity)
                    (c := ∑' i : ℕ, ‖ξ.val i‖ ^ (2 : ℝ)) fun s ↦ ?_
                  let t : Finset ℕ := (s.filter fun p ↦ (Nat.unpair p).2 = j).image
                    fun p ↦ (Nat.unpair p).1
                  have hle : ∑ p ∈ s, f p = ∑ i ∈ t, ‖ξ.val i‖ ^ (2 : ℝ) := by
                    calc ∑ p ∈ s, f p
                        = ∑ p ∈ s.filter (fun p ↦ (Nat.unpair p).2 = j), f p := by
                            rw [Finset.sum_filter]
                            refine Finset.sum_congr rfl fun p _ ↦ ?_
                            by_cases hp : (Nat.unpair p).2 = j <;> simp [f, hp]
                      _ = ∑ i ∈ t, ‖ξ.val i‖ ^ (2 : ℝ) := by
                            refine Finset.sum_nbij (fun p ↦ (Nat.unpair p).1)
                              (fun p hp ↦ Finset.mem_image.mpr ⟨p, hp, rfl⟩)
                              (fun p₁ hp₁ p₂ hp₂ heq ↦ by
                                dsimp only at heq
                                have h1 := (Finset.mem_filter.mp hp₁).2
                                have h2 := (Finset.mem_filter.mp hp₂).2
                                rw [← Nat.pair_unpair p₁, ← Nat.pair_unpair p₂, heq, h1, h2])
                              (fun i hi ↦ by
                                obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
                                exact ⟨p, hp, rfl⟩)
                              (fun p hp ↦ by
                                have h1 := (Finset.mem_filter.mp hp).2
                                simp [f, h1])
                  exact hle.le.trans (hsum.sum_le_tsum t fun _ _ ↦ by positivity)
                exact hpair⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
              (fun p hp ↦ by
                dsimp only
                by_cases h2 : (Nat.unpair p).2 = j
                · simp only [h2, ite_true]
                  have h1 : x ∉ gsSupport e (Nat.unpair p).1 := fun hmem ↦
                    hp (mem_gsSupportPair.mpr ⟨hmem, h2 ▸ hxj⟩)
                  exact ξ.val_eq_zero_of_not_mem h1
                · simp [h2]))
          (fun _ ↦ 0)
      map_add' := fun ξ η ↦ by
        classical
        by_cases hxj : x ∈ gsSupport e j
        · refine FiberSpace.ext (lp.ext (funext fun p ↦ ?_))
          simp only [hxj, dite_true, FiberSpace.val_ofLp, FiberSpace.val_add, lp.coeFn_add,
            Pi.add_apply]
          by_cases h2 : (Nat.unpair p).2 = j <;> simp [h2]
        · simp [hxj]
      map_smul' := fun c ξ ↦ by
        classical
        by_cases hxj : x ∈ gsSupport e j
        · refine FiberSpace.ext (lp.ext (funext fun p ↦ ?_))
          simp only [hxj, dite_true, FiberSpace.val_ofLp, FiberSpace.val_smul, lp.coeFn_smul,
            Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          by_cases h2 : (Nat.unpair p).2 = j <;> simp [h2]
        · simp [hxj] }
    1
    (fun ξ ↦ by
      classical
      rw [one_mul]
      by_cases hxj : x ∈ gsSupport e j
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, hxj, dite_true]
        rw [FiberSpace.norm_def, FiberSpace.norm_def, FiberSpace.val_ofLp]
        rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
          lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
        refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by positivity)
        have hsum_eq : (∑' p : ℕ, ‖(if (Nat.unpair p).2 = j then ξ.val (Nat.unpair p).1
            else (0 : ℂ))‖ ^ (2 : ℝ)) = ∑' i : ℕ, ‖ξ.val i‖ ^ (2 : ℝ) := by
          rw [← tsum_subtype_eq_of_support_subset
            (s := Set.range (fun i : ℕ ↦ Nat.pair i j))]
          · let eij : ℕ ≃ Set.range (fun i : ℕ ↦ Nat.pair i j) :=
              { toFun := fun i ↦ ⟨Nat.pair i j, i, rfl⟩
                invFun := fun p ↦ (Nat.unpair p.1).1
                left_inv := fun i ↦ by simp [Nat.unpair_pair]
                right_inv := fun ⟨_, i, hi⟩ ↦ by
                  dsimp only at hi; subst hi; exact Subtype.ext (by simp [Nat.unpair_pair]) }
            rw [← eij.tsum_eq]
            refine tsum_congr fun i ↦ ?_
            simp [eij, Nat.unpair_pair]
          · intro p hp
            simp only [Function.mem_support, ne_eq] at hp
            have h2 : (Nat.unpair p).2 = j := by
              by_contra hne
              exact hp (by simp [hne])
            exact ⟨(Nat.unpair p).1, by dsimp only; rw [← h2, Nat.pair_unpair]⟩
        exact le_of_eq (by simpa using hsum_eq)
      · simp [hxj])

lemma colFiber_val {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (j : ℕ) (x : X) (ξ : FiberSpace.{w, v} (gsSupport e) x) (p : ℕ) :
    (colFiber he j x ξ).val p =
      (gsSupport e j).indicator
        (fun _ ↦ if (Nat.unpair p).2 = j then ξ.val (Nat.unpair p).1 else 0) x := by
  classical
  by_cases hxj : x ∈ gsSupport e j
  · simp only [colFiber, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      hxj, dite_true, FiberSpace.val_ofLp, Set.indicator_of_mem]
  · simp [colFiber, hxj]

@[simp]
lemma colFiber_val_pair {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (j : ℕ) (x : X) (ξ : FiberSpace.{w, v} (gsSupport e) x) (i k : ℕ) :
    (colFiber he j x ξ).val (Nat.pair i k) =
      (gsSupport e j).indicator (fun _ ↦ if k = j then ξ.val i else 0) x := by
  rw [colFiber_val, Nat.unpair_pair]

private lemma opOfHSMatrix_colFiber [∀ x, CompleteSpace (H x)]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (j : ℕ) (x : X) (ξ : FiberSpace.{w, v} (gsSupport e) x) (v : H x) :
    opOfHSMatrix he x (colFiber he j x ξ) v =
      ⟪gsVec e j x, v⟫_ℂ • (fiberEquiv he x).symm ξ := by
  have heq_inner (i : ℕ) :
      ⟪gsVec e i x, opOfHSMatrix he x (colFiber he j x ξ) v⟫_ℂ =
        ⟪gsVec e i x, ⟪gsVec e j x, v⟫_ℂ • (fiberEquiv he x).symm ξ⟫_ℂ := by
    have hv_sum := (gsHilbertBasis he x).hasSum_repr v
    have hL : HasSum (fun k : {k : ℕ // x ∈ gsSupport e k} ↦
        ⟪gsVec e k.1 x, v⟫_ℂ * (colFiber he j x ξ).val (Nat.pair i k.1))
        ⟪gsVec e i x, opOfHSMatrix he x (colFiber he j x ξ) v⟫_ℂ := by
      have h1 := ((innerSL ℂ (gsVec e i x)).comp
        (opOfHSMatrix he x (colFiber he j x ξ))).hasSum hv_sum
      refine h1.congr_fun fun k ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul,
        smul_eq_mul, gsHilbertBasis_apply, HilbertBasis.repr_apply_apply,
        opOfHSMatrix_inner_gsVec]
    have hR : HasSum (fun k : {k : ℕ // x ∈ gsSupport e k} ↦
        ⟪gsVec e k.1 x, v⟫_ℂ * (colFiber he j x ξ).val (Nat.pair i k.1))
        ⟪gsVec e i x, ⟪gsVec e j x, v⟫_ℂ • (fiberEquiv he x).symm ξ⟫_ℂ := by
      rw [inner_smul_right]
      have hcoord : ⟪gsVec e i x, (fiberEquiv he x).symm ξ⟫_ℂ = ξ.val i := by
        rw [← (fiberEquiv he x).inner_map_map, fiberEquiv_gsVec,
          LinearIsometryEquiv.apply_symm_apply, inner_fiberBasis_left]
      rw [hcoord]
      by_cases hxj : x ∈ gsSupport e j
      · have hsingle := hasSum_ite_eq (⟨j, hxj⟩ : {k : ℕ // x ∈ gsSupport e k})
          (⟪gsVec e j x, v⟫_ℂ * ξ.val i)
        refine hsingle.congr_fun fun k ↦ ?_
        rw [colFiber_val_pair, Set.indicator_of_mem hxj]
        by_cases hk : k.1 = j
        · have hk' : k = ⟨j, hxj⟩ := Subtype.ext hk
          simp [hk']
        · have hk' : k ≠ ⟨j, hxj⟩ := fun h ↦ hk (congrArg Subtype.val h)
          simp [hk, hk']
      · rw [gsVec_eq_zero_of_not_mem hxj, inner_zero_left, zero_mul]
        exact (hasSum_zero).congr_fun fun k ↦ by simp [colFiber_val_pair, hxj]
    exact hL.unique hR
  refine (fiberEquiv he x).injective (FiberSpace.ext (lp.ext (funext fun i ↦ ?_)))
  rw [fiberEquiv_val, fiberEquiv_val]
  exact heq_inner i

lemma leftMulHSFiber_colFiber [∀ x, CompleteSpace (H x)]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (j : ℕ) (x : X) (A : H x →L[ℂ] H x) (ξ : FiberSpace.{w, v} (gsSupport e) x) :
    leftMulHSFiber he x A (colFiber he j x ξ) = colFiber he j x (conjFiberOp he x A ξ) := by
  refine FiberSpace.ext (lp.ext (funext fun p ↦ ?_))
  rw [← Nat.pair_unpair p, ← opOfHSMatrix_inner_gsVec he x, ← opOfHSMatrix_inner_gsVec he x,
    opOfHSMatrix_leftMulHSFiber, ContinuousLinearMap.comp_apply,
    opOfHSMatrix_colFiber, opOfHSMatrix_colFiber, map_smul, conjFiberOp_apply,
    LinearIsometryEquiv.symm_apply_apply]

lemma inner_colFiber_rightMulHSFiber [∀ x, CompleteSpace (H x)]
    {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (i j : ℕ) (x : X) (B : H x →L[ℂ] H x)
    (η ξ : FiberSpace.{w, v} (gsSupport e) x) :
    ⟪colFiber he i x η, rightMulHSFiber he x B (colFiber he j x ξ)⟫_ℂ =
      ⟪η, ξ⟫_ℂ * ⟪gsVec e j x, B (gsVec e i x)⟫_ℂ := by
  classical
  rw [FiberSpace.inner_def, lp.inner_eq_tsum]
  have hterm (p : ℕ) :
      ⟪(colFiber he i x η).val p, (rightMulHSFiber he x B (colFiber he j x ξ)).val p⟫_ℂ =
        if (Nat.unpair p).2 = i ∧ x ∈ gsSupport e i then
          ⟪η.val (Nat.unpair p).1, ξ.val (Nat.unpair p).1⟫_ℂ *
            ⟪gsVec e j x, B (gsVec e i x)⟫_ℂ
        else 0 := by
    rw [colFiber_val]
    by_cases hp : (Nat.unpair p).2 = i ∧ x ∈ gsSupport e i
    · simp only [hp.2, Set.indicator_of_mem, hp.1, ite_true, and_self]
      have hR : (rightMulHSFiber he x B (colFiber he j x ξ)).val p =
          ⟪gsVec e j x, B (gsVec e i x)⟫_ℂ * ξ.val (Nat.unpair p).1 := by
        rw [← Nat.pair_unpair p, ← opOfHSMatrix_inner_gsVec he x,
          opOfHSMatrix_rightMulHSFiber, ContinuousLinearMap.comp_apply,
          opOfHSMatrix_colFiber, hp.1, inner_smul_right]
        congr 1
        rw [← (fiberEquiv he x).inner_map_map, fiberEquiv_gsVec,
          LinearIsometryEquiv.apply_symm_apply, inner_fiberBasis_left, Nat.unpair_pair]
      rw [hR, RCLike.inner_apply, RCLike.inner_apply]
      ring
    · simp only [hp, ite_false]
      by_cases hxi : x ∈ gsSupport e i
      · have hne : (Nat.unpair p).2 ≠ i := fun h ↦ hp ⟨h, hxi⟩
        simp [hxi, hne]
      · simp [hxi]
  simp_rw [hterm]
  by_cases hxi : x ∈ gsSupport e i
  · rw [← tsum_subtype_eq_of_support_subset (s := Set.range (fun m : ℕ ↦ Nat.pair m i))]
    · let em : ℕ ≃ Set.range (fun m : ℕ ↦ Nat.pair m i) :=
        { toFun := fun m ↦ ⟨Nat.pair m i, m, rfl⟩
          invFun := fun p ↦ (Nat.unpair p.1).1
          left_inv := fun m ↦ by simp [Nat.unpair_pair]
          right_inv := fun ⟨_, m, hm⟩ ↦ by
            dsimp only at hm; subst hm; exact Subtype.ext (by simp [Nat.unpair_pair]) }
      rw [← em.tsum_eq]
      have hsimp : (fun m : ℕ ↦ if (Nat.unpair (em m).1).2 = i ∧ x ∈ gsSupport e i then
          ⟪η.val (Nat.unpair (em m).1).1, ξ.val (Nat.unpair (em m).1).1⟫_ℂ *
            ⟪gsVec e j x, B (gsVec e i x)⟫_ℂ else 0) =
          fun m : ℕ ↦ ⟪η.val m, ξ.val m⟫_ℂ * ⟪gsVec e j x, B (gsVec e i x)⟫_ℂ :=
        funext fun m ↦ by simp [em, Nat.unpair_pair, hxi]
      rw [hsimp, tsum_mul_right, ← lp.inner_eq_tsum, ← FiberSpace.inner_def]
    · intro p hp
      simp only [Function.mem_support, ne_eq] at hp
      have h2 : (Nat.unpair p).2 = i := by
        by_contra hne
        exact hp (by simp [hne])
      exact ⟨(Nat.unpair p).1, by dsimp only; rw [← h2, Nat.pair_unpair]⟩
  · simp [hxi, gsVec_eq_zero_of_not_mem hxi]

lemma inner_colFiber_colFiber [∀ x, CompleteSpace (H x)]
    {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (i j : ℕ) (x : X)
    (η ξ : FiberSpace.{w, v} (gsSupport e) x) :
    ⟪colFiber he i x η, colFiber he j x ξ⟫_ℂ =
      (gsSupport e i).indicator (fun _ ↦ if i = j then ⟪η, ξ⟫_ℂ else 0) x := by
  have hid : rightMulHSFiber he x (ContinuousLinearMap.id ℂ (H x)) (colFiber he j x ξ) =
      colFiber he j x ξ := by
    refine FiberSpace.ext (lp.ext (funext fun p ↦ ?_))
    rw [← Nat.pair_unpair p, ← opOfHSMatrix_inner_gsVec he x, ← opOfHSMatrix_inner_gsVec he x,
      opOfHSMatrix_rightMulHSFiber, ContinuousLinearMap.comp_id]
  rw [← hid, inner_colFiber_rightMulHSFiber, ContinuousLinearMap.id_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hxi : x ∈ gsSupport e i
    · simp [hxi, norm_gsVec_of_mem hxi]
    · simp [hxi, gsVec_eq_zero_of_not_mem hxi]
  · simp [hij, gsVec_orthogonal (Ne.symm hij)]

/-- Fiberwise column extraction `M ↦ (i ↦ M.val (pair i j))`, adjoint of `colFiber he j x`. -/
noncomputable def colFiberAdj {e : ℕ → ∀ x : X, H x} (_he : IsFundamentalMeasurableSeq e)
    (j : ℕ) (x : X) :
    FiberSpace.{w, v} (gsSupportPair e) x →L[ℂ] FiberSpace.{w, v} (gsSupport e) x :=
  LinearMap.mkContinuous
    { toFun := fun M ↦
        FiberSpace.ofLp
          (⟨fun i ↦ M.val (Nat.pair i j), by
            change Memℓp _ 2
            rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
            have hsum := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp M.val.2
            simp only [ENNReal.toReal_ofNat] at hsum ⊢
            refine summable_of_sum_le (fun _ ↦ by positivity)
              (c := ∑' p : ℕ, ‖M.val p‖ ^ (2 : ℝ)) fun s ↦ ?_
            have hle : ∑ i ∈ s, ‖M.val (Nat.pair i j)‖ ^ (2 : ℝ) =
                ∑ p ∈ s.image (fun i ↦ Nat.pair i j), ‖M.val p‖ ^ (2 : ℝ) :=
              (Finset.sum_image (f := fun p ↦ ‖M.val p‖ ^ (2 : ℝ))
                (g := fun i ↦ Nat.pair i j) fun a _ b _ h ↦ by
                simpa [Nat.unpair_pair] using congrArg (fun n ↦ (Nat.unpair n).1) h).symm
            rw [hle]
            exact hsum.sum_le_tsum _ fun _ _ ↦ by positivity⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
          (fun i hi ↦ M.val_eq_zero_of_not_mem fun hmem ↦ by
            have hpair := mem_gsSupportPair.mp hmem
            rw [Nat.unpair_pair] at hpair
            exact hi hpair.1)
      map_add' := fun M N ↦ FiberSpace.ext (lp.ext (funext fun i ↦ rfl))
      map_smul' := fun c M ↦ FiberSpace.ext (lp.ext (funext fun i ↦ rfl)) }
    1
    (fun M ↦ by
      rw [one_mul]
      change ‖FiberSpace.ofLp _ _‖ ≤ ‖M‖
      rw [FiberSpace.norm_def, FiberSpace.norm_def, FiberSpace.val_ofLp,
        lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by positivity)
      have hsumM := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp M.val.2
      simp only [ENNReal.toReal_ofNat] at hsumM ⊢
      refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
      have hle : ∑ i ∈ Finset.range N, ‖M.val (Nat.pair i j)‖ ^ (2 : ℝ) =
          ∑ p ∈ (Finset.range N).image (fun i ↦ Nat.pair i j), ‖M.val p‖ ^ (2 : ℝ) :=
        (Finset.sum_image (f := fun p ↦ ‖M.val p‖ ^ (2 : ℝ))
          (g := fun i ↦ Nat.pair i j) fun a _ b _ h ↦ by
          simpa [Nat.unpair_pair] using congrArg (fun n ↦ (Nat.unpair n).1) h).symm
      rw [hle]
      exact hsumM.sum_le_tsum _ fun _ _ ↦ by positivity)

lemma colFiberAdj_val {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (j : ℕ) (x : X) (M : FiberSpace.{w, v} (gsSupportPair e) x) (i : ℕ) :
    (colFiberAdj he j x M).val i = M.val (Nat.pair i j) := by rfl

lemma inner_colFiber_eq_colFiberAdj {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (j : ℕ) (x : X)
    (ξ : FiberSpace.{w, v} (gsSupport e) x) (M : FiberSpace.{w, v} (gsSupportPair e) x) :
    ⟪colFiber he j x ξ, M⟫_ℂ = ⟪ξ, colFiberAdj he j x M⟫_ℂ := by
  rw [FiberSpace.inner_def, FiberSpace.inner_def, lp.inner_eq_tsum, lp.inner_eq_tsum]
  by_cases hxj : x ∈ gsSupport e j
  · rw [← tsum_subtype_eq_of_support_subset (s := Set.range (fun i : ℕ ↦ Nat.pair i j))]
    · let ei : ℕ ≃ Set.range (fun i : ℕ ↦ Nat.pair i j) :=
        { toFun := fun i ↦ ⟨Nat.pair i j, i, rfl⟩
          invFun := fun p ↦ (Nat.unpair p.1).1
          left_inv := fun i ↦ by simp [Nat.unpair_pair]
          right_inv := fun ⟨_, i, hi⟩ ↦ by
            dsimp only at hi; subst hi; exact Subtype.ext (by simp [Nat.unpair_pair]) }
      rw [← ei.tsum_eq]
      refine tsum_congr fun i ↦ ?_
      change ⟪(colFiber he j x ξ).val (Nat.pair i j), M.val (Nat.pair i j)⟫_ℂ =
        ⟪ξ.val i, (colFiberAdj he j x M).val i⟫_ℂ
      rw [colFiber_val_pair, Set.indicator_of_mem hxj, ite_eq_left rfl, colFiberAdj_val]
    · intro p hp
      simp only [Function.mem_support, ne_eq] at hp
      have h2 : (Nat.unpair p).2 = j := by
        by_contra hne
        exact hp (by simp [colFiber_val, hne])
      exact ⟨(Nat.unpair p).1, by dsimp only; rw [← h2, Nat.pair_unpair]⟩
  · have hL : ∀ p : ℕ, ⟪(colFiber he j x ξ).val p, M.val p⟫_ℂ = 0 := fun p ↦ by
      simp [colFiber_val, hxj]
    have hR : ∀ i : ℕ, ⟪ξ.val i, (colFiberAdj he j x M).val i⟫_ℂ = 0 := fun i ↦ by
      rw [colFiberAdj_val, M.val_eq_zero_of_not_mem (fun hmem ↦ by
        have hpair := mem_gsSupportPair.mp hmem
        rw [Nat.unpair_pair] at hpair
        exact hxj hpair.2), inner_zero_right]
    simp_rw [hL, hR]

lemma isSquareIntegrableSection_colFiber {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (ν : Measure X) (j : ℕ)
    {s : ∀ x : X, FiberSpace.{w, v} (gsSupport e) x}
    (hs : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupport e)) ν s) :
    IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) ν
      (fun x ↦ colFiber he j x (s x)) := by
  have hmeas : IsMeasurableSection (fiberBasis.{w, v} (gsSupportPair e))
      (fun x ↦ colFiber he j x (s x)) := fun p ↦ by
    have hval : (fun x ↦ ⟪fiberBasis.{w, v} (gsSupportPair e) p x,
        colFiber he j x (s x)⟫_ℂ) =
        if (Nat.unpair p).2 = j then
          (gsSupport e j).indicator
            (fun x ↦ ⟪fiberBasis.{w, v} (gsSupport e) (Nat.unpair p).1 x, s x⟫_ℂ)
        else 0 := by
      funext x
      rw [inner_fiberBasis_left, colFiber_val]
      by_cases h2 : (Nat.unpair p).2 = j
      · by_cases hxj : x ∈ gsSupport e j <;> simp [h2, hxj]
      · simp [h2]
    rw [hval]
    by_cases h2 : (Nat.unpair p).2 = j
    · simp only [h2, ite_true]
      exact (hs.1 (Nat.unpair p).1).indicator (measurableSet_gsSupport he j)
    · simp only [h2, ite_false]; exact measurable_const
  refine ⟨hmeas, hs.2.mono' (((hsBasis he).measurable_norm hmeas).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖colFiber he j x (s x)‖ ≤ ‖s x‖ := by
    simpa using (colFiber he j x).le_opNorm (s x) |>.trans
      (mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg _))
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

lemma isSquareIntegrableSection_colFiberAdj {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (ν : Measure X) (j : ℕ)
    {t : ∀ x : X, FiberSpace.{w, v} (gsSupportPair e) x}
    (ht : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) ν t) :
    IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupport e)) ν
      (fun x ↦ colFiberAdj he j x (t x)) := by
  have hmeas : IsMeasurableSection (fiberBasis.{w, v} (gsSupport e))
      (fun x ↦ colFiberAdj he j x (t x)) := fun i ↦ by
    have hval : (fun x ↦ ⟪fiberBasis.{w, v} (gsSupport e) i x, colFiberAdj he j x (t x)⟫_ℂ) =
        fun x ↦ ⟪fiberBasis.{w, v} (gsSupportPair e) (Nat.pair i j) x, t x⟫_ℂ :=
      funext fun x ↦ by rw [inner_fiberBasis_left, colFiberAdj_val, inner_fiberBasis_left]
    rw [hval]
    exact ht.1 (Nat.pair i j)
  refine ⟨hmeas, ?_⟩
  have heF := isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)
  refine ht.2.mono' ((heF.measurable_norm hmeas).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖colFiberAdj he j x (t x)‖ ≤ ‖t x‖ := by
    simpa using (colFiberAdj he j x).le_opNorm (t x) |>.trans
      (mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg _))
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Column insertion `colMap he ν j : DirectIntegralL2 heF ν →L[ℂ] HSSpace he ν`. -/
noncomputable def colMap {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (j : ℕ) :
    DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)) ν
      →L[ℂ] HSSpace he ν :=
  let heF := isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)
  LinearMap.mkContinuous
    { toFun := Quotient.lift
        (fun s ↦ DirectIntegralL2.mk (hsBasis he) ν (fun x ↦ colFiber he j x (s.1 x))
          (isSquareIntegrableSection_colFiber he ν j s.2))
        (fun s₁ s₂ h ↦ by
          change DirectIntegralL2.mk _ _ _ _ = DirectIntegralL2.mk _ _ _ _
          rw [DirectIntegralL2.mk_eq_mk_iff]
          exact h.mono fun x hx ↦ by rw [hx])
      map_add' := fun a b ↦ Quotient.inductionOn₂ a b fun s₁ s₂ ↦ by
        change DirectIntegralL2.mk _ _ _ _ = DirectIntegralL2.mk _ _ _ _ +
          DirectIntegralL2.mk _ _ _ _
        rw [DirectIntegralL2.mk_add, DirectIntegralL2.mk_eq_mk_iff]
        exact Eventually.of_forall fun x ↦ (colFiber he j x).map_add _ _
      map_smul' := fun c a ↦ Quotient.inductionOn a fun s ↦ by
        change DirectIntegralL2.mk _ _ _ _ = c • DirectIntegralL2.mk _ _ _ _
        rw [DirectIntegralL2.mk_smul, DirectIntegralL2.mk_eq_mk_iff]
        exact Eventually.of_forall fun x ↦ (colFiber he j x).map_smul _ _ }
    1
    (fun a ↦ Quotient.inductionOn a fun s ↦ by
      rw [one_mul]
      change ‖DirectIntegralL2.mk (hsBasis he) ν (fun x ↦ colFiber he j x (s.1 x)) _‖ ≤
        ‖DirectIntegralL2.mk heF ν s.1 s.2‖
      rw [norm_mk, norm_mk]
      refine Real.sqrt_le_sqrt (integral_mono_ae
        (isSquareIntegrableSection_colFiber he ν j s.2).2 s.2.2 (Eventually.of_forall fun x ↦ ?_))
      have hle : ‖colFiber he j x (s.1 x)‖ ≤ ‖s.1 x‖ := by
        simpa using (colFiber he j x).le_opNorm (s.1 x) |>.trans
          (mul_le_mul_of_nonneg_right
            (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg _))
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2)

/-- Column extraction `colMapAdj he ν j : HSSpace he ν →L[ℂ] DirectIntegralL2 heF ν`. -/
noncomputable def colMapAdj {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (j : ℕ) :
    HSSpace he ν →L[ℂ]
      DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he))
        ν :=
  let heF := isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)
  LinearMap.mkContinuous
    { toFun := Quotient.lift
        (fun t ↦ DirectIntegralL2.mk heF ν (fun x ↦ colFiberAdj he j x (t.1 x))
          (isSquareIntegrableSection_colFiberAdj he ν j t.2))
        (fun t₁ t₂ h ↦ by
          change DirectIntegralL2.mk _ _ _ _ = DirectIntegralL2.mk _ _ _ _
          rw [DirectIntegralL2.mk_eq_mk_iff]
          exact h.mono fun x hx ↦ by rw [hx])
      map_add' := fun a b ↦ Quotient.inductionOn₂ a b fun t₁ t₂ ↦ by
        change DirectIntegralL2.mk _ _ _ _ = DirectIntegralL2.mk _ _ _ _ +
          DirectIntegralL2.mk _ _ _ _
        rw [DirectIntegralL2.mk_add, DirectIntegralL2.mk_eq_mk_iff]
        exact Eventually.of_forall fun x ↦ (colFiberAdj he j x).map_add _ _
      map_smul' := fun c a ↦ Quotient.inductionOn a fun t ↦ by
        change DirectIntegralL2.mk _ _ _ _ = c • DirectIntegralL2.mk _ _ _ _
        rw [DirectIntegralL2.mk_smul, DirectIntegralL2.mk_eq_mk_iff]
        exact Eventually.of_forall fun x ↦ (colFiberAdj he j x).map_smul _ _ }
    1
    (fun a ↦ Quotient.inductionOn a fun t ↦ by
      rw [one_mul]
      change ‖DirectIntegralL2.mk heF ν (fun x ↦ colFiberAdj he j x (t.1 x)) _‖ ≤
        ‖DirectIntegralL2.mk (hsBasis he) ν t.1 t.2‖
      rw [norm_mk, norm_mk]
      refine Real.sqrt_le_sqrt (integral_mono_ae
        (isSquareIntegrableSection_colFiberAdj he ν j t.2).2 t.2.2
        (Eventually.of_forall fun x ↦ ?_))
      have hle : ‖colFiberAdj he j x (t.1 x)‖ ≤ ‖t.1 x‖ := by
        simpa using (colFiberAdj he j x).le_opNorm (t.1 x) |>.trans
          (mul_le_mul_of_nonneg_right
            (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg _))
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2)

lemma colMap_mk {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (j : ℕ)
    {s : ∀ x : X, FiberSpace.{w, v} (gsSupport e) x}
    (hs : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupport e)) ν s)
    (hs' : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) ν
      (fun x ↦ colFiber he j x (s x))) :
    colMap he ν j
        (DirectIntegralL2.mk
          (isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)) ν s hs) =
      DirectIntegralL2.mk (hsBasis he) ν (fun x ↦ colFiber he j x (s x)) hs' := by rfl

lemma colMapAdj_mk {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (j : ℕ)
    {t : ∀ x : X, FiberSpace.{w, v} (gsSupportPair e) x}
    (ht : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) ν t)
    (ht' : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupport e)) ν
      (fun x ↦ colFiberAdj he j x (t x))) :
    colMapAdj he ν j (DirectIntegralL2.mk (hsBasis he) ν t ht) =
      DirectIntegralL2.mk
        (isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)) ν
        (fun x ↦ colFiberAdj he j x (t x)) ht' := by rfl

lemma inner_colMap_eq {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (j : ℕ)
    (a : DirectIntegralL2
      (isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)) ν)
    (b : HSSpace he ν) :
    ⟪colMap he ν j a, b⟫_ℂ = ⟪a, colMapAdj he ν j b⟫_ℂ := by
  let heF := isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)
  refine Quotient.inductionOn₂ a b fun s t ↦ ?_
  change ⟪colMap he ν j (DirectIntegralL2.mk heF ν s.1 s.2),
      DirectIntegralL2.mk (hsBasis he) ν t.1 t.2⟫_ℂ =
    ⟪DirectIntegralL2.mk heF ν s.1 s.2,
      colMapAdj he ν j (DirectIntegralL2.mk (hsBasis he) ν t.1 t.2)⟫_ℂ
  rw [colMap_mk he ν j s.2 (isSquareIntegrableSection_colFiber he ν j s.2),
    colMapAdj_mk he ν j t.2 (isSquareIntegrableSection_colFiberAdj he ν j t.2),
    inner_mk_mk, inner_mk_mk]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_colFiber_eq_colFiberAdj he j x _ _)

private lemma eq_zero_of_forall_inner_colMap_eq_zero {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (ν : Measure X) (b : HSSpace he ν)
    (hb : ∀ j a, ⟪colMap he ν j a, b⟫_ℂ = 0) : b = 0 := by
  have hadj (j : ℕ) : colMapAdj he ν j b = 0 := by
    have h0 := hb j (colMapAdj he ν j b)
    rw [inner_colMap_eq] at h0
    exact inner_self_eq_zero.mp h0
  refine Quotient.inductionOn b (fun t ht ↦ ?_) hadj
  have hzero (j : ℕ) : ∀ᵐ x ∂ν, colFiberAdj he j x (t.1 x) = 0 := by
    have hj := ht j
    change colMapAdj he ν j (DirectIntegralL2.mk (hsBasis he) ν t.1 t.2) =
      DirectIntegralL2.mk _ ν 0 (isSquareIntegrableSection_zero _ _) at hj
    rw [colMapAdj_mk he ν j t.2 (isSquareIntegrableSection_colFiberAdj he ν j t.2),
      DirectIntegralL2.mk_eq_mk_iff] at hj
    exact hj
  have hall : ∀ᵐ x ∂ν, ∀ j : ℕ, colFiberAdj he j x (t.1 x) = 0 := ae_all_iff.mpr hzero
  change DirectIntegralL2.mk (hsBasis he) ν t.1 t.2 =
    DirectIntegralL2.mk (hsBasis he) ν 0 (isSquareIntegrableSection_zero _ _)
  rw [DirectIntegralL2.mk_eq_mk_iff]
  filter_upwards [hall] with x hx
  refine FiberSpace.ext (lp.ext (funext fun p ↦ ?_))
  rw [← Nat.pair_unpair p, ← colFiberAdj_val he (Nat.unpair p).2 x (t.1 x) (Nat.unpair p).1,
    hx (Nat.unpair p).2]
  rfl

lemma op_eq_of_forall_inner_colMap {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    (T₁ T₂ : HSSpace he ν →L[ℂ] HSSpace he ν)
    (h : ∀ i j η ξ, ⟪colMap he ν i η, T₁ (colMap he ν j ξ)⟫_ℂ =
      ⟪colMap he ν i η, T₂ (colMap he ν j ξ)⟫_ℂ) : T₁ = T₂ := by
  have _ : CompleteSpace (HSSpace he ν) := instCompleteSpaceHSSpace he ν
  have hcol (j : ℕ) (ξ : DirectIntegralL2
      (isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)) ν) :
      (T₁ - T₂) (colMap he ν j ξ) = 0 := by
    refine eq_zero_of_forall_inner_colMap_eq_zero he ν _ fun i η ↦ ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, inner_sub_right, h i j η ξ, sub_self]
  ext a
  have hsub : (T₁ - T₂) a = 0 := by
    have hnorm : ⟪(T₁ - T₂) a, (T₁ - T₂) a⟫_ℂ = 0 := by
      have hinner2 (j : ℕ) (ξ : DirectIntegralL2
          (isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)) ν) :
          ⟪colMap he ν j ξ, (T₁ - T₂).adjoint ((T₁ - T₂) a)⟫_ℂ = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_right, hcol j ξ, inner_zero_left]
      have h0 : (T₁ - T₂).adjoint ((T₁ - T₂) a) = 0 :=
        eq_zero_of_forall_inner_colMap_eq_zero he ν _ hinner2
      rw [← ContinuousLinearMap.adjoint_inner_left, h0, inner_zero_left]
    exact inner_self_eq_zero.mp hnorm
  exact sub_eq_zero.mp hsub

end Columns

/-! ### Part 3: Fiberwise contraction from rational-Gaussian bilinear bounds -/

section FiberContraction

variable {X : Type w} [MeasurableSpace X]
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]

/-- Pythagorean identity: if elements of a finite family are pairwise orthogonal, the squared norm
of their sum equals the sum of their squared norms. -/
lemma norm_sum_sq_of_pairwise_inner_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} {s : Finset ι} {f : ι → E}
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  have hC : ⟪∑ i ∈ s, f i, ∑ i ∈ s, f i⟫_ℂ = ∑ i ∈ s, ⟪f i, f i⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · intro j hj hji; exact horth i hi j hj (Ne.symm hji)
    · intro hnot; exact absurd hi hnot
  simp only [inner_self_eq_norm_sq_to_K] at hC
  exact_mod_cast hC

private lemma tendsto_finset_sum_aux {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Embedding of Gaussian rationals `ℚ × ℚ` into `ℂ`. -/
def ratToC (q : ℚ × ℚ) : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

private lemma denseRange_ratToC : DenseRange ratToC := by
  intro z
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨q₁, hq₁⟩ := exists_rat_btwn (sub_lt_self z.re (half_pos hε))
  obtain ⟨q₂, hq₂⟩ := exists_rat_btwn (sub_lt_self z.im (half_pos hε))
  refine ⟨(q₁, q₂), ?_⟩
  rw [dist_eq_norm]
  have hre : ‖(z - ratToC (q₁, q₂)).re‖ < ε / 2 := by
    simp only [ratToC, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ratCast_re, Complex.ratCast_im, mul_zero, mul_one, sub_zero, add_zero,
      Real.norm_eq_abs]
    rw [abs_lt]; constructor <;> linarith
  have him : ‖(z - ratToC (q₁, q₂)).im‖ < ε / 2 := by
    simp only [ratToC, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ratCast_re, Complex.ratCast_im, mul_zero, mul_one, add_zero, zero_add,
      Real.norm_eq_abs]
    rw [abs_lt]; constructor <;> linarith
  have hle : ‖z - ratToC (q₁, q₂)‖ ≤ ‖(z - ratToC (q₁, q₂)).re‖ + ‖(z - ratToC (q₁, q₂)).im‖ :=
    Complex.norm_le_abs_re_add_abs_im _
  linarith

omit [MeasurableSpace X] in
private lemma norm_sq_finset_sum_gsVec {e : ℕ → ∀ x : X, H x} (x : X)
    (s : Finset ℕ) (f : ℕ → ℂ) :
    ‖∑ i ∈ s, f i • gsVec e i x‖ ^ 2 =
      ∑ i ∈ s, (gsSupport e i).indicator (fun _ ↦ ‖f i‖ ^ 2) x := by
  have horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ⟪f i • gsVec e i x, f j • gsVec e j x⟫_ℂ = 0 := fun i _ j _ hij ↦ by
    rw [inner_smul_left, inner_smul_right, gsVec_orthogonal hij, mul_zero, mul_zero]
  rw [norm_sum_sq_of_pairwise_inner_zero horth]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x ∈ gsSupport e i
  · rw [Set.indicator_of_mem hi, norm_smul, norm_gsVec_of_mem hi, mul_one]
  · rw [Set.indicator_of_notMem hi, gsVec_eq_zero_of_not_mem hi, smul_zero, norm_zero,
      zero_pow two_ne_zero]

/-- Given a matrix `c : ℕ → ℕ → ℂ` satisfying the rational-Gaussian bilinear contraction bound
against the orthonormal family `gsVec e · x`, there is a contraction `S : H x →L[ℂ] H x` with
`‖S‖ ≤ 1` and `⟪gsVec e j x, S (gsVec e i x)⟫_ℂ = c i j` for all `i, j`. -/
lemma exists_contraction_of_rat_bilinear_bound [∀ x, CompleteSpace (H x)]
    {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (x : X) (c : ℕ → ℕ → ℂ)
    (hbd : ∀ (N : ℕ) (a b : Fin N → ℚ × ℚ),
      ‖∑ j : Fin N, ∑ i : Fin N, conj (ratToC (a j)) * ratToC (b i) * c i.1 j.1‖ ≤
        ‖∑ j : Fin N, ratToC (a j) • gsVec e j.1 x‖ *
          ‖∑ i : Fin N, ratToC (b i) • gsVec e i.1 x‖) :
    ∃ S : H x →L[ℂ] H x, ‖S‖ ≤ 1 ∧ ∀ i j : ℕ, ⟪gsVec e j x, S (gsVec e i x)⟫_ℂ = c i j := by
  classical
  -- Step 1: extend the bilinear bound from `ℚ × ℚ` to all `ℂ`-valued tuples `a, b : Fin N → ℂ`.
  have hbdC (N : ℕ) (a b : Fin N → ℂ) :
      ‖∑ j : Fin N, ∑ i : Fin N, conj (a j) * b i * c i.1 j.1‖ ≤
        ‖∑ j : Fin N, a j • gsVec e j.1 x‖ * ‖∑ i : Fin N, b i • gsVec e i.1 x‖ := by
    have hseq (z : ℂ) : ∃ q : ℕ → ℚ × ℚ, Tendsto (fun m ↦ ratToC (q m)) atTop (𝓝 z) := by
      have hmem : z ∈ closure (Set.range ratToC) := denseRange_ratToC z
      rw [mem_closure_iff_seq_limit] at hmem
      obtain ⟨y, hy_mem, hy_lim⟩ := hmem
      choose q hq using hy_mem
      exact ⟨q, by simpa [hq] using hy_lim⟩
    choose qa hqa using fun j : Fin N ↦ hseq (a j)
    choose qb hqb using fun i : Fin N ↦ hseq (b i)
    have hL : Tendsto (fun m ↦ ‖∑ j : Fin N, ∑ i : Fin N,
        conj (ratToC (qa j m)) * ratToC (qb i m) * c i.1 j.1‖) atTop
        (𝓝 ‖∑ j : Fin N, ∑ i : Fin N, conj (a j) * b i * c i.1 j.1‖) := by
      refine Tendsto.norm (tendsto_finset_sum_aux Finset.univ fun j _ ↦
        tendsto_finset_sum_aux Finset.univ fun i _ ↦ ?_)
      exact (((Complex.continuous_conj.tendsto _).comp (hqa j)).mul (hqb i)).mul tendsto_const_nhds
    have hR : Tendsto (fun m ↦ ‖∑ j : Fin N, ratToC (qa j m) • gsVec e j.1 x‖ *
        ‖∑ i : Fin N, ratToC (qb i m) • gsVec e i.1 x‖) atTop
        (𝓝 (‖∑ j : Fin N, a j • gsVec e j.1 x‖ * ‖∑ i : Fin N, b i • gsVec e i.1 x‖)) := by
      refine (Tendsto.norm (tendsto_finset_sum_aux Finset.univ fun j _ ↦
        (hqa j).smul tendsto_const_nhds)).mul
        (Tendsto.norm (tendsto_finset_sum_aux Finset.univ fun i _ ↦
          (hqb i).smul tendsto_const_nhds))
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun m ↦
      hbd N (fun j ↦ qa j m) (fun i ↦ qb i m))
  -- Step 2: `c i j = 0` whenever `x ∉ gsSupport e i` or `x ∉ gsSupport e j`.
  have hc_zero_left {i j : ℕ} (hi : x ∉ gsSupport e i) : c i j = 0 := by
    let N := max i j + 1
    let a : Fin N → ℂ := fun k ↦ if k.1 = j then 1 else 0
    let b : Fin N → ℂ := fun k ↦ if k.1 = i then 1 else 0
    have h := hbdC N a b
    have hsumL : ∑ k : Fin N, ∑ l : Fin N, conj (a k) * b l * c l.1 k.1 = c i j := by
      rw [Finset.sum_eq_single ⟨j, by omega⟩, Finset.sum_eq_single ⟨i, by omega⟩]
      · simp [a, b]
      · intro l _ hl; have hne : l.1 ≠ i := fun heq ↦ hl (Fin.ext heq); simp [b, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro k _ hk; have hne : k.1 ≠ j := fun heq ↦ hk (Fin.ext heq); simp [a, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hsumB : ∑ l : Fin N, b l • gsVec e l.1 x = 0 := by
      rw [Finset.sum_eq_single ⟨i, by omega⟩]
      · simp [b, gsVec_eq_zero_of_not_mem hi]
      · intro l _ hl; have hne : l.1 ≠ i := fun heq ↦ hl (Fin.ext heq); simp [b, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsumL, hsumB, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  have hc_zero_right {i j : ℕ} (hj : x ∉ gsSupport e j) : c i j = 0 := by
    let N := max i j + 1
    let a : Fin N → ℂ := fun k ↦ if k.1 = j then 1 else 0
    let b : Fin N → ℂ := fun k ↦ if k.1 = i then 1 else 0
    have h := hbdC N a b
    have hsumL : ∑ k : Fin N, ∑ l : Fin N, conj (a k) * b l * c l.1 k.1 = c i j := by
      rw [Finset.sum_eq_single ⟨j, by omega⟩, Finset.sum_eq_single ⟨i, by omega⟩]
      · simp [a, b]
      · intro l _ hl; have hne : l.1 ≠ i := fun heq ↦ hl (Fin.ext heq); simp [b, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro k _ hk; have hne : k.1 ≠ j := fun heq ↦ hk (Fin.ext heq); simp [a, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hsumA : ∑ k : Fin N, a k • gsVec e k.1 x = 0 := by
      rw [Finset.sum_eq_single ⟨j, by omega⟩]
      · simp [a, gsVec_eq_zero_of_not_mem hj]
      · intro k _ hk; have hne : k.1 ≠ j := fun heq ↦ hk (Fin.ext heq); simp [a, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsumL, hsumA, norm_zero, zero_mul] at h
    exact norm_le_zero_iff.mp h
  -- Step 3: construct a linear contraction `S₀ : D →L[ℂ] H x` on `D = span (range (gsVec · x))`.
  let D : Submodule ℂ (H x) := Submodule.span ℂ (Set.range fun i : ℕ ↦ gsVec e i x)
  have hD_fin (v : D) : ∃ K : ℕ, (∀ i ≥ K, ⟪gsVec e i x, v.1⟫_ℂ = 0) ∧
      v.1 = ∑ i ∈ Finset.range K, ⟪gsVec e i x, v.1⟫_ℂ • gsVec e i x := by
    obtain ⟨f, hf⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp v.2
    let K := f.support.sup id + 1
    have hinner (i : ℕ) : ⟪gsVec e i x, v.1⟫_ℂ = if x ∈ gsSupport e i then f i else 0 := by
      rw [← hf, Finsupp.sum, inner_sum]
      by_cases hi : i ∈ f.support
      · rw [Finset.sum_eq_single i]
        · rw [inner_smul_right]
          by_cases hmem : x ∈ gsSupport e i
          · simp [hmem, norm_gsVec_of_mem hmem]
          · simp [hmem, gsVec_eq_zero_of_not_mem hmem]
        · intro k _ hki
          rw [inner_smul_right, gsVec_orthogonal (Ne.symm hki), mul_zero]
        · intro hnot; exact absurd hi hnot
      · have hfi : f i = 0 := Finsupp.notMem_support_iff.mp hi
        simp only [hfi, ite_self]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
        rw [inner_smul_right, gsVec_orthogonal (Ne.symm hki), mul_zero]
    refine ⟨K, fun i hi ↦ ?_, ?_⟩
    · rw [hinner]
      have hnot : i ∉ f.support := fun hmem ↦ by
        have hle := Finset.le_sup (f := id) hmem
        simp only [id_eq] at hle; omega
      simp [Finsupp.notMem_support_iff.mp hnot]
    · conv_lhs => rw [← hf, Finsupp.sum]
      have hsub : f.support ⊆ Finset.range K := fun k hk ↦ by
        rw [Finset.mem_range]
        have hle := Finset.le_sup (f := id) hk
        simp only [id_eq] at hle; omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hinner]
        by_cases hk : x ∈ gsSupport e k
        · simp [hk]
        · simp [hk, gsVec_eq_zero_of_not_mem hk]
      · intro k _ hk
        rw [hinner]
        simp [Finsupp.notMem_support_iff.mp hk]
  let coord (v : D) (j : ℕ) : ℂ := ∑' i : ℕ, ⟪gsVec e i x, v.1⟫_ℂ * c i j
  have hcoord_eq (v : D) {K : ℕ} (hK : ∀ i ≥ K, ⟪gsVec e i x, v.1⟫_ℂ = 0) (j : ℕ) :
      coord v j = ∑ i ∈ Finset.range K, ⟪gsVec e i x, v.1⟫_ℂ * c i j := by
    refine tsum_eq_sum fun i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [hK i hi, zero_mul]
  have hcoord_zero (v : D) {j : ℕ} (hj : x ∉ gsSupport e j) : coord v j = 0 := by
    obtain ⟨K, hK, _⟩ := hD_fin v
    rw [hcoord_eq v hK j]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hc_zero_right hj, mul_zero]
  have hcoord_sum_le (v : D) (M : ℕ) :
      ∑ j ∈ Finset.range M, ‖coord v j‖ ^ 2 ≤ ‖v.1‖ ^ 2 := by
    obtain ⟨K, hK, hv_eq⟩ := hD_fin v
    let N := max M K
    let a : Fin N → ℂ := fun j ↦ if j.1 < M then coord v j.1 else 0
    let b : Fin N → ℂ := fun i ↦ if i.1 < K then ⟪gsVec e i.1 x, v.1⟫_ℂ else 0
    have hL : (∑ j : Fin N, ∑ i : Fin N, conj (a j) * b i * c i.1 j.1) =
        ((∑ j ∈ Finset.range M, ‖coord v j‖ ^ 2 : ℝ) : ℂ) := by
      have hinner_j (j : Fin N) :
          ∑ i : Fin N, conj (a j) * b i * c i.1 j.1 =
            if j.1 < M then ((‖coord v j.1‖ ^ 2 : ℝ) : ℂ) else 0 := by
        by_cases hj : j.1 < M
        · simp only [hj, ite_true, a, mul_assoc, ← Finset.mul_sum]
          have hsum_b : ∑ i : Fin N, b i * c i.1 j.1 = coord v j.1 := by
            rw [hcoord_eq v hK j.1, ← Finset.sum_filter_of_ne (p := fun i : Fin N ↦ i.1 < K)]
            · refine Finset.sum_nbij (fun i ↦ i.1)
                (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) (le_max_right M K)⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
                (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2, b])
            · intro i _ hne
              by_contra hnot
              exact hne (by simp [b, hnot])
          rw [hsum_b, Complex.conj_mul', Complex.ofReal_pow]
        · simp only [hj, ite_false]
          exact Finset.sum_eq_zero fun i _ ↦ by simp [a, hj]
      simp_rw [hinner_j, Complex.ofReal_sum]
      rw [← Finset.sum_filter_of_ne (p := fun j : Fin N ↦ j.1 < M)]
      · refine Finset.sum_nbij (fun j ↦ j.1)
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) (le_max_left M K)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
          (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2])
      · intro j _ hne
        by_contra hnot
        exact hne (by simp [hnot])
    have hnormB : ‖∑ i : Fin N, b i • gsVec e i.1 x‖ = ‖v.1‖ := by
      congr 1
      rw [hv_eq, ← Finset.sum_filter_of_ne (p := fun i : Fin N ↦ i.1 < K)]
      · refine Finset.sum_nbij (fun i ↦ i.1)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) (le_max_right M K)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
          (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2, b])
      · intro i _ hne
        by_contra hnot
        exact hne (by simp [b, hnot])
    have hnormA : ‖∑ j : Fin N, a j • gsVec e j.1 x‖ =
        Real.sqrt (∑ j ∈ Finset.range M, ‖coord v j‖ ^ 2) := by
      have hsumA : ∑ j : Fin N, a j • gsVec e j.1 x =
          ∑ j ∈ Finset.range M, coord v j • gsVec e j x := by
        rw [← Finset.sum_filter_of_ne (p := fun j : Fin N ↦ j.1 < M)]
        · refine Finset.sum_nbij (fun j ↦ j.1)
            (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) (le_max_left M K)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
            (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2, a])
        · intro j _ hne
          by_contra hnot
          exact hne (by simp [a, hnot])
      rw [hsumA, ← Real.sqrt_sq (norm_nonneg _), norm_sq_finset_sum_gsVec]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : x ∈ gsSupport e j
      · rw [Set.indicator_of_mem hj]
      · rw [Set.indicator_of_notMem hj, hcoord_zero v hj, norm_zero, zero_pow two_ne_zero]
    have hmain := hbdC N a b
    rw [hL, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      hnormA, hnormB] at hmain
    set Ssum := ∑ j ∈ Finset.range M, ‖coord v j‖ ^ 2
    have hS_nn : 0 ≤ Ssum := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hS0 : Ssum = 0
    · rw [hS0]; positivity
    · have hS_pos : 0 < Ssum := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      have hsq : Real.sqrt Ssum ≤ ‖v.1‖ := by
        have h1 : Real.sqrt Ssum * Real.sqrt Ssum ≤ Real.sqrt Ssum * ‖v.1‖ := by
          rwa [Real.mul_self_sqrt hS_nn]
        exact le_of_mul_le_mul_left h1 (Real.sqrt_pos.mpr hS_pos)
      calc Ssum = (Real.sqrt Ssum) ^ 2 := (Real.sq_sqrt hS_nn).symm
        _ ≤ ‖v.1‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
  have hcoord_mem (v : D) : Memℓp (coord v) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat]
    refine summable_of_sum_range_le (fun _ ↦ by positivity) (c := ‖v.1‖ ^ 2) fun M ↦ ?_
    simpa using hcoord_sum_le v M
  let toFiber (v : D) : FiberSpace.{w, v} (gsSupport e) x :=
    FiberSpace.ofLp ⟨coord v, hcoord_mem v⟩ fun j hj ↦ hcoord_zero v hj
  have htoFiber_norm (v : D) : ‖toFiber v‖ ≤ ‖v.1‖ := by
    rw [FiberSpace.norm_def, FiberSpace.val_ofLp,
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    have htsum : ∑' j : ℕ, ‖coord v j‖ ^ (2 : ℝ) ≤ ‖v.1‖ ^ 2 :=
      Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun M ↦ by simpa using hcoord_sum_le v M
    calc (∑' j : ℕ, ‖coord v j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ≥0∞).toReal)
        ≤ (‖v.1‖ ^ 2) ^ (1 / (2 : ℝ)) := by
          simpa using Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) htsum (by positivity)
      _ = ‖v.1‖ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  let S₀ : D →L[ℂ] H x :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ (fiberEquiv he x).symm (toFiber v)
        map_add' := fun u v ↦ by
          rw [← map_add]
          congr 1
          refine FiberSpace.ext (lp.ext (funext fun j ↦ ?_))
          obtain ⟨Ku, hKu, _⟩ := hD_fin u
          obtain ⟨Kv, hKv, _⟩ := hD_fin v
          let K := max Ku Kv
          have hKu' : ∀ i ≥ K, ⟪gsVec e i x, u.1⟫_ℂ = 0 := fun i hi ↦
            hKu i (le_trans (le_max_left _ _) hi)
          have hKv' : ∀ i ≥ K, ⟪gsVec e i x, v.1⟫_ℂ = 0 := fun i hi ↦
            hKv i (le_trans (le_max_right _ _) hi)
          have hKuv : ∀ i ≥ K, ⟪gsVec e i x, (u + v).1⟫_ℂ = 0 := fun i hi ↦ by
            simp [inner_add_right, hKu' i hi, hKv' i hi]
          change coord (u + v) j = coord u j + coord v j
          rw [hcoord_eq (u + v) hKuv j, hcoord_eq u hKu' j, hcoord_eq v hKv' j,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change ⟪gsVec e i x, u.1 + v.1⟫_ℂ * c i j = _
          rw [inner_add_right, add_mul]
        map_smul' := fun r v ↦ by
          rw [← map_smul]
          congr 1
          refine FiberSpace.ext (lp.ext (funext fun j ↦ ?_))
          obtain ⟨Kv, hKv, _⟩ := hD_fin v
          have hKrv : ∀ i ≥ Kv, ⟪gsVec e i x, (r • v).1⟫_ℂ = 0 := fun i hi ↦ by
            change ⟪gsVec e i x, r • v.1⟫_ℂ = 0
            rw [inner_smul_right, hKv i hi, mul_zero]
          change coord (r • v) j = r * coord v j
          rw [hcoord_eq (r • v) hKrv j, hcoord_eq v hKv j, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change ⟪gsVec e i x, r • v.1⟫_ℂ * c i j = _
          rw [inner_smul_right, mul_assoc] }
      1
      (fun v ↦ by
        rw [one_mul]
        change ‖(fiberEquiv he x).symm (toFiber v)‖ ≤ ‖v.1‖
        rw [LinearIsometryEquiv.norm_map]
        exact htoFiber_norm v)
  -- Step 4: extend `S₀` from dense `D` to `S : H x →L[ℂ] H x`.
  have hD_dense : Dense (D : Set (H x)) := by
    rw [Metric.dense_iff]
    intro v r hr
    have hsum := (gsHilbertBasis he x).hasSum_repr v
    obtain ⟨s, hs⟩ := (hsum.eventually (Metric.ball_mem_nhds v hr)).exists
    refine ⟨∑ k ∈ s, (gsHilbertBasis he x).repr v k • gsHilbertBasis he x k, ⟨hs, ?_⟩⟩
    refine Submodule.sum_mem D fun k _ ↦ Submodule.smul_mem D _ ?_
    rw [gsHilbertBasis_apply]
    exact Submodule.subset_span ⟨k.1, rfl⟩
  have hD_dr : DenseRange (D.subtypeL : D → H x) := by
    change Dense (Set.range (Subtype.val : D → H x))
    rw [Subtype.range_coe]
    exact hD_dense
  have hD_ui : IsUniformInducing (D.subtypeL : D → H x) :=
    Isometry.isUniformInducing (f := (D.subtypeL : D → H x)) fun _ _ ↦ rfl
  let S : H x →L[ℂ] H x := S₀.extend D.subtypeL
  have hS_ext (v : D) : S v.1 = S₀ v := ContinuousLinearMap.extend_eq S₀ hD_dr hD_ui v
  have hS_norm : ‖S‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound S zero_le_one fun v ↦ ?_
    rw [one_mul]
    have hcl : IsClosed {w : H x | ‖S w‖ ≤ ‖w‖} :=
      isClosed_le (continuous_norm.comp S.continuous) continuous_norm
    refine hD_dr.induction_on v hcl fun u ↦ ?_
    change ‖S u.1‖ ≤ ‖u.1‖
    rw [hS_ext u]
    exact (LinearIsometryEquiv.norm_map (fiberEquiv he x).symm (toFiber u)).le.trans
      (htoFiber_norm u)
  refine ⟨S, hS_norm, fun i j ↦ ?_⟩
  let vi : D := ⟨gsVec e i x, Submodule.subset_span ⟨i, rfl⟩⟩
  change ⟪gsVec e j x, S vi.1⟫_ℂ = c i j
  rw [hS_ext vi]
  change ⟪gsVec e j x, (fiberEquiv he x).symm (toFiber vi)⟫_ℂ = c i j
  rw [← (fiberEquiv he x).inner_map_map, fiberEquiv_gsVec,
    LinearIsometryEquiv.apply_symm_apply, inner_fiberBasis_left]
  change coord vi j = c i j
  have hK : ∀ k ≥ i + 1, ⟪gsVec e k x, vi.1⟫_ℂ = 0 := fun k hk ↦
    gsVec_orthogonal (by omega) x
  rw [hcoord_eq vi hK j, Finset.sum_eq_single i]
  · by_cases hi : x ∈ gsSupport e i
    · rw [inner_gsVec_self_of_mem hi, one_mul]
    · rw [gsVec_eq_zero_of_not_mem hi, inner_zero_left, zero_mul, hc_zero_left hi]
  · intro k _ hki; rw [gsVec_orthogonal hki, zero_mul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hnot

end FiberContraction

end PlancherelColumns
end TopologicalGroup
end PaperLib
