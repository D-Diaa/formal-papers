module

public import PaperLib.Geometry.Lorentzian.ContinuousMetric
public import PaperLib.Geometry.Lorentzian.LipschitzCausal
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Causal and Timelike Curves and Cones for Continuous Lorentzian Metrics

Locally Lipschitz future/past causal curves, uniformly timelike curves, almost-everywhere
timelike curves, piecewise `C¹` timelike curves, their closure under restriction, congruence,
concatenation, affine reparametrization, and time reversal, together with causal, timelike,
almost-everywhere timelike, and piecewise `C¹` timelike future/past sets.

## Main declarations

* `Lorentzian.IsC0FutureCausalCurveOn`, `Lorentzian.IsC0PastCausalCurveOn`,
  `Lorentzian.IsC0FutureTimelikeCurveOn`, `Lorentzian.IsC0PastTimelikeCurveOn`,
  `Lorentzian.IsC0FutureAETimelikeCurveOn`, `Lorentzian.IsC0PiecewiseC1TimelikeCurveOn`.
* `Lorentzian.IsC0PiecewiseC1TimelikeCurveOn.isC0FutureTimelikeCurveOn`,
  `Lorentzian.IsC0FutureTimelikeCurveOn.isC0FutureAETimelikeCurveOn`,
  `Lorentzian.IsC0FutureAETimelikeCurveOn.isC0FutureCausalCurveOn`,
  `Lorentzian.isC0FutureCausalCurveOn_of_smooth_lip`,
  `Lorentzian.isC0FutureCausalCurveOn_of_smooth`.
* `Lorentzian.c0CausalFuture`, `Lorentzian.c0CausalPast`, `Lorentzian.c0TimelikeFuture`,
  `Lorentzian.c0TimelikePast`, `Lorentzian.c0AETimelikeFuture`,
  `Lorentzian.c0PiecewiseC1TimelikeFuture`, transitivity and subset relations, time-reversal
  dualities, and `Lorentzian.minkowski2_mem_c0TimelikeFuture`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff Manifold NNReal

namespace Lorentzian

section ConcatAux

variable {M : Type*}

private theorem exists_concat_of_reparam {P : (ℝ → M) → ℝ → ℝ → Prop}
    (hreparam : ∀ {γ a b u v}, P γ a b → u < v →
      ∃ α : ℝ → M, P α u v ∧ α u = γ a ∧ α v = γ b)
    (hcongr : ∀ {γ δ a b}, P γ a b → EqOn δ γ (Icc a b) → P δ a b)
    (htrans : ∀ {γ a b c}, P γ a b → P γ b c → P γ a c)
    {γ₁ γ₂ : ℝ → M} {a₁ b₁ a₂ b₂ : ℝ} (h₁ : P γ₁ a₁ b₁) (h₂ : P γ₂ a₂ b₂)
    (hjoin : γ₁ b₁ = γ₂ a₂) :
    ∃ γ : ℝ → M, P γ 0 2 ∧ γ 0 = γ₁ a₁ ∧ γ 1 = γ₁ b₁ ∧ γ 2 = γ₂ b₂ := by
  obtain ⟨α₁, h₁', h₁0, h₁1⟩ := hreparam h₁ (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨α₂, h₂', h₂1, h₂2⟩ := hreparam h₂ (one_lt_two : (1 : ℝ) < 2)
  let γ : ℝ → M := fun t ↦ if t ≤ 1 then α₁ t else α₂ t
  have heq₁ : EqOn γ α₁ (Icc 0 1) := fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
  have heq₂ : EqOn γ α₂ (Icc 1 2) := fun t ht ↦ by
    dsimp only [γ]; split_ifs with hle
    · have ht1 : t = 1 := le_antisymm hle ht.1
      subst ht1; exact h₁1.trans (hjoin.trans h₂1.symm)
    · rfl
  refine ⟨γ, htrans (hcongr h₁' heq₁) (hcongr h₂' heq₂), ?_, ?_, ?_⟩
  · simpa only [γ, zero_le_one, ↓reduceIte] using h₁0
  · simpa only [γ, le_refl, ↓reduceIte] using h₁1
  · have h2 : ¬ ((2 : ℝ) ≤ 1) := by norm_num
    simpa only [γ, h2, ↓reduceIte] using h₂2

private theorem reparamIcc_of_comp_pos_affine {P : (ℝ → M) → ℝ → ℝ → Prop}
    (haff : ∀ {γ a' b' c d}, 0 < c → P γ (c * a' + d) (c * b' + d) →
      P (fun t ↦ γ (c * t + d)) a' b')
    {γ : ℝ → M} {a b u v : ℝ} (hab : a < b) (huv : u < v) (h : P γ a b) :
    let c : ℝ := (b - a) / (v - u)
    let d : ℝ := a - c * u
    P (fun t ↦ γ (c * t + d)) u v ∧ γ (c * u + d) = γ a ∧ γ (c * v + d) = γ b := by
  set c : ℝ := (b - a) / (v - u); set d : ℝ := a - c * u
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hu_eq : c * u + d = a := by dsimp only [d]; ring
  have hv_eq : c * v + d = b := by dsimp only [c, d]; field_simp [hvu.ne']; ring
  exact ⟨haff (div_pos (sub_pos.mpr hab) hvu) (by rwa [hu_eq, hv_eq]),
    congrArg γ hu_eq, congrArg γ hv_eq⟩

end ConcatAux

section CausalCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContinuousNondegenerateMetric I M}

/-! ### 1. Locally Lipschitz Causal and Timelike Curve Classes -/

/-- A locally Lipschitz **future-pointing causal curve** on `[a, b]` for `g` and `τ_or`. -/
def IsC0FutureCausalCurveOn (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) : Prop :=
  a < b ∧ TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b) ∧
    ∀ᵐ t ∂(volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
        IsC0FutureCausalVector τ_or (γ t) (TauCeti.Manifold.curveVelocity I γ t)

/-- A locally Lipschitz **past-pointing causal curve** on `[a, b]` for `g` and `τ_or`. -/
def IsC0PastCausalCurveOn (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) : Prop :=
  a < b ∧ TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b) ∧
    ∀ᵐ t ∂(volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
        IsC0PastCausalVector τ_or (γ t) (TauCeti.Manifold.curveVelocity I γ t)

/-- A locally Lipschitz **uniformly future-pointing timelike curve** on `[a, b]`: a future-pointing
causal curve with `g (γ t) (γ' t) (γ' t) < -ε` a.e. for some `ε > 0`. -/
def IsC0FutureTimelikeCurveOn (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) : Prop :=
  IsC0FutureCausalCurveOn τ_or γ a b ∧
    ∃ ε > 0, ∀ᵐ t ∂(volume.restrict (Icc a b)),
      g (γ t) (TauCeti.Manifold.curveVelocity I γ t) (TauCeti.Manifold.curveVelocity I γ t) < -ε

/-- A locally Lipschitz **uniformly past-pointing timelike curve** on `[a, b]`. -/
def IsC0PastTimelikeCurveOn (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) : Prop :=
  IsC0FutureTimelikeCurveOn τ_or.neg γ a b

/-- A locally Lipschitz **almost-everywhere future-pointing timelike curve** on `[a, b]`. -/
def IsC0FutureAETimelikeCurveOn (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) : Prop :=
  IsC0FutureCausalCurveOn τ_or γ a b ∧
    ∀ᵐ t ∂(volume.restrict (Icc a b)),
      g (γ t) (TauCeti.Manifold.curveVelocity I γ t) (TauCeti.Manifold.curveVelocity I γ t) < 0

/-- A **piecewise `C¹` future-pointing timelike curve** on `[a, b]` for `g` and `τ_or`. -/
def IsC0PiecewiseC1TimelikeCurveOn (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ∃ (k : ℕ) (p : Fin (k + 2) → ℝ),
    p 0 = a ∧ p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
      (∀ i : Fin (k + 1), ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc (p i.castSucc) (p i.succ))) ∧
      ∀ i : Fin (k + 1), ∀ t ∈ Icc (p i.castSucc) (p i.succ),
        IsC0FutureTimelikeVector τ_or (γ t)
          (TauCeti.Manifold.curveVelocityWithin I γ (Icc (p i.castSucc) (p i.succ)) t)

theorem isC0FutureCausalCurveOn_def (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) :
    IsC0FutureCausalCurveOn τ_or γ a b ↔
      a < b ∧ TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b) ∧
        ∀ᵐ t ∂(volume.restrict (Icc a b)),
          MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
            IsC0FutureCausalVector τ_or (γ t) (TauCeti.Manifold.curveVelocity I γ t) := Iff.rfl

@[simp, grind =]
theorem isC0FutureCausalCurveOn_iff (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) :
    IsC0FutureCausalCurveOn τ_or γ a b ↔
      a < b ∧ TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b) ∧
        ∀ᵐ t ∂(volume.restrict (Icc a b)),
          MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
            IsC0FutureCausalVector τ_or (γ t) (TauCeti.Manifold.curveVelocity I γ t) := Iff.rfl

theorem isC0PastCausalCurveOn_def (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) :
    IsC0PastCausalCurveOn τ_or γ a b ↔
      a < b ∧ TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b) ∧
        ∀ᵐ t ∂(volume.restrict (Icc a b)),
          MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
            IsC0PastCausalVector τ_or (γ t) (TauCeti.Manifold.curveVelocity I γ t) := Iff.rfl

theorem isC0PastCausalCurveOn_iff_neg (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) :
    IsC0PastCausalCurveOn τ_or γ a b ↔ IsC0FutureCausalCurveOn τ_or.neg γ a b := by
  simp only [IsC0PastCausalCurveOn, IsC0FutureCausalCurveOn,
    isC0PastCausalVector_iff_neg_orientation]

theorem isC0FutureTimelikeCurveOn_def (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) :
    IsC0FutureTimelikeCurveOn τ_or γ a b ↔
      IsC0FutureCausalCurveOn τ_or γ a b ∧ ∃ ε > 0, ∀ᵐ t ∂(volume.restrict (Icc a b)),
        g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
          (TauCeti.Manifold.curveVelocity I γ t) < -ε := Iff.rfl

@[simp, grind =]
theorem isC0FutureTimelikeCurveOn_iff (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) :
    IsC0FutureTimelikeCurveOn τ_or γ a b ↔
      IsC0FutureCausalCurveOn τ_or γ a b ∧ ∃ ε > 0, ∀ᵐ t ∂(volume.restrict (Icc a b)),
        g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
          (TauCeti.Manifold.curveVelocity I γ t) < -ε := Iff.rfl

theorem isC0PastTimelikeCurveOn_def (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) :
    IsC0PastTimelikeCurveOn τ_or γ a b ↔ IsC0FutureTimelikeCurveOn τ_or.neg γ a b := Iff.rfl

theorem isC0PastTimelikeCurveOn_iff (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) :
    IsC0PastTimelikeCurveOn τ_or γ a b ↔ IsC0FutureTimelikeCurveOn τ_or.neg γ a b := Iff.rfl

theorem isC0FutureAETimelikeCurveOn_def (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) :
    IsC0FutureAETimelikeCurveOn τ_or γ a b ↔
      IsC0FutureCausalCurveOn τ_or γ a b ∧ ∀ᵐ t ∂(volume.restrict (Icc a b)),
        g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
          (TauCeti.Manifold.curveVelocity I γ t) < 0 := Iff.rfl

@[simp, grind =]
theorem isC0FutureAETimelikeCurveOn_iff (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) :
    IsC0FutureAETimelikeCurveOn τ_or γ a b ↔
      IsC0FutureCausalCurveOn τ_or γ a b ∧ ∀ᵐ t ∂(volume.restrict (Icc a b)),
        g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
          (TauCeti.Manifold.curveVelocity I γ t) < 0 := Iff.rfl

theorem isC0PiecewiseC1TimelikeCurveOn_def (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) :
    IsC0PiecewiseC1TimelikeCurveOn τ_or γ a b ↔
      ∃ (k : ℕ) (p : Fin (k + 2) → ℝ),
        p 0 = a ∧ p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
          (∀ i : Fin (k + 1), ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc (p i.castSucc) (p i.succ))) ∧
          ∀ i : Fin (k + 1), ∀ t ∈ Icc (p i.castSucc) (p i.succ),
            IsC0FutureTimelikeVector τ_or (γ t)
              (TauCeti.Manifold.curveVelocityWithin I γ
                (Icc (p i.castSucc) (p i.succ)) t) := Iff.rfl

@[simp, grind =]
theorem isC0PiecewiseC1TimelikeCurveOn_iff (τ_or : C1TimeOrientation g) (γ : ℝ → M) (a b : ℝ) :
    IsC0PiecewiseC1TimelikeCurveOn τ_or γ a b ↔
      ∃ (k : ℕ) (p : Fin (k + 2) → ℝ),
        p 0 = a ∧ p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
          (∀ i : Fin (k + 1), ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc (p i.castSucc) (p i.succ))) ∧
          ∀ i : Fin (k + 1), ∀ t ∈ Icc (p i.castSucc) (p i.succ),
            IsC0FutureTimelikeVector τ_or (γ t)
              (TauCeti.Manifold.curveVelocityWithin I γ
                (Icc (p i.castSucc) (p i.succ)) t) := Iff.rfl

theorem IsC0FutureTimelikeCurveOn.isC0FutureCausalCurveOn {τ_or : C1TimeOrientation g}
    {γ : ℝ → M} {a b : ℝ} (h : IsC0FutureTimelikeCurveOn τ_or γ a b) :
    IsC0FutureCausalCurveOn τ_or γ a b := h.1

theorem IsC0FutureTimelikeCurveOn.isC0FutureAETimelikeCurveOn {τ_or : C1TimeOrientation g}
    {γ : ℝ → M} {a b : ℝ} (h : IsC0FutureTimelikeCurveOn τ_or γ a b) :
    IsC0FutureAETimelikeCurveOn τ_or γ a b :=
  let ⟨hfc, _, hε, htl⟩ := h
  ⟨hfc, htl.mono fun _ ht ↦ lt_trans ht (neg_lt_zero.mpr hε)⟩

theorem IsC0FutureAETimelikeCurveOn.isC0FutureCausalCurveOn {τ_or : C1TimeOrientation g}
    {γ : ℝ → M} {a b : ℝ} (h : IsC0FutureAETimelikeCurveOn τ_or γ a b) :
    IsC0FutureCausalCurveOn τ_or γ a b := h.1

omit [IsManifold I ∞ M] in
private theorem ae_curveVelocity_congr_c0 {γ δ : ℝ → M} {a b : ℝ}
    {P : ∀ x : M, TangentSpace I x → Prop} (he : EqOn δ γ (Icc a b))
    (h : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ P (γ t) (TauCeti.Manifold.curveVelocity I γ t)) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I δ t ∧ P (δ t) (TauCeti.Manifold.curveVelocity I δ t) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) h,
    ae_restrict_mem measurableSet_Ioo] with t ⟨hmd, hP⟩ ht
  have hnhds : δ =ᶠ[𝓝 t] γ := eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) he
  have hvel : HEq (TauCeti.Manifold.curveVelocity I δ t)
      (TauCeti.Manifold.curveVelocity I γ t) := by
    rw [← TauCeti.Manifold.curveVelocityWithin_univ, ← TauCeti.Manifold.curveVelocityWithin_univ,
      ← TauCeti.Manifold.curveVelocityLiftWithin_snd,
      ← TauCeti.Manifold.curveVelocityLiftWithin_snd,
      (hnhds.filter_mono nhdsWithin_le_nhds).curveVelocityLiftWithin_eq
        (he (Ioo_subset_Icc_self ht))]
    rfl
  have hsub : ∀ {x y : M} (_ : x = y) {v : TangentSpace I x} {w : TangentSpace I y},
      HEq v w → P y w → P x v := by rintro _ _ rfl _ _ hv hw; rwa [eq_of_heq hv]
  exact ⟨hmd.congr_of_eventuallyEq hnhds, hsub (he (Ioo_subset_Icc_self ht)) hvel hP⟩

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
private theorem quasiMeasurePreserving_affine_volume {c d : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun t : ℝ ↦ c * t + d) volume volume := by
  have hmul : QuasiMeasurePreserving (fun t : ℝ ↦ c * t) volume volume :=
    ⟨(measurable_const_mul c).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
      rw [Measure.map_apply (measurable_const_mul c) hs, Real.volume_preimage_mul_left hc, h0,
        mul_zero]⟩
  simpa only [Function.comp_def] using
    (measurePreserving_add_right volume d).quasiMeasurePreserving.comp hmul

omit [IsManifold I ∞ M] in
private theorem ae_curveVelocity_affine {γ : ℝ → M} {a b c d : ℝ} {s' : Set ℝ}
    (P : ∀ x : M, TangentSpace I x → Prop) (hc : c ≠ 0) (hs' : MeasurableSet s')
    (hmaps : MapsTo (fun t : ℝ ↦ c * t + d) s' (Icc a b))
    (h : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ P (γ t) (TauCeti.Manifold.curveVelocity I γ t)) :
    ∀ᵐ t ∂(volume.restrict s'),
      MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ γ (c * s + d)) t ∧
        TauCeti.Manifold.curveVelocity I (fun s ↦ γ (c * s + d)) t =
          c • TauCeti.Manifold.curveVelocity I γ (c * t + d) ∧
        P (γ (c * t + d)) (TauCeti.Manifold.curveVelocity I γ (c * t + d)) := by
  let φ : ℝ → ℝ := fun t ↦ c * t + d
  have hφ_cd : ContDiff ℝ 1 φ := (contDiff_const.mul contDiff_id).add contDiff_const
  have hφ_deriv : ∀ t, HasDerivAt φ c t := fun t ↦ by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul c).add_const d
  rw [ae_restrict_iff' hs']
  filter_upwards [(quasiMeasurePreserving_affine_volume hc).ae
    ((ae_restrict_iff' measurableSet_Icc).mp h)] with t ht hmem
  obtain ⟨hmd, hP⟩ := ht (hmaps hmem)
  exact ⟨hmd.comp t (hφ_cd.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero),
    TauCeti.Manifold.curveVelocity_comp (hφ_deriv t) hmd, hP⟩

private theorem ae_metric_sq_lt_congr {γ δ : ℝ → M} {a b r : ℝ} (he : EqOn δ γ (Icc a b))
    (hmd : ∀ᵐ t ∂(volume.restrict (Icc a b)), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hlt : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      g (γ t) (TauCeti.Manifold.curveVelocity I γ t) (TauCeti.Manifold.curveVelocity I γ t) < r) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)),
      g (δ t) (TauCeti.Manifold.curveVelocity I δ t) (TauCeti.Manifold.curveVelocity I δ t) < r :=
  (ae_curveVelocity_congr_c0 (P := fun x v ↦ g x v v < r) he
    (hmd.and hlt)).mono fun _ h ↦ h.2

private theorem ae_metric_sq_lt_affine {γ : ℝ → M} {a' b' c d r : ℝ} (hc : c ≠ 0)
    (hmaps : MapsTo (fun t : ℝ ↦ c * t + d) (Icc a' b') (Icc (c * a' + d) (c * b' + d)))
    (hmd : ∀ᵐ t ∂(volume.restrict (Icc (c * a' + d) (c * b' + d))), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hlt : ∀ᵐ t ∂(volume.restrict (Icc (c * a' + d) (c * b' + d))),
      g (γ t) (TauCeti.Manifold.curveVelocity I γ t) (TauCeti.Manifold.curveVelocity I γ t) < r) :
    ∀ᵐ t ∂(volume.restrict (Icc a' b')),
      g (γ (c * t + d)) (TauCeti.Manifold.curveVelocity I (fun s ↦ γ (c * s + d)) t)
        (TauCeti.Manifold.curveVelocity I (fun s ↦ γ (c * s + d)) t) < c ^ 2 * r := by
  filter_upwards [ae_curveVelocity_affine (fun x v ↦ g x v v < r) hc measurableSet_Icc hmaps
    (hmd.and hlt)] with _ ⟨_, hv, hP⟩
  rw [hv, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  nlinarith

theorem IsC0FutureCausalCurveOn.lt {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b : ℝ}
    (h : IsC0FutureCausalCurveOn τ_or γ a b) : a < b := h.1

theorem IsC0FutureCausalCurveOn.isLocalLipschitzCurveOn {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b : ℝ} (h : IsC0FutureCausalCurveOn τ_or γ a b) :
    TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b) := h.2.1

theorem IsC0FutureCausalCurveOn.continuousOn {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b : ℝ}
    (h : IsC0FutureCausalCurveOn τ_or γ a b) : ContinuousOn γ (Icc a b) := h.2.1.continuousOn

theorem IsC0FutureCausalCurveOn.mono {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b s t : ℝ}
    (h : IsC0FutureCausalCurveOn τ_or γ a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    IsC0FutureCausalCurveOn τ_or γ s t :=
  ⟨hst, h.2.1.mono (Icc_subset_Icc has htb),
    ae_mono (Measure.restrict_mono (Icc_subset_Icc has htb) le_rfl) h.2.2⟩

theorem IsC0FutureCausalCurveOn.congr {τ_or : C1TimeOrientation g} {γ δ : ℝ → M} {a b : ℝ}
    (h : IsC0FutureCausalCurveOn τ_or γ a b) (he : EqOn δ γ (Icc a b)) :
    IsC0FutureCausalCurveOn τ_or δ a b :=
  ⟨h.1, h.2.1.congr he, ae_curveVelocity_congr_c0 (P := IsC0FutureCausalVector τ_or) he h.2.2⟩

theorem IsC0FutureCausalCurveOn.trans {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b c : ℝ}
    (h₁ : IsC0FutureCausalCurveOn τ_or γ a b) (h₂ : IsC0FutureCausalCurveOn τ_or γ b c) :
    IsC0FutureCausalCurveOn τ_or γ a c :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.union_Icc h₁.1.le h₂.1.le h₂.2.1,
    by rw [← Icc_union_Icc_eq_Icc h₁.1.le h₂.1.le, ae_restrict_union_iff]; exact ⟨h₁.2.2, h₂.2.2⟩⟩

/-- Positive affine reparametrization of a locally Lipschitz future-pointing causal curve. -/
theorem IsC0FutureCausalCurveOn.comp_pos_affine {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a' b' c d : ℝ} (hc : 0 < c)
    (h : IsC0FutureCausalCurveOn τ_or γ (c * a' + d) (c * b' + d)) :
    IsC0FutureCausalCurveOn τ_or (fun t ↦ γ (c * t + d)) a' b' := by
  have ha'b' : a' < b' := lt_of_mul_lt_mul_left (by linarith [h.1]) hc.le
  have hmaps : MapsTo (fun t : ℝ ↦ c * t + d) (Icc a' b') (Icc (c * a' + d) (c * b' + d)) :=
    fun _ ht ↦ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  refine ⟨ha'b', h.2.1.comp_affine c d hmaps, ?_⟩
  filter_upwards [ae_curveVelocity_affine (IsC0FutureCausalVector τ_or) hc.ne'
    measurableSet_Icc hmaps h.2.2] with _ ⟨hmd, hv, hP⟩
  exact ⟨hmd, hv ▸ hP.smul hc⟩

theorem IsC0FutureCausalCurveOn.comp_add_const {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b c : ℝ} (h : IsC0FutureCausalCurveOn τ_or γ a b) :
    IsC0FutureCausalCurveOn τ_or (fun t ↦ γ (t + c)) (a - c) (b - c) := by
  have h' : IsC0FutureCausalCurveOn τ_or γ (1 * (a - c) + c) (1 * (b - c) + c) := by
    simpa only [one_mul, sub_add_cancel] using h
  simpa only [one_mul] using h'.comp_pos_affine one_pos

/-- Reparametrizing a locally Lipschitz future-pointing causal curve from `[a, b]` onto `[u, v]`. -/
theorem IsC0FutureCausalCurveOn.reparamIcc {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b u v : ℝ} (h : IsC0FutureCausalCurveOn τ_or γ a b) (huv : u < v) :
    let c : ℝ := (b - a) / (v - u)
    let d : ℝ := a - c * u
    IsC0FutureCausalCurveOn τ_or (fun t ↦ γ (c * t + d)) u v ∧
      γ (c * u + d) = γ a ∧ γ (c * v + d) = γ b :=
  reparamIcc_of_comp_pos_affine (fun hc h' ↦ h'.comp_pos_affine hc) h.lt huv h

/-- Concatenation of two locally Lipschitz future-pointing causal curves sharing an endpoint. -/
theorem IsC0FutureCausalCurveOn.exists_concat {τ_or : C1TimeOrientation g} {γ₁ γ₂ : ℝ → M}
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : IsC0FutureCausalCurveOn τ_or γ₁ a₁ b₁)
    (h₂ : IsC0FutureCausalCurveOn τ_or γ₂ a₂ b₂) (hjoin : γ₁ b₁ = γ₂ a₂) :
    ∃ γ : ℝ → M, IsC0FutureCausalCurveOn τ_or γ 0 2 ∧
      γ 0 = γ₁ a₁ ∧ γ 1 = γ₁ b₁ ∧ γ 2 = γ₂ b₂ :=
  exists_concat_of_reparam (fun h huv ↦ ⟨_, h.reparamIcc huv⟩) (fun h he ↦ h.congr he)
    (fun h₁ h₂ ↦ h₁.trans h₂) h₁ h₂ hjoin

/-- Time-reversal `t ↦ γ (a + b - t)` maps a locally Lipschitz future-pointing causal curve for
`τ_or` to one for `τ_or.neg`. -/
theorem IsC0FutureCausalCurveOn.reverse {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b : ℝ}
    (h : IsC0FutureCausalCurveOn τ_or γ a b) :
    IsC0FutureCausalCurveOn τ_or.neg (fun t ↦ γ (a + b - t)) a b := by
  have hmaps : MapsTo (fun t : ℝ ↦ (-1 : ℝ) * t + (a + b)) (Icc a b) (Icc a b) :=
    fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hfun : (fun t : ℝ ↦ γ (a + b - t)) = (fun t : ℝ ↦ γ ((-1 : ℝ) * t + (a + b))) := by
    ext t; congr 1; ring
  rw [hfun]; refine ⟨h.1, h.2.1.comp_affine (-1) (a + b) hmaps, ?_⟩
  filter_upwards [ae_curveVelocity_affine (IsC0FutureCausalVector τ_or)
    (by norm_num : (-1 : ℝ) ≠ 0) measurableSet_Icc hmaps h.2.2] with _ ⟨hmd, hv, hP⟩
  refine ⟨hmd, ?_⟩
  rw [hv, neg_one_smul, ← isC0PastCausalVector_iff_neg_orientation, isC0PastCausalVector_iff]
  rw [isC0FutureCausalVector_iff] at hP
  exact ⟨by simpa using hP.1, by simp only [map_neg, neg_apply]; linarith [hP.2]⟩

theorem IsC0FutureTimelikeCurveOn.lt {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b : ℝ}
    (h : IsC0FutureTimelikeCurveOn τ_or γ a b) : a < b := h.1.lt

theorem IsC0FutureTimelikeCurveOn.isLocalLipschitzCurveOn {τ_or : C1TimeOrientation g}
    {γ : ℝ → M} {a b : ℝ} (h : IsC0FutureTimelikeCurveOn τ_or γ a b) :
    TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b) := h.1.isLocalLipschitzCurveOn

theorem IsC0FutureTimelikeCurveOn.continuousOn {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b : ℝ} (h : IsC0FutureTimelikeCurveOn τ_or γ a b) : ContinuousOn γ (Icc a b) :=
  h.1.continuousOn

theorem IsC0FutureTimelikeCurveOn.mono {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b s t : ℝ}
    (h : IsC0FutureTimelikeCurveOn τ_or γ a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    IsC0FutureTimelikeCurveOn τ_or γ s t :=
  let ⟨hfc, ε, hε, htl⟩ := h
  ⟨hfc.mono has hst htb, ε, hε, ae_mono (Measure.restrict_mono (Icc_subset_Icc has htb) le_rfl) htl⟩

theorem IsC0FutureTimelikeCurveOn.congr {τ_or : C1TimeOrientation g} {γ δ : ℝ → M} {a b : ℝ}
    (h : IsC0FutureTimelikeCurveOn τ_or γ a b) (he : EqOn δ γ (Icc a b)) :
    IsC0FutureTimelikeCurveOn τ_or δ a b :=
  let ⟨hfc, ε, hε, htl⟩ := h
  ⟨hfc.congr he, ε, hε, ae_metric_sq_lt_congr he (hfc.2.2.mono fun _ h ↦ h.1) htl⟩

theorem IsC0FutureTimelikeCurveOn.trans {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b c : ℝ}
    (h₁ : IsC0FutureTimelikeCurveOn τ_or γ a b) (h₂ : IsC0FutureTimelikeCurveOn τ_or γ b c) :
    IsC0FutureTimelikeCurveOn τ_or γ a c := by
  obtain ⟨hfc₁, ε₁, hε₁, htl₁⟩ := h₁; obtain ⟨hfc₂, ε₂, hε₂, htl₂⟩ := h₂
  refine ⟨hfc₁.trans hfc₂, min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  rw [← Icc_union_Icc_eq_Icc hfc₁.1.le hfc₂.1.le, ae_restrict_union_iff]
  exact ⟨htl₁.mono fun _ ht ↦ lt_of_lt_of_le ht (neg_le_neg (min_le_left _ _)),
    htl₂.mono fun _ ht ↦ lt_of_lt_of_le ht (neg_le_neg (min_le_right _ _))⟩

/-- Positive affine reparametrization of a locally Lipschitz uniformly future-pointing timelike
curve. -/
theorem IsC0FutureTimelikeCurveOn.comp_pos_affine {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a' b' c d : ℝ} (hc : 0 < c)
    (h : IsC0FutureTimelikeCurveOn τ_or γ (c * a' + d) (c * b' + d)) :
    IsC0FutureTimelikeCurveOn τ_or (fun t ↦ γ (c * t + d)) a' b' := by
  obtain ⟨hfc, ε, hε, htl⟩ := h
  have hmaps : MapsTo (fun t : ℝ ↦ c * t + d) (Icc a' b') (Icc (c * a' + d) (c * b' + d)) :=
    fun _ ht ↦ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  refine ⟨hfc.comp_pos_affine hc, c ^ 2 * ε, by positivity, ?_⟩
  simpa only [mul_neg] using
    ae_metric_sq_lt_affine hc.ne' hmaps (hfc.2.2.mono fun _ h ↦ h.1) htl

theorem IsC0FutureTimelikeCurveOn.comp_add_const {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b c : ℝ} (h : IsC0FutureTimelikeCurveOn τ_or γ a b) :
    IsC0FutureTimelikeCurveOn τ_or (fun t ↦ γ (t + c)) (a - c) (b - c) := by
  have h' : IsC0FutureTimelikeCurveOn τ_or γ (1 * (a - c) + c) (1 * (b - c) + c) := by
    simpa only [one_mul, sub_add_cancel] using h
  simpa only [one_mul] using h'.comp_pos_affine one_pos

/-- Reparametrizing a locally Lipschitz uniformly future-pointing timelike curve onto `[u, v]`. -/
theorem IsC0FutureTimelikeCurveOn.reparamIcc {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b u v : ℝ} (h : IsC0FutureTimelikeCurveOn τ_or γ a b) (huv : u < v) :
    let c : ℝ := (b - a) / (v - u)
    let d : ℝ := a - c * u
    IsC0FutureTimelikeCurveOn τ_or (fun t ↦ γ (c * t + d)) u v ∧
      γ (c * u + d) = γ a ∧ γ (c * v + d) = γ b :=
  reparamIcc_of_comp_pos_affine (fun hc h' ↦ h'.comp_pos_affine hc) h.lt huv h

/-- Concatenation of two locally Lipschitz uniformly future-pointing timelike curves sharing an
endpoint. -/
theorem IsC0FutureTimelikeCurveOn.exists_concat {τ_or : C1TimeOrientation g} {γ₁ γ₂ : ℝ → M}
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : IsC0FutureTimelikeCurveOn τ_or γ₁ a₁ b₁)
    (h₂ : IsC0FutureTimelikeCurveOn τ_or γ₂ a₂ b₂) (hjoin : γ₁ b₁ = γ₂ a₂) :
    ∃ γ : ℝ → M, IsC0FutureTimelikeCurveOn τ_or γ 0 2 ∧
      γ 0 = γ₁ a₁ ∧ γ 1 = γ₁ b₁ ∧ γ 2 = γ₂ b₂ :=
  exists_concat_of_reparam (fun h huv ↦ ⟨_, h.reparamIcc huv⟩) (fun h he ↦ h.congr he)
    (fun h₁ h₂ ↦ h₁.trans h₂) h₁ h₂ hjoin

/-- Time-reversal `t ↦ γ (a + b - t)` maps a locally Lipschitz uniformly future-pointing timelike
curve for `τ_or` to one for `τ_or.neg`. -/
theorem IsC0FutureTimelikeCurveOn.reverse {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b : ℝ}
    (h : IsC0FutureTimelikeCurveOn τ_or γ a b) :
    IsC0FutureTimelikeCurveOn τ_or.neg (fun t ↦ γ (a + b - t)) a b := by
  obtain ⟨hfc, ε, hε, htl⟩ := h
  refine ⟨hfc.reverse, ε, hε, ?_⟩
  have hmaps : MapsTo (fun t : ℝ ↦ (-1 : ℝ) * t + (a + b)) (Icc a b) (Icc a b) :=
    fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hfun : (fun t : ℝ ↦ γ (a + b - t)) = (fun t : ℝ ↦ γ ((-1 : ℝ) * t + (a + b))) := by
    ext t; congr 1; ring
  rw [hfun]
  have hcomb := hfc.2.2.mono fun _ h ↦ h.1
  filter_upwards [ae_curveVelocity_affine (fun x v ↦ g x v v < -ε)
    (by norm_num : (-1 : ℝ) ≠ 0) measurableSet_Icc hmaps (hcomb.and htl)] with _ ⟨_, hv, hP⟩
  simpa only [hv, neg_one_smul, map_neg, neg_apply, neg_neg] using hP

theorem IsC0FutureAETimelikeCurveOn.lt {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b : ℝ}
    (h : IsC0FutureAETimelikeCurveOn τ_or γ a b) : a < b := h.1.lt

theorem IsC0FutureAETimelikeCurveOn.isLocalLipschitzCurveOn {τ_or : C1TimeOrientation g}
    {γ : ℝ → M} {a b : ℝ} (h : IsC0FutureAETimelikeCurveOn τ_or γ a b) :
    TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b) := h.1.isLocalLipschitzCurveOn

theorem IsC0FutureAETimelikeCurveOn.continuousOn {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b : ℝ} (h : IsC0FutureAETimelikeCurveOn τ_or γ a b) : ContinuousOn γ (Icc a b) :=
  h.1.continuousOn

theorem IsC0FutureAETimelikeCurveOn.mono {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b s t : ℝ}
    (h : IsC0FutureAETimelikeCurveOn τ_or γ a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    IsC0FutureAETimelikeCurveOn τ_or γ s t :=
  ⟨h.1.mono has hst htb, ae_mono (Measure.restrict_mono (Icc_subset_Icc has htb) le_rfl) h.2⟩

theorem IsC0FutureAETimelikeCurveOn.congr {τ_or : C1TimeOrientation g} {γ δ : ℝ → M} {a b : ℝ}
    (h : IsC0FutureAETimelikeCurveOn τ_or γ a b) (he : EqOn δ γ (Icc a b)) :
    IsC0FutureAETimelikeCurveOn τ_or δ a b :=
  ⟨h.1.congr he, ae_metric_sq_lt_congr he (h.1.2.2.mono fun _ h ↦ h.1) h.2⟩

theorem IsC0FutureAETimelikeCurveOn.trans {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b c : ℝ}
    (h₁ : IsC0FutureAETimelikeCurveOn τ_or γ a b) (h₂ : IsC0FutureAETimelikeCurveOn τ_or γ b c) :
    IsC0FutureAETimelikeCurveOn τ_or γ a c :=
  ⟨h₁.1.trans h₂.1,
    by rw [← Icc_union_Icc_eq_Icc h₁.lt.le h₂.lt.le, ae_restrict_union_iff]; exact ⟨h₁.2, h₂.2⟩⟩

theorem IsC0FutureAETimelikeCurveOn.comp_pos_affine {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a' b' c d : ℝ} (hc : 0 < c)
    (h : IsC0FutureAETimelikeCurveOn τ_or γ (c * a' + d) (c * b' + d)) :
    IsC0FutureAETimelikeCurveOn τ_or (fun t ↦ γ (c * t + d)) a' b' := by
  have hmaps : MapsTo (fun t : ℝ ↦ c * t + d) (Icc a' b') (Icc (c * a' + d) (c * b' + d)) :=
    fun _ ht ↦ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  refine ⟨h.1.comp_pos_affine hc, ?_⟩
  simpa only [mul_zero] using
    ae_metric_sq_lt_affine hc.ne' hmaps (h.1.2.2.mono fun _ h ↦ h.1) h.2

theorem IsC0FutureAETimelikeCurveOn.comp_add_const {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b c : ℝ} (h : IsC0FutureAETimelikeCurveOn τ_or γ a b) :
    IsC0FutureAETimelikeCurveOn τ_or (fun t ↦ γ (t + c)) (a - c) (b - c) := by
  have h' : IsC0FutureAETimelikeCurveOn τ_or γ (1 * (a - c) + c) (1 * (b - c) + c) := by
    simpa only [one_mul, sub_add_cancel] using h
  simpa only [one_mul] using h'.comp_pos_affine one_pos

/-- Reparametrizing a locally Lipschitz a.e. timelike curve onto `[u, v]`. -/
theorem IsC0FutureAETimelikeCurveOn.reparamIcc {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b u v : ℝ} (h : IsC0FutureAETimelikeCurveOn τ_or γ a b) (huv : u < v) :
    let c : ℝ := (b - a) / (v - u)
    let d : ℝ := a - c * u
    IsC0FutureAETimelikeCurveOn τ_or (fun t ↦ γ (c * t + d)) u v ∧
      γ (c * u + d) = γ a ∧ γ (c * v + d) = γ b :=
  reparamIcc_of_comp_pos_affine (fun hc h' ↦ h'.comp_pos_affine hc) h.lt huv h

/-- Concatenation of two locally Lipschitz a.e. timelike curves sharing an endpoint. -/
theorem IsC0FutureAETimelikeCurveOn.exists_concat {τ_or : C1TimeOrientation g} {γ₁ γ₂ : ℝ → M}
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : IsC0FutureAETimelikeCurveOn τ_or γ₁ a₁ b₁)
    (h₂ : IsC0FutureAETimelikeCurveOn τ_or γ₂ a₂ b₂) (hjoin : γ₁ b₁ = γ₂ a₂) :
    ∃ γ : ℝ → M, IsC0FutureAETimelikeCurveOn τ_or γ 0 2 ∧
      γ 0 = γ₁ a₁ ∧ γ 1 = γ₁ b₁ ∧ γ 2 = γ₂ b₂ :=
  exists_concat_of_reparam (fun h huv ↦ ⟨_, h.reparamIcc huv⟩) (fun h he ↦ h.congr he)
    (fun h₁ h₂ ↦ h₁.trans h₂) h₁ h₂ hjoin

theorem IsC0FutureAETimelikeCurveOn.reverse {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b : ℝ}
    (h : IsC0FutureAETimelikeCurveOn τ_or γ a b) :
    IsC0FutureAETimelikeCurveOn τ_or.neg (fun t ↦ γ (a + b - t)) a b := by
  refine ⟨h.1.reverse, ?_⟩
  have hmaps : MapsTo (fun t : ℝ ↦ (-1 : ℝ) * t + (a + b)) (Icc a b) (Icc a b) :=
    fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hfun : (fun t : ℝ ↦ γ (a + b - t)) = (fun t : ℝ ↦ γ ((-1 : ℝ) * t + (a + b))) := by
    ext t; congr 1; ring
  rw [hfun]
  filter_upwards [ae_curveVelocity_affine (fun x v ↦ g x v v < 0) (by norm_num : (-1 : ℝ) ≠ 0)
    measurableSet_Icc hmaps ((h.1.2.2.mono fun _ h ↦ h.1).and h.2)] with _ ⟨_, hv, hP⟩
  simpa only [hv, neg_one_smul, map_neg, neg_apply, neg_neg] using hP

theorem IsC0PiecewiseC1TimelikeCurveOn.of_contMDiffOn {τ_or : C1TimeOrientation g}
    {γ : ℝ → M} {a b : ℝ} (hab : a < b) (hsm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hvel : ∀ t ∈ Icc a b, IsC0FutureTimelikeVector τ_or (γ t)
      (TauCeti.Manifold.curveVelocityWithin I γ (Icc a b) t)) :
    IsC0PiecewiseC1TimelikeCurveOn τ_or γ a b :=
  ⟨0, ![a, b], rfl, rfl, Fin.forall_fin_one.2 (by simpa), Fin.forall_fin_one.2 (by simpa),
    Fin.forall_fin_one.2 fun t ht ↦ hvel t ht⟩

/-- Induction over the `C¹` future-pointing timelike pieces of a piecewise `C¹` timelike curve. -/
theorem IsC0PiecewiseC1TimelikeCurveOn.induction_on {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b : ℝ} {P : ℝ → ℝ → Prop} (h : IsC0PiecewiseC1TimelikeCurveOn τ_or γ a b)
    (single : ∀ u v, u < v → ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc u v) →
      (∀ t ∈ Icc u v, IsC0FutureTimelikeVector τ_or (γ t)
        (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t)) → P u v)
    (join : ∀ u v w, u < v → v < w → P u v → P v w → P u w) : P a b := by
  obtain ⟨k, p, rfl, rfl, hp, hsm, hvel⟩ := h
  induction k with
  | zero => exact single _ _ (hp 0) (hsm 0) (hvel 0)
  | succ k ih =>
    rw [← Fin.succ_last]
    refine join _ (p (Fin.last (k + 1)).castSucc) _
      (Fin.strictMono_iff_lt_succ.mpr hp (Fin.castSucc_pos Fin.last_pos'))
      (hp (Fin.last (k + 1))) ?_
      (single _ _ (hp (Fin.last (k + 1))) (hsm (Fin.last (k + 1))) (hvel (Fin.last (k + 1))))
    exact ih (fun i ↦ p i.castSucc)
      (fun i ↦ by simpa only [Fin.succ_castSucc] using hp i.castSucc)
      (fun i ↦ by simpa only [Fin.succ_castSucc] using hsm i.castSucc)
      (fun i ↦ by simpa only [Fin.succ_castSucc] using hvel i.castSucc)

theorem IsC0PiecewiseC1TimelikeCurveOn.lt {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b : ℝ}
    (h : IsC0PiecewiseC1TimelikeCurveOn τ_or γ a b) : a < b :=
  h.induction_on (fun _ _ huv _ _ ↦ huv) fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂

theorem IsC0PiecewiseC1TimelikeCurveOn.trans_contMDiffOn {τ_or : C1TimeOrientation g}
    {γ : ℝ → M} {a b c : ℝ} (h : IsC0PiecewiseC1TimelikeCurveOn τ_or γ a b) (hbc : b < c)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc b c))
    (hvel : ∀ t ∈ Icc b c, IsC0FutureTimelikeVector τ_or (γ t)
      (TauCeti.Manifold.curveVelocityWithin I γ (Icc b c) t)) :
    IsC0PiecewiseC1TimelikeCurveOn τ_or γ a c := by
  obtain ⟨k, p, hpa, hpb, hp, hpieces, hvels⟩ := h
  refine ⟨k + 1, Fin.snoc p c, ?_, Fin.snoc_last _ _, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using hpa
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hpb] using hbc
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hp j
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hpb] using hsm
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hpieces j
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hpb] using hvel
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hvels j

theorem IsC0PiecewiseC1TimelikeCurveOn.trans {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b c : ℝ} (h : IsC0PiecewiseC1TimelikeCurveOn τ_or γ a b)
    (h' : IsC0PiecewiseC1TimelikeCurveOn τ_or γ b c) :
    IsC0PiecewiseC1TimelikeCurveOn τ_or γ a c :=
  h'.induction_on
    (P := fun u v ↦ IsC0PiecewiseC1TimelikeCurveOn τ_or γ a u →
      IsC0PiecewiseC1TimelikeCurveOn τ_or γ a v)
    (fun _ _ huv hsm hvel h ↦ h.trans_contMDiffOn huv hsm hvel)
    (fun _ _ _ _ _ ih₁ ih₂ h ↦ ih₂ (ih₁ h)) h

theorem IsC0PiecewiseC1TimelikeCurveOn.mono {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b s t : ℝ} (h : IsC0PiecewiseC1TimelikeCurveOn τ_or γ a b) (has : a ≤ s) (hst : s < t)
    (htb : t ≤ b) : IsC0PiecewiseC1TimelikeCurveOn τ_or γ s t :=
  h.induction_on
    (P := fun u v ↦ ∀ s t, u ≤ s → s < t → t ≤ v → IsC0PiecewiseC1TimelikeCurveOn τ_or γ s t)
    (fun u v _ hsm hvel s t hus hst htv ↦
      .of_contMDiffOn hst (hsm.mono (Icc_subset_Icc hus htv)) fun r hr ↦ by
        rw [TauCeti.Manifold.curveVelocityWithin_subset (Icc_subset_Icc hus htv)
          (uniqueDiffOn_Icc hst r hr)
          (hsm.mdifferentiableOn one_ne_zero r (Icc_subset_Icc hus htv hr))]
        exact hvel r (Icc_subset_Icc hus htv hr))
    (fun _ v _ _ _ ih₁ ih₂ s t hus hst htw ↦ by
      rcases le_or_gt t v with htv | hvt
      · exact ih₁ s t hus hst htv
      rcases le_or_gt v s with hvs | hsv
      · exact ih₂ s t hvs hst htw
      · exact (ih₁ s v hus hsv le_rfl).trans (ih₂ v t le_rfl hvt htw))
    s t has hst htb

theorem IsC0PiecewiseC1TimelikeCurveOn.congr {τ_or : C1TimeOrientation g} {γ δ : ℝ → M}
    {a b : ℝ} (h : IsC0PiecewiseC1TimelikeCurveOn τ_or γ a b) (he : EqOn δ γ (Icc a b)) :
    IsC0PiecewiseC1TimelikeCurveOn τ_or δ a b :=
  h.induction_on
    (P := fun u v ↦ EqOn δ γ (Icc u v) → IsC0PiecewiseC1TimelikeCurveOn τ_or δ u v)
    (fun u v huv hsm hvel he ↦
      .of_contMDiffOn huv (hsm.congr fun _ ht ↦ he ht) fun r hr ↦ by
        have hlift : TauCeti.Manifold.curveVelocityLiftWithin I δ (Icc u v) r =
            TauCeti.Manifold.curveVelocityLiftWithin I γ (Icc u v) r :=
          Filter.EventuallyEq.curveVelocityLiftWithin_eq
            (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ he ht) (he hr)
        have h2 : HEq (TauCeti.Manifold.curveVelocityWithin I δ (Icc u v) r)
            (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) r) := by
          rw [← TauCeti.Manifold.curveVelocityLiftWithin_snd,
            ← TauCeti.Manifold.curveVelocityLiftWithin_snd, hlift]; rfl
        have hv' : ∀ (y : M) (_ : δ r = y) (w : TangentSpace I y),
            HEq (TauCeti.Manifold.curveVelocityWithin I δ (Icc u v) r) w →
            IsC0FutureTimelikeVector τ_or y w →
            IsC0FutureTimelikeVector τ_or (δ r)
              (TauCeti.Manifold.curveVelocityWithin I δ (Icc u v) r) := by
          rintro _ rfl w hw hft; rwa [eq_of_heq hw]
        exact hv' (γ r) (he hr) (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) r) h2
          (hvel r hr))
    (fun _ _ _ huv hvw ih₁ ih₂ he ↦
      (ih₁ (he.mono (Icc_subset_Icc le_rfl hvw.le))).trans
        (ih₂ (he.mono (Icc_subset_Icc huv.le le_rfl)))) he

/-- Positive affine reparametrization of a piecewise `C¹` future-pointing timelike curve. -/
theorem IsC0PiecewiseC1TimelikeCurveOn.comp_pos_affine {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a' b' c d : ℝ} (hc : 0 < c)
    (h : IsC0PiecewiseC1TimelikeCurveOn τ_or γ (c * a' + d) (c * b' + d)) :
    IsC0PiecewiseC1TimelikeCurveOn τ_or (fun t ↦ γ (c * t + d)) a' b' := by
  obtain ⟨k, p, hpa, hpb, hp, hsm, hvel⟩ := h
  let q : Fin (k + 2) → ℝ := fun i ↦ (p i - d) / c
  have hcq : ∀ i, c * q i + d = p i := fun i ↦ by dsimp only [q]; field_simp [hc.ne']; ring
  refine ⟨k, q, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_, fun i t ht ↦ ?_⟩
  · dsimp only [q]; rw [hpa]; field_simp [hc.ne']; ring
  · dsimp only [q]; rw [hpb]; field_simp [hc.ne']; ring
  · exact div_lt_div_of_pos_right (sub_lt_sub_right (hp i) d) hc
  · have hmaps : MapsTo (fun t : ℝ ↦ c * t + d) (Icc (q i.castSucc) (q i.succ))
        (Icc (p i.castSucc) (p i.succ)) := fun t ht ↦ by
      rw [← hcq i.castSucc, ← hcq i.succ]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    exact (hsm i).comp ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.contMDiffOn
      hmaps
  · have hqlt : q i.castSucc < q i.succ := div_lt_div_of_pos_right (sub_lt_sub_right (hp i) d) hc
    have hmaps : MapsTo (fun t : ℝ ↦ c * t + d) (Icc (q i.castSucc) (q i.succ))
        (Icc (p i.castSucc) (p i.succ)) := fun s hs ↦ by
      rw [← hcq i.castSucc, ← hcq i.succ]; exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have hderiv :
        HasDerivWithinAt (fun s : ℝ ↦ c * s + d) c (Icc (q i.castSucc) (q i.succ)) t := by
      simpa only [mul_one] using
        (((hasDerivAt_id' t).const_mul c).add_const d).hasDerivWithinAt
    have hvc := TauCeti.Manifold.curveVelocityWithin_comp (I := I) (γ := γ)
      (φ := fun s : ℝ ↦ c * s + d) (s := Icc (p i.castSucc) (p i.succ))
      (u := Icc (q i.castSucc) (q i.succ)) (t := t) (c := c) hderiv hmaps
      ((hsm i).mdifferentiableOn one_ne_zero _ (hmaps ht)) (uniqueDiffOn_Icc hqlt t ht)
    change IsC0FutureTimelikeVector τ_or (γ (c * t + d))
      (TauCeti.Manifold.curveVelocityWithin I (γ ∘ fun s ↦ c * s + d)
        (Icc (q i.castSucc) (q i.succ)) t)
    rw [hvc]; exact (hvel i (c * t + d) (hmaps ht)).smul hc

theorem IsC0PiecewiseC1TimelikeCurveOn.reparamIcc {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b u v : ℝ} (h : IsC0PiecewiseC1TimelikeCurveOn τ_or γ a b) (huv : u < v) :
    let c : ℝ := (b - a) / (v - u)
    let d : ℝ := a - c * u
    IsC0PiecewiseC1TimelikeCurveOn τ_or (fun t ↦ γ (c * t + d)) u v ∧
      γ (c * u + d) = γ a ∧ γ (c * v + d) = γ b :=
  reparamIcc_of_comp_pos_affine (fun hc h' ↦ h'.comp_pos_affine hc) h.lt huv h

theorem IsC0PiecewiseC1TimelikeCurveOn.exists_concat {τ_or : C1TimeOrientation g} {γ₁ γ₂ : ℝ → M}
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : IsC0PiecewiseC1TimelikeCurveOn τ_or γ₁ a₁ b₁)
    (h₂ : IsC0PiecewiseC1TimelikeCurveOn τ_or γ₂ a₂ b₂) (hjoin : γ₁ b₁ = γ₂ a₂) :
    ∃ γ : ℝ → M, IsC0PiecewiseC1TimelikeCurveOn τ_or γ 0 2 ∧
      γ 0 = γ₁ a₁ ∧ γ 1 = γ₁ b₁ ∧ γ 2 = γ₂ b₂ :=
  exists_concat_of_reparam (fun h huv ↦ ⟨_, h.reparamIcc huv⟩) (fun h he ↦ h.congr he)
    (fun h₁ h₂ ↦ h₁.trans h₂) h₁ h₂ hjoin

private theorem continuousOn_metric_self_velocityWithin {γ : ℝ → M} {u v : ℝ} (huv : u < v)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc u v)) :
    ContinuousOn (fun t ↦ g (γ t) (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t)
      (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t)) (Icc u v) := by
  intro t₀ ht₀
  have hu : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc u v) := fun t ht ↦
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc huv t ht)
  have hlift := hγ.continuousOn_curveVelocityLiftWithin hu
  let x₀ := γ t₀
  let e := trivializationAt E (fun z : M ↦ TangentSpace I z) x₀
  let eHom := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀
  let G : M → (E →L[ℝ] E →L[ℝ] ℝ) := fun y ↦ (eHom ⟨y, g y⟩).2
  let V : ℝ → E := fun t ↦ (e (TauCeti.Manifold.curveVelocityLiftWithin I γ (Icc u v) t)).2
  obtain ⟨hG_cont, -, hG_eval⟩ := continuousAt_chartTriv_bilin (fun y ↦ g y) g.continuous x₀
  have hV_cont : ContinuousWithinAt V (Icc u v) t₀ := by
    refine (continuousAt_snd.comp (e.continuousAt ?_)).comp_continuousWithinAt (hlift t₀ ht₀)
    rw [e.mem_source, TangentBundle.trivializationAt_baseSet (I := I) x₀,
      TauCeti.Manifold.curveVelocityLiftWithin_proj]
    exact mem_chart_source H x₀
  have hpair_cont : ContinuousWithinAt (fun t ↦ G (γ t) (V t) (V t)) (Icc u v) t₀ :=
    ((hG_cont.comp_continuousWithinAt (hγ.continuousOn t₀ ht₀)).clm_apply hV_cont).clm_apply hV_cont
  have hev : (fun t ↦ G (γ t) (V t) (V t)) =ᶠ[𝓝[Icc u v] t₀]
      (fun t ↦ g (γ t) (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t)
        (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t)) := by
    filter_upwards [(hγ.continuousOn t₀ ht₀).preimage_mem_nhdsWithin
      (chart_source_mem_nhds H x₀)] with t ht
    have ht_base : γ t ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ ht
    have hVt : e.symmL ℝ (γ t) (V t) = TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t := by
      have h1 : e.continuousLinearMapAt ℝ (γ t)
          (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t) = V t := by
        simpa only [V, TauCeti.Manifold.curveVelocityLiftWithin_apply] using
          Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e ht_base
            (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t)
      rw [← h1]
      exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e ht_base
        (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t)
    rw [hG_eval (γ t) ht (V t) (V t), hVt]
  exact hpair_cont.congr_of_eventuallyEq hev.symm (hev.self_of_nhdsWithin ht₀).symm

/-- Every piecewise `C¹` future-pointing timelike curve on `[a, b]` is a locally Lipschitz
uniformly future-pointing timelike curve on `[a, b]`. -/
theorem IsC0PiecewiseC1TimelikeCurveOn.isC0FutureTimelikeCurveOn {τ_or : C1TimeOrientation g}
    {γ : ℝ → M} {a b : ℝ} (h : IsC0PiecewiseC1TimelikeCurveOn τ_or γ a b) :
    IsC0FutureTimelikeCurveOn τ_or γ a b := by
  have hsingle : ∀ u v : ℝ, u < v → ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc u v) →
      (∀ t ∈ Icc u v, IsC0FutureTimelikeVector τ_or (γ t)
        (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t)) →
      IsC0FutureTimelikeCurveOn τ_or γ u v := fun u v huv hsm hvel ↦ by
    obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨u, left_mem_Icc.mpr huv.le⟩
      (continuousOn_metric_self_velocityWithin (g := g) huv hsm)
    set m : ℝ := g (γ t₀) (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t₀)
      (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t₀)
    have hm_neg : m < 0 := ((isC0FutureTimelikeVector_iff τ_or _ _).mp (hvel t₀ ht₀)).1
    have hae_vel : ∀ᵐ t ∂(volume.restrict (Icc u v)), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
        TauCeti.Manifold.curveVelocity I γ t =
          TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t ∧ t ∈ Icc u v := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hnhds : Icc u v ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      exact ⟨(hsm.mdifferentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).mdifferentiableAt
        hnhds, (TauCeti.Manifold.curveVelocityWithin_of_mem_nhds hnhds).symm,
        Ioo_subset_Icc_self ht⟩
    refine ⟨⟨huv, hsm.isLocalLipschitzCurveOn (convex_Icc u v), ?_⟩, -m / 2, by linarith, ?_⟩
    · filter_upwards [hae_vel] with t ⟨hmd, hveq, htmem⟩
      exact ⟨hmd, hveq ▸ (hvel t htmem).isC0FutureCausalVector⟩
    · filter_upwards [hae_vel] with t ⟨_, hveq, htmem⟩
      have hle : g (γ t) (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t)
          (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t) ≤ m := hmax htmem
      rw [hveq]; linarith
  exact h.induction_on hsingle fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂

/-- A locally Lipschitz future-pointing causal curve for a smooth metric `g₀` is a `C^0`
future-pointing causal curve for `ofSmooth g₀`. -/
theorem isC0FutureCausalCurveOn_of_smooth_lip
    {g₀ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ₀ : TauCeti.Manifold.TimeOrientation g₀} {γ : ℝ → M} {a b : ℝ}
    (hγ : TauCeti.Manifold.IsLipFutureCausalCurveOn τ₀ γ a b) :
    IsC0FutureCausalCurveOn (C1TimeOrientation.ofSmooth τ₀) γ a b := by
  refine ⟨hγ.lt, hγ.isLocalLipschitzCurveOn, ?_⟩
  filter_upwards [((TauCeti.Manifold.isLipFutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2]
    with t ⟨hmd, hfc⟩
  exact ⟨hmd, (isC0FutureCausalVector_ofSmooth_iff τ₀ (γ t)
    (TauCeti.Manifold.curveVelocity I γ t)).mpr hfc⟩

/-- A piecewise smooth future-pointing causal curve for a smooth metric `g₀` is a `C^0`
future-pointing causal curve for `ofSmooth g₀`. -/
theorem isC0FutureCausalCurveOn_of_smooth
    {g₀ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ₀ : TauCeti.Manifold.TimeOrientation g₀} {γ : ℝ → M} {a b : ℝ}
    (hγ : TauCeti.Manifold.IsFutureCausalCurveOn τ₀ γ a b) :
    IsC0FutureCausalCurveOn (C1TimeOrientation.ofSmooth τ₀) γ a b :=
  isC0FutureCausalCurveOn_of_smooth_lip hγ.isLipFutureCausalCurveOn

/-! ### 2. Causal, Timelike, and A.E.-Timelike Futures and Pasts -/

/-- The **causal future** `J^+(p)` of `p` for `g` and `τ_or`. -/
def c0CausalFuture (τ_or : C1TimeOrientation g) (p : M) : Set M :=
  {q : M | q = p ∨ ∃ (γ : ℝ → M) (a b : ℝ),
    IsC0FutureCausalCurveOn τ_or γ a b ∧ γ a = p ∧ γ b = q}

/-- The **causal past** `J^-(p)` of `p` for `g` and `τ_or`. -/
def c0CausalPast (τ_or : C1TimeOrientation g) (p : M) : Set M := c0CausalFuture τ_or.neg p

/-- The **timelike (chronological) future** `I^+(p)` of `p` for `g` and `τ_or`. -/
def c0TimelikeFuture (τ_or : C1TimeOrientation g) (p : M) : Set M :=
  {q : M | ∃ (γ : ℝ → M) (a b : ℝ), IsC0FutureTimelikeCurveOn τ_or γ a b ∧ γ a = p ∧ γ b = q}

/-- The **timelike (chronological) past** `I^-(p)` of `p` for `g` and `τ_or`. -/
def c0TimelikePast (τ_or : C1TimeOrientation g) (p : M) : Set M := c0TimelikeFuture τ_or.neg p

/-- The **almost-everywhere timelike future** `I^+_{a.e.}(p)` of `p` for `g` and `τ_or`. -/
def c0AETimelikeFuture (τ_or : C1TimeOrientation g) (p : M) : Set M :=
  {q : M | ∃ (γ : ℝ → M) (a b : ℝ),
    IsC0FutureAETimelikeCurveOn τ_or γ a b ∧ γ a = p ∧ γ b = q}

/-- The **piecewise `C¹` timelike future** `I^+_{C¹}(p)` of `p` for `g` and `τ_or`. -/
def c0PiecewiseC1TimelikeFuture (τ_or : C1TimeOrientation g) (p : M) : Set M :=
  {q : M | ∃ (γ : ℝ → M) (a b : ℝ),
    IsC0PiecewiseC1TimelikeCurveOn τ_or γ a b ∧ γ a = p ∧ γ b = q}

theorem c0CausalFuture_def (τ_or : C1TimeOrientation g) (p : M) :
    c0CausalFuture τ_or p = {q : M | q = p ∨ ∃ (γ : ℝ → M) (a b : ℝ),
      IsC0FutureCausalCurveOn τ_or γ a b ∧ γ a = p ∧ γ b = q} := by rfl

theorem c0CausalPast_def (τ_or : C1TimeOrientation g) (p : M) :
    c0CausalPast τ_or p = c0CausalFuture τ_or.neg p := by rfl

theorem c0TimelikeFuture_def (τ_or : C1TimeOrientation g) (p : M) :
    c0TimelikeFuture τ_or p = {q : M | ∃ (γ : ℝ → M) (a b : ℝ),
      IsC0FutureTimelikeCurveOn τ_or γ a b ∧ γ a = p ∧ γ b = q} := by rfl

theorem c0TimelikePast_def (τ_or : C1TimeOrientation g) (p : M) :
    c0TimelikePast τ_or p = c0TimelikeFuture τ_or.neg p := by rfl

theorem c0AETimelikeFuture_def (τ_or : C1TimeOrientation g) (p : M) :
    c0AETimelikeFuture τ_or p = {q : M | ∃ (γ : ℝ → M) (a b : ℝ),
      IsC0FutureAETimelikeCurveOn τ_or γ a b ∧ γ a = p ∧ γ b = q} := by rfl

theorem c0PiecewiseC1TimelikeFuture_def (τ_or : C1TimeOrientation g) (p : M) :
    c0PiecewiseC1TimelikeFuture τ_or p = {q : M | ∃ (γ : ℝ → M) (a b : ℝ),
      IsC0PiecewiseC1TimelikeCurveOn τ_or γ a b ∧ γ a = p ∧ γ b = q} := by rfl

@[simp, grind =]
theorem mem_c0CausalFuture_iff (τ_or : C1TimeOrientation g) (p q : M) :
    q ∈ c0CausalFuture τ_or p ↔ q = p ∨ ∃ (γ : ℝ → M) (a b : ℝ),
      IsC0FutureCausalCurveOn τ_or γ a b ∧ γ a = p ∧ γ b = q := Iff.rfl

theorem mem_c0CausalPast_iff (τ_or : C1TimeOrientation g) (p q : M) :
    q ∈ c0CausalPast τ_or p ↔ q ∈ c0CausalFuture τ_or.neg p := Iff.rfl

@[simp, grind =]
theorem mem_c0TimelikeFuture_iff (τ_or : C1TimeOrientation g) (p q : M) :
    q ∈ c0TimelikeFuture τ_or p ↔ ∃ (γ : ℝ → M) (a b : ℝ),
      IsC0FutureTimelikeCurveOn τ_or γ a b ∧ γ a = p ∧ γ b = q := Iff.rfl

theorem mem_c0TimelikePast_iff (τ_or : C1TimeOrientation g) (p q : M) :
    q ∈ c0TimelikePast τ_or p ↔ q ∈ c0TimelikeFuture τ_or.neg p := Iff.rfl

@[simp, grind =]
theorem mem_c0AETimelikeFuture_iff (τ_or : C1TimeOrientation g) (p q : M) :
    q ∈ c0AETimelikeFuture τ_or p ↔ ∃ (γ : ℝ → M) (a b : ℝ),
      IsC0FutureAETimelikeCurveOn τ_or γ a b ∧ γ a = p ∧ γ b = q := Iff.rfl

@[simp, grind =]
theorem mem_c0PiecewiseC1TimelikeFuture_iff (τ_or : C1TimeOrientation g) (p q : M) :
    q ∈ c0PiecewiseC1TimelikeFuture τ_or p ↔ ∃ (γ : ℝ → M) (a b : ℝ),
      IsC0PiecewiseC1TimelikeCurveOn τ_or γ a b ∧ γ a = p ∧ γ b = q := Iff.rfl

theorem self_mem_c0CausalFuture (τ_or : C1TimeOrientation g) (p : M) :
    p ∈ c0CausalFuture τ_or p := Or.inl rfl

theorem self_mem_c0CausalPast (τ_or : C1TimeOrientation g) (p : M) :
    p ∈ c0CausalPast τ_or p := Or.inl rfl

theorem c0PiecewiseC1TimelikeFuture_subset_c0TimelikeFuture (τ_or : C1TimeOrientation g) (p : M) :
    c0PiecewiseC1TimelikeFuture τ_or p ⊆ c0TimelikeFuture τ_or p :=
  fun _ ⟨γ, a, b, hγ, ha, hb⟩ ↦ ⟨γ, a, b, hγ.isC0FutureTimelikeCurveOn, ha, hb⟩

theorem c0TimelikeFuture_subset_c0AETimelikeFuture (τ_or : C1TimeOrientation g) (p : M) :
    c0TimelikeFuture τ_or p ⊆ c0AETimelikeFuture τ_or p :=
  fun _ ⟨γ, a, b, hγ, ha, hb⟩ ↦ ⟨γ, a, b, hγ.isC0FutureAETimelikeCurveOn, ha, hb⟩

theorem c0AETimelikeFuture_subset_c0CausalFuture (τ_or : C1TimeOrientation g) (p : M) :
    c0AETimelikeFuture τ_or p ⊆ c0CausalFuture τ_or p :=
  fun _ ⟨γ, a, b, hγ, ha, hb⟩ ↦ Or.inr ⟨γ, a, b, hγ.isC0FutureCausalCurveOn, ha, hb⟩

theorem c0TimelikeFuture_subset_c0CausalFuture (τ_or : C1TimeOrientation g) (p : M) :
    c0TimelikeFuture τ_or p ⊆ c0CausalFuture τ_or p :=
  (c0TimelikeFuture_subset_c0AETimelikeFuture τ_or p).trans
    (c0AETimelikeFuture_subset_c0CausalFuture τ_or p)

theorem c0TimelikePast_subset_c0CausalPast (τ_or : C1TimeOrientation g) (p : M) :
    c0TimelikePast τ_or p ⊆ c0CausalPast τ_or p :=
  c0TimelikeFuture_subset_c0CausalFuture τ_or.neg p

/-- Transitivity of the causal future relation on a `C^0` spacetime. -/
theorem mem_c0CausalFuture_trans {τ_or : C1TimeOrientation g} {p q r : M}
    (hpq : q ∈ c0CausalFuture τ_or p) (hqr : r ∈ c0CausalFuture τ_or q) :
    r ∈ c0CausalFuture τ_or p := by
  rcases hpq with rfl | ⟨γ₁, a₁, b₁, h₁, ha₁, hb₁⟩
  · exact hqr
  rcases hqr with rfl | ⟨γ₂, a₂, b₂, h₂, ha₂, hb₂⟩
  · exact Or.inr ⟨γ₁, a₁, b₁, h₁, ha₁, hb₁⟩
  obtain ⟨γ, hγ, h0, -, h2⟩ := h₁.exists_concat h₂ (hb₁.trans ha₂.symm)
  exact Or.inr ⟨γ, 0, 2, hγ, h0.trans ha₁, h2.trans hb₂⟩

/-- Transitivity of the timelike future relation on a `C^0` spacetime. -/
theorem mem_c0TimelikeFuture_trans {τ_or : C1TimeOrientation g} {p q r : M}
    (hpq : q ∈ c0TimelikeFuture τ_or p) (hqr : r ∈ c0TimelikeFuture τ_or q) :
    r ∈ c0TimelikeFuture τ_or p := by
  obtain ⟨γ₁, a₁, b₁, h₁, ha₁, hb₁⟩ := hpq; obtain ⟨γ₂, a₂, b₂, h₂, ha₂, hb₂⟩ := hqr
  obtain ⟨γ, hγ, h0, -, h2⟩ := h₁.exists_concat h₂ (hb₁.trans ha₂.symm)
  exact ⟨γ, 0, 2, hγ, h0.trans ha₁, h2.trans hb₂⟩

/-- Transitivity of the a.e. timelike future relation on a `C^0` spacetime. -/
theorem mem_c0AETimelikeFuture_trans {τ_or : C1TimeOrientation g} {p q r : M}
    (hpq : q ∈ c0AETimelikeFuture τ_or p) (hqr : r ∈ c0AETimelikeFuture τ_or q) :
    r ∈ c0AETimelikeFuture τ_or p := by
  obtain ⟨γ₁, a₁, b₁, h₁, ha₁, hb₁⟩ := hpq; obtain ⟨γ₂, a₂, b₂, h₂, ha₂, hb₂⟩ := hqr
  obtain ⟨γ, hγ, h0, -, h2⟩ := h₁.exists_concat h₂ (hb₁.trans ha₂.symm)
  exact ⟨γ, 0, 2, hγ, h0.trans ha₁, h2.trans hb₂⟩

/-- Transitivity of the piecewise `C¹` timelike future relation on a `C^0` spacetime. -/
theorem mem_c0PiecewiseC1TimelikeFuture_trans {τ_or : C1TimeOrientation g} {p q r : M}
    (hpq : q ∈ c0PiecewiseC1TimelikeFuture τ_or p) (hqr : r ∈ c0PiecewiseC1TimelikeFuture τ_or q) :
    r ∈ c0PiecewiseC1TimelikeFuture τ_or p := by
  obtain ⟨γ₁, a₁, b₁, h₁, ha₁, hb₁⟩ := hpq; obtain ⟨γ₂, a₂, b₂, h₂, ha₂, hb₂⟩ := hqr
  obtain ⟨γ, hγ, h0, -, h2⟩ := h₁.exists_concat h₂ (hb₁.trans ha₂.symm)
  exact ⟨γ, 0, 2, hγ, h0.trans ha₁, h2.trans hb₂⟩

/-- Time-reversal duality between causal future and causal past: `q ∈ J^+(p) ↔ p ∈ J^-(q)`. -/
theorem mem_c0CausalFuture_iff_mem_c0CausalPast (τ_or : C1TimeOrientation g) (p q : M) :
    q ∈ c0CausalFuture τ_or p ↔ p ∈ c0CausalPast τ_or q := by
  constructor
  · rintro (rfl | ⟨γ, a, b, hγ, ha, hb⟩)
    · exact self_mem_c0CausalPast τ_or q
    · exact Or.inr ⟨fun t ↦ γ (a + b - t), a, b, hγ.reverse,
        by simpa only [add_sub_cancel_left] using hb,
        by simpa only [add_sub_cancel_right] using ha⟩
  · rintro (rfl | ⟨γ, a, b, hγ, ha, hb⟩)
    · exact self_mem_c0CausalFuture τ_or p
    · have hrev := hγ.reverse; rw [C1TimeOrientation.neg_neg] at hrev
      exact Or.inr ⟨fun t ↦ γ (a + b - t), a, b, hrev,
        by simpa only [add_sub_cancel_left] using hb,
        by simpa only [add_sub_cancel_right] using ha⟩

/-- Time-reversal duality between timelike future and timelike past: `q ∈ I^+(p) ↔ p ∈ I^-(q)`. -/
theorem mem_c0TimelikeFuture_iff_mem_c0TimelikePast (τ_or : C1TimeOrientation g) (p q : M) :
    q ∈ c0TimelikeFuture τ_or p ↔ p ∈ c0TimelikePast τ_or q := by
  constructor
  · rintro ⟨γ, a, b, hγ, ha, hb⟩
    exact ⟨fun t ↦ γ (a + b - t), a, b, hγ.reverse,
      by simpa only [add_sub_cancel_left] using hb,
      by simpa only [add_sub_cancel_right] using ha⟩
  · rintro ⟨γ, a, b, hγ, ha, hb⟩
    have hrev := hγ.reverse; rw [C1TimeOrientation.neg_neg] at hrev
    exact ⟨fun t ↦ γ (a + b - t), a, b, hrev,
      by simpa only [add_sub_cancel_left] using hb,
      by simpa only [add_sub_cancel_right] using ha⟩

end CausalCurves

/-! ### 3. Two-Dimensional Minkowski Future Witness -/

/-- **Non-vacuity witness**: in `2`-dimensional Minkowski space, `(0, 1)` lies in the timelike
future of `(0, 0)`. -/
theorem minkowski2_mem_c0TimelikeFuture :
    ((0 : ℝ), (1 : ℝ)) ∈ c0TimelikeFuture c0MinkowskiTimeOrientation2 ((0 : ℝ), (0 : ℝ)) := by
  let γ : ℝ → ℝ × ℝ := fun t ↦ (0, t)
  have hpc1 : IsC0PiecewiseC1TimelikeCurveOn c0MinkowskiTimeOrientation2 γ 0 1 := by
    refine ⟨0, ![0, 1], rfl, rfl, Fin.forall_fin_one.2 zero_lt_one,
      Fin.forall_fin_one.2 (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn,
      Fin.forall_fin_one.2 fun t ht ↦ ?_⟩
    have hIcc : Icc ((![0, 1] : Fin 2 → ℝ) (Fin.castSucc 0)) ((![0, 1] : Fin 2 → ℝ) (Fin.succ 0)) =
        Icc (0 : ℝ) 1 := rfl
    rw [hIcc] at ht ⊢
    have hhd : HasDerivWithinAt γ ((0 : ℝ), (1 : ℝ)) (Icc 0 1) t :=
      (hasDerivWithinAt_const t (Icc 0 1) (0 : ℝ)).prodMk (hasDerivWithinAt_id t (Icc 0 1))
    have hvel : TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ (Icc 0 1) t =
        (((0 : ℝ), (1 : ℝ)) : TangentSpace 𝓘(ℝ, ℝ × ℝ) (γ t)) := by
      rw [TauCeti.Manifold.curveVelocityWithin_eq_derivWithin]
      exact hhd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [isC0FutureTimelikeVector_iff, c0MinkowskiMetric2_apply, c0MinkowskiMetric2_apply,
      c0MinkowskiTimeOrientation2_apply, hvel]
    norm_num
  exact ⟨γ, 0, 1, hpc1.isC0FutureTimelikeCurveOn, rfl, rfl⟩

end Lorentzian

end
