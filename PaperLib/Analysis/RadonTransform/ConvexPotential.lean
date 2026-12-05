module

public import PaperLib.Analysis.RadonTransform.ConvexChord

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex-Attenuated Solenoidal Injectivity on Bounded Open Convex Domains

This module constructs `MeasureTheory.attenuatedDomainPotential` on $\overline{M}$ from $(f_0, f_1)$
and a basepoint $x_0$, proves continuity, $f_0 = i \eta p$, the interior closed-triangle $1$-form
identity, the segment difference $p(b) - p(a) = \int_0^1 f_1(a + t(b - a))(b - a)\,dt$, Fréchet
differentiability $dp = f_1$, boundary vanishing $p|_{\partial M} = 0$, potential uniqueness, and
unconditional degree-$1$ solenoidal injectivity on bounded open convex domains ($n \ge 2$).

## Main declarations

- `MeasureTheory.attenuatedDomainPotential`: domain potential $p_{M, \eta, x_0}(f_0, f_1)$.
- `continuousOn_attenuatedDomainPotential`, `eq_I_mul_attenuatedDomainPotential_of_chord_eq_zero`,
  `segment_triangle_eq_of_chord_eq_zero`, `attenuatedDomainPotential_sub_eq_segment_integral`,
  `hasFDerivWithinAt_attenuatedDomainPotential`, `hasFDerivAt_attenuatedDomainPotential`.
- `attenuatedDomainPotential_eq_zero_of_mem_frontier`,
  `eq_on_closure_of_hasFDerivAt_of_eq_on_frontier`,
  `exists_potential_of_attenuatedChordIntegral_eq_zero`,
  `attenuatedChordIntegral_eq_zero_iff_exists_potential`,
  `isAttenuatedDeg1SolenoidalInjective_of_isOpen_isBounded_convex`,
  `isAttenuatedDeg1SolenoidalInjective_ball`.
-/

@[expose] public section

namespace MeasureTheory
section DomainPotentialDef
variable {n : ℕ}

/-- Complex-attenuated domain scalar potential $p_{M, \eta, x_0}(f_0, f_1)$: equal on $\overline{M}$
to $\int_0^1 f_1(x_0 + t(x - x_0))(x - x_0)\,dt$ when $\eta = 0$ and to $(i \eta)^{-1} f_0(x)$ when
$\eta \neq 0$, and extended by $0$ outside $\overline{M}$. -/
noncomputable def attenuatedDomainPotential (M : Set (EuclideanSpace ℝ (Fin n))) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (closure M).indicator
    (if η = 0 then fun z ↦ ∫ t in (0 : ℝ)..1, f₁ (x₀ + t • (z - x₀)) (z - x₀)
    else fun z ↦ (Complex.I * η)⁻¹ * f₀ z) x

/-- Function-level unfolding of `MeasureTheory.attenuatedDomainPotential`. -/
lemma attenuatedDomainPotential_def (M : Set (EuclideanSpace ℝ (Fin n))) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)) :
    attenuatedDomainPotential M η x₀ f₀ f₁ = fun x ↦ (closure M).indicator
      (if η = 0 then fun z ↦ ∫ t in (0 : ℝ)..1, f₁ (x₀ + t • (z - x₀)) (z - x₀)
      else fun z ↦ (Complex.I * η)⁻¹ * f₀ z) x := rfl

/-- Pointwise evaluation of `MeasureTheory.attenuatedDomainPotential`. -/
@[simp low, grind =] theorem attenuatedDomainPotential_apply (M : Set (EuclideanSpace ℝ (Fin n)))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    attenuatedDomainPotential M η x₀ f₀ f₁ x = (closure M).indicator
      (if η = 0 then fun z ↦ ∫ t in (0 : ℝ)..1, f₁ (x₀ + t • (z - x₀)) (z - x₀)
      else fun z ↦ (Complex.I * η)⁻¹ * f₀ z) x := rfl

/-- Evaluation of `MeasureTheory.attenuatedDomainPotential` at frequency $\eta = 0$. -/
@[simp, grind =] theorem attenuatedDomainPotential_zero_freq (M : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    attenuatedDomainPotential M 0 x₀ f₀ f₁ x =
      (closure M).indicator (fun z ↦ ∫ t in (0 : ℝ)..1, f₁ (x₀ + t • (z - x₀)) (z - x₀)) x := by
  simp [attenuatedDomainPotential_apply]

/-- Evaluation of `attenuatedDomainPotential` at $\eta = 0$ for $x \in \overline{M}$. -/
theorem attenuatedDomainPotential_zero_freq_of_mem_closure {M : Set (EuclideanSpace ℝ (Fin n))}
    (x₀ : EuclideanSpace ℝ (Fin n)) (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure M) :
    attenuatedDomainPotential M 0 x₀ f₀ f₁ x =
      ∫ t in (0 : ℝ)..1, f₁ (x₀ + t • (x - x₀)) (x - x₀) := by simp [hx]

/-- Formula for `attenuatedDomainPotential` at nonzero frequency $\eta \neq 0$. -/
theorem attenuatedDomainPotential_of_ne_zero (M : Set (EuclideanSpace ℝ (Fin n))) {η : ℝ}
    (hη : η ≠ 0) (x₀ : EuclideanSpace ℝ (Fin n)) (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    attenuatedDomainPotential M η x₀ f₀ f₁ x =
      (closure M).indicator (fun z ↦ (Complex.I * η)⁻¹ * f₀ z) x := by
  simp [attenuatedDomainPotential_apply, hη]

/-- Evaluation of `attenuatedDomainPotential` at $\eta \neq 0$ for $x \in \overline{M}$. -/
theorem attenuatedDomainPotential_of_ne_zero_of_mem_closure {M : Set (EuclideanSpace ℝ (Fin n))}
    {η : ℝ} (hη : η ≠ 0) (x₀ : EuclideanSpace ℝ (Fin n)) (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure M) :
    attenuatedDomainPotential M η x₀ f₀ f₁ x = (Complex.I * η)⁻¹ * f₀ x := by
  simp [attenuatedDomainPotential_apply, hη, hx]

/-- Outside $\overline{M}$, `attenuatedDomainPotential` vanishes identically. -/
theorem attenuatedDomainPotential_of_notMem_closure {M : Set (EuclideanSpace ℝ (Fin n))} (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ closure M) :
    attenuatedDomainPotential M η x₀ f₀ f₁ x = 0 := by simp [attenuatedDomainPotential_apply, hx]

/-- On the empty domain $M = \emptyset$, `MeasureTheory.attenuatedDomainPotential` vanishes
identically. -/
@[simp, grind =] theorem attenuatedDomainPotential_empty (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    attenuatedDomainPotential ∅ η x₀ f₀ f₁ x = 0 := by simp [attenuatedDomainPotential_apply]
end DomainPotentialDef
section SegmentHelpers
open Filter InnerProductSpace
open scoped Topology FourierTransform
private lemma line_mem_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    (hK : Convex ℝ K) {a b : E} (ha : a ∈ K) (hb : b ∈ K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    a + t • (b - a) ∈ K := by
  rw [show a + t • (b - a) = (1 - t) • a + t • b by rw [sub_smul, one_smul, smul_sub]; abel]
  exact hK ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma eq_zero_of_ae_eq_zero_of_eqOn_open {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {G Gf : EuclideanSpace ℝ (Fin n) → ℂ} (h_ae : G =ᵐ[volume] 0)
    (h_eq : Set.EqOn G Gf U) (h_cont : ContinuousOn Gf U) {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : w₀ ∈ U) : Gf w₀ = 0 := by
  have h0 := eq_zero_of_isOpen_ae_eq_zero_continuousAt hU (ae_restrict_of_ae h_ae) hw₀
    ((h_cont.continuousAt (hU.mem_nhds hw₀)).congr
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hw₀) h_eq).symm)
  rwa [h_eq hw₀] at h0

private lemma continuousOn_segment_integral_prod {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)} (hf₁ : ContinuousOn f₁ K) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ∫ t in (0 : ℝ)..1, f₁ (p.1 + t • (p.2 - p.1)) (p.2 - p.1)) (K ×ˢ K) := by
  let μt : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μt := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hf₁
  obtain ⟨R, hKR⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let B : ℝ := max C 0 * (2 * max R 0)
  rw [show (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ∫ t in (0 : ℝ)..1, f₁ (p.1 + t • (p.2 - p.1)) (p.2 - p.1)) =
      fun p ↦ ∫ t, f₁ (p.1 + t • (p.2 - p.1)) (p.2 - p.1) ∂μt from
    funext fun _ ↦ intervalIntegral.integral_of_le zero_le_one]
  refine continuousOn_of_dominated (bound := fun _ ↦ B) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    (integrable_const B) ?_
  · have hmaps : Set.MapsTo (fun t : ℝ ↦ p.1 + t • (p.2 - p.1)) (Set.Icc 0 1) K :=
      fun _ ht ↦ line_mem_of_convex hK_conv hp.1 hp.2 ht
    exact (((ContinuousLinearMap.apply ℝ ℂ (p.2 - p.1)).continuous.comp_continuousOn
      (hf₁.comp (by fun_prop) hmaps)).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hpt := line_mem_of_convex hK_conv hp.1 hp.2 ⟨ht.1.le, ht.2⟩
    have hp1 := (mem_closedBall_zero_iff.mp (hKR hp.1)).trans (le_max_left R 0)
    have hp2 := (mem_closedBall_zero_iff.mp (hKR hp.2)).trans (le_max_left R 0)
    exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      mul_le_mul ((hC _ hpt).trans (le_max_left C 0))
        ((norm_sub_le p.2 p.1).trans (by linarith)) (norm_nonneg _) (le_max_right C 0)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hmaps : Set.MapsTo (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        p.1 + t • (p.2 - p.1)) (K ×ˢ K) K :=
      fun p hp ↦ line_mem_of_convex hK_conv hp.1 hp.2 ⟨ht.1.le, ht.2⟩
    exact (hf₁.comp (by fun_prop) hmaps).clm_apply (continuous_snd.sub continuous_fst).continuousOn

private lemma continuousOn_segment_shift {n : ℕ} {K V : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)} (hf₁ : ContinuousOn f₁ K)
    (c d : EuclideanSpace ℝ (Fin n)) (hV : ∀ w ∈ V, w + c ∈ K ∧ w + c + d ∈ K) :
    ContinuousOn (fun w ↦ ∫ t in (0 : ℝ)..1, f₁ (w + c + t • d) d) V := by
  have hprod := continuousOn_segment_integral_prod hK_comp hK_conv hf₁
  have hmap : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ (w + c, w + c + d)) := by fun_prop
  refine (hprod.comp hmap.continuousOn hV).congr fun w _ ↦ ?_
  dsimp only [Function.comp_def]; rw [show w + c + d - (w + c) = d by abel]

private lemma angularFourierEuclidean_linear_3 {n : ℕ} {g₁ g₂ g₃ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume) (hg₃ : Integrable g₃ volume)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    angularFourierEuclidean (fun w ↦ g₁ w + g₂ w - g₃ w) ξ =
      angularFourierEuclidean g₁ ξ + angularFourierEuclidean g₂ ξ -
        angularFourierEuclidean g₃ ξ := by
  have h_mul : ∀ {g : EuclideanSpace ℝ (Fin n) → ℂ}, Integrable g volume →
      Integrable (fun x ↦ g x * Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ)) volume := fun hg ↦ by
    have hph : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ)) := by fun_prop
    refine hg.norm.mono' (hg.aestronglyMeasurable.mul hph.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have heq : -Complex.I * (⟪x, ξ⟫_ℝ : ℂ) = (-⟪x, ξ⟫_ℝ : ℝ) * Complex.I := by push_cast; ring
    rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, mul_one]
  have i1 := h_mul hg₁; have i2 := h_mul hg₂; have i3 := h_mul hg₃
  have i12 : Integrable (fun w ↦ g₁ w * Complex.exp (-Complex.I * ⟪w, ξ⟫_ℝ) +
      g₂ w * Complex.exp (-Complex.I * ⟪w, ξ⟫_ℝ)) volume := i1.add i2
  rw [angularFourierEuclidean_apply, angularFourierEuclidean_apply,
    angularFourierEuclidean_apply, angularFourierEuclidean_apply,
    show (fun w ↦ (g₁ w + g₂ w - g₃ w) * Complex.exp (-Complex.I * ⟪w, ξ⟫_ℝ)) =
      fun w ↦ (g₁ w * Complex.exp (-Complex.I * ⟪w, ξ⟫_ℝ) +
        g₂ w * Complex.exp (-Complex.I * ⟪w, ξ⟫_ℝ)) -
        g₃ w * Complex.exp (-Complex.I * ⟪w, ξ⟫_ℝ) by ext w; ring,
    integral_sub i12 i3, integral_add i1 i2]

private lemma indicator_pair_setup {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))} (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M) {η : ℝ}
    {f₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hf₀ : ContinuousOn f₀ (closure M)) (hf₁ : ContinuousOn f₁ (closure M))
    (hchord : ∀ x ∈ frontier M, ∀ v, ‖v‖ = 1 → ∀ τ, 0 < τ → (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) →
      x + τ • v ∈ frontier M → attenuatedChordIntegral η f₀ f₁ x v τ = 0) :
    ∃ (R C₁ : ℝ), 0 ≤ R ∧ Integrable (M.indicator f₀) volume ∧ Integrable (M.indicator f₁) volume ∧
      (∀ x, x ∉ Metric.closedBall 0 R → M.indicator f₀ x = 0) ∧
      (∀ x, x ∉ Metric.closedBall 0 R → M.indicator f₁ x = 0) ∧
      (∀ x, ‖M.indicator f₁ x‖ ≤ C₁) ∧
      (∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v,
        attenuatedRaySlice η (M.indicator f₀) (M.indicator f₁) v y = 0) := by
  obtain ⟨R₀, hMR₀⟩ := hM_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hK : IsCompact (closure M) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hM_bdd.closure
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hf₁
  refine ⟨max R₀ 0, max C₀ 0, le_max_right R₀ 0,
    integrable_indicator_of_isOpen_isBounded_continuousOn hM_open hM_bdd hf₀,
    integrable_indicator_of_isOpen_isBounded_continuousOn hM_open hM_bdd hf₁,
    fun x hx ↦ Set.indicator_of_notMem
      (fun hxM ↦ hx (Metric.closedBall_subset_closedBall (le_max_left R₀ 0) (hMR₀ hxM))) f₀,
    fun x hx ↦ Set.indicator_of_notMem
      (fun hxM ↦ hx (Metric.closedBall_subset_closedBall (le_max_left R₀ 0) (hMR₀ hxM))) f₁,
    fun x ↦ ?_, fun v hv y _ ↦ attenuatedRaySlice_indicator_eq_zero_of_convex hM_open hM_bdd
      hM_conv η hv (fun z hz τ hτ hint hzτ ↦ hchord z hz v hv τ hτ hint hzτ) y⟩
  by_cases hxM : x ∈ M
  · rw [Set.indicator_of_mem hxM]; exact (hC₀ x (subset_closure hxM)).trans (le_max_left C₀ 0)
  · rw [Set.indicator_of_notMem hxM, norm_zero]; exact le_max_right C₀ 0

private lemma exists_line_slice_frontier {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_open : IsOpen M) (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M)
    {c₀ u : EuclideanSpace ℝ (Fin n)} (hc₀ : c₀ ∈ M) (hu : ‖u‖ = 1) :
    ∃ t₁ t₂ : ℝ, t₁ < 0 ∧ 0 < t₂ ∧ {t : ℝ | c₀ + t • u ∈ M} = Set.Ioo t₁ t₂ ∧
      c₀ + t₁ • u ∈ frontier M ∧ c₀ + t₂ • u ∈ frontier M := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ c₀ + t • u
  have hγ_cont : Continuous γ := by fun_prop
  let S : Set ℝ := γ ⁻¹' M
  have h0S : (0 : ℝ) ∈ S := by change c₀ + (0 : ℝ) • u ∈ M; simpa using hc₀
  have hS_conv : Convex ℝ S := fun a ha b hb α β hα hβ hαβ ↦ by
    change c₀ + (α * a + β * b) • u ∈ M
    rw [show c₀ + (α * a + β * b) • u = α • (c₀ + a • u) + β • (c₀ + b • u) by
      ext i; simp; linear_combination c₀.ofLp i * hαβ.symm]
    exact hM_conv ha hb hα hβ hαβ
  obtain ⟨R, hMR⟩ := hM_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have habs : ∀ t ∈ S, |t| ≤ R + ‖c₀‖ := fun t ht ↦ by
    have hmem := mem_closedBall_zero_iff.mp (hMR ht)
    have htri : ‖t • u‖ ≤ ‖c₀ + t • u‖ + ‖c₀‖ := by
      simpa [add_comm] using norm_sub_le (c₀ + t • u) c₀
    rw [norm_smul, Real.norm_eq_abs, hu, mul_one] at htri; linarith
  have hb : BddBelow S := ⟨-(R + ‖c₀‖), fun t ht ↦ by linarith [neg_le_abs t, habs t ht]⟩
  have ha : BddAbove S := ⟨R + ‖c₀‖, fun t ht ↦ (le_abs_self t).trans (habs t ht)⟩
  have hS_eq := eq_Ioo_csInf_csSup_of_isOpen_bdd_convex ⟨0, h0S⟩ (hM_open.preimage hγ_cont)
    hb ha hS_conv
  set t₁ := sInf S; set t₂ := sSup S; have h0_ioo : (0 : ℝ) ∈ Set.Ioo t₁ t₂ := hS_eq ▸ h0S
  have ht₁₂ : t₁ < t₂ := h0_ioo.1.trans h0_ioo.2
  have hcl : ∀ t ∈ Set.Icc t₁ t₂, γ t ∈ closure M := fun t ht ↦ by
    have htc : t ∈ closure S := by rwa [hS_eq, closure_Ioo ht₁₂.ne]
    exact closure_mono (Set.image_preimage_subset γ M)
      (image_closure_subset_closure_image hγ_cont ⟨t, htc, rfl⟩)
  refine ⟨t₁, t₂, h0_ioo.1, h0_ioo.2, hS_eq, ?_, ?_⟩ <;> rw [frontier, hM_open.interior_eq]
  · exact ⟨hcl t₁ ⟨le_rfl, ht₁₂.le⟩, by change t₁ ∉ S; rw [hS_eq]; simp⟩
  · exact ⟨hcl t₂ ⟨ht₁₂.le, le_rfl⟩, by change t₂ ∉ S; rw [hS_eq]; simp⟩
end SegmentHelpers
section DomainPotentialRegularityAndDiff
open Filter InnerProductSpace
open scoped Topology FourierTransform
variable {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
  {f₀ : EuclideanSpace ℝ (Fin n) → ℂ}
  {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}

/-- If $M \subseteq \mathbb{R}^n$ is bounded and convex, $f_0, f_1$ are continuous on
$\overline{M}$, and $x_0 \in \overline{M}$, then $p_{M, \eta, x_0}(f_0, f_1)$ is continuous on
$\overline{M}$ for every $\eta \in \mathbb{R}$. -/
theorem continuousOn_attenuatedDomainPotential (hM_bdd : Bornology.IsBounded M)
    (hM_conv : Convex ℝ M) (η : ℝ) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure M)
    (hf₀ : ContinuousOn f₀ (closure M)) (hf₁ : ContinuousOn f₁ (closure M)) :
    ContinuousOn (attenuatedDomainPotential M η x₀ f₀ f₁) (closure M) := by
  have hK : IsCompact (closure M) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hM_bdd.closure
  by_cases hη : η = 0
  · subst hη
    exact ((continuousOn_segment_integral_prod hK hM_conv.closure hf₁).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx ↦ ⟨hx₀, hx⟩)).congr
      fun _ hx ↦ attenuatedDomainPotential_zero_freq_of_mem_closure x₀ f₀ f₁ hx
  · exact (hf₀.const_mul (Complex.I * η)⁻¹).congr fun _ hx ↦
      attenuatedDomainPotential_of_ne_zero_of_mem_closure hη x₀ f₀ f₁ hx

/-- Zeroth-order potential relation ($n \ge 2$): on an open bounded convex domain $M \subseteq
\mathbb{R}^n$, if $(f_0, f_1)$ is continuous on $\overline{M}$ and has vanishing chord integrals
along all boundary-to-boundary chords of $M$, then $f_0(x) = i \eta p_{M, \eta, x_0}(f_0, f_1)(x)$
for all $x_0 \in \mathbb{R}^n$ and $x \in \overline{M}$. -/
theorem eq_I_mul_attenuatedDomainPotential_of_chord_eq_zero (hn : 2 ≤ n) (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M) {η : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (hf₀ : ContinuousOn f₀ (closure M)) (hf₁ : ContinuousOn f₁ (closure M))
    (hchord : ∀ x ∈ frontier M, ∀ v, ‖v‖ = 1 → ∀ τ, 0 < τ → (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) →
      x + τ • v ∈ frontier M → attenuatedChordIntegral η f₀ f₁ x v τ = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure M) :
    f₀ x = Complex.I * η * attenuatedDomainPotential M η x₀ f₀ f₁ x := by
  by_cases hη : η = 0
  · subst hη; simp only [Complex.ofReal_zero, mul_zero, zero_mul]
    obtain ⟨R, _, hR, hg₀_int, hg₁_int, hg₀_supp, hg₁_supp, _, hslice⟩ :=
      indicator_pair_setup hM_open hM_bdd hM_conv hf₀ hf₁ hchord
    let g₀ := M.indicator f₀
    have hfour_ne : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
        angularFourierEuclidean g₀ ξ = 0 := fun ξ hξ ↦ by
      have hrad := fourier_radial_of_attenuatedRaySlice_eq_zero hn hR hg₀_int hg₁_int
        hg₀_supp hg₁_supp hslice ξ ξ
      rw [Complex.ofReal_zero, zero_mul, real_inner_self_eq_norm_sq] at hrad
      exact (mul_eq_zero.mp hrad.symm).resolve_left
        (by exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hξ)).ne')
    have hcont_four : Continuous (angularFourierEuclidean g₀) := by
      rw [funext (angularFourierEuclidean_eq_fourier g₀)]
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hg₀_int).comp (by fun_prop)
    have hfour_all : ∀ ξ : EuclideanSpace ℝ (Fin n), angularFourierEuclidean g₀ ξ = 0 := fun ξ ↦ by
      by_cases hξ : ξ = 0
      · subst hξ
        let u₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
        have hseq_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • u₀) atTop (𝓝 0) := by
          simpa [one_div, zero_smul] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const u₀
        have hseq0 : ∀ k : ℕ, angularFourierEuclidean g₀ (((k : ℝ) + 1)⁻¹ • u₀) = 0 := fun k ↦
          hfour_ne _ (smul_ne_zero (inv_ne_zero (by positivity)) (by simp [u₀]))
        exact tendsto_nhds_unique (hcont_four.tendsto 0 |>.comp hseq_lim)
          (by simp_rw [Function.comp_def, hseq0]; exact tendsto_const_nhds)
      · exact hfour_ne ξ hξ
    have hg₀_ae := ae_eq_zero_of_integrable_of_angularFourierEuclidean_eq_zero hg₀_int hfour_all
    have hf₀_M : Set.EqOn f₀ 0 M := fun w hw ↦ eq_zero_of_ae_eq_zero_of_eqOn_open hM_open hg₀_ae
      (fun _ hy ↦ Set.indicator_of_mem hy f₀) (hf₀.mono subset_closure) hw
    exact hf₀_M.of_subset_closure hf₀ continuousOn_const subset_closure Set.Subset.rfl hx
  · rw [attenuatedDomainPotential_of_ne_zero_of_mem_closure hη x₀ f₀ f₁ hx, ← mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hη)), one_mul]

/-- Closed-triangle segment identity on interior vertices: under vanishing boundary-to-boundary
complex-attenuated chord integrals on an open bounded convex domain $M \subseteq \mathbb{R}^n$, for
all $w_0, a', b' \in M$, $\int_0^1 f_1(w_0 + t(a' - w_0))(a' - w_0)\,dt +
\int_0^1 f_1(a' + t(b' - a'))(b' - a')\,dt = \int_0^1 f_1(w_0 + t(b' - w_0))(b' - w_0)\,dt$. -/
theorem segment_triangle_eq_of_chord_eq_zero (hM_open : IsOpen M) (hM_bdd : Bornology.IsBounded M)
    (hM_conv : Convex ℝ M) {η : ℝ} (hf₀ : ContinuousOn f₀ (closure M))
    (hf₁ : ContinuousOn f₁ (closure M))
    (hchord : ∀ x ∈ frontier M, ∀ v, ‖v‖ = 1 → ∀ τ, 0 < τ → (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) →
      x + τ • v ∈ frontier M → attenuatedChordIntegral η f₀ f₁ x v τ = 0)
    {w₀ a' b' : EuclideanSpace ℝ (Fin n)} (hw₀ : w₀ ∈ M) (ha' : a' ∈ M) (hb' : b' ∈ M) :
    (∫ t in (0 : ℝ)..1, f₁ (w₀ + t • (a' - w₀)) (a' - w₀)) +
      (∫ t in (0 : ℝ)..1, f₁ (a' + t • (b' - a')) (b' - a')) =
      ∫ t in (0 : ℝ)..1, f₁ (w₀ + t • (b' - w₀)) (b' - w₀) := by
  obtain ⟨R, C₁, hR, hg₀_int, hg₁_int, _, hg₁_supp, hg₁_bdd, hslice⟩ :=
    indicator_pair_setup hM_open hM_bdd hM_conv hf₀ hf₁ hchord
  let g₁ := M.indicator f₁; let u := a' - w₀; let v := b' - a'
  have huv : u + v = b' - w₀ := by dsimp only [u, v]; abel
  have hclm : ∀ d : EuclideanSpace ℝ (Fin n), Integrable (fun x ↦ g₁ x d) volume ∧
      (∀ x, x ∉ Metric.closedBall 0 R → g₁ x d = 0) ∧ (∃ K, ∀ x, ‖g₁ x d‖ ≤ K) := fun d ↦
    ⟨(ContinuousLinearMap.apply ℝ ℂ d).integrable_comp hg₁_int,
      fun x hx ↦ by simp [g₁, hg₁_supp x hx],
      ⟨C₁ * ‖d‖, fun x ↦ (ContinuousLinearMap.le_opNorm (g₁ x) d).trans
        (mul_le_mul_of_nonneg_right (hg₁_bdd x) (norm_nonneg d))⟩⟩
  rcases hclm u with ⟨hu_int, hu_supp, hu_bdd⟩; rcases hclm v with ⟨hv_int, hv_supp, hv_bdd⟩
  rcases hclm (u + v) with ⟨huv_int, huv_supp, huv_bdd⟩
  let Su := fun w : EuclideanSpace ℝ (Fin n) ↦ ∫ t in (0 : ℝ)..1, g₁ (w + t • u) u
  let Sv := fun w : EuclideanSpace ℝ (Fin n) ↦ ∫ t in (0 : ℝ)..1, g₁ (w + t • v) v
  let Suv := fun w : EuclideanSpace ℝ (Fin n) ↦ ∫ t in (0 : ℝ)..1, g₁ (w + t • (u + v)) (u + v)
  set Ψ := fun w : EuclideanSpace ℝ (Fin n) ↦ Su w + Sv (w + u) - Suv w
  have iSu := integrable_segment_integral_of_support_closedBall hu_int hu_supp hu_bdd u
  have iSv := integrable_segment_integral_of_support_closedBall hv_int hv_supp hv_bdd v
  have iSvu := integrable_add_right_euclidean iSv u
  have iSuv := integrable_segment_integral_of_support_closedBall huv_int huv_supp huv_bdd (u + v)
  have hΨ_four : ∀ ξ : EuclideanSpace ℝ (Fin n), angularFourierEuclidean Ψ ξ = 0 := fun ξ ↦ by
    rw [angularFourierEuclidean_linear_3 iSu iSvu iSuv ξ, angularFourierEuclidean_add_right Sv u ξ,
      angularFourierEuclidean_segment_integral_of_support_closedBall hu_int hu_supp hu_bdd u ξ,
      angularFourierEuclidean_segment_integral_of_support_closedBall hv_int hv_supp hv_bdd v ξ,
      angularFourierEuclidean_segment_integral_of_support_closedBall huv_int huv_supp huv_bdd
        (u + v) ξ,
      ← angularVectorFourierEuclidean_clm_apply hg₁_int ξ u,
      ← angularVectorFourierEuclidean_clm_apply hg₁_int ξ v,
      ← angularVectorFourierEuclidean_clm_apply hg₁_int ξ (u + v), map_add]
    set Au := angularVectorFourierEuclidean g₁ ξ u; set Av := angularVectorFourierEuclidean g₁ ξ v
    have hcurl : (⟪v, ξ⟫_ℝ : ℂ) * Au = (⟪u, ξ⟫_ℝ : ℂ) * Av :=
      fourier_curl_of_attenuatedRaySlice_eq_zero hR hg₀_int hg₁_int hg₁_supp hslice ξ u v
    by_cases huξ : ⟪u, ξ⟫_ℝ = 0
    · have hin_uv : ⟪u + v, ξ⟫_ℝ = ⟪v, ξ⟫_ℝ := by rw [inner_add_left, huξ, zero_add]
      rw [huξ, Complex.ofReal_zero, zero_mul] at hcurl
      rw [hin_uv]; simp only [huξ, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        intervalIntegral.integral_const, sub_zero, one_smul, one_mul]
      by_cases hvξ : ⟪v, ξ⟫_ℝ = 0
      · simp [hvξ]
      · rw [(mul_eq_zero.mp hcurl).resolve_left (Complex.ofReal_ne_zero.mpr hvξ)]; ring
    · apply (mul_eq_zero_iff_left
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr huξ))).mp
      have h1 := theta_mul_integral_exp ⟪u, ξ⟫_ℝ; have h2 := theta_mul_integral_exp ⟪v, ξ⟫_ℝ
      have h3 := theta_mul_integral_exp ⟪u + v, ξ⟫_ℝ
      have hexp_add : Complex.exp (Complex.I * ⟪u + v, ξ⟫_ℝ) =
          Complex.exp (Complex.I * ⟪u, ξ⟫_ℝ) * Complex.exp (Complex.I * ⟪v, ξ⟫_ℝ) := by
        rw [← Complex.exp_add, inner_add_left]; congr 1; push_cast; ring
      have hin_add : (⟪u + v, ξ⟫_ℝ : ℂ) = (⟪u, ξ⟫_ℝ : ℂ) + (⟪v, ξ⟫_ℝ : ℂ) := by
        rw [inner_add_left]; push_cast; rfl
      rw [hexp_add, hin_add] at h3; rw [hin_add]
      linear_combination Au * h1 -
        Complex.I * Complex.exp (Complex.I * ⟪u, ξ⟫_ℝ) *
          (∫ t in (0 : ℝ)..1, Complex.exp (Complex.I * t * ⟪v, ξ⟫_ℝ)) * hcurl +
        Complex.exp (Complex.I * ⟪u, ξ⟫_ℝ) * Au * h2 +
        Complex.I * (∫ t in (0 : ℝ)..1, Complex.exp (Complex.I * t *
          ((⟪u, ξ⟫_ℝ : ℂ) + (⟪v, ξ⟫_ℝ : ℂ)))) * hcurl - Au * h3
  have hΨ_ae := ae_eq_zero_of_integrable_of_angularFourierEuclidean_eq_zero
    ((iSu.add iSvu).sub iSuv) hΨ_four
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    M ∩ ((fun w ↦ w + u) ⁻¹' M) ∩ ((fun w ↦ w + (u + v)) ⁻¹' M)
  have hU_open : IsOpen U :=
    (hM_open.inter (hM_open.preimage (by fun_prop))).inter (hM_open.preimage (by fun_prop))
  have hw₀U : w₀ ∈ U := ⟨⟨hw₀, by change w₀ + u ∈ M; dsimp only [u]; rwa [add_sub_cancel]⟩,
    by change w₀ + (u + v) ∈ M; rw [huv, add_sub_cancel]; exact hb'⟩
  let Ψ_f : EuclideanSpace ℝ (Fin n) → ℂ := fun w ↦
    (∫ t in (0 : ℝ)..1, f₁ (w + t • u) u) + (∫ t in (0 : ℝ)..1, f₁ (w + u + t • v) v) -
      ∫ t in (0 : ℝ)..1, f₁ (w + t • (u + v)) (u + v)
  have hΨ_eqU : Set.EqOn Ψ Ψ_f U := fun w ⟨⟨hw1, hw2⟩, hw3⟩ ↦ by
    have hseg : ∀ (c d : EuclideanSpace ℝ (Fin n)), c ∈ M → c + d ∈ M →
        (∫ t in (0 : ℝ)..1, g₁ (c + t • d) d) = ∫ t in (0 : ℝ)..1, f₁ (c + t • d) d :=
      fun c d hc hcd ↦ intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hm : c + t • d ∈ M := by
          simpa [add_sub_cancel_left] using line_mem_of_convex hM_conv hc hcd ht
        dsimp only [g₁]; rw [Set.indicator_of_mem hm]
    dsimp only [Ψ, Ψ_f, Su, Sv, Suv]
    rw [hseg w u hw1 hw2, hseg (w + u) v hw2 (by rwa [add_assoc]), hseg w (u + v) hw1 hw3]
  have hK : IsCompact (closure M) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hM_bdd.closure
  have hΨ_f_contU : ContinuousOn Ψ_f U := by
    have c1 : ContinuousOn (fun w ↦ ∫ t in (0 : ℝ)..1, f₁ (w + t • u) u) U :=
      (continuousOn_segment_shift (V := U) hK hM_conv.closure hf₁ 0 u fun w ⟨⟨h1, h2⟩, _⟩ ↦
        ⟨by simpa using subset_closure (s := M) h1,
         by simpa using subset_closure (s := M) (a := w + u) h2⟩).congr fun _ _ ↦ by simp
    have c2 : ContinuousOn (fun w ↦ ∫ t in (0 : ℝ)..1, f₁ (w + u + t • v) v) U :=
      continuousOn_segment_shift (V := U) hK hM_conv.closure hf₁ u v fun w ⟨⟨_, h2⟩, h3⟩ ↦
        ⟨subset_closure (s := M) (a := w + u) h2,
         by rw [add_assoc]; exact subset_closure (s := M) (a := w + (u + v)) h3⟩
    have c3 : ContinuousOn (fun w ↦ ∫ t in (0 : ℝ)..1, f₁ (w + t • (u + v)) (u + v)) U :=
      (continuousOn_segment_shift (V := U) hK hM_conv.closure hf₁ 0 (u + v) fun w ⟨⟨h1, _⟩, h3⟩ ↦
        ⟨by simpa using subset_closure (s := M) h1,
         by simpa using subset_closure (s := M) (a := w + (u + v)) h3⟩).congr fun _ _ ↦ by simp
    exact (c1.add c2).sub c3
  have h0 := eq_zero_of_ae_eq_zero_of_eqOn_open hU_open hΨ_ae hΨ_eqU hΨ_f_contU hw₀U
  dsimp only [Ψ_f] at h0
  rw [show w₀ + u = a' from add_sub_cancel w₀ a', huv] at h0; exact sub_eq_zero.mp h0

private lemma ae_eq_zero_radial_diff (hn : 2 ≤ n) (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M) {η : ℝ} (hη : η ≠ 0)
    (hf₀ : ContinuousOn f₀ (closure M)) (hf₁ : ContinuousOn f₁ (closure M))
    (hchord : ∀ x ∈ frontier M, ∀ v, ‖v‖ = 1 → ∀ τ, 0 < τ → (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) →
      x + τ • v ∈ frontier M → attenuatedChordIntegral η f₀ f₁ x v τ = 0)
    (z : EuclideanSpace ℝ (Fin n)) :
    (fun w ↦ (Complex.I * η)⁻¹ * M.indicator f₀ (w + z) -
      (Complex.I * η)⁻¹ * M.indicator f₀ w -
      ∫ t in (0 : ℝ)..1, M.indicator f₁ (w + t • z) z) =ᵐ[volume] 0 := by
  obtain ⟨R, C₁, hR, hg₀_int, hg₁_int, hg₀_supp, hg₁_supp, hg₁_bdd, hslice⟩ :=
    indicator_pair_setup hM_open hM_bdd hM_conv hf₀ hf₁ hchord
  let g₀ := M.indicator f₀; let g₁ := M.indicator f₁
  have hz_int : Integrable (fun x ↦ g₁ x z) volume :=
    (ContinuousLinearMap.apply ℝ ℂ z).integrable_comp hg₁_int
  have hz_supp : ∀ x, x ∉ Metric.closedBall 0 R → g₁ x z = 0 :=
    fun x hx ↦ by simp [g₁, hg₁_supp x hx]
  have hz_bdd : ∃ K, ∀ x, ‖g₁ x z‖ ≤ K :=
    ⟨C₁ * ‖z‖, fun x ↦ (ContinuousLinearMap.le_opNorm (g₁ x) z).trans
      (mul_le_mul_of_nonneg_right (hg₁_bdd x) (norm_nonneg z))⟩
  let g_shift := fun w : EuclideanSpace ℝ (Fin n) ↦ (Complex.I * η)⁻¹ * g₀ (w + z)
  let g_base := fun w : EuclideanSpace ℝ (Fin n) ↦ -(Complex.I * η)⁻¹ * g₀ w
  let g_seg := fun w : EuclideanSpace ℝ (Fin n) ↦ ∫ t in (0 : ℝ)..1, g₁ (w + t • z) z
  have i1 : Integrable g_shift volume :=
    (integrable_add_right_euclidean hg₀_int z).const_mul (Complex.I * η)⁻¹
  have i2 : Integrable g_base volume := hg₀_int.const_mul (-(Complex.I * η)⁻¹)
  have i3 : Integrable g_seg volume :=
    integrable_segment_integral_of_support_closedBall hz_int hz_supp hz_bdd z
  rw [show (fun w ↦ (Complex.I * η)⁻¹ * g₀ (w + z) - (Complex.I * η)⁻¹ * g₀ w -
      ∫ t in (0 : ℝ)..1, g₁ (w + t • z) z) = fun w ↦ g_shift w + g_base w - g_seg w by
    ext w; dsimp only [g_shift, g_base, g_seg]; ring]
  refine ae_eq_zero_of_integrable_of_angularFourierEuclidean_eq_zero ((i1.add i2).sub i3)
    fun ξ ↦ ?_
  have hIη : Complex.I * (η : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hη)
  apply (mul_eq_zero_iff_left hIη).mp
  rw [angularFourierEuclidean_linear_3 i1 i2 i3 ξ]
  have hc_mul : ∀ (c : ℂ) (h : EuclideanSpace ℝ (Fin n) → ℂ),
      angularFourierEuclidean (fun w ↦ c * h w) ξ = c * angularFourierEuclidean h ξ := fun c h ↦ by
    rw [angularFourierEuclidean_apply, angularFourierEuclidean_apply, ← integral_const_mul]
    congr 1 with w; ring
  rw [hc_mul, hc_mul, angularFourierEuclidean_add_right g₀ z ξ,
    angularFourierEuclidean_segment_integral_of_support_closedBall hz_int hz_supp hz_bdd z ξ,
    ← angularVectorFourierEuclidean_clm_apply hg₁_int ξ z]
  have hrad := fourier_radial_of_attenuatedRaySlice_eq_zero hn hR hg₀_int hg₁_int
    hg₀_supp hg₁_supp hslice ξ z
  rw [real_inner_comm z ξ] at hrad
  linear_combination
    (Complex.exp (Complex.I * ⟪z, ξ⟫_ℝ) - 1) * angularFourierEuclidean g₀ ξ * mul_inv_cancel₀ hIη -
      Complex.I * (∫ t in (0 : ℝ)..1, Complex.exp (Complex.I * t * ⟪z, ξ⟫_ℝ)) * hrad -
      angularFourierEuclidean g₀ ξ * theta_mul_integral_exp ⟪z, ξ⟫_ℝ

/-- Segment line-integral difference formula on $\overline{M}$ ($n \ge 2$): on an open bounded
convex domain $M \subseteq \mathbb{R}^n$ with $x_0 \in \overline{M}$, if $(f_0, f_1)$ is continuous
on $\overline{M}$ and has vanishing boundary-to-boundary complex-attenuated chord integrals, then
for all $a, b \in \overline{M}$, $p_{M, \eta, x_0}(f_0, f_1)(b) - p_{M, \eta, x_0}(f_0, f_1)(a) =
\int_0^1 f_1(a + t(b - a))(b - a)\,dt$. -/
theorem attenuatedDomainPotential_sub_eq_segment_integral (hn : 2 ≤ n) (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M) (η : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure M)
    (hf₀ : ContinuousOn f₀ (closure M)) (hf₁ : ContinuousOn f₁ (closure M))
    (hchord : ∀ x ∈ frontier M, ∀ v, ‖v‖ = 1 → ∀ τ, 0 < τ → (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) →
      x + τ • v ∈ frontier M → attenuatedChordIntegral η f₀ f₁ x v τ = 0)
    {a b : EuclideanSpace ℝ (Fin n)} (ha : a ∈ closure M) (hb : b ∈ closure M) :
    attenuatedDomainPotential M η x₀ f₀ f₁ b - attenuatedDomainPotential M η x₀ f₀ f₁ a =
      ∫ t in (0 : ℝ)..1, f₁ (a + t • (b - a)) (b - a) := by
  set p := attenuatedDomainPotential M η x₀ f₀ f₁
  have hK : IsCompact (closure M) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hM_bdd.closure
  have hprod := continuousOn_segment_integral_prod hK hM_conv.closure hf₁
  have hp_cont := continuousOn_attenuatedDomainPotential hM_bdd hM_conv η hx₀ hf₀ hf₁
  have hint_M : Set.EqOn
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p q.2 - p q.1)
      (fun q ↦ ∫ t in (0 : ℝ)..1, f₁ (q.1 + t • (q.2 - q.1)) (q.2 - q.1)) (M ×ˢ M) := by
    rintro ⟨a', b'⟩ ⟨ha' : a' ∈ M, hb' : b' ∈ M⟩
    by_cases hη : η = 0
    · subst hη
      have h_on_M : Set.EqOn
          (fun w ↦ (∫ t in (0 : ℝ)..1, f₁ (w + t • (b' - w)) (b' - w)) -
            ∫ t in (0 : ℝ)..1, f₁ (w + t • (a' - w)) (a' - w))
          (fun _ ↦ ∫ t in (0 : ℝ)..1, f₁ (a' + t • (b' - a')) (b' - a')) M := fun w hw ↦ by
        linear_combination -(segment_triangle_eq_of_chord_eq_zero hM_open hM_bdd hM_conv hf₀ hf₁
          hchord hw ha' hb')
      have h_cont_w : ContinuousOn
          (fun w ↦ (∫ t in (0 : ℝ)..1, f₁ (w + t • (b' - w)) (b' - w)) -
            ∫ t in (0 : ℝ)..1, f₁ (w + t • (a' - w)) (a' - w)) (closure M) :=
        (hprod.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hw ↦ ⟨hw, subset_closure hb'⟩)).sub
        (hprod.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hw ↦ ⟨hw, subset_closure ha'⟩))
      have hx₀_eq := h_on_M.of_subset_closure h_cont_w continuousOn_const subset_closure
        Set.Subset.rfl hx₀
      dsimp only [p]
      rw [attenuatedDomainPotential_zero_freq_of_mem_closure x₀ f₀ f₁ (subset_closure hb'),
        attenuatedDomainPotential_zero_freq_of_mem_closure x₀ f₀ f₁ (subset_closure ha')]
      exact hx₀_eq
    · let z := b' - a'
      have hΔ_ae := ae_eq_zero_radial_diff hn hM_open hM_bdd hM_conv hη hf₀ hf₁ hchord z
      let U : Set (EuclideanSpace ℝ (Fin n)) := M ∩ ((fun w ↦ w + z) ⁻¹' M)
      have hU_open : IsOpen U := hM_open.inter (hM_open.preimage (by fun_prop))
      have ha'U : a' ∈ U := ⟨ha', by change a' + z ∈ M; dsimp only [z]; rwa [add_sub_cancel]⟩
      set Δ_M := fun w : EuclideanSpace ℝ (Fin n) ↦
        (Complex.I * η)⁻¹ * M.indicator f₀ (w + z) - (Complex.I * η)⁻¹ * M.indicator f₀ w -
          ∫ t in (0 : ℝ)..1, M.indicator f₁ (w + t • z) z
      let Δ_f := fun w : EuclideanSpace ℝ (Fin n) ↦
        (Complex.I * η)⁻¹ * f₀ (w + z) - (Complex.I * η)⁻¹ * f₀ w -
          ∫ t in (0 : ℝ)..1, f₁ (w + t • z) z
      have hΔ_eqU : Set.EqOn Δ_M Δ_f U := fun w ⟨hw1, hw2⟩ ↦ by
        have hw2' : w + z ∈ M := hw2
        have hw3 : (∫ t in (0 : ℝ)..1, M.indicator f₁ (w + t • z) z) =
            ∫ t in (0 : ℝ)..1, f₁ (w + t • z) z :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [Set.uIcc_of_le zero_le_one] at ht
            have hm : w + t • z ∈ M := by
              simpa [add_sub_cancel_left] using line_mem_of_convex hM_conv hw1 hw2' ht
            rw [Set.indicator_of_mem hm]
        dsimp only [Δ_M, Δ_f]; rw [Set.indicator_of_mem hw2' f₀, Set.indicator_of_mem hw1 f₀, hw3]
      have hΔ_f_contU : ContinuousOn Δ_f U := by
        have c1 : ContinuousOn (fun w ↦ (Complex.I * η)⁻¹ * f₀ (w + z)) U :=
          (hf₀.comp (s := U) (by fun_prop) (fun w hw ↦
            subset_closure (s := M) (a := w + z) hw.2)).const_mul (Complex.I * η)⁻¹
        have c2 : ContinuousOn (fun w ↦ (Complex.I * η)⁻¹ * f₀ w) U :=
          (ContinuousOn.mono hf₀ fun _ (hw : _ ∈ U) ↦ subset_closure (s := M) hw.1).const_mul
            (Complex.I * η)⁻¹
        have c3 : ContinuousOn (fun w ↦ ∫ t in (0 : ℝ)..1, f₁ (w + t • z) z) U :=
          (continuousOn_segment_shift (V := U) hK hM_conv.closure hf₁ 0 z fun w hw ↦
            ⟨by simpa using subset_closure (s := M) hw.1,
             by simpa using subset_closure (s := M) (a := w + z) hw.2⟩).congr fun _ _ ↦ by simp
        exact (c1.sub c2).sub c3
      have h0 := eq_zero_of_ae_eq_zero_of_eqOn_open hU_open hΔ_ae hΔ_eqU hΔ_f_contU ha'U
      dsimp only [Δ_f, z] at h0; rw [add_sub_cancel] at h0; dsimp only [p]
      rw [attenuatedDomainPotential_of_ne_zero_of_mem_closure hη x₀ f₀ f₁ (subset_closure hb'),
        attenuatedDomainPotential_of_ne_zero_of_mem_closure hη x₀ f₀ f₁ (subset_closure ha')]
      exact sub_eq_zero.mp h0
  have hcont_lhs : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p q.2 - p q.1)
      (closure M ×ˢ closure M) :=
    (hp_cont.comp (s := closure M ×ˢ closure M) continuous_snd.continuousOn (fun _ hq ↦ hq.2)).sub
      (hp_cont.comp (s := closure M ×ˢ closure M) continuous_fst.continuousOn (fun _ hq ↦ hq.1))
  exact Set.EqOn.of_subset_closure (s := M ×ˢ M) (t := closure M ×ˢ closure M) (x := (a, b))
    hint_M hcont_lhs hprod (Set.prod_mono subset_closure subset_closure)
    (by rw [closure_prod_eq]) ⟨ha, hb⟩

/-- Fréchet differentiability within $\overline{M}$ ($n \ge 2$): under the hypotheses of
`attenuatedDomainPotential_sub_eq_segment_integral`, $p_{M, \eta, x_0}(f_0, f_1)$ has Fréchet
derivative $f_1(x)$ within $\overline{M}$ at every $x \in \overline{M}$. -/
theorem hasFDerivWithinAt_attenuatedDomainPotential (hn : 2 ≤ n) (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M) (η : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure M)
    (hf₀ : ContinuousOn f₀ (closure M)) (hf₁ : ContinuousOn f₁ (closure M))
    (hchord : ∀ x ∈ frontier M, ∀ v, ‖v‖ = 1 → ∀ τ, 0 < τ → (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) →
      x + τ • v ∈ frontier M → attenuatedChordIntegral η f₀ f₁ x v τ = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure M) :
    HasFDerivWithinAt (attenuatedDomainPotential M η x₀ f₀ f₁) (f₁ x) (closure M) x := by
  set p := attenuatedDomainPotential M η x₀ f₀ f₁
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf₁ x hx) c hc
  refine Filter.eventually_of_mem (inter_mem_nhdsWithin (closure M) (Metric.ball_mem_nhds x hδ_pos))
    fun y ⟨hy_cl, hy_ball⟩ ↦ ?_
  have hsub := attenuatedDomainPotential_sub_eq_segment_integral hn hM_open hM_bdd hM_conv η hx₀
    hf₀ hf₁ hchord hx hy_cl
  have hmaps : Set.MapsTo (fun t : ℝ ↦ x + t • (y - x)) (Set.Icc 0 1) (closure M) :=
    fun _ ht ↦ line_mem_of_convex hM_conv.closure hx hy_cl ht
  have hint_y : IntervalIntegrable (fun t : ℝ ↦ f₁ (x + t • (y - x)) (y - x)) volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ ℂ (y - x)).continuous.comp_continuousOn
      (hf₁.comp (by fun_prop) hmaps)).intervalIntegrable_of_Icc zero_le_one
  change ‖p y - p x - f₁ x (y - x)‖ ≤ c * ‖y - x‖
  rw [hsub, show f₁ x (y - x) = ∫ t in (0 : ℝ)..1, f₁ x (y - x) by simp,
    ← intervalIntegral.integral_sub hint_y intervalIntegrable_const]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := c * ‖y - x‖)
    (f := fun t : ℝ ↦ f₁ (x + t • (y - x)) (y - x) - f₁ x (y - x)) fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hdist : dist (x + t • (y - x)) x < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        have hdy : ‖y - x‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hy_ball
        exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by rwa [one_mul])
      rw [show f₁ (x + t • (y - x)) (y - x) - f₁ x (y - x) =
        (f₁ (x + t • (y - x)) - f₁ x) (y - x) by simp]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (dist_eq_norm (f₁ (x + t • (y - x))) (f₁ x) ▸
          (hδ (hmaps ⟨ht.1.le, ht.2⟩) hdist).le) (norm_nonneg _))
  simpa using hnorm

/-- Interior Fréchet differentiability on $M$ ($n \ge 2$): under the hypotheses of
`attenuatedDomainPotential_sub_eq_segment_integral`, $p_{M, \eta, x_0}(f_0, f_1)$ has Fréchet
derivative $f_1(x)$ at every interior point $x \in M$. -/
theorem hasFDerivAt_attenuatedDomainPotential (hn : 2 ≤ n) (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M) (η : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure M)
    (hf₀ : ContinuousOn f₀ (closure M)) (hf₁ : ContinuousOn f₁ (closure M))
    (hchord : ∀ x ∈ frontier M, ∀ v, ‖v‖ = 1 → ∀ τ, 0 < τ → (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) →
      x + τ • v ∈ frontier M → attenuatedChordIntegral η f₀ f₁ x v τ = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ M) :
    HasFDerivAt (attenuatedDomainPotential M η x₀ f₀ f₁) (f₁ x) x :=
  (hasFDerivWithinAt_attenuatedDomainPotential hn hM_open hM_bdd hM_conv η hx₀ hf₀ hf₁ hchord
    (subset_closure hx)).hasFDerivAt (Filter.mem_of_superset (hM_open.mem_nhds hx) subset_closure)

private lemma frontier_eq_zero_zero_freq (hn : 2 ≤ n) (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier M)
    (hf₀ : ContinuousOn f₀ (closure M)) (hf₁ : ContinuousOn f₁ (closure M))
    (hchord : ∀ y ∈ frontier M, ∀ v, ‖v‖ = 1 → ∀ τ, 0 < τ → (∀ s ∈ Set.Ioo 0 τ, y + s • v ∈ M) →
      y + τ • v ∈ frontier M → attenuatedChordIntegral 0 f₀ f₁ y v τ = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier M) :
    attenuatedDomainPotential M 0 x₀ f₀ f₁ x = 0 := by
  have hx₀_cl : x₀ ∈ closure M := frontier_subset_closure hx₀
  have hx_cl : x ∈ closure M := frontier_subset_closure hx
  obtain ⟨c₀, hc₀⟩ : M.Nonempty := closure_nonempty_iff.mp ⟨x₀, hx₀_cl⟩
  have hc₀_int : c₀ ∈ interior M := by rwa [hM_open.interior_eq]
  set p := attenuatedDomainPotential M 0 x₀ f₀ f₁
  have hpx₀ : p x₀ = 0 := by
    dsimp only [p]; rw [attenuatedDomainPotential_zero_freq_of_mem_closure x₀ f₀ f₁ hx₀_cl]; simp
  have hp_combo : ∀ {A Q : EuclideanSpace ℝ (Fin n)}, A ∈ frontier M → Q ∈ frontier M →
      (∃ θ₀ ∈ Set.Ioo (0 : ℝ) 1, (1 - θ₀) • A + θ₀ • Q ∈ M) → p A = p Q := by
    intro A Q hA hQ ⟨θ₀, hθ₀, hwM⟩
    by_cases hAQ : A = Q
    · rw [hAQ]
    · let L := ‖Q - A‖; have hL_pos : 0 < L := norm_sub_pos_iff.mpr (Ne.symm hAQ)
      let v := L⁻¹ • (Q - A)
      have hv_norm : ‖v‖ = 1 := by
        dsimp only [v]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL_pos, inv_mul_cancel₀ hL_pos.ne']
      have hALv : A + L • v = Q := by ext i; dsimp only [v]; simp; field_simp [hL_pos.ne']; ring
      have hint : ∀ s ∈ Set.Ioo 0 L, A + s • v ∈ M := fun s hs ↦ by
        let t := s / L
        have ht0 : 0 < t := div_pos hs.1 hL_pos; have ht1 : t < 1 := (div_lt_one hL_pos).mpr hs.2
        rw [show A + s • v = (1 - t) • A + t • Q by
          ext i; dsimp only [v, t]; simp; field_simp [hL_pos.ne']; ring, ← hM_open.interior_eq]
        have hw_int : (1 - θ₀) • A + θ₀ • Q ∈ interior M := by rwa [hM_open.interior_eq]
        rcases lt_trichotomy t θ₀ with ht_lt | rfl | ht_gt
        · let α := t / θ₀
          have hα0 : 0 < α := div_pos ht0 hθ₀.1; have hα1 : α < 1 := (div_lt_one hθ₀.1).mpr ht_lt
          rw [show (1 - t) • A + t • Q = (1 - α) • A + α • ((1 - θ₀) • A + θ₀ • Q) by
            ext i; dsimp only [α]; simp; field_simp [hθ₀.1.ne']; ring]
          exact hM_conv.combo_closure_interior_mem_interior (frontier_subset_closure hA) hw_int
            (sub_nonneg.mpr hα1.le) hα0 (sub_add_cancel 1 α)
        · exact hw_int
        · let β := (1 - t) / (1 - θ₀); have h1θ₀ : 0 < 1 - θ₀ := sub_pos.mpr hθ₀.2
          have hβ0 : 0 < β := div_pos (sub_pos.mpr ht1) h1θ₀
          have hβ1 : β < 1 := (div_lt_one h1θ₀).mpr (by linarith)
          rw [show (1 - t) • A + t • Q = β • ((1 - θ₀) • A + θ₀ • Q) + (1 - β) • Q by
            ext i; dsimp only [β]; simp; field_simp [h1θ₀.ne']; ring]
          exact hM_conv.combo_interior_closure_mem_interior hw_int (frontier_subset_closure hQ)
            hβ0 (sub_nonneg.mpr hβ1.le) (add_sub_cancel β 1)
      have hdiff := attenuatedDomainPotential_sub_eq_segment_integral hn hM_open hM_bdd hM_conv 0
        hx₀_cl hf₀ hf₁ hchord (frontier_subset_closure hA) (frontier_subset_closure hQ)
      have hf₀_zero : ∀ z ∈ closure M, f₀ z = 0 := fun z hz ↦ by
        simpa using eq_I_mul_attenuatedDomainPotential_of_chord_eq_zero hn hM_open hM_bdd hM_conv x₀
          hf₀ hf₁ hchord hz
      have hchord0 := hchord A hA v hv_norm L hL_pos hint (hALv ▸ hQ)
      rw [attenuatedChordIntegral_apply] at hchord0
      have h_scale := intervalIntegral.integral_comp_mul_right
        (fun s ↦ Complex.exp (Complex.I * (0 : ℝ) * s) * (f₀ (A + s • v) + f₁ (A + s • v) v))
        hL_pos.ne' (a := 0) (b := 1)
      rw [zero_mul, one_mul, hchord0, smul_zero] at h_scale
      have hseg0 : (∫ t in (0 : ℝ)..1, f₁ (A + t • (Q - A)) (Q - A)) = 0 := by
        have hcongr : (∫ t in (0 : ℝ)..1, f₁ (A + t • (Q - A)) (Q - A)) = L • ∫ t in (0 : ℝ)..1,
            Complex.exp (Complex.I * (0 : ℝ) * ((t * L : ℝ) : ℂ)) *
              (f₀ (A + (t * L) • v) + f₁ (A + (t * L) • v) v) := by
          rw [Complex.real_smul, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le zero_le_one] at ht
          have h1 : (t * L) • v = t • (Q - A) := by
            ext i; dsimp only [v]; simp; field_simp [hL_pos.ne']
          have hcl_t : A + t • (Q - A) ∈ closure M := line_mem_of_convex hM_conv.closure
            (frontier_subset_closure hA) (frontier_subset_closure hQ) ht
          rw [h1, hf₀_zero _ hcl_t, zero_add, Complex.ofReal_zero, mul_zero, zero_mul,
            Complex.exp_zero, one_mul, ← Complex.real_smul, ← ContinuousLinearMap.map_smul,
            show L • v = Q - A by ext i; dsimp only [v]; simp; field_simp [hL_pos.ne']]
        rw [hcongr, h_scale, smul_zero]
      change p Q - p A = _ at hdiff; rw [hseg0] at hdiff; exact (sub_eq_zero.mp hdiff).symm
  by_cases hxx₀ : x = x₀
  · rw [hxx₀]; exact hpx₀
  · let D := ‖x - x₀‖; have hD_pos : 0 < D := norm_sub_pos_iff.mpr hxx₀
    let u := D⁻¹ • (x - x₀)
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hD_pos, inv_mul_cancel₀ hD_pos.ne']
    obtain ⟨t₁, t₂, ht₁_neg, ht₂_pos, hS_eq, hQ₁_fr, hQ₂_fr⟩ :=
      exists_line_slice_frontier hM_open hM_bdd hM_conv hc₀ hu_norm
    let Q₁ := c₀ + t₁ • u; let Q₂ := c₀ + t₂ • u
    have hpQ₁₂ : p Q₁ = p Q₂ := by
      refine hp_combo hQ₁_fr hQ₂_fr ⟨1 / 2, by norm_num, ?_⟩
      rw [show (1 - (1 / 2 : ℝ)) • Q₁ + (1 / 2 : ℝ) • Q₂ = c₀ + ((t₁ + t₂) / 2) • u by
        ext i; dsimp only [Q₁, Q₂]; simp; ring]
      change (t₁ + t₂) / 2 ∈ {t : ℝ | c₀ + t • u ∈ M}; rw [hS_eq]; exact ⟨by linarith, by linarith⟩
    have h_ray : ∀ {A B : EuclideanSpace ℝ (Fin n)} {s : ℝ}, A ∈ frontier M → B ∈ closure M →
        0 < s → c₀ + s • (D⁻¹ • (B - A)) ∈ frontier M →
        p A = p (c₀ + s • (D⁻¹ • (B - A))) := fun {A B s} hA hB hs hQ ↦ by
      let θ := D / (D + s)
      have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hD_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      refine hp_combo hA hQ ⟨θ, hθ, ?_⟩
      rw [show (1 - θ) • A + θ • (c₀ + s • (D⁻¹ • (B - A))) = (1 - θ) • B + θ • c₀ by
        ext i; dsimp only [θ]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul, inv_eq_one_div]
        field_simp [hD_pos.ne', show (D + s : ℝ) ≠ 0 by linarith]; ring, ← hM_open.interior_eq]
      exact hM_conv.combo_closure_interior_mem_interior hB hc₀_int
        (sub_nonneg.mpr hθ.2.le) hθ.1 (sub_add_cancel 1 θ)
    have hp_x₀_Q₂ : p x₀ = p Q₂ := h_ray hx₀ hx_cl ht₂_pos hQ₂_fr
    have hQ₁_eq : c₀ + (-t₁) • (D⁻¹ • (x₀ - x)) = Q₁ := by ext i; dsimp only [Q₁, u]; simp; ring
    have hp_x_Q₁ : p x = p Q₁ :=
      hQ₁_eq ▸ h_ray hx hx₀_cl (neg_pos.mpr ht₁_neg) (hQ₁_eq.symm ▸ hQ₁_fr)
    rw [hp_x_Q₁, hpQ₁₂, ← hp_x₀_Q₂, hpx₀]

/-- Boundary vanishing on $\partial M$ ($n \ge 2$): on an open bounded convex domain $M \subseteq
\mathbb{R}^n$, if $(f_0, f_1)$ is continuous on $\overline{M}$ and has vanishing
boundary-to-boundary complex-attenuated chord integrals, then for every $x_0, x \in \partial M$,
$p_{M, \eta, x_0}(f_0, f_1)(x) = 0$. -/
theorem attenuatedDomainPotential_eq_zero_of_mem_frontier (hn : 2 ≤ n) (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M) (η : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier M)
    (hf₀ : ContinuousOn f₀ (closure M)) (hf₁ : ContinuousOn f₁ (closure M))
    (hchord : ∀ y ∈ frontier M, ∀ v, ‖v‖ = 1 → ∀ τ, 0 < τ → (∀ s ∈ Set.Ioo 0 τ, y + s • v ∈ M) →
      y + τ • v ∈ frontier M → attenuatedChordIntegral η f₀ f₁ y v τ = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier M) :
    attenuatedDomainPotential M η x₀ f₀ f₁ x = 0 := by
  by_cases hη : η = 0
  · subst hη; exact frontier_eq_zero_zero_freq hn hM_open hM_bdd hM_conv hx₀ hf₀ hf₁ hchord hx
  · classical
    have hx₀_cl : x₀ ∈ closure M := frontier_subset_closure hx₀
    have hx_cl : x ∈ closure M := frontier_subset_closure hx
    obtain ⟨c₀, hc₀⟩ : M.Nonempty := closure_nonempty_iff.mp ⟨x₀, hx₀_cl⟩
    have hc₀_int : c₀ ∈ interior M := by rwa [hM_open.interior_eq]
    set p := attenuatedDomainPotential M η x₀ f₀ f₁
    let z := c₀ - x; let g₀ := M.indicator f₀; let g₁ := M.indicator f₁
    let Δ := fun w : EuclideanSpace ℝ (Fin n) ↦
      (Complex.I * η)⁻¹ * g₀ (w + z) - (Complex.I * η)⁻¹ * g₀ w -
        ∫ t in (0 : ℝ)..1, g₁ (w + t • z) z
    have hΔ_ae := ae_eq_zero_radial_diff hn hM_open hM_bdd hM_conv hη hf₀ hf₁ hchord z
    have hexists : ∀ k : ℕ, ∃ w : EuclideanSpace ℝ (Fin n),
        dist w x < ((k : ℝ) + 1)⁻¹ ∧ w ∉ closure M ∧ Δ w = 0 := fun k ↦ by
      let r : ℝ := ((k : ℝ) + 1)⁻¹; have hr_pos : 0 < r := inv_pos.mpr (by positivity)
      let Vk := Metric.ball x r ∩ (closure M)ᶜ
      have hVk_open : IsOpen Vk := Metric.isOpen_ball.inter isClosed_closure.isOpen_compl
      have hVk_ne : Vk.Nonempty := by
        by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
        have hsub : Metric.ball x r ⊆ closure M := fun y hy ↦ by
          by_contra hy_not; exact Set.eq_empty_iff_forall_notMem.mp h_empty y ⟨hy, hy_not⟩
        have hx_int_cl : x ∈ interior (closure M) :=
          mem_interior.mpr ⟨Metric.ball x r, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr_pos⟩
        rw [hM_conv.interior_closure_eq_interior_of_nonempty_interior ⟨c₀, hc₀_int⟩] at hx_int_cl
        exact hx.2 hx_int_cl
      have hVk_pos := hVk_open.measure_pos volume hVk_ne
      by_contra! h_all
      exact hVk_pos.ne' (measure_mono_null (fun w hw ↦ h_all w hw.1 hw.2) (ae_iff.mp hΔ_ae))
    let w : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (hexists k).choose
    have hw_dist : ∀ k, dist (w k) x < ((k : ℝ) + 1)⁻¹ := fun k ↦ (hexists k).choose_spec.1
    have hw_not_cl : ∀ k, w k ∉ closure M := fun k ↦ (hexists k).choose_spec.2.1
    have hw_zero : ∀ k, Δ (w k) = 0 := fun k ↦ (hexists k).choose_spec.2.2
    have hw_lim : Tendsto w atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hw_dist k).le) <| by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hwz_lim : Tendsto (fun k ↦ w k + z) atTop (𝓝 c₀) := by
      simpa [z, add_sub_cancel] using hw_lim.add (tendsto_const_nhds (x := z))
    have hlim_shift : Tendsto (fun k ↦ (Complex.I * η)⁻¹ * g₀ (w k + z)) atTop (𝓝 (p c₀)) := by
      have heq_nhds : g₀ =ᶠ[𝓝 c₀] f₀ :=
        Filter.eventuallyEq_of_mem (hM_open.mem_nhds hc₀) fun y hy ↦ Set.indicator_of_mem hy f₀
      have hg₀_cont := ((hf₀.mono subset_closure).continuousAt
        (hM_open.mem_nhds hc₀)).congr heq_nhds.symm
      rw [show p c₀ = (Complex.I * η)⁻¹ * g₀ c₀ by
        dsimp only [p, g₀]
        rw [attenuatedDomainPotential_of_ne_zero_of_mem_closure hη x₀ f₀ f₁ (subset_closure hc₀),
          Set.indicator_of_mem hc₀]]
      exact (hg₀_cont.tendsto.comp hwz_lim).const_mul (Complex.I * η)⁻¹
    obtain ⟨_, C₁, _, _, _, _, _, hg₁_bdd, _⟩ :=
      indicator_pair_setup hM_open hM_bdd hM_conv hf₀ hf₁ hchord
    let μt : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have : IsFiniteMeasure μt := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hlim_seg : Tendsto (fun k ↦ ∫ t in (0 : ℝ)..1, g₁ (w k + t • z) z) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, f₁ (x + t • z) z)) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ C₁ * ‖z‖)
        (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun _ ↦ ?_)
        (integrable_const (C₁ * ‖z‖)) ?_
      · have hm_fn : Continuous (fun t : ℝ ↦ w k + t • z) := by fun_prop
        let Sm : Set ℝ := (fun t : ℝ ↦ w k + t • z) ⁻¹' M
        have hSm_open : IsOpen Sm := hM_open.preimage hm_fn
        rw [show (fun t : ℝ ↦ g₁ (w k + t • z) z) = Sm.indicator (fun t ↦ f₁ (w k + t • z) z) by
          ext t; by_cases ht : t ∈ Sm
          · have hm : w k + t • z ∈ M := ht; simp [Sm, g₁, Set.indicator_of_mem hm, ht]
          · have hm : w k + t • z ∉ M := ht; simp [Sm, g₁, Set.indicator_of_notMem hm, ht]]
        have hcont_Sm : ContinuousOn (fun t : ℝ ↦ f₁ (w k + t • z) z) Sm :=
          (ContinuousLinearMap.apply ℝ ℂ z).continuous.comp_continuousOn
            ((hf₁.mono subset_closure).comp hm_fn.continuousOn fun _ ht ↦ ht)
        exact ((aestronglyMeasurable_indicator_iff hSm_open.measurableSet).mpr
          (hcont_Sm.aestronglyMeasurable hSm_open.measurableSet)).mono_measure
          Measure.restrict_le_self
      · exact Eventually.of_forall fun _ ↦ (ContinuousLinearMap.le_opNorm _ z).trans
          (mul_le_mul_of_nonneg_right (hg₁_bdd _) (norm_nonneg z))
      · have hae_ne_one : ∀ᵐ t ∂μt, t ≠ 1 := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht _ using ht
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne_one] with t ht ht1
        have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
        have hxtz_M : x + t • z ∈ M := by
          rw [show x + t • z = (1 - t) • x + t • c₀ by
            dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel, ← hM_open.interior_eq]
          exact hM_conv.combo_closure_interior_mem_interior hx_cl hc₀_int
            (sub_nonneg.mpr ht_lt1.le) ht.1 (sub_add_cancel 1 t)
        have heq_nhds : (fun y ↦ g₁ y z) =ᶠ[𝓝 (x + t • z)] (fun y ↦ f₁ y z) :=
          Filter.eventuallyEq_of_mem (hM_open.mem_nhds hxtz_M) fun y hy ↦ by
            simp [g₁, Set.indicator_of_mem hy]
        have hg₁z_cont := (((ContinuousLinearMap.apply ℝ ℂ z).continuous.comp_continuousOn
          (hf₁.mono subset_closure)).continuousAt (hM_open.mem_nhds hxtz_M)).congr heq_nhds.symm
        rw [← show g₁ (x + t • z) z = f₁ (x + t • z) z by simp [g₁, Set.indicator_of_mem hxtz_M]]
        exact hg₁z_cont.tendsto.comp (hw_lim.add tendsto_const_nhds)
    have hΔ_lim : Tendsto (fun k ↦ Δ (w k)) atTop
        (𝓝 (p c₀ - ∫ t in (0 : ℝ)..1, f₁ (x + t • z) z)) := by
      rw [show (fun k ↦ Δ (w k)) =
          fun k ↦ (Complex.I * η)⁻¹ * g₀ (w k + z) - ∫ t in (0 : ℝ)..1, g₁ (w k + t • z) z by
        ext k; have hnotM : w k ∉ M := fun hm ↦ hw_not_cl k (subset_closure hm)
        simp [Δ, g₀, Set.indicator_of_notMem hnotM]]
      exact hlim_shift.sub hlim_seg
    have h0 := tendsto_nhds_unique hΔ_lim (by simp_rw [hw_zero]; exact tendsto_const_nhds)
    have hdiff := attenuatedDomainPotential_sub_eq_segment_integral hn hM_open hM_bdd hM_conv η
      hx₀_cl hf₀ hf₁ hchord hx_cl (subset_closure hc₀)
    change p c₀ - p x = ∫ t in (0 : ℝ)..1, f₁ (x + t • z) z at hdiff; linear_combination h0 - hdiff
end DomainPotentialRegularityAndDiff
section PotentialUniquenessAndSinjectivity
open Filter InnerProductSpace
variable {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}

/-- Potential uniqueness on $\overline{M}$ ($n \ge 1$): if $M \subseteq \mathbb{R}^n$ is open,
bounded, and convex, and $p_1, p_2 \colon \mathbb{R}^n \to \mathbb{C}$ are continuous on
$\overline{M}$, agree on $\partial M$, and satisfy $dp_1(z) = dp_2(z) = f_1(z)$ for all $z \in M$,
then $p_1(x) = p_2(x)$ for all $x \in \overline{M}$. -/
theorem eq_on_closure_of_hasFDerivAt_of_eq_on_frontier (hn : 1 ≤ n) (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M)
    {p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hp₁_cont : ContinuousOn p₁ (closure M)) (hp₂_cont : ContinuousOn p₂ (closure M))
    (hp₁_fderiv : ∀ z ∈ M, HasFDerivAt p₁ (f₁ z) z)
    (hp₂_fderiv : ∀ z ∈ M, HasFDerivAt p₂ (f₁ z) z)
    (h_bdry : ∀ z ∈ frontier M, p₁ z = p₂ z)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure M) : p₁ x = p₂ x := by
  obtain ⟨c₀, hc₀⟩ : M.Nonempty := closure_nonempty_iff.mp ⟨x, hx⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨_, t₂, _, _, _, _, hx₀_fr⟩ := exists_line_slice_frontier hM_open hM_bdd hM_conv hc₀ he₀
  let x₀ := c₀ + t₂ • e₀; have hx₀_cl : x₀ ∈ closure M := frontier_subset_closure hx₀_fr
  have hq_M : Set.EqOn p₁ p₂ M := fun z hz ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • (z - x₀)
    have hmaps : Set.MapsTo γ (Set.Icc 0 1) (closure M) :=
      fun _ ht ↦ line_mem_of_convex hM_conv.closure hx₀_cl (subset_closure hz) ht
    let g : ℝ → ℂ := (p₁ ∘ γ) - (p₂ ∘ γ)
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      (hp₁_cont.comp (by fun_prop) hmaps).sub (hp₂_cont.comp (by fun_prop) hmaps)
    have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (0 : ℂ) t := fun t ht ↦ by
      have hγt_M : γ t ∈ M := by
        rw [show γ t = (1 - t) • x₀ + t • z by
          dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel, ← hM_open.interior_eq]
        exact hM_conv.combo_closure_interior_mem_interior hx₀_cl (by rwa [hM_open.interior_eq])
          (sub_nonneg.mpr ht.2.le) ht.1 (sub_add_cancel 1 t)
      have hγ_d : HasDerivAt γ (z - x₀) t := by
        simpa [γ] using ((hasDerivAt_id t).smul_const (z - x₀)).const_add x₀
      have hsub := ((hp₁_fderiv (γ t) hγt_M).comp_hasDerivAt t hγ_d).sub
        ((hp₂_fderiv (γ t) hγt_M).comp_hasDerivAt t hγ_d)
      rw [sub_self] at hsub; exact hsub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg_cont hd
      (intervalIntegrable_const (c := (0 : ℂ)))
    simp only [intervalIntegral.integral_zero, g, Pi.sub_apply, Function.comp_apply, γ,
      zero_smul, add_zero, one_smul, add_sub_cancel, h_bdry x₀ hx₀_fr, sub_self, sub_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  exact hq_M.of_subset_closure hp₁_cont hp₂_cont subset_closure Set.Subset.rfl hx

/-- Existence and uniqueness on $\overline{M}$ of the complex-attenuated scalar potential on an open
bounded convex domain $M \subseteq \mathbb{R}^n$ ($n \ge 2$). -/
theorem exists_potential_of_attenuatedChordIntegral_eq_zero (hn : 2 ≤ n) (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M) {η : ℝ}
    {f₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hf₀ : ContinuousOn f₀ (closure M)) (hf₁ : ContinuousOn f₁ (closure M))
    (hchord : ∀ x ∈ frontier M, ∀ v, ‖v‖ = 1 → ∀ τ, 0 < τ → (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) →
      x + τ • v ∈ frontier M → attenuatedChordIntegral η f₀ f₁ x v τ = 0) :
    ∃ p : EuclideanSpace ℝ (Fin n) → ℂ, ContinuousOn p (closure M) ∧
      (∀ z ∈ closure M, HasFDerivWithinAt p (f₁ z) (closure M) z) ∧
      (∀ z ∈ M, HasFDerivAt p (f₁ z) z) ∧ (∀ z ∈ frontier M, p z = 0) ∧
      (∀ z ∈ closure M, f₀ z = Complex.I * η * p z) ∧
      (∀ q : EuclideanSpace ℝ (Fin n) → ℂ, ContinuousOn q (closure M) →
        (∀ z ∈ M, HasFDerivAt q (f₁ z) z) → (∀ z ∈ frontier M, q z = 0) →
        ∀ z ∈ closure M, q z = p z) := by
  rcases M.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · refine ⟨0, continuousOn_const, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    obtain ⟨_, t₂, _, _, _, _, hx₀_fr⟩ := exists_line_slice_frontier hM_open hM_bdd hM_conv hc₀ he₀
    let x₀ := c₀ + t₂ • e₀; have hx₀_cl : x₀ ∈ closure M := frontier_subset_closure hx₀_fr
    set p := attenuatedDomainPotential M η x₀ f₀ f₁
    have hp_cont := continuousOn_attenuatedDomainPotential hM_bdd hM_conv η hx₀_cl hf₀ hf₁
    have hp_fd_w : ∀ z ∈ closure M, HasFDerivWithinAt p (f₁ z) (closure M) z :=
      fun _ hz ↦ hasFDerivWithinAt_attenuatedDomainPotential hn hM_open hM_bdd hM_conv η hx₀_cl
        hf₀ hf₁ hchord hz
    have hp_fd : ∀ z ∈ M, HasFDerivAt p (f₁ z) z :=
      fun _ hz ↦ hasFDerivAt_attenuatedDomainPotential hn hM_open hM_bdd hM_conv η hx₀_cl
        hf₀ hf₁ hchord hz
    have hp_bdry : ∀ z ∈ frontier M, p z = 0 :=
      fun _ hz ↦ attenuatedDomainPotential_eq_zero_of_mem_frontier hn hM_open hM_bdd hM_conv η
        hx₀_fr hf₀ hf₁ hchord hz
    have hp_eq : ∀ z ∈ closure M, f₀ z = Complex.I * η * p z :=
      fun _ hz ↦ eq_I_mul_attenuatedDomainPotential_of_chord_eq_zero hn hM_open hM_bdd hM_conv x₀
        hf₀ hf₁ hchord hz
    refine ⟨p, hp_cont, hp_fd_w, hp_fd, hp_bdry, hp_eq, fun q hq_cont hq_fd hq_bdry z hz ↦
      eq_on_closure_of_hasFDerivAt_of_eq_on_frontier (by omega) hM_open hM_bdd hM_conv hq_cont
        hp_cont hq_fd hp_fd (fun w hw ↦ (hq_bdry w hw).trans (hp_bdry w hw).symm) hz⟩

/-- Characterization of the kernel of the complex-attenuated chord transform on an open bounded
convex domain $M \subseteq \mathbb{R}^n$ ($n \ge 2$). -/
theorem attenuatedChordIntegral_eq_zero_iff_exists_potential (hn : 2 ≤ n) (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M) {η : ℝ}
    {f₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hf₀ : ContinuousOn f₀ (closure M)) (hf₁ : ContinuousOn f₁ (closure M)) :
    (∀ x ∈ frontier M, ∀ v, ‖v‖ = 1 → ∀ τ, 0 < τ → (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) →
      x + τ • v ∈ frontier M → attenuatedChordIntegral η f₀ f₁ x v τ = 0) ↔
    ∃ p : EuclideanSpace ℝ (Fin n) → ℂ, ContinuousOn p (closure M) ∧
      (∀ z ∈ closure M, HasFDerivWithinAt p (f₁ z) (closure M) z) ∧
      (∀ z ∈ M, HasFDerivAt p (f₁ z) z) ∧ (∀ z ∈ frontier M, p z = 0) ∧
      (∀ z ∈ closure M, f₀ z = Complex.I * η * p z) := by
  refine ⟨fun hchord ↦ ?_, ?_⟩
  · obtain ⟨p, h1, h2, h3, h4, h5, _⟩ :=
      exists_potential_of_attenuatedChordIntegral_eq_zero hn hM_open hM_bdd hM_conv hf₀ hf₁ hchord
    exact ⟨p, h1, h2, h3, h4, h5⟩
  · rintro ⟨p, hp_cont, _, hp_fd, hp_bdry, hf₀_eq⟩ x hx v _ τ hτ hint hxτ
    exact attenuatedChordIntegral_eq_zero_of_potential hf₀ hf₁ hp_cont hp_fd hp_bdry hf₀_eq
      hx hτ.le hint hxτ

/-- Unconditional degree-$1$ complex-attenuated solenoidal injectivity on every bounded open convex
domain $M \subseteq \mathbb{R}^n$ in dimension $n \ge 2$ at every real frequency $\eta$. -/
theorem isAttenuatedDeg1SolenoidalInjective_of_isOpen_isBounded_convex (hn : 2 ≤ n)
    (hM_open : IsOpen M) (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M) (η : ℝ) :
    IsAttenuatedDeg1SolenoidalInjective M η :=
  fun _ _ hf₀ hf₁ hchord ↦
    (attenuatedChordIntegral_eq_zero_iff_exists_potential hn hM_open hM_bdd hM_conv hf₀ hf₁).mp
      hchord

/-- Every open Euclidean ball $B(x_0, R) \subseteq \mathbb{R}^n$ ($n \ge 2$) is degree-$1$
complex-attenuated solenoidally injective at every real frequency $\eta \in \mathbb{R}$. -/
theorem isAttenuatedDeg1SolenoidalInjective_ball (hn : 2 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R η : ℝ) :
    IsAttenuatedDeg1SolenoidalInjective (Metric.ball x₀ R) η :=
  isAttenuatedDeg1SolenoidalInjective_of_isOpen_isBounded_convex hn Metric.isOpen_ball
    Metric.isBounded_ball (convex_ball x₀ R) η
end PotentialUniquenessAndSinjectivity
end MeasureTheory
