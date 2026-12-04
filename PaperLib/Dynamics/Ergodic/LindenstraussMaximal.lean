module

public import PaperLib.MeasureTheory.Group.FoelnerVanHove
public import TauCeti.MeasureTheory.Group.ModularCharacter

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lindenstrauss Weak-Type $(1, 1)$ Maximal Ergodic Inequality

This module establishes normalized Følner averages and Lindenstrauss's deterministic covering
lemma and weak-type $(1, 1)$ maximal ergodic inequality (Lindenstrauss, *Invent. Math.* 146
(2001), Lemma 3.3 / Theorem 3.2) for tempered compact left Følner sequences on arbitrary locally
compact Borel topological groups acting measurably and measure-preservingly on finite measure
spaces:

1. **Følner averages (`MeasureTheory.folnerAverage`)**: normalized Bochner averages
   $\frac{1}{m(F)} \int_F f(g \cdot x)\,dm(g)$, together with basic linearity, monotonicity,
   $L^1(\mu)$ contraction, and uniform decay on bounded $G$-coboundaries
   $f - (h \cdot f)$.
2. **Weak-type $(1, 1)$ maximal inequality (`MeasureTheory.folnerAverage_maximal_ineq`)**: for
   any tempered compact left Følner sequence $(F_n)_{n \in \mathbb{N}}$ with tempering constant $C$
   and any integrable $f : X \to \mathbb{R}$,
   $\mu\{x \mid \exists k \le N,\; \lambda < A_{F_k}|f|(x)\} \le
   \frac{12 + 4C}{\lambda} \|f\|_{L^1(\mu)}$.

## Main declarations

- `MeasureTheory.folnerAverage`, `MeasureTheory.folnerAverage_def`,
  `MeasureTheory.folnerAverage_apply`, `MeasureTheory.folnerAverage_nonneg`,
  `MeasureTheory.folnerAverage_mono`, `MeasureTheory.integrable_folnerAverage`,
  `MeasureTheory.tendsto_folnerAverage_coboundary`.
- `MeasureTheory.folnerAverage_maximal_ineq`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology symmDiff

namespace MeasureTheory

/-! ### 1. Følner averages, $L^1$ contraction, and coboundary decay -/

section FolnerAverage

variable {G X : Type*}

/-- The Følner average $\frac{1}{m(F)} \int_F f(g \cdot x)\,dm(g)$ of an observable
$f : X \to \mathbb{R}$ over a subset $F \subseteq G$ with respect to a measure $m$ on $G$.
Totalized to `0` when `m F = 0` or `m F = ⊤`. -/
noncomputable def folnerAverage [MeasurableSpace G] [SMul G X]
    (m : Measure G) (F : Set G) (f : X → ℝ) (x : X) : ℝ :=
  (m F).toReal⁻¹ * ∫ g in F, f (g • x) ∂m

/-- Definitional unfolding of `MeasureTheory.folnerAverage`. -/
theorem folnerAverage_def [MeasurableSpace G] [SMul G X]
    (m : Measure G) (F : Set G) (f : X → ℝ) (x : X) :
    folnerAverage m F f x = (m F).toReal⁻¹ * ∫ g in F, f (g • x) ∂m := rfl

/-- Evaluation lemma for `MeasureTheory.folnerAverage`. -/
@[simp, grind =]
theorem folnerAverage_apply [MeasurableSpace G] [SMul G X]
    (m : Measure G) (F : Set G) (f : X → ℝ) (x : X) :
    folnerAverage m F f x = (m F).toReal⁻¹ * ∫ g in F, f (g • x) ∂m := rfl

/-- On an empty set `∅`, `folnerAverage` vanishes identically. -/
theorem folnerAverage_empty [MeasurableSpace G] [SMul G X]
    (m : Measure G) (f : X → ℝ) (x : X) :
    folnerAverage m (∅ : Set G) f x = 0 := by
  simp [folnerAverage]

/-- Nonnegativity of `folnerAverage` for nonnegative observables. -/
theorem folnerAverage_nonneg [MeasurableSpace G] [SMul G X]
    {m : Measure G} {F : Set G} {f : X → ℝ} (hf : ∀ y, 0 ≤ f y) (x : X) :
    0 ≤ folnerAverage m F f x :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun g ↦ hf (g • x))

/-- Monotonicity of `folnerAverage` under pointwise inequality when `f₁, f₂` are integrable on `F`
along the orbit of `x`. -/
theorem folnerAverage_mono [MeasurableSpace G] [SMul G X]
    {m : Measure G} {F : Set G} (hFm : MeasurableSet F) {f₁ f₂ : X → ℝ} {x : X}
    (h1 : IntegrableOn (fun g ↦ f₁ (g • x)) F m)
    (h2 : IntegrableOn (fun g ↦ f₂ (g • x)) F m)
    (hle : ∀ y, f₁ y ≤ f₂ y) :
    folnerAverage m F f₁ x ≤ folnerAverage m F f₂ x :=
  mul_le_mul_of_nonneg_left (setIntegral_mono_on h1 h2 hFm (fun g _ ↦ hle (g • x)))
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- Additivity of `folnerAverage` under orbit integrability on `F`. -/
theorem folnerAverage_add [MeasurableSpace G] [SMul G X]
    {m : Measure G} {F : Set G} {f₁ f₂ : X → ℝ} {x : X}
    (h1 : IntegrableOn (fun g ↦ f₁ (g • x)) F m)
    (h2 : IntegrableOn (fun g ↦ f₂ (g • x)) F m) :
    folnerAverage m F (f₁ + f₂) x = folnerAverage m F f₁ x + folnerAverage m F f₂ x := by
  simp only [folnerAverage, Pi.add_apply]
  rw [integral_add h1 h2, mul_add]

/-- Scalar multiplication law for `folnerAverage`. -/
theorem folnerAverage_smul [MeasurableSpace G] [SMul G X]
    (m : Measure G) (F : Set G) (c : ℝ) (f : X → ℝ) (x : X) :
    folnerAverage m F (fun y ↦ c * f y) x = c * folnerAverage m F f x := by
  simp only [folnerAverage, integral_const_mul]
  ring

/-- Subtraction law for `folnerAverage` under orbit integrability on `F`. -/
theorem folnerAverage_sub [MeasurableSpace G] [SMul G X]
    {m : Measure G} {F : Set G} {f₁ f₂ : X → ℝ} {x : X}
    (h1 : IntegrableOn (fun g ↦ f₁ (g • x)) F m)
    (h2 : IntegrableOn (fun g ↦ f₂ (g • x)) F m) :
    folnerAverage m F (f₁ - f₂) x = folnerAverage m F f₁ x - folnerAverage m F f₂ x := by
  simp only [folnerAverage, Pi.sub_apply]
  rw [integral_sub h1 h2, mul_sub]

/-- Følner average of a constant function on a set of positive finite measure equals `c`. -/
theorem folnerAverage_const [MeasurableSpace G] [SMul G X]
    {m : Measure G} {F : Set G} (hF_pos : 0 < m F) (hF_top : m F ≠ ⊤) (c : ℝ) (x : X) :
    folnerAverage m F (fun _ ↦ c) x = c := by
  have hm : 0 < (m F).toReal := ENNReal.toReal_pos hF_pos.ne' hF_top
  simp only [folnerAverage, setIntegral_const, smul_eq_mul, Measure.real]
  rw [← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]

/-- Triangle inequality for `folnerAverage`. -/
theorem abs_folnerAverage_le [MeasurableSpace G] [SMul G X]
    (m : Measure G) (F : Set G) (f : X → ℝ) (x : X) :
    |folnerAverage m F f x| ≤ folnerAverage m F (fun y ↦ |f y|) x := by
  simp only [folnerAverage, abs_mul, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun g ↦ f (g • x))

/-- Product-space Fubini/Tonelli integrability and $L^1$ contraction for `folnerAverage` on a
finite-measure invariant action `(X, μ)` and a measurable subset `F ⊆ G` of finite measure. -/
theorem integrable_folnerAverage [MeasurableSpace G] [MeasurableSpace X] [SMul G X]
    [MeasurableSMul₂ G X] {m : Measure G} {F : Set G} (hFm : MeasurableSet F) (hF_top : m F < ⊤)
    {μ : Measure X} [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]
    {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (folnerAverage m F f) μ ∧
      ∫ x, |folnerAverage m F f x| ∂μ ≤ ∫ x, |f x| ∂μ := by
  have : IsFiniteMeasure (m.restrict F) := ⟨by simpa using hF_top⟩
  have hcomp : Integrable (fun p : G × X ↦ f (p.1 • p.2)) ((m.restrict F).prod μ) := by
    have hsm : Measurable (fun p : G × X ↦ p.1 • p.2) := measurable_smul
    have hqmp : QuasiMeasurePreserving (fun p : G × X ↦ p.1 • p.2) ((m.restrict F).prod μ) μ :=
      ⟨hsm.aemeasurable, by
        refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
        rw [Measure.map_apply hsm hs, Measure.prod_apply (hs.preimage hsm)]
        have h0 : ∀ g : G,
            μ (Prod.mk g ⁻¹' ((fun p : G × X ↦ p.1 • p.2) ⁻¹' s)) = 0 := fun g ↦ by
          change μ ((g • ·) ⁻¹' s) = 0
          rw [SMulInvariantMeasure.measure_preimage_smul g hs, hμs]
        simp only [h0, lintegral_zero]⟩
    have haesm : AEStronglyMeasurable (fun p : G × X ↦ f (p.1 • p.2)) ((m.restrict F).prod μ) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    refine ⟨haesm, ?_⟩
    have hlint : ∫⁻ p : G × X, ‖f (p.1 • p.2)‖ₑ ∂((m.restrict F).prod μ) =
        (m F) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
      rw [lintegral_prod _ haesm.eNorm]
      have h_eq : ∀ g : G, ∫⁻ x : X, ‖f (g • x)‖ₑ ∂μ = ∫⁻ x : X, ‖f x‖ₑ ∂μ := fun g ↦ by
        have hmp := measurePreserving_smul g μ
        rw [← lintegral_map' (f := fun x ↦ ‖f x‖ₑ)
          (hf.aestronglyMeasurable.eNorm.mono_ac hmp.map_eq.absolutelyContinuous)
          (measurable_const_smul g).aemeasurable, hmp.map_eq]
      simp_rw [h_eq, lintegral_const, Measure.restrict_apply_univ, mul_comm]
    rw [HasFiniteIntegral, hlint]
    exact ENNReal.mul_lt_top hF_top hf.hasFiniteIntegral
  have hint_prod : Integrable (fun x ↦ ∫ g in F, f (g • x) ∂m) μ := hcomp.integral_prod_right
  have hint : Integrable (folnerAverage m F f) μ := hint_prod.const_mul (m F).toReal⁻¹
  refine ⟨hint, ?_⟩
  rcases eq_or_ne (m F) 0 with hF0 | hF0
  · simp only [folnerAverage_apply, hF0, ENNReal.toReal_zero, inv_zero, zero_mul, abs_zero,
      integral_zero]
    exact integral_nonneg fun _ ↦ abs_nonneg _
  have hF_real_pos : 0 < (m F).toReal := ENNReal.toReal_pos hF0 hF_top.ne
  have hle_pt : ∀ x, |folnerAverage m F f x| ≤
      (m F).toReal⁻¹ * ∫ g in F, |f (g • x)| ∂m := fun x ↦ by
    simpa only [folnerAverage] using abs_folnerAverage_le m F f x
  have hcomp_abs : Integrable (fun p : G × X ↦ |f (p.1 • p.2)|) ((m.restrict F).prod μ) :=
    hcomp.abs
  have hint_abs_right : Integrable (fun x ↦ ∫ g in F, |f (g • x)| ∂m) μ :=
    hcomp_abs.integral_prod_right
  calc ∫ x, |folnerAverage m F f x| ∂μ
      ≤ ∫ x, (m F).toReal⁻¹ * ∫ g in F, |f (g • x)| ∂m ∂μ :=
        integral_mono hint.abs (hint_abs_right.const_mul _) hle_pt
    _ = (m F).toReal⁻¹ * ∫ x, ∫ g in F, |f (g • x)| ∂m ∂μ := integral_const_mul _ _
    _ = (m F).toReal⁻¹ * ∫ g in F, ∫ x, |f (g • x)| ∂μ ∂m := by
        congr 1; exact (integral_integral_swap hcomp_abs).symm
    _ = (m F).toReal⁻¹ * ∫ g in F, ∫ x, |f x| ∂μ ∂m := by
        congr 1; refine setIntegral_congr_fun hFm fun g _ ↦ ?_
        have hmp := measurePreserving_smul g μ
        rw [← integral_map (measurable_const_smul g).aemeasurable
          (hf.abs.aestronglyMeasurable.mono_ac hmp.map_eq.absolutelyContinuous), hmp.map_eq]
    _ = ∫ x, |f x| ∂μ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, ← mul_assoc,
          inv_mul_cancel₀ hF_real_pos.ne', one_mul]

/-- Uniform $L^\infty$ coboundary bound on left Følner sets: for a bounded measurable `f : X → ℝ`,
any `h : G`, and any measurable `F ⊆ G` with `0 < m F < ⊤` under a left-invariant measure `m`,
`|folnerAverage m F (f - f(h • ·)) x| ≤ C * m((h • F) ∆ F) / m(F)`. -/
theorem abs_folnerAverage_sub_smul_le [Group G] [MulAction G X] [MeasurableSpace G]
    [MeasurableSpace X] [MeasurableMul G] [MeasurableSMul G X]
    {m : Measure G} [m.IsMulLeftInvariant] {F : Set G} (hFm : MeasurableSet F)
    (hF_pos : 0 < m F) (hF_top : m F < ⊤) (h : G)
    {f : X → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bd : ∀ x, |f x| ≤ M) (x : X) :
    |folnerAverage m F (fun y ↦ f y - f (h • y)) x| ≤
      M * ((m (symmDiff (h • F) F)).toReal / (m F).toReal) := by
  have hF_real_pos : 0 < (m F).toReal := ENNReal.toReal_pos hF_pos.ne' hF_top.ne
  have hhFm : MeasurableSet (h • F) := hFm.const_smul h
  have hhF_top : m (h • F) < ⊤ := by
    have heq : m (h • F) = m F := by
      rw [← preimage_smul_inv]; exact measure_preimage_mul m h⁻¹ F
    rwa [heq]
  let φ : G → ℝ := fun g ↦ f (g • x)
  have hφ_meas : Measurable φ := hf_meas.comp (measurable_id.smul_const x)
  have hfin_meas : ∀ s : Set G, m s < ⊤ → HasFiniteIntegral φ (m.restrict s) := fun s hs ↦ by
    rw [HasFiniteIntegral]
    calc ∫⁻ g in s, ‖φ g‖ₑ ∂m
        ≤ ∫⁻ _ in s, ENNReal.ofReal M ∂m := lintegral_mono fun g ↦ by
          simpa [φ, Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hf_bd (g • x))
      _ = ENNReal.ofReal M * m s := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs
  have hφ_int_F : IntegrableOn φ F m := ⟨hφ_meas.aestronglyMeasurable.restrict, hfin_meas F hF_top⟩
  have hφ_int_hF : IntegrableOn φ (h • F) m :=
    ⟨hφ_meas.aestronglyMeasurable.restrict, hfin_meas (h • F) hhF_top⟩
  have hind_eq : (fun g ↦ (h • F).indicator φ (h * g)) = F.indicator (fun g ↦ f ((h * g) • x)) := by
    ext g; by_cases hg : g ∈ F
    · have hgh : h * g ∈ h • F := Set.smul_mem_smul_set hg
      simp [hg, hgh, φ]
    · have hgh : h * g ∉ h • F := fun hm ↦ hg (by
        obtain ⟨a, ha, hae⟩ := Set.mem_smul_set.mp hm
        exact (mul_left_cancel hae) ▸ ha)
      simp [hg, hgh]
  have hint_shift : ∫ g in F, f ((h * g) • x) ∂m = ∫ u in h • F, φ u ∂m := by
    rw [← integral_indicator hFm, ← integral_indicator hhFm, ← hind_eq]
    exact (measurePreserving_mul_left m h).integral_comp
      (MeasurableEquiv.mulLeft h).measurableEmbedding ((h • F).indicator φ)
  have hφ_int_shift : IntegrableOn (fun g ↦ f ((h * g) • x)) F m := by
    have hcomp : Integrable ((h • F).indicator φ) m := (integrable_indicator_iff hhFm).mpr hφ_int_hF
    have h1 : Integrable (fun g ↦ (h • F).indicator φ (h * g)) m :=
      (measurePreserving_mul_left m h).integrable_comp_emb
        (MeasurableEquiv.mulLeft h).measurableEmbedding |>.mpr hcomp
    rw [hind_eq] at h1
    exact (integrable_indicator_iff hFm).mp h1
  have hdiff_eq : (∫ g in F, (f (g • x) - f (h • (g • x))) ∂m) =
      (∫ u in F \ (h • F), φ u ∂m) - ∫ u in (h • F) \ F, φ u ∂m := by
    have hsm : ∀ g : G, f (h • (g • x)) = f ((h * g) • x) := fun g ↦ by rw [mul_smul]
    simp_rw [hsm]
    rw [integral_sub hφ_int_F hφ_int_shift, hint_shift]
    rw [← integral_indicator hFm, ← integral_indicator hhFm,
      ← integral_indicator (hFm.diff hhFm), ← integral_indicator (hhFm.diff hFm)]
    have h_ind_eq : (fun u ↦ F.indicator φ u - (h • F).indicator φ u) =
        fun u ↦ (F \ (h • F)).indicator φ u - ((h • F) \ F).indicator φ u := by
      ext u; by_cases h1 : u ∈ F <;> by_cases h2 : u ∈ h • F <;> simp [h1, h2]
    rw [← integral_sub ((integrable_indicator_iff hFm).mpr hφ_int_F)
          ((integrable_indicator_iff hhFm).mpr hφ_int_hF),
      ← integral_sub ((integrable_indicator_iff (hFm.diff hhFm)).mpr
            (hφ_int_F.mono_set sdiff_subset))
          ((integrable_indicator_iff (hhFm.diff hFm)).mpr (hφ_int_hF.mono_set sdiff_subset)),
      h_ind_eq]
  have hbound_set : |(∫ u in F \ (h • F), φ u ∂m) - ∫ u in (h • F) \ F, φ u ∂m| ≤
      M * (m (symmDiff (h • F) F)).toReal := by
    have h1_raw := norm_setIntegral_le_of_norm_le_const (μ := m) (s := F \ (h • F)) (f := φ)
      (C := M) (lt_of_le_of_lt (measure_mono sdiff_subset) hF_top)
      (fun u _ ↦ by simpa only [φ, Real.norm_eq_abs] using hf_bd (u • x))
    have h1 : |∫ u in F \ (h • F), φ u ∂m| ≤ M * (m (F \ (h • F))).toReal := by
      simpa only [Real.norm_eq_abs, Measure.real] using h1_raw
    have h2_raw := norm_setIntegral_le_of_norm_le_const (μ := m) (s := (h • F) \ F) (f := φ)
      (C := M) (lt_of_le_of_lt (measure_mono sdiff_subset) hhF_top)
      (fun u _ ↦ by simpa only [φ, Real.norm_eq_abs] using hf_bd (u • x))
    have h2 : |∫ u in (h • F) \ F, φ u ∂m| ≤ M * (m ((h • F) \ F)).toReal := by
      simpa only [Real.norm_eq_abs, Measure.real] using h2_raw
    have hsum : (m (F \ (h • F))).toReal + (m ((h • F) \ F)).toReal =
        (m (symmDiff (h • F) F)).toReal := by
      have hd : Disjoint (F \ (h • F)) ((h • F) \ F) :=
        disjoint_sdiff_self_left.mono_right sdiff_subset
      have hunion : symmDiff (h • F) F = (F \ (h • F)) ∪ ((h • F) \ F) := by
        rw [symmDiff_def, union_comm]
      rw [hunion, measure_union hd (hhFm.diff hFm), ENNReal.toReal_add
        (ne_top_of_le_ne_top hF_top.ne (measure_mono sdiff_subset))
        (ne_top_of_le_ne_top hhF_top.ne (measure_mono sdiff_subset))]
    calc |(∫ u in F \ (h • F), φ u ∂m) - ∫ u in (h • F) \ F, φ u ∂m|
        ≤ |∫ u in F \ (h • F), φ u ∂m| + |∫ u in (h • F) \ F, φ u ∂m| := abs_sub _ _
      _ ≤ M * (m (F \ (h • F))).toReal + M * (m ((h • F) \ F)).toReal := add_le_add h1 h2
      _ = M * (m (symmDiff (h • F) F)).toReal := by rw [← mul_add, hsum]
  simp only [folnerAverage, abs_mul, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  rw [hdiff_eq]
  calc (m F).toReal⁻¹ * |(∫ u in F \ (h • F), φ u ∂m) - ∫ u in (h • F) \ F, φ u ∂m|
      ≤ (m F).toReal⁻¹ * (M * (m (symmDiff (h • F) F)).toReal) :=
        mul_le_mul_of_nonneg_left hbound_set (inv_nonneg.mpr ENNReal.toReal_nonneg)
    _ = M * ((m (symmDiff (h • F) F)).toReal / (m F).toReal) := by ring

/-- Pointwise everywhere convergence to `0` of Følner averages of bounded measurable coboundaries
`f - f (h • ·)` along any compact left Følner sequence. -/
theorem tendsto_folnerAverage_coboundary [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [MulAction G X]
    [MeasurableSMul G X] {m : Measure G} [IsFiniteMeasureOnCompacts m] [m.IsMulLeftInvariant]
    {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F) (h : G) {f : X → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hf_bd : ∀ x, |f x| ≤ M) (x : X) :
    Tendsto (fun n ↦ folnerAverage m (F n) (fun y ↦ f y - f (h • y)) x) atTop (𝓝 0) := by
  have hbound : Tendsto (fun n ↦ M * ((m (symmDiff (h • F n) (F n))).toReal / (m (F n)).toReal))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hF.tendsto_smul_symmDiff_div h)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by
      simpa only [Real.norm_eq_abs] using
        abs_folnerAverage_sub_smul_le (hF.isCompact n).isClosed.measurableSet (hF.measure_pos n)
          (hF.isCompact n).measure_lt_top h hf_meas hf_bd x)
    hbound

end FolnerAverage

/-! ### 2. Lindenstrauss weak-type $(1, 1)$ maximal ergodic inequality -/

section MaximalInequality

section HaarRightShift

variable {G : Type*} [Group G] [MeasurableSpace G]

omit [MeasurableSpace G] in
private lemma rightMul_image_eq_preimage (A : Set G) (h : G) :
    (· * h) '' A = (· * h⁻¹) ⁻¹' A := by
  ext u
  exact ⟨fun ⟨a, ha, hau⟩ ↦ by subst hau; simpa [mul_assoc] using ha,
    fun hu ↦ ⟨u * h⁻¹, hu, by simp [mul_assoc]⟩⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [BorelSpace G] {m : Measure G} [m.IsHaarMeasure] [m.Regular]

omit [T2Space G] in
private lemma measure_rightMul_image (A : Set G) (h : G) :
    m ((· * h) '' A) = (Measure.modularCharacter h : ℝ≥0∞)⁻¹ * m A := by
  have hmod_ne : (Measure.modularCharacter h : ℝ≥0) ≠ 0 := by
    rw [TauCeti.modularCharacter_apply]
    exact (Measure.modularCharacterFun_pos h).ne'
  rw [rightMul_image_eq_preimage,
    Measure.measure_preimage_mul_right_eq_modularCharacter_mul_of_regular m h⁻¹ A,
    map_inv, ENNReal.coe_inv hmod_ne]

omit [T2Space G] in
private lemma modularCharacter_mul_lintegral_rightMul_image {A : Set G} (hAm : MeasurableSet A)
    (h : G) (ψ : G → ℝ≥0∞) :
    (Measure.modularCharacter h : ℝ≥0∞) * ∫⁻ u in (· * h) '' A, ψ u ∂m =
      ∫⁻ g in A, ψ (g * h) ∂m := by
  have hSm : MeasurableSet ((· * h) '' A) := by
    rw [rightMul_image_eq_preimage]
    exact hAm.preimage (measurable_mul_const h⁻¹)
  have hind : (fun g ↦ ((· * h) '' A).indicator ψ (g * h)) = A.indicator (fun g ↦ ψ (g * h)) := by
    ext g
    by_cases hg : g ∈ A
    · simp [hg]
    · simp [hg]
  rw [← lintegral_indicator hSm, ← lintegral_indicator hAm, ← hind,
    TauCeti.lintegral_mul_right_eq_modularCharacter_mul_of_regular]

omit [T2Space G] in
private lemma inv_measure_rightMul_image_mul_lintegral {A : Set G} (hAm : MeasurableSet A)
    (h : G) (ψ : G → ℝ≥0∞) :
    (m ((· * h) '' A))⁻¹ * ∫⁻ u in (· * h) '' A, ψ u ∂m =
      (m A)⁻¹ * ∫⁻ g in A, ψ (g * h) ∂m := by
  have hmod_pos : (Measure.modularCharacter h : ℝ≥0∞) ≠ 0 := by
    rw [TauCeti.modularCharacter_apply]
    exact ENNReal.coe_ne_zero.mpr (Measure.modularCharacterFun_pos h).ne'
  have hmod_top : (Measure.modularCharacter h : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hm_eq : (m ((· * h) '' A))⁻¹ =
      (Measure.modularCharacter h : ℝ≥0∞) * (m A)⁻¹ := by
    rw [measure_rightMul_image,
      ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hmod_top))
        (Or.inl (ENNReal.inv_ne_top.mpr hmod_pos)),
      inv_inv]
  rw [hm_eq, mul_comm _ (m A)⁻¹, mul_assoc, modularCharacter_mul_lintegral_rightMul_image hAm h ψ]

end HaarRightShift

section GreedyCovering

variable {G : Type*} [MeasurableSpace G] {m : Measure G}

private noncomputable def greedyList (m : Measure G) (S : G → Set G) (W : Set G)
    (φ : G → ℝ≥0∞) (r : ℝ≥0∞) : ℕ → Set G → List G
  | 0, _ => []
  | fuel + 1, B => by
      classical
      exact if hEx : ∃ h ∈ W, ∫⁻ u in S h ∩ B, (φ u + r) ∂m ≤ (r / 2) * m (S h) then
        let h := Classical.choose hEx
        h :: greedyList m S W φ r fuel (B ∪ S h)
      else []

private def listUnion (S : G → Set G) (hs : List G) : Set G :=
  ⋃ h ∈ hs, S h

private lemma measurableSet_listUnion {S : G → Set G} (hSm : ∀ h, MeasurableSet (S h))
    (hs : List G) : MeasurableSet (listUnion S hs) :=
  MeasurableSet.biUnion hs.finite_toSet.countable fun h _ ↦ hSm h

omit [MeasurableSpace G] in
private lemma listUnion_subset {S : G → Set G} {U : Set G} {hs : List G}
    (hsub : ∀ h ∈ hs, S h ⊆ U) : listUnion S hs ⊆ U := by
  intro u hu
  rcases mem_iUnion₂.mp hu with ⟨h, hh, huh⟩
  exact hsub h hh huh

private lemma greedyList_mem {S : G → Set G} {W : Set G} {φ : G → ℝ≥0∞} {r : ℝ≥0∞} :
    ∀ fuel B, ∀ h ∈ greedyList m S W φ r fuel B, h ∈ W
  | 0, _, _, hh => by simp [greedyList] at hh
  | fuel + 1, B, h, hh => by
      classical
      dsimp only [greedyList] at hh
      split_ifs at hh with hEx
      · rcases List.mem_cons.mp hh with rfl | hh_rest
        · exact (Classical.choose_spec hEx).1
        · exact greedyList_mem fuel (B ∪ S (Classical.choose hEx)) h hh_rest
      · simp at hh

private lemma greedyList_length_le {S : G → Set G} {W : Set G} {φ : G → ℝ≥0∞} {r : ℝ≥0∞} :
    ∀ fuel B, (greedyList m S W φ r fuel B).length ≤ fuel
  | 0, _ => by simp [greedyList]
  | fuel + 1, B => by
      classical
      dsimp only [greedyList]
      split_ifs
      · exact Nat.succ_le_succ (greedyList_length_le fuel _)
      · exact Nat.zero_le _

private lemma greedyList_term {S : G → Set G} {W : Set G} {φ : G → ℝ≥0∞} {r : ℝ≥0∞} :
    ∀ fuel B, (greedyList m S W φ r fuel B).length < fuel →
      ∀ h ∈ W, (r / 2) * m (S h) <
        ∫⁻ u in S h ∩ (B ∪ listUnion S (greedyList m S W φ r fuel B)), (φ u + r) ∂m
  | 0, _, hlt, _, _ => (Nat.not_lt_zero _ hlt).elim
  | fuel + 1, B, hlt, h, hhW => by
      classical
      dsimp only [greedyList] at hlt ⊢
      split_ifs with hEx
      · let h₀ := Classical.choose hEx
        simp only [hEx, ↓reduceDIte, List.length_cons] at hlt
        have hlt' : (greedyList m S W φ r fuel (B ∪ S h₀)).length < fuel :=
          Nat.lt_of_succ_lt_succ hlt
        have ih := greedyList_term fuel (B ∪ S h₀) hlt' h hhW
        have hunion : (B ∪ S h₀) ∪ listUnion S (greedyList m S W φ r fuel (B ∪ S h₀)) =
            B ∪ listUnion S (h₀ :: greedyList m S W φ r fuel (B ∪ S h₀)) := by
          ext u; simp [listUnion, or_assoc]
        rwa [← hunion]
      · push Not at hEx
        have hnil : listUnion S ([] : List G) = ∅ := by simp [listUnion]
        simpa [hnil] using hEx h hhW

private lemma greedyStep_piece_bounds {S B : Set G} (hSm : MeasurableSet S) (hBm : MeasurableSet B)
    (hS_top : m S < ⊤) {φ : G → ℝ≥0∞} {r : ℝ≥0∞} (hr_pos : 0 < r) (hr_top : r < ⊤)
    (havg : r < (m S)⁻¹ * ∫⁻ u in S, φ u ∂m)
    (hlow : ∫⁻ u in S ∩ B, (φ u + r) ∂m ≤ (r / 2) * m S) :
    (1 / 2 : ℝ≥0∞) * m S ≤ m (S \ B) ∧
      (r / 2) * m S ≤ ∫⁻ u in S \ B, φ u ∂m := by
  have hm_top : m S ≠ ⊤ := hS_top.ne
  have hm_pos : 0 < m S := by
    by_contra h0
    have hz : m S = 0 := le_antisymm (not_lt.mp h0) bot_le
    have hint_zero : ∫⁻ u in S, φ u ∂m = 0 := by
      rw [Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure]
    rw [hint_zero, mul_zero] at havg
    exact not_lt_bot havg
  have hrS_lt : r * m S < ∫⁻ u in S, φ u ∂m := by
    rw [← ENNReal.lt_div_iff_mul_lt (Or.inl hm_pos.ne') (Or.inl hm_top), div_eq_mul_inv,
      mul_comm (∫⁻ u in S, φ u ∂m) (m S)⁻¹]
    exact havg
  have hdisj : Disjoint (S \ B) (S ∩ B) := disjoint_sdiff_self_left.mono_right inter_subset_right
  have hunion : S = (S \ B) ∪ (S ∩ B) := (sdiff_union_inter S B).symm
  have hhalf_top : (r / 2) * m S < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.div_lt_top hr_top.ne (by norm_num)) hS_top
  have hm_inter_le : m (S ∩ B) ≤ (1 / 2 : ℝ≥0∞) * m S := by
    have hle1 : r * m (S ∩ B) ≤ ∫⁻ u in S ∩ B, (φ u + r) ∂m := by
      calc r * m (S ∩ B)
          = ∫⁻ _ in S ∩ B, r ∂m := (setLIntegral_const (S ∩ B) r).symm
        _ ≤ ∫⁻ u in S ∩ B, (φ u + r) ∂m := lintegral_mono fun u ↦ le_add_self
    have hle2 : r * m (S ∩ B) ≤ r * ((1 / 2 : ℝ≥0∞) * m S) := by
      calc r * m (S ∩ B)
          ≤ (r / 2) * m S := hle1.trans hlow
        _ = r * ((1 / 2 : ℝ≥0∞) * m S) := by
            rw [ENNReal.div_eq_inv_mul, mul_assoc, one_div, mul_left_comm r]
    exact (ENNReal.mul_le_mul_iff_right hr_pos.ne' hr_top.ne).mp hle2
  have hm_sdiff : (1 / 2 : ℝ≥0∞) * m S ≤ m (S \ B) := by
    have hm_eq : m S = m (S \ B) + m (S ∩ B) := by
      conv_lhs => rw [hunion]
      exact measure_union hdisj (hSm.inter hBm)
    have hadd : (1 / 2 : ℝ≥0∞) * m S + (1 / 2 : ℝ≥0∞) * m S = m S := by
      rw [← add_mul, ENNReal.add_halves, one_mul]
    have hle : (1 / 2 : ℝ≥0∞) * m S + m (S ∩ B) ≤ m (S \ B) + m (S ∩ B) := by
      calc (1 / 2 : ℝ≥0∞) * m S + m (S ∩ B)
          ≤ (1 / 2 : ℝ≥0∞) * m S + (1 / 2 : ℝ≥0∞) * m S := add_le_add_right hm_inter_le _
        _ = m S := hadd
        _ = m (S \ B) + m (S ∩ B) := hm_eq
    have hm_inter_top : m (S ∩ B) ≠ ⊤ :=
      (measure_mono inter_subset_left).trans_lt hS_top |>.ne
    exact (ENNReal.add_le_add_iff_right hm_inter_top).mp hle
  refine ⟨hm_sdiff, ?_⟩
  have hφ_inter : ∫⁻ u in S ∩ B, φ u ∂m ≤ (r / 2) * m S :=
    (lintegral_mono fun u ↦ le_self_add).trans hlow
  have hsplit : ∫⁻ u in S, φ u ∂m =
      (∫⁻ u in S \ B, φ u ∂m) + ∫⁻ u in S ∩ B, φ u ∂m := by
    conv_lhs => rw [hunion]
    exact lintegral_union (hSm.inter hBm) hdisj
  have hsum_r : (r / 2) * m S + (r / 2) * m S = r * m S := by
    rw [← add_mul, ENNReal.add_halves]
  have hle_sum : (r / 2) * m S + (r / 2) * m S ≤
      (∫⁻ u in S \ B, φ u ∂m) + (r / 2) * m S := by
    calc (r / 2) * m S + (r / 2) * m S
        = r * m S := hsum_r
      _ ≤ ∫⁻ u in S, φ u ∂m := hrS_lt.le
      _ = (∫⁻ u in S \ B, φ u ∂m) + ∫⁻ u in S ∩ B, φ u ∂m := hsplit
      _ ≤ (∫⁻ u in S \ B, φ u ∂m) + (r / 2) * m S := add_le_add_right hφ_inter _
  exact (ENNReal.add_le_add_iff_right hhalf_top.ne).mp hle_sum

private lemma greedyList_invariant {S : G → Set G} (hSm : ∀ h, MeasurableSet (S h))
    (hS_top : ∀ h, m (S h) < ⊤) {W : Set G} {φ : G → ℝ≥0∞} {r : ℝ≥0∞}
    (hr_pos : 0 < r) (hr_top : r < ⊤)
    (hW_avg : ∀ h ∈ W, r < (m (S h))⁻¹ * ∫⁻ u in S h, φ u ∂m) :
    ∀ fuel B, MeasurableSet B →
      let hs := greedyList m S W φ r fuel B
      (1 / 2 : ℝ≥0∞) * (hs.map (fun h ↦ m (S h))).sum ≤ m (listUnion S hs \ B) ∧
        (r / 2) * (hs.map (fun h ↦ m (S h))).sum ≤ ∫⁻ u in listUnion S hs \ B, φ u ∂m
  | 0, B, _ => by simp [greedyList, listUnion]
  | fuel + 1, B, hBm => by
      classical
      dsimp only [greedyList]
      split_ifs with hEx
      · let h := Classical.choose hEx
        have hhW : h ∈ W := (Classical.choose_spec hEx).1
        have hlow : ∫⁻ u in S h ∩ B, (φ u + r) ∂m ≤ (r / 2) * m (S h) :=
          (Classical.choose_spec hEx).2
        obtain ⟨hm_piece, hφ_piece⟩ := greedyStep_piece_bounds (hSm h) hBm (hS_top h)
          hr_pos hr_top (hW_avg h hhW) hlow
        have ih := greedyList_invariant hSm hS_top hr_pos hr_top hW_avg fuel (B ∪ S h)
          (hBm.union (hSm h))
        let rest := greedyList m S W φ r fuel (B ∪ S h)
        change (1 / 2 : ℝ≥0∞) * (rest.map (fun x ↦ m (S x))).sum ≤
            m (listUnion S rest \ (B ∪ S h)) ∧
          (r / 2) * (rest.map (fun x ↦ m (S x))).sum ≤
            ∫⁻ u in listUnion S rest \ (B ∪ S h), φ u ∂m at ih
        have hpart : listUnion S (h :: rest) \ B =
            (S h \ B) ∪ (listUnion S rest \ (B ∪ S h)) := by
          ext u
          simp only [listUnion, List.mem_cons, iUnion_iUnion_eq_or_left, Set.mem_sdiff, mem_union]
          tauto
        have hdisj : Disjoint (S h \ B) (listUnion S rest \ (B ∪ S h)) := by
          rw [Set.disjoint_left]
          intro u hu1 hu2
          exact hu2.2 (Or.inr hu1.1)
        have hms2 : MeasurableSet (listUnion S rest \ (B ∪ S h)) :=
          (measurableSet_listUnion hSm rest).diff (hBm.union (hSm h))
        constructor
        · calc (1 / 2 : ℝ≥0∞) * ((h :: rest).map (fun x ↦ m (S x))).sum
              = (1 / 2 : ℝ≥0∞) * m (S h) +
                  (1 / 2 : ℝ≥0∞) * (rest.map (fun x ↦ m (S x))).sum := by
                  simp [mul_add]
            _ ≤ m (S h \ B) + m (listUnion S rest \ (B ∪ S h)) := add_le_add hm_piece ih.1
            _ = m (listUnion S (h :: rest) \ B) := by
                rw [hpart, measure_union hdisj hms2]
        · calc (r / 2) * ((h :: rest).map (fun x ↦ m (S x))).sum
              = (r / 2) * m (S h) + (r / 2) * (rest.map (fun x ↦ m (S x))).sum := by
                  simp [mul_add]
            _ ≤ (∫⁻ u in S h \ B, φ u ∂m) + ∫⁻ u in listUnion S rest \ (B ∪ S h), φ u ∂m :=
                add_le_add hφ_piece ih.2
            _ = ∫⁻ u in listUnion S (h :: rest) \ B, φ u ∂m := by
                rw [hpart, lintegral_union hms2 hdisj]
      · simp [listUnion]

private lemma greedyList_complete_of_fuel {S : G → Set G} (hSm : ∀ h, MeasurableSet (S h))
    (hS_top : ∀ h, m (S h) < ⊤) {W KM : Set G} (_hKM_top : m KM < ⊤)
    (hSKM : ∀ h ∈ W, S h ⊆ KM) {c : ℝ≥0∞} (_hc_pos : 0 < c)
    (hSc : ∀ h ∈ W, c ≤ m (S h)) {φ : G → ℝ≥0∞} {r : ℝ≥0∞} (hr_pos : 0 < r) (hr_top : r < ⊤)
    (hW_avg : ∀ h ∈ W, r < (m (S h))⁻¹ * ∫⁻ u in S h, φ u ∂m)
    {fuel : ℕ} (hfuel : m KM < (fuel : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * c))
    {B : Set G} (hBm : MeasurableSet B) :
    let hs := greedyList m S W φ r fuel B
    (∀ h ∈ hs, h ∈ W) ∧
      (r / 2) * (hs.map (fun h ↦ m (S h))).sum ≤ ∫⁻ u in listUnion S hs \ B, φ u ∂m ∧
      ∀ h ∈ W, (r / 2) * m (S h) < ∫⁻ u in S h ∩ (B ∪ listUnion S hs), (φ u + r) ∂m := by
  let hs := greedyList m S W φ r fuel B
  have hmem : ∀ h ∈ hs, h ∈ W := greedyList_mem fuel B
  have hinv := greedyList_invariant hSm hS_top hr_pos hr_top hW_avg fuel B hBm
  have hlt : hs.length < fuel := by
    by_contra hge
    have hlen : hs.length = fuel :=
      le_antisymm (greedyList_length_le fuel B) (not_lt.mp hge)
    have hsum_lb : (fuel : ℝ≥0∞) * c ≤ (hs.map (fun h ↦ m (S h))).sum := by
      have hconst : (hs.map (fun _ ↦ c)).sum ≤ (hs.map (fun h ↦ m (S h))).sum :=
        List.sum_le_sum fun h hh ↦ hSc h (hmem h hh)
      simpa [hlen, List.sum_replicate, nsmul_eq_mul] using hconst
    have hm_KM : m (listUnion S hs \ B) ≤ m KM :=
      measure_mono (sdiff_subset.trans (listUnion_subset fun h hh ↦ hSKM h (hmem h hh)))
    have hcontr : m KM < m KM := calc
      m KM < (fuel : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * c) := hfuel
      _ = (1 / 2 : ℝ≥0∞) * ((fuel : ℝ≥0∞) * c) := by ring
      _ ≤ (1 / 2 : ℝ≥0∞) * (hs.map (fun h ↦ m (S h))).sum := mul_le_mul_right hsum_lb _
      _ ≤ m (listUnion S hs \ B) := hinv.1
      _ ≤ m KM := hm_KM
    exact lt_irrefl _ hcontr
  exact ⟨hmem, hinv.2, greedyList_term fuel B hlt⟩

end GreedyCovering

section DeterministicCovering

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  {m : Measure G} [m.IsHaarMeasure] [m.Regular]

omit [T2Space G] in
private lemma stage_W_measure_le {F_k W B_k : Set G} (hFkm : MeasurableSet F_k)
    (hFk_pos : 0 < m F_k) (hFk_top : m F_k < ⊤) (hBkm : MeasurableSet B_k)
    (hW_top : m W < ⊤) {φ : G → ℝ≥0∞} (hφ_meas : Measurable φ) {r : ℝ≥0∞}
    (hW_fail : ∀ h ∈ W, (r / 2) * m ((· * h) '' F_k) <
      ∫⁻ u in ((· * h) '' F_k) ∩ B_k, (φ u + r) ∂m) :
    (r / 2) * m W ≤ ∫⁻ u in B_k, (φ u + r) ∂m := by
  let ψ : G → ℝ≥0∞ := fun u ↦ φ u + r
  have hψ_meas : Measurable ψ := hφ_meas.add measurable_const
  have hW_bound : ∀ h ∈ W, (r / 2) * m F_k ≤ ∫⁻ g in F_k, B_k.indicator ψ (g * h) ∂m := by
    intro h hhW
    have hfail := hW_fail h hhW
    have hmod_pos : (Measure.modularCharacter h : ℝ≥0∞) ≠ 0 := by
      rw [TauCeti.modularCharacter_apply]
      exact ENNReal.coe_ne_zero.mpr (Measure.modularCharacterFun_pos h).ne'
    have hm_rel : (Measure.modularCharacter h : ℝ≥0∞) * m ((· * h) '' F_k) = m F_k := by
      rw [measure_rightMul_image, ← mul_assoc,
        ENNReal.mul_inv_cancel hmod_pos ENNReal.coe_ne_top, one_mul]
    have hint_rel :
        (Measure.modularCharacter h : ℝ≥0∞) *
          ∫⁻ u in ((· * h) '' F_k) ∩ B_k, ψ u ∂m =
          ∫⁻ g in F_k, B_k.indicator ψ (g * h) ∂m := by
      have hSm : MeasurableSet ((· * h) '' F_k) := by
        rw [rightMul_image_eq_preimage]
        exact hFkm.preimage (measurable_mul_const h⁻¹)
      have hset : ∫⁻ u in ((· * h) '' F_k) ∩ B_k, ψ u ∂m =
          ∫⁻ u in (· * h) '' F_k, B_k.indicator ψ u ∂m := by
        rw [← lintegral_indicator (hSm.inter hBkm), ← lintegral_indicator hSm,
          Set.indicator_indicator]
      rw [hset, modularCharacter_mul_lintegral_rightMul_image hFkm h (B_k.indicator ψ)]
    calc (r / 2) * m F_k
        = (Measure.modularCharacter h : ℝ≥0∞) * ((r / 2) * m ((· * h) '' F_k)) := by
            rw [← mul_assoc, mul_comm (Measure.modularCharacter h : ℝ≥0∞) (r / 2),
              mul_assoc, hm_rel]
      _ ≤ (Measure.modularCharacter h : ℝ≥0∞) *
            ∫⁻ u in ((· * h) '' F_k) ∩ B_k, ψ u ∂m :=
          mul_le_mul_right hfail.le _
      _ = ∫⁻ g in F_k, B_k.indicator ψ (g * h) ∂m := hint_rel
  have : IsFiniteMeasure (m.restrict F_k) := ⟨by simpa using hFk_top⟩
  have : IsFiniteMeasure (m.restrict W) := ⟨by simpa using hW_top⟩
  have hprod_meas : Measurable (fun p : G × G ↦ B_k.indicator ψ (p.1 * p.2)) :=
    (hψ_meas.indicator hBkm).comp measurable_mul
  have hint_W : (r / 2) * m F_k * m W ≤
      ∫⁻ h in W, ∫⁻ g in F_k, B_k.indicator ψ (g * h) ∂m ∂m := by
    calc (r / 2) * m F_k * m W
        = ∫⁻ _ in W, (r / 2) * m F_k ∂m := (setLIntegral_const W ((r / 2) * m F_k)).symm
      _ ≤ ∫⁻ h in W, ∫⁻ g in F_k, B_k.indicator ψ (g * h) ∂m ∂m := by
          refine lintegral_mono_ae (ae_iff.mpr ?_)
          have hmeas_lhs : Measurable fun h : G ↦
              ∫⁻ g in F_k, B_k.indicator ψ (g * h) ∂m := hprod_meas.lintegral_prod_left'
          have hbad : MeasurableSet
              {h : G | ¬ (r / 2) * m F_k ≤ ∫⁻ g in F_k, B_k.indicator ψ (g * h) ∂m} :=
            (measurableSet_le measurable_const hmeas_lhs).compl
          rw [Measure.restrict_apply hbad]
          have hempty : {h : G | ¬ (r / 2) * m F_k ≤ ∫⁻ g in F_k, B_k.indicator ψ (g * h) ∂m} ∩
              W = ∅ := by
            ext h
            simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
            intro hnot hhW
            exact hnot (hW_bound h hhW)
          rw [hempty, measure_empty]
  have hint_swap :
      (∫⁻ h in W, ∫⁻ g in F_k, B_k.indicator ψ (g * h) ∂m ∂m) =
        ∫⁻ g in F_k, ∫⁻ h in W, B_k.indicator ψ (g * h) ∂m ∂m := by
    rw [← lintegral_prod_symm _ hprod_meas.aemeasurable, ← lintegral_prod _ hprod_meas.aemeasurable]
  have hint_upper :
      (∫⁻ g in F_k, ∫⁻ h in W, B_k.indicator ψ (g * h) ∂m ∂m) ≤
        m F_k * ∫⁻ u in B_k, ψ u ∂m := by
    calc (∫⁻ g in F_k, ∫⁻ h in W, B_k.indicator ψ (g * h) ∂m ∂m)
        ≤ ∫⁻ g in F_k, ∫⁻ h, B_k.indicator ψ (g * h) ∂m ∂m := by
            refine lintegral_mono fun g ↦ ?_
            exact setLIntegral_le_lintegral W (fun h ↦ B_k.indicator ψ (g * h))
      _ = ∫⁻ _ in F_k, ∫⁻ u in B_k, ψ u ∂m ∂m := by
            refine lintegral_congr fun g ↦ ?_
            rw [(measurePreserving_mul_left m g).lintegral_comp_emb
              (MeasurableEquiv.mulLeft g).measurableEmbedding (B_k.indicator ψ),
              lintegral_indicator hBkm]
      _ = m F_k * ∫⁻ u in B_k, ψ u ∂m := by
            rw [setLIntegral_const, mul_comm]
  have hfull : m F_k * ((r / 2) * m W) ≤ m F_k * ∫⁻ u in B_k, ψ u ∂m := by
    calc m F_k * ((r / 2) * m W)
        = (r / 2) * m F_k * m W := by ring
      _ ≤ ∫⁻ h in W, ∫⁻ g in F_k, B_k.indicator ψ (g * h) ∂m ∂m := hint_W
      _ = ∫⁻ g in F_k, ∫⁻ h in W, B_k.indicator ψ (g * h) ∂m ∂m := hint_swap
      _ ≤ m F_k * ∫⁻ u in B_k, ψ u ∂m := hint_upper
  exact (ENNReal.mul_le_mul_iff_right hFk_pos.ne' hFk_top.ne).mp hfull

private noncomputable def runStages (m : Measure G) (F : ℕ → Set G) (M : Set G) (N : ℕ)
    (φ : G → ℝ≥0∞) (r : ℝ≥0∞) (fuel : ℕ → ℕ) : ℕ → List (ℕ × G)
  | 0 => []
  | t + 1 =>
      let prev := runStages m F M N φ r fuel t
      let S : ℕ → G → Set G := fun k h ↦ (· * h) '' F k
      let B := ⋃ q ∈ prev, S q.1 q.2
      let k := N - t
      let W := {h ∈ M | r < (m (S k h))⁻¹ * ∫⁻ u in S k h, φ u ∂m ∧ Disjoint (S k h) B}
      let hs := greedyList m (S k) W φ r (fuel k) B
      (hs.map fun h ↦ (k, h)) ++ prev

private lemma deterministic_covering_bound
    {F : ℕ → Set G} (hFc : ∀ n, IsCompact (F n)) (hF_pos : ∀ n, 0 < m (F n))
    {C : ℝ≥0} (hC : ∀ n : ℕ, m (⋃ k < n, (F k)⁻¹ * F n) ≤ (C : ℝ≥0∞) * m (F n))
    (N : ℕ) {M : Set G} (hMc : IsCompact M) (_hM_pos : 0 < m M)
    {φ : G → ℝ≥0∞} (hφ_meas : Measurable φ) {r : ℝ≥0∞} (hr_pos : 0 < r) (hr_top : r < ⊤) :
    let K := ⋃ k ≤ N, F k
    let S : ℕ → G → Set G := fun k h ↦ (· * h) '' F k
    m {h ∈ M | ∃ k ≤ N, r < (m (S k h))⁻¹ * ∫⁻ u in S k h, φ u ∂m} ≤
      ((6 + 2 * (C : ℝ≥0∞)) / r) * ∫⁻ u in K * M, φ u ∂m := by
  intro K S
  have hKc : IsCompact K := (finite_le_nat N).isCompact_biUnion fun k _ ↦ hFc k
  have hKM_top : m (K * M) < ⊤ := (hKc.mul hMc).measure_lt_top
  have hSm : ∀ k h, MeasurableSet (S k h) := fun k h ↦
    ((hFc k).image (continuous_mul_const h)).isClosed.measurableSet
  have hS_top : ∀ k h, m (S k h) < ⊤ := fun k h ↦
    ((hFc k).image (continuous_mul_const h)).measure_lt_top
  have hSKM : ∀ k ≤ N, ∀ h ∈ M, S k h ⊆ K * M := by
    intro k hk h hhM u hu
    rcases hu with ⟨g, hg, rfl⟩
    exact Set.mem_mul.mpr ⟨g, mem_iUnion₂.mpr ⟨k, hk, hg⟩, h, hhM, rfl⟩
  have hbdd_mod : BddAbove ((fun h ↦ Measure.modularCharacter h) '' M) :=
    (hMc.image TauCeti.continuous_modularCharacter).bddAbove
  obtain ⟨D₀, hD₀⟩ := hbdd_mod
  let D : ℝ≥0 := max D₀ 1
  have hSc : ∀ k h, h ∈ M → (D : ℝ≥0∞)⁻¹ * m (F k) ≤ m (S k h) := by
    intro k h hhM
    have hle : Measure.modularCharacter h ≤ D := (hD₀ ⟨h, hhM, rfl⟩).trans (le_max_left _ _)
    rw [measure_rightMul_image]
    exact mul_le_mul_left (ENNReal.inv_le_inv.mpr (ENNReal.coe_le_coe.mpr hle)) _
  have hhalf_c_pos : ∀ k, (1 / 2 : ℝ≥0∞) * ((D : ℝ≥0∞)⁻¹ * m (F k)) ≠ 0 := fun k ↦
    (ENNReal.mul_pos (by norm_num) (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
      (hF_pos k).ne').ne').ne'
  let fuel : ℕ → ℕ := fun k ↦
    Classical.choose (ENNReal.exists_nat_mul_gt (hhalf_c_pos k) hKM_top.ne)
  have hfuel : ∀ k, m (K * M) < (fuel k : ℝ≥0∞) *
      ((1 / 2 : ℝ≥0∞) * ((D : ℝ≥0∞)⁻¹ * m (F k))) := fun k ↦
    Classical.choose_spec (ENNReal.exists_nat_mul_gt (hhalf_c_pos k) hKM_top.ne)
  let acc := runStages m F M N φ r fuel
  let B : ℕ → Set G := fun t ↦ ⋃ q ∈ acc t, S q.1 q.2
  let E : ℕ → Set G := fun k ↦ {h ∈ M | r < (m (S k h))⁻¹ * ∫⁻ u in S k h, φ u ∂m}
  let W_st : ℕ → Set G := fun t ↦
    {h ∈ M | r < (m (S (N - t) h))⁻¹ * ∫⁻ u in S (N - t) h, φ u ∂m ∧ Disjoint (S (N - t) h) (B t)}
  let C_st : ℕ → Set G := fun t ↦ {h ∈ E (N - t) | ¬ Disjoint (S (N - t) h) (B t)}
  have hBm : ∀ t, MeasurableSet (B t) := fun t ↦
    MeasurableSet.biUnion (acc t).finite_toSet.countable fun q _ ↦ hSm q.1 q.2
  have hB_mono : ∀ t, B t ⊆ B (t + 1) := by
    intro t u hu
    rcases mem_iUnion₂.mp hu with ⟨q, hq, huq⟩
    exact mem_iUnion₂.mpr ⟨q, List.mem_append_right _ hq, huq⟩
  have hB_monotone : Monotone B := monotone_nat_of_le_succ hB_mono
  have hacc_props : ∀ t,
      (∀ q ∈ acc t, q.1 ≤ N ∧ q.2 ∈ M ∧ ∃ s < t, q.1 = N - s) ∧
      (r / 2) * ((acc t).map fun q ↦ m (S q.1 q.2)).sum ≤ ∫⁻ u in B t, φ u ∂m := by
    intro t
    induction t with
    | zero => simp [acc, runStages, B]
    | succ t ih =>
        let k := N - t
        have hkN : k ≤ N := Nat.sub_le N t
        have hc_pos : 0 < (D : ℝ≥0∞)⁻¹ * m (F k) :=
          ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top) (hF_pos k).ne'
        have hW_avg : ∀ h ∈ W_st t, r < (m (S k h))⁻¹ * ∫⁻ u in S k h, φ u ∂m :=
          fun _ hh ↦ hh.2.1
        have hW_sub_M : W_st t ⊆ M := fun _ hh ↦ hh.1
        let hs := greedyList m (S k) (W_st t) φ r (fuel k) (B t)
        obtain ⟨hmem, hsum, _⟩ := greedyList_complete_of_fuel (hSm k) (hS_top k) hKM_top
          (fun h hhW ↦ hSKM k hkN h (hW_sub_M hhW)) hc_pos (fun h hhW ↦ hSc k h (hW_sub_M hhW))
          hr_pos hr_top hW_avg (hfuel k) (hBm t)
        have hacc_succ : acc (t + 1) = (hs.map fun h ↦ (k, h)) ++ acc t := rfl
        have hB_succ : B (t + 1) = B t ∪ (listUnion (S k) hs \ B t) := by
          ext u
          rw [show B (t + 1) = ⋃ q ∈ acc (t + 1), S q.1 q.2 from rfl, hacc_succ]
          simp only [B, listUnion, List.mem_append, List.mem_map, mem_union,
            Set.mem_sdiff, mem_iUnion]
          constructor
          · rintro ⟨q, (⟨h, hh, rfl⟩ | hq), huq⟩
            · by_cases huB : ∃ q, ∃ (_ : q ∈ acc t), u ∈ S q.1 q.2
              · exact Or.inl huB
              · exact Or.inr ⟨⟨h, hh, huq⟩, huB⟩
            · exact Or.inl ⟨q, hq, huq⟩
          · rintro (⟨q, hq, huq⟩ | ⟨⟨h, hh, huh⟩, _⟩)
            · exact ⟨q, Or.inr hq, huq⟩
            · exact ⟨(k, h), Or.inl ⟨h, hh, rfl⟩, huh⟩
        have hdisj : Disjoint (B t) (listUnion (S k) hs \ B t) :=
          disjoint_sdiff_self_right
        have hnew_m : MeasurableSet (listUnion (S k) hs \ B t) :=
          (measurableSet_listUnion (hSm k) hs).diff (hBm t)
        constructor
        · intro q hq
          rcases List.mem_append.mp (hacc_succ ▸ hq) with hq_new | hq_old
          · rcases List.mem_map.mp hq_new with ⟨h, hh, rfl⟩
            exact ⟨hkN, hW_sub_M (hmem h hh), t, Nat.lt_succ_self t, rfl⟩
          · obtain ⟨h1, h2, s, hs_lt, hq_eq⟩ := ih.1 q hq_old
            exact ⟨h1, h2, s, Nat.lt_succ_of_lt hs_lt, hq_eq⟩
        · have hmap_eq : ((hs.map fun h ↦ (k, h)).map fun q ↦ m (S q.1 q.2)).sum =
              (hs.map fun h ↦ m (S k h)).sum := by
            simp only [List.map_map, Function.comp_def]
          change (r / 2) * (hs.map fun h ↦ m (S k h)).sum ≤
            ∫⁻ u in listUnion (S k) hs \ B t, φ u ∂m at hsum
          rw [hacc_succ, List.map_append, List.sum_append, hmap_eq, mul_add, hB_succ,
            lintegral_union hnew_m hdisj, add_comm (∫⁻ u in B t, φ u ∂m)]
          exact add_le_add hsum ih.2
  have hB_sub_KM : ∀ t, B t ⊆ K * M := by
    intro t u hu
    rcases mem_iUnion₂.mp hu with ⟨q, hq, huq⟩
    obtain ⟨hq1, hq2, _⟩ := (hacc_props t).1 q hq
    exact hSKM q.1 hq1 q.2 hq2 huq
  have hsum_all' : (r / 2) * ((acc (N + 1)).map fun q ↦ m (S q.1 q.2)).sum ≤
      ∫⁻ u in K * M, φ u ∂m :=
    (hacc_props (N + 1)).2.trans (lintegral_mono_set (hB_sub_KM (N + 1)))
  have hB_all_le_sum : m (B (N + 1)) ≤ ((acc (N + 1)).map fun q ↦ m (S q.1 q.2)).sum := by
    classical
    calc m (B (N + 1))
        ≤ ∑ q ∈ (acc (N + 1)).toFinset, m (S q.1 q.2) := by
            refine (measure_mono ?_).trans (measure_biUnion_finset_le _ _)
            intro u hu
            rcases mem_iUnion₂.mp hu with ⟨q, hq, huq⟩
            exact mem_iUnion₂.mpr ⟨q, List.mem_toFinset.mpr hq, huq⟩
      _ ≤ ((acc (N + 1)).map fun q ↦ m (S q.1 q.2)).sum := by
            clear hsum_all'
            induction (acc (N + 1)) with
            | nil => simp
            | cons a l ih =>
                simp only [List.map_cons, List.sum_cons]
                by_cases ha : a ∈ l.toFinset
                · rw [List.toFinset_cons, Finset.insert_eq_of_mem ha]
                  exact ih.trans le_add_self
                · rw [List.toFinset_cons, Finset.sum_insert ha]
                  exact add_le_add le_rfl ih
  have hr2_pos : r / 2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hr_pos.ne', by norm_num⟩
  have hr2_top : r / 2 ≠ ⊤ := (ENNReal.div_lt_top hr_top.ne (by norm_num)).ne
  have hr2_inv : (r / 2)⁻¹ = 2 / r := by
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      inv_inv, ENNReal.div_eq_inv_mul, mul_comm]
  have hm_B_all : m (B (N + 1)) ≤ (2 / r) * ∫⁻ u in K * M, φ u ∂m := by
    have hmul : (r / 2) * m (B (N + 1)) ≤ ∫⁻ u in K * M, φ u ∂m :=
      (mul_le_mul_right hB_all_le_sum _).trans hsum_all'
    rw [← hr2_inv]
    calc m (B (N + 1)) = (r / 2)⁻¹ * ((r / 2) * m (B (N + 1))) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hr2_pos hr2_top, one_mul]
      _ ≤ (r / 2)⁻¹ * ∫⁻ u in K * M, φ u ∂m := mul_le_mul_right hmul _
  have hsum_le_2r : ((acc (N + 1)).map fun q ↦ m (S q.1 q.2)).sum ≤
      (2 / r) * ∫⁻ u in K * M, φ u ∂m := by
    rw [← hr2_inv]
    calc ((acc (N + 1)).map fun q ↦ m (S q.1 q.2)).sum
        = (r / 2)⁻¹ * ((r / 2) * ((acc (N + 1)).map fun q ↦ m (S q.1 q.2)).sum) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hr2_pos hr2_top, one_mul]
      _ ≤ (r / 2)⁻¹ * ∫⁻ u in K * M, φ u ∂m := mul_le_mul_right hsum_all' _
  -- Bound the union of `C_st t` for `t ≤ N`.
  have hC_sub : (⋃ t ≤ N, C_st t) ⊆
      ⋃ q ∈ acc (N + 1), (· * q.2) '' (⋃ j < q.1, (F j)⁻¹ * F q.1) := by
    intro h hh
    rcases mem_iUnion₂.mp hh with ⟨t, htN, hhC⟩
    have hnd : ¬ Disjoint (S (N - t) h) (B t) := hhC.2
    rw [Set.not_disjoint_iff] at hnd
    rcases hnd with ⟨u, huS, huB⟩
    rcases mem_iUnion₂.mp huB with ⟨q, hq_acc, huq⟩
    have hq_all : q ∈ acc (N + 1) := by
      have hsub_acc : ∀ a b, a ≤ b → acc a ⊆ acc b := fun a b hab ↦ by
        induction hab with
        | refl => exact List.Subset.refl _
        | step _ ih => exact List.Subset.trans ih (List.subset_append_right _ _)
      exact hsub_acc t (N + 1) (Nat.le_succ_of_le htN) hq_acc
    obtain ⟨_, _, s, hs_lt, hq1_eq⟩ := (hacc_props t).1 q hq_acc
    have hlt_q : N - t < q.1 := by omega
    rcases huS with ⟨g, hg, hug⟩
    rcases huq with ⟨g', hg', hug'⟩
    have hprod_eq : g' * q.2 = g * h := hug'.trans hug.symm
    have hh_eq : (g⁻¹ * g') * q.2 = h := by
      calc (g⁻¹ * g') * q.2 = g⁻¹ * (g' * q.2) := by rw [mul_assoc]
        _ = g⁻¹ * (g * h) := by rw [hprod_eq]
        _ = h := by simp
    refine mem_iUnion₂.mpr ⟨q, hq_all, g⁻¹ * g', mem_iUnion₂.mpr ⟨N - t, hlt_q, ?_⟩, hh_eq⟩
    exact Set.mem_mul.mpr ⟨g⁻¹, Set.mem_inv.mpr (by simpa only [inv_inv] using hg), g', hg', rfl⟩
  have hm_C_le : m (⋃ t ≤ N, C_st t) ≤
      ((2 * (C : ℝ≥0∞)) / r) * ∫⁻ u in K * M, φ u ∂m := by
    classical
    have hpiece : ∀ q : ℕ × G,
        m ((· * q.2) '' (⋃ j < q.1, (F j)⁻¹ * F q.1)) ≤ (C : ℝ≥0∞) * m (S q.1 q.2) := by
      intro q
      rw [measure_rightMul_image, measure_rightMul_image]
      calc (Measure.modularCharacter q.2 : ℝ≥0∞)⁻¹ * m (⋃ j < q.1, (F j)⁻¹ * F q.1)
          ≤ (Measure.modularCharacter q.2 : ℝ≥0∞)⁻¹ * ((C : ℝ≥0∞) * m (F q.1)) :=
              mul_le_mul_right (hC q.1) _
        _ = (C : ℝ≥0∞) * ((Measure.modularCharacter q.2 : ℝ≥0∞)⁻¹ * m (F q.1)) := by ring
    calc m (⋃ t ≤ N, C_st t)
        ≤ m (⋃ q ∈ acc (N + 1), (· * q.2) '' (⋃ j < q.1, (F j)⁻¹ * F q.1)) :=
            measure_mono hC_sub
      _ ≤ ∑ q ∈ (acc (N + 1)).toFinset, m ((· * q.2) '' (⋃ j < q.1, (F j)⁻¹ * F q.1)) := by
            refine (measure_mono ?_).trans (measure_biUnion_finset_le _ _)
            intro h hh
            rcases mem_iUnion₂.mp hh with ⟨q, hq, hhq⟩
            exact mem_iUnion₂.mpr ⟨q, List.mem_toFinset.mpr hq, hhq⟩
      _ ≤ ∑ q ∈ (acc (N + 1)).toFinset, (C : ℝ≥0∞) * m (S q.1 q.2) :=
            Finset.sum_le_sum fun q _ ↦ hpiece q
      _ = (C : ℝ≥0∞) * ∑ q ∈ (acc (N + 1)).toFinset, m (S q.1 q.2) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (C : ℝ≥0∞) * ((acc (N + 1)).map fun q ↦ m (S q.1 q.2)).sum := by
            refine mul_le_mul_right ?_ _
            clear hsum_all' hm_B_all hsum_le_2r
            induction (acc (N + 1)) with
            | nil => simp
            | cons a l ih =>
                simp only [List.map_cons, List.sum_cons]
                by_cases ha : a ∈ l.toFinset
                · rw [List.toFinset_cons, Finset.insert_eq_of_mem ha]; exact ih.trans le_add_self
                · rw [List.toFinset_cons, Finset.sum_insert ha]; exact add_le_add le_rfl ih
      _ ≤ (C : ℝ≥0∞) * ((2 / r) * ∫⁻ u in K * M, φ u ∂m) := mul_le_mul_right hsum_le_2r _
      _ = ((2 * (C : ℝ≥0∞)) / r) * ∫⁻ u in K * M, φ u ∂m := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
  -- Bound the union of `W_st t` for `t ≤ N`.
  let D_st : ℕ → Set G := fun t ↦ B (t + 1) \ B t
  have hD_meas : ∀ t, MeasurableSet (D_st t) := fun t ↦ (hBm (t + 1)).diff (hBm t)
  have hD_disj : Pairwise (Disjoint on D_st) := by
    intro t₁ t₂ hne
    change Disjoint (D_st t₁) (D_st t₂)
    rw [Set.disjoint_left]
    intro u hu1 hu2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hu2.2 (hB_monotone (Nat.succ_le_of_lt hlt) hu1.1)
    · exact hu1.2 (hB_monotone (Nat.succ_le_of_lt hlt) hu2.1)
  have hW_bound : ∀ t ≤ N, (r / 2) * m (W_st t) ≤ ∫⁻ u in D_st t, (φ u + r) ∂m := by
    intro t _
    let k := N - t
    have hc_pos : 0 < (D : ℝ≥0∞)⁻¹ * m (F k) :=
      ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top) (hF_pos k).ne'
    have hW_avg : ∀ h ∈ W_st t, r < (m (S k h))⁻¹ * ∫⁻ u in S k h, φ u ∂m :=
      fun _ hh ↦ hh.2.1
    have hW_sub_M : W_st t ⊆ M := fun _ hh ↦ hh.1
    obtain ⟨_, _, hterm⟩ := greedyList_complete_of_fuel (hSm k) (hS_top k) hKM_top
      (fun h hhW ↦ hSKM k (Nat.sub_le N t) h (hW_sub_M hhW)) hc_pos
      (fun h hhW ↦ hSc k h (hW_sub_M hhW)) hr_pos hr_top hW_avg (hfuel k) (hBm t)
    have hW_top : m (W_st t) < ⊤ := (measure_mono hW_sub_M).trans_lt hMc.measure_lt_top
    have hfail : ∀ h ∈ W_st t, (r / 2) * m (S k h) <
        ∫⁻ u in S k h ∩ D_st t, (φ u + r) ∂m := by
      intro h hhW
      have ht := hterm h hhW
      have hacc_succ : acc (t + 1) =
          ((greedyList m (S k) (W_st t) φ r (fuel k) (B t)).map fun h' ↦ (k, h')) ++ acc t :=
        rfl
      have hB_succ : B (t + 1) =
          B t ∪ listUnion (S k) (greedyList m (S k) (W_st t) φ r (fuel k) (B t)) := by
        ext u
        rw [show B (t + 1) = ⋃ q ∈ acc (t + 1), S q.1 q.2 from rfl, hacc_succ]
        simp only [B, listUnion, List.mem_append, List.mem_map, mem_union, mem_iUnion]
        constructor
        · rintro ⟨q, (⟨h', hh', rfl⟩ | hq), huq⟩
          · exact Or.inr ⟨h', hh', huq⟩
          · exact Or.inl ⟨q, hq, huq⟩
        · rintro (⟨q, hq, huq⟩ | ⟨h', hh', hu'⟩)
          · exact ⟨q, Or.inr hq, huq⟩
          · exact ⟨(k, h'), Or.inl ⟨h', hh', rfl⟩, hu'⟩
      have hset_eq : S k h ∩
            (B t ∪ listUnion (S k) (greedyList m (S k) (W_st t) φ r (fuel k) (B t))) =
          S k h ∩ D_st t := by
        rw [← hB_succ]
        ext u
        refine ⟨fun ⟨huS, huB⟩ ↦ ⟨huS, huB, fun huBt ↦ ?_⟩, fun ⟨huS, huD⟩ ↦ ⟨huS, huD.1⟩⟩
        exact Set.disjoint_left.mp hhW.2.2 huS huBt
      rwa [← hset_eq]
    exact stage_W_measure_le (hFc k).isClosed.measurableSet (hF_pos k) (hFc k).measure_lt_top
      (hD_meas t) hW_top hφ_meas hfail
  have hsum_W_mul : (r / 2) * m (⋃ t ≤ N, W_st t) ≤ ∫⁻ u in B (N + 1), (φ u + r) ∂m := by
    have hD_sub : (⋃ t ∈ Finset.range (N + 1), D_st t) ⊆ B (N + 1) := by
      intro u hu
      rcases mem_iUnion₂.mp hu with ⟨t, ht, hut⟩
      rw [Finset.mem_range, Nat.lt_succ_iff] at ht
      exact hB_monotone (Nat.succ_le_succ ht) hut.1
    calc (r / 2) * m (⋃ t ≤ N, W_st t)
        ≤ (r / 2) * ∑ t ∈ Finset.range (N + 1), m (W_st t) := by
            refine mul_le_mul_right ((measure_mono ?_).trans (measure_biUnion_finset_le _ _)) _
            intro h hh
            rcases mem_iUnion₂.mp hh with ⟨t, ht, hht⟩
            exact mem_iUnion₂.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_of_le ht), hht⟩
      _ = ∑ t ∈ Finset.range (N + 1), ((r / 2) * m (W_st t)) := Finset.mul_sum _ _ _
      _ ≤ ∑ t ∈ Finset.range (N + 1), ∫⁻ u in D_st t, (φ u + r) ∂m :=
            Finset.sum_le_sum fun t ht ↦ hW_bound t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
      _ = ∫⁻ u in (⋃ t ∈ Finset.range (N + 1), D_st t), (φ u + r) ∂m := by
            rw [lintegral_biUnion_finset (fun t₁ _ t₂ _ hne ↦ hD_disj hne)
              (fun t _ ↦ hD_meas t)]
      _ ≤ ∫⁻ u in B (N + 1), (φ u + r) ∂m := lintegral_mono_set hD_sub
  have hm_W_le : m (⋃ t ≤ N, W_st t) ≤ (6 / r) * ∫⁻ u in K * M, φ u ∂m := by
    have hsplit : ∫⁻ u in B (N + 1), (φ u + r) ∂m ≤
        (∫⁻ u in K * M, φ u ∂m) + r * m (B (N + 1)) := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      exact add_le_add (lintegral_mono_set (hB_sub_KM (N + 1))) le_rfl
    have hr_mul_B : r * m (B (N + 1)) ≤ 2 * ∫⁻ u in K * M, φ u ∂m := by
      calc r * m (B (N + 1))
          ≤ r * ((2 / r) * ∫⁻ u in K * M, φ u ∂m) := mul_le_mul_right hm_B_all _
        _ = (r * (2 / r)) * ∫⁻ u in K * M, φ u ∂m := by ring
        _ = 2 * ∫⁻ u in K * M, φ u ∂m := by
            rw [ENNReal.div_eq_inv_mul, mul_left_comm, ← mul_assoc,
              ENNReal.inv_mul_cancel hr_pos.ne' hr_top.ne, one_mul]
    have hbound3 : (r / 2) * m (⋃ t ≤ N, W_st t) ≤ 3 * ∫⁻ u in K * M, φ u ∂m := by
      calc (r / 2) * m (⋃ t ≤ N, W_st t)
          ≤ ∫⁻ u in B (N + 1), (φ u + r) ∂m := hsum_W_mul
        _ ≤ (∫⁻ u in K * M, φ u ∂m) + r * m (B (N + 1)) := hsplit
        _ ≤ (∫⁻ u in K * M, φ u ∂m) + 2 * ∫⁻ u in K * M, φ u ∂m := add_le_add_right hr_mul_B _
        _ = 3 * ∫⁻ u in K * M, φ u ∂m := by
            calc ∫⁻ u in K * M, φ u ∂m + 2 * ∫⁻ u in K * M, φ u ∂m
                = 1 * ∫⁻ u in K * M, φ u ∂m + 2 * ∫⁻ u in K * M, φ u ∂m := by rw [one_mul]
              _ = (1 + 2 : ℝ≥0∞) * ∫⁻ u in K * M, φ u ∂m := (add_mul 1 2 _).symm
              _ = 3 * ∫⁻ u in K * M, φ u ∂m := by norm_num
    have hinv : (r / 2)⁻¹ * 3 = 6 / r := by
      rw [hr2_inv, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      calc (r⁻¹ * 2) * 3 = r⁻¹ * (2 * 3 : ℝ≥0∞) := by ring
        _ = r⁻¹ * 6 := by norm_num
    calc m (⋃ t ≤ N, W_st t)
        = (r / 2)⁻¹ * ((r / 2) * m (⋃ t ≤ N, W_st t)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hr2_pos hr2_top, one_mul]
      _ ≤ (r / 2)⁻¹ * (3 * ∫⁻ u in K * M, φ u ∂m) := mul_le_mul_right hbound3 _
      _ = ((r / 2)⁻¹ * 3) * ∫⁻ u in K * M, φ u ∂m := by ring
      _ = (6 / r) * ∫⁻ u in K * M, φ u ∂m := by rw [hinv]
  have hE_sub : {h ∈ M | ∃ k ≤ N, r < (m (S k h))⁻¹ * ∫⁻ u in S k h, φ u ∂m} ⊆
      (⋃ t ≤ N, C_st t) ∪ (⋃ t ≤ N, W_st t) := by
    rintro h ⟨hhM, k, hkN, havg⟩
    let t := N - k
    have htN : t ≤ N := Nat.sub_le N k
    have hNt : N - t = k := Nat.sub_sub_self hkN
    have hhE : h ∈ E (N - t) := by rw [hNt]; exact ⟨hhM, havg⟩
    by_cases hdisj : Disjoint (S (N - t) h) (B t)
    · exact Or.inr (mem_iUnion₂.mpr ⟨t, htN, hhE.1, hhE.2, hdisj⟩)
    · exact Or.inl (mem_iUnion₂.mpr ⟨t, htN, hhE, hdisj⟩)
  calc m {h ∈ M | ∃ k ≤ N, r < (m (S k h))⁻¹ * ∫⁻ u in S k h, φ u ∂m}
      ≤ m ((⋃ t ≤ N, C_st t) ∪ (⋃ t ≤ N, W_st t)) := measure_mono hE_sub
    _ ≤ m (⋃ t ≤ N, C_st t) + m (⋃ t ≤ N, W_st t) := measure_union_le _ _
    _ ≤ ((2 * (C : ℝ≥0∞)) / r) * ∫⁻ u in K * M, φ u ∂m +
          (6 / r) * ∫⁻ u in K * M, φ u ∂m := add_le_add hm_C_le hm_W_le
    _ = ((6 + 2 * (C : ℝ≥0∞)) / r) * ∫⁻ u in K * M, φ u ∂m := by
          rw [← add_mul, ENNReal.add_div, add_comm (6 / r)]

end DeterministicCovering

section MaximalTheorem

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  {m : Measure G} [m.IsHaarMeasure] [m.Regular]
  [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]
  {μ : Measure X} [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]

private lemma folnerAverage_maximal_ineq_measurable
    {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F)
    {C : ℝ≥0} (hC : ∀ n : ℕ, m (⋃ k < n, (F k)⁻¹ * F n) ≤ (C : ℝ≥0∞) * m (F n))
    (N : ℕ) {lam : ℝ} (hlam : 0 < lam) {f : X → ℝ} (hf_meas : Measurable f) :
    μ {x | ∃ k ≤ N, lam < folnerAverage m (F k) (fun y ↦ |f y|) x} ≤
      ENNReal.ofReal ((12 + 4 * (C : ℝ)) / lam) * ∫⁻ y, ENNReal.ofReal |f y| ∂μ := by
  let K : Set G := ⋃ k ≤ N, F k
  have hKc : IsCompact K := (finite_le_nat N).isCompact_biUnion fun k _ ↦ hF.isCompact k
  have hlim := hF.tendsto_diff_div hKc
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  let M : Set G := F L
  have hMc : IsCompact M := hF.isCompact L
  have hM_pos : 0 < m M := hF.measure_pos L
  have hM_top : m M < ⊤ := hMc.measure_lt_top
  have hM_meas : MeasurableSet M := hMc.isClosed.measurableSet
  have hKM_le : m (K * M) ≤ 2 * m M := by
    have hdiv := hL L le_rfl
    have hm_pos_real : 0 < (m M).toReal := hF.measure_toReal_pos L
    have hm_diff_le : (m ((K * M) \ M)).toReal ≤ (m M).toReal :=
      (div_lt_one hm_pos_real).mp hdiv |>.le
    have hdiff_ne : m ((K * M) \ M) ≠ ⊤ :=
      ne_top_of_le_ne_top (hKc.mul hMc).measure_lt_top.ne (measure_mono sdiff_subset)
    have hdiff_le : m ((K * M) \ M) ≤ m M :=
      (ENNReal.toReal_le_toReal hdiff_ne hM_top.ne).mp hm_diff_le
    calc m (K * M)
        ≤ m (M ∪ ((K * M) \ M)) := measure_mono fun u hu ↦ by
            by_cases huM : u ∈ M <;> simp [hu, huM]
      _ ≤ m M + m ((K * M) \ M) := measure_union_le _ _
      _ ≤ m M + m M := add_le_add_right hdiff_le _
      _ = 2 * m M := (two_mul (m M)).symm
  let E : Set X := {x | ∃ k ≤ N, lam < folnerAverage m (F k) (fun y ↦ |f y|) x}
  have havg_meas : ∀ k, Measurable fun x ↦ folnerAverage m (F k) (fun y ↦ |f y|) x := by
    intro k
    have : IsFiniteMeasure (m.restrict (F k)) := ⟨by simpa using (hF.isCompact k).measure_lt_top⟩
    have hsm : StronglyMeasurable fun p : G × X ↦ |f (p.1 • p.2)| :=
      ((continuous_abs.measurable.comp hf_meas).comp measurable_smul).stronglyMeasurable
    exact (hsm.integral_prod_left'.const_mul _).measurable
  have hEm : MeasurableSet E := by
    have hEeq : E = ⋃ k ∈ Finset.range (N + 1),
        {x | lam < folnerAverage m (F k) (fun y ↦ |f y|) x} := by
      ext x
      simp [E]
    rw [hEeq]
    exact MeasurableSet.biUnion (Finset.range (N + 1)).countable_toSet fun k _ ↦
      measurableSet_lt measurable_const (havg_meas k)
  have hprod_meas : MeasurableSet {p : G × X | p.1 • p.2 ∈ E} :=
    hEm.preimage measurable_smul
  have : IsFiniteMeasure (m.restrict M) := ⟨by simpa using hM_top⟩
  have hton_left : ∫⁻ h in M, μ {x | h • x ∈ E} ∂m = m M * μ E := by
    have hconst : ∀ h : G, μ {x | h • x ∈ E} = μ E := fun h ↦ by
      change μ ((h • ·) ⁻¹' E) = μ E
      exact SMulInvariantMeasure.measure_preimage_smul h hEm
    simp_rw [hconst, setLIntegral_const, mul_comm]
  have hton_swap :
      ∫⁻ h in M, μ {x | h • x ∈ E} ∂m = ∫⁻ x, m {h ∈ M | h • x ∈ E} ∂μ := by
    have h1 : ∫⁻ h in M, μ {x | h • x ∈ E} ∂m =
        ∫⁻ h, μ {x | h • x ∈ E} ∂(m.restrict M) := rfl
    have h2 : ∫⁻ x, m {h ∈ M | h • x ∈ E} ∂μ =
        ∫⁻ x, (m.restrict M) {h | h • x ∈ E} ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      have hmx : MeasurableSet {h : G | h • x ∈ E} := hEm.preimage (measurable_id.smul_const x)
      rw [Measure.restrict_apply hmx]
      congr 1 with h
      simp [and_comm]
    rw [h1, h2]
    have hprod_val : ∫⁻ h, μ {x | h • x ∈ E} ∂(m.restrict M) =
        ((m.restrict M).prod μ) {p : G × X | p.1 • p.2 ∈ E} := by
      rw [Measure.prod_apply hprod_meas]
      rfl
    have hprod_val' : ∫⁻ x, (m.restrict M) {h | h • x ∈ E} ∂μ =
        ((m.restrict M).prod μ) {p : G × X | p.1 • p.2 ∈ E} := by
      rw [Measure.prod_apply_symm hprod_meas]
      rfl
    rw [hprod_val, hprod_val']
  let S : ℕ → G → Set G := fun k h ↦ (· * h) '' F k
  let r : ℝ≥0∞ := ENNReal.ofReal lam
  have hr_pos : 0 < r := ENNReal.ofReal_pos.mpr hlam
  have hr_top : r < ⊤ := ENNReal.ofReal_lt_top
  have hpointwise : ∀ x : X, m {h ∈ M | h • x ∈ E} ≤
      ((6 + 2 * (C : ℝ≥0∞)) / r) * ∫⁻ u in K * M, ENNReal.ofReal |f (u • x)| ∂m := by
    intro x
    let φ : G → ℝ≥0∞ := fun u ↦ ENNReal.ofReal |f (u • x)|
    have hφ_meas : Measurable φ :=
      ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hf_meas).comp
        (measurable_id.smul_const x))
    have hsub : {h ∈ M | h • x ∈ E} ⊆
        {h ∈ M | ∃ k ≤ N, r < (m (S k h))⁻¹ * ∫⁻ u in S k h, φ u ∂m} := by
      rintro h ⟨hhM, k, hkN, hgt⟩
      refine ⟨hhM, k, hkN, ?_⟩
      have hFk_meas : MeasurableSet (F k) := (hF.isCompact k).isClosed.measurableSet
      have hFk_pos_r : 0 < (m (F k)).toReal := hF.measure_toReal_pos k
      have hint_pos : 0 < ∫ g in F k, |f (g • (h • x))| ∂m := by
        have hmul_pos : 0 < (m (F k)).toReal⁻¹ * ∫ g in F k, |f (g • (h • x))| ∂m :=
          hlam.trans hgt
        exact pos_of_mul_pos_right hmul_pos (inv_nonneg.mpr hFk_pos_r.le)
      have hint_ne : ∫ g in F k, |f (g • (h • x))| ∂m ≠ 0 := hint_pos.ne'
      have hint_on : IntegrableOn (fun g ↦ |f (g • (h • x))|) (F k) m := by
        by_contra hnot
        exact hint_ne (integral_undef hnot)
      have hofReal_int :
          ENNReal.ofReal (∫ g in F k, |f (g • (h • x))| ∂m) =
            ∫⁻ g in F k, φ (g * h) ∂m := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ fun _ ↦ abs_nonneg _)]
        refine lintegral_congr fun g ↦ ?_
        simp [φ, mul_smul]
      have hofReal_inv :
          ENNReal.ofReal (m (F k)).toReal⁻¹ = (m (F k))⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hFk_pos_r,
          ENNReal.ofReal_toReal (hF.measure_ne_top k)]
      have hlt_e : r < (m (F k))⁻¹ * ∫⁻ g in F k, φ (g * h) ∂m := by
        calc r = ENNReal.ofReal lam := rfl
          _ < ENNReal.ofReal (folnerAverage m (F k) (fun y ↦ |f y|) (h • x)) :=
              ENNReal.ofReal_lt_ofReal_iff (hlam.trans hgt) |>.mpr hgt
          _ = ENNReal.ofReal ((m (F k)).toReal⁻¹ * ∫ g in F k, |f (g • (h • x))| ∂m) := rfl
          _ = ENNReal.ofReal (m (F k)).toReal⁻¹ *
                ENNReal.ofReal (∫ g in F k, |f (g • (h • x))| ∂m) :=
              ENNReal.ofReal_mul (inv_nonneg.mpr hFk_pos_r.le)
          _ = (m (F k))⁻¹ * ∫⁻ g in F k, φ (g * h) ∂m := by
              rw [hofReal_inv, hofReal_int]
      rwa [inv_measure_rightMul_image_mul_lintegral hFk_meas h φ]
    exact (measure_mono hsub).trans (deterministic_covering_bound hF.isCompact hF.measure_pos hC N
      hMc hM_pos hφ_meas hr_pos hr_top)
  have hKMc : IsCompact (K * M) := hKc.mul hMc
  have : IsFiniteMeasure (m.restrict (K * M)) := ⟨by simpa using hKMc.measure_lt_top⟩
  have hφ_prod_meas : Measurable (fun p : G × X ↦ ENNReal.ofReal |f (p.1 • p.2)|) :=
    ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hf_meas).comp measurable_smul)
  have hton_rhs :
      ∫⁻ x, ∫⁻ u in K * M, ENNReal.ofReal |f (u • x)| ∂m ∂μ =
        m (K * M) * ∫⁻ y, ENNReal.ofReal |f y| ∂μ := by
    rw [← lintegral_prod_symm _ hφ_prod_meas.aemeasurable]
    have h1 : ∫⁻ p : G × X, ENNReal.ofReal |f (p.1 • p.2)| ∂((m.restrict (K * M)).prod μ) =
        ∫⁻ u in K * M, ∫⁻ x, ENNReal.ofReal |f (u • x)| ∂μ ∂m := by
      rw [lintegral_prod _ hφ_prod_meas.aemeasurable]
    have h_eq : ∀ u : G, ∫⁻ x : X, ENNReal.ofReal |f (u • x)| ∂μ =
        ∫⁻ y, ENNReal.ofReal |f y| ∂μ := fun u ↦ by
      have hmp := measurePreserving_smul u μ
      have hmy : Measurable (fun y : X ↦ ENNReal.ofReal |f y|) :=
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf_meas)
      rw [← lintegral_map' (f := fun y ↦ ENNReal.ofReal |f y|)
        (hmy.aemeasurable.mono_ac hmp.map_eq.absolutelyContinuous)
        (measurable_const_smul u).aemeasurable, hmp.map_eq]
    rw [h1]
    simp_rw [h_eq, setLIntegral_const, mul_comm]
  have hfull : m M * μ E ≤
      m M * (ENNReal.ofReal ((12 + 4 * (C : ℝ)) / lam) * ∫⁻ y, ENNReal.ofReal |f y| ∂μ) := by
    have hcoef : 2 * ((6 + 2 * (C : ℝ≥0∞)) / r) =
        ENNReal.ofReal ((12 + 4 * (C : ℝ)) / lam) := by
      have hc_eq : (6 + 2 * (C : ℝ≥0∞)) = ENNReal.ofReal (6 + 2 * (C : ℝ)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_coe_nnreal]
        norm_num
      rw [hc_eq, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hlam,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    calc m M * μ E
        = ∫⁻ x, m {h ∈ M | h • x ∈ E} ∂μ := by rw [← hton_left, hton_swap]
      _ ≤ ∫⁻ x, ((6 + 2 * (C : ℝ≥0∞)) / r) *
            ∫⁻ u in K * M, ENNReal.ofReal |f (u • x)| ∂m ∂μ :=
            lintegral_mono hpointwise
      _ = ((6 + 2 * (C : ℝ≥0∞)) / r) *
            ∫⁻ x, ∫⁻ u in K * M, ENNReal.ofReal |f (u • x)| ∂m ∂μ :=
            lintegral_const_mul _ (hφ_prod_meas.lintegral_prod_left' (μ := m.restrict (K * M)))
      _ = ((6 + 2 * (C : ℝ≥0∞)) / r) * (m (K * M) * ∫⁻ y, ENNReal.ofReal |f y| ∂μ) := by
            rw [hton_rhs]
      _ ≤ ((6 + 2 * (C : ℝ≥0∞)) / r) * ((2 * m M) * ∫⁻ y, ENNReal.ofReal |f y| ∂μ) := by
            gcongr
      _ = m M * (2 * ((6 + 2 * (C : ℝ≥0∞)) / r) * ∫⁻ y, ENNReal.ofReal |f y| ∂μ) := by ring
      _ = m M * (ENNReal.ofReal ((12 + 4 * (C : ℝ)) / lam) * ∫⁻ y, ENNReal.ofReal |f y| ∂μ) := by
            rw [hcoef]
  exact (ENNReal.mul_le_mul_iff_right hM_pos.ne' hM_top.ne).mp hfull

/-- **Lindenstrauss's weak-type $(1, 1)$ maximal ergodic inequality**: for a tempered compact left
Følner sequence `(F n)` with tempering constant `C` on a locally compact Borel group `G` acting
measurably and measure-preservingly on a finite measure space `(X, μ)`, for every `N : ℕ`, `λ > 0`,
and `f ∈ L¹(μ)`,
`μ {x | ∃ k ≤ N, λ < folnerAverage m (F k) (fun y ↦ |f y|) x} ≤ ((12 + 4C) / λ) * ∫ |f| ∂μ`. -/
theorem folnerAverage_maximal_ineq
    {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F)
    {C : ℝ≥0} (hC : ∀ n : ℕ, m (⋃ k < n, (F k)⁻¹ * F n) ≤ (C : ℝ≥0∞) * m (F n))
    (N : ℕ) {lam : ℝ} (hlam : 0 < lam) {f : X → ℝ} (hf : Integrable f μ) :
    μ {x | ∃ k ≤ N, lam < folnerAverage m (F k) (fun y ↦ |f y|) x} ≤
      ENNReal.ofReal (((12 + 4 * (C : ℝ)) / lam) * ∫ x, |f x| ∂μ) := by
  let g : X → ℝ := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hset_ae : ∀ k : ℕ,
      ∀ᵐ x ∂μ, folnerAverage m (F k) (fun y ↦ |f y|) x =
        folnerAverage m (F k) (fun y ↦ |g y|) x := by
    intro k
    have : IsFiniteMeasure (m.restrict (F k)) := ⟨by simpa using (hF.isCompact k).measure_lt_top⟩
    let bad : Set X := {y | f y ≠ g y}
    have hbad_null : μ bad = 0 := ae_iff.mp hfg
    let bad_meas : Set X := toMeasurable μ bad
    have hbad_m : MeasurableSet bad_meas := measurableSet_toMeasurable μ bad
    have hbad_m_null : μ bad_meas = 0 := by rwa [measure_toMeasurable]
    have hprod_meas : MeasurableSet {p : G × X | p.1 • p.2 ∈ bad_meas} :=
      hbad_m.preimage measurable_smul
    have hprod_zero : ((m.restrict (F k)).prod μ) {p : G × X | p.1 • p.2 ∈ bad_meas} = 0 := by
      rw [Measure.prod_apply hprod_meas]
      have h0 : ∀ u : G, μ (Prod.mk u ⁻¹' {p : G × X | p.1 • p.2 ∈ bad_meas}) = 0 := fun u ↦ by
        change μ ((u • ·) ⁻¹' bad_meas) = 0
        rw [SMulInvariantMeasure.measure_preimage_smul u hbad_m, hbad_m_null]
      simp only [h0, lintegral_zero]
    have hsymm : ∫⁻ x, (m.restrict (F k)) {u | u • x ∈ bad_meas} ∂μ = 0 := by
      have hsymm' := Measure.prod_apply_symm (μ := m.restrict (F k)) (ν := μ) hprod_meas
      exact hsymm'.symm.trans hprod_zero
    have hae_slice : ∀ᵐ x ∂μ, (m.restrict (F k)) {u | u • x ∈ bad_meas} = 0 :=
      (lintegral_eq_zero_iff (measurable_measure_prodMk_right hprod_meas)).mp hsymm
    filter_upwards [hae_slice] with x hx
    have hcongr : ∀ᵐ u ∂(m.restrict (F k)), |f (u • x)| = |g (u • x)| := by
      rw [ae_iff]
      refine le_antisymm ?_ bot_le
      calc (m.restrict (F k)) {u | |f (u • x)| ≠ |g (u • x)|}
          ≤ (m.restrict (F k)) {u | u • x ∈ bad_meas} := by
            refine measure_mono fun u hu ↦ ?_
            by_contra hnot
            apply hu
            have hnotin : u • x ∉ bad := fun hb ↦ hnot (subset_toMeasurable μ bad hb)
            have heq : f (u • x) = g (u • x) := not_ne_iff.mp hnotin
            rw [heq]
        _ = 0 := hx
    simp only [folnerAverage, integral_congr_ae hcongr]
  have hae_all : ∀ᵐ x ∂μ, ∀ k ≤ N,
      folnerAverage m (F k) (fun y ↦ |f y|) x = folnerAverage m (F k) (fun y ↦ |g y|) x := by
    have hfin : ∀ᵐ x ∂μ, ∀ k ∈ Finset.range (N + 1),
        folnerAverage m (F k) (fun y ↦ |f y|) x = folnerAverage m (F k) (fun y ↦ |g y|) x :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hset_ae k
    filter_upwards [hfin] with x hx k hk
    exact hx k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hmeas_le :
      μ {x | ∃ k ≤ N, lam < folnerAverage m (F k) (fun y ↦ |f y|) x} ≤
        μ {x | ∃ k ≤ N, lam < folnerAverage m (F k) (fun y ↦ |g y|) x} := by
    refine measure_mono_ae ?_
    filter_upwards [hae_all] with x hx hfx
    rcases hfx with ⟨k, hk, hgt⟩
    exact ⟨k, hk, by rwa [← hx k hk]⟩
  have hint_eq : ∫⁻ y, ENNReal.ofReal |g y| ∂μ = ENNReal.ofReal (∫ x, |f x| ∂μ) := by
    have hfg_abs : (fun y ↦ |g y|) =ᵐ[μ] (fun y ↦ |f y|) := hfg.symm.mono fun _ h ↦ by simp [h]
    rw [← ofReal_integral_eq_lintegral_ofReal (hf.abs.congr hfg_abs.symm)
      (ae_of_all _ fun _ ↦ abs_nonneg _), integral_congr_ae hfg_abs]
  calc μ {x | ∃ k ≤ N, lam < folnerAverage m (F k) (fun y ↦ |f y|) x}
      ≤ μ {x | ∃ k ≤ N, lam < folnerAverage m (F k) (fun y ↦ |g y|) x} := hmeas_le
    _ ≤ ENNReal.ofReal ((12 + 4 * (C : ℝ)) / lam) * ∫⁻ y, ENNReal.ofReal |g y| ∂μ :=
        folnerAverage_maximal_ineq_measurable hF hC N hlam hg_meas
    _ = ENNReal.ofReal (((12 + 4 * (C : ℝ)) / lam) * ∫ x, |f x| ∂μ) := by
        rw [hint_eq, ENNReal.ofReal_mul (by positivity)]

end MaximalTheorem

end MaximalInequality

end MeasureTheory
