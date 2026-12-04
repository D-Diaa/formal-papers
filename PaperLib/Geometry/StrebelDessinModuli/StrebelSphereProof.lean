module

public import PaperLib.Geometry.StrebelDessinModuli.StrebelSphereExist
public import PaperLib.Geometry.StrebelDessinModuli.StrebelHomotopy

import PaperLib.Geometry.StrebelDessinModuli.BeltramiLengthArea
import PaperLib.Geometry.StrebelDessinModuli.FourPoleModuli
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Strebel Existence and Uniqueness Proof on the Riemann Sphere

Completes the pure-proof under standard Lean axioms of Strebel's existence and uniqueness theorem
on `OnePoint ℂ`
(Strebel 1984, *Quadratic Differentials*, Theorem 23.5):

1. **Analytic and Measure-Theoretic Preliminaries**:
   * Jacobian identity `|(fderiv ℝ F z).det| = ‖deriv F z‖ ^ 2` for holomorphic maps;
   * Lebesgue measure zero of `ball 0 1 ∩ D₂.φ p ⁻¹' D₁.critGraph`;
   * exact annulus integral `∫ z in Ann a b, (‖z‖ ^ 2)⁻¹ = 2π log (b / a)`;
   * annulus length lower bound obtained by integrating `strebel_circle_length_ge`.
2. **One-Sided Length--Area Inequality and Uniqueness (`isStrebelOn_unique`)**:
   combines the circle-length lower bound with a holomorphic change of variables on each ring
   domain `D₂.φ p ⁻¹' D₁.U p'` to derive the Teichmüller/Strebel length--area inequality;
   symmetrizing cancels the transition-derivative logarithms `log c_p`, forces `‖g_p‖ ≡ 1` on
   `ball 0 1 \ {0}`, shows `g_p ≡ 1` via Cauchy--Riemann and `z → 0`, and concludes `q₁ = q₂`
   by density of `⋃ p, D₂.U p`.
3. **General Existence and Combined Theorem (`strebel_sphere_existence_uniqueness_proof`)**:
   uses 3-transitivity of `GL (Fin 2) ℂ` on `OnePoint ℂ` to reduce arbitrary `P` with `3 ≤ P.card`
   to `exists_isStrebelOn_sphere_normalized`, and combines existence with `isStrebelOn_unique`.

## Main declarations

* `TauCeti.RiemannSurface.isStrebelOn_unique`
* `TauCeti.RiemannSurface.strebel_sphere_existence_uniqueness_proof`
-/

@[expose] public noncomputable section

open Filter Function IsManifold MeasureTheory Metric OnePoint Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

/-! ### 1. Analytic, Calculus, and Measure-Theoretic Helpers -/

private theorem det_fderiv_holomorphic {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) :
    |(fderiv ℝ F z).det| = ‖deriv F z‖ ^ 2 := by
  let a : ℂ := deriv F z
  have hfd : fderiv ℝ F z =
      (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ :=
    (hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  have h1 : fderiv ℝ F z 1 = a := by
    rw [hfd]
    change (1 : ℂ) • a = a
    exact one_smul ℂ a
  have hI : fderiv ℝ F z Complex.I = Complex.I * a := by
    rw [hfd]
    change Complex.I • a = Complex.I * a
    rfl
  have hdet : (fderiv ℝ F z).det = ‖a‖ ^ 2 := by
    change LinearMap.det (fderiv ℝ F z : ℂ →ₗ[ℝ] ℂ) = ‖a‖ ^ 2
    rw [LinearMap.det_complex (fderiv ℝ F z : ℂ →ₗ[ℝ] ℂ)]
    change (fderiv ℝ F z 1).re * (fderiv ℝ F z Complex.I).im -
        (fderiv ℝ F z Complex.I).re * (fderiv ℝ F z 1).im = ‖a‖ ^ 2
    rw [h1, hI, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [hdet, abs_of_nonneg (sq_nonneg _)]

private theorem tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem volume_preimage_critGraph_eq_zero
    {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ}
    (D₁ : StrebelAtlas q₁ P L) (D₂ : StrebelAtlas q₂ P L) (p : P) :
    volume (ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' D₁.critGraph) = 0 := by
  let S : Set ℂ := ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' D₁.critGraph
  let S_inf : Set ℂ := ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' {(∞ : OnePoint ℂ)}
  let S_fin : Set ℂ := S \ S_inf
  have hS_sub : S ⊆ S_inf ∪ S_fin := fun z hz ↦ by
    by_cases h : z ∈ S_inf
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  have hinf_sub : S_inf.Subsingleton := fun z₁ hz₁ z₂ hz₂ ↦
    D₂.injOn_φ p hz₁.1 hz₂.1 (hz₁.2.trans hz₂.2.symm)
  have hinf_null : volume S_inf = 0 := hinf_sub.countable.measure_zero volume
  let W : Set ℂ := OnePoint.some ⁻¹' D₂.U p
  have hW_open : IsOpen W := (D₂.isOpen_U p).preimage OnePoint.continuous_coe
  let T : Set ℂ := W ∩ OnePoint.some ⁻¹' D₁.critGraph
  have hT_null : volume T = 0 :=
    measure_mono_null inter_subset_right D₁.volume_critGraph_eq_zero
  let g : ℂ → ℂ := D₂.ψ p ∘ OnePoint.some
  have hg_diff_C : DifferentiableOn ℂ g W := fun w hw ↦ by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.some : ℂ → OnePoint ℂ) w := by
      have h := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (e := affineChart) (Or.inl rfl)
        (show w ∈ affineChart.target by simp)
      have heq : (affineChart.symm : ℂ → OnePoint ℂ) = OnePoint.some :=
        funext OnePoint.affineChart_symm_apply
      rwa [heq] at h
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D₂.ψ p) (OnePoint.some w) :=
      (D₂.mdiff_ψ p).mdifferentiableAt ((D₂.isOpen_U p).mem_nhds hw)
    exact (mdifferentiableAt_iff_differentiableAt.mp (h2.comp w h1)).differentiableWithinAt
  have hg_diff_R : DifferentiableOn ℝ g W := fun w hw ↦
    (hg_diff_C.differentiableAt (hW_open.mem_nhds hw)).restrictScalars ℝ |>.differentiableWithinAt
  have hfin_sub : S_fin ⊆ g '' T := by
    intro z ⟨⟨hz_ball, hz_crit⟩, hz_ninf⟩
    have hne_inf : D₂.φ p z ≠ ∞ := fun h ↦ hz_ninf ⟨hz_ball, h⟩
    cases hφ : D₂.φ p z with
    | infty => exact (hne_inf hφ).elim
    | coe w =>
      refine ⟨w, ⟨?_, ?_⟩, ?_⟩
      · change OnePoint.some w ∈ D₂.U p
        rw [← hφ]; exact D₂.mapsTo_φ p hz_ball
      · change OnePoint.some w ∈ D₁.critGraph
        rw [← hφ]; exact hz_crit
      · change D₂.ψ p (OnePoint.some w) = z
        rw [← hφ]; exact D₂.leftInvOn p hz_ball
  have hfin_null : volume S_fin = 0 :=
    measure_mono_null hfin_sub <|
      MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (hg_diff_R.mono inter_subset_left) hT_null
  exact measure_mono_null hS_sub (measure_union_null hinf_null hfin_null)

private theorem isClosed_annulus (a b : ℝ) :
    IsClosed {z : ℂ | a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b} :=
  (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)

private theorem isCompact_annulus (a b : ℝ) :
    IsCompact {z : ℂ | a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b} :=
  (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset (isClosed_annulus a b) fun z hz ↦ by
    simpa [mem_closedBall_zero_iff] using hz.2

private theorem integral_inv_norm_sq_annulus {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ z in {z : ℂ | a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b}, (‖z‖ ^ 2 : ℝ)⁻¹ =
      2 * Real.pi * Real.log (b / a) := by
  let Ann : Set ℂ := {z : ℂ | a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b}
  have hcont : ContinuousOn (fun w : ℂ ↦ (‖w‖ ^ 2 : ℝ)⁻¹) Ann := by
    refine (continuousOn_id.norm.pow 2).inv₀ fun w hw ↦ ?_
    have ha_le : a ≤ ‖w‖ := by simpa using hw.1
    exact pow_ne_zero 2 (show ‖w‖ ≠ 0 by linarith)
  rw [TauCeti.integral_annulus_eq_integral_circleMap ha.le hab hcont]
  have hstep : ∀ ρ ∈ uIoc a b,
      ρ • ∫ θ in (-Real.pi)..Real.pi, (‖circleMap 0 ρ θ‖ ^ 2 : ℝ)⁻¹ =
        2 * Real.pi * ρ⁻¹ := fun ρ hρ ↦ by
    rw [uIoc_of_le hab] at hρ
    have hρ_pos : 0 < ρ := ha.trans hρ.1
    have hconst : ∀ θ : ℝ, (‖circleMap 0 ρ θ‖ ^ 2 : ℝ)⁻¹ = (ρ ^ 2)⁻¹ := fun θ ↦ by
      rw [norm_circleMap_zero, abs_of_pos hρ_pos]
    simp_rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hρ_pos.ne']
    ring
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun ρ hρ ↦ hstep ρ hρ),
    intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le hab)]

private theorem continuousOn_radial_circleMap {a b : ℝ} (ha : 0 ≤ a) {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ {z : ℂ | a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b}) :
    ContinuousOn (fun r : ℝ ↦ r * ∫ θ in (-Real.pi)..Real.pi, φ (circleMap 0 r θ)) (Icc a b) := by
  let Ann : Set ℂ := {z : ℂ | a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b}
  have hP : Continuous (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) := by
    simp only [circleMap]; fun_prop
  have hmap : MapsTo (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2)
      (Icc a b ×ˢ Icc (-Real.pi) Real.pi) Ann := fun p hp ↦ by
    simp only [Ann, mem_ofPred_eq, sub_zero, norm_circleMap_zero,
      abs_of_nonneg (ha.trans hp.1.1)]
    exact hp.1
  have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ φ (circleMap 0 p.1 p.2))
      (Icc a b ×ˢ Icc (-Real.pi) Real.pi) := hφ.comp hP.continuousOn hmap
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcomp
  refine continuousOn_id.mul fun ρ hρ ↦ ?_
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ M) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hct : ContinuousOn (fun θ ↦ φ (circleMap 0 t θ)) (Icc (-Real.pi) Real.pi) :=
      hcomp.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ ↦ ⟨ht, hθ⟩)
    exact (hct.mono (by rw [uIoc_of_le hle]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ fun θ hθ ↦ hM (t, θ) ⟨ht, ?_⟩
    rw [uIoc_of_le hle] at hθ; exact Ioc_subset_Icc_self hθ
  · refine ae_of_all _ fun θ hθ ↦ ?_
    rw [uIoc_of_le hle] at hθ
    have hmem : (ρ, θ) ∈ Icc a b ×ˢ Icc (-Real.pi) Real.pi := ⟨hρ, Ioc_subset_Icc_self hθ⟩
    have hmap_at : Tendsto (fun t : ℝ ↦ (t, θ)) (𝓝[Icc a b] ρ)
        (𝓝[Icc a b ×ˢ Icc (-Real.pi) Real.pi] (ρ, θ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.prodMk continuous_const).continuousAt).mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ⟨ht, Ioc_subset_Icc_self hθ⟩)
    exact (hcomp (ρ, θ) hmem).tendsto.comp hmap_at

private theorem integral_sqrt_pullback_ge {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ}
    (D₁ : StrebelAtlas q₁ P L) (D₂ : StrebelAtlas q₂ P L)
    (hcard : 3 ≤ P.card) (p : P) {δ ρ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hρ1 : ρ < 1) :
    L p.1 * Real.log (ρ / δ) ≤
      ∫ z in {z : ℂ | δ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ ρ},
        Real.sqrt ‖(q₁.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z‖ / ‖z‖ := by
  let Ann : Set ℂ := {z : ℂ | δ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ ρ}
  let f : ℂ → ℂ := fun z ↦ (q₁.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z
  let φ : ℂ → ℝ := fun z ↦ Real.sqrt ‖f z‖ / ‖z‖
  have hAnn_sub : Ann ⊆ ball (0 : ℂ) 1 \ {0} := fun z hz ↦ by
    have hlo : δ ≤ ‖z‖ := by simpa using hz.1
    have hhi : ‖z‖ ≤ ρ := by simpa using hz.2
    exact ⟨by rw [mem_ball_zero_iff]; linarith, norm_ne_zero_iff.mp (by linarith)⟩
  have hf_cont : ContinuousOn f Ann := fun z hz ↦
    (analyticAt_pullback_φ D₁ D₂ p (hAnn_sub hz)).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ Ann :=
    (Real.continuous_sqrt.comp_continuousOn hf_cont.norm).div continuousOn_id.norm
      fun z hz ↦ norm_ne_zero_iff.mpr (hAnn_sub hz).2
  rw [TauCeti.integral_annulus_eq_integral_circleMap hδ.le hδρ hφ_cont]
  simp only [smul_eq_mul]
  have hint_lhs : IntervalIntegrable (fun r : ℝ ↦ L p.1 * r⁻¹) volume δ ρ := by
    refine (continuousOn_const.mul (continuousOn_id.inv₀ fun r hr ↦ ?_)).intervalIntegrable
    rw [uIcc_of_le hδρ] at hr; exact (hδ.trans_le hr.1).ne'
  have hint_rhs : IntervalIntegrable
      (fun r : ℝ ↦ r * ∫ θ in (-Real.pi)..Real.pi, φ (circleMap 0 r θ)) volume δ ρ :=
    (continuousOn_radial_circleMap hδ.le hφ_cont).intervalIntegrable_of_Icc hδρ
  have hlog : ∫ r in δ..ρ, L p.1 * r⁻¹ = L p.1 * Real.log (ρ / δ) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hδ (hδ.trans_le hδρ)]
  rw [← hlog]
  refine intervalIntegral.integral_mono_on hδρ hint_lhs hint_rhs fun r hr ↦ ?_
  have hr0 : 0 < r := hδ.trans_le hr.1
  have hr1 : r < 1 := hr.2.trans_lt hρ1
  have hcirc := strebel_circle_length_ge D₁ D₂ hcard p hr0 hr1
  have hrew : ∀ θ : ℝ, φ (circleMap 0 r θ) =
      (r ^ 2)⁻¹ * (r * Real.sqrt ‖f (circleMap 0 r θ)‖) := fun θ ↦ by
    dsimp only [φ]
    rw [norm_circleMap_zero, abs_of_pos hr0]
    field_simp [hr0.ne']
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul]
  have hmul : r * ((r ^ 2)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, r * Real.sqrt ‖f (circleMap 0 r θ)‖) =
      r⁻¹ * ∫ θ in (-Real.pi)..Real.pi, r * Real.sqrt ‖f (circleMap 0 r θ)‖ := by
    field_simp [hr0.ne']
  rw [hmul, mul_comm (L p.1) r⁻¹]
  exact mul_le_mul_of_nonneg_left hcirc (inv_nonneg.mpr hr0.le)

/-! ### 2. One-Sided Length--Area Inequality -/

private theorem one_sided_length_area {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ}
    (D₁ : StrebelAtlas q₁ P L) (D₂ : StrebelAtlas q₂ P L)
    (hcard : 3 ≤ P.card) {r₀ ρ₀ : ℝ} (hr₀ : 0 < r₀) (hrρ : r₀ < ρ₀) (hρ₀ : ρ₀ < 1) :
    ∑ p : P, (L p.1 / (2 * Real.pi)) ^ 2 *
        ∫ z in {z : ℂ | r₀ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ ρ₀},
          (Real.sqrt ‖-(((2 * Real.pi / L p.1 : ℝ) : ℂ) ^ 2) * z ^ 2 *
            (q₁.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z‖ - 1) ^ 2 / ‖z‖ ^ 2 ≤
      ∑ p : P, (L p.1) ^ 2 / (2 * Real.pi) *
        (-Real.log ‖deriv (D₁.ψ p ∘ D₂.φ p) 0‖) := by
  let f : P → ℂ → ℂ := fun p z ↦
    (q₁.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z
  let g : P → ℂ → ℂ := fun p z ↦
    -(((2 * Real.pi / L p.1 : ℝ) : ℂ) ^ 2) * z ^ 2 * f p z
  let c : P → ℝ := fun p ↦ ‖deriv (D₁.ψ p ∘ D₂.φ p) 0‖
  have hc_pos : ∀ p : P, 0 < c p := fun p ↦
    norm_pos_iff.mpr (deriv_transition_ne_zero D₁ D₂ p)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hP_nonempty : (Finset.univ : Finset P).Nonempty := by
    have hpos : 0 < P.card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
  let Ann₀ : Set ℂ := {z : ℂ | r₀ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ ρ₀}
  let LHS : ℝ := ∑ p : P, (L p.1 / (2 * Real.pi)) ^ 2 *
    ∫ z in Ann₀, (Real.sqrt ‖g p z‖ - 1) ^ 2 / ‖z‖ ^ 2
  -- Key pointwise algebraic identity for `z ≠ 0`.
  have hpt : ∀ (p : P) (z : ℂ), z ≠ 0 →
      (L p.1 / (2 * Real.pi)) ^ 2 * ((Real.sqrt ‖g p z‖ - 1) ^ 2 / ‖z‖ ^ 2) =
        ‖f p z‖ - 2 * (L p.1 / (2 * Real.pi)) * (Real.sqrt ‖f p z‖ / ‖z‖) +
          (L p.1 / (2 * Real.pi)) ^ 2 * (‖z‖ ^ 2)⁻¹ := fun p z hz ↦ by
    have hLp : 0 < L p.1 := D₁.L_pos p
    have hgnorm : ‖g p z‖ = (2 * Real.pi / L p.1 * ‖z‖) ^ 2 * ‖f p z‖ := by
      dsimp only [g]
      rw [norm_mul, norm_mul, norm_neg, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (div_pos h2pi_pos hLp).le]
      ring
    have hgsqrt : Real.sqrt ‖g p z‖ = (2 * Real.pi / L p.1 * ‖z‖) * Real.sqrt ‖f p z‖ := by
      rw [hgnorm, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg (div_pos h2pi_pos hLp).le (norm_nonneg z))]
    rw [hgsqrt]
    have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    set s : ℝ := Real.sqrt ‖f p z‖
    have hsq : s ^ 2 = ‖f p z‖ := Real.sq_sqrt (norm_nonneg _)
    have hLpne : L p.1 ≠ 0 := hLp.ne'
    have h2pine : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
    field_simp [hzn, hLpne, h2pine]
    rw [← hsq]
    ring
  -- Core estimate for any `η > 0` and any `ρ ∈ (ρ₀, 1)`.
  have hcore : ∀ (η : ℝ), 0 < η → ∀ (ρ : ℝ), ρ₀ < ρ → ρ < 1 →
      LHS ≤ ∑ p : P, (L p.1) ^ 2 / (2 * Real.pi) *
        (Real.log ((c p)⁻¹ + η) - Real.log ρ) := by
    intro η hη ρ hρ₀ρ hρ1
    -- For each `p' : P`, find `δ_η p' > 0` where `h₂₁ p' = D₂.ψ p' ∘ D₁.φ p'` satisfies
    -- `‖w‖ < δ_η p' → w ∈ ball 0 1 ∧ D₁.φ p' w ∈ D₂.U p' ∧ ‖h₂₁ p' w‖ ≤ ((c p')⁻¹ + η) * ‖w‖`.
    have hex_δη : ∀ p' : P, ∃ δ' : ℝ, 0 < δ' ∧
        ∀ w : ℂ, ‖w‖ < δ' → w ∈ ball (0 : ℂ) 1 ∧ D₁.φ p' w ∈ D₂.U p' ∧
          ‖D₂.ψ p' (D₁.φ p' w)‖ ≤ ((c p')⁻¹ + η) * ‖w‖ := by
      intro p'
      let h₂₁ : ℂ → ℂ := D₂.ψ p' ∘ D₁.φ p'
      have h₂₁_da : DifferentiableAt ℂ h₂₁ 0 := differentiableAt_transition_zero D₂ D₁ p'
      have h₂₁_0 : h₂₁ 0 = 0 := by simp [h₂₁, D₁.φ_zero p']
      have hderiv_norm : ‖deriv h₂₁ 0‖ = (c p')⁻¹ := by
        have hmul := deriv_transition_mul_eq_one D₁ D₂ p'
        have hn := congrArg (fun z : ℂ ↦ ‖z‖) hmul
        rw [norm_mul, norm_one] at hn
        have hcp : c p' ≠ 0 := (hc_pos p').ne'
        calc ‖deriv h₂₁ 0‖ = (‖deriv h₂₁ 0‖ * c p') / c p' := (mul_div_cancel_right₀ _ hcp).symm
          _ = 1 / c p' := by rw [hn]
          _ = (c p')⁻¹ := one_div _
      have hopen : IsOpen (ball (0 : ℂ) 1 ∩ D₁.φ p' ⁻¹' D₂.U p') :=
        (D₁.mdiff_φ p').continuousOn.isOpen_inter_preimage isOpen_ball (D₂.isOpen_U p')
      obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp hopen 0
        ⟨mem_ball_self one_pos, by simp [D₁.φ_zero p', D₂.mem_U p']⟩
      have hlittle := hasDerivAt_iff_isLittleO.mp h₂₁_da.hasDerivAt
      have hbd := (Asymptotics.isLittleO_iff.mp hlittle) hη
      obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhds_iff.mp hbd
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw ↦ ?_⟩
      have h1 := hsub₁ (mem_ball_zero_iff.mpr (lt_of_lt_of_le hw (min_le_left _ _)))
      have h2 := hsub₂ (mem_ball_zero_iff.mpr (lt_of_lt_of_le hw (min_le_right _ _)))
      change ‖h₂₁ w - h₂₁ 0 - (w - 0) • deriv h₂₁ 0‖ ≤ η * ‖w - 0‖ at h2
      rw [h₂₁_0, sub_zero, sub_zero, smul_eq_mul] at h2
      have htri := norm_add_le (w * deriv h₂₁ 0) (h₂₁ w - w * deriv h₂₁ 0)
      rw [add_sub_cancel, norm_mul, hderiv_norm, mul_comm ‖w‖ _] at htri
      exact ⟨h1.1, h1.2, by change ‖h₂₁ w‖ ≤ _; linarith⟩
    choose δ_η hδ_η_pos hδ_η_spec using hex_δη
    let M : P → ℝ := fun p' ↦ ((c p')⁻¹ + η) * min 1 (δ_η p')
    have hM_pos : ∀ p' : P, 0 < M p' := fun p' ↦
      mul_pos (add_pos (inv_pos.mpr (hc_pos p')) hη) (lt_min one_pos (hδ_η_pos p'))
    obtain ⟨p_min, _, hp_min⟩ := Finset.exists_min_image Finset.univ M hP_nonempty
    let δ : ℝ := min (r₀ / 2) (M p_min / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr₀) (half_pos (hM_pos p_min))
    have hδ_lt_r₀ : δ < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
    have hδ_lt_ρ : δ < ρ := hδ_lt_r₀.trans (hrρ.trans hρ₀ρ)
    let Ann : Set ℂ := {z : ℂ | δ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ ρ}
    have hAnn_meas : MeasurableSet Ann := (isClosed_annulus δ ρ).measurableSet
    have hAnn_cpt : IsCompact Ann := isCompact_annulus δ ρ
    have hAnn_sub_ball : Ann ⊆ ball (0 : ℂ) 1 \ {0} := fun z hz ↦ by
      have hlo : δ ≤ ‖z‖ := by simpa using hz.1
      have hhi : ‖z‖ ≤ ρ := by simpa using hz.2
      exact ⟨by rw [mem_ball_zero_iff]; linarith, norm_ne_zero_iff.mp (by linarith)⟩
    have hAnn₀_sub : Ann₀ ⊆ Ann := fun z hz ↦ ⟨hδ_lt_r₀.le.trans hz.1, hz.2.trans hρ₀ρ.le⟩
    -- Step A: Monotonicity from `Ann₀` to `Ann` and algebraic expansion.
    have hLHS_le_Ann : LHS ≤
        (∑ p : P, ∫ z in Ann, ‖f p z‖) +
        (∑ p : P, (L p.1) ^ 2 / (2 * Real.pi) * (Real.log δ - Real.log ρ)) := by
      dsimp only [LHS]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hLp : 0 < L p.1 := D₁.L_pos p
      have hf_cont : ContinuousOn (f p) Ann := fun z hz ↦
        (analyticAt_pullback_φ D₁ D₂ p (hAnn_sub_ball hz)).continuousAt.continuousWithinAt
      have hg_cont : ContinuousOn (g p) Ann :=
        (continuousOn_const.mul (continuousOn_id.pow 2)).mul hf_cont
      have hsq_cont : ContinuousOn (fun z : ℂ ↦ (Real.sqrt ‖g p z‖ - 1) ^ 2 / ‖z‖ ^ 2) Ann :=
        (((Real.continuous_sqrt.comp_continuousOn hg_cont.norm).sub continuousOn_const).pow 2).div
          (continuousOn_id.norm.pow 2)
          (fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hAnn_sub_ball hz).2))
      have hmono : ∫ z in Ann₀, (Real.sqrt ‖g p z‖ - 1) ^ 2 / ‖z‖ ^ 2 ≤
          ∫ z in Ann, (Real.sqrt ‖g p z‖ - 1) ^ 2 / ‖z‖ ^ 2 :=
        setIntegral_mono_set (hsq_cont.integrableOn_compact hAnn_cpt)
          (ae_of_all _ fun z ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) hAnn₀_sub.eventuallySubset
      have hstep1 : (L p.1 / (2 * Real.pi)) ^ 2 *
            ∫ z in Ann₀, (Real.sqrt ‖g p z‖ - 1) ^ 2 / ‖z‖ ^ 2 ≤
          ∫ z in Ann, (L p.1 / (2 * Real.pi)) ^ 2 *
            ((Real.sqrt ‖g p z‖ - 1) ^ 2 / ‖z‖ ^ 2) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
      have hInt1 : IntegrableOn (fun z : ℂ ↦ ‖f p z‖) Ann :=
        hf_cont.norm.integrableOn_compact hAnn_cpt
      have hInt2 : IntegrableOn (fun z : ℂ ↦ Real.sqrt ‖f p z‖ / ‖z‖) Ann :=
        ((Real.continuous_sqrt.comp_continuousOn hf_cont.norm).div continuousOn_id.norm
          fun z hz ↦ norm_ne_zero_iff.mpr (hAnn_sub_ball hz).2).integrableOn_compact hAnn_cpt
      have hInt3 : IntegrableOn (fun z : ℂ ↦ (‖z‖ ^ 2 : ℝ)⁻¹) Ann :=
        ((continuousOn_id.norm.pow 2).inv₀
          fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hAnn_sub_ball hz).2)).integrableOn_compact
          hAnn_cpt
      have hexp : (∫ z in Ann, (L p.1 / (2 * Real.pi)) ^ 2 *
            ((Real.sqrt ‖g p z‖ - 1) ^ 2 / ‖z‖ ^ 2)) =
          (∫ z in Ann, ‖f p z‖) -
            2 * (L p.1 / (2 * Real.pi)) * (∫ z in Ann, Real.sqrt ‖f p z‖ / ‖z‖) +
            (L p.1 / (2 * Real.pi)) ^ 2 * (∫ z in Ann, (‖z‖ ^ 2 : ℝ)⁻¹) := by
        have h12 : IntegrableOn (fun z : ℂ ↦ ‖f p z‖ -
            2 * (L p.1 / (2 * Real.pi)) * (Real.sqrt ‖f p z‖ / ‖z‖)) Ann :=
          hInt1.sub (hInt2.const_mul _)
        have h3 : IntegrableOn (fun z : ℂ ↦
            (L p.1 / (2 * Real.pi)) ^ 2 * (‖z‖ ^ 2 : ℝ)⁻¹) Ann :=
          hInt3.const_mul _
        rw [setIntegral_congr_fun hAnn_meas fun z hz ↦ hpt p z (hAnn_sub_ball hz).2,
          integral_add h12 h3, integral_sub hInt1 (hInt2.const_mul _),
          integral_const_mul, integral_const_mul]
      have hmid := integral_sqrt_pullback_ge D₁ D₂ hcard p hδ_pos hδ_lt_ρ.le hρ1
      have hinv := integral_inv_norm_sq_annulus hδ_pos hδ_lt_ρ.le
      have hlog_div : Real.log (ρ / δ) = Real.log ρ - Real.log δ :=
        Real.log_div (hδ_pos.trans hδ_lt_ρ).ne' hδ_pos.ne'
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
      have hcomb : -(2 * (L p.1 / (2 * Real.pi)) * (∫ z in Ann, Real.sqrt ‖f p z‖ / ‖z‖)) +
            (L p.1 / (2 * Real.pi)) ^ 2 * (∫ z in Ann, (‖z‖ ^ 2 : ℝ)⁻¹) ≤
          (L p.1) ^ 2 / (2 * Real.pi) * (Real.log δ - Real.log ρ) := by
        rw [hinv, hlog_div]
        have hmul : 2 * (L p.1 / (2 * Real.pi)) * (L p.1 * (Real.log ρ - Real.log δ)) ≤
            2 * (L p.1 / (2 * Real.pi)) * (∫ z in Ann, Real.sqrt ‖f p z‖ / ‖z‖) := by
          rw [← hlog_div]
          exact mul_le_mul_of_nonneg_left hmid (mul_nonneg zero_le_two (div_pos hLp h2pi_pos).le)
        have halg1 : (L p.1 / (2 * Real.pi)) ^ 2 * (2 * Real.pi * (Real.log ρ - Real.log δ)) -
            2 * (L p.1 / (2 * Real.pi)) * (L p.1 * (Real.log ρ - Real.log δ)) =
            (L p.1) ^ 2 / (2 * Real.pi) * (Real.log δ - Real.log ρ) := by
          field_simp [h2pi_ne]; ring
        linarith
      linarith
    -- Step B: Split `∫ z in Ann, ‖f p z‖` over `D₁.U p'` and change variables.
    let E : P → P → Set ℂ := fun p p' ↦ Ann ∩ D₂.φ p ⁻¹' D₁.U p'
    let T : P → P → Set ℂ := fun p' p ↦
      (ball (0 : ℂ) 1 ∩ D₁.φ p' ⁻¹' D₂.U p) ∩ (D₂.ψ p ∘ D₁.φ p') ⁻¹' Ann
    have hE_meas : ∀ p p' : P, MeasurableSet (E p p') := fun p p' ↦ by
      have hopen : IsOpen (ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' D₁.U p') :=
        (D₂.mdiff_φ p).continuousOn.isOpen_inter_preimage isOpen_ball (D₁.isOpen_U p')
      have heq : E p p' = Ann ∩ (ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' D₁.U p') := by
        ext z; exact ⟨fun hz ↦ ⟨hz.1, (hAnn_sub_ball hz.1).1, hz.2⟩, fun hz ↦ ⟨hz.1, hz.2.2⟩⟩
      rw [heq]; exact hAnn_meas.inter hopen.measurableSet
    have hT_meas : ∀ p' p : P, MeasurableSet (T p' p) := fun p' p ↦ by
      let Uopen : Set ℂ := ball (0 : ℂ) 1 ∩ D₁.φ p' ⁻¹' D₂.U p
      have hUopen : IsOpen Uopen :=
        (D₁.mdiff_φ p').continuousOn.isOpen_inter_preimage isOpen_ball (D₂.isOpen_U p)
      have hcont : ContinuousOn (D₂.ψ p ∘ D₁.φ p') Uopen := fun w hw ↦ by
        have h1 := (D₁.mdiff_φ p').mdifferentiableAt (isOpen_ball.mem_nhds hw.1)
        have h2 := (D₂.mdiff_ψ p).mdifferentiableAt ((D₂.isOpen_U p).mem_nhds hw.2)
        exact (h2.comp w h1).continuousAt.continuousWithinAt
      have hcompl_open : IsOpen (Uopen ∩ (D₂.ψ p ∘ D₁.φ p') ⁻¹' Annᶜ) :=
        hcont.isOpen_inter_preimage hUopen (isClosed_annulus δ ρ).isOpen_compl
      have heq : T p' p = Uopen \ (Uopen ∩ (D₂.ψ p ∘ D₁.φ p') ⁻¹' Annᶜ) := by
        ext w; simp [T, Uopen]
      rw [heq]; exact hUopen.measurableSet.diff hcompl_open.measurableSet
    have hcov_pp : ∀ p p' : P,
        ∫ z in E p p', ‖f p z‖ =
          (L p'.1 / (2 * Real.pi)) ^ 2 * ∫ w in T p' p, (‖w‖ ^ 2 : ℝ)⁻¹ := by
      intro p p'
      let F : ℂ → ℂ := D₁.ψ p' ∘ D₂.φ p
      have himg : F '' E p p' = T p' p := by
        ext w
        constructor
        · rintro ⟨z, ⟨hzAnn, hzU⟩, rfl⟩
          have hzball : z ∈ ball (0 : ℂ) 1 := (hAnn_sub_ball hzAnn).1
          refine ⟨⟨D₁.mapsTo_ψ p' hzU, ?_⟩, ?_⟩
          · change D₁.φ p' (D₁.ψ p' (D₂.φ p z)) ∈ D₂.U p
            rw [D₁.rightInvOn p' hzU]; exact D₂.mapsTo_φ p hzball
          · change D₂.ψ p (D₁.φ p' (D₁.ψ p' (D₂.φ p z))) ∈ Ann
            rw [D₁.rightInvOn p' hzU, D₂.leftInvOn p hzball]; exact hzAnn
        · rintro ⟨⟨hwball, hwU⟩, hwAnn⟩
          refine ⟨D₂.ψ p (D₁.φ p' w), ⟨hwAnn, ?_⟩, ?_⟩
          · change D₂.φ p (D₂.ψ p (D₁.φ p' w)) ∈ D₁.U p'
            rw [D₂.rightInvOn p hwU]; exact D₁.mapsTo_φ p' hwball
          · change D₁.ψ p' (D₂.φ p (D₂.ψ p (D₁.φ p' w))) = w
            rw [D₂.rightInvOn p hwU, D₁.leftInvOn p' hwball]
      have hF_da : ∀ z ∈ E p p', DifferentiableAt ℂ F z := fun z hz ↦ by
        have h1 := (D₂.mdiff_φ p).mdifferentiableAt (isOpen_ball.mem_nhds (hAnn_sub_ball hz.1).1)
        have h2 := (D₁.mdiff_ψ p').mdifferentiableAt ((D₁.isOpen_U p').mem_nhds hz.2)
        exact mdifferentiableAt_iff_differentiableAt.mp (h2.comp z h1)
      have hF_inj : InjOn F (E p p') := fun z₁ hz₁ z₂ hz₂ hEq ↦
        D₂.injOn_φ p (hAnn_sub_ball hz₁.1).1 (hAnn_sub_ball hz₂.1).1
          (D₁.injOn_ψ p' hz₁.2 hz₂.2 hEq)
      have hcov' := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ)
        (hE_meas p p')
        (fun z hz ↦ ((hF_da z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
        hF_inj (fun w : ℂ ↦ (‖w‖ ^ 2 : ℝ)⁻¹)
      rw [← himg, hcov', ← integral_const_mul]
      refine setIntegral_congr_fun (hE_meas p p') fun z hz ↦ ?_
      dsimp only [f]
      rw [smul_eq_mul, det_fderiv_holomorphic (hF_da z hz),
        coeff_pullback_φ_of_mem_U D₁ D₂ p p' (hAnn_sub_ball hz.1) hz.2,
        norm_div, norm_mul, norm_neg, norm_pow, norm_pow, norm_pow, norm_div,
        Complex.norm_real, Real.norm_of_nonneg (D₁.L_pos p').le]
      have h2pi_n : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
        rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le]
      rw [h2pi_n]
      change (L p'.1 / (2 * Real.pi)) ^ 2 * ‖deriv F z‖ ^ 2 / ‖F z‖ ^ 2 =
        (L p'.1 / (2 * Real.pi)) ^ 2 * (‖deriv F z‖ ^ 2 * (‖F z‖ ^ 2)⁻¹)
      ring
    have hsplit_p : ∀ p : P,
        ∫ z in Ann, ‖f p z‖ =
          ∑ p' : P, (L p'.1 / (2 * Real.pi)) ^ 2 * ∫ w in T p' p, (‖w‖ ^ 2 : ℝ)⁻¹ := by
      intro p
      have hf_cont_p : ContinuousOn (f p) Ann := fun z hz ↦
        (analyticAt_pullback_φ D₁ D₂ p (hAnn_sub_ball hz)).continuousAt.continuousWithinAt
      have hf_int : IntegrableOn (fun z : ℂ ↦ ‖f p z‖) Ann :=
        hf_cont_p.norm.integrableOn_compact hAnn_cpt
      have hAE : (⋃ p' : P, E p p') =ᵐ[volume] Ann := by
        have hsub : (⋃ p' : P, E p p') ⊆ Ann := iUnion_subset fun p' ↦ inter_subset_left
        have hsdiff : Ann \ ⋃ p' : P, E p p' ⊆ ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' D₁.critGraph := by
          intro z ⟨hzAnn, hznot⟩
          refine ⟨(hAnn_sub_ball hzAnn).1, ?_⟩
          intro hU
          obtain ⟨p', hp'⟩ := mem_iUnion.mp hU
          exact hznot (mem_iUnion.mpr ⟨p', hzAnn, hp'⟩)
        have hnull : volume (Ann \ ⋃ p' : P, E p p') = 0 :=
          measure_mono_null hsdiff (volume_preimage_critGraph_eq_zero D₁ D₂ p)
        exact ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr hsub, measure_empty], hnull⟩
      have hdisj : Pairwise (Disjoint on fun p' : P ↦ E p p') := fun p₁ p₂ hne ↦
        Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
          Set.disjoint_left.mp (D₁.pairwise_disjoint hne) hz₁.2 hz₂.2
      rw [← setIntegral_congr_set hAE,
        integral_iUnion_fintype (hE_meas p) hdisj (fun p' ↦ hf_int.mono_set inter_subset_left)]
      exact Finset.sum_congr rfl fun p' _ ↦ hcov_pp p p'
    -- Step C: Uniform lower bound `s p' ≤ ‖w‖ ≤ 1` for all `w ∈ T p' p` (all `p`).
    let s : P → ℝ := fun p' ↦ δ / ((c p')⁻¹ + η)
    have hs_pos : ∀ p' : P, 0 < s p' := fun p' ↦
      div_pos hδ_pos (add_pos (inv_pos.mpr (hc_pos p')) hη)
    have hs_lt_min : ∀ p' : P, s p' < min 1 (δ_η p') := fun p' ↦ by
      have hden_pos : 0 < (c p')⁻¹ + η := add_pos (inv_pos.mpr (hc_pos p')) hη
      have hδ_lt_M : δ < M p' :=
        lt_of_le_of_lt (min_le_right _ _)
          (lt_of_lt_of_le (half_lt_self (hM_pos p_min)) (hp_min p' (Finset.mem_univ _)))
      exact (div_lt_iff₀ hden_pos).mpr (by simpa only [M, mul_comm] using hδ_lt_M)
    have hT_bound : ∀ p' : P,
        ∑ p : P, ∫ w in T p' p, (‖w‖ ^ 2 : ℝ)⁻¹ ≤
          2 * Real.pi * (-Real.log δ + Real.log ((c p')⁻¹ + η)) := by
      intro p'
      let Target : Set ℂ := {w : ℂ | s p' ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ 1}
      have hs1 : s p' ≤ 1 := (lt_of_lt_of_le (hs_lt_min p') (min_le_left _ _)).le
      have hTarget_sub : (⋃ p : P, T p' p) ⊆ Target := by
        intro w hw
        obtain ⟨p, ⟨⟨hwball, hwU⟩, hwAnn⟩⟩ := mem_iUnion.mp hw
        refine ⟨?_, by simpa using (mem_ball_zero_iff.mp hwball).le⟩
        simp only [sub_zero]
        by_contra hlt
        push Not at hlt
        have hw_lt_δη : ‖w‖ < δ_η p' :=
          lt_of_lt_of_le (hlt.trans (hs_lt_min p')) (min_le_right _ _)
        have hspec := hδ_η_spec p' w hw_lt_δη
        have hp_eq : p = p' := by
          by_contra hne
          exact Set.disjoint_left.mp (D₂.pairwise_disjoint hne) hwU hspec.2.1
        subst hp_eq
        have hlo : δ ≤ ‖D₂.ψ p (D₁.φ p w)‖ := by simpa using hwAnn.1
        have hden_pos : 0 < (c p)⁻¹ + η := add_pos (inv_pos.mpr (hc_pos p)) hη
        have hstrict : ((c p)⁻¹ + η) * ‖w‖ < δ := by
          have := mul_lt_mul_of_pos_left hlt hden_pos
          rwa [mul_div_cancel₀ _ hden_pos.ne'] at this
        linarith [hspec.2.2]
      have hTarget_int : IntegrableOn (fun w : ℂ ↦ (‖w‖ ^ 2 : ℝ)⁻¹) Target := by
        refine ((continuousOn_id.norm.pow 2).inv₀ fun w hw ↦ ?_).integrableOn_compact
          (isCompact_annulus (s p') 1)
        have hlo : s p' ≤ ‖w‖ := by simpa using hw.1
        exact pow_ne_zero 2 (show ‖w‖ ≠ 0 by linarith [hs_pos p'])
      have hT_disj : Pairwise (Disjoint on fun p : P ↦ T p' p) := fun p₁ p₂ hne ↦
        Set.disjoint_left.mpr fun w hw₁ hw₂ ↦
          Set.disjoint_left.mp (D₂.pairwise_disjoint hne) hw₁.1.2 hw₂.1.2
      rw [← integral_iUnion_fintype (hT_meas p') hT_disj
        (fun p ↦ hTarget_int.mono_set ((subset_iUnion (fun p : P ↦ T p' p) p).trans hTarget_sub))]
      have hmono : ∫ w in ⋃ p : P, T p' p, (‖w‖ ^ 2 : ℝ)⁻¹ ≤
          ∫ w in Target, (‖w‖ ^ 2 : ℝ)⁻¹ :=
        setIntegral_mono_set hTarget_int
          (ae_of_all _ fun w ↦ inv_nonneg.mpr (sq_nonneg _)) hTarget_sub.eventuallySubset
      refine hmono.trans_eq ?_
      rw [integral_inv_norm_sq_annulus (hs_pos p') hs1,
        Real.log_div one_ne_zero (hs_pos p').ne', Real.log_one, zero_sub,
        Real.log_div hδ_pos.ne' (add_pos (inv_pos.mpr (hc_pos p')) hη).ne']
      ring
    -- Step D: Swap finite sums and cancel `Real.log δ` identically!
    have hsum1 : ∑ p : P, ∫ z in Ann, ‖f p z‖ ≤
        ∑ p' : P, (L p'.1) ^ 2 / (2 * Real.pi) *
          (-Real.log δ + Real.log ((c p')⁻¹ + η)) := by
      calc ∑ p : P, ∫ z in Ann, ‖f p z‖
          = ∑ p : P, ∑ p' : P,
              (L p'.1 / (2 * Real.pi)) ^ 2 * ∫ w in T p' p, (‖w‖ ^ 2 : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun p _ ↦ hsplit_p p
        _ = ∑ p' : P, ∑ p : P,
              (L p'.1 / (2 * Real.pi)) ^ 2 * ∫ w in T p' p, (‖w‖ ^ 2 : ℝ)⁻¹ :=
            Finset.sum_comm
        _ = ∑ p' : P, (L p'.1 / (2 * Real.pi)) ^ 2 *
              ∑ p : P, ∫ w in T p' p, (‖w‖ ^ 2 : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun p' _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ p' : P, (L p'.1 / (2 * Real.pi)) ^ 2 *
              (2 * Real.pi * (-Real.log δ + Real.log ((c p')⁻¹ + η))) :=
            Finset.sum_le_sum fun p' _ ↦
              mul_le_mul_of_nonneg_left (hT_bound p') (sq_nonneg _)
        _ = ∑ p' : P, (L p'.1) ^ 2 / (2 * Real.pi) *
              (-Real.log δ + Real.log ((c p')⁻¹ + η)) := by
            refine Finset.sum_congr rfl fun p' _ ↦ ?_
            have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
            field_simp [h2pi_ne]
    calc LHS
        ≤ (∑ p : P, ∫ z in Ann, ‖f p z‖) +
            (∑ p : P, (L p.1) ^ 2 / (2 * Real.pi) * (Real.log δ - Real.log ρ)) := hLHS_le_Ann
      _ ≤ (∑ p : P, (L p.1) ^ 2 / (2 * Real.pi) * (-Real.log δ + Real.log ((c p)⁻¹ + η))) +
            (∑ p : P, (L p.1) ^ 2 / (2 * Real.pi) * (Real.log δ - Real.log ρ)) :=
          add_le_add hsum1 le_rfl
      _ = ∑ p : P, (L p.1) ^ 2 / (2 * Real.pi) * (Real.log ((c p)⁻¹ + η) - Real.log ρ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
  -- Take `η → 0⁺` for each fixed `ρ ∈ (ρ₀, 1)`.
  have hρ_bound : ∀ ρ : ℝ, ρ₀ < ρ → ρ < 1 →
      LHS ≤ ∑ p : P, (L p.1) ^ 2 / (2 * Real.pi) * (-Real.log (c p) - Real.log ρ) := by
    intro ρ hρ₀ρ hρ1
    have htend : Tendsto (fun η : ℝ ↦ ∑ p : P, (L p.1) ^ 2 / (2 * Real.pi) *
          (Real.log ((c p)⁻¹ + η) - Real.log ρ)) (𝓝[>] (0 : ℝ))
        (𝓝 (∑ p : P, (L p.1) ^ 2 / (2 * Real.pi) * (-Real.log (c p) - Real.log ρ))) := by
      refine tendsto_finset_sum' Finset.univ fun p _ ↦ ?_
      have hlog_t : Tendsto (fun η : ℝ ↦ Real.log ((c p)⁻¹ + η)) (𝓝[>] (0 : ℝ))
          (𝓝 (-Real.log (c p))) := by
        rw [← Real.log_inv]
        have hcont : ContinuousAt (fun η : ℝ ↦ Real.log ((c p)⁻¹ + η)) 0 :=
          (Real.continuousAt_log (by rw [add_zero]; exact (inv_pos.mpr (hc_pos p)).ne')).comp
            (continuousAt_const.add continuousAt_id)
        simpa only [add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.mul (hlog_t.sub tendsto_const_nhds)
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact hcore η hη ρ hρ₀ρ hρ1
  -- Take `ρ → 1⁻`.
  have htend_ρ : Tendsto (fun ρ : ℝ ↦ ∑ p : P, (L p.1) ^ 2 / (2 * Real.pi) *
        (-Real.log (c p) - Real.log ρ)) (𝓝[<] (1 : ℝ))
      (𝓝 (∑ p : P, (L p.1) ^ 2 / (2 * Real.pi) * (-Real.log (c p)))) := by
    refine tendsto_finset_sum' Finset.univ fun p _ ↦ ?_
    have hlog1 : Tendsto Real.log (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa only [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.mono_left
        nhdsWithin_le_nhds
    simpa only [sub_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.sub hlog1)
  refine ge_of_tendsto htend_ρ ?_
  filter_upwards [Ioo_mem_nhdsLT hρ₀] with ρ hρ
  exact hρ_bound ρ hρ.1 hρ.2

/-! ### 3. Uniqueness Theorem (`isStrebelOn_unique`) -/

private theorem isPreconnected_puncturedUnitBall :
    IsPreconnected (ball (0 : ℂ) 1 \ {0}) := by
  let A₁ : Set ℂ := ball (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.re}
  let A₂ : Set ℂ := ball (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.im}
  let A₃ : Set ℂ := ball (0 : ℂ) 1 ∩ {z : ℂ | z.re < 0}
  let A₄ : Set ℂ := ball (0 : ℂ) 1 ∩ {z : ℂ | z.im < 0}
  have hc₁ : IsPreconnected A₁ := ((convex_ball (0 : ℂ) 1).inter fun x hx y hy a b ha hb hab ↦ by
    change 0 < x.re at hx; change 0 < y.re at hy
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · linarith [mul_pos ha' hx, mul_nonneg hb hy.le]).isPreconnected
  have hc₂ : IsPreconnected A₂ := ((convex_ball (0 : ℂ) 1).inter fun x hx y hy a b ha hb hab ↦ by
    change 0 < x.im at hx; change 0 < y.im at hy
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · linarith [mul_pos ha' hx, mul_nonneg hb hy.le]).isPreconnected
  have hc₃ : IsPreconnected A₃ := ((convex_ball (0 : ℂ) 1).inter fun x hx y hy a b ha hb hab ↦ by
    change x.re < 0 at hx; change y.re < 0 at hy
    change (a • x + b • y).re < 0
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · linarith [mul_neg_of_pos_of_neg ha' hx,
        mul_nonpos_of_nonneg_of_nonpos hb hy.le]).isPreconnected
  have hc₄ : IsPreconnected A₄ := ((convex_ball (0 : ℂ) 1).inter fun x hx y hy a b ha hb hab ↦ by
    change x.im < 0 at hx; change y.im < 0 at hy
    change (a • x + b • y).im < 0
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · linarith [mul_neg_of_pos_of_neg ha' hx,
        mul_nonpos_of_nonneg_of_nonpos hb hy.le]).isPreconnected
  have hnorm_q : ∀ s₁ s₂ : ℝ, s₁ ^ 2 = 1 / 16 → s₂ ^ 2 = 1 / 16 →
      (⟨s₁, s₂⟩ : ℂ) ∈ ball (0 : ℂ) 1 := fun s₁ s₂ h₁ h₂ ↦ by
    rw [mem_ball_zero_iff]
    have hsq : ‖(⟨s₁, s₂⟩ : ℂ)‖ ^ 2 < 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    nlinarith [norm_nonneg (⟨s₁, s₂⟩ : ℂ)]
  have h12 : IsPreconnected (A₁ ∪ A₂) :=
    hc₁.union (⟨1 / 4, 1 / 4⟩ : ℂ)
      ⟨hnorm_q _ _ (by norm_num) (by norm_num), by norm_num⟩
      ⟨hnorm_q _ _ (by norm_num) (by norm_num), by norm_num⟩ hc₂
  have h123 : IsPreconnected ((A₁ ∪ A₂) ∪ A₃) :=
    h12.union (⟨-1 / 4, 1 / 4⟩ : ℂ)
      (Or.inr ⟨hnorm_q _ _ (by norm_num) (by norm_num), by norm_num⟩)
      ⟨hnorm_q _ _ (by norm_num) (by norm_num), by norm_num⟩ hc₃
  have h1234 : IsPreconnected (((A₁ ∪ A₂) ∪ A₃) ∪ A₄) :=
    h123.union (⟨-1 / 4, -1 / 4⟩ : ℂ)
      (Or.inr ⟨hnorm_q _ _ (by norm_num) (by norm_num), by norm_num⟩)
      ⟨hnorm_q _ _ (by norm_num) (by norm_num), by norm_num⟩ hc₄
  have heq : (((A₁ ∪ A₂) ∪ A₃) ∪ A₄) = ball (0 : ℂ) 1 \ {0} := by
    ext z
    simp only [A₁, A₂, A₃, A₄, mem_union, mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff,
      mem_singleton_iff]
    constructor
    · rintro (((⟨hb, h⟩ | ⟨hb, h⟩) | ⟨hb, h⟩) | ⟨hb, h⟩)
      · exact ⟨hb, fun h0 ↦ by rw [h0, Complex.zero_re] at h; linarith⟩
      · exact ⟨hb, fun h0 ↦ by rw [h0, Complex.zero_im] at h; linarith⟩
      · exact ⟨hb, fun h0 ↦ by rw [h0, Complex.zero_re] at h; linarith⟩
      · exact ⟨hb, fun h0 ↦ by rw [h0, Complex.zero_im] at h; linarith⟩
    · rintro ⟨hb, hne⟩
      rcases lt_trichotomy z.re 0 with hr | hr | hr
      · exact Or.inl (Or.inr ⟨hb, hr⟩)
      · rcases lt_trichotomy z.im 0 with hi | hi | hi
        · exact Or.inr ⟨hb, hi⟩
        · exact (hne (Complex.ext hr hi)).elim
        · exact Or.inl (Or.inl (Or.inr ⟨hb, hi⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hb, hr⟩))
  rwa [← heq]

private theorem exists_const_of_norm_eq_one_puncturedBall {g : ℂ → ℂ}
    (hg : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, AnalyticAt ℂ g z)
    (hnorm : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ‖g z‖ = 1) :
    ∃ C₀ : ℂ, ∀ z ∈ ball (0 : ℂ) 1 \ {0}, g z = C₀ := by
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hderiv0 : EqOn (deriv g) 0 (ball (0 : ℂ) 1 \ {0}) := by
    intro z hz
    let w : ℂ := g z
    let d : ℂ := deriv g z
    have hw1 : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h := congrArg (fun r : ℝ ↦ r ^ 2) (hnorm z hz)
      rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
      simpa only [sq] using h
    have hgd : HasDerivAt g d z := (hg z hz).differentiableAt.hasDerivAt
    have hofR : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)
    -- Differentiate `t ↦ ‖g (z + t)‖² = 1` at `t = 0`.
    have hγ₁ : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ)) 1 0 := hofR.const_add z
    have h1_c : HasDerivAt (fun t : ℝ ↦ g (z + (t : ℂ))) d 0 := by
      have h := (hgd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hγ₁ (by simp)
      change HasDerivAt (fun t : ℝ ↦ g (z + (t : ℂ))) ((1 : ℂ) • d) 0 at h
      rwa [one_smul] at h
    have h1_re : HasDerivAt (fun t : ℝ ↦ (g (z + (t : ℂ))).re) d.re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1_c
    have h1_im : HasDerivAt (fun t : ℝ ↦ (g (z + (t : ℂ))).im) d.im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h1_c
    have h1_sq := (h1_re.mul h1_re).add (h1_im.mul h1_im)
    have hev₁ : (fun t : ℝ ↦
        (g (z + (t : ℂ))).re * (g (z + (t : ℂ))).re +
          (g (z + (t : ℂ))).im * (g (z + (t : ℂ))).im) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ z + (t : ℂ)) 0 := hγ₁.continuousAt
      filter_upwards [hcont.preimage_mem_nhds
        (hopen.mem_nhds (by simpa only [add_zero, Complex.ofReal_zero] using hz))] with t ht
      have hn := congrArg (fun r : ℝ ↦ r ^ 2) (hnorm _ ht)
      rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at hn
      exact hn
    have heq₁ : 2 * w.re * d.re + 2 * w.im * d.im = 0 := by
      have hu := h1_sq.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev₁)
      rw [Complex.ofReal_zero, add_zero] at hu
      dsimp only [w]; linarith
    -- Differentiate `t ↦ ‖g (z + t * i)‖² = 1` at `t = 0`.
    have hγ₂ : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * Complex.I) Complex.I 0 := by
      have h := (hofR.mul_const Complex.I).const_add z
      rwa [one_mul] at h
    have h2_c : HasDerivAt (fun t : ℝ ↦ g (z + (t : ℂ) * Complex.I)) (Complex.I * d) 0 := by
      have h := (hgd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hγ₂ (by simp)
      exact h
    have h2_re : HasDerivAt (fun t : ℝ ↦ (g (z + (t : ℂ) * Complex.I)).re) (Complex.I * d).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h2_c
    have h2_im : HasDerivAt (fun t : ℝ ↦ (g (z + (t : ℂ) * Complex.I)).im) (Complex.I * d).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h2_c
    have h2_sq := (h2_re.mul h2_re).add (h2_im.mul h2_im)
    have hev₂ : (fun t : ℝ ↦
        (g (z + (t : ℂ) * Complex.I)).re * (g (z + (t : ℂ) * Complex.I)).re +
          (g (z + (t : ℂ) * Complex.I)).im * (g (z + (t : ℂ) * Complex.I)).im) =ᶠ[𝓝 (0 : ℝ)]
        fun _ ↦ (1 : ℝ) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ z + (t : ℂ) * Complex.I) 0 := hγ₂.continuousAt
      filter_upwards [hcont.preimage_mem_nhds
        (hopen.mem_nhds (by simpa only [Complex.ofReal_zero, zero_mul, add_zero] using hz))]
        with t ht
      have hn := congrArg (fun r : ℝ ↦ r ^ 2) (hnorm _ ht)
      rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at hn
      exact hn
    have heq₂ : 2 * w.re * (-d.im) + 2 * w.im * d.re = 0 := by
      have hu := h2_sq.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev₂)
      rw [Complex.ofReal_zero, zero_mul, add_zero, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im] at hu
      dsimp only [w]; linarith
    have hsq0 : (w.re ^ 2 + w.im ^ 2) * (d.re ^ 2 + d.im ^ 2) = 0 := by
      nlinarith [sq_nonneg (w.re * d.re + w.im * d.im), sq_nonneg (w.im * d.re - w.re * d.im)]
    rw [hw1, one_mul] at hsq0
    have hd_re : d.re = 0 := by nlinarith [sq_nonneg d.re, sq_nonneg d.im]
    have hd_im : d.im = 0 := by nlinarith [sq_nonneg d.re, sq_nonneg d.im]
    exact Complex.ext hd_re hd_im
  exact hopen.exists_is_const_of_deriv_eq_zero isPreconnected_puncturedUnitBall
    (fun z hz ↦ (hg z hz).differentiableAt.differentiableWithinAt) hderiv0

/-- **Uniqueness of Strebel differentials on the Riemann sphere**: any two Jenkins--Strebel
quadratic differentials `q₁, q₂` on the same pole set `(P, L)` with `3 ≤ P.card` are equal. -/
theorem isStrebelOn_unique {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (hcard : 3 ≤ P.card)
    (h₁ : q₁.IsStrebelOn P L) (h₂ : q₂.IsStrebelOn P L) : q₁ = q₂ := by
  obtain ⟨D₁⟩ := h₁.exists_strebelAtlas
  obtain ⟨D₂⟩ := h₂.exists_strebelAtlas
  let f : P → ℂ → ℂ := fun p z ↦
    (q₁.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z
  let g : P → ℂ → ℂ := fun p z ↦
    -(((2 * Real.pi / L p.1 : ℝ) : ℂ) ^ 2) * z ^ 2 * f p z
  -- Step 1: Symmetrize `one_sided_length_area` to prove `‖g p z‖ = 1` on `ball 0 1 \ {0}`.
  have hgnorm : ∀ (p : P) (z : ℂ), z ∈ ball (0 : ℂ) 1 \ {0} → ‖g p z‖ = 1 := by
    intro p₀ z₀ hz₀
    have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀.2
    have hz₀_lt1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀.1
    let r₀ : ℝ := ‖z₀‖ / 2
    let ρ₀ : ℝ := (‖z₀‖ + 1) / 2
    have hr₀ : 0 < r₀ := half_pos hz₀_pos
    have hrρ : r₀ < ρ₀ := by dsimp only [r₀, ρ₀]; linarith
    have hρ₀ : ρ₀ < 1 := by dsimp only [ρ₀]; linarith
    let Ann₀ : Set ℂ := {z : ℂ | r₀ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ ρ₀}
    have hineq₁ := one_sided_length_area D₁ D₂ hcard hr₀ hrρ hρ₀
    have hineq₂ := one_sided_length_area D₂ D₁ hcard hr₀ hrρ hρ₀
    -- Sum of the two RHS terms cancels identically because `c₁₂(p) * c₂₁(p) = 1`.
    have hRHS_sum :
        (∑ p : P, (L p.1) ^ 2 / (2 * Real.pi) * (-Real.log ‖deriv (D₁.ψ p ∘ D₂.φ p) 0‖)) +
        (∑ p : P, (L p.1) ^ 2 / (2 * Real.pi) * (-Real.log ‖deriv (D₂.ψ p ∘ D₁.φ p) 0‖)) =
        0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hmul : ‖deriv (D₂.ψ p ∘ D₁.φ p) 0‖ * ‖deriv (D₁.ψ p ∘ D₂.φ p) 0‖ = 1 := by
        rw [← norm_mul, deriv_transition_mul_eq_one D₁ D₂ p, norm_one]
      have hlog : Real.log ‖deriv (D₁.ψ p ∘ D₂.φ p) 0‖ +
          Real.log ‖deriv (D₂.ψ p ∘ D₁.φ p) 0‖ = 0 := by
        rw [← Real.log_mul (norm_ne_zero_iff.mpr (deriv_transition_ne_zero D₁ D₂ p))
          (norm_ne_zero_iff.mpr (deriv_transition_ne_zero D₂ D₁ p)), mul_comm, hmul, Real.log_one]
      linear_combination -((L p.1) ^ 2 / (2 * Real.pi)) * hlog
    have hLHS₂_nn : 0 ≤ ∑ p : P, (L p.1 / (2 * Real.pi)) ^ 2 *
        ∫ z in Ann₀,
          (Real.sqrt ‖-(((2 * Real.pi / L p.1 : ℝ) : ℂ) ^ 2) * z ^ 2 *
            (q₂.pullback (D₁.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z‖ - 1) ^ 2 /
            ‖z‖ ^ 2 :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (sq_nonneg _) <|
        setIntegral_nonneg (isClosed_annulus r₀ ρ₀).measurableSet
          fun z _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hLHS₁_le0 : ∑ p : P, (L p.1 / (2 * Real.pi)) ^ 2 *
        ∫ z in Ann₀, (Real.sqrt ‖g p z‖ - 1) ^ 2 / ‖z‖ ^ 2 ≤ 0 := by linarith
    have hterm_nn : ∀ p : P, 0 ≤ (L p.1 / (2 * Real.pi)) ^ 2 *
        ∫ z in Ann₀, (Real.sqrt ‖g p z‖ - 1) ^ 2 / ‖z‖ ^ 2 := fun p ↦
      mul_nonneg (sq_nonneg _) <|
        setIntegral_nonneg (isClosed_annulus r₀ ρ₀).measurableSet
          fun z _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hp₀_le0 : (L p₀.1 / (2 * Real.pi)) ^ 2 *
        ∫ z in Ann₀, (Real.sqrt ‖g p₀ z‖ - 1) ^ 2 / ‖z‖ ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun p _ ↦ hterm_nn p) (Finset.mem_univ p₀)).trans hLHS₁_le0
    have hcoef_pos : 0 < (L p₀.1 / (2 * Real.pi)) ^ 2 :=
      pow_pos (div_pos (D₁.L_pos p₀) Real.two_pi_pos) 2
    have hint_le0 : ∫ z in Ann₀, (Real.sqrt ‖g p₀ z‖ - 1) ^ 2 / ‖z‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hp₀_le0 hcoef_pos
    -- Continuity at `z₀ ∈ interior Ann₀` forces `(√‖g p₀ z₀‖ - 1)² / ‖z₀‖² = 0`.
    let Φ : ℂ → ℝ := fun z ↦ (Real.sqrt ‖g p₀ z‖ - 1) ^ 2 / ‖z‖ ^ 2
    have hΦ_zero : Φ z₀ = 0 := by
      by_contra hne
      have hΦ_pos : 0 < Φ z₀ :=
        lt_of_le_of_ne (div_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hne)
      have hAnn₀_sub : Ann₀ ⊆ ball (0 : ℂ) 1 \ {0} := fun z hz ↦ by
        have hlo : r₀ ≤ ‖z‖ := by simpa using hz.1
        have hhi : ‖z‖ ≤ ρ₀ := by simpa using hz.2
        exact ⟨by rw [mem_ball_zero_iff]; linarith, norm_ne_zero_iff.mp (by linarith)⟩
      have hΦ_cont : ContinuousOn Φ Ann₀ := by
        have hf_c : ContinuousOn (f p₀) Ann₀ := fun z hz ↦
          (analyticAt_pullback_φ D₁ D₂ p₀ (hAnn₀_sub hz)).continuousAt.continuousWithinAt
        have hg_c : ContinuousOn (g p₀) Ann₀ :=
          (continuousOn_const.mul (continuousOn_id.pow 2)).mul hf_c
        have hnum : ContinuousOn (fun z : ℂ ↦ (Real.sqrt ‖g p₀ z‖ - 1) ^ 2) Ann₀ :=
          ((Real.continuous_sqrt.comp_continuousOn hg_c.norm).sub continuousOn_const).pow 2
        exact hnum.div (continuousOn_id.norm.pow 2)
          (fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hAnn₀_sub hz).2))
      have hAnn_nhds : Ann₀ ∈ 𝓝 z₀ := by
        have hz₀_open : IsOpen {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < ρ₀} :=
          (isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)
        have hz₀_in : z₀ ∈ {z : ℂ | r₀ < ‖z‖ ∧ ‖z‖ < ρ₀} := by
          dsimp only [r₀, ρ₀]; exact ⟨by linarith, by linarith⟩
        exact Filter.mem_of_superset (hz₀_open.mem_nhds hz₀_in)
          (fun z hz ↦ by simpa only [Ann₀, mem_ofPred_eq, sub_zero] using ⟨hz.1.le, hz.2.le⟩)
      have hΦ_ca : ContinuousAt Φ z₀ := hΦ_cont.continuousAt hAnn_nhds
      have hnbhd : ∀ᶠ z in 𝓝 z₀, Φ z₀ / 2 < Φ z :=
        hΦ_ca.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hΦ_pos))
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnbhd hAnn_nhds)
      have hball_sub : ball z₀ ε ⊆ Ann₀ := fun z hz ↦ (hε_sub hz).2
      have hΦ_int : IntegrableOn Φ Ann₀ := hΦ_cont.integrableOn_compact (isCompact_annulus r₀ ρ₀)
      have hconst_int : IntegrableOn (fun _ : ℂ ↦ Φ z₀ / 2) (ball z₀ ε) :=
        integrableOn_const (measure_ball_lt_top.ne)
      have hvol_pos : (0 : ℝ) < volume.real (ball z₀ ε) := by
        rw [Measure.real, ENNReal.toReal_pos_iff]
        exact ⟨measure_ball_pos volume z₀ hε_pos, measure_ball_lt_top⟩
      have hlow : (Φ z₀ / 2) * volume.real (ball z₀ ε) ≤ ∫ z in Ann₀, Φ z := by
        calc (Φ z₀ / 2) * volume.real (ball z₀ ε)
            = ∫ _ in ball z₀ ε, (Φ z₀ / 2) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ z in ball z₀ ε, Φ z :=
              setIntegral_mono_on hconst_int (hΦ_int.mono_set hball_sub) measurableSet_ball
                fun z hz ↦ (hε_sub hz).1.le
          _ ≤ ∫ z in Ann₀, Φ z :=
              setIntegral_mono_set hΦ_int
                (ae_of_all _ fun z ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
                hball_sub.eventuallySubset
      have hpos_prod : 0 < (Φ z₀ / 2) * volume.real (ball z₀ ε) :=
        mul_pos (half_pos hΦ_pos) hvol_pos
      linarith
    have hsq0 : (Real.sqrt ‖g p₀ z₀‖ - 1) ^ 2 = 0 := by
      dsimp only [Φ] at hΦ_zero
      exact (div_eq_zero_iff.mp hΦ_zero).resolve_right (pow_ne_zero 2 hz₀_pos.ne')
    have hsqrt1 : Real.sqrt ‖g p₀ z₀‖ = 1 := by nlinarith [sq_nonneg (Real.sqrt ‖g p₀ z₀‖ - 1)]
    have := congrArg (fun r : ℝ ↦ r ^ 2) hsqrt1
    rwa [Real.sq_sqrt (norm_nonneg _), one_pow] at this
  -- Step 2: Each `g p` is constant `≡ 1` on `ball 0 1 \ {0}`, hence `q₁ = q₂` on `D₂.U p \ {p}`.
  have hq_eq_U : ∀ (p : P) (x : OnePoint ℂ), x ∈ D₂.U p → x ≠ p.1 → q₁ x = q₂ x := by
    intro p x hxU hxne
    have hg_ana : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, AnalyticAt ℂ (g p) z := fun z hz ↦
      ((analyticAt_const.mul (analyticAt_id.pow 2)).mul (analyticAt_pullback_φ D₁ D₂ p hz))
    obtain ⟨C₀, hC₀⟩ := exists_const_of_norm_eq_one_puncturedBall hg_ana (hgnorm p)
    -- Evaluate `C₀ = 1` by taking `z → 0` in `𝓝[≠] 0`.
    have hC₀_eq1 : C₀ = 1 := by
      let h : ℂ → ℂ := D₁.ψ p ∘ D₂.φ p
      let c : ℂ := deriv h 0
      have hc_ne : c ≠ 0 := deriv_transition_ne_zero D₁ D₂ p
      have hh_0 : h 0 = 0 := by simp [h, D₂.φ_zero p]
      have hU_open : IsOpen (ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' D₁.U p) :=
        (D₂.mdiff_φ p).continuousOn.isOpen_inter_preimage isOpen_ball (D₁.isOpen_U p)
      have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' D₁.U p :=
        ⟨mem_ball_self one_pos, by simp [D₂.φ_zero p, D₁.mem_U p]⟩
      have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' D₁.U p) := fun w hw ↦ by
        have h1 := (D₂.mdiff_φ p).mdifferentiableAt (isOpen_ball.mem_nhds hw.1)
        have h2 := (D₁.mdiff_ψ p).mdifferentiableAt ((D₁.isOpen_U p).mem_nhds hw.2)
        exact (mdifferentiableAt_iff_differentiableAt.mp (h2.comp w h1)).differentiableWithinAt
      have hh_ana : AnalyticAt ℂ h 0 := hh_diff.analyticAt (hU_open.mem_nhds h0_mem)
      have hderiv_tend : Tendsto (deriv h) (𝓝[≠] (0 : ℂ)) (𝓝 c) :=
        hh_ana.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hslope_tend : Tendsto (fun z : ℂ ↦ h z / z) (𝓝[≠] (0 : ℂ)) (𝓝 c) := by
        have ht := hasDerivAt_iff_tendsto_slope_zero.mp hh_ana.differentiableAt.hasDerivAt
        refine ht.congr fun z ↦ ?_
        simp only [zero_add, hh_0, sub_zero, smul_eq_mul, div_eq_inv_mul]
      have hquot_tend : Tendsto (fun z : ℂ ↦ (deriv h z) ^ 2 / (h z / z) ^ 2)
          (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
        have h1 := (hderiv_tend.pow 2).div (hslope_tend.pow 2) (pow_ne_zero 2 hc_ne)
        rwa [div_self (pow_ne_zero 2 hc_ne)] at h1
      have hgp_eq : g p =ᶠ[𝓝[≠] (0 : ℂ)] fun z ↦ (deriv h z) ^ 2 / (h z / z) ^ 2 := by
        filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds h0_mem), self_mem_nhdsWithin]
          with z hzU hzne
        have hne_z : z ≠ 0 := hzne
        have hz_mem : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨hzU.1, hne_z⟩
        have hφ_ne : D₂.φ p z ≠ p.1 := fun h0 ↦ hne_z (by
          have hinv := D₂.leftInvOn p hzU.1
          rw [h0, D₂.ψ_pole p] at hinv; exact hinv.symm)
        have hhz_ne : h z ≠ 0 := fun h0 ↦ hφ_ne ((D₁.ψ_eq_zero_iff hzU.2).mp h0)
        dsimp only [g, f]
        rw [coeff_pullback_φ_of_mem_U D₁ D₂ p p hz_mem hzU.2]
        have hLpC : (L p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D₁.L_pos p).ne'
        have h2piC : (2 * (Real.pi : ℂ)) ≠ 0 := by
          exact_mod_cast Real.two_pi_pos.ne'
        have hhz_eq : D₁.ψ p (D₂.φ p z) = h z := rfl
        have hdh_eq : deriv (D₁.ψ p ∘ D₂.φ p) z = deriv h z := rfl
        rw [hhz_eq, hdh_eq]
        push_cast
        field_simp [hLpC, h2piC, hne_z, hhz_ne]
      have hgp_const : g p =ᶠ[𝓝[≠] (0 : ℂ)] fun _ ↦ C₀ := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self one_pos)),
          self_mem_nhdsWithin] with z hzb hzne
        exact hC₀ z ⟨hzb, hzne⟩
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' hgp_const.symm)
        (hquot_tend.congr' hgp_eq.symm)
    -- Deduce `q₁ x = q₂ x` from equality of pullback coefficients at `z = D₂.ψ p x`.
    let z : ℂ := D₂.ψ p x
    have hz_ball : z ∈ ball (0 : ℂ) 1 := D₂.mapsTo_ψ p hxU
    have hz_ne : z ≠ 0 := fun h0 ↦ hxne ((D₂.ψ_eq_zero_iff hxU).mp h0)
    have hz_mem : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨hz_ball, hz_ne⟩
    have hgz1 : g p z = 1 := (hC₀ z hz_mem).trans hC₀_eq1
    have hcoeff_pb_eq : (q₁.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z =
        (q₂.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z := by
      rw [D₂.coeff_pullback_φ p z hz_mem]
      have hLpC : (L p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D₁.L_pos p).ne'
      have h2piC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      dsimp only [g, f] at hgz1
      push_cast at hgz1
      have hmul : -((2 * (Real.pi : ℂ) / (L p.1 : ℂ)) ^ 2) * z ^ 2 *
          ((q₁.pullback (D₂.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) z -
            -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2) = 0 := by
        have hcancel : -((2 * (Real.pi : ℂ) / (L p.1 : ℂ)) ^ 2) * z ^ 2 *
            (-(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2) = 1 := by
          field_simp [hLpC, h2piC, hz_ne]
        linear_combination hgz1 - hcancel
      have hfac_ne : -((2 * (Real.pi : ℂ) / (L p.1 : ℂ)) ^ 2) * z ^ 2 ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero h2piC hLpC))) (pow_ne_zero 2 hz_ne)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hfac_ne)
    let d := chartAt ℂ x
    have hφz : D₂.φ p z = x := D₂.rightInvOn p hxU
    have hd_atlas : d ∈ maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) :=
      chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x
    have hx_src : x ∈ d.source := mem_chart_source ℂ x
    have hφ_m : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D₂.φ p) z :=
      (D₂.mdiff_φ p).mdifferentiableAt (isOpen_ball.mem_nhds hz_ball)
    have hpb1 := q₁.coeff_pullback (φ := D₂.φ p) (x := z) (e := OpenPartialHomeomorph.refl ℂ)
      (d := d) (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) z) hd_atlas (mem_univ z)
      (hφz.symm ▸ hx_src) hφ_m
    have hpb2 := q₂.coeff_pullback (φ := D₂.φ p) (x := z) (e := OpenPartialHomeomorph.refl ℂ)
      (d := d) (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) z) hd_atlas (mem_univ z)
      (hφz.symm ▸ hx_src) hφ_m
    have hrefl : (OpenPartialHomeomorph.refl ℂ : ℂ → ℂ) = id := rfl
    simp only [OpenPartialHomeomorph.refl_symm, hrefl, id_eq, Function.comp_id, hφz] at hpb1 hpb2
    -- `deriv (d ∘ D₂.φ p) z ≠ 0` since `D₂.ψ p ∘ d.symm` is a local left inverse.
    have hdφ_ne : deriv (d ∘ D₂.φ p) z ≠ 0 := by
      have hd_m : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) d (D₂.φ p z) := by
        rw [hφz]; exact mdifferentiableAt_of_mem_maximalAtlas hd_atlas hx_src
      have h1_da : DifferentiableAt ℂ (d ∘ D₂.φ p) z :=
        mdifferentiableAt_iff_differentiableAt.mp (hd_m.comp z hφ_m)
      have hdsym_m : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) d.symm (d x) :=
        mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x) (d.map_source hx_src)
      have hψ_m : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D₂.ψ p) (d.symm (d x)) := by
        rw [d.left_inv hx_src]
        exact (D₂.mdiff_ψ p).mdifferentiableAt ((D₂.isOpen_U p).mem_nhds hxU)
      have h2_da : DifferentiableAt ℂ (D₂.ψ p ∘ d.symm) (d x) :=
        mdifferentiableAt_iff_differentiableAt.mp (hψ_m.comp (d x) hdsym_m)
      have hU_open : IsOpen (ball (0 : ℂ) 1 ∩ D₂.φ p ⁻¹' d.source) :=
        (D₂.mdiff_φ p).continuousOn.isOpen_inter_preimage isOpen_ball d.open_source
      have hz_src : z ∈ D₂.φ p ⁻¹' d.source := by
        change D₂.φ p z ∈ d.source; rwa [hφz]
      have hev_id : ((D₂.ψ p ∘ d.symm) ∘ (d ∘ D₂.φ p)) =ᶠ[𝓝 z] id := by
        filter_upwards [hU_open.mem_nhds ⟨hz_ball, hz_src⟩] with w hw
        simp only [comp_apply, id_eq, d.left_inv hw.2, D₂.leftInvOn p hw.1]
      have hchain : deriv ((D₂.ψ p ∘ d.symm) ∘ (d ∘ D₂.φ p)) z =
          deriv (D₂.ψ p ∘ d.symm) (d x) * deriv (d ∘ D₂.φ p) z := by
        have hcomp := (show DifferentiableAt ℂ (D₂.ψ p ∘ d.symm) ((d ∘ D₂.φ p) z) from
          by simp only [comp_apply, hφz]; exact h2_da).hasDerivAt.comp z h1_da.hasDerivAt
        simpa only [comp_apply, hφz] using hcomp.deriv
      intro h0
      rw [hev_id.deriv_eq, deriv_id, h0, mul_zero] at hchain
      exact one_ne_zero hchain
    have hcoeff_d : q₁.coeff d (d x) = q₂.coeff d (d x) := by
      rw [hpb1, hpb2] at hcoeff_pb_eq
      exact mul_right_cancel₀ (pow_ne_zero 2 hdφ_ne) hcoeff_pb_eq
    have hq1 := (q₁.coeff_eq_iff hd_atlas hx_src).mp rfl
    have hq2 := (q₂.coeff_eq_iff hd_atlas hx_src).mp rfl
    rw [← hq1, ← hq2, hcoeff_d]
  -- Step 3: Extend `q₁ x = q₂ x` to all `x : OnePoint ℂ` using density of `⋃ p, D₂.U p`.
  funext x
  by_cases hxP : x ∈ P
  · rw [h₁.apply_eq_zero hxP, h₂.apply_eq_zero hxP]
  · let d := chartAt ℂ x
    have hd_atlas : d ∈ maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) :=
      chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x
    have hx_src : x ∈ d.source := mem_chart_source ℂ x
    have hc₁ : ContinuousAt (q₁.coeff d) (d x) :=
      ((QuadraticDifferential.holomorphicAt_def q₁ x).mp
        (h₁.holomorphicAt_of_notMem hxP)).continuousAt
    have hc₂ : ContinuousAt (q₂.coeff d) (d x) :=
      ((QuadraticDifferential.holomorphicAt_def q₂ x).mp
        (h₂.holomorphicAt_of_notMem hxP)).continuousAt
    have hcoeff_eq : q₁.coeff d (d x) = q₂.coeff d (d x) := by
      by_contra hne
      have hdiff_ne : q₁.coeff d (d x) - q₂.coeff d (d x) ≠ 0 := sub_ne_zero.mpr hne
      have hnbhd_ℂ : ∀ᶠ w in 𝓝 (d x), q₁.coeff d w ≠ q₂.coeff d w := by
        filter_upwards [(hc₁.sub hc₂).preimage_mem_nhds (isOpen_ne.mem_nhds hdiff_ne)] with w hw
        exact sub_ne_zero.mp hw
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnbhd_ℂ
      let W : Set (OnePoint ℂ) :=
        (d.source ∩ d ⁻¹' ball (d x) ε) ∩ (P : Set (OnePoint ℂ))ᶜ
      have hW_open : IsOpen W :=
        (d.continuousOn.isOpen_inter_preimage d.open_source isOpen_ball).inter
          P.finite_toSet.isClosed.isOpen_compl
      have hxW : x ∈ W := ⟨⟨hx_src, mem_ball_self hε_pos⟩, hxP⟩
      obtain ⟨y, hyW, hyU⟩ := dense_iff_inter_open.mp D₂.dense_iUnion W hW_open ⟨x, hxW⟩
      obtain ⟨p, hyp⟩ := mem_iUnion.mp hyU
      have hy_ne_p : y ≠ p.1 := fun h ↦ hyW.2 (h ▸ p.2)
      have hqy : q₁ y = q₂ y := hq_eq_U p y hyp hy_ne_p
      have hcy : q₁.coeff d (d y) = q₂.coeff d (d y) := by
        have h1 := (q₁.coeff_eq_iff hd_atlas hyW.1.1).mp rfl
        rw [hqy] at h1
        exact ((q₂.coeff_eq_iff hd_atlas hyW.1.1).mpr h1).symm
      exact hε_sub hyW.1.2 hcy
    have hq1 := (q₁.coeff_eq_iff hd_atlas hx_src).mp rfl
    have hq2 := (q₂.coeff_eq_iff hd_atlas hx_src).mp rfl
    rw [← hq1, ← hq2, hcoeff_eq]

/-! ### 4. Combined Existence and Uniqueness Theorem on `OnePoint ℂ` -/

/-- Pure-proof under standard Lean axioms of **Strebel's existence and uniqueness theorem on the
Riemann sphere**:
for every `P : Finset (OnePoint ℂ)` with `3 ≤ P.card` and `L : OnePoint ℂ → ℝ` strictly positive
on `P`, there exists a unique `q : QuadraticDifferential (OnePoint ℂ)` satisfying
`q.IsStrebelOn P L`. -/
theorem strebel_sphere_existence_uniqueness_proof
    (P : Finset (OnePoint ℂ)) (hcard : 3 ≤ P.card)
    (L : OnePoint ℂ → ℝ) (hL : ∀ p ∈ P, 0 < L p) :
    ∃! q : QuadraticDifferential (OnePoint ℂ), q.IsStrebelOn P L := by
  classical
  -- Existence: map three distinct poles of `P` to `{0, 1, ∞}` by a Möbius transformation.
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  have hcard1 : 0 < (P.erase p₀).card := by rw [Finset.card_erase_of_mem hp₀]; omega
  obtain ⟨p₁, hp₁'⟩ := Finset.card_pos.mp hcard1
  have hp₁ : p₁ ∈ P := Finset.mem_of_mem_erase hp₁'
  have hp₀₁ : p₀ ≠ p₁ := (Finset.ne_of_mem_erase hp₁').symm
  have hcard2 : 0 < ((P.erase p₀).erase p₁).card := by
    rw [Finset.card_erase_of_mem hp₁', Finset.card_erase_of_mem hp₀]; omega
  obtain ⟨p₂, hp₂'⟩ := Finset.card_pos.mp hcard2
  have hp₂_e1 : p₂ ∈ P.erase p₀ := Finset.mem_of_mem_erase hp₂'
  have hp₂ : p₂ ∈ P := Finset.mem_of_mem_erase hp₂_e1
  have hp₁₂ : p₁ ≠ p₂ := (Finset.ne_of_mem_erase hp₂').symm
  have hp₀₂ : p₀ ≠ p₂ := (Finset.ne_of_mem_erase hp₂_e1).symm
  obtain ⟨g, hg0, hg1, hginf⟩ := OnePoint.exists_smul_zero_one_infty_eq hp₀₁ hp₀₂ hp₁₂
  let e := mobiusDiffeomorph g
  let P' : Finset (OnePoint ℂ) := P.map e.symm.toEquiv.toEmbedding
  let L' : OnePoint ℂ → ℝ := L ∘ e
  have he_mem : ∀ x : OnePoint ℂ, x ∈ P' ↔ e x ∈ P := fun x ↦ by
    simp only [P', Finset.mem_map, Diffeomorph.coe_toEquiv, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨y, hyP, hyx⟩ ↦ by rw [← hyx, e.apply_symm_apply]; exact hyP,
      fun hxP ↦ ⟨e x, hxP, e.symm_apply_apply x⟩⟩
  have h0P' : ((0 : ℂ) : OnePoint ℂ) ∈ P' := (he_mem _).mpr (by simpa [e, hg0] using hp₀)
  have h1P' : ((1 : ℂ) : OnePoint ℂ) ∈ P' := (he_mem _).mpr (by simpa [e, hg1] using hp₁)
  have hinfP' : (∞ : OnePoint ℂ) ∈ P' := (he_mem _).mpr (by simpa [e, hginf] using hp₂)
  let A : Finset ℂ := P'.biUnion fun x ↦ OnePoint.rec ∅ (fun z ↦ {z}) x
  have hmem_A : ∀ z : ℂ, z ∈ A ↔ (z : OnePoint ℂ) ∈ P' := fun z ↦ by
    simp only [A, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, hxP', hzx⟩
      induction x using OnePoint.rec with
      | infty => exact (Finset.notMem_empty z hzx).elim
      | coe w =>
        have hzw : z = w := Finset.mem_singleton.mp hzx
        rwa [hzw]
    · intro hzP'
      exact ⟨(z : OnePoint ℂ), hzP', Finset.mem_singleton_self z⟩
  have hP'_eq : insert (∞ : OnePoint ℂ) (A.image (fun a : ℂ ↦ (a : OnePoint ℂ))) = P' := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_image, hmem_A]
    induction x using OnePoint.rec with
    | infty => simp [hinfP']
    | coe z =>
      simp only [OnePoint.coe_ne_infty, false_or]
      exact ⟨fun ⟨a, ha, hEq⟩ ↦ (OnePoint.coe_injective hEq) ▸ ha, fun hz ↦ ⟨z, hz, rfl⟩⟩
  have hL'_fin : ∀ a ∈ A, 0 < L' (a : OnePoint ℂ) := fun a ha ↦
    hL _ ((he_mem _).mp ((hmem_A a).mp ha))
  have hL'_inf : 0 < L' ∞ := hL _ ((he_mem _).mp hinfP')
  obtain ⟨q', hq'⟩ := exists_isStrebelOn_sphere_normalized A ((hmem_A 0).mpr h0P')
    ((hmem_A 1).mpr h1P') L' hL'_fin hL'_inf
  rw [hP'_eq] at hq'
  have hq : (q'.pullback e.symm).IsStrebelOn P L := by
    have hpb := hq'.pullback_diffeomorph e.symm
    have hP_back : P'.map e.symm.symm.toEquiv.toEmbedding = P := by
      ext x
      simp only [P', Finset.mem_map, Diffeomorph.coe_toEquiv, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨y, hyP, rfl⟩, hEq⟩
        have hy : e.symm.symm (e.symm y) = y := by simp
        rw [hy] at hEq
        rwa [← hEq]
      · intro hxP
        exact ⟨e.symm x, ⟨x, hxP, rfl⟩, by simp⟩
    have hL_back : L' ∘ e.symm = L := funext fun x ↦ by simp [L']
    rwa [hP_back, hL_back] at hpb
  exact ⟨q'.pullback e.symm, hq, fun q₂ hq₂ ↦ isStrebelOn_unique hcard hq₂ hq⟩

end TauCeti.RiemannSurface
