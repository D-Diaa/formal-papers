module

public import PaperLib.Geometry.Sphere.EquatorialFrame

import PaperLib.Geometry.Sphere.Girard
import PaperLib.Geometry.Sphere.VoronoiComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Sphere.Trigonometric

/-!
# Spherical Pair Jacobian on `S² × S²`

Working on the unit 2-sphere `S2 = Metric.sphere (0 : E3) 1` equipped with its spherical surface
measure `(volume : Measure E3).toSphere`, this module proves the spherical pair Jacobian identity
expressing `(σ ⊗ σ)` on `S2 × S2` via a pole `u : S2` and two equatorial angles
`θ₁, θ₂ ∈ (0, 2π)` along `equatorVec u`:

$$\int_{S^2} \int_{S^2} f(v_1, v_2)\, d\sigma(v_2)\, d\sigma(v_1)
  = \frac{1}{2} \int_{S^2} \int_0^{2\pi} \int_0^{2\pi}
    |\sin(\theta_2 - \theta_1)|\, f(E(u, \theta_1), E(u, \theta_2))\,
    d\theta_2\, d\theta_1\, d\sigma(u).$$

Both the lower Lebesgue integral (`Geometry.Sphere.lintegral_sphere_prod_eq_lintegral_equator`) and
the integrable Bochner counterpart (`Geometry.Sphere.integral_sphere_prod_eq_integral_equator`) are
established via `O(3)`-Haar averaging, orthogonal frame invariance on great circles, and spherical
polar integration.

## Main declarations

- `Geometry.Sphere.lintegral_sphere_prod_eq_lintegral_equator`: lower Lebesgue spherical pair
  Jacobian for measurable `f : S2 → S2 → ℝ≥0∞`.
- `Geometry.Sphere.integral_sphere_prod_eq_integral_equator`: Bochner integrability and exact
  spherical pair Jacobian formula for `(σ ⊗ σ)`-integrable `f : S2 → S2 → ℝ`.
- `Geometry.Sphere.integral_sphere_prod_abs_inner_eq`,
  `Geometry.Sphere.integral_equator_abs_inner_eq`: closed-form benchmark evaluations showing
  `∫ v₁, ∫ v₂, |⟪v₁, v₂⟫| = 8 * π^2` both directly and via the equatorial pair Jacobian.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Matrix

namespace Geometry.Sphere

private lemma orthonormal_triple_of_orth_unit (e₀ : S2)
    (θ : Metric.sphere (0 : (ℝ ∙ (e₀ : E3))ᗮ) 1) :
    Orthonormal ℝ ![(e₀ : E3), ((θ : (ℝ ∙ (e₀ : E3))ᗮ) : E3),
      cross3 (e₀ : E3) ((θ : (ℝ ∙ (e₀ : E3))ᗮ) : E3)] := by
  have hθ0 : ⟪(e₀ : E3), ((θ : (ℝ ∙ (e₀ : E3))ᗮ) : E3)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp θ.1.2
  have hθn : ‖((θ : (ℝ ∙ (e₀ : E3))ᗮ) : E3)‖ = 1 :=
    (Submodule.norm_coe θ.1).trans (norm_eq_of_mem_sphere θ)
  have hcn : ‖cross3 (e₀ : E3) ((θ : (ℝ ∙ (e₀ : E3))ᗮ) : E3)‖ = 1 := by
    have hsq : ‖cross3 (e₀ : E3) ((θ : (ℝ ∙ (e₀ : E3))ᗮ) : E3)‖ ^ 2 = 1 := by
      rw [norm_sq_cross3, norm_eq_of_mem_sphere e₀, hθn, hθ0]; ring
    nlinarith [norm_nonneg (cross3 (e₀ : E3) ((θ : (ℝ ∙ (e₀ : E3))ᗮ) : E3))]
  exact orthonormal_triple (norm_eq_of_mem_sphere e₀) hθn hcn hθ0
    (inner_self_cross3 _ _) (inner_cross3_self _ _)

private lemma lintegral_toSphere_eq_mul_haar (x₀ : S2) {g : S2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : S2, g x ∂(volume : Measure E3).toSphere =
      ENNReal.ofReal (4 * Real.pi) *
        ∫⁻ Q : Matrix.orthogonalGroup (Fin 3) ℝ,
          g (orthAct Q x₀) ∂orthogonalHaarProbMeasure 3 := by
  let σ : Measure S2 := (volume : Measure E3).toSphere
  have : IsFiniteMeasure σ :=
    ⟨by rw [InnerProductGeometry.toSphere_volume_univ_fin3]; exact ENNReal.ofReal_lt_top⟩
  let γ := orthogonalHaarProbMeasure 3
  let F : Matrix.orthogonalGroup (Fin 3) ℝ × S2 → ℝ≥0∞ := fun p ↦ g (orthAct p.1 p.2)
  have hF : Measurable F := hg.comp continuous_orthAct.measurable
  have hLHS : ∫⁻ Q, ∫⁻ x, F (Q, x) ∂σ ∂γ = ∫⁻ x, g x ∂σ := by
    have hQ (Q : Matrix.orthogonalGroup (Fin 3) ℝ) : ∫⁻ x, F (Q, x) ∂σ = ∫⁻ x, g x ∂σ :=
      (measurePreserving_orthAct Q).lintegral_comp hg
    simp_rw [hQ, lintegral_const, measure_univ, mul_one]
  have hRHS : ∫⁻ x, ∫⁻ Q, F (Q, x) ∂γ ∂σ =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ Q, g (orthAct Q x₀) ∂γ := by
    have hx (x : S2) : ∫⁻ Q, F (Q, x) ∂γ = ∫⁻ Q, g (orthAct Q x₀) ∂γ := by
      obtain ⟨R, hR, -, -⟩ :=
        exists_orth_map_triple (orthonormal_triple_of_frame x₀) (orthonormal_triple_of_frame x)
      have hRx : orthAct R x₀ = x := Subtype.ext (by rw [coe_orthAct]; exact hR)
      simp_rw [F, ← hRx, ← orthAct_mul]
      exact lintegral_mul_right_eq_self (fun Q ↦ g (orthAct Q x₀)) R
    simp_rw [hx, lintegral_const]
    dsimp only [σ]
    rw [InnerProductGeometry.toSphere_volume_univ_fin3, mul_comm]
  exact hLHS.symm.trans <| (lintegral_prod (μ := γ) (ν := σ) F hF.aemeasurable).symm.trans <|
    (lintegral_prod_symm (μ := γ) (ν := σ) F hF.aemeasurable).trans hRHS

private lemma toSphere_orthogonal_univ (e₀ : S2) :
    (volume : Measure (ℝ ∙ (e₀ : E3))ᗮ).toSphere Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  have hu0 : (e₀ : E3) ≠ 0 := by
    intro h; have := norm_eq_of_mem_sphere e₀; rw [h, norm_zero] at this; norm_num at this
  have hfin : Module.finrank ℝ (ℝ ∙ (e₀ : E3))ᗮ = 2 := by
    have h := (ℝ ∙ (e₀ : E3)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu0, finrank_euclideanSpace_fin] at h
    omega
  rw [TauCeti.toSphere_volume_apply_univ, hfin]
  norm_num [Real.Gamma_one]

private lemma lintegral_Ioc_shift {h : ℝ → ℝ≥0∞} (c x y : ℝ) :
    ∫⁻ t in Set.Ioc x y, h (t + c) ∂volume =
      ∫⁻ t in Set.Ioc (x + c) (y + c), h t ∂volume := by
  calc ∫⁻ t in Set.Ioc x y, h (t + c) ∂volume
      = ∫⁻ t, (Set.Ioc x y).indicator (fun s ↦ h (s + c)) t ∂volume :=
        (lintegral_indicator (f := fun s ↦ h (s + c)) measurableSet_Ioc).symm
    _ = ∫⁻ t, (Set.Ioc (x + c) (y + c)).indicator h (t + c) ∂volume := by
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ Set.Ioc x y
        · have hm : t + c ∈ Set.Ioc (x + c) (y + c) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [indicator_of_mem ht, indicator_of_mem hm]
        · have hnm : t + c ∉ Set.Ioc (x + c) (y + c) := fun h' ↦
            ht ⟨by linarith [h'.1], by linarith [h'.2]⟩
          rw [indicator_of_notMem ht, indicator_of_notMem hnm]
    _ = ∫⁻ t in Set.Ioc (x + c) (y + c), h t ∂volume := by
        rw [lintegral_add_right_eq_self, lintegral_indicator measurableSet_Ioc]

private lemma lintegral_Ioc_two_pi_add_const {h : ℝ → ℝ≥0∞}
    (hh : ∀ t, h (t + 2 * Real.pi) = h t) (a : ℝ) :
    ∫⁻ t in Set.Ioc a (a + 2 * Real.pi), h t ∂volume =
      ∫⁻ t in Set.Ioc 0 (2 * Real.pi), h t ∂volume := by
  have hper_int (k : ℤ) (t : ℝ) : h (t + (k : ℝ) * (2 * Real.pi)) = h t := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hh, ih]
    | pred n ih =>
      rw [← hh (t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)),
        show t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, ih]
  let k : ℤ := ⌊a / (2 * Real.pi)⌋
  let r : ℝ := a - (k : ℝ) * (2 * Real.pi)
  have hr0 : 0 ≤ r := by
    have hk := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (a / (2 * Real.pi)))
    dsimp only [r]; linarith
  have hr2pi : r < 2 * Real.pi := by
    have hk := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (a / (2 * Real.pi)))
    dsimp only [r]; linarith
  have hred : ∫⁻ t in Set.Ioc a (a + 2 * Real.pi), h t ∂volume =
      ∫⁻ t in Set.Ioc r (r + 2 * Real.pi), h t ∂volume := by
    rw [show a + 2 * Real.pi = (r + 2 * Real.pi) + (k : ℝ) * (2 * Real.pi) by dsimp [r]; ring,
      show a = r + (k : ℝ) * (2 * Real.pi) by dsimp [r]; ring, ← lintegral_Ioc_shift]
    exact setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ hper_int k t
  have hpiece : ∫⁻ t in Set.Ioc (2 * Real.pi) (r + 2 * Real.pi), h t ∂volume =
      ∫⁻ t in Set.Ioc 0 r, h t ∂volume := by
    calc ∫⁻ t in Set.Ioc (2 * Real.pi) (r + 2 * Real.pi), h t ∂volume
        = ∫⁻ t in Set.Ioc (0 + 2 * Real.pi) (r + 2 * Real.pi), h t ∂volume := by rw [zero_add]
      _ = ∫⁻ t in Set.Ioc 0 r, h (t + 2 * Real.pi) ∂volume :=
          (lintegral_Ioc_shift (2 * Real.pi) 0 r).symm
      _ = ∫⁻ t in Set.Ioc 0 r, h t ∂volume :=
          setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ hh t
  rw [hred, (Set.Ioc_union_Ioc_eq_Ioc hr2pi.le (by linarith)).symm,
    lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), hpiece,
    (Set.Ioc_union_Ioc_eq_Ioc hr0 hr2pi.le).symm,
    lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), add_comm]

private lemma lintegral_Ioo_two_pi_add_left {h : ℝ → ℝ≥0∞}
    (hh : ∀ t, h (t + 2 * Real.pi) = h t) (c : ℝ) :
    ∫⁻ t in Set.Ioo 0 (2 * Real.pi), h (c + t) ∂volume =
      ∫⁻ t in Set.Ioo 0 (2 * Real.pi), h t ∂volume := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, setLIntegral_congr Ioo_ae_eq_Ioc]
  simp_rw [add_comm c]
  rw [lintegral_Ioc_shift, zero_add, add_comm (2 * Real.pi) c]
  exact lintegral_Ioc_two_pi_add_const hh c

private lemma lintegral_Ioo_two_pi_neg {h : ℝ → ℝ≥0∞}
    (hh : ∀ t, h (t + 2 * Real.pi) = h t) :
    ∫⁻ t in Set.Ioo 0 (2 * Real.pi), h (-t) ∂volume =
      ∫⁻ t in Set.Ioo 0 (2 * Real.pi), h t ∂volume := by
  have hper_neg (t : ℝ) : h (2 * Real.pi - t) = h (-t) := by
    have := hh (-t); rwa [add_comm (-t), ← sub_eq_add_neg] at this
  calc ∫⁻ t in Set.Ioo 0 (2 * Real.pi), h (-t) ∂volume
      = ∫⁻ t in Set.Ioo 0 (2 * Real.pi), h (2 * Real.pi - t) ∂volume :=
        setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ (hper_neg t).symm
    _ = ∫⁻ t, (fun s ↦ (Set.Ioo 0 (2 * Real.pi)).indicator h (2 * Real.pi + s)) (-t) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ Set.Ioo 0 (2 * Real.pi)
        · have hm : 2 * Real.pi + -t ∈ Set.Ioo 0 (2 * Real.pi) :=
            ⟨by linarith [ht.2], by linarith [ht.1]⟩
          rw [indicator_of_mem ht]; dsimp only; rw [indicator_of_mem hm, sub_eq_add_neg]
        · have hnm : 2 * Real.pi + -t ∉ Set.Ioo 0 (2 * Real.pi) := fun h' ↦
            ht ⟨by linarith [h'.2], by linarith [h'.1]⟩
          rw [indicator_of_notMem ht]; dsimp only; rw [indicator_of_notMem hnm]
    _ = ∫⁻ t, (Set.Ioo 0 (2 * Real.pi)).indicator h (2 * Real.pi + t) ∂volume :=
        lintegral_neg_eq_self (fun s ↦ (Set.Ioo 0 (2 * Real.pi)).indicator h (2 * Real.pi + s))
    _ = ∫⁻ t in Set.Ioo 0 (2 * Real.pi), h t ∂volume := by
        rw [lintegral_add_left_eq_self, lintegral_indicator measurableSet_Ioo]

private lemma lintegral_Ioo_pi_symm (H : ℝ → ℝ≥0∞) (hH : ∀ α, H (2 * Real.pi - α) = H α) :
    ∫⁻ β in Set.Ico Real.pi (2 * Real.pi), H β ∂volume =
      ∫⁻ α in Set.Ioo (0 : ℝ) Real.pi, H α ∂volume := by
  rw [setLIntegral_congr Ioo_ae_eq_Ico.symm]
  calc ∫⁻ β in Set.Ioo Real.pi (2 * Real.pi), H β ∂volume
      = ∫⁻ t, (fun s ↦ (Set.Ioo Real.pi (2 * Real.pi)).indicator H
          (2 * Real.pi + s)) (-t) ∂volume := by
        rw [lintegral_neg_eq_self (fun s ↦ (Set.Ioo Real.pi (2 * Real.pi)).indicator H
            (2 * Real.pi + s)),
          lintegral_add_left_eq_self, lintegral_indicator measurableSet_Ioo]
    _ = ∫⁻ α in Set.Ioo (0 : ℝ) Real.pi, H (2 * Real.pi - α) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun α ↦ ?_
        by_cases hα : α ∈ Set.Ioo (0 : ℝ) Real.pi
        · have hm : 2 * Real.pi + -α ∈ Set.Ioo Real.pi (2 * Real.pi) :=
            ⟨by linarith [hα.2], by linarith [hα.1]⟩
          rw [indicator_of_mem hα]; dsimp only; rw [indicator_of_mem hm, sub_eq_add_neg]
        · have hnm : 2 * Real.pi + -α ∉ Set.Ioo Real.pi (2 * Real.pi) := fun h' ↦
            hα ⟨by linarith [h'.2], by linarith [h'.1]⟩
          rw [indicator_of_notMem hα]; dsimp only; rw [indicator_of_notMem hnm]
    _ = ∫⁻ α in Set.Ioo (0 : ℝ) Real.pi, H α ∂volume :=
        setLIntegral_congr_fun measurableSet_Ioo fun α _ ↦ hH α

private def circlePair (w₀ w₁ : E3) (θ : ℝ) : E3 :=
  Real.cos θ • w₀ + Real.sin θ • w₁

private def circlePairS2 {w₀ w₁ : E3} (h0 : ‖w₀‖ = 1) (h1 : ‖w₁‖ = 1)
    (h01 : ⟪w₀, w₁⟫_ℝ = 0) (θ : ℝ) : S2 :=
  ⟨circlePair w₀ w₁ θ, mem_sphere_zero_iff_norm.mpr <|
    TauCeti.norm_cos_smul_add_sin_smul ⟨w₀, mem_sphere_zero_iff_norm.mpr h0⟩
      ⟨w₁, mem_sphere_zero_iff_norm.mpr h1⟩ h01 θ⟩

private lemma circlePairS2_add_two_pi {w₀ w₁ : E3} (h0 : ‖w₀‖ = 1) (h1 : ‖w₁‖ = 1)
    (h01 : ⟪w₀, w₁⟫_ℝ = 0) (θ : ℝ) :
    circlePairS2 h0 h1 h01 (θ + 2 * Real.pi) = circlePairS2 h0 h1 h01 θ :=
  Subtype.ext (by simp [circlePairS2, circlePair])

private lemma inner_stdBasisS2 {i j : Fin 3} (hij : i ≠ j) :
    ⟪(stdBasisS2 i : E3), (stdBasisS2 j : E3)⟫_ℝ = 0 := by
  simp [coe_stdBasisS2, EuclideanSpace.inner_single_right, hij]

private def stdCirclePair (θ : ℝ) : S2 :=
  circlePairS2 (norm_eq_of_mem_sphere (stdBasisS2 0)) (norm_eq_of_mem_sphere (stdBasisS2 1))
    (inner_stdBasisS2 (by decide)) θ

private lemma continuous_circlePairS2 {w₀ w₁ : E3} (h0 : ‖w₀‖ = 1) (h1 : ‖w₁‖ = 1)
    (h01 : ⟪w₀, w₁⟫_ℝ = 0) : Continuous (circlePairS2 h0 h1 h01) :=
  Continuous.subtype_mk
    ((Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)) _

private def planePairIntegral (f : S2 → S2 → ℝ≥0∞) {w₀ w₁ : E3}
    (h0 : ‖w₀‖ = 1) (h1 : ‖w₁‖ = 1) (h01 : ⟪w₀, w₁⟫_ℝ = 0) : ℝ≥0∞ :=
  ∫⁻ θ₁ in Set.Ioo (0 : ℝ) (2 * Real.pi),
    ∫⁻ θ₂ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal |Real.sin (θ₂ - θ₁)| *
        f (circlePairS2 h0 h1 h01 θ₁) (circlePairS2 h0 h1 h01 θ₂) ∂volume ∂volume

private lemma eq_plane_expansion {u b₀ b₁ x : E3}
    (hu : ‖u‖ = 1) (hb0 : ‖b₀‖ = 1) (hb1 : ‖b₁‖ = 1)
    (hub0 : ⟪u, b₀⟫_ℝ = 0) (hub1 : ⟪u, b₁⟫_ℝ = 0) (hb01 : ⟪b₀, b₁⟫_ℝ = 0)
    (hx : ⟪u, x⟫_ℝ = 0) :
    x = ⟪x, b₀⟫_ℝ • b₀ + ⟪x, b₁⟫_ℝ • b₁ := by
  have ho := orthonormal_triple hb0 hb1 hu hb01 (by rw [real_inner_comm]; exact hub0)
    (by rw [real_inner_comm]; exact hub1)
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range ![b₀, b₁, u]) :=
    (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card ho.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])).ge
  have hsum := (OrthonormalBasis.mk ho htop).sum_repr' x
  rw [Fin.sum_univ_three] at hsum
  simp only [OrthonormalBasis.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hsum
  rw [hx, zero_smul, add_zero] at hsum
  simpa [real_inner_comm] using hsum.symm

private lemma exists_rot_angle_basis {b₀ b₁ w₀ w₁ : E3}
    (hb0 : ‖b₀‖ = 1) (hb1 : ‖b₁‖ = 1) (hb01 : ⟪b₀, b₁⟫_ℝ = 0)
    (hw0 : ‖w₀‖ = 1) (hw1 : ‖w₁‖ = 1) (hw01 : ⟪w₀, w₁⟫_ℝ = 0)
    (hw0_exp : w₀ = ⟪w₀, b₀⟫_ℝ • b₀ + ⟪w₀, b₁⟫_ℝ • b₁)
    (hw1_exp : w₁ = ⟪w₁, b₀⟫_ℝ • b₀ + ⟪w₁, b₁⟫_ℝ • b₁) :
    ∃ (φ : ℝ) (s : ℝ), s ^ 2 = 1 ∧ ∀ θ : ℝ,
      circlePairS2 hw0 hw1 hw01 θ = circlePairS2 hb0 hb1 hb01 (φ + s * θ) := by
  set a₀ := ⟪w₀, b₀⟫_ℝ; set c₀ := ⟪w₀, b₁⟫_ℝ
  set a₁ := ⟪w₁, b₀⟫_ℝ; set c₁ := ⟪w₁, b₁⟫_ℝ
  have hexp_sq (a c : ℝ) (w : E3) (hw : ‖w‖ = 1) (he : w = a • b₀ + c • b₁) :
      a ^ 2 + c ^ 2 = 1 := by
    have h := congrArg (fun v : E3 ↦ ‖v‖ ^ 2) he
    rw [hw, one_pow, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hb01,
      mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, hb0, hb1, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
    exact h.symm
  have hsq0 := hexp_sq a₀ c₀ w₀ hw0 hw0_exp
  have hsq1 := hexp_sq a₁ c₁ w₁ hw1 hw1_exp
  have hdot : a₀ * a₁ + c₀ * c₁ = 0 := by
    have hb10 : ⟪b₁, b₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact hb01
    have h := hw01
    conv_lhs at h => rw [hw0_exp, hw1_exp]
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hb0, hb1, hb01, hb10] at h
    linarith
  let z : ℂ := ⟨a₀, c₀⟩
  have hz : ‖z‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [z, ← sq, hsq0]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  let φ : ℝ := Complex.arg z
  have hcosφ : Real.cos φ = a₀ := by rw [Complex.cos_arg hz0, hz, div_one]
  have hsinφ : Real.sin φ = c₀ := by rw [Complex.sin_arg z, hz, div_one]
  let s : ℝ := a₀ * c₁ - c₀ * a₁
  have hs_sq : s ^ 2 = 1 := by
    have hid : s ^ 2 = (a₀ ^ 2 + c₀ ^ 2) * (a₁ ^ 2 + c₁ ^ 2) - (a₀ * a₁ + c₀ * c₁) ^ 2 := by
      dsimp only [s]; ring
    rw [hsq0, hsq1, hdot] at hid; linarith
  have hzero_ac : (a₁ + s * c₀) ^ 2 + (c₁ - s * a₀) ^ 2 = 0 := by
    have hid : (a₁ + s * c₀) ^ 2 + (c₁ - s * a₀) ^ 2 =
        (a₁ ^ 2 + c₁ ^ 2) + s ^ 2 * (a₀ ^ 2 + c₀ ^ 2) - 2 * s * (a₀ * c₁ - c₀ * a₁) := by ring
    rw [hsq0, hsq1, show a₀ * c₁ - c₀ * a₁ = s from rfl, hs_sq] at hid; linarith
  have ha1 : a₁ = -s * c₀ := by
    nlinarith [sq_nonneg (a₁ + s * c₀), sq_nonneg (c₁ - s * a₀)]
  have hc1 : c₁ = s * a₀ := by
    nlinarith [sq_nonneg (a₁ + s * c₀), sq_nonneg (c₁ - s * a₀)]
  refine ⟨φ, s, hs_sq, fun θ ↦ Subtype.ext ?_⟩
  change Real.cos θ • w₀ + Real.sin θ • w₁ = Real.cos (φ + s * θ) • b₀ + Real.sin (φ + s * θ) • b₁
  rw [hw0_exp, hw1_exp, ← hcosφ, ← hsinφ, ha1, hc1, ← hcosφ, ← hsinφ]
  rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by linarith) with hs1 | hs1
  · rw [hs1, one_mul, neg_one_mul, Real.cos_add, Real.sin_add]; module
  · rw [hs1, neg_one_mul, neg_neg, one_mul, neg_mul, one_mul, ← sub_eq_add_neg,
      Real.cos_sub, Real.sin_sub]
    module

private lemma planePairIntegral_eq_of_orth {f : S2 → S2 → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) {u : S2}
    {w₀ w₁ : E3} (hw0 : ‖w₀‖ = 1) (hw1 : ‖w₁‖ = 1) (hw01 : ⟪w₀, w₁⟫_ℝ = 0)
    (huw0 : ⟪(u : E3), w₀⟫_ℝ = 0) (huw1 : ⟪(u : E3), w₁⟫_ℝ = 0) :
    planePairIntegral f (norm_coe_orthBasisFrame u 0) (norm_coe_orthBasisFrame u 1)
      (inner_orthBasisFrame_zero_one u) =
      planePairIntegral f hw0 hw1 hw01 := by
  have hb0 := norm_coe_orthBasisFrame u 0
  have hb1 := norm_coe_orthBasisFrame u 1
  have hb01 := inner_orthBasisFrame_zero_one u
  have hw0_exp := eq_plane_expansion (norm_eq_of_mem_sphere u) hb0 hb1
    (inner_coe_orthBasisFrame u 0) (inner_coe_orthBasisFrame u 1) hb01 huw0
  have hw1_exp := eq_plane_expansion (norm_eq_of_mem_sphere u) hb0 hb1
    (inner_coe_orthBasisFrame u 0) (inner_coe_orthBasisFrame u 1) hb01 huw1
  obtain ⟨φ, s, hs_sq, hcircle⟩ := exists_rot_angle_basis hb0 hb1 hb01 hw0 hw1 hw01 hw0_exp hw1_exp
  let G : ℝ → ℝ → ℝ≥0∞ := fun α₁ α₂ ↦
    ENNReal.ofReal |Real.sin (α₂ - α₁)| *
      f (circlePairS2 hb0 hb1 hb01 α₁) (circlePairS2 hb0 hb1 hb01 α₂)
  have hc := continuous_circlePairS2 hb0 hb1 hb01
  have hm_pair {a b : ℝ × ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) :
      Measurable fun p : ℝ × ℝ ↦ G (a p) (b p) :=
    (continuous_abs.measurable.comp
      (Real.continuous_sin.measurable.comp (hb.sub ha))).ennreal_ofReal.mul
      (hf.comp ((hc.measurable.comp ha).prodMk (hc.measurable.comp hb)))
  have hG_per1 (α₁ α₂ : ℝ) : G (α₁ + 2 * Real.pi) α₂ = G α₁ α₂ := by
    dsimp only [G]
    rw [show α₂ - (α₁ + 2 * Real.pi) = (α₂ - α₁) - 2 * Real.pi by ring,
      Real.sin_sub_two_pi, circlePairS2_add_two_pi]
  have hG_per2 (α₁ α₂ : ℝ) : G α₁ (α₂ + 2 * Real.pi) = G α₁ α₂ := by
    dsimp only [G]
    rw [show (α₂ + 2 * Real.pi) - α₁ = (α₂ - α₁) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, circlePairS2_add_two_pi]
  have hcongr (θ₁ θ₂ : ℝ) : ENNReal.ofReal |Real.sin (θ₂ - θ₁)| *
        f (circlePairS2 hw0 hw1 hw01 θ₁) (circlePairS2 hw0 hw1 hw01 θ₂) =
      G (φ + s * θ₁) (φ + s * θ₂) := by
    rw [hcircle θ₁, hcircle θ₂]
    dsimp only [G]
    rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by linarith) with hs1 | hs1
    · rw [hs1, one_mul, one_mul, show (φ + θ₂) - (φ + θ₁) = θ₂ - θ₁ by ring]
    · rw [hs1, neg_one_mul, neg_one_mul,
        show (φ + -θ₂) - (φ + -θ₁) = -(θ₂ - θ₁) by ring, Real.sin_neg, abs_neg]
  have hshift_s (h : ℝ → ℝ≥0∞) (hh : ∀ t, h (t + 2 * Real.pi) = h t) :
      ∫⁻ θ in Set.Ioo 0 (2 * Real.pi), h (φ + s * θ) ∂volume =
        ∫⁻ α in Set.Ioo 0 (2 * Real.pi), h α ∂volume := by
    rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by linarith) with hs1 | hs1
    · simp only [hs1, one_mul]; exact lintegral_Ioo_two_pi_add_left hh φ
    · simp only [hs1, neg_one_mul]
      exact (lintegral_Ioo_two_pi_neg (fun t ↦ by rw [← add_assoc]; exact hh (φ + t))).trans
        (lintegral_Ioo_two_pi_add_left hh φ)
  symm
  dsimp only [planePairIntegral]
  simp_rw [hcongr, fun θ₁ ↦ hshift_s (G (φ + s * θ₁)) (hG_per2 (φ + s * θ₁))]
  have hm_swap1 :
      Measurable (Function.uncurry fun θ₁ α₂ ↦ G (φ + s * θ₁) α₂) :=
    hm_pair (measurable_const.add (measurable_const.mul measurable_fst)) measurable_snd
  rw [lintegral_lintegral_swap (ν := volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))
    hm_swap1.aemeasurable]
  simp_rw [fun α₂ ↦ hshift_s (fun t ↦ G t α₂) (fun t ↦ hG_per1 t α₂)]
  exact lintegral_lintegral_swap (f := fun α₂ α₁ ↦ G α₁ α₂)
    (ν := volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))
    (hm_pair measurable_snd measurable_fst).aemeasurable

private lemma stdCirclePair_add_two_pi (θ : ℝ) :
    stdCirclePair (θ + 2 * Real.pi) = stdCirclePair θ :=
  circlePairS2_add_two_pi _ _ _ θ

private lemma equatorVec_eq_circlePairS2 (u : S2) (θ : ℝ) :
    equatorVec u θ = circlePairS2 (norm_coe_orthBasisFrame u 0)
      (norm_coe_orthBasisFrame u 1) (inner_orthBasisFrame_zero_one u) θ :=
  Subtype.ext (coe_equatorVec u θ)

private lemma measurable_pair_kernel {α : Type*} [MeasurableSpace α]
    {f : S2 → S2 → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    {q : α → Matrix.orthogonalGroup (Fin 3) ℝ} (hq : Measurable q)
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x ↦ ENNReal.ofReal |Real.sin (b x - a x)| *
      f (orthAct (q x) (stdCirclePair (a x))) (orthAct (q x) (stdCirclePair (b x))) := by
  have hc : Continuous stdCirclePair :=
    continuous_circlePairS2 (norm_eq_of_mem_sphere (stdBasisS2 0))
      (norm_eq_of_mem_sphere (stdBasisS2 1)) (inner_stdBasisS2 (by decide))
  have h1 : Measurable fun x ↦ ENNReal.ofReal |Real.sin (b x - a x)| :=
    (continuous_abs.measurable.comp
      (Real.continuous_sin.measurable.comp (hb.sub ha))).ennreal_ofReal
  have h2 : Measurable fun x ↦ orthAct (q x) (stdCirclePair (a x)) :=
    continuous_orthAct.measurable.comp (hq.prodMk (hc.measurable.comp ha))
  have h3 : Measurable fun x ↦ orthAct (q x) (stdCirclePair (b x)) :=
    continuous_orthAct.measurable.comp (hq.prodMk (hc.measurable.comp hb))
  exact h1.mul (hf.comp (h2.prodMk h3))

private lemma lintegral_sphere_prod_eq_polar_haar
    {f : S2 → S2 → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ v₁ : S2, ∫⁻ v₂ : S2, f v₁ v₂ ∂(volume : Measure E3).toSphere
        ∂(volume : Measure E3).toSphere =
      ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ α in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin α) *
          ∫⁻ Q : Matrix.orthogonalGroup (Fin 3) ℝ,
            f (orthAct Q (stdBasisS2 0)) (orthAct Q (stdCirclePair α))
              ∂orthogonalHaarProbMeasure 3 ∂volume := by
  have : IsFiniteMeasure ((volume : Measure E3).toSphere) :=
    ⟨by rw [InnerProductGeometry.toSphere_volume_univ_fin3]; exact ENNReal.ofReal_lt_top⟩
  let e₀ := stdBasisS2 0; let e₁ := stdBasisS2 1; let e₂ := stdBasisS2 2
  have he01 : ⟪(e₀ : E3), (e₁ : E3)⟫_ℝ = 0 := inner_stdBasisS2 (by decide)
  have htriple := orthonormal_triple (norm_eq_of_mem_sphere e₀) (norm_eq_of_mem_sphere e₁)
    (norm_eq_of_mem_sphere e₂) he01 (inner_stdBasisS2 (by decide)) (inner_stdBasisS2 (by decide))
  have hg_prod : Measurable fun v₁ : S2 ↦
      ∫⁻ v₂ : S2, f v₁ v₂ ∂(volume : Measure E3).toSphere := hf.lintegral_prod_right'
  rw [lintegral_toSphere_eq_mul_haar e₀ hg_prod]
  have hinner_Q (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
      ∫⁻ v₂ : S2, f (orthAct Q e₀) v₂ ∂(volume : Measure E3).toSphere =
        ∫⁻ θ : Metric.sphere (0 : (ℝ ∙ (e₀ : E3))ᗮ) 1,
          ∫⁻ α in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin α) *
            f (orthAct Q e₀) (orthAct Q (Metric.polarSphere e₀ (θ, α))) ∂volume
              ∂(volume : Measure (ℝ ∙ (e₀ : E3))ᗮ).toSphere := by
    have hm : Measurable fun v₂ : S2 ↦ f (orthAct Q e₀) v₂ :=
      hf.comp (measurable_const.prodMk measurable_id)
    rw [← (measurePreserving_orthAct Q).lintegral_comp hm]
    have hd : 2 ≤ Module.finrank ℝ E3 := by rw [finrank_euclideanSpace_fin]; omega
    simpa [finrank_euclideanSpace_fin] using
      Metric.lintegral_toSphere_eq_lintegral_polar hd e₀
        (hm.comp (measurePreserving_orthAct Q).measurable)
  simp_rw [hinner_Q]
  have hK_meas : Measurable (fun p : Matrix.orthogonalGroup (Fin 3) ℝ ×
        (Metric.sphere (0 : (ℝ ∙ (e₀ : E3))ᗮ) 1 × ℝ) ↦
      ENNReal.ofReal (Real.sin p.2.2) *
        f (orthAct p.1 e₀) (orthAct p.1 (Metric.polarSphere e₀ p.2))) :=
    (Real.continuous_sin.measurable.comp (measurable_snd.comp measurable_snd)).ennreal_ofReal.mul
      (hf.comp ((continuous_orthAct.measurable.comp (measurable_fst.prodMk measurable_const)).prodMk
        (continuous_orthAct.measurable.comp
          (measurable_fst.prodMk
            ((Metric.continuous_polarSphere e₀).measurable.comp measurable_snd)))))
  have : IsFiniteMeasure ((volume : Measure (ℝ ∙ (e₀ : E3))ᗮ).toSphere) :=
    ⟨by rw [toSphere_orthogonal_univ]; exact ENNReal.ofReal_lt_top⟩
  let K1 : Matrix.orthogonalGroup (Fin 3) ℝ → Metric.sphere (0 : (ℝ ∙ (e₀ : E3))ᗮ) 1 → ℝ≥0∞ :=
    fun Q θ ↦ ∫⁻ α in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin α) *
      f (orthAct Q e₀) (orthAct Q (Metric.polarSphere e₀ (θ, α)))
  change ENNReal.ofReal (4 * Real.pi) *
      ∫⁻ Q, ∫⁻ θ, K1 Q θ ∂(volume : Measure (ℝ ∙ (e₀ : E3))ᗮ).toSphere
        ∂orthogonalHaarProbMeasure 3 = _
  have hK1_meas : Measurable (Function.uncurry K1) :=
    (hK_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := K1) hK1_meas.aemeasurable]
  have hθ_indep (θ : Metric.sphere (0 : (ℝ ∙ (e₀ : E3))ᗮ) 1) :
      ∫⁻ Q, ∫⁻ α in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin α) *
        f (orthAct Q e₀) (orthAct Q (Metric.polarSphere e₀ (θ, α))) ∂volume
          ∂orthogonalHaarProbMeasure 3 =
      ∫⁻ α in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin α) *
        ∫⁻ Q, f (orthAct Q e₀) (orthAct Q (stdCirclePair α))
          ∂orthogonalHaarProbMeasure 3 ∂volume := by
    let K2 : Matrix.orthogonalGroup (Fin 3) ℝ → ℝ → ℝ≥0∞ := fun Q α ↦
      ENNReal.ofReal (Real.sin α) * f (orthAct Q e₀) (orthAct Q (Metric.polarSphere e₀ (θ, α)))
    change ∫⁻ Q, ∫⁻ α in Set.Ioo (0 : ℝ) Real.pi, K2 Q α ∂volume ∂orthogonalHaarProbMeasure 3 = _
    rw [lintegral_lintegral_swap (f := K2)
      (hK_meas.comp (measurable_fst.prodMk
        ((measurable_const (a := θ)).prodMk measurable_snd))).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
    have hfα : Measurable fun Q : Matrix.orthogonalGroup (Fin 3) ℝ ↦
        f (orthAct Q e₀) (orthAct Q (Metric.polarSphere e₀ (θ, α))) :=
      hf.comp ((continuous_orthAct.measurable.comp (measurable_id.prodMk measurable_const)).prodMk
        (continuous_orthAct.measurable.comp (measurable_id.prodMk measurable_const)))
    dsimp only [K2]
    rw [lintegral_const_mul _ hfα]
    congr 1
    obtain ⟨R, hR0, hR1, -⟩ :=
      exists_orth_map_triple htriple (orthonormal_triple_of_orth_unit e₀ θ)
    have hRe0 : orthAct R e₀ = e₀ := Subtype.ext (by rw [coe_orthAct]; exact hR0)
    have hRpol : orthAct R (stdCirclePair α) = Metric.polarSphere e₀ (θ, α) := Subtype.ext <| by
      change (orthAct R (stdCirclePair α) : E3) = (Metric.polarSphere e₀ (θ, α) : E3)
      rw [coe_orthAct]
      dsimp only [stdCirclePair, circlePairS2, circlePair]
      rw [map_add, map_smul, map_smul, hR0, hR1, Metric.coe_polarSphere]
    have hcongrQ (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
        f (orthAct Q e₀) (orthAct Q (Metric.polarSphere e₀ (θ, α))) =
          f (orthAct (Q * R) e₀) (orthAct (Q * R) (stdCirclePair α)) := by
      rw [orthAct_mul, orthAct_mul, hRe0, hRpol]
    simp_rw [hcongrQ]
    exact lintegral_mul_right_eq_self (fun Q ↦ f (orthAct Q e₀) (orthAct Q (stdCirclePair α))) R
  dsimp only [K1]
  simp_rw [hθ_indep, lintegral_const, toSphere_orthogonal_univ e₀]
  rw [mul_comm _ (ENNReal.ofReal (2 * Real.pi)), ← mul_assoc]

private lemma lintegral_equator_eq_polar_haar
    {f : S2 → S2 → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    (1 / 2 : ℝ≥0∞) * ∫⁻ u : S2,
        ∫⁻ θ₁ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫⁻ θ₂ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal |Real.sin (θ₂ - θ₁)| *
              f (equatorVec u θ₁) (equatorVec u θ₂) ∂volume ∂volume
                ∂(volume : Measure E3).toSphere =
      ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ α in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin α) *
          ∫⁻ Q : Matrix.orthogonalGroup (Fin 3) ℝ,
            f (orthAct Q (stdBasisS2 0)) (orthAct Q (stdCirclePair α))
              ∂orthogonalHaarProbMeasure 3 ∂volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  let e₀ := stdBasisS2 0; let e₁ := stdBasisS2 1; let e₂ := stdBasisS2 2
  have he01 : ⟪(e₀ : E3), (e₁ : E3)⟫_ℝ = 0 := inner_stdBasisS2 (by decide)
  have he02 : ⟪(e₀ : E3), (e₂ : E3)⟫_ℝ = 0 := inner_stdBasisS2 (by decide)
  have he12 : ⟪(e₁ : E3), (e₂ : E3)⟫_ℝ = 0 := inner_stdBasisS2 (by decide)
  have htriple := orthonormal_triple (norm_eq_of_mem_sphere e₀) (norm_eq_of_mem_sphere e₁)
    (norm_eq_of_mem_sphere e₂) he01 he02 he12
  let g_eq : S2 → ℝ≥0∞ := fun u ↦
    ∫⁻ θ₁ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      ∫⁻ θ₂ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal |Real.sin (θ₂ - θ₁)| * f (equatorVec u θ₁) (equatorVec u θ₂)
  have hg_eq_meas : Measurable g_eq :=
    (((Real.continuous_sin.comp (continuous_snd.sub
        (continuous_snd.comp continuous_fst))).abs.measurable.ennreal_ofReal).mul
      (hf.comp ((equatorVec_measurable.comp measurable_fst).prodMk
        (equatorVec_measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
      ).lintegral_prod_right'.lintegral_prod_right'
  change (1 / 2 : ℝ≥0∞) * ∫⁻ u : S2, g_eq u ∂(volume : Measure E3).toSphere = _
  rw [lintegral_toSphere_eq_mul_haar e₂ hg_eq_meas]
  have hQ01 (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
      ⟪(orthAct Q e₀ : E3), (orthAct Q e₁ : E3)⟫_ℝ = 0 := by
    rw [coe_orthAct, coe_orthAct, LinearIsometryEquiv.inner_map_map]; exact he01
  have hg_plane (u : S2) :
      g_eq u = planePairIntegral f (norm_coe_orthBasisFrame u 0)
        (norm_coe_orthBasisFrame u 1) (inner_orthBasisFrame_zero_one u) := by
    dsimp only [g_eq, planePairIntegral]
    simp_rw [equatorVec_eq_circlePairS2]
  have hgQ (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
      g_eq (orthAct Q e₂) = planePairIntegral f
        (norm_eq_of_mem_sphere (orthAct Q e₀)) (norm_eq_of_mem_sphere (orthAct Q e₁))
        (hQ01 Q) :=
    (hg_plane (orthAct Q e₂)).trans <|
      planePairIntegral_eq_of_orth hf (norm_eq_of_mem_sphere (orthAct Q e₀))
        (norm_eq_of_mem_sphere (orthAct Q e₁)) (hQ01 Q)
        (by rw [coe_orthAct, coe_orthAct, LinearIsometryEquiv.inner_map_map, real_inner_comm]
            exact he02)
        (by rw [coe_orthAct, coe_orthAct, LinearIsometryEquiv.inner_map_map, real_inner_comm]
            exact he12)
  simp_rw [hgQ]
  have hcoe_circle (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (θ : ℝ) :
      circlePairS2 (norm_eq_of_mem_sphere (orthAct Q e₀))
        (norm_eq_of_mem_sphere (orthAct Q e₁)) (hQ01 Q) θ =
      orthAct Q (stdCirclePair θ) := Subtype.ext <| by
    change Real.cos θ • (orthAct Q e₀ : E3) + Real.sin θ • (orthAct Q e₁ : E3) =
      (orthAct Q (stdCirclePair θ) : E3)
    rw [coe_orthAct, coe_orthAct, coe_orthAct]
    dsimp only [stdCirclePair, circlePairS2, circlePair]
    rw [map_add, map_smul, map_smul]
  have hm_swap1 :
      Measurable fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal |Real.sin (p.2 - p.1.2)| *
          f (orthAct p.1.1 (stdCirclePair p.1.2)) (orthAct p.1.1 (stdCirclePair p.2)) :=
    measurable_pair_kernel hf (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst) measurable_snd
  have hinner_swap :
      ∫⁻ Q, planePairIntegral f
          (norm_eq_of_mem_sphere (orthAct Q e₀)) (norm_eq_of_mem_sphere (orthAct Q e₁))
          (hQ01 Q) ∂orthogonalHaarProbMeasure 3 =
        ∫⁻ θ₁ in Set.Ioo 0 (2 * Real.pi), ∫⁻ Q, ∫⁻ θ₂ in Set.Ioo 0 (2 * Real.pi),
          ENNReal.ofReal |Real.sin (θ₂ - θ₁)| *
            f (orthAct Q (stdCirclePair θ₁)) (orthAct Q (stdCirclePair θ₂))
              ∂volume ∂orthogonalHaarProbMeasure 3 ∂volume := by
    simp only [planePairIntegral, hcoe_circle]
    let K1 : Matrix.orthogonalGroup (Fin 3) ℝ → ℝ → ℝ≥0∞ := fun Q θ₁ ↦
      ∫⁻ θ₂ in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal |Real.sin (θ₂ - θ₁)| *
        f (orthAct Q (stdCirclePair θ₁)) (orthAct Q (stdCirclePair θ₂))
    change ∫⁻ Q, ∫⁻ θ₁ in Set.Ioo (0 : ℝ) (2 * Real.pi), K1 Q θ₁ ∂volume
        ∂orthogonalHaarProbMeasure 3 =
      ∫⁻ θ₁ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ Q, K1 Q θ₁ ∂orthogonalHaarProbMeasure 3 ∂volume
    exact lintegral_lintegral_swap (f := K1) hm_swap1.lintegral_prod_right'.aemeasurable
  rw [hinner_swap]
  have hθ1_indep (θ₁ : ℝ) :
      ∫⁻ Q, ∫⁻ θ₂ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal |Real.sin (θ₂ - θ₁)| *
          f (orthAct Q (stdCirclePair θ₁)) (orthAct Q (stdCirclePair θ₂))
            ∂volume ∂orthogonalHaarProbMeasure 3 =
        ∫⁻ β in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal |Real.sin β| *
          ∫⁻ Q, f (orthAct Q e₀) (orthAct Q (stdCirclePair β))
            ∂orthogonalHaarProbMeasure 3 ∂volume := by
    have hQ_rot (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
        ∫⁻ θ₂ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal |Real.sin (θ₂ - θ₁)| *
            f (orthAct Q (stdCirclePair θ₁)) (orthAct Q (stdCirclePair θ₂)) ∂volume =
          ∫⁻ β in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal |Real.sin β| *
            f (orthAct Q (stdCirclePair θ₁)) (orthAct Q (stdCirclePair (θ₁ + β))) ∂volume := by
      let hQ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal |Real.sin (t - θ₁)| *
        f (orthAct Q (stdCirclePair θ₁)) (orthAct Q (stdCirclePair t))
      have hhQ (t : ℝ) : hQ (t + 2 * Real.pi) = hQ t := by
        dsimp only [hQ]
        rw [show (t + 2 * Real.pi) - θ₁ = (t - θ₁) + 2 * Real.pi by ring,
          Real.sin_add_two_pi, stdCirclePair_add_two_pi]
      have hsh := (lintegral_Ioo_two_pi_add_left hhQ θ₁).symm
      dsimp only [hQ] at hsh
      simpa only [add_sub_cancel_left] using hsh
    simp_rw [hQ_rot]
    let hc := continuous_circlePairS2 (norm_eq_of_mem_sphere e₀)
      (norm_eq_of_mem_sphere e₁) he01
    let K2 : Matrix.orthogonalGroup (Fin 3) ℝ → ℝ → ℝ≥0∞ := fun Q β ↦
      ENNReal.ofReal |Real.sin β| *
        f (orthAct Q (stdCirclePair θ₁)) (orthAct Q (stdCirclePair (θ₁ + β)))
    have hm_swap2 : Measurable (Function.uncurry K2) :=
      (continuous_abs.measurable.comp
        (Real.continuous_sin.measurable.comp measurable_snd)).ennreal_ofReal.mul
        (hf.comp ((continuous_orthAct.measurable.comp
            (measurable_fst.prodMk measurable_const)).prodMk
          (continuous_orthAct.measurable.comp
            (measurable_fst.prodMk (hc.measurable.comp (measurable_const.add measurable_snd))))))
    have hswap2 :
        ∫⁻ Q, ∫⁻ β in Set.Ioo 0 (2 * Real.pi), K2 Q β ∂volume ∂orthogonalHaarProbMeasure 3 =
          ∫⁻ β in Set.Ioo 0 (2 * Real.pi), ∫⁻ Q, K2 Q β ∂orthogonalHaarProbMeasure 3 ∂volume :=
      lintegral_lintegral_swap (f := K2) hm_swap2.aemeasurable
    rw [show (∫⁻ Q, ∫⁻ β in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal |Real.sin β| *
          f (orthAct Q (stdCirclePair θ₁)) (orthAct Q (stdCirclePair (θ₁ + β))) ∂volume
          ∂orthogonalHaarProbMeasure 3) =
        ∫⁻ Q, ∫⁻ β in Set.Ioo 0 (2 * Real.pi), K2 Q β ∂volume
          ∂orthogonalHaarProbMeasure 3 from rfl, hswap2]
    refine setLIntegral_congr_fun measurableSet_Ioo fun β _ ↦ ?_
    have hfm : Measurable fun Q : Matrix.orthogonalGroup (Fin 3) ℝ ↦
        f (orthAct Q (stdCirclePair θ₁)) (orthAct Q (stdCirclePair (θ₁ + β))) :=
      hf.comp ((continuous_orthAct.measurable.comp (measurable_id.prodMk measurable_const)).prodMk
        (continuous_orthAct.measurable.comp (measurable_id.prodMk measurable_const)))
    dsimp only [K2]
    rw [lintegral_const_mul _ hfm]
    congr 1
    let u₀ : E3 := Real.cos θ₁ • (e₀ : E3) + Real.sin θ₁ • (e₁ : E3)
    let u₁ : E3 := (-Real.sin θ₁) • (e₀ : E3) + Real.cos θ₁ • (e₁ : E3)
    have h00 : ⟪(e₀ : E3), (e₀ : E3)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    have h11 : ⟪(e₁ : E3), (e₁ : E3)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    have h10 : ⟪(e₁ : E3), (e₀ : E3)⟫_ℝ = 0 := by rw [real_inner_comm]; exact he01
    have hu0 : ‖u₀‖ = 1 := TauCeti.norm_cos_smul_add_sin_smul e₀ e₁ he01 θ₁
    have hu1 : ‖u₁‖ = 1 := by
      have hsq : ‖u₁‖ ^ 2 = 1 := by
        dsimp only [u₁]
        rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, he01,
          mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
          norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, neg_sq]
        exact Real.sin_sq_add_cos_sq θ₁
      nlinarith [norm_nonneg u₁]
    have hu01 : ⟪u₀, u₁⟫_ℝ = 0 := by
      dsimp only [u₀, u₁]
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        h00, h11, he01, h10]
      ring
    have hu02 : ⟪u₀, (e₂ : E3)⟫_ℝ = 0 := by
      dsimp only [u₀]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he02, he12]; ring
    have hu12 : ⟪u₁, (e₂ : E3)⟫_ℝ = 0 := by
      dsimp only [u₁]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he02, he12]; ring
    obtain ⟨R, hR0, hR1, -⟩ := exists_orth_map_triple htriple
      (orthonormal_triple hu0 hu1 (norm_eq_of_mem_sphere e₂) hu01 hu02 hu12)
    have hRu0 : orthAct R e₀ = stdCirclePair θ₁ := Subtype.ext <| by
      rw [coe_orthAct, hR0]; rfl
    have hRu1 : orthAct R (stdCirclePair β) = stdCirclePair (θ₁ + β) := Subtype.ext <| by
      rw [coe_orthAct]
      dsimp only [stdCirclePair, circlePairS2, circlePair]
      rw [map_add, map_smul, map_smul, hR0, hR1]
      dsimp only [u₀, u₁]
      rw [Real.cos_add, Real.sin_add]
      module
    have hcongrQ (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
        f (orthAct Q (stdCirclePair θ₁)) (orthAct Q (stdCirclePair (θ₁ + β))) =
          f (orthAct (Q * R) e₀) (orthAct (Q * R) (stdCirclePair β)) := by
      rw [orthAct_mul, orthAct_mul, hRu0, hRu1]
    simp_rw [hcongrQ]
    exact lintegral_mul_right_eq_self (fun Q ↦ f (orthAct Q e₀) (orthAct Q (stdCirclePair β))) R
  simp_rw [hθ1_indep, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  let H : ℝ → ℝ≥0∞ := fun β ↦ ENNReal.ofReal |Real.sin β| *
    ∫⁻ Q, f (orthAct Q e₀) (orthAct Q (stdCirclePair β)) ∂orthogonalHaarProbMeasure 3
  have hS_orth := orthonormal_triple (norm_eq_of_mem_sphere e₀)
    (show ‖-(e₁ : E3)‖ = 1 by rw [norm_neg, norm_eq_of_mem_sphere]) (norm_eq_of_mem_sphere e₂)
    (by rw [inner_neg_right, he01, neg_zero]) he02 (by rw [inner_neg_left, he12, neg_zero])
  obtain ⟨S, hS0, hS1, -⟩ := exists_orth_map_triple htriple hS_orth
  have hSe0 : orthAct S e₀ = e₀ := Subtype.ext (by rw [coe_orthAct]; exact hS0)
  have hH_symm (α : ℝ) : H (2 * Real.pi - α) = H α := by
    dsimp only [H]; rw [Real.sin_two_pi_sub, abs_neg]; congr 1
    have hSα : orthAct S (stdCirclePair α) = stdCirclePair (2 * Real.pi - α) := Subtype.ext <| by
      rw [coe_orthAct]
      dsimp only [stdCirclePair, circlePairS2, circlePair]
      rw [map_add, map_smul, map_smul, hS0, hS1, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
      module
    have hcongrQ (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
        f (orthAct Q e₀) (orthAct Q (stdCirclePair (2 * Real.pi - α))) =
          f (orthAct (Q * S) e₀) (orthAct (Q * S) (stdCirclePair α)) := by
      rw [orthAct_mul, orthAct_mul, hSe0, hSα]
    simp_rw [hcongrQ]
    exact lintegral_mul_right_eq_self (fun Q ↦ f (orthAct Q e₀) (orthAct Q (stdCirclePair α))) S
  have hsplit : Set.Ioo (0 : ℝ) (2 * Real.pi) =
      Set.Ioo (0 : ℝ) Real.pi ∪ Set.Ico Real.pi (2 * Real.pi) := by
    ext β; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]; constructor <;> intro h
    · rcases lt_or_ge β Real.pi with hlt | hge
      · exact Or.inl ⟨h.1, hlt⟩
      · exact Or.inr ⟨hge, h.2⟩
    · rcases h with h | h
      · exact ⟨h.1, by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith [Real.pi_pos], h.2⟩
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) Real.pi) (Set.Ico Real.pi (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd h2.1 (not_le_of_gt h1.2)
  have hIoo_pi : ∫⁻ β in Set.Ioo (0 : ℝ) (2 * Real.pi), H β ∂volume =
      2 * ∫⁻ α in Set.Ioo (0 : ℝ) Real.pi, H α ∂volume := by
    rw [hsplit, lintegral_union measurableSet_Ico hdisj, lintegral_Ioo_pi_symm H hH_symm, two_mul]
  have hH_pos (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) : H α = ENNReal.ofReal (Real.sin α) *
      ∫⁻ Q, f (orthAct Q e₀) (orthAct Q (stdCirclePair α)) ∂orthogonalHaarProbMeasure 3 := by
    simp only [H, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2)]
  change (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (4 * Real.pi) *
      ((∫⁻ β in Set.Ioo (0 : ℝ) (2 * Real.pi), H β ∂volume) * ENNReal.ofReal (2 * Real.pi))) = _
  rw [mul_comm (∫⁻ β in Set.Ioo (0 : ℝ) (2 * Real.pi), H β ∂volume),
    hIoo_pi, setLIntegral_congr_fun measurableSet_Ioo hH_pos]
  have htwo : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div]; exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  rw [← mul_assoc (ENNReal.ofReal (2 * Real.pi)) 2, mul_comm (ENNReal.ofReal (2 * Real.pi)) 2,
    mul_assoc 2, ← mul_assoc (ENNReal.ofReal (4 * Real.pi)) 2,
    mul_comm (ENNReal.ofReal (4 * Real.pi)) 2, mul_assoc 2,
    ← mul_assoc (1 / 2 : ℝ≥0∞) 2, htwo, one_mul, mul_assoc]

/-- **Spherical pair Jacobian (lower Lebesgue integral).** For every jointly measurable
`f : S2 → S2 → ℝ≥0∞`, integrating over `(v₁, v₂) ∈ S² × S²` with respect to `σ ⊗ σ` equals
`(1 / 2)` times the integral over poles `u ∈ S²` and equatorial angles `θ₁, θ₂ ∈ (0, 2π)` of
`|sin (θ₂ - θ₁)| * f (equatorVec u θ₁) (equatorVec u θ₂)`. -/
theorem lintegral_sphere_prod_eq_lintegral_equator
    {f : S2 → S2 → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ v₁ : S2, ∫⁻ v₂ : S2, f v₁ v₂ ∂(volume : Measure E3).toSphere
        ∂(volume : Measure E3).toSphere =
      (1 / 2 : ℝ≥0∞) * ∫⁻ u : S2,
        ∫⁻ θ₁ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫⁻ θ₂ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal |Real.sin (θ₂ - θ₁)| *
              f (equatorVec u θ₁) (equatorVec u θ₂) ∂volume ∂volume
                ∂(volume : Measure E3).toSphere :=
  (lintegral_sphere_prod_eq_polar_haar hf).trans (lintegral_equator_eq_polar_haar hf).symm

/-- **Spherical pair Jacobian (Bochner integral).** For every `(σ ⊗ σ)`-integrable
`f : S2 → S2 → ℝ`, `(u, θ₁, θ₂) ↦ |sin (θ₂ - θ₁)| * f (equatorVec u θ₁) (equatorVec u θ₂)` is
integrable on `S2 × (0, 2π) × (0, 2π)` and satisfies the spherical pair Jacobian formula. -/
theorem integral_sphere_prod_eq_integral_equator
    {f : S2 → S2 → ℝ}
    (hf : Integrable (Function.uncurry f)
      ((volume : Measure E3).toSphere.prod (volume : Measure E3).toSphere)) :
    Integrable (fun p : S2 × ℝ × ℝ ↦
        |Real.sin (p.2.2 - p.2.1)| * f (equatorVec p.1 p.2.1) (equatorVec p.1 p.2.2))
        ((volume : Measure E3).toSphere.prod
          ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
            (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))))) ∧
      ∫ v₁ : S2, ∫ v₂ : S2, f v₁ v₂ ∂(volume : Measure E3).toSphere
          ∂(volume : Measure E3).toSphere =
        (1 / 2 : ℝ) * ∫ u : S2,
          ∫ θ₁ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∫ θ₂ in Set.Ioo (0 : ℝ) (2 * Real.pi),
              |Real.sin (θ₂ - θ₁)| * f (equatorVec u θ₁) (equatorVec u θ₂)
                ∂volume ∂volume ∂(volume : Measure E3).toSphere := by
  let σ : Measure S2 := (volume : Measure E3).toSphere
  let ν : Measure (S2 × ℝ × ℝ) :=
    σ.prod ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
      (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))))
  let w : S2 × ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal |Real.sin (p.2.2 - p.2.1)|
  let μeq : Measure (S2 × ℝ × ℝ) := ((1 / 2 : ℝ≥0∞) • ν).withDensity w
  let Ψ : S2 × ℝ × ℝ → S2 × S2 := fun p ↦ (equatorVec p.1 p.2.1, equatorVec p.1 p.2.2)
  have hΨ_meas : Measurable Ψ :=
    (equatorVec_measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (equatorVec_measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hw_meas : Measurable w :=
    ((Real.continuous_sin.comp (continuous_snd.sub continuous_fst)).comp
      continuous_snd).abs.measurable.ennreal_ofReal
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have : IsFiniteMeasure σ :=
    ⟨by rw [InnerProductGeometry.toSphere_volume_univ_fin3]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ν := inferInstance
  have hmp : MeasurePreserving Ψ μeq (σ.prod σ) := by
    refine ⟨hΨ_meas, ?_⟩
    ext s hs
    have h1 := lintegral_sphere_prod_eq_lintegral_equator
      (f := fun x y ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) (measurable_one.indicator hs)
    rw [Measure.map_apply hΨ_meas hs, withDensity_apply _ (hΨ_meas hs),
      ← lintegral_indicator (hΨ_meas hs), lintegral_smul_measure, smul_eq_mul,
      ← lintegral_indicator_one hs, lintegral_prod _ (measurable_one.indicator hs).aemeasurable]
    change (1 / 2 : ℝ≥0∞) * ∫⁻ p, (Ψ ⁻¹' s).indicator w p ∂ν =
      ∫⁻ x : S2, ∫⁻ y : S2, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂σ ∂σ
    rw [h1]
    congr 1
    have hm_ind : Measurable fun p : S2 × ℝ × ℝ ↦
        ENNReal.ofReal |Real.sin (p.2.2 - p.2.1)| * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Ψ p) :=
      hw_meas.mul ((measurable_one.indicator hs).comp hΨ_meas)
    have hpre (p : S2 × ℝ × ℝ) : (Ψ ⁻¹' s).indicator w p =
        ENNReal.ofReal |Real.sin (p.2.2 - p.2.1)| * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Ψ p) := by
      by_cases hp : Ψ p ∈ s <;> simp [w, Ψ, hp]
    simp_rw [hpre]
    rw [lintegral_prod _ hm_ind.aemeasurable]
    refine lintegral_congr fun u ↦ ?_
    let hu_fn : ℝ → ℝ → ℝ≥0∞ := fun θ₁ θ₂ ↦
      ENNReal.ofReal |Real.sin (θ₂ - θ₁)| *
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (equatorVec u θ₁, equatorVec u θ₂)
    have hmu : Measurable (Function.uncurry hu_fn) :=
      ((Real.continuous_sin.comp
          (continuous_snd.sub continuous_fst)).abs.measurable.ennreal_ofReal).mul
        ((measurable_one.indicator hs).comp
          (((continuous_equatorVec_right u).comp continuous_fst).prodMk
            ((continuous_equatorVec_right u).comp continuous_snd)).measurable)
    exact lintegral_prod (μ := volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))
      (ν := volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))
      (Function.uncurry hu_fn) hmu.aemeasurable
  have hf' : Integrable (Function.uncurry f) (σ.prod σ) := hf
  have hw_top : ∀ᵐ p ∂((1 / 2 : ℝ≥0∞) • ν), w p < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hint_comp : Integrable (Function.uncurry f ∘ Ψ) μeq :=
    (integrable_map_measure (hmp.map_eq.symm ▸ hf'.aestronglyMeasurable)
      hΨ_meas.aemeasurable).1 (hmp.map_eq.symm ▸ hf')
  have hint_smul : Integrable (fun p : S2 × ℝ × ℝ ↦
      (w p).toReal • Function.uncurry f (Ψ p)) ((1 / 2 : ℝ≥0∞) • ν) :=
    (integrable_withDensity_iff_integrable_smul₀' hw_meas.aemeasurable hw_top).1 hint_comp
  have hint_nu : Integrable (fun p : S2 × ℝ × ℝ ↦
      |Real.sin (p.2.2 - p.2.1)| * f (equatorVec p.1 p.2.1) (equatorVec p.1 p.2.2)) ν := by
    refine ((integrable_smul_measure (by norm_num) (by norm_num)).1 hint_smul).congr
      (ae_of_all _ fun p ↦ ?_)
    simp [w, Ψ, smul_eq_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  refine ⟨hint_nu, ?_⟩
  have heq_int : ∫ v₁ : S2, ∫ v₂ : S2, f v₁ v₂ ∂σ ∂σ =
      ∫ p : S2 × ℝ × ℝ, Function.uncurry f (Ψ p) ∂μeq := by
    change ∫ v₁ : S2, ∫ v₂ : S2, Function.uncurry f (v₁, v₂) ∂σ ∂σ = _
    rw [← integral_prod (Function.uncurry f) hf', ← hmp.map_eq,
      integral_map hΨ_meas.aemeasurable (hmp.map_eq.symm ▸ hf'.aestronglyMeasurable)]
  rw [heq_int, integral_withDensity_eq_integral_toReal_smul₀ hw_meas.aemeasurable hw_top,
    integral_smul_measure, show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num, smul_eq_mul]
  congr 1
  have hcongr : ∫ p : S2 × ℝ × ℝ, (w p).toReal • Function.uncurry f (Ψ p) ∂ν =
      ∫ p : S2 × ℝ × ℝ,
        |Real.sin (p.2.2 - p.2.1)| * f (equatorVec p.1 p.2.1) (equatorVec p.1 p.2.2) ∂ν :=
    integral_congr_ae (ae_of_all _ fun p ↦ by
      simp [w, Ψ, smul_eq_mul, ENNReal.toReal_ofReal (abs_nonneg _)])
  rw [hcongr, integral_prod _ hint_nu]
  refine integral_congr_ae ?_
  filter_upwards [hint_nu.prod_right_ae] with u hu
  exact integral_prod _ hu

/-- Direct spherical-polar evaluation of the absolute inner product kernel on `S² × S²`:
`∫ v₁ : S2, ∫ v₂ : S2, |⟪(v₁ : E3), (v₂ : E3)⟫_ℝ| = 8 * π²`. -/
theorem integral_sphere_prod_abs_inner_eq :
    ∫ v₁ : S2, ∫ v₂ : S2, |⟪(v₁ : E3), (v₂ : E3)⟫_ℝ|
        ∂(volume : Measure E3).toSphere ∂(volume : Measure E3).toSphere =
      8 * Real.pi ^ 2 := by
  have hd : 2 ≤ Module.finrank ℝ E3 := by rw [finrank_euclideanSpace_fin]; omega
  have hcolat : ∫ α in Set.Ioo (0 : ℝ) Real.pi, Real.sin α * |Real.cos α| = 1 := by
    have hsplit : Set.Ioo (0 : ℝ) Real.pi =
        Set.Ioo (0 : ℝ) (Real.pi / 2) ∪ Set.Ico (Real.pi / 2) Real.pi := by
      ext α; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]; constructor <;> intro h
      · rcases lt_or_ge α (Real.pi / 2) with hlt | hge
        · exact Or.inl ⟨h.1, hlt⟩
        · exact Or.inr ⟨hge, h.2⟩
      · rcases h with h | h
        · exact ⟨h.1, by linarith [Real.pi_pos]⟩
        · exact ⟨by linarith [Real.pi_pos], h.2⟩
    have hint_all : IntegrableOn (fun α : ℝ ↦ Real.sin α * |Real.cos α|)
        (Set.Ioo 0 Real.pi) :=
      (Real.continuous_sin.mul Real.continuous_cos.abs).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hl : ∫ α in Set.Ioo (0 : ℝ) (Real.pi / 2), Real.sin α * |Real.cos α| = 1 / 2 := by
      have hcongr : ∫ α in Set.Ioo (0 : ℝ) (Real.pi / 2), Real.sin α * |Real.cos α| =
          ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin α * Real.cos α := by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        refine intervalIntegral.integral_congr fun α hα ↦ ?_
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hα
        rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩)]
      have hder (α : ℝ) : HasDerivAt (fun x ↦ -(1 / 2 : ℝ) * Real.cos x ^ 2)
          (Real.sin α * Real.cos α) α := by
        convert (((Real.hasDerivAt_cos α).pow 2).const_mul (-(1 / 2 : ℝ))) using 1; ring
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ ↦ hder α)
        ((Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _)]
      simp [Real.cos_pi_div_two]
    have hr : ∫ α in Set.Ico (Real.pi / 2) Real.pi, Real.sin α * |Real.cos α| = 1 / 2 := by
      have hcongr : ∫ α in Set.Ico (Real.pi / 2) Real.pi, Real.sin α * |Real.cos α| =
          ∫ α in (Real.pi / 2)..Real.pi, Real.sin α * (-Real.cos α) := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ico.symm, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        refine intervalIntegral.integral_congr fun α hα ↦ ?_
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hα
        rw [abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hα.1
          (by linarith [hα.2, Real.pi_pos]))]
      have hder (α : ℝ) : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * Real.cos x ^ 2)
          (Real.sin α * (-Real.cos α)) α := by
        convert (((Real.hasDerivAt_cos α).pow 2).const_mul (1 / 2 : ℝ)) using 1; ring
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ ↦ hder α)
        ((Real.continuous_sin.mul Real.continuous_cos.neg).intervalIntegrable _ _)]
      simp [Real.cos_pi_div_two]
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) (Real.pi / 2)) (Set.Ico (Real.pi / 2) Real.pi) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd h2.1 (not_le_of_gt h1.2)
    rw [hsplit, setIntegral_union hdisj measurableSet_Ico
      (hint_all.mono_set (Set.Ioo_subset_Ioo_right (by linarith [Real.pi_pos])))
      (hint_all.mono_set (Set.Ico_subset_Ioo_left (by linarith [Real.pi_pos]))), hl, hr]
    norm_num
  have hinner (v₁ : S2) :
      ∫ v₂ : S2, |⟪(v₁ : E3), (v₂ : E3)⟫_ℝ| ∂(volume : Measure E3).toSphere = 2 * Real.pi := by
    have hint : Integrable (fun v₂ : S2 ↦ |⟪(v₁ : E3), (v₂ : E3)⟫_ℝ|)
        (volume : Measure E3).toSphere :=
      ((continuous_const.inner continuous_subtype_val).abs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [Metric.integral_toSphere_eq_integral_polar hd v₁ hint]
    have hθ (θ : Metric.sphere (0 : (ℝ ∙ (v₁ : E3))ᗮ) 1) :
        ∫ α in Set.Ioo (0 : ℝ) Real.pi,
          Real.sin α ^ (Module.finrank ℝ E3 - 2) •
            |⟪(v₁ : E3), (Metric.polarSphere v₁ (θ, α) : E3)⟫_ℝ| = 1 := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun α _ ↦ by
        rw [finrank_euclideanSpace_fin, show (3 : ℕ) - 2 = 1 by rfl, pow_one, smul_eq_mul,
          real_inner_comm, Metric.inner_polarSphere_self]]
      exact hcolat
    simp_rw [hθ, integral_const, smul_eq_mul, mul_one, Measure.real, toSphere_orthogonal_univ v₁,
      ENNReal.toReal_ofReal Real.two_pi_pos.le]
  simp_rw [hinner, integral_const, smul_eq_mul, Measure.real,
    InnerProductGeometry.toSphere_volume_univ_fin3_toReal]
  ring

/-- Equatorial pair-Jacobian evaluation of the absolute inner product kernel on `S² × S²`:
`(1 / 2) * ∫ u, ∫ θ₁ ∈ (0, 2π), ∫ θ₂ ∈ (0, 2π), |sin (θ₂ - θ₁)| * |⟪E(u, θ₁), E(u, θ₂)⟫| = 8 * π²`.
-/
theorem integral_equator_abs_inner_eq :
    (1 / 2 : ℝ) * ∫ u : S2,
        ∫ θ₁ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ θ₂ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            |Real.sin (θ₂ - θ₁)| * |⟪(equatorVec u θ₁ : E3), (equatorVec u θ₂ : E3)⟫_ℝ|
              ∂volume ∂volume ∂(volume : Measure E3).toSphere =
      8 * Real.pi ^ 2 := by
  have hint : Integrable (Function.uncurry fun v₁ v₂ : S2 ↦ |⟪(v₁ : E3), (v₂ : E3)⟫_ℝ|)
      ((volume : Measure E3).toSphere.prod (volume : Measure E3).toSphere) :=
    ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd)).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← (integral_sphere_prod_eq_integral_equator hint).2]
  exact integral_sphere_prod_abs_inner_eq

/-- Concrete benchmark evaluation of `lintegral_sphere_prod_eq_lintegral_equator` on the constant
unit kernel `1`. -/
theorem sphere_pair_jacobian_one_witness :
    ∫⁻ _v₁ : S2, ∫⁻ _v₂ : S2, (1 : ℝ≥0∞) ∂(volume : Measure E3).toSphere
        ∂(volume : Measure E3).toSphere =
      ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal (4 * Real.pi) := by
  simp only [lintegral_const, one_mul]
  rw [InnerProductGeometry.toSphere_volume_univ_fin3]

end Geometry.Sphere

end
