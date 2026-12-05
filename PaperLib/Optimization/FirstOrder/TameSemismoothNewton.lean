module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Basic
public import PaperLib.Optimization.FirstOrder.SemismoothCalculus
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Asymptotics.Defs

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Nonsymmetric Semismooth Newton Methods and Coordinate-Free Definability

Develops finite-dimensional nonsymmetric inexact semismooth Newton convergence (Facchinei–Pang)
together with coordinate-free definability of sets, maps, extended-real functionals, and
set-valued operators in arbitrary o-minimal structures on `ℝ`, accompanied by positive and
sharpness witnesses in Lean with standard axioms.

## Main declarations

- **Nonsymmetric inexact semismooth Newton (Facchinei–Pang)**:
  `Optimization.continuousLinearEquivOfBijective`,
  `Optimization.IsCompactUSCAt.exists_pos_ball_bijective_norm_inv_le`,
  `Optimization.IsCompactUSCAt.exists_pos_ball_isUnit_norm_inv_le`,
  `Optimization.IsSemismoothWrtAt.exists_unique_root_in_ball`,
  `Optimization.IsSemismoothWrtAt.inexact_newton_convergence`,
  `Optimization.IsSemismoothWrtAt.exists_inexact_newton_seq`.
- **Coordinate-free definable sets, maps, and set-valued operators**:
  `Optimization.IsDefinableSet`, `Optimization.IsDefinableMapOn`,
  `Optimization.IsDefinableERealIn`, `Optimization.IsDefinableSetValued`, with basis-invariance,
  Boolean, linear-map, product, projection, topological, composition, sum, and selection rules.
- **Nonsymmetric, semialgebraic, and sharpness witnesses**:
  `Optimization.exists_nonsymmetric_semismooth_newton_witness_finTwo`,
  `Optimization.exists_inexact_newton_operator_norm_residual_failure`,
  `Optimization.exists_singular_jacobian_newton_sublinear_witness`,
  `Optimization.isDefinableSetValued_semialgebraic_witness_finTwo`.
-/

@[expose] public section

open Filter Set Real.OMinimalStructure
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Optimization

/-! ### Section 1: Nonsymmetric Inexact Semismooth Newton Convergence (Facchinei–Pang) -/

section FacchineiPangSSN

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bijective continuous linear map between finite-dimensional real normed spaces induces a
continuous linear equivalence. -/
noncomputable def continuousLinearEquivOfBijective (G : E →L[ℝ] F)
    (hG : Function.Bijective (G : E → F)) : E ≃L[ℝ] F :=
  (LinearEquiv.ofBijective (G : E →ₗ[ℝ] F) hG).toContinuousLinearEquiv

@[simp, grind =]
theorem continuousLinearEquivOfBijective_apply (G : E →L[ℝ] F)
    (hG : Function.Bijective (G : E → F)) (v : E) :
    continuousLinearEquivOfBijective G hG v = G v := rfl

private lemma bijective_and_norm_le_of_nearby (G₀ G : E →L[ℝ] F)
    (hG₀ : Function.Bijective (G₀ : E → F)) {c : ℝ} (hc : 0 < c)
    (hc_le : ∀ v : E, c * ‖v‖ ≤ ‖G₀ v‖) (hdist : ‖G - G₀‖ < c / 2) :
    Function.Bijective (G : E → F) ∧ ∀ v : E, ‖v‖ ≤ (2 / c) * ‖G v‖ := by
  have hlow : ∀ v : E, (c / 2) * ‖v‖ ≤ ‖G v‖ := fun v ↦ by
    have htri : ‖G₀ v‖ ≤ ‖G v‖ + ‖(G - G₀) v‖ := by
      calc ‖G₀ v‖ = ‖G v - (G - G₀) v‖ := by simp [sub_apply]
        _ ≤ ‖G v‖ + ‖(G - G₀) v‖ := norm_sub_le _ _
    have hdiff : ‖(G - G₀) v‖ ≤ (c / 2) * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm (G - G₀) v).trans
        (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg v))
    linarith [hc_le v]
  have hinj : Function.Injective (G : E → F) := fun u v huv ↦ by
    have h0 : G (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hle := hlow (u - v)
    rw [h0, norm_zero] at hle
    have hn0 : ‖u - v‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (u - v)]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 hn0)
  let e₀ := continuousLinearEquivOfBijective G₀ hG₀
  have hinj_comp : Function.Injective (e₀.symm.toLinearMap.comp (G : E →ₗ[ℝ] F)) :=
    e₀.symm.injective.comp hinj
  have hsurj_comp : Function.Surjective (e₀.symm.toLinearMap.comp (G : E →ₗ[ℝ] F)) :=
    LinearMap.injective_iff_surjective.1 hinj_comp
  have hsurj : Function.Surjective (G : E → F) := fun w ↦ by
    obtain ⟨v, hv⟩ := hsurj_comp (e₀.symm w)
    exact ⟨v, e₀.symm.injective (by simpa using hv)⟩
  refine ⟨⟨hinj, hsurj⟩, fun v ↦ ?_⟩
  have h1 := hlow v
  calc ‖v‖ = (2 / c) * ((c / 2) * ‖v‖) := by field_simp [hc.ne']
    _ ≤ (2 / c) * ‖G v‖ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Compact Perturbation Stability of Generalized Jacobians**: if `𝓜` is compact-USC at
`xStar` and every `G ∈ 𝓜 xStar` is bijective, then on a ball `Metric.ball xStar r`, every `𝓜 y`
is nonempty and consists exclusively of bijective operators with uniformly bounded inverses. -/
theorem IsCompactUSCAt.exists_pos_ball_bijective_norm_inv_le {𝓜 : E → Set (E →L[ℝ] F)}
    {xStar : E} (hUSC : IsCompactUSCAt 𝓜 xStar)
    (hbij : ∀ G ∈ 𝓜 xStar, Function.Bijective (G : E → F)) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∀ y ∈ Metric.ball xStar r,
      (𝓜 y).Nonempty ∧ ∀ G ∈ 𝓜 y, Function.Bijective (G : E → F) ∧ ∀ v : E, ‖v‖ ≤ C * ‖G v‖ := by
  classical
  let cOf (G₀ : E →L[ℝ] F) (hG₀ : G₀ ∈ 𝓜 xStar) : ℝ :=
    (‖(continuousLinearEquivOfBijective G₀ (hbij G₀ hG₀) |>.symm : F →L[ℝ] E)‖ + 1)⁻¹
  have hc_pos : ∀ G₀ hG₀, 0 < cOf G₀ hG₀ := fun _ _ ↦ by positivity
  have hc_le : ∀ G₀ hG₀ (v : E), cOf G₀ hG₀ * ‖v‖ ≤ ‖G₀ v‖ := fun G₀ hG₀ v ↦ by
    let e₀ := continuousLinearEquivOfBijective G₀ (hbij G₀ hG₀)
    have hv_eq : e₀.symm (G₀ v) = v := by simpa [e₀] using e₀.symm_apply_apply v
    have hnorm : ‖v‖ ≤ ‖(e₀.symm : F →L[ℝ] E)‖ * ‖G₀ v‖ := by
      conv_lhs => rw [← hv_eq]
      exact (e₀.symm : F →L[ℝ] E).le_opNorm (G₀ v)
    have hle : ‖v‖ ≤ (‖(e₀.symm : F →L[ℝ] E)‖ + 1) * ‖G₀ v‖ :=
      hnorm.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    rw [show cOf G₀ hG₀ = (‖(e₀.symm : F →L[ℝ] E)‖ + 1)⁻¹ from rfl]
    calc (‖(e₀.symm : F →L[ℝ] E)‖ + 1)⁻¹ * ‖v‖
        ≤ (‖(e₀.symm : F →L[ℝ] E)‖ + 1)⁻¹ * ((‖(e₀.symm : F →L[ℝ] E)‖ + 1) * ‖G₀ v‖) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ‖G₀ v‖ := by field_simp [show ‖(e₀.symm : F →L[ℝ] E)‖ + 1 ≠ 0 by positivity]
  have hcov : 𝓜 xStar ⊆ ⋃ p : 𝓜 xStar, Metric.ball p.1 (cOf p.1 p.2 / 4) := fun G₀ hG₀ ↦
    mem_iUnion.2 ⟨⟨G₀, hG₀⟩, Metric.mem_ball_self (by linarith [hc_pos G₀ hG₀])⟩
  obtain ⟨s, hs_cov⟩ := hUSC.isCompact.elim_finite_subcover
    (fun p : 𝓜 xStar ↦ Metric.ball p.1 (cOf p.1 p.2 / 4)) (fun _ ↦ Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    obtain ⟨G₀, hG₀⟩ := hUSC.nonempty
    obtain ⟨p, hp, _⟩ := mem_iUnion₂.1 (hs_cov hG₀)
    exact ⟨p, hp⟩
  let δ : ℝ := s.inf' hs_ne fun p ↦ cOf p.1 p.2 / 4
  have hδ : 0 < δ := (Finset.lt_inf'_iff hs_ne).2 fun p _ ↦ by linarith [hc_pos p.1 p.2]
  let C : ℝ := 2 * s.sup' hs_ne fun p ↦ (cOf p.1 p.2)⁻¹
  have hC : 0 < C := by
    obtain ⟨p₀, hp₀⟩ := hs_ne
    have hp₀_pos : 0 < (cOf p₀.1 p₀.2)⁻¹ := inv_pos.2 (hc_pos p₀.1 p₀.2)
    exact mul_pos two_pos (hp₀_pos.trans_le (Finset.le_sup' (fun p : 𝓜 xStar ↦ (cOf p.1 p.2)⁻¹)
      hp₀))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hUSC.2 δ hδ)
  refine ⟨r, hr, C, hC, fun y hy ↦ ⟨(hball hy).1, fun G hG ↦ ?_⟩⟩
  obtain ⟨G₀, hG₀, hdist⟩ := (hball hy).2 G hG
  obtain ⟨p, hps, hG₀_ball⟩ := mem_iUnion₂.1 (hs_cov hG₀)
  have hδ_le : δ ≤ cOf p.1 p.2 / 4 := Finset.inf'_le (fun q : 𝓜 xStar ↦ cOf q.1 q.2 / 4) hps
  have hnear : ‖G - p.1‖ < cOf p.1 p.2 / 2 := by
    calc ‖G - p.1‖ ≤ ‖G - G₀‖ + ‖G₀ - p.1‖ := norm_sub_le_norm_sub_add_norm_sub G G₀ p.1
      _ < δ + cOf p.1 p.2 / 4 := add_lt_add hdist (by simpa [dist_eq_norm] using hG₀_ball)
      _ ≤ cOf p.1 p.2 / 2 := by linarith
  obtain ⟨hG_bij, hG_inv⟩ := bijective_and_norm_le_of_nearby p.1 G (hbij p.1 p.2)
    (hc_pos p.1 p.2) (hc_le p.1 p.2) hnear
  have hCp : 2 / cOf p.1 p.2 ≤ C := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun q : 𝓜 xStar ↦ (cOf q.1 q.2)⁻¹) hps) (by norm_num)
  exact ⟨hG_bij, fun v ↦ (hG_inv v).trans (mul_le_mul_of_nonneg_right hCp (norm_nonneg _))⟩

/-- Endomorphism specialization of `IsCompactUSCAt.exists_pos_ball_bijective_norm_inv_le`
producing `IsUnit` and inverse operator-norm bounds `‖((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)‖ ≤ C`. -/
theorem IsCompactUSCAt.exists_pos_ball_isUnit_norm_inv_le {𝓜 : E → Set (E →L[ℝ] E)}
    {xStar : E} (hUSC : IsCompactUSCAt 𝓜 xStar)
    (hunit : ∀ G ∈ 𝓜 xStar, IsUnit G) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∀ y ∈ Metric.ball xStar r,
      (𝓜 y).Nonempty ∧ ∀ G ∈ 𝓜 y, ∃ u : (E →L[ℝ] E)ˣ, (u : E →L[ℝ] E) = G ∧
        ‖((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)‖ ≤ C := by
  have hbij : ∀ G ∈ 𝓜 xStar, Function.Bijective (G : E → E) := fun G hG ↦ by
    obtain ⟨u, rfl⟩ := hunit G hG
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) y, ?_⟩⟩
    · have h2 : ((u⁻¹ * u : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) x =
          ((u⁻¹ * u : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) y := by
        change ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) ((u : E →L[ℝ] E) x) =
          ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) ((u : E →L[ℝ] E) y)
        rw [hxy]
      simpa using h2
    · change ((u * u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) y = y
      simp
  obtain ⟨r, hr, C, hC, hball⟩ := hUSC.exists_pos_ball_bijective_norm_inv_le hbij
  refine ⟨r, hr, C, hC, fun y hy ↦ ⟨(hball y hy).1, fun G hG ↦ ?_⟩⟩
  obtain ⟨hG_bij, hG_inv⟩ := (hball y hy).2 G hG
  let e := continuousLinearEquivOfBijective G hG_bij
  let u : (E →L[ℝ] E)ˣ :=
    ⟨G, (e.symm : E →L[ℝ] E), ContinuousLinearMap.ext fun v ↦ e.apply_symm_apply v,
      ContinuousLinearMap.ext fun v ↦ e.symm_apply_apply v⟩
  refine ⟨u, rfl, ContinuousLinearMap.opNorm_le_bound _ hC.le fun w ↦ ?_⟩
  have hspec := hG_inv (e.symm w)
  have happ : G (e.symm w) = w := e.apply_symm_apply w
  rwa [happ] at hspec

/-- Local uniqueness of roots of a semismooth map at a regular root `xStar`. -/
theorem IsSemismoothWrtAt.exists_unique_root_in_ball {l : E → F} {𝓜 : E → Set (E →L[ℝ] F)}
    {xStar : E} (hl : IsSemismoothWrtAt l 𝓜 xStar) (hl0 : l xStar = 0)
    (hbij : ∀ G ∈ 𝓜 xStar, Function.Bijective (G : E → F)) :
    ∃ r > (0 : ℝ), ∀ y ∈ Metric.ball xStar r, l y = 0 → y = xStar := by
  obtain ⟨r₁, hr₁, C, hC, hball₁⟩ :=
    hl.2.1.exists_pos_ball_bijective_norm_inv_le hbij
  have hε : 0 < (2 * C)⁻¹ := by positivity
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 (hl.2.2.2 (2 * C)⁻¹ hε)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy hly ↦ ?_⟩
  have hy₁ : y ∈ Metric.ball xStar r₁ := Metric.ball_subset_ball (min_le_left _ _) hy
  obtain ⟨G, hG⟩ := (hball₁ y hy₁).1
  have hG_inv := ((hball₁ y hy₁).2 G hG).2
  have hh : y - xStar ∈ Metric.ball (0 : E) r₂ := by
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    exact (Metric.mem_ball.1 hy).trans_le (min_le_right _ _)
  have hss := hball₂ hh G (by rwa [add_sub_cancel])
  rw [add_sub_cancel, hl0, hly, sub_zero, zero_sub, norm_neg] at hss
  have hnorm : ‖y - xStar‖ ≤ C * ((2 * C)⁻¹ * ‖y - xStar‖) :=
    (hG_inv (y - xStar)).trans (mul_le_mul_of_nonneg_left hss hC.le)
  have hhalf : C * (2 * C)⁻¹ = 1 / 2 := by field_simp [hC.ne']
  rw [← mul_assoc, hhalf] at hnorm
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _)))

omit [FiniteDimensional ℝ E] in
private lemma ssn_step_bound {l : E → F} {𝓜 : E → Set (E →L[ℝ] F)} {xStar : E}
    {K : ℝ≥0} {U : Set E} {C r₁ r₂ r₃ : ℝ} (hl0 : l xStar = 0)
    (hLip : LipschitzOnWith K l U) (hU : Metric.ball xStar r₁ ⊆ U)
    (hinv : ∀ y ∈ Metric.ball xStar r₂,
      (𝓜 y).Nonempty ∧ ∀ G ∈ 𝓜 y, Function.Bijective (G : E → F) ∧ ∀ v : E, ‖v‖ ≤ C * ‖G v‖)
    (hC : 0 < C) {ε : ℝ}
    (hss : ∀ h ∈ Metric.ball (0 : E) r₃, ∀ G ∈ 𝓜 (xStar + h),
      ‖l (xStar + h) - l xStar - G h‖ ≤ ε * ‖h‖)
    {y z : E} {G₀ : E →L[ℝ] F} {η₀ : ℝ}
    (hy : y ∈ Metric.ball xStar (min r₁ (min r₂ r₃))) (hG₀ : G₀ ∈ 𝓜 y)
    (hres : ‖l y + G₀ (z - y)‖ ≤ η₀ * ‖l y‖) :
    ‖z - xStar‖ ≤ C * (ε + max η₀ 0 * K) * ‖y - xStar‖ := by
  have hy₁ : y ∈ U := hU (Metric.ball_subset_ball (min_le_left _ _) hy)
  have hr₁ : 0 < r₁ :=
    (lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hy)).trans_le (min_le_left _ _)
  have hx₁ : xStar ∈ U := hU (Metric.mem_ball_self hr₁)
  have hy₂ : y ∈ Metric.ball xStar r₂ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy
  have hh₃ : y - xStar ∈ Metric.ball (0 : E) r₃ := by
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    exact (Metric.mem_ball.1 hy).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hG₀_inv := ((hinv y hy₂).2 G₀ hG₀).2
  have hid : G₀ (z - xStar) = -(l y - l xStar - G₀ (y - xStar)) + (l y + G₀ (z - y)) := by
    rw [hl0, sub_zero, map_sub, map_sub, map_sub]; abel
  have hly_le : ‖l y‖ ≤ K * ‖y - xStar‖ := by
    simpa [hl0, dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.1 hLip) y hy₁ xStar hx₁
  have hres' : ‖l y + G₀ (z - y)‖ ≤ max η₀ 0 * (K * ‖y - xStar‖) :=
    hres.trans (mul_le_mul (le_max_left η₀ 0) hly_le (norm_nonneg _) (le_max_right η₀ 0))
  have hss_y := hss (y - xStar) hh₃ G₀ (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at hss_y
  have hG_le : ‖G₀ (z - xStar)‖ ≤ (ε + max η₀ 0 * K) * ‖y - xStar‖ := by
    rw [hid]
    calc ‖-(l y - l xStar - G₀ (y - xStar)) + (l y + G₀ (z - y))‖
        ≤ ‖l y - l xStar - G₀ (y - xStar)‖ + ‖l y + G₀ (z - y)‖ := by
          simpa only [norm_neg] using norm_add_le (-(l y - l xStar - G₀ (y - xStar))) _
      _ ≤ ε * ‖y - xStar‖ + max η₀ 0 * (K * ‖y - xStar‖) := add_le_add hss_y hres'
      _ = (ε + max η₀ 0 * K) * ‖y - xStar‖ := by ring
  calc ‖z - xStar‖ ≤ C * ‖G₀ (z - xStar)‖ := hG₀_inv (z - xStar)
    _ ≤ C * ((ε + max η₀ 0 * K) * ‖y - xStar‖) := mul_le_mul_of_nonneg_left hG_le hC.le
    _ = C * (ε + max η₀ 0 * K) * ‖y - xStar‖ := by ring

private lemma ssn_coef_le {C K q η₀ : ℝ} (hC : 0 < C) (hK : 0 ≤ K) (hq : 0 < q)
    (hη : max η₀ 0 ≤ q / (2 * C * (K + 1))) :
    C * (q / (2 * C) + max η₀ 0 * K) ≤ q := by
  have h1 : max η₀ 0 * K ≤ q / (2 * C) := by
    calc max η₀ 0 * K ≤ q / (2 * C * (K + 1)) * K := mul_le_mul_of_nonneg_right hη hK
      _ = q / (2 * C) * (K / (K + 1)) := by
          rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
      _ ≤ q / (2 * C) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
      _ = q / (2 * C) := mul_one _
  calc C * (q / (2 * C) + max η₀ 0 * K) ≤ C * (q / (2 * C) + q / (2 * C)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ = q := by field_simp [hC.ne']; ring

/-- **Facchinei–Pang Inexact Semismooth Newton Convergence Theorem (Theorem 7.5.5)**:
for a map `l : E → F` semismooth at a root `xStar` wrt `𝓜` such that every `G ∈ 𝓜 xStar` is
bijective, and any target contraction factor `q ∈ Set.Ioo 0 1`, there exist a residual threshold
`ηBar > 0` and radius `r > 0` such that any sequence satisfying `x 0 ∈ Metric.ball xStar r`,
`η k ≤ ηBar`, `G k ∈ 𝓜 (x k)`, and `‖l (x k) + G k (x (k + 1) - x k)‖ ≤ η k * ‖l (x k)‖` stays
in `Metric.ball xStar r`, converges Q-linearly (`‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖`), and
converges Q-superlinearly whenever `η k → 0`. -/
theorem IsSemismoothWrtAt.inexact_newton_convergence {l : E → F} {𝓜 : E → Set (E →L[ℝ] F)}
    {xStar : E} (hl : IsSemismoothWrtAt l 𝓜 xStar) (hl0 : l xStar = 0)
    (hbij : ∀ G ∈ 𝓜 xStar, Function.Bijective (G : E → F))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ ηBar > (0 : ℝ), ∃ r > (0 : ℝ),
      (∀ y ∈ Metric.ball xStar r, (𝓜 y).Nonempty ∧
        ∀ G ∈ 𝓜 y, Function.Bijective (G : E → F)) ∧
      ∀ {x : ℕ → E} {G : ℕ → E →L[ℝ] F} {η : ℕ → ℝ},
        x 0 ∈ Metric.ball xStar r → (∀ k, η k ≤ ηBar) → (∀ k, G k ∈ 𝓜 (x k)) →
        (∀ k, ‖l (x k) + G k (x (k + 1) - x k)‖ ≤ η k * ‖l (x k)‖) →
        (∀ k, x k ∈ Metric.ball xStar r) ∧
        (∀ k, ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖) ∧
        Tendsto x atTop (𝓝 xStar) ∧
        (Tendsto η atTop (𝓝 0) →
          (fun k ↦ ‖x (k + 1) - xStar‖) =o[atTop] (fun k ↦ ‖x k - xStar‖)) := by
  obtain ⟨K, U, hU, hLip⟩ := hl.1
  obtain ⟨r₁, hr₁, hball_lip⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r₂, hr₂, C, hC, hball_inv⟩ :=
    hl.2.1.exists_pos_ball_bijective_norm_inv_le hbij
  let ηBar : ℝ := q / (2 * C * ((K : ℝ) + 1))
  have hηBar : 0 < ηBar := div_pos hq0 (by positivity)
  have hε₀ : 0 < q / (2 * C) := div_pos hq0 (by positivity)
  obtain ⟨r₃, hr₃, hball_ss⟩ := Metric.mem_nhds_iff.1 (hl.2.2.2 (q / (2 * C)) hε₀)
  let r : ℝ := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  refine ⟨ηBar, hηBar, r, hr, fun y hy ↦ ?_, fun {x G η} hx0 hη_le hG_mem hres ↦ ?_⟩
  · have hy₂ : y ∈ Metric.ball xStar r₂ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy
    exact ⟨(hball_inv y hy₂).1, fun G hG ↦ ((hball_inv y hy₂).2 G hG).1⟩
  · have hstep : ∀ k, x k ∈ Metric.ball xStar r →
        ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖ := fun k hxk ↦ by
      have h1 := ssn_step_bound hl0 hLip hball_lip hball_inv hC hball_ss hxk (hG_mem k) (hres k)
      have h2 := ssn_coef_le (C := C) (K := (K : ℝ)) (q := q) (η₀ := η k) hC K.coe_nonneg hq0
        (max_le (hη_le k) hηBar.le)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hboth : ∀ k, x k ∈ Metric.ball xStar r ∧ ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖ := by
      intro k
      induction k with
      | zero => exact ⟨hx0, hstep 0 hx0⟩
      | succ k ih =>
        have hxk : x (k + 1) ∈ Metric.ball xStar r := by
          rw [Metric.mem_ball, dist_eq_norm]
          calc ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖ := ih.2
            _ ≤ 1 * ‖x k - xStar‖ := mul_le_mul_of_nonneg_right hq1.le (norm_nonneg _)
            _ = ‖x k - xStar‖ := one_mul _
            _ < r := by simpa [Metric.mem_ball, dist_eq_norm] using ih.1
        exact ⟨hxk, hstep (k + 1) hxk⟩
    have hpow : ∀ k, ‖x k - xStar‖ ≤ q ^ k * ‖x 0 - xStar‖ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        calc ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖ := (hboth k).2
          _ ≤ q * (q ^ k * ‖x 0 - xStar‖) := mul_le_mul_of_nonneg_left ih hq0.le
          _ = q ^ (k + 1) * ‖x 0 - xStar‖ := by rw [pow_succ']; ring
    have hlim : Tendsto x atTop (𝓝 xStar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hpow
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const _)
    refine ⟨fun k ↦ (hboth k).1, fun k ↦ (hboth k).2, hlim, fun hη0 ↦ ?_⟩
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hεc : 0 < c / (2 * C) := div_pos hc (by positivity)
    obtain ⟨rc, hrc, hball_c⟩ := Metric.mem_nhds_iff.1 (hl.2.2.2 (c / (2 * C)) hεc)
    have h_small : ∀ᶠ k in atTop, ‖x k - xStar‖ < min r rc :=
      (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually (Iio_mem_nhds (lt_min hr hrc))
    have hη_small : ∀ᶠ k in atTop, max (η k) 0 ≤ c / (2 * C * ((K : ℝ) + 1)) := by
      have hpos_th : 0 < c / (2 * C * ((K : ℝ) + 1)) := div_pos hc (by positivity)
      exact (hη0.eventually (Iic_mem_nhds hpos_th)).mono fun k hk ↦ max_le hk hpos_th.le
    filter_upwards [h_small, hη_small] with k hk_rad hk_η
    have hxk_rc : x k ∈ Metric.ball xStar (min r₁ (min r₂ rc)) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hk_r : ‖x k - xStar‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using (hboth k).1
      exact lt_min (hk_r.trans_le (min_le_left _ _))
        (lt_min (hk_r.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
          (hk_rad.trans_le (min_le_right _ _)))
    have h1 := ssn_step_bound hl0 hLip hball_lip hball_inv hC hball_c hxk_rc (hG_mem k) (hres k)
    have h2 := ssn_coef_le (C := C) (K := (K : ℝ)) (q := c) (η₀ := η k) hC K.coe_nonneg hc hk_η
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

/-- Existence of Newton iterates inside the Facchinei–Pang convergence neighborhood: for any
`x₀ ∈ Metric.ball xStar r` and `0 ≤ η k ≤ ηBar`, there exists a sequence `(x, G)` satisfying
`x 0 = x₀`, `G k ∈ 𝓜 (x k)`, `‖l (x k) + G k (x (k + 1) - x k)‖ ≤ η k * ‖l (x k)‖`, staying in
`Metric.ball xStar r`, and converging Q-linearly to `xStar`. -/
theorem IsSemismoothWrtAt.exists_inexact_newton_seq {l : E → F} {𝓜 : E → Set (E →L[ℝ] F)}
    {xStar : E} (hl : IsSemismoothWrtAt l 𝓜 xStar) (hl0 : l xStar = 0)
    (hbij : ∀ G ∈ 𝓜 xStar, Function.Bijective (G : E → F))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ ηBar > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ {x₀ : E} {η : ℕ → ℝ}, x₀ ∈ Metric.ball xStar r → (∀ k, 0 ≤ η k) → (∀ k, η k ≤ ηBar) →
        ∃ (x : ℕ → E) (G : ℕ → E →L[ℝ] F),
          x 0 = x₀ ∧ (∀ k, G k ∈ 𝓜 (x k)) ∧
          (∀ k, ‖l (x k) + G k (x (k + 1) - x k)‖ ≤ η k * ‖l (x k)‖) ∧
          (∀ k, x k ∈ Metric.ball xStar r) ∧
          (∀ k, ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖) ∧
          Tendsto x atTop (𝓝 xStar) := by
  classical
  obtain ⟨K, U, hU, hLip⟩ := hl.1
  obtain ⟨r₁, hr₁, hball_lip⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r₂, hr₂, C, hC, hball_inv⟩ :=
    hl.2.1.exists_pos_ball_bijective_norm_inv_le hbij
  let ηBar : ℝ := q / (2 * C * ((K : ℝ) + 1))
  have hηBar : 0 < ηBar := div_pos hq0 (by positivity)
  have hε₀ : 0 < q / (2 * C) := div_pos hq0 (by positivity)
  obtain ⟨r₃, hr₃, hball_ss⟩ := Metric.mem_nhds_iff.1 (hl.2.2.2 (q / (2 * C)) hε₀)
  let r : ℝ := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  refine ⟨ηBar, hηBar, r, hr, fun {x₀ η} hx0 hη0 hη_le ↦ ?_⟩
  let step : E → E := fun y ↦
    if hy : y ∈ Metric.ball xStar r then
      let hy₂ : y ∈ Metric.ball xStar r₂ :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy
      let Gk := (hball_inv y hy₂).1.some
      let hGk := ((hball_inv y hy₂).2 Gk (hball_inv y hy₂).1.some_mem).1
      y + (continuousLinearEquivOfBijective Gk hGk).symm (-l y)
    else xStar
  let x : ℕ → E := Nat.rec x₀ fun _ y ↦ step y
  have hx_mem : ∀ k, x k ∈ Metric.ball xStar r := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k ih =>
      have hy₂ : x k ∈ Metric.ball xStar r₂ :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) ih
      set Gk := (hball_inv (x k) hy₂).1.some
      have hGk_mem : Gk ∈ 𝓜 (x k) := (hball_inv (x k) hy₂).1.some_mem
      have hGk_bij := ((hball_inv (x k) hy₂).2 Gk hGk_mem).1
      have hx1 : x (k + 1) =
          x k + (continuousLinearEquivOfBijective Gk hGk_bij).symm (-l (x k)) := by
        change step (x k) = _
        dsimp only [step]
        rw [dite_eq_left ih]
      have hzero : ‖l (x k) + Gk (x (k + 1) - x k)‖ ≤ 0 * ‖l (x k)‖ := by
        rw [hx1, add_sub_cancel_left]
        have happ : Gk ((continuousLinearEquivOfBijective Gk hGk_bij).symm (-l (x k))) =
            -l (x k) :=
          (continuousLinearEquivOfBijective Gk hGk_bij).apply_symm_apply (-l (x k))
        rw [happ, add_neg_cancel, norm_zero, zero_mul]
      have h1 := ssn_step_bound hl0 hLip hball_lip hball_inv hC hball_ss ih hGk_mem hzero
      have h2 := ssn_coef_le (C := C) (K := (K : ℝ)) (q := q) (η₀ := 0) hC K.coe_nonneg hq0
        (by rw [max_self]; exact hηBar.le)
      have hcontr : ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖ :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖ := hcontr
        _ ≤ 1 * ‖x k - xStar‖ := mul_le_mul_of_nonneg_right hq1.le (norm_nonneg _)
        _ = ‖x k - xStar‖ := one_mul _
        _ < r := by simpa [Metric.mem_ball, dist_eq_norm] using ih
  have hy₂ : ∀ k, x k ∈ Metric.ball xStar r₂ := fun k ↦
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (hx_mem k)
  let G : ℕ → E →L[ℝ] F := fun k ↦ (hball_inv (x k) (hy₂ k)).1.some
  have hG_mem : ∀ k, G k ∈ 𝓜 (x k) := fun k ↦ (hball_inv (x k) (hy₂ k)).1.some_mem
  have hres : ∀ k, ‖l (x k) + G k (x (k + 1) - x k)‖ ≤ η k * ‖l (x k)‖ := fun k ↦ by
    have hx1 : x (k + 1) = x k +
        (continuousLinearEquivOfBijective (G k)
          ((hball_inv (x k) (hy₂ k)).2 (G k) (hG_mem k)).1).symm (-l (x k)) := by
      change step (x k) = _
      dsimp only [step]
      rw [dite_eq_left (hx_mem k)]
    have happ : G k ((continuousLinearEquivOfBijective (G k)
        ((hball_inv (x k) (hy₂ k)).2 (G k) (hG_mem k)).1).symm (-l (x k))) = -l (x k) :=
      (continuousLinearEquivOfBijective (G k)
        ((hball_inv (x k) (hy₂ k)).2 (G k) (hG_mem k)).1).apply_symm_apply (-l (x k))
    rw [hx1, add_sub_cancel_left, happ, add_neg_cancel, norm_zero]
    exact mul_nonneg (hη0 k) (norm_nonneg _)
  have hstep : ∀ k, ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖ := fun k ↦ by
    have h1 := ssn_step_bound hl0 hLip hball_lip hball_inv hC hball_ss (hx_mem k) (hG_mem k)
      (hres k)
    have h2 := ssn_coef_le (C := C) (K := (K : ℝ)) (q := q) (η₀ := η k) hC K.coe_nonneg hq0
      (max_le (hη_le k) hηBar.le)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hpow : ∀ k, ‖x k - xStar‖ ≤ q ^ k * ‖x 0 - xStar‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖ := hstep k
        _ ≤ q * (q ^ k * ‖x 0 - xStar‖) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = q ^ (k + 1) * ‖x 0 - xStar‖ := by rw [pow_succ']; ring
  have hlim : Tendsto x atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hpow
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const _)
  exact ⟨x, G, rfl, hG_mem, hres, hx_mem, hstep, hlim⟩

end FacchineiPangSSN

/-! ### Section 2: Coordinate-Free Definability in O-Minimal Structures -/

section CoordinateFreeDefinability

private lemma isDefinableMap_of_linearMap {D : Real.OMinimalStructure} {m n : ℕ}
    {U : Set (Fin m → ℝ)} (hU : D.IsDefinable U) (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    D.IsDefinableMap U L := by
  refine ⟨hU, fun i ↦ (IsDefinableFun.of_mvPolynomial D hU
    (∑ j : Fin m, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j)).congr fun x _ ↦ ?_⟩
  have hx : x = ∑ j : Fin m, x j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  conv_rhs => rw [hx, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma isDefinable_preimage_linearMap {D : Real.OMinimalStructure} {m n : ℕ}
    {A : Set (Fin n → ℝ)} (hA : D.IsDefinable A) (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    D.IsDefinable (L ⁻¹' A) :=
  (hA.preimage_map (isDefinableMap_of_linearMap (IsDefinable.univ D m) L)).of_eq (by ext; simp)

private noncomputable def finCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E :=
  (Module.finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv

private noncomputable def appendCLE {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n m : ℕ} (e₁ : (Fin n → ℝ) ≃L[ℝ] E) (e₂ : (Fin m → ℝ) ≃L[ℝ] F) :
    (Fin (n + m) → ℝ) ≃L[ℝ] E × F :=
  ({ toFun := fun z ↦ (e₁ (splitLeft z), e₂ (splitRight z))
     invFun := fun p ↦ Fin.append (e₁.symm p.1) (e₂.symm p.2)
     map_add' := fun z w ↦ Prod.ext (e₁.map_add _ _) (e₂.map_add _ _)
     map_smul' := fun c z ↦ Prod.ext (e₁.map_smul _ _) (e₂.map_smul _ _)
     left_inv := fun z ↦ by
       simp [e₁.symm_apply_apply, e₂.symm_apply_apply, append_splitLeft_splitRight]
     right_inv := fun p ↦ by
       simp [splitLeft_append, splitRight_append, e₁.apply_symm_apply, e₂.apply_symm_apply] } :
    (Fin (n + m) → ℝ) ≃ₗ[ℝ] E × F).toContinuousLinearEquiv

@[simp]
private lemma appendCLE_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n m : ℕ} (e₁ : (Fin n → ℝ) ≃L[ℝ] E) (e₂ : (Fin m → ℝ) ≃L[ℝ] F) (z : Fin (n + m) → ℝ) :
    appendCLE e₁ e₂ z = (e₁ (splitLeft z), e₂ (splitRight z)) := rfl

section CoordinateFreeSets

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Coordinate-free definability of a subset `S : Set E` of a finite-dimensional real normed space
`E` in an o-minimal structure `D : Real.OMinimalStructure`. -/
def IsDefinableSet (D : Real.OMinimalStructure) (S : Set E) : Prop :=
  ∃ (n : ℕ) (e : (Fin n → ℝ) ≃L[ℝ] E), D.IsDefinable (e ⁻¹' S)

/-- Definitional equality for `Optimization.IsDefinableSet`. -/
theorem isDefinableSet_def (D : Real.OMinimalStructure) (S : Set E) :
    IsDefinableSet D S = ∃ (n : ℕ) (e : (Fin n → ℝ) ≃L[ℝ] E), D.IsDefinable (e ⁻¹' S) := rfl

/-- Characterization of `Optimization.IsDefinableSet`. -/
@[grind =]
theorem isDefinableSet_iff {D : Real.OMinimalStructure} {S : Set E} :
    IsDefinableSet D S ↔ ∃ (n : ℕ) (e : (Fin n → ℝ) ≃L[ℝ] E), D.IsDefinable (e ⁻¹' S) :=
  Iff.rfl

/-- Basis invariance of `Optimization.IsDefinableSet`: if `S` is `D`-definable in one coordinate
system, it is `D`-definable in every continuous linear identification `(Fin n → ℝ) ≃L[ℝ] E`. -/
theorem isDefinableSet_iff_forall [FiniteDimensional ℝ E] {D : Real.OMinimalStructure}
    {S : Set E} :
    IsDefinableSet D S ↔ ∀ (n : ℕ) (e : (Fin n → ℝ) ≃L[ℝ] E), D.IsDefinable (e ⁻¹' S) := by
  refine ⟨fun ⟨m, e₁, h₁⟩ n e₂ ↦ ?_, fun h ↦ ⟨Module.finrank ℝ E, finCLE E, h _ (finCLE E)⟩⟩
  have hpre : e₂ ⁻¹' S = (e₁.symm.toLinearMap.comp e₂.toLinearMap) ⁻¹' (e₁ ⁻¹' S) := by
    ext x; simp
  rw [hpre]
  exact isDefinable_preimage_linearMap h₁ _

/-- On `Fin n → ℝ`, `Optimization.IsDefinableSet` agrees with `D.IsDefinable`. -/
@[simp, grind =]
theorem isDefinableSet_pi_iff {D : Real.OMinimalStructure} {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsDefinableSet D S ↔ D.IsDefinable S :=
  ⟨fun h ↦ by simpa using isDefinableSet_iff_forall.1 h n (ContinuousLinearEquiv.refl ℝ _),
    fun h ↦ ⟨n, ContinuousLinearEquiv.refl ℝ _, by simpa using h⟩⟩

/-- On `EuclideanSpace ℝ (Fin n)`, `Optimization.IsDefinableSet` coincides with `D.IsDefinable`
under `EuclideanSpace.equiv (Fin n) ℝ`. -/
theorem isDefinableSet_euclideanSpace_iff {D : Real.OMinimalStructure} {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsDefinableSet D S ↔ D.IsDefinable ((EuclideanSpace.equiv (Fin n) ℝ).symm ⁻¹' S) :=
  ⟨fun h ↦ isDefinableSet_iff_forall.1 h n (EuclideanSpace.equiv (Fin n) ℝ).symm,
    fun h ↦ ⟨n, (EuclideanSpace.equiv (Fin n) ℝ).symm, h⟩⟩

/-- On `ℝ`, `Optimization.IsDefinableSet` coincides with `D.IsDefinable` via `Fin 1 → ℝ`. -/
theorem isDefinableSet_real_iff {D : Real.OMinimalStructure} {S : Set ℝ} :
    IsDefinableSet D S ↔ D.IsDefinable {u : Fin 1 → ℝ | u 0 ∈ S} :=
  ⟨fun h ↦ isDefinableSet_iff_forall.1 h 1 (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ),
    fun h ↦ ⟨1, ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ, h⟩⟩

namespace IsDefinableSet

variable {D : Real.OMinimalStructure}

theorem of_eq {S T : Set E} (hS : IsDefinableSet D S) (h : S = T) : IsDefinableSet D T := h ▸ hS

theorem empty (D : Real.OMinimalStructure) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] : IsDefinableSet D (∅ : Set X) :=
  ⟨Module.finrank ℝ X, finCLE X, by simpa using IsDefinable.empty D _⟩

theorem univ (D : Real.OMinimalStructure) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] : IsDefinableSet D (Set.univ : Set X) :=
  ⟨Module.finrank ℝ X, finCLE X, by simpa using IsDefinable.univ D _⟩

theorem compl {S : Set E} (hS : IsDefinableSet D S) : IsDefinableSet D Sᶜ :=
  let ⟨n, e, h⟩ := hS; ⟨n, e, by simpa using h.compl⟩

theorem union [FiniteDimensional ℝ E] {S T : Set E}
    (hS : IsDefinableSet D S) (hT : IsDefinableSet D T) :
    IsDefinableSet D (S ∪ T) := by
  refine ⟨Module.finrank ℝ E, finCLE E, ?_⟩
  simpa using (isDefinableSet_iff_forall.1 hS _ (finCLE E)).union
    (isDefinableSet_iff_forall.1 hT _ (finCLE E))

theorem inter [FiniteDimensional ℝ E] {S T : Set E}
    (hS : IsDefinableSet D S) (hT : IsDefinableSet D T) :
    IsDefinableSet D (S ∩ T) := by
  refine ⟨Module.finrank ℝ E, finCLE E, ?_⟩
  simpa using (isDefinableSet_iff_forall.1 hS _ (finCLE E)).inter
    (isDefinableSet_iff_forall.1 hT _ (finCLE E))

theorem sdiff [FiniteDimensional ℝ E] {S T : Set E}
    (hS : IsDefinableSet D S) (hT : IsDefinableSet D T) :
    IsDefinableSet D (S \ T) := by
  refine ⟨Module.finrank ℝ E, finCLE E, ?_⟩
  simpa using (isDefinableSet_iff_forall.1 hS _ (finCLE E)).sdiff
    (isDefinableSet_iff_forall.1 hT _ (finCLE E))

theorem iInter_fin [FiniteDimensional ℝ E] {k : ℕ} {S : Fin k → Set E}
    (hS : ∀ i, IsDefinableSet D (S i)) :
    IsDefinableSet D (⋂ i, S i) := by
  induction k with
  | zero => simpa using univ D E
  | succ k ih =>
    exact ((hS 0).inter (ih fun i ↦ hS i.succ)).of_eq (by
      ext x; simpa [mem_inter_iff, mem_iInter] using (@Fin.forall_fin_succ k (x ∈ S ·)).symm)

theorem iUnion_fin [FiniteDimensional ℝ E] {k : ℕ} {S : Fin k → Set E}
    (hS : ∀ i, IsDefinableSet D (S i)) :
    IsDefinableSet D (⋃ i, S i) :=
  (iInter_fin (fun i ↦ (hS i).compl)).compl.of_eq (by ext x; simp)

theorem preimage_linearMap [FiniteDimensional ℝ E] {S : Set F}
    (hS : IsDefinableSet D S) (L : E →ₗ[ℝ] F) :
    IsDefinableSet D (L ⁻¹' S) := by
  obtain ⟨m, eF, hF⟩ := hS
  let eE := finCLE E
  refine ⟨Module.finrank ℝ E, eE, ?_⟩
  have hpre : eE ⁻¹' (L ⁻¹' S) = (eF.symm.toLinearMap.comp (L.comp eE.toLinearMap)) ⁻¹'
      (eF ⁻¹' S) := by
    ext x; simp
  rw [hpre]
  exact isDefinable_preimage_linearMap hF _

theorem preimage_continuousLinearMap [FiniteDimensional ℝ E] {S : Set F}
    (hS : IsDefinableSet D S) (L : E →L[ℝ] F) :
    IsDefinableSet D (L ⁻¹' S) :=
  hS.preimage_linearMap (L : E →ₗ[ℝ] F)

theorem preimage_continuousLinearEquiv [FiniteDimensional ℝ E] {S : Set F}
    (hS : IsDefinableSet D S) (e : E ≃L[ℝ] F) :
    IsDefinableSet D (e ⁻¹' S) :=
  hS.preimage_continuousLinearMap (e : E →L[ℝ] F)

theorem image_continuousLinearEquiv [FiniteDimensional ℝ F] {S : Set E}
    (hS : IsDefinableSet D S) (e : E ≃L[ℝ] F) :
    IsDefinableSet D (e '' S) :=
  (hS.preimage_continuousLinearEquiv e.symm).of_eq (by
    ext y; exact ⟨fun h ↦ ⟨e.symm y, h, by simp⟩, fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx⟩)

theorem prod {S : Set E} {T : Set F}
    (hS : IsDefinableSet D S) (hT : IsDefinableSet D T) :
    IsDefinableSet D (S ×ˢ T) := by
  obtain ⟨n, eE, hE⟩ := hS
  obtain ⟨m, eF, hF⟩ := hT
  refine ⟨n + m, appendCLE eE eF, ?_⟩
  exact (hE.preimage_splitLeft.inter hF.preimage_splitRight).of_eq (by
    ext z; simp [mem_preimage, mem_prod])

theorem exists_snd [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {R : Set (E × F)}
    (hR : IsDefinableSet D R) :
    IsDefinableSet D {x : E | ∃ y : F, (x, y) ∈ R} := by
  let eE := finCLE E
  let eF := finCLE F
  have hpre := isDefinableSet_iff_forall.1 hR _ (appendCLE eE eF)
  refine ⟨Module.finrank ℝ E, eE, hpre.exists_append.of_eq (Set.ext fun x ↦ ?_)⟩
  simp only [mem_preimage, mem_ofPred_eq, appendCLE_apply, splitLeft_append, splitRight_append]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨eF y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨eF.symm y, by simpa using hy⟩⟩

theorem exists_fst [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {R : Set (E × F)}
    (hR : IsDefinableSet D R) :
    IsDefinableSet D {y : F | ∃ x : E, (x, y) ∈ R} :=
  (hR.preimage_continuousLinearEquiv (ContinuousLinearEquiv.prodComm ℝ F E)).exists_snd.of_eq
    (by ext y; simp)

theorem forall_snd [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {R : Set (E × F)}
    (hR : IsDefinableSet D R) :
    IsDefinableSet D {x : E | ∀ y : F, (x, y) ∈ R} :=
  hR.compl.exists_snd.compl.of_eq (by ext x; simp)

theorem forall_fst [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {R : Set (E × F)}
    (hR : IsDefinableSet D R) :
    IsDefinableSet D {y : F | ∀ x : E, (x, y) ∈ R} :=
  hR.compl.exists_fst.compl.of_eq (by ext y; simp)

theorem singleton (D : Real.OMinimalStructure) [FiniteDimensional ℝ E] (c : E) :
    IsDefinableSet D ({c} : Set E) := by
  refine ⟨Module.finrank ℝ E, finCLE E, ?_⟩
  refine (IsDefinable.iInter_fin fun i ↦ IsDefinable.poly_zero D
    (MvPolynomial.X i - MvPolynomial.C ((finCLE E).symm c i))).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_iInter, mem_ofPred_eq, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
    sub_eq_zero, mem_preimage, mem_singleton_iff]
  exact ⟨fun h ↦ (finCLE E).symm.injective (by simpa [funext_iff] using h),
    fun h i ↦ by rw [← h]; simp⟩

theorem image_continuousLinearMap [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {S : Set E} (hS : IsDefinableSet D S) (L : E →L[ℝ] F) :
    IsDefinableSet D (L '' S) := by
  have hgraph : IsDefinableSet D {p : F × E | p.2 ∈ S ∧ L p.2 = p.1} := by
    let φ : F × E →L[ℝ] F := ContinuousLinearMap.fst ℝ F E - L.comp (ContinuousLinearMap.snd ℝ F E)
    refine ((hS.preimage_continuousLinearMap (ContinuousLinearMap.snd ℝ F E)).inter
      ((singleton D (0 : F)).preimage_continuousLinearMap φ)).of_eq (Set.ext fun p ↦ ?_)
    simp only [mem_inter_iff, mem_preimage, ContinuousLinearMap.coe_snd', mem_singleton_iff,
      mem_ofPred_eq, φ, sub_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, sub_eq_zero]
    exact and_congr_right fun _ ↦ eq_comm
  exact hgraph.exists_snd.of_eq (by ext y; simp)

theorem eq_continuousLinearMap (D : Real.OMinimalStructure) [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (L₁ L₂ : E →L[ℝ] F) :
    IsDefinableSet D {x : E | L₁ x = L₂ x} :=
  ((singleton D (0 : F)).preimage_continuousLinearMap (L₁ - L₂)).of_eq
    (by ext x; simp [sub_eq_zero])

theorem closure {S : Set E} (hS : IsDefinableSet D S) : IsDefinableSet D (_root_.closure S) := by
  obtain ⟨n, e, h⟩ := hS
  refine ⟨n, e, h.closure.of_eq ?_⟩
  simpa using (e.toHomeomorph.preimage_closure S).symm

theorem interior {S : Set E} (hS : IsDefinableSet D S) : IsDefinableSet D (_root_.interior S) := by
  obtain ⟨n, e, h⟩ := hS
  refine ⟨n, e, h.interior.of_eq ?_⟩
  simpa using (e.toHomeomorph.preimage_interior S).symm

theorem frontier [FiniteDimensional ℝ E] {S : Set E} (hS : IsDefinableSet D S) :
    IsDefinableSet D (_root_.frontier S) :=
  hS.closure.sdiff hS.interior

end IsDefinableSet

/-- Coordinate-free definability of a map `G : E → F` on a subset `U : Set E` in `D`. -/
def IsDefinableMapOn (D : Real.OMinimalStructure) (U : Set E) (G : E → F) : Prop :=
  IsDefinableSet D U ∧ IsDefinableSet D {p : E × F | p.1 ∈ U ∧ p.2 = G p.1}

theorem isDefinableMapOn_def (D : Real.OMinimalStructure) (U : Set E) (G : E → F) :
    IsDefinableMapOn D U G =
      (IsDefinableSet D U ∧ IsDefinableSet D {p : E × F | p.1 ∈ U ∧ p.2 = G p.1}) := rfl

@[simp, grind =]
theorem isDefinableMapOn_iff {D : Real.OMinimalStructure} {U : Set E} {G : E → F} :
    IsDefinableMapOn D U G ↔
      IsDefinableSet D U ∧ IsDefinableSet D {p : E × F | p.1 ∈ U ∧ p.2 = G p.1} := Iff.rfl

/-- Coordinate-free definability of an extended-real functional `φ : E → EReal` in `D`. -/
def IsDefinableERealIn (D : Real.OMinimalStructure) (φ : E → EReal) : Prop :=
  (∀ x, φ x ≠ ⊥) ∧ IsDefinableSet D {p : E × ℝ | φ p.1 = (p.2 : EReal)}

theorem isDefinableERealIn_def (D : Real.OMinimalStructure) (φ : E → EReal) :
    IsDefinableERealIn D φ =
      ((∀ x, φ x ≠ ⊥) ∧ IsDefinableSet D {p : E × ℝ | φ p.1 = (p.2 : EReal)}) := rfl

@[simp, grind =]
theorem isDefinableERealIn_iff {D : Real.OMinimalStructure} {φ : E → EReal} :
    IsDefinableERealIn D φ ↔
      (∀ x, φ x ≠ ⊥) ∧ IsDefinableSet D {p : E × ℝ | φ p.1 = (p.2 : EReal)} := Iff.rfl

/-- Coordinate-free definability (tameness) of a set-valued operator `T : E → Set F` via its
graph `{(x, y) ∈ E × F | y ∈ T x}`. -/
def IsDefinableSetValued (D : Real.OMinimalStructure) (T : E → Set F) : Prop :=
  IsDefinableSet D {p : E × F | p.2 ∈ T p.1}

theorem isDefinableSetValued_def (D : Real.OMinimalStructure) (T : E → Set F) :
    IsDefinableSetValued D T = IsDefinableSet D {p : E × F | p.2 ∈ T p.1} := rfl

@[simp, grind =]
theorem isDefinableSetValued_iff {D : Real.OMinimalStructure} {T : E → Set F} :
    IsDefinableSetValued D T ↔ IsDefinableSet D {p : E × F | p.2 ∈ T p.1} := Iff.rfl

/-- On `Fin n → ℝ`, `IsDefinableMapOn` agrees with `D.IsDefinableMap`. -/
theorem isDefinableMapOn_pi_iff {D : Real.OMinimalStructure} {n m : ℕ}
    {U : Set (Fin n → ℝ)} {G : (Fin n → ℝ) → Fin m → ℝ} :
    IsDefinableMapOn D U G ↔ D.IsDefinableMap U G := by
  let idn : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.refl ℝ _
  let idm : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.refl ℝ _
  constructor
  · rintro ⟨hU, hG⟩
    have hU' : D.IsDefinable U := isDefinableSet_pi_iff.1 hU
    have hG' := isDefinableSet_iff_forall.1 hG _ (appendCLE idn idm)
    refine ⟨hU', fun i ↦ ?_⟩
    let L : (Fin ((n + 1) + m) → ℝ) →ₗ[ℝ] (Fin (n + m) → ℝ) :=
      { toFun := fun w ↦ Fin.append (fun a ↦ w (Fin.castAdd m a.castSucc))
          (fun b ↦ w (Fin.natAdd (n + 1) b))
        map_add' := fun a b ↦ by
          ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
        map_smul' := fun c a ↦ by
          ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k }
    have heq_coord : D.IsDefinable {w : Fin ((n + 1) + m) → ℝ |
        w (Fin.castAdd m (Fin.last n)) = w (Fin.natAdd (n + 1) i)} :=
      IsDefinable.eq_coord D _ _
    refine ((isDefinable_preimage_linearMap hG' L).inter heq_coord).exists_append.of_eq
      (Set.ext fun z ↦ ?_)
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    have hLapp : ∀ y : Fin m → ℝ,
        (appendCLE idn idm) (L (Fin.append z y)) = (Fin.init z, y) := fun y ↦ by
      rw [appendCLE_apply]
      ext k <;> simp [idn, idm, L, Fin.append_left, Fin.append_right, Fin.init]
    constructor
    · rintro ⟨y, hy1, hy2⟩
      rw [hLapp y] at hy1
      change Fin.append z y (Fin.castAdd m (Fin.last n)) =
        Fin.append z y (Fin.natAdd (n + 1) i) at hy2
      rw [Fin.append_left, Fin.append_right] at hy2
      exact ⟨hy1.1, by rw [hy2]; exact congrFun hy1.2 i⟩
    · rintro ⟨hzU, hzi⟩
      refine ⟨G (Fin.init z), ?_, ?_⟩
      · rw [hLapp]; exact ⟨hzU, rfl⟩
      · rw [Fin.append_left, Fin.append_right]; exact hzi
  · intro hG
    exact ⟨isDefinableSet_pi_iff.2 hG.1, n + m, appendCLE idn idm, IsDefinable.graph_map hG⟩

/-- On `Fin n → ℝ`, `IsDefinableMapOn` into `ℝ` agrees with `D.IsDefinableFun`. -/
theorem isDefinableFunOn_pi_iff {D : Real.OMinimalStructure} {n : ℕ}
    {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} :
    IsDefinableMapOn D U f ↔ D.IsDefinableFun U f := by
  let eR : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  have hiff : IsDefinableMapOn D U f ↔ IsDefinableMapOn D U (fun x ↦ eR (f x)) := by
    refine and_congr_right fun _ ↦ ?_
    let Emap : ((Fin n → ℝ) × ℝ) ≃L[ℝ] ((Fin n → ℝ) × (Fin 1 → ℝ)) :=
      (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).prodCongr eR
    constructor
    · intro h
      refine (h.image_continuousLinearEquiv Emap).of_eq (Set.ext fun p ↦ ?_)
      simp only [mem_image, Prod.exists, mem_ofPred_eq, Emap, ContinuousLinearEquiv.prodCongr_apply,
        ContinuousLinearEquiv.refl_apply]
      exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ by
          obtain ⟨rfl, hb'⟩ := Prod.mk.inj hab; exact ⟨ha, by rw [← hb', hb]⟩,
        fun ⟨hp1, hp2⟩ ↦ ⟨p.1, eR.symm p.2, ⟨hp1, by simp [hp2]⟩, by simp⟩⟩
    · intro h
      exact (h.preimage_continuousLinearEquiv Emap).of_eq (Set.ext fun p ↦ by simp [Emap])
  rw [hiff, isDefinableMapOn_pi_iff]
  constructor
  · rintro ⟨_, h1⟩
    exact (h1 0).congr fun x _ ↦ by simp [eR]
  · intro hf
    exact ⟨hf.definable_domain, fun i ↦ by fin_cases i; exact hf.congr fun x _ ↦ by simp [eR]⟩

end CoordinateFreeSets

section CoordinateFreeMapsAndSetValued

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

namespace IsDefinableMapOn

variable {D : Real.OMinimalStructure}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem of_eq {U : Set E} {G H : E → F} (hG : IsDefinableMapOn D U G)
    (h : ∀ x ∈ U, G x = H x) : IsDefinableMapOn D U H := by
  refine ⟨hG.1, hG.2.of_eq (Set.ext fun p ↦ ?_)⟩
  simp only [mem_ofPred_eq]
  exact and_congr_right fun hp ↦ by rw [h p.1 hp]

theorem mono {U V : Set E} {G : E → F} (hG : IsDefinableMapOn D U G) (hV : IsDefinableSet D V)
    (hVU : V ⊆ U) : IsDefinableMapOn D V G :=
  ⟨hV, ((hV.preimage_continuousLinearMap (ContinuousLinearMap.fst ℝ E F)).inter hG.2).of_eq
    (by ext p; simp only [mem_inter_iff, mem_preimage, ContinuousLinearMap.coe_fst',
      mem_ofPred_eq]; exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hVU h1, h2⟩⟩)⟩

theorem const (D : Real.OMinimalStructure) {U : Set E} (hU : IsDefinableSet D U) (c : F) :
    IsDefinableMapOn D U (fun _ ↦ c) :=
  ⟨hU, ((hU.preimage_continuousLinearMap (ContinuousLinearMap.fst ℝ E F)).inter
    ((IsDefinableSet.singleton D c).preimage_continuousLinearMap
      (ContinuousLinearMap.snd ℝ E F))).of_eq (by ext p; simp)⟩

theorem continuousLinearMap (D : Real.OMinimalStructure) {U : Set E} (hU : IsDefinableSet D U)
    (L : E →L[ℝ] F) : IsDefinableMapOn D U L :=
  ⟨hU, ((hU.preimage_continuousLinearMap (ContinuousLinearMap.fst ℝ E F)).inter
    (IsDefinableSet.eq_continuousLinearMap D (ContinuousLinearMap.snd ℝ E F)
      (L.comp (ContinuousLinearMap.fst ℝ E F)))).of_eq
    (by ext p; simp)⟩

theorem id (D : Real.OMinimalStructure) {U : Set E} (hU : IsDefinableSet D U) :
    IsDefinableMapOn D U (fun x ↦ x) :=
  continuousLinearMap D hU (ContinuousLinearMap.id ℝ E)

theorem add {U : Set E} {G₁ G₂ : E → F}
    (h₁ : IsDefinableMapOn D U G₁) (h₂ : IsDefinableMapOn D U G₂) :
    IsDefinableMapOn D U (fun x ↦ G₁ x + G₂ x) := by
  refine ⟨h₁.1, ?_⟩
  let p₁ : (E × F) × (F × F) →L[ℝ] E × F :=
    (ContinuousLinearMap.fst ℝ E F |>.comp (ContinuousLinearMap.fst ℝ (E × F) (F × F))).prod
      (ContinuousLinearMap.fst ℝ F F |>.comp (ContinuousLinearMap.snd ℝ (E × F) (F × F)))
  let p₂ : (E × F) × (F × F) →L[ℝ] E × F :=
    (ContinuousLinearMap.fst ℝ E F |>.comp (ContinuousLinearMap.fst ℝ (E × F) (F × F))).prod
      (ContinuousLinearMap.snd ℝ F F |>.comp (ContinuousLinearMap.snd ℝ (E × F) (F × F)))
  let peq : (E × F) × (F × F) →L[ℝ] F :=
    (ContinuousLinearMap.snd ℝ E F |>.comp (ContinuousLinearMap.fst ℝ (E × F) (F × F))) -
      ((ContinuousLinearMap.fst ℝ F F |>.comp (ContinuousLinearMap.snd ℝ (E × F) (F × F))) +
       (ContinuousLinearMap.snd ℝ F F |>.comp (ContinuousLinearMap.snd ℝ (E × F) (F × F))))
  have hR : IsDefinableSet D
      {q : (E × F) × (F × F) | q.1.1 ∈ U ∧ q.2.1 = G₁ q.1.1 ∧ q.2.2 = G₂ q.1.1 ∧
        q.1.2 = q.2.1 + q.2.2} :=
    (((h₁.2.preimage_continuousLinearMap p₁).inter (h₂.2.preimage_continuousLinearMap p₂)).inter
      ((IsDefinableSet.singleton D (0 : F)).preimage_continuousLinearMap peq)).of_eq
      (by ext q; simp [p₁, p₂, peq, sub_eq_zero]; tauto)
  exact hR.exists_snd.of_eq (Set.ext fun p ↦ by
    simp only [mem_ofPred_eq, Prod.exists]
    exact ⟨fun ⟨y₁, y₂, hU, hy₁, hy₂, hsum⟩ ↦ ⟨hU, by rw [hsum, hy₁, hy₂]⟩,
      fun ⟨hU, hp2⟩ ↦ ⟨G₁ p.1, G₂ p.1, hU, rfl, rfl, hp2⟩⟩)

theorem smul {U : Set E} {G : E → F} (c : ℝ) (hG : IsDefinableMapOn D U G) :
    IsDefinableMapOn D U (fun x ↦ c • G x) := by
  refine ⟨hG.1, ?_⟩
  let p₁ : (E × F) × F →L[ℝ] E × F :=
    (ContinuousLinearMap.fst ℝ E F |>.comp (ContinuousLinearMap.fst ℝ (E × F) F)).prod
      (ContinuousLinearMap.snd ℝ (E × F) F)
  let peq : (E × F) × F →L[ℝ] F :=
    (ContinuousLinearMap.snd ℝ E F |>.comp (ContinuousLinearMap.fst ℝ (E × F) F)) -
      c • ContinuousLinearMap.snd ℝ (E × F) F
  have hR : IsDefinableSet D {q : (E × F) × F | q.1.1 ∈ U ∧ q.2 = G q.1.1 ∧ q.1.2 = c • q.2} :=
    ((hG.2.preimage_continuousLinearMap p₁).inter
      ((IsDefinableSet.singleton D (0 : F)).preimage_continuousLinearMap peq)).of_eq
      (by ext q; simp [p₁, peq, sub_eq_zero]; tauto)
  exact hR.exists_snd.of_eq (Set.ext fun p ↦ by
    simp only [mem_ofPred_eq]
    exact ⟨fun ⟨y, hU, hy, hsm⟩ ↦ ⟨hU, by rw [hsm, hy]⟩, fun ⟨hU, hp2⟩ ↦ ⟨G p.1, hU, rfl, hp2⟩⟩)

theorem neg {U : Set E} {G : E → F} (hG : IsDefinableMapOn D U G) :
    IsDefinableMapOn D U (fun x ↦ -G x) :=
  (hG.smul (-1 : ℝ)).of_eq fun _ _ ↦ by simp

theorem sub {U : Set E} {G₁ G₂ : E → F}
    (h₁ : IsDefinableMapOn D U G₁) (h₂ : IsDefinableMapOn D U G₂) :
    IsDefinableMapOn D U (fun x ↦ G₁ x - G₂ x) :=
  (h₁.add h₂.neg).of_eq fun _ _ ↦ (sub_eq_add_neg _ _).symm

theorem comp {U : Set E} {V : Set F} {G₁ : E → F} {G₂ : F → G}
    (h₂ : IsDefinableMapOn D V G₂) (h₁ : IsDefinableMapOn D U G₁) (hUV : Set.MapsTo G₁ U V) :
    IsDefinableMapOn D U (G₂ ∘ G₁) := by
  refine ⟨h₁.1, ?_⟩
  let p₁ : (E × G) × F →L[ℝ] E × F :=
    (ContinuousLinearMap.fst ℝ E G |>.comp (ContinuousLinearMap.fst ℝ (E × G) F)).prod
      (ContinuousLinearMap.snd ℝ (E × G) F)
  let p₂ : (E × G) × F →L[ℝ] F × G :=
    (ContinuousLinearMap.snd ℝ (E × G) F).prod
      (ContinuousLinearMap.snd ℝ E G |>.comp (ContinuousLinearMap.fst ℝ (E × G) F))
  have hR : IsDefinableSet D
      {q : (E × G) × F | (q.1.1 ∈ U ∧ q.2 = G₁ q.1.1) ∧ (q.2 ∈ V ∧ q.1.2 = G₂ q.2)} :=
    (h₁.2.preimage_continuousLinearMap p₁).inter (h₂.2.preimage_continuousLinearMap p₂)
  exact hR.exists_snd.of_eq (Set.ext fun p ↦ by
    simp only [mem_ofPred_eq, Function.comp_apply]
    exact ⟨fun ⟨y, ⟨hU, hy⟩, ⟨_, hp2⟩⟩ ↦ ⟨hU, by rw [hp2, hy]⟩,
      fun ⟨hU, hp2⟩ ↦ ⟨G₁ p.1, ⟨hU, rfl⟩, ⟨hUV hU, hp2⟩⟩⟩)

theorem comp_continuousLinearEquiv {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {U : Set E} {G : E → F} (hG : IsDefinableMapOn D U G)
    (e₁ : E' ≃L[ℝ] E) (e₂ : F ≃L[ℝ] F') :
    IsDefinableMapOn D (e₁ ⁻¹' U) (fun x ↦ e₂ (G (e₁ x))) :=
  ((continuousLinearMap D (IsDefinableSet.univ D F) (e₂ : F →L[ℝ] F')).comp
    (hG.comp (continuousLinearMap D (hG.1.preimage_continuousLinearEquiv e₁) (e₁ : E' →L[ℝ] E))
      (fun _ hx ↦ hx)) (fun _ _ ↦ trivial)).of_eq (fun _ _ ↦ rfl)

theorem of_definableSetValued_unique {U : Set E} {T : E → Set F} {R : E → F}
    (hT : IsDefinableSetValued D T) (hU : IsDefinableSet D U)
    (huniq : ∀ x ∈ U, ∃! y, y ∈ T x) (hmem : ∀ x ∈ U, R x ∈ T x) :
    IsDefinableMapOn D U R := by
  refine ⟨hU, ((hU.preimage_continuousLinearMap (ContinuousLinearMap.fst ℝ E F)).inter hT).of_eq
    (Set.ext fun p ↦ ?_)⟩
  simp only [mem_inter_iff, mem_preimage, ContinuousLinearMap.coe_fst', mem_ofPred_eq]
  refine and_congr_right fun hp ↦ ?_
  exact ⟨fun h ↦ (huniq p.1 hp).unique h (hmem p.1 hp), fun h ↦ h ▸ hmem p.1 hp⟩

end IsDefinableMapOn

namespace IsDefinableSetValued

variable {D : Real.OMinimalStructure}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem of_map {G : E → F} (hG : IsDefinableMapOn D Set.univ G) :
    IsDefinableSetValued D (fun x ↦ {G x}) :=
  hG.2.of_eq (by ext p; simp)

theorem const (D : Real.OMinimalStructure) (S : Set F) (hS : IsDefinableSet D S) :
    IsDefinableSetValued D (fun (_ : E) ↦ S) :=
  hS.preimage_continuousLinearMap (ContinuousLinearMap.snd ℝ E F)

theorem continuousLinearMap (D : Real.OMinimalStructure) (L : E →L[ℝ] F) :
    IsDefinableSetValued D (fun x ↦ {L x}) :=
  of_map (IsDefinableMapOn.continuousLinearMap D (IsDefinableSet.univ D E) L)

theorem inv {T : E → Set F} (hT : IsDefinableSetValued D T) :
    IsDefinableSetValued D (fun y ↦ {x | y ∈ T x}) :=
  (IsDefinableSet.preimage_continuousLinearEquiv hT
    (ContinuousLinearEquiv.prodComm ℝ F E)).of_eq (by ext p; simp)

theorem add {T₁ T₂ : E → Set F}
    (h₁ : IsDefinableSetValued D T₁) (h₂ : IsDefinableSetValued D T₂) :
    IsDefinableSetValued D (fun x ↦ T₁ x + T₂ x) := by
  let p₁ : (E × F) × (F × F) →L[ℝ] E × F :=
    (ContinuousLinearMap.fst ℝ E F |>.comp (ContinuousLinearMap.fst ℝ (E × F) (F × F))).prod
      (ContinuousLinearMap.fst ℝ F F |>.comp (ContinuousLinearMap.snd ℝ (E × F) (F × F)))
  let p₂ : (E × F) × (F × F) →L[ℝ] E × F :=
    (ContinuousLinearMap.fst ℝ E F |>.comp (ContinuousLinearMap.fst ℝ (E × F) (F × F))).prod
      (ContinuousLinearMap.snd ℝ F F |>.comp (ContinuousLinearMap.snd ℝ (E × F) (F × F)))
  let peq : (E × F) × (F × F) →L[ℝ] F :=
    (ContinuousLinearMap.snd ℝ E F |>.comp (ContinuousLinearMap.fst ℝ (E × F) (F × F))) -
      ((ContinuousLinearMap.fst ℝ F F |>.comp (ContinuousLinearMap.snd ℝ (E × F) (F × F))) +
       (ContinuousLinearMap.snd ℝ F F |>.comp (ContinuousLinearMap.snd ℝ (E × F) (F × F))))
  have hR : IsDefinableSet D
      {q : (E × F) × (F × F) | q.2.1 ∈ T₁ q.1.1 ∧ q.2.2 ∈ T₂ q.1.1 ∧ q.1.2 = q.2.1 + q.2.2} :=
    ((IsDefinableSet.preimage_continuousLinearMap h₁ p₁).inter
      (IsDefinableSet.preimage_continuousLinearMap h₂ p₂)).inter
      ((IsDefinableSet.singleton D (0 : F)).preimage_continuousLinearMap peq) |>.of_eq
      (by ext q; simp [p₁, p₂, peq, sub_eq_zero]; tauto)
  exact hR.exists_snd.of_eq (Set.ext fun p ↦ by
    simp only [mem_ofPred_eq, Set.mem_add, Prod.exists]
    exact ⟨fun ⟨y₁, y₂, h1, h2, hsum⟩ ↦ ⟨y₁, h1, y₂, h2, hsum.symm⟩,
      fun ⟨y₁, h1, y₂, h2, hsum⟩ ↦ ⟨y₁, y₂, h1, h2, hsum.symm⟩⟩)

theorem smul {T : E → Set F} (c : ℝ) (hT : IsDefinableSetValued D T) :
    IsDefinableSetValued D (fun x ↦ c • T x) := by
  let p₁ : (E × F) × F →L[ℝ] E × F :=
    (ContinuousLinearMap.fst ℝ E F |>.comp (ContinuousLinearMap.fst ℝ (E × F) F)).prod
      (ContinuousLinearMap.snd ℝ (E × F) F)
  let peq : (E × F) × F →L[ℝ] F :=
    (ContinuousLinearMap.snd ℝ E F |>.comp (ContinuousLinearMap.fst ℝ (E × F) F)) -
      c • ContinuousLinearMap.snd ℝ (E × F) F
  have hR : IsDefinableSet D {q : (E × F) × F | q.2 ∈ T q.1.1 ∧ q.1.2 = c • q.2} :=
    ((IsDefinableSet.preimage_continuousLinearMap hT p₁).inter
      ((IsDefinableSet.singleton D (0 : F)).preimage_continuousLinearMap peq)).of_eq
      (by ext q; simp [p₁, peq, sub_eq_zero])
  exact hR.exists_snd.of_eq (Set.ext fun p ↦ by
    simp only [mem_ofPred_eq, Set.mem_smul_set]
    exact ⟨fun ⟨y, hy, heq⟩ ↦ ⟨y, hy, heq.symm⟩, fun ⟨y, hy, heq⟩ ↦ ⟨y, hy, heq.symm⟩⟩)

theorem neg {T : E → Set F} (hT : IsDefinableSetValued D T) :
    IsDefinableSetValued D (fun x ↦ -T x) :=
  (hT.smul (-1 : ℝ)).of_eq (by ext p; simp [Set.mem_neg])

omit [FiniteDimensional ℝ F] in
theorem preimage_continuousLinearMap {T : F → Set G} (hT : IsDefinableSetValued D T)
    (L : E →L[ℝ] F) : IsDefinableSetValued D (fun x ↦ T (L x)) :=
  (IsDefinableSet.preimage_continuousLinearMap hT
    ((L.comp (ContinuousLinearMap.fst ℝ E G)).prod (ContinuousLinearMap.snd ℝ E G))).of_eq
    (by ext p; simp)

theorem image_continuousLinearMap {T : E → Set F} (hT : IsDefinableSetValued D T)
    (L : F →L[ℝ] G) : IsDefinableSetValued D (fun x ↦ L '' T x) := by
  let p₁ : (E × G) × F →L[ℝ] E × F :=
    (ContinuousLinearMap.fst ℝ E G |>.comp (ContinuousLinearMap.fst ℝ (E × G) F)).prod
      (ContinuousLinearMap.snd ℝ (E × G) F)
  let peq : (E × G) × F →L[ℝ] G :=
    (ContinuousLinearMap.snd ℝ E G |>.comp (ContinuousLinearMap.fst ℝ (E × G) F)) -
      L.comp (ContinuousLinearMap.snd ℝ (E × G) F)
  have hR : IsDefinableSet D {q : (E × G) × F | q.2 ∈ T q.1.1 ∧ q.1.2 = L q.2} :=
    ((IsDefinableSet.preimage_continuousLinearMap hT p₁).inter
      ((IsDefinableSet.singleton D (0 : G)).preimage_continuousLinearMap peq)).of_eq
      (by ext q; simp [p₁, peq, sub_eq_zero])
  exact hR.exists_snd.of_eq (Set.ext fun p ↦ by
    simp only [mem_ofPred_eq, mem_image]
    exact ⟨fun ⟨y, hy, heq⟩ ↦ ⟨y, hy, heq.symm⟩, fun ⟨y, hy, heq⟩ ↦ ⟨y, hy, heq.symm⟩⟩)

theorem comp {T₁ : E → Set F} {T₂ : F → Set G}
    (h₂ : IsDefinableSetValued D T₂) (h₁ : IsDefinableSetValued D T₁) :
    IsDefinableSetValued D (fun x ↦ ⋃ y ∈ T₁ x, T₂ y) := by
  let p₁ : (E × G) × F →L[ℝ] E × F :=
    (ContinuousLinearMap.fst ℝ E G |>.comp (ContinuousLinearMap.fst ℝ (E × G) F)).prod
      (ContinuousLinearMap.snd ℝ (E × G) F)
  let p₂ : (E × G) × F →L[ℝ] F × G :=
    (ContinuousLinearMap.snd ℝ (E × G) F).prod
      (ContinuousLinearMap.snd ℝ E G |>.comp (ContinuousLinearMap.fst ℝ (E × G) F))
  have hR : IsDefinableSet D {q : (E × G) × F | q.2 ∈ T₁ q.1.1 ∧ q.1.2 ∈ T₂ q.2} :=
    (IsDefinableSet.preimage_continuousLinearMap h₁ p₁).inter
      (IsDefinableSet.preimage_continuousLinearMap h₂ p₂)
  exact hR.exists_snd.of_eq (Set.ext fun p ↦ by simp)

theorem prod {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {T₁ : E₁ → Set F₁} {T₂ : E₂ → Set F₂}
    (h₁ : IsDefinableSetValued D T₁) (h₂ : IsDefinableSetValued D T₂) :
    IsDefinableSetValued D (fun p : E₁ × E₂ ↦ T₁ p.1 ×ˢ T₂ p.2) := by
  let L₁ : (E₁ × E₂) × (F₁ × F₂) →L[ℝ] E₁ × F₁ :=
    (ContinuousLinearMap.fst ℝ E₁ E₂ |>.comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.fst ℝ F₁ F₂ |>.comp (ContinuousLinearMap.snd ℝ _ _))
  let L₂ : (E₁ × E₂) × (F₁ × F₂) →L[ℝ] E₂ × F₂ :=
    (ContinuousLinearMap.snd ℝ E₁ E₂ |>.comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ F₁ F₂ |>.comp (ContinuousLinearMap.snd ℝ _ _))
  exact ((IsDefinableSet.preimage_continuousLinearMap h₁ L₁).inter
    (IsDefinableSet.preimage_continuousLinearMap h₂ L₂)).of_eq
    (by ext q; simp [L₁, L₂])

end IsDefinableSetValued

end CoordinateFreeMapsAndSetValued

end CoordinateFreeDefinability

/-! ### Section 3: Nonsymmetric, Semialgebraic, and Sharpness Witnesses -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def skewFin2 (a : ℝ) : E2 →L[ℝ] E2 := LinearMap.toContinuousLinearMap
  { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0 - v 1, v 0 + 2 * v 1]
    map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring }

@[simp] private lemma skewFin2_zero (a : ℝ) (v : E2) : skewFin2 a v 0 = a * v 0 - v 1 := rfl

@[simp] private lemma skewFin2_one (a : ℝ) (v : E2) : skewFin2 a v 1 = v 0 + 2 * v 1 := rfl

private lemma adjoint_skewFin2_ne (a : ℝ) :
    ContinuousLinearMap.adjoint (skewFin2 a) ≠ skewFin2 a := fun h ↦ by
  let e₀ : E2 := WithLp.toLp 2 ![1, 0]; let e₁ : E2 := WithLp.toLp 2 ![0, 1]
  have hadj := ContinuousLinearMap.adjoint_inner_left (skewFin2 a) e₀ e₁
  rw [h, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two] at hadj
  simp [e₀, e₁] at hadj; norm_num at hadj

private lemma bijective_skewFin2 {a : ℝ} (ha : 0 < a) :
    Function.Bijective (skewFin2 a : E2 → E2) := by
  have hd : 2 * a + 1 ≠ 0 := by positivity
  let invF (w : E2) : E2 :=
    WithLp.toLp 2 ![(2 * a + 1)⁻¹ * (2 * w 0 + w 1), (2 * a + 1)⁻¹ * (-w 0 + a * w 1)]
  refine ⟨Function.LeftInverse.injective (g := invF) fun v ↦ ?_,
    Function.RightInverse.surjective (g := invF) fun w ↦ ?_⟩ <;>
    (ext i; fin_cases i <;> simp [invF] <;> field_simp [hd] <;> ring)

private noncomputable def nonsymMap (x : E2) : E2 := skewFin2 2 x + |x 0| • WithLp.toLp 2 ![1, 0]

/-- **Nonsymmetric Semismooth Newton Witness on `EuclideanSpace ℝ (Fin 2)`**: the skew-coupled
piecewise-linear map `x ↦ (2 x₀ + |x₀| - x₁, x₀ + 2 x₁)` is nondifferentiable at `0`, strongly
semismooth wrt `VariationalAnalysis.clarkeJacobian` with nonsymmetric bijective Jacobians, and
admits Q-linear and Q-superlinearly convergent inexact Newton iterates. -/
theorem exists_nonsymmetric_semismooth_newton_witness_finTwo :
    ∃ l : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      l 0 = 0 ∧ ¬ DifferentiableAt ℝ l 0 ∧
      IsStronglySemismoothWrtAt l (VariationalAnalysis.clarkeJacobian l) 0 ∧
      IsSemismoothWrtAt l (VariationalAnalysis.clarkeJacobian l) 0 ∧
      (∀ y, ∀ G ∈ VariationalAnalysis.clarkeJacobian l y, ContinuousLinearMap.adjoint G ≠ G ∧
        Function.Bijective (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) ∧
      ∃ ηBar > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2))
          (G : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (η : ℕ → ℝ),
          x 0 = x₀ ∧ (∀ k, 0 < η k ∧ η k ≤ ηBar) ∧ Tendsto η atTop (𝓝 0) ∧
          (∀ k, G k ∈ VariationalAnalysis.clarkeJacobian l (x k)) ∧
          (∀ k, ‖l (x k) + G k (x (k + 1) - x k)‖ ≤ η k * ‖l (x k)‖) ∧
          (∀ k, ‖x (k + 1)‖ ≤ (1 / 2 : ℝ) * ‖x k‖) ∧ Tendsto x atTop (𝓝 0) ∧
          ((fun k ↦ ‖x (k + 1)‖) =o[atTop] (fun k ↦ ‖x k‖)) := by
  have hl0 : nonsymMap 0 = 0 := by simp [nonsymMap]
  have hndiff : ¬ DifferentiableAt ℝ nonsymMap 0 := fun hd ↦ by
    have hdir := hd.hasFDerivAt.hasRightDirDerivAt; let e₀ : E2 := WithLp.toLp 2 ![1, 0]
    have hev (s : ℝ) : (fun t : ℝ ↦ t⁻¹ • (nonsymMap (0 + t • (s • e₀)) - nonsymMap 0))
        =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ WithLp.toLp 2 ![2 * s + |s|, s] := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      ext i; fin_cases i <;> simp [nonsymMap, e₀, abs_mul, abs_of_pos ht] <;> field_simp [ht.ne']
    have h1 := tendsto_nhds_unique (hdir (1 • e₀)) (tendsto_const_nhds.congr' (hev 1).symm)
    have h2 := tendsto_nhds_unique (hdir ((-1 : ℝ) • e₀))
      (tendsto_const_nhds.congr' (hev (-1)).symm)
    rw [one_smul] at h1; rw [neg_one_smul, map_neg, h1] at h2
    have h0 := congrArg (fun v : E2 ↦ v 0) h2; simp at h0; norm_num at h0
  let p0L := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2); let b0 : Bool → E2 := fun _ ↦ 0
  let P (b : Bool) : Set E2 := if b then p0L ⁻¹' Ici 0 else p0L ⁻¹' Iic 0
  let A (b : Bool) : E2 →L[ℝ] E2 := if b then skewFin2 3 else skewFin2 1
  have hcont : Continuous nonsymMap :=
    (skewFin2 2).continuous.add (p0L.continuous.abs.smul continuous_const)
  have hP_closed (b : Bool) : IsClosed (P b) := by
    cases b <;> [exact isClosed_Iic.preimage p0L.continuous;
      exact isClosed_Ici.preimage p0L.continuous]
  have hP_convex (b : Bool) : Convex ℝ (P b) := by
    cases b <;> [exact (convex_Iic 0).linear_preimage p0L.toLinearMap;
      exact (convex_Ici 0).linear_preimage p0L.toLinearMap]
  have hP_cov : ⋃ b, P b = univ := by ext x; simpa [P, Bool.exists_bool] using le_total (p0L x) 0
  have hG_eq (b : Bool) (y : E2) (hy : y ∈ P b) : nonsymMap y = A b y + b0 b := by
    cases b <;> [have habs := abs_of_nonpos (show y 0 ≤ 0 from hy);
      have habs := abs_of_nonneg (show 0 ≤ y 0 from hy)] <;>
      (ext i; fin_cases i <;> simp [nonsymMap, A, b0, habs]; ring)
  have hl_ss := isStronglySemismoothWrtAt_clarkeJacobian_of_piecewiseAffine_convex
    hcont hP_closed hP_convex hP_cov A b0 hG_eq 0
  have hl_s := hl_ss.isSemismoothWrtAt
  have hCJ (y : E2) (G : E2 →L[ℝ] E2) (hG : G ∈ VariationalAnalysis.clarkeJacobian nonsymMap y) :
      ContinuousLinearMap.adjoint G ≠ G ∧ Function.Bijective (G : E2 → E2) := by
    have hmem : G ∈ {T | ∃ a ≥ (1 : ℝ), T = skewFin2 a} := by
      refine convexHull_min (fun T hT ↦ ?_) ?_
        (clarkeJacobian_subset_piecewiseAffine hP_closed hP_cov A b0 hG_eq y hG)
      · rcases hT with ⟨(_ | _), _, rfl⟩ <;> [exact ⟨1, le_rfl, rfl⟩; exact ⟨3, by norm_num, rfl⟩]
      · rintro G₁ ⟨a₁, ha₁, rfl⟩ G₂ ⟨a₂, ha₂, rfl⟩ s t hs ht hst
        refine ⟨s * a₁ + t * a₂, by nlinarith, ?_⟩
        cases (show t = 1 - s by linarith); ext v i; fin_cases i <;> simp <;> ring
    rcases hmem with ⟨a, ha, rfl⟩; exact ⟨adjoint_skewFin2_ne a, bijective_skewFin2 (by linarith)⟩
  obtain ⟨ηBar₁, hηBar₁, r₁, hr₁, _, hconv₁⟩ := hl_s.inexact_newton_convergence hl0
    (fun G hG ↦ (hCJ 0 G hG).2) (q := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨ηBar₂, hηBar₂, r₂, hr₂, hseq⟩ := hl_s.exists_inexact_newton_seq hl0
    (fun G hG ↦ (hCJ 0 G hG).2) (q := 1 / 2) (by norm_num) (by norm_num)
  let ηBar := min ηBar₁ ηBar₂; have hηBar : 0 < ηBar := lt_min hηBar₁ hηBar₂
  refine ⟨nonsymMap, hl0, hndiff, hl_ss, hl_s, hCJ,
    ηBar, hηBar, min r₁ r₂, lt_min hr₁ hr₂, fun x₀ hx₀ ↦ ?_⟩
  let η (k : ℕ) : ℝ := min ηBar (1 / ((k : ℝ) + 1))
  have hη_pos (k : ℕ) : 0 < η k := lt_min hηBar (by positivity)
  have hη_lim : Tendsto η atTop (𝓝 0) := squeeze_zero (fun k ↦ (hη_pos k).le)
    (fun _ ↦ min_le_right _ _) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨x, G, hx0_eq, hG_mem, hres, _, hstep, hlim⟩ :=
    hseq (Metric.ball_subset_ball (min_le_right _ _) hx₀)
      (fun k ↦ (hη_pos k).le) (fun _ ↦ (min_le_left _ _).trans (min_le_right _ _))
  have ho := (hconv₁ (hx0_eq.symm ▸ Metric.ball_subset_ball (min_le_left _ _) hx₀)
    (fun _ ↦ (min_le_left _ _).trans (min_le_left _ _)) hG_mem hres).2.2.2 hη_lim
  exact ⟨x, G, η, hx0_eq, fun k ↦ ⟨hη_pos k, min_le_left _ _⟩, hη_lim, hG_mem, hres,
    fun k ↦ by simpa using hstep k, hlim, by simpa using ho⟩

/-- **Sharpness of Relative Residual Control (`‖e_k‖ ≤ η_k ‖l(x_k)‖` vs `‖e_k‖ ≤ η_k ‖G_k‖`)**:
for `l(x) = 2x` on `ℝ` with `𝓜(x) = {2 • id}`, operator-norm residual control permits
non-convergent sequences for `η > 0` and sublinear sequences failing Q-linear convergence. -/
theorem exists_inexact_newton_operator_norm_residual_failure :
    ∃ (l : ℝ → ℝ) (𝓜 : ℝ → Set (ℝ →L[ℝ] ℝ)),
      l 0 = 0 ∧ IsStronglySemismoothWrtAt l 𝓜 0 ∧ (∀ y, ∀ G ∈ 𝓜 y, Function.Bijective (G : ℝ → ℝ)) ∧
      (∀ η > (0 : ℝ), ∀ r > (0 : ℝ), ∃ (x : ℕ → ℝ) (G : ℕ → ℝ →L[ℝ] ℝ),
        x 0 ∈ Metric.ball (0 : ℝ) r ∧ x 0 ≠ 0 ∧ (∀ k, G k ∈ 𝓜 (x k)) ∧
        (∀ k, ‖l (x k) + G k (x (k + 1) - x k)‖ ≤ η * ‖G k‖) ∧ ¬ Tendsto x atTop (𝓝 0)) ∧
      (∀ ηBar > (0 : ℝ), ∀ r > (0 : ℝ), ∃ (x : ℕ → ℝ) (G : ℕ → ℝ →L[ℝ] ℝ) (η : ℕ → ℝ),
        x 0 ∈ Metric.ball (0 : ℝ) r ∧ (∀ k, 0 < η k ∧ η k ≤ ηBar) ∧ Tendsto η atTop (𝓝 0) ∧
        (∀ k, G k ∈ 𝓜 (x k)) ∧ (∀ k, ‖l (x k) + G k (x (k + 1) - x k)‖ ≤ η k * ‖G k‖) ∧
        Tendsto x atTop (𝓝 0) ∧ (∀ q < (1 : ℝ), ¬ ∀ k, ‖x (k + 1)‖ ≤ q * ‖x k‖) ∧
        ¬ ((fun k ↦ ‖x (k + 1)‖) =o[atTop] (fun k ↦ ‖x k‖))) := by
  let G₀ : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hG₀_norm : ‖G₀‖ = 2 := by
    rw [norm_smul, ContinuousLinearMap.norm_id, Real.norm_of_nonneg zero_le_two, mul_one]
  refine ⟨fun x ↦ G₀ x, fun _ ↦ {G₀}, by simp [G₀],
    by simpa using isStronglySemismoothWrtAt_affine G₀ 0 0,
    fun _ G hG ↦ mem_singleton_iff.1 hG ▸
      ⟨fun u v h ↦ by simp [G₀] at h; linarith, fun w ↦ ⟨w / 2, by simp [G₀]; ring⟩⟩,
    fun η hη r hr ↦ ?_, fun ηBar hηBar r hr ↦ ?_⟩
  · let δ := min η (r / 2); have hδ : 0 < δ := lt_min hη (half_pos hr)
    refine ⟨fun _ ↦ δ, fun _ ↦ G₀, ?_, hδ.ne', fun _ ↦ rfl, fun _ ↦ ?_,
      fun hlim ↦ by linarith [tendsto_nhds_unique hlim tendsto_const_nhds]⟩
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hδ.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hr)
    · rw [hG₀_norm, sub_self, map_zero, add_zero]
      simp only [G₀, FunLike.coe_smul, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg zero_le_two hδ.le)]; linarith [min_le_left η (r / 2)]
  · let c := min ηBar (r / 2); have hc : 0 < c := lt_min hηBar (half_pos hr)
    let x (k : ℕ) : ℝ := c / ((k : ℝ) + 1)
    have hx_pos (k : ℕ) : 0 < x k := div_pos hc (by positivity)
    have hx_lim : Tendsto x atTop (𝓝 0) := by
      simpa [x, div_eq_mul_inv] using
        (tendsto_const_nhds (x := c)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hfrac (k : ℕ) (r₀ : ℝ) (hle : ‖x (k + 1)‖ ≤ r₀ * ‖x k‖) :
        (k : ℝ) + 1 ≤ r₀ * ((k : ℝ) + 2) := by
      rw [Real.norm_of_nonneg (hx_pos _).le, Real.norm_of_nonneg (hx_pos _).le] at hle
      simp only [x, Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
        ← mul_div_assoc] at hle
      exact le_of_mul_le_mul_left
        (by linarith [(div_le_div_iff₀ (by positivity) (by positivity)).1 hle]) hc
    refine ⟨x, fun _ ↦ G₀, x, ?_, fun k ↦ ⟨hx_pos k,
        (div_le_self hc.le (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans (min_le_left _ _)⟩,
      hx_lim, fun _ ↦ rfl, fun k ↦ ?_, hx_lim, fun q hq hall ↦ ?_, fun ho ↦ ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]; simp only [x, Nat.cast_zero, zero_add, div_one,
        Real.norm_of_nonneg hc.le]; exact (min_le_right _ _).trans_lt (half_lt_self hr)
    · rw [hG₀_norm, show G₀ (x k) + G₀ (x (k + 1) - x k) = 2 * x (k + 1) by simp [G₀]; ring,
        Real.norm_of_nonneg (mul_nonneg zero_le_two (hx_pos (k + 1)).le)]
      linarith [show x (k + 1) ≤ x k from
        div_le_div_of_nonneg_left hc.le (by positivity) (by norm_cast; omega)]
    · obtain ⟨k, hk⟩ := exists_nat_gt (2 / (1 - q))
      linarith [hfrac k q (hall k), (div_lt_iff₀ (sub_pos.2 hq)).1 hk]
    · obtain ⟨N, hN⟩ := eventually_atTop.1
        (Asymptotics.isLittleO_iff.1 ho (by norm_num : (0 : ℝ) < 1 / 2))
      let k := max N 1; have hle := hN k (le_max_left N 1)
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)] at hle
      linarith [hfrac k (1 / 2) hle, (by exact_mod_cast le_max_right N 1 : (1 : ℝ) ≤ (k : ℝ))]

/-- **Sharpness of Nonsingularity of `𝓜(xStar)`**: for `l(x) = x³` at `0` with `𝓜(x) = {3x² • id}`,
`0 ∈ 𝓜(0)` is singular while `G_k ∈ 𝓜(x_k)` is bijective at nonzero iterates, and exact Newton steps
`x_{k+1} = (2/3) x_k` fail Q-linear contraction for `q < 2/3` and Q-superlinear convergence. -/
theorem exists_singular_jacobian_newton_sublinear_witness :
    ∃ (l : ℝ → ℝ) (𝓜 : ℝ → Set (ℝ →L[ℝ] ℝ)),
      l 0 = 0 ∧ IsStronglySemismoothWrtAt l 𝓜 0 ∧ (∃ G₀ ∈ 𝓜 0, ¬ Function.Bijective (G₀ : ℝ → ℝ)) ∧
      ∀ r > (0 : ℝ), ∃ (x : ℕ → ℝ) (G : ℕ → ℝ →L[ℝ] ℝ),
        x 0 ∈ Metric.ball (0 : ℝ) r ∧ x 0 ≠ 0 ∧
        (∀ k, G k ∈ 𝓜 (x k) ∧ Function.Bijective (G k : ℝ → ℝ)) ∧
        (∀ k, l (x k) + G k (x (k + 1) - x k) = 0) ∧ Tendsto x atTop (𝓝 0) ∧
        (∀ q < (2 / 3 : ℝ), ¬ ∀ k, ‖x (k + 1)‖ ≤ q * ‖x k‖) ∧
        ¬ ((fun k ↦ ‖x (k + 1)‖) =o[atTop] (fun k ↦ ‖x k‖)) := by
  have hcube : IsStronglySemismoothWrtAt (fun x : ℝ ↦ x ^ 3)
      (fun x : ℝ ↦ {(3 * x ^ 2) • ContinuousLinearMap.id ℝ ℝ}) 0 := by
    refine ⟨⟨3, Metric.closedBall 0 1, Metric.closedBall_mem_nhds 0 zero_lt_one, ?_⟩,
      ⟨isCompact_singleton, fun ε hε ↦ ?_⟩, ⟨0, fun v ↦ ?_⟩, 2, zero_le_two, ?_⟩
    · refine lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy hz
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs, NNReal.coe_ofNat,
        show y ^ 3 - z ^ 3 = (y ^ 2 + y * z + z ^ 2) * (y - z) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;>
        nlinarith [sq_abs y, sq_abs z, abs_nonneg y, abs_nonneg z, abs_le.1 hy, abs_le.1 hz]
    · refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (lt_min zero_lt_one
        (div_pos hε (by norm_num : (0 : ℝ) < 4)))) fun y hy ↦ ⟨singleton_nonempty _, fun M hM ↦ ?_⟩
      rw [mem_singleton_iff.1 hM]; refine ⟨0, by simp, ?_⟩
      have hy_lt : |y| < min 1 (ε / 4) := by simpa [Metric.mem_ball, dist_zero_right] using hy
      rw [sub_zero, norm_smul, ContinuousLinearMap.norm_id, mul_one,
        Real.norm_of_nonneg (by positivity)]
      nlinarith [sq_abs y, abs_nonneg y, hy_lt.trans_le (min_le_left _ _),
        hy_lt.trans_le (min_le_right _ _)]
    · have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      refine (show Tendsto (fun t : ℝ ↦ t ^ 2 * v ^ 3) (𝓝[>] 0) (𝓝 0) by
        simpa using (ht.pow 2).mul_const (v ^ 3)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
      simp [smul_eq_mul]; field_simp [ht0.ne']
    · refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one) fun h hh M hM ↦ ?_
      rw [mem_singleton_iff.1 hM]
      have hh1 : |h| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hh
      simp only [zero_add, zero_pow (by decide : 3 ≠ 0), sub_zero, FunLike.coe_smul,
        ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
        show h ^ 3 - 3 * h ^ 2 * h = -(2 * h ^ 3) by ring, abs_neg, abs_mul,
        abs_of_nonneg (zero_le_two (α := ℝ)), abs_pow]; nlinarith [sq_nonneg |h|, abs_nonneg h]
  refine ⟨fun x ↦ x ^ 3, fun x ↦ {(3 * x ^ 2) • ContinuousLinearMap.id ℝ ℝ}, by simp, hcube,
    ⟨0, by simp, fun h ↦ by obtain ⟨u, hu⟩ := h.2 1; simp at hu⟩, fun r hr ↦ ?_⟩
  let x₀ := r / 2; have hx₀ : 0 < x₀ := half_pos hr
  let x (k : ℕ) : ℝ := x₀ * (2 / 3 : ℝ) ^ k
  have hx_pos (k : ℕ) : 0 < x k := mul_pos hx₀ (by positivity)
  have hx_lim : Tendsto x atTop (𝓝 0) := by
    simpa [x] using (tendsto_const_nhds (x := x₀)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1))
  let G (k : ℕ) : ℝ →L[ℝ] ℝ := (3 * (x k) ^ 2) • ContinuousLinearMap.id ℝ ℝ
  refine ⟨x, G, ?_, by simpa [x] using hx₀.ne', fun k ↦ ⟨rfl, ?_⟩, fun k ↦ ?_, hx_lim,
    fun q hq hall ↦ ?_, fun ho ↦ ?_⟩
  · simpa [Metric.mem_ball, dist_zero_right, x, x₀, Real.norm_of_nonneg hx₀.le] using hr
  · have hc : 3 * (x k) ^ 2 ≠ 0 := by positivity
    exact ⟨fun u v h ↦ mul_left_cancel₀ hc (by simpa [G] using h),
      fun w ↦ ⟨w / (3 * (x k) ^ 2), by simp [G, mul_div_cancel₀ _ hc]⟩⟩
  · simp [G, x, pow_succ, smul_eq_mul]; ring
  · have h0 := hall 0
    rw [Real.norm_of_nonneg (hx_pos 1).le, Real.norm_of_nonneg (hx_pos 0).le] at h0
    simp only [x, pow_one, pow_zero, mul_one] at h0; nlinarith
  · obtain ⟨k, hk⟩ := (Asymptotics.isLittleO_iff.1 ho (by norm_num : (0 : ℝ) < 1 / 2)).exists
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (hx_pos _).le, Real.norm_of_nonneg (hx_pos _).le] at hk
    simp only [x, pow_succ] at hk; nlinarith [hx_pos k]

/-- **Coordinate-Free Semialgebraic Set-Valued Witness on `EuclideanSpace ℝ (Fin 2)`**:
the Euclidean norm subdifferential `T(x) = {y | ‖y‖ ≤ 1 ∧ ⟪x, y⟫ = ‖x‖}` is semialgebraic, equals
`closedBall 0 1` at `0` and `{‖x‖⁻¹ • x}` on `{0}ᶜ`, and induces definability of `x ↦ ‖x‖⁻¹ • x`. -/
theorem isDefinableSetValued_semialgebraic_witness_finTwo :
    IsDefinableSetValued Real.semialgebraicOMinimalStructure
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ {y | ‖y‖ ≤ 1 ∧ ⟪x, y⟫_ℝ = ‖x‖}) ∧
    ({y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ≤ 1 ∧
        ⟪(0 : EuclideanSpace ℝ (Fin 2)), y⟫_ℝ = ‖(0 : EuclideanSpace ℝ (Fin 2))‖} =
      Metric.closedBall 0 1) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → {y | ‖y‖ ≤ 1 ∧ ⟪x, y⟫_ℝ = ‖x‖} = {‖x‖⁻¹ • x}) ∧
    IsDefinableMapOn Real.semialgebraicOMinimalStructure ({0}ᶜ)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖⁻¹ • x) := by
  let D := Real.semialgebraicOMinimalStructure
  let T (x : E2) : Set E2 := {y | ‖y‖ ≤ 1 ∧ ⟪x, y⟫_ℝ = ‖x‖}
  have hT_def : IsDefinableSetValued D T := by
    let p2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]
    let e4 : (Fin 4 → ℝ) ≃L[ℝ] E2 × E2 := LinearEquiv.toContinuousLinearEquiv
      { toFun := fun z ↦ (p2 (z 0) (z 1), p2 (z 2) (z 3))
        invFun := fun p ↦ ![p.1 0, p.1 1, p.2 0, p.2 1]
        map_add' := fun a b ↦ by ext i <;> fin_cases i <;> simp [p2]
        map_smul' := fun c a ↦ by ext i <;> fin_cases i <;> simp [p2]
        left_inv := fun z ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun p ↦ by ext i <;> fin_cases i <;> rfl }
    let P_ball : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2
    let P_dot : MvPolynomial (Fin 4) ℝ :=
      MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 3
    let P_eq := P_dot ^ 2 - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
    refine ⟨4, e4, (((IsDefinable.poly_le D P_ball 1).inter (IsDefinable.poly_le D 0 P_dot)).inter
      (IsDefinable.poly_zero D P_eq)).of_eq (Set.ext fun z ↦ ?_)⟩
    simp only [mem_inter_iff, mem_ofPred_eq, map_add, map_sub, map_mul, map_pow, map_one, map_zero,
      MvPolynomial.eval_X, P_ball, P_dot, P_eq, mem_preimage, T]
    have hp2 (a b : ℝ) : ‖p2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [p2, sq_abs]
    have huv : ⟪(e4 z).1, (e4 z).2⟫_ℝ = z 0 * z 2 + z 1 * z 3 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [e4, p2]; ring
    change _ ↔ ‖p2 (z 2) (z 3)‖ ≤ 1 ∧ ⟪(e4 z).1, (e4 z).2⟫_ℝ = ‖p2 (z 0) (z 1)‖
    rw [← hp2 (z 2) (z 3), ← huv, ← hp2 (z 0) (z 1)]
    exact ⟨fun ⟨⟨_, _⟩, _⟩ ↦ ⟨by nlinarith [norm_nonneg (p2 (z 2) (z 3))],
        by nlinarith [norm_nonneg (p2 (z 0) (z 1))]⟩,
      fun ⟨_, heq⟩ ↦ ⟨⟨by nlinarith [norm_nonneg (p2 (z 2) (z 3))],
        heq ▸ norm_nonneg (p2 (z 0) (z 1))⟩, by rw [heq, sub_self]⟩⟩
  have hT_ne (x : E2) (hx : x ≠ 0) : T x = {‖x‖⁻¹ • x} := by
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx; let u : E2 := ‖x‖⁻¹ • x
    have hnorm_u : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    ext y; simp only [T, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hy1, hy2⟩ ↦ ?_, fun h ↦ h ▸ ⟨hnorm_u.le, ?_⟩⟩
    · have hsq : ‖y - u‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, hnorm_u, real_inner_comm, inner_smul_left]
        simp only [conj_trivial, hy2, inv_mul_cancel₀ hx_pos.ne']; nlinarith [norm_nonneg y]
      exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [sq_nonneg ‖y - u‖, norm_nonneg (y - u)]))
    · rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hx_pos.ne']
  exact ⟨hT_def, by ext y; simp [Metric.mem_closedBall, dist_zero_right], hT_ne,
    IsDefinableMapOn.of_definableSetValued_unique hT_def (IsDefinableSet.singleton D (0 : E2)).compl
      (fun x hx ↦ ⟨‖x‖⁻¹ • x, by simp [hT_ne x hx], fun y hy ↦ by simpa [hT_ne x hx] using hy⟩)
      (fun x hx ↦ by simp [hT_ne x hx])⟩

end Optimization
