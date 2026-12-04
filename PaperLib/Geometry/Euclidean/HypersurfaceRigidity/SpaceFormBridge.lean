module

public import PaperLib.Geometry.HypersurfaceRigidity.EuclideanMeanCurvature
public import PaperLib.Geometry.Euclidean.HypersurfaceRigidity.SpaceFormStability

import PaperLib.Geometry.HypersurfaceRigidity.TouchingBallBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear Normal-Graph to Directional Approximate Reflection Symmetry Bridge

Standard-Lean-axioms bridge connecting sharp linear `C¹` Euclidean normal-graph stability
(`SpaceFormLinearStabilityConclusion .euclidean (n + 1)`) to directional approximate reflection
symmetry across critical moving hyperplanes in every unit direction `ω`:

* `radialProj_norm_sub_le`: radial projection onto `sphere c r` from `{x | r ≤ ‖x - c‖}` is
  `1`-Lipschitz, giving uniform radius bounds `ρ / 2 ≤ r ≤ R ≤ R_max(M_area)`.
* `sphere_lipschitz_of_tangentialGrad`: great-circle integration + Jordan's inequality converts a
  uniform spherical tangential gradient bound `‖∇_τ Ψ‖ ≤ M` into the Euclidean Lipschitz bound
  `|Ψ p' - Ψ p| ≤ (π / 2) M ‖p' - p‖` on `sphere c r`.
* `ray_mem_iff_of_normalGraph`: exact star-shaped ray characterization
  `c + t • u ∈ Ω ↔ t < r + Ψ (c + r • u)` for normal graphs over `sphere c r`.
* `norm_outwardNormal_sub_radial_le`: linear normal proximity
  `‖ν (F_amb p) - r⁻¹ • (p - c)‖ ≤ 2√2 M` deduced from tangency along great circles and
  connectedness of `sphere c r` (`1 ≤ n`).
* `exists_directionalApproxSymmetry_of_spaceFormLinear`: combines these bounds
  to prove `|λ_*(ω) - ⟪c, ω⟫| ≤ max C₁ L * δ` and directional approximate reflection symmetry
  in every unit direction `ω`.

## Main results

* `PaperLib.HypersurfaceRigidity.exists_directionalApproxSymmetry_of_spaceFormLinear`:
  derivation of directional approximate reflection symmetry from sharp linear `C¹` Euclidean
  normal-graph stability under standard Lean axioms.
-/

public section

open HypersurfaceRigidity

namespace PaperLib.HypersurfaceRigidity

open MeasureTheory Metric Set
open scoped Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### Auxiliary Geometric and Spherical Calculus Lemmas -/

section LinearGraphToDirectional

private lemma finrank_orth_unit {n : ℕ} {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (ℝ ∙ u)ᗮ = n := by
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (fun h0 : u = 0 ↦ by simp [h0] at hu),
    finrank_euclideanSpace_fin] at h
  omega

private lemma radialProj_norm_sub_le {d : ℕ} {c x y : Euc[d]} {r : ℝ}
    (hr : 0 < r) (hx : r ≤ ‖x - c‖) (hy : r ≤ ‖y - c‖) :
    ‖(c + (r / ‖x - c‖) • (x - c)) - (c + (r / ‖y - c‖) • (y - c))‖ ≤ ‖x - y‖ := by
  set a : Euc[d] := x - c
  set b : Euc[d] := y - c
  have ha : 0 < ‖a‖ := lt_of_lt_of_le hr hx
  have hb : 0 < ‖b‖ := lt_of_lt_of_le hr hy
  set a' : Euc[d] := (r / ‖a‖) • a
  set b' : Euc[d] := (r / ‖b‖) • b
  have hsub1 : (c + a') - (c + b') = a' - b' := by abel
  have hsub2 : x - y = a - b := by dsimp [a, b]; abel
  rw [hsub1, hsub2]
  have ha'_norm : ‖a'‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr ha), div_mul_cancel₀ _ ha.ne']
  have hb'_norm : ‖b'‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hb), div_mul_cancel₀ _ hb.ne']
  have hcs : inner ℝ a b ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
  have hsq : ‖a' - b'‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
    rw [norm_sub_sq_real a' b', norm_sub_sq_real a b, ha'_norm, hb'_norm,
      real_inner_smul_left, real_inner_smul_right]
    have hab : 0 < ‖a‖ * ‖b‖ := mul_pos ha hb
    have hmul : ‖a‖ * ‖b‖ * (‖a‖ ^ 2 - 2 * inner ℝ a b + ‖b‖ ^ 2 -
        (r ^ 2 - 2 * (r / ‖a‖ * (r / ‖b‖ * inner ℝ a b)) + r ^ 2)) =
        ‖a‖ * ‖b‖ * (‖a‖ - ‖b‖) ^ 2 +
          2 * (‖a‖ * ‖b‖ - r ^ 2) * (‖a‖ * ‖b‖ - inner ℝ a b) := by
      field_simp [ha.ne', hb.ne']
      ring
    have hr2 : r ^ 2 ≤ ‖a‖ * ‖b‖ := by nlinarith
    have hnonneg : 0 ≤ ‖a‖ * ‖b‖ * (‖a‖ ^ 2 - 2 * inner ℝ a b + ‖b‖ ^ 2 -
        (r ^ 2 - 2 * (r / ‖a‖ * (r / ‖b‖ * inner ℝ a b)) + r ^ 2)) := by
      rw [hmul]
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have hdiff_nn : 0 ≤ ‖a‖ ^ 2 - 2 * inner ℝ a b + ‖b‖ ^ 2 -
        (r ^ 2 - 2 * (r / ‖a‖ * (r / ‖b‖ * inner ℝ a b)) + r ^ 2) :=
      nonneg_of_mul_nonneg_right hnonneg hab
    linarith
  nlinarith [norm_nonneg (a' - b'), norm_nonneg (a - b)]

private lemma ball_subset_ball_radius_le {n : ℕ} {c₁ c₂ : Euc[n + 1]} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hsub : ball c₁ r₁ ⊆ ball c₂ r₂) : r₁ ≤ r₂ := by
  by_contra hlt; push Not at hlt
  have hr₂ : 0 < r₂ := by
    have hmem : c₁ ∈ ball c₂ r₂ := hsub (mem_ball_self hr₁)
    exact lt_of_le_of_lt dist_nonneg (mem_ball.mp hmem)
  let v : Euc[n + 1] :=
    if h : c₁ = c₂ then e[(0 : Fin (n + 1))] else ‖c₁ - c₂‖⁻¹ • (c₁ - c₂)
  have hv_norm : ‖v‖ = 1 := by
    by_cases h : c₁ = c₂
    · simp [v, h]
    · have hpos : 0 < ‖c₁ - c₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      simp only [v, h, ↓reduceDIte, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
  have hv_inner : 0 ≤ inner ℝ (c₁ - c₂) v := by
    by_cases h : c₁ = c₂
    · simp [h]
    · have hpos : 0 < ‖c₁ - c₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      simp only [v, h, ↓reduceDIte, real_inner_smul_right, real_inner_self_eq_norm_sq]
      positivity
  let t : ℝ := (r₁ + r₂) / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have ht_gt : r₂ < t := by dsimp [t]; linarith
  have ht_lt : t < r₁ := by dsimp [t]; linarith
  have hz_in : c₁ + t • v ∈ ball c₁ r₁ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos, hv_norm, mul_one]
    exact ht_lt
  have hz_out : ‖(c₁ + t • v) - c₂‖ < r₂ := by
    simpa [mem_ball, dist_eq_norm] using hsub hz_in
  have hsq : t ^ 2 ≤ ‖(c₁ + t • v) - c₂‖ ^ 2 := by
    rw [show (c₁ + t • v) - c₂ = (c₁ - c₂) + t • v by abel, norm_add_sq_real, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht_pos, hv_norm, mul_one, real_inner_smul_right]
    nlinarith [sq_nonneg ‖c₁ - c₂‖]
  nlinarith [norm_nonneg ((c₁ + t • v) - c₂)]

private lemma sphere_greatCircle_deriv_bound {n : ℕ} {c u v : Euc[n + 1]} {r M : ℝ}
    {Ψ : Euc[n + 1] → ℝ} {W₁ : Set Euc[n + 1]}
    (hr : 0 < r) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0)
    (hW₁ : IsOpen W₁) (hS₁ : sphere c r ⊆ W₁) (hΨ : ContDiffOn ℝ 2 Ψ W₁)
    (hgrad : ∀ p ∈ sphere c r,
      ‖gradient Ψ p - inner ℝ (gradient Ψ p) (r⁻¹ • (p - c)) • (r⁻¹ • (p - c))‖ ≤ M)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    |Ψ (c + r • (Real.cos θ • u + Real.sin θ • v)) -
      Ψ (c + r • (Real.cos 0 • u + Real.sin 0 • v))| ≤ M * r * θ := by
  let γ : ℝ → Euc[n + 1] := fun t ↦ c + r • (Real.cos t • u + Real.sin t • v)
  change |Ψ (γ θ) - Ψ (γ 0)| ≤ M * r * θ
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  have hγ_mem : ∀ t : ℝ, γ t ∈ sphere c r := fun t ↦ by
    rw [mem_sphere_iff_norm, show γ t - c = r • (Real.cos t • u + Real.sin t • v) by
      dsimp [γ]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hunit : ‖Real.cos t • u + Real.sin t • v‖ = 1 := by
      have hsq : ‖Real.cos t • u + Real.sin t • v‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hu, hv, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
          huv, mul_zero, mul_zero, mul_zero, add_zero]
        exact Real.cos_sq_add_sin_sq t
      nlinarith [norm_nonneg (Real.cos t • u + Real.sin t • v)]
    rw [hunit, mul_one]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (r • ((-Real.sin t) • u + Real.cos t • v)) t :=
    fun t ↦ by
      have h1 := ((Real.hasDerivAt_cos t).smul_const u).fun_add
        ((Real.hasDerivAt_sin t).smul_const v)
      exact (h1.const_smul r).const_add c
  have hcomp_deriv : ∀ t : ℝ,
      HasDerivAt (Ψ ∘ γ) (inner ℝ (gradient Ψ (γ t))
        (r • ((-Real.sin t) • u + Real.cos t • v))) t := fun t ↦ by
    have hΨat : HasGradientAt Ψ (gradient Ψ (γ t)) (γ t) :=
      ((hΨ.contDiffAt (hW₁.mem_nhds (hS₁ (hγ_mem t)))).differentiableAt (by norm_num)).hasGradientAt
    exact (hasGradientAt_iff_hasFDerivAt.mp hΨat).comp_hasDerivAt t (hγ_deriv t)
      |>.congr_deriv InnerProductSpace.toDual_apply_apply
  have hderiv_le : ∀ t : ℝ,
      ‖inner ℝ (gradient Ψ (γ t)) (r • ((-Real.sin t) • u + Real.cos t • v))‖ ≤ M * r := fun t ↦ by
    let n_t : Euc[n + 1] := r⁻¹ • (γ t - c)
    let w_t : Euc[n + 1] := (-Real.sin t) • u + Real.cos t • v
    have hnt_eq : n_t = Real.cos t • u + Real.sin t • v := by
      dsimp only [n_t, γ]
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hnt_w : inner ℝ n_t w_t = 0 := by
      rw [hnt_eq]
      simp only [w_t, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, hv, one_pow, huv, hvu]
      ring
    have hw_norm : ‖w_t‖ = 1 := by
      have hsq : ‖w_t‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_neg, hu, hv, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
          real_inner_smul_right, huv, mul_zero, mul_zero, mul_zero, add_zero]
        exact Real.sin_sq_add_cos_sq t
      nlinarith [norm_nonneg w_t]
    have hinner_eq : inner ℝ (gradient Ψ (γ t)) (r • w_t) =
        r * inner ℝ (gradient Ψ (γ t) - inner ℝ (gradient Ψ (γ t)) n_t • n_t) w_t := by
      rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left, hnt_w, mul_zero, sub_zero]
    rw [hinner_eq, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
    calc
      r * |inner ℝ (gradient Ψ (γ t) - inner ℝ (gradient Ψ (γ t)) n_t • n_t) w_t|
          ≤ r * (‖gradient Ψ (γ t) - inner ℝ (gradient Ψ (γ t)) n_t • n_t‖ * ‖w_t‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hr.le
      _ ≤ r * (M * 1) := by
            rw [hw_norm]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hgrad (γ t) (hγ_mem t)) zero_le_one) hr.le
      _ = M * r := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Ψ ∘ γ)
    (f' := fun t ↦ inner ℝ (gradient Ψ (γ t)) (r • ((-Real.sin t) • u + Real.cos t • v)))
    (s := Icc 0 θ) (C := M * r)
    (fun t _ ↦ (hcomp_deriv t).hasDerivWithinAt)
    (fun t _ ↦ hderiv_le t) (convex_Icc 0 θ) (left_mem_Icc.mpr hθ) (right_mem_Icc.mpr hθ)
  simpa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hθ] using hmvt

private lemma sphere_lipschitz_of_tangentialGrad {n : ℕ} (hn : 1 ≤ n)
    {c p p' : Euc[n + 1]} {r M : ℝ} {Ψ : Euc[n + 1] → ℝ} {W₁ : Set Euc[n + 1]}
    (hr : 0 < r) (hp : p ∈ sphere c r) (hp' : p' ∈ sphere c r)
    (hW₁ : IsOpen W₁) (hS₁ : sphere c r ⊆ W₁) (hΨ : ContDiffOn ℝ 2 Ψ W₁)
    (hgrad : ∀ q ∈ sphere c r,
      ‖gradient Ψ q - inner ℝ (gradient Ψ q) (r⁻¹ • (q - c)) • (r⁻¹ • (q - c))‖ ≤ M) :
    |Ψ p' - Ψ p| ≤ (Real.pi / 2) * M * ‖p' - p‖ := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hgrad p hp)
  let u : Euc[n + 1] := r⁻¹ • (p - c)
  let u' : Euc[n + 1] := r⁻¹ • (p' - c)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      mem_sphere_iff_norm.mp hp, inv_mul_cancel₀ hr.ne']
  have hu' : ‖u'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      mem_sphere_iff_norm.mp hp', inv_mul_cancel₀ hr.ne']
  have hp_eq : p = c + r • u := by simp [u, smul_smul, hr.ne']
  have hp'_eq : p' = c + r • u' := by simp [u', smul_smul, hr.ne']
  by_cases heq : u' = u
  · have hpp' : p' = p := by rw [hp'_eq, heq, ← hp_eq]
    rw [hpp', sub_self, abs_zero]
    positivity
  · by_cases hneg : u' = -u
    · have hdim : 0 < Module.finrank ℝ (ℝ ∙ u)ᗮ := by rw [finrank_orth_unit hu]; omega
      obtain ⟨⟨v₀, hv₀⟩, hv₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdim
      have hv₀' : v₀ ≠ 0 := fun h ↦ hv₀_ne (Subtype.ext h)
      have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀'
      let v : Euc[n + 1] := ‖v₀‖⁻¹ • v₀
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₀_pos),
          inv_mul_cancel₀ hv₀_pos.ne']
      have huv : inner ℝ u v = 0 := by
        rw [real_inner_smul_right, real_inner_comm,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv₀, mul_zero]
      have hbd := sphere_greatCircle_deriv_bound hr hu hv huv hW₁ hS₁ hΨ hgrad Real.pi
        Real.pi_pos.le
      have hγ0 : c + r • (Real.cos 0 • u + Real.sin 0 • v) = p := by
        simp [hp_eq]
      have hγπ : c + r • (Real.cos Real.pi • u + Real.sin Real.pi • v) = p' := by
        simp [hp'_eq, hneg]
      have hdist : ‖p' - p‖ = 2 * r := by
        rw [hp'_eq, hp_eq, hneg, show (c + r • -u) - (c + r • u) = (-(2 * r)) • u by module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), hu, mul_one]
      rw [hγ0, hγπ] at hbd
      rw [hdist]
      linarith
    · let α : ℝ := inner ℝ u u'
      have hu'u : inner ℝ u' u = α := by rw [real_inner_comm]
      have hα_abs : |α| ≤ 1 := by
        simpa [hu, hu'] using abs_real_inner_le_norm u u'
      have hα_lt1 : α < 1 := lt_of_le_of_ne (abs_le.mp hα_abs).2 fun h1 ↦ by
        have hsq : ‖u' - u‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hu', hu, hu'u, h1]; ring
        exact heq (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
      have hα_gt : -1 < α := lt_of_le_of_ne (abs_le.mp hα_abs).1 fun h1 ↦ by
        have hsq : ‖u' + u‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, hu', hu, hu'u, ← h1]; ring
        exact hneg (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
      let θ : ℝ := Real.arccos α
      have hθ_pos : 0 < θ := Real.arccos_pos.mpr hα_lt1
      have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr hα_gt
      have hcos : Real.cos θ = α := Real.cos_arccos hα_gt.le hα_lt1.le
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      let w : Euc[n + 1] := u' - α • u
      have hw_sq : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
        rw [norm_sub_sq_real, hu', norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
          real_inner_smul_right, hu'u, ← hcos]
        linarith [Real.sin_sq_add_cos_sq θ]
      have hw_norm : ‖w‖ = Real.sin θ := by
        nlinarith [norm_nonneg w, hsin_pos]
      let v : Euc[n + 1] := (Real.sin θ)⁻¹ • w
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin_pos), hw_norm,
          inv_mul_cancel₀ hsin_pos.ne']
      have huv : inner ℝ u v = 0 := by
        have h1 : inner ℝ u w = 0 := by
          dsimp only [w]
          rw [inner_sub_right,
            show inner ℝ u (α • u) = α * inner ℝ u u from real_inner_smul_right _ _ _,
            real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
            show inner ℝ u u' = α from rfl, sub_self]
        dsimp only [v]
        rw [real_inner_smul_right, h1, mul_zero]
      have hbd := sphere_greatCircle_deriv_bound hr hu hv huv hW₁ hS₁ hΨ hgrad θ hθ_pos.le
      have hγ0 : c + r • (Real.cos 0 • u + Real.sin 0 • v) = p := by simp [hp_eq]
      have hγθ : c + r • (Real.cos θ • u + Real.sin θ • v) = p' := by
        have hdecomp : Real.cos θ • u + Real.sin θ • v = u' := by
          simp only [v, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, hcos, w]
          abel
        rw [hdecomp, ← hp'_eq]
      rw [hγ0, hγθ] at hbd
      have hchord_sq : ‖p' - p‖ ^ 2 = (2 * r * Real.sin (θ / 2)) ^ 2 := by
        rw [hp'_eq, hp_eq, show (c + r • u') - (c + r • u) = r • (u' - u) by module,
          norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, norm_sub_sq_real, hu', hu,
          hu'u, ← hcos]
        have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
          have h := Real.cos_two_mul' (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at h
          linarith [Real.sin_sq_add_cos_sq (θ / 2)]
        rw [hcos2]; ring
      have hsin_half_pos : 0 ≤ Real.sin (θ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hchord : ‖p' - p‖ = 2 * r * Real.sin (θ / 2) := by
        nlinarith [norm_nonneg (p' - p), mul_nonneg (by positivity : 0 ≤ 2 * r) hsin_half_pos]
      have hjordan : 2 / Real.pi * (θ / 2) ≤ Real.sin (θ / 2) :=
        Real.mul_le_sin (by linarith) (by linarith)
      have hrθ_le : r * θ ≤ (Real.pi / 2) * ‖p' - p‖ := by
        rw [hchord]
        have h1 : (2 / Real.pi) * (r * θ) ≤ 2 * r * Real.sin (θ / 2) := by
          have := mul_le_mul_of_nonneg_left hjordan (by positivity : 0 ≤ 2 * r)
          linarith
        have hpi : 0 < Real.pi := Real.pi_pos
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.pi / 2)
        have h3 : (Real.pi / 2) * ((2 / Real.pi) * (r * θ)) = r * θ := by
          field_simp [hpi.ne']
        linarith
      calc
        |Ψ p' - Ψ p| ≤ M * (r * θ) := by linarith
        _ ≤ M * ((Real.pi / 2) * ‖p' - p‖) := mul_le_mul_of_nonneg_left hrθ_le hM0
        _ = (Real.pi / 2) * M * ‖p' - p‖ := by ring

private lemma ray_mem_iff_of_normalGraph {n : ℕ} {Ω : Set Euc[n + 1]} {c : Euc[n + 1]}
    {r R : ℝ} {Ψ : Euc[n + 1] → ℝ} {F_amb G_amb : Euc[n + 1] → Euc[n + 1]}
    (hΩopen : IsOpen Ω) (hr : 0 < r) (hsub : ball c r ⊆ Ω) (hsup : Ω ⊆ ball c R)
    (hFeq : ∀ p ∈ sphere c r, F_amb p = p + Ψ p • (r⁻¹ • (p - c)))
    (hFmap : Set.MapsTo F_amb (sphere c r) (frontier Ω))
    (hGmap : Set.MapsTo G_amb (frontier Ω) (sphere c r))
    (hRinv : Set.RightInvOn G_amb F_amb (frontier Ω))
    (hΨpos : ∀ p ∈ sphere c r, 0 < r + Ψ p)
    {u : Euc[n + 1]} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    c + t • u ∈ Ω ↔ t < r + Ψ (c + r • u) := by
  let p₀ : Euc[n + 1] := c + r • u
  have hp₀ : p₀ ∈ sphere c r := by
    rw [mem_sphere_iff_norm, show p₀ - c = r • u by dsimp [p₀]; abel, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
  set ρu : ℝ := r + Ψ p₀
  have hρu_pos : 0 < ρu := hΨpos p₀ hp₀
  have hF_p₀ : F_amb p₀ = c + ρu • u := by
    rw [hFeq p₀ hp₀]
    have : r⁻¹ • (p₀ - c) = u := by simp [p₀, smul_smul, hr.ne']
    rw [this]; dsimp [p₀, ρu]; module
  have hfr_iff : ∀ s : ℝ, 0 ≤ s → (c + s • u ∈ frontier Ω ↔ s = ρu) := fun s hs ↦ by
    constructor
    · intro hfr
      have hq : G_amb (c + s • u) ∈ sphere c r := hGmap hfr
      have hFq : F_amb (G_amb (c + s • u)) = c + s • u := hRinv hfr
      let q := G_amb (c + s • u)
      let v := r⁻¹ • (q - c)
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
          mem_sphere_iff_norm.mp hq, inv_mul_cancel₀ hr.ne']
      have hq_eq : q = c + r • v := by simp [v, smul_smul, hr.ne']
      have hFq_eq : F_amb q = c + (r + Ψ q) • v := by
        rw [hFeq q hq, show r⁻¹ • (q - c) = v from rfl]
        calc
          q + Ψ q • v = (c + r • v) + Ψ q • v := by rw [← hq_eq]
          _ = c + (r + Ψ q) • v := by module
      have hvec : s • u = (r + Ψ q) • v := by
        have h : c + (r + Ψ q) • v = c + s • u := hFq_eq.symm.trans hFq
        exact (add_left_cancel h).symm
      have hnorm : s = r + Ψ q := by
        have h := congrArg norm hvec
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
          abs_of_pos (hΨpos q hq), hu, hv, mul_one, mul_one] at h
        exact h
      have hs_pos : 0 < s := hnorm.symm ▸ hΨpos q hq
      have huv : u = v := by
        have h1 : s • u = s • v := hnorm ▸ hvec
        exact smul_right_injective Euc[n + 1] hs_pos.ne' h1
      have hqp : q = p₀ := by rw [hq_eq, ← huv]
      rw [hnorm, hqp]
    · rintro rfl; rw [← hF_p₀]; exact hFmap hp₀
  have hρu_le_R : ρu ≤ R := by
    have hcl : c + ρu • u ∈ closedBall c R :=
      closure_minimal (hsup.trans ball_subset_closedBall) isClosed_closedBall
        (frontier_subset_closure ((hfr_iff ρu hρu_pos.le).mpr rfl))
    simpa [mem_closedBall, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρu_pos, hu]
      using hcl
  have hline : Continuous (fun s : ℝ ↦ c + s • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hsubset_of_conn : ∀ {S : Set Euc[n + 1]}, IsPreconnected S → Disjoint S (frontier Ω) →
      (S ∩ Ω).Nonempty → S ⊆ Ω := fun {S} hS hdisj hne x hx ↦ by
    classical
    by_contra hxΩ
    have hcl : ∀ y ∈ S, y ∉ Ω → y ∈ (closure Ω)ᶜ := fun y hy hyΩ h ↦
      Set.disjoint_left.mp hdisj hy ⟨h, hΩopen.interior_eq.symm ▸ hyΩ⟩
    rcases hS Ω (closure Ω)ᶜ hΩopen isClosed_closure.isOpen_compl
      (fun y hy ↦ if hyΩ : y ∈ Ω then Or.inl hyΩ else Or.inr (hcl y hy hyΩ))
      hne ⟨x, hx, hcl x hx hxΩ⟩ with ⟨_, _, hyΩ, hycl⟩
    exact hycl (subset_closure hyΩ)
  constructor
  · intro htΩ
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact ((hfr_iff ρu hρu_pos.le).mpr rfl).2 (hΩopen.interior_eq.symm ▸ htΩ)
    · have hS : IsPreconnected ((fun s : ℝ ↦ c + s • u) '' Ioi ρu) :=
        isPreconnected_Ioi.image _ hline.continuousOn
      have hdisj : Disjoint ((fun s : ℝ ↦ c + s • u) '' Ioi ρu) (frontier Ω) := by
        rw [Set.disjoint_left]
        rintro _ ⟨s, hs, rfl⟩ hfr
        exact ne_of_gt hs ((hfr_iff s (lt_trans hρu_pos hs).le).mp hfr)
      have hsub_all := hsubset_of_conn hS hdisj ⟨c + t • u, ⟨t, hgt, rfl⟩, htΩ⟩
      have hR1_gt : ρu < R + 1 := by linarith
      have hout : c + (R + 1) • u ∈ Ω := hsub_all ⟨R + 1, hR1_gt, rfl⟩
      have hltR : ‖(c + (R + 1) • u) - c‖ < R := by
        simpa [mem_ball, dist_eq_norm] using hsup hout
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < R + 1), hu, mul_one] at hltR
      linarith
  · intro htlt
    have hS : IsPreconnected ((fun s : ℝ ↦ c + s • u) '' Ico 0 ρu) :=
      isPreconnected_Ico.image _ hline.continuousOn
    have hdisj : Disjoint ((fun s : ℝ ↦ c + s • u) '' Ico 0 ρu) (frontier Ω) := by
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ hfr
      exact ne_of_lt hs.2 ((hfr_iff s hs.1).mp hfr)
    have h0 : c + (0 : ℝ) • u ∈ Ω := by
      simpa using hsub (mem_ball_self hr)
    exact hsubset_of_conn hS hdisj ⟨c + (0 : ℝ) • u, ⟨0, ⟨le_rfl, hρu_pos⟩, rfl⟩, h0⟩
      ⟨t, ⟨ht, htlt⟩, rfl⟩

private lemma norm_outwardNormal_sub_radial_le {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ} {c : Euc[n + 1]}
    {r ρ M : ℝ} {Ψ : Euc[n + 1] → ℝ} {W₁ : Set Euc[n + 1]}
    {F_amb G_amb : Euc[n + 1] → Euc[n + 1]}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasMeanCurvature Ω ν H)
    (hρ : HasTouchingBallCondition Ω ρ) (hr : 0 < r) (hsub : ball c r ⊆ Ω)
    (hW₁ : IsOpen W₁) (hS₁ : sphere c r ⊆ W₁) (hΨ : ContDiffOn ℝ 2 Ψ W₁)
    (hF : ContDiffOn ℝ 2 F_amb W₁)
    (hFeq : ∀ p ∈ sphere c r, F_amb p = p + Ψ p • (r⁻¹ • (p - c)))
    (hFmap : Set.MapsTo F_amb (sphere c r) (frontier Ω))
    (hGmap : Set.MapsTo G_amb (frontier Ω) (sphere c r))
    (hRinv : Set.RightInvOn G_amb F_amb (frontier Ω))
    (hΨ_half : ∀ p ∈ sphere c r, r / 2 ≤ r + Ψ p)
    (hgrad : ∀ p ∈ sphere c r,
      ‖gradient Ψ p - inner ℝ (gradient Ψ p) (r⁻¹ • (p - c)) • (r⁻¹ • (p - c))‖ ≤ M)
    (hM_small : 2 * M ≤ 1 / 2) :
    ∀ p ∈ sphere c r, ‖ν (F_amb p) - r⁻¹ • (p - c)‖ ≤ 2 * Real.sqrt 2 * M := by
  have hν : IsOutwardUnitNormal Ω ν := hH.1
  have hM0 : 0 ≤ M := by
    obtain ⟨p₀, hp₀⟩ : (sphere c r).Nonempty :=
      ⟨c + r • e[(0 : Fin (n + 1))], by
        rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr]; simp⟩
    exact le_trans (norm_nonneg _) (hgrad p₀ hp₀)
  -- Step 1: Bound the tangential component w(p) = ν(F_amb p) - ⟪ν(F_amb p), u⟫ • u by 2 * M
  have htan : ∀ p ∈ sphere c r,
      let u := r⁻¹ • (p - c)
      ‖ν (F_amb p) - inner ℝ (ν (F_amb p)) u • u‖ ≤ 2 * M := by
    intro p hp u
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
        mem_sphere_iff_norm.mp hp, inv_mul_cancel₀ hr.ne']
    have hyfr : F_amb p ∈ frontier Ω := hFmap hp
    have hν1 : ‖ν (F_amb p)‖ = 1 := (hν (F_amb p) hyfr).1
    let w : Euc[n + 1] := ν (F_amb p) - inner ℝ (ν (F_amb p)) u • u
    change ‖w‖ ≤ 2 * M
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero]; positivity
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let v : Euc[n + 1] := ‖w‖⁻¹ • w
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
          inv_mul_cancel₀ hw_pos.ne']
      have huv : inner ℝ u v = 0 := by
        rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm (ν _) u,
          sub_self, mul_zero]
      have hνv : inner ℝ (ν (F_amb p)) v = ‖w‖ := by
        calc
          inner ℝ (ν (F_amb p)) v
              = inner ℝ (w + inner ℝ (ν (F_amb p)) u • u) v := by congr 1; dsimp [w]; abel
          _ = inner ℝ w v := by rw [inner_add_left, real_inner_smul_left, huv, mul_zero, add_zero]
          _ = ‖w‖ := by
                rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
                  inv_mul_cancel_left₀ hw_pos.ne']
      let γ : ℝ → Euc[n + 1] := fun t ↦ c + r • (Real.cos t • u + Real.sin t • v)
      have hγ_mem : ∀ t, γ t ∈ sphere c r := fun t ↦ by
        rw [mem_sphere_iff_norm, show γ t - c = r • (Real.cos t • u + Real.sin t • v) by
          dsimp [γ]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        have hsq : ‖Real.cos t • u + Real.sin t • v‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul (Real.cos t) u, norm_smul (Real.sin t) v,
            Real.norm_eq_abs, Real.norm_eq_abs, hu, hv, mul_one, mul_one, sq_abs, sq_abs,
            real_inner_smul_left, real_inner_smul_right, huv, mul_zero, mul_zero, mul_zero,
            add_zero]
          exact Real.cos_sq_add_sin_sq t
        have h1 : ‖Real.cos t • u + Real.sin t • v‖ = 1 := by
          nlinarith [norm_nonneg (Real.cos t • u + Real.sin t • v)]
        rw [h1, mul_one]
      have hγ0 : γ 0 = p := by
        simp [γ, u, smul_smul, hr.ne']
      have hdir_deriv : HasDerivAt (fun t : ℝ ↦ Real.cos t • u + Real.sin t • v) v 0 := by
        have h1 := ((Real.hasDerivAt_cos 0).smul_const u).fun_add
          ((Real.hasDerivAt_sin 0).smul_const v)
        refine h1.congr_deriv ?_
        simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add]
      have hγd : HasDerivAt γ (r • v) 0 := (hdir_deriv.const_smul r).const_add c
      have hΨγ : HasDerivAt (Ψ ∘ γ) (inner ℝ (gradient Ψ p) (r • v)) 0 := by
        have hΨat : HasGradientAt Ψ (gradient Ψ p) p :=
          ((hΨ.contDiffAt (hW₁.mem_nhds (hS₁ hp))).differentiableAt (by norm_num)).hasGradientAt
        have hcomp := (hγ0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hΨat).comp_hasDerivAt 0 hγd
        refine hcomp.congr_deriv ?_
        rw [InnerProductSpace.toDual_apply_apply, hγ0]
      have hα_eq : ∀ t, F_amb (γ t) = c + (r + Ψ (γ t)) • (Real.cos t • u + Real.sin t • v) :=
        fun t ↦ by
          rw [hFeq (γ t) (hγ_mem t)]
          have hrad : r⁻¹ • (γ t - c) = Real.cos t • u + Real.sin t • v := by
            dsimp only [γ]
            rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
          rw [hrad]; dsimp only [γ]; module
      let α : ℝ → Euc[n + 1] := fun t ↦ F_amb (γ t)
      have hαd : HasDerivAt α
          (inner ℝ (gradient Ψ p) (r • v) • u + (r + Ψ p) • v) 0 := by
        have hfun : α = fun t ↦ c + (r + (Ψ ∘ γ) t) • (Real.cos t • u + Real.sin t • v) :=
          funext hα_eq
        rw [hfun]
        have h1 : HasDerivAt (fun t ↦ r + (Ψ ∘ γ) t) (inner ℝ (gradient Ψ p) (r • v)) 0 :=
          hΨγ.const_add r
        have h3 := (h1.smul hdir_deriv).const_add c
        refine h3.congr_deriv ?_
        simp only [Function.comp_apply, hγ0, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
          add_zero]
        abel
      rcases hν (F_amb p) hyfr with ⟨-, U, hU, hyU, φ, hφcd, -, hφfr, -, hν_eq⟩
      have hα0 : α 0 = F_amb p := by simp [α, hγ0]
      have hφα_zero : (φ ∘ α) =ᶠ[𝓝 0] (fun _ ↦ (0 : ℝ)) := by
        have hnhds : α ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
          hαd.continuousAt.preimage_mem_nhds (hα0.symm ▸ hU.mem_nhds hyU)
        filter_upwards [hnhds] with t htU
        exact (hφfr (α t) htU).mp (hFmap (hγ_mem t))
      have hφ_grad : HasGradientAt φ (gradient φ (F_amb p)) (F_amb p) :=
        ((hφcd.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by norm_num)).hasGradientAt
      have h0 : inner ℝ (gradient φ (F_amb p))
          (inner ℝ (gradient Ψ p) (r • v) • u + (r + Ψ p) • v) = 0 := by
        have hcomp : HasDerivAt (φ ∘ α)
            (inner ℝ (gradient φ (F_amb p))
              (inner ℝ (gradient Ψ p) (r • v) • u + (r + Ψ p) • v)) 0 := by
          have h1 := (hα0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hφ_grad).comp_hasDerivAt 0 hαd
          refine h1.congr_deriv ?_
          rw [InnerProductSpace.toDual_apply_apply, hα0]
        exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hφα_zero)
      have h0_ν : inner ℝ (ν (F_amb p))
          (inner ℝ (gradient Ψ p) (r • v) • u + (r + Ψ p) • v) = 0 := by
        rw [hν_eq, real_inner_smul_left, h0, mul_zero]
      simp only [inner_add_right, real_inner_smul_right, hνv] at h0_ν
      have hgrad_v : |inner ℝ (gradient Ψ p) v| ≤ M := by
        have h1 : inner ℝ (gradient Ψ p) v =
            inner ℝ (gradient Ψ p - inner ℝ (gradient Ψ p) u • u) v := by
          rw [inner_sub_left, real_inner_smul_left, huv, mul_zero, sub_zero]
        rw [h1]
        exact (abs_real_inner_le_norm _ _).trans (by rw [hv, mul_one]; exact hgrad p hp)
      have hνu_le : |inner ℝ (ν (F_amb p)) u| ≤ 1 := by
        simpa [hν1, hu] using abs_real_inner_le_norm (ν (F_amb p)) u
      have hprod : (r + Ψ p) * ‖w‖ ≤ r * M := by
        have heq : (r + Ψ p) * ‖w‖ =
            -(r * inner ℝ (gradient Ψ p) v * inner ℝ (ν (F_amb p)) u) := by linarith
        have h1 : (r + Ψ p) * ‖w‖ ≤ |r * inner ℝ (gradient Ψ p) v * inner ℝ (ν (F_amb p)) u| := by
          rw [heq]; exact neg_le_abs _
        rw [abs_mul, abs_mul, abs_of_pos hr] at h1
        calc
          (r + Ψ p) * ‖w‖ ≤ r * |inner ℝ (gradient Ψ p) v| * |inner ℝ (ν (F_amb p)) u| := h1
          _ ≤ r * M * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hgrad_v hr.le) hνu_le
                (abs_nonneg _) (by positivity)
          _ = r * M := mul_one _
      have hrΨ := hΨ_half p hp
      nlinarith [norm_nonneg w]
  -- Step 2: Show inner ℝ (ν (F_amb p)) u > 0 everywhere on sphere c r by connectedness
  let s : Euc[n + 1] → ℝ := fun p ↦ inner ℝ (ν (F_amb p)) (r⁻¹ • (p - c))
  have hs_ne : ∀ p ∈ sphere c r, s p ≠ 0 := fun p hp h0 ↦ by
    have hν1 : ‖ν (F_amb p)‖ = 1 := (hν (F_amb p) (hFmap hp)).1
    have hbd := htan p hp
    dsimp only at hbd
    simp only [s] at h0
    rw [h0, zero_smul, sub_zero, hν1] at hbd
    linarith
  have hs_cont : ContinuousOn s (sphere c r) := by
    have hν_cont : ContinuousOn ν (frontier Ω) := by
      intro x hx
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hρ_pos : 0 < ρ := hρ.pos
      refine ⟨ε * ρ / 2, by positivity, fun y hy hxy ↦ ?_⟩
      rw [dist_eq_norm] at hxy ⊢
      have hlip := norm_normal_sub_le_of_touchingBall hΩ.1 hν hρ hy hx
      have h1 : 2 / ρ * ‖y - x‖ < 2 / ρ * (ε * ρ / 2) :=
        mul_lt_mul_of_pos_left hxy (by positivity)
      have h2 : 2 / ρ * (ε * ρ / 2) = ε := by field_simp [hρ_pos.ne']
      linarith
    have hF_cont : ContinuousOn F_amb (sphere c r) := hF.continuousOn.mono hS₁
    have hνF_cont : ContinuousOn (fun p ↦ ν (F_amb p)) (sphere c r) :=
      hν_cont.comp hF_cont hFmap
    have hu_cont : ContinuousOn (fun p : Euc[n + 1] ↦ r⁻¹ • (p - c)) (sphere c r) :=
      ((continuous_id.sub continuous_const).const_smul r⁻¹).continuousOn
    exact hνF_cont.inner hu_cont
  -- Find a maximizer y_max of ‖y - c‖ on closure Ω; enclosing_sphere_meanCurvature_ge gives s = 1
  obtain ⟨y_max, hy_cl, hmax_cl⟩ :=
    hΩ.2.1.isCompact_closure.exists_isMaxOn (hΩ.2.2.1.mono subset_closure)
      ((continuous_id.sub continuous_const).norm).continuousOn
  rcases hΩ.enclosing_sphere_meanCurvature_ge hH (hsub (mem_ball_self hr)) hy_cl
    (fun y hy ↦ hmax_cl hy) with ⟨hy_max, -, hν_ymax, -⟩
  let p_max : Euc[n + 1] := G_amb y_max
  have hp_max : p_max ∈ sphere c r := hGmap hy_max
  have hFp_max : F_amb p_max = y_max := hRinv hy_max
  have hs_max : s p_max = 1 := by
    let u_m : Euc[n + 1] := r⁻¹ • (p_max - c)
    have hu_max : ‖u_m‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
        mem_sphere_iff_norm.mp hp_max, inv_mul_cancel₀ hr.ne']
    have hrad_eq : ‖y_max - c‖⁻¹ • (y_max - c) = u_m := by
      have h1 : y_max - c = (r + Ψ p_max) • u_m := by
        have hp_eq : p_max - c = r • u_m := by simp [u_m, smul_smul, hr.ne']
        calc
          y_max - c = F_amb p_max - c := by rw [hFp_max]
          _ = (p_max + Ψ p_max • u_m) - c := by rw [hFeq p_max hp_max]
          _ = (p_max - c) + Ψ p_max • u_m := by abel
          _ = r • u_m + Ψ p_max • u_m := by rw [hp_eq]
          _ = (r + Ψ p_max) • u_m := by module
      have hpos : 0 < r + Ψ p_max := by linarith [hΨ_half p_max hp_max]
      have hn_eq : ‖y_max - c‖ = r + Ψ p_max := by
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hu_max, mul_one]
      rw [hn_eq, h1, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    simp only [s, hFp_max, hν_ymax, hrad_eq, show r⁻¹ • (p_max - c) = u_m from rfl,
      real_inner_self_eq_norm_sq, hu_max, one_pow]
  have hs_pos : ∀ p ∈ sphere c r, 0 < s p := fun p hp ↦ by
    by_contra hle; push Not at hle
    have hlt : s p < 0 := lt_of_le_of_ne hle (hs_ne p hp)
    have hrank : 1 < Module.rank ℝ Euc[n + 1] := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast Nat.succ_lt_succ hn
    have hpre : IsPreconnected (s '' sphere c r) :=
      (isPreconnected_sphere hrank c r).image s hs_cont
    obtain ⟨q, hq, hsq⟩ := hpre.Icc_subset ⟨p, hp, rfl⟩ ⟨p_max, hp_max, rfl⟩
      ⟨hlt.le, by linarith [hs_max]⟩
    exact hs_ne q hq hsq
  -- Step 3: Conclude ‖ν (F_amb p) - u‖ ≤ 2 * √2 * M
  intro p hp
  let u := r⁻¹ • (p - c)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      mem_sphere_iff_norm.mp hp, inv_mul_cancel₀ hr.ne']
  have hν1 : ‖ν (F_amb p)‖ = 1 := (hν (F_amb p) (hFmap hp)).1
  let w := ν (F_amb p) - s p • u
  have hw_le : ‖w‖ ≤ 2 * M := htan p hp
  have hw_sq : ‖w‖ ^ 2 = 1 - s p ^ 2 := by
    rw [norm_sub_sq_real, hν1, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
      real_inner_smul_right, show inner ℝ (ν (F_amb p)) u = s p from rfl]
    ring
  have hsp_pos : 0 < s p := hs_pos p hp
  have hsp_le1 : s p ≤ 1 := by
    have := real_inner_le_norm (ν (F_amb p)) u
    simpa [s, hν1, hu] using this
  have hdiff_sq : ‖ν (F_amb p) - u‖ ^ 2 ≤ (2 * Real.sqrt 2 * M) ^ 2 := by
    rw [norm_sub_sq_real, hν1, hu, show inner ℝ (ν (F_amb p)) u = s p from rfl]
    have h1 : 1 - 2 * s p + 1 ≤ 2 * (1 - s p ^ 2) := by nlinarith
    have h2 : 1 - s p ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← hw_sq]; exact pow_le_pow_left₀ (norm_nonneg w) hw_le 2
    have hsq2 : (2 * Real.sqrt 2 * M) ^ 2 = 2 * (2 * M) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    linarith
  change ‖ν (F_amb p) - u‖ ≤ 2 * Real.sqrt 2 * M
  have hnonneg : 0 ≤ 2 * Real.sqrt 2 * M := by positivity
  nlinarith [norm_nonneg (ν (F_amb p) - u)]

/-- Standard-Lean-axioms bridge from sharp linear `C¹` Euclidean normal-graph stability
(`SpaceFormLinearStabilityConclusion .euclidean (n + 1)`) to directional approximate reflection
symmetry across critical moving hyperplanes in every unit direction `ω`. -/
theorem exists_directionalApproxSymmetry_of_spaceFormLinear
    {n : ℕ} (hn : 1 ≤ n) {M_invρ M_area ε₁ C₁ : ℝ}
    (hM1 : 0 < M_invρ) (hε₁ : 0 < ε₁) (hC₁ : 0 < C₁) :
    ∃ ε > 0, ε ≤ ε₁ ∧ ∃ C > 0,
      ∀ (Ω : Set Euc[n + 1]) (ν : Euc[n + 1] → Euc[n + 1]) (H : Euc[n + 1] → ℝ) (ρ : ℝ),
        IsC2BoundedDomain n Ω →
        HasNormalizedMeanCurvature n Ω ν H →
        HasTouchingBallCondition Ω ρ →
        ρ⁻¹ ≤ M_invρ →
        euclideanPerimeter n Ω ≤ M_area →
        0 ≤ oscillationOn H (frontier Ω) →
        oscillationOn H (frontier Ω) ≤ ε →
        SpaceFormLinearStabilityConclusion .euclidean (n + 1) C₁ Ω
          (oscillationOn H (frontier Ω)) →
        ∀ ω : Euc[n + 1], ‖ω‖ = 1 →
          ∀ p ∈ frontier Ω, ∃ q ∈ frontier Ω,
            ‖reflectHyperplane ω (criticalMovingParam Ω ω) p - q‖ +
              ‖reflectLinear ω (ν p) - ν q‖ ≤ C * oscillationOn H (frontier Ω) := by
  let R_max : ℝ := 2 * max 1 (M_area / unitBallPerimeter n)
  have hR_max : 0 < R_max := by positivity
  let L : ℝ := (Real.pi / 2) * C₁ * R_max
  have hL : 0 < L := by positivity
  let ε : ℝ := min ε₁ (min ((4 * M_invρ * C₁)⁻¹) ((4 * C₁)⁻¹))
  have hε : 0 < ε := lt_min hε₁ (lt_min (by positivity) (by positivity))
  let C : ℝ := 2 * max C₁ L + (2 + 4 * Real.sqrt 2) * C₁
  have hC : 0 < C := by positivity
  refine ⟨ε, hε, min_le_left _ _, C, hC,
    fun Ω ν H ρ hΩ hH hρ hinv hP hosc0 hosc hlin ω hω ↦ ?_⟩
  set δ : ℝ := oscillationOn H (frontier Ω)
  have hΩopen : IsC2BoundedOpen n Ω := isC2BoundedOpen_of_isC2BoundedDomain hΩ
  have hH_un : HasMeanCurvature Ω ν (fun x ↦ (n : ℝ) * H x) :=
    (hasNormalizedMeanCurvature_iff n Ω ν H).mp hH
  have hlin' : ∃ (c : Euc[n + 1]) (r R : ℝ), 0 < r ∧ r ≤ R ∧
      ball c r ⊆ Ω ∧ Ω ⊆ ball c R ∧ R - r ≤ C₁ * δ ∧
      ∃ (Ψ : Euc[n + 1] → ℝ) (W₁ W₂ : Set Euc[n + 1])
        (F_amb G_amb : Euc[n + 1] → Euc[n + 1]),
        IsOpen W₁ ∧ sphere c r ⊆ W₁ ∧ ContDiffOn ℝ 2 Ψ W₁ ∧
        IsOpen W₂ ∧ frontier Ω ⊆ W₂ ∧
        ContDiffOn ℝ 2 F_amb W₁ ∧ ContDiffOn ℝ 2 G_amb W₂ ∧
        (∀ p ∈ sphere c r, F_amb p = p + Ψ p • (r⁻¹ • (p - c))) ∧
        Set.MapsTo F_amb (sphere c r) (frontier Ω) ∧
        Set.MapsTo G_amb (frontier Ω) (sphere c r) ∧
        Set.LeftInvOn G_amb F_amb (sphere c r) ∧
        Set.RightInvOn G_amb F_amb (frontier Ω) ∧
        (∀ p ∈ sphere c r, |Ψ p| ≤ C₁ * δ ∧
          ‖gradient Ψ p - inner ℝ (gradient Ψ p) (r⁻¹ • (p - c)) • (r⁻¹ • (p - c))‖ ≤
            C₁ * δ) := by
    have hlin_u : ∃ (c : Euc[n + 1]) (r R : ℝ),
        0 < r ∧ r ≤ R ∧
        {p : Euc[n + 1] | dist p c < r} ⊆ Ω ∧
        Ω ⊆ {p : Euc[n + 1] | dist p c < R} ∧
        R - r ≤ C₁ * δ ∧
        ∃ (Ψ : Euc[n + 1] → ℝ) (W₁ W₂ : Set Euc[n + 1])
          (F_amb G_amb : Euc[n + 1] → Euc[n + 1]),
          IsOpen W₁ ∧ (fun p ↦ p) '' {p : Euc[n + 1] | dist p c = r} ⊆ W₁ ∧
          ContDiffOn ℝ 2 Ψ W₁ ∧
          IsOpen W₂ ∧ (fun p ↦ p) '' frontier Ω ⊆ W₂ ∧
          ContDiffOn ℝ 2 F_amb W₁ ∧ ContDiffOn ℝ 2 G_amb W₂ ∧
          (∀ p ∈ {p : Euc[n + 1] | dist p c = r}, F_amb p = p + Ψ p • (r⁻¹ • (p - c))) ∧
          Set.MapsTo F_amb ((fun p ↦ p) '' {p : Euc[n + 1] | dist p c = r})
            ((fun p ↦ p) '' frontier Ω) ∧
          Set.MapsTo G_amb ((fun p ↦ p) '' frontier Ω)
            ((fun p ↦ p) '' {p : Euc[n + 1] | dist p c = r}) ∧
          Set.LeftInvOn G_amb F_amb ((fun p ↦ p) '' {p : Euc[n + 1] | dist p c = r}) ∧
          Set.RightInvOn G_amb F_amb ((fun p ↦ p) '' frontier Ω) ∧
          (∀ p ∈ {p : Euc[n + 1] | dist p c = r}, |Ψ p| ≤ C₁ * δ ∧
            ‖gradient Ψ p - inner ℝ (gradient Ψ p) (r⁻¹ • (p - c)) • (r⁻¹ • (p - c))‖ ≤
              C₁ * δ) :=
      (spaceFormLinearStabilityConclusion_iff .euclidean (n + 1) C₁ Ω δ).mp hlin
    rcases hlin_u with ⟨c, r, R, hr, hrR, hsub, hsup, hRr, Ψ, W₁, W₂, F_amb, G_amb,
      hW₁, hS₁, hΨ, hW₂, hS₂, hF, hG, hFeq, hFmap, hGmap, hLinv, hRinv, hbd⟩
    exact ⟨c, r, R, hr, hrR, hsub, hsup, hRr, Ψ, W₁, W₂, F_amb, G_amb,
      hW₁, fun x hx ↦ hS₁ ⟨x, hx, rfl⟩, hΨ,
      hW₂, fun x hx ↦ hS₂ ⟨x, hx, rfl⟩, hF, hG, hFeq,
      fun x hx ↦ by rcases hFmap ⟨x, hx, rfl⟩ with ⟨y, hy, rfl⟩; exact hy,
      fun x hx ↦ by rcases hGmap ⟨x, hx, rfl⟩ with ⟨y, hy, rfl⟩; exact hy,
      fun x hx ↦ hLinv ⟨x, hx, rfl⟩,
      fun x hx ↦ hRinv ⟨x, hx, rfl⟩, hbd⟩
  rcases hlin' with
    ⟨c, r, R, hr, hrR, hsub', hsup', hRr, Ψ, W₁, W₂, F_amb, G_amb,
      hW₁, hS₁', hΨ, -, -, hF, -, hFeq', hFmap', hGmap', -, hRinv', hbd⟩
  have hΨ_bd : ∀ p ∈ sphere c r, |Ψ p| ≤ C₁ * δ := fun p hp ↦ (hbd p hp).1
  have hgrad_bd : ∀ p ∈ sphere c r,
      ‖gradient Ψ p - inner ℝ (gradient Ψ p) (r⁻¹ • (p - c)) • (r⁻¹ • (p - c))‖ ≤ C₁ * δ :=
    fun p hp ↦ (hbd p hp).2
  -- 1. Uniform lower and upper bounds on r and R
  have hρ_pos : 0 < ρ := hρ.pos
  have hρ_ge : M_invρ⁻¹ ≤ ρ := by
    have h1 := inv_anti₀ (inv_pos.mpr hρ_pos) hinv
    rwa [inv_inv] at h1
  have hC₁δ_le : C₁ * δ ≤ ρ / 4 := by
    have h1 : δ ≤ (4 * M_invρ * C₁)⁻¹ := hosc.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : C₁ * δ ≤ (4 * M_invρ)⁻¹ := by
      calc
        C₁ * δ ≤ C₁ * (4 * M_invρ * C₁)⁻¹ := mul_le_mul_of_nonneg_left h1 hC₁.le
        _ = (4 * M_invρ)⁻¹ := by field_simp [hC₁.ne', hM1.ne']
    have h3 : (4 * M_invρ)⁻¹ ≤ ρ / 4 := by
      rw [mul_inv, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hρ_ge (by norm_num)
    exact h2.trans h3
  have hC₁δ_small : 2 * (C₁ * δ) ≤ 1 / 2 := by
    have h1 : δ ≤ (4 * C₁)⁻¹ := hosc.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc
      2 * (C₁ * δ) ≤ 2 * (C₁ * (4 * C₁)⁻¹) := by nlinarith
      _ = 1 / 2 := by field_simp [hC₁.ne']; ring
  have hρ_le_R : ρ ≤ R := by
    obtain ⟨p₀, hp₀⟩ : (sphere c r).Nonempty :=
      ⟨c + r • e[(0 : Fin (n + 1))], by
        rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr]; simp⟩
    rcases (hasTouchingBallCondition_iff.mp hρ).2 (F_amb p₀) (hFmap' hp₀) with
      ⟨⟨c_in, hcin, -⟩, -⟩
    exact ball_subset_ball_radius_le hρ_pos (hcin.trans hsup')
  have hr_ge : ρ / 2 ≤ r := by linarith
  have hΨ_half : ∀ p ∈ sphere c r, r / 2 ≤ r + Ψ p := fun p hp ↦ by
    have h1 := (abs_le.mp (hΨ_bd p hp)).1
    linarith
  have hΨ_pos : ∀ p ∈ sphere c r, 0 < r + Ψ p := fun p hp ↦ by
    linarith [hΨ_half p hp]
  -- Upper bound R ≤ R_max via 1-Lipschitz radial projection onto sphere c r
  have hR_le_max : R ≤ R_max := by
    let π : Euc[n + 1] → Euc[n + 1] := fun y ↦ c + (r / ‖y - c‖) • (y - c)
    have hfr_ge_r : ∀ y ∈ frontier Ω, r ≤ ‖y - c‖ := fun y hy ↦ by
      by_contra hlt; push Not at hlt
      exact hy.2 (hΩopen.1.interior_eq.symm ▸ hsub' (by rwa [mem_ball, dist_eq_norm]))
    have hπ_lip : LipschitzOnWith 1 π (frontier Ω) := by
      intro x hx y hy
      simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal (radialProj_norm_sub_le hr (hfr_ge_r x hx) (hfr_ge_r y hy))
    have hsphere_sub : sphere c r ⊆ π '' frontier Ω := fun p hp ↦ by
      refine ⟨F_amb p, hFmap' hp, ?_⟩
      let u := r⁻¹ • (p - c)
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
          mem_sphere_iff_norm.mp hp, inv_mul_cancel₀ hr.ne']
      have hvec : F_amb p - c = (r + Ψ p) • u := by
        rw [hFeq' p hp]
        have hp_eq : p - c = r • u := by simp [u, smul_smul, hr.ne']
        calc
          p + Ψ p • u - c = (p - c) + Ψ p • u := by abel
          _ = r • u + Ψ p • u := by rw [hp_eq]
          _ = (r + Ψ p) • u := by module
      have hnorm : ‖F_amb p - c‖ = r + Ψ p := by
        rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (hΨ_pos p hp), hu, mul_one]
      dsimp only [π]
      rw [hnorm, hvec, smul_smul, div_mul_cancel₀ _ (hΨ_pos p hp).ne']
      simp [u, smul_smul, hr.ne']
    have hmeas_le : μHE[n] (sphere c r) ≤ μHE[n] (frontier Ω) := by
      calc
        μHE[n] (sphere c r) ≤ μHE[n] (π '' frontier Ω) := measure_mono hsphere_sub
        _ ≤ (1 : ENNReal) ^ n * μHE[n] (frontier Ω) := by
              simp_rw [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def,
                smul_eq_mul]
              rw [mul_left_comm]
              exact mul_le_mul_right
                (by simpa [ENNReal.rpow_natCast] using
                  hπ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg n)) _
        _ = μHE[n] (frontier Ω) := by simp
    have hperim_le : euclideanPerimeter n (ball c r) ≤ euclideanPerimeter n Ω := by
      rw [euclideanPerimeter_def, euclideanPerimeter_def, frontier_ball c hr.ne']
      exact ENNReal.toReal_mono hΩopen.measure_frontier_lt_top.ne hmeas_le
    have hperim_ball : euclideanPerimeter n (ball c r) = r ^ n * unitBallPerimeter n := by
      have h1 : ball c r = c +ᵥ (r • ball (0 : Euc[n + 1]) 1) := by
        ext x; simp only [mem_ball, mem_vadd_set, mem_smul_set, vadd_eq_add, dist_eq_norm, sub_zero]
        refine ⟨fun hx ↦ ⟨r • (r⁻¹ • (x - c)), ⟨r⁻¹ • (x - c), ?_, rfl⟩,
            by rw [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩, fun ⟨_, ⟨y, hy, hy'⟩, hx'⟩ ↦ ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
          exact (inv_mul_lt_iff₀ hr).mpr (by simpa using hx)
        · rw [← hx', ← hy', add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
          simpa using mul_lt_mul_of_pos_left hy hr
      rw [h1, euclideanPerimeter_vadd, euclideanPerimeter_smul n _ hr, unitBallPerimeter_def]
    have hup_pos : 0 < unitBallPerimeter n := unitBallPerimeter_pos n
    have hrn_le : r ^ n ≤ M_area / unitBallPerimeter n := by
      rw [le_div_iff₀ hup_pos]
      linarith
    have hr_le : r ≤ max 1 (M_area / unitBallPerimeter n) := by
      by_cases hr1 : r ≤ 1
      · exact hr1.trans (le_max_left _ _)
      · push Not at hr1
        have hr_le_rn : r ≤ r ^ n := by
          calc
            r = r ^ 1 := (pow_one r).symm
            _ ≤ r ^ n := pow_le_pow_right₀ hr1.le hn
        exact (hr_le_rn.trans hrn_le).trans (le_max_right _ _)
    have hR_le_2r : R ≤ 2 * r := by linarith
    dsimp [R_max]; linarith
  -- 2. Normal proximity on sphere c r
  have hnorm_prox : ∀ p ∈ sphere c r,
      ‖ν (F_amb p) - r⁻¹ • (p - c)‖ ≤ 2 * Real.sqrt 2 * (C₁ * δ) :=
    norm_outwardNormal_sub_radial_le hn hΩopen hH_un hρ hr hsub' hW₁ hS₁' hΨ hF hFeq' hFmap'
      hGmap' hRinv' hΨ_half hgrad_bd hC₁δ_small
  -- 3. Critical moving-plane parameter bound |λ_* - ⟪c, ω⟫| ≤ max C₁ L * δ
  have hray : ∀ {u : Euc[n + 1]}, ‖u‖ = 1 → ∀ {t : ℝ}, 0 ≤ t →
      (c + t • u ∈ Ω ↔ t < r + Ψ (c + r • u)) := fun {_} hu {_} ht ↦
    ray_mem_iff_of_normalGraph hΩopen.1 hr hsub' hsup' hFeq' hFmap' hGmap' hRinv' hΨ_pos hu ht
  have hadm_upper : inner ℝ c ω + L * δ ∈ admissibleMovingParams Ω ω := by
    rw [mem_admissibleMovingParams_iff]
    rintro μ hμ_gt _ _ ⟨x, ⟨hxΩ, hxμ⟩, rfl⟩
    let x' := reflectHyperplane ω μ x
    by_cases hx'in : x' ∈ ball c r
    · exact hsub' hx'in
    · have hx'_ge : r ≤ ‖x' - c‖ := by
        simpa [mem_ball, dist_eq_norm, not_lt] using hx'in
      have hsq : ‖x' - c‖ ^ 2 = ‖x - c‖ ^ 2 + 4 * (μ - inner ℝ x ω) * (μ - inner ℝ c ω) := by
        have heq : x' - c = (x - c) + (2 * (μ - inner ℝ x ω)) • ω := by
          simp [x', reflectHyperplane_def, add_sub_right_comm]
        rw [heq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hω, mul_one, sq_abs,
          real_inner_smul_right, inner_sub_left]; ring
      have hμ_ge_c : inner ℝ c ω < μ := by linarith [mul_nonneg hL.le hosc0]
      have hsq_lt : ‖x' - c‖ ^ 2 < ‖x - c‖ ^ 2 := by nlinarith
      have hx'_lt_x : ‖x' - c‖ < ‖x - c‖ := by
        nlinarith [norm_nonneg (x - c), norm_nonneg (x' - c)]
      have hx_ge : r ≤ ‖x - c‖ := hx'_ge.trans hx'_lt_x.le
      have hx_lt_R : ‖x - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hsup' hxΩ
      have hsum_lt : ‖x - c‖ + ‖x' - c‖ < 2 * R_max := by linarith
      have hdrop : Real.pi * C₁ * δ * (inner ℝ x ω - μ) < ‖x - c‖ - ‖x' - c‖ := by
        have hfactor : (‖x - c‖ - ‖x' - c‖) * (‖x - c‖ + ‖x' - c‖) =
            4 * (inner ℝ x ω - μ) * (μ - inner ℝ c ω) := by linarith
        have h1 : 4 * (inner ℝ x ω - μ) * (L * δ) <
            (‖x - c‖ - ‖x' - c‖) * (‖x - c‖ + ‖x' - c‖) := by
          rw [hfactor]; nlinarith
        have h2 : (‖x - c‖ - ‖x' - c‖) * (‖x - c‖ + ‖x' - c‖) ≤
            (‖x - c‖ - ‖x' - c‖) * (2 * R_max) :=
          mul_le_mul_of_nonneg_left hsum_lt.le (by linarith)
        have h3 : 4 * (inner ℝ x ω - μ) * (L * δ) =
            (Real.pi * C₁ * δ * (inner ℝ x ω - μ)) * (2 * R_max) := by
          dsimp [L]; ring
        have h4 : (Real.pi * C₁ * δ * (inner ℝ x ω - μ)) * (2 * R_max) <
            (‖x - c‖ - ‖x' - c‖) * (2 * R_max) := by linarith
        exact lt_of_mul_lt_mul_right h4 (by positivity)
      let u := ‖x - c‖⁻¹ • (x - c)
      let u' := ‖x' - c‖⁻¹ • (x' - c)
      have hx_pos : 0 < ‖x - c‖ := lt_of_lt_of_le hr hx_ge
      have hx'_pos : 0 < ‖x' - c‖ := lt_of_lt_of_le hr hx'_ge
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
          inv_mul_cancel₀ hx_pos.ne']
      have hu' : ‖u'‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx'_pos),
          inv_mul_cancel₀ hx'_pos.ne']
      let p := c + r • u
      let p' := c + r • u'
      have hp : p ∈ sphere c r := by
        rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr, hu, mul_one]
      have hp' : p' ∈ sphere c r := by
        rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr, hu', mul_one]
      have hpp'_le : ‖p' - p‖ ≤ 2 * (inner ℝ x ω - μ) := by
        have hp_eq : p = c + (r / ‖x - c‖) • (x - c) := by
          simp [p, u, div_eq_mul_inv, smul_smul]
        have hp'_eq : p' = c + (r / ‖x' - c‖) • (x' - c) := by
          simp [p', u', div_eq_mul_inv, smul_smul]
        have h1 : ‖p' - p‖ ≤ ‖x' - x‖ := by
          rw [hp'_eq, hp_eq]
          exact radialProj_norm_sub_le hr hx'_ge hx_ge
        have h2 : ‖x' - x‖ = 2 * (inner ℝ x ω - μ) := by
          rw [show x' - x = (-(2 * (inner ℝ x ω - μ))) • ω by
            simp only [x', reflectHyperplane_def]; module,
            norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), hω, mul_one]
        linarith
      have hΨ_diff : |Ψ p' - Ψ p| ≤ Real.pi * C₁ * δ * (inner ℝ x ω - μ) := by
        have hlip := sphere_lipschitz_of_tangentialGrad hn hr hp hp' hW₁ hS₁' hΨ hgrad_bd
        calc
          |Ψ p' - Ψ p| ≤ (Real.pi / 2) * (C₁ * δ) * ‖p' - p‖ := hlip
          _ ≤ (Real.pi / 2) * (C₁ * δ) * (2 * (inner ℝ x ω - μ)) :=
                mul_le_mul_of_nonneg_left hpp'_le (by positivity)
          _ = Real.pi * C₁ * δ * (inner ℝ x ω - μ) := by ring
      have hx_eq : x = c + ‖x - c‖ • u := by simp [u, smul_smul, hx_pos.ne']
      have hx'_eq : x' = c + ‖x' - c‖ • u' := by simp [u', smul_smul, hx'_pos.ne']
      have hx_lt : ‖x - c‖ < r + Ψ p := (hray hu hx_pos.le).mp (hx_eq ▸ hxΩ)
      have hx'_lt : ‖x' - c‖ < r + Ψ p' := by
        have h1 := (abs_le.mp hΨ_diff).1
        linarith
      change x' ∈ Ω
      rw [hx'_eq]
      exact (hray hu' hx'_pos.le).mpr hx'_lt
  have hadm_lower : ∀ l ∈ admissibleMovingParams Ω ω, inner ℝ c ω - C₁ * δ ≤ l := fun l hl ↦ by
    by_contra hlt; push Not at hlt
    have hl_lt : l < inner ℝ c ω - (R - r) := by linarith
    let μ : ℝ := (l + (inner ℝ c ω - (R - r))) / 2
    have hμ_gt : l < μ := by dsimp only [μ]; linarith
    have hμ_lt_init : μ < initialTangentParam Ω ω := by
      have hball_init : initialTangentParam (ball c r) ω ≤ initialTangentParam Ω ω := by
        refine csSup_le_csSup ?_ (Set.Nonempty.image _ ⟨c, mem_ball_self hr⟩)
          (Set.image_mono hsub')
        obtain ⟨B, hB⟩ := hΩopen.2.1.subset_closedBall (0 : Euc[n + 1])
        refine ⟨B, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        have hyB : ‖y‖ ≤ B := by simpa [mem_closedBall, dist_zero_right] using hB hy
        simpa [hω] using (real_inner_le_norm y ω).trans (by simpa [hω] using hyB)
      rw [initialTangentParam_ball c hr hω] at hball_init
      dsimp only [μ]; linarith
    have hcap := (mem_admissibleMovingParams_iff.mp hl) μ hμ_gt hμ_lt_init
    let η : ℝ := inner ℝ c ω - (R - r) - μ
    have hη_pos : 0 < η := by dsimp [η, μ]; linarith
    let t : ℝ := max (r / 2) (r - η)
    have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hr) (le_max_left _ _)
    have ht_lt : t < r := max_lt (half_lt_self hr) (by linarith)
    let x : Euc[n + 1] := c + t • ω
    have hx_ball : x ∈ ball c r := by
      rw [mem_ball, dist_eq_norm, show x - c = t • ω by dsimp [x]; abel, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht_pos, hω, mul_one]
      exact ht_lt
    have hx_inner : inner ℝ x ω = inner ℝ c ω + t := by
      rw [show x = c + t • ω from rfl, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hω, one_pow, mul_one]
    have hx_cap : x ∈ movingCap Ω ω μ := ⟨hsub' hx_ball, by linarith⟩
    have hrx_lt : ‖reflectHyperplane ω μ x - c‖ < R := by
      simpa [mem_ball, dist_eq_norm] using hsup' (hcap ⟨x, hx_cap, rfl⟩)
    have hvec : reflectHyperplane ω μ x - c = (-(t + 2 * (inner ℝ c ω - μ))) • ω := by
      rw [reflectHyperplane_def, hx_inner]; dsimp [x]; module
    have hnorm : ‖reflectHyperplane ω μ x - c‖ = t + 2 * (inner ℝ c ω - μ) := by
      rw [hvec, norm_smul, Real.norm_eq_abs, hω, mul_one, abs_neg,
        abs_of_pos (by linarith)]
    linarith [le_max_right (r / 2) (r - η)]
  have hcrit_le : criticalMovingParam Ω ω ≤ inner ℝ c ω + L * δ :=
    csInf_le ⟨inner ℝ c ω - C₁ * δ, hadm_lower⟩ hadm_upper
  have hcrit_ge : inner ℝ c ω - C₁ * δ ≤ criticalMovingParam Ω ω :=
    le_csInf ⟨inner ℝ c ω + L * δ, hadm_upper⟩ hadm_lower
  have hcrit_abs : |criticalMovingParam Ω ω - inner ℝ c ω| ≤ max C₁ L * δ := by
    rw [abs_le]
    exact ⟨by nlinarith [le_max_left C₁ L], by nlinarith [le_max_right C₁ L]⟩
  -- 4. Assemble directional approximate reflection symmetry for every p ∈ frontier Ω
  intro p hp
  let p₀ : Euc[n + 1] := G_amb p
  have hp₀ : p₀ ∈ sphere c r := hGmap' hp
  have hFp₀ : F_amb p₀ = p := hRinv' hp
  let u : Euc[n + 1] := r⁻¹ • (p₀ - c)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      mem_sphere_iff_norm.mp hp₀, inv_mul_cancel₀ hr.ne']
  let u' : Euc[n + 1] := reflectLinear ω u
  have hu' : ‖u'‖ = 1 := by rw [norm_reflectLinear hω, hu]
  let p₀' : Euc[n + 1] := c + r • u'
  have hp₀' : p₀' ∈ sphere c r := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, hu', mul_one]
  let q : Euc[n + 1] := F_amb p₀'
  have hq : q ∈ frontier Ω := hFmap' hp₀'
  have hp_eq : p = c + (r + Ψ p₀) • u := by
    have hp₀_eq : p₀ = c + r • u := by simp [u, smul_smul, hr.ne']
    calc
      p = F_amb p₀ := hFp₀.symm
      _ = p₀ + Ψ p₀ • u := hFeq' p₀ hp₀
      _ = (c + r • u) + Ψ p₀ • u := by rw [← hp₀_eq]
      _ = c + (r + Ψ p₀) • u := by module
  have hq_eq : q = c + (r + Ψ p₀') • u' := by
    rw [show q = F_amb p₀' from rfl, hFeq' p₀' hp₀']
    have : r⁻¹ • (p₀' - c) = u' := by simp [p₀', smul_smul, hr.ne']
    rw [this]; dsimp [p₀']; module
  have hrefl_c : reflectHyperplane ω (inner ℝ c ω) p = c + (r + Ψ p₀) • u' := by
    rw [hp_eq, reflectHyperplane_def, inner_add_left, real_inner_smul_left]
    simp only [u', reflectLinear_def]
    module
  have hpos_vec : reflectHyperplane ω (criticalMovingParam Ω ω) p - q =
      (2 * (criticalMovingParam Ω ω - inner ℝ c ω)) • ω + (Ψ p₀ - Ψ p₀') • u' := by
    have hshift : reflectHyperplane ω (criticalMovingParam Ω ω) p =
        reflectHyperplane ω (inner ℝ c ω) p +
          (2 * (criticalMovingParam Ω ω - inner ℝ c ω)) • ω := by
      simp only [reflectHyperplane_def]; module
    rw [hshift, hrefl_c, hq_eq]
    module
  have hpos_bd : ‖reflectHyperplane ω (criticalMovingParam Ω ω) p - q‖ ≤
      (2 * max C₁ L + 2 * C₁) * δ := by
    rw [hpos_vec]
    calc
      ‖(2 * (criticalMovingParam Ω ω - inner ℝ c ω)) • ω + (Ψ p₀ - Ψ p₀') • u'‖
          ≤ ‖(2 * (criticalMovingParam Ω ω - inner ℝ c ω)) • ω‖ + ‖(Ψ p₀ - Ψ p₀') • u'‖ :=
            norm_add_le _ _
      _ = 2 * |criticalMovingParam Ω ω - inner ℝ c ω| + |Ψ p₀ - Ψ p₀'| := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
              abs_of_pos two_pos, hω, hu', mul_one, mul_one]
      _ ≤ 2 * (max C₁ L * δ) + (|Ψ p₀| + |Ψ p₀'|) :=
            add_le_add (by linarith) (abs_sub _ _)
      _ ≤ 2 * (max C₁ L * δ) + (C₁ * δ + C₁ * δ) :=
            add_le_add_right (add_le_add (hΨ_bd p₀ hp₀) (hΨ_bd p₀' hp₀')) _
      _ = (2 * max C₁ L + 2 * C₁) * δ := by ring
  have hnor_bd : ‖reflectLinear ω (ν p) - ν q‖ ≤ 4 * Real.sqrt 2 * C₁ * δ := by
    have h1 : ‖reflectLinear ω (ν p) - u'‖ = ‖ν p - u‖ := by
      rw [show u' = reflectLinear ω u from rfl, ← reflectLinear_sub, norm_reflectLinear hω]
    have h2 : ‖ν p - u‖ ≤ 2 * Real.sqrt 2 * (C₁ * δ) := by
      simpa [hFp₀, u] using hnorm_prox p₀ hp₀
    have h3 : ‖ν q - u'‖ ≤ 2 * Real.sqrt 2 * (C₁ * δ) := by
      have hu'_eq : r⁻¹ • (p₀' - c) = u' := by simp [p₀', smul_smul, hr.ne']
      simpa [q, hu'_eq] using hnorm_prox p₀' hp₀'
    calc
      ‖reflectLinear ω (ν p) - ν q‖
          = ‖(reflectLinear ω (ν p) - u') + (u' - ν q)‖ := by congr 1; abel
      _ ≤ ‖reflectLinear ω (ν p) - u'‖ + ‖u' - ν q‖ := norm_add_le _ _
      _ = ‖ν p - u‖ + ‖ν q - u'‖ := by rw [h1, norm_sub_rev u' (ν q)]
      _ ≤ 2 * Real.sqrt 2 * (C₁ * δ) + 2 * Real.sqrt 2 * (C₁ * δ) := add_le_add h2 h3
      _ = 4 * Real.sqrt 2 * C₁ * δ := by ring
  exact ⟨q, hq, by dsimp [C]; linarith⟩

end LinearGraphToDirectional

end PaperLib.HypersurfaceRigidity
