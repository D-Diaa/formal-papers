module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# The Bishop–Phelps–Bollobás Theorem

Let `E` be a Banach space over `𝕜` (`[RCLike 𝕜]`). Bollobás (1970) strengthened the Bishop–Phelps
density theorem by perturbing an almost-norming pair `(x, f)` in the closed unit balls
simultaneously in primal and dual norms to an exact norming pair `(y, g)` on the unit spheres with
`g y = 1`. By Phelps's variational epigraph-separation method and the sharp universal bound of
Cascales–Guirao–Kadets and Chica–Kadets–Martín–Moreno-Pulido–Rambla-Barreno (2014),
`1 - RCLike.re (f x) < ε ^ 2 / 2` (`ε > 0`) yields `‖y - x‖ < ε` and `‖g - f‖ < ε`, pointwise
sharp on `ℝ × ℝ` for `ε ∈ (0, 1)`, while Hilbert spaces attain `2 * ε ^ 2 - ε ^ 4 / 2` (`ε ≤ √2`),
with `2 * ε ^ 2` sharp on `EuclideanSpace ℝ (Fin 2)` and ruling out `c * ε ^ p` (`p < 2`).

## Main declarations

* `StrongDual.apply_eq_one_iff_re_eq_one`,
  `StrongDual.re_eq_norm_and_apply_eq_norm_of_isMaxOn_closedBall`,
  `StrongDual.norm_eq_one_and_inv_norm_smul_apply_eq_one`,
  `Convex.exists_isMaxOn_re_and_norm_sub_le`: unit-ball attainment and convex support perturbation.
* `StrongDual.exists_norm_eq_one_apply_eq_one_of_norm_le_one`,
  `StrongDual.exists_norm_eq_one_apply_eq_one_of_one_sub_re_lt`,
  `StrongDual.exists_norm_eq_one_apply_eq_one_lt`,
  `StrongDual.exists_norm_eq_one_apply_eq_one_of_gt`,
  `StrongDual.exists_norm_eq_one_norm_apply_eq_one_lt`,
  `StrongDual.exists_norm_eq_one_apply_eq_one_sqrt_two_mul`: sharp Bishop–Phelps–Bollobás theorem
  and distance, real, modulus, and `√(2 * δ)` corollaries.
* `StrongDual.exists_prod_real_one_sub_eq_half_sq_not_lt`,
  `InnerProductSpace.inner_eq_one_iff_eq_of_norm_eq_one`,
  `InnerProductSpace.two_mul_one_sub_re_inner_le_add_norm_sq`,
  `InnerProductSpace.one_sub_re_lt_two_mul_sq_of_apply_eq_one`,
  `InnerProductSpace.exists_norm_eq_one_apply_eq_one_of_lt`,
  `InnerProductSpace.exists_euclidean_fin_two_one_sub_eq_two_mul_sq_not_lt`,
  `InnerProductSpace.not_forall_euclidean_fin_two_rpow_lt_two`: `ℝ × ℝ` sharpness, Hilbert midpoint
  bounds, and `EuclideanSpace ℝ (Fin 2)` quadratic optimality.
-/
public section
open Metric RCLike Set
open scoped InnerProductSpace

private lemma norm_inv_ofReal_smul {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {v : E} (hv : 0 < ‖v‖) : ‖(‖v‖ : 𝕜)⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_ofReal, abs_of_pos hv, inv_mul_cancel₀ hv.ne']

private lemma norm_inv_ofReal_smul_sub {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {v : E} (hv : 0 < ‖v‖) : ‖(‖v‖ : 𝕜)⁻¹ • v - v‖ = |1 - ‖v‖| := by
  rw [show (‖v‖ : 𝕜)⁻¹ • v - v = ((‖v‖⁻¹ - 1 : ℝ) : 𝕜) • v by
    rw [ofReal_sub, ofReal_inv, ofReal_one, sub_smul, one_smul], norm_smul, norm_ofReal]
  conv_rhs => rw [show |1 - ‖v‖| = |(‖v‖⁻¹ - 1) * ‖v‖| by congr 1; field_simp]
  rw [abs_mul, abs_of_pos hv]

/-! ### Unit-ball attainment and quantitative convex support perturbation -/
section UnitBallSupport
namespace StrongDual

section Seminormed
variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On the closed unit balls of `E` and `StrongDual 𝕜 E`, `f x = 1 ↔ RCLike.re (f x) = 1`. -/
theorem apply_eq_one_iff_re_eq_one {f : StrongDual 𝕜 E} {x : E} (hx : ‖x‖ ≤ 1) (hf : ‖f‖ ≤ 1) :
    f x = 1 ↔ re (f x) = 1 := by
  refine ⟨fun h ↦ by simp [h], fun hre ↦ ?_⟩
  have hfx : ‖f x‖ ≤ 1 :=
    (f.le_opNorm x).trans ((mul_le_of_le_one_right (norm_nonneg f) hx).trans hf)
  have hsq : re (f x) ^ 2 + im (f x) ^ 2 = ‖f x‖ ^ 2 := by
    simpa [normSq_apply, sq] using normSq_eq_def' (f x)
  have him : im (f x) = 0 := by nlinarith [norm_nonneg (f x)]
  apply RCLike.ext <;> simp [hre, him]

/-- If `y ∈ closedBall 0 1` maximizes `z ↦ RCLike.re (h z)` on `closedBall 0 1`, then
`RCLike.re (h y) = ‖h‖` and `h y = (‖h‖ : 𝕜)`. -/
theorem re_eq_norm_and_apply_eq_norm_of_isMaxOn_closedBall {h : StrongDual 𝕜 E} {y : E}
    (hy : ‖y‖ ≤ 1) (hmax : IsMaxOn (fun z ↦ re (h z)) (closedBall 0 1) y) :
    re (h y) = ‖h‖ ∧ h y = (‖h‖ : 𝕜) := by
  have h0 : 0 ≤ re (h y) := by simpa using hmax (mem_closedBall_self zero_le_one)
  have hle : ‖h‖ ≤ re (h y) := h.opNorm_le_bound h0 fun w ↦ by
    rcases eq_or_ne ‖w‖ 0 with hw | hw
    · have hhw := h.le_opNorm w; rw [hw, mul_zero] at hhw ⊢; exact hhw
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
      let w₁ : E := (‖w‖ : 𝕜)⁻¹ • w
      obtain ⟨c, hc, hcw⟩ := exists_norm_eq_mul_self (h w₁)
      have hc_le : ‖h w₁‖ ≤ re (h y) := by
        have h1 : re (h (c • w₁)) ≤ re (h y) := hmax <| by
          rw [mem_closedBall_zero_iff, norm_smul, hc, one_mul, norm_inv_ofReal_smul hw_pos]
        rwa [map_smul, smul_eq_mul, ← hcw, ofReal_re] at h1
      have hhw : ‖h w‖ = ‖h w₁‖ * ‖w‖ := by
        rw [show ‖h w₁‖ = ‖w‖⁻¹ * ‖h w‖ by
          rw [map_smul, smul_eq_mul, norm_mul, norm_inv, norm_ofReal, abs_of_pos hw_pos]]
        field_simp
      exact hhw ▸ mul_le_mul_of_nonneg_right hc_le hw_pos.le
  have hhy_le : ‖h y‖ ≤ ‖h‖ := (h.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg h) hy)
  have hre : re (h y) = ‖h‖ := le_antisymm ((re_le_norm _).trans hhy_le) hle
  have hnorm_eq : ‖h y‖ = ‖h‖ := le_antisymm hhy_le (hle.trans (re_le_norm _))
  have hsq : re (h y) ^ 2 + im (h y) ^ 2 = ‖h y‖ ^ 2 := by
    simpa [normSq_apply, sq] using normSq_eq_def' (h y)
  have him : im (h y) = 0 := by nlinarith
  exact ⟨hre, by apply RCLike.ext <;> simp [hre, him]⟩

end Seminormed

section Normed
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If `h ≠ 0` maximizes `z ↦ RCLike.re (h z)` on `closedBall 0 1` at `y` (`‖y‖ ≤ 1`), then
`‖y‖ = 1`, `g = (‖h‖ : 𝕜)⁻¹ • h` satisfies `‖g‖ = 1` and `g y = 1`, and `‖g - h‖ = |1 - ‖h‖|`. -/
theorem norm_eq_one_and_inv_norm_smul_apply_eq_one {h : StrongDual 𝕜 E} (hh : h ≠ 0) {y : E}
    (hy : ‖y‖ ≤ 1) (hmax : IsMaxOn (fun z ↦ re (h z)) (closedBall 0 1) y) :
    ‖y‖ = 1 ∧ ‖(‖h‖ : 𝕜)⁻¹ • h‖ = 1 ∧ ((‖h‖ : 𝕜)⁻¹ • h) y = 1 ∧
      ‖(‖h‖ : 𝕜)⁻¹ • h - h‖ = |1 - ‖h‖| := by
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.2 hh
  obtain ⟨_, hval⟩ := re_eq_norm_and_apply_eq_norm_of_isMaxOn_closedBall hy hmax
  have hhy : ‖h y‖ = ‖h‖ := by rw [hval, norm_ofReal, abs_of_pos hh_pos]
  refine ⟨le_antisymm hy (by nlinarith [h.le_opNorm y]), norm_inv_ofReal_smul hh_pos, ?_,
    norm_inv_ofReal_smul_sub hh_pos⟩
  rw [smul_apply, smul_eq_mul, hval, inv_mul_cancel₀ (ofReal_ne_zero.2 hh_pos.ne')]

end Normed
end StrongDual

/-- **Quantitative convex support perturbation (Phelps–Bollobás epigraph separation).** For any
complete real-convex `C ⊆ E`, `f : StrongDual 𝕜 E` with `RCLike.re ∘ f` bounded above on `C`,
`x ∈ C`, and `s > 0`, there exist `y ∈ C` and `h : StrongDual 𝕜 E` such that
`s * ‖y - x‖ ≤ RCLike.re (f y) - RCLike.re (f x)`, `y` maximizes `RCLike.re ∘ h` on `C`, and
`‖h - f‖ ≤ s`. -/
theorem Convex.exists_isMaxOn_re_and_norm_sub_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {C : Set E} (hconv : Convex ℝ C)
    (hC : IsComplete C) {f : StrongDual 𝕜 E} (hbdd : BddAbove ((fun z ↦ re (f z)) '' C)) {x : E}
    (hx : x ∈ C) {s : ℝ} (hs : 0 < s) :
    ∃ y ∈ C, s * ‖y - x‖ ≤ re (f y) - re (f x) ∧
      ∃ h : StrongDual 𝕜 E, IsMaxOn (fun z ↦ re (h z)) C y ∧ ‖h - f‖ ≤ s := by
  have : CompleteSpace C := hC.completeSpace_coe
  obtain ⟨M, hM⟩ := hbdd
  have hcont : Continuous fun z : C ↦ -re (f z) :=
    (continuous_re.comp (f.continuous.comp continuous_subtype_val)).neg
  obtain ⟨⟨y, hy⟩, hyx, hmin⟩ :=
    hcont.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist
      ⟨-M, by rintro _ ⟨z, rfl⟩; exact neg_le_neg (hM (mem_image_of_mem _ z.2))⟩ hs ⟨x, hx⟩
  simp only [Subtype.dist_eq, dist_eq_norm] at hyx hmin
  have hcone {z : E} (hz : z ∈ C) : re (f (z - y)) ≤ s * ‖z - y‖ := by
    rcases eq_or_ne z y with rfl | hzy
    · simp
    · have hlt := hmin ⟨z, hz⟩ (by simpa [Subtype.ext_iff] using hzy)
      rw [map_sub, map_sub]; linarith
  refine ⟨y, hy, by linarith, ?_⟩
  let F : StrongDual ℝ E := reCLM.comp (f.restrictScalars ℝ)
  have hF (w : E) : F w = re (f w) := rfl
  let U : Set (E × ℝ) := {p | s * ‖p.1‖ - p.2 < 0}
  let V : Set (E × ℝ) := (fun z : E ↦ (z - y, F (z - y))) '' C
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_const.mul continuous_fst.norm).sub continuous_snd) continuous_const
  have hU_conv : Convex ℝ U := by
    simpa [U] using ((((convexOn_univ_norm (E := E)).smul hs.le).comp_linearMap
      (LinearMap.fst ℝ E ℝ)).sub ((LinearMap.snd ℝ E ℝ).concaveOn convex_univ)).convex_lt 0
  have hV_conv : Convex ℝ V := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
    refine ⟨a • z₁ + b • z₂, hconv hz₁ hz₂ ha hb hab, ?_⟩
    have hsub : a • z₁ + b • z₂ - y = a • (z₁ - y) + b • (z₂ - y) := by
      conv_lhs => rw [show y = (a + b) • y by rw [hab, one_smul]]
      module
    ext
    · exact hsub
    · change F (a • z₁ + b • z₂ - y) = a * F (z₁ - y) + b * F (z₂ - y)
      rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hdisj : Disjoint U V := by
    refine disjoint_left.2 ?_; rintro _ hpU ⟨z, hzC, rfl⟩
    simp only [U, mem_ofPred_eq, hF] at hpU; linarith [hcone hzC]
  obtain ⟨L, u, hLU, hLV⟩ := geometric_hahn_banach_open hU_conv hU_open hV_conv hdisj
  have hu_nonpos : u ≤ 0 := (hLV 0 ⟨y, hy, by ext <;> simp⟩).trans L.map_zero.le
  set α : ℝ := -L (0, 1)
  have hL01 : L (0, 1) = -α := by dsimp [α]; ring
  have hα_pos : 0 < α := by linarith [hLU (0, 1) (by simp [U])]
  have hu_zero : u = 0 := by
    refine le_antisymm hu_nonpos ?_; by_contra! hu_neg
    set t₀ : ℝ := -u / (2 * α)
    have hlt := hLU (0, t₀) (by simpa [U] using div_pos (neg_pos.2 hu_neg) (by positivity))
    rw [show ((0 : E), t₀) = t₀ • ((0 : E), (1 : ℝ)) by ext <;> simp, L.map_smul, smul_eq_mul,
      hL01] at hlt
    have hprod : t₀ * -α = u / 2 := by dsimp only [t₀]; field_simp
    linarith
  let L₁ : StrongDual ℝ E := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hL_decomp (w : E) (t : ℝ) : L (w, t) = L₁ w - α * t := by
    rw [show (w, t) = (w, 0) + t • ((0 : E), (1 : ℝ)) by ext <;> simp, map_add, L.map_smul,
      smul_eq_mul, hL01]
    dsimp only [L₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]; ring
  let η : StrongDual ℝ E := α⁻¹ • L₁
  have hη_apply (w : E) : η w = L₁ w / α := by change α⁻¹ * L₁ w = L₁ w / α; ring
  have hη_le (w : E) : η w ≤ s * ‖w‖ := le_of_forall_pos_le_add fun δ hδ ↦ by
    have hlt := hLU (w, s * ‖w‖ + δ) (by simp only [U, mem_ofPred_eq]; linarith)
    rw [hu_zero, hL_decomp] at hlt; rw [hη_apply]; exact ((div_lt_iff₀ hα_pos).2 (by linarith)).le
  have hη_norm : ‖η‖ ≤ s := η.opNorm_le_bound hs.le fun w ↦ by
    have hneg := hη_le (-w); rw [map_neg, norm_neg] at hneg
    exact (Real.norm_eq_abs _).trans_le (abs_le.2 ⟨by linarith, hη_le w⟩)
  let η' : StrongDual 𝕜 E := η.extendRCLike
  refine ⟨f - η', fun z hzC ↦ ?_, ?_⟩
  · have hge := hLV (z - y, F (z - y)) ⟨z, hzC, rfl⟩
    rw [hu_zero, hL_decomp, hF] at hge
    have hle_z : re (f (z - y)) ≤ η (z - y) := by
      rw [hη_apply]; exact (le_div_iff₀ hα_pos).2 (by linarith)
    simp only [mem_ofPred_eq, FunLike.coe_sub, Pi.sub_apply, map_sub,
      show ∀ w, re (η' w) = η w from fun w ↦ by simp [η']]
    rw [map_sub, map_sub, map_sub] at hle_z; linarith
  · rw [show f - η' - f = -η' by abel, norm_neg, StrongDual.norm_extendRCLike]; exact hη_norm

end UnitBallSupport

/-! ### The sharp Bishop–Phelps–Bollobás theorem and corollaries -/
namespace StrongDual

section Banach
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- **The Bishop–Phelps–Bollobás theorem (sharp unit-ball form).** On a nontrivial Banach space `E`
over `𝕜`, if `ε > 0`, `‖x‖ ≤ 1`, `‖f‖ ≤ 1`, and `1 - RCLike.re (f x) < ε ^ 2 / 2`, there exist
`y : E` and `g : StrongDual 𝕜 E` with `‖y‖ = 1`, `‖g‖ = 1`, `g y = 1`, `‖y - x‖ < ε`, and
`‖g - f‖ < ε`. -/
theorem exists_norm_eq_one_apply_eq_one_of_norm_le_one [Nontrivial E] {ε : ℝ} (hε : 0 < ε)
    {x : E} (hx : ‖x‖ ≤ 1) {f : StrongDual 𝕜 E} (hf : ‖f‖ ≤ 1)
    (hfx : 1 - re (f x) < ε ^ 2 / 2) :
    ∃ (y : E) (g : StrongDual 𝕜 E),
      ‖y‖ = 1 ∧ ‖g‖ = 1 ∧ g y = 1 ∧ ‖y - x‖ < ε ∧ ‖g - f‖ < ε := by
  rcases lt_or_ge (1 + ‖f‖) ε with hbig | hsmall
  · have hε_gt_one : 1 < ε := by linarith [norm_nonneg f]
    have hy_ex : ∃ y : E, ‖y‖ = 1 ∧ ‖y - x‖ < ε := by
      rcases eq_or_ne x 0 with rfl | hx0
      · obtain ⟨v, hv⟩ := exists_ne (0 : E)
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
        exact ⟨(‖v‖ : 𝕜)⁻¹ • v, norm_inv_ofReal_smul hv_pos, by
          rw [sub_zero, norm_inv_ofReal_smul hv_pos]; exact hε_gt_one⟩
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
        refine ⟨(‖x‖ : 𝕜)⁻¹ • x, norm_inv_ofReal_smul hx_pos, ?_⟩
        rw [norm_inv_ofReal_smul_sub hx_pos, abs_of_nonneg (sub_nonneg.2 hx)]; linarith
    obtain ⟨y, hy1, hyx⟩ := hy_ex
    obtain ⟨g, hg1, hgy⟩ := exists_dual_vector 𝕜 y (by rw [hy1]; exact one_ne_zero)
    rw [hy1, ofReal_one] at hgy
    exact ⟨y, g, hy1, hg1, hgy, hyx, (norm_sub_le g f).trans_lt (by rw [hg1]; exact hbig)⟩
  · let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
    let : IsScalarTower ℝ 𝕜 E := .of_algebraMap_smul fun _ _ ↦ rfl
    set a : ℝ := 1 - ‖f‖
    have ha_nonneg : 0 ≤ a := sub_nonneg.2 hf
    have ha_le : a ≤ 2 - ε := by dsimp only [a]; linarith
    have href_le {w : E} (hw : ‖w‖ ≤ 1) : re (f w) ≤ 1 - a := by
      have h1 := (re_le_norm _).trans
        ((f.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg f) hw))
      dsimp only [a]; linarith
    set c : ℝ := (1 - re (f x) + ε ^ 2 / 2) / 2
    have hc_bounds : 1 - re (f x) < c ∧ c < ε ^ 2 / 2 := by dsimp only [c]; constructor <;> linarith
    have hca_pos : 0 < c - a := by linarith [href_le hx, hc_bounds.1]
    have hc_pos : 0 < c := by linarith
    set lam : ℝ := Real.sqrt (2 * c)
    have hlam_pos : 0 < lam := Real.sqrt_pos.2 (by positivity)
    have hlam_sq : lam ^ 2 = 2 * c := Real.sq_sqrt (by positivity)
    have hlam_lt : lam < ε := by nlinarith [hc_bounds.2]
    have hlam_lt_two : lam < 2 := by linarith
    set s : ℝ := (c - a) / lam
    have hs_pos : 0 < s := div_pos hca_pos hlam_pos
    have hbdd : BddAbove ((fun z ↦ re (f z)) '' closedBall (0 : E) 1) :=
      ⟨1 - a, by rintro _ ⟨z, hz, rfl⟩; exact href_le (mem_closedBall_zero_iff.1 hz)⟩
    obtain ⟨y, hyC, hyx_le, h, hmax, hhf⟩ :=
      (convex_closedBall (0 : E) 1).exists_isMaxOn_re_and_norm_sub_le
        isClosed_closedBall.isComplete hbdd (mem_closedBall_zero_iff.2 hx) hs_pos
    rw [mem_closedBall_zero_iff] at hyC
    have hs_lam : s * lam = c - a := div_mul_cancel₀ _ hlam_pos.ne'
    have hyx_lt : ‖y - x‖ < ε := (lt_of_mul_lt_mul_left
      (by linarith [href_le hyC, hc_bounds.1] : s * ‖y - x‖ < s * lam) hs_pos.le).trans hlam_lt
    have hs_lt_f : s < ‖f‖ := by
      have hdiff_pos : 0 < lam * (1 - a) - (c - a) := by
        rcases le_or_gt lam 1 with hlam1 | hlam1
        · nlinarith
        · rw [show c = lam ^ 2 / 2 by linarith, show lam * (1 - a) - (lam ^ 2 / 2 - a) =
            (lam - 2) ^ 2 / 2 + (2 - lam - a) * (lam - 1) by ring]
          have h2lam : 0 < 2 - lam - a := by linarith
          positivity
      have hdiv_lt : (c - a) / lam < 1 - a := (div_lt_iff₀ hlam_pos).2 (by linarith)
      dsimp only [s, a] at hdiv_lt ⊢; linarith
    have hh_ne : h ≠ 0 := fun hh0 ↦ by rw [hh0, zero_sub, norm_neg] at hhf; linarith
    obtain ⟨hy1, hg1, hgy, hgh⟩ := norm_eq_one_and_inv_norm_smul_apply_eq_one hh_ne hyC hmax
    refine ⟨y, (‖h‖ : 𝕜)⁻¹ • h, hy1, hg1, hgy, hyx_lt, ?_⟩
    have hh_bounds := abs_le.1 ((abs_norm_sub_norm_le h f).trans hhf)
    have habs_one_h : |1 - ‖h‖| ≤ a + s := by
      rw [abs_le]; dsimp only [a]; exact ⟨by linarith, by linarith⟩
    have hgf_le : ‖(‖h‖ : 𝕜)⁻¹ • h - f‖ ≤ a + 2 * s := by
      have htri := norm_sub_le_norm_sub_add_norm_sub ((‖h‖ : 𝕜)⁻¹ • h) h f
      rw [hgh] at htri; linarith
    have ha2s_le : a + 2 * s ≤ lam := by
      refine le_of_mul_le_mul_right ?_ hlam_pos
      rw [show (a + 2 * s) * lam = a * lam + 2 * (s * lam) by ring, hs_lam]; nlinarith
    exact (hgf_le.trans ha2s_le).trans_lt hlam_lt

/-- **The Bishop–Phelps–Bollobás theorem (unit-sphere functional form).** If `ε > 0`, `‖x‖ ≤ 1`,
`‖f‖ = 1`, and `1 - RCLike.re (f x) < ε ^ 2 / 2`, there exist `y` and `g` with `‖y‖ = 1`,
`‖g‖ = 1`, `g y = 1`, `‖y - x‖ < ε`, and `‖g - f‖ < ε`. -/
theorem exists_norm_eq_one_apply_eq_one_of_one_sub_re_lt {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : ‖x‖ ≤ 1) {f : StrongDual 𝕜 E} (hf : ‖f‖ = 1) (hfx : 1 - re (f x) < ε ^ 2 / 2) :
    ∃ (y : E) (g : StrongDual 𝕜 E),
      ‖y‖ = 1 ∧ ‖g‖ = 1 ∧ g y = 1 ∧ ‖y - x‖ < ε ∧ ‖g - f‖ < ε := by
  have : Nontrivial E := by by_contra! hsub; simp [Subsingleton.elim f 0] at hf
  exact exists_norm_eq_one_apply_eq_one_of_norm_le_one hε hx hf.le hfx

/-- **Distance-to-`1` form of the Bishop–Phelps–Bollobás theorem.** If `ε > 0`, `‖x‖ ≤ 1`,
`‖f‖ = 1`, and `‖1 - f x‖ < ε ^ 2 / 2`, there exist `y` and `g` with `‖y‖ = 1`, `‖g‖ = 1`,
`g y = 1`, `‖y - x‖ < ε`, and `‖g - f‖ < ε`. -/
theorem exists_norm_eq_one_apply_eq_one_lt {ε : ℝ} (hε : 0 < ε) {x : E} (hx : ‖x‖ ≤ 1)
    {f : StrongDual 𝕜 E} (hf : ‖f‖ = 1) (hfx : ‖1 - f x‖ < ε ^ 2 / 2) :
    ∃ (y : E) (g : StrongDual 𝕜 E),
      ‖y‖ = 1 ∧ ‖g‖ = 1 ∧ g y = 1 ∧ ‖y - x‖ < ε ∧ ‖g - f‖ < ε :=
  exists_norm_eq_one_apply_eq_one_of_one_sub_re_lt hε hx hf
    ((by simpa using re_le_norm (1 - f x) : 1 - re (f x) ≤ ‖1 - f x‖).trans_lt hfx)

/-- **Modulus form of the Bishop–Phelps–Bollobás theorem.** On a nontrivial Banach space `E`, if
`ε > 0`, `‖x‖ ≤ 1`, `‖f‖ ≤ 1`, and `1 - ‖f x‖ < ε ^ 2 / 2`, there exist `y` and `g` with
`‖y‖ = 1`, `‖g‖ = 1`, `‖g y‖ = 1`, `‖y - x‖ < ε`, and `‖g - f‖ < ε`. -/
theorem exists_norm_eq_one_norm_apply_eq_one_lt [Nontrivial E] {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : ‖x‖ ≤ 1) {f : StrongDual 𝕜 E} (hf : ‖f‖ ≤ 1) (hfx : 1 - ‖f x‖ < ε ^ 2 / 2) :
    ∃ (y : E) (g : StrongDual 𝕜 E),
      ‖y‖ = 1 ∧ ‖g‖ = 1 ∧ ‖g y‖ = 1 ∧ ‖y - x‖ < ε ∧ ‖g - f‖ < ε := by
  obtain ⟨u, hu, hufx⟩ := exists_norm_eq_mul_self (f x)
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  obtain ⟨y, g', hy1, hg'1, hg'y, hyx, hg'f⟩ :=
    exists_norm_eq_one_apply_eq_one_of_norm_le_one hε hx
      (by rw [norm_smul, hu, one_mul]; exact hf : ‖u • f‖ ≤ 1)
      (by simpa [smul_apply, smul_eq_mul, ← hufx] using hfx)
  refine ⟨y, u⁻¹ • g', hy1, ?_, ?_, hyx, ?_⟩
  · rw [norm_smul, norm_inv, hu, inv_one, one_mul, hg'1]
  · rw [smul_apply, smul_eq_mul, hg'y, mul_one, norm_inv, hu, inv_one]
  · rw [show u⁻¹ • g' - f = u⁻¹ • (g' - u • f) by rw [smul_sub, inv_smul_smul₀ hu_ne],
      norm_smul, norm_inv, hu, inv_one, one_mul]
    exact hg'f

/-- **`√(2 * δ)` modulus form of the Bishop–Phelps–Bollobás theorem.** On a nontrivial Banach space
`E`, if `δ > 0`, `‖x‖ ≤ 1`, `‖f‖ ≤ 1`, and `1 - RCLike.re (f x) < δ`, there exist `y` and `g` with
`‖y‖ = 1`, `‖g‖ = 1`, `g y = 1`, `‖y - x‖ < √(2 * δ)`, and `‖g - f‖ < √(2 * δ)`. -/
theorem exists_norm_eq_one_apply_eq_one_sqrt_two_mul [Nontrivial E] {δ : ℝ} (hδ : 0 < δ) {x : E}
    (hx : ‖x‖ ≤ 1) {f : StrongDual 𝕜 E} (hf : ‖f‖ ≤ 1) (hfx : 1 - re (f x) < δ) :
    ∃ (y : E) (g : StrongDual 𝕜 E),
      ‖y‖ = 1 ∧ ‖g‖ = 1 ∧ g y = 1 ∧
        ‖y - x‖ < Real.sqrt (2 * δ) ∧ ‖g - f‖ < Real.sqrt (2 * δ) :=
  exists_norm_eq_one_apply_eq_one_of_norm_le_one (Real.sqrt_pos.2 (by positivity)) hx hf
    (by rw [Real.sq_sqrt (by positivity)]; linarith)

end Banach

section RealBanach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Real Bishop–Phelps–Bollobás theorem.** On a real Banach space `E`, if `ε > 0`, `‖x‖ ≤ 1`,
`‖f‖ = 1`, and `1 - ε ^ 2 / 2 < f x`, there exist `y` and `g` with `‖y‖ = 1`, `‖g‖ = 1`,
`g y = 1`, `‖y - x‖ < ε`, and `‖g - f‖ < ε`. -/
theorem exists_norm_eq_one_apply_eq_one_of_gt {ε : ℝ} (hε : 0 < ε) {x : E} (hx : ‖x‖ ≤ 1)
    {f : StrongDual ℝ E} (hf : ‖f‖ = 1) (hfx : 1 - ε ^ 2 / 2 < f x) :
    ∃ (y : E) (g : StrongDual ℝ E),
      ‖y‖ = 1 ∧ ‖g‖ = 1 ∧ g y = 1 ∧ ‖y - x‖ < ε ∧ ‖g - f‖ < ε :=
  exists_norm_eq_one_apply_eq_one_of_one_sub_re_lt (𝕜 := ℝ) hε hx hf (by simpa using by linarith)

end RealBanach

/-! ### Exact pointwise sharpness of `ε ^ 2 / 2` on `ℝ × ℝ` -/

/-- **Exact pointwise sharpness of the `ε ^ 2 / 2` threshold on `ℝ × ℝ` (`ℓ^∞_2`).** For every
`ε ∈ (0, 1)`, there exist `x : ℝ × ℝ` and `f : StrongDual ℝ (ℝ × ℝ)` with `‖x‖ = 1`, `‖f‖ = 1`, and
`1 - f x = ε ^ 2 / 2` admitting no `y` and `g` with `‖y‖ = 1`, `‖g‖ = 1`, `g y = 1`, `‖y - x‖ < ε`,
and `‖g - f‖ < ε`. -/
theorem exists_prod_real_one_sub_eq_half_sq_not_lt {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ (x : ℝ × ℝ) (f : StrongDual ℝ (ℝ × ℝ)),
      ‖x‖ = 1 ∧ ‖f‖ = 1 ∧ 1 - f x = ε ^ 2 / 2 ∧
        ¬ ∃ (y : ℝ × ℝ) (g : StrongDual ℝ (ℝ × ℝ)),
          ‖y‖ = 1 ∧ ‖g‖ = 1 ∧ g y = 1 ∧ ‖y - x‖ < ε ∧ ‖g - f‖ < ε := by
  let x : ℝ × ℝ := (1, 1 - ε)
  let f : StrongDual ℝ (ℝ × ℝ) :=
    (1 - ε / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (ε / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf_apply (p : ℝ × ℝ) : f p = (1 - ε / 2) * p.1 + (ε / 2) * p.2 := rfl
  have hx_norm : ‖x‖ = 1 := by
    simp only [x, Prod.norm_def, Real.norm_eq_abs, abs_one]
    rw [abs_of_pos (by linarith)]; exact max_eq_left (by linarith)
  have hf_le : ‖f‖ ≤ 1 := f.opNorm_le_bound zero_le_one fun p ↦ by
    rw [hf_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have htri := abs_add_le ((1 - ε / 2) * p.1) (ε / 2 * p.2)
    rw [abs_mul, abs_mul, abs_of_pos (a := 1 - ε / 2) (by linarith),
      abs_of_pos (a := ε / 2) (by linarith)] at htri
    nlinarith [le_max_left |p.1| |p.2|, le_max_right |p.1| |p.2|]
  have hf_ge : 1 ≤ ‖f‖ := by
    have hle := f.le_opNorm (1, 1)
    rw [show ‖((1 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one, hf_apply] at hle
    norm_num [Real.norm_eq_abs] at hle; linarith
  refine ⟨x, f, hx_norm, le_antisymm hf_le hf_ge, by rw [hf_apply]; dsimp only [x]; ring, ?_⟩
  rintro ⟨y, g, hy1, hg1, hgy, hyx, hgf⟩
  have hy_coords : |y.1| ≤ 1 ∧ |y.2| ≤ 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hy1
    exact ⟨(le_max_left _ _).trans hy1.le, (le_max_right _ _).trans hy1.le⟩
  have hyx_coords : |y.1 - 1| < ε ∧ |y.2 - (1 - ε)| < ε := by
    simp only [x, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at hyx
    exact max_lt_iff.1 hyx
  have hy1_pos : 0 < y.1 := by linarith [(abs_lt.1 hyx_coords.1).1]
  have hy2_lt_one : y.2 < 1 := lt_of_le_of_ne ((le_abs_self _).trans hy_coords.2) fun heq ↦ by
    have h2 := hyx_coords.2
    rw [heq, show 1 - (1 - ε) = ε by ring, abs_of_pos hε₀] at h2; exact lt_irrefl _ h2
  set g₁ : ℝ := g (1, 0)
  set g₂ : ℝ := g (0, 1)
  have hg_decomp (u v : ℝ) : g (u, v) = g₁ * u + g₂ * v := by
    rw [show (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add,
      g.map_smul, g.map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [g₁, g₂]; ring
  have hgy_eq : g₁ * y.1 + g₂ * y.2 = 1 := by
    have h1 := hg_decomp y.1 y.2; rwa [Prod.mk.eta, hgy, eq_comm] at h1
  rcases lt_or_ge 0 g₂ with hg₂_pos | hg₂_nonpos
  · let s₁ : ℝ := if 0 ≤ g₁ then 1 else -1
    have hs₁_abs : |s₁| = 1 := by dsimp only [s₁]; split_ifs <;> simp
    have hs₁_mul : g₁ * s₁ = |g₁| := by
      dsimp only [s₁]; split_ifs with h0
      · rw [mul_one, abs_of_nonneg h0]
      · rw [mul_neg_one, abs_of_neg (not_le.1 h0)]
    have hgs_le : |g₁| + g₂ ≤ 1 := by
      have hle := (le_abs_self _).trans (g.le_opNorm (s₁, 1))
      rwa [show ‖(s₁, (1 : ℝ))‖ = 1 by simp [Prod.norm_def, hs₁_abs], mul_one, hg_decomp,
        hs₁_mul, mul_one, hg1] at hle
    have hg₁y : g₁ * y.1 ≤ |g₁| := (le_abs_self _).trans ((abs_mul g₁ y.1).le.trans
      ((mul_le_mul_of_nonneg_left hy_coords.1 (abs_nonneg _)).trans (mul_one _).le))
    nlinarith
  · rcases lt_or_ge g₁ 0 with hg₁_neg | hg₁_nonneg
    · have hle := (le_abs_self _).trans (g.le_opNorm (0, -1))
      rw [show ‖((0 : ℝ), (-1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one, hg_decomp, mul_zero,
        mul_neg_one, zero_add, hg1] at hle
      nlinarith [(abs_le.1 hy_coords.2).1]
    · have hle := (le_abs_self _).trans ((g - f).le_opNorm (1, -1))
      rw [show ‖((1 : ℝ), (-1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one, sub_apply, hg_decomp,
        hf_apply] at hle
      dsimp only at hle
      nlinarith [(le_abs_self _).trans hy_coords.1, (abs_le.1 hy_coords.2).1]

end StrongDual

/-! ### Hilbert-space uniqueness, sharp midpoint bound, and quadratic optimality -/
namespace InnerProductSpace

section GeneralInnerProduct
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- For unit vectors `y, z` in an inner product space over `𝕜`, `⟪z, y⟫_𝕜 = 1 ↔ y = z`. -/
theorem inner_eq_one_iff_eq_of_norm_eq_one {y z : H} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ⟪z, y⟫_𝕜 = 1 ↔ y = z := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rw [inner_self_eq_norm_sq_to_K, hy, ofReal_one, one_pow]⟩
  have hsq : ‖z - y‖ ^ 2 = 0 := by rw [norm_sub_sq (𝕜 := 𝕜), hz, hy, h, one_re]; ring
  exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))).symm

/-- For unit vectors `x, z` and any `y` in an inner product space,
`2 * (1 - RCLike.re ⟪z, x⟫_𝕜) ≤ (‖y - x‖ + ‖z - y‖) ^ 2`. -/
theorem two_mul_one_sub_re_inner_le_add_norm_sq {x z : H} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (y : H) :
    2 * (1 - re ⟪z, x⟫_𝕜) ≤ (‖y - x‖ + ‖z - y‖) ^ 2 := by
  have htri : ‖z - x‖ ≤ ‖y - x‖ + ‖z - y‖ := by
    rw [add_comm]; exact norm_sub_le_norm_sub_add_norm_sub z y x
  have hsq : ‖z - x‖ ^ 2 = 2 * (1 - re ⟪z, x⟫_𝕜) := by rw [norm_sub_sq (𝕜 := 𝕜), hz, hx]; ring
  nlinarith [norm_nonneg (z - x)]

end GeneralInnerProduct

section CompleteHilbert
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- On a Hilbert space `H`, if `‖x‖ = 1` and `‖f‖ = 1` admit `y` and `g` with `‖y‖ = 1`,
`‖g‖ = 1`, `g y = 1`, `‖y - x‖ < ε`, and `‖g - f‖ < ε`, then `1 - RCLike.re (f x) < 2 * ε ^ 2`. -/
theorem one_sub_re_lt_two_mul_sq_of_apply_eq_one {ε : ℝ} {x y : H} {f g : StrongDual 𝕜 H}
    (hx : ‖x‖ = 1) (hf : ‖f‖ = 1) (hy : ‖y‖ = 1) (hg : ‖g‖ = 1) (hgy : g y = 1)
    (hyx : ‖y - x‖ < ε) (hgf : ‖g - f‖ < ε) :
    1 - re (f x) < 2 * ε ^ 2 := by
  set z : H := (toDual 𝕜 H).symm f
  set w : H := (toDual 𝕜 H).symm g
  have hz : ‖z‖ = 1 := by simp [z, hf]
  have hw : ‖w‖ = 1 := by simp [w, hg]
  have hy_eq_w : y = w := (inner_eq_one_iff_eq_of_norm_eq_one hy hw).1 <| by
    simpa [toDual_apply_apply] using (show toDual 𝕜 H w y = 1 by simpa [w] using hgy)
  have hzy : ‖z - y‖ < ε := by
    rw [hy_eq_w, norm_sub_rev, show ‖w - z‖ = ‖g - f‖ by simp [z, w, ← map_sub]]; exact hgf
  have hfx_eq : ⟪z, x⟫_𝕜 = f x := by
    simpa [toDual_apply_apply] using (show toDual 𝕜 H z x = f x by simp [z])
  have hle := two_mul_one_sub_re_inner_le_add_norm_sq (𝕜 := 𝕜) hx hz y
  rw [hfx_eq] at hle; nlinarith [norm_nonneg (y - x), norm_nonneg (z - y)]

/-- **Sharp Hilbert-space Bishop–Phelps–Bollobás theorem.** On a Hilbert space `H` over `𝕜`, if
`0 < ε ≤ √2`, `‖x‖ = 1`, `‖f‖ = 1`, and `1 - RCLike.re (f x) < 2 * ε ^ 2 - ε ^ 4 / 2`, there exist
`y : H` and `g : StrongDual 𝕜 H` with `‖y‖ = 1`, `‖g‖ = 1`, `g y = 1`, `‖y - x‖ < ε`, and
`‖g - f‖ < ε`. -/
theorem exists_norm_eq_one_apply_eq_one_of_lt {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ Real.sqrt 2)
    {x : H} (hx : ‖x‖ = 1) {f : StrongDual 𝕜 H} (hf : ‖f‖ = 1)
    (hfx : 1 - re (f x) < 2 * ε ^ 2 - ε ^ 4 / 2) :
    ∃ (y : H) (g : StrongDual 𝕜 H),
      ‖y‖ = 1 ∧ ‖g‖ = 1 ∧ g y = 1 ∧ ‖y - x‖ < ε ∧ ‖g - f‖ < ε := by
  have hε_sq : ε ^ 2 ≤ 2 := by rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]; nlinarith
  set z : H := (toDual 𝕜 H).symm f
  have hz : ‖z‖ = 1 := by simp [z, hf]
  set c : ℝ := re ⟪z, x⟫_𝕜
  have hc_lt : 1 - c < 2 * ε ^ 2 - ε ^ 4 / 2 := by
    have hzx_eq : ⟪z, x⟫_𝕜 = f x := by
      simpa [toDual_apply_apply] using (show toDual 𝕜 H z x = f x by simp [z])
    simpa [c, hzx_eq] using hfx
  have hre_xz : re ⟪x, z⟫_𝕜 = c := inner_re_symm (𝕜 := 𝕜) x z
  set r : ℝ := ‖x + z‖
  have hr_sq : r ^ 2 = 2 + 2 * c := by
    dsimp only [r]; rw [norm_add_sq (𝕜 := 𝕜), hx, hz, hre_xz]; ring
  have hr_gt : 2 - ε ^ 2 < r := by nlinarith [norm_nonneg (x + z)]
  have hr_pos : 0 < r := by linarith
  let y : H := (r : 𝕜)⁻¹ • (x + z)
  let g : StrongDual 𝕜 H := toDual 𝕜 H y
  have hy_norm : ‖y‖ = 1 := norm_inv_ofReal_smul hr_pos
  have hgy : g y = 1 := by
    rw [toDual_apply_apply, inner_self_eq_norm_sq_to_K, hy_norm, ofReal_one, one_pow]
  have hmid {u v : H} (hu : ‖u‖ = 1) (huv : u + v = x + z) (hvu : re ⟪v, u⟫_𝕜 = c) :
      ‖y - u‖ < ε := by
    have hre_yu : re ⟪y, u⟫_𝕜 = r / 2 := by
      rw [show y = (r : 𝕜)⁻¹ • (u + v) by dsimp only [y]; rw [huv], inner_smul_left,
        inner_add_left, map_inv₀, conj_ofReal, ← ofReal_inv, re_ofReal_mul, map_add,
        inner_self_eq_norm_sq_to_K, hu, ofReal_one, one_pow, one_re, hvu,
        show 1 + c = r ^ 2 / 2 by linarith]
      field_simp
    have hsq : ‖y - u‖ ^ 2 < ε ^ 2 := by rw [norm_sub_sq (𝕜 := 𝕜), hy_norm, hu, hre_yu]; linarith
    nlinarith [norm_nonneg (y - u)]
  have hgf_lt : ‖g - f‖ < ε := by
    rw [show f = toDual 𝕜 H z by simp [z], show ‖g - toDual 𝕜 H z‖ = ‖y - z‖ by simp [g, ← map_sub]]
    exact hmid hz (add_comm z x) hre_xz
  exact ⟨y, g, hy_norm, by simp [g, hy_norm], hgy, hmid hx rfl rfl, hgf_lt⟩

end CompleteHilbert

section EuclideanSharpness

/-- **Quadratic sharpness on `EuclideanSpace ℝ (Fin 2)`.** For every `ε ∈ (0, 1]`, there exist `x`
and `f` on the unit spheres with `1 - f x = 2 * ε ^ 2` admitting no `y` and `g` with `‖y‖ = 1`,
`‖g‖ = 1`, `g y = 1`, `‖y - x‖ < ε`, and `‖g - f‖ < ε`. -/
theorem exists_euclidean_fin_two_one_sub_eq_two_mul_sq_not_lt {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) :
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      ‖x‖ = 1 ∧ ‖f‖ = 1 ∧ 1 - f x = 2 * ε ^ 2 ∧
        ¬ ∃ (y : EuclideanSpace ℝ (Fin 2)) (g : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
          ‖y‖ = 1 ∧ ‖g‖ = 1 ∧ g y = 1 ∧ ‖y - x‖ < ε ∧ ‖g - f‖ < ε := by
  let x : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![1 - 2 * ε ^ 2, 2 * ε * Real.sqrt (1 - ε ^ 2)]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := toDual ℝ _ e₀
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      rw [show (2 * ε * Real.sqrt (1 - ε ^ 2)) ^ 2 = 4 * ε ^ 2 * Real.sqrt (1 - ε ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by nlinarith)]; ring
    nlinarith [norm_nonneg x]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hfx_eq : 1 - f x = 2 * ε ^ 2 := by
    have h1 : f x = 1 - 2 * ε ^ 2 := by
      simp [f, toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, x, e₀]
    linarith
  refine ⟨x, f, hx_norm, by simp [f, he₀_norm], hfx_eq, fun ⟨y, g, hy1, hg1, hgy, hyx, hgf⟩ ↦ ?_⟩
  have hlt := one_sub_re_lt_two_mul_sq_of_apply_eq_one hx_norm (by simp [f, he₀_norm]) hy1 hg1 hgy
    hyx hgf
  simp only [re_to_real] at hlt; linarith

/-- **Subquadratic exponent obstruction on `EuclideanSpace ℝ (Fin 2)`.** For every `c > 0` and
`p < 2`, no bound of the form `1 - f x < c * ε ^ p` suffices to guarantee the
Bishop–Phelps–Bollobás conclusion across all `ε > 0` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_forall_euclidean_fin_two_rpow_lt_two {c p : ℝ} (hc : 0 < c) (hp₂ : p < 2) :
    ¬ ∀ {ε : ℝ}, 0 < ε →
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
        ‖x‖ = 1 → ‖f‖ = 1 → 1 - f x < c * ε ^ p →
          ∃ (y : EuclideanSpace ℝ (Fin 2)) (g : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
            ‖y‖ = 1 ∧ ‖g‖ = 1 ∧ g y = 1 ∧ ‖y - x‖ < ε ∧ ‖g - f‖ < ε := by
  intro hall
  set t : ℝ := min (1 / 2) (c / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have h2p : 0 < 2 - p := by linarith
  set ε : ℝ := t ^ (2 - p)⁻¹
  have hε₀ : 0 < ε := Real.rpow_pos_of_pos ht_pos _
  obtain ⟨x, f, hx1, hf1, hfx_eq, hnot⟩ := exists_euclidean_fin_two_one_sub_eq_two_mul_sq_not_lt hε₀
    (Real.rpow_le_one ht_pos.le ((min_le_left _ _).trans (by norm_num)) (inv_nonneg.2 h2p.le))
  refine hnot (hall hε₀ x f hx1 hf1 ?_)
  rw [hfx_eq, show 2 * ε ^ 2 = (2 * ε ^ (2 - p)) * ε ^ p by
    rw [mul_assoc, ← Real.rpow_add hε₀, sub_add_cancel, Real.rpow_two],
    show ε ^ (2 - p) = t by rw [← Real.rpow_mul ht_pos.le, inv_mul_cancel₀ h2p.ne', Real.rpow_one]]
  exact mul_lt_mul_of_pos_right (by linarith [min_le_right (1 / 2) (c / 4)])
    (Real.rpow_pos_of_pos hε₀ p)

end EuclideanSharpness
end InnerProductSpace
