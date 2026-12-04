module

public import PaperLib.Geometry.StrebelDessinModuli.ConeStarGluing
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Local Cone Monodromy of Spherical Developing Maps

This module analyzes the half-plane developing map `F` around a conical singularity of arbitrary
weight `β > -1` (cone angle `2π (1 + β)`) of a `ConeSphericalMetric`, proving that its
`2π i`-monodromy `R ∈ SU(2)` can be conjugated by `U ∈ SU(2)` to a diagonal matrix
`diag(a, a⁻¹)` with projective multiplier `a² = exp (2π i β)` and local normal form
`U • F w = exp ((1 + β) * w) * K (s + exp w)` with `K` holomorphic and `K s ≠ 0`. It also
specializes this to the `3π` (`β = 1/2`) case (`trace R = 0`, `R² = -I`,
`U * R * U⁻¹ = ± diag(i, -i)`).

## Main results

* `PaperLib.Geometry.StrebelDessinModuli.exists_halfPlane_devMap_at_cone`: global developing map
  on the logarithmic half-plane `{w | w.re < log r}` around a cone point.
* `PaperLib.Geometry.StrebelDessinModuli.local_cone_monodromy`: local monodromy and normal form
  for arbitrary cone weight `β > -1`.
* `PaperLib.Geometry.StrebelDessinModuli.local_cone_three_pi_monodromy`: specialization to
  `β = 1/2` (`3π` cone angle).

## References

* O. Forster, *Lectures on Riemann Surfaces*, Springer, 1981.
  DOI: `10.1007/978-1-4612-5961-9`.
* A. Eremenko, *Metrics of positive curvature with conic singularities on the sphere*,
  Proc. Amer. Math. Soc. 132 (2004), 3349–3355. DOI: `10.1090/s0002-9939-04-07439-8`.
* M. Umehara and K. Yamada, *Metrics of constant curvature 1 with three conical singularities on
  the 2-sphere*, Illinois J. Math. 44 (2000), 72–94. DOI: `10.1215/ijm/1255984954`.
* G. Mondello and D. Panov, *Spherical metrics with conical singularities on a 2-sphere: angle
  constraints*, Int. Math. Res. Not. IMRN (2016), 4937–4995. DOI: `10.1093/imrn/rnv300`.
-/

public noncomputable section

open Complex Filter Function Matrix Metric OnePoint Set Topology
open scoped Manifold MatrixGroups

namespace PaperLib.Geometry.StrebelDessinModuli

open TauCeti.RiemannSurface

/-! ### 1. Half-Plane Developing Map and General Local Cone Monodromy -/

private lemma convex_re_lt (c : ℝ) : Convex ℝ {w : ℂ | w.re < c} := by
  intro x hx y hy a b ha hb hab
  change (a • x + b • y).re < c
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hx' : x.re < c := hx
  have hy' : y.re < c := hy
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1]; linarith
  · have h1 : a * x.re < a * c := mul_lt_mul_of_pos_left hx' ha'
    have h2 : b * y.re ≤ b * c := mul_le_mul_of_nonneg_left hy'.le hb
    have h3 : a * c + b * c = c := by linear_combination c * hab
    linarith

/-- Pullback of a `ConeSphericalMetric` density to the left half-plane `{w | w.re < log r}` via
the exponential chart `w ↦ s + exp w` admits a global spherical developing map. -/
theorem exists_halfPlane_devMap_at_cone (g : ConeSphericalMetric) {s : ℂ} {r : ℝ} (hr : 0 < r)
    (havoid : ∀ z ∈ ball s r, z ≠ s → (z : OnePoint ℂ) ∉ g.divisor.support) :
    ∃ F : ℂ → OnePoint ℂ,
      IsSphericalDevMap (fun w ↦ g.density (s + Complex.exp w) * ‖Complex.exp w‖ ^ 2)
        F {w : ℂ | w.re < Real.log r} := by
  let H : Set ℂ := {w : ℂ | w.re < Real.log r}
  have hHo : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  have hHconv : Convex ℝ H := convex_re_lt (Real.log r)
  have hw₀ : ((Real.log r - 1 : ℝ) : ℂ) ∈ H := by
    change ((Real.log r - 1 : ℝ) : ℂ).re < Real.log r; simp
  have hexp_mem : ∀ w ∈ H, s + Complex.exp w ∈ ball s r ∧ s + Complex.exp w ≠ s := by
    intro w hw
    refine ⟨?_, by simp [Complex.exp_ne_zero]⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    exact (Real.exp_lt_exp.mpr hw).trans_eq (Real.exp_log hr)
  have hpull : ∀ w ∈ H,
      0 < g.density (s + Complex.exp w) * ‖Complex.exp w‖ ^ 2 ∧
      ContDiffAt ℝ 2 (fun t ↦ Real.log (g.density (s + Complex.exp t) * ‖Complex.exp t‖ ^ 2)) w ∧
      complexLaplacian (fun t ↦ Real.log (g.density (s + Complex.exp t) * ‖Complex.exp t‖ ^ 2)) w =
        -2 * (g.density (s + Complex.exp w) * ‖Complex.exp w‖ ^ 2) := by
    intro w hw
    have ⟨hmb, hne⟩ := hexp_mem w hw
    have hns : ((s + Complex.exp w : ℂ) : OnePoint ℂ) ∉ g.divisor.support := havoid _ hmb hne
    have hpos_ev : ∀ᶠ z in 𝓝 (s + Complex.exp w), 0 < g.density z := by
      filter_upwards [(g.divisor.support.finite_toSet.isClosed.isOpen_compl.preimage
        OnePoint.continuous_coe).mem_nhds hns] with z hz
      exact g.density_pos z hz
    have hf_cd : ContDiffAt ℂ ⊤ (fun t : ℂ ↦ s + Complex.exp t) w :=
      contDiffAt_const.add Complex.contDiff_exp.contDiffAt
    have hder_eq : deriv (fun t : ℂ ↦ s + Complex.exp t) = Complex.exp := funext fun t ↦
      ((Complex.hasDerivAt_exp t).const_add s).deriv
    have hdf : deriv (fun t : ℂ ↦ s + Complex.exp t) w ≠ 0 := by
      rw [hder_eq]; exact Complex.exp_ne_zero w
    have hpb := complexLaplacian_log_pullback (f := fun t : ℂ ↦ s + Complex.exp t)
      hpos_ev (g.smooth_log_density _ hns) hf_cd hdf
    rw [hder_eq] at hpb
    refine ⟨mul_pos (g.density_pos _ hns) (pow_pos (norm_pos_iff.mpr (Complex.exp_ne_zero w)) 2),
      hpb.1, ?_⟩
    rw [hpb.2, g.curvature_one _ hns]; ring
  exact exists_developing_map_starConvex hHo (hHconv.starConvex hw₀) hw₀
    (fun w hw ↦ (hpull w hw).1) (fun w hw ↦ (hpull w hw).2.1) (fun w hw ↦ (hpull w hw).2.2)

/-- Local cone monodromy theorem for arbitrary cone weight `β > -1` (cone angle `2π (1 + β)`):
if `g` has cone weight `β` at `s` and no other cone singularities in `ball s r`, and `F` is any
spherical developing map of the pulled-back metric on the half-plane `H = {w | w.re < log r}`,
then there exist `R, U ∈ SU(2)`, `a : ℂ` with `a² = exp (2π i β)`, `r₂ ∈ (0, r]`, and `K`
holomorphic on `ball s r₂` with `K s ≠ 0` such that:
1. `F(w + 2π i) = R • F w` for all `w ∈ H`;
2. `U * R * U⁻¹ = diag(a, a⁻¹)`, acting on `ℂ ⊂ OnePoint ℂ` by `z ↦ exp (2π i β) * z`;
3. `U • F w = exp ((1 + β) * w) * K (s + exp w)` for all `w` with `w.re < log r₂`. -/
theorem local_cone_monodromy (g : ConeSphericalMetric) {s : ℂ} {r β : ℝ} (hr : 0 < r)
    (hdiv : g.divisor (s : OnePoint ℂ) = β)
    (havoid : ∀ z ∈ ball s r, z ≠ s → (z : OnePoint ℂ) ∉ g.divisor.support)
    {F : ℂ → OnePoint ℂ}
    (hF : IsSphericalDevMap (fun w ↦ g.density (s + Complex.exp w) * ‖Complex.exp w‖ ^ 2)
      F {w : ℂ | w.re < Real.log r}) :
    ∃ (R U : GL (Fin 2) ℂ) (a : ℂ) (r₂ : ℝ) (K : ℂ → ℂ),
      IsSU2 R ∧ IsSU2 U ∧
      (∀ w : ℂ, w.re < Real.log r → F (w + 2 * Real.pi * I) = R • F w) ∧
      a ^ 2 = Complex.exp (2 * Real.pi * I * (β : ℂ)) ∧
      ((U * R * U⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![a, a⁻¹] ∧
      (∀ z : ℂ, (U * R * U⁻¹) • (z : OnePoint ℂ) =
        ((Complex.exp (2 * Real.pi * I * (β : ℂ)) * z : ℂ) : OnePoint ℂ)) ∧
      0 < r₂ ∧ r₂ ≤ r ∧
      DifferentiableOn ℂ K (ball s r₂) ∧ K s ≠ 0 ∧
      ∀ w : ℂ, w.re < Real.log r₂ →
        U • F w =
          ((Complex.exp (((1 + β : ℝ) : ℂ) * w) * K (s + Complex.exp w) : ℂ) : OnePoint ℂ) := by
  let p : ℝ := 1 + β
  have hp_pos : 0 < p := by
    have hgt : -1 < g.divisor (s : OnePoint ℂ) := g.gt_neg_one (s : OnePoint ℂ)
    rw [hdiv] at hgt
    dsimp [p]; linarith
  let H : Set ℂ := {w : ℂ | w.re < Real.log r}
  let ρH : ℂ → ℝ := fun w ↦ g.density (s + Complex.exp w) * ‖Complex.exp w‖ ^ 2
  have hHo : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  have hHconv : Convex ℝ H := convex_re_lt (Real.log r)
  have hHne : H.Nonempty := ⟨((Real.log r - 1 : ℝ) : ℂ), by
    change ((Real.log r - 1 : ℝ) : ℂ).re < Real.log r; simp⟩
  have hρH_pos : ∀ w ∈ H, 0 < ρH w := by
    intro w hw
    have hmb : s + Complex.exp w ∈ ball s r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
      exact (Real.exp_lt_exp.mpr hw).trans_eq (Real.exp_log hr)
    exact mul_pos (g.density_pos _ (havoid _ hmb (by simp [Complex.exp_ne_zero])))
      (pow_pos (norm_pos_iff.mpr (Complex.exp_ne_zero w)) 2)
  -- Step 1: Monodromy matrix `R ∈ SU(2)` with `F(w + 2π i) = R • F w`.
  let sh : ℂ → ℂ := fun w ↦ w + 2 * Real.pi * I
  have hsh_mem : ∀ w ∈ H, sh w ∈ H := fun w hw ↦ by
    change (w + 2 * Real.pi * I).re < Real.log r
    have hw' : w.re < Real.log r := hw
    simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hw'
  have hsh_exp : ∀ w : ℂ, Complex.exp (sh w) = Complex.exp w := fun w ↦ by
    simp only [sh, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hFsh : IsSphericalDevMap ρH (F ∘ sh) H := by
    have hsh_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) sh := fun w ↦
      mdifferentiableAt_iff_differentiableAt.mpr
        (differentiableAt_id.add (differentiableAt_const _))
    refine ⟨fun w hw ↦ (hF.1 (sh w) (hsh_mem w hw)).comp w (hsh_md w).mdifferentiableWithinAt
      (fun t ht ↦ hsh_mem t ht), ?_, ?_⟩
    · intro w hw hne
      have hchain : deriv (affineChart ∘ F ∘ sh) w = deriv (affineChart ∘ F) (sh w) := by
        have hd1 := (hF.differentiableAt_affine hHo (hsh_mem w hw) hne).hasDerivAt
        have hd2 := ((hasDerivAt_id w).add_const (2 * Real.pi * I))
        simpa [Function.comp_def, mul_one] using (hd1.comp w hd2).deriv
      rw [hchain]
      simpa [Function.comp_apply, ρH, hsh_exp] using hF.2.1 (sh w) (hsh_mem w hw) hne
    · intro w hw heq
      have hchain : deriv (invChart ∘ F ∘ sh) w = deriv (invChart ∘ F) (sh w) := by
        have hd1 := (hF.differentiableAt_inv hHo (hsh_mem w hw) heq).hasDerivAt
        have hd2 := ((hasDerivAt_id w).add_const (2 * Real.pi * I))
        simpa [Function.comp_def, mul_one] using (hd1.comp w hd2).deriv
      rw [hchain]
      simpa [Function.comp_apply, ρH, hsh_exp] using hF.2.2 (sh w) (hsh_mem w hw) heq
  obtain ⟨R, hR_su2, hRF⟩ := psu2_rigidity_onePoint hHo hHconv.isPreconnected hHne hρH_pos hF hFsh
  -- Step 2: Conical asymptotic `ρH w * exp (-2p * w.re) → c > 0` as `w.re → -∞`.
  obtain ⟨c, hc_pos, hc_tend⟩ := g.asymptotic_coe s
  have hc_tend' : Tendsto (fun z : ℂ ↦ ‖z - s‖ ^ (-(2 * β)) * g.density z) (𝓝[≠] s) (𝓝 c) := by
    simpa [hdiv] using hc_tend
  have hc_re : Tendsto (fun w : ℂ ↦ ρH w * Real.exp (-(2 * p) * w.re))
      (Filter.comap Complex.re Filter.atBot) (𝓝 c) := by
    have hmap : Tendsto (fun w : ℂ ↦ s + Complex.exp w)
        (Filter.comap Complex.re Filter.atBot) (𝓝[≠] s) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun w ↦ by simp [Complex.exp_ne_zero]⟩
      have h0 : Tendsto (fun w : ℂ ↦ Complex.exp w)
          (Filter.comap Complex.re Filter.atBot) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have heq : (fun w : ℂ ↦ ‖Complex.exp w‖) = Real.exp ∘ Complex.re :=
          funext fun w ↦ Complex.norm_exp w
        rw [heq]
        exact Real.tendsto_exp_atBot.comp tendsto_comap
      simpa using h0.const_add s
    refine (hc_tend'.comp hmap).congr fun w ↦ ?_
    simp only [Function.comp_apply, add_sub_cancel_left, Complex.norm_exp, ρH]
    rw [Real.rpow_def_of_pos (Real.exp_pos w.re), Real.log_exp]
    have hexp_eq : Real.exp (-(2 * β) * w.re) =
        (Real.exp w.re) ^ 2 * Real.exp (-(2 * p) * w.re) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1; simp only [p]; ring
    rw [mul_comm w.re (-(2 * β)), hexp_eq]; ring
  -- Extract `X₀ < log r` and `M > 0` with `√(ρH w) ≤ M * exp (p * w.re)` for `w.re ≤ X₀`.
  have hM_ev : ∀ᶠ w : ℂ in Filter.comap Complex.re Filter.atBot,
      ρH w * Real.exp (-(2 * p) * w.re) < 2 * c :=
    hc_re.eventually (Iio_mem_nhds (by linarith))
  rw [Filter.eventually_comap, Filter.eventually_atBot] at hM_ev
  obtain ⟨X₀', hX₀'⟩ := hM_ev
  let X₀ : ℝ := min X₀' (Real.log r - 1)
  have hX₀_lt : X₀ < Real.log r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let M : ℝ := Real.sqrt (2 * c)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_le : ∀ w : ℂ, w.re ≤ X₀ → Real.sqrt (ρH w) ≤ M * Real.exp (p * w.re) := by
    intro w hw
    have hlt : ρH w * Real.exp (-(2 * p) * w.re) < 2 * c :=
      hX₀' w.re (le_trans hw (min_le_left _ _)) w rfl
    have hρ_le : ρH w ≤ 2 * c * Real.exp ((2 * p) * w.re) := by
      have h1 : ρH w = (ρH w * Real.exp (-(2 * p) * w.re)) * Real.exp ((2 * p) * w.re) := by
        rw [mul_assoc, ← Real.exp_add]; simp
      rw [h1]; exact mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos _).le
    calc Real.sqrt (ρH w)
        ≤ Real.sqrt (2 * c * Real.exp ((2 * p) * w.re)) := Real.sqrt_le_sqrt hρ_le
      _ = M * Real.sqrt (Real.exp ((2 * p) * w.re)) := Real.sqrt_mul (by positivity) _
      _ = M * Real.exp (p * w.re) := by
          congr 1
          rw [show (2 * p) * w.re = p * w.re + p * w.re by ring,
            Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
  -- Step 3: Horizontal & vertical fencing bounds for `G := stereoProj ∘ F`.
  let G : ℂ → ℝ × ℝ × ℝ := stereoProj ∘ F
  have hG_horiz : ∀ {x₁ x₂ y : ℝ}, x₁ ≤ x₂ → x₂ ≤ X₀ →
      ‖G ((x₂ : ℂ) + (y : ℂ) * I) - G ((x₁ : ℂ) + (y : ℂ) * I)‖ ≤
        (1 / p) * M * Real.exp (p * x₂) := by
    intro x₁ x₂ y hx12 hx2
    let φ : ℝ → ℝ × ℝ × ℝ := fun x ↦ G ((x : ℂ) + (y : ℂ) * I) - G ((x₁ : ℂ) + (y : ℂ) * I)
    let B : ℝ → ℝ := fun x ↦ (1 / p) * M * (Real.exp (p * x) - Real.exp (p * x₁))
    have hφ_der : ∀ x ∈ Icc x₁ x₂,
        HasDerivAt φ (deriv φ x) x ∧ ‖deriv φ x‖ ≤ M * Real.exp (p * x) := by
      intro x hx
      have hγ : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) 1 x := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
      have hxH : (x : ℂ) + (y : ℂ) * I ∈ H := by
        change ((x : ℂ) + (y : ℂ) * I).re < Real.log r
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        exact lt_of_le_of_lt (le_trans hx.2 hx2) hX₀_lt
      obtain ⟨d, hd, hdn⟩ := hasDerivAt_stereoProj_comp_of_devMap
        (γ := fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) hHo hF hxH hγ
      have hφd : HasDerivAt φ d x := hd.sub_const _
      rw [hφd.deriv]
      refine ⟨hφd, ?_⟩
      rw [norm_one, mul_one] at hdn
      have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
      have hle := hsqrt_le ((x : ℂ) + (y : ℂ) * I) (by rw [hre]; exact le_trans hx.2 hx2)
      rw [hre] at hle
      exact hdn.trans hle
    have hφ_cont : ContinuousOn φ (Icc x₁ x₂) := fun x hx ↦
      (hφ_der x hx).1.continuousAt.continuousWithinAt
    have hB_der : ∀ x : ℝ, HasDerivAt B (M * Real.exp (p * x)) x := fun x ↦ by
      have h1 := (Real.hasDerivAt_exp (p * x)).comp x ((hasDerivAt_id x).const_mul p)
      refine ((h1.sub_const _).const_mul ((1 / p) * M)).congr_deriv ?_
      field_simp [hp_pos.ne']
    have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary hφ_cont
      (fun x hx ↦ (hφ_der x ⟨hx.1, hx.2.le⟩).1.hasDerivWithinAt)
      (by simp [φ, B]) hB_der (fun x hx ↦ (hφ_der x ⟨hx.1, hx.2.le⟩).2)
      (right_mem_Icc.mpr hx12)
    have hsub_le : B x₂ ≤ (1 / p) * M * Real.exp (p * x₂) := by
      simp only [B]
      have hnn : 0 ≤ (1 / p) * M * Real.exp (p * x₁) := by positivity
      linarith
    exact hbound.trans hsub_le
  have hG_vert : ∀ {x y₁ y₂ : ℝ}, x ≤ X₀ → y₁ ≤ y₂ →
      ‖G ((x : ℂ) + (y₂ : ℂ) * I) - G ((x : ℂ) + (y₁ : ℂ) * I)‖ ≤
        M * Real.exp (p * x) * (y₂ - y₁) := by
    intro x y₁ y₂ hx hy12
    let φ : ℝ → ℝ × ℝ × ℝ := fun y ↦ G ((x : ℂ) + (y : ℂ) * I) - G ((x : ℂ) + (y₁ : ℂ) * I)
    let B : ℝ → ℝ := fun y ↦ M * Real.exp (p * x) * (y - y₁)
    have hφ_der : ∀ y ∈ Icc y₁ y₂,
        HasDerivAt φ (deriv φ y) y ∧ ‖deriv φ y‖ ≤ M * Real.exp (p * x) := by
      intro y _
      have hγ : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
        simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := y)).mul_const I).const_add
          (x : ℂ)
      have hxH : (x : ℂ) + (y : ℂ) * I ∈ H := by
        change ((x : ℂ) + (y : ℂ) * I).re < Real.log r
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        exact lt_of_le_of_lt hx hX₀_lt
      obtain ⟨d, hd, hdn⟩ := hasDerivAt_stereoProj_comp_of_devMap
        (γ := fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) hHo hF hxH hγ
      have hφd : HasDerivAt φ d y := hd.sub_const _
      rw [hφd.deriv]
      refine ⟨hφd, ?_⟩
      rw [Complex.norm_I, mul_one] at hdn
      have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
      have hle := hsqrt_le ((x : ℂ) + (y : ℂ) * I) (by rw [hre]; exact hx)
      rw [hre] at hle
      exact hdn.trans hle
    have hφ_cont : ContinuousOn φ (Icc y₁ y₂) := fun y hy ↦
      (hφ_der y hy).1.continuousAt.continuousWithinAt
    have hB_der : ∀ y : ℝ, HasDerivAt B (M * Real.exp (p * x)) y := fun y ↦ by
      simpa [B] using ((hasDerivAt_id y).sub_const y₁).const_mul (M * Real.exp (p * x))
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hφ_cont
      (fun y hy ↦ (hφ_der y ⟨hy.1, hy.2.le⟩).1.hasDerivWithinAt)
      (by simp [φ, B]) hB_der (fun y hy ↦ (hφ_der y ⟨hy.1, hy.2.le⟩).2)
      (right_mem_Icc.mpr hy12)
  -- Step 4: Convergence along the negative real ray `x ↦ F (x : ℂ)` to a fixed point `q_*` of `R`.
  have hG_real_cauchy : Cauchy (Filter.atBot.map (fun x : ℝ ↦ G (x : ℂ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    have htend0 : Tendsto (fun x : ℝ ↦ (1 / p) * M * Real.exp (p * x))
        Filter.atBot (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ p * x) Filter.atBot Filter.atBot :=
        Filter.Tendsto.const_mul_atBot hp_pos tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ((1 / p) * M)
    obtain ⟨X₁, hX₁⟩ := Filter.eventually_atBot.mp (htend0.eventually (Iio_mem_nhds hε))
    refine ⟨(fun x : ℝ ↦ G (x : ℂ)) '' Iic (min X₀ X₁),
      Filter.image_mem_map (Iic_mem_atBot _), ?_⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    have hx10 : x₁ ≤ X₀ := le_trans hx₁ (min_le_left _ _)
    have hx20 : x₂ ≤ X₀ := le_trans hx₂ (min_le_left _ _)
    rw [dist_eq_norm]
    rcases le_total x₁ x₂ with h12 | h21
    · rw [norm_sub_rev]
      calc ‖G (x₂ : ℂ) - G (x₁ : ℂ)‖
          ≤ (1 / p) * M * Real.exp (p * x₂) := by
            simpa using hG_horiz (y := 0) h12 hx20
        _ < ε := hX₁ x₂ (le_trans hx₂ (min_le_right _ _))
    · calc ‖G (x₁ : ℂ) - G (x₂ : ℂ)‖
          ≤ (1 / p) * M * Real.exp (p * x₁) := by
            simpa using hG_horiz (y := 0) h21 hx10
        _ < ε := hX₁ x₁ (le_trans hx₁ (min_le_right _ _))
  obtain ⟨p_star, hp_star⟩ := cauchy_map_iff_exists_tendsto.mp hG_real_cauchy
  obtain ⟨q_star, hq_stereo, hF_real_tend⟩ := tendsto_of_tendsto_stereoProj hp_star
  -- `F(x + 2π i) → q_star` and `F(x + 2π i) = R • F x → R • q_star`, so `R • q_star = q_star`.
  have hF_shift_tend : Tendsto (fun x : ℝ ↦ F ((x : ℂ) + 2 * Real.pi * I))
      Filter.atBot (𝓝 q_star) := by
    have hG_shift : Tendsto (fun x : ℝ ↦ G ((x : ℂ) + 2 * Real.pi * I))
        Filter.atBot (𝓝 p_star) := by
      have hdiff0 : Tendsto (fun x : ℝ ↦ G ((x : ℂ) + 2 * Real.pi * I) - G (x : ℂ))
          Filter.atBot (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' (a := fun x : ℝ ↦ M * Real.exp (p * x) * (2 * Real.pi))
          ?_ ?_
        · filter_upwards [Iic_mem_atBot X₀] with x hx
          have h := hG_vert hx (y₁ := 0) (y₂ := 2 * Real.pi) (by positivity)
          simpa using h
        · have h1 : Tendsto (fun x : ℝ ↦ p * x) Filter.atBot Filter.atBot :=
            Filter.Tendsto.const_mul_atBot hp_pos tendsto_id
          simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul M).mul_const (2 * Real.pi)
      simpa using hdiff0.add hp_star
    obtain ⟨q', hq', ht'⟩ := tendsto_of_tendsto_stereoProj hG_shift
    have : q' = q_star := injective_stereoProj (hq'.trans hq_stereo.symm)
    rwa [← this]
  have hR_fix : R • q_star = q_star := by
    have hcont_R : Continuous (fun y : OnePoint ℂ ↦ R • y) :=
      (mobiusDiffeomorph R).continuous
    have ht1 : Tendsto (fun x : ℝ ↦ R • F (x : ℂ)) Filter.atBot (𝓝 (R • q_star)) :=
      hcont_R.continuousAt.tendsto.comp hF_real_tend
    have hev : (fun x : ℝ ↦ F ((x : ℂ) + 2 * Real.pi * I)) =ᶠ[Filter.atBot]
        fun x : ℝ ↦ R • F (x : ℂ) := by
      filter_upwards [Iic_mem_atBot X₀] with x hx
      have hxH : (x : ℂ) ∈ H := by
        change ((x : ℂ)).re < Real.log r; simpa using lt_of_le_of_lt hx hX₀_lt
      exact hRF (x : ℂ) hxH
    exact tendsto_nhds_unique (ht1.congr' hev.symm) hF_shift_tend
  -- Step 5: Conjugate `q_star` to `0` via `U ∈ SU(2)`.
  obtain ⟨U, hU_su2, hUq⟩ := exists_su2_smul_eq_zero q_star
  let R₁ : GL (Fin 2) ℂ := U * R * U⁻¹
  have hR₁_su2 : IsSU2 R₁ := isSU2_mul (isSU2_mul hU_su2 hR_su2) (isSU2_inv hU_su2)
  rcases hR₁_su2 with ⟨a, b, hab, hR₁_eq⟩
  have hR₁_fix0 : R₁ • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    simp only [R₁, mul_smul, ← hUq, inv_smul_smul, hR_fix]
  have hb0 : b = 0 := by
    rw [hR₁_eq] at hR₁_fix0
    simp only [OnePoint.smul_some_eq_ite, su2GL_00, su2GL_01, su2GL_10, su2GL_11,
      mul_zero, zero_add] at hR₁_fix0
    split_ifs at hR₁_fix0 with ha0
    · exact absurd hR₁_fix0 (OnePoint.coe_ne_infty 0).symm
    · exact (div_eq_zero_iff.mp (OnePoint.coe_injective hR₁_fix0)).resolve_right ha0
  have ha_norm : ‖a‖ = 1 := by
    rw [hb0, norm_zero, zero_pow two_ne_zero, add_zero] at hab
    nlinarith [norm_nonneg a]
  have ha_ne : a ≠ 0 := by rw [← norm_ne_zero_iff, ha_norm]; norm_num
  have hstar_a : star a = a⁻¹ := by
    have h1 : a * star a = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha_norm]; norm_num
    exact eq_inv_of_mul_eq_one_right h1
  have hR₁_diag_mat : (R₁ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![a, a⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hR₁_eq, hb0, hstar_a]
  let c₁ : ℂ := a ^ 2
  have hc₁_norm : ‖c₁‖ = 1 := by simp [c₁, ha_norm]
  have hR₁_smul_coe : ∀ z : ℂ, R₁ • (z : OnePoint ℂ) = ((c₁ * z : ℂ) : OnePoint ℂ) := fun z ↦ by
    rw [hR₁_eq]
    simp only [OnePoint.smul_some_eq_ite, su2GL_00, su2GL_01, su2GL_10, su2GL_11, hb0,
      star_zero, neg_zero, zero_mul, zero_add, add_zero, hstar_a, inv_ne_zero ha_ne,
      ↓reduceIte, div_inv_eq_mul, c₁, sq]
    congr 1; ring
  let F₁ : ℂ → OnePoint ℂ := fun w ↦ U • F w
  have hF₁_dev : IsSphericalDevMap ρH F₁ H := hF.smul_su2 hHo hU_su2
  have hF₁_mono : ∀ w ∈ H, F₁ (w + 2 * Real.pi * I) = R₁ • F₁ w := fun w hw ↦ by
    simp only [F₁, R₁, mul_smul, inv_smul_smul]
    exact congrArg (U • ·) (hRF w hw)
  -- Step 6: Uniform convergence `F₁ w → 0` as `w.re → -∞` (independent of `w.im`).
  have hF₁_unif : Tendsto F₁ (Filter.comap Complex.re Filter.atBot) (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
    -- Show `F (x + i y') → q_star` uniformly for `y' ∈ [0, 2π]`, hence `U • F (x + i y') → 0`.
    have hU_cont : Continuous (fun y : OnePoint ℂ ↦ U • y) := (mobiusDiffeomorph U).continuous
    have hG_strip : ∀ ε > 0, ∃ X ≤ X₀, ∀ x ≤ X, ∀ y ∈ Icc (0 : ℝ) (2 * Real.pi),
        ‖G ((x : ℂ) + (y : ℂ) * I) - p_star‖ < ε := by
      intro ε hε
      have h1 : ∀ᶠ x : ℝ in Filter.atBot, ‖G (x : ℂ) - p_star‖ < ε / 2 :=
        (Metric.tendsto_nhds.mp hp_star (ε / 2) (half_pos hε)).mono fun x hx ↦ by
          rwa [dist_eq_norm] at hx
      have htend2 : Tendsto (fun x : ℝ ↦ M * Real.exp (p * x) * (2 * Real.pi))
          Filter.atBot (𝓝 0) := by
        have hmul : Tendsto (fun x : ℝ ↦ p * x) Filter.atBot Filter.atBot :=
          Filter.Tendsto.const_mul_atBot hp_pos tendsto_id
        simpa using ((Real.tendsto_exp_atBot.comp hmul).const_mul M).mul_const (2 * Real.pi)
      have h2 := htend2.eventually (Iio_mem_nhds (half_pos hε))
      obtain ⟨X, hX⟩ := Filter.eventually_atBot.mp (h1.and h2)
      refine ⟨min X X₀, min_le_right _ _, fun x hx y hy ↦ ?_⟩
      have hxX : x ≤ X := le_trans hx (min_le_left _ _)
      have hx0 : x ≤ X₀ := le_trans hx (min_le_right _ _)
      have hv := hG_vert hx0 hy.1
      have hv' : ‖G ((x : ℂ) + (y : ℂ) * I) - G (x : ℂ)‖ ≤
          M * Real.exp (p * x) * (2 * Real.pi) := by
        calc ‖G ((x : ℂ) + (y : ℂ) * I) - G (x : ℂ)‖
            ≤ M * Real.exp (p * x) * (y - 0) := by simpa using hv
          _ ≤ M * Real.exp (p * x) * (2 * Real.pi) := by
              gcongr; linarith [hy.2]
      calc ‖G ((x : ℂ) + (y : ℂ) * I) - p_star‖
          = ‖(G ((x : ℂ) + (y : ℂ) * I) - G (x : ℂ)) + (G (x : ℂ) - p_star)‖ := by
            congr 1; abel
        _ ≤ ‖G ((x : ℂ) + (y : ℂ) * I) - G (x : ℂ)‖ + ‖G (x : ℂ) - p_star‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hv' (hX x hxX).2) (hX x hxX).1
        _ = ε := add_halves ε
    -- Shift any `w = x + i y` by an integer multiple of `2π i` into `[0, 2π]`, preserving `‖F₁‖`.
    have hF₁_zpow : ∀ (n : ℤ) (w : ℂ), w.re < Real.log r →
        F₁ (w + (n : ℂ) * (2 * Real.pi * I)) = (R₁ ^ n) • F₁ w := by
      intro n
      induction n using Int.induction_on with
      | zero => intro w _; simp
      | succ k ih =>
        intro w hw
        have hmem : w + (k : ℂ) * (2 * Real.pi * I) ∈ H := by
          change (w + (k : ℂ) * (2 * Real.pi * I)).re < Real.log r
          simpa [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
            Complex.ofReal_re, Complex.ofReal_im] using hw
        have hstep : w + ((k + 1 : ℤ) : ℂ) * (2 * Real.pi * I) =
            (w + (k : ℂ) * (2 * Real.pi * I)) + 2 * Real.pi * I := by push_cast; ring
        have hih : F₁ (w + (k : ℂ) * (2 * Real.pi * I)) = (R₁ ^ (k : ℤ)) • F₁ w := by
          simpa [Int.cast_natCast] using ih w hw
        have hpow : R₁ * R₁ ^ (k : ℤ) = R₁ ^ ((k : ℤ) + 1) := by
          calc R₁ * R₁ ^ (k : ℤ) = R₁ ^ (1 : ℤ) * R₁ ^ (k : ℤ) := by rw [zpow_one]
            _ = R₁ ^ (1 + (k : ℤ)) := (_root_.zpow_add R₁ 1 k).symm
            _ = R₁ ^ ((k : ℤ) + 1) := by congr 1; omega
        rw [hstep, hF₁_mono _ hmem, hih, ← mul_smul, hpow]
      | pred k ih =>
        intro w hw
        let w' : ℂ := w + (((-(k : ℤ) - 1 : ℤ)) : ℂ) * (2 * Real.pi * I)
        have hw' : w' ∈ H := by
          change w'.re < Real.log r
          simp only [w', Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          simpa using hw
        have hstep : w' + 2 * Real.pi * I = w + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by
          simp only [w']; push_cast; ring
        have hm := hF₁_mono w' hw'
        rw [hstep, ih w hw] at hm
        have hinv := congrArg (R₁⁻¹ • ·) hm
        rw [inv_smul_smul, ← mul_smul] at hinv
        have hpow : R₁⁻¹ * R₁ ^ (-k : ℤ) = R₁ ^ (-(k : ℤ) - 1) := by
          rw [← _root_.zpow_neg_one, ← _root_.zpow_add]; congr 1; omega
        rw [hpow] at hinv
        exact hinv.symm
    -- A `ball 0 δ` neighborhood in `OnePoint ℂ` is invariant under `R₁ ^ n • ·`.
    have hR₁_zpow_coe : ∀ (n : ℤ) (z : ℂ),
        (R₁ ^ n) • (z : OnePoint ℂ) = ((c₁ ^ n * z : ℂ) : OnePoint ℂ) := by
      intro n
      induction n using Int.induction_on with
      | zero => intro z; simp
      | succ k ih =>
        intro z
        have hc₁_ne : c₁ ≠ 0 := by rw [← norm_ne_zero_iff, hc₁_norm]; norm_num
        rw [_root_.zpow_add_one, mul_smul, hR₁_smul_coe, ih, _root_.zpow_add_one₀ hc₁_ne]
        congr 1; ring
      | pred k ih =>
        intro z
        have hc₁_ne : c₁ ≠ 0 := by rw [← norm_ne_zero_iff, hc₁_norm]; norm_num
        have h1 := hR₁_smul_coe (c₁⁻¹ * (c₁ ^ (-k : ℤ) * z))
        rw [mul_inv_cancel_left₀ hc₁_ne, ← ih z] at h1
        have h2 := congrArg (R₁⁻¹ • ·) h1
        have hpowR : R₁⁻¹ * R₁ ^ (-k : ℤ) = R₁ ^ (-(k : ℤ) - 1) := by
          rw [← _root_.zpow_neg_one, ← _root_.zpow_add]; congr 1; omega
        have hpowC : c₁⁻¹ * c₁ ^ (-k : ℤ) = c₁ ^ (-(k : ℤ) - 1) := by
          rw [← _root_.zpow_neg_one, ← _root_.zpow_add₀ hc₁_ne]; congr 1; omega
        rw [inv_smul_smul, ← mul_smul, hpowR] at h2
        rw [← h2]; congr 1
        rw [← mul_assoc, hpowC]
    rw [_root_.tendsto_nhds]
    intro S hSo h0S
    have hpre_open : IsOpen (((↑) : ℂ → OnePoint ℂ) ⁻¹' S) := hSo.preimage OnePoint.continuous_coe
    obtain ⟨δ, hδ, hball_S⟩ := Metric.isOpen_iff.mp hpre_open 0 h0S
    -- Pull `((↑) '' ball 0 δ)` back along `U • ·` to `𝓝 q_star`, then via `stereoProj`.
    have hN0 : ((↑) '' ball (0 : ℂ) δ : Set (OnePoint ℂ)) ∈ 𝓝 ((0 : ℂ) : OnePoint ℂ) :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
        ⟨0, Metric.mem_ball_self hδ, rfl⟩
    have hNq : (fun y : OnePoint ℂ ↦ U • y) ⁻¹' ((↑) '' ball (0 : ℂ) δ) ∈ 𝓝 q_star :=
      hU_cont.continuousAt.preimage_mem_nhds (by rwa [hUq])
    have hemb : Topology.IsClosedEmbedding stereoProj :=
      continuous_stereoProj.isClosedEmbedding injective_stereoProj
    rw [hemb.isEmbedding.nhds_eq_comap, Filter.mem_comap] at hNq
    rcases hNq with ⟨T, hT_nhds, hT_sub⟩
    obtain ⟨ε, hε, hball_T⟩ := Metric.mem_nhds_iff.mp (by rwa [hq_stereo] at hT_nhds)
    obtain ⟨X, hXX₀, hX⟩ := hG_strip ε hε
    change ∀ᶠ w : ℂ in Filter.comap Complex.re Filter.atBot, F₁ w ∈ S
    rw [Filter.eventually_comap, Filter.eventually_atBot]
    refine ⟨X, fun x hx w hwre ↦ ?_⟩
    subst hwre
    let n : ℤ := Int.floor (w.im / (2 * Real.pi))
    let y' : ℝ := w.im - (n : ℝ) * (2 * Real.pi)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hy'0 : 0 ≤ y' := by
      have := Int.floor_le (w.im / (2 * Real.pi))
      have := (le_div_iff₀ h2pi_pos).mp this
      linarith
    have hy'2 : y' ≤ 2 * Real.pi := by
      have := Int.lt_floor_add_one (w.im / (2 * Real.pi))
      have := (div_lt_iff₀ h2pi_pos).mp this
      linarith
    have hG_in : G ((w.re : ℂ) + (y' : ℂ) * I) ∈ T :=
      hball_T (by simpa [Metric.mem_ball, dist_eq_norm] using hX w.re hx y' ⟨hy'0, hy'2⟩)
    have hF₁_in : F₁ ((w.re : ℂ) + (y' : ℂ) * I) ∈ (↑) '' ball (0 : ℂ) δ := hT_sub hG_in
    rcases hF₁_in with ⟨z, hz, hz_eq⟩
    have hw_eq : w = ((w.re : ℂ) + (y' : ℂ) * I) + (n : ℂ) * (2 * Real.pi * I) := by
      apply Complex.ext
      · simp [y']
      · simp [y']
    have hw're : ((w.re : ℂ) + (y' : ℂ) * I).re < Real.log r := by
      simpa using lt_of_le_of_lt (le_trans hx hXX₀) hX₀_lt
    rw [hw_eq, hF₁_zpow n _ hw're, ← hz_eq, hR₁_zpow_coe]
    refine hball_S ?_
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_zpow, hc₁_norm, _root_.one_zpow, one_mul]
    simpa [Metric.mem_ball, dist_zero_right] using hz
  -- Step 7: Pick `α ∈ [0, 1)` with `exp (2π i α) = c₁` and descend `exp (-α w) * f₁ w` to a
  -- punctured ball `ball s r₁ \ {s}`.
  let θ : ℝ := Complex.arg c₁
  let α : ℝ := if 0 ≤ θ then θ / (2 * Real.pi) else θ / (2 * Real.pi) + 1
  have hα0 : 0 ≤ α := by
    simp only [α]
    split_ifs with hθ
    · positivity
    · have hlt := Complex.neg_pi_lt_arg c₁
      have h1 : -1 / 2 < θ / (2 * Real.pi) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]; linarith
      linarith
  have hα1 : α < 1 := by
    simp only [α]
    split_ifs with hθ
    · have hle := Complex.arg_le_pi c₁
      rw [div_lt_one (by positivity : (0 : ℝ) < 2 * Real.pi)]; linarith [Real.pi_pos]
    · push Not at hθ
      have : θ / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos hθ (by positivity)
      linarith
  have hexp_α : Complex.exp ((2 * Real.pi : ℂ) * I * (α : ℂ)) = c₁ := by
    have hc₁_exp : Complex.exp ((θ : ℂ) * I) = c₁ := by
      have := Complex.norm_mul_exp_arg_mul_I c₁
      simpa [hc₁_norm, θ] using this
    simp only [α]
    split_ifs with hθ
    · have heq : (2 * Real.pi : ℂ) * I * ((θ / (2 * Real.pi) : ℝ) : ℂ) = (θ : ℂ) * I := by
        push_cast; field_simp [Real.pi_ne_zero]
      rw [heq, hc₁_exp]
    · have heq : (2 * Real.pi : ℂ) * I * ((θ / (2 * Real.pi) + 1 : ℝ) : ℂ) =
          (θ : ℂ) * I + 2 * Real.pi * I := by
        push_cast; field_simp [Real.pi_ne_zero]
      rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hc₁_exp]
  -- Choose `X₁ < log r` so `F₁ w ∈ (↑) '' ball 0 1` for all `w` with `w.re < X₁`.
  have hF₁_unit : ∀ᶠ w : ℂ in Filter.comap Complex.re Filter.atBot,
      F₁ w ∈ ((↑) '' ball (0 : ℂ) 1 : Set (OnePoint ℂ)) :=
    hF₁_unif.eventually ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
      ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩)
  rw [Filter.eventually_comap, Filter.eventually_atBot] at hF₁_unit
  obtain ⟨X₁', hX₁'⟩ := hF₁_unit
  let X₁ : ℝ := min X₁' (Real.log r - 1)
  have hX₁_lt : X₁ < Real.log r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let r₁ : ℝ := Real.exp X₁
  have hr₁_pos : 0 < r₁ := Real.exp_pos X₁
  have hr₁_lt : r₁ < r := (Real.exp_lt_exp.mpr hX₁_lt).trans_eq (Real.exp_log hr)
  let H₁ : Set ℂ := {w : ℂ | w.re < X₁}
  have hH₁o : IsOpen H₁ := isOpen_lt Complex.continuous_re continuous_const
  have hH₁_sub : H₁ ⊆ H := fun w hw ↦ lt_trans hw hX₁_lt
  let f₁ : ℂ → ℂ := affineChart ∘ F₁
  have hF₁_ne_inf : ∀ w ∈ H₁, F₁ w ≠ ∞ ∧ ‖f₁ w‖ < 1 := by
    intro w hw
    have hmem := hX₁' w.re (le_trans hw.le (min_le_left _ _)) w rfl
    rcases hmem with ⟨z, hz, hzeq⟩
    refine ⟨by rw [← hzeq]; exact OnePoint.coe_ne_infty z, ?_⟩
    simpa [f₁, ← hzeq, OnePoint.affineChart_coe, Metric.mem_ball, dist_zero_right] using hz
  have hf₁_diff : DifferentiableOn ℂ f₁ H₁ := fun w hw ↦
    (hF₁_dev.differentiableAt_affine hHo (hH₁_sub hw) (hF₁_ne_inf w hw).1).differentiableWithinAt
  have hf₁_mono : ∀ w ∈ H₁, f₁ (w + 2 * Real.pi * I) = c₁ * f₁ w := by
    intro w hw
    have h1 := hF₁_mono w (hH₁_sub hw)
    have hne := (hF₁_ne_inf w hw).1
    cases hx : F₁ w with
    | infty => exact absurd hx hne
    | coe z =>
      rw [hx, hR₁_smul_coe] at h1
      simp [f₁, h1, hx, OnePoint.affineChart_coe]
  let g₁ : ℂ → ℂ := fun w ↦ Complex.exp (-(α : ℂ) * w) * f₁ w
  have hg₁_diff : DifferentiableOn ℂ g₁ H₁ :=
    (Complex.differentiable_exp.comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn.mul hf₁_diff
  have hg₁_per : ∀ w ∈ H₁, g₁ (w + 2 * Real.pi * I) = g₁ w := by
    intro w hw
    simp only [g₁, hf₁_mono w hw]
    have hexp_eq : Complex.exp (-(α : ℂ) * (w + 2 * Real.pi * I)) =
        Complex.exp (-(α : ℂ) * w) * (Complex.exp ((2 * Real.pi : ℂ) * I * (α : ℂ)))⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    rw [hexp_eq, hexp_α]
    have hc₁_ne : c₁ ≠ 0 := by rw [← norm_ne_zero_iff, hc₁_norm]; norm_num
    field_simp [hc₁_ne]
  have hg₁_zper : ∀ (n : ℤ) (w : ℂ), w ∈ H₁ → g₁ (w + (n : ℂ) * (2 * Real.pi * I)) = g₁ w := by
    intro n
    induction n using Int.induction_on with
    | zero => intro w _; simp
    | succ k ih =>
      intro w hw
      have hmem : w + (k : ℂ) * (2 * Real.pi * I) ∈ H₁ := by
        change (w + (k : ℂ) * (2 * Real.pi * I)).re < X₁
        have hw' : w.re < X₁ := hw
        simpa [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
          Complex.ofReal_re, Complex.ofReal_im] using hw'
      have hstep : w + ((k + 1 : ℤ) : ℂ) * (2 * Real.pi * I) =
          (w + (k : ℂ) * (2 * Real.pi * I)) + 2 * Real.pi * I := by push_cast; ring
      have hih : g₁ (w + (k : ℂ) * (2 * Real.pi * I)) = g₁ w := by
        simpa [Int.cast_natCast] using ih w hw
      rw [hstep, hg₁_per _ hmem, hih]
    | pred k ih =>
      intro w hw
      let w' : ℂ := w + (((-(k : ℤ) - 1 : ℤ)) : ℂ) * (2 * Real.pi * I)
      have hw' : w' ∈ H₁ := by
        change w'.re < X₁
        have hw0 : w.re < X₁ := hw
        simp only [w', Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        simpa using hw0
      have hstep : w' + 2 * Real.pi * I = w + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by
        simp only [w']; push_cast; ring
      have h1 := hg₁_per w' hw'
      rw [hstep, ih w hw] at h1
      exact h1.symm
  -- Descend `g₁` to `h : ℂ → ℂ` on `ball s r₁ \ {s}`.
  let h : ℂ → ℂ := fun z ↦ g₁ (Complex.log (z - s))
  have hh_eq_g₁ : ∀ w ∈ H₁, h (s + Complex.exp w) = g₁ w := by
    intro w hw
    simp only [h, add_sub_cancel_left]
    have hexp_eq : Complex.exp (Complex.log (Complex.exp w)) = Complex.exp w :=
      Complex.exp_log (Complex.exp_ne_zero w)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    rw [hn]
    exact hg₁_zper n w hw
  have hh_diff : DifferentiableOn ℂ h (ball s r₁ \ {s}) := by
    intro z₀ ⟨hz₀b, hz₀ne⟩
    have hzs_ne : z₀ - s ≠ 0 := sub_ne_zero.mpr hz₀ne
    let w₀ : ℂ := Complex.log (z₀ - s)
    have hw₀_mem : w₀ ∈ H₁ := by
      change (Complex.log (z₀ - s)).re < X₁
      rw [Complex.log_re]
      have hlt : ‖z₀ - s‖ < Real.exp X₁ := by simpa [Metric.mem_ball, dist_eq_norm, r₁] using hz₀b
      exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hzs_ne)).mpr hlt
    let L : ℂ → ℂ := fun z ↦ w₀ + Complex.log ((z - s) / (z₀ - s))
    have hL_diff : DifferentiableAt ℂ L z₀ := by
      have hq_diff : DifferentiableAt ℂ (fun z ↦ (z - s) / (z₀ - s)) z₀ :=
        (differentiableAt_id.sub_const s).div_const (z₀ - s)
      have hq_val : (z₀ - s) / (z₀ - s) = 1 := div_self hzs_ne
      exact (differentiableAt_const w₀).add (hq_diff.clog (by rw [hq_val]; exact Or.inl one_pos))
    have hL0 : L z₀ = w₀ := by simp [L, div_self hzs_ne]
    have hev_h : h =ᶠ[𝓝 z₀] g₁ ∘ L := by
      have hL_ev : ∀ᶠ z in 𝓝 z₀, L z ∈ H₁ :=
        hL_diff.continuousAt.eventually (hH₁o.mem_nhds (by rwa [hL0]))
      have hne_ev : ∀ᶠ z in 𝓝 z₀, z - s ≠ 0 :=
        (continuous_id.sub continuous_const).continuousAt.eventually
          (isOpen_ne.mem_nhds hzs_ne)
      filter_upwards [hL_ev, hne_ev] with z hzL hzne
      have hexp_L : Complex.exp (L z) = z - s := by
        simp only [L, Complex.exp_add, w₀, Complex.exp_log hzs_ne,
          Complex.exp_log (div_ne_zero hzne hzs_ne)]
        field_simp [hzs_ne]
      have hzs : s + Complex.exp (L z) = z := by rw [hexp_L]; ring
      rw [Function.comp_apply, ← hh_eq_g₁ (L z) hzL, hzs]
    have hcomp_d : DifferentiableAt ℂ (g₁ ∘ L) z₀ :=
      (hg₁_diff.differentiableAt (hH₁o.mem_nhds (by rwa [hL0]))).comp z₀ hL_diff
    exact (hcomp_d.congr_of_eventuallyEq hev_h).differentiableWithinAt
  -- Removable singularity at `s` via `‖h z‖ ≤ ‖z - s‖ ^ (-α)` (`α < 1`).
  have hh_o : (fun z ↦ h z - h s) =o[𝓝[≠] s] (fun z ↦ (z - s)⁻¹) := by
    have hne_ev : ∀ᶠ z in 𝓝[≠] s, (z - s)⁻¹ ≠ 0 := by
      rw [eventually_nhdsWithin_iff]
      exact Filter.Eventually.of_forall fun z hz hinv ↦
        absurd (inv_eq_zero.mp hinv) (sub_ne_zero.mpr hz)
    rw [Asymptotics.isLittleO_iff_tendsto' (hne_ev.mono fun z hz h0 ↦ absurd h0 hz)]
    have hbound : ∀ᶠ z in 𝓝[≠] s, ‖(h z - h s) / (z - s)⁻¹‖ ≤
        ‖z - s‖ ^ (1 - α) + ‖h s‖ * ‖z - s‖ := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds s hr₁_pos] with z hzb hzne
      have hzs_pos : 0 < ‖z - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
      have hw_mem : Complex.log (z - s) ∈ H₁ := by
        change (Complex.log (z - s)).re < X₁
        rw [Complex.log_re]
        exact (Real.log_lt_iff_lt_exp hzs_pos).mpr
          (by simpa [Metric.mem_ball, dist_eq_norm, r₁] using hzb)
      have hh_le : ‖h z‖ ≤ ‖z - s‖ ^ (-α) := by
        simp only [h, g₁, norm_mul, Complex.norm_exp]
        have hre : (-(α : ℂ) * Complex.log (z - s)).re = -α * Real.log ‖z - s‖ := by
          simp [Complex.log_re]
        rw [hre, show Real.exp (-α * Real.log ‖z - s‖) = ‖z - s‖ ^ (-α) by
          rw [Real.rpow_def_of_pos hzs_pos]; ring_nf]
        have hf1 := (hF₁_ne_inf _ hw_mem).2
        nlinarith [Real.rpow_pos_of_pos hzs_pos (-α)]
      rw [div_inv_eq_mul, norm_mul]
      calc ‖h z - h s‖ * ‖z - s‖
          ≤ (‖h z‖ + ‖h s‖) * ‖z - s‖ := mul_le_mul_of_nonneg_right (norm_sub_le _ _) hzs_pos.le
        _ ≤ (‖z - s‖ ^ (-α) + ‖h s‖) * ‖z - s‖ := by gcongr
        _ = ‖z - s‖ ^ (-α) * ‖z - s‖ ^ (1 : ℝ) + ‖h s‖ * ‖z - s‖ := by
            rw [Real.rpow_one]; ring
        _ = ‖z - s‖ ^ (1 - α) + ‖h s‖ * ‖z - s‖ := by
            rw [← Real.rpow_add hzs_pos]; ring_nf
    have htend0 : Tendsto (fun z : ℂ ↦ ‖z - s‖ ^ (1 - α) + ‖h s‖ * ‖z - s‖) (𝓝[≠] s) (𝓝 0) := by
      have hnorm0 : Tendsto (fun z : ℂ ↦ ‖z - s‖) (𝓝[≠] s) (𝓝 0) := by
        have hcont : ContinuousAt (fun z : ℂ ↦ ‖z - s‖) s :=
          (continuous_id.sub continuous_const).norm.continuousAt
        simpa [ContinuousAt] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hpow0 : Tendsto (fun z : ℂ ↦ ‖z - s‖ ^ (1 - α)) (𝓝[≠] s) (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow (sub_pos.mpr hα1).ne'] using
          (Real.continuousAt_rpow_const 0 (1 - α) (Or.inr (sub_pos.mpr hα1).le)).tendsto.comp hnorm0
      simpa using hpow0.add (hnorm0.const_mul ‖h s‖)
    exact squeeze_zero_norm' hbound htend0
  let H_ext : ℂ → ℂ := Function.update h s (limUnder (𝓝[≠] s) h)
  have hHext_diff : DifferentiableOn ℂ H_ext (ball s r₁) :=
    Complex.differentiableOn_update_limUnder_of_isLittleO
      (Metric.ball_mem_nhds s hr₁_pos) hh_diff hh_o
  -- Step 8: Factor out the vanishing order `k : ℕ` of `H_ext` at `s`.
  have hHext_an : AnalyticAt ℂ H_ext s := hHext_diff.analyticAt (Metric.ball_mem_nhds s hr₁_pos)
  have hHext_ord_ne_top : analyticOrderAt H_ext s ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    obtain ⟨δ, hδ, hδ_zero⟩ := Metric.eventually_nhds_iff.mp htop
    let X₂ : ℝ := min (X₁ - 1) (Real.log δ - 1)
    have hX₂_lt1 : X₂ < X₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hX₂_ltδ : Real.exp X₂ < δ :=
      (Real.exp_lt_exp.mpr (lt_of_le_of_lt (min_le_right _ _) (by linarith))).trans_eq
        (Real.exp_log hδ)
    have hX₂_mem : (X₂ : ℂ) ∈ H₁ := by change ((X₂ : ℂ)).re < X₁; simpa using hX₂_lt1
    have hf₁_zero_ev : f₁ =ᶠ[𝓝 (X₂ : ℂ)] fun _ ↦ (0 : ℂ) := by
      have hball_ev : ∀ᶠ w in 𝓝 (X₂ : ℂ), ‖Complex.exp w‖ < δ :=
        Complex.continuous_exp.norm.continuousAt.eventually
          (Iio_mem_nhds (by simpa [Complex.norm_exp] using hX₂_ltδ))
      filter_upwards [hH₁o.mem_nhds hX₂_mem, hball_ev] with w hw1 hwδ
      have hhz : h (s + Complex.exp w) = 0 := by
        have h1 : H_ext (s + Complex.exp w) = 0 :=
          hδ_zero (by simpa [dist_eq_norm, add_sub_cancel_left] using hwδ)
        have hne_s : s + Complex.exp w ≠ s := by simp [Complex.exp_ne_zero]
        simpa [H_ext, Function.update_of_ne hne_s] using h1
      rw [hh_eq_g₁ w hw1] at hhz
      exact (mul_eq_zero.mp hhz).resolve_left (Complex.exp_ne_zero _)
    have hder0 : deriv f₁ (X₂ : ℂ) = 0 := by rw [hf₁_zero_ev.deriv_eq, deriv_const]
    have hX₂_H : (X₂ : ℂ) ∈ H := hH₁_sub hX₂_mem
    have hmet := hF₁_dev.2.1 (X₂ : ℂ) hX₂_H (hF₁_ne_inf (X₂ : ℂ) hX₂_mem).1
    change roundSphereDensity (f₁ (X₂ : ℂ)) * ‖deriv f₁ (X₂ : ℂ)‖ ^ 2 = ρH (X₂ : ℂ) at hmet
    rw [hder0, norm_zero, zero_pow two_ne_zero, mul_zero] at hmet
    linarith [hρH_pos (X₂ : ℂ) hX₂_H]
  obtain ⟨K, hK_an, hKs_ne, hHext_fac⟩ := hHext_an.analyticOrderAt_ne_top.mp hHext_ord_ne_top
  let k : ℕ := analyticOrderNatAt H_ext s
  have hK_ball_ex : ∃ r₂' > 0, DifferentiableOn ℂ K (ball s r₂') ∧
      ∀ z ∈ ball s r₂', H_ext z = (z - s) ^ k * K z := by
    have h1 : ∀ᶠ z in 𝓝 s, AnalyticAt ℂ K z ∧ H_ext z = (z - s) ^ k * K z :=
      hK_an.eventually_analyticAt.and (hHext_fac.mono fun z hz ↦ by simpa [k] using hz)
    obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.mp h1
    exact ⟨δ, hδ, fun z hz ↦ (hδp hz).1.differentiableAt.differentiableWithinAt,
      fun z hz ↦ (hδp hz).2⟩
  obtain ⟨r₂', hr₂'_pos, hK_diff', hfac'⟩ := hK_ball_ex
  let r₂ : ℝ := min r₁ r₂'
  have hr₂_pos : 0 < r₂ := lt_min hr₁_pos hr₂'_pos
  have hr₂_le_r₁ : r₂ ≤ r₁ := min_le_left _ _
  have hr₂_le_r : r₂ ≤ r := hr₂_le_r₁.trans hr₁_lt.le
  have hK_diff : DifferentiableOn ℂ K (ball s r₂) :=
    hK_diff'.mono (Metric.ball_subset_ball (min_le_right _ _))
  -- Exact representation `f₁ w = exp ((k + α) w) * K (s + exp w)` for `w.re < log r₂`.
  have hf₁_rep : ∀ w : ℂ, w.re < Real.log r₂ →
      f₁ w = Complex.exp ((((k : ℝ) + α : ℝ) : ℂ) * w) * K (s + Complex.exp w) := by
    intro w hw
    have hw1 : w ∈ H₁ :=
      lt_of_lt_of_le hw ((Real.log_le_log hr₂_pos hr₂_le_r₁).trans_eq (Real.log_exp X₁))
    have hzb : s + Complex.exp w ∈ ball s r₂' := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
      exact ((Real.exp_lt_exp.mpr hw).trans_eq (Real.exp_log hr₂_pos)).trans_le (min_le_right _ _)
    have hfac := hfac' _ hzb
    have hne : s + Complex.exp w ≠ s := by simp [Complex.exp_ne_zero]
    have hg1_eq : g₁ w = (Complex.exp w) ^ k * K (s + Complex.exp w) := by
      rw [← hh_eq_g₁ w hw1]
      simpa [H_ext, Function.update_of_ne hne, add_sub_cancel_left] using hfac
    have hf1_eq : f₁ w = Complex.exp ((α : ℂ) * w) * g₁ w := by
      simp only [g₁, ← mul_assoc, ← Complex.exp_add]; simp
    rw [hf1_eq, hg1_eq, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  -- Step 9: Compare asymptotics along `w = (x : ℂ)` as `x → -∞` to deduce `k + α = 3 / 2`.
  have hcoe_atBot : Tendsto (fun x : ℝ ↦ (x : ℂ)) Filter.atBot
      (Filter.comap Complex.re Filter.atBot) :=
    Filter.tendsto_comap_iff.mpr (by
      have heq : Complex.re ∘ (fun x : ℝ ↦ (x : ℂ)) = id := funext fun x ↦ Complex.ofReal_re x
      rw [heq]; exact tendsto_id)
  have hf1_atBot_zero : Tendsto (fun x : ℝ ↦ f₁ (x : ℂ)) Filter.atBot (𝓝 0) := by
    have haff_cont : ContinuousAt affineChart ((0 : ℂ) : OnePoint ℂ) :=
      affineChart.continuousOn.continuousAt (affineChart.open_source.mem_nhds
        (by rw [OnePoint.affineChart_source]; exact coe_ne_infty 0))
    have h1 : Tendsto (fun x : ℝ ↦ F₁ (x : ℂ)) Filter.atBot (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
      hF₁_unif.comp hcoe_atBot
    have h2 := haff_cont.tendsto.comp h1
    rw [OnePoint.affineChart_coe] at h2
    exact h2
  have hexp_atBot_zero : Tendsto (fun x : ℝ ↦ Complex.exp (x : ℂ)) Filter.atBot (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      have heq : (fun x : ℝ ↦ ‖Complex.exp (x : ℂ)‖) = Real.exp := funext fun x ↦ by
        simp [Complex.norm_exp]
      rw [heq]; exact Real.tendsto_exp_atBot)
  have hkα_pos : 0 < (k : ℝ) + α := by
    by_contra hle
    push Not at hle
    have hk0 : k = 0 := by
      have : (k : ℝ) ≤ 0 := by linarith
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
    have hα_zero : α = 0 := by
      have : (k : ℝ) = 0 := by simp [hk0]
      linarith
    have hf1_limK : Tendsto (fun x : ℝ ↦ f₁ (x : ℂ)) Filter.atBot (𝓝 (K s)) := by
      have hK_cont : ContinuousAt K s := hK_an.continuousAt
      have hexp0 : Tendsto (fun x : ℝ ↦ s + Complex.exp (x : ℂ)) Filter.atBot (𝓝 s) := by
        simpa using hexp_atBot_zero.const_add s
      refine (hK_cont.tendsto.comp hexp0).congr' ?_
      filter_upwards [Iio_mem_atBot (Real.log r₂)] with x hx
      rw [hf₁_rep (x : ℂ) (by simpa using hx), hk0, hα_zero]; simp
    exact hKs_ne (tendsto_nhds_unique hf1_limK hf1_atBot_zero)
  have hρH_lim2 : Tendsto (fun x : ℝ ↦ ρH (x : ℂ) * Real.exp (-(2 * ((k : ℝ) + α)) * x))
      Filter.atBot (𝓝 (4 * ((k : ℝ) + α) ^ 2 * ‖K s‖ ^ 2)) := by
    let β : ℝ := (k : ℝ) + α
    have hK_der_cont : ContinuousAt (deriv K) s := hK_an.deriv.continuousAt
    have hK_cont : ContinuousAt K s := hK_an.continuousAt
    have hexp0 : Tendsto (fun x : ℝ ↦ s + Complex.exp (x : ℂ)) Filter.atBot (𝓝 s) := by
      simpa using hexp_atBot_zero.const_add s
    have hround4 : Tendsto (fun x : ℝ ↦ roundSphereDensity (f₁ (x : ℂ))) Filter.atBot (𝓝 4) := by
      have h4 :=
        (contDiff_roundSphereDensity (n := 0)).continuous.continuousAt.tendsto.comp hf1_atBot_zero
      rw [roundSphereDensity_zero] at h4
      exact h4
    have hfactor : Tendsto (fun x : ℝ ↦ (β : ℂ) * K (s + Complex.exp (x : ℂ)) +
        Complex.exp (x : ℂ) * deriv K (s + Complex.exp (x : ℂ)))
        Filter.atBot (𝓝 ((β : ℂ) * K s)) := by
      have h1 := (hK_cont.tendsto.comp hexp0).const_mul (β : ℂ)
      have h2 := hexp_atBot_zero.mul (hK_der_cont.tendsto.comp hexp0)
      simpa using h1.add h2
    have hnorm_fac : Tendsto (fun x : ℝ ↦ ‖(β : ℂ) * K (s + Complex.exp (x : ℂ)) +
        Complex.exp (x : ℂ) * deriv K (s + Complex.exp (x : ℂ))‖ ^ 2)
        Filter.atBot (𝓝 (β ^ 2 * ‖K s‖ ^ 2)) := by
      have h1 := (hfactor.norm).pow 2
      simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hkα_pos.le, mul_pow] using h1
    have hprod := hround4.mul hnorm_fac
    rw [show (4 : ℝ) * (β ^ 2 * ‖K s‖ ^ 2) = 4 * β ^ 2 * ‖K s‖ ^ 2 by ring] at hprod
    refine hprod.congr' ?_
    filter_upwards [Iio_mem_atBot (Real.log r₂)] with x hx
    have hx_lt1 : (x : ℂ) ∈ H₁ := by
      change ((x : ℂ)).re < X₁
      simpa using lt_of_lt_of_le hx ((Real.log_le_log hr₂_pos hr₂_le_r₁).trans_eq (Real.log_exp X₁))
    have hmet := hF₁_dev.2.1 (x : ℂ) (hH₁_sub hx_lt1) (hF₁_ne_inf (x : ℂ) hx_lt1).1
    change roundSphereDensity (f₁ (x : ℂ)) * ‖deriv f₁ (x : ℂ)‖ ^ 2 = ρH (x : ℂ) at hmet
    have hev_rep : f₁ =ᶠ[𝓝 (x : ℂ)]
        fun w ↦ Complex.exp ((β : ℂ) * w) * K (s + Complex.exp w) := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (by simpa using hx : ((x : ℂ)).re < Real.log r₂)] with w hw
      exact hf₁_rep w hw
    have hK_d : HasDerivAt K (deriv K (s + Complex.exp (x : ℂ))) (s + Complex.exp (x : ℂ)) := by
      have hmem : s + Complex.exp (x : ℂ) ∈ ball s r₂ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
        exact (Real.exp_lt_exp.mpr hx).trans_eq (Real.exp_log hr₂_pos)
      exact (hK_diff.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
    have hd_exp : HasDerivAt (fun w : ℂ ↦ Complex.exp ((β : ℂ) * w))
        ((β : ℂ) * Complex.exp ((β : ℂ) * (x : ℂ))) (x : ℂ) := by
      have h1 := (Complex.hasDerivAt_exp ((β : ℂ) * (x : ℂ))).comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).const_mul (β : ℂ))
      refine h1.congr_deriv ?_; ring
    have hd_comp : HasDerivAt (fun w : ℂ ↦ K (s + Complex.exp w))
        (deriv K (s + Complex.exp (x : ℂ)) * Complex.exp (x : ℂ)) (x : ℂ) :=
      hK_d.comp (x : ℂ) ((Complex.hasDerivAt_exp (x : ℂ)).const_add s)
    have hmul_d : HasDerivAt (fun w : ℂ ↦ Complex.exp ((β : ℂ) * w) * K (s + Complex.exp w))
        ((β : ℂ) * Complex.exp ((β : ℂ) * (x : ℂ)) * K (s + Complex.exp (x : ℂ)) +
          Complex.exp ((β : ℂ) * (x : ℂ)) *
            (deriv K (s + Complex.exp (x : ℂ)) * Complex.exp (x : ℂ)))
        (x : ℂ) := hd_exp.mul hd_comp
    have hder_eq : deriv f₁ (x : ℂ) = Complex.exp ((β : ℂ) * (x : ℂ)) *
        ((β : ℂ) * K (s + Complex.exp (x : ℂ)) +
          Complex.exp (x : ℂ) * deriv K (s + Complex.exp (x : ℂ))) := by
      rw [hev_rep.deriv_eq, hmul_d.deriv]; ring
    rw [← hmet, hder_eq, norm_mul, Complex.norm_exp, mul_pow]
    have hre_β : ((β : ℂ) * (x : ℂ)).re = β * x := by simp
    rw [hre_β]
    have hcancel : (Real.exp (β * x)) ^ 2 * Real.exp (-(2 * β) * x) = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add,
        show β * x + β * x + -(2 * β) * x = 0 by ring, Real.exp_zero]
    calc roundSphereDensity (f₁ (x : ℂ)) *
          ‖(β : ℂ) * K (s + Complex.exp (x : ℂ)) +
            Complex.exp (x : ℂ) * deriv K (s + Complex.exp (x : ℂ))‖ ^ 2
        = roundSphereDensity (f₁ (x : ℂ)) *
          ((Real.exp (β * x)) ^ 2 * Real.exp (-(2 * β) * x)) *
          ‖(β : ℂ) * K (s + Complex.exp (x : ℂ)) +
            Complex.exp (x : ℂ) * deriv K (s + Complex.exp (x : ℂ))‖ ^ 2 := by rw [hcancel, mul_one]
      _ = _ := by ring
  have hρH_lim3 : Tendsto (fun x : ℝ ↦ ρH (x : ℂ) * Real.exp (-(2 * p) * x))
      Filter.atBot (𝓝 c) := hc_re.comp hcoe_atBot
  have hkα_eq : (k : ℝ) + α = p := by
    let L : ℝ := 4 * ((k : ℝ) + α) ^ 2 * ‖K s‖ ^ 2 / c
    have hL_pos : 0 < L := by positivity
    have hdiv_tend : Tendsto (fun x : ℝ ↦ Real.exp ((2 * p - 2 * ((k : ℝ) + α)) * x))
        Filter.atBot (𝓝 L) := by
      have hq := hρH_lim2.div hρH_lim3 hc_pos.ne'
      refine hq.congr' ?_
      filter_upwards [Iio_mem_atBot (Real.log r)] with x hx
      have hxH : (x : ℂ) ∈ H := by change ((x : ℂ)).re < Real.log r; simpa using hx
      have hρne : ρH (x : ℂ) ≠ 0 := (hρH_pos (x : ℂ) hxH).ne'
      simp only [Pi.div_apply]
      rw [mul_div_mul_left _ _ hρne, ← Real.exp_sub]
      congr 1; ring
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos_d : 0 < 2 * p - 2 * ((k : ℝ) + α) := by linarith
      have h0 : Tendsto (fun x : ℝ ↦ Real.exp ((2 * p - 2 * ((k : ℝ) + α)) * x))
          Filter.atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atBot hpos_d tendsto_id)
      exact hL_pos.ne' (tendsto_nhds_unique hdiv_tend h0)
    · have hneg_d : 2 * p - 2 * ((k : ℝ) + α) < 0 := by linarith
      have htop : Tendsto (fun x : ℝ ↦ Real.exp ((2 * p - 2 * ((k : ℝ) + α)) * x))
          Filter.atBot Filter.atTop :=
        Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atBot_of_neg hneg_d tendsto_id)
      have hbd : ∀ᶠ x : ℝ in Filter.atBot,
          Real.exp ((2 * p - 2 * ((k : ℝ) + α)) * x) < L + 1 :=
        hdiv_tend.eventually (Iio_mem_nhds (by linarith))
      have hbig : ∀ᶠ x : ℝ in Filter.atBot,
          L + 1 ≤ Real.exp ((2 * p - 2 * ((k : ℝ) + α)) * x) :=
        htop.eventually (Ici_mem_atTop (L + 1))
      rcases (hbd.and hbig).exists with ⟨x, h1, h2⟩
      linarith
  have hc₁_eq : a ^ 2 = Complex.exp (2 * Real.pi * I * (β : ℂ)) := by
    change c₁ = Complex.exp (2 * Real.pi * I * (β : ℂ))
    rw [← hexp_α]
    have hα_eq : (α : ℂ) = (1 : ℂ) + (β : ℂ) - (k : ℂ) := by
      have h1 : (k : ℝ) + α = 1 + β := hkα_eq
      have h2 := congrArg (fun x : ℝ ↦ (x : ℂ)) h1
      push_cast at h2
      linear_combination h2
    rw [hα_eq, show (2 * Real.pi : ℂ) * I * ((1 : ℂ) + (β : ℂ) - (k : ℂ)) =
        2 * Real.pi * I * (β : ℂ) + ((1 - (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) by
      push_cast; ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨R, U, a, r₂, K, hR_su2, hU_su2, fun w hw ↦ hRF w hw, hc₁_eq, hR₁_diag_mat, ?_,
    hr₂_pos, hr₂_le_r, hK_diff, hKs_ne, ?_⟩
  · intro z
    change R₁ • (z : OnePoint ℂ) = _
    rw [hR₁_smul_coe, show c₁ = a ^ 2 from rfl, hc₁_eq]
  · intro w hw
    have hw1 : w ∈ H₁ :=
      lt_of_lt_of_le hw ((Real.log_le_log hr₂_pos hr₂_le_r₁).trans_eq (Real.log_exp X₁))
    have hne := (hF₁_ne_inf w hw1).1
    have hrep := hf₁_rep w hw
    rw [hkα_eq] at hrep
    change F₁ w = _
    cases hx : F₁ w with
    | infty => exact absurd hx hne
    | coe z =>
      congr 1
      have : f₁ w = z := by simp [f₁, hx, OnePoint.affineChart_coe]
      rw [← this, hrep]

/-- Local `3π` cone monodromy theorem (specialization of `local_cone_monodromy` to `β = 1/2`):
if `g` has cone weight `1/2` (angle `3π`) at `s` and no other cone singularities in `ball s r`,
and `F` is any spherical developing map of the pulled-back metric on `{w | w.re < log r}`, then:
1. `F(w + 2π i) = R • F w` for an `SU(2)` matrix `R` with `Matrix.trace R = 0` and `R² = -1`;
2. There exist `U ∈ SU(2)`, `r₂ ∈ (0, r]`, and `K` holomorphic on `ball s r₂` with `K s ≠ 0` such
   that `U * R * U⁻¹ = Matrix.diagonal ![I, -I]` or `Matrix.diagonal ![-I, I]` and
   `U • F w = exp ((3/2) * w) * K (s + exp w)` for all `w` with `w.re < log r₂`. -/
theorem local_cone_three_pi_monodromy (g : ConeSphericalMetric) {s : ℂ} {r : ℝ} (hr : 0 < r)
    (hdiv : g.divisor (s : OnePoint ℂ) = 1 / 2)
    (havoid : ∀ z ∈ ball s r, z ≠ s → (z : OnePoint ℂ) ∉ g.divisor.support)
    {F : ℂ → OnePoint ℂ}
    (hF : IsSphericalDevMap (fun w ↦ g.density (s + Complex.exp w) * ‖Complex.exp w‖ ^ 2)
      F {w : ℂ | w.re < Real.log r}) :
    ∃ (R U : GL (Fin 2) ℂ) (r₂ : ℝ) (K : ℂ → ℂ),
      IsSU2 R ∧ IsSU2 U ∧
      (∀ w : ℂ, w.re < Real.log r → F (w + 2 * Real.pi * I) = R • F w) ∧
      Matrix.trace (R : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∧
      (R : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = -1 ∧
      (((U * R * U⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![I, -I] ∨
       ((U * R * U⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![-I, I]) ∧
      0 < r₂ ∧ r₂ ≤ r ∧
      DifferentiableOn ℂ K (ball s r₂) ∧ K s ≠ 0 ∧
      ∀ w : ℂ, w.re < Real.log r₂ →
        U • F w =
          ((Complex.exp ((3 / 2 : ℂ) * w) * K (s + Complex.exp w) : ℂ) : OnePoint ℂ) := by
  obtain ⟨R, U, a, r₂, K, hR_su2, hU_su2, hRF, ha_sq, hUdiag_mat, _, hr₂_pos, hr₂_le,
    hK_diff, hK_ne, hUF⟩ := local_cone_monodromy g hr hdiv havoid hF
  have ha_sq_neg1 : a ^ 2 = -1 := by
    rw [ha_sq, show (2 * Real.pi : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = Real.pi * I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have ha_cases : a = I ∨ a = -I := by
    have hfac : (a - I) * (a + I) = 0 := by linear_combination ha_sq_neg1 - Complex.I_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hUdiag_pm :
      ((U * R * U⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![I, -I] ∨
      ((U * R * U⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![-I, I] := by
    rcases ha_cases with rfl | rfl
    · exact Or.inl (by simpa [inv_I] using hUdiag_mat)
    · exact Or.inr (by simpa [inv_I] using hUdiag_mat)
  let R₁M : Matrix (Fin 2) (Fin 2) ℂ := ((U * R * U⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  have hR₁_sq : R₁M ^ 2 = -1 := by
    rcases hUdiag_pm with h | h <;>
    · dsimp only [R₁M]; rw [h]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hR₁_tr : Matrix.trace R₁M = 0 := by
    rcases hUdiag_pm with h | h <;> simp [R₁M, h, Matrix.trace]
  let UinvM : Matrix (Fin 2) (Fin 2) ℂ := ((U⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  have hR_mat_eq : (R : Matrix (Fin 2) (Fin 2) ℂ) =
      UinvM * R₁M * (U : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h1 : R = U⁻¹ * (U * R * U⁻¹) * U := by group
    simpa [UinvM, R₁M] using congrArg (fun M : GL (Fin 2) ℂ ↦ (M : Matrix (Fin 2) (Fin 2) ℂ)) h1
  have hUU : (U : Matrix (Fin 2) (Fin 2) ℂ) * UinvM = 1 := Units.mul_inv U
  have hU'U : UinvM * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 := Units.inv_mul U
  have hR_sq : (R : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = -1 := by
    rw [hR_mat_eq, sq]
    calc UinvM * R₁M * (U : Matrix (Fin 2) (Fin 2) ℂ) *
          (UinvM * R₁M * (U : Matrix (Fin 2) (Fin 2) ℂ))
        = UinvM * R₁M * ((U : Matrix (Fin 2) (Fin 2) ℂ) * UinvM) * R₁M *
            (U : Matrix (Fin 2) (Fin 2) ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = UinvM * (R₁M ^ 2) * (U : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [hUU, Matrix.mul_one, sq]; simp only [Matrix.mul_assoc]
      _ = -1 := by rw [hR₁_sq, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hU'U]
  have hR_tr : Matrix.trace (R : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    rw [hR_mat_eq, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, hR₁_tr]
  refine ⟨R, U, r₂, K, hR_su2, hU_su2, hRF, hR_tr, hR_sq, hUdiag_pm,
    hr₂_pos, hr₂_le, hK_diff, hK_ne, ?_⟩
  rw [show ((1 + (1 / 2 : ℝ) : ℝ) : ℂ) = (3 / 2 : ℂ) by norm_num] at hUF
  exact hUF

end PaperLib.Geometry.StrebelDessinModuli
