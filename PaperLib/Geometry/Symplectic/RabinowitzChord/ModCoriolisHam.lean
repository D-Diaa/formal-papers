module

public import PaperLib.Geometry.SymplecticFloer.CotangentRabinowitz
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modified Planar Coriolis Hamiltonian and Maximum Principle

This module constructs the radial cutoff modification of the planar magnetic Coriolis Hamiltonian
`H₀(q, p) = ‖p‖² / 2 + p₁ q₂ - p₂ q₁` for perturbations `h ∈ planarMagneticPerturbations` and
proves the confinement maximum principle for non-stationary Hamiltonian Reeb chords:

1. **Perturbation constancy at infinity and global bounds**: Every `h ∈ planarMagneticPerturbations`
   is constant `c_∞ > 0` with vanishing differential outside a bounded ball, and admits global
   positive lower/upper bounds, a uniform lower bound on `h - dh(p ∂_p)`, and a global bound on
   `‖dh‖`.
2. **Smooth radial decay cutoff `coriolisRadialCutoff`**: Using `Real.smoothTransition`, we define
   `χ(r) = 1` for `r ≤ R₀ + 1` and `χ(r) = (∫₀ʳ 2 s ψ(s) ds) / r²` for `r > 0`, where
   `ψ(s) = 1 - smoothTransition (s - (R₀ + 1))`. This satisfies `0 < χ ≤ 1`, `χ' ≤ 0`,
   `2 χ(r) + r χ'(r) = 2 ψ(r) ≥ 0`, `C^∞` regularity of `q ↦ χ(‖q‖)` on `ℝ²`, and uniform decay
   bounds on `r χ(r)` and `r² |χ'(r)|`.
3. **Modified planar Coriolis Hamiltonian `modPlanarCoriolisHam`**: Defined by
   `H_mod(q, p) = ‖p‖² / 2 + χ(‖q‖) p_θ(q, p) - h(q, p)`. We prove `C^∞` regularity, compute its
   Fréchet derivative, Liouville derivative, and Hamiltonian vector field, and establish linear
   fiber-growth derivative bounds.
4. **Confinement Maximum Principle**: Every non-stationary (`η ≠ 0`) Reeb chord `(v, η)` of
   `(modPlanarCoriolisHam h R₀, 0)` joining basepoints `q₀, q₁` with `‖q₀‖, ‖q₁‖ < R₀` remains
   inside `‖(v t).1‖ ≤ R₀` for all `t ∈ [0, 1]`, and is therefore a Reeb chord of
   `(planarCoriolisHam - h, 0)`.

## Main declarations

* `RabinowitzFloer.exists_const_outside_ball_of_mem_planarMagneticPerturbations`: constancy outside
  a ball and global uniform bounds for `h ∈ planarMagneticPerturbations`.
* `RabinowitzFloer.coriolisRadialCutoff`: smooth radial decay cutoff `χ`.
* `RabinowitzFloer.modPlanarCoriolisHam`: radially modified planar Coriolis Hamiltonian.
* `RabinowitzFloer.isCotangentReebChord_of_modPlanarCoriolisHam`: maximum principle showing
  confinement inside the ball of radius `R₀` and identification with unmodified chords.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval

namespace RabinowitzFloer

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "T*E₂" => E₂ × StrongDual ℝ E₂

/-! ### 1. Constant-at-Infinity and Global Bounds for Magnetic Perturbations -/

section PerturbationBounds

private lemma eq_of_fderiv_eq_zero_on_segment {h : T*E₂ → ℝ} (hh : Differentiable ℝ h)
    {R : ℝ} (hzero : ∀ x : T*E₂, R < ‖x‖ → fderiv ℝ h x = 0)
    {a b : T*E₂} (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, R < ‖a + t • (b - a)‖) :
    h a = h b := by
  let γ : ℝ → T*E₂ := fun t ↦ a + t • (b - a)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (h ∘ γ) 0 (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have hγ : HasDerivAt γ (b - a) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (b - a)).const_add a
    have hcomp : HasDerivAt (h ∘ γ) (fderiv ℝ h (γ t) (b - a)) t :=
      (hh (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
    rw [hzero (γ t) (hseg t ht), zero_apply] at hcomp
    exact hcomp.hasDerivWithinAt
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h ∘ γ) (f' := fun _ ↦ (0 : ℝ)) (s := Set.Icc (0 : ℝ) 1) (C := 0)
    hderiv (fun _ _ ↦ by simp) (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [Function.comp_apply, zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  have hγ0 : γ 0 = a := by simp [γ]
  have hγ1 : γ 1 = b := by simp [γ]
  rw [hγ1, hγ0] at hle
  exact hle.symm

/-- Every perturbation `h ∈ planarMagneticPerturbations` is constant `cInf > 0` with vanishing
differential outside a bounded ball, and satisfies global uniform positive lower/upper bounds, a
uniform positive lower bound on `h - dh(p ∂_p)`, and a global bound on `‖dh‖`. -/
theorem exists_const_outside_ball_of_mem_planarMagneticPerturbations
    {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations) :
    ∃ (R cInf hMin hMax δ₀ Dh : ℝ),
      0 < R ∧ 0 < cInf ∧ 0 < hMin ∧ hMin ≤ hMax ∧ 0 < δ₀ ∧ 0 ≤ Dh ∧
      (∀ x : T*E₂, R < ‖x‖ → h x = cInf ∧ fderiv ℝ h x = 0) ∧
      (∀ x : T*E₂, hMin ≤ h x ∧ h x ≤ hMax) ∧
      (∀ x : T*E₂, δ₀ ≤ h x - fderiv ℝ h x (TauCeti.cotangentLiouvilleField x)) ∧
      (∀ x : T*E₂, ‖fderiv ℝ h x‖ ≤ Dh) := by
  rw [mem_planarMagneticPerturbations_iff] at hh
  rcases hh with ⟨hh_smooth, hh_supp, hh_pos, hh_liouv⟩
  have hh_diff : Differentiable ℝ h := hh_smooth.differentiable (by simp)
  have hh_cont : Continuous h := hh_smooth.continuous
  have hfd_cont : Continuous (fderiv ℝ h) := hh_smooth.continuous_fderiv (by simp)
  obtain ⟨R₀, hR₀_ball⟩ := hh_supp.isCompact.isBounded.subset_closedBall (0 : T*E₂)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hzero : ∀ x : T*E₂, R < ‖x‖ → fderiv ℝ h x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ tsupport (fderiv ℝ h) := subset_tsupport _ hne
    have hle : ‖x‖ ≤ R₀ := by
      have := hR₀_ball hmem
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    linarith [le_max_left R₀ 1]
  let qstar : E₂ := (R + 1) • EuclideanSpace.single (0 : Fin 2) 1
  let pstar : StrongDual ℝ E₂ := InnerProductSpace.toDual ℝ E₂ qstar
  have hsingle_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  have hqstar_norm : ‖qstar‖ = R + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hsingle_norm, mul_one]
  have hpstar_norm : ‖pstar‖ = R + 1 := by
    simpa only [pstar, LinearIsometryEquiv.norm_map] using hqstar_norm
  let xstar : T*E₂ := (qstar, pstar)
  have hxstar_norm : ‖xstar‖ = R + 1 := by
    rw [Prod.norm_def, hqstar_norm, hpstar_norm, max_self]
  let cInf : ℝ := h xstar
  have hcInf_pos : 0 < cInf := hh_pos xstar
  have hconst : ∀ x : T*E₂, R < ‖x‖ → h x = cInf ∧ fderiv ℝ h x = 0 := by
    intro x hx
    refine ⟨?_, hzero x hx⟩
    rcases x with ⟨q, p⟩
    have hlt : R < ‖q‖ ∨ R < ‖p‖ := by
      simpa only [Prod.norm_def, lt_max_iff] using hx
    rcases hlt with hq | hp
    · have h1 : h (q, p) = h (q, pstar) :=
        eq_of_fderiv_eq_zero_on_segment hh_diff hzero fun t _ ↦ by
          have hfst : ((q, p) + t • ((q, pstar) - (q, p))).1 = q := by simp
          have hle := norm_fst_le ((q, p) + t • ((q, pstar) - (q, p)))
          rw [hfst] at hle
          exact lt_of_lt_of_le hq hle
      have h2 : h (q, pstar) = h xstar :=
        eq_of_fderiv_eq_zero_on_segment hh_diff hzero fun t _ ↦ by
          have hsnd : ((q, pstar) + t • (xstar - (q, pstar))).2 = pstar := by simp [xstar]
          have hle := norm_snd_le ((q, pstar) + t • (xstar - (q, pstar)))
          rw [hsnd] at hle
          have hp_gt : R < ‖pstar‖ := by linarith [hpstar_norm]
          exact lt_of_lt_of_le hp_gt hle
      exact h1.trans h2
    · have h1 : h (q, p) = h (qstar, p) :=
        eq_of_fderiv_eq_zero_on_segment hh_diff hzero fun t _ ↦ by
          have hsnd : ((q, p) + t • ((qstar, p) - (q, p))).2 = p := by simp
          have hle := norm_snd_le ((q, p) + t • ((qstar, p) - (q, p)))
          rw [hsnd] at hle
          exact lt_of_lt_of_le hp hle
      have h2 : h (qstar, p) = h xstar :=
        eq_of_fderiv_eq_zero_on_segment hh_diff hzero fun t _ ↦ by
          have hfst : ((qstar, p) + t • (xstar - (qstar, p))).1 = qstar := by simp [xstar]
          have hle := norm_fst_le ((qstar, p) + t • (xstar - (qstar, p)))
          rw [hfst] at hle
          have hq_gt : R < ‖qstar‖ := by linarith [hqstar_norm]
          exact lt_of_lt_of_le hq_gt hle
      exact h1.trans h2
  let K : Set (T*E₂) := Metric.closedBall (0 : T*E₂) (R + 1)
  have hK_comp : IsCompact K := isCompact_closedBall (0 : T*E₂) (R + 1)
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by linarith)⟩
  have hxstar_mem : xstar ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right, hxstar_norm]
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := hK_comp.exists_isMinOn hK_ne hh_cont.continuousOn
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := hK_comp.exists_isMaxOn hK_ne hh_cont.continuousOn
  let liouvFn : T*E₂ → ℝ := fun x ↦ h x - fderiv ℝ h x (TauCeti.cotangentLiouvilleField x)
  have hliouv_cont : Continuous liouvFn :=
    hh_cont.sub (hfd_cont.clm_apply TauCeti.cotangentLiouvilleField.continuous)
  obtain ⟨xδ, hxδ_mem, hxδ⟩ := hK_comp.exists_isMinOn hK_ne hliouv_cont.continuousOn
  obtain ⟨xD, hxD_mem, hxD⟩ := hK_comp.exists_isMaxOn hK_ne hfd_cont.norm.continuousOn
  refine ⟨R, cInf, h xmin, h xmax, liouvFn xδ, ‖fderiv ℝ h xD‖,
    hR_pos, hcInf_pos, hh_pos xmin, hxmin hxmax_mem, hh_liouv xδ, norm_nonneg _,
    hconst, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : ‖x‖ ≤ R + 1
    · have hmem : x ∈ K := by rwa [Metric.mem_closedBall, dist_zero_right]
      exact ⟨hxmin hmem, hxmax hmem⟩
    · have hgt : R < ‖x‖ := by linarith
      rw [(hconst x hgt).1]
      exact ⟨hxmin hxstar_mem, hxmax hxstar_mem⟩
  · intro x
    by_cases hx : ‖x‖ ≤ R + 1
    · have hmem : x ∈ K := by rwa [Metric.mem_closedBall, dist_zero_right]
      exact hxδ hmem
    · have hgt : R < ‖x‖ := by linarith
      have hxstar_gt : R < ‖xstar‖ := by linarith [hxstar_norm]
      have h1 : liouvFn x = cInf := by
        simp only [liouvFn, (hconst x hgt).1, (hconst x hgt).2, zero_apply, sub_zero]
      have h2 : liouvFn xstar = cInf := by
        simp only [liouvFn, (hconst xstar hxstar_gt).1, (hconst xstar hxstar_gt).2, zero_apply,
          sub_zero]
      have hle : liouvFn xδ ≤ liouvFn xstar := hxδ hxstar_mem
      linarith
  · intro x
    by_cases hx : ‖x‖ ≤ R + 1
    · have hmem : x ∈ K := by rwa [Metric.mem_closedBall, dist_zero_right]
      exact hxD hmem
    · have hgt : R < ‖x‖ := by linarith
      rw [(hconst x hgt).2, norm_zero]
      exact norm_nonneg _

end PerturbationBounds

/-! ### 2. Smooth Radial Decay Cutoff `coriolisRadialCutoff` -/

section RadialCutoff

private def radialWeight (R₀ : ℝ) (s : ℝ) : ℝ :=
  1 - Real.smoothTransition (s - (R₀ + 1))

private lemma radialWeight_contDiff (R₀ : ℝ) {n : ℕ∞} : ContDiff ℝ n (radialWeight R₀) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

private lemma radialWeight_nonneg (R₀ s : ℝ) : 0 ≤ radialWeight R₀ s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

private lemma radialWeight_le_one (R₀ s : ℝ) : radialWeight R₀ s ≤ 1 :=
  sub_le_self 1 (Real.smoothTransition.nonneg _)

private lemma radialWeight_eq_one {R₀ s : ℝ} (hs : s ≤ R₀ + 1) : radialWeight R₀ s = 1 := by
  simp only [radialWeight, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs), sub_zero]

private lemma radialWeight_eq_zero {R₀ s : ℝ} (hs : R₀ + 2 ≤ s) : radialWeight R₀ s = 0 := by
  have h1 : 1 ≤ s - (R₀ + 1) := by linarith
  simp only [radialWeight, Real.smoothTransition.one_of_one_le h1, sub_self]

private lemma radialWeight_antitone (R₀ : ℝ) : Antitone (radialWeight R₀) := by
  intro a b hab
  simp only [radialWeight]
  linarith [Real.smoothTransition.monotone (sub_le_sub_right hab (R₀ + 1))]

private def radialIntegral (R₀ : ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, 2 * s * radialWeight R₀ s

private lemma hasDerivAt_radialIntegral (R₀ r : ℝ) :
    HasDerivAt (radialIntegral R₀) (2 * r * radialWeight R₀ r) r := by
  have hcont : Continuous fun s : ℝ ↦ 2 * s * radialWeight R₀ s :=
    (continuous_const.mul continuous_id).mul (radialWeight_contDiff R₀ (n := 0)).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 r)) hcont.continuousAt

private lemma contDiff_radialIntegral (R₀ : ℝ) {n : ℕ∞} : ContDiff ℝ n (radialIntegral R₀) := by
  have htop : ContDiff ℝ (⊤ : ℕ∞) (radialIntegral R₀) := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun r ↦ (hasDerivAt_radialIntegral R₀ r).differentiableAt, ?_⟩
    have hderiv_eq : deriv (radialIntegral R₀) = fun r ↦ 2 * r * radialWeight R₀ r :=
      funext fun r ↦ (hasDerivAt_radialIntegral R₀ r).deriv
    rw [hderiv_eq]
    exact (contDiff_const.mul contDiff_id).mul (radialWeight_contDiff R₀)
  exact htop.of_le (by exact_mod_cast le_top)

private lemma radialIntegral_eq_sq {R₀ r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ R₀ + 1) :
    radialIntegral R₀ r = r ^ 2 := by
  have hcongr : radialIntegral R₀ r = ∫ s in (0 : ℝ)..r, 2 * s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr0] at hs
    dsimp only
    rw [radialWeight_eq_one (hs.2.trans hr), mul_one]
  rw [hcongr]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ s ^ 2) (f' := fun s : ℝ ↦ 2 * s) (a := (0 : ℝ)) (b := r)
    (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 r)
  simpa using hftc

private lemma radialIntegral_le_sq (R₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    radialIntegral R₀ r ≤ r ^ 2 := by
  have hcont1 : Continuous fun s : ℝ ↦ 2 * s * radialWeight R₀ s :=
    (continuous_const.mul continuous_id).mul (radialWeight_contDiff R₀ (n := 0)).continuous
  have hcont2 : Continuous fun s : ℝ ↦ (2 : ℝ) * s := continuous_const.mul continuous_id
  have hle : radialIntegral R₀ r ≤ ∫ s in (0 : ℝ)..r, 2 * s := by
    apply intervalIntegral.integral_mono_on hr (hcont1.intervalIntegrable 0 r)
      (hcont2.intervalIntegrable 0 r)
    intro s hs
    have h2s : 0 ≤ 2 * s := by linarith [hs.1]
    nlinarith [radialWeight_le_one R₀ s]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ s ^ 2) (f' := fun s : ℝ ↦ 2 * s) (a := (0 : ℝ)) (b := r)
    (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
    (hcont2.intervalIntegrable 0 r)
  linarith [show (∫ s in (0 : ℝ)..r, 2 * s) = r ^ 2 by simpa using hftc]

private lemma sq_mul_radialWeight_le_radialIntegral (R₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ 2 * radialWeight R₀ r ≤ radialIntegral R₀ r := by
  have hcont1 : Continuous fun s : ℝ ↦ 2 * s * radialWeight R₀ r :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hcont2 : Continuous fun s : ℝ ↦ 2 * s * radialWeight R₀ s :=
    (continuous_const.mul continuous_id).mul (radialWeight_contDiff R₀ (n := 0)).continuous
  have hmono : (∫ s in (0 : ℝ)..r, 2 * s * radialWeight R₀ r) ≤ radialIntegral R₀ r := by
    apply intervalIntegral.integral_mono_on hr (hcont1.intervalIntegrable 0 r)
      (hcont2.intervalIntegrable 0 r)
    intro s hs
    have h2s : 0 ≤ 2 * s := by linarith [hs.1]
    exact mul_le_mul_of_nonneg_left (radialWeight_antitone R₀ hs.2) h2s
  have hftc : (∫ s in (0 : ℝ)..r, 2 * s) = r ^ 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ s ^ 2) (f' := fun s : ℝ ↦ 2 * s) (a := (0 : ℝ)) (b := r)
      (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 r)
    simpa using h
  rw [intervalIntegral.integral_mul_const, hftc] at hmono
  exact hmono

private lemma radialIntegral_mono {R₀ a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    radialIntegral R₀ a ≤ radialIntegral R₀ b := by
  have hcont : Continuous fun s : ℝ ↦ 2 * s * radialWeight R₀ s :=
    (continuous_const.mul continuous_id).mul (radialWeight_contDiff R₀ (n := 0)).continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 a) (hcont.intervalIntegrable (μ := volume) a b)
  have hnonneg : 0 ≤ ∫ s in a..b, 2 * s * radialWeight R₀ s :=
    intervalIntegral.integral_nonneg hab fun s hs ↦
      mul_nonneg (by linarith [hs.1]) (radialWeight_nonneg R₀ s)
  dsimp only [radialIntegral]
  linarith

private lemma radialIntegral_eq_of_ge {R₀ r : ℝ} (hr : R₀ + 2 ≤ r) :
    radialIntegral R₀ r = radialIntegral R₀ (R₀ + 2) := by
  have hcont : Continuous fun s : ℝ ↦ 2 * s * radialWeight R₀ s :=
    (continuous_const.mul continuous_id).mul (radialWeight_contDiff R₀ (n := 0)).continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (R₀ + 2))
    (hcont.intervalIntegrable (μ := volume) (R₀ + 2) r)
  have hzero : (∫ s in (R₀ + 2)..r, 2 * s * radialWeight R₀ s) = 0 := by
    have hcongr : (∫ s in (R₀ + 2)..r, 2 * s * radialWeight R₀ s) =
        ∫ _ in (R₀ + 2)..r, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hr] at hs
      dsimp only
      rw [radialWeight_eq_zero hs.1, mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  dsimp only [radialIntegral]
  linarith

/-- Smooth radial decay cutoff `χ(r)` equal to `1` for `r ≤ R₀ + 1` and decaying as `C / r²`
for `r ≥ R₀ + 2`, defined via `χ(r) = (∫₀ʳ 2 s (1 - smoothTransition (s - (R₀ + 1))) ds) / r²`
for `r > R₀ + 1`. -/
def coriolisRadialCutoff (R₀ : ℝ) (r : ℝ) : ℝ :=
  if r ≤ R₀ + 1 then 1 else radialIntegral R₀ r / r ^ 2

/-- Definitional expansion of `coriolisRadialCutoff`. -/
theorem coriolisRadialCutoff_def (R₀ r : ℝ) :
    coriolisRadialCutoff R₀ r =
      if r ≤ R₀ + 1 then 1
      else (∫ s in (0 : ℝ)..r, 2 * s * (1 - Real.smoothTransition (s - (R₀ + 1)))) / r ^ 2 := by
  rw [coriolisRadialCutoff, radialIntegral]
  rfl

/-- `coriolisRadialCutoff R₀ r = 1` for `r ≤ R₀ + 1`. -/
@[simp]
theorem coriolisRadialCutoff_eq_one_of_le {R₀ r : ℝ} (hr : r ≤ R₀ + 1) :
    coriolisRadialCutoff R₀ r = 1 := by
  rw [coriolisRadialCutoff, ite_eq_left_iff]
  exact fun h ↦ (h hr).elim

private lemma coriolisRadialCutoff_eq_div_of_pos {R₀ r : ℝ} (hr : 0 < r) :
    coriolisRadialCutoff R₀ r = radialIntegral R₀ r / r ^ 2 := by
  by_cases hle : r ≤ R₀ + 1
  · rw [coriolisRadialCutoff_eq_one_of_le hle, radialIntegral_eq_sq hr.le hle,
      div_self (pow_ne_zero 2 hr.ne')]
  · rw [coriolisRadialCutoff, ite_eq_right_iff]
    exact fun h ↦ (hle h).elim

/-- `coriolisRadialCutoff R₀ r` is strictly positive for all `r : ℝ` when `0 < R₀`. -/
theorem coriolisRadialCutoff_pos {R₀ : ℝ} (hR₀ : 0 < R₀) (r : ℝ) :
    0 < coriolisRadialCutoff R₀ r := by
  by_cases hle : r ≤ R₀ + 1
  · rw [coriolisRadialCutoff_eq_one_of_le hle]
    exact zero_lt_one
  · push Not at hle
    have hr : 0 < r := by linarith
    rw [coriolisRadialCutoff_eq_div_of_pos hr]
    have hge : (R₀ + 1) ^ 2 ≤ radialIntegral R₀ r := by
      have h1 := radialIntegral_mono (R₀ := R₀) (by linarith : (0 : ℝ) ≤ R₀ + 1) hle.le
      rwa [radialIntegral_eq_sq (by linarith) le_rfl] at h1
    have hnum : 0 < radialIntegral R₀ r := lt_of_lt_of_le (sq_pos_of_pos (by linarith)) hge
    exact div_pos hnum (sq_pos_of_pos hr)

/-- `coriolisRadialCutoff R₀ r ≤ 1` for all `r : ℝ` when `0 < R₀`. -/
theorem coriolisRadialCutoff_le_one {R₀ : ℝ} (hR₀ : 0 < R₀) (r : ℝ) :
    coriolisRadialCutoff R₀ r ≤ 1 := by
  by_cases hle : r ≤ R₀ + 1
  · rw [coriolisRadialCutoff_eq_one_of_le hle]
  · push Not at hle
    have hr : 0 < r := by linarith
    rw [coriolisRadialCutoff_eq_div_of_pos hr, div_le_one (sq_pos_of_pos hr)]
    exact radialIntegral_le_sq R₀ hr.le

/-- `coriolisRadialCutoff R₀` is `C^n` at every `r > 0` for all `n : ℕ∞`. -/
theorem contDiffAt_coriolisRadialCutoff {R₀ : ℝ} {r : ℝ} (hr : 0 < r)
    {n : ℕ∞} : ContDiffAt ℝ n (coriolisRadialCutoff R₀) r := by
  have hev : coriolisRadialCutoff R₀ =ᶠ[𝓝 r] fun s ↦ radialIntegral R₀ s / s ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    exact coriolisRadialCutoff_eq_div_of_pos hs
  have hdiv : ContDiffAt ℝ n (fun s : ℝ ↦ radialIntegral R₀ s / s ^ 2) r :=
    (contDiff_radialIntegral R₀).contDiffAt.div (contDiff_id.pow 2).contDiffAt
      (pow_ne_zero 2 hr.ne')
  exact hdiv.congr_of_eventuallyEq hev

/-- The radial function `q ↦ coriolisRadialCutoff R₀ ‖q‖` is `C^n` on `ℝ²` for all `n : ℕ∞`. -/
theorem contDiff_coriolisRadialCutoff_norm {R₀ : ℝ} (hR₀ : 0 < R₀) {n : ℕ∞} :
    ContDiff ℝ n (fun q : E₂ ↦ coriolisRadialCutoff R₀ ‖q‖) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q = 0
  · subst hq
    have hev : (fun y : E₂ ↦ coriolisRadialCutoff R₀ ‖y‖) =ᶠ[𝓝 (0 : E₂)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E₂) (by linarith : (0 : ℝ) < R₀ + 1)] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact coriolisRadialCutoff_eq_one_of_le hy.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    exact (contDiffAt_coriolisRadialCutoff hpos).comp q (contDiffAt_id.norm ℝ hq)

private lemma hasDerivAt_coriolisRadialCutoff_of_pos {R₀ r : ℝ} (hr : 0 < r) :
    HasDerivAt (coriolisRadialCutoff R₀)
      (2 * (r ^ 2 * radialWeight R₀ r - radialIntegral R₀ r) / r ^ 3) r := by
  have hev : coriolisRadialCutoff R₀ =ᶠ[𝓝 r] fun s ↦ radialIntegral R₀ s / s ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    exact coriolisRadialCutoff_eq_div_of_pos hs
  have hdiv : HasDerivAt (fun s : ℝ ↦ radialIntegral R₀ s / s ^ 2)
      ((2 * r * radialWeight R₀ r * r ^ 2 - radialIntegral R₀ r * (2 * r)) / (r ^ 2) ^ 2) r := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact HasDerivAt.div (hasDerivAt_radialIntegral R₀ r) hsq (pow_ne_zero 2 hr.ne')
  have hsimp : (2 * r * radialWeight R₀ r * r ^ 2 - radialIntegral R₀ r * (2 * r)) / (r ^ 2) ^ 2 =
      2 * (r ^ 2 * radialWeight R₀ r - radialIntegral R₀ r) / r ^ 3 := by
    have hrne : r ≠ 0 := hr.ne'
    field_simp [hrne]
  rw [hsimp] at hdiv
  exact hdiv.congr_of_eventuallyEq hev

/-- Non-positivity of the radial derivative `χ'(r) ≤ 0` for `r > 0`. -/
theorem deriv_coriolisRadialCutoff_nonpos {R₀ : ℝ} {r : ℝ} (hr : 0 < r) :
    deriv (coriolisRadialCutoff R₀) r ≤ 0 := by
  rw [(hasDerivAt_coriolisRadialCutoff_of_pos hr).deriv]
  have hnum : 2 * (r ^ 2 * radialWeight R₀ r - radialIntegral R₀ r) ≤ 0 := by
    linarith [sq_mul_radialWeight_le_radialIntegral R₀ hr.le]
  exact div_nonpos_of_nonpos_of_nonneg hnum (pow_nonneg hr.le 3)

/-- Radial convexity inequality `2 χ(r) + r χ'(r) ≥ 0` for `r > 0`. -/
theorem two_mul_coriolisRadialCutoff_add_mul_deriv_nonneg {R₀ : ℝ}
    {r : ℝ} (hr : 0 < r) :
    0 ≤ 2 * coriolisRadialCutoff R₀ r + r * deriv (coriolisRadialCutoff R₀) r := by
  rw [coriolisRadialCutoff_eq_div_of_pos hr, (hasDerivAt_coriolisRadialCutoff_of_pos hr).deriv]
  have hident : 2 * (radialIntegral R₀ r / r ^ 2) +
      r * (2 * (r ^ 2 * radialWeight R₀ r - radialIntegral R₀ r) / r ^ 3) =
      2 * radialWeight R₀ r := by
    have hrne : r ≠ 0 := hr.ne'
    field_simp [hrne]
    ring
  rw [hident]
  exact mul_nonneg (by norm_num) (radialWeight_nonneg R₀ r)

/-- `deriv (coriolisRadialCutoff R₀) r = 0` for `r < R₀ + 1`. -/
theorem deriv_coriolisRadialCutoff_eq_zero_of_lt {R₀ : ℝ} {r : ℝ} (hr : r < R₀ + 1) :
    deriv (coriolisRadialCutoff R₀) r = 0 := by
  have hev : coriolisRadialCutoff R₀ =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds hr] with s hs
    exact coriolisRadialCutoff_eq_one_of_le (le_of_lt hs)
  rw [hev.deriv_eq, deriv_const]

/-- Uniform global decay bounds on `r χ(r)` and `r² |χ'(r)|`. -/
theorem exists_bounds_coriolisRadialCutoff {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ r : ℝ, 0 ≤ r → r * coriolisRadialCutoff R₀ r ≤ M₁) ∧
      (∀ r : ℝ, 0 < r → r ^ 2 * |deriv (coriolisRadialCutoff R₀) r| ≤ M₂) := by
  let M₁ : ℝ := (R₀ + 2) ^ 2 / (R₀ + 1)
  have hR1 : 0 < R₀ + 1 := by linarith
  have hM₁_nonneg : 0 ≤ M₁ := div_nonneg (sq_nonneg _) hR1.le
  have hbound₁ : ∀ r : ℝ, 0 ≤ r → r * coriolisRadialCutoff R₀ r ≤ M₁ := by
    intro r hr
    by_cases hle : r ≤ R₀ + 1
    · rw [coriolisRadialCutoff_eq_one_of_le hle, mul_one]
      have h1 : R₀ + 1 ≤ M₁ := by
        rw [le_div_iff₀ hR1]
        nlinarith
      linarith
    · push Not at hle
      have hr_pos : 0 < r := by linarith
      rw [coriolisRadialCutoff_eq_div_of_pos hr_pos]
      have hmul : r * (radialIntegral R₀ r / r ^ 2) = radialIntegral R₀ r / r := by
        have hrne : r ≠ 0 := hr_pos.ne'
        field_simp [hrne]
      rw [hmul]
      have hg_le : radialIntegral R₀ r ≤ (R₀ + 2) ^ 2 := by
        by_cases h2 : r ≤ R₀ + 2
        · exact (radialIntegral_mono hr h2).trans (radialIntegral_le_sq R₀ (by linarith))
        · push Not at h2
          rw [radialIntegral_eq_of_ge h2.le]
          exact radialIntegral_le_sq R₀ (by linarith)
      have hdiv1 : radialIntegral R₀ r / r ≤ (R₀ + 2) ^ 2 / r :=
        div_le_div_of_nonneg_right hg_le hr_pos.le
      have hdiv2 : (R₀ + 2) ^ 2 / r ≤ (R₀ + 2) ^ 2 / (R₀ + 1) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hR1 hle.le
      exact hdiv1.trans hdiv2
  refine ⟨M₁, 2 * M₁, hM₁_nonneg, by linarith, hbound₁, ?_⟩
  intro r hr
  have hd_nonpos := deriv_coriolisRadialCutoff_nonpos (R₀ := R₀) hr
  have hconv := two_mul_coriolisRadialCutoff_add_mul_deriv_nonneg (R₀ := R₀) hr
  rw [abs_of_nonpos hd_nonpos]
  have hstep : r ^ 2 * -deriv (coriolisRadialCutoff R₀) r =
      r * -(r * deriv (coriolisRadialCutoff R₀) r) := by ring
  rw [hstep]
  have h1 : -(r * deriv (coriolisRadialCutoff R₀) r) ≤ 2 * coriolisRadialCutoff R₀ r := by
    linarith
  have h2 : r * -(r * deriv (coriolisRadialCutoff R₀) r) ≤ r * (2 * coriolisRadialCutoff R₀ r) :=
    mul_le_mul_of_nonneg_left h1 hr.le
  have h3 := hbound₁ r hr.le
  linarith

end RadialCutoff

/-! ### 3. Modified Planar Coriolis Hamiltonian and Derivatives -/

section ModHamiltonian

/-- The radially modified planar magnetic Coriolis Hamiltonian
`H_mod(q, p) = ‖p‖² / 2 + χ(‖q‖) p_θ(q, p) - h(q, p)`. -/
def modPlanarCoriolisHam (h : T*E₂ → ℝ) (R₀ : ℝ) (x : T*E₂) : ℝ :=
  1 / 2 * ‖x.2‖ ^ 2 + coriolisRadialCutoff R₀ ‖x.1‖ * planarAngMom x - h x

/-- Definitional expansion of `modPlanarCoriolisHam`. -/
theorem modPlanarCoriolisHam_def (h : T*E₂ → ℝ) (R₀ : ℝ) (x : T*E₂) :
    modPlanarCoriolisHam h R₀ x =
      1 / 2 * ‖x.2‖ ^ 2 + coriolisRadialCutoff R₀ ‖x.1‖ * planarAngMom x - h x := by
  rw [modPlanarCoriolisHam]

/-- Inside `‖x.1‖ ≤ R₀ + 1`, `modPlanarCoriolisHam h R₀` agrees with `planarCoriolisHam - h`. -/
theorem modPlanarCoriolisHam_eq_sub_of_norm_le {h : T*E₂ → ℝ} {R₀ : ℝ} {x : T*E₂}
    (hx : ‖x.1‖ ≤ R₀ + 1) :
    modPlanarCoriolisHam h R₀ x = planarCoriolisHam x - h x := by
  rw [modPlanarCoriolisHam_def, coriolisRadialCutoff_eq_one_of_le hx, one_mul,
    planarCoriolisHam_def]

/-- Smoothness of `modPlanarCoriolisHam h R₀` of order `n : ℕ∞`. -/
theorem contDiff_modPlanarCoriolisHam {h : T*E₂ → ℝ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {n : ℕ∞} (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (modPlanarCoriolisHam h R₀) := by
  have heq : modPlanarCoriolisHam h R₀ =
      fun x : T*E₂ ↦ 1 / 2 * ‖x.2‖ ^ 2 + coriolisRadialCutoff R₀ ‖x.1‖ * planarAngMom x - h x :=
    funext (modPlanarCoriolisHam_def h R₀)
  have hnorm : ContDiff ℝ n (fun x : T*E₂ ↦ ‖x.2‖ ^ 2) := by
    have heq2 : (fun x : T*E₂ ↦ ‖x.2‖ ^ 2) =
        fun x : T*E₂ ↦ ⟪planarMomVec x.2, planarMomVec x.2⟫_ℝ := by
      ext x
      rw [← norm_planarMomVec, real_inner_self_eq_norm_sq]
    rw [heq2]
    have hcomp : ContDiff ℝ n (fun x : T*E₂ ↦ planarMomVec x.2) :=
      contDiff_planarMomVec.comp (contDiff_snd (E := E₂) (F := StrongDual ℝ E₂))
    exact ContDiff.inner (𝕜 := ℝ) hcomp hcomp
  have hchi : ContDiff ℝ n (fun x : T*E₂ ↦ coriolisRadialCutoff R₀ ‖x.1‖) :=
    (contDiff_coriolisRadialCutoff_norm hR₀).comp (contDiff_fst (E := E₂) (F := StrongDual ℝ E₂))
  rw [heq]
  exact ((contDiff_const.mul hnorm).add (hchi.mul contDiff_planarAngMom)).sub hh

private lemma inner_planarRotVec_left' (u v : E₂) :
    ⟪planarRotVec u, v⟫_ℝ = -⟪u, planarRotVec v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    planarRotVec_apply_zero, planarRotVec_apply_one, star_trivial]
  ring

private lemma inner_planarRotVec_momVec_left' (p : StrongDual ℝ E₂) (q : E₂) :
    ⟪planarRotVec (planarMomVec p), q⟫_ℝ = planarMomVec p 0 * q 1 - planarMomVec p 1 * q 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    planarRotVec_apply_zero, planarRotVec_apply_one, star_trivial]
  ring

private lemma inner_momVec_planarRotVec' (p : StrongDual ℝ E₂) (q : E₂) :
    ⟪planarMomVec p, planarRotVec q⟫_ℝ = -planarAngMom (q, p) := by
  have h1 := inner_planarRotVec_left' (planarMomVec p) q
  rw [inner_planarRotVec_momVec_left'] at h1
  rw [planarAngMom_def]
  linarith

private lemma abs_planarAngMom_le (x : T*E₂) : |planarAngMom x| ≤ ‖x.2‖ * ‖x.1‖ := by
  have h1 : planarAngMom x = ⟪planarRotVec (planarMomVec x.2), x.1⟫_ℝ := by
    rw [planarAngMom_def, inner_planarRotVec_momVec_left']
  rw [h1]
  calc |⟪planarRotVec (planarMomVec x.2), x.1⟫_ℝ|
      ≤ ‖planarRotVec (planarMomVec x.2)‖ * ‖x.1‖ := abs_real_inner_le_norm _ _
    _ = ‖x.2‖ * ‖x.1‖ := by rw [norm_planarRotVec, norm_planarMomVec]

private lemma hasFDerivAt_coriolisRadialCutoff_norm {R₀ : ℝ} (hR₀ : 0 < R₀) (q : E₂) :
    HasFDerivAt (fun y : E₂ ↦ coriolisRadialCutoff R₀ ‖y‖)
      (InnerProductSpace.toDual ℝ E₂ ((deriv (coriolisRadialCutoff R₀) ‖q‖ / ‖q‖) • q)) q := by
  by_cases hq : q = 0
  · subst hq
    have hzero : (InnerProductSpace.toDual ℝ E₂
        ((deriv (coriolisRadialCutoff R₀) ‖(0 : E₂)‖ / ‖(0 : E₂)‖) • (0 : E₂))) = 0 := by
      simp
    rw [hzero]
    have hev : (fun y : E₂ ↦ coriolisRadialCutoff R₀ ‖y‖) =ᶠ[𝓝 (0 : E₂)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E₂) (by linarith : (0 : ℝ) < R₀ + 1)] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact coriolisRadialCutoff_eq_one_of_le hy.le
    exact (hasFDerivAt_const (1 : ℝ) (0 : E₂)).congr_of_eventuallyEq hev
  · have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hnorm_sq : HasFDerivAt (fun y : E₂ ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ q) q := by
      have heq : (fun y : E₂ ↦ ‖y‖ ^ 2) = fun y : E₂ ↦ ⟪y, y⟫_ℝ := by
        ext y
        rw [real_inner_self_eq_norm_sq]
      rw [heq]
      have h := (hasFDerivAt_id q).inner ℝ (hasFDerivAt_id q)
      refine h.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, smul_eq_mul,
        innerSL_apply_apply, id_eq, real_inner_comm δ q]
      ring
    have hnorm : HasFDerivAt (fun y : E₂ ↦ ‖y‖) ((‖q‖⁻¹) • innerSL ℝ q) q := by
      have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖q‖ ^ 2))) (‖q‖ ^ 2) :=
        Real.hasDerivAt_sqrt (sq_pos_of_pos hpos).ne'
      have hcomp := hsqrt.comp_hasFDerivAt q hnorm_sq
      have heq : (Real.sqrt ∘ fun y : E₂ ↦ ‖y‖ ^ 2) = fun y : E₂ ↦ ‖y‖ := by
        ext y
        simp [Real.sqrt_sq (norm_nonneg y)]
      rw [heq] at hcomp
      refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Real.sqrt_sq (norm_nonneg q)]
      have hne : ‖q‖ ≠ 0 := hpos.ne'
      field_simp [hne]
    have hchi : HasDerivAt (coriolisRadialCutoff R₀)
        (deriv (coriolisRadialCutoff R₀) ‖q‖) ‖q‖ :=
      (contDiffAt_coriolisRadialCutoff (R₀ := R₀) hpos (n := 1)).differentiableAt one_ne_zero
        |>.hasDerivAt
    have hcomp := hchi.comp_hasFDerivAt q hnorm
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    ring

/-- Explicit Fréchet derivative of `modPlanarCoriolisHam h R₀` at any point `x : T*E₂`. -/
theorem hasFDerivAt_modPlanarCoriolisHam {h : T*E₂ → ℝ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {x : T*E₂} {h' : T*E₂ →L[ℝ] ℝ} (hh : HasFDerivAt h h' x) :
    HasFDerivAt (modPlanarCoriolisHam h R₀)
      (((InnerProductSpace.toDual ℝ E₂
          ((deriv (coriolisRadialCutoff R₀) ‖x.1‖ * planarAngMom x / ‖x.1‖) • x.1 +
            coriolisRadialCutoff R₀ ‖x.1‖ • planarRotVec (planarMomVec x.2))).comp
          (ContinuousLinearMap.fst ℝ E₂ (StrongDual ℝ E₂))) +
       ((ContinuousLinearMap.apply ℝ ℝ
          (planarMomVec x.2 - coriolisRadialCutoff R₀ ‖x.1‖ • planarRotVec x.1)).comp
          (ContinuousLinearMap.snd ℝ E₂ (StrongDual ℝ E₂))) - h') x := by
  let projQ0 : T*E₂ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (ι := Fin 2) 0).comp (ContinuousLinearMap.fst ℝ E₂ (StrongDual ℝ E₂))
  let projQ1 : T*E₂ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (ι := Fin 2) 1).comp (ContinuousLinearMap.fst ℝ E₂ (StrongDual ℝ E₂))
  let hm : T*E₂ →L[ℝ] E₂ :=
    (InnerProductSpace.toDual ℝ E₂).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ E₂ (StrongDual ℝ E₂))
  let projP0 : T*E₂ →L[ℝ] ℝ := (EuclideanSpace.proj (ι := Fin 2) 0).comp hm
  let projP1 : T*E₂ →L[ℝ] ℝ := (EuclideanSpace.proj (ι := Fin 2) 1).comp hm
  have hhm_apply : ∀ y : T*E₂, hm y = planarMomVec y.2 := fun y ↦ by
    rw [planarMomVec_def]; rfl
  have hkin : HasFDerivAt (fun y : T*E₂ ↦ (1 / 2 : ℝ) * ‖y.2‖ ^ 2)
      ((InnerProductSpace.toDual ℝ E₂ (planarMomVec x.2)).comp hm) x := by
    have heq : (fun y : T*E₂ ↦ (1 / 2 : ℝ) * ‖y.2‖ ^ 2) =
        fun y : T*E₂ ↦ (1 / 2 : ℝ) * ⟪hm y, hm y⟫_ℝ := by
      funext y
      rw [hhm_apply, ← norm_planarMomVec, real_inner_self_eq_norm_sq]
    rw [heq]
    have hinner :=
      ((hm.hasFDerivAt (x := x)).inner ℝ (hm.hasFDerivAt (x := x))).const_mul (1 / 2 : ℝ)
    refine hinner.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    rw [hhm_apply x, real_inner_comm (hm δ) (planarMomVec x.2)]
    ring
  have hprojP0 : ∀ y : T*E₂, projP0 y = planarMomVec y.2 0 := fun y ↦ by
    change (EuclideanSpace.proj (ι := Fin 2) 0) (hm y) = planarMomVec y.2 0
    rw [hhm_apply]
    rfl
  have hprojP1 : ∀ y : T*E₂, projP1 y = planarMomVec y.2 1 := fun y ↦ by
    change (EuclideanSpace.proj (ι := Fin 2) 1) (hm y) = planarMomVec y.2 1
    rw [hhm_apply]
    rfl
  have hang : HasFDerivAt planarAngMom
      ((planarMomVec x.2 0 • projQ1 + x.1 1 • projP0) -
       (planarMomVec x.2 1 • projQ0 + x.1 0 • projP1)) x := by
    have heq : planarAngMom =
        fun y : T*E₂ ↦ projP0 y * projQ1 y - projP1 y * projQ0 y := by
      funext y
      rw [planarAngMom_def, hprojP0, hprojP1]
      rfl
    rw [heq]
    have hraw := ((projP0.hasFDerivAt (x := x)).mul (projQ1.hasFDerivAt (x := x))).sub
      ((projP1.hasFDerivAt (x := x)).mul (projQ0.hasFDerivAt (x := x)))
    refine hraw.congr_fderiv ?_
    have hq0x : projQ0 x = x.1 0 := rfl
    have hq1x : projQ1 x = x.1 1 := rfl
    rw [hprojP0 x, hprojP1 x, hq0x, hq1x]
  have hchi : HasFDerivAt (fun y : T*E₂ ↦ coriolisRadialCutoff R₀ ‖y.1‖)
      ((InnerProductSpace.toDual ℝ E₂ ((deriv (coriolisRadialCutoff R₀) ‖x.1‖ / ‖x.1‖) • x.1)).comp
        (ContinuousLinearMap.fst ℝ E₂ (StrongDual ℝ E₂))) x :=
    (hasFDerivAt_coriolisRadialCutoff_norm hR₀ x.1).comp x
      (ContinuousLinearMap.fst ℝ E₂ (StrongDual ℝ E₂)).hasFDerivAt
  have hprod := hchi.mul hang
  have hall := (hkin.add hprod).sub hh
  have heq : modPlanarCoriolisHam h R₀ =
      fun y : T*E₂ ↦ 1 / 2 * ‖y.2‖ ^ 2 + coriolisRadialCutoff R₀ ‖y.1‖ * planarAngMom y - h y :=
    funext (modPlanarCoriolisHam_def h R₀)
  rw [heq]
  refine hall.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply, smul_eq_mul,
    inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [inner_planarRotVec_momVec_left', ← planarMomVec_apply]
  have hq0 : projQ0 δ = δ.1 0 := rfl
  have hq1 : projQ1 δ = δ.1 1 := rfl
  rw [hhm_apply δ, hq0, hq1, hprojP0 δ, hprojP1 δ, inner_sub_right, inner_smul_right,
    inner_momVec_planarRotVec', planarAngMom_def, planarAngMom_def]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, star_trivial]
  ring

/-- Evaluation of `d(modPlanarCoriolisHam h R₀)` along the cotangent Liouville field `p ∂_p`. -/
theorem fderiv_modPlanarCoriolisHam_cotangentLiouvilleField {h : T*E₂ → ℝ} {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hh : ContDiff ℝ 1 h) (x : T*E₂) :
    fderiv ℝ (modPlanarCoriolisHam h R₀) x (TauCeti.cotangentLiouvilleField x) =
      1 / 2 * ‖x.2‖ ^ 2 + modPlanarCoriolisHam h R₀ x + h x -
        fderiv ℝ h x (TauCeti.cotangentLiouvilleField x) := by
  have hhd : HasFDerivAt h (fderiv ℝ h x) x := (hh.differentiable one_ne_zero x).hasFDerivAt
  rw [(hasFDerivAt_modPlanarCoriolisHam hR₀ hhd).fderiv, TauCeti.cotangentLiouvilleField_apply]
  simp only [sub_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', map_zero, zero_add, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.apply_apply, map_sub, map_smul, smul_apply, smul_eq_mul]
  rw [← planarMomVec_apply, ← planarMomVec_apply, real_inner_self_eq_norm_sq, norm_planarMomVec,
    inner_momVec_planarRotVec', modPlanarCoriolisHam_def]
  ring

/-- Explicit Hamiltonian vector field `X_{H_mod}` at any point where `fderiv ℝ h x = 0`. -/
theorem cotangentHamVecField_modPlanarCoriolisHam_of_const {h : T*E₂ → ℝ} {R₀ : ℝ}
    (hR₀ : 0 < R₀) {x : T*E₂} (hh : DifferentiableAt ℝ h x) (hdh : fderiv ℝ h x = 0) :
    cotangentHamVecField (modPlanarCoriolisHam h R₀) x =
      (planarMomVec x.2 - coriolisRadialCutoff R₀ ‖x.1‖ • planarRotVec x.1,
        -InnerProductSpace.toDual ℝ E₂
          ((deriv (coriolisRadialCutoff R₀) ‖x.1‖ * planarAngMom x / ‖x.1‖) • x.1 +
            coriolisRadialCutoff R₀ ‖x.1‖ • planarRotVec (planarMomVec x.2))) := by
  apply cotangentHamVecField_eq_of_hasFDerivAt
  have hhd : HasFDerivAt h (0 : T*E₂ →L[ℝ] ℝ) x := by
    simpa only [hdh] using hh.hasFDerivAt
  simpa only [neg_neg, sub_zero] using hasFDerivAt_modPlanarCoriolisHam hR₀ hhd

/-- Vertical (fiber) derivative bound for `modPlanarCoriolisHam h R₀`. -/
theorem fderiv_modPlanarCoriolisHam_zero_snd_norm_le {h : T*E₂ → ℝ} {R₀ M₁ Dh : ℝ}
    (hR₀ : 0 < R₀) (hh : ContDiff ℝ 1 h)
    (hM₁ : ∀ r : ℝ, 0 ≤ r → r * coriolisRadialCutoff R₀ r ≤ M₁)
    (hDh : ∀ x : T*E₂, ‖fderiv ℝ h x‖ ≤ Dh)
    (x : T*E₂) (δp : StrongDual ℝ E₂) :
    ‖fderiv ℝ (modPlanarCoriolisHam h R₀) x (0, δp)‖ ≤ (‖x.2‖ + M₁ + Dh) * ‖δp‖ := by
  have hhd : HasFDerivAt h (fderiv ℝ h x) x := (hh.differentiable one_ne_zero x).hasFDerivAt
  rw [(hasFDerivAt_modPlanarCoriolisHam hR₀ hhd).fderiv]
  simp only [sub_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', map_zero, zero_add, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.apply_apply]
  have hvec : ‖planarMomVec x.2 - coriolisRadialCutoff R₀ ‖x.1‖ • planarRotVec x.1‖ ≤
      ‖x.2‖ + M₁ := by
    calc ‖planarMomVec x.2 - coriolisRadialCutoff R₀ ‖x.1‖ • planarRotVec x.1‖
        ≤ ‖planarMomVec x.2‖ + ‖coriolisRadialCutoff R₀ ‖x.1‖ • planarRotVec x.1‖ :=
          norm_sub_le _ _
      _ = ‖x.2‖ + |coriolisRadialCutoff R₀ ‖x.1‖| * ‖x.1‖ := by
          rw [norm_planarMomVec, norm_smul, Real.norm_eq_abs, norm_planarRotVec]
      _ = ‖x.2‖ + ‖x.1‖ * coriolisRadialCutoff R₀ ‖x.1‖ := by
          rw [abs_of_pos (coriolisRadialCutoff_pos hR₀ _), mul_comm]
      _ ≤ ‖x.2‖ + M₁ := by linarith [hM₁ ‖x.1‖ (norm_nonneg _)]
  have h1 : ‖δp (planarMomVec x.2 - coriolisRadialCutoff R₀ ‖x.1‖ • planarRotVec x.1)‖ ≤
      (‖x.2‖ + M₁) * ‖δp‖ := by
    calc ‖δp (planarMomVec x.2 - coriolisRadialCutoff R₀ ‖x.1‖ • planarRotVec x.1)‖
        ≤ ‖δp‖ * ‖planarMomVec x.2 - coriolisRadialCutoff R₀ ‖x.1‖ • planarRotVec x.1‖ :=
          δp.le_opNorm _
      _ ≤ ‖δp‖ * (‖x.2‖ + M₁) := mul_le_mul_of_nonneg_left hvec (norm_nonneg _)
      _ = (‖x.2‖ + M₁) * ‖δp‖ := mul_comm _ _
  have h2 : ‖fderiv ℝ h x (0, δp)‖ ≤ Dh * ‖δp‖ := by
    calc ‖fderiv ℝ h x (0, δp)‖
        ≤ ‖fderiv ℝ h x‖ * ‖((0 : E₂), δp)‖ := (fderiv ℝ h x).le_opNorm _
      _ = ‖fderiv ℝ h x‖ * ‖δp‖ := by
          rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      _ ≤ Dh * ‖δp‖ := mul_le_mul_of_nonneg_right (hDh x) (norm_nonneg _)
  calc ‖δp (planarMomVec x.2 - coriolisRadialCutoff R₀ ‖x.1‖ • planarRotVec x.1) -
          fderiv ℝ h x (0, δp)‖
      ≤ ‖δp (planarMomVec x.2 - coriolisRadialCutoff R₀ ‖x.1‖ • planarRotVec x.1)‖ +
          ‖fderiv ℝ h x (0, δp)‖ := norm_sub_le _ _
    _ ≤ (‖x.2‖ + M₁) * ‖δp‖ + Dh * ‖δp‖ := add_le_add h1 h2
    _ = (‖x.2‖ + M₁ + Dh) * ‖δp‖ := by ring

/-- Horizontal (base) derivative bound for `modPlanarCoriolisHam h R₀`. -/
theorem fderiv_modPlanarCoriolisHam_fst_zero_norm_le {h : T*E₂ → ℝ} {R₀ M₂ Dh : ℝ}
    (hR₀ : 0 < R₀) (hh : ContDiff ℝ 1 h) (hM₂_nonneg : 0 ≤ M₂)
    (hM₂ : ∀ r : ℝ, 0 < r → r ^ 2 * |deriv (coriolisRadialCutoff R₀) r| ≤ M₂)
    (hDh : ∀ x : T*E₂, ‖fderiv ℝ h x‖ ≤ Dh)
    (x : T*E₂) (δq : E₂) :
    ‖fderiv ℝ (modPlanarCoriolisHam h R₀) x (δq, 0)‖ ≤
      (M₂ / (R₀ + 1) * ‖x.2‖ + ‖x.2‖ + Dh) * ‖δq‖ := by
  have hhd : HasFDerivAt h (fderiv ℝ h x) x := (hh.differentiable one_ne_zero x).hasFDerivAt
  rw [(hasFDerivAt_modPlanarCoriolisHam hR₀ hhd).fderiv]
  simp only [sub_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, add_zero]
  have hR1 : 0 < R₀ + 1 := by linarith
  have hterm1 : ‖(deriv (coriolisRadialCutoff R₀) ‖x.1‖ * planarAngMom x / ‖x.1‖) • x.1‖ ≤
      M₂ / (R₀ + 1) * ‖x.2‖ := by
    by_cases hlt : ‖x.1‖ < R₀ + 1
    · rw [deriv_coriolisRadialCutoff_eq_zero_of_lt hlt, zero_mul, zero_div, zero_smul, norm_zero]
      exact mul_nonneg (div_nonneg hM₂_nonneg hR1.le) (norm_nonneg _)
    · push Not at hlt
      have hr_pos : 0 < ‖x.1‖ := lt_of_lt_of_le hR1 hlt
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hr_pos,
        div_mul_cancel₀ _ hr_pos.ne']
      have hang := abs_planarAngMom_le x
      have hderiv_le : |deriv (coriolisRadialCutoff R₀) ‖x.1‖| * ‖x.1‖ ≤ M₂ / (R₀ + 1) := by
        have hm := hM₂ ‖x.1‖ hr_pos
        have h1 : |deriv (coriolisRadialCutoff R₀) ‖x.1‖| * ‖x.1‖ ≤ M₂ / ‖x.1‖ := by
          rw [le_div_iff₀ hr_pos]
          linarith [show ‖x.1‖ ^ 2 * |deriv (coriolisRadialCutoff R₀) ‖x.1‖| =
            |deriv (coriolisRadialCutoff R₀) ‖x.1‖| * ‖x.1‖ * ‖x.1‖ by ring]
        exact h1.trans (div_le_div_of_nonneg_left hM₂_nonneg hR1 hlt)
      calc |deriv (coriolisRadialCutoff R₀) ‖x.1‖| * |planarAngMom x|
          ≤ |deriv (coriolisRadialCutoff R₀) ‖x.1‖| * (‖x.2‖ * ‖x.1‖) :=
            mul_le_mul_of_nonneg_left hang (abs_nonneg _)
        _ = (|deriv (coriolisRadialCutoff R₀) ‖x.1‖| * ‖x.1‖) * ‖x.2‖ := by ring
        _ ≤ M₂ / (R₀ + 1) * ‖x.2‖ := mul_le_mul_of_nonneg_right hderiv_le (norm_nonneg _)
  have hterm2 : ‖coriolisRadialCutoff R₀ ‖x.1‖ • planarRotVec (planarMomVec x.2)‖ ≤ ‖x.2‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (coriolisRadialCutoff_pos hR₀ _),
      norm_planarRotVec, norm_planarMomVec]
    have hle := coriolisRadialCutoff_le_one hR₀ ‖x.1‖
    nlinarith [norm_nonneg x.2]
  have hvec : ‖(deriv (coriolisRadialCutoff R₀) ‖x.1‖ * planarAngMom x / ‖x.1‖) • x.1 +
      coriolisRadialCutoff R₀ ‖x.1‖ • planarRotVec (planarMomVec x.2)‖ ≤
      M₂ / (R₀ + 1) * ‖x.2‖ + ‖x.2‖ :=
    (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  have h1 : ‖InnerProductSpace.toDual ℝ E₂
      ((deriv (coriolisRadialCutoff R₀) ‖x.1‖ * planarAngMom x / ‖x.1‖) • x.1 +
        coriolisRadialCutoff R₀ ‖x.1‖ • planarRotVec (planarMomVec x.2)) δq‖ ≤
      (M₂ / (R₀ + 1) * ‖x.2‖ + ‖x.2‖) * ‖δq‖ := by
    rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs]
    calc |⟪_, δq⟫_ℝ|
        ≤ ‖_‖ * ‖δq‖ := abs_real_inner_le_norm _ _
      _ ≤ (M₂ / (R₀ + 1) * ‖x.2‖ + ‖x.2‖) * ‖δq‖ :=
          mul_le_mul_of_nonneg_right hvec (norm_nonneg _)
  have h2 : ‖fderiv ℝ h x (δq, 0)‖ ≤ Dh * ‖δq‖ := by
    calc ‖fderiv ℝ h x (δq, 0)‖
        ≤ ‖fderiv ℝ h x‖ * ‖(δq, (0 : StrongDual ℝ E₂))‖ := (fderiv ℝ h x).le_opNorm _
      _ = ‖fderiv ℝ h x‖ * ‖δq‖ := by
          rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      _ ≤ Dh * ‖δq‖ := mul_le_mul_of_nonneg_right (hDh x) (norm_nonneg _)
  calc ‖InnerProductSpace.toDual ℝ E₂ _ δq - fderiv ℝ h x (δq, 0)‖
      ≤ ‖InnerProductSpace.toDual ℝ E₂ _ δq‖ + ‖fderiv ℝ h x (δq, 0)‖ := norm_sub_le _ _
    _ ≤ (M₂ / (R₀ + 1) * ‖x.2‖ + ‖x.2‖) * ‖δq‖ + Dh * ‖δq‖ := add_le_add h1 h2
    _ = (M₂ / (R₀ + 1) * ‖x.2‖ + ‖x.2‖ + Dh) * ‖δq‖ := by ring

end ModHamiltonian

/-! ### 4. Confinement Maximum Principle for Reeb Chords -/

section MaximumPrinciple

private lemma max_principle_second_deriv_pos {h : T*E₂ → ℝ} {R₀ cInf : ℝ}
    (hR₀ : 0 < R₀) (hcInf : 0 < cInf) {x : T*E₂} (hr : R₀ < ‖x.1‖)
    (hh_val : h x = cInf) (hlevel : modPlanarCoriolisHam h R₀ x = 0) :
    0 < ‖x.2‖ ^ 2 - ‖x.1‖ * deriv (coriolisRadialCutoff R₀) ‖x.1‖ * planarAngMom x := by
  have hr_pos : 0 < ‖x.1‖ := lt_trans hR₀ hr
  have heq : ‖x.2‖ ^ 2 = 2 * cInf - 2 * coriolisRadialCutoff R₀ ‖x.1‖ * planarAngMom x := by
    rw [modPlanarCoriolisHam_def, hh_val] at hlevel
    linarith
  by_cases hang : 0 ≤ planarAngMom x
  · have hderiv_nonpos := deriv_coriolisRadialCutoff_nonpos (R₀ := R₀) hr_pos
    have hterm_nonneg :
        0 ≤ -(‖x.1‖ * deriv (coriolisRadialCutoff R₀) ‖x.1‖ * planarAngMom x) := by
      have h1 : ‖x.1‖ * deriv (coriolisRadialCutoff R₀) ‖x.1‖ * planarAngMom x ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr_pos.le hderiv_nonpos) hang
      linarith
    have hp_ne : ‖x.2‖ ≠ 0 := by
      intro hp0
      have hx2 : x.2 = 0 := norm_eq_zero.mp hp0
      have hL0 : planarAngMom x = 0 := by
        rw [planarAngMom_def, hx2, planarMomVec_def, map_zero]
        simp
      rw [hp0, hL0] at heq
      norm_num at heq
      linarith
    have hp_pos : 0 < ‖x.2‖ ^ 2 := sq_pos_of_ne_zero hp_ne
    linarith
  · push Not at hang
    have hconv := two_mul_coriolisRadialCutoff_add_mul_deriv_nonneg (R₀ := R₀) hr_pos
    have hrewrite :
        ‖x.2‖ ^ 2 - ‖x.1‖ * deriv (coriolisRadialCutoff R₀) ‖x.1‖ * planarAngMom x =
          2 * cInf + (2 * coriolisRadialCutoff R₀ ‖x.1‖ +
            ‖x.1‖ * deriv (coriolisRadialCutoff R₀) ‖x.1‖) * (-planarAngMom x) := by
      rw [heq]
      ring
    rw [hrewrite]
    have hprod : 0 ≤ (2 * coriolisRadialCutoff R₀ ‖x.1‖ +
        ‖x.1‖ * deriv (coriolisRadialCutoff R₀) ‖x.1‖) * (-planarAngMom x) :=
      mul_nonneg hconv (by linarith)
    linarith

private lemma norm_fst_le_of_isCotangentReebChord_modPlanarCoriolisHam
    {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations)
    {R₀ cInf : ℝ} (hR₀ : 0 < R₀) (hcInf : 0 < cInf)
    (hconst : ∀ x : T*E₂, R₀ < ‖x.1‖ → h x = cInf ∧ fderiv ℝ h x = 0)
    {q₀ q₁ : E₂} (hq₀ : ‖q₀‖ < R₀) (hq₁ : ‖q₁‖ < R₀)
    {v : CotangentW12Path E₂} {η : ℝ} (hη : η ≠ 0)
    (hv : IsCotangentReebChord (modPlanarCoriolisHam h R₀) 0 q₀ q₁ v η) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(v t).1‖ ≤ R₀ := by
  rw [mem_planarMagneticPerturbations_iff] at hh
  rcases hh with ⟨hh_smooth, -, -, -⟩
  have hh_diff : Differentiable ℝ h := hh_smooth.differentiable (by simp)
  have hH1 : ContDiff ℝ 1 (modPlanarCoriolisHam h R₀) :=
    contDiff_modPlanarCoriolisHam hR₀ (hh_smooth.of_le (by simp))
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁_mem, ht₁_gt⟩ := hnot
  let g : ℝ → ℝ := fun t ↦ 1 / 2 * ‖(v t).1‖ ^ 2
  have hg_cont : Continuous g :=
    continuous_const.mul ((v.continuous.fst).norm.pow 2)
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hg_cont.continuousOn
  have ht₀_gt : R₀ < ‖(v t₀).1‖ := by
    have hle : g t₁ ≤ g t₀ := ht₀_max ht₁_mem
    have hsq : ‖(v t₁).1‖ ^ 2 ≤ ‖(v t₀).1‖ ^ 2 := by dsimp only [g] at hle; linarith
    have hn : ‖(v t₁).1‖ ≤ ‖(v t₀).1‖ :=
      le_of_sq_le_sq hsq (norm_nonneg _)
    exact lt_of_lt_of_le ht₁_gt hn
  have ht₀_ne0 : t₀ ≠ 0 := by
    intro h0; subst h0; rw [hv.left_eq] at ht₀_gt; linarith
  have ht₀_ne1 : t₀ ≠ 1 := by
    intro h1; subst h1; rw [hv.right_eq] at ht₀_gt; linarith
  have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht₀_mem.1 ht₀_ne0.symm, lt_of_le_of_ne ht₀_mem.2 ht₀_ne1⟩
  let U : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ {t : ℝ | R₀ < ‖(v t).1‖}
  have hU_open : IsOpen U :=
    isOpen_Ioo.inter (isOpen_lt continuous_const v.continuous.fst.norm)
  have ht₀_U : t₀ ∈ U := ⟨ht₀_Ioo, ht₀_gt⟩
  have hderiv_v : ∀ t ∈ U,
      HasDerivAt v (η • cotangentHamVecField (modPlanarCoriolisHam h R₀) (v t)) t := by
    intro t ht
    have hwithin := hasDerivWithinAt_of_isCotangentReebChord hH1 hv (Set.Ioo_subset_Icc_self ht.1)
    exact hwithin.hasDerivAt (Icc_mem_nhds ht.1.1 ht.1.2)
  let q : ℝ → E₂ := fun t ↦ (v t).1
  let m : ℝ → E₂ := fun t ↦ planarMomVec (v t).2
  let g₁ : ℝ → ℝ := fun t ↦ η * ⟪q t, m t⟫_ℝ
  have hderiv_q : ∀ t ∈ U, HasDerivAt q
      (η • (m t - coriolisRadialCutoff R₀ ‖q t‖ • planarRotVec (q t))) t := by
    intro t ht
    have hv' : HasDerivAt q (η • cotangentHamVecField (modPlanarCoriolisHam h R₀) (v t)).1 t :=
      (hderiv_v t ht).fst
    have hX := cotangentHamVecField_modPlanarCoriolisHam_of_const hR₀ (hh_diff (v t))
      (hconst (v t) ht.2).2
    refine hv'.congr_deriv ?_
    rw [hX]
    rfl
  have hderiv_m : ∀ t ∈ U, HasDerivAt m
      (-(η • ((deriv (coriolisRadialCutoff R₀) ‖q t‖ * planarAngMom (v t) / ‖q t‖) • q t +
        coriolisRadialCutoff R₀ ‖q t‖ • planarRotVec (m t)))) t := by
    intro t ht
    let L : StrongDual ℝ E₂ →L[ℝ] E₂ :=
      (InnerProductSpace.toDual ℝ E₂).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hv' := L.hasFDerivAt.comp_hasDerivAt t (hderiv_v t ht).snd
    have hX := cotangentHamVecField_modPlanarCoriolisHam_of_const hR₀ (hh_diff (v t))
      (hconst (v t) ht.2).2
    have hLcomp : (L ∘ fun s ↦ (v s).2) = m := by
      funext s
      simp only [L, m, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, planarMomVec_def]
    rw [hLcomp] at hv'
    refine hv'.congr_deriv ?_
    rw [hX]
    simp only [L, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      Prod.smul_snd, map_smul, map_neg, smul_neg, LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hderiv_g : ∀ t ∈ U, HasDerivAt g (g₁ t) t := by
    intro t ht
    have hg_eq : g = fun s ↦ (1 / 2 : ℝ) * ⟪q s, q s⟫_ℝ := by
      funext s; simp only [g, q, real_inner_self_eq_norm_sq]
    rw [hg_eq]
    have hinner := ((hderiv_q t ht).inner ℝ (hderiv_q t ht)).const_mul (1 / 2 : ℝ)
    refine hinner.congr_deriv ?_
    rw [real_inner_comm (q t) (η • _), inner_smul_right, inner_sub_right, inner_smul_right,
      inner_self_planarRotVec, mul_zero, sub_zero]
    dsimp only [g₁]
    ring
  have hg₁_zero : g₁ t₀ = 0 := by
    have hloc : IsLocalMax g t₀ :=
      ht₀_max.isLocalMax (Icc_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2)
    exact hloc.hasDerivAt_eq_zero (hderiv_g t₀ ht₀_U)
  have hderiv_g₁ : HasDerivAt g₁
      (η ^ 2 * (‖(v t₀).2‖ ^ 2 -
        ‖(v t₀).1‖ * deriv (coriolisRadialCutoff R₀) ‖(v t₀).1‖ * planarAngMom (v t₀))) t₀ := by
    have hinner := ((hderiv_q t₀ ht₀_U).inner ℝ (hderiv_m t₀ ht₀_U)).const_mul η
    refine hinner.congr_deriv ?_
    have hr_pos : 0 < ‖q t₀‖ := lt_trans hR₀ ht₀_gt
    have hrot1 : ⟪planarRotVec (q t₀), m t₀⟫_ℝ = -planarAngMom (v t₀) := by
      rw [real_inner_comm, inner_momVec_planarRotVec']
    have hrot2 : ⟪q t₀, planarRotVec (m t₀)⟫_ℝ = planarAngMom (v t₀) := by
      rw [real_inner_comm, inner_planarRotVec_momVec_left', planarAngMom_def]
    rw [inner_smul_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      inner_neg_right, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_planarMomVec, hrot1, hrot2]
    have hq_cancel :
        deriv (coriolisRadialCutoff R₀) ‖q t₀‖ * planarAngMom (v t₀) / ‖q t₀‖ * ‖q t₀‖ ^ 2 =
          ‖q t₀‖ * deriv (coriolisRadialCutoff R₀) ‖q t₀‖ * planarAngMom (v t₀) := by
      have hne : ‖q t₀‖ ≠ 0 := hr_pos.ne'
      field_simp [hne]
    rw [hq_cancel]
    dsimp only [q]
    ring
  have hg₁'_pos : 0 < η ^ 2 * (‖(v t₀).2‖ ^ 2 -
      ‖(v t₀).1‖ * deriv (coriolisRadialCutoff R₀) ‖(v t₀).1‖ * planarAngMom (v t₀)) :=
    mul_pos (sq_pos_of_ne_zero hη)
      (max_principle_second_deriv_pos hR₀ hcInf ht₀_gt (hconst (v t₀) ht₀_gt).1
        (hv.level_eq ht₀_mem))
  have hev_pos : ∀ᶠ t in 𝓝[>] t₀, 0 < g₁ t := by
    have hslope := hderiv_g₁.tendsto_slope_zero_right
    have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 (η ^ 2 * (‖(v t₀).2‖ ^ 2 -
        ‖(v t₀).1‖ * deriv (coriolisRadialCutoff R₀) ‖(v t₀).1‖ * planarAngMom (v t₀))) :=
      isOpen_Ioi.mem_nhds hg₁'_pos
    have h1 := hslope.eventually hmem
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    rcases Metric.eventually_nhds_iff.mp h1 with ⟨ε, hε, hε_prop⟩
    refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun t ht hgt ↦ ?_⟩
    have hdt : 0 < t - t₀ := sub_pos.mpr hgt
    have hdist : dist (t - t₀) 0 < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hdt] using
        (by rwa [Real.dist_eq, abs_of_pos hdt] at ht)
    have hpos_slope := hε_prop hdist hdt
    simp only [smul_eq_mul, add_sub_cancel, hg₁_zero, sub_zero] at hpos_slope
    have : 0 < (t - t₀)⁻¹ * g₁ t := by
      simpa only [add_comm t₀ (t - t₀), sub_add_cancel] using hpos_slope
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hdt)).mp this
  obtain ⟨ε₁, hε₁, hball_U⟩ := Metric.isOpen_iff.mp hU_open t₀ ht₀_U
  rw [eventually_nhdsWithin_iff] at hev_pos
  obtain ⟨ε₂, hε₂, hball_pos⟩ := Metric.eventually_nhds_iff.mp hev_pos
  let δ : ℝ := min ε₁ ε₂ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hε₁ hε₂)
  have hsub_U : Set.Icc t₀ (t₀ + δ) ⊆ U := by
    intro t ht
    apply hball_U
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have h1 : t - t₀ ≤ δ := by linarith [ht.2]
    have h2 : δ < ε₁ := by
      dsimp only [δ]
      linarith [min_le_left ε₁ ε₂]
    linarith
  have hmvt := exists_hasDerivAt_eq_slope g g₁ (by linarith : t₀ < t₀ + δ)
    (fun t ht ↦ (hderiv_g t (hsub_U ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv_g t (hsub_U (Set.Ioo_subset_Icc_self ht)))
  obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
  have hc_pos : 0 < g₁ c := by
    apply hball_pos _ hc_mem.1
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
    have h1 : c - t₀ < δ := by linarith [hc_mem.2]
    have h2 : δ < ε₂ := by
      dsimp only [δ]
      linarith [min_le_right ε₁ ε₂]
    linarith
  have hg_lt : g t₀ < g (t₀ + δ) := by
    have hdiv : 0 < (g (t₀ + δ) - g t₀) / ((t₀ + δ) - t₀) := hc_eq ▸ hc_pos
    have hden : 0 < (t₀ + δ) - t₀ := by linarith
    have hnum := (div_pos_iff_of_pos_right hden).mp hdiv
    linarith
  have hmem_Icc : t₀ + δ ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ioo_subset_Icc_self (hsub_U (Set.right_mem_Icc.mpr (by linarith))).1
  exact not_lt_of_ge (ht₀_max hmem_Icc) hg_lt

/-- **Maximum Principle for the modified planar Coriolis Hamiltonian**: every non-stationary
(`η ≠ 0`) Reeb chord `(v, η)` of `(modPlanarCoriolisHam h R₀, 0)` joining basepoints `q₀, q₁`
with `‖q₀‖ < R₀` and `‖q₁‖ < R₀` remains inside `‖(v t).1‖ ≤ R₀` for all `t ∈ [0, 1]`, and is
therefore a Reeb chord of `(planarCoriolisHam - h, 0)`. -/
theorem isCotangentReebChord_of_modPlanarCoriolisHam
    {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations)
    {R₀ cInf : ℝ} (hR₀ : 0 < R₀) (hcInf : 0 < cInf)
    (hconst : ∀ x : T*E₂, R₀ < ‖x.1‖ → h x = cInf ∧ fderiv ℝ h x = 0)
    {q₀ q₁ : E₂} (hq₀ : ‖q₀‖ < R₀) (hq₁ : ‖q₁‖ < R₀)
    {v : CotangentW12Path E₂} {η : ℝ} (hη : η ≠ 0)
    (hv : IsCotangentReebChord (modPlanarCoriolisHam h R₀) 0 q₀ q₁ v η) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(v t).1‖ ≤ R₀) ∧
      IsCotangentReebChord (fun x ↦ planarCoriolisHam x - h x) 0 q₀ q₁ v η := by
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(v t).1‖ ≤ R₀ :=
    norm_fst_le_of_isCotangentReebChord_modPlanarCoriolisHam hh hR₀ hcInf hconst hq₀ hq₁ hη hv
  refine ⟨hbound, ?_⟩
  rw [isCotangentReebChord_iff]
  refine ⟨hv.left_eq, hv.right_eq, ?_, ?_⟩
  · intro t ht
    have hle : ‖(v t).1‖ ≤ R₀ + 1 := by linarith [hbound t ht]
    rw [← modPlanarCoriolisHam_eq_sub_of_norm_le hle, hv.level_eq ht]
  · refine hv.hasWeakLineDerivOn.congr_ae_deriv ?_
    change ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      η • cotangentHamVecField (modPlanarCoriolisHam h R₀) (v t) =
        η • cotangentHamVecField (fun x ↦ planarCoriolisHam x - h x) (v t)
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have hlt : ‖(v t).1‖ < R₀ + 1 := by
      linarith [hbound t (Set.Ioo_subset_Icc_self ht)]
    have hev : modPlanarCoriolisHam h R₀ =ᶠ[𝓝 (v t)] fun x ↦ planarCoriolisHam x - h x := by
      have hopen : IsOpen {x : T*E₂ | ‖x.1‖ < R₀ + 1} :=
        isOpen_lt continuous_fst.norm continuous_const
      filter_upwards [hopen.mem_nhds hlt] with x hx
      exact modPlanarCoriolisHam_eq_sub_of_norm_le (le_of_lt hx)
    have hX : cotangentHamVecField (modPlanarCoriolisHam h R₀) (v t) =
        cotangentHamVecField (fun x ↦ planarCoriolisHam x - h x) (v t) := by
      rw [cotangentHamVecField_def, cotangentHamVecField_def]
      exact TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq
        hev
    rw [hX]

end MaximumPrinciple

end RabinowitzFloer

end
