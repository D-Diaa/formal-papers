module

public import PaperLib.Probability.ParabolicSPDE.KrylovBesselTail
public import PaperLib.Probability.ParabolicSPDE.KrylovMollifier

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Scalar and Laplacian Bessel Pairings for Krylov Weak SPDE Testing

Establishes integrability helpers, affine frames in unit balls, radial directional-derivative
bounds, Fréchet differentiation of Bessel potentials, and the scalar & Laplacian weak-to-Bessel
pairing identities:
1. `pairing_besselPotential_laplacian`: `∫ v * Δ φ = ∫ (G_s ⋆ Δ φ) * g` for `v =ᵐ G_s ⋆ g`.
2. `pairing_besselPotential_scalar`: `∫ κ * φ = ∫ (besselInvTest β φ) * (G_β ⋆ κ)`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set TauCeti Topology
open scoped Convolution ENNReal InnerProductSpace Laplacian NNReal

namespace ProbabilityTheory

namespace KrylovBessel

section IntegrabilityAndFrames

/-- If `1 ≤ p`, `ψ` is bounded and integrable, and `∫⁻ ‖h‖ₑ ^ p < ⊤`, then `ψ * h` is integrable
(elementary proof via `a ≤ 1 + a ^ p` without Hölder's inequality). -/
theorem integrable_mul_of_lintegral_rpow_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p M : ℝ} (hp : 1 ≤ p) {ψ h : α → ℝ}
    (hψ_int : Integrable ψ μ) (hψ_bd : ∀ x, |ψ x| ≤ M)
    (hh_meas : AEStronglyMeasurable h μ) (hh_lp : ∫⁻ x, ‖h x‖ₑ ^ p ∂μ < ⊤) :
    Integrable (fun x ↦ ψ x * h x) μ := by
  refine ⟨hψ_int.aestronglyMeasurable.mul hh_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right M 0
  have hpt : ∀ x, ‖ψ x * h x‖ₑ ≤ ‖ψ x‖ₑ + ENNReal.ofReal M' * ‖h x‖ₑ ^ p := fun x ↦ by
    have hpow : ‖h x‖ₑ ≤ 1 + ‖h x‖ₑ ^ p := by
      rcases le_or_gt ‖h x‖ₑ 1 with h1 | h1
      · exact h1.trans le_self_add
      · have hle : ‖h x‖ₑ ≤ ‖h x‖ₑ ^ p := by
          simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le h1.le hp
        exact hle.trans le_add_self
    have hψM : ‖ψ x‖ₑ ≤ ENNReal.ofReal M' := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hψ_bd x).trans (le_max_left M 0))
    calc ‖ψ x * h x‖ₑ = ‖ψ x‖ₑ * ‖h x‖ₑ := eNorm_mul _ _
      _ ≤ ‖ψ x‖ₑ * (1 + ‖h x‖ₑ ^ p) := by gcongr
      _ = ‖ψ x‖ₑ + ‖ψ x‖ₑ * ‖h x‖ₑ ^ p := by rw [mul_add, mul_one]
      _ ≤ ‖ψ x‖ₑ + ENNReal.ofReal M' * ‖h x‖ₑ ^ p := by gcongr
  calc ∫⁻ x, ‖ψ x * h x‖ₑ ∂μ
      ≤ ∫⁻ x, (‖ψ x‖ₑ + ENNReal.ofReal M' * ‖h x‖ₑ ^ p) ∂μ := lintegral_mono hpt
    _ = (∫⁻ x, ‖ψ x‖ₑ ∂μ) + ENNReal.ofReal M' * (∫⁻ x, ‖h x‖ₑ ^ p ∂μ) := by
        rw [lintegral_add_left' hψ_int.aestronglyMeasurable.eNorm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ < ⊤ := ENNReal.add_lt_top.mpr
        ⟨hasFiniteIntegral_iff_eNorm.mp hψ_int.hasFiniteIntegral,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_lp⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A scalar field that is integrable against every `C_c^∞` test function is locally integrable. -/
theorem locallyIntegrable_of_integrable_mul_test {g : E → ℝ}
    (h : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Integrable (fun y ↦ g y * φ y) volume) :
    LocallyIntegrable g volume := by
  intro x
  let φ : E → ℝ := fun y ↦ rawRadialBump E (y - x)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (contDiff_rawRadialBump E).comp (contDiff_id.sub contDiff_const)
  have hφ_cs : HasCompactSupport φ :=
    (hasCompactSupport_rawRadialBump E).comp_homeomorph (Homeomorph.subRight x)
  refine ⟨ball x (1 / 4), ball_mem_nhds x (by norm_num), ?_⟩
  refine (h φ hφ_cd hφ_cs).integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_ball
  have hy' : ‖y - x‖ ≤ 1 / 4 := (mem_ball_iff_norm.mp hy).le
  simp [φ, rawRadialBump_eq_one_of_norm_le E hy']

/-- A vector field whose pairing with `fderiv ℝ φ` is integrable for every `C_c^∞` test function `φ`
is locally integrable. -/
theorem locallyIntegrable_of_integrable_fderiv_test {f : E → E}
    (h : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Integrable (fun y ↦ fderiv ℝ φ y (f y)) volume) :
    LocallyIntegrable f volume := by
  intro x
  let b := stdOrthonormalBasis ℝ E
  refine ⟨ball x (1 / 4), ball_mem_nhds x (by norm_num), ?_⟩
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      IntegrableOn (fun y : E ↦ ⟪b i, f y⟫_ℝ) (ball x (1 / 4)) volume := fun i ↦ by
    let φ : E → ℝ := fun y ↦ ⟪b i, y - x⟫_ℝ * rawRadialBump E (y - x)
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
      ((contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).mul
        ((contDiff_rawRadialBump E).comp (contDiff_id.sub contDiff_const)))
    have hφ_cs : HasCompactSupport φ :=
      ((hasCompactSupport_rawRadialBump E).comp_homeomorph (Homeomorph.subRight x)).mul_left
    refine (h φ hφ_cd hφ_cs).integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_ball
    dsimp only
    have hev : φ =ᶠ[𝓝 y] fun z : E ↦ ⟪b i, z - x⟫_ℝ := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      simp only [φ, rawRadialBump_eq_one_of_norm_le E (mem_ball_iff_norm.mp hz).le, mul_one]
    have hder : HasFDerivAt (fun z : E ↦ ⟪b i, z - x⟫_ℝ) (innerSL ℝ (b i)) y := by
      have hsub : HasFDerivAt (fun z : E ↦ z - x) (ContinuousLinearMap.id ℝ E) y :=
        (hasFDerivAt_id y).sub_const x
      have hcomp := (innerSL ℝ (b i)).hasFDerivAt.comp y hsub
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id, innerSL_apply_apply] using hcomp
    rw [hev.fderiv_eq, hder.fderiv, innerSL_apply_apply]
  have hsum : IntegrableOn (fun y : E ↦ ∑ i : Fin (Module.finrank ℝ E), ⟪b i, f y⟫_ℝ • b i)
      (ball x (1 / 4)) volume := by
    have haux : ∀ s : Finset (Fin (Module.finrank ℝ E)),
        IntegrableOn (fun y : E ↦ ∑ i ∈ s, ⟪b i, f y⟫_ℝ • b i) (ball x (1 / 4)) volume := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have heq : (fun y : E ↦ ∑ i ∈ insert a s, ⟪b i, f y⟫_ℝ • b i) =
            fun y : E ↦ ⟪b a, f y⟫_ℝ • b a + ∑ i ∈ s, ⟪b i, f y⟫_ℝ • b i :=
          funext fun y ↦ Finset.sum_insert ha
        rw [heq]
        exact ((hcoord a).smul_const (b a)).add ih
    exact haux Finset.univ
  exact hsum.congr_fun (fun y _ ↦ b.sum_repr' (f y)) measurableSet_ball

/-- Inside any unit ball `ball x 1`, a full-measure set `S` contains an affine frame
`z₀, z₁, ..., z_d` controlling the norm of every vector via its inner products with `z_i - z₀`. -/
theorem exists_affine_frame_in_ball {S : Set E} (hS : ∀ᵐ z : E ∂volume, z ∈ S) (x : E) :
    ∃ (z₀ : E) (z : Fin (Module.finrank ℝ E) → E) (C : ℝ),
      0 ≤ C ∧ z₀ ∈ ball x 1 ∧ z₀ ∈ S ∧
      (∀ i, z i ∈ ball x 1 ∧ z i ∈ S) ∧
      ∀ u : E, ‖u‖ ≤ C * ∑ i, |⟪z i - z₀, u⟫_ℝ| := by
  have hball_pos : 0 < volume (ball x 1 ∩ S) := by
    have hdiff : volume (ball x 1 \ S) = 0 :=
      measure_mono_null (fun _ hy ↦ hy.2) (ae_iff.mp hS)
    have hle : volume (ball x 1) ≤ volume (ball x 1 ∩ S) + volume (ball x 1 \ S) := by
      calc volume (ball x 1)
          ≤ volume ((ball x 1 ∩ S) ∪ (ball x 1 \ S)) :=
            measure_mono fun y hy ↦ by by_cases h : y ∈ S <;> simp [hy]
        _ ≤ volume (ball x 1 ∩ S) + volume (ball x 1 \ S) := measure_union_le _ _
    rw [hdiff, add_zero] at hle
    exact lt_of_lt_of_le (measure_ball_pos volume x zero_lt_one) hle
  obtain ⟨z₀, hz₀_ball, hz₀_S⟩ : (ball x 1 ∩ S).Nonempty :=
    nonempty_of_measure_ne_zero hball_pos.ne'
  let r : ℝ := 1 - ‖z₀ - x‖
  have hr : 0 < r := sub_pos.mpr (mem_ball_iff_norm.mp hz₀_ball)
  let S' : Set E := {u : E | z₀ + u ∈ ball x 1 ∩ S}
  have hS'_pos : 0 < volume (ball (0 : E) r ∩ S') := by
    have hsub : ball (0 : E) r \ ((fun u ↦ z₀ + u) ⁻¹' S) =
        ball (0 : E) r \ S' := by
      ext u
      simp only [Set.mem_sdiff, mem_preimage, mem_ball_zero_iff, S', Set.mem_ofPred_eq,
        mem_inter_iff]
      constructor
      · rintro ⟨hu, hnot⟩
        exact ⟨hu, fun h ↦ hnot h.2⟩
      · rintro ⟨hu, hnot⟩
        refine ⟨hu, fun hS' ↦ hnot ⟨?_, hS'⟩⟩
        rw [mem_ball_iff_norm]
        have htri : ‖z₀ + u - x‖ ≤ ‖z₀ - x‖ + ‖u‖ := by
          simpa only [add_sub_right_comm] using norm_add_le (z₀ - x) u
        linarith
    have hnull : volume ((fun u : E ↦ z₀ + u) ⁻¹' Sᶜ) = 0 := by
      rw [measure_preimage_add volume z₀ Sᶜ]
      exact ae_iff.mp hS
    have hdiff : volume (ball (0 : E) r \ S') = 0 := by
      rw [← hsub]
      exact measure_mono_null (fun _ hy ↦ hy.2) hnull
    have hle : volume (ball (0 : E) r) ≤
        volume (ball (0 : E) r ∩ S') + volume (ball (0 : E) r \ S') := by
      calc volume (ball (0 : E) r)
          ≤ volume ((ball (0 : E) r ∩ S') ∪ (ball (0 : E) r \ S')) :=
            measure_mono fun y hy ↦ by by_cases h : y ∈ S' <;> simp [hy]
        _ ≤ volume (ball (0 : E) r ∩ S') + volume (ball (0 : E) r \ S') := measure_union_le _ _
    rw [hdiff, add_zero] at hle
    exact lt_of_lt_of_le (measure_ball_pos volume (0 : E) hr) hle
  have hbuild : ∀ k : ℕ, k ≤ Module.finrank ℝ E →
      ∃ v : Fin k → E, (∀ i, v i ∈ S') ∧ LinearIndependent ℝ v := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, hvS, hvLI⟩ := ih (Nat.le_of_succ_le hk)
      let W : Submodule ℝ E := Submodule.span ℝ (Set.range v)
      have hW_ne : W ≠ ⊤ := by
        intro htop
        have hcard : Module.finrank ℝ W = Fintype.card (Fin k) :=
          finrank_span_eq_card hvLI
        rw [Fintype.card_fin, htop, finrank_top] at hcard
        omega
      have hW_zero : volume (W : Set E) = 0 := Measure.addHaar_submodule volume W hW_ne
      have hne : ((ball (0 : E) r ∩ S') \ (W : Set E)).Nonempty := by
        refine nonempty_of_measure_ne_zero (μ := volume) fun h0 ↦ hS'_pos.ne' ?_
        have hle : volume (ball (0 : E) r ∩ S') ≤
            volume ((ball (0 : E) r ∩ S') \ (W : Set E)) + volume (W : Set E) := by
          calc volume (ball (0 : E) r ∩ S')
              ≤ volume (((ball (0 : E) r ∩ S') \ (W : Set E)) ∪ (W : Set E)) :=
                measure_mono fun y hy ↦ by by_cases h : y ∈ (W : Set E) <;> simp [hy]
            _ ≤ _ := measure_union_le _ _
        rw [h0, hW_zero, add_zero] at hle
        exact le_antisymm hle (zero_le (a := _))
      obtain ⟨u, ⟨_, huS'⟩, huW⟩ := hne
      refine ⟨Fin.cons u v, ?_, hvLI.finCons huW⟩
      intro i
      refine Fin.cases huS' (fun j ↦ hvS j) i
  obtain ⟨v, hvS, hvLI⟩ := hbuild (Module.finrank ℝ E) le_rfl
  let b := basisOfLinearIndependentOfCardEqFinrank' v hvLI (Fintype.card_fin _)
  let T : E →ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    { toFun := fun u i ↦ ⟪v i, u⟫_ℝ
      map_add' := fun u₁ u₂ ↦ funext fun i ↦ inner_add_right _ _ _
      map_smul' := fun c u ↦ funext fun i ↦ by simp [inner_smul_right] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hinner : ∀ i, ⟪v i, u⟫_ℝ = 0 := fun i ↦ congrFun hu i
    have hself : ⟪u, u⟫_ℝ = 0 := by
      have hrep : u = ∑ i, b.repr u i • v i := by
        simpa [b, basisOfLinearIndependentOfCardEqFinrank'] using (b.sum_repr u).symm
      rw [show ⟪u, u⟫_ℝ = ⟪∑ i, b.repr u i • v i, u⟫_ℝ by rw [← hrep], sum_inner]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_smul_left, hinner i, mul_zero]
    exact inner_self_eq_zero.mp hself
  have hT_bij : Function.Bijective T := by
    refine ⟨hT_inj, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hT_inj
  let e : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := LinearEquiv.ofBijective T hT_bij
  let L : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E := e.symm.toLinearMap.toContinuousLinearMap
  refine ⟨z₀, fun i ↦ z₀ + v i, ‖L‖, norm_nonneg L, hz₀_ball, hz₀_S, fun i ↦ hvS i, fun u ↦ ?_⟩
  have hLu : L (T u) = u := e.symm_apply_apply u
  have hnorm_Tu : ‖T u‖ ≤ ∑ i, |⟪z₀ + v i - z₀, u⟫_ℝ| := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun i ↦ ?_
    simpa only [T, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, add_sub_cancel_left] using
      Finset.single_le_sum (f := fun j ↦ |⟪z₀ + v j - z₀, u⟫_ℝ|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  calc ‖u‖ = ‖L (T u)‖ := by rw [hLu]
    _ ≤ ‖L‖ * ‖T u‖ := L.le_opNorm (T u)
    _ ≤ ‖L‖ * ∑ i, |⟪z₀ + v i - z₀, u⟫_ℝ| := mul_le_mul_of_nonneg_left hnorm_Tu (norm_nonneg L)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a function `H : E → ℝ` that is radial around `x` and differentiable at `y ≠ x`,
the directional derivative `fderiv ℝ H y v` only sees the radial component of `v`. -/
theorem fderiv_eq_of_radial {H : E → ℝ} {x y : E} (hy : y ≠ x)
    (hdiff : DifferentiableAt ℝ H y)
    (hrad : ∀ u v : E, ‖u - x‖ = ‖v - x‖ → H u = H v) (v : E) :
    |fderiv ℝ H y v| ≤ ‖fderiv ℝ H y‖ * |⟪y - x, v⟫_ℝ| / ‖y - x‖ := by
  have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  let c : ℝ := ⟪y - x, v⟫_ℝ / ‖y - x‖ ^ 2
  let w : E := v - c • (y - x)
  have hw_orth : ⟪y - x, w⟫_ℝ = 0 := by
    dsimp only [w]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp only [c]
    field_simp [hyx_pos.ne']
    ring
  have hw_zero : fderiv ℝ H y w = 0 := by
    let g : ℝ → ℝ := fun t ↦ H (y + t • w)
    have heven : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
      refine hrad _ _ ?_
      have hsq : ‖(y + (-t) • w) - x‖ ^ 2 = ‖(y + t • w) - x‖ ^ 2 := by
        rw [show y + (-t) • w - x = (y - x) + (-t) • w by abel,
          show y + t • w - x = (y - x) + t • w by abel,
          norm_add_sq_real, norm_add_sq_real,
          inner_smul_right, inner_smul_right, hw_orth,
          norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
        ring
      nlinarith [norm_nonneg ((y + (-t) • w) - x), norm_nonneg ((y + t • w) - x)]
    have hg1 : HasDerivAt g (fderiv ℝ H y w) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ y + t • w) w 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w |>.const_add y
      have hdiff0 : HasFDerivAt H (fderiv ℝ H y) (y + (0 : ℝ) • w) := by
        simpa using hdiff.hasFDerivAt
      simpa only [g, Function.comp_def] using hdiff0.comp_hasDerivAt (0 : ℝ) hline
    have hg2 : HasDerivAt g (-(fderiv ℝ H y w)) 0 := by
      have hg1_neg : HasDerivAt g (fderiv ℝ H y w) (-(0 : ℝ)) := by simpa using hg1
      have hcomp : HasDerivAt (fun t : ℝ ↦ g (-t)) (-(fderiv ℝ H y w)) 0 := by
        simpa only [Function.comp_def, mul_neg_one] using hg1_neg.comp (0 : ℝ) (hasDerivAt_neg 0)
      exact hcomp.congr_of_eventuallyEq (.of_forall fun t ↦ (heven t).symm)
    linarith [hg1.unique hg2]
  have hv_eq : fderiv ℝ H y v = c * fderiv ℝ H y (y - x) := by
    have hsplit : v = w + c • (y - x) := by simp [w]
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, hw_zero, zero_add, smul_eq_mul]
  rw [hv_eq, abs_mul]
  have hc_abs : |c| = |⟪y - x, v⟫_ℝ| / ‖y - x‖ ^ 2 := by
    simp only [c, abs_div, abs_of_pos (sq_pos_of_pos hyx_pos)]
  have hle : |fderiv ℝ H y (y - x)| ≤ ‖fderiv ℝ H y‖ * ‖y - x‖ := by
    simpa only [Real.norm_eq_abs] using (fderiv ℝ H y).le_opNorm (y - x)
  calc |c| * |fderiv ℝ H y (y - x)|
      ≤ |c| * (‖fderiv ℝ H y‖ * ‖y - x‖) := mul_le_mul_of_nonneg_left hle (abs_nonneg c)
    _ = ‖fderiv ℝ H y‖ * |⟪y - x, v⟫_ℝ| / ‖y - x‖ := by
        rw [hc_abs]; field_simp [hyx_pos.ne']

end IntegrabilityAndFrames

section BesselPotentialFDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Differentiation under the integral sign for `besselPotentialOp β g` when `g ∈ C¹` has bounded
value and bounded gradient. -/
theorem hasFDerivAt_besselPotentialOp {β : ℝ} (hβ : 0 < β) {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ} (hM₀ : ∀ x, |g x| ≤ M₀)
    (hM₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M₁) (y : E) :
    HasFDerivAt (besselPotentialOp β g)
      (∫ u : E, besselKernel β u • fderiv ℝ g (y - u)) y := by
  have heq : besselPotentialOp β g = fun w : E ↦ ∫ u : E, besselKernel β u * g (w - u) := by
    ext w
    rw [besselPotentialOp_def]
    simpa only [sub_sub_cancel] using
      integral_sub_left_eq_self (fun u : E ↦ besselKernel β u * g (w - u)) volume w
  rw [heq]
  let F : E → E → ℝ := fun w u ↦ besselKernel β u * g (w - u)
  let F' : E → E → (E →L[ℝ] ℝ) := fun w u ↦ besselKernel β u • fderiv ℝ g (w - u)
  have hF_meas : ∀ w : E, AEStronglyMeasurable (F w) volume := fun w ↦
    (integrable_besselKernel hβ).aestronglyMeasurable.mul
      (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (F y) volume := by
    refine ((integrable_besselKernel hβ).mul_const (max M₀ 0)).mono' (hF_meas y)
      (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (besselKernel_nonneg hβ u)]
    exact mul_le_mul_of_nonneg_left ((hM₀ _).trans (le_max_left _ _)) (besselKernel_nonneg hβ u)
  have hF'_meas : AEStronglyMeasurable (F' y) volume :=
    (integrable_besselKernel hβ).aestronglyMeasurable.smul
      ((hg.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ u : E ∂volume, ∀ w ∈ (univ : Set E),
      ‖F' w u‖ ≤ besselKernel β u * max M₁ 0 := .of_forall fun u w _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (besselKernel_nonneg hβ u)]
    exact mul_le_mul_of_nonneg_left ((hM₁ _).trans (le_max_left _ _)) (besselKernel_nonneg hβ u)
  have h_diff : ∀ᵐ u : E ∂volume, ∀ w ∈ (univ : Set E),
      HasFDerivAt (F · u) (F' w u) w := .of_forall fun u w _ ↦ by
    have h1 : HasFDerivAt (fun z : E ↦ z - u) (ContinuousLinearMap.id ℝ E) w :=
      (hasFDerivAt_id w).sub_const u
    have h2 : HasFDerivAt g (fderiv ℝ g (w - u)) (w - u) :=
      (hg.differentiable one_ne_zero (w - u)).hasFDerivAt
    have h3 : HasFDerivAt (fun z : E ↦ g (z - u)) (fderiv ℝ g (w - u)) w := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h2.comp w h1
    simpa [F, F'] using h3.const_mul (besselKernel β u)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le univ_mem (.of_forall hF_meas)
    hF_int hF'_meas h_bound ((integrable_besselKernel hβ).mul_const (max M₁ 0)) h_diff

/-- For `1 < β` and bounded `C¹` `g` with bounded gradient, integration by parts transfers the
derivative from `g` onto `besselKernel β` with a minus sign:
`fderiv ℝ (besselPotentialOp β g) y v = - ∫ z, g z * fderiv ℝ (besselKernel β) (z - y) v`. -/
theorem fderiv_besselPotentialOp_eq {β : ℝ} (hβ : 1 < β) {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ} (hM₀ : ∀ x, |g x| ≤ M₀)
    (hM₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M₁) (y v : E) :
    fderiv ℝ (besselPotentialOp β g) y v =
      - ∫ z : E, g z * fderiv ℝ (besselKernel β) (z - y) v := by
  by_cases hsub : Subsingleton E
  · have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0
    simp
  have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
  have hβ₀ : 0 < β := lt_trans zero_lt_one hβ
  have hM₀0 : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hfd := hasFDerivAt_besselPotentialOp hβ₀ hg hM₀ hM₁ y
  have hF'_int : Integrable (fun u : E ↦ besselKernel β u • fderiv ℝ g (y - u)) volume := by
    refine ((integrable_besselKernel hβ₀).mul_const M₁).mono'
      ((integrable_besselKernel hβ₀).aestronglyMeasurable.smul
        ((hg.continuous_fderiv one_ne_zero).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (.of_forall fun u ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (besselKernel_nonneg hβ₀ u)]
    exact mul_le_mul_of_nonneg_left (hM₁ _) (besselKernel_nonneg hβ₀ u)
  have hstep1 : fderiv ℝ (besselPotentialOp β g) y v =
      besselPotentialOp β (fun z ↦ fderiv ℝ g z v) y := by
    rw [hfd.fderiv, ContinuousLinearMap.integral_apply hF'_int v, besselPotentialOp_def]
    simpa only [smul_apply, smul_eq_mul, sub_sub_cancel] using
      (integral_sub_left_eq_self
        (fun u : E ↦ besselKernel β u * fderiv ℝ g (y - u) v) volume y).symm
  rw [hstep1]
  have hgv_meas : AEStronglyMeasurable (fun z : E ↦ fderiv ℝ g z v) volume :=
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
  have hgv_bd : ∀ z : E, |fderiv ℝ g z v| ≤ M₁ * ‖v‖ := fun z ↦ by
    calc |fderiv ℝ g z v| = ‖fderiv ℝ g z v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ g z‖ * ‖v‖ := (fderiv ℝ g z).le_opNorm v
      _ ≤ M₁ * ‖v‖ := mul_le_mul_of_nonneg_right (hM₁ z) (norm_nonneg v)
  rw [besselPotentialOp_eq_subordination hβ₀ hgv_meas hgv_bd y]
  have hibp : ∀ t ∈ Ioi (0 : ℝ),
      (heatKernel t ⋆ (fun z ↦ fderiv ℝ g z v)) y =
        - ∫ z : E, g z * fderiv ℝ (heatKernel t) (z - y) v := fun t ht ↦ by
    have ht' : 0 < t := ht
    have hK_eq : (heatKernel t ⋆ (fun z ↦ fderiv ℝ g z v)) y =
        ∫ z : E, heatKernel t (z - y) * fderiv ℝ g z v := by
      rw [convolution_lsmul_swap]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only [smul_eq_mul]
      rw [show y - z = -(z - y) by abel, heatKernel_neg]
    rw [hK_eq]
    let fK : E → ℝ := fun z ↦ heatKernel t (z - y)
    have hfK_fd : ∀ z : E, fderiv ℝ fK z = fderiv ℝ (heatKernel t) (z - y) := fun z ↦ by
      have h1 : HasFDerivAt (fun w : E ↦ w - y) (ContinuousLinearMap.id ℝ E) z :=
        (hasFDerivAt_id z).sub_const y
      have h2 := ((hasFDerivAt_heatKernel_space ht' (z - y)).comp z h1).fderiv
      rw [← (hasFDerivAt_heatKernel_space ht' (z - y)).fderiv] at h2
      simpa only [fK, Function.comp_def, ContinuousLinearMap.comp_id] using h2
    have hK_int : Integrable fK volume := (integrable_heatKernel ht').comp_sub_right y
    have hfK'_int : Integrable (fun z : E ↦ ‖fderiv ℝ fK z‖) volume := by
      have h1 : Integrable (fun z : E ↦ ‖fderiv ℝ (heatKernel t) (z - y)‖) volume := by
        have hbase : Integrable (fun u : E ↦ ‖fderiv ℝ (heatKernel t) u‖) volume :=
          (integrable_iteratedFDeriv_heatKernel ht' 1).norm.congr
            (.of_forall fun u ↦ norm_iteratedFDeriv_one _)
        exact hbase.comp_sub_right y
      exact h1.congr (.of_forall fun z ↦ by dsimp only; rw [hfK_fd z])
    have hf'g : Integrable (fun z : E ↦ fderiv ℝ fK z v * g z) volume := by
      have hmeas_fg : AEStronglyMeasurable (fun z : E ↦ fderiv ℝ (heatKernel t) (z - y) v * g z)
          volume :=
        ((((contDiff_heatKernel (k := 1) t).continuous_fderiv one_ne_zero).comp
          (continuous_id.sub continuous_const)).clm_apply continuous_const |>.mul
          hg.continuous).aestronglyMeasurable
      refine (hfK'_int.mul_const (‖v‖ * M₀)).mono'
        (hmeas_fg.congr (.of_forall fun z ↦ by dsimp only; rw [hfK_fd z]))
        (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |fderiv ℝ fK z v| * |g z|
          ≤ (‖fderiv ℝ fK z‖ * ‖v‖) * M₀ :=
            mul_le_mul ((Real.norm_eq_abs _).symm.trans_le ((fderiv ℝ fK z).le_opNorm v))
              (hM₀ z) (abs_nonneg _) (by positivity)
        _ = ‖fderiv ℝ fK z‖ * (‖v‖ * M₀) := by ring
    have hfg' : Integrable (fun z : E ↦ fK z * fderiv ℝ g z v) volume := by
      refine (hK_int.mul_const (M₁ * ‖v‖)).mono'
        ((((contDiff_heatKernel (k := 0) t).continuous.comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable).mul hgv_meas)
        (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos ht' _)]
      exact mul_le_mul_of_nonneg_left (hgv_bd z) (heatKernel_pos ht' _).le
    have hfg : Integrable (fun z : E ↦ fK z * g z) volume := by
      refine (hK_int.mul_const M₀).mono'
        ((((contDiff_heatKernel (k := 0) t).continuous.comp
          (continuous_id.sub continuous_const)).mul hg.continuous).aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos ht' _)]
      exact mul_le_mul_of_nonneg_left (hM₀ z) (heatKernel_pos ht' _).le
    have hdiff_fK : ∀ z ∈ tsupport g, DifferentiableAt ℝ fK z := fun z _ ↦
      ((hasFDerivAt_heatKernel_space ht' (z - y)).comp z
        ((hasFDerivAt_id z).sub_const y)).differentiableAt
    have hdiff_g : ∀ z ∈ tsupport fK, DifferentiableAt ℝ g z := fun z _ ↦
      hg.differentiable one_ne_zero z
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg hdiff_fK hdiff_g]
    congr 1
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [hfK_fd z, mul_comm]
  have hset_eq : ∫ t in Ioi (0 : ℝ), t ^ (β / 2 - 1) * exp (-t) *
      (heatKernel t ⋆ (fun z ↦ fderiv ℝ g z v)) y =
      - ∫ t in Ioi (0 : ℝ), ∫ z : E,
        t ^ (β / 2 - 1) * exp (-t) * (g z * fderiv ℝ (heatKernel t) (z - y) v) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [hibp t ht, mul_neg, ← integral_const_mul]
  rw [hset_eq, mul_neg]
  congr 1
  let F : ℝ × E → ℝ := fun p ↦
    p.1 ^ (β / 2 - 1) * exp (-p.1) * (g p.2 * fderiv ℝ (heatKernel p.1) (p.2 - y) v)
  have hF_meas : AEStronglyMeasurable F ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hK : Measurable (fun q : ℝ × E ↦ heatKernel q.1 q.2) := by
      have h1 : (fun q : ℝ × E ↦ heatKernel q.1 q.2) = fun q ↦
          (4 * π * q.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖q.2‖ ^ 2 / (4 * q.1)) :=
        funext fun q ↦ heatKernel_apply q.1 q.2
      rw [h1]; fun_prop
    have hF_eq : ∀ᵐ p : ℝ × E ∂((volume.restrict (Ioi (0 : ℝ))).prod volume),
        p.1 ^ (β / 2 - 1) * exp (-p.1) *
          (g p.2 * (-(2 * p.1)⁻¹ * heatKernel p.1 (p.2 - y) * ⟪p.2 - y, v⟫_ℝ)) = F p := by
      have h1 : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), 0 < t := ae_restrict_mem measurableSet_Ioi
      have h2 : ∀ᵐ p : ℝ × E ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), 0 < p.1 :=
        Measure.quasiMeasurePreserving_fst.ae h1
      filter_upwards [h2] with p hp
      simp only [F, fderiv_heatKernel_apply hp]
    refine Measurable.aestronglyMeasurable ?_ |>.congr hF_eq
    have hinner : Measurable (fun p : ℝ × E ↦ ⟪p.2 - y, v⟫_ℝ) :=
      ((continuous_id.sub continuous_const).inner continuous_const).measurable.comp measurable_snd
    have hKsub : Measurable (fun p : ℝ × E ↦ heatKernel p.1 (p.2 - y)) :=
      hK.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const))
    have hcoeff : Measurable (fun p : ℝ × E ↦ p.1 ^ (β / 2 - 1) * exp (-p.1)) :=
      (measurable_fst.pow_const _).mul (continuous_exp.measurable.comp measurable_fst.neg)
    have hfd_m : Measurable (fun p : ℝ × E ↦ -(2 * p.1)⁻¹ * heatKernel p.1 (p.2 - y) *
        ⟪p.2 - y, v⟫_ℝ) :=
      (((measurable_const.mul measurable_fst).inv.neg).mul hKsub).mul hinner
    exact hcoeff.mul ((hg.continuous.measurable.comp measurable_snd).mul hfd_m)
  obtain ⟨C₁, hC₁⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
  have hF_int : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hbase : Integrable (fun z : E ↦ ‖fderiv ℝ (heatKernel t) (z - y)‖) volume :=
        ((integrable_iteratedFDeriv_heatKernel ht' 1).norm.congr
          (.of_forall fun u ↦ norm_iteratedFDeriv_one _)).comp_sub_right y
      refine (hbase.const_mul (t ^ (β / 2 - 1) * exp (-t) * M₀ * ‖v‖)).mono'
        (by
          have hcont : Continuous (fun z : E ↦ F (t, z)) := by
            simp only [F]
            exact continuous_const.mul (hg.continuous.mul
              (((contDiff_heatKernel (k := 1) t).continuous_fderiv one_ne_zero).comp
                (continuous_id.sub continuous_const) |>.clm_apply continuous_const))
          exact hcont.aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      simp only [F, Real.norm_eq_abs, abs_mul]
      have hpos : 0 ≤ t ^ (β / 2 - 1) * exp (-t) := by positivity
      rw [abs_of_pos (rpow_pos_of_pos ht' _), abs_of_pos (exp_pos _)]
      have hfdv : |fderiv ℝ (heatKernel t) (z - y) v| ≤ ‖fderiv ℝ (heatKernel t) (z - y)‖ * ‖v‖ :=
        (Real.norm_eq_abs _).symm.trans_le ((fderiv ℝ (heatKernel t) (z - y)).le_opNorm v)
      calc t ^ (β / 2 - 1) * exp (-t) * (|g z| * |fderiv ℝ (heatKernel t) (z - y) v|)
          ≤ t ^ (β / 2 - 1) * exp (-t) * (M₀ * (‖fderiv ℝ (heatKernel t) (z - y)‖ * ‖v‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hM₀ z) hfdv (abs_nonneg _) hM₀0) hpos
        _ = t ^ (β / 2 - 1) * exp (-t) * M₀ * ‖v‖ * ‖fderiv ℝ (heatKernel t) (z - y)‖ := by ring
    · have hgam : IntegrableOn (fun t : ℝ ↦
          (M₀ * ‖v‖ * max C₁ 0) * (t ^ ((β - 1) / 2 - 1) * exp (-t))) (Ioi 0) volume :=
        ((Real.GammaIntegral_convergent (by linarith : (0 : ℝ) < (β - 1) / 2)).congr_fun
          (fun t _ ↦ by ring) measurableSet_Ioi).const_mul _
      refine hgam.mono' (hF_meas.norm.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hpos : 0 ≤ t ^ (β / 2 - 1) * exp (-t) := by positivity
      have hbase : Integrable (fun z : E ↦ ‖fderiv ℝ (heatKernel t) (z - y)‖) volume :=
        ((integrable_iteratedFDeriv_heatKernel ht' 1).norm.congr
          (.of_forall fun u ↦ norm_iteratedFDeriv_one _)).comp_sub_right y
      calc ∫ z : E, ‖F (t, z)‖
          ≤ ∫ z : E, t ^ (β / 2 - 1) * exp (-t) * M₀ * ‖v‖ * ‖fderiv ℝ (heatKernel t) (z - y)‖ := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              (hbase.const_mul _) (.of_forall fun z ↦ ?_)
            dsimp only [F]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
              abs_of_pos (rpow_pos_of_pos ht' _), abs_of_pos (exp_pos _)]
            have hfdv : |fderiv ℝ (heatKernel t) (z - y) v| ≤
                ‖fderiv ℝ (heatKernel t) (z - y)‖ * ‖v‖ :=
              (Real.norm_eq_abs _).symm.trans_le ((fderiv ℝ (heatKernel t) (z - y)).le_opNorm v)
            calc t ^ (β / 2 - 1) * exp (-t) * (|g z| * |fderiv ℝ (heatKernel t) (z - y) v|)
                ≤ t ^ (β / 2 - 1) * exp (-t) * (M₀ * (‖fderiv ℝ (heatKernel t) (z - y)‖ * ‖v‖)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul (hM₀ z) hfdv (abs_nonneg _) hM₀0) hpos
              _ = t ^ (β / 2 - 1) * exp (-t) * M₀ * ‖v‖ *
                    ‖fderiv ℝ (heatKernel t) (z - y)‖ := by ring
        _ = t ^ (β / 2 - 1) * exp (-t) * M₀ * ‖v‖ *
              ∫ u : E, ‖iteratedFDeriv ℝ 1 (heatKernel t) u‖ := by
            rw [integral_const_mul, integral_sub_right_eq_self
              (fun u : E ↦ ‖fderiv ℝ (heatKernel t) u‖) y]
            simp only [norm_iteratedFDeriv_one]
        _ ≤ t ^ (β / 2 - 1) * exp (-t) * M₀ * ‖v‖ * (max C₁ 0 * t ^ (-(1 : ℝ) / 2)) := by
            have h1 := (hC₁ t ht').trans
              (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (by positivity))
            have h1' : ∫ u : E, ‖iteratedFDeriv ℝ 1 (heatKernel t) u‖ ≤
                max C₁ 0 * t ^ (-(1 : ℝ) / 2) := by simpa using h1
            exact mul_le_mul_of_nonneg_left h1' (by positivity)
        _ = (M₀ * ‖v‖ * max C₁ 0) * (t ^ ((β - 1) / 2 - 1) * exp (-t)) := by
            have hpow : t ^ (β / 2 - 1) * t ^ (-(1 : ℝ) / 2) = t ^ ((β - 1) / 2 - 1) := by
              rw [← rpow_add ht']; congr 1; ring
            calc t ^ (β / 2 - 1) * exp (-t) * M₀ * ‖v‖ * (max C₁ 0 * t ^ (-(1 : ℝ) / 2))
                = (M₀ * ‖v‖ * max C₁ 0) * ((t ^ (β / 2 - 1) * t ^ (-(1 : ℝ) / 2)) * exp (-t)) := by
                    ring
              _ = (M₀ * ‖v‖ * max C₁ 0) * (t ^ ((β - 1) / 2 - 1) * exp (-t)) := by rw [hpow]
  rw [show (∫ t in Ioi (0 : ℝ), ∫ z : E,
      t ^ (β / 2 - 1) * exp (-t) * (g z * fderiv ℝ (heatKernel t) (z - y) v)) =
      ∫ z : E, ∫ t in Ioi (0 : ℝ),
        t ^ (β / 2 - 1) * exp (-t) * (g z * fderiv ℝ (heatKernel t) (z - y) v) from
    integral_integral_swap hF_int]
  rw [← integral_const_mul]
  have hae_ne : ∀ᵐ z : E ∂volume, z ≠ y := by
    rw [ae_iff]; simp [measure_singleton y]
  refine integral_congr_ae (hae_ne.mono fun z hz ↦ ?_)
  dsimp only
  have hzy : z - y ≠ 0 := sub_ne_zero.mpr hz
  rw [fderiv_besselKernel_apply β hzy v, besselGradCoeff_def]
  have hrew : ∫ t in Ioi (0 : ℝ),
      t ^ (β / 2 - 1) * exp (-t) * (g z * fderiv ℝ (heatKernel t) (z - y) v) =
      (-g z * ⟪z - y, v⟫_ℝ) *
        ∫ t in Ioi (0 : ℝ), (2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t (z - y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [fderiv_heatKernel_apply ht (z - y) v]
    ring
  rw [hrew]
  ring

/-- `besselInvTest β φ` has a uniformly bounded Fréchet derivative when `φ ∈ C_c^∞` and `β < 2`. -/
theorem exists_bound_fderiv_besselInvTest {β : ℝ} (hβ₂ : β < 2) {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∃ M ≥ 0, ∀ z : E, ‖fderiv ℝ (besselInvTest β φ) z‖ ≤ M := by
  have h2β : 0 < 2 - β := sub_pos.mpr hβ₂
  let g : E → ℝ := fun y ↦ φ y - Δ φ y
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := hφ.sub (hφ.laplacian (by simp))
  have hg_cs : HasCompactSupport g := hc.sub hc.laplacian
  obtain ⟨M₀, hM₀⟩ := hg_cd.continuous.bounded_above_of_compact_support hg_cs
  obtain ⟨M₁, hM₁⟩ :=
    (hg_cs.fderiv ℝ).exists_bound_of_continuous (hg_cd.continuous_fderiv (by simp))
  refine ⟨max M₁ 0, le_max_right M₁ 0, fun z ↦ ?_⟩
  have hfd := hasFDerivAt_besselPotentialOp h2β (hg_cd.of_le (by simp)) hM₀
    (fun w ↦ (hM₁ w).trans (le_max_left M₁ 0)) z
  have hfun : besselInvTest β φ = besselPotentialOp (2 - β) g := rfl
  rw [hfun, hfd.fderiv]
  calc ‖∫ u : E, besselKernel (2 - β) u • fderiv ℝ g (z - u)‖
      ≤ ∫ u : E, ‖besselKernel (2 - β) u • fderiv ℝ g (z - u)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : E, besselKernel (2 - β) u * max M₁ 0 := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_besselKernel h2β).mul_const (max M₁ 0)) (.of_forall fun u ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (besselKernel_nonneg h2β u)]
        exact mul_le_mul_of_nonneg_left ((hM₁ _).trans (le_max_left M₁ 0))
          (besselKernel_nonneg h2β u)
    _ = max M₁ 0 := by rw [integral_mul_const, integral_besselKernel h2β, one_mul]

end BesselPotentialFDeriv

section ScalarAndLaplacianPairings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Pairing 1 (Laplacian pairing)**: if `v =ᵐ besselPotentialOp s g` with `g ∈ L^p(E)` (`1 ≤ p`,
`0 < s`) and `φ ∈ C_c²`, then `∫ v * Δ φ = ∫ (besselPotentialOp s (Δ φ)) * g`. -/
theorem pairing_besselPotential_laplacian {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p)
    {v g φ : E → ℝ}
    (hvg : v =ᵐ[volume] besselPotentialOp s g)
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_lp : ∫⁻ x : E, ‖g x‖ₑ ^ p < ⊤)
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) :
    ∫ y : E, v y * Δ φ y = ∫ z : E, besselPotentialOp s (Δ φ) z * g z := by
  have h1 : ∫ y : E, v y * Δ φ y = ∫ y : E, besselPotentialOp s g y * Δ φ y :=
    integral_congr_ae (hvg.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [h1]
  have hΔ_cont : Continuous (Δ φ) := hφ.continuous_laplacian
  have hΔ_cs : HasCompactSupport (Δ φ) := hφ_supp.laplacian
  have hΔ_int : Integrable (fun y : E ↦ |Δ φ y|) volume :=
    hΔ_cont.abs.integrable_of_hasCompactSupport hΔ_cs.norm
  obtain ⟨M, hM⟩ := hΔ_cont.bounded_above_of_compact_support hΔ_cs
  let F : E × E → ℝ := fun q ↦ besselKernel s (q.1 - q.2) * g q.2 * Δ φ q.1
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    have hK : AEStronglyMeasurable (fun q : E × E ↦ besselKernel s (q.1 - q.2))
        (volume.prod volume) := by
      have hmp : MeasurePreserving (fun q : E × E ↦ (q.1 - q.2, q.2))
          (volume.prod volume) (volume.prod volume) := measurePreserving_sub_prod volume volume
      exact (integrable_besselKernel hs).aestronglyMeasurable.comp_fst.comp_measurePreserving hmp
    exact (hK.mul hg_meas.comp_snd).mul hΔ_cont.aestronglyMeasurable.comp_fst
  have hψ_int : Integrable (fun z : E ↦ besselPotentialOp s (fun y ↦ |Δ φ y|) z) volume := by
    have hconv : Integrable (besselKernel s ⋆ (fun y : E ↦ |Δ φ y|)) volume :=
      (integrable_besselKernel hs).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hΔ_int
    rwa [← besselPotentialOp_eq_convolution] at hconv
  have hψ_bd : ∀ z : E, |besselPotentialOp s (fun y ↦ |Δ φ y|) z| ≤ M := fun z ↦ by
    rw [besselPotentialOp_def, abs_of_nonneg (integral_nonneg fun y ↦
      mul_nonneg (besselKernel_nonneg hs _) (abs_nonneg _))]
    calc ∫ y : E, besselKernel s (z - y) * |Δ φ y|
        ≤ ∫ y : E, besselKernel s (z - y) * M :=
          integral_mono_of_nonneg (.of_forall fun _ ↦
            mul_nonneg (besselKernel_nonneg hs _) (abs_nonneg _))
            (((integrable_besselKernel hs).comp_sub_left z).mul_const M)
            (.of_forall fun y ↦ mul_le_mul_of_nonneg_left (hM y) (besselKernel_nonneg hs _))
      _ = M := by
          rw [integral_mul_const, integral_sub_left_eq_self (besselKernel s) volume z,
            integral_besselKernel hs, one_mul]
  have hprod_int : Integrable (fun z : E ↦
      besselPotentialOp s (fun y ↦ |Δ φ y|) z * g z) volume :=
    integrable_mul_of_lintegral_rpow_lt_top hp hψ_int hψ_bd hg_meas hg_lp
  have hF_int : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨.of_forall fun z ↦ ?_, ?_⟩
    · refine (((integrable_besselKernel hs).comp_sub_right z).mul_const (|g z| * M)).mono'
        ((((integrable_besselKernel hs).aestronglyMeasurable.comp_quasiMeasurePreserving
          (measurePreserving_sub_right volume z).quasiMeasurePreserving).mul_const (g z)).mul
          hΔ_cont.aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (besselKernel_nonneg hs _)]
      calc besselKernel s (y - z) * |g z| * |Δ φ y|
          ≤ besselKernel s (y - z) * |g z| * M :=
            mul_le_mul_of_nonneg_left (hM y) (mul_nonneg (besselKernel_nonneg hs _) (abs_nonneg _))
        _ = besselKernel s (y - z) * (|g z| * M) := by ring
    · have hleft_meas : AEStronglyMeasurable (fun z : E ↦ ∫ y : E, ‖F (y, z)‖) volume :=
        (hF_meas.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
      refine hprod_int.norm.mono' hleft_meas (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), Real.norm_eq_abs, abs_mul,
        besselPotentialOp_def, abs_of_nonneg (integral_nonneg fun _ ↦
          mul_nonneg (besselKernel_nonneg hs _) (abs_nonneg _))]
      have heq_z : ∫ y : E, ‖F (y, z)‖ =
          (∫ y : E, besselKernel s (z - y) * |Δ φ y|) * |g z| := by
        rw [← integral_mul_const]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (besselKernel_nonneg hs _),
          show y - z = -(z - y) by abel, besselKernel_neg]
        ring
      rw [heq_z]
  calc ∫ y : E, besselPotentialOp s g y * Δ φ y
      = ∫ y : E, ∫ z : E, F (y, z) := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only [F]
        rw [besselPotentialOp_def, ← integral_mul_const]
    _ = ∫ z : E, ∫ y : E, F (y, z) := integral_integral_swap hF_int
    _ = ∫ z : E, besselPotentialOp s (Δ φ) z * g z := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only [F]
        rw [besselPotentialOp_def, ← integral_mul_const]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [show y - z = -(z - y) by abel, besselKernel_neg]
        ring

/-- **Pairing 2 (Scalar forcing/noise pairing)**: for `β ∈ (0, 2)`, `φ ∈ C²` supported in
`closedBall x (1 / 2)`, and locally integrable `κ` with `G_β(z - ·) * κ ∈ L¹` for a.e. `z`,
`∫ κ * φ = ∫ (besselInvTest β φ) * (besselPotentialOp β κ)`. -/
theorem pairing_besselPotential_scalar {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    {x : E} {φ κ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hsupp : tsupport φ ⊆ closedBall x (1 / 2))
    (hκ_loc : LocallyIntegrable κ volume)
    (hκ_ae : ∀ᵐ z : E ∂volume, Integrable (fun y ↦ besselKernel β (z - y) * κ y) volume) :
    ∫ y : E, κ y * φ y = ∫ z : E, besselInvTest β φ z * besselPotentialOp β κ z := by
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall x (1 / 2)).of_isClosed_subset isClosed_closure hsupp
  obtain ⟨C_k, hC_k0, hC_k⟩ :=
    exists_integral_abs_besselInvTest_mul_besselKernel_le hβ₀ hβ₂ hφ hsupp
  obtain ⟨C_h, hC_h0, hC_h⟩ := exists_besselKernel_harnack (E := E) hβ₀ (by norm_num : (0 : ℝ) ≤ 2)
  let S : Set E := {z : E | Integrable (fun y ↦ besselKernel β (z - y) * κ y) volume}
  have hball_pos : 0 < volume (ball x 1 ∩ S) := by
    have hdiff : volume (ball x 1 \ S) = 0 :=
      measure_mono_null (fun _ hy ↦ hy.2) (ae_iff.mp hκ_ae)
    have hle : volume (ball x 1) ≤ volume (ball x 1 ∩ S) + volume (ball x 1 \ S) := by
      calc volume (ball x 1)
          ≤ volume ((ball x 1 ∩ S) ∪ (ball x 1 \ S)) :=
            measure_mono fun y hy ↦ by by_cases h : y ∈ S <;> simp [hy]
        _ ≤ _ := measure_union_le _ _
    rw [hdiff, add_zero] at hle
    exact lt_of_lt_of_le (measure_ball_pos volume x zero_lt_one) hle
  obtain ⟨z₀, hz₀_ball, hz₀_int⟩ : (ball x 1 ∩ S).Nonempty :=
    nonempty_of_measure_ne_zero hball_pos.ne'
  have hz₀_int' : Integrable (fun y ↦ besselKernel β (z₀ - y) * κ y) volume := hz₀_int
  let ψ : E → ℝ := besselInvTest β φ
  have hψ_int : Integrable ψ volume := integrable_besselInvTest hβ₂ hφ hc
  obtain ⟨M₁, hM₁⟩ := hφ.continuous.bounded_above_of_compact_support hc
  obtain ⟨M₂, hM₂⟩ := hφ.continuous_laplacian.bounded_above_of_compact_support hc.laplacian
  have hψ_bd : ∀ z : E, |ψ z| ≤ M₁ + M₂ := fun z ↦
    abs_besselInvTest_le hβ₂ (fun y ↦ (abs_sub _ _).trans (add_le_add (hM₁ y) (hM₂ y))) z
  let F : E × E → ℝ := fun q ↦ ψ q.1 * (besselKernel β (q.1 - q.2) * κ q.2)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    have hK : AEStronglyMeasurable (fun q : E × E ↦ besselKernel β (q.1 - q.2))
        (volume.prod volume) := by
      have hmp : MeasurePreserving (fun q : E × E ↦ (q.1 - q.2, q.2))
          (volume.prod volume) (volume.prod volume) := measurePreserving_sub_prod volume volume
      exact (integrable_besselKernel hβ₀).aestronglyMeasurable.comp_fst.comp_measurePreserving hmp
    exact hψ_int.aestronglyMeasurable.comp_fst.mul (hK.mul hκ_loc.aestronglyMeasurable.comp_snd)
  have hF_int : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨.of_forall fun y ↦ ?_, ?_⟩
    · refine (((integrable_besselKernel hβ₀).comp_sub_right y).const_mul ((M₁ + M₂) * |κ y|)).mono'
        (hψ_int.aestronglyMeasurable.mul
          (((integrable_besselKernel hβ₀).aestronglyMeasurable.comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume y).quasiMeasurePreserving).mul_const (κ y)))
        (.of_forall fun z ↦ ?_)
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (besselKernel_nonneg hβ₀ _)]
      calc |ψ z| * (besselKernel β (z - y) * |κ y|)
          ≤ (M₁ + M₂) * (besselKernel β (z - y) * |κ y|) :=
            mul_le_mul_of_nonneg_right (hψ_bd z)
              (mul_nonneg (besselKernel_nonneg hβ₀ _) (abs_nonneg _))
        _ = (M₁ + M₂) * |κ y| * besselKernel β (z - y) := by ring
    · let V : ℝ := (volume (ball x 1)).toReal
      have hdom_in : IntegrableOn (fun y : E ↦ C_k * |κ y|) (ball x 2) volume :=
        ((hκ_loc.integrableOn_isCompact (isCompact_closedBall x 2)).mono_set
          ball_subset_closedBall).norm.const_mul C_k
      have hdom_out : IntegrableOn
          (fun y : E ↦ (C_k * C_h * V) * |besselKernel β (z₀ - y) * κ y|) (ball x 2)ᶜ volume :=
        (hz₀_int'.norm.const_mul (C_k * C_h * V)).integrableOn
      have hdom_full : Integrable (fun y : E ↦
          (ball x 2).indicator (fun y ↦ C_k * |κ y|) y +
          (ball x 2)ᶜ.indicator (fun y ↦ (C_k * C_h * V) * |besselKernel β (z₀ - y) * κ y|) y)
          volume :=
        ((integrable_indicator_iff measurableSet_ball).mpr hdom_in).add
          ((integrable_indicator_iff measurableSet_ball.compl).mpr hdom_out)
      have hleft_meas : AEStronglyMeasurable (fun y : E ↦ ∫ z : E, ‖F (z, y)‖) volume :=
        (hF_meas.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
      refine hdom_full.mono' hleft_meas (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hstep : ∫ z : E, ‖F (z, y)‖ ≤
          C_k * (∫ z in ball x 1, besselKernel β (z - y)) * |κ y| := by
        have heq : ∫ z : E, ‖F (z, y)‖ = (∫ z : E, |ψ z| * besselKernel β (z - y)) * |κ y| := by
          rw [← integral_mul_const]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          dsimp only [F]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (besselKernel_nonneg hβ₀ _),
            mul_assoc]
        rw [heq]
        exact mul_le_mul_of_nonneg_right (hC_k y) (abs_nonneg _)
      by_cases hy : y ∈ ball x 2
      · rw [Set.indicator_of_mem hy, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy),
          add_zero]
        have hle1 : ∫ z in ball x 1, besselKernel β (z - y) ≤ 1 := by
          calc ∫ z in ball x 1, besselKernel β (z - y)
              ≤ ∫ z : E, besselKernel β (z - y) :=
                setIntegral_le_integral ((integrable_besselKernel hβ₀).comp_sub_right y)
                  (.of_forall fun _ ↦ besselKernel_nonneg hβ₀ _)
            _ = 1 := by
                rw [integral_sub_right_eq_self (besselKernel β) y, integral_besselKernel hβ₀]
        calc ∫ z : E, ‖F (z, y)‖
            ≤ C_k * (∫ z in ball x 1, besselKernel β (z - y)) * |κ y| := hstep
          _ ≤ C_k * 1 * |κ y| := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hle1 hC_k0) (abs_nonneg _)
          _ = C_k * |κ y| := by ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_mem (Set.mem_compl hy), zero_add]
        have hyx : 2 ≤ ‖y - x‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hy
        have hz₀x : ‖z₀ - x‖ < 1 := mem_ball_iff_norm.mp hz₀_ball
        have hz₀y : 1 ≤ ‖z₀ - y‖ := by
          have htri : ‖y - x‖ ≤ ‖z₀ - y‖ + ‖z₀ - x‖ := by
            have h1 : ‖y - x‖ = ‖(y - z₀) + (z₀ - x)‖ := by congr 1; abel
            rw [h1, norm_sub_rev z₀ y]
            exact norm_add_le (y - z₀) (z₀ - x)
          linarith
        have hball_le : ∫ z in ball x 1, besselKernel β (z - y) ≤
            C_h * V * besselKernel β (z₀ - y) := by
          calc ∫ z in ball x 1, besselKernel β (z - y)
              ≤ ∫ _ in ball x 1, C_h * besselKernel β (z₀ - y) := by
                refine setIntegral_mono_on
                  ((integrable_besselKernel hβ₀).comp_sub_right y).integrableOn
                  (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball
                  fun z hz ↦ ?_
                have hzx : ‖z - x‖ < 1 := mem_ball_iff_norm.mp hz
                have hzy : 1 ≤ ‖z - y‖ := by
                  have htri : ‖y - x‖ ≤ ‖z - y‖ + ‖z - x‖ := by
                    have h1 : ‖y - x‖ = ‖(y - z) + (z - x)‖ := by congr 1; abel
                    rw [h1, norm_sub_rev z y]
                    exact norm_add_le (y - z) (z - x)
                  linarith
                have hdiff : ‖(z - y) - (z₀ - y)‖ ≤ 2 := by
                  have h1 : (z - y) - (z₀ - y) = (z - x) - (z₀ - x) := by abel
                  rw [h1]
                  exact (norm_sub_le (z - x) (z₀ - x)).trans (by linarith)
                exact hC_h (z - y) (z₀ - y) hzy hz₀y hdiff
            _ = C_h * V * besselKernel β (z₀ - y) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real]; simp only [V]; ring
        calc ∫ z : E, ‖F (z, y)‖
            ≤ C_k * (∫ z in ball x 1, besselKernel β (z - y)) * |κ y| := hstep
          _ ≤ C_k * (C_h * V * besselKernel β (z₀ - y)) * |κ y| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hball_le hC_k0) (abs_nonneg _)
          _ = C_k * C_h * V * |besselKernel β (z₀ - y) * κ y| := by
              rw [abs_mul, abs_of_nonneg (besselKernel_nonneg hβ₀ _)]; ring
  calc ∫ y : E, κ y * φ y
      = ∫ y : E, ∫ z : E, F (z, y) := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [← besselPotentialOp_besselInvTest hβ₀ hβ₂ hφ hc y, besselPotentialOp_def,
          ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only [F, ψ]
        rw [show y - z = -(z - y) by abel, besselKernel_neg]
        ring
    _ = ∫ z : E, ∫ y : E, F (z, y) := (integral_integral_swap hF_int).symm
    _ = ∫ z : E, ψ z * besselPotentialOp β κ z := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only [F]
        rw [besselPotentialOp_def, integral_const_mul]

end ScalarAndLaplacianPairings

end KrylovBessel

end ProbabilityTheory
