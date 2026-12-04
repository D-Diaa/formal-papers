module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.HarmonicTrace
public import PaperLib.Analysis.UpperHalfSpaceCarleson.HarmonicTraceReverse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Converse Harmonic Carleson–Campanato Trace Extraction (`\label{thm:uhc-harmonic-trace}`)

This module completes the unconditional converse direction of the harmonic Carleson–Campanato
trace theorem (`\label{thm:uhc-harmonic-trace}`, Theorem 1 of Xiao 2015) for every `α ∈ (-1, 1)` on
an arbitrary nontrivial finite-dimensional real inner product space `E`:

1. **Normalized dyadic `L²` and exterior tail bounds**
   (`norm_toLp_ball_two_pow_le_of_zero_avg`, `setIntegral_compl_ball_two_pow_le_of_zero_avg`):
   any locally `L²` function `h ∈ ℒ_{2, n + 2α}(E)` (`α < 1`) with `⨍_{B(0, 2)} h = 0` and
   `(squareCampanatoSeminorm α h).toReal ≤ M` is uniformly bounded in `L²(B(0, 2^{m + 1}))` for
   each `m : ℕ` and obeys a uniform exterior tail bound
   `∫_{y ∉ B(0, 2^{m + 1})} ‖y‖^{-(n + 1)} |h y| dy ≤ C_tail * M * q^m` with `q ∈ (0, 1)`.
2. **Diagonal weak-`L²` extraction on dyadic balls**
   (`exists_diagonal_weak_limit_campanato`): from a sequence `(h_k)` of normalized Campanato
   functions with `⨍_{B(0, 2)} h_k = 0` and `(squareCampanatoSeminorm α (h_k)).toReal ≤ M`,
   Šmulian's weak sequential compactness of closed `L²` balls extracts a strictly monotone
   subsequence `σ` and a glued limit `f₀ ∈ ℒ_{2, n + 2α}(E)` with
   `squareCampanatoSeminorm α f₀ ≤ ENNReal.ofReal M` and weak `L²(B(0, 2^{m + 1}))` convergence
   `∫_{B(0, 2^{m + 1})} h_{σ n} φ → ∫_{B(0, 2^{m + 1})} f₀ φ` for every `m : ℕ`.
3. **Boundary trace existence and Poisson representation**
   (`exists_memSquareCampanato_poissonExtension_eq_of_memHarmonicCarleson`): applying the reverse
   Carleson-to-Campanato bound from `HarmonicTraceReverse` to normalized horizontal slices
   `h_k(x) := u(x, (k + 1)⁻¹) - ⨍_{B(0, 2)} u(·, (k + 1)⁻¹)` of `u ∈ H^{α, 2}(E × (0, ∞))`,
   identifying `fderiv ℝ (toUpperHalfSpace u) = fderiv ℝ (toUpperHalfSpace (poissonExtension f₀))`
   on `E × (0, ∞)`, and shifting `f₀` by `u(0, 1) - poissonExtension f₀ 0 1` yields
   `f ∈ ℒ_{2, n + 2α}(E)` with
   `squareCampanatoSeminorm α f ≤ C(E, α) * harmonicCarlesonSeminorm α u` and
   `u x t = poissonExtension f x t` for all `x : E` and `t > 0`.

## Main declarations

* `MeasureTheory.exists_memSquareCampanato_poissonExtension_eq_of_memHarmonicCarleson`.
* Re-exports `MeasureTheory.squareCampanatoSeminorm_le_harmonicCarlesonSeminorm_poissonExtension`
  and `MeasureTheory.memSquareCampanato_of_memHarmonicCarleson_poissonExtension` from
  `HarmonicTraceReverse`.
-/

@[expose] public section

noncomputable section

open Filter Gradient InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma withLp_ext_htc {E : Type*} {z w : WithLp 2 (E × ℝ)}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext h1 h2)

section TraceExtraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Adding a constant `c` to a locally integrable function leaves `squareCampanatoSeminorm α`
unchanged. -/
private lemma squareCampanatoSeminorm_add_const_of_locallyIntegrable {α : ℝ} {f : E → ℝ}
    (hf : LocallyIntegrable f volume) (c : ℝ) :
    squareCampanatoSeminorm α (fun y ↦ f y + c) = squareCampanatoSeminorm α f := by
  have havg (x₀ : E) {r : ℝ} (hr : 0 < r) :
      ⨍ z in closedBall x₀ r, (f z + c) = (⨍ z in closedBall x₀ r, f z) + c := by
    have hfi : IntegrableOn f (closedBall x₀ r) volume :=
      hf.integrableOn_isCompact (isCompact_closedBall x₀ r)
    have hci : IntegrableOn (fun _ : E ↦ c) (closedBall x₀ r) volume :=
      integrableOn_const measure_closedBall_lt_top.ne
    rw [setAverage_eq, setAverage_eq, integral_add hfi hci, setIntegral_const, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_add, measureReal_def,
      inv_mul_cancel_left₀ (ENNReal.toReal_pos
        (measure_closedBall_pos volume x₀ hr).ne' measure_closedBall_lt_top.ne).ne']
  have hsq : squareCampanatoSeminorm α (fun y ↦ f y + c) ^ 2 =
      squareCampanatoSeminorm α f ^ 2 := by
    refine le_antisymm (squareCampanatoSeminorm_sq_le_iff.mpr fun x₀ r hr ↦ ?_)
      (squareCampanatoSeminorm_sq_le_iff.mpr fun x₀ r hr ↦ ?_)
    · rw [havg x₀ hr]
      simp_rw [add_sub_add_right_eq_sub]
      exact le_squareCampanatoSeminorm_sq x₀ hr
    · have hsub (y : E) : f y - ⨍ z in closedBall x₀ r, f z =
          (f y + c) - ⨍ z in closedBall x₀ r, (f z + c) := by
        rw [havg x₀ hr, add_sub_add_right_eq_sub]
      simp_rw [hsub]
      exact le_squareCampanatoSeminorm_sq (f := fun y ↦ f y + c) x₀ hr
  have hr := congrArg (fun a : ℝ≥0∞ ↦ a ^ (1 / 2 : ℝ)) hsq
  have hpow_half (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by ring, ENNReal.rpow_one]
  simpa only [hpow_half] using hr

/-- **Uniform `L²(B(0, 2^{m + 1}))` bound for normalized Campanato functions**: if `h` is locally
`L²`, belongs to `ℒ_{2, n + 2α}(E)` with `(squareCampanatoSeminorm α h).toReal ≤ M` (`M ≥ 0`), and
has zero average on `B(0, 2)`, then `‖h‖_{L²(B(0, 2^{m + 1}))}` is bounded uniformly in `h`. -/
private lemma norm_toLp_ball_two_pow_le_of_zero_avg [Nontrivial E] {α M : ℝ} (hM : 0 ≤ M)
    (m : ℕ) :
    ∃ R_m : ℝ, 0 ≤ R_m ∧ ∀ {h : E → ℝ}
      (hh_lp : MemLp h 2 (volume.restrict (ball (0 : E) ((2 : ℝ) ^ (m + 1))))),
      MemSquareCampanato α h → (squareCampanatoSeminorm α h).toReal ≤ M →
      ⨍ z in ball (0 : E) 2, h z = 0 →
        ‖hh_lp.toLp h‖ ≤ R_m := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set Bm : Set E := ball (0 : E) ((2 : ℝ) ^ (m + 1))
  have hRm_pos : 0 < (2 : ℝ) ^ (m + 1) := by positivity
  set vB : ℝ := volume.real (ball (0 : E) 1)
  have hvB : 0 < vB :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set A_m : ℝ := 2 ^ (finrank ℝ E) * (M / Real.sqrt vB) *
    ∑ j ∈ Finset.range m, ((2 : ℝ) ^ (j + 1) * 2) ^ α
  have hA_m : 0 ≤ A_m :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  set V_m : ℝ := volume.real Bm
  have hV_m : 0 ≤ V_m := measureReal_nonneg
  set R_sq : ℝ := 2 * (((2 : ℝ) ^ (m + 1)) ^ (n + 2 * α) * M ^ 2) + 2 * (V_m * A_m ^ 2)
  refine ⟨Real.sqrt R_sq, Real.sqrt_nonneg _, fun {h} hh_lp hh_camp hh_sem hh_avg0 ↦ ?_⟩
  have : Fact ((volume : Measure E) Bm < ⊤) := ⟨measure_ball_lt_top⟩
  set cm : ℝ := ⨍ z in Bm, h z
  have hcm_le : |cm| ≤ A_m := by
    have htele := abs_setAverage_ball_sub_setAverage_ball_two_pow_le hh_camp (0 : E) two_pos m
    rw [show (2 : ℝ) ^ m * 2 = (2 : ℝ) ^ (m + 1) by ring, hh_avg0, sub_zero] at htele
    refine htele.trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ ↦ by positivity))
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hh_sem (Real.sqrt_nonneg _)) (by positivity)
  have hosc_le : ∫ z in Bm, (h z - cm) ^ 2 ≤ ((2 : ℝ) ^ (m + 1)) ^ (n + 2 * α) * M ^ 2 := by
    have hle := le_squareCampanatoSeminorm_sq_ball (α := α) (f := h) (0 : E) hRm_pos
    have hsub_lp : MemLp (fun z ↦ h z - cm) 2 (volume.restrict Bm) := hh_lp.sub (memLp_const cm)
    have hlint_eq : ∫⁻ z in Bm, ‖h z - cm‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ z in Bm, (h z - cm) ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hsub_lp.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hlint_eq, ← ENNReal.ofReal_mul (by positivity)] at hle
    have hsem_sq : squareCampanatoSeminorm α h ^ 2 ≤ ENNReal.ofReal (M ^ 2) := by
      have h1 : squareCampanatoSeminorm α h ≤ ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_toReal hh_camp.2.ne]
        exact ENNReal.ofReal_le_ofReal hh_sem
      exact (pow_le_pow_left' h1 2).trans_eq (ENNReal.ofReal_pow hM 2).symm
    have hreal := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)).mp (hle.trans hsem_sq)
    calc ∫ z in Bm, (h z - cm) ^ 2
      _ = ((2 : ℝ) ^ (m + 1)) ^ (n + 2 * α) *
            (((2 : ℝ) ^ (m + 1)) ^ (-(n + 2 * α)) * ∫ z in Bm, (h z - cm) ^ 2) := by
          rw [← mul_assoc, ← Real.rpow_add hRm_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ ((2 : ℝ) ^ (m + 1)) ^ (n + 2 * α) * M ^ 2 :=
          mul_le_mul_of_nonneg_left hreal (Real.rpow_nonneg hRm_pos.le _)
  have hnorm_sq : ‖hh_lp.toLp h‖ ^ 2 = ∫ z in Bm, h z ^ 2 := by
    have h1 := L2.inner_def (𝕜 := ℝ) (hh_lp.toLp h) (hh_lp.toLp h)
    rw [real_inner_self_eq_norm_sq] at h1
    rw [h1]
    refine integral_congr_ae (hh_lp.coeFn_toLp.mono fun z hz ↦ ?_)
    simp [hz, sq]
  have hint_sq : ∫ z in Bm, h z ^ 2 ≤ R_sq := by
    have hsub_sq : IntegrableOn (fun z ↦ (h z - cm) ^ 2) Bm volume :=
      (hh_lp.sub (memLp_const cm)).integrable_sq
    have hpt (z : E) : h z ^ 2 ≤ 2 * (h z - cm) ^ 2 + 2 * cm ^ 2 := by
      nlinarith [sq_nonneg ((h z - cm) - cm)]
    calc ∫ z in Bm, h z ^ 2
      _ ≤ ∫ z in Bm, (2 * (h z - cm) ^ 2 + 2 * cm ^ 2) :=
          integral_mono hh_lp.integrable_sq
            ((hsub_sq.const_mul 2).add (integrableOn_const measure_ball_lt_top.ne)) hpt
      _ = 2 * (∫ z in Bm, (h z - cm) ^ 2) + 2 * (V_m * cm ^ 2) := by
          rw [integral_add (hsub_sq.const_mul 2) (integrableOn_const measure_ball_lt_top.ne),
            integral_const_mul, setIntegral_const, smul_eq_mul]
          dsimp [V_m]; ring
      _ ≤ R_sq := by
          have hcm2 : cm ^ 2 ≤ A_m ^ 2 := by
            rw [← sq_abs cm]
            exact pow_le_pow_left₀ (abs_nonneg _) hcm_le 2
          dsimp [R_sq]
          linarith [mul_le_mul_of_nonneg_left hcm2 hV_m]
  rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
  exact Real.sqrt_le_sqrt hint_sq

/-- **Uniform geometric exterior tail bound for normalized Campanato functions (`α < 1`)**:
there exist `C_tail > 0` and `q ∈ (0, 1)` depending only on `(E, α)` such that for every
`h ∈ ℒ_{2, n + 2α}(E)` with `⨍_{B(0, 2)} h = 0` and `(squareCampanatoSeminorm α h).toReal ≤ M`,
`∫_{y ∉ B(0, 2^{m + 1})} ‖y‖^{-(n + 1)} |h y| dy ≤ C_tail * M * q^m` for all `m : ℕ`. -/
private lemma setIntegral_compl_ball_two_pow_le_of_zero_avg [Nontrivial E] {α : ℝ} (hα : α < 1) :
    ∃ (C_tail q : ℝ), 0 < C_tail ∧ 0 < q ∧ q < 1 ∧
      ∀ {M : ℝ}, 0 ≤ M → ∀ {h : E → ℝ}, MemSquareCampanato α h →
      (squareCampanatoSeminorm α h).toReal ≤ M → ⨍ z in ball (0 : E) 2, h z = 0 →
      ∀ m : ℕ,
        ∫ y in (ball (0 : E) ((2 : ℝ) ^ (m + 1)))ᶜ,
            ‖y‖ ^ (-((finrank ℝ E : ℝ) + 1)) * |h y| ≤
          C_tail * M * q ^ m := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set vB : ℝ := volume.real (ball (0 : E) 1)
  have hvB : 0 < vB :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨C_dt, hC_dt, hdt⟩ := setIntegral_dyadic_tail_le_of_memSquareCampanato (E := E) hα
  set θ : ℝ := (max α 0 + 1) / 2
  have hθ_gt_α : α < θ := by dsimp [θ]; linarith [le_max_left α (0 : ℝ), max_lt hα zero_lt_one]
  have hθ_lt_1 : θ < 1 := by dsimp [θ]; linarith [max_lt hα zero_lt_one]
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith [le_max_right α (0 : ℝ)]
  set q₁ : ℝ := (2 : ℝ) ^ (-θ)
  have hq₁_lt : q₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1q₁ : 0 < 1 - q₁ := sub_pos.mpr hq₁_lt
  set q : ℝ := (2 : ℝ) ^ (θ - 1)
  have hq_pos : 0 < q := by positivity
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  -- Calculate `∫_{y ∉ B(0, 2 R)} ‖y‖^{-(n + 1)} dy ≤ K_ext * R^{-1}` for `R := 2^m`.
  set K_ext : ℝ := vB * (2 : ℝ) ^ (n - 1) / (1 - (2 : ℝ) ^ (-1 : ℝ))
  have hK_ext_pos : 0 < K_ext := by
    have : (0 : ℝ) < 1 - (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    positivity
  set C_tele : ℝ := 2 ^ (finrank ℝ E) / Real.sqrt vB * ((2 : ℝ) ^ (2 * α) / (1 - q₁))
  have hC_tele_pos : 0 < C_tele := by positivity
  refine ⟨C_dt + K_ext * C_tele, q, by positivity, hq_pos, hq_lt,
    fun {M} hM {h} hh_camp hh_sem hh_avg0 m ↦ ?_⟩
  set R : ℝ := (2 : ℝ) ^ m
  have hR_pos : 0 < R := by positivity
  have h2R_eq : 2 * R = (2 : ℝ) ^ (m + 1) := by dsimp [R]; ring
  set cm : ℝ := ⨍ z in ball (0 : E) (2 * R), h z
  -- Bound `|cm| ≤ C_tele * M * (2^θ)^m`.
  have hcm_bd : |cm| ≤ C_tele * M * ((2 : ℝ) ^ θ) ^ m := by
    have htele := abs_setAverage_ball_sub_setAverage_ball_two_pow_le hh_camp (0 : E) two_pos m
    rw [show (2 : ℝ) ^ m * 2 = 2 * R by dsimp [R]; ring, hh_avg0, sub_zero] at htele
    have hsum : ∑ j ∈ Finset.range m, ((2 : ℝ) ^ (j + 1) * 2) ^ α ≤
        ((2 : ℝ) ^ (2 * α) / (1 - q₁)) * ((2 : ℝ) ^ θ) ^ m := by
      have hterm : ∀ j ∈ Finset.range m,
          ((2 : ℝ) ^ (j + 1) * 2) ^ α ≤
            (2 : ℝ) ^ (2 * α) * ((2 : ℝ) ^ θ) ^ m * q₁ ^ (m - j) := fun j hj ↦ by
        have hjm : j ≤ m := le_of_lt (Finset.mem_range.mp hj)
        have hbase : ((2 : ℝ) ^ (j + 1) * 2) ^ α =
            (2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ ((j : ℝ) * α) := by
          rw [show (2 : ℝ) ^ (j + 1) * 2 = (2 : ℝ) ^ 2 * (2 : ℝ) ^ j by ring,
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul zero_le_two, Nat.cast_ofNat,
            ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two]
        have h3 : (2 : ℝ) ^ ((j : ℝ) * α) ≤ ((2 : ℝ) ^ θ) ^ m * q₁ ^ (m - j) := by
          dsimp only [q₁]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ θ) m, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-θ)) (m - j), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_add two_pos, Nat.cast_sub hjm]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          rw [show θ * (m : ℝ) + -θ * ((m : ℝ) - j) = (j : ℝ) * θ by ring]
          exact mul_le_mul_of_nonneg_left hθ_gt_α.le (Nat.cast_nonneg j)
        rw [hbase, mul_assoc]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      calc ∑ j ∈ Finset.range m, ((2 : ℝ) ^ (j + 1) * 2) ^ α
        _ ≤ (2 : ℝ) ^ (2 * α) * ((2 : ℝ) ^ θ) ^ m * ∑ j ∈ Finset.range m, q₁ ^ (m - j) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ (2 : ℝ) ^ (2 * α) * ((2 : ℝ) ^ θ) ^ m * (1 - q₁)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hbij : ∑ j ∈ Finset.range m, q₁ ^ (m - j) = ∑ i ∈ Finset.Icc 1 m, q₁ ^ i :=
              Finset.sum_bij (fun j _ ↦ m - j)
                (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt (Finset.mem_range.mp hj),
                  Nat.sub_le m j⟩)
                (fun _ hj₁ _ hj₂ _ ↦ by
                  have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
                (fun i hi ↦ ⟨m - i, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
                  by have := Finset.mem_Icc.mp hi; omega⟩) (fun _ _ ↦ rfl)
            have hgeom : ∑ j ∈ Finset.range m, q₁ ^ (m - j) ≤
                ∑ i ∈ Finset.range (m + 1), q₁ ^ i := by
              rw [hbij]
              exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_range.mpr
                (by linarith [(Finset.mem_Icc.mp hi).2])) (fun _ _ _ ↦ by positivity)
            refine hgeom.trans ?_
            rw [geom_sum_eq hq₁_lt.ne, inv_eq_one_div,
              show (q₁ ^ (m + 1) - 1) / (q₁ - 1) = (1 - q₁ ^ (m + 1)) / (1 - q₁) by
                rw [← neg_div_neg_eq]; congr 1 <;> ring]
            exact div_le_div_of_nonneg_right
              (by linarith [pow_nonneg (Real.rpow_nonneg zero_le_two (-θ)) (m + 1)]) h1q₁.le
        _ = ((2 : ℝ) ^ (2 * α) / (1 - q₁)) * ((2 : ℝ) ^ θ) ^ m := by ring
    calc |cm|
      _ ≤ 2 ^ (finrank ℝ E) * (M / Real.sqrt vB) *
            (((2 : ℝ) ^ (2 * α) / (1 - q₁)) * ((2 : ℝ) ^ θ) ^ m) :=
          htele.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hh_sem (Real.sqrt_nonneg _)) (by positivity))
            hsum (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
      _ = C_tele * M * ((2 : ℝ) ^ θ) ^ m := by dsimp [C_tele]; ring
  -- Bound `∫_{y ∉ B(0, 2 R)} ‖y‖^{-(n + 1)} dy ≤ K_ext * R^{-1}` and integrability on
  -- `(ball 0 (2R))ᶜ`.
  have hwt_int : IntegrableOn (fun y : E ↦ ‖y‖ ^ (-(n + 1))) (ball (0 : E) (2 * R))ᶜ volume ∧
      ∫ y in (ball (0 : E) (2 * R))ᶜ, ‖y‖ ^ (-(n + 1)) ≤ K_ext * R ^ (-1 : ℝ) := by
    have hjp : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1))) volume := by
      simpa only [add_comm] using integrable_norm_add_rpow_neg (E := E) one_pos
    have hwt_dom : IntegrableOn (fun y : E ↦ ‖y‖ ^ (-(n + 1))) (ball (0 : E) (2 * R))ᶜ volume := by
      set c_dom : ℝ := ((1 + 2 * R) / (2 * R)) ^ (n + 1)
      refine (hjp.integrableOn.const_mul c_dom).mono'
        (continuous_norm.aestronglyMeasurable.aemeasurable.pow_const
          (-(n + 1))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
      have hy_ge : 2 * R ≤ ‖y‖ := by simpa [mem_ball_zero_iff] using hy
      have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hy_ge
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
      have hlin : 1 + ‖y‖ ≤ (1 + 2 * R) / (2 * R) * ‖y‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [hR_pos]
      have hsub_le : (1 + ‖y‖) / ((1 + 2 * R) / (2 * R)) ≤ ‖y‖ :=
        (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hlin)
      have hrp := Real.rpow_le_rpow_of_nonpos
        (div_pos (by linarith [norm_nonneg y] : (0 : ℝ) < 1 + ‖y‖)
          (by positivity : 0 < (1 + 2 * R) / (2 * R)))
        hsub_le
        (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)] : -(n + 1) ≤ 0)
      refine hrp.trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
    refine ⟨hwt_dom, ?_⟩
    -- Annular decomposition `(ball 0 (2R))ᶜ ⊆ ⋃ j, ball 0 (2^{j+2} R) \ ball 0 (2^{j+1} R)`.
    set A : ℕ → Set E := fun j ↦
      ball (0 : E) ((2 : ℝ) ^ (j + 2) * R) \ ball (0 : E) ((2 : ℝ) ^ (j + 1) * R)
    have hcover : (ball (0 : E) (2 * R))ᶜ ⊆ ⋃ j : ℕ, A j := fun y hy ↦ by
      have hge : 2 * R ≤ ‖y‖ := by simpa [mem_ball_zero_iff] using hy
      obtain ⟨k, hk⟩ := exists_nat_gt (‖y‖ / (2 * R))
      have hex : ∃ j : ℕ, ‖y‖ < (2 : ℝ) ^ (j + 2) * R := by
        refine ⟨k, ?_⟩
        have h1 : ‖y‖ < (k : ℝ) * (2 * R) := (div_lt_iff₀ (by positivity)).mp hk
        have h2 : (k : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          exact_mod_cast le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
            (Nat.pow_le_pow_right two_pos (Nat.le_succ k))
        linarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * R),
          show (2 : ℝ) ^ (k + 1) * (2 * R) = (2 : ℝ) ^ (k + 2) * R by ring]
      let j := Nat.find hex
      have hj : ‖y‖ < (2 : ℝ) ^ (j + 2) * R := Nat.find_spec hex
      have hj_low : (2 : ℝ) ^ (j + 1) * R ≤ ‖y‖ := by
        cases hj_eq : j with
        | zero => simpa using hge
        | succ l =>
          simpa [Nat.succ_eq_add_one] using le_of_not_gt (Nat.find_min hex (m := l) (by omega))
      exact mem_iUnion.mpr ⟨j, by simpa [A, mem_ball_zero_iff] using ⟨hj, hj_low⟩⟩
    have hann (j : ℕ) : ∫⁻ y in A j, ENNReal.ofReal (‖y‖ ^ (-(n + 1))) ≤
        ENNReal.ofReal (vB * (2 : ℝ) ^ (n - 1) * R ^ (-1 : ℝ) * ((2 : ℝ) ^ (-1 : ℝ)) ^ j) := by
      set Rj : ℝ := (2 : ℝ) ^ (j + 2) * R
      have hRj : 0 < Rj := by positivity
      have hlow : ∀ y ∈ A j, ‖y‖ ^ (-(n + 1)) ≤ ((2 : ℝ) ^ (j + 1) * R) ^ (-(n + 1)) :=
        fun y hy ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
          (by simpa [A, mem_ball_zero_iff] using hy.2)
          (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
      have hvolRj : volume (ball (0 : E) Rj) = ENNReal.ofReal (vB * Rj ^ n) := by
        rw [Measure.addHaar_ball_of_pos volume 0 hRj, ← ofReal_measureReal,
          ← ENNReal.ofReal_mul (by positivity), mul_comm, Real.rpow_natCast]
      calc ∫⁻ y in A j, ENNReal.ofReal (‖y‖ ^ (-(n + 1)))
        _ ≤ ∫⁻ _ in A j, ENNReal.ofReal (((2 : ℝ) ^ (j + 1) * R) ^ (-(n + 1))) :=
            setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦
              ENNReal.ofReal_le_ofReal (hlow y hy)
        _ ≤ ∫⁻ _ in ball (0 : E) Rj, ENNReal.ofReal (((2 : ℝ) ^ (j + 1) * R) ^ (-(n + 1))) :=
            lintegral_mono_set sdiff_subset
        _ = ENNReal.ofReal (((2 : ℝ) ^ (j + 1) * R) ^ (-(n + 1)) * (vB * Rj ^ n)) := by
            rw [setLIntegral_const, hvolRj, ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal
              (vB * (2 : ℝ) ^ (n - 1) * R ^ (-1 : ℝ) * ((2 : ℝ) ^ (-1 : ℝ)) ^ j) := by
            congr 1
            dsimp only [Rj]
            rw [Real.mul_rpow (by positivity) hR_pos.le, Real.mul_rpow (by positivity) hR_pos.le,
              ← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul zero_le_two,
              ← Real.rpow_natCast (2 : ℝ) (j + 2), ← Real.rpow_mul zero_le_two,
              ← Real.rpow_natCast ((2 : ℝ) ^ (-1 : ℝ)) j, ← Real.rpow_mul zero_le_two]
            have hR_comb : R ^ (-(n + 1)) * R ^ n = R ^ (-1 : ℝ) := by
              rw [← Real.rpow_add hR_pos]; congr 1; ring
            have h2_comb :
                (2 : ℝ) ^ ((↑(j + 1) : ℝ) * -(n + 1)) * (2 : ℝ) ^ ((↑(j + 2) : ℝ) * n) =
                  (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-1 * (j : ℝ)) := by
              rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
            calc (2 : ℝ) ^ ((↑(j + 1) : ℝ) * -(n + 1)) * R ^ (-(n + 1)) *
                  (vB * ((2 : ℝ) ^ ((↑(j + 2) : ℝ) * n) * R ^ n))
              _ = vB *
                    ((2 : ℝ) ^ ((↑(j + 1) : ℝ) * -(n + 1)) * (2 : ℝ) ^ ((↑(j + 2) : ℝ) * n)) *
                    (R ^ (-(n + 1)) * R ^ n) := by ring
              _ = _ := by rw [h2_comb, hR_comb]; ring
    have htsum : Summable (fun j : ℕ ↦
        vB * (2 : ℝ) ^ (n - 1) * R ^ (-1 : ℝ) * ((2 : ℝ) ^ (-1 : ℝ)) ^ j) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    have hlint : ∫⁻ y in (ball (0 : E) (2 * R))ᶜ, ENNReal.ofReal (‖y‖ ^ (-(n + 1))) ≤
        ENNReal.ofReal (K_ext * R ^ (-1 : ℝ)) := by
      calc ∫⁻ y in (ball (0 : E) (2 * R))ᶜ, ENNReal.ofReal (‖y‖ ^ (-(n + 1)))
        _ ≤ ∫⁻ y in ⋃ j : ℕ, A j, ENNReal.ofReal (‖y‖ ^ (-(n + 1))) := lintegral_mono_set hcover
        _ ≤ ∑' j : ℕ, ∫⁻ y in A j, ENNReal.ofReal (‖y‖ ^ (-(n + 1))) := lintegral_iUnion_le _ _
        _ ≤ ∑' j : ℕ, ENNReal.ofReal
              (vB * (2 : ℝ) ^ (n - 1) * R ^ (-1 : ℝ) * ((2 : ℝ) ^ (-1 : ℝ)) ^ j) :=
            tsum_le_tsum hann
        _ = ENNReal.ofReal (K_ext * R ^ (-1 : ℝ)) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) htsum, tsum_mul_left,
              tsum_geometric_of_lt_one (by positivity) (by norm_num)]
            dsimp [K_ext]; ring_nf
    rw [← ofReal_integral_eq_lintegral_ofReal hwt_dom
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint
  -- Combine `|h y| ≤ |h y - cm| + |cm|` on `(ball 0 (2 R))ᶜ`.
  have htail_h : IntegrableOn (fun y : E ↦ ‖y‖ ^ (-(n + 1)) * |h y|)
      (ball (0 : E) (2 * R))ᶜ volume := by
    have hh_tail := integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα hh_camp
    set c_dom : ℝ := ((1 + 2 * R) / (2 * R)) ^ (n + 1)
    refine (hh_tail.integrableOn.const_mul c_dom).mono'
      ((continuous_norm.aestronglyMeasurable.aemeasurable.pow_const
        (-(n + 1))).aestronglyMeasurable.mul
        (continuous_abs.comp_aestronglyMeasurable hh_camp.1.aestronglyMeasurable).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hy_ge : 2 * R ≤ ‖y‖ := by simpa [mem_ball_zero_iff] using hy
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hy_ge
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy_pos.le _) (abs_nonneg _))]
    have hrp : ‖y‖ ^ (-(n + 1)) ≤ c_dom * (1 + ‖y‖) ^ (-(n + 1)) := by
      have hlin : 1 + ‖y‖ ≤ (1 + 2 * R) / (2 * R) * ‖y‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith [hR_pos]
      have hsub_le : (1 + ‖y‖) / ((1 + 2 * R) / (2 * R)) ≤ ‖y‖ :=
        (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hlin)
      refine (Real.rpow_le_rpow_of_nonpos
        (div_pos (by linarith [norm_nonneg y] : (0 : ℝ) < 1 + ‖y‖)
          (by positivity : 0 < (1 + 2 * R) / (2 * R)))
        hsub_le
        (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
    exact (mul_le_mul_of_nonneg_right hrp (abs_nonneg _)).trans_eq (by ring)
  have htail_sub : IntegrableOn (fun y : E ↦ ‖y‖ ^ (-(n + 1)) * |h y - cm|)
      (ball (0 : E) (2 * R))ᶜ volume := by
    refine (htail_h.add (hwt_int.1.mul_const |cm|)).mono'
      ((continuous_norm.aestronglyMeasurable.aemeasurable.pow_const
        (-(n + 1))).aestronglyMeasurable.mul
        (continuous_abs.comp_aestronglyMeasurable
          (hh_camp.1.aestronglyMeasurable.sub aestronglyMeasurable_const)).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg y) _) (abs_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (abs_sub _ _)
      (Real.rpow_nonneg (norm_nonneg y) _)).trans_eq (by dsimp [Pi.add_apply]; ring)
  rw [← h2R_eq]
  have hdt_m := hdt hh_camp (0 : E) hR_pos
  simp only [sub_zero] at hdt_m
  have hdt_m' : ∫ y in (ball (0 : E) (2 * R))ᶜ, ‖y‖ ^ (-(n + 1)) * |h y - cm| ≤
      C_dt * M * q ^ m := by
    have hpow_le : R ^ (α - 1) ≤ q ^ m := by
      dsimp only [R, q]
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (θ - 1)) m, ← Real.rpow_mul zero_le_two]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    calc ∫ y in (ball (0 : E) (2 * R))ᶜ, ‖y‖ ^ (-(n + 1)) * |h y - cm|
      _ ≤ C_dt * R ^ (α - 1) * (squareCampanatoSeminorm α h).toReal := hdt_m
      _ ≤ C_dt * q ^ m * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hC_dt.le) hh_sem
            ENNReal.toReal_nonneg (by positivity)
      _ = C_dt * M * q ^ m := by ring
  have hcm_int_le : (∫ y in (ball (0 : E) (2 * R))ᶜ, ‖y‖ ^ (-(n + 1))) * |cm| ≤
      K_ext * C_tele * M * q ^ m := by
    have hq_eq : R ^ (-1 : ℝ) * ((2 : ℝ) ^ θ) ^ m = q ^ m := by
      dsimp only [R, q]
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ θ) m, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (θ - 1)) m, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add two_pos]
      congr 1; ring
    calc (∫ y in (ball (0 : E) (2 * R))ᶜ, ‖y‖ ^ (-(n + 1))) * |cm|
      _ ≤ (K_ext * R ^ (-1 : ℝ)) * (C_tele * M * ((2 : ℝ) ^ θ) ^ m) :=
          mul_le_mul hwt_int.2 hcm_bd (abs_nonneg _) (by positivity)
      _ = K_ext * C_tele * M * (R ^ (-1 : ℝ) * ((2 : ℝ) ^ θ) ^ m) := by ring
      _ = K_ext * C_tele * M * q ^ m := by rw [hq_eq]
  calc ∫ y in (ball (0 : E) (2 * R))ᶜ, ‖y‖ ^ (-(n + 1)) * |h y|
    _ ≤ ∫ y in (ball (0 : E) (2 * R))ᶜ,
          (‖y‖ ^ (-(n + 1)) * |h y - cm| + ‖y‖ ^ (-(n + 1)) * |cm|) := by
        refine integral_mono htail_h (htail_sub.add (hwt_int.1.mul_const |cm|)) fun y ↦ ?_
        have htri : |h y| ≤ |h y - cm| + |cm| := by
          simpa only [sub_add_cancel] using abs_add_le (h y - cm) cm
        exact (mul_le_mul_of_nonneg_left htri
          (Real.rpow_nonneg (norm_nonneg y) _)).trans_eq (mul_add _ _ _)
    _ = (∫ y in (ball (0 : E) (2 * R))ᶜ, ‖y‖ ^ (-(n + 1)) * |h y - cm|) +
          (∫ y in (ball (0 : E) (2 * R))ᶜ, ‖y‖ ^ (-(n + 1))) * |cm| := by
        rw [integral_add htail_sub (hwt_int.1.mul_const |cm|), integral_mul_const]
    _ ≤ C_dt * M * q ^ m + K_ext * C_tele * M * q ^ m := add_le_add hdt_m' hcm_int_le
    _ = (C_dt + K_ext * C_tele) * M * q ^ m := by ring

/-- **Diagonal weak-`L²` extraction on dyadic balls**: given any sequence `h : ℕ → E → ℝ` of locally
`L²` functions in `ℒ_{2, n + 2α}(E)` with `(squareCampanatoSeminorm α (h k)).toReal ≤ M` and
`⨍_{B(0, 2)} (h k) = 0`, there exist a strictly monotone `σ : ℕ → ℕ` and a function `f₀ : E → ℝ`
such that `f₀` is locally `L²`, `MemSquareCampanato α f₀`,
`squareCampanatoSeminorm α f₀ ≤ ENNReal.ofReal M`, and for every `m : ℕ` and every bounded
measurable `φ : E → ℝ` on `B_m := B(0, 2^{m + 1})`,
`∫ y in B_m, h (σ l) y * φ y → ∫ y in B_m, f₀ y * φ y` as `l → ∞`. -/
private lemma exists_diagonal_weak_limit_campanato [Nontrivial E] {α M : ℝ} (hM : 0 ≤ M)
    {h : ℕ → E → ℝ}
    (hh_loc2 : ∀ (k : ℕ) (x₀ : E) {R : ℝ}, 0 < R → MemLp (h k) 2 (volume.restrict (ball x₀ R)))
    (hh_camp : ∀ k : ℕ, MemSquareCampanato α (h k))
    (hh_sem : ∀ k : ℕ, (squareCampanatoSeminorm α (h k)).toReal ≤ M)
    (hh_avg0 : ∀ k : ℕ, ⨍ z in ball (0 : E) 2, h k z = 0) :
    ∃ (σ : ℕ → ℕ) (f₀ : E → ℝ), StrictMono σ ∧ MemSquareCampanato α f₀ ∧
      squareCampanatoSeminorm α f₀ ≤ ENNReal.ofReal M ∧
      (∀ m : ℕ, MemLp f₀ 2 (volume.restrict (ball (0 : E) ((2 : ℝ) ^ (m + 1))))) ∧
      ∀ (m : ℕ) {φ : E → ℝ}, MemLp φ 2 (volume.restrict (ball (0 : E) ((2 : ℝ) ^ (m + 1)))) →
        Tendsto (fun l : ℕ ↦ ∫ y in ball (0 : E) ((2 : ℝ) ^ (m + 1)), h (σ l) y * φ y)
          atTop (𝓝 (∫ y in ball (0 : E) ((2 : ℝ) ^ (m + 1)), f₀ y * φ y)) := by
  set B : ℕ → Set E := fun m ↦ ball (0 : E) ((2 : ℝ) ^ (m + 1))
  let X (m : ℕ) := Lp ℝ 2 (volume.restrict (B m))
  have hlp (m k : ℕ) : MemLp (h k) 2 (volume.restrict (B m)) :=
    hh_loc2 k 0 (by positivity)
  let seq (m k : ℕ) : X m := (hlp m k).toLp (h k)
  -- Uniform closed-ball bound in `X m` for each `m : ℕ`.
  have hbd_m (m : ℕ) : ∃ R_m : ℝ, ∀ k : ℕ, seq m k ∈ closedBall (0 : X m) R_m := by
    obtain ⟨R_m, _, hR⟩ := norm_toLp_ball_two_pow_le_of_zero_avg (E := E) (α := α) hM m
    exact ⟨R_m, fun k ↦ by
      rw [mem_closedBall_zero_iff]
      exact hR (hlp m k) (hh_camp k) (hh_sem k) (hh_avg0 k)⟩
  choose R_ball hR_ball using hbd_m
  -- Weak sequential compactness of `closedBall (0 : X m) (R_ball m)`.
  have hsubseq_m (m : ℕ) (τ : ℕ → ℕ) :
      ∃ (Gm : X m) (ψ : ℕ → ℕ), StrictMono ψ ∧
        Tendsto (fun l ↦ toWeakSpace ℝ (X m) (seq m (τ (ψ l))))
          atTop (𝓝 (toWeakSpace ℝ (X m) Gm)) := by
    have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X m)) :=
      Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := ℝ) (p := 2) (μ := volume.restrict (B m))
        (by norm_num) (by norm_num)
    have hK : IsCompact (toWeakSpace ℝ (X m) '' closedBall (0 : X m) (R_ball m)) :=
      TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 (R_ball m)
    obtain ⟨w, ⟨Gm, _, rfl⟩, ψ, hψ, hlim⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK
      (x := fun k ↦ toWeakSpace ℝ (X m) (seq m (τ k)))
      (fun k ↦ mem_image_of_mem _ (hR_ball m (τ k)))
    exact ⟨Gm, ψ, hψ, hlim⟩
  -- Inductive tower of nested subsequences `φ_m` and weak limits `G_m : X m`.
  let step : ∀ m : ℕ, {φ : ℕ → ℕ // StrictMono φ} × X m :=
    Nat.rec
      (let h0 := hsubseq_m 0 id
       (⟨Classical.choose (Classical.choose_spec h0),
         (Classical.choose_spec (Classical.choose_spec h0)).1⟩,
        Classical.choose h0))
      (fun m prev ↦
        let hm := hsubseq_m (m + 1) prev.1.1
        let ψ := Classical.choose (Classical.choose_spec hm)
        let hψ := (Classical.choose_spec (Classical.choose_spec hm)).1
        (⟨prev.1.1 ∘ ψ, prev.1.2.comp hψ⟩, Classical.choose hm))
  let φ_seq (m : ℕ) : ℕ → ℕ := (step m).1.1
  have hφ_mono (m : ℕ) : StrictMono (φ_seq m) := (step m).1.2
  let G (m : ℕ) : X m := (step m).2
  have hφ_lim (m : ℕ) :
      Tendsto (fun l ↦ toWeakSpace ℝ (X m) (seq m (φ_seq m l)))
        atTop (𝓝 (toWeakSpace ℝ (X m) (G m))) := by
    cases m with
    | zero =>
      exact (Classical.choose_spec (Classical.choose_spec (hsubseq_m 0 id))).2
    | succ m =>
      exact (Classical.choose_spec (Classical.choose_spec (hsubseq_m (m + 1) (φ_seq m)))).2
  have hφ_succ_sub (m : ℕ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ φ_seq (m + 1) = φ_seq m ∘ ψ := by
    refine ⟨Classical.choose (Classical.choose_spec (hsubseq_m (m + 1) (φ_seq m))),
      (Classical.choose_spec (Classical.choose_spec (hsubseq_m (m + 1) (φ_seq m)))).1, rfl⟩
  -- For `a ≤ b`, `φ_seq b` is a subsequence of `φ_seq a`.
  have hφ_le_sub {a b : ℕ} (hab : a ≤ b) :
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ φ_seq b = φ_seq a ∘ τ := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨τ₁, hτ₁, heq₁⟩ := ih (Nat.le_add_right a d)
      obtain ⟨ψ, hψ, heq₂⟩ := hφ_succ_sub (a + d)
      exact ⟨τ₁ ∘ ψ, hτ₁.comp hψ, by rw [Nat.add_succ, heq₂, heq₁, Function.comp_assoc]⟩
  -- Diagonal subsequence `σ l := φ_seq l l`.
  let σ : ℕ → ℕ := fun l ↦ φ_seq l l
  have hσ_mono : StrictMono σ := by
    refine strictMono_nat_of_lt_succ fun l ↦ ?_
    obtain ⟨ψ, hψ, heq⟩ := hφ_succ_sub l
    change φ_seq l l < φ_seq (l + 1) (l + 1)
    rw [heq, Function.comp_apply]
    exact hφ_mono l (lt_of_lt_of_le (Nat.lt_succ_self l) (hψ.id_le (l + 1)))
  -- Along `σ`, `seq m (σ l) → G m` weakly in `X m` for every `m : ℕ`.
  have hσ_lim (m : ℕ) :
      Tendsto (fun l ↦ toWeakSpace ℝ (X m) (seq m (σ l)))
        atTop (𝓝 (toWeakSpace ℝ (X m) (G m))) := by
    choose τ hτ_mono hτ_eq using fun k : ℕ ↦ hφ_le_sub (Nat.le_add_left m k)
    let ρ : ℕ → ℕ := fun k ↦ τ k (k + m)
    have hρ_mono : StrictMono ρ := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      -- Compare `φ_seq m (ρ k) = σ (k + m) < σ (k + 1 + m) = φ_seq m (ρ (k + 1))`!
      have heq1 : φ_seq m (ρ k) = σ (k + m) := by
        dsimp only [ρ, σ]
        exact (congrFun (hτ_eq k) (k + m)).symm
      have heq2 : φ_seq m (ρ (k + 1)) = σ (k + 1 + m) := by
        dsimp only [ρ, σ]
        exact (congrFun (hτ_eq (k + 1)) (k + 1 + m)).symm
      have hlt_σ : φ_seq m (ρ k) < φ_seq m (ρ (k + 1)) := by
        rw [heq1, heq2]
        exact hσ_mono (by omega)
      exact (hφ_mono m).lt_iff_lt.mp hlt_σ
    have hshift : Tendsto (fun k ↦ toWeakSpace ℝ (X m) (seq m (σ (k + m))))
        atTop (𝓝 (toWeakSpace ℝ (X m) (G m))) := by
      have hcomp := (hφ_lim m).comp hρ_mono.tendsto_atTop
      refine hcomp.congr fun k ↦ ?_
      have hk_idx : φ_seq m (ρ k) = σ (k + m) := (congrFun (hτ_eq k) (k + m)).symm
      dsimp only [Function.comp_def]
      rw [hk_idx]
    exact (tendsto_add_atTop_iff_nat m).mp hshift
  -- Extract dual pairing convergence: for every `Ψ : X m`, `⟪Ψ, seq m (σ l)⟫ → ⟪Ψ, G m⟫`.
  have hσ_inner (m : ℕ) (Ψ : X m) :
      Tendsto (fun l ↦ ⟪Ψ, seq m (σ l)⟫_ℝ) atTop (𝓝 ⟪Ψ, G m⟫_ℝ) := by
    have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hσ_lim m))
      (innerSL ℝ Ψ)
    simpa only [innerSL_apply_apply] using hev
  -- Compatibility `G (m + 1) =ᵐ[volume.restrict (B m)] G m` via `L²` inner products on `B m`.
  have hG_compat_step (m : ℕ) : G (m + 1) =ᵐ[volume.restrict (B m)] G m := by
    have hsub_Bm : B m ⊆ B (m + 1) :=
      ball_subset_ball (pow_le_pow_right₀ one_le_two (Nat.le_succ (m + 1)))
    have hG_succ_lp : MemLp (G (m + 1)) 2 (volume.restrict (B m)) :=
      (Lp.memLp (G (m + 1))).mono_measure (Measure.restrict_mono hsub_Bm le_rfl)
    set Gm' : X m := hG_succ_lp.toLp (G (m + 1))
    -- Show `Gm' = G m` in `X m` by testing against `Ψ := Gm' - G m`.
    set Ψ : X m := Gm' - G m
    have hΨ_ind_lp : MemLp ((B m).indicator Ψ) 2 (volume.restrict (B (m + 1))) := by
      have h1 : MemLp ((B m).indicator Ψ) 2 volume :=
        (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (Lp.memLp Ψ)
      exact h1.restrict (B (m + 1))
    set Ψ_lift : X (m + 1) := hΨ_ind_lp.toLp ((B m).indicator Ψ)
    have hpair_eq (l : ℕ) : ⟪Ψ_lift, seq (m + 1) (σ l)⟫_ℝ = ⟪Ψ, seq m (σ l)⟫_ℝ := by
      rw [L2.inner_def, L2.inner_def]
      have h1 : ∫ y, ⟪Ψ_lift y, seq (m + 1) (σ l) y⟫_ℝ ∂volume.restrict (B (m + 1)) =
          ∫ y in B (m + 1), (B m).indicator (fun z ↦ Ψ z * h (σ l) z) y := by
        refine integral_congr_ae ?_
        filter_upwards [hΨ_ind_lp.coeFn_toLp, (hlp (m + 1) (σ l)).coeFn_toLp] with y hy1 hy2
        change seq (m + 1) (σ l) y * Ψ_lift y = (B m).indicator (fun z ↦ Ψ z * h (σ l) z) y
        rw [show seq (m + 1) (σ l) = (hlp (m + 1) (σ l)).toLp (h (σ l)) from rfl,
          show Ψ_lift = hΨ_ind_lp.toLp ((B m).indicator Ψ) from rfl, hy1, hy2]
        by_cases hyB : y ∈ B m
        · rw [indicator_of_mem hyB, indicator_of_mem hyB, mul_comm]
        · rw [indicator_of_notMem hyB, indicator_of_notMem hyB, mul_zero]
      have h2 : ∫ y, ⟪Ψ y, seq m (σ l) y⟫_ℝ ∂volume.restrict (B m) =
          ∫ y in B m, Ψ y * h (σ l) y := by
        refine integral_congr_ae ?_
        filter_upwards [(hlp m (σ l)).coeFn_toLp] with y hy
        change seq m (σ l) y * Ψ y = Ψ y * h (σ l) y
        rw [show seq m (σ l) = (hlp m (σ l)).toLp (h (σ l)) from rfl, hy, mul_comm]
      rw [h1, h2, setIntegral_indicator measurableSet_ball,
        Set.inter_eq_self_of_subset_right hsub_Bm]
    have hlim1 := hσ_inner (m + 1) Ψ_lift
    have hlim2 := hσ_inner m Ψ
    have heq_lim : ⟪Ψ_lift, G (m + 1)⟫_ℝ = ⟪Ψ, G m⟫_ℝ :=
      tendsto_nhds_unique hlim1 (hlim2.congr fun l ↦ (hpair_eq l).symm)
    have hlift_G : ⟪Ψ_lift, G (m + 1)⟫_ℝ = ⟪Ψ, Gm'⟫_ℝ := by
      rw [L2.inner_def, L2.inner_def]
      have h1 : ∫ y, ⟪Ψ_lift y, G (m + 1) y⟫_ℝ ∂volume.restrict (B (m + 1)) =
          ∫ y in B (m + 1), (B m).indicator (fun z ↦ Ψ z * G (m + 1) z) y := by
        refine integral_congr_ae ?_
        filter_upwards [hΨ_ind_lp.coeFn_toLp] with y hy
        change G (m + 1) y * Ψ_lift y = (B m).indicator (fun z ↦ Ψ z * G (m + 1) z) y
        rw [show Ψ_lift = hΨ_ind_lp.toLp ((B m).indicator Ψ) from rfl, hy]
        by_cases hyB : y ∈ B m
        · rw [indicator_of_mem hyB, indicator_of_mem hyB, mul_comm]
        · rw [indicator_of_notMem hyB, indicator_of_notMem hyB, mul_zero]
      have h2 : ∫ y, ⟪Ψ y, Gm' y⟫_ℝ ∂volume.restrict (B m) =
          ∫ y in B m, Ψ y * G (m + 1) y := by
        refine integral_congr_ae ?_
        filter_upwards [hG_succ_lp.coeFn_toLp] with y hy
        change Gm' y * Ψ y = Ψ y * G (m + 1) y
        rw [show Gm' = hG_succ_lp.toLp (G (m + 1)) from rfl, hy, mul_comm]
      rw [h1, h2, setIntegral_indicator measurableSet_ball,
        Set.inter_eq_self_of_subset_right hsub_Bm]
    rw [hlift_G] at heq_lim
    have hΨ0 : ⟪Ψ, Ψ⟫_ℝ = 0 := by
      dsimp only [Ψ]
      rw [inner_sub_right, heq_lim, sub_self]
    have hGm'_eq : Gm' = G m := sub_eq_zero.mp (inner_self_eq_zero.mp hΨ0)
    exact hG_succ_lp.coeFn_toLp.symm.trans (by rw [← hGm'_eq])
  have hG_compat {a b : ℕ} (hab : a ≤ b) : G b =ᵐ[volume.restrict (B a)] G a := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => rfl
    | succ d ih =>
      have hsub_a : B a ⊆ B (a + d) :=
        ball_subset_ball (pow_le_pow_right₀ one_le_two (by omega))
      have h1 : G (a + d + 1) =ᵐ[volume.restrict (B a)] G (a + d) :=
        ae_mono (Measure.restrict_mono hsub_a le_rfl) (hG_compat_step (a + d))
      exact h1.trans (ih (Nat.le_add_right a d))
  -- Glue `(G m)` into a single global function `f₀ : E → ℝ`.
  classical
  have hex_B (x : E) : ∃ m : ℕ, x ∈ B m := by
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right two_pos (Nat.le_succ k))
    exact ⟨k, mem_ball_zero_iff.mpr (hk.trans_le hk_le)⟩
  let f₀ : E → ℝ := fun x ↦ G (Nat.find (hex_B x)) x
  -- Show `f₀ =ᵐ[volume.restrict (B m)] G m` for every `m : ℕ`!
  have hf₀_ae (m : ℕ) : f₀ =ᵐ[volume.restrict (B m)] G m := by
    have hbad_null : ∀ j ≤ m,
        volume ({x ∈ B j | G m x ≠ G j x}) = 0 := fun j hjm ↦ by
      have hae := hG_compat hjm
      rw [EventuallyEq, ae_restrict_iff' measurableSet_ball] at hae
      exact measure_mono_null (fun x hx ↦ fun h ↦ hx.2 (h hx.1)) hae
    have hunion_null : volume (⋃ j ∈ Finset.range (m + 1), {x ∈ B j | G m x ≠ G j x}) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le _ _).trans_eq
        (Finset.sum_eq_zero fun j hj ↦ hbad_null j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
    rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
    refine measure_mono_null (fun x hx ↦ ?_) hunion_null
    rw [mem_compl_iff, mem_ofPred_eq, not_imp] at hx
    rcases hx with ⟨hmem_Bm, hne⟩
    let j := Nat.find (hex_B x)
    have hj_le : j ≤ m := Nat.find_min' (hex_B x) hmem_Bm
    have hj_mem : x ∈ B j := Nat.find_spec (hex_B x)
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le),
      ⟨hj_mem, fun heq ↦ hne heq.symm⟩⟩
  have hf₀_lp (m : ℕ) : MemLp f₀ 2 (volume.restrict (B m)) :=
    (Lp.memLp (G m)).ae_eq (hf₀_ae m).symm
  -- Weak `L²(B m)` integral convergence for every `φ ∈ L²(B m)`.
  have hf₀_weak (m : ℕ) {φ : E → ℝ} (hφ : MemLp φ 2 (volume.restrict (B m))) :
      Tendsto (fun l : ℕ ↦ ∫ y in B m, h (σ l) y * φ y)
        atTop (𝓝 (∫ y in B m, f₀ y * φ y)) := by
    have hlim := hσ_inner m (hφ.toLp φ)
    have h1 (l : ℕ) : ⟪hφ.toLp φ, seq m (σ l)⟫_ℝ = ∫ y in B m, h (σ l) y * φ y := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφ.coeFn_toLp, (hlp m (σ l)).coeFn_toLp] with y hy1 hy2
      change seq m (σ l) y * (hφ.toLp φ) y = h (σ l) y * φ y
      rw [show seq m (σ l) = (hlp m (σ l)).toLp (h (σ l)) from rfl, hy1, hy2]
    have h2 : ⟪hφ.toLp φ, G m⟫_ℝ = ∫ y in B m, f₀ y * φ y := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφ.coeFn_toLp, hf₀_ae m] with y hy1 hy2
      change G m y * (hφ.toLp φ) y = f₀ y * φ y
      rw [hy1, hy2]
    simpa only [h1, h2] using hlim
  -- Local integrability of `f₀` and Campanato seminorm bound `squareCampanatoSeminorm α f₀ ≤ M`.
  have hf₀_loc : LocallyIntegrable f₀ volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hsub⟩ := hK.isBounded.subset_ball (0 : E)
    obtain ⟨m, hm⟩ := exists_nat_gt R
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right two_pos (Nat.le_succ m))
    have hsub_Bm : K ⊆ B m := hsub.trans (ball_subset_ball (hm.le.trans hm_le))
    have : Fact ((volume : Measure E) (B m) < ⊤) := ⟨measure_ball_lt_top⟩
    have hint_Bm : IntegrableOn f₀ (B m) volume := (hf₀_lp m).integrable one_le_two
    exact hint_Bm.mono_set hsub_Bm
  have hf₀_sem : squareCampanatoSeminorm α f₀ ≤ ENNReal.ofReal M := by
    set n : ℝ := (finrank ℝ E : ℝ)
    suffices hsq : squareCampanatoSeminorm α f₀ ^ 2 ≤ ENNReal.ofReal (M ^ 2) by
      have hr := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
      have hpow_half (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
          show (2 : ℝ) * (1 / 2) = 1 by ring, ENNReal.rpow_one]
      rwa [hpow_half, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hM] at hr
    rw [squareCampanatoSeminorm_sq_eq_iSup_ball]
    refine iSup₂_le fun x₀ r ↦ iSup_le fun hr ↦ ?_
    set Br : Set E := ball x₀ r
    have : Fact ((volume : Measure E) Br < ⊤) := ⟨measure_ball_lt_top⟩
    -- Pick `m` with `Br ⊆ B m`.
    obtain ⟨m, hm⟩ := exists_nat_gt (‖x₀‖ + r)
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right two_pos (Nat.le_succ m))
    have hBr_sub : Br ⊆ B m := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy
      rw [mem_ball_zero_iff]
      have htri : ‖y‖ < ‖x₀‖ + r := by linarith [norm_sub_norm_le y x₀]
      exact (htri.trans hm).trans_le hm_le
    have hf₀_Br : MemLp f₀ 2 (volume.restrict Br) :=
      (hf₀_lp m).mono_measure (Measure.restrict_mono hBr_sub le_rfl)
    set cf : ℝ := ⨍ z in Br, f₀ z
    set ψ : E → ℝ := Br.indicator (fun z ↦ f₀ z - cf)
    have hψ_Bm : MemLp ψ 2 (volume.restrict (B m)) := by
      have h1 : MemLp ψ 2 volume :=
        (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr
          (hf₀_Br.sub (memLp_const cf))
      exact h1.restrict (B m)
    -- `∫_{Br} (h (σ l) - (h (σ l))_{Br}) * (f₀ - cf) = ∫_{B m} h (σ l) * ψ → ∫_{Br} (f₀ - cf)^2`.
    have hψ_zero : ∫ z in Br, (f₀ z - cf) = 0 := by
      have hf_int : IntegrableOn f₀ Br volume := hf₀_Br.integrable one_le_two
      rw [integral_sub hf_int (integrableOn_const measure_ball_lt_top.ne),
        setIntegral_const, smul_eq_mul]
      dsimp only [cf]
      rw [setAverage_eq, smul_eq_mul, measureReal_def, mul_inv_cancel_left₀
        (ENNReal.toReal_pos (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne).ne',
        sub_self]
    set Nf : ℝ := ∫ z in Br, (f₀ z - cf) ^ 2
    have hNf_nn : 0 ≤ Nf := integral_nonneg fun _ ↦ sq_nonneg _
    have hlim_ψ := hf₀_weak m hψ_Bm
    have hrhs_eq : ∫ y in B m, f₀ y * ψ y = Nf := by
      simp_rw [show ∀ y : E, f₀ y * ψ y = Br.indicator (fun z ↦ f₀ z * (f₀ z - cf)) y
        from fun y ↦ by
          by_cases hy : y ∈ Br
          · rw [indicator_of_mem hy]; dsimp only [ψ]; rw [indicator_of_mem hy]
          · rw [indicator_of_notMem hy]; dsimp only [ψ]; rw [indicator_of_notMem hy, mul_zero]]
      rw [setIntegral_indicator measurableSet_ball,
        show B m ∩ Br = Br from Set.inter_eq_self_of_subset_right hBr_sub]
      have hint1 : IntegrableOn (fun y ↦ f₀ y * (f₀ y - cf)) Br volume :=
        hf₀_Br.integrable_mul (hf₀_Br.sub (memLp_const cf))
      have hint2 : IntegrableOn (fun y ↦ cf * (f₀ y - cf)) Br volume :=
        ((hf₀_Br.sub (memLp_const cf)).integrable one_le_two).const_mul cf
      have hzero2 : ∫ y in Br, cf * (f₀ y - cf) = 0 := by
        rw [integral_const_mul, hψ_zero, mul_zero]
      have hsub := integral_sub hint1 hint2
      rw [hzero2, sub_zero] at hsub
      exact hsub.symm.trans (setIntegral_congr_fun measurableSet_ball fun y _ ↦ by ring)
    rw [hrhs_eq] at hlim_ψ
    have hlhs_bound (l : ℕ) :
        |∫ y in B m, h (σ l) y * ψ y| ≤ M * r ^ (n / 2 + α) * Real.sqrt Nf := by
      set ch : ℝ := ⨍ z in Br, h (σ l) z
      have hh_Br : MemLp (h (σ l)) 2 (volume.restrict Br) := hh_loc2 (σ l) x₀ hr
      have hh_sub : MemLp (fun y ↦ h (σ l) y - ch) 2 (volume.restrict Br) :=
        hh_Br.sub (memLp_const ch)
      have hf_sub : MemLp (fun y ↦ f₀ y - cf) 2 (volume.restrict Br) :=
        hf₀_Br.sub (memLp_const cf)
      have hlhs_eq : ∫ y in B m, h (σ l) y * ψ y =
          ∫ y in Br, (h (σ l) y - ch) * (f₀ y - cf) := by
        have h1 : ∫ y in B m, h (σ l) y * ψ y = ∫ y in Br, h (σ l) y * (f₀ y - cf) := by
          simp_rw [show ∀ y : E, h (σ l) y * ψ y = Br.indicator (fun z ↦ h (σ l) z * (f₀ z - cf)) y
            from fun y ↦ by
              by_cases hy : y ∈ Br
              · rw [indicator_of_mem hy]; dsimp only [ψ]; rw [indicator_of_mem hy]
              · rw [indicator_of_notMem hy]; dsimp only [ψ]; rw [indicator_of_notMem hy, mul_zero]]
          rw [setIntegral_indicator measurableSet_ball,
            Set.inter_eq_self_of_subset_right hBr_sub]
        rw [h1]
        have hint1 : IntegrableOn (fun y ↦ h (σ l) y * (f₀ y - cf)) Br volume :=
          hh_Br.integrable_mul hf_sub
        have hint2 : IntegrableOn (fun y ↦ ch * (f₀ y - cf)) Br volume :=
          (hf_sub.integrable one_le_two).const_mul ch
        have hzero2 : ∫ y in Br, ch * (f₀ y - cf) = 0 := by
          rw [integral_const_mul, hψ_zero, mul_zero]
        have hsub := integral_sub hint1 hint2
        rw [hzero2, sub_zero] at hsub
        exact hsub.symm.trans (setIntegral_congr_fun measurableSet_ball fun y _ ↦ by ring)
      rw [hlhs_eq]
      -- Cauchy–Schwarz in `L²(Br)`:
      -- `|⟪h - ch, f₀ - cf⟫_{L²(Br)}| ≤ ‖h - ch‖_{L²} * ‖f₀ - cf‖_{L²}`.
      have hcs := abs_real_inner_le_norm (hh_sub.toLp (fun y ↦ h (σ l) y - ch))
        (hf_sub.toLp (fun y ↦ f₀ y - cf))
      have hinner_eq : ⟪hh_sub.toLp (fun y ↦ h (σ l) y - ch),
          hf_sub.toLp (fun y ↦ f₀ y - cf)⟫_ℝ =
          ∫ y in Br, (h (σ l) y - ch) * (f₀ y - cf) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hh_sub.coeFn_toLp, hf_sub.coeFn_toLp] with y hy1 hy2
        change (hf_sub.toLp (fun y ↦ f₀ y - cf)) y * (hh_sub.toLp (fun y ↦ h (σ l) y - ch)) y =
          (h (σ l) y - ch) * (f₀ y - cf)
        rw [hy1, hy2, mul_comm]
      have hnorm_f : ‖hf_sub.toLp (fun y ↦ f₀ y - cf)‖ = Real.sqrt Nf := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1
        refine integral_congr_ae (hf_sub.coeFn_toLp.mono fun y hy ↦ ?_)
        change (hf_sub.toLp (fun y ↦ f₀ y - cf)) y * (hf_sub.toLp (fun y ↦ f₀ y - cf)) y =
          (f₀ y - cf) ^ 2
        rw [hy, sq]
      have hnorm_h : ‖hh_sub.toLp (fun y ↦ h (σ l) y - ch)‖ ≤ M * r ^ (n / 2 + α) := by
        have hsq_h : ∫ y in Br, (h (σ l) y - ch) ^ 2 ≤ M ^ 2 * r ^ (n + 2 * α) := by
          have hle := le_squareCampanatoSeminorm_sq_ball (α := α) (f := h (σ l)) x₀ hr
          have hlint : ∫⁻ y in Br, ‖h (σ l) y - ch‖ₑ ^ (2 : ℝ) =
              ENNReal.ofReal (∫ y in Br, (h (σ l) y - ch) ^ 2) := by
            rw [ofReal_integral_eq_lintegral_ofReal hh_sub.integrable_sq
              (.of_forall fun _ ↦ sq_nonneg _)]
            refine lintegral_congr_ae (.of_forall fun y ↦ ?_)
            dsimp only
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
              sq_abs]
          rw [hlint, ← ENNReal.ofReal_mul (by positivity)] at hle
          have hsem_sq : squareCampanatoSeminorm α (h (σ l)) ^ 2 ≤ ENNReal.ofReal (M ^ 2) := by
            have h1 : squareCampanatoSeminorm α (h (σ l)) ≤ ENNReal.ofReal M := by
              rw [← ENNReal.ofReal_toReal (hh_camp (σ l)).2.ne]
              exact ENNReal.ofReal_le_ofReal (hh_sem (σ l))
            exact (pow_le_pow_left' h1 2).trans_eq (ENNReal.ofReal_pow hM 2).symm
          have hreal := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)).mp (hle.trans hsem_sq)
          calc ∫ y in Br, (h (σ l) y - ch) ^ 2
            _ = r ^ (n + 2 * α) * (r ^ (-(n + 2 * α)) * ∫ y in Br, (h (σ l) y - ch) ^ 2) := by
                rw [← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]
            _ ≤ r ^ (n + 2 * α) * M ^ 2 :=
                mul_le_mul_of_nonneg_left hreal (Real.rpow_nonneg hr.le _)
            _ = M ^ 2 * r ^ (n + 2 * α) := mul_comm _ _
        have hnorm_sq : ‖hh_sub.toLp (fun y ↦ h (σ l) y - ch)‖ ^ 2 =
            ∫ y in Br, (h (σ l) y - ch) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (hh_sub.coeFn_toLp.mono fun y hy ↦ ?_)
          change (hh_sub.toLp (fun y ↦ h (σ l) y - ch)) y *
              (hh_sub.toLp (fun y ↦ h (σ l) y - ch)) y = (h (σ l) y - ch) ^ 2
          rw [hy, sq]
        have hrhs_sq : M ^ 2 * r ^ (n + 2 * α) = (M * r ^ (n / 2 + α)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (r ^ (n / 2 + α)) 2, ← Real.rpow_mul hr.le]
          congr 2; ring
        rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
        rw [hrhs_sq] at hsq_h
        exact (Real.sqrt_le_sqrt hsq_h).trans_eq (Real.sqrt_sq (by positivity))
      rw [hinner_eq, hnorm_f] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hnorm_h (Real.sqrt_nonneg _))
    have hNf_le : Nf ≤ M * r ^ (n / 2 + α) * Real.sqrt Nf :=
      (le_abs_self Nf).trans
        (le_of_tendsto ((continuous_abs.tendsto Nf).comp hlim_ψ)
          (.of_forall hlhs_bound))
    have hNf_sq : Nf ≤ M ^ 2 * r ^ (n + 2 * α) := by
      by_cases h0 : Real.sqrt Nf = 0
      · have hNf0 : Nf = 0 := by rw [← Real.sq_sqrt hNf_nn, h0, zero_pow two_ne_zero]
        rw [hNf0]; positivity
      · have hpos : 0 < Real.sqrt Nf := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
        have hrt : Real.sqrt Nf ≤ M * r ^ (n / 2 + α) :=
          le_of_mul_le_mul_right ((Real.mul_self_sqrt hNf_nn).trans_le hNf_le) hpos
        calc Nf = Real.sqrt Nf ^ 2 := (Real.sq_sqrt hNf_nn).symm
          _ ≤ (M * r ^ (n / 2 + α)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
          _ = M ^ 2 * r ^ (n + 2 * α) := by
              rw [mul_pow, ← Real.rpow_natCast (r ^ (n / 2 + α)) 2, ← Real.rpow_mul hr.le]
              congr 2; ring
    have hlint_f : ∫⁻ y in Br, ‖f₀ y - cf‖ₑ ^ (2 : ℝ) = ENNReal.ofReal Nf := by
      have hf_sub : MemLp (fun y ↦ f₀ y - cf) 2 (volume.restrict Br) :=
        hf₀_Br.sub (memLp_const cf)
      rw [ofReal_integral_eq_lintegral_ofReal hf_sub.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hlint_f, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc r ^ (-(n + 2 * α)) * Nf
      _ ≤ r ^ (-(n + 2 * α)) * (M ^ 2 * r ^ (n + 2 * α)) :=
          mul_le_mul_of_nonneg_left hNf_sq (Real.rpow_nonneg hr.le _)
      _ = M ^ 2 * (r ^ (-(n + 2 * α)) * r ^ (n + 2 * α)) := by ring
      _ = M ^ 2 := by rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]
  exact ⟨σ, f₀, hσ_mono, ⟨hf₀_loc, hf₀_sem.trans_lt ENNReal.ofReal_lt_top⟩,
    hf₀_sem, hf₀_lp, fun m {φ} hφ ↦ hf₀_weak m hφ⟩

/-- **Unconditional Converse of Theorem 1 (`\label{thm:uhc-harmonic-trace}`(i))**:
for `[Nontrivial E]`, `α ∈ (-1, 1)`, and any `u` with `MemHarmonicCarleson α u`, there exists a
boundary trace `f : E → ℝ` in `ℒ_{2, n + 2α}(E)` such that
`squareCampanatoSeminorm α f ≤ ENNReal.ofReal C * harmonicCarlesonSeminorm α u` (with `C > 0`
depending only on `E` and `α`) and `u x t = poissonExtension f x t` for all `x : E` and `t > 0`. -/
theorem exists_memSquareCampanato_poissonExtension_eq_of_memHarmonicCarleson [Nontrivial E]
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ → ℝ}, MemHarmonicCarleson α u →
      ∃ f : E → ℝ, MemSquareCampanato α f ∧
        squareCampanatoSeminorm α f ≤ ENNReal.ofReal C * harmonicCarlesonSeminorm α u ∧
        ∀ (x : E) {t : ℝ}, 0 < t → u x t = poissonExtension f x t := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set V1 : ℝ := volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)
  set C_sh : ℝ := Real.sqrt (max ((2 : ℝ) ^ (2 * α + n))
    (volume.real (ball (0 : E) 1) / 2 * ((2 : ℝ) ^ (2 * n + 2 * α + 2) / V1)))
  have hC_sh_nn : 0 ≤ C_sh := Real.sqrt_nonneg _
  obtain ⟨C_rev, hC_rev, hrev⟩ :=
    squareCampanatoSeminorm_le_harmonicCarlesonSeminorm_poissonExtension (E := E) hα_gt hα_lt
  set C_tot : ℝ := C_rev * (C_sh + 1)
  have hC_tot : 0 < C_tot := by positivity
  refine ⟨C_tot, hC_tot, fun {u} hu ↦ ?_⟩
  -- Define normalized horizontal slices `h_k(x) := u(x, (k + 1)⁻¹) - ⨍_{B(0, 2)} u(·, (k + 1)⁻¹)`.
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hε_pos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  let fk : ℕ → E → ℝ := fun k x ↦ u x (ε k)
  let ck : ℕ → ℝ := fun k ↦ ⨍ z in ball (0 : E) 2, fk k z
  let hk : ℕ → E → ℝ := fun k x ↦ fk k x - ck k
  have hfk_cont (k : ℕ) : Continuous (fk k) :=
    hu.1.continuousOn.comp_continuous
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)) fun _ ↦ hε_pos k
  have hhk_cont (k : ℕ) : Continuous (hk k) := (hfk_cont k).sub continuous_const
  have hhk_loc2 (k : ℕ) (x₀ : E) (R : ℝ) :
      MemLp (hk k) 2 (volume.restrict (ball x₀ R)) := by
    have : Fact ((volume : Measure E) (ball x₀ R) < ⊤) := ⟨measure_ball_lt_top⟩
    obtain ⟨Mb, hMb⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
      (hhk_cont k).continuousOn
    exact MemLp.of_bound
      ((hhk_cont k).continuousOn.aestronglyMeasurable measurableSet_ball) Mb
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦
        hMb x (ball_subset_closedBall hx))
  have hfk_tail (k : ℕ) : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1)) * |fk k y|) volume :=
    integrable_tail_slice_of_memHarmonicCarleson hα_lt hu (hε_pos k)
  have hhk_tail (k : ℕ) : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1)) * |hk k y|) volume := by
    have hwt : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1))) volume := by
      simpa only [add_comm] using integrable_norm_add_rpow_neg (E := E) one_pos
    refine ((hfk_tail k).add (hwt.mul_const |ck k|)).mono'
      (((continuous_const.add continuous_norm).rpow_const fun y ↦
        Or.inl (by linarith [norm_nonneg y] : (1 : ℝ) + ‖y‖ ≠ 0)).aestronglyMeasurable.mul
        (hhk_cont k).abs.aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (abs_sub _ _)
      (Real.rpow_nonneg (by positivity) _)).trans_eq (by dsimp [Pi.add_apply]; ring)
  -- Identify `poissonExtension (hk k) x t = u x (t + ε k) - ck k` and bound its `H^{α, 2}`
  -- seminorm.
  have hPhk_eq (k : ℕ) (x : E) {t : ℝ} (ht : 0 < t) :
      poissonExtension (hk k) x t = u x (t + ε k) - ck k := by
    have h1 := poissonExtension_add_const ht
      (integrable_poissonKernel_mul_of_tail (hfk_cont k).aestronglyMeasurable (hfk_tail k) x ht)
      (-ck k)
    have h2 := harmonicCarleson_shift_eq_poissonExtension hα_lt hu (hε_pos k) x ht
    simpa only [hk, fk, sub_eq_add_neg] using h1.trans (by rw [← h2])
  have hPhk_sem (k : ℕ) :
      harmonicCarlesonSeminorm α (poissonExtension (hk k)) ≤
        ENNReal.ofReal (C_sh + 1) * harmonicCarlesonSeminorm α u := by
    have hgrad_eq : ∀ (x : E) {t : ℝ}, 0 < t →
        totalGradNormSq (poissonExtension (hk k)) x t =
          totalGradNormSq (fun y s ↦ u y (s + ε k)) x t := fun x {t} ht ↦ by
      have hev : toUpperHalfSpace (poissonExtension (hk k)) =ᶠ[𝓝 (WithLp.toLp 2 (x, t))]
          fun p ↦ toUpperHalfSpace (fun y s ↦ u y (s + ε k)) p - ck k := by
        filter_upwards [(isOpen_upperHalfSpaceSet E).mem_nhds (show 0 < t from ht)] with p hp
        exact hPhk_eq k p.fst hp
      rw [totalGradNormSq_def, totalGradNormSq_def, hev.fderiv_eq, fderiv_sub_const]
    have hsq_eq : harmonicCarlesonSeminorm α (poissonExtension (hk k)) ^ 2 =
        harmonicCarlesonSeminorm α (fun y s ↦ u y (s + ε k)) ^ 2 := by
      rw [harmonicCarlesonSeminorm_sq, harmonicCarlesonSeminorm_sq]
      congr 1; ext x₀; congr 1; ext r; congr 1; ext _
      congr 1
      refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦
        setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [hgrad_eq x ht.1]
    have hpow_half (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
        show (2 : ℝ) * (1 / 2) = 1 by ring, ENNReal.rpow_one]
    have hsem_eq : harmonicCarlesonSeminorm α (poissonExtension (hk k)) =
        harmonicCarlesonSeminorm α (fun y s ↦ u y (s + ε k)) := by
      simpa only [hpow_half] using congrArg (fun a : ℝ≥0∞ ↦ a ^ (1 / 2 : ℝ)) hsq_eq
    rw [hsem_eq]
    have hC_sh_le : C_sh ≤ C_sh + 1 := le_add_of_nonneg_right zero_le_one
    exact (harmonicCarlesonSeminorm_shift_le hα_lt hu.1 (hε_pos k)).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC_sh_le) bot_le)
  have hPhk_car (k : ℕ) : MemHarmonicCarleson α (poissonExtension (hk k)) :=
    ⟨isHarmonicOnUpperHalfSpace_poissonExtension_of_tail
      (hhk_cont k).aestronglyMeasurable (hhk_tail k),
     (hPhk_sem k).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2)⟩
  -- Uniform Campanato bound on `hk k`.
  set M_u : ℝ := C_tot * (harmonicCarlesonSeminorm α u).toReal
  have hM_u_nn : 0 ≤ M_u := by positivity
  have hhk_sem_enn (k : ℕ) :
      squareCampanatoSeminorm α (hk k) ≤ ENNReal.ofReal M_u := by
    have h1 := (hrev (hhk_cont k).aestronglyMeasurable
      (fun x₀ {R} _ ↦ hhk_loc2 k x₀ R) (hhk_tail k) (hPhk_car k)).trans
      (mul_le_mul_of_nonneg_left (hPhk_sem k) bot_le)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC_rev.le,
      ← ENNReal.ofReal_toReal hu.2.ne, ← ENNReal.ofReal_mul (by positivity)] at h1
    exact h1
  have hhk_camp (k : ℕ) : MemSquareCampanato α (hk k) :=
    memSquareCampanato_of_memHarmonicCarleson_poissonExtension hα_gt hα_lt
      (hhk_cont k).aestronglyMeasurable (fun x₀ {R} _ ↦ hhk_loc2 k x₀ R) (hhk_tail k) (hPhk_car k)
  have hhk_sem (k : ℕ) : (squareCampanatoSeminorm α (hk k)).toReal ≤ M_u := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hhk_sem_enn k)
    rwa [ENNReal.toReal_ofReal hM_u_nn] at h1
  have hhk_avg0 (k : ℕ) : ⨍ z in ball (0 : E) 2, hk k z = 0 := by
    have hfi : IntegrableOn (fk k) (ball (0 : E) 2) volume :=
      ((hfk_cont k).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E) 2)).mono_set ball_subset_closedBall
    rw [setAverage_eq, integral_sub hfi (integrableOn_const measure_ball_lt_top.ne),
      setIntegral_const, smul_eq_mul, smul_eq_mul]
    dsimp only [ck]
    rw [setAverage_eq, smul_eq_mul, measureReal_def, mul_inv_cancel_left₀
      (ENNReal.toReal_pos (measure_ball_pos volume (0 : E) two_pos).ne' measure_ball_lt_top.ne).ne',
      sub_self, mul_zero]
  -- Extract diagonal weak-`L²` limit `f₀ ∈ ℒ_{2, n + 2α}(E)`.
  obtain ⟨σ, f₀, hσ_mono, hf₀_camp, hf₀_sem, hf₀_lp, hf₀_weak⟩ :=
    exists_diagonal_weak_limit_campanato hM_u_nn
      (fun k x₀ {R} _ ↦ hhk_loc2 k x₀ R) hhk_camp hhk_sem hhk_avg0
  -- Identify `fderiv ℝ (toUpperHalfSpace u) p` with
  -- `fderiv ℝ (toUpperHalfSpace (poissonExtension f₀)) p` at every `p ∈ upperHalfSpaceSet E`!
  have hf₀_tail := integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα_lt hf₀_camp
  have hf₀_meas : AEStronglyMeasurable f₀ volume := hf₀_camp.1.aestronglyMeasurable
  obtain ⟨C_K1, hC_K1, hK1⟩ := exists_norm_fderiv_poissonKernel_le (E := E)
  obtain ⟨C_tail, q_tail, hC_tail, hq_pos, hq_lt, htail_unif⟩ :=
    setIntegral_compl_ball_two_pow_le_of_zero_avg (E := E) hα_lt
  set K : WithLp 2 (E × ℝ) → ℝ := toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)
  have hfderiv_eq (x : E) {t : ℝ} (ht : 0 < t) :
      fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t)) =
        fderiv ℝ (toUpperHalfSpace (poissonExtension f₀)) (WithLp.toLp 2 (x, t)) := by
    ext w
    -- Express both sides as limits / integrals against `dwK y := fderiv ℝ K (x - y, t) w`.
    set dwK : E → ℝ := fun y ↦ fderiv ℝ K (WithLp.toLp 2 (x - y, t)) w
    have hdwK_cont : Continuous dwK :=
      (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
        ((contDiffOn_poissonKernel.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
          (by simp)).comp_continuous
            ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
              ((continuous_const.sub continuous_id).prodMk continuous_const)) fun _ ↦ ht)
    have hPf₀_w : fderiv ℝ (toUpperHalfSpace (poissonExtension f₀)) (WithLp.toLp 2 (x, t)) w =
        ∫ y : E, f₀ y * dwK y := by
      rw [fderiv_poissonExtension_of_tail hf₀_meas hf₀_tail x ht]
      have hclm := (ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm
        (integrable_smul_fderiv_poissonKernel_of_tail hf₀_meas hf₀_tail x ht)
      exact hclm.symm
    have hf₀_dwK_int : Integrable (fun y : E ↦ f₀ y * dwK y) volume := by
      have hsm := integrable_smul_fderiv_poissonKernel_of_tail hf₀_meas hf₀_tail x ht
      exact ((ContinuousLinearMap.apply ℝ ℝ w).integrable_comp hsm).congr
        (.of_forall fun _ ↦ rfl)
    -- For every `l : ℕ`, `D_w u(x, t + ε (σ l)) = ∫ y : E, hk (σ l) y * dwK y`.
    have hu_shift_w (l : ℕ) :
        fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t + ε (σ l))) w =
          ∫ y : E, hk (σ l) y * dwK y := by
      have hev : (fun p : WithLp 2 (E × ℝ) ↦
          toUpperHalfSpace u (p + WithLp.toLp 2 ((0 : E), ε (σ l))) - ck (σ l)) =ᶠ[
            𝓝 (WithLp.toLp 2 (x, t))]
          toUpperHalfSpace (poissonExtension (hk (σ l))) := by
        filter_upwards [(isOpen_upperHalfSpaceSet E).mem_nhds (show 0 < t from ht)] with p hp
        have hsum : p + WithLp.toLp 2 ((0 : E), ε (σ l)) =
            WithLp.toLp 2 (p.fst, p.snd + ε (σ l)) := withLp_ext_htc (by simp) (by simp)
        rw [hsum]
        exact (hPhk_eq (σ l) p.fst hp).symm
      have hsum_x : WithLp.toLp 2 (x, t) + WithLp.toLp 2 ((0 : E), ε (σ l)) =
          WithLp.toLp 2 (x, t + ε (σ l)) := withLp_ext_htc (by simp) (by simp)
      have hdu := ((hu.1 (WithLp.toLp 2 (x, t + ε (σ l)))
        (add_pos ht (hε_pos (σ l)))).1.differentiableAt (by norm_num)).hasFDerivAt
      rw [← hsum_x] at hdu
      have hcomp := (hdu.comp (WithLp.toLp 2 (x, t))
        ((hasFDerivAt_id _).add_const (WithLp.toLp 2 ((0 : E), ε (σ l))))).sub_const (ck (σ l))
      rw [ContinuousLinearMap.comp_id, hsum_x] at hcomp
      have hfd_eq : fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t + ε (σ l))) =
          fderiv ℝ (toUpperHalfSpace (poissonExtension (hk (σ l)))) (WithLp.toLp 2 (x, t)) :=
        hcomp.fderiv.symm.trans hev.fderiv_eq
      rw [hfd_eq, fderiv_poissonExtension_of_tail (hhk_cont (σ l)).aestronglyMeasurable
        (hhk_tail (σ l)) x ht]
      have hclm := (ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm
        (integrable_smul_fderiv_poissonKernel_of_tail (hhk_cont (σ l)).aestronglyMeasurable
          (hhk_tail (σ l)) x ht)
      exact hclm.symm
    -- Continuity `D_w u(x, t + ε (σ l)) → D_w u(x, t)` as `l → ∞`.
    have hε_tendsto : Tendsto (fun l : ℕ ↦ ε (σ l)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hσ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    have hdu_tendsto : Tendsto
        (fun l : ℕ ↦ fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t + ε (σ l))) w)
        atTop (𝓝 (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t)) w)) := by
      have hcont_at : ContinuousAt
          (fun s : ℝ ↦ fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, s)) w) t :=
        ((ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt.comp
          ((hu.1.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
            (by norm_num)).continuousAt ((isOpen_upperHalfSpaceSet E).mem_nhds
              (show 0 < t from ht)))).comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousAt.comp
            (continuousAt_const.prodMk continuousAt_id))
      have ht_lim : Tendsto (fun l : ℕ ↦ t + ε (σ l)) atTop (𝓝 t) := by
        simpa only [add_zero] using tendsto_const_nhds.add hε_tendsto
      exact hcont_at.tendsto.comp ht_lim
    -- Show `∫ y : E, hk (σ l) y * dwK y → ∫ y : E, f₀ y * dwK y` via `B_m` / `B_mᶜ` `ε/3` split!
    suffices hint_tendsto : Tendsto (fun l : ℕ ↦ ∫ y : E, hk (σ l) y * dwK y)
        atTop (𝓝 (∫ y : E, f₀ y * dwK y)) by
      rw [hPf₀_w]
      exact tendsto_nhds_unique hdu_tendsto (hint_tendsto.congr fun l ↦ (hu_shift_w l).symm)
    rw [Metric.tendsto_atTop]
    intro δ hδ
    -- Choose `m` large enough that `(2 : ℝ) ^ m > ‖x‖`, the uniform `hk` tail `< δ / 3`, and the
    -- `f₀` tail `< δ / 3`.
    set C_w : ℝ := C_K1 * (2 : ℝ) ^ (n + 1) * ‖w‖
    have hC_w_nn : 0 ≤ C_w := by positivity
    have hq_tendsto : Tendsto (fun m : ℕ ↦ C_w * (C_tail * M_u * q_tail ^ m)) atTop (𝓝 0) := by
      have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).const_mul
        (C_tail * M_u)).const_mul C_w
      simpa only [mul_zero] using h1
    have hf₀_Bm_tendsto : Tendsto
        (fun m : ℕ ↦ ∫ y in ball (0 : E) ((2 : ℝ) ^ (m + 1)), f₀ y * dwK y)
        atTop (𝓝 (∫ y : E, f₀ y * dwK y)) := by
      have hpow_top : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (m + 1)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
      have hdom := tendsto_integral_of_dominated_convergence (fun y ↦ ‖f₀ y * dwK y‖)
        (fun m ↦ hf₀_dwK_int.aestronglyMeasurable.indicator measurableSet_ball)
        hf₀_dwK_int.norm
        (fun m ↦ .of_forall fun y ↦ norm_indicator_le_norm_self _ y)
        (.of_forall fun y ↦ tendsto_const_nhds.congr'
          ((hpow_top.eventually_gt_atTop ‖y‖).mono fun m hm ↦
            (indicator_of_mem (mem_ball_zero_iff.mpr hm) _).symm))
      exact hdom.congr fun m ↦ integral_indicator measurableSet_ball
    have h2pow_top : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hev_m : ∀ᶠ m : ℕ in atTop,
        ‖x‖ < (2 : ℝ) ^ m ∧
        C_w * (C_tail * M_u * q_tail ^ m) < δ / 3 ∧
        |(∫ y in ball (0 : E) ((2 : ℝ) ^ (m + 1)), f₀ y * dwK y) -
          ∫ y : E, f₀ y * dwK y| < δ / 3 := by
      have h1 := (tendsto_order.mp hq_tendsto).2 (δ / 3) (by positivity)
      have h2 := (Metric.tendsto_nhds.mp hf₀_Bm_tendsto (δ / 3) (by positivity)).mono
        fun m hm ↦ by simpa only [Real.dist_eq] using hm
      exact (h2pow_top.eventually_gt_atTop ‖x‖).and (h1.and h2)
    obtain ⟨m, hx_lt_m, hq_m_lt, hf₀_m_lt⟩ := hev_m.exists
    set Bm : Set E := ball (0 : E) ((2 : ℝ) ^ (m + 1))
    -- Pointwise bound `|dwK y| ≤ C_w * ‖y‖^{-(n + 1)}` for `y ∈ Bmᶜ`.
    have hdwK_compl (y : E) (hy : y ∈ Bmᶜ) :
        |dwK y| ≤ C_w * ‖y‖ ^ (-(n + 1)) := by
      have hy_ge : (2 : ℝ) ^ (m + 1) ≤ ‖y‖ := by simpa [Bm, mem_ball_zero_iff] using hy
      have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hy_ge
      have hhalf : ‖y‖ / 2 ≤ ‖x - y‖ + t := by
        have htri : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
          rw [norm_sub_rev]
          exact norm_sub_norm_le y x
        have hx2 : 2 * ‖x‖ < (2 : ℝ) ^ (m + 1) := by
          rw [pow_succ']
          linarith
        linarith
      have hop := (fderiv ℝ K (WithLp.toLp 2 (x - y, t))).le_opNorm w
      have hK_bd := hK1 (x - y) ht
      have hrp : (‖x - y‖ + t) ^ (-(n + 1)) ≤ (2 : ℝ) ^ (n + 1) * ‖y‖ ^ (-(n + 1)) := by
        refine (Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hhalf
          (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
        rw [div_eq_mul_inv, Real.mul_rpow hy_pos.le (inv_nonneg.mpr zero_le_two),
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
      calc |dwK y|
        _ ≤ ‖fderiv ℝ K (WithLp.toLp 2 (x - y, t))‖ * ‖w‖ := hop
        _ ≤ C_K1 * ((2 : ℝ) ^ (n + 1) * ‖y‖ ^ (-(n + 1))) * ‖w‖ :=
            mul_le_mul_of_nonneg_right
              (hK_bd.trans (mul_le_mul_of_nonneg_left hrp hC_K1.le)) (norm_nonneg w)
        _ = C_w * ‖y‖ ^ (-(n + 1)) := by dsimp [C_w]; ring
    -- Uniform exterior tail bound
    -- `|∫_{Bmᶜ} hk (σ l) y * dwK y| ≤ C_w * (C_tail * M_u * q_tail ^ m)`.
    have hhk_compl_le (l : ℕ) :
        |∫ y in Bmᶜ, hk (σ l) y * dwK y| ≤ C_w * (C_tail * M_u * q_tail ^ m) := by
      have hhk_dwK_int : Integrable (fun y : E ↦ hk (σ l) y * dwK y) volume := by
        have hsm := integrable_smul_fderiv_poissonKernel_of_tail
          (hhk_cont (σ l)).aestronglyMeasurable (hhk_tail (σ l)) x ht
        exact ((ContinuousLinearMap.apply ℝ ℝ w).integrable_comp hsm).congr
          (.of_forall fun _ ↦ rfl)
      have hdom_compl : IntegrableOn (fun y : E ↦ ‖y‖ ^ (-(n + 1)) * |hk (σ l) y|)
          Bmᶜ volume := by
        set R0 : ℝ := (2 : ℝ) ^ (m + 1)
        have hR0 : 0 < R0 := by positivity
        set c_dom : ℝ := ((1 + R0) / R0) ^ (n + 1)
        refine ((hhk_tail (σ l)).integrableOn.const_mul c_dom).mono'
          ((continuous_norm.aestronglyMeasurable.aemeasurable.pow_const
            (-(n + 1))).aestronglyMeasurable.mul
            (hhk_cont (σ l)).abs.aestronglyMeasurable.restrict) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
        have hy_ge : R0 ≤ ‖y‖ := by simpa [Bm, R0, mem_ball_zero_iff] using hy
        have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hR0 hy_ge
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy_pos.le _) (abs_nonneg _))]
        have hrp : ‖y‖ ^ (-(n + 1)) ≤ c_dom * (1 + ‖y‖) ^ (-(n + 1)) := by
          have hlin : 1 + ‖y‖ ≤ (1 + R0) / R0 * ‖y‖ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hR0]; nlinarith
          have hsub_le : (1 + ‖y‖) / ((1 + R0) / R0) ≤ ‖y‖ :=
            (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hlin)
          refine (Real.rpow_le_rpow_of_nonpos
            (div_pos (by linarith [norm_nonneg y] : (0 : ℝ) < 1 + ‖y‖)
              (by positivity : 0 < (1 + R0) / R0))
            hsub_le
            (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
        exact (mul_le_mul_of_nonneg_right hrp (abs_nonneg _)).trans_eq (by ring)
      rw [← Real.norm_eq_abs]
      calc ‖∫ y in Bmᶜ, hk (σ l) y * dwK y‖
        _ ≤ ∫ y in Bmᶜ, ‖hk (σ l) y * dwK y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in Bmᶜ, C_w * (‖y‖ ^ (-(n + 1)) * |hk (σ l) y|) := by
            refine setIntegral_mono_on hhk_dwK_int.integrableOn.norm
              (hdom_compl.const_mul C_w) measurableSet_ball.compl fun y hy ↦ ?_
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul_of_nonneg_left (hdwK_compl y hy) (abs_nonneg _)).trans_eq (by ring)
        _ = C_w * ∫ y in Bmᶜ, ‖y‖ ^ (-(n + 1)) * |hk (σ l) y| := integral_const_mul _ _
        _ ≤ C_w * (C_tail * M_u * q_tail ^ m) :=
            mul_le_mul_of_nonneg_left
              (htail_unif hM_u_nn (hhk_camp (σ l)) (hhk_sem (σ l)) (hhk_avg0 (σ l)) m) hC_w_nn
    -- Weak convergence on `Bm`: `∫ y in Bm, hk (σ l) y * dwK y → ∫ y in Bm, f₀ y * dwK y`.
    have hdwK_Bm : MemLp dwK 2 (volume.restrict Bm) := by
      have : Fact ((volume : Measure E) Bm < ⊤) := ⟨measure_ball_lt_top⟩
      obtain ⟨M_dw, hM_dw⟩ :=
        (isCompact_closedBall (0 : E) ((2 : ℝ) ^ (m + 1))).exists_bound_of_continuousOn
          hdwK_cont.continuousOn
      exact MemLp.of_bound
        (hdwK_cont.continuousOn.aestronglyMeasurable measurableSet_ball) M_dw
        (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦
          hM_dw y (ball_subset_closedBall hy))
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hf₀_weak m hdwK_Bm) (δ / 3) (by positivity)
    refine ⟨N₀, fun l hl ↦ ?_⟩
    have hhk_dwK_int : Integrable (fun y : E ↦ hk (σ l) y * dwK y) volume := by
      have hsm := integrable_smul_fderiv_poissonKernel_of_tail
        (hhk_cont (σ l)).aestronglyMeasurable (hhk_tail (σ l)) x ht
      exact ((ContinuousLinearMap.apply ℝ ℝ w).integrable_comp hsm).congr
        (.of_forall fun _ ↦ rfl)
    have hsplit_hk : ∫ y : E, hk (σ l) y * dwK y =
        (∫ y in Bm, hk (σ l) y * dwK y) + ∫ y in Bmᶜ, hk (σ l) y * dwK y :=
      (integral_add_compl (s := Bm) measurableSet_ball hhk_dwK_int).symm
    have hmid_lt : |(∫ y in Bm, hk (σ l) y * dwK y) - ∫ y in Bm, f₀ y * dwK y| < δ / 3 := by
      simpa only [Real.dist_eq] using hN₀ l hl
    have htail_l : |∫ y in Bmᶜ, hk (σ l) y * dwK y| < δ / 3 :=
      (hhk_compl_le l).trans_lt hq_m_lt
    rw [Real.dist_eq, hsplit_hk]
    set I_hk_Bm : ℝ := ∫ y in Bm, hk (σ l) y * dwK y
    set I_f₀_Bm : ℝ := ∫ y in Bm, f₀ y * dwK y
    set I_f₀ : ℝ := ∫ y : E, f₀ y * dwK y
    set I_hk_c : ℝ := ∫ y in Bmᶜ, hk (σ l) y * dwK y
    have htri1 := abs_add_le ((I_hk_Bm - I_f₀_Bm) + (I_f₀_Bm - I_f₀)) I_hk_c
    have htri2 := abs_add_le (I_hk_Bm - I_f₀_Bm) (I_f₀_Bm - I_f₀)
    have halg : (I_hk_Bm + I_hk_c) - I_f₀ =
        ((I_hk_Bm - I_f₀_Bm) + (I_f₀_Bm - I_f₀)) + I_hk_c := by ring
    rw [halg]
    linarith
  -- Deduce that `toUpperHalfSpace u - toUpperHalfSpace (poissonExtension f₀)` is constant on the
  -- convex open set `upperHalfSpaceSet E`.
  have hconv_uhs : Convex ℝ (upperHalfSpaceSet E) := by
    have heq : upperHalfSpaceSet E = (WithLp.sndL 2 ℝ E ℝ).toLinearMap ⁻¹' Ioi (0 : ℝ) := rfl
    rw [heq]
    exact (convex_Ioi (0 : ℝ)).linear_preimage _
  have hPf₀_harm := isHarmonicOnUpperHalfSpace_poissonExtension_of_tail hf₀_meas hf₀_tail
  set D_uhs : WithLp 2 (E × ℝ) → ℝ :=
    toUpperHalfSpace u - toUpperHalfSpace (poissonExtension f₀)
  have hD_diff : DifferentiableOn ℝ D_uhs (upperHalfSpaceSet E) :=
    (hu.1.contDiffOn.differentiableOn (by norm_num)).sub
      (hPf₀_harm.contDiffOn.differentiableOn (by norm_num))
  have hD_fderiv0 : ∀ p ∈ upperHalfSpaceSet E,
      fderivWithin ℝ D_uhs (upperHalfSpaceSet E) p = 0 := fun p hp ↦ by
    rw [fderivWithin_of_isOpen (isOpen_upperHalfSpaceSet E) hp, fderiv_sub
      ((hu.1 p hp).1.differentiableAt (by norm_num))
      ((hPf₀_harm p hp).1.differentiableAt (by norm_num))]
    have hp_eq : p = WithLp.toLp 2 (p.fst, p.snd) := withLp_ext_htc rfl rfl
    have heq_p : fderiv ℝ (toUpperHalfSpace u) p =
        fderiv ℝ (toUpperHalfSpace (poissonExtension f₀)) p := by
      conv_lhs => rw [hp_eq]
      conv_rhs => rw [hp_eq]
      exact hfderiv_eq p.fst hp
    exact sub_eq_zero.mpr heq_p
  set c₀ : ℝ := u 0 1 - poissonExtension f₀ 0 1
  set f : E → ℝ := fun y ↦ f₀ y + c₀
  have hf_loc : LocallyIntegrable f volume := hf₀_camp.1.add (locallyIntegrable_const c₀)
  have hf_sem_eq : squareCampanatoSeminorm α f = squareCampanatoSeminorm α f₀ :=
    squareCampanatoSeminorm_add_const_of_locallyIntegrable hf₀_camp.1 c₀
  have hf_sem_le :
      squareCampanatoSeminorm α f ≤ ENNReal.ofReal C_tot * harmonicCarlesonSeminorm α u := by
    rw [hf_sem_eq]
    refine hf₀_sem.trans ?_
    dsimp only [M_u]
    rw [ENNReal.ofReal_mul hC_tot.le, ENNReal.ofReal_toReal hu.2.ne]
  refine ⟨f, ⟨hf_loc, hf_sem_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2)⟩,
    hf_sem_le, fun x {t} ht ↦ ?_⟩
  have hconst := hconv_uhs.is_const_of_fderivWithin_eq_zero hD_diff hD_fderiv0
    (mem_upperHalfSpaceSet_iff (z := WithLp.toLp 2 (x, t)).mpr ht)
    (mem_upperHalfSpaceSet_iff (z := WithLp.toLp 2 ((0 : E), (1 : ℝ))).mpr one_pos)
  have hdiff_xt : u x t - poissonExtension f₀ x t = c₀ := hconst
  have hPf_eq := poissonExtension_add_const ht
    (integrable_poissonKernel_mul_of_tail hf₀_meas hf₀_tail x ht) c₀
  change u x t = poissonExtension (fun y ↦ f₀ y + c₀) x t
  rw [hPf_eq, ← hdiff_xt]
  ring

end TraceExtraction

end MeasureTheory
