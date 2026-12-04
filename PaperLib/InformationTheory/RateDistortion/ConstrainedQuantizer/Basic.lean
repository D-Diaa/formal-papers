module

public import PaperLib.InformationTheory.RateDistortion.ConstrainedQuantizer.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Existence, Affine Line Reduction, Bregman Gaps, and Circle Sine-Sum Optimality

Core existence theory, Hilbert-space affine reduction, cubic and endpoint Bregman inequalities,
and concave sine-sum optimality for constrained vector quantization:

1. **Existence of optimal constrained quantizers**: continuity and coercivity of the single-point
   moment functional $a \mapsto V_r(P; \{a\})$, compactness of constrained sublevel sets in proper
   metric spaces, existence of $1$-point optimal constrained quantizers, and general $n$-point
   existence on closed constraint sets in proper spaces via coordinate subsequence extraction and
   Fatou's lemma.
2. **Global affine-line reduction**: Pythagorean splitting for quadratic distortion onto any affine
   line $L = \{p + t v : t \in \mathbb{R}\}$ in a real inner product space, specialization to
   $\mathbb{R}^2$, pushforward moment transfer, and exact reduction of `constrainedDistortion`,
   `constrainedQuantizationError`, and `IsConstrainedOptimalSet` to $1$-dimensional constrained
   quantization.
3. **Cubic Bregman gap, power-mean inequality, endpoint Bregman gap, and sine concavity**:
   elementary algebraic Bregman gap $y^3 - c^3 - 3 c^2 (y - c) = (y - c)^2 (y + 2 c)$, cubic
   power-mean inequality with equality characterization, one-sided constrained endpoint integral
   minimization (`endpointMinError` and `endpointGapSlope`) with global Bregman inequality, and
   strict-concavity Jensen inequality for sums of $\sin(\delta_i / 2)$ on circular arcs and circles.

## Main declarations

- `PaperLib.InformationTheory.continuous_constrainedDistortion_singleton`,
  `PaperLib.InformationTheory.constrainedDistortion_singleton_ge`,
  `PaperLib.InformationTheory.tendsto_constrainedDistortion_singleton_atTop`,
  `PaperLib.InformationTheory.tendsto_constrainedDistortion_singleton_cocompact`,
  `PaperLib.InformationTheory.isCompact_sublevel_constrainedDistortion_singleton`,
  `PaperLib.InformationTheory.exists_isConstrainedOptimalSet_one_of_properSpace`,
  `PaperLib.InformationTheory.exists_isConstrainedOptimalSet_of_properSpace`.
- `PaperLib.InformationTheory.affineProjCoord`,
  `PaperLib.InformationTheory.affineOrthResidual`,
  `PaperLib.InformationTheory.norm_sub_affine_eq`,
  `PaperLib.InformationTheory.norm_sub_affine_euclidean2`,
  `PaperLib.InformationTheory.constrainedDistortion_image_affineLine`,
  `PaperLib.InformationTheory.constrainedQuantizationError_affineLine`,
  `PaperLib.InformationTheory.isConstrainedOptimalSet_image_affineLine_iff`,
  `PaperLib.InformationTheory.isConstrainedOptimalSet_affineLine_iff`,
  `PaperLib.InformationTheory.constrainedOptimalSets_affineLine`.
- `PaperLib.InformationTheory.cubic_bregman_gap`,
  `PaperLib.InformationTheory.cubic_bregman_gap_nonneg`,
  `PaperLib.InformationTheory.cubic_bregman_gap_eq_zero_iff`,
  `PaperLib.InformationTheory.sum_cube_ge_div_sq`,
  `PaperLib.InformationTheory.sum_cube_eq_div_sq_iff`,
  `PaperLib.InformationTheory.endpointMinError`,
  `PaperLib.InformationTheory.endpointGapSlope`,
  `PaperLib.InformationTheory.endpointMinError_bregman_gap_nonneg`,
  `PaperLib.InformationTheory.endpointMinError_bregman_gap_eq_zero_iff`,
  `PaperLib.InformationTheory.sum_sin_le_of_mem_Icc`,
  `PaperLib.InformationTheory.sum_sin_eq_iff_of_mem_Icc`,
  `PaperLib.InformationTheory.sum_sin_half_le_of_sum_eq_two_pi`,
  `PaperLib.InformationTheory.sum_sin_half_eq_iff_of_sum_eq_two_pi`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PaperLib.InformationTheory

/-! ### Existence of Optimal Constrained Quantizers -/

section Existence

private theorem rpow_add_le_two_rpow_mul' {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    (u + v) ^ r ≤ 2 ^ r * (u ^ r + v ^ r) := by
  have huv : u + v ≤ 2 * max u v := by linarith [le_max_left u v, le_max_right u v]
  have hpow : (u + v) ^ r ≤ (2 * max u v) ^ r := Real.rpow_le_rpow (add_nonneg hu hv) huv hr
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left hu)] at hpow
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two r))
  rcases le_total u v with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (Real.rpow_nonneg hu r)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hv r)

private theorem tendsto_finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℕ → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ s.inf' hs (fun i ↦ f i k)) atTop (𝓝 (s.inf' hs g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hf a (Finset.mem_singleton_self a)
      · have hfa : Tendsto (f a) atTop (𝓝 (g a)) := hf a (Finset.mem_insert_self a t)
        have hft : Tendsto (fun k ↦ t.inf' ht (fun i ↦ f i k)) atTop (𝓝 (t.inf' ht g)) :=
          ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
        have hmin := hfa.min hft
        have h_eq : ∀ ψ : ι → ℝ,
            (insert a t).inf' hs ψ = min (ψ a) (t.inf' ht ψ) := fun ψ ↦
          Finset.inf'_insert ht ψ
        simpa only [h_eq] using hmin

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- For `0 < r` and a finite measure `P` with finite `r`-th moment, the singleton distortion map
`a ↦ constrainedDistortion r P {a}` is continuous on `X`. -/
theorem continuous_constrainedDistortion_singleton {r : ℝ} (hr : 0 < r) {P : Measure X}
    [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) :
    Continuous fun a : X ↦ constrainedDistortion r P {a} := by
  simp_rw [constrainedDistortion_singleton]
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  let bound : X → ℝ := fun x ↦ 2 ^ r * (dist x a ^ r + 1)
  have hint_a : Integrable (fun x ↦ dist x a ^ r) P :=
    integrable_dist_rpow_of_hasFiniteMoment hP hr.le (ENNReal.toReal_ofReal hr.le).ge a
  have hbound : Integrable bound P := (hint_a.add (integrable_const 1)).const_mul (2 ^ r)
  have hmeas : ∀ b : X, AEStronglyMeasurable (fun x ↦ dist x b ^ r) P := fun b ↦
    ((continuous_id.dist continuous_const).measurable.pow_const r).aestronglyMeasurable
  have hball : ∀ᶠ b in 𝓝 a, ∀ᵐ x ∂P, ‖dist x b ^ r‖ ≤ bound x := by
    refine Filter.Eventually.mono (Metric.closedBall_mem_nhds a zero_lt_one) fun b hb ↦ ?_
    refine .of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg r)]
    have htri : dist x b ≤ dist x a + 1 := (dist_triangle x a b).trans (by
      linarith [show dist a b ≤ 1 by simpa [Metric.mem_closedBall, dist_comm] using hb])
    have hrpow : dist x b ^ r ≤ (dist x a + 1) ^ r := Real.rpow_le_rpow dist_nonneg htri hr.le
    refine hrpow.trans ?_
    simpa [bound, Real.one_rpow] using rpow_add_le_two_rpow_mul' dist_nonneg zero_le_one hr.le
  have hlim : ∀ᵐ x ∂P, Tendsto (fun b : X ↦ dist x b ^ r) (𝓝 a) (𝓝 (dist x a ^ r)) := by
    refine .of_forall fun x ↦ ?_
    exact ((continuous_const.dist continuous_id).continuousAt.tendsto).rpow_const
      (Or.inr hr.le)
  exact tendsto_integral_filter_of_dominated_convergence bound (.of_forall hmeas) hball hbound hlim

/-- Explicit coercivity lower bound for the singleton distortion functional `a ↦ V_r(P; {a})`. -/
theorem constrainedDistortion_singleton_ge {r : ℝ} (hr : 0 < r) {P : Measure X}
    [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) (x₀ a : X) :
    (P.real Set.univ / 2 ^ r) * dist x₀ a ^ r - constrainedDistortion r P {x₀} ≤
      constrainedDistortion r P {a} := by
  have hmeas : ∀ y : X, Integrable (fun x ↦ dist x y ^ r) P := fun y ↦
    integrable_dist_rpow_of_hasFiniteMoment hP hr.le (ENNReal.toReal_ofReal hr.le).ge y
  have hpt : ∀ x : X, dist x₀ a ^ r ≤ 2 ^ r * (dist x x₀ ^ r + dist x a ^ r) := fun x ↦ by
    have htri : dist x₀ a ≤ dist x x₀ + dist x a := by
      simpa only [dist_comm x₀ x] using dist_triangle x₀ x a
    exact (Real.rpow_le_rpow dist_nonneg htri hr.le).trans
      (rpow_add_le_two_rpow_mul' dist_nonneg dist_nonneg hr.le)
  have hint :
      ∫ _ : X, dist x₀ a ^ r ∂P ≤ ∫ x : X, 2 ^ r * (dist x x₀ ^ r + dist x a ^ r) ∂P :=
    integral_mono (integrable_const _) (((hmeas x₀).add (hmeas a)).const_mul _) hpt
  rw [integral_const, smul_eq_mul, integral_const_mul, integral_add (hmeas x₀) (hmeas a)] at hint
  rw [constrainedDistortion_singleton, constrainedDistortion_singleton]
  have h2r : (0 : ℝ) < 2 ^ r := Real.rpow_pos_of_pos zero_lt_two r
  have hdiv : P.real Set.univ * dist x₀ a ^ r / 2 ^ r ≤
      ∫ x, dist x x₀ ^ r ∂P + ∫ x, dist x a ^ r ∂P := by
    rw [div_le_iff₀ h2r]
    linarith
  linarith [show P.real Set.univ * dist x₀ a ^ r / 2 ^ r =
      (P.real Set.univ / 2 ^ r) * dist x₀ a ^ r by ring]

/-- For a nonzero finite measure `P` with finite `r`-th moment (`0 < r`), the singleton
distortion `a ↦ constrainedDistortion r P {a}` tends to `∞` as `dist x₀ a → ∞`. -/
theorem tendsto_constrainedDistortion_singleton_atTop {r : ℝ} (hr : 0 < r) {P : Measure X}
    [IsFiniteMeasure P] [NeZero P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P)
    (x₀ : X) :
    Tendsto (fun a : X ↦ constrainedDistortion r P {a}) (comap (dist x₀) atTop) atTop := by
  have hPpos : 0 < P.real Set.univ := MeasureTheory.measureReal_univ_pos
  have hcoef : 0 < P.real Set.univ / 2 ^ r :=
    div_pos hPpos (Real.rpow_pos_of_pos zero_lt_two r)
  have hrpow : Tendsto (fun t : ℝ ↦ t ^ r) atTop atTop := tendsto_rpow_atTop hr
  have hlin : Tendsto (fun a : X ↦ (P.real Set.univ / 2 ^ r) * dist x₀ a ^ r -
      constrainedDistortion r P {x₀}) (comap (dist x₀) atTop) atTop :=
    ((hrpow.comp tendsto_comap).const_mul_atTop hcoef).atTop_add tendsto_const_nhds
  exact tendsto_atTop_mono (constrainedDistortion_singleton_ge hr hP x₀) hlin

/-- In a proper space, the singleton distortion `a ↦ constrainedDistortion r P {a}` tends to `∞`
along `cocompact X`. -/
theorem tendsto_constrainedDistortion_singleton_cocompact [ProperSpace X] {r : ℝ} (hr : 0 < r)
    {P : Measure X} [IsFiniteMeasure P] [NeZero P]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) (x₀ : X) :
    Tendsto (fun a : X ↦ constrainedDistortion r P {a}) (cocompact X) atTop := by
  rw [← comap_dist_left_atTop_eq_cocompact x₀]
  exact tendsto_constrainedDistortion_singleton_atTop hr hP x₀

/-- In a proper space, every sublevel set `{a ∈ S | constrainedDistortion r P {a} ≤ M}` of a
closed constraint set `S` is compact for a nonzero finite measure with finite `r`-th moment. -/
theorem isCompact_sublevel_constrainedDistortion_singleton [ProperSpace X] {r : ℝ} (hr : 0 < r)
    {P : Measure X} [IsFiniteMeasure P] [NeZero P]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) {S : Set X} (hS : IsClosed S) (M : ℝ) :
    IsCompact {a ∈ S | constrainedDistortion r P {a} ≤ M} := by
  rcases eq_empty_or_nonempty S with rfl | ⟨x₀, _⟩
  · simp
  have hclosed : IsClosed {a ∈ S | constrainedDistortion r P {a} ≤ M} :=
    hS.inter (isClosed_le (continuous_constrainedDistortion_singleton hr hP) continuous_const)
  have hPpos : 0 < P.real Set.univ := MeasureTheory.measureReal_univ_pos
  have hcoef : 0 < P.real Set.univ / 2 ^ r :=
    div_pos hPpos (Real.rpow_pos_of_pos zero_lt_two r)
  let B : ℝ := max 0 ((M + constrainedDistortion r P {x₀}) / (P.real Set.univ / 2 ^ r))
  let R : ℝ := B ^ (1 / r)
  refine (isCompact_closedBall x₀ R).of_isClosed_subset hclosed fun a ha ↦ ?_
  have hge := constrainedDistortion_singleton_ge hr hP x₀ a
  have hrpow_le : dist x₀ a ^ r ≤ B := by
    have h1 : (P.real Set.univ / 2 ^ r) * dist x₀ a ^ r ≤ M + constrainedDistortion r P {x₀} := by
      linarith [ha.2]
    exact ((le_div_iff₀' hcoef).2 h1).trans (le_max_right _ _)
  have hdist_le : dist x₀ a ≤ R := by
    calc dist x₀ a = (dist x₀ a ^ r) ^ (1 / r) := by
          rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hr.ne', Real.rpow_one]
      _ ≤ B ^ (1 / r) := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg r) hrpow_le (by positivity)
  simpa only [Metric.mem_closedBall, dist_comm] using hdist_le

/-- Existence of an optimal `1`-point constrained quantizer on a nonempty closed subset `S` of a
proper space for any finite measure with finite `r`-th moment (`0 < r`). -/
theorem exists_isConstrainedOptimalSet_one_of_properSpace [ProperSpace X] {r : ℝ} (hr : 0 < r)
    {P : Measure X} [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P)
    {S : Set X} (hS_closed : IsClosed S) (hS_ne : S.Nonempty) :
    ∃ a ∈ S, IsConstrainedOptimalSet 1 r P S {a} := by
  rcases eq_or_ne P 0 with rfl | hP0
  · obtain ⟨a, ha⟩ := hS_ne
    refine ⟨a, ha, isConstrainedOptimalSet_iff.2 ⟨Finset.singleton_nonempty a, by simpa using ha,
      le_rfl, ?_⟩⟩
    rw [constrainedDistortion_zero_measure]
    have hle : constrainedQuantizationError 1 r 0 S ≤ 0 :=
      (constrainedQuantizationError_le (Finset.singleton_nonempty a) (by simpa using ha)
        le_rfl).trans_eq (constrainedDistortion_zero_measure r {a})
    exact le_antisymm (constrainedQuantizationError_nonneg 1 r 0 S) hle
  have : NeZero P := ⟨hP0⟩
  obtain ⟨x₀, hx₀⟩ := hS_ne
  let L : Set X := {a ∈ S | constrainedDistortion r P {a} ≤ constrainedDistortion r P {x₀}}
  have hL_comp : IsCompact L :=
    isCompact_sublevel_constrainedDistortion_singleton hr hP hS_closed _
  have hx₀_mem : x₀ ∈ L := ⟨hx₀, le_rfl⟩
  have hL_ne : L.Nonempty := ⟨x₀, hx₀_mem⟩
  obtain ⟨a, haL, hamin⟩ :=
    hL_comp.exists_isMinOn hL_ne (continuous_constrainedDistortion_singleton hr hP).continuousOn
  refine ⟨a, haL.1, (isConstrainedOptimalSet_iff_le (Finset.singleton_nonempty a)
    (by simpa using haL.1) le_rfl).2 fun α hα hαS hαcard ↦ ?_⟩
  have hαcard1 : α.card = 1 := le_antisymm hαcard (Finset.Nonempty.card_pos hα)
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hαcard1
  have hbS : b ∈ S := hαS (Finset.mem_singleton_self b)
  rcases le_or_gt (constrainedDistortion r P {b}) (constrainedDistortion r P {x₀}) with hle | hgt
  · exact hamin ⟨hbS, hle⟩
  · exact (hamin hx₀_mem).trans hgt.le

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem exists_subseq_tendsto_or_dist_atTop_one [ProperSpace X] (x₀ : X) {S : Set X}
    (hS : IsClosed S) {u : ℕ → X} (hu : ∀ k, u k ∈ S) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ((∃ y ∈ S, Tendsto (u ∘ φ) atTop (𝓝 y)) ∨
        Tendsto (fun k ↦ dist x₀ (u (φ k))) atTop atTop) := by
  by_cases hbd : ∃ R : ℝ, ∃ᶠ k in atTop, dist x₀ (u k) ≤ R
  · obtain ⟨R, hfreq⟩ := hbd
    obtain ⟨φ₁, hφ₁, hle⟩ := Filter.subseq_forall_of_frequently
      (x := id) (p := fun k : ℕ ↦ dist x₀ (u k) ≤ R) tendsto_id hfreq
    have hcomp : IsCompact (S ∩ Metric.closedBall x₀ R) :=
      (isCompact_closedBall x₀ R).inter_left hS
    have hmem : ∀ m, u (φ₁ m) ∈ S ∩ Metric.closedBall x₀ R := fun m ↦
      ⟨hu (φ₁ m), by simpa [Metric.mem_closedBall, dist_comm] using hle m⟩
    obtain ⟨y, hy, φ₂, hφ₂, hy_lim⟩ := hcomp.isSeqCompact hmem
    refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂.tendsto_atTop, Or.inl ⟨y, hy.1, hy_lim⟩⟩
  · push Not at hbd
    refine ⟨id, tendsto_id, Or.inr ?_⟩
    refine tendsto_atTop.2 fun R ↦ ?_
    filter_upwards [hbd R] with k hk
    exact hk.le

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem exists_subseq_tendsto_or_dist_atTop [ProperSpace X] (x₀ : X) {S : Set X}
    (hS : IsClosed S) :
    ∀ {m : ℕ} (b : Fin m → ℕ → X), (∀ i k, b i k ∈ S) →
      ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
        ∀ i : Fin m, (∃ y ∈ S, Tendsto (fun k ↦ b i (φ k)) atTop (𝓝 y)) ∨
          Tendsto (fun k ↦ dist x₀ (b i (φ k))) atTop atTop
  | 0, _, _ => ⟨id, tendsto_id, fun i ↦ Fin.elim0 i⟩
  | m + 1, b, hb => by
      obtain ⟨φ₁, hφ₁, hih⟩ := exists_subseq_tendsto_or_dist_atTop x₀ hS
        (fun i : Fin m ↦ b i.castSucc) (fun i k ↦ hb i.castSucc k)
      obtain ⟨φ₂, hφ₂, hlast⟩ := exists_subseq_tendsto_or_dist_atTop_one x₀ hS
        (fun k ↦ hb (Fin.last m) (φ₁ k))
      refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun i ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact hlast
      · rcases hih j with ⟨y, hyS, hlim⟩ | hdiv
        · exact Or.inl ⟨y, hyS, hlim.comp hφ₂⟩
        · exact Or.inr (hdiv.comp hφ₂)

/-- Existence of an optimal `n`-point constrained quantizer on a nonempty closed subset `S` of a
proper space for every `n ≥ 1` and every finite measure `P` with finite `r`-th moment (`0 < r`). -/
theorem exists_isConstrainedOptimalSet_of_properSpace [ProperSpace X] {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) {P : Measure X} [IsFiniteMeasure P]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) {S : Set X} (hS_closed : IsClosed S)
    (hS_ne : S.Nonempty) :
    ∃ γ : Finset X, IsConstrainedOptimalSet n r P S γ := by
  classical
  rcases eq_or_ne P 0 with rfl | hP0
  · obtain ⟨a, ha⟩ := hS_ne
    refine ⟨{a}, isConstrainedOptimalSet_iff.2 ⟨Finset.singleton_nonempty a, by simpa using ha,
      by simpa using hn, ?_⟩⟩
    rw [constrainedDistortion_zero_measure]
    have hle : constrainedQuantizationError n r 0 S ≤ 0 :=
      (constrainedQuantizationError_le (Finset.singleton_nonempty a) (by simpa using ha)
        (by simpa using hn)).trans_eq (constrainedDistortion_zero_measure r {a})
    exact le_antisymm (constrainedQuantizationError_nonneg n r 0 S) hle
  have : NeZero P := ⟨hP0⟩
  have ⟨x₀, _⟩ := hS_ne
  have hmin_seq : ∀ k : ℕ, ∃ γ : Finset X, γ.Nonempty ∧ (γ : Set X) ⊆ S ∧ γ.card ≤ n ∧
      constrainedDistortion r P γ < constrainedQuantizationError n r P S + 1 / ((k : ℝ) + 1) :=
    fun k ↦ exists_constrainedDistortion_lt_add hn P hS_ne (by positivity)
  choose γ hγ_ne hγ_sub hγ_card hγ_lt using hmin_seq
  let a : Fin n → ℕ → X := fun i k ↦
    if hi : i.1 < (γ k).toList.length then (γ k).toList[i.1] else (hγ_ne k).choose
  have ha_mem : ∀ i k, a i k ∈ γ k := fun i k ↦ by
    dsimp only [a]
    split_ifs with hi
    · exact Finset.mem_toList.1 (List.getElem_mem hi)
    · exact (hγ_ne k).choose_spec
  have ha_sub : ∀ i k, a i k ∈ S := fun i k ↦ hγ_sub k (ha_mem i k)
  have hγ_eq_img : ∀ k, Finset.univ.image (fun i : Fin n ↦ a i k) = γ k := fun k ↦ by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ha_mem i k
    · intro hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 hx)
      have hj_n : j < n := lt_of_lt_of_le hj ((Finset.length_toList (γ k)).symm ▸ hγ_card k)
      refine ⟨⟨j, hj_n⟩, ?_⟩
      dsimp only [a]
      split_ifs
      rfl
  obtain ⟨φ, hφ, hcoord⟩ := exists_subseq_tendsto_or_dist_atTop x₀ hS_closed a ha_sub
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦
    ∃ y ∈ S, Tendsto (fun k ↦ a i (φ k)) atTop (𝓝 y)
  have hI_ne : I.Nonempty := by
    by_contra hI_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hI_empty
    have hdiv : ∀ i : Fin n, Tendsto (fun k ↦ dist x₀ (a i (φ k))) atTop atTop := fun i ↦ by
      have hi : i ∉ I := by simp [hI_empty]
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact (hcoord i).resolve_left hi
    have hmono : Monotone (fun m : ℕ ↦ Metric.closedBall x₀ (m : ℝ)) := fun m₁ m₂ hm ↦
      Metric.closedBall_subset_closedBall (Nat.cast_le.2 hm)
    have htend : Tendsto (fun m : ℕ ↦ P (Metric.closedBall x₀ (m : ℝ))) atTop (𝓝 (P Set.univ)) := by
      change Tendsto (P ∘ fun m : ℕ ↦ Metric.closedBall x₀ (m : ℝ)) atTop (𝓝 (P Set.univ))
      simpa [Metric.iUnion_closedBall_nat x₀] using tendsto_measure_iUnion_atTop hmono
    have hP_pos : 0 < P Set.univ := MeasureTheory.Measure.measure_univ_pos.2 hP0
    obtain ⟨m, hm⟩ := (htend.eventually (lt_mem_nhds hP_pos)).exists
    let R : ℝ := m
    let B : Set X := Metric.closedBall x₀ R
    have hB_pos : 0 < P.real B := ENNReal.toReal_pos hm.ne' (measure_ne_top P B)
    let V : ℝ := constrainedQuantizationError n r P S
    have hV_nonneg : 0 ≤ V := constrainedQuantizationError_nonneg n r P S
    have hbase_nonneg : 0 ≤ (V + 2) / P.real B := div_nonneg (by linarith) hB_pos.le
    let M : ℝ := max 1 (((V + 2) / P.real B) ^ (1 / r))
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hM_pow : V + 2 ≤ M ^ r * P.real B := by
      have h1 : (V + 2) / P.real B ≤ M ^ r := by
        calc (V + 2) / P.real B
            ≤ (((V + 2) / P.real B) ^ (1 / r)) ^ r := by
              rw [← Real.rpow_mul hbase_nonneg, one_div_mul_cancel hr.ne', Real.rpow_one]
          _ ≤ M ^ r := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nonneg _) (le_max_right _ _) hr.le
      exact (div_le_iff₀ hB_pos).1 h1
    have hev : ∀ᶠ k in atTop, ∀ i : Fin n, R + M < dist x₀ (a i (φ k)) := by
      refine Filter.eventually_all.2 fun i ↦ ?_
      exact (hdiv i).eventually (eventually_gt_atTop (R + M))
    have hev_dist : ∀ᶠ k in atTop,
        constrainedDistortion r P (γ (φ k)) < V + 1 := by
      have hdenom : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ).atTop_add tendsto_const_nhds
      have ht : Tendsto (fun k : ℕ ↦ V + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (V + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hdenom)
      have hlt : ∀ᶠ k in atTop, V + 1 / ((φ k : ℝ) + 1) < V + 1 :=
        ht.eventually (gt_mem_nhds (show V + 0 < V + 1 by linarith))
      filter_upwards [hlt] with k hk
      exact (hγ_lt (φ k)).trans hk
    obtain ⟨k, hk_far, hk_lt⟩ := (hev.and hev_dist).exists
    have hlow : M ^ r * P.real B ≤ constrainedDistortion r P (γ (φ k)) := by
      have hint_g : Integrable (fun x ↦ Metric.infDist x (γ (φ k) : Set X) ^ r) P :=
        integrable_infDist_rpow hr.le hP (γ (φ k))
      have hpt : ∀ x ∈ B, M ^ r ≤ Metric.infDist x (γ (φ k) : Set X) ^ r := by
        intro x hxB
        have hinf : M ≤ Metric.infDist x (γ (φ k) : Set X) := by
          refine (Metric.le_infDist (hγ_ne (φ k))).2 fun z hz ↦ ?_
          rw [← hγ_eq_img (φ k), Finset.mem_coe, Finset.mem_image] at hz
          obtain ⟨i, _, rfl⟩ := hz
          have htri : dist x₀ (a i (φ k)) ≤ dist x₀ x + dist x (a i (φ k)) := dist_triangle _ _ _
          have hxR : dist x₀ x ≤ R := by simpa [B, Metric.mem_closedBall, dist_comm] using hxB
          linarith [hk_far i]
        exact Real.rpow_le_rpow hM_pos.le hinf hr.le
      calc M ^ r * P.real B = ∫ _ in B, M ^ r ∂P := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in B, Metric.infDist x (γ (φ k) : Set X) ^ r ∂P :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top P B))
              hint_g.integrableOn Metric.isClosed_closedBall.measurableSet hpt
        _ ≤ constrainedDistortion r P (γ (φ k)) := by
            rw [constrainedDistortion_def]
            exact setIntegral_le_integral hint_g (ae_of_all P fun _ ↦
              Real.rpow_nonneg Metric.infDist_nonneg r)
    linarith
  have hI_spec : ∀ i ∈ I, ∃ y ∈ S, Tendsto (fun k ↦ a i (φ k)) atTop (𝓝 y) := fun i hi ↦
    (Finset.mem_filter.1 hi).2
  choose y hyS hy_lim using hI_spec
  let γ_star : Finset X := I.attach.image fun i ↦ y i.1 i.2
  have hγ_star_ne : γ_star.Nonempty := by
    obtain ⟨i, hi⟩ := hI_ne
    exact ⟨y i hi, Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hγ_star_sub : (γ_star : Set X) ⊆ S := by
    intro z hz
    rcases Finset.mem_coe.1 hz |> Finset.mem_image.1 with ⟨i, _, rfl⟩
    exact hyS i.1 i.2
  have hγ_star_card : γ_star.card ≤ n := by
    calc γ_star.card ≤ I.attach.card := Finset.card_image_le
      _ = I.card := Finset.card_attach
      _ ≤ Fintype.card (Fin n) := Finset.card_le_univ I
      _ = n := Fintype.card_fin n
  have h_pt_lim : ∀ x : X,
      Tendsto (fun k ↦ Metric.infDist x (γ (φ k) : Set X) ^ r) atTop
        (𝓝 (Metric.infDist x (γ_star : Set X) ^ r)) := by
    intro x
    have ⟨i₀, hi₀⟩ := hI_ne
    have hdiv_out : ∀ j ∈ Finset.univ \ I,
        Tendsto (fun k ↦ dist x₀ (a j (φ k))) atTop atTop := fun j hj ↦ by
      have hjI : j ∉ I := (Finset.mem_sdiff.1 hj).2
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hjI
      exact (hcoord j).resolve_left hjI
    have hi₀_bound : ∀ᶠ k in atTop,
        dist x (a i₀ (φ k)) ≤ dist x (y i₀ hi₀) + 1 := by
      have hdist_lim : Tendsto (fun k ↦ dist x (a i₀ (φ k))) atTop
          (𝓝 (dist x (y i₀ hi₀))) :=
        ((continuous_const.dist continuous_id).continuousAt.tendsto).comp (hy_lim i₀ hi₀)
      exact hdist_lim.eventually (ge_mem_nhds (by linarith))
    have hout_bound : ∀ j ∈ Finset.univ \ I, ∀ᶠ k in atTop,
        dist x (y i₀ hi₀) + 1 < dist x (a j (φ k)) := fun j hj ↦ by
      have hfar : ∀ᶠ k in atTop, dist x₀ x + dist x (y i₀ hi₀) + 1 < dist x₀ (a j (φ k)) :=
        (hdiv_out j hj).eventually (eventually_gt_atTop _)
      filter_upwards [hfar] with k hk
      linarith [dist_triangle x₀ x (a j (φ k))]
    let hI_att : I.attach.Nonempty := Finset.attach_nonempty_iff.2 hI_ne
    have hev_eq : ∀ᶠ k in atTop,
        Metric.infDist x (γ (φ k) : Set X) =
          I.attach.inf' hI_att (fun i ↦ dist x (a i.1 (φ k))) := by
      filter_upwards [hi₀_bound, (Finset.eventually_all (Finset.univ \ I)).2 hout_bound] with
        k h₀ hout
      rw [infDist_coe_finset_eq_inf' x (hγ_ne (φ k))]
      refine le_antisymm ?_ ?_
      · refine Finset.le_inf' hI_att _ fun i _ ↦ ?_
        exact Finset.inf'_le (fun z ↦ dist x z) (ha_mem i.1 (φ k))
      · refine Finset.le_inf' (hγ_ne (φ k)) _ fun z hz ↦ ?_
        rw [← hγ_eq_img (φ k), Finset.mem_image] at hz
        obtain ⟨i, _, rfl⟩ := hz
        by_cases hi : i ∈ I
        · exact Finset.inf'_le (fun j : {x // x ∈ I} ↦ dist x (a j.1 (φ k)))
            (Finset.mem_attach _ ⟨i, hi⟩)
        · have hj_sdiff : i ∈ Finset.univ \ I := Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩
          have hle : dist x (a i₀ (φ k)) ≤ dist x (a i (φ k)) :=
            h₀.trans (hout i hj_sdiff).le
          exact (Finset.inf'_le (fun j : {x // x ∈ I} ↦ dist x (a j.1 (φ k)))
            (Finset.mem_attach _ ⟨i₀, hi₀⟩)).trans hle
    have hI_lim : Tendsto (fun k ↦ I.attach.inf' hI_att (fun i ↦ dist x (a i.1 (φ k)))) atTop
        (𝓝 (I.attach.inf' hI_att (fun i ↦ dist x (y i.1 i.2)))) := by
      refine tendsto_finset_inf' hI_att fun i _ ↦ ?_
      exact ((continuous_const.dist continuous_id).continuousAt.tendsto).comp (hy_lim i.1 i.2)
    have hinf_eq : I.attach.inf' hI_att (fun i ↦ dist x (y i.1 i.2)) =
        Metric.infDist x (γ_star : Set X) := by
      rw [infDist_coe_finset_eq_inf' x hγ_star_ne]
      refine le_antisymm ?_ ?_
      · refine Finset.le_inf' hγ_star_ne _ fun z hz ↦ ?_
        rcases Finset.mem_image.1 hz with ⟨i, hi, rfl⟩
        exact Finset.inf'_le (fun j : {x // x ∈ I} ↦ dist x (y j.1 j.2)) hi
      · refine Finset.le_inf' hI_att _ fun i hi ↦ ?_
        exact Finset.inf'_le (fun z ↦ dist x z) (Finset.mem_image_of_mem _ hi)
    rw [← hinf_eq]
    have hinf_lim : Tendsto (fun k ↦ Metric.infDist x (γ (φ k) : Set X)) atTop
        (𝓝 (I.attach.inf' hI_att (fun i ↦ dist x (y i.1 i.2)))) :=
      hI_lim.congr' (hev_eq.mono fun _ h ↦ h.symm)
    exact hinf_lim.rpow_const (Or.inr hr.le)
  have hf_meas : ∀ k : ℕ, Measurable fun x : X ↦
      ENNReal.ofReal (Metric.infDist x (γ (φ k) : Set X) ^ r) := fun k ↦
    ENNReal.measurable_ofReal.comp (measurable_infDist_rpow r (γ (φ k)))
  have hfatou :
      ∫⁻ x, ENNReal.ofReal (Metric.infDist x (γ_star : Set X) ^ r) ∂P ≤
        liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (Metric.infDist x (γ (φ k) : Set X) ^ r) ∂P)
          atTop := by
    have hlim_eq : (fun x : X ↦ ENNReal.ofReal (Metric.infDist x (γ_star : Set X) ^ r)) =
        fun x : X ↦ liminf (fun k ↦ ENNReal.ofReal (Metric.infDist x (γ (φ k) : Set X) ^ r))
          atTop := by
      ext x
      exact ((ENNReal.continuous_ofReal.continuousAt.tendsto).comp (h_pt_lim x)).liminf_eq.symm
    rw [hlim_eq]
    exact lintegral_liminf_le hf_meas
  have hstar_lint :
      ∫⁻ x, ENNReal.ofReal (Metric.infDist x (γ_star : Set X) ^ r) ∂P =
        ENNReal.ofReal (constrainedDistortion r P γ_star) := by
    rw [constrainedDistortion_def, ofReal_integral_eq_lintegral_ofReal
      (integrable_infDist_rpow hr.le hP γ_star)
      (ae_of_all P fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg r)]
  have hk_lint : ∀ k : ℕ,
      ∫⁻ x, ENNReal.ofReal (Metric.infDist x (γ (φ k) : Set X) ^ r) ∂P =
        ENNReal.ofReal (constrainedDistortion r P (γ (φ k))) := fun k ↦ by
    rw [constrainedDistortion_def, ofReal_integral_eq_lintegral_ofReal
      (integrable_infDist_rpow hr.le hP (γ (φ k)))
      (ae_of_all P fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg r)]
  have hseq_lim : Tendsto (fun k ↦ constrainedDistortion r P (γ (φ k))) atTop
      (𝓝 (constrainedQuantizationError n r P S)) := by
    have hdenom : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ).atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hdenom
    have hupper : Tendsto (fun k : ℕ ↦
        constrainedQuantizationError n r P S + 1 / ((φ k : ℝ) + 1)) atTop
        (𝓝 (constrainedQuantizationError n r P S)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
    · exact fun k ↦ constrainedQuantizationError_le (hγ_ne (φ k)) (hγ_sub (φ k)) (hγ_card (φ k))
    · exact fun k ↦ (hγ_lt (φ k)).le
  have hliminf_eq :
      liminf (fun k ↦ ENNReal.ofReal (constrainedDistortion r P (γ (φ k)))) atTop =
        ENNReal.ofReal (constrainedQuantizationError n r P S) :=
    ((ENNReal.continuous_ofReal.continuousAt.tendsto).comp hseq_lim).liminf_eq
  rw [hstar_lint] at hfatou
  simp_rw [hk_lint] at hfatou
  rw [hliminf_eq] at hfatou
  have hle : constrainedDistortion r P γ_star ≤ constrainedQuantizationError n r P S :=
    (ENNReal.ofReal_le_ofReal_iff (constrainedQuantizationError_nonneg n r P S)).1 hfatou
  refine ⟨γ_star, isConstrainedOptimalSet_iff.2 ⟨hγ_star_ne, hγ_star_sub, hγ_star_card,
    le_antisymm hle ?_⟩⟩
  exact constrainedQuantizationError_le hγ_star_ne hγ_star_sub hγ_star_card

end Existence

/-! ### Global Orthogonal Projection and Affine Line Reduction -/

section AffineLineReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal projection coordinate along the affine line `t ↦ p + t • v`. -/
def affineProjCoord (p v x : E) : ℝ :=
  ⟪x - p, v⟫ / ‖v‖ ^ 2

/-- Definitional unfolding of `PaperLib.InformationTheory.affineProjCoord`. -/
theorem affineProjCoord_def (p v x : E) :
    affineProjCoord p v x = ⟪x - p, v⟫ / ‖v‖ ^ 2 := by rfl

/-- Projection coordinate of the basepoint `p` is `0`. -/
@[simp, grind =]
theorem affineProjCoord_self (p v : E) : affineProjCoord p v p = 0 := by
  rw [affineProjCoord_def, sub_self, inner_zero_left, zero_div]

/-- Projection coordinate of `p + t • v` along `t ↦ p + t • v` is `t` when `v ≠ 0`. -/
@[simp, grind =]
theorem affineProjCoord_add_smul (p v : E) (hv : v ≠ 0) (t : ℝ) :
    affineProjCoord p v (p + t • v) = t := by
  rw [affineProjCoord_def, add_sub_cancel_left, inner_smul_left, real_inner_self_eq_norm_sq,
    conj_trivial]
  have hnorm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  field_simp [hnorm]

/-- Orthogonal residual `(x - p) - affineProjCoord p v x • v` relative to the affine line
`t ↦ p + t • v`. -/
def affineOrthResidual (p v x : E) : E :=
  (x - p) - affineProjCoord p v x • v

/-- Definitional unfolding of `PaperLib.InformationTheory.affineOrthResidual`. -/
theorem affineOrthResidual_def (p v x : E) :
    affineOrthResidual p v x = (x - p) - affineProjCoord p v x • v := by rfl

/-- Orthogonal residual vanishes at the basepoint `p`. -/
@[simp, grind =]
theorem affineOrthResidual_self (p v : E) : affineOrthResidual p v p = 0 := by
  rw [affineOrthResidual_def, sub_self, affineProjCoord_self, zero_smul, sub_zero]

/-- Orthogonal residual vanishes at any point `p + t • v` on the line (`v ≠ 0`). -/
@[simp, grind =]
theorem affineOrthResidual_add_smul (p v : E) (hv : v ≠ 0) (t : ℝ) :
    affineOrthResidual p v (p + t • v) = 0 := by
  rw [affineOrthResidual_def, add_sub_cancel_left, affineProjCoord_add_smul p v hv t, sub_self]

/-- The affine projection coordinate `affineProjCoord p v` is continuous. -/
theorem continuous_affineProjCoord (p v : E) : Continuous (affineProjCoord p v) := by
  unfold affineProjCoord
  exact ((continuous_id.sub continuous_const).inner continuous_const).div_const (‖v‖ ^ 2)

/-- The affine orthogonal residual `affineOrthResidual p v` is continuous. -/
theorem continuous_affineOrthResidual (p v : E) : Continuous (affineOrthResidual p v) := by
  unfold affineOrthResidual
  exact (continuous_id.sub continuous_const).sub
    ((continuous_affineProjCoord p v).smul continuous_const)

/-- For `v ≠ 0`, `affineOrthResidual p v x` is orthogonal to `v`. -/
theorem inner_affineOrthResidual_right {p v x : E} (hv : v ≠ 0) :
    ⟪affineOrthResidual p v x, v⟫ = 0 := by
  rw [affineOrthResidual_def, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
    affineProjCoord_def, conj_trivial]
  have hnorm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  field_simp [hnorm]
  ring

/-- Global Pythagorean identity for squared Euclidean distance to points on an affine line
`t ↦ p + t • v` (`v ≠ 0`). -/
theorem norm_sub_affine_eq (p v x : E) (hv : v ≠ 0) (t : ℝ) :
    ‖x - (p + t • v)‖ ^ 2 =
      ‖v‖ ^ 2 * (t - affineProjCoord p v x) ^ 2 + ‖affineOrthResidual p v x‖ ^ 2 := by
  have hdecomp : x - (p + t • v) = affineOrthResidual p v x + (affineProjCoord p v x - t) • v := by
    rw [affineOrthResidual_def, sub_smul]
    abel
  have horth : ⟪affineOrthResidual p v x, (affineProjCoord p v x - t) • v⟫ = 0 := by
    rw [inner_smul_right, inner_affineOrthResidual_right hv, mul_zero]
  rw [hdecomp, norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Explicit specialization of `norm_sub_affine_eq` to `EuclideanSpace ℝ (Fin 2)` with line
`u ↦ (u, m * u + c)` and horizontal-axis points `(x, 0)`. -/
theorem norm_sub_affine_euclidean2 (c m x u : ℝ) :
    ‖WithLp.toLp 2 ![x, 0] - WithLp.toLp 2 ![u, m * u + c]‖ ^ 2 =
      (m ^ 2 + 1) * (u - (x - m * c) / (m ^ 2 + 1)) ^ 2 + (m * x + c) ^ 2 / (m ^ 2 + 1) := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, c]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, m]
  let pt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [v] at h0
  have hv_sq : ‖v‖ ^ 2 = m ^ 2 + 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [v]
    ring
  have hline : p + u • v = WithLp.toLp 2 ![u, m * u + c] := by
    ext i
    fin_cases i
    · simp [p, v]
    · simp [p, v]; ring
  have hcoord : affineProjCoord p v pt = (x - m * c) / (m ^ 2 + 1) := by
    rw [affineProjCoord_def, hv_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [p, v, pt]
    ring
  have hres : ‖affineOrthResidual p v pt‖ ^ 2 = (m * x + c) ^ 2 / (m ^ 2 + 1) := by
    have h0 := norm_sub_affine_eq p v pt hv 0
    have hptp : ‖pt - p‖ ^ 2 = x ^ 2 + c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [pt, p]
    simp only [zero_smul, add_zero, zero_sub, even_two, Even.neg_pow] at h0
    rw [hptp, hv_sq, hcoord] at h0
    have hm : m ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hm] at h0 ⊢
    linarith
  rw [← hline, norm_sub_affine_eq p v pt hv u, hv_sq, hcoord, hres]

private theorem injective_affineLine {p v : E} (hv : v ≠ 0) :
    Function.Injective (fun t : ℝ ↦ p + t • v) := by
  intro t₁ t₂ h
  have hsub : (t₁ - t₂) • v = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel h
  exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hv)

section MeasureReduction

variable [MeasurableSpace E] [BorelSpace E]

/-- Under finite second moment, the orthogonal residual norm squared `‖affineOrthResidual p v x‖^2`
is `P`-integrable. -/
theorem integrable_affineOrthResidual_norm_sq {P : Measure E} [IsFiniteMeasure P]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) P) (p v : E) (hv : v ≠ 0) :
    Integrable (fun x : E ↦ ‖affineOrthResidual p v x‖ ^ 2) P := by
  have hint_p : Integrable (fun x : E ↦ dist x p ^ (2 : ℝ)) P :=
    integrable_dist_rpow_of_hasFiniteMoment hP (by norm_num) (by norm_num) p
  have hasm : AEStronglyMeasurable (fun x : E ↦ ‖affineOrthResidual p v x‖ ^ 2) P :=
    ((continuous_affineOrthResidual p v).norm.pow 2).measurable.aestronglyMeasurable
  refine hint_p.mono' hasm (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two, dist_eq_norm]
  have h0 := norm_sub_affine_eq p v x hv 0
  simp only [zero_smul, add_zero, zero_sub, even_two, Even.neg_pow] at h0
  nlinarith [sq_nonneg ‖v‖, sq_nonneg (affineProjCoord p v x)]

/-- Pushing forward a finite-second-moment measure along `affineProjCoord p v` yields a measure on
`ℝ` with finite second moment. -/
theorem hasFiniteMoment_map_affineProjCoord {P : Measure E} [IsFiniteMeasure P]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) P) (p v : E) (hv : v ≠ 0) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (P.map (affineProjCoord p v)) := by
  have hmeas : Measurable (affineProjCoord p v) := (continuous_affineProjCoord p v).measurable
  refine (hasFiniteMoment_iff_exists_integrable_dist_rpow zero_lt_two _).2 ⟨0, ?_⟩
  have hmap_int : Integrable (fun y : ℝ ↦ dist y 0 ^ (2 : ℝ)) (P.map (affineProjCoord p v)) ↔
      Integrable (fun x : E ↦ dist (affineProjCoord p v x) 0 ^ (2 : ℝ)) P :=
    integrable_map_measure
      ((continuous_id.dist continuous_const).measurable.pow_const 2).aestronglyMeasurable
      hmeas.aemeasurable
  rw [hmap_int]
  have hint_p : Integrable (fun x : E ↦ dist x p ^ (2 : ℝ)) P :=
    integrable_dist_rpow_of_hasFiniteMoment hP (by norm_num) (by norm_num) p
  have hv_sq : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  refine (hint_p.div_const (‖v‖ ^ 2)).mono'
    (((continuous_affineProjCoord p v).dist continuous_const).measurable.pow_const 2
      |>.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg 2), Real.rpow_two, Real.dist_eq, sub_zero,
    sq_abs]
  have h0 := norm_sub_affine_eq p v x hv 0
  simp only [zero_smul, add_zero, zero_sub, even_two, Even.neg_pow] at h0
  rw [Real.rpow_two, dist_eq_norm, le_div_iff₀' hv_sq]
  linarith [sq_nonneg ‖affineOrthResidual p v x‖]

/-- Global affine-line reduction identity for `2`-nd quantization distortion. -/
theorem constrainedDistortion_image_affineLine [DecidableEq E] {P : Measure E} [IsFiniteMeasure P]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) P) (p v : E) (hv : v ≠ 0)
    {β : Finset ℝ} (hβ : β.Nonempty) :
    constrainedDistortion 2 P (β.image fun t ↦ p + t • v) =
      (∫ x, ‖affineOrthResidual p v x‖ ^ 2 ∂P) +
        ‖v‖ ^ 2 * constrainedDistortion 2 (P.map (affineProjCoord p v)) β := by
  have hpt : ∀ x : E,
      Metric.infDist x ((β.image fun t ↦ p + t • v : Finset E) : Set E) ^ (2 : ℝ) =
        ‖affineOrthResidual p v x‖ ^ 2 +
          ‖v‖ ^ 2 * Metric.infDist (affineProjCoord p v x) (β : Set ℝ) ^ (2 : ℝ) := by
    intro x
    have hinf_eq :
        Metric.infDist x ((β.image fun t ↦ p + t • v : Finset E) : Set E) ^ (2 : ℝ) =
          β.inf' hβ (fun t ↦ dist x (p + t • v) ^ 2) := by
      rw [infDist_coe_finset_eq_inf' x (hβ.image _), Real.rpow_two]
      refine le_antisymm ?_ ?_
      · refine Finset.le_inf' hβ _ fun t ht ↦ ?_
        have hle : (β.image fun s ↦ p + s • v).inf' (hβ.image _) (fun y ↦ dist x y) ≤
            dist x (p + t • v) :=
          Finset.inf'_le (fun y ↦ dist x y) (Finset.mem_image_of_mem _ ht)
        exact pow_le_pow_left₀ (Finset.le_inf' (hβ.image _) _ fun _ _ ↦ dist_nonneg) hle 2
      · obtain ⟨y, hy, hy_eq⟩ :=
          (β.image fun t ↦ p + t • v).exists_mem_eq_inf' (hβ.image _) (fun y ↦ dist x y)
        rcases Finset.mem_image.1 hy with ⟨t, ht, rfl⟩
        rw [hy_eq]
        exact Finset.inf'_le (fun s ↦ dist x (p + s • v) ^ 2) ht
    have hinf_line :
        β.inf' hβ (fun t ↦ dist x (p + t • v) ^ 2) =
          ‖affineOrthResidual p v x‖ ^ 2 +
            ‖v‖ ^ 2 * β.inf' hβ (fun t ↦ (t - affineProjCoord p v x) ^ 2) := by
      have hterm : ∀ t : ℝ, dist x (p + t • v) ^ 2 =
          ‖v‖ ^ 2 * (t - affineProjCoord p v x) ^ 2 + ‖affineOrthResidual p v x‖ ^ 2 := fun t ↦ by
        rw [dist_eq_norm, norm_sub_affine_eq p v x hv t]
      simp_rw [hterm]
      refine le_antisymm ?_ ?_
      · obtain ⟨t₀, ht₀, ht₀_eq⟩ :=
          β.exists_mem_eq_inf' hβ (fun t ↦ (t - affineProjCoord p v x) ^ 2)
        calc β.inf' hβ (fun t ↦ ‖v‖ ^ 2 * (t - affineProjCoord p v x) ^ 2 +
                ‖affineOrthResidual p v x‖ ^ 2)
            ≤ ‖v‖ ^ 2 * (t₀ - affineProjCoord p v x) ^ 2 + ‖affineOrthResidual p v x‖ ^ 2 :=
              Finset.inf'_le _ ht₀
          _ = ‖affineOrthResidual p v x‖ ^ 2 +
                ‖v‖ ^ 2 * β.inf' hβ (fun t ↦ (t - affineProjCoord p v x) ^ 2) := by
              rw [ht₀_eq]; ring
      · refine Finset.le_inf' hβ _ fun t ht ↦ ?_
        have hle : β.inf' hβ (fun s ↦ (s - affineProjCoord p v x) ^ 2) ≤
            (t - affineProjCoord p v x) ^ 2 := Finset.inf'_le _ ht
        have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
        linarith
    have hinf_1d :
        β.inf' hβ (fun t ↦ (t - affineProjCoord p v x) ^ 2) =
          Metric.infDist (affineProjCoord p v x) (β : Set ℝ) ^ (2 : ℝ) := by
      rw [infDist_coe_finset_eq_inf' _ hβ, Real.rpow_two]
      refine le_antisymm ?_ ?_
      · obtain ⟨t₀, ht₀, ht₀_eq⟩ :=
          β.exists_mem_eq_inf' hβ (fun t ↦ dist (affineProjCoord p v x) t)
        have hle : (t₀ - affineProjCoord p v x) ^ 2 = dist (affineProjCoord p v x) t₀ ^ 2 := by
          rw [Real.dist_eq, sq_abs, sub_sq, sub_sq]; ring
        calc β.inf' hβ (fun t ↦ (t - affineProjCoord p v x) ^ 2)
            ≤ (t₀ - affineProjCoord p v x) ^ 2 := Finset.inf'_le _ ht₀
          _ = (β.inf' hβ (fun t ↦ dist (affineProjCoord p v x) t)) ^ 2 := by rw [hle, ht₀_eq]
      · refine Finset.le_inf' hβ _ fun t ht ↦ ?_
        have hle : β.inf' hβ (fun s ↦ dist (affineProjCoord p v x) s) ≤
            dist (affineProjCoord p v x) t := Finset.inf'_le _ ht
        have hsq := pow_le_pow_left₀ (Finset.le_inf' hβ _ fun _ _ ↦ dist_nonneg) hle 2
        simpa only [Real.dist_eq, sq_abs, show (affineProjCoord p v x - t) ^ 2 =
          (t - affineProjCoord p v x) ^ 2 by ring] using hsq
    rw [hinf_eq, hinf_line, hinf_1d]
  have hint_orth : Integrable (fun x : E ↦ ‖affineOrthResidual p v x‖ ^ 2) P :=
    integrable_affineOrthResidual_norm_sq hP p v hv
  have hint_1d_map : Integrable (fun y : ℝ ↦ Metric.infDist y (β : Set ℝ) ^ (2 : ℝ))
      (P.map (affineProjCoord p v)) :=
    integrable_infDist_rpow (by norm_num) (hasFiniteMoment_map_affineProjCoord hP p v hv) β
  have hmeas_proj : Measurable (affineProjCoord p v) := (continuous_affineProjCoord p v).measurable
  have hint_1d_comp : Integrable
      (fun x : E ↦ Metric.infDist (affineProjCoord p v x) (β : Set ℝ) ^ (2 : ℝ)) P :=
    (integrable_map_measure
      (measurable_infDist_rpow 2 β).aestronglyMeasurable hmeas_proj.aemeasurable).1 hint_1d_map
  rw [constrainedDistortion_def]
  simp_rw [hpt]
  rw [integral_add hint_orth (hint_1d_comp.const_mul (‖v‖ ^ 2)), integral_const_mul,
    constrainedDistortion_def]
  congr 2
  exact (integral_map hmeas_proj.aemeasurable
    (measurable_infDist_rpow 2 β).aestronglyMeasurable).symm

/-- Global affine-line reduction identity for `constrainedQuantizationError`. -/
theorem constrainedQuantizationError_affineLine {n : ℕ} (hn : 1 ≤ n) {P : Measure E}
    [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) P) (p v : E)
    (hv : v ≠ 0) {K : Set ℝ} (hK : K.Nonempty) :
    constrainedQuantizationError n 2 P ((fun t ↦ p + t • v) '' K) =
      (∫ x, ‖affineOrthResidual p v x‖ ^ 2 ∂P) +
        ‖v‖ ^ 2 * constrainedQuantizationError n 2 (P.map (affineProjCoord p v)) K := by
  classical
  let f : ℝ → E := fun t ↦ p + t • v
  have hf_inj : Function.Injective f := injective_affineLine hv
  have hv_sq : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  have hSK : (f '' K).Nonempty := hK.image f
  refine le_antisymm ?_ ?_
  · have hle_err : (constrainedQuantizationError n 2 P (f '' K) -
        ∫ x, ‖affineOrthResidual p v x‖ ^ 2 ∂P) / ‖v‖ ^ 2 ≤
        constrainedQuantizationError n 2 (P.map (affineProjCoord p v)) K := by
      refine le_constrainedQuantizationError hn hK fun β hβ hβK hβcard ↦ ?_
      rw [div_le_iff₀' hv_sq, sub_le_iff_le_add']
      have hsub : ((β.image f : Finset E) : Set E) ⊆ f '' K := by
        rw [Finset.coe_image]
        exact Set.image_mono hβK
      have hcard : (β.image f).card ≤ n := Finset.card_image_le.trans hβcard
      calc constrainedQuantizationError n 2 P (f '' K)
          ≤ constrainedDistortion 2 P (β.image f) :=
            constrainedQuantizationError_le (hβ.image f) hsub hcard
        _ = (∫ x, ‖affineOrthResidual p v x‖ ^ 2 ∂P) +
              ‖v‖ ^ 2 * constrainedDistortion 2 (P.map (affineProjCoord p v)) β :=
            constrainedDistortion_image_affineLine hP p v hv hβ
    have hmul := (div_le_iff₀' hv_sq).1 hle_err
    linarith
  · refine le_constrainedQuantizationError hn hSK fun α hα hαS hαcard ↦ ?_
    let β : Finset ℝ := α.preimage f (hf_inj.injOn)
    have hα_eq : α = β.image f := by
      ext y
      simp only [β, Finset.mem_image, Finset.mem_preimage]
      constructor
      · intro hy
        obtain ⟨t, _, rfl⟩ := hαS hy
        exact ⟨t, hy, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ht
    have hβ_ne : β.Nonempty := by
      obtain ⟨y, hy⟩ := hα
      obtain ⟨t, _, rfl⟩ := hαS hy
      exact ⟨t, Finset.mem_preimage.2 hy⟩
    have hβK : (β : Set ℝ) ⊆ K := fun t ht ↦ by
      obtain ⟨t', ht'K, ht'_eq⟩ := hαS (Finset.mem_preimage.1 ht)
      rwa [← hf_inj ht'_eq]
    have hβcard : β.card ≤ n := by
      rwa [hα_eq, Finset.card_image_of_injective β hf_inj] at hαcard
    rw [hα_eq, constrainedDistortion_image_affineLine hP p v hv hβ_ne]
    gcongr
    exact constrainedQuantizationError_le hβ_ne hβK hβcard

/-- Image characterization of optimal codebooks along an affine line `t ↦ p + t • v`. -/
theorem isConstrainedOptimalSet_image_affineLine_iff [DecidableEq E] {n : ℕ} (hn : 1 ≤ n)
    {P : Measure E} [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) P)
    (p v : E) (hv : v ≠ 0) {K : Set ℝ} (hK : K.Nonempty) (β : Finset ℝ) :
    IsConstrainedOptimalSet n 2 P ((fun t ↦ p + t • v) '' K) (β.image fun t ↦ p + t • v) ↔
      IsConstrainedOptimalSet n 2 (P.map (affineProjCoord p v)) K β := by
  let f : ℝ → E := fun t ↦ p + t • v
  have hf_inj : Function.Injective f := injective_affineLine hv
  have hv_sq : (‖v‖ ^ 2) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  simp only [isConstrainedOptimalSet_iff, Finset.image_nonempty, Finset.coe_image]
  rw [Set.image_subset_image_iff hf_inj, Finset.card_image_of_injective β hf_inj]
  constructor
  · rintro ⟨hβ, hβK, hβcard, hdist⟩
    refine ⟨hβ, hβK, hβcard, ?_⟩
    rw [constrainedDistortion_image_affineLine hP p v hv hβ,
      constrainedQuantizationError_affineLine hn hP p v hv hK] at hdist
    exact mul_left_cancel₀ hv_sq (add_left_cancel hdist)
  · rintro ⟨hβ, hβK, hβcard, hdist⟩
    refine ⟨hβ, hβK, hβcard, ?_⟩
    rw [constrainedDistortion_image_affineLine hP p v hv hβ,
      constrainedQuantizationError_affineLine hn hP p v hv hK, hdist]

/-- Full characterization of `IsConstrainedOptimalSet` on an affine line constraint. -/
theorem isConstrainedOptimalSet_affineLine_iff [DecidableEq E] {n : ℕ} (hn : 1 ≤ n)
    {P : Measure E} [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) P)
    (p v : E) (hv : v ≠ 0) {K : Set ℝ} (hK : K.Nonempty) (α : Finset E) :
    IsConstrainedOptimalSet n 2 P ((fun t ↦ p + t • v) '' K) α ↔
      ∃ β : Finset ℝ, IsConstrainedOptimalSet n 2 (P.map (affineProjCoord p v)) K β ∧
        α = β.image fun t ↦ p + t • v := by
  classical
  let f : ℝ → E := fun t ↦ p + t • v
  have hf_inj : Function.Injective f := injective_affineLine hv
  constructor
  · intro hα
    let β : Finset ℝ := α.preimage f (hf_inj.injOn)
    have hα_eq : α = β.image f := by
      ext y
      simp only [β, Finset.mem_image, Finset.mem_preimage]
      constructor
      · intro hy
        obtain ⟨t, _, rfl⟩ := hα.subset hy
        exact ⟨t, hy, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ht
    refine ⟨β, ?_, hα_eq⟩
    rw [← isConstrainedOptimalSet_image_affineLine_iff hn hP p v hv hK β, ← hα_eq]
    exact hα
  · rintro ⟨β, hβ, rfl⟩
    exact (isConstrainedOptimalSet_image_affineLine_iff hn hP p v hv hK β).2 hβ

/-- Set-level equality `C_{n,2}(P; {p + t v : t ∈ K})` for affine line constraints. -/
theorem constrainedOptimalSets_affineLine [DecidableEq E] {n : ℕ} (hn : 1 ≤ n) {P : Measure E}
    [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) P) (p v : E)
    (hv : v ≠ 0) {K : Set ℝ} (hK : K.Nonempty) :
    constrainedOptimalSets n 2 P ((fun t ↦ p + t • v) '' K) =
      (fun β : Finset ℝ ↦ β.image fun t ↦ p + t • v) ''
        constrainedOptimalSets n 2 (P.map (affineProjCoord p v)) K := by
  ext α
  simp only [mem_constrainedOptimalSets_iff, Set.mem_image]
  rw [isConstrainedOptimalSet_affineLine_iff hn hP p v hv hK α]
  tauto

end MeasureReduction

end AffineLineReduction

/-! ### Cubic Bregman Gap, Endpoint Minimization, and Trigonometric Concavity -/

section BregmanAndTrig

/-- Elementary cubic Bregman identity `y^3 - c^3 - 3 c^2 (y - c) = (y - c)^2 (y + 2 c)`. -/
theorem cubic_bregman_gap (y c : ℝ) :
    y ^ 3 - c ^ 3 - 3 * c ^ 2 * (y - c) = (y - c) ^ 2 * (y + 2 * c) := by
  ring

/-- Nonnegativity of the cubic Bregman gap for `y, c ≥ 0`. -/
theorem cubic_bregman_gap_nonneg {y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c) :
    0 ≤ y ^ 3 - c ^ 3 - 3 * c ^ 2 * (y - c) := by
  rw [cubic_bregman_gap]
  exact mul_nonneg (sq_nonneg _) (by linarith)

/-- Equality characterization for the cubic Bregman gap when `y, c ≥ 0`. -/
theorem cubic_bregman_gap_eq_zero_iff {y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c) :
    y ^ 3 - c ^ 3 - 3 * c ^ 2 * (y - c) = 0 ↔ y = c := by
  rw [cubic_bregman_gap, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (rfl | h)
    · rfl
    · linarith
  · rintro rfl
    exact Or.inl rfl

private theorem sum_cube_sub_mean_eq {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (l : ι → ℝ) :
    let c := (∑ j ∈ s, l j) / s.card
    ∑ i ∈ s, l i ^ 3 - (∑ i ∈ s, l i) ^ 3 / (s.card : ℝ) ^ 2 =
      ∑ i ∈ s, (l i ^ 3 - c ^ 3 - 3 * c ^ 2 * (l i - c)) := by
  intro c
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_pos.ne'
  have hsum_c : ∑ i ∈ s, (l i - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp only [c]
    field_simp [hcard]
    ring
  calc ∑ i ∈ s, l i ^ 3 - (∑ i ∈ s, l i) ^ 3 / (s.card : ℝ) ^ 2
      = ∑ i ∈ s, l i ^ 3 - (s.card : ℝ) * c ^ 3 - 3 * c ^ 2 * ∑ i ∈ s, (l i - c) := by
        rw [hsum_c, mul_zero, sub_zero]
        dsimp only [c]
        field_simp [hcard]
    _ = ∑ i ∈ s, (l i ^ 3 - c ^ 3 - 3 * c ^ 2 * (l i - c)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]

/-- Cubic power-mean inequality `∑ l_i^3 ≥ (∑ l_i)^3 / |s|^2` for nonnegative weights. -/
theorem sum_cube_ge_div_sq {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {l : ι → ℝ}
    (hl : ∀ i ∈ s, 0 ≤ l i) :
    (∑ i ∈ s, l i) ^ 3 / (s.card : ℝ) ^ 2 ≤ ∑ i ∈ s, l i ^ 3 := by
  let c : ℝ := (∑ j ∈ s, l j) / s.card
  have hc : 0 ≤ c := div_nonneg (Finset.sum_nonneg hl) (Nat.cast_nonneg _)
  have hdiff := sum_cube_sub_mean_eq s hs l
  have hnonneg : 0 ≤ ∑ i ∈ s, (l i ^ 3 - c ^ 3 - 3 * c ^ 2 * (l i - c)) :=
    Finset.sum_nonneg fun i hi ↦ cubic_bregman_gap_nonneg (hl i hi) hc
  linarith

/-- Equality characterization for the cubic power-mean inequality. -/
theorem sum_cube_eq_div_sq_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {l : ι → ℝ}
    (hl : ∀ i ∈ s, 0 ≤ l i) :
    ∑ i ∈ s, l i ^ 3 = (∑ i ∈ s, l i) ^ 3 / (s.card : ℝ) ^ 2 ↔
      ∀ i ∈ s, l i = (∑ j ∈ s, l j) / s.card := by
  let c : ℝ := (∑ j ∈ s, l j) / s.card
  have hc : 0 ≤ c := div_nonneg (Finset.sum_nonneg hl) (Nat.cast_nonneg _)
  have hdiff := sum_cube_sub_mean_eq s hs l
  rw [← sub_eq_zero, hdiff, Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
    cubic_bregman_gap_nonneg (hl i hi) hc]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · exact (cubic_bregman_gap_eq_zero_iff (hl i hi) hc).1 (h i hi)
  · exact (cubic_bregman_gap_eq_zero_iff (hl i hi) hc).2 (h i hi)

/-- One-sided constrained endpoint error `F_d(t) = min_{u ≥ d} ∫_0^t (x - u)^2 dx`. -/
def endpointMinError (d t : ℝ) : ℝ :=
  if t ≤ 2 * d then (d ^ 3 + (t - d) ^ 3) / 3 else t ^ 3 / 12

/-- Definitional unfolding of `PaperLib.InformationTheory.endpointMinError`. -/
theorem endpointMinError_def (d t : ℝ) :
    endpointMinError d t = if t ≤ 2 * d then (d ^ 3 + (t - d) ^ 3) / 3 else t ^ 3 / 12 := by
  rfl

/-- Evaluation of `endpointMinError d t` on `t ≤ 2 * d`. -/
theorem endpointMinError_of_le {d t : ℝ} (h : t ≤ 2 * d) :
    endpointMinError d t = (d ^ 3 + (t - d) ^ 3) / 3 := by
  rw [endpointMinError_def]
  split_ifs
  rfl

/-- Evaluation of `endpointMinError d t` on `2 * d ≤ t`. -/
theorem endpointMinError_of_ge {d t : ℝ} (h : 2 * d ≤ t) :
    endpointMinError d t = t ^ 3 / 12 := by
  rw [endpointMinError_def]
  split_ifs with hle
  · have heq : t = 2 * d := le_antisymm hle h
    subst heq
    ring
  · rfl

/-- Endpoint error vanishes at interval length `0` when `0 ≤ d`. -/
@[simp, grind =]
theorem endpointMinError_zero {d : ℝ} (hd : 0 ≤ d) : endpointMinError d 0 = 0 := by
  rw [endpointMinError_of_le (by linarith)]
  ring

/-- Bregman derivative slope `f_d(c)` of `endpointMinError d` on `[d, ∞)`. -/
def endpointGapSlope (d c : ℝ) : ℝ :=
  if c ≤ 2 * d then (c - d) ^ 2 else c ^ 2 / 4

/-- Definitional unfolding of `PaperLib.InformationTheory.endpointGapSlope`. -/
theorem endpointGapSlope_def (d c : ℝ) :
    endpointGapSlope d c = if c ≤ 2 * d then (c - d) ^ 2 else c ^ 2 / 4 := by rfl

/-- Evaluation of `endpointGapSlope d c` on `c ≤ 2 * d`. -/
theorem endpointGapSlope_of_le {d c : ℝ} (h : c ≤ 2 * d) :
    endpointGapSlope d c = (c - d) ^ 2 := by
  rw [endpointGapSlope_def]
  split_ifs
  rfl

/-- Evaluation of `endpointGapSlope d c` on `2 * d ≤ c`. -/
theorem endpointGapSlope_of_ge {d c : ℝ} (h : 2 * d ≤ c) :
    endpointGapSlope d c = c ^ 2 / 4 := by
  rw [endpointGapSlope_def]
  split_ifs with hle
  · have heq : c = 2 * d := le_antisymm hle h
    subst heq
    ring
  · rfl

/-- Endpoint Bregman slope vanishes at `c = d` when `0 ≤ d`. -/
@[simp, grind =]
theorem endpointGapSlope_self {d : ℝ} (hd : 0 ≤ d) : endpointGapSlope d d = 0 := by
  rw [endpointGapSlope_of_le (by linarith), sub_self, zero_pow two_ne_zero]

/-- Exact evaluation of `∫ x in a..b, (x - u)^2` by the Fundamental Theorem of Calculus. -/
theorem intervalIntegral_sub_sq_eq (a b u : ℝ) :
    ∫ x in a..b, (x - u) ^ 2 = ((b - u) ^ 3 - (a - u) ^ 3) / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (t - u) ^ 3 / 3) ((x - u) ^ 2) x := fun x _ ↦ by
    have h1 := (HasDerivAt.pow ((hasDerivAt_id x).sub_const u) 3).div_const 3
    convert h1 using 1
    · ext t; simp
    · simp
  have hint : IntervalIntegrable (fun x : ℝ ↦ (x - u) ^ 2) volume a b :=
    ((continuous_id.sub continuous_const).pow 2).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Completing-the-square identity for `∫ x in 0..t, (x - u)^2`. -/
theorem intervalIntegral_zero_sub_sq_eq (t u : ℝ) :
    ∫ x in (0 : ℝ)..t, (x - u) ^ 2 = t * (u - t / 2) ^ 2 + t ^ 3 / 12 := by
  rw [intervalIntegral_sub_sq_eq]
  ring

/-- `endpointMinError d t` is a global lower bound for `∫ x in 0..t, (x - u)^2` over `u ≥ d`. -/
theorem endpointMinError_le_intervalIntegral {d t u : ℝ} (ht : 0 ≤ t) (hdu : d ≤ u) :
    endpointMinError d t ≤ ∫ x in (0 : ℝ)..t, (x - u) ^ 2 := by
  rw [intervalIntegral_zero_sub_sq_eq]
  rcases le_or_gt t (2 * d) with hle | hgt
  · rw [endpointMinError_of_le hle]
    have : t * (u - t / 2) ^ 2 + t ^ 3 / 12 - (d ^ 3 + (t - d) ^ 3) / 3 =
        t * ((u - d) ^ 2 + (u - d) * (2 * d - t)) := by ring
    have h1 : 0 ≤ (u - d) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (u - d) * (2 * d - t) := mul_nonneg (sub_nonneg.2 hdu) (sub_nonneg.2 hle)
    linarith [mul_nonneg ht (add_nonneg h1 h2)]
  · rw [endpointMinError_of_ge hgt.le]
    linarith [mul_nonneg ht (sq_nonneg (u - t / 2))]

/-- `u = max d (t / 2)` attains `endpointMinError d t` for all `d, t : ℝ`. -/
theorem endpointMinError_eq_intervalIntegral_max (d t : ℝ) :
    ∫ x in (0 : ℝ)..t, (x - max d (t / 2)) ^ 2 = endpointMinError d t := by
  rw [intervalIntegral_zero_sub_sq_eq]
  rcases le_or_gt t (2 * d) with hle | hgt
  · rw [endpointMinError_of_le hle, max_eq_left (by linarith)]
    ring
  · rw [endpointMinError_of_ge hgt.le, max_eq_right (by linarith)]
    ring

/-- Uniqueness characterization of the minimizer `u = max d (t / 2)` for `t > 0` and `u ≥ d`. -/
theorem endpointMinError_eq_intervalIntegral_iff {d t u : ℝ} (ht : 0 < t) (hdu : d ≤ u) :
    ∫ x in (0 : ℝ)..t, (x - u) ^ 2 = endpointMinError d t ↔ u = max d (t / 2) := by
  rw [intervalIntegral_zero_sub_sq_eq]
  rcases le_or_gt t (2 * d) with hle | hgt
  · rw [endpointMinError_of_le hle, max_eq_left (by linarith)]
    have hdiff : t * (u - t / 2) ^ 2 + t ^ 3 / 12 - (d ^ 3 + (t - d) ^ 3) / 3 =
        t * ((u - d) ^ 2 + (u - d) * (2 * d - t)) := by ring
    constructor
    · intro h
      have hprod : t * ((u - d) ^ 2 + (u - d) * (2 * d - t)) = 0 := by linarith
      have hsum : (u - d) ^ 2 + (u - d) * (2 * d - t) = 0 :=
        (mul_eq_zero.1 hprod).resolve_left ht.ne'
      have hsq : (u - d) ^ 2 = 0 := by
        nlinarith [sq_nonneg (u - d), mul_nonneg (sub_nonneg.2 hdu) (sub_nonneg.2 hle)]
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
    · rintro rfl
      ring
  · rw [endpointMinError_of_ge hgt.le, max_eq_right (by linarith)]
    constructor
    · intro h
      have hsq : t * (u - t / 2) ^ 2 = 0 := by linarith
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 hsq).resolve_left ht.ne'))
    · rintro rfl
      ring

/-- Global nonnegativity of the endpoint Bregman gap
`F_d(t) - F_d(c) - f_d(c) (t - c) ≥ 0` on `[d, ∞) × [d, ∞)` for `d ≥ 0`. -/
theorem endpointMinError_bregman_gap_nonneg {d t c : ℝ} (hd : 0 ≤ d) (ht : d ≤ t) (hc : d ≤ c) :
    0 ≤ endpointMinError d t - endpointMinError d c - endpointGapSlope d c * (t - c) := by
  rcases le_or_gt t (2 * d) with ht_le | ht_gt <;>
    rcases le_or_gt c (2 * d) with hc_le | hc_gt
  · rw [endpointMinError_of_le ht_le, endpointMinError_of_le hc_le, endpointGapSlope_of_le hc_le]
    have h3 : ((t - d) ^ 3 - (c - d) ^ 3 - 3 * (c - d) ^ 2 * ((t - d) - (c - d))) / 3 =
        (d ^ 3 + (t - d) ^ 3) / 3 - (d ^ 3 + (c - d) ^ 3) / 3 - (c - d) ^ 2 * (t - c) := by
      ring
    rw [← h3]
    exact div_nonneg (cubic_bregman_gap_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hc)) (by norm_num)
  · rw [endpointMinError_of_le ht_le, endpointMinError_of_ge hc_gt.le,
      endpointGapSlope_of_ge hc_gt.le]
    have hsplit : (d ^ 3 + (t - d) ^ 3) / 3 - c ^ 3 / 12 - c ^ 2 / 4 * (t - c) =
        ((t - d) ^ 3 - d ^ 3 - 3 * d ^ 2 * ((t - d) - d)) / 3 +
          ((2 * d) ^ 3 - c ^ 3 - 3 * c ^ 2 * (2 * d - c)) / 12 +
          (c ^ 2 / 4 - d ^ 2) * (2 * d - t) := by ring
    rw [hsplit]
    have h1 : 0 ≤ ((t - d) ^ 3 - d ^ 3 - 3 * d ^ 2 * ((t - d) - d)) / 3 :=
      div_nonneg (cubic_bregman_gap_nonneg (sub_nonneg.2 ht) hd) (by norm_num)
    have h2 : 0 ≤ ((2 * d) ^ 3 - c ^ 3 - 3 * c ^ 2 * (2 * d - c)) / 12 :=
      div_nonneg (cubic_bregman_gap_nonneg (by linarith) (by linarith)) (by norm_num)
    have h3 : 0 ≤ (c ^ 2 / 4 - d ^ 2) * (2 * d - t) :=
      mul_nonneg (by nlinarith) (sub_nonneg.2 ht_le)
    linarith
  · rw [endpointMinError_of_ge ht_gt.le, endpointMinError_of_le hc_le,
      endpointGapSlope_of_le hc_le]
    have hsplit : t ^ 3 / 12 - (d ^ 3 + (c - d) ^ 3) / 3 - (c - d) ^ 2 * (t - c) =
        (t ^ 3 - (2 * d) ^ 3 - 3 * (2 * d) ^ 2 * (t - 2 * d)) / 12 +
          (d ^ 3 - (c - d) ^ 3 - 3 * (c - d) ^ 2 * (d - (c - d))) / 3 +
          (d ^ 2 - (c - d) ^ 2) * (t - 2 * d) := by ring
    rw [hsplit]
    have h1 : 0 ≤ (t ^ 3 - (2 * d) ^ 3 - 3 * (2 * d) ^ 2 * (t - 2 * d)) / 12 :=
      div_nonneg (cubic_bregman_gap_nonneg (by linarith) (by linarith)) (by norm_num)
    have h2 : 0 ≤ (d ^ 3 - (c - d) ^ 3 - 3 * (c - d) ^ 2 * (d - (c - d))) / 3 :=
      div_nonneg (cubic_bregman_gap_nonneg hd (sub_nonneg.2 hc)) (by norm_num)
    have h3 : 0 ≤ (d ^ 2 - (c - d) ^ 2) * (t - 2 * d) :=
      mul_nonneg (by nlinarith [sub_nonneg.2 hc]) (sub_nonneg.2 ht_gt.le)
    linarith
  · rw [endpointMinError_of_ge ht_gt.le, endpointMinError_of_ge hc_gt.le,
      endpointGapSlope_of_ge hc_gt.le]
    have h12 : (t ^ 3 - c ^ 3 - 3 * c ^ 2 * (t - c)) / 12 =
        t ^ 3 / 12 - c ^ 3 / 12 - c ^ 2 / 4 * (t - c) := by ring
    rw [← h12]
    exact div_nonneg (cubic_bregman_gap_nonneg (by linarith) (by linarith)) (by norm_num)

/-- Equality characterization `t = c` for the endpoint Bregman gap on `[d, ∞) × [d, ∞)`. -/
theorem endpointMinError_bregman_gap_eq_zero_iff {d t c : ℝ} (hd : 0 ≤ d) (ht : d ≤ t)
    (hc : d ≤ c) :
    endpointMinError d t - endpointMinError d c - endpointGapSlope d c * (t - c) = 0 ↔ t = c := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases le_or_gt t (2 * d) with ht_le | ht_gt <;>
      rcases le_or_gt c (2 * d) with hc_le | hc_gt
    · rw [endpointMinError_of_le ht_le, endpointMinError_of_le hc_le,
        endpointGapSlope_of_le hc_le] at h
      have h3 : ((t - d) ^ 3 - (c - d) ^ 3 - 3 * (c - d) ^ 2 * ((t - d) - (c - d))) = 0 := by
        linarith
      have heq := (cubic_bregman_gap_eq_zero_iff (sub_nonneg.2 ht) (sub_nonneg.2 hc)).1 h3
      linarith
    · rw [endpointMinError_of_le ht_le, endpointMinError_of_ge hc_gt.le,
        endpointGapSlope_of_ge hc_gt.le] at h
      have : (d ^ 3 + (t - d) ^ 3) / 3 - c ^ 3 / 12 - c ^ 2 / 4 * (t - c) =
          ((t - d) ^ 3 - d ^ 3 - 3 * d ^ 2 * ((t - d) - d)) / 3 +
            ((2 * d) ^ 3 - c ^ 3 - 3 * c ^ 2 * (2 * d - c)) / 12 +
            (c ^ 2 / 4 - d ^ 2) * (2 * d - t) := by ring
      have h1 : 0 ≤ ((t - d) ^ 3 - d ^ 3 - 3 * d ^ 2 * ((t - d) - d)) / 3 :=
        div_nonneg (cubic_bregman_gap_nonneg (sub_nonneg.2 ht) hd) (by norm_num)
      have h2 : 0 ≤ ((2 * d) ^ 3 - c ^ 3 - 3 * c ^ 2 * (2 * d - c)) / 12 :=
        div_nonneg (cubic_bregman_gap_nonneg (by linarith) (by linarith)) (by norm_num)
      have h3 : 0 ≤ (c ^ 2 / 4 - d ^ 2) * (2 * d - t) :=
        mul_nonneg (by nlinarith) (sub_nonneg.2 ht_le)
      have h2z : ((2 * d) ^ 3 - c ^ 3 - 3 * c ^ 2 * (2 * d - c)) = 0 := by linarith
      have heq := (cubic_bregman_gap_eq_zero_iff (by linarith) (by linarith)).1 h2z
      linarith
    · rw [endpointMinError_of_ge ht_gt.le, endpointMinError_of_le hc_le,
        endpointGapSlope_of_le hc_le] at h
      have : t ^ 3 / 12 - (d ^ 3 + (c - d) ^ 3) / 3 - (c - d) ^ 2 * (t - c) =
          (t ^ 3 - (2 * d) ^ 3 - 3 * (2 * d) ^ 2 * (t - 2 * d)) / 12 +
            (d ^ 3 - (c - d) ^ 3 - 3 * (c - d) ^ 2 * (d - (c - d))) / 3 +
            (d ^ 2 - (c - d) ^ 2) * (t - 2 * d) := by ring
      have h1 : 0 ≤ (t ^ 3 - (2 * d) ^ 3 - 3 * (2 * d) ^ 2 * (t - 2 * d)) / 12 :=
        div_nonneg (cubic_bregman_gap_nonneg (by linarith) (by linarith)) (by norm_num)
      have h2 : 0 ≤ (d ^ 3 - (c - d) ^ 3 - 3 * (c - d) ^ 2 * (d - (c - d))) / 3 :=
        div_nonneg (cubic_bregman_gap_nonneg hd (sub_nonneg.2 hc)) (by norm_num)
      have h3 : 0 ≤ (d ^ 2 - (c - d) ^ 2) * (t - 2 * d) :=
        mul_nonneg (by nlinarith [sub_nonneg.2 hc]) (sub_nonneg.2 ht_gt.le)
      have h1z : (t ^ 3 - (2 * d) ^ 3 - 3 * (2 * d) ^ 2 * (t - 2 * d)) = 0 := by linarith
      have heq := (cubic_bregman_gap_eq_zero_iff (by linarith) (by linarith)).1 h1z
      linarith
    · rw [endpointMinError_of_ge ht_gt.le, endpointMinError_of_ge hc_gt.le,
        endpointGapSlope_of_ge hc_gt.le] at h
      have h12 : t ^ 3 - c ^ 3 - 3 * c ^ 2 * (t - c) = 0 := by linarith
      exact (cubic_bregman_gap_eq_zero_iff (by linarith) (by linarith)).1 h12
  · rintro rfl
    ring

/-- Concave Jensen inequality for `Real.sin` on `[0, π]`: for any `n ≥ 1` and angles
`θ i ∈ [0, π]` summing to `T`, `∑ i, Real.sin (θ i) ≤ n * Real.sin (T / n)`. -/
theorem sum_sin_le_of_mem_Icc {n : ℕ} (hn : 1 ≤ n) {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, θ i ∈ Set.Icc 0 Real.pi) :
    ∑ i : Fin n, Real.sin (θ i) ≤ n * Real.sin ((∑ i : Fin n, θ i) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let w : Fin n → ℝ := fun _ ↦ (1 : ℝ) / n
  have hw_nonneg : ∀ i ∈ Finset.univ, 0 ≤ w i := fun _ _ ↦ by positivity
  have hw_sum : ∑ i ∈ Finset.univ, w i = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
  have hjensen := ConcaveOn.le_map_sum strictConcaveOn_sin_Icc.concaveOn hw_nonneg hw_sum
    (fun i _ ↦ hθ i)
  have havg : ∑ i : Fin n, w i • θ i = (∑ i : Fin n, θ i) / n := by
    simp only [w, smul_eq_mul, ← Finset.mul_sum]
    ring
  have havg_sin : ∑ i : Fin n, w i • Real.sin (θ i) = (∑ i : Fin n, Real.sin (θ i)) / n := by
    simp only [w, smul_eq_mul, ← Finset.mul_sum]
    ring
  rw [havg, havg_sin] at hjensen
  rwa [div_le_iff₀' hn_pos] at hjensen

/-- Equality characterization for `sum_sin_le_of_mem_Icc`: equality holds if and only if all
angles `θ i` equal the mean `(∑ j, θ j) / n`. -/
theorem sum_sin_eq_iff_of_mem_Icc {n : ℕ} (hn : 1 ≤ n) {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, θ i ∈ Set.Icc 0 Real.pi) :
    ∑ i : Fin n, Real.sin (θ i) = n * Real.sin ((∑ i : Fin n, θ i) / n) ↔
      ∀ i : Fin n, θ i = (∑ j : Fin n, θ j) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let w : Fin n → ℝ := fun _ ↦ (1 : ℝ) / n
  have hw_pos : ∀ i ∈ Finset.univ, 0 < w i := fun _ _ ↦ by positivity
  have hw_sum : ∑ i ∈ Finset.univ, w i = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
  have hiff := StrictConcaveOn.map_sum_eq_iff strictConcaveOn_sin_Icc hw_pos hw_sum
    (fun i _ ↦ hθ i)
  have havg : ∑ i : Fin n, w i • θ i = (∑ i : Fin n, θ i) / n := by
    simp only [w, smul_eq_mul, ← Finset.mul_sum]
    ring
  have havg_sin : ∑ i : Fin n, w i • Real.sin (θ i) = (∑ i : Fin n, Real.sin (θ i)) / n := by
    simp only [w, smul_eq_mul, ← Finset.mul_sum]
    ring
  rw [havg, havg_sin, eq_comm, div_eq_iff hn_pos.ne', mul_comm] at hiff
  simpa only [Finset.mem_univ, forall_true_left, eq_comm] using hiff

/-- Circle quantizer sine-sum inequality: for `n ≥ 1` and nonnegative central angles `δ : Fin n → ℝ`
summing to `2 * π`, `∑ i, Real.sin (δ i / 2) ≤ n * Real.sin (π / n)`. -/
theorem sum_sin_half_le_of_sum_eq_two_pi {n : ℕ} (hn : 1 ≤ n) {δ : Fin n → ℝ}
    (hδ_nonneg : ∀ i : Fin n, 0 ≤ δ i) (hδ_sum : ∑ i : Fin n, δ i = 2 * Real.pi) :
    ∑ i : Fin n, Real.sin (δ i / 2) ≤ n * Real.sin (Real.pi / n) := by
  have hθ : ∀ i : Fin n, δ i / 2 ∈ Set.Icc 0 Real.pi := fun i ↦ by
    have hle : δ i ≤ 2 * Real.pi := by
      rw [← hδ_sum]
      exact Finset.single_le_sum (fun j _ ↦ hδ_nonneg j) (Finset.mem_univ i)
    exact ⟨by linarith [hδ_nonneg i], by linarith⟩
  have hsum_half : ∑ i : Fin n, δ i / 2 = Real.pi := by
    rw [← Finset.sum_div, hδ_sum]
    ring
  simpa only [hsum_half] using sum_sin_le_of_mem_Icc hn hθ

/-- Equality characterization for circle quantizers:
`∑ i, Real.sin (δ i / 2) = n * Real.sin (π / n)` if and only if `∀ i, δ i = 2 * π / n`. -/
theorem sum_sin_half_eq_iff_of_sum_eq_two_pi {n : ℕ} (hn : 1 ≤ n) {δ : Fin n → ℝ}
    (hδ_nonneg : ∀ i : Fin n, 0 ≤ δ i) (hδ_sum : ∑ i : Fin n, δ i = 2 * Real.pi) :
    ∑ i : Fin n, Real.sin (δ i / 2) = n * Real.sin (Real.pi / n) ↔
      ∀ i : Fin n, δ i = 2 * Real.pi / n := by
  have hθ : ∀ i : Fin n, δ i / 2 ∈ Set.Icc 0 Real.pi := fun i ↦ by
    have hle : δ i ≤ 2 * Real.pi := by
      rw [← hδ_sum]
      exact Finset.single_le_sum (fun j _ ↦ hδ_nonneg j) (Finset.mem_univ i)
    exact ⟨by linarith [hδ_nonneg i], by linarith⟩
  have hsum_half : ∑ i : Fin n, δ i / 2 = Real.pi := by
    rw [← Finset.sum_div, hδ_sum]
    ring
  have hiff := sum_sin_eq_iff_of_mem_Icc hn hθ
  rw [hsum_half] at hiff
  rw [hiff]
  refine forall_congr' fun i ↦ ?_
  rw [div_eq_iff (two_ne_zero), mul_comm, mul_div_assoc]

end BregmanAndTrig

end PaperLib.InformationTheory

end
