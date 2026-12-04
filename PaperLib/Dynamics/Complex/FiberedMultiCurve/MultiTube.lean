module

public import PaperLib.Dynamics.Complex.FiberedMultiCurve.Stability

/-!
# Attracting Multi-Tubes and Basins of Attraction

Attracting invariant multi-tubes and openness of basins of attraction for continuous fibered
polynomial dynamics over irrational circle rotations:

1. **Attracting multi-tubes**: existence of forward-invariant open multi-tubes decomposing over each
   fiber into $n$ pairwise disjoint open disks with exponential contraction
   (`PaperLib.Dynamics.exists_attractingMultiTube`), via truncated dominated convergence and
   Birkhoff telescoping weights (`1 ≤ n`).
2. **Basins of attraction**: characterization of `PaperLib.Dynamics.multiCurveBasin` as
   $\bigcup_{m \ge 0} P^{-[m]}(\mathcal{T})$
   (`PaperLib.Dynamics.multiCurveBasin_eq_iUnion_preimage`) and openness
   (`PaperLib.Dynamics.isOpen_multiCurveBasin`).

## Main declarations

- `PaperLib.Dynamics.exists_attractingMultiTube`, `PaperLib.Dynamics.multiCurveBasin`,
  `PaperLib.Dynamics.mem_multiCurveBasin_iff`,
  `PaperLib.Dynamics.multiCurveBasin_eq_iUnion_preimage`,
  `PaperLib.Dynamics.isOpen_multiCurveBasin`

## References

- J. Milnor, *Dynamics in One Complex Variable*, Vieweg+Teubner Verlag, Wiesbaden, 2000,
  doi:10.1007/978-3-663-08092-3.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, doi:10.1017/cbo9780511809187.
- O. Sester, *Hyperbolicité des polynômes fibrés*, Bull. Soc. Math. France **127** (1999),
  393–428, doi:10.24033/bsmf.2354.
- T. H. Jäger and J. Stark, *Towards a classification for quasiperiodically forced circle
  homeomorphisms*, J. London Math. Soc. **73** (2006), 727–744, doi:10.1112/s0024610706022782.
- M. Ponce, *Towards a semi-local study of parabolic invariant curves for fibered holomorphic
  maps*, Ergodic Theory Dynam. Systems **32** (2011), 2056–2070, doi:10.1017/s0143385711000708.
-/

public section

open Filter Function MeasureTheory Metric Polynomial Set Topology

namespace PaperLib.Dynamics

/-! ### Attracting multi-tubes and openness of the basin of attraction -/

section MultiTubeAndBasin

private lemma exists_contracting_weight {n : ℕ} (hn : 1 ≤ n)
    {p : UnitAddCircle → ℂ[X]} (hp : IsContinuousFibredPoly p)
    {α : ℝ} (hα : Irrational α) {γt : UnitAddCircle → ℂ} (hγt : Continuous γt)
    (τ : Fin n)
    (hint : (∀ θ : UnitAddCircle,
        (Polynomial.derivative (p (circleCovering n θ))).eval (γt θ) = 0) ∨
      HasIntegrableCurveMultiplier (fun θ ↦ p (circleCovering n θ)) γt)
    (hκ : multiCurveMultiplier n p γt < 1) :
    ∃ (r : UnitAddCircle → ℝ) (c : ℝ),
      Continuous r ∧ (∀ θ : UnitAddCircle, 0 < r θ) ∧ 0 < c ∧ c < 1 ∧
        ∀ θ : UnitAddCircle,
          ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)‖ * r θ ≤
            c * r (θ + liftedStepAngle n α τ) := by
  let lam : UnitAddCircle → ℂ := fun θ ↦
    (Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)
  by_cases h0 : ∀ θ : UnitAddCircle, lam θ = 0
  · refine ⟨fun _ ↦ 1, 1 / 2, continuous_const, fun _ ↦ zero_lt_one, by norm_num, by norm_num,
      fun θ ↦ ?_⟩
    have hlam0 : (Polynomial.derivative (p (circleCovering n θ))).eval (γt θ) = 0 := h0 θ
    rw [hlam0]
    norm_num
  · have hint_L1 : HasIntegrableCurveMultiplier (fun θ ↦ p (circleCovering n θ)) γt :=
      hint.resolve_left h0
    have hlam_cont : Continuous lam :=
      (hp.comp_circleCovering n).continuous_derivative_eval.comp
        (continuous_id.prodMk hγt)
    have hlog_neg : ∫ θ : UnitAddCircle, Real.log ‖lam θ‖ ∂AddCircle.haarAddCircle < 0 := by
      rw [← Real.exp_lt_one_iff,
        ← multiCurveMultiplier_eq_exp_of_hasIntegrableCurveMultiplier hint_L1]
      exact hκ
    let δ : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (m + 1)
    have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ by positivity
    have hδ_lt_one : ∀ m : ℕ, δ m < 1 := fun m ↦
      pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero m)
    let f : ℕ → UnitAddCircle → ℝ := fun m θ ↦ Real.log (max ‖lam θ‖ (δ m))
    have hf_cont : ∀ m : ℕ, Continuous (f m) := fun m ↦
      (hlam_cont.norm.max continuous_const).log fun θ ↦
        (lt_of_lt_of_le (hδ_pos m) (le_max_right _ _)).ne'
    let Z : Set UnitAddCircle := {θ : UnitAddCircle | lam θ = 0}
    have hZ_meas : MeasurableSet Z := (isClosed_eq hlam_cont continuous_const).measurableSet
    have hint_compl : IntegrableOn
        (fun θ : UnitAddCircle ↦ Real.log ‖lam θ‖) Zᶜ AddCircle.haarAddCircle :=
      hint_L1.integrable.integrableOn
    have hZ_zero : ∫ θ in Z, Real.log ‖lam θ‖ ∂AddCircle.haarAddCircle = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ ?_
      have hlam0 : lam θ = 0 := hθ
      simp [hlam0]
    have hcompl_eq : ∫ θ in Zᶜ, Real.log ‖lam θ‖ ∂AddCircle.haarAddCircle =
        ∫ θ : UnitAddCircle, Real.log ‖lam θ‖ ∂AddCircle.haarAddCircle := by
      have hadd := MeasureTheory.integral_add_compl hZ_meas hint_L1.integrable
      linarith
    have hbound_dom : ∀ m : ℕ, ∀ᵐ θ ∂AddCircle.haarAddCircle.restrict Zᶜ,
        ‖f m θ‖ ≤ ‖Real.log ‖lam θ‖‖ := by
      intro m
      filter_upwards [ae_restrict_mem hZ_meas.compl] with θ hθ
      have hne_θ : lam θ ≠ 0 := hθ
      have hnorm_pos : 0 < ‖lam θ‖ := norm_pos_iff.mpr hne_θ
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hge : 1 ≤ ‖lam θ‖
      · have hmax : max ‖lam θ‖ (δ m) = ‖lam θ‖ :=
          max_eq_left (le_trans (hδ_lt_one m).le hge)
        simp [f, hmax]
      · push Not at hge
        have hmax_le : max ‖lam θ‖ (δ m) ≤ 1 := max_le hge.le (hδ_lt_one m).le
        have hlog_le_zero : Real.log (max ‖lam θ‖ (δ m)) ≤ 0 :=
          Real.log_nonpos (le_trans hnorm_pos.le (le_max_left _ _)) hmax_le
        have hlog_ge : Real.log ‖lam θ‖ ≤ Real.log (max ‖lam θ‖ (δ m)) :=
          Real.log_le_log hnorm_pos (le_max_left _ _)
        rw [abs_of_nonpos hlog_le_zero, abs_of_nonpos (Real.log_nonpos hnorm_pos.le hge.le)]
        linarith
    have hlim_dom : ∀ᵐ θ ∂AddCircle.haarAddCircle.restrict Zᶜ,
        Tendsto (fun m : ℕ ↦ f m θ) atTop (nhds (Real.log ‖lam θ‖)) := by
      filter_upwards [ae_restrict_mem hZ_meas.compl] with θ hθ
      have hnorm_pos : 0 < ‖lam θ‖ := norm_pos_iff.mpr hθ
      have hδ_lim : Tendsto δ atTop (nhds 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa [δ] using (tendsto_add_atTop_iff_nat 1).mpr h1
      have hmax_lim : Tendsto (fun m : ℕ ↦ max ‖lam θ‖ (δ m)) atTop (nhds (max ‖lam θ‖ 0)) :=
        tendsto_const_nhds.max hδ_lim
      rw [max_eq_left hnorm_pos.le] at hmax_lim
      exact (Real.continuousAt_log hnorm_pos.ne').tendsto.comp hmax_lim
    have htend := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun θ : UnitAddCircle ↦ ‖Real.log ‖lam θ‖‖)
      (fun m ↦ (hf_cont m).aestronglyMeasurable) hint_compl.norm hbound_dom hlim_dom
    rw [hcompl_eq] at htend
    obtain ⟨m, hm⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hlog_neg))
    have hm_neg : ∫ θ in Zᶜ, f m θ ∂AddCircle.haarAddCircle < 0 := hm m le_rfl
    have hZ_nonpos : ∫ θ in Z, f m θ ∂AddCircle.haarAddCircle ≤ 0 := by
      refine MeasureTheory.setIntegral_nonpos hZ_meas fun θ hθ ↦ ?_
      have hlam0 : lam θ = 0 := hθ
      have hmax_eq : max ‖lam θ‖ (δ m) = δ m := by simp [hlam0, (hδ_pos m).le]
      simp only [f, hmax_eq]
      exact Real.log_nonpos (hδ_pos m).le (hδ_lt_one m).le
    have hf_int : Integrable (f m) AddCircle.haarAddCircle :=
      (hf_cont m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfull_neg : ∫ θ : UnitAddCircle, f m θ ∂AddCircle.haarAddCircle < 0 := by
      have hadd := MeasureTheory.integral_add_compl hZ_meas hf_int
      linarith
    let L : ℝ := (∫ θ : UnitAddCircle, f m θ ∂AddCircle.haarAddCircle) / 2
    have hlt : ∫ θ : UnitAddCircle, f m θ ∂AddCircle.haarAddCircle < L := by
      dsimp only [L]
      linarith
    obtain ⟨g, hg⟩ := exists_continuous_birkhoffWeight_lt
      (addOrderOf_liftedStepAngle_eq_zero hn hα τ) ⟨f m, hf_cont m⟩ hlt
    have hL_neg : L < 0 := by
      dsimp only [L]
      linarith
    refine ⟨fun θ ↦ Real.exp (g θ), Real.exp L, Real.continuous_exp.comp g.continuous,
      fun θ ↦ Real.exp_pos (g θ), Real.exp_pos L, Real.exp_lt_one_iff.mpr hL_neg, fun θ ↦ ?_⟩
    have hstep1 : ‖lam θ‖ ≤ Real.exp (f m θ) := by
      rw [Real.exp_log (lt_of_lt_of_le (hδ_pos m) (le_max_right _ _))]
      exact le_max_left _ _
    have hstep2 : Real.exp (f m θ) * Real.exp (g θ) ≤
        Real.exp L * Real.exp (g (θ + liftedStepAngle n α τ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      have hgθ : f m θ + g θ - g (θ + liftedStepAngle n α τ) < L := hg θ
      exact Real.exp_le_exp.mpr (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos (g θ)).le) hstep2

private def polyRemBound (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | m + 2 => (r + 1) * polyRemBound r (m + 1) + ((m + 1 : ℕ) : ℝ) * r ^ m

private lemma polyRemBound_nonneg {r : ℝ} (hr : 0 ≤ r) (m : ℕ) : 0 ≤ polyRemBound r m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    cases m with
    | zero => exact le_rfl
    | succ k =>
      rw [polyRemBound]
      positivity

private lemma continuous_polyRemBound {X : Type*} [TopologicalSpace X]
    (u : X → ℝ) (hu : Continuous u) (m : ℕ) : Continuous fun x ↦ polyRemBound (u x) m := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    cases m with
    | zero => exact continuous_const
    | succ k =>
      simp only [polyRemBound]
      exact ((hu.add continuous_const).mul ih).add (continuous_const.mul (hu.pow k))

private lemma norm_pow_add_sub_le (w h : ℂ) (hh : ‖h‖ ≤ 1) (m : ℕ) :
    ‖(w + h) ^ m - w ^ m - (m : ℂ) * w ^ (m - 1) * h‖ ≤ polyRemBound ‖w‖ m * ‖h‖ ^ 2 := by
  induction m with
  | zero => simp [polyRemBound]
  | succ m ih =>
    cases m with
    | zero => simp [polyRemBound]
    | succ k =>
      have hid : (w + h) ^ (k + 2) - w ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * w ^ (k + 1) * h =
          (w + h) * ((w + h) ^ (k + 1) - w ^ (k + 1) - ((k + 1 : ℕ) : ℂ) * w ^ k * h) +
            ((k + 1 : ℕ) : ℂ) * w ^ k * h ^ 2 := by
        push_cast
        ring
      rw [show k + 2 - 1 = k + 1 by rfl, hid]
      have htri := norm_add_le
        ((w + h) * ((w + h) ^ (k + 1) - w ^ (k + 1) - ((k + 1 : ℕ) : ℂ) * w ^ k * h))
        (((k + 1 : ℕ) : ℂ) * w ^ k * h ^ 2)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow] at htri
      have hwh : ‖w + h‖ ≤ ‖w‖ + 1 := le_trans (norm_add_le w h) (add_le_add_right hh ‖w‖)
      have hterm1 : ‖w + h‖ * ‖(w + h) ^ (k + 1) - w ^ (k + 1) - ((k + 1 : ℕ) : ℂ) * w ^ k * h‖ ≤
          (‖w‖ + 1) * (polyRemBound ‖w‖ (k + 1) * ‖h‖ ^ 2) := by
        refine mul_le_mul hwh (by simpa using ih) (norm_nonneg _) (by positivity)
      rw [polyRemBound]
      linarith

private lemma exists_uniform_poly_quadratic_remainder {n : ℕ}
    {p : UnitAddCircle → ℂ[X]} (hp : IsContinuousFibredPoly p)
    {γt : UnitAddCircle → ℂ} (hγt : Continuous γt) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (θ : UnitAddCircle) (h : ℂ), ‖h‖ ≤ 1 →
      ‖(p (circleCovering n θ)).eval (γt θ + h) -
        (p (circleCovering n θ)).eval (γt θ) -
        (Polynomial.derivative (p (circleCovering n θ))).eval (γt θ) * h‖ ≤ M * ‖h‖ ^ 2 := by
  obtain ⟨⟨D, hD⟩, hcoeff⟩ := hp
  let B : UnitAddCircle → ℝ := fun θ ↦
    ∑ m ∈ Finset.range (D + 1), ‖(p (circleCovering n θ)).coeff m‖ * polyRemBound ‖γt θ‖ m
  have hB_cont : Continuous B := by
    have hterm : ∀ m : ℕ, Continuous fun θ : UnitAddCircle ↦
        ‖(p (circleCovering n θ)).coeff m‖ * polyRemBound ‖γt θ‖ m :=
      fun m ↦ ((hcoeff m).comp (continuous_circleCovering n)).norm.mul
        (continuous_polyRemBound (fun θ ↦ ‖γt θ‖) hγt.norm m)
    dsimp only [B]
    fun_prop
  obtain ⟨θ_max, _, hθ_max⟩ := isCompact_univ.exists_isMaxOn
    (⟨0, Set.mem_univ 0⟩ : (Set.univ : Set UnitAddCircle).Nonempty) hB_cont.continuousOn
  have hB_nonneg : 0 ≤ B θ_max :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (norm_nonneg _) (polyRemBound_nonneg (norm_nonneg _) m)
  refine ⟨B θ_max, hB_nonneg, fun θ h hh ↦ ?_⟩
  let P : ℂ[X] := p (circleCovering n θ)
  have hP_deg : P.natDegree < D + 1 := Nat.lt_succ_of_le (hD _)
  have hev1 : P.eval (γt θ + h) =
      ∑ m ∈ Finset.range (D + 1), P.coeff m * (γt θ + h) ^ m :=
    Polynomial.eval_eq_sum_range' hP_deg (γt θ + h)
  have hev0 : P.eval (γt θ) =
      ∑ m ∈ Finset.range (D + 1), P.coeff m * (γt θ) ^ m :=
    Polynomial.eval_eq_sum_range' hP_deg (γt θ)
  have hderiv : (Polynomial.derivative P).eval (γt θ) * h =
      ∑ m ∈ Finset.range (D + 1), P.coeff m * ((m : ℂ) * (γt θ) ^ (m - 1) * h) := by
    rw [Finset.sum_range_succ']
    have hzero : P.coeff 0 * (((0 : ℕ) : ℂ) * (γt θ) ^ (0 - 1) * h) = 0 := by simp
    rw [hzero, add_zero]
    rcases D with _ | D'
    · have hP0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero (hD _)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hP0]
      simp
    · have hdP_deg : (Polynomial.derivative P).natDegree < D' + 1 := by
        have h1 : (Polynomial.derivative P).natDegree ≤ P.natDegree - 1 :=
          Polynomial.natDegree_derivative_le P
        omega
      rw [Polynomial.eval_eq_sum_range' hdP_deg (γt θ), Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Polynomial.coeff_derivative]
      push_cast
      ring
  have hdiff_eq : P.eval (γt θ + h) - P.eval (γt θ) - (Polynomial.derivative P).eval (γt θ) * h =
      ∑ m ∈ Finset.range (D + 1),
        P.coeff m * ((γt θ + h) ^ m - (γt θ) ^ m - (m : ℂ) * (γt θ) ^ (m - 1) * h) := by
    rw [hev1, hev0, hderiv]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    ‖P.eval (γt θ + h) - P.eval (γt θ) - (Polynomial.derivative P).eval (γt θ) * h‖
      = ‖∑ m ∈ Finset.range (D + 1),
          P.coeff m * ((γt θ + h) ^ m - (γt θ) ^ m - (m : ℂ) * (γt θ) ^ (m - 1) * h)‖ := by
        rw [hdiff_eq]
    _ ≤ ∑ m ∈ Finset.range (D + 1),
          ‖P.coeff m * ((γt θ + h) ^ m - (γt θ) ^ m - (m : ℂ) * (γt θ) ^ (m - 1) * h)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (D + 1), ‖P.coeff m‖ * (polyRemBound ‖γt θ‖ m * ‖h‖ ^ 2) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_pow_add_sub_le (γt θ) h hh m) (norm_nonneg _)
    _ = B θ * ‖h‖ ^ 2 := by
        simp_rw [← mul_assoc, ← Finset.sum_mul, B, P]
    _ ≤ B θ_max * ‖h‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hθ_max (Set.mem_univ θ)) (sq_nonneg _)

private lemma exists_min_pos_of_continuous_pos {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] (f : X → ℝ) (hf : Continuous f) (hpos : ∀ x : X, 0 < f x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : X, m ≤ f x := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  exact ⟨f x₀, hpos x₀, fun x ↦ hx₀ (Set.mem_univ x)⟩

private lemma exists_branch_separation {n : ℕ} (hn : 1 ≤ n) {γt : UnitAddCircle → ℂ}
    (hγt : Continuous γt) (hinj : Function.Injective (multiCurveMap n γt)) :
    ∃ d : ℝ, 0 < d ∧ ∀ (θ : UnitAddCircle) (j k : Fin n), j ≠ k →
      d ≤ dist (γt (θ + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))
        (γt (θ + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle))) := by
  by_cases hn1 : n = 1
  · subst hn1
    exact ⟨1, zero_lt_one, fun _ j k hjk ↦ absurd (Subsingleton.elim j k) hjk⟩
  · have hn2 : 2 ≤ n := by omega
    let P : Type := {p : Fin n × Fin n // p.1 ≠ p.2}
    have hP_ne : Nonempty P := ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
    have hP_fin : Finite P := Subtype.finite
    let distPair : P → UnitAddCircle → ℝ := fun p θ ↦
      dist (γt (θ + (((p.1.1 : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))
        (γt (θ + (((p.1.2 : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)))
    have hpair_pos : ∀ p : P, ∃ d_p : ℝ, 0 < d_p ∧ ∀ θ : UnitAddCircle, d_p ≤ distPair p θ := by
      intro p
      have hcont : Continuous (distPair p) :=
        (hγt.comp (continuous_add_const _)).dist
          (hγt.comp (continuous_add_const _))
      refine exists_min_pos_of_continuous_pos (distPair p) hcont fun θ ↦ ?_
      rw [dist_pos]
      intro heq
      apply p.2
      have hcov : ∀ j : Fin n,
          circleCovering n (θ + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) =
            circleCovering n θ := fun j ↦ by
        have hmem : θ + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle) ∈
            circleCovering n ⁻¹' {circleCovering n θ} := by
          rw [preimage_circleCovering_eq_range hn θ]
          exact ⟨j, rfl⟩
        exact Set.mem_singleton_iff.mp (Set.mem_preimage.mp hmem)
      have hmap : multiCurveMap n γt (θ + (((p.1.1 : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) =
          multiCurveMap n γt (θ + (((p.1.2 : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) := by
        rw [multiCurveMap_apply, multiCurveMap_apply, hcov p.1.1, hcov p.1.2, heq]
      have harg := add_left_cancel (hinj hmap)
      obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub
        (((p.1.1 : ℕ) : ℝ) / (n : ℝ)) (((p.1.2 : ℕ) : ℝ) / (n : ℝ))).mp harg
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub : ((p.1.1 : ℤ) - (p.1.2 : ℤ)) = (n : ℤ) * m := by
        field_simp [hn0] at hm
        have hm' : ((p.1.1 : ℤ) : ℝ) - ((p.1.2 : ℤ) : ℝ) = ((n : ℤ) : ℝ) * (m : ℝ) := by
          simpa [sub_eq_add_neg, mul_comm] using hm
        exact_mod_cast hm'
      have hk1 : (p.1.1 : ℤ) < n := Int.ofNat_lt.mpr p.1.1.isLt
      have hk2 : (p.1.2 : ℤ) < n := Int.ofNat_lt.mpr p.1.2.isLt
      have hm0 : m = 0 := by nlinarith
      subst hm0
      exact Fin.ext (by omega)
    choose d_p hd_pos hd_le using hpair_pos
    let F : Fintype P := Fintype.ofFinite P
    obtain ⟨p₀, _, hp₀⟩ := Finset.univ.exists_min_image d_p Finset.univ_nonempty
    exact ⟨d_p p₀, hd_pos p₀, fun θ j k hjk ↦
      le_trans (hp₀ ⟨(j, k), hjk⟩ (Finset.mem_univ _)) (hd_le ⟨(j, k), hjk⟩ θ)⟩

private lemma exists_min_pos_pair {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (f : X → ℝ) (hf : Continuous f) (hpos : ∀ x : X, 0 < f x) :
    ∃ rmin rmax : ℝ, 0 < rmin ∧ rmin ≤ rmax ∧ ∀ x : X, rmin ≤ f x ∧ f x ≤ rmax := by
  obtain ⟨rmin, hrmin, hle⟩ := exists_min_pos_of_continuous_pos f hf hpos
  obtain ⟨x₁, _, hx₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  exact ⟨rmin, f x₁, hrmin, hle x₁, fun x ↦ ⟨hle x, hx₁ (Set.mem_univ x)⟩⟩

/-- Existence of an attracting open multi-tube around an attracting invariant $n$-curve
(`1 ≤ n`) over an irrational rotation:
1. $\mathcal{T} \subseteq \mathbb{T}^1 \times \mathbb{C}$ is open and contains $\Gamma$.
2. $\mathcal{T}$ is forward-invariant under $P(\theta, z) = (\theta + \alpha, p_\theta(z))$.
3. Every point in $\mathcal{T}$ converges exponentially to $\Gamma$ under $P$.
4. For every $\theta \in \mathbb{T}^1$, the fiber $\mathcal{T}_\theta$ is the union of $n$
   pairwise disjoint open balls centered at the $n$ points of $\Gamma_\theta$. -/
theorem exists_attractingMultiTube {n : ℕ} (hn : 1 ≤ n)
    {p : UnitAddCircle → ℂ[X]} (hp : IsContinuousFibredPoly p)
    {α : ℝ} (hα : Irrational α) {Γ : Set (UnitAddCircle × ℂ)}
    (hΓ : IsAttractingMultiCurve n p α Γ) :
    ∃ (T : Set (UnitAddCircle × ℂ)) (C₀ θ₀ : ℝ),
      IsOpen T ∧ Γ ⊆ T ∧ (∀ q ∈ T, fibredPolySkew p α q ∈ T) ∧
        0 < C₀ ∧ 0 < θ₀ ∧ θ₀ < 1 ∧
        (∀ q ∈ T, ∀ m : ℕ, Metric.infDist ((fibredPolySkew p α)^[m] q) Γ ≤ C₀ * θ₀ ^ m) ∧
        ∀ θ : UnitAddCircle, ∃ (z : Fin n → ℂ) (ρ : Fin n → ℝ),
          Pairwise (Disjoint on fun k ↦ Metric.ball (z k) (ρ k)) ∧
          (∀ k : Fin n, 0 < ρ k ∧ (θ, z k) ∈ Γ) ∧
          {w : ℂ | (θ, w) ∈ T} = ⋃ k : Fin n, Metric.ball (z k) (ρ k) := by
  rcases hΓ with ⟨_, γt, τ, hinj, rfl, ⟨hγt, hinv⟩, hint, hκ⟩
  have hinv' : ∀ θ : UnitAddCircle,
      (p (circleCovering n θ)).eval (γt θ) = γt (θ + liftedStepAngle n α τ) := fun θ ↦ by
    simpa using hinv θ
  obtain ⟨r, c, hr_cont, hr_pos, hc₀, hc₁, hbound⟩ :=
    exists_contracting_weight hn hp hα hγt τ hint hκ
  obtain ⟨M, hM₀, hrem⟩ := exists_uniform_poly_quadratic_remainder (n := n) hp hγt
  obtain ⟨rmin, rmax, hrmin, hmin_le, hr_range⟩ := exists_min_pos_pair r hr_cont hr_pos
  have hrmax_pos : 0 < rmax := lt_of_lt_of_le hrmin hmin_le
  have hrmax : 0 ≤ rmax := hrmax_pos.le
  obtain ⟨dmin, hdmin, hsep⟩ := exists_branch_separation hn hγt hinj
  let denom : ℝ := 1 + rmax + M * rmax ^ 2 / rmin + 2 * rmax / dmin
  have hdenom_pos : 0 < denom := by positivity
  let ε : ℝ := min 1 ((1 - c) / 2) / denom
  have hε_pos : 0 < ε := div_pos (lt_min zero_lt_one (by linarith)) hdenom_pos
  have hε_le_one : ε ≤ 1 / denom := div_le_div_of_nonneg_right (min_le_left _ _) hdenom_pos.le
  have hε_le_c : ε ≤ ((1 - c) / 2) / denom :=
    div_le_div_of_nonneg_right (min_le_right _ _) hdenom_pos.le
  have hε_rmax : ε * rmax ≤ 1 := by
    calc
      ε * rmax ≤ (1 / denom) * rmax := mul_le_mul_of_nonneg_right hε_le_one hrmax
      _ ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one hdenom_pos]
        have : 0 ≤ 1 + M * rmax ^ 2 / rmin + 2 * rmax / dmin := by positivity
        linarith
  have hε_quad : M * ε * rmax ^ 2 / rmin ≤ (1 - c) / 2 := by
    by_cases hM_eq : M = 0
    · simp [hM_eq]; linarith
    · have hterm_nonneg : 0 ≤ M * rmax ^ 2 / rmin := by positivity
      calc
        M * ε * rmax ^ 2 / rmin = ε * (M * rmax ^ 2 / rmin) := by ring
        _ ≤ (((1 - c) / 2) / denom) * (M * rmax ^ 2 / rmin) :=
          mul_le_mul_of_nonneg_right hε_le_c hterm_nonneg
        _ = ((1 - c) / 2) * ((M * rmax ^ 2 / rmin) / denom) := by ring
        _ ≤ ((1 - c) / 2) * 1 := by
          refine mul_le_mul_of_nonneg_left ((div_le_one hdenom_pos).mpr ?_) (by linarith)
          have : 0 ≤ 1 + rmax + 2 * rmax / dmin := by positivity
          linarith
        _ = (1 - c) / 2 := mul_one _
  have hε_sep : 2 * ε * rmax ≤ dmin := by
    have hterm_pos : 0 < 2 * rmax / dmin := by positivity
    have h1 : ε * (2 * rmax / dmin) ≤ 1 := by
      calc
        ε * (2 * rmax / dmin) ≤ (1 / denom) * (2 * rmax / dmin) :=
          mul_le_mul_of_nonneg_right hε_le_one hterm_pos.le
        _ ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one hdenom_pos]
          have : 0 ≤ 1 + rmax + M * rmax ^ 2 / rmin := by positivity
          linarith
    calc
      2 * ε * rmax = (ε * (2 * rmax / dmin)) * dmin := by field_simp [hdmin.ne']
      _ ≤ 1 * dmin := mul_le_mul_of_nonneg_right h1 hdmin.le
      _ = dmin := one_mul dmin
  let Ttilde : Set (UnitAddCircle × ℂ) :=
    {q : UnitAddCircle × ℂ | ‖q.2 - γt q.1‖ < ε * r q.1}
  have hTtilde_open : IsOpen Ttilde :=
    isOpen_lt (continuous_snd.sub (hγt.comp continuous_fst)).norm
      (continuous_const.mul (hr_cont.comp continuous_fst))
  let T : Set (UnitAddCircle × ℂ) := fibredCovering n '' Ttilde
  have hT_open : IsOpen T := isOpenMap_fibredCovering hn Ttilde hTtilde_open
  have hΓ_sub : multiCurveSet n γt ⊆ T := by
    rintro q ⟨θ, rfl⟩
    refine ⟨(θ, γt θ), ?_, rfl⟩
    simp [Ttilde, mul_pos hε_pos (hr_pos θ)]
  let Ftilde : UnitAddCircle × ℂ → UnitAddCircle × ℂ :=
    liftedFibredSkew n (fun θ z ↦ (p θ).eval z) α τ
  have hFtilde_comm : ∀ q : UnitAddCircle × ℂ,
      fibredCovering n (Ftilde q) = fibredPolySkew p α (fibredCovering n q) :=
    fun q ↦ fibredCovering_comp_liftedFibredSkew hn (fun θ z ↦ (p θ).eval z) α τ q
  have hFtilde_iter : ∀ (m : ℕ) (q : UnitAddCircle × ℂ),
      fibredCovering n (Ftilde^[m] q) = (fibredPolySkew p α)^[m] (fibredCovering n q) := by
    intro m
    induction m with
    | zero => intro q; rfl
    | succ m ih =>
      intro q
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hFtilde_comm, ih]
  have hFtilde_step : ∀ (t : UnitAddCircle) (w : ℂ) {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ‖w - γt t‖ ≤ s * (ε * r t) →
      ‖(Ftilde (t, w)).2 - γt (Ftilde (t, w)).1‖ ≤
        ((1 + c) / 2) * s * (ε * r (Ftilde (t, w)).1) := by
    intro t w s _hs₀ hs₁ hw
    simp only [Ftilde, liftedFibredSkew_apply]
    set h : ℂ := w - γt t
    have hw_eq : w = γt t + h := (add_sub_cancel (γt t) w).symm
    have hεrt_nonneg : 0 ≤ ε * r t := mul_nonneg hε_pos.le (hr_pos t).le
    have hh1 : ‖h‖ ≤ 1 := calc
      ‖h‖ ≤ s * (ε * r t) := hw
      _ ≤ 1 * (ε * rmax) := mul_le_mul hs₁
        (mul_le_mul_of_nonneg_left (hr_range t).2 hε_pos.le) hεrt_nonneg zero_le_one
      _ = ε * rmax := one_mul _
      _ ≤ 1 := hε_rmax
    have hdiff : (p (circleCovering n t)).eval w - γt (t + liftedStepAngle n α τ) =
        ((p (circleCovering n t)).eval (γt t + h) -
          (p (circleCovering n t)).eval (γt t) -
          (Polynomial.derivative (p (circleCovering n t))).eval (γt t) * h) +
          (Polynomial.derivative (p (circleCovering n t))).eval (γt t) * h := by
      rw [hw_eq, hinv' t]
      ring
    rw [hdiff]
    have htri := norm_add_le
      ((p (circleCovering n t)).eval (γt t + h) -
        (p (circleCovering n t)).eval (γt t) -
        (Polynomial.derivative (p (circleCovering n t))).eval (γt t) * h)
      ((Polynomial.derivative (p (circleCovering n t))).eval (γt t) * h)
    rw [norm_mul] at htri
    have hquad_le : M * ‖h‖ ≤ ((1 - c) / 2) * (r (t + liftedStepAngle n α τ) / r t) := by
      have h1 : M * ‖h‖ ≤ M * ε * rmax := calc
        M * ‖h‖ ≤ M * (s * (ε * r t)) := mul_le_mul_of_nonneg_left hw hM₀
        _ ≤ M * (1 * (ε * rmax)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hs₁ (mul_le_mul_of_nonneg_left (hr_range t).2 hε_pos.le)
            hεrt_nonneg zero_le_one) hM₀
        _ = M * ε * rmax := by ring
      have h2 : M * ε * rmax = (M * ε * rmax ^ 2 / rmin) * (rmin / rmax) := by
        field_simp [hrmin.ne', hrmax_pos.ne']
      have h3 : rmin / rmax ≤ r (t + liftedStepAngle n α τ) / r t :=
        div_le_div₀ (hr_pos _).le (hr_range (t + liftedStepAngle n α τ)).1 (hr_pos t) (hr_range t).2
      calc
        M * ‖h‖ ≤ M * ε * rmax := h1
        _ = (M * ε * rmax ^ 2 / rmin) * (rmin / rmax) := h2
        _ ≤ ((1 - c) / 2) * (r (t + liftedStepAngle n α τ) / r t) :=
          mul_le_mul hε_quad h3 (div_nonneg hrmin.le hrmax) (by linarith)
    have hlin_le : ‖(Polynomial.derivative (p (circleCovering n t))).eval (γt t)‖ ≤
        c * (r (t + liftedStepAngle n α τ) / r t) := by
      rw [mul_div_assoc', le_div_iff₀ (hr_pos t)]
      exact hbound t
    calc
      ‖(p (circleCovering n t)).eval (γt t + h) - (p (circleCovering n t)).eval (γt t) -
          (Polynomial.derivative (p (circleCovering n t))).eval (γt t) * h +
          (Polynomial.derivative (p (circleCovering n t))).eval (γt t) * h‖
        ≤ M * ‖h‖ ^ 2 +
            ‖(Polynomial.derivative (p (circleCovering n t))).eval (γt t)‖ * ‖h‖ :=
          le_trans htri (add_le_add (hrem t h hh1) le_rfl)
      _ = (‖(Polynomial.derivative (p (circleCovering n t))).eval (γt t)‖ + M * ‖h‖) * ‖h‖ := by
          ring
      _ ≤ (c * (r (t + liftedStepAngle n α τ) / r t) +
            ((1 - c) / 2) * (r (t + liftedStepAngle n α τ) / r t)) * (s * (ε * r t)) := by
          refine mul_le_mul (add_le_add hlin_le hquad_le) hw (norm_nonneg _) ?_
          exact add_nonneg (mul_nonneg hc₀.le (div_nonneg (hr_pos _).le (hr_pos _).le))
            (mul_nonneg (by linarith) (div_nonneg (hr_pos _).le (hr_pos _).le))
      _ = ((1 + c) / 2) * s * (ε * r (t + liftedStepAngle n α τ)) := by
          field_simp [(hr_pos t).ne']
          ring
  have hFtilde_Ttilde : ∀ q ∈ Ttilde, Ftilde q ∈ Ttilde := by
    rintro ⟨t, w⟩ hq
    simp only [Ttilde, mem_ofPred_eq] at hq ⊢
    have hle := hFtilde_step t w zero_le_one le_rfl (by simpa using hq.le)
    rw [mul_one] at hle
    exact lt_of_le_of_lt hle (mul_lt_of_lt_one_left
      (mul_pos hε_pos (hr_pos (Ftilde (t, w)).1)) (by linarith))
  have hT_inv : ∀ q ∈ T, fibredPolySkew p α q ∈ T := by
    rintro q ⟨q₀, hq₀, rfl⟩
    rw [← hFtilde_comm]
    exact ⟨Ftilde q₀, hFtilde_Ttilde q₀ hq₀, rfl⟩
  have hFtilde_contract : ∀ (m : ℕ) (q₀ : UnitAddCircle × ℂ), q₀ ∈ Ttilde →
      ‖(Ftilde^[m] q₀).2 - γt (Ftilde^[m] q₀).1‖ ≤ ((1 + c) / 2) ^ m * (ε * rmax) := by
    intro m q₀ hq₀
    have hind : ‖(Ftilde^[m] q₀).2 - γt (Ftilde^[m] q₀).1‖ ≤
        ((1 + c) / 2) ^ m * (ε * r (Ftilde^[m] q₀).1) := by
      induction m with
      | zero => simpa [Ttilde] using hq₀.le
      | succ m ih =>
        rw [Function.iterate_succ_apply' Ftilde m q₀, pow_succ']
        exact hFtilde_step (Ftilde^[m] q₀).1 (Ftilde^[m] q₀).2 (by positivity)
          (pow_le_one₀ (by positivity) (by linarith)) ih
    exact le_trans hind (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hr_range _).2 hε_pos.le) (by positivity))
  refine ⟨T, ε * rmax, (1 + c) / 2, hT_open, hΓ_sub, hT_inv, mul_pos hε_pos hrmax_pos,
    by linarith, by linarith, fun q hq m ↦ ?_, fun θ ↦ ?_⟩
  · obtain ⟨q₀, hq₀, rfl⟩ := hq
    rw [← hFtilde_iter m q₀]
    have hgPt_mem : multiCurveMap n γt (Ftilde^[m] q₀).1 ∈ multiCurveSet n γt :=
      Set.mem_range_self _
    have hdist : dist (fibredCovering n (Ftilde^[m] q₀))
        (multiCurveMap n γt (Ftilde^[m] q₀).1) ≤ (ε * rmax) * ((1 + c) / 2) ^ m := by
      rw [Prod.dist_eq, fibredCovering_apply, multiCurveMap_apply, dist_self,
        max_eq_right dist_nonneg, dist_eq_norm, mul_comm (ε * rmax)]
      exact hFtilde_contract m q₀ hq₀
    exact le_trans (Metric.infDist_le_dist_of_mem hgPt_mem) hdist
  · obtain ⟨θ₀, rfl⟩ := surjective_circleCovering hn θ
    let θk : Fin n → UnitAddCircle := fun k ↦ θ₀ + (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)
    refine ⟨fun k ↦ γt (θk k), fun k ↦ ε * r (θk k), ?_, fun k ↦ ?_, ?_⟩
    · intro j k hjk
      refine Metric.ball_disjoint_ball ?_
      calc
        ε * r (θk j) + ε * r (θk k)
          ≤ ε * rmax + ε * rmax :=
            add_le_add (mul_le_mul_of_nonneg_left (hr_range _).2 hε_pos.le)
              (mul_le_mul_of_nonneg_left (hr_range _).2 hε_pos.le)
        _ = 2 * ε * rmax := by ring
        _ ≤ dmin := hε_sep
        _ ≤ dist (γt (θk j)) (γt (θk k)) := hsep θ₀ j k hjk
    · refine ⟨mul_pos hε_pos (hr_pos (θk k)), θk k, ?_⟩
      have hmem : θk k ∈ circleCovering n ⁻¹' {circleCovering n θ₀} := by
        rw [preimage_circleCovering_eq_range hn θ₀]
        exact ⟨k, rfl⟩
      rw [multiCurveMap_apply, Set.mem_preimage.mp hmem]
    · ext w
      simp only [mem_ofPred_eq, T, mem_image, Ttilde, Prod.ext_iff, mem_iUnion, Metric.mem_ball,
        dist_eq_norm]
      constructor
      · rintro ⟨⟨t, w'⟩, hw', ht, rfl⟩
        have hmem : t ∈ circleCovering n ⁻¹' {circleCovering n θ₀} := by
          simpa [fibredCovering_apply] using ht
        rw [preimage_circleCovering_eq_range hn θ₀] at hmem
        obtain ⟨k, rfl⟩ := hmem
        exact ⟨k, hw'⟩
      · rintro ⟨k, hk⟩
        have hmem : θk k ∈ Set.range (fun j : Fin n ↦
            θ₀ + (((j : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)) := ⟨k, rfl⟩
        rw [← preimage_circleCovering_eq_range hn θ₀] at hmem
        exact ⟨(θk k, w), hk, hmem, rfl⟩

/-- Basin of attraction $\mathcal{A}(\Gamma) = \{q \in \mathbb{T}^1 \times \mathbb{C} \mid
\mathrm{dist}(P^{[m]}(q), \Gamma) \to 0\}$ of a multi-curve $\Gamma$ under $P$. -/
@[expose]
noncomputable def multiCurveBasin (p : UnitAddCircle → ℂ[X]) (α : ℝ)
    (Γ : Set (UnitAddCircle × ℂ)) : Set (UnitAddCircle × ℂ) :=
  {q : UnitAddCircle × ℂ |
    Tendsto (fun m : ℕ ↦ Metric.infDist ((fibredPolySkew p α)^[m] q) Γ) atTop (nhds 0)}

/-- Membership characterization for `PaperLib.Dynamics.multiCurveBasin`. -/
@[simp, grind =]
lemma mem_multiCurveBasin_iff {p : UnitAddCircle → ℂ[X]} {α : ℝ}
    {Γ : Set (UnitAddCircle × ℂ)} {q : UnitAddCircle × ℂ} :
    q ∈ multiCurveBasin p α Γ ↔
      Tendsto (fun m : ℕ ↦ Metric.infDist ((fibredPolySkew p α)^[m] q) Γ) atTop (nhds 0) :=
  Iff.rfl

private lemma exists_infDist_lt_subset_of_isCompact {X : Type*} [PseudoMetricSpace X]
    {K U : Set X} (hK : IsCompact K) (hKne : K.Nonempty) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : X, Metric.infDist x K < η → x ∈ U := by
  have hball : ∀ g ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.ball g (2 * r) ⊆ U := by
    intro g hg
    obtain ⟨R, hR, hBR⟩ := Metric.isOpen_iff.mp hU g (hKU hg)
    exact ⟨R / 2, half_pos hR, fun y hy ↦ hBR (by simpa [two_mul] using hy)⟩
  choose r hr_pos hr_sub using fun g : K ↦ hball g.1 g.2
  have hcov : K ⊆ ⋃ g : K, Metric.ball g.1 (r g) :=
    fun g hg ↦ Set.mem_iUnion.mpr ⟨⟨g, hg⟩, Metric.mem_ball_self (hr_pos ⟨g, hg⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun g : K ↦ Metric.ball g.1 (r g))
    (fun g ↦ Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨g, hg⟩ := hKne
    have hmem := hs hg
    simp [hemp] at hmem
  obtain ⟨g₀, _, hmin⟩ := s.exists_min_image r hs_ne
  refine ⟨r g₀, hr_pos g₀, fun x hx ↦ ?_⟩
  obtain ⟨g, hgK, hxg⟩ := hK.exists_infDist_eq_dist hKne x
  have hg_cov := hs hgK
  simp only [Set.mem_iUnion, exists_prop] at hg_cov
  obtain ⟨gᵢ, hgᵢs, hggᵢ⟩ := hg_cov
  have hdist_i : dist x gᵢ.1 < 2 * r gᵢ := by
    calc
      dist x gᵢ.1 ≤ dist x g + dist g gᵢ.1 := dist_triangle x g gᵢ.1
      _ = Metric.infDist x K + dist g gᵢ.1 := by rw [hxg]
      _ < r g₀ + r gᵢ := add_lt_add hx (Metric.mem_ball.mp hggᵢ)
      _ ≤ r gᵢ + r gᵢ := add_le_add (hmin gᵢ hgᵢs) le_rfl
      _ = 2 * r gᵢ := (two_mul (r gᵢ)).symm
  exact hr_sub gᵢ (Metric.mem_ball.mpr hdist_i)

/-- Characterization of `PaperLib.Dynamics.multiCurveBasin` as
$\bigcup_{m \ge 0} P^{-[m]}(\mathcal{T})$ for any open neighborhood $\mathcal{T}$ of $\Gamma$
contained in $\mathcal{A}(\Gamma)$ (in particular, any forward-invariant attracting open
multi-tube around $\Gamma$). -/
theorem multiCurveBasin_eq_iUnion_preimage {n : ℕ}
    {p : UnitAddCircle → ℂ[X]} {α : ℝ} {Γ : Set (UnitAddCircle × ℂ)}
    (hΓ : IsAttractingMultiCurve n p α Γ)
    {T : Set (UnitAddCircle × ℂ)} (hT_open : IsOpen T) (hΓ_sub : Γ ⊆ T)
    (hT_basin : T ⊆ multiCurveBasin p α Γ) :
    multiCurveBasin p α Γ = ⋃ m : ℕ, (fibredPolySkew p α)^[m] ⁻¹' T := by
  rcases hΓ with ⟨_, γt, _, _, rfl, ⟨hγt, _⟩, _, _⟩
  have hK_comp : IsCompact (multiCurveSet n γt) :=
    _root_.isCompact_range (continuous_multiCurveMap hγt)
  have hK_ne : (multiCurveSet n γt).Nonempty := ⟨multiCurveMap n γt 0, Set.mem_range_self 0⟩
  obtain ⟨η, hη_pos, hη_sub⟩ :=
    exists_infDist_lt_subset_of_isCompact hK_comp hK_ne hT_open hΓ_sub
  ext q
  simp only [mem_multiCurveBasin_iff, Set.mem_iUnion, Set.mem_preimage]
  constructor
  · intro htend
    obtain ⟨m, hm⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hη_pos))
    exact ⟨m, hη_sub _ (hm m le_rfl)⟩
  · rintro ⟨m₀, hm₀⟩
    rw [← tendsto_add_atTop_iff_nat m₀]
    simp_rw [Function.iterate_add_apply]
    exact mem_multiCurveBasin_iff.mp (hT_basin hm₀)

/-- Openness of the basin of attraction `PaperLib.Dynamics.multiCurveBasin` for an attracting
invariant $n$-curve over an irrational rotation. -/
theorem isOpen_multiCurveBasin {n : ℕ} (hn : 1 ≤ n)
    {p : UnitAddCircle → ℂ[X]} (hp : IsContinuousFibredPoly p)
    {α : ℝ} (hα : Irrational α) {Γ : Set (UnitAddCircle × ℂ)}
    (hΓ : IsAttractingMultiCurve n p α Γ) :
    IsOpen (multiCurveBasin p α Γ) := by
  obtain ⟨T, C₀, θ₀, hT_open, hΓ_sub, _, _, hθ₀, hθ₁, hcontract, _⟩ :=
    exists_attractingMultiTube hn hp hα hΓ
  have hT_basin : T ⊆ multiCurveBasin p α Γ := by
    intro q hq
    rw [mem_multiCurveBasin_iff]
    have hgeom : Tendsto (fun k : ℕ ↦ C₀ * θ₀ ^ k) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀.le hθ₁)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ hcontract q hq k)
  rw [multiCurveBasin_eq_iUnion_preimage hΓ hT_open hΓ_sub hT_basin]
  exact isOpen_iUnion fun m ↦ hT_open.preimage ((continuous_fibredPolySkew hp α).iterate m)

end MultiTubeAndBasin

end PaperLib.Dynamics
