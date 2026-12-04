module

public import PaperLib.NumberTheory.Farey.BoxAsymptotics

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.TietzeExtension

/-!
# Equidistribution of Consecutive Farey Denominator Pairs

This module establishes the unconditional Boca--Cobeli--Zaharescu (2000) weak-$*$ equidistribution
theorem for normalized consecutive Farey denominator pairs
$\varpi_Q(r) = (q(r) / Q, q(\sigma_Q(r)) / Q)$ restricted to arbitrary closed subintervals
$[\alpha, \beta] \subseteq [0, 1]$ with $\alpha < \beta$:

- **Weak-$*$ convergence in `ProbabilityMeasure (ℝ × ℝ)`**:
  `MeasureTheory.ProbabilityMeasure.tendsto_fareyNeighbor_Icc` and
  `MeasureTheory.ProbabilityMeasure.tendsto_fareyClosedNeighbor_Icc` showing that both the
  half-open and closed empirical neighbor probability measures converge weakly to
  `MeasureTheory.ProbabilityMeasure.fareyTriangle`;
- **Continuous and `ContinuousOn (closure fareyTriangle)` integral convergence**:
  `MeasureTheory.tendsto_integral_fareyNeighborMeasure_Icc_bcf`,
  `MeasureTheory.tendsto_integral_fareyClosedNeighborMeasure_Icc_bcf`,
  `MeasureTheory.isCompact_closure_fareyTriangle`,
  `MeasureTheory.integrable_fareyTriangleMeasure_of_continuousOn`,
  `MeasureTheory.integral_fareyTriangleMeasure`,
  `MeasureTheory.tendsto_integral_fareyNeighborMeasure_Icc_of_continuousOn`,
  `MeasureTheory.tendsto_integral_fareyClosedNeighborMeasure_Icc_of_continuousOn`,
  `MeasureTheory.tendsto_integral_fareyNeighborMeasure_Icc_of_continuous`, and
  `MeasureTheory.tendsto_integral_fareyClosedNeighborMeasure_Icc_of_continuous`;
- **Portmanteau continuity-set convergence**:
  `MeasureTheory.tendsto_fareyNeighborMeasure_Icc_of_null_frontier`,
  `MeasureTheory.tendsto_fareyNeighborMeasure_real_Icc_of_null_frontier`,
  `MeasureTheory.tendsto_fareyClosedNeighborMeasure_Icc_of_null_frontier`, and
  `MeasureTheory.tendsto_fareyClosedNeighborMeasure_real_Icc_of_null_frontier`.

## Main declarations

- `MeasureTheory.ProbabilityMeasure.tendsto_fareyNeighbor_Icc`,
  `MeasureTheory.ProbabilityMeasure.tendsto_fareyClosedNeighbor_Icc`
- `MeasureTheory.isCompact_closure_fareyTriangle`,
  `MeasureTheory.integrable_fareyTriangleMeasure_of_continuousOn`,
  `MeasureTheory.integral_fareyTriangleMeasure`
- `MeasureTheory.tendsto_integral_fareyNeighborMeasure_Icc_bcf`,
  `MeasureTheory.tendsto_integral_fareyClosedNeighborMeasure_Icc_bcf`,
  `MeasureTheory.tendsto_integral_fareyNeighborMeasure_Icc_of_continuousOn`,
  `MeasureTheory.tendsto_integral_fareyClosedNeighborMeasure_Icc_of_continuousOn`,
  `MeasureTheory.tendsto_integral_fareyNeighborMeasure_Icc_of_continuous`,
  `MeasureTheory.tendsto_integral_fareyClosedNeighborMeasure_Icc_of_continuous`
- `MeasureTheory.tendsto_fareyNeighborMeasure_Icc_of_null_frontier`,
  `MeasureTheory.tendsto_fareyNeighborMeasure_real_Icc_of_null_frontier`,
  `MeasureTheory.tendsto_fareyClosedNeighborMeasure_Icc_of_null_frontier`,
  `MeasureTheory.tendsto_fareyClosedNeighborMeasure_real_Icc_of_null_frontier`
-/

@[expose] public section

open scoped ENNReal NNReal BoundedContinuousFunction Topology

/-! ### Weak-$*$ Equidistribution and Portmanteau Theorems -/

namespace MeasureTheory

private lemma eventually_fareySubintervalCount_Icc_pos {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) :
    ∀ᶠ Q : ℕ in Filter.atTop, 0 < Rat.fareySubintervalCount (Set.Icc α β) Q := by
  have hlim : 0 < 3 / Real.pi ^ 2 * (β - α) := by positivity
  have ht := Rat.tendsto_fareySubintervalCount_Icc_div_sq hα hαβ.le hβ
  filter_upwards [ht.eventually (Ioi_mem_nhds hlim), Filter.eventually_ge_atTop 1] with Q hQ _
  by_contra hnot
  have h0 : Rat.fareySubintervalCount (Set.Icc α β) Q = 0 := Nat.eq_zero_of_not_pos hnot
  rw [h0, Nat.cast_zero, zero_div] at hQ
  linarith [Set.mem_Ioi.mp hQ]

private lemma tendsto_fareySubintervalCount_Icc_atTop {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun Q : ℕ ↦ (Rat.fareySubintervalCount (Set.Icc α β) Q : ℝ))
      Filter.atTop Filter.atTop := by
  have hL : 0 < 3 / Real.pi ^ 2 * (β - α) := by positivity
  have ht := Rat.tendsto_fareySubintervalCount_Icc_div_sq hα hαβ.le hβ
  have hQ2 : Filter.Tendsto (fun Q : ℕ ↦ (Q : ℝ) ^ 2) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
    exact le_self_pow₀ (Nat.one_le_cast.mpr hQ) (by decide)
  refine (Filter.Tendsto.pos_mul_atTop hL ht hQ2).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  field_simp [hQpos.ne']

/-- **Theorem (`\label{thm:farey-neighbor-weak-convergence}`, part 1, half-open)**: for
$0 \le \alpha < \beta \le 1$, `MeasureTheory.ProbabilityMeasure.fareyNeighbor` converges weakly in
`ProbabilityMeasure (ℝ × ℝ)` to `MeasureTheory.ProbabilityMeasure.fareyTriangle`. -/
theorem ProbabilityMeasure.tendsto_fareyNeighbor_Icc {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun Q : ℕ ↦ ProbabilityMeasure.fareyNeighbor Q (Set.Icc α β))
      Filter.atTop (nhds ProbabilityMeasure.fareyTriangle) := by
  let S : Set (Set (ℝ × ℝ)) := {s | ∃ a₁ b₁ a₂ b₂ : ℝ, s = Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂}
  have hS : IsPiSystem S := by
    rintro _ ⟨a₁, b₁, a₂, b₂, rfl⟩ _ ⟨c₁, d₁, c₂, d₂, rfl⟩ _
    exact ⟨max a₁ c₁, min b₁ d₁, max a₂ c₂, min b₂ d₂, by
      rw [Set.prod_inter_prod, Set.Ioc_inter_Ioc, Set.Ioc_inter_Ioc]⟩
  have hmeas : ∀ s ∈ S, MeasurableSet s := by
    rintro _ ⟨a₁, b₁, a₂, b₂, rfl⟩; exact measurableSet_Ioc.prod measurableSet_Ioc
  have hnhd : ∀ (u : Set (ℝ × ℝ)), IsOpen u → ∀ x ∈ u, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ u := by
    intro u hu x hx
    rcases Metric.isOpen_iff.mp hu x hx with ⟨ε, hε, hball⟩
    let s : Set (ℝ × ℝ) :=
      Set.Ioc (x.1 - ε / 2) (x.1 + ε / 2) ×ˢ Set.Ioc (x.2 - ε / 2) (x.2 + ε / 2)
    refine ⟨s, ⟨x.1 - ε / 2, x.1 + ε / 2, x.2 - ε / 2, x.2 + ε / 2, rfl⟩, ?_, ?_⟩
    · exact Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨⟨sub_lt_self x.1 (half_pos hε), lt_add_of_pos_right x.1 (half_pos hε)⟩,
         ⟨sub_lt_self x.2 (half_pos hε), lt_add_of_pos_right x.2 (half_pos hε)⟩⟩)
        (Set.prod_mono Set.Ioo_subset_Ioc_self Set.Ioo_subset_Ioc_self)
    · intro y hy; refine hball (Metric.mem_ball.mpr ?_)
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt
        ((abs_le.mpr ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩).trans_lt (half_lt_self hε))
        ((abs_le.mpr ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩).trans_lt (half_lt_self hε))
  refine hS.tendsto_probabilityMeasure_of_tendsto_of_mem hmeas hnhd ?_
  rintro _ ⟨a₁, b₁, a₂, b₂, rfl⟩
  rw [← NNReal.tendsto_coe,
    ← ProbabilityMeasure.measureReal_eq_coe_coeFn ProbabilityMeasure.fareyTriangle,
    ProbabilityMeasure.toMeasure_fareyTriangle]
  have hL_ne : 3 / Real.pi ^ 2 * (β - α) ≠ 0 := by positivity
  have hnum := Rat.tendsto_fareyNeighborBoxCard_div_sq
    (u₁ := a₁) (v₁ := b₁) (u₂ := a₂) (v₂ := b₂) hα hαβ.le hβ
  have hden := Rat.tendsto_fareySubintervalCount_Icc_div_sq hα hαβ.le hβ
  have hdiv : Filter.Tendsto
      (fun Q : ℕ ↦
        ((Rat.fareyNeighborBoxCard Q (Set.Icc α β) (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂) : ℝ) /
            (Q : ℝ) ^ 2) /
          ((Rat.fareySubintervalCount (Set.Icc α β) Q : ℝ) / (Q : ℝ) ^ 2))
      Filter.atTop (nhds (fareyTriangleMeasure.real (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂))) := by
    have hd := hnum.div hden hL_ne
    rw [mul_div_cancel_left₀ _ hL_ne] at hd
    exact hd
  refine hdiv.congr' ?_
  filter_upwards [eventually_fareySubintervalCount_Icc_pos hα hαβ hβ,
    Filter.eventually_ge_atTop 1] with Q hpos hQ
  have hQ_ne : (Q : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_pos.mpr hQ).ne'
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn,
    ProbabilityMeasure.toMeasure_fareyNeighbor_of_pos hpos,
    fareyNeighborMeasure_real_eq_fareyNeighborBoxCard_div hpos]
  field_simp [hQ_ne]

/-- **Theorem (`\label{thm:farey-neighbor-weak-convergence}`, part 2, half-open
`BoundedContinuousFunction`)**: for $0 \le \alpha < \beta \le 1$ and $f : \mathbb{R}^2 \to_b
\mathbb{R}$, $\int_{\mathbb{R}^2} f\,d\rho_{Q, [\alpha, \beta]} \to \int_{\mathbb{R}^2} f\,dm$.
-/
theorem tendsto_integral_fareyNeighborMeasure_Icc_bcf {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) (f : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    Filter.Tendsto (fun Q : ℕ ↦ ∫ x, f x ∂fareyNeighborMeasure Q (Set.Icc α β))
      Filter.atTop (nhds (∫ x, f x ∂fareyTriangleMeasure)) := by
  have hprob := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (ProbabilityMeasure.tendsto_fareyNeighbor_Icc hα hαβ hβ)) f
  rw [ProbabilityMeasure.toMeasure_fareyTriangle] at hprob
  refine hprob.congr' ?_
  filter_upwards [eventually_fareySubintervalCount_Icc_pos hα hαβ hβ] with Q hpos
  rw [ProbabilityMeasure.toMeasure_fareyNeighbor_of_pos hpos]

/-- **Theorem (`\label{thm:farey-neighbor-weak-convergence}`, part 2, closed
`BoundedContinuousFunction`)**: for $0 \le \alpha < \beta \le 1$ and $f : \mathbb{R}^2 \to_b
\mathbb{R}$,
$\int_{\mathbb{R}^2} f\,d\overline{\rho}_{Q, [\alpha, \beta]} \to \int_{\mathbb{R}^2} f\,dm$. -/
theorem tendsto_integral_fareyClosedNeighborMeasure_Icc_bcf {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) (f : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    Filter.Tendsto (fun Q : ℕ ↦ ∫ x, f x ∂fareyClosedNeighborMeasure Q (Set.Icc α β))
      Filter.atTop (nhds (∫ x, f x ∂fareyTriangleMeasure)) := by
  have hopen := tendsto_integral_fareyNeighborMeasure_Icc_bcf hα hαβ hβ f
  have hinv_N : Filter.Tendsto
      (fun Q : ℕ ↦ (2 * ‖f‖) / (Rat.fareySubintervalCount (Set.Icc α β) Q : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_fareySubintervalCount_Icc_atTop hα hαβ hβ)
  have hdiff : Filter.Tendsto
      (fun Q : ℕ ↦
        (∫ x, f x ∂fareyClosedNeighborMeasure Q (Set.Icc α β)) -
          (∫ x, f x ∂fareyNeighborMeasure Q (Set.Icc α β)))
      Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv_N
    filter_upwards [eventually_fareySubintervalCount_Icc_pos hα hαβ hβ] with Q hpos
    simpa [Real.norm_eq_abs] using abs_integral_fareyClosedNeighborMeasure_sub_bcf_le hpos f
  simpa using hopen.add hdiff

/-- **Theorem (`\label{thm:farey-neighbor-weak-convergence}`, part 1, closed)**: for $0 \le \alpha <
\beta \le 1$, `MeasureTheory.ProbabilityMeasure.fareyClosedNeighbor` converges weakly in
`ProbabilityMeasure (ℝ × ℝ)` to `MeasureTheory.ProbabilityMeasure.fareyTriangle`. -/
theorem ProbabilityMeasure.tendsto_fareyClosedNeighbor_Icc {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun Q : ℕ ↦ ProbabilityMeasure.fareyClosedNeighbor Q (Set.Icc α β))
      Filter.atTop (nhds ProbabilityMeasure.fareyTriangle) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
  rw [ProbabilityMeasure.toMeasure_fareyTriangle]
  refine (tendsto_integral_fareyClosedNeighborMeasure_Icc_bcf hα hαβ hβ f).congr' ?_
  filter_upwards [eventually_fareySubintervalCount_Icc_pos hα hαβ hβ] with Q hpos
  rw [ProbabilityMeasure.toMeasure_fareyClosedNeighbor_of_pos
    (Rat.fareyClosedSubintervalCount_pos_of_subintervalCount_pos hpos)]

/-! ### Continuous Observables on the Closure of the Farey Triangle -/

/-- The closure $\overline{\Omega}$ of `MeasureTheory.fareyTriangle` is compact in $\mathbb{R}^2$.
-/
theorem isCompact_closure_fareyTriangle : IsCompact (closure fareyTriangle) := by
  have hsub : closure fareyTriangle ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    closure_minimal (fareyTriangle_subset_Ioc_prod_Ioc.trans
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
      (isClosed_Icc.prod isClosed_Icc)
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure hsub

/-- Every function $f : \mathbb{R}^2 \to \mathbb{R}$ continuous on $\overline{\Omega}$ admits a
bounded continuous extension to all of $\mathbb{R}^2$ agreeing with $f$ on $\overline{\Omega}$. -/
private lemma exists_bcf_eqOn_closure_fareyTriangle {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (closure fareyTriangle)) :
    ∃ g : BoundedContinuousFunction (ℝ × ℝ) ℝ, Set.EqOn g f (closure fareyTriangle) := by
  obtain ⟨C, hC⟩ := isCompact_closure_fareyTriangle.exists_bound_of_continuousOn hf
  let f_sub : BoundedContinuousFunction (closure fareyTriangle) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (Set.domRestrict (closure fareyTriangle) f)
      (continuousOn_iff_continuous_domRestrict.mp hf) C fun x ↦ hC x.1 x.2
  obtain ⟨g, -, hg⟩ := BoundedContinuousFunction.exists_forall_mem_domRestrict_eq_of_closed
    f_sub isClosed_closure (t := Set.univ) (fun _ ↦ trivial) Set.univ_nonempty
  refine ⟨g, fun x hx ↦ ?_⟩
  have hx' := congrArg (fun h : BoundedContinuousFunction (closure fareyTriangle) ℝ ↦ h ⟨x, hx⟩) hg
  exact hx'

/-- Evaluation of Bochner integrals against `MeasureTheory.fareyTriangleMeasure` as
$2 \int_{\Omega} f(p)\,dp$. -/
theorem integral_fareyTriangleMeasure (f : ℝ × ℝ → ℝ) :
    ∫ p, f p ∂fareyTriangleMeasure = 2 * ∫ p in fareyTriangle, f p := by
  rw [fareyTriangleMeasure_def, integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul]

private lemma ae_eq_of_eqOn_closure_fareyTriangle {μ : Measure (ℝ × ℝ)}
    (hnull : μ fareyTriangleᶜ = 0) {g f : ℝ × ℝ → ℝ} (hg : Set.EqOn g f (closure fareyTriangle)) :
    g =ᵐ[μ] f :=
  Filter.mem_of_superset (mem_ae_iff.mpr hnull) fun _ hp ↦ hg (subset_closure hp)

private lemma fareyTriangleMeasure_compl_fareyTriangle :
    fareyTriangleMeasure fareyTriangleᶜ = 0 := by
  rw [fareyTriangleMeasure_apply, Set.compl_inter_self, measure_empty, mul_zero]

/-- Every function continuous on $\overline{\Omega}$ is integrable with respect to
`MeasureTheory.fareyTriangleMeasure`. -/
theorem integrable_fareyTriangleMeasure_of_continuousOn {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (closure fareyTriangle)) :
    Integrable f fareyTriangleMeasure := by
  obtain ⟨g, hg⟩ := exists_bcf_eqOn_closure_fareyTriangle hf
  exact (g.integrable (μ := fareyTriangleMeasure)).congr
    (ae_eq_of_eqOn_closure_fareyTriangle fareyTriangleMeasure_compl_fareyTriangle hg)

/-- **Theorem (`\label{thm:farey-neighbor-weak-convergence}`, part 2, half-open `ContinuousOn`)**:
for $0 \le \alpha < \beta \le 1$ and any function $f : \mathbb{R}^2 \to \mathbb{R}$ continuous on
$\overline{\Omega}$,
$\lim_{Q \to \infty} \int_{\mathbb{R}^2} f\,d\rho_{Q, [\alpha, \beta]} =
\int_{\mathbb{R}^2} f\,dm$. -/
theorem tendsto_integral_fareyNeighborMeasure_Icc_of_continuousOn {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (closure fareyTriangle)) :
    Filter.Tendsto (fun Q : ℕ ↦ ∫ x, f x ∂fareyNeighborMeasure Q (Set.Icc α β))
      Filter.atTop (nhds (∫ x, f x ∂fareyTriangleMeasure)) := by
  obtain ⟨g, hg⟩ := exists_bcf_eqOn_closure_fareyTriangle hf
  have htri_eq : ∫ x, g x ∂fareyTriangleMeasure = ∫ x, f x ∂fareyTriangleMeasure :=
    integral_congr_ae
      (ae_eq_of_eqOn_closure_fareyTriangle fareyTriangleMeasure_compl_fareyTriangle hg)
  have hmeas_eq : ∀ Q : ℕ, ∫ x, g x ∂fareyNeighborMeasure Q (Set.Icc α β) =
      ∫ x, f x ∂fareyNeighborMeasure Q (Set.Icc α β) := fun Q ↦
    integral_congr_ae
      (ae_eq_of_eqOn_closure_fareyTriangle (fareyNeighborMeasure_compl_fareyTriangle Q _) hg)
  simpa only [htri_eq, hmeas_eq] using tendsto_integral_fareyNeighborMeasure_Icc_bcf hα hαβ hβ g

/-- **Theorem (`\label{thm:farey-neighbor-weak-convergence}`, part 2, closed `ContinuousOn`)**: for
$0 \le \alpha < \beta \le 1$ and any function $f : \mathbb{R}^2 \to \mathbb{R}$ continuous on
$\overline{\Omega}$,
$\lim_{Q \to \infty} \int_{\mathbb{R}^2} f\,d\overline{\rho}_{Q, [\alpha, \beta]} =
\int_{\mathbb{R}^2} f\,dm$. -/
theorem tendsto_integral_fareyClosedNeighborMeasure_Icc_of_continuousOn {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (closure fareyTriangle)) :
    Filter.Tendsto (fun Q : ℕ ↦ ∫ x, f x ∂fareyClosedNeighborMeasure Q (Set.Icc α β))
      Filter.atTop (nhds (∫ x, f x ∂fareyTriangleMeasure)) := by
  obtain ⟨g, hg⟩ := exists_bcf_eqOn_closure_fareyTriangle hf
  have htri_eq : ∫ x, g x ∂fareyTriangleMeasure = ∫ x, f x ∂fareyTriangleMeasure :=
    integral_congr_ae
      (ae_eq_of_eqOn_closure_fareyTriangle fareyTriangleMeasure_compl_fareyTriangle hg)
  have hmeas_eq : ∀ Q : ℕ, ∫ x, g x ∂fareyClosedNeighborMeasure Q (Set.Icc α β) =
      ∫ x, f x ∂fareyClosedNeighborMeasure Q (Set.Icc α β) := fun Q ↦
    integral_congr_ae
      (ae_eq_of_eqOn_closure_fareyTriangle (fareyClosedNeighborMeasure_compl_fareyTriangle Q _) hg)
  simpa only [htri_eq, hmeas_eq] using
    tendsto_integral_fareyClosedNeighborMeasure_Icc_bcf hα hαβ hβ g

/-- **Theorem (`\label{thm:farey-neighbor-weak-convergence}`, part 2, half-open `Continuous`)**: for
$0 \le \alpha < \beta \le 1$ and every continuous function $f : \mathbb{R}^2 \to \mathbb{R}$
(without requiring a global bound),
$\lim_{Q \to \infty} \int_{\mathbb{R}^2} f\,d\rho_{Q, [\alpha, \beta]} =
\int_{\mathbb{R}^2} f\,dm$. -/
theorem tendsto_integral_fareyNeighborMeasure_Icc_of_continuous {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Filter.Tendsto (fun Q : ℕ ↦ ∫ x, f x ∂fareyNeighborMeasure Q (Set.Icc α β))
      Filter.atTop (nhds (∫ x, f x ∂fareyTriangleMeasure)) :=
  tendsto_integral_fareyNeighborMeasure_Icc_of_continuousOn hα hαβ hβ hf.continuousOn

/-- **Theorem (`\label{thm:farey-neighbor-weak-convergence}`, part 2, closed `Continuous`)**: for
$0 \le \alpha < \beta \le 1$ and every continuous function $f : \mathbb{R}^2 \to \mathbb{R}$
(without requiring a global bound),
$\lim_{Q \to \infty} \int_{\mathbb{R}^2} f\,d\overline{\rho}_{Q, [\alpha, \beta]} =
\int_{\mathbb{R}^2} f\,dm$. -/
theorem tendsto_integral_fareyClosedNeighborMeasure_Icc_of_continuous {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Filter.Tendsto (fun Q : ℕ ↦ ∫ x, f x ∂fareyClosedNeighborMeasure Q (Set.Icc α β))
      Filter.atTop (nhds (∫ x, f x ∂fareyTriangleMeasure)) :=
  tendsto_integral_fareyClosedNeighborMeasure_Icc_of_continuousOn hα hαβ hβ hf.continuousOn

/-! ### Portmanteau Convergence on Continuity Sets -/

/-- **Theorem (`\label{thm:farey-neighbor-weak-convergence}`, part 3, half-open `ENNReal`)**: for
$0 \le \alpha < \beta \le 1$ and any subset $E \subseteq \mathbb{R}^2$ with
$m(\partial E) = 0$, $\lim_{Q \to \infty} \rho_{Q, [\alpha, \beta]}(E) = m(E)$. -/
theorem tendsto_fareyNeighborMeasure_Icc_of_null_frontier {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) {E : Set (ℝ × ℝ)}
    (hE : fareyTriangleMeasure (frontier E) = 0) :
    Filter.Tendsto (fun Q : ℕ ↦ fareyNeighborMeasure Q (Set.Icc α β) E)
      Filter.atTop (nhds (fareyTriangleMeasure E)) := by
  have hnull : (ProbabilityMeasure.fareyTriangle : Measure (ℝ × ℝ)) (frontier E) = 0 := by
    rw [ProbabilityMeasure.toMeasure_fareyTriangle]; exact hE
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (ProbabilityMeasure.tendsto_fareyNeighbor_Icc hα hαβ hβ) hnull
  rw [ProbabilityMeasure.toMeasure_fareyTriangle] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_fareySubintervalCount_Icc_pos hα hαβ hβ] with Q hpos
  rw [ProbabilityMeasure.toMeasure_fareyNeighbor_of_pos hpos]

/-- **Theorem (`\label{thm:farey-neighbor-weak-convergence}`, part 3, half-open real-valued)**:
real-valued Portmanteau convergence for $\rho_{Q, [\alpha, \beta]}$ on sets $E \subseteq
\mathbb{R}^2$ with $m(\partial E) = 0$. -/
theorem tendsto_fareyNeighborMeasure_real_Icc_of_null_frontier {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) {E : Set (ℝ × ℝ)}
    (hE : fareyTriangleMeasure (frontier E) = 0) :
    Filter.Tendsto (fun Q : ℕ ↦ (fareyNeighborMeasure Q (Set.Icc α β)).real E)
      Filter.atTop (nhds (fareyTriangleMeasure.real E)) :=
  (ENNReal.tendsto_toReal (measure_ne_top fareyTriangleMeasure E)).comp
    (tendsto_fareyNeighborMeasure_Icc_of_null_frontier hα hαβ hβ hE)

/-- **Theorem (`\label{thm:farey-neighbor-weak-convergence}`, part 3, closed `ENNReal`)**: for
$0 \le \alpha < \beta \le 1$ and any subset $E \subseteq \mathbb{R}^2$ with
$m(\partial E) = 0$, $\lim_{Q \to \infty} \overline{\rho}_{Q, [\alpha, \beta]}(E) = m(E)$. -/
theorem tendsto_fareyClosedNeighborMeasure_Icc_of_null_frontier {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) {E : Set (ℝ × ℝ)}
    (hE : fareyTriangleMeasure (frontier E) = 0) :
    Filter.Tendsto (fun Q : ℕ ↦ fareyClosedNeighborMeasure Q (Set.Icc α β) E)
      Filter.atTop (nhds (fareyTriangleMeasure E)) := by
  have hnull : (ProbabilityMeasure.fareyTriangle : Measure (ℝ × ℝ)) (frontier E) = 0 := by
    rw [ProbabilityMeasure.toMeasure_fareyTriangle]; exact hE
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (ProbabilityMeasure.tendsto_fareyClosedNeighbor_Icc hα hαβ hβ) hnull
  rw [ProbabilityMeasure.toMeasure_fareyTriangle] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_fareySubintervalCount_Icc_pos hα hαβ hβ] with Q hpos
  rw [ProbabilityMeasure.toMeasure_fareyClosedNeighbor_of_pos
    (Rat.fareyClosedSubintervalCount_pos_of_subintervalCount_pos hpos)]

/-- **Theorem (`\label{thm:farey-neighbor-weak-convergence}`, part 3, closed real-valued)**:
real-valued Portmanteau convergence for $\overline{\rho}_{Q, [\alpha, \beta]}$ on sets
$E \subseteq \mathbb{R}^2$ with $m(\partial E) = 0$. -/
theorem tendsto_fareyClosedNeighborMeasure_real_Icc_of_null_frontier {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) {E : Set (ℝ × ℝ)}
    (hE : fareyTriangleMeasure (frontier E) = 0) :
    Filter.Tendsto (fun Q : ℕ ↦ (fareyClosedNeighborMeasure Q (Set.Icc α β)).real E)
      Filter.atTop (nhds (fareyTriangleMeasure.real E)) :=
  (ENNReal.tendsto_toReal (measure_ne_top fareyTriangleMeasure E)).comp
    (tendsto_fareyClosedNeighborMeasure_Icc_of_null_frontier hα hαβ hβ hE)

end MeasureTheory
