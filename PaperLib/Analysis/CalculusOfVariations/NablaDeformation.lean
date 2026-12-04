module

public import PaperLib.Analysis.CalculusOfVariations.NablaCondition
public import PaperLib.Analysis.ODE.BoundedLipschitzFlow
public import PaperLib.Analysis.Variational.Ekeland
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Homotopy.Contractible

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Constrained $(\nabla)$-Pseudo-Gradient Flows and Quantitative Deformations

This module develops constrained pseudo-gradient vector fields, flow invariance of tubular
complements and separated half-spaces, and quantitative deformation lemmas for $C^1$ functionals
on real Hilbert spaces under the Marino--Saccon $(\nabla)$-condition
(`CriticalPoint.NablaCondition`) and the Palais--Smale condition (`TauCeti.IsPalaisSmaleAt`).

All results are proved under standard Lean axioms.

## Main results

- `PaperLib.CriticalPoint.nabla_no_critical_point_near`: under a uniform tubular projected-gradient
  lower bound on $[a, b]$, every critical point with energy in $[a, b]$ lies strictly outside the
  closed tubular neighborhood of radius $\gamma$.
- `PaperLib.CriticalPoint.exists_grad_lowerBound_of_palaisSmale_avoiding`: under the Palais--Smale
  condition on $[a, b]$, the gradient norm $\|DI(w)\|$ admits a uniform positive lower bound
  outside any open neighborhood $N$ containing all critical points in $[c_1, c_2] \subseteq [a, b]$.
- `PaperLib.CriticalPoint.exists_nabla_pseudogradient`: existence of a locally Lipschitz,
  unit-bounded descent vector field $V$ that is tangential to $X$ on the half-radius tube
  $\|x - P_X x\| \le \gamma / 2$ and achieves a uniform strict descent rate on
  $\{x \notin N \mid c_1 \le I(x) \le c_2\}$.
- `PaperLib.CriticalPoint.nablaFlow_preserves_tubularComplement`: global flow invariance (for all
  $t \in \mathbb{R}$) of the tubular complement $\{w \mid \|w - P_X w\| \ge \gamma_0\}$ when $V$
  is tangential to $X$ on a slightly larger tube of radius $\gamma' > \gamma_0$.
- `PaperLib.CriticalPoint.nablaFlow_preserves_halfSpace`: global flow invariance of the separated
  half-space $\{w \mid \langle w, e_2 \rangle \ge \gamma_0\}$ for a unit normal $e_2 \perp X$
  spanning $X^\perp$.
- `PaperLib.CriticalPoint.exists_nabla_deformation_of_no_critical_on`: quantitative deformation
  lemma on the separated half-space $M_+ = \{w \mid \langle w, e_2 \rangle \ge \gamma_0\}$ when $I$
  has no critical points in $M_+ \cap I^{-1}([a, b])$.
- `PaperLib.CriticalPoint.exists_nabla_deformation_avoiding_single_critical`: quantitative
  deformation lemma on the tubular complement $M = \{w \mid \|w - P_X w\| \ge \gamma_0\}$ when $I$
  has at most one critical point in $I^{-1}([a, b])$, pushing $I^{b_1} \cap M$ into
  $(I^{a_1} \cap M) \cup U'$ for an open set $U' \subseteq M$ whose inclusion into $M$ is
  nullhomotopic.

## References

- A. Marino and C. Saccon, *Some variational theorems of mixed type and elliptic problems with
  jumping nonlinearities*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 25 (1997), no. 3–4, 631–665.
-/

public section

open CriticalPoint Filter Set Topology
open scoped InnerProductSpace NNReal

noncomputable section

namespace PaperLib.CriticalPoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### 1. Critical-Point Separation and Palais--Smale Gradient Bounds -/

/-- Under a uniform tubular lower bound on $\|P_X(\nabla I(w))\|$ across $[a, b]$, every critical
point of $I$ with value in $[a, b]$ lies strictly outside the closed tubular neighborhood of
radius $\gamma$ around $X$. -/
theorem nabla_no_critical_point_near {I : H → ℝ} {X : Submodule ℝ H}
    [X.HasOrthogonalProjection] {a b γ δ : ℝ} (hδ : 0 < δ)
    (hnabla : ∀ w : H, a ≤ I w → I w ≤ b → ‖w - X.starProjection w‖ ≤ γ →
      δ ≤ ‖X.starProjection (hilbertGradient I w)‖)
    {w : H} (ha : a ≤ I w) (hb : I w ≤ b) (hcrit : fderiv ℝ I w = 0) :
    γ < ‖w - X.starProjection w‖ := by
  by_contra hle
  push Not at hle
  have hlow := hnabla w ha hb hle
  have hgrad : hilbertGradient I w = 0 := by
    rw [hilbertGradient_def, hcrit, map_zero]
  rw [hgrad, map_zero, norm_zero] at hlow
  linarith

omit [CompleteSpace H] in
/-- If a $C^1$ functional $I$ satisfies the Palais--Smale condition at every level in $[a, b]$ and
an open set $N \subseteq H$ contains all critical points of $I$ with energy in
$[c_1, c_2] \subseteq [a, b]$, then $\|DI(w)\|$ admits a uniform positive lower bound on
$\{w \notin N \mid c_1 \le I(w) \le c_2\}$. -/
theorem exists_grad_lowerBound_of_palaisSmale_avoiding {I : H → ℝ} (hI : ContDiff ℝ 1 I)
    {a b c₁ c₂ : ℝ} (hps : ∀ c ∈ Icc a b, TauCeti.IsPalaisSmaleAt I c)
    (hac₁ : a ≤ c₁) (hc₂b : c₂ ≤ b) {N : Set H} (hN_open : IsOpen N)
    (hcrit : ∀ w : H, c₁ ≤ I w → I w ≤ c₂ → fderiv ℝ I w = 0 → w ∈ N) :
    ∃ μ > 0, ∀ w : H, c₁ ≤ I w → I w ≤ c₂ → w ∉ N → μ ≤ ‖fderiv ℝ I w‖ := by
  by_contra h
  push Not at h
  have hex : ∀ n : ℕ, ∃ w : H,
      c₁ ≤ I w ∧ I w ≤ c₂ ∧ w ∉ N ∧ ‖fderiv ℝ I w‖ < 1 / ((n : ℝ) + 1) := fun n ↦
    h (1 / ((n : ℝ) + 1)) (by positivity)
  choose u hu_lo hu_hi hu_notN hu_grad using hex
  have hu_mem : ∀ n : ℕ, I (u n) ∈ Icc c₁ c₂ := fun n ↦ ⟨hu_lo n, hu_hi n⟩
  obtain ⟨c, hc_mem, σ, hσ_mono, hσ_tend⟩ := isCompact_Icc.tendsto_subseq hu_mem
  have hnorm_tend : Tendsto (fun n ↦ ‖fderiv ℝ I (u (σ n))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hσ_le : (n : ℝ) + 1 ≤ (σ n : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hσ_mono.id_le n) 1
    exact (hu_grad (σ n)).le.trans (one_div_le_one_div_of_le (by positivity) hσ_le)
  have hps_seq : TauCeti.IsPalaisSmaleSeqAt I c (u ∘ σ) := ⟨hσ_tend, hnorm_tend⟩
  have hc_ab : c ∈ Icc a b := ⟨hac₁.trans hc_mem.1, hc_mem.2.trans hc₂b⟩
  obtain ⟨w, τ, hτ_mono, hτ_tend⟩ := hps c hc_ab (u ∘ σ) hps_seq
  have hI_tend : Tendsto (fun n ↦ I (u (σ (τ n)))) atTop (𝓝 (I w)) :=
    (hI.continuous.tendsto w).comp hτ_tend
  have hI_lo : c₁ ≤ I w := ge_of_tendsto hI_tend (Eventually.of_forall fun n ↦ hu_lo (σ (τ n)))
  have hI_hi : I w ≤ c₂ := le_of_tendsto hI_tend (Eventually.of_forall fun n ↦ hu_hi (σ (τ n)))
  have hfderiv_tend : Tendsto (fun n ↦ fderiv ℝ I (u (σ (τ n)))) atTop (𝓝 (fderiv ℝ I w)) :=
    ((hI.continuous_fderiv one_ne_zero).tendsto w).comp hτ_tend
  have hfderiv_zero : Tendsto (fun n ↦ fderiv ℝ I (u (σ (τ n)))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hnorm_tend.comp hτ_mono.tendsto_atTop)
  have hw_crit : fderiv ℝ I w = 0 := tendsto_nhds_unique hfderiv_tend hfderiv_zero
  have hw_N : w ∈ N := hcrit w hI_lo hI_hi hw_crit
  have hev : ∀ᶠ n in atTop, u (σ (τ n)) ∈ N :=
    hτ_tend.eventually (hN_open.mem_nhds hw_N)
  obtain ⟨n, hn⟩ := hev.exists
  exact hu_notN (σ (τ n)) hn

/-! ### 2. Constrained $(\nabla)$-Pseudo-Gradient Vector Fields -/

omit [CompleteSpace H] in
private lemma inner_self_starProjection {X : Submodule ℝ H} [X.HasOrthogonalProjection] (v : H) :
    ⟪v, X.starProjection v⟫_ℝ = ‖X.starProjection v‖ ^ 2 := by
  have horth : ⟪v - X.starProjection v, X.starProjection v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.sub_starProjection_mem_orthogonal v _ (X.starProjection_apply_mem v)
  rw [inner_sub_left, sub_eq_zero] at horth
  rw [horth, real_inner_self_eq_norm_sq]

omit [CompleteSpace H] in
private lemma norm_sub_starProjection_le {X : Submodule ℝ H} [X.HasOrthogonalProjection] (v : H) :
    ‖v - X.starProjection v‖ ≤ ‖v‖ := by
  have horth : ⟪v - X.starProjection v, X.starProjection v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.sub_starProjection_mem_orthogonal v _ (X.starProjection_apply_mem v)
  have hpyth : ‖v - X.starProjection v‖ ^ 2 + ‖X.starProjection v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [sq]
    rw [← norm_add_sq_eq_norm_sq_add_norm_sq_real horth, sub_add_cancel]
  nlinarith [norm_nonneg (v - X.starProjection v), norm_nonneg (X.starProjection v), norm_nonneg v]

omit [CompleteSpace H] in
private lemma locallyLipschitz_smul_const {f : H → ℝ} {v : H} {x : H} {r : ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Metric.ball x r)) :
    LipschitzOnWith (L * ‖v‖₊) (fun y ↦ f y • v) (Metric.ball x r) := by
  intro y hy z hz
  have hdist : dist (f y • v) (f z • v) = dist (f y) (f z) * ‖v‖ := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
  rw [edist_dist, edist_dist, hdist, ENNReal.ofReal_mul (dist_nonneg)]
  have hLip := hf hy hz
  rw [edist_dist, edist_dist] at hLip
  rw [ENNReal.coe_mul, mul_comm (L : ENNReal) (‖v‖₊ : ENNReal), mul_assoc,
    mul_comm (ENNReal.ofReal (dist (f y) (f z))) (ENNReal.ofReal ‖v‖)]
  have hvn : ENNReal.ofReal ‖v‖ = (‖v‖₊ : ENNReal) := by
    rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  rw [hvn]
  exact mul_le_mul_right hLip _

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma locallyLipschitz_finset_sum {ι : Type*} (S : Finset ι) (f : ι → H → H)
    (hf : ∀ i ∈ S, ∀ x : H, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (f i) (Metric.ball x r))
    (x : H) :
    ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (fun y ↦ ∑ i ∈ S, f i y) (Metric.ball x r) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, 0, fun _ _ _ _ ↦ ?_⟩
    simp
  | @insert a s ha ih =>
    obtain ⟨r₁, hr₁, L₁, hL₁⟩ := hf a (Finset.mem_insert_self a s) x
    obtain ⟨r₂, hr₂, L₂, hL₂⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, L₁ + L₂, ?_⟩
    have h₁ : LipschitzOnWith L₁ (f a) (Metric.ball x (min r₁ r₂)) :=
      hL₁.mono (Metric.ball_subset_ball (min_le_left _ _))
    have h₂ : LipschitzOnWith L₂ (fun y ↦ ∑ i ∈ s, f i y) (Metric.ball x (min r₁ r₂)) :=
      hL₂.mono (Metric.ball_subset_ball (min_le_right _ _))
    have hadd := h₁.add h₂
    intro y hy z hz
    simpa [Finset.sum_insert ha] using hadd hy hz

/-- Existence of a constrained $(\nabla)$-pseudo-gradient vector field on a real Hilbert space.
Given a $C^1$ functional $I$ satisfying a uniform tubular projected-gradient lower bound $\delta$
on $[a, b]$ and a uniform gradient lower bound $\mu$ outside an open set $N$ on
$[c_1', c_2'] \subset (a, b)$, there exists a locally Lipschitz, unit-bounded descent vector field
$V \colon H \to H$ that maps the half-radius tube $\{x \mid \|x - P_X x\| \le \gamma / 2\}$ into
$X$ and satisfies $DI(x)[V(x)] \le -\min(\delta / 2, \mu / 2)$ on
$\{x \notin N \mid c_1 \le I(x) \le c_2\}$. -/
theorem exists_nabla_pseudogradient {I : H → ℝ} (hI : ContDiff ℝ 1 I)
    {X : Submodule ℝ H} [X.HasOrthogonalProjection]
    {a b γ δ μ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hμ : 0 < μ)
    (hnabla : ∀ w : H, a ≤ I w → I w ≤ b → ‖w - X.starProjection w‖ ≤ γ →
      δ ≤ ‖X.starProjection (hilbertGradient I w)‖)
    {c₁' c₁ c₂ c₂' : ℝ} (hac₁' : a < c₁') (hc₁'c₁ : c₁' < c₁)
    (_hc₁c₂ : c₁ ≤ c₂) (hc₂c₂' : c₂ < c₂') (hc₂'b : c₂' < b)
    {N : Set H} (hN_open : IsOpen N)
    (hgrad : ∀ w : H, c₁' ≤ I w → I w ≤ c₂' → w ∉ N → μ ≤ ‖fderiv ℝ I w‖) :
    ∃ V : H → H,
      (∀ x : H, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L V (Metric.ball x r)) ∧
      (∀ x : H, ‖V x‖ ≤ 1) ∧
      (∀ x : H, fderiv ℝ I x (V x) ≤ 0) ∧
      (∀ x : H, ‖x - X.starProjection x‖ ≤ γ / 2 → V x ∈ X) ∧
      (∀ x : H, c₁ ≤ I x → I x ≤ c₂ → x ∉ N → fderiv ℝ I x (V x) ≤ -min (δ / 2) (μ / 2)) := by
  classical
  let c₁'' : ℝ := (c₁' + c₁) / 2
  let c₂'' : ℝ := (c₂ + c₂') / 2
  let PA : H → Prop := fun w ↦ c₁' < I w ∧ I w < c₂' ∧ ‖w - X.starProjection w‖ < 3 * γ / 4
  let PB : H → Prop := fun w ↦
    c₁' < I w ∧ I w < c₂' ∧ γ / 2 < ‖w - X.starProjection w‖ ∧ w ∉ N
  let v : Option H → H := fun
    | none => 0
    | some w =>
      if PA w then
        -(‖X.starProjection (hilbertGradient I w)‖⁻¹) • X.starProjection (hilbertGradient I w)
      else if PB w then
        -(‖hilbertGradient I w‖⁻¹) • hilbertGradient I w
      else 0
  let U : Option H → Set H := fun
    | none => {y | I y < c₁''} ∪ {y | c₂'' < I y} ∪ N
    | some w =>
      if PA w then
        {y | c₁' < I y ∧ I y < c₂' ∧ ‖y - X.starProjection y‖ < 3 * γ / 4 ∧
          fderiv ℝ I y (v (some w)) < -(δ / 2)}
      else if PB w then
        {y | c₁' < I y ∧ I y < c₂' ∧ γ / 2 < ‖y - X.starProjection y‖ ∧
          fderiv ℝ I y (v (some w)) < -(μ / 2)}
      else ∅
  have hproj_cont : Continuous (fun y : H ↦ ‖y - X.starProjection y‖) :=
    (continuous_id.sub X.starProjection.continuous).norm
  have hU_open : ∀ i, IsOpen (U i) := by
    rintro (_ | w)
    · exact ((isOpen_lt hI.continuous continuous_const).union
        (isOpen_lt continuous_const hI.continuous)).union hN_open
    · dsimp only [U]
      split_ifs
      · have hdf : Continuous (fun y : H ↦ fderiv ℝ I y (v (some w))) :=
          (hI.continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact (isOpen_lt continuous_const hI.continuous).inter
          ((isOpen_lt hI.continuous continuous_const).inter
            ((isOpen_lt hproj_cont continuous_const).inter
              (isOpen_lt hdf continuous_const)))
      · have hdf : Continuous (fun y : H ↦ fderiv ℝ I y (v (some w))) :=
          (hI.continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact (isOpen_lt continuous_const hI.continuous).inter
          ((isOpen_lt hI.continuous continuous_const).inter
            ((isOpen_lt continuous_const hproj_cont).inter
              (isOpen_lt hdf continuous_const)))
      · exact isOpen_empty
  have hU_cover : ⋃ i, U i = univ := by
    refine eq_univ_of_forall fun w ↦ ?_
    by_cases hnone : w ∈ U none
    · exact mem_iUnion.mpr ⟨none, hnone⟩
    · refine mem_iUnion.mpr ⟨some w, ?_⟩
      simp only [U, mem_union, mem_ofPred_eq, not_or] at hnone
      obtain ⟨⟨h1, h2⟩, hwN⟩ := hnone
      push Not at h1 h2
      have hIw_lo : c₁' < I w := by dsimp only [c₁''] at h1; linarith
      have hIw_hi : I w < c₂' := by dsimp only [c₂''] at h2; linarith
      by_cases hPA : PA w
      · simp only [U, hPA, ↓reduceIte, mem_ofPred_eq]
        refine ⟨hIw_lo, hIw_hi, hPA.2.2, ?_⟩
        have hg_lo : δ ≤ ‖X.starProjection (hilbertGradient I w)‖ :=
          hnabla w (by linarith) (by linarith) (by linarith [hPA.2.2])
        have hg_pos : 0 < ‖X.starProjection (hilbertGradient I w)‖ := hδ.trans_le hg_lo
        have hv_eq : v (some w) = -(‖X.starProjection (hilbertGradient I w)‖⁻¹) •
            X.starProjection (hilbertGradient I w) := by simp [v, hPA]
        rw [hv_eq, ← inner_hilbertGradient, inner_smul_right, inner_self_starProjection]
        have hcalc : -(‖X.starProjection (hilbertGradient I w)‖⁻¹) *
            ‖X.starProjection (hilbertGradient I w)‖ ^ 2 =
            -‖X.starProjection (hilbertGradient I w)‖ := by
          field_simp [hg_pos.ne']
        linarith
      · have hPB : PB w := by
          refine ⟨hIw_lo, hIw_hi, ?_, hwN⟩
          have hge : 3 * γ / 4 ≤ ‖w - X.starProjection w‖ := by
            by_contra hlt
            push Not at hlt
            exact hPA ⟨hIw_lo, hIw_hi, hlt⟩
          linarith
        simp only [U, hPA, hPB, ↓reduceIte, mem_ofPred_eq]
        refine ⟨hIw_lo, hIw_hi, hPB.2.2.1, ?_⟩
        have hg_lo : μ ≤ ‖hilbertGradient I w‖ := by
          rw [norm_hilbertGradient]
          exact hgrad w hIw_lo.le hIw_hi.le hwN
        have hg_pos : 0 < ‖hilbertGradient I w‖ := hμ.trans_le hg_lo
        have hv_eq : v (some w) = -(‖hilbertGradient I w‖⁻¹) • hilbertGradient I w := by
          simp [v, hPA, hPB]
        rw [hv_eq, ← inner_hilbertGradient, inner_smul_right, real_inner_self_eq_norm_sq]
        have hcalc : -(‖hilbertGradient I w‖⁻¹) * ‖hilbertGradient I w‖ ^ 2 =
            -‖hilbertGradient I w‖ := by
          field_simp [hg_pos.ne']
        linarith
  obtain ⟨χ, hχ_nonneg, hχ_lf, hχ_supp, hχ_sum, hχ_lip⟩ :=
    Metric.exists_locallyLipschitz_partitionOfUnity hU_open hU_cover
  let V : H → H := fun y ↦ ∑ᶠ i, χ i y • v i
  have hv_norm : ∀ i, ‖v i‖ ≤ 1 := by
    rintro (_ | w)
    · simp [v]
    · dsimp only [v]
      split_ifs with hPA hPB
      · have hg_pos : 0 < ‖X.starProjection (hilbertGradient I w)‖ :=
          hδ.trans_le (hnabla w (by linarith [hPA.1]) (by linarith [hPA.2.1])
            (by linarith [hPA.2.2]))
        rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg_pos),
          inv_mul_cancel₀ hg_pos.ne']
      · have hg_pos : 0 < ‖hilbertGradient I w‖ := by
          rw [norm_hilbertGradient]
          exact hμ.trans_le (hgrad w hPB.1.le hPB.2.1.le hPB.2.2.2)
        rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg_pos),
          inv_mul_cancel₀ hg_pos.ne']
      · simp
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨W, hW_nhds, hW_fin⟩ := hχ_lf x
    obtain ⟨r₀, hr₀, hr₀W⟩ := Metric.nhds_basis_ball.mem_iff.mp hW_nhds
    let S : Finset (Option H) := hW_fin.toFinset
    have hsum_eq : ∀ y ∈ Metric.ball x r₀, V y = ∑ i ∈ S, χ i y • v i := fun y hy ↦ by
      refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
      have hχne : χ i y ≠ 0 := by
        intro h0
        simp [Function.mem_support, h0] at hi
      exact hW_fin.mem_toFinset.mpr ⟨y, hχne, hr₀W hy⟩
    obtain ⟨r₁, hr₁, L, hL⟩ := locallyLipschitz_finset_sum S (fun i y ↦ χ i y • v i)
      (fun i _ z ↦ by
        obtain ⟨ri, hri, Li, hLi⟩ := hχ_lip i z
        exact ⟨ri, hri, Li * ‖v i‖₊, locallyLipschitz_smul_const hLi⟩) x
    refine ⟨min r₀ r₁, lt_min hr₀ hr₁, L, fun y hy z hz ↦ ?_⟩
    rw [hsum_eq y (Metric.ball_subset_ball (min_le_left _ _) hy),
      hsum_eq z (Metric.ball_subset_ball (min_le_left _ _) hz)]
    exact hL (Metric.ball_subset_ball (min_le_right _ _) hy)
      (Metric.ball_subset_ball (min_le_right _ _) hz)
  · intro x
    let S : Finset (Option H) := (hχ_lf.point_finite x).toFinset
    have hS_supp : Function.support (fun i ↦ χ i x) ⊆ S := fun i hi ↦
      (hχ_lf.point_finite x).mem_toFinset.mpr hi
    have hV_eq : V x = ∑ i ∈ S, χ i x • v i :=
      finsum_eq_sum_of_support_subset _ fun i hi ↦
        hS_supp fun h0 ↦ by simp [Function.mem_support, h0] at hi
    have hsum1 : ∑ i ∈ S, χ i x = 1 := by
      rw [← finsum_eq_sum_of_support_subset _ hS_supp, hχ_sum x]
    rw [hV_eq]
    calc
      ‖∑ i ∈ S, χ i x • v i‖ ≤ ∑ i ∈ S, ‖χ i x • v i‖ := norm_sum_le _ _
      _ = ∑ i ∈ S, χ i x * ‖v i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_nonneg i x)]
      _ ≤ ∑ i ∈ S, χ i x * 1 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv_norm i) (hχ_nonneg i x)
      _ = 1 := by simp [hsum1]
  · intro x
    let S : Finset (Option H) := (hχ_lf.point_finite x).toFinset
    have hV_eq : V x = ∑ i ∈ S, χ i x • v i :=
      finsum_eq_sum_of_support_subset _ fun i hi ↦
        (hχ_lf.point_finite x).mem_toFinset.mpr fun h0 ↦ by
          simp [Function.mem_support, h0] at hi
    rw [hV_eq, map_sum]
    refine Finset.sum_nonpos fun i hi ↦ ?_
    rw [map_smul, smul_eq_mul]
    have hxU : x ∈ U i := hχ_supp i ((hχ_lf.point_finite x).mem_toFinset.mp hi)
    have hdv : fderiv ℝ I x (v i) ≤ 0 := by
      cases i with
      | none => simp [v]
      | some w =>
        dsimp only [U] at hxU
        split_ifs at hxU with hPA hPB
        · linarith [hxU.2.2.2]
        · linarith [hxU.2.2.2]
        · exact hxU.elim
    exact mul_nonpos_of_nonneg_of_nonpos (hχ_nonneg i x) hdv
  · intro x hx
    let S : Finset (Option H) := (hχ_lf.point_finite x).toFinset
    have hV_eq : V x = ∑ i ∈ S, χ i x • v i :=
      finsum_eq_sum_of_support_subset _ fun i hi ↦
        (hχ_lf.point_finite x).mem_toFinset.mpr fun h0 ↦ by
          simp [Function.mem_support, h0] at hi
    rw [hV_eq]
    refine Submodule.sum_mem X fun i hi ↦ Submodule.smul_mem X _ ?_
    have hxU : x ∈ U i := hχ_supp i ((hχ_lf.point_finite x).mem_toFinset.mp hi)
    cases i with
    | none => exact X.zero_mem
    | some w =>
      dsimp only [U] at hxU
      dsimp only [v]
      split_ifs at hxU ⊢ with hPA hPB
      · exact Submodule.smul_mem X _ (X.starProjection_apply_mem _)
      · linarith [hxU.2.2.1]
      · exact hxU.elim
  · intro x hx1 hx2 hxN
    let S : Finset (Option H) := (hχ_lf.point_finite x).toFinset
    have hS_supp : Function.support (fun i ↦ χ i x) ⊆ S := fun i hi ↦
      (hχ_lf.point_finite x).mem_toFinset.mpr hi
    have hV_eq : V x = ∑ i ∈ S, χ i x • v i :=
      finsum_eq_sum_of_support_subset _ fun i hi ↦
        hS_supp fun h0 ↦ by simp [Function.mem_support, h0] at hi
    have hsum1 : ∑ i ∈ S, χ i x = 1 := by
      rw [← finsum_eq_sum_of_support_subset _ hS_supp, hχ_sum x]
    rw [hV_eq, map_sum]
    calc
      ∑ i ∈ S, fderiv ℝ I x (χ i x • v i)
        = ∑ i ∈ S, χ i x * fderiv ℝ I x (v i) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      _ ≤ ∑ i ∈ S, χ i x * (-min (δ / 2) (μ / 2)) := by
          refine Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left ?_ (hχ_nonneg i x)
          have hxU : x ∈ U i := hχ_supp i ((hχ_lf.point_finite x).mem_toFinset.mp hi)
          cases i with
          | none =>
            simp only [U, mem_union, mem_ofPred_eq] at hxU
            rcases hxU with (hlo | hhi) | hN
            · dsimp only [c₁''] at hlo; linarith
            · dsimp only [c₂''] at hhi; linarith
            · exact (hxN hN).elim
          | some w =>
            dsimp only [U] at hxU
            split_ifs at hxU with hPA hPB
            · exact hxU.2.2.2.le.trans (neg_le_neg (min_le_left _ _))
            · exact hxU.2.2.2.le.trans (neg_le_neg (min_le_right _ _))
            · exact hxU.elim
      _ = -min (δ / 2) (μ / 2) := by
          rw [← Finset.sum_mul, hsum1, one_mul]

/-! ### 3. Flow Invariance of Tubular Complements and Separated Half-Spaces -/

private lemma nablaFlow_preserves_tubularComplement_nonneg {X : Submodule ℝ H}
    [X.HasOrthogonalProjection] {V : H → H}
    (hv_lip : ∀ x : H, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L V (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : H, ‖V x‖ ≤ M)
    {γ₀ γ' : ℝ} (hγ₀' : γ₀ < γ')
    (hV_X : ∀ x : H, ‖x - X.starProjection x‖ ≤ γ' → V x ∈ X)
    {x : H} (hx : γ₀ ≤ ‖x - X.starProjection x‖) {t : ℝ} (ht : 0 ≤ t) :
    γ₀ ≤ ‖ODE.boundedLipschitzFlow V hv_lip hv_bdd x t -
      X.starProjection (ODE.boundedLipschitzFlow V hv_lip hv_bdd x t)‖ := by
  let Pperp : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - X.starProjection
  let η : ℝ → H := ODE.boundedLipschitzFlow V hv_lip hv_bdd x
  let φ : ℝ → H := fun s ↦ Pperp (η s)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (Pperp (V (η s))) s := fun s ↦
    Pperp.hasFDerivAt.comp_hasDerivAt s (ODE.hasDerivAt_boundedLipschitzFlow V hv_lip hv_bdd x s)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun s ↦
    (hφ_deriv s).continuousAt
  by_contra hlt
  push Not at hlt
  change ‖φ t‖ < γ₀ at hlt
  let S : Set ℝ := {s ∈ Icc 0 t | γ₀ ≤ ‖φ s‖}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, ht⟩, ?_⟩
    simpa only [φ, η, Pperp, ODE.boundedLipschitzFlow_zero, sub_apply,
      ContinuousLinearMap.id_apply] using hx
  have hS_bdd : BddAbove S := ⟨t, fun s hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le continuous_const hφ_cont.norm)
  let t₀ : ℝ := sSup S
  have ht₀S : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀S.1.2 fun heq ↦ by
    rw [heq] at ht₀S
    linarith [ht₀S.2]
  have hlt_on : ∀ s ∈ Ioc t₀ t, ‖φ s‖ < γ₀ := fun s hs ↦ by
    by_contra hge
    push Not at hge
    have hsS : s ∈ S := ⟨⟨ht₀S.1.1.trans hs.1.le, hs.2⟩, hge⟩
    exact not_le_of_gt hs.1 (le_csSup hS_bdd hsS)
  have ht₀_le : ‖φ t₀‖ ≤ γ₀ := by
    have htend : Tendsto (fun s ↦ ‖φ s‖) (𝓝[>] t₀) (𝓝 ‖φ t₀‖) :=
      (hφ_cont.norm.continuousAt).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
    exact (hlt_on s ⟨hs.1, hs.2.le⟩).le
  have hzero_on : ∀ s ∈ Icc t₀ t, Pperp (V (η s)) = 0 := fun s hs ↦ by
    have hnorm_le : ‖η s - X.starProjection (η s)‖ ≤ γ' := by
      have hle_γ₀ : ‖φ s‖ ≤ γ₀ := by
        rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · exact ht₀_le
        · exact (hlt_on s ⟨hgt, hs.2⟩).le
      exact hle_γ₀.trans hγ₀'.le
    have hmem : V (η s) ∈ X := hV_X (η s) hnorm_le
    simp only [Pperp, sub_apply, ContinuousLinearMap.id_apply,
      Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]
  have hconst := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun _ ↦ (0 : H)) (s := Icc t₀ t) (C := 0)
    (fun s hs ↦ by
      rw [← hzero_on s hs]
      exact (hφ_deriv s).hasDerivWithinAt)
    (fun _ _ ↦ by simp) (convex_Icc t₀ t) ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩
  rw [zero_mul] at hconst
  have hφ_eq : φ t = φ t₀ := sub_eq_zero.mp (norm_le_zero_iff.mp hconst)
  rw [hφ_eq] at hlt
  linarith [ht₀S.2]

/-- **Global flow invariance of the tubular complement**: if a locally Lipschitz, bounded vector
field $V \colon H \to H$ takes values in $X$ on the closed tube
$\{x \mid \|x - P_X x\| \le \gamma'\}$ and $0 < \gamma_0 < \gamma'$, then the global flow of $V$
preserves $\{w \mid \|w - P_X w\| \ge \gamma_0\}$ for all $t \in \mathbb{R}$. -/
theorem nablaFlow_preserves_tubularComplement {X : Submodule ℝ H} [X.HasOrthogonalProjection]
    {V : H → H}
    (hv_lip : ∀ x : H, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L V (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : H, ‖V x‖ ≤ M)
    {γ₀ γ' : ℝ} (hγ₀' : γ₀ < γ')
    (hV_X : ∀ x : H, ‖x - X.starProjection x‖ ≤ γ' → V x ∈ X)
    {x : H} (hx : γ₀ ≤ ‖x - X.starProjection x‖) (t : ℝ) :
    γ₀ ≤ ‖ODE.boundedLipschitzFlow V hv_lip hv_bdd x t -
      X.starProjection (ODE.boundedLipschitzFlow V hv_lip hv_bdd x t)‖ := by
  by_cases ht : 0 ≤ t
  · exact nablaFlow_preserves_tubularComplement_nonneg hv_lip hv_bdd hγ₀' hV_X hx ht
  · have hneg_lip : ∀ z : H, ∃ r > 0, ∃ L : ℝ≥0,
        LipschitzOnWith L (fun y ↦ -V y) (Metric.ball z r) := fun z ↦ by
      obtain ⟨r, hr, L, hL⟩ := hv_lip z
      exact ⟨r, hr, L, hL.neg⟩
    have hneg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : H, ‖-V y‖ ≤ M := by
      obtain ⟨M, hM0, hM⟩ := hv_bdd
      exact ⟨M, hM0, fun y ↦ by simpa only [norm_neg] using hM y⟩
    have hneg_X : ∀ y : H, ‖y - X.starProjection y‖ ≤ γ' → -V y ∈ X := fun y hy ↦
      X.neg_mem (hV_X y hy)
    have hrev : ODE.boundedLipschitzFlow V hv_lip hv_bdd x t =
        ODE.boundedLipschitzFlow (fun y ↦ -V y) hneg_lip hneg_bdd x (-t) := by
      simpa only [neg_neg] using
        ODE.boundedLipschitzFlow_neg V hv_lip hv_bdd hneg_lip hneg_bdd x (-t)
    rw [hrev]
    exact nablaFlow_preserves_tubularComplement_nonneg hneg_lip hneg_bdd hγ₀' hneg_X hx
      (by linarith)

/-- **Global flow invariance of a separated half-space**: if $e_2 \in X^\perp$ satisfies
$\|y - P_X y\| = |\langle y, e_2 \rangle|$ for all $y \in H$ and $V$ maps the tube of radius
$\gamma' > \gamma_0 > 0$ into $X$, then the global flow of $V$ preserves the half-space
$\{w \mid \langle w, e_2 \rangle \ge \gamma_0\}$ for all $t \in \mathbb{R}$. -/
theorem nablaFlow_preserves_halfSpace {X : Submodule ℝ H} [X.HasOrthogonalProjection]
    {V : H → H}
    (hv_lip : ∀ x : H, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L V (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : H, ‖V x‖ ≤ M)
    {γ₀ γ' : ℝ} (hγ₀ : 0 < γ₀) (hγ₀' : γ₀ < γ')
    (hV_X : ∀ x : H, ‖x - X.starProjection x‖ ≤ γ' → V x ∈ X)
    {e₂ : H} (he₂_norm : ∀ y : H, ‖y - X.starProjection y‖ = |⟪y, e₂⟫_ℝ|)
    {x : H} (hx : γ₀ ≤ ⟪x, e₂⟫_ℝ) (t : ℝ) :
    γ₀ ≤ ⟪ODE.boundedLipschitzFlow V hv_lip hv_bdd x t, e₂⟫_ℝ := by
  have hx_norm : γ₀ ≤ ‖x - X.starProjection x‖ := by
    rw [he₂_norm x]
    exact hx.trans (le_abs_self _)
  have habs : ∀ s : ℝ, γ₀ ≤ |⟪ODE.boundedLipschitzFlow V hv_lip hv_bdd x s, e₂⟫_ℝ| := fun s ↦ by
    rw [← he₂_norm]
    exact nablaFlow_preserves_tubularComplement hv_lip hv_bdd hγ₀' hV_X hx_norm s
  by_contra hlt
  push Not at hlt
  have hneg : ⟪ODE.boundedLipschitzFlow V hv_lip hv_bdd x t, e₂⟫_ℝ ≤ -γ₀ := by
    have h := habs t
    rcases le_or_gt 0 ⟪ODE.boundedLipschitzFlow V hv_lip hv_bdd x t, e₂⟫_ℝ with h0 | h0
    · rw [abs_of_nonneg h0] at h; linarith
    · rw [abs_of_neg h0] at h; linarith
  let g : ℝ → ℝ := fun s ↦ ⟪ODE.boundedLipschitzFlow V hv_lip hv_bdd x s, e₂⟫_ℝ
  have hg_cont : Continuous g :=
    ((ODE.continuous_boundedLipschitzFlow V hv_lip hv_bdd).comp
      (continuous_const.prodMk continuous_id)).inner continuous_const
  have h0_mem : (0 : ℝ) ∈ Icc (g t) (g 0) := by
    refine ⟨by linarith, ?_⟩
    simpa only [g, ODE.boundedLipschitzFlow_zero] using hγ₀.le.trans hx
  have hsub : Icc (g t) (g 0) ⊆ g '' uIcc t 0 :=
    Set.Icc_subset_uIcc.trans (intermediate_value_uIcc hg_cont.continuousOn)
  obtain ⟨s, _, hs⟩ := hsub h0_mem
  have hs_abs := habs s
  change γ₀ ≤ |g s| at hs_abs
  rw [hs, abs_zero] at hs_abs
  linarith

/-! ### 4. Quantitative $(\nabla)$-Deformation Lemmas -/

private lemma flow_energy_drop {I : H → ℝ} (hI : ContDiff ℝ 1 I) {V : H → H}
    (hv_lip : ∀ x : H, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L V (Metric.ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : H, ‖V x‖ ≤ M)
    {m T : ℝ} (hT : 0 ≤ T) {x : H}
    (hderiv : ∀ s ∈ Icc 0 T,
      fderiv ℝ I (ODE.boundedLipschitzFlow V hv_lip hv_bdd x s)
        (V (ODE.boundedLipschitzFlow V hv_lip hv_bdd x s)) ≤ -m) :
    I (ODE.boundedLipschitzFlow V hv_lip hv_bdd x T) + m * T ≤ I x := by
  let g : ℝ → ℝ := fun s ↦ I (ODE.boundedLipschitzFlow V hv_lip hv_bdd x s) + m * s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g
      (fderiv ℝ I (ODE.boundedLipschitzFlow V hv_lip hv_bdd x s)
        (V (ODE.boundedLipschitzFlow V hv_lip hv_bdd x s)) + m) s := fun s ↦ by
    have h1 := ((hI.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s
      (ODE.hasDerivAt_boundedLipschitzFlow V hv_lip hv_bdd x s)
    have h2 : HasDerivAt (fun r : ℝ ↦ m * r) m s := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [smul_eq_mul]
      have hsub : m * (s + t) - m * s = t * m := by ring
      rw [hsub, inv_mul_cancel_left₀ ht]
    exact h1.add h2
  have hanti : AntitoneOn g (Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hg_deriv s).deriv]
      linarith [hderiv s (interior_subset hs)])
  have hle := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simpa only [g, ODE.boundedLipschitzFlow_zero, mul_zero, add_zero] using hle

private def concatDeformation {M : Type*} [TopologicalSpace M]
    (Φ₁ Φ₂ : C(unitInterval × M, M)) : C(unitInterval × M, M) where
  toFun p :=
    let s₁ : unitInterval := projIcc 0 1 zero_le_one (2 * (p.1 : ℝ))
    let s₂ : unitInterval := projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1)
    Φ₂ (s₂, Φ₁ (s₁, p.2))
  continuous_toFun := by
    have hs₁ : Continuous fun p : unitInterval × M ↦
        projIcc (0 : ℝ) 1 zero_le_one (2 * (p.1 : ℝ)) :=
      continuous_projIcc.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
    have hs₂ : Continuous fun p : unitInterval × M ↦
        projIcc (0 : ℝ) 1 zero_le_one (2 * (p.1 : ℝ) - 1) :=
      continuous_projIcc.comp
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)
    exact Φ₂.continuous.comp (hs₂.prodMk (Φ₁.continuous.comp (hs₁.prodMk continuous_snd)))

private lemma concatDeformation_zero {M : Type*} [TopologicalSpace M]
    (Φ₁ Φ₂ : C(unitInterval × M, M)) (h₁ : ∀ y, Φ₁ (0, y) = y) (h₂ : ∀ y, Φ₂ (0, y) = y)
    (y : M) : concatDeformation Φ₁ Φ₂ (0, y) = y := by
  have hs₁ : projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0 := by
    ext; simp [projIcc_left]
  have hs₂ : projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : unitInterval) : ℝ) - 1) = 0 := by
    ext; simp [projIcc_of_le_left]
  change Φ₂ (projIcc 0 1 zero_le_one (2 * ((0 : unitInterval) : ℝ) - 1),
    Φ₁ (projIcc 0 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)), y)) = y
  rw [hs₁, hs₂, h₁, h₂]

private lemma concatDeformation_one {M : Type*} [TopologicalSpace M]
    (Φ₁ Φ₂ : C(unitInterval × M, M)) (y : M) :
    concatDeformation Φ₁ Φ₂ (1, y) = Φ₂ (1, Φ₁ (1, y)) := by
  have hs₁ : projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : unitInterval) : ℝ)) = 1 := by
    ext; simp [projIcc_of_right_le]
  have hs₂ : projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
    ext
    rw [show 2 * ((1 : unitInterval) : ℝ) - 1 = 1 by norm_num]
    simp
  change Φ₂ (projIcc 0 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1),
    Φ₁ (projIcc 0 1 zero_le_one (2 * ((1 : unitInterval) : ℝ)), y)) = Φ₂ (1, Φ₁ (1, y))
  rw [hs₁, hs₂]

private lemma concatDeformation_energy_le {M : Type*} [TopologicalSpace M] {J : M → ℝ}
    (Φ₁ Φ₂ : C(unitInterval × M, M))
    (h₁ : ∀ t y, J (Φ₁ (t, y)) ≤ J y) (h₂ : ∀ t y, J (Φ₂ (t, y)) ≤ J y)
    (t : unitInterval) (y : M) : J (concatDeformation Φ₁ Φ₂ (t, y)) ≤ J y :=
  (h₂ _ _).trans (h₁ _ _)

private lemma exists_tubular_pushdown {I : H → ℝ} (hI : ContDiff ℝ 1 I)
    {X : Submodule ℝ H} [X.HasOrthogonalProjection]
    {a b γ δ γ₀ u' u v v' : ℝ} (hδ : 0 < δ) (hγ₀' : γ₀ < γ / 2)
    (hγ : 0 < γ)
    (hnabla : ∀ w : H, a ≤ I w → I w ≤ b → ‖w - X.starProjection w‖ ≤ γ →
      δ ≤ ‖X.starProjection (hilbertGradient I w)‖)
    (hps : ∀ c ∈ Icc a b, TauCeti.IsPalaisSmaleAt I c)
    (hau' : a < u') (hu'u : u' < u) (huv : u ≤ v) (hvv' : v < v') (hv'b : v' < b)
    (hno : ∀ w : H, u' ≤ I w → I w ≤ v' → fderiv ℝ I w ≠ 0) :
    let M : Set H := {w : H | γ₀ ≤ ‖w - X.starProjection w‖}
    ∃ (Φ : C(unitInterval × M, M)) (h : M ≃ₜ M),
      (∀ y : M, Φ (0, y) = y) ∧
      (∀ y : M, Φ (1, y) = h y) ∧
      (∀ t : unitInterval, ∀ y : M, I (Φ (t, y)) ≤ I y) ∧
      (∀ y : M, I y ≤ v → I (Φ (1, y)) ≤ u) := by
  intro M
  obtain ⟨μ, hμ, hgrad⟩ := exists_grad_lowerBound_of_palaisSmale_avoiding hI hps
    hau'.le hv'b.le isOpen_empty fun w hw1 hw2 hcrit ↦ (hno w hw1 hw2 hcrit).elim
  obtain ⟨V, hv_lip, hv_norm, hv_dec, hv_X, hv_strict⟩ := exists_nabla_pseudogradient hI
    hγ hδ hμ hnabla hau' hu'u huv hvv' hv'b isOpen_empty hgrad
  have hv_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : H, ‖V y‖ ≤ C := ⟨1, zero_le_one, hv_norm⟩
  let m : ℝ := min (δ / 2) (μ / 2)
  have hm : 0 < m := lt_min (half_pos hδ) (half_pos hμ)
  let T : ℝ := (v - u) / m + 1
  have hT : 0 < T := by
    have : 0 ≤ (v - u) / m := div_nonneg (sub_nonneg.mpr huv) hm.le
    linarith
  have hpres : ∀ (y : M) (t : ℝ), ODE.boundedLipschitzFlow V hv_lip hv_bdd y.1 t ∈ M :=
    fun y t ↦ nablaFlow_preserves_tubularComplement hv_lip hv_bdd hγ₀' hv_X y.2 t
  let Φ : C(unitInterval × M, M) :=
    ⟨fun p ↦ ⟨ODE.boundedLipschitzFlow V hv_lip hv_bdd p.2.1 (T * (p.1 : ℝ)), hpres p.2 _⟩,
      ((ODE.continuous_boundedLipschitzFlow V hv_lip hv_bdd).comp
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).subtype_mk _⟩
  let h : M ≃ₜ M :=
    { toFun := fun y ↦ ⟨ODE.boundedLipschitzFlow V hv_lip hv_bdd y.1 T, hpres y T⟩
      invFun := fun y ↦ ⟨ODE.boundedLipschitzFlow V hv_lip hv_bdd y.1 (-T), hpres y (-T)⟩
      left_inv := fun y ↦ by
        ext
        simp only [← ODE.boundedLipschitzFlow_add, add_neg_cancel, ODE.boundedLipschitzFlow_zero]
      right_inv := fun y ↦ by
        ext
        simp only [← ODE.boundedLipschitzFlow_add, neg_add_cancel, ODE.boundedLipschitzFlow_zero]
      continuous_toFun := ((ODE.continuous_boundedLipschitzFlow V hv_lip hv_bdd).comp
        (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
      continuous_invFun := ((ODE.continuous_boundedLipschitzFlow V hv_lip hv_bdd).comp
        (continuous_subtype_val.prodMk continuous_const)).subtype_mk _ }
  refine ⟨Φ, h, ?_, ?_, ?_, ?_⟩
  · intro y
    ext
    simp [Φ, ODE.boundedLipschitzFlow_zero]
  · intro y
    ext
    simp [Φ, h]
  · intro t y
    have hle := ODE.boundedLipschitzFlow_le_of_deriv_nonpos V hv_lip hv_bdd
      (hI.differentiable one_ne_zero) hv_dec y.1 (mul_nonneg hT.le t.2.1)
    simpa only [Φ, ContinuousMap.coe_mk, ODE.boundedLipschitzFlow_zero] using hle
  · intro y hy
    by_contra hgt
    push Not at hgt
    have hgt' : u < I (ODE.boundedLipschitzFlow V hv_lip hv_bdd y.1 T) := by
      have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
      simpa only [Φ, ContinuousMap.coe_mk, h1, mul_one] using hgt
    have hdrop := flow_energy_drop hI hv_lip hv_bdd hT.le (m := m) (x := y.1) fun s hs ↦ by
      have hs_hi : I (ODE.boundedLipschitzFlow V hv_lip hv_bdd y.1 s) ≤ v := by
        have h1 := ODE.boundedLipschitzFlow_le_of_deriv_nonpos V hv_lip hv_bdd
          (hI.differentiable one_ne_zero) hv_dec y.1 hs.1
        rw [ODE.boundedLipschitzFlow_zero] at h1
        exact h1.trans hy
      have hs_lo : u ≤ I (ODE.boundedLipschitzFlow V hv_lip hv_bdd y.1 s) := by
        have h1 := ODE.boundedLipschitzFlow_le_of_deriv_nonpos V hv_lip hv_bdd
          (hI.differentiable one_ne_zero) hv_dec y.1 hs.2
        exact hgt'.le.trans h1
      exact hv_strict _ hs_lo hs_hi (notMem_empty _)
    have hmT : m * T = (v - u) + m := by
      dsimp only [T]
      field_simp [hm.ne']
    linarith

/-- **Quantitative $(\nabla)$-deformation on a separated half-space**: if $e_2 \in X^\perp$
satisfies $\|y - P_X y\| = |\langle y, e_2 \rangle|$ and $I$ has no critical points in
$M_+ \cap I^{-1}([a, b])$, where $M_+ = \{w \mid \langle w, e_2 \rangle \ge \gamma_0\}$ with
$0 < \gamma_0 < \gamma / 2$, then for every $[a_1, b_1] \subset (a, b)$ there exists a continuous
energy-nonincreasing deformation $\Phi \colon [0, 1] \times M_+ \to M_+$ pushing
$I^{b_1} \cap M_+$ into $I^{a_1} \cap M_+$. -/
theorem exists_nabla_deformation_of_no_critical_on {I : H → ℝ} (hI : ContDiff ℝ 1 I)
    {X : Submodule ℝ H} [X.HasOrthogonalProjection]
    {a b γ δ γ₀ a₁ b₁ : ℝ} (hδ : 0 < δ) (hγ₀ : 0 < γ₀) (hγ₀_lt : γ₀ < γ / 2)
    (hnabla : ∀ w : H, a ≤ I w → I w ≤ b → ‖w - X.starProjection w‖ ≤ γ →
      δ ≤ ‖X.starProjection (hilbertGradient I w)‖)
    (haa₁ : a < a₁) (ha₁b₁ : a₁ ≤ b₁) (hb₁b : b₁ < b)
    (hps : ∀ c ∈ Icc a b, TauCeti.IsPalaisSmaleAt I c)
    {e₂ : H} (he₂_norm : ∀ y : H, ‖y - X.starProjection y‖ = |⟪y, e₂⟫_ℝ|)
    (hno : ∀ w : H, γ₀ ≤ ⟪w, e₂⟫_ℝ → I w ∈ Icc a b → fderiv ℝ I w ≠ 0) :
    ∃ Φ : C(unitInterval × {w : H | γ₀ ≤ ⟪w, e₂⟫_ℝ}, {w : H | γ₀ ≤ ⟪w, e₂⟫_ℝ}),
      (∀ y : {w : H | γ₀ ≤ ⟪w, e₂⟫_ℝ}, Φ (0, y) = y) ∧
      (∀ (t : unitInterval) (y : {w : H | γ₀ ≤ ⟪w, e₂⟫_ℝ}), I (Φ (t, y)) ≤ I y) ∧
      (∀ y : {w : H | γ₀ ≤ ⟪w, e₂⟫_ℝ}, I y ≤ b₁ → I (Φ (1, y)) ≤ a₁) := by
  let c₁' : ℝ := (a + a₁) / 2
  let c₂' : ℝ := (b₁ + b) / 2
  have hac₁' : a < c₁' := by dsimp [c₁']; linarith
  have hc₁'a₁ : c₁' < a₁ := by dsimp [c₁']; linarith
  have hb₁c₂' : b₁ < c₂' := by dsimp [c₂']; linarith
  have hc₂'b : c₂' < b := by dsimp [c₂']; linarith
  have hγ : 0 < γ := by linarith
  let N : Set H := {w : H | ⟪w, e₂⟫_ℝ < γ₀}
  have hN_open : IsOpen N :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  obtain ⟨μ, hμ, hgrad⟩ := exists_grad_lowerBound_of_palaisSmale_avoiding hI hps
    hac₁'.le hc₂'b.le hN_open fun w hw1 hw2 hcrit ↦ by
      by_contra hnot
      dsimp only [N, mem_ofPred_eq] at hnot
      push Not at hnot
      exact hno w hnot ⟨hac₁'.le.trans hw1, hw2.trans hc₂'b.le⟩ hcrit
  obtain ⟨V, hv_lip, hv_norm, hv_dec, hv_X, hv_strict⟩ := exists_nabla_pseudogradient hI
    hγ hδ hμ hnabla hac₁' hc₁'a₁ ha₁b₁ hb₁c₂' hc₂'b hN_open hgrad
  have hv_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : H, ‖V y‖ ≤ C := ⟨1, zero_le_one, hv_norm⟩
  let m : ℝ := min (δ / 2) (μ / 2)
  have hm : 0 < m := lt_min (half_pos hδ) (half_pos hμ)
  let T : ℝ := (b₁ - a₁) / m + 1
  have hT : 0 < T := by
    have : 0 ≤ (b₁ - a₁) / m := div_nonneg (sub_nonneg.mpr ha₁b₁) hm.le
    linarith
  have hpres : ∀ (y : {w : H | γ₀ ≤ ⟪w, e₂⟫_ℝ}) (t : ℝ),
      γ₀ ≤ ⟪ODE.boundedLipschitzFlow V hv_lip hv_bdd y.1 t, e₂⟫_ℝ :=
    fun y t ↦ nablaFlow_preserves_halfSpace hv_lip hv_bdd hγ₀ hγ₀_lt hv_X he₂_norm y.2 t
  let Φ : C(unitInterval × {w : H | γ₀ ≤ ⟪w, e₂⟫_ℝ}, {w : H | γ₀ ≤ ⟪w, e₂⟫_ℝ}) :=
    ⟨fun p ↦ ⟨ODE.boundedLipschitzFlow V hv_lip hv_bdd p.2.1 (T * (p.1 : ℝ)), hpres p.2 _⟩,
      ((ODE.continuous_boundedLipschitzFlow V hv_lip hv_bdd).comp
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).subtype_mk _⟩
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro y
    ext
    simp [Φ, ODE.boundedLipschitzFlow_zero]
  · intro t y
    have hle := ODE.boundedLipschitzFlow_le_of_deriv_nonpos V hv_lip hv_bdd
      (hI.differentiable one_ne_zero) hv_dec y.1 (mul_nonneg hT.le t.2.1)
    simpa only [Φ, ContinuousMap.coe_mk, ODE.boundedLipschitzFlow_zero] using hle
  · intro y hy
    by_contra hgt
    push Not at hgt
    have hgt' : a₁ < I (ODE.boundedLipschitzFlow V hv_lip hv_bdd y.1 T) := by
      have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
      simpa only [Φ, ContinuousMap.coe_mk, h1, mul_one] using hgt
    have hdrop := flow_energy_drop hI hv_lip hv_bdd hT.le (m := m) (x := y.1) fun s hs ↦ by
      have hs_hi : I (ODE.boundedLipschitzFlow V hv_lip hv_bdd y.1 s) ≤ b₁ := by
        have h1 := ODE.boundedLipschitzFlow_le_of_deriv_nonpos V hv_lip hv_bdd
          (hI.differentiable one_ne_zero) hv_dec y.1 hs.1
        rw [ODE.boundedLipschitzFlow_zero] at h1
        exact h1.trans hy
      have hs_lo : a₁ ≤ I (ODE.boundedLipschitzFlow V hv_lip hv_bdd y.1 s) := by
        have h1 := ODE.boundedLipschitzFlow_le_of_deriv_nonpos V hv_lip hv_bdd
          (hI.differentiable one_ne_zero) hv_dec y.1 hs.2
        exact hgt'.le.trans h1
      have hs_notN : ODE.boundedLipschitzFlow V hv_lip hv_bdd y.1 s ∉ N :=
        not_lt.mpr (hpres y s)
      exact hv_strict _ hs_lo hs_hi hs_notN
    have hmT : m * T = (b₁ - a₁) + m := by
      dsimp only [T]
      field_simp [hm.ne']
    linarith

/-- **Quantitative $(\nabla)$-deformation avoiding at most one critical point**: suppose $I$ is
$C^1$, satisfies the Palais--Smale condition on $[a, b]$ and a uniform tubular projected-gradient
lower bound on $[a, b]$, and has at most one critical point in $I^{-1}([a, b])$. Let
$M = \{w \mid \|w - P_X w\| \ge \gamma_0\}$ with $0 < \gamma_0 < \gamma / 2$ be nonempty. Then for
every $[a_1, b_1] \subset (a, b)$ there exist a continuous energy-nonincreasing deformation
$\Phi \colon [0, 1] \times M \to M$ and an open subset $U' \subseteq M$ whose inclusion
$U' \hookrightarrow M$ is nullhomotopic such that every $y \in M$ with $I(y) \le b_1$ satisfies
$I(\Phi(1, y)) \le a_1$ or $\Phi(1, y) \in U'$. -/
theorem exists_nabla_deformation_avoiding_single_critical {I : H → ℝ} (hI : ContDiff ℝ 1 I)
    {X : Submodule ℝ H} [X.HasOrthogonalProjection]
    {a b γ δ γ₀ a₁ b₁ : ℝ} (hδ : 0 < δ) (hγ₀ : 0 < γ₀) (hγ₀_lt : γ₀ < γ / 2)
    (hnabla : ∀ w : H, a ≤ I w → I w ≤ b → ‖w - X.starProjection w‖ ≤ γ →
      δ ≤ ‖X.starProjection (hilbertGradient I w)‖)
    (haa₁ : a < a₁) (ha₁b₁ : a₁ ≤ b₁) (hb₁b : b₁ < b)
    (hps : ∀ c ∈ Icc a b, TauCeti.IsPalaisSmaleAt I c)
    (hsub : {w : H | fderiv ℝ I w = 0 ∧ I w ∈ Icc a b}.Subsingleton)
    (hM_ne : ({w : H | γ₀ ≤ ‖w - X.starProjection w‖}).Nonempty) :
    let M : Set H := {w : H | γ₀ ≤ ‖w - X.starProjection w‖}
    ∃ (Φ : C(unitInterval × M, M)) (U' : Set M),
      IsOpen U' ∧
      (ContinuousMap.subtypeVal U').Nullhomotopic ∧
      (∀ y : M, Φ (0, y) = y) ∧
      (∀ t : unitInterval, ∀ y : M, I (Φ (t, y)) ≤ I y) ∧
      (∀ y : M, I y ≤ b₁ → I (Φ (1, y)) ≤ a₁ ∨ Φ (1, y) ∈ U') := by
  intro M
  have hγ : 0 < γ := by linarith
  have hnull_empty : (ContinuousMap.subtypeVal (∅ : Set M)).Nullhomotopic := by
    obtain ⟨m₀, hm₀⟩ := hM_ne
    refine ⟨⟨m₀, hm₀⟩, ?_⟩
    have heq : ContinuousMap.subtypeVal (∅ : Set M) =
        ContinuousMap.const (∅ : Set M) ⟨m₀, hm₀⟩ := by
      ext ⟨_, hx⟩
      exact hx.elim
    rw [heq]
  by_cases hcrit_ex : ∃ w₀ : H, fderiv ℝ I w₀ = 0 ∧ I w₀ ∈ Icc a₁ b₁
  · obtain ⟨w₀, hw₀_crit, hw₀_a₁, hw₀_b₁⟩ := hcrit_ex
    let c₀ : ℝ := I w₀
    have hw₀_ab : I w₀ ∈ Icc a b := ⟨haa₁.le.trans hw₀_a₁, hw₀_b₁.trans hb₁b.le⟩
    have huniq : ∀ w : H, a ≤ I w → I w ≤ b → fderiv ℝ I w = 0 → w = w₀ :=
      fun w hwa hwb hw ↦ hsub ⟨hw, hwa, hwb⟩ ⟨hw₀_crit, hw₀_ab⟩
    have hw₀_far : γ < ‖w₀ - X.starProjection w₀‖ :=
      nabla_no_critical_point_near hδ hnabla hw₀_ab.1 hw₀_ab.2 hw₀_crit
    let r : ℝ := γ / 4
    have hr : 0 < r := by dsimp [r]; linarith
    have hball_sub : Metric.ball w₀ r ⊆ M := fun z hz ↦ by
      have hdist : ‖w₀ - z‖ < r := by
        rw [← dist_eq_norm, dist_comm]
        exact Metric.mem_ball.mp hz
      have hproj_diff : ‖(w₀ - z) - X.starProjection (w₀ - z)‖ ≤ ‖w₀ - z‖ :=
        norm_sub_starProjection_le (w₀ - z)
      have hdecomp : w₀ - X.starProjection w₀ =
          (z - X.starProjection z) + ((w₀ - z) - X.starProjection (w₀ - z)) := by
        rw [map_sub]
        abel
      have htri : ‖w₀ - X.starProjection w₀‖ ≤
          ‖z - X.starProjection z‖ + ‖(w₀ - z) - X.starProjection (w₀ - z)‖ := by
        rw [hdecomp]
        exact norm_add_le _ _
      dsimp only [M, mem_ofPred_eq]
      dsimp only [r] at hdist
      linarith
    let c₁' : ℝ := (a + a₁) / 2
    let c₂' : ℝ := (b₁ + b) / 2
    have hac₁' : a < c₁' := by dsimp [c₁']; linarith
    have hc₁'a₁ : c₁' < a₁ := by dsimp [c₁']; linarith
    have hb₁c₂' : b₁ < c₂' := by dsimp [c₂']; linarith
    have hc₂'b : c₂' < b := by dsimp [c₂']; linarith
    obtain ⟨μ, hμ, hgrad⟩ := exists_grad_lowerBound_of_palaisSmale_avoiding hI hps
      hac₁'.le hc₂'b.le Metric.isOpen_ball fun w hw1 hw2 hcrit ↦ by
        rw [huniq w (hac₁'.le.trans hw1) (hw2.trans hc₂'b.le) hcrit]
        exact Metric.mem_ball_self (half_pos hr)
    let m : ℝ := min (δ / 2) (μ / 2)
    have hm : 0 < m := lt_min (half_pos hδ) (half_pos hμ)
    let ε₀ : ℝ := min (m * r / 8) (min ((c₀ - c₁') / 2) ((c₂' - c₀) / 2))
    have hε₀_pos : 0 < ε₀ := by
      dsimp only [ε₀]
      refine lt_min (by positivity) (lt_min ?_ ?_) <;> linarith
    have hε₀_mr : ε₀ ≤ m * r / 8 := min_le_left _ _
    have hε₀_lo : c₁' < c₀ - ε₀ := by
      have h1 : ε₀ ≤ (c₀ - c₁') / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hε₀_hi : c₀ + ε₀ < c₂' := by
      have h1 : ε₀ ≤ (c₂' - c₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    -- Stage 1: push `I^{b₁} ∩ M` into `I^{c₀ + ε₀} ∩ M`
    have hstage1 : ∃ Φ₁ : C(unitInterval × M, M),
        (∀ y : M, Φ₁ (0, y) = y) ∧
        (∀ t : unitInterval, ∀ y : M, I (Φ₁ (t, y)) ≤ I y) ∧
        (∀ y : M, I y ≤ b₁ → I (Φ₁ (1, y)) ≤ c₀ + ε₀) := by
      by_cases h1 : c₀ + ε₀ ≤ b₁
      · obtain ⟨Φ₁, _, hΦ₁_0, _, hΦ₁_dec, hΦ₁_end⟩ := exists_tubular_pushdown hI hδ hγ₀_lt hγ
          hnabla hps (u' := c₀ + ε₀ / 2) (u := c₀ + ε₀) (v := b₁) (v' := c₂')
          (by linarith) (by linarith) h1 hb₁c₂' hc₂'b fun w hw1 hw2 hcrit ↦ by
            have heq := huniq w (by linarith) (by linarith) hcrit
            rw [heq] at hw1
            linarith
        exact ⟨Φ₁, hΦ₁_0, hΦ₁_dec, hΦ₁_end⟩
      · refine ⟨⟨fun p ↦ p.2, continuous_snd⟩, fun _ ↦ rfl, fun _ _ ↦ le_rfl, fun y hy ↦ ?_⟩
        exact hy.trans (not_le.mp h1).le
    obtain ⟨Φ₁, hΦ₁_0, hΦ₁_dec, hΦ₁_end⟩ := hstage1
    -- Stage 2: flow across `[c₀ - ε₀, c₀ + ε₀]` avoiding `Metric.ball w₀ (r / 2)`
    obtain ⟨V₂, hv₂_lip, hv₂_norm, hv₂_dec, hv₂_X, hv₂_strict⟩ :=
      exists_nabla_pseudogradient hI hγ hδ hμ hnabla hac₁' hε₀_lo (by linarith) hε₀_hi hc₂'b
        Metric.isOpen_ball hgrad
    have hv₂_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : H, ‖V₂ y‖ ≤ C := ⟨1, zero_le_one, hv₂_norm⟩
    let T₂ : ℝ := 3 * ε₀ / m
    have hT₂_pos : 0 < T₂ := by positivity
    have hT₂_lt : T₂ < r / 2 := by
      dsimp only [T₂]
      rw [div_lt_iff₀ hm]
      linarith
    have hpres₂ : ∀ (y : M) (t : ℝ), ODE.boundedLipschitzFlow V₂ hv₂_lip hv₂_bdd y.1 t ∈ M :=
      fun y t ↦ nablaFlow_preserves_tubularComplement hv₂_lip hv₂_bdd hγ₀_lt hv₂_X y.2 t
    let Φ₂ : C(unitInterval × M, M) :=
      ⟨fun p ↦ ⟨ODE.boundedLipschitzFlow V₂ hv₂_lip hv₂_bdd p.2.1 (T₂ * (p.1 : ℝ)), hpres₂ p.2 _⟩,
        ((ODE.continuous_boundedLipschitzFlow V₂ hv₂_lip hv₂_bdd).comp
          ((continuous_subtype_val.comp continuous_snd).prodMk
            (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).subtype_mk _⟩
    have hΦ₂_0 : ∀ y : M, Φ₂ (0, y) = y := fun y ↦ by
      ext; simp [Φ₂, ODE.boundedLipschitzFlow_zero]
    have hΦ₂_dec : ∀ t : unitInterval, ∀ y : M, I (Φ₂ (t, y)) ≤ I y := fun t y ↦ by
      have hle := ODE.boundedLipschitzFlow_le_of_deriv_nonpos V₂ hv₂_lip hv₂_bdd
        (hI.differentiable one_ne_zero) hv₂_dec y.1 (mul_nonneg hT₂_pos.le t.2.1)
      simpa only [Φ₂, ContinuousMap.coe_mk, ODE.boundedLipschitzFlow_zero] using hle
    have hΦ₂_end : ∀ y : M, I y ≤ c₀ + ε₀ →
        I (Φ₂ (1, y)) ≤ c₀ - ε₀ ∨ (Φ₂ (1, y) : H) ∈ Metric.ball w₀ r := fun y hy ↦ by
      by_contra hboth
      push Not at hboth
      obtain ⟨hgt, hout⟩ := hboth
      have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
      have hgt' : c₀ - ε₀ < I (ODE.boundedLipschitzFlow V₂ hv₂_lip hv₂_bdd y.1 T₂) := by
        simpa only [Φ₂, ContinuousMap.coe_mk, h1, mul_one] using hgt
      have hout' : ODE.boundedLipschitzFlow V₂ hv₂_lip hv₂_bdd y.1 T₂ ∉ Metric.ball w₀ r := by
        simpa only [Φ₂, ContinuousMap.coe_mk, h1, mul_one] using hout
      have hdrop := flow_energy_drop hI hv₂_lip hv₂_bdd hT₂_pos.le (m := m) (x := y.1)
        fun s hs ↦ by
          have hs_hi : I (ODE.boundedLipschitzFlow V₂ hv₂_lip hv₂_bdd y.1 s) ≤ c₀ + ε₀ := by
            have h1 := ODE.boundedLipschitzFlow_le_of_deriv_nonpos V₂ hv₂_lip hv₂_bdd
              (hI.differentiable one_ne_zero) hv₂_dec y.1 hs.1
            rw [ODE.boundedLipschitzFlow_zero] at h1
            exact h1.trans hy
          have hs_lo : c₀ - ε₀ ≤ I (ODE.boundedLipschitzFlow V₂ hv₂_lip hv₂_bdd y.1 s) := by
            have h1 := ODE.boundedLipschitzFlow_le_of_deriv_nonpos V₂ hv₂_lip hv₂_bdd
              (hI.differentiable one_ne_zero) hv₂_dec y.1 hs.2
            exact hgt'.le.trans h1
          have hs_notB : ODE.boundedLipschitzFlow V₂ hv₂_lip hv₂_bdd y.1 s ∉
              Metric.ball w₀ (r / 2) := fun hin ↦ by
            have hmove : dist (ODE.boundedLipschitzFlow V₂ hv₂_lip hv₂_bdd y.1 T₂)
                (ODE.boundedLipschitzFlow V₂ hv₂_lip hv₂_bdd y.1 s) ≤ T₂ := by
              rw [dist_eq_norm]
              have hmv := ODE.norm_boundedLipschitzFlow_sub_le V₂ hv₂_lip hv₂_bdd hv₂_norm y.1 s T₂
              rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)] at hmv
              exact hmv.trans (by linarith [hs.1])
            have htri := dist_triangle (ODE.boundedLipschitzFlow V₂ hv₂_lip hv₂_bdd y.1 T₂)
              (ODE.boundedLipschitzFlow V₂ hv₂_lip hv₂_bdd y.1 s) w₀
            have hin' : dist (ODE.boundedLipschitzFlow V₂ hv₂_lip hv₂_bdd y.1 s) w₀ < r / 2 :=
              Metric.mem_ball.mp hin
            exact hout' (Metric.mem_ball.mpr (by linarith))
          exact hv₂_strict _ hs_lo hs_hi hs_notB
      have hmT₂ : m * T₂ = 3 * ε₀ := by
        dsimp only [T₂]
        field_simp [hm.ne']
      linarith
    -- Stage 3: push `I^{c₀ - ε₀} ∩ M` into `I^{a₁} ∩ M` via a homeomorphism `h₃ : M ≃ₜ M`
    have hstage3 : ∃ (Φ₃ : C(unitInterval × M, M)) (h₃ : M ≃ₜ M),
        (∀ y : M, Φ₃ (0, y) = y) ∧
        (∀ y : M, Φ₃ (1, y) = h₃ y) ∧
        (∀ t : unitInterval, ∀ y : M, I (Φ₃ (t, y)) ≤ I y) ∧
        (∀ y : M, I y ≤ c₀ - ε₀ → I (Φ₃ (1, y)) ≤ a₁) := by
      by_cases h3 : a₁ ≤ c₀ - ε₀
      · exact exists_tubular_pushdown hI hδ hγ₀_lt hγ hnabla hps
          (u' := c₁') (u := a₁) (v := c₀ - ε₀) (v' := c₀ - ε₀ / 2)
          hac₁' hc₁'a₁ h3 (by linarith) (by linarith) fun w hw1 hw2 hcrit ↦ by
            have heq := huniq w (by linarith) (by linarith) hcrit
            rw [heq] at hw2
            linarith
      · refine ⟨⟨fun p ↦ p.2, continuous_snd⟩, Homeomorph.refl M,
          fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ le_rfl, fun y hy ↦ ?_⟩
        exact hy.trans (not_le.mp h3).le
    obtain ⟨Φ₃, h₃, hΦ₃_0, hΦ₃_1, hΦ₃_dec, hΦ₃_end⟩ := hstage3
    let Φ : C(unitInterval × M, M) := concatDeformation (concatDeformation Φ₁ Φ₂) Φ₃
    let B_M : Set M := Subtype.val ⁻¹' Metric.ball w₀ r
    let U' : Set M := h₃ '' B_M
    have hU'_open : IsOpen U' :=
      h₃.isOpenMap _ (Metric.isOpen_ball.preimage continuous_subtype_val)
    have hU'_null : (ContinuousMap.subtypeVal U').Nullhomotopic := by
      let e : Metric.ball w₀ r ≃ₜ U' :=
        { toFun := fun z ↦ ⟨h₃ ⟨z.1, hball_sub z.2⟩, ⟨⟨z.1, hball_sub z.2⟩, z.2, rfl⟩⟩
          invFun := fun u ↦ ⟨(h₃.symm u.1).1, by
            rcases u.2 with ⟨y, hy, hyu⟩
            rw [← hyu, h₃.symm_apply_apply]
            exact hy⟩
          left_inv := fun z ↦ by
            ext
            simp
          right_inv := fun u ↦ by
            ext
            simp
          continuous_toFun :=
            (h₃.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
          continuous_invFun :=
            (continuous_subtype_val.comp
              (h₃.symm.continuous.comp continuous_subtype_val)).subtype_mk fun u ↦ by
                rcases u.2 with ⟨y, hy, hyu⟩
                rw [Function.comp_apply, Function.comp_apply, ← hyu, h₃.symm_apply_apply]
                exact hy }
      have hball_contr : ContractibleSpace (Metric.ball w₀ r) :=
        Metric.contractibleSpace_ball hr
      have hU'_contr : ContractibleSpace U' := e.symm.contractibleSpace
      have hid : (ContinuousMap.id U').Nullhomotopic := id_nullhomotopic U'
      simpa only [ContinuousMap.comp_id] using hid.comp_right (ContinuousMap.subtypeVal U')
    refine ⟨Φ, U', hU'_open, hU'_null, ?_, ?_, ?_⟩
    · intro y
      exact concatDeformation_zero _ _ (concatDeformation_zero _ _ hΦ₁_0 hΦ₂_0) hΦ₃_0 y
    · intro t y
      exact concatDeformation_energy_le (J := fun z : M ↦ I z) _ _
        (concatDeformation_energy_le (J := fun z : M ↦ I z) _ _ hΦ₁_dec hΦ₂_dec) hΦ₃_dec t y
    · intro y hy
      rw [concatDeformation_one, concatDeformation_one]
      rcases hΦ₂_end (Φ₁ (1, y)) (hΦ₁_end y hy) with hlow | hball
      · exact Or.inl (hΦ₃_end _ hlow)
      · refine Or.inr ?_
        rw [hΦ₃_1]
        exact ⟨Φ₂ (1, Φ₁ (1, y)), hball, rfl⟩
  · -- No critical point in `Icc a₁ b₁`
    have hwindow : ∃ u' v' : ℝ, a < u' ∧ u' < a₁ ∧ b₁ < v' ∧ v' < b ∧
        ∀ w : H, u' ≤ I w → I w ≤ v' → fderiv ℝ I w ≠ 0 := by
      by_cases hex : ∃ w₀ : H, fderiv ℝ I w₀ = 0 ∧ I w₀ ∈ Icc a b
      · obtain ⟨w₀, hw₀_crit, hw₀_ab⟩ := hex
        have huniq : ∀ w : H, a ≤ I w → I w ≤ b → fderiv ℝ I w = 0 → w = w₀ :=
          fun w hwa hwb hw ↦ hsub ⟨hw, hwa, hwb⟩ ⟨hw₀_crit, hw₀_ab⟩
        have hnot_in : ¬ (a₁ ≤ I w₀ ∧ I w₀ ≤ b₁) := fun h ↦ hcrit_ex ⟨w₀, hw₀_crit, h⟩
        rcases lt_or_ge (I w₀) a₁ with hlt | hge
        · refine ⟨(max a (I w₀) + a₁) / 2, (b₁ + b) / 2,
            by linarith [le_max_left a (I w₀)],
            by linarith [max_lt haa₁ hlt],
            by linarith, by linarith, fun w hw1 hw2 hcrit ↦ ?_⟩
          have heq := huniq w (by linarith [le_max_left a (I w₀)]) (by linarith) hcrit
          rw [heq] at hw1
          linarith [le_max_right a (I w₀)]
        · have hgt : b₁ < I w₀ := lt_of_not_ge fun hle ↦ hnot_in ⟨hge, hle⟩
          refine ⟨(a + a₁) / 2, (b₁ + min b (I w₀)) / 2,
            by linarith, by linarith,
            by linarith [lt_min hb₁b hgt],
            by linarith [min_le_left b (I w₀)], fun w hw1 hw2 hcrit ↦ ?_⟩
          have heq := huniq w (by linarith) (by linarith [min_le_left b (I w₀)]) hcrit
          rw [heq] at hw2
          linarith [min_le_right b (I w₀)]
      · refine ⟨(a + a₁) / 2, (b₁ + b) / 2,
          by linarith, by linarith, by linarith, by linarith, fun w hw1 hw2 hcrit ↦
          hex ⟨w, hcrit, by linarith, by linarith⟩⟩
    obtain ⟨u', v', hau', hu'a₁, hb₁v', hv'b, hno⟩ := hwindow
    obtain ⟨Φ, _, hΦ_0, _, hΦ_dec, hΦ_end⟩ :=
      exists_tubular_pushdown hI hδ hγ₀_lt hγ hnabla hps hau' hu'a₁ ha₁b₁ hb₁v' hv'b hno
    exact ⟨Φ, ∅, isOpen_empty, hnull_empty, hΦ_0, hΦ_dec, fun y hy ↦ Or.inl (hΦ_end y hy)⟩

end PaperLib.CriticalPoint
