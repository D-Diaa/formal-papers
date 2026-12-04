module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Strong-to-Trace-Norm Convergence for Compact and Nuclear Operators

This module establishes the bridge from uniformly bounded strong operator convergence to
operator-norm convergence on compact operators and trace-norm / nuclear-norm convergence on
trace-class and nuclear operators between Hilbert spaces.

## Main declarations

- `ContinuousLinearMap.tendsto_comp_of_isCompactOperator_of_tendsto_sot`: if a uniformly eventually
  bounded family of operators `B a : F →L[𝕜] G` converges strongly to `B₀` and `T : E →L[𝕜] F` is
  compact, then `B a ∘L T → B₀ ∘L T` in operator norm.
- `ContinuousLinearMap.tendsto_singularValue_comp_left_of_tendsto_sot`: singular values of
  `B a ∘L T` converge termwise to those of `B₀ ∘L T`.
- `ContinuousLinearMap.tendsto_nuclearENorm_toReal_comp_left_sub_zero`,
  `ContinuousLinearMap.tendsto_nuclearENorm_comp_left_sub_zero`,
  `ContinuousLinearMap.tendsto_nuclearENorm_toReal_comp_right_sub_zero`,
  `ContinuousLinearMap.tendsto_nuclearENorm_toReal_comp_two_sided_sub_zero`: strong convergence of
  uniformly bounded multipliers lifts to convergence in the trace-class / nuclear norm (left,
  right via adjoints, and two-sided).
- `TauCeti.OperatorIdealFamily.traceClassLeftComp`,
  `TauCeti.OperatorIdealFamily.traceClassRightComp`,
  `TauCeti.NuclearOperator.compLeft`, `TauCeti.NuclearOperator.compRight`: left and right
  composition maps on the trace-class and nuclear Banach carriers, together with strong-to-norm
  convergence theorems (`tendsto_traceClassLeftComp_of_tendsto_sot`,
  `tendsto_traceClassRightComp_of_tendsto_sot_adjoint`,
  `TauCeti.NuclearOperator.tendsto_compLeft_of_tendsto_sot`,
  `TauCeti.NuclearOperator.tendsto_compRight_of_tendsto_sot_adjoint`).
- `ContinuousLinearMap.tendsto_operatorTrace_comp_left_of_tendsto_sot`,
  `ContinuousLinearMap.tendsto_operatorTrace_comp_right_of_tendsto_sot_adjoint`,
  `ContinuousLinearMap.tendsto_operatorTrace_comp_two_sided_of_tendsto_sot`: convergence of
  canonical operator traces under uniformly bounded strong convergence.
-/

public section

open Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace

namespace ContinuousLinearMap

section CompactSOT

variable {𝕜 E F G α : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Strong-to-norm convergence on compact operators.** If `T : E →L[𝕜] F` is a compact operator
and a family `B : α → F →L[𝕜] G` is eventually uniformly norm-bounded along a filter `l` and
converges strongly to `B₀ : F →L[𝕜] G`, then `B a ∘L T → B₀ ∘L T` in operator norm. -/
theorem tendsto_comp_of_isCompactOperator_of_tendsto_sot {T : E →L[𝕜] F} (hT : IsCompactOperator T)
    {l : Filter α} {B : α → F →L[𝕜] G} {B₀ : F →L[𝕜] G}
    (hbdd : ∃ C : ℝ, ∀ᶠ a in l, ‖B a‖ ≤ C)
    (hsot : ∀ y : F, Tendsto (fun a ↦ B a y) l (𝓝 (B₀ y))) :
    Tendsto (fun a ↦ B a ∘L T) l (𝓝 (B₀ ∘L T)) := by
  classical
  obtain ⟨C, hC⟩ := hbdd
  let M : ℝ := max C 0 + ‖B₀‖ + 1
  have hM_pos : 0 < M := by
    have h1 : (0 : ℝ) ≤ max C 0 := le_max_right _ _
    have h2 : (0 : ℝ) ≤ ‖B₀‖ := norm_nonneg _
    linarith
  have hD_bdd : ∀ᶠ a in l, ‖B a - B₀‖ ≤ M := by
    filter_upwards [hC] with a ha
    have h1 : ‖B a - B₀‖ ≤ ‖B a‖ + ‖B₀‖ := norm_sub_le _ _
    have h2 : ‖B a‖ ≤ max C 0 := ha.trans (le_max_left _ _)
    linarith
  have hcomp : IsCompact (closure (T '' Metric.closedBall (0 : E) 1)) :=
    hT.isCompact_closure_image_closedBall 1
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ_pos : 0 < ε / (4 * M) := by positivity
  obtain ⟨t, -, ht_fin, hcover⟩ := exists_finite_cover_balls_of_isCompact_closure hcomp hδ_pos
  let s : Finset F := ht_fin.toFinset
  have hs_ev : ∀ᶠ a in l, ∀ y ∈ s, ‖(B a - B₀) y‖ < ε / 2 := by
    have hfin : ∀ y ∈ s, ∀ᶠ a in l, ‖(B a - B₀) y‖ < ε / 2 := by
      intro y _
      have hy : Tendsto (fun a ↦ dist (B a y) (B₀ y)) l (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp (hsot y)
      filter_upwards [hy.eventually (gt_mem_nhds (half_pos hε))] with a ha
      simpa [dist_eq_norm] using ha
    exact s.eventually_all.mpr hfin
  filter_upwards [hD_bdd, hs_ev] with a haM has
  rw [dist_eq_norm, ← sub_comp]
  have hle : ‖(B a - B₀) ∘L T‖ ≤ 3 * ε / 4 := by
    refine opNorm_le_of_unit_norm (by positivity) fun x hx ↦ ?_
    have hTx : T x ∈ T '' Metric.closedBall (0 : E) 1 := ⟨x, by simp [hx], rfl⟩
    obtain ⟨y, hyt, hy_ball⟩ := Set.mem_iUnion₂.mp (hcover hTx)
    have hys : y ∈ s := ht_fin.mem_toFinset.mpr hyt
    have hdist : ‖T x - y‖ < ε / (4 * M) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
    have h1 : ‖(B a - B₀) (T x - y)‖ ≤ M * (ε / (4 * M)) := by
      calc ‖(B a - B₀) (T x - y)‖
          ≤ ‖B a - B₀‖ * ‖T x - y‖ := (B a - B₀).le_opNorm _
        _ ≤ M * ‖T x - y‖ := mul_le_mul_of_nonneg_right haM (norm_nonneg _)
        _ ≤ M * (ε / (4 * M)) := mul_le_mul_of_nonneg_left hdist.le hM_pos.le
    have h1' : M * (ε / (4 * M)) = ε / 4 := by field_simp [hM_pos.ne']
    have h2 : ‖(B a - B₀) y‖ < ε / 2 := has y hys
    have hsplit : (B a - B₀) (T x) = (B a - B₀) (T x - y) + (B a - B₀) y := by
      rw [← map_add, sub_add_cancel]
    calc ‖((B a - B₀) ∘L T) x‖
        = ‖(B a - B₀) (T x)‖ := rfl
      _ = ‖(B a - B₀) (T x - y) + (B a - B₀) y‖ := by rw [hsplit]
      _ ≤ ‖(B a - B₀) (T x - y)‖ + ‖(B a - B₀) y‖ := norm_add_le _ _
      _ ≤ ε / 4 + ε / 2 := by linarith [h1, h1', h2]
      _ = 3 * ε / 4 := by ring
  linarith

/-- Pointwise convergence of singular values for left-composition of a compact operator with a
uniformly eventually bounded strongly convergent family. -/
theorem tendsto_singularValue_comp_left_of_tendsto_sot {T : E →L[𝕜] F} (hT : IsCompactOperator T)
    {l : Filter α} {B : α → F →L[𝕜] G} {B₀ : F →L[𝕜] G}
    (hbdd : ∃ C : ℝ, ∀ᶠ a in l, ‖B a‖ ≤ C)
    (hsot : ∀ y : F, Tendsto (fun a ↦ B a y) l (𝓝 (B₀ y))) (n : ℕ) :
    Tendsto (fun a ↦ (B a ∘L T).singularValue n) l (𝓝 ((B₀ ∘L T).singularValue n)) :=
  ((continuous_singularValue n).tendsto (B₀ ∘L T)).comp
    (tendsto_comp_of_isCompactOperator_of_tendsto_sot hT hbdd hsot)

end CompactSOT

section TraceNormSOT

variable {𝕜 E F G H α : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private theorem nuclearENorm_toReal_eq_tsum_singularValue (T : E →L[𝕜] F) :
    T.nuclearENorm.toReal = ∑' n : ℕ, (T.singularValue n : ℝ) := by
  rw [nuclearENorm_def, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]
  rfl

variable [CompleteSpace F]

/-- **Strong-to-trace-norm convergence (left composition, real norm form).** If `T : E →L[𝕜] F`
has finite nuclear gauge and `B : α → F →L[𝕜] G` is eventually uniformly bounded and converges
strongly to `B₀`, then `‖B a ∘L T - B₀ ∘L T‖₁ → 0`. -/
theorem tendsto_nuclearENorm_toReal_comp_left_sub_zero {T : E →L[𝕜] F}
    (hT : T.nuclearENorm < ∞) {l : Filter α} {B : α → F →L[𝕜] G} {B₀ : F →L[𝕜] G}
    (hbdd : ∃ C : ℝ, ∀ᶠ a in l, ‖B a‖ ≤ C)
    (hsot : ∀ y : F, Tendsto (fun a ↦ B a y) l (𝓝 (B₀ y))) :
    Tendsto (fun a ↦ (B a ∘L T - B₀ ∘L T).nuclearENorm.toReal) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd
  let M : ℝ := max C 0 + ‖B₀‖
  have hD_bdd : ∀ᶠ a in l, ‖B a - B₀‖ ≤ M := by
    filter_upwards [hC] with a ha
    have h1 : ‖B a - B₀‖ ≤ ‖B a‖ + ‖B₀‖ := norm_sub_le _ _
    have h2 : ‖B a‖ ≤ max C 0 := ha.trans (le_max_left _ _)
    linarith
  have hT_comp : IsCompactOperator T := isCompactOperator_of_nuclearENorm_ne_top hT.ne
  have hD_opNorm : Tendsto (fun a ↦ (B a - B₀) ∘L T) l (𝓝 0) := by
    have h0 := tendsto_comp_of_isCompactOperator_of_tendsto_sot hT_comp ⟨C, hC⟩ hsot
    simpa [sub_comp] using h0.sub_const (B₀ ∘L T)
  have hsing_zero : ∀ n : ℕ, Tendsto (fun a ↦ (((B a - B₀) ∘L T).singularValue n : ℝ)) l (𝓝 0) :=
    fun n ↦ by
      have h1 : Tendsto (fun a ↦ ((B a - B₀) ∘L T).singularValue n) l (𝓝 0) := by
        have hcomp := ((continuous_singularValue n).tendsto (0 : E →L[𝕜] G)).comp hD_opNorm
        simpa [Function.comp_def] using hcomp
      exact (NNReal.continuous_coe.tendsto 0).comp h1
  have hT_summ : Summable fun n : ℕ ↦ (T.singularValue n : ℝ) :=
    NNReal.summable_coe.mpr ((nuclearENorm_ne_top_iff_summable T).mp hT.ne)
  have hbound_summ : Summable fun n : ℕ ↦ M * (T.singularValue n : ℝ) := hT_summ.mul_left M
  have hdom : ∀ᶠ a in l, ∀ n : ℕ,
      ‖(((B a - B₀) ∘L T).singularValue n : ℝ)‖ ≤ M * (T.singularValue n : ℝ) := by
    filter_upwards [hD_bdd] with a ha n
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    have hle : (((B a - B₀) ∘L T).singularValue n : ℝ) ≤
        ‖B a - B₀‖ * (T.singularValue n : ℝ) := by
      exact_mod_cast singularValue_comp_le_left (B a - B₀) T n
    exact hle.trans (mul_le_mul_of_nonneg_right ha (NNReal.coe_nonneg _))
  have htannery :
      Tendsto (fun a ↦ ∑' n : ℕ, (((B a - B₀) ∘L T).singularValue n : ℝ)) l (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hbound_summ hsing_zero hdom
  refine htannery.congr fun a ↦ ?_
  rw [← sub_comp, nuclearENorm_toReal_eq_tsum_singularValue]

/-- **Strong-to-trace-norm convergence (left composition, extended-norm form).** -/
theorem tendsto_nuclearENorm_comp_left_sub_zero {T : E →L[𝕜] F}
    (hT : T.nuclearENorm < ∞) {l : Filter α} {B : α → F →L[𝕜] G} {B₀ : F →L[𝕜] G}
    (hbdd : ∃ C : ℝ, ∀ᶠ a in l, ‖B a‖ ≤ C)
    (hsot : ∀ y : F, Tendsto (fun a ↦ B a y) l (𝓝 (B₀ y))) :
    Tendsto (fun a ↦ (B a ∘L T - B₀ ∘L T).nuclearENorm) l (𝓝 0) := by
  have hreal := tendsto_nuclearENorm_toReal_comp_left_sub_zero hT hbdd hsot
  have hofReal :
      Tendsto (fun a ↦ ENNReal.ofReal (B a ∘L T - B₀ ∘L T).nuclearENorm.toReal) l (𝓝 0) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    simpa [Function.comp_def] using hcomp
  refine hofReal.congr fun a ↦ ?_
  have hfin : (B a ∘L T - B₀ ∘L T).nuclearENorm ≠ ∞ := by
    rw [← sub_comp]
    have h1 := nuclearENorm_comp_comp_le (B a - B₀) T (ContinuousLinearMap.id 𝕜 E)
    simp only [comp_id] at h1
    exact (h1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hT) eNorm_lt_top)).ne
  exact ENNReal.ofReal_toReal hfin

variable [CompleteSpace E] [CompleteSpace H]

/-- **Strong-to-trace-norm convergence (right composition via adjoints).** If `T : E →L[𝕜] F` has
finite nuclear gauge and `B : α → H →L[𝕜] E` is eventually uniformly bounded with strongly
convergent adjoints `(B a)† → B₀†`, then `‖T ∘L B a - T ∘L B₀‖₁ → 0`. -/
theorem tendsto_nuclearENorm_toReal_comp_right_sub_zero {T : E →L[𝕜] F}
    (hT : T.nuclearENorm < ∞) {l : Filter α} {B : α → H →L[𝕜] E} {B₀ : H →L[𝕜] E}
    (hbdd : ∃ C : ℝ, ∀ᶠ a in l, ‖B a‖ ≤ C)
    (hsot_adj : ∀ x : E, Tendsto (fun a ↦ (B a).adjoint x) l (𝓝 (B₀.adjoint x))) :
    Tendsto (fun a ↦ (T ∘L B a - T ∘L B₀).nuclearENorm.toReal) l (𝓝 0) := by
  have hT_adj : T.adjoint.nuclearENorm < ∞ := by simpa using hT
  have hbdd_adj : ∃ C : ℝ, ∀ᶠ a in l, ‖(B a).adjoint‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbdd
    refine ⟨C, hC.mono fun a ha ↦ ?_⟩
    simpa [LinearIsometryEquiv.norm_map] using ha
  have hleft := tendsto_nuclearENorm_toReal_comp_left_sub_zero hT_adj hbdd_adj hsot_adj
  refine hleft.congr fun a ↦ ?_
  have heq :
      (T ∘L B a - T ∘L B₀).adjoint = (B a).adjoint ∘L T.adjoint - B₀.adjoint ∘L T.adjoint := by
    rw [map_sub, adjoint_comp, adjoint_comp]
  rw [← nuclearENorm_adjoint (T ∘L B a - T ∘L B₀), heq]

/-- **Two-sided strong-to-trace-norm convergence.** If `T : E →L[𝕜] F` has finite nuclear gauge,
`A a → A₀` strongly with uniform norm bound, and `(B a)† → B₀†` strongly with uniform norm bound,
then `‖A a ∘L T ∘L B a - A₀ ∘L T ∘L B₀‖₁ → 0`. -/
theorem tendsto_nuclearENorm_toReal_comp_two_sided_sub_zero {T : E →L[𝕜] F}
    (hT : T.nuclearENorm < ∞) {l : Filter α}
    {A : α → F →L[𝕜] G} {A₀ : F →L[𝕜] G}
    {B : α → H →L[𝕜] E} {B₀ : H →L[𝕜] E}
    (hA_bdd : ∃ C : ℝ, ∀ᶠ a in l, ‖A a‖ ≤ C)
    (hA_sot : ∀ y : F, Tendsto (fun a ↦ A a y) l (𝓝 (A₀ y)))
    (hB_bdd : ∃ C : ℝ, ∀ᶠ a in l, ‖B a‖ ≤ C)
    (hB_adj : ∀ x : E, Tendsto (fun a ↦ (B a).adjoint x) l (𝓝 (B₀.adjoint x))) :
    Tendsto (fun a ↦ (A a ∘L T ∘L B a - A₀ ∘L T ∘L B₀).nuclearENorm.toReal) l (𝓝 0) := by
  obtain ⟨CA, hCA⟩ := hA_bdd
  let MA : ℝ := max CA 0
  have hright := tendsto_nuclearENorm_toReal_comp_right_sub_zero hT hB_bdd hB_adj
  have hTB₀_fin : (T ∘L B₀).nuclearENorm < ∞ := by
    have h1 := nuclearENorm_comp_comp_le (ContinuousLinearMap.id 𝕜 F) T B₀
    simp only [id_comp] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hT) eNorm_lt_top)
  have hleft := tendsto_nuclearENorm_toReal_comp_left_sub_zero hTB₀_fin ⟨CA, hCA⟩ hA_sot
  have hsum_zero :
      Tendsto (fun a ↦ MA * (T ∘L B a - T ∘L B₀).nuclearENorm.toReal +
        (A a ∘L (T ∘L B₀) - A₀ ∘L (T ∘L B₀)).nuclearENorm.toReal) l (𝓝 0) := by
    simpa using (hright.const_mul MA).add hleft
  refine squeeze_zero_norm' ?_ hsum_zero
  filter_upwards [hCA] with a ha
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hdecomp :
      A a ∘L T ∘L B a - A₀ ∘L T ∘L B₀ =
        A a ∘L (T ∘L B a - T ∘L B₀) + (A a ∘L (T ∘L B₀) - A₀ ∘L (T ∘L B₀)) := by
    ext x
    simp
  have hfin1 : (T ∘L B a - T ∘L B₀).nuclearENorm < ∞ := by
    rw [← comp_sub]
    have h1 := nuclearENorm_comp_comp_le (ContinuousLinearMap.id 𝕜 F) T (B a - B₀)
    simp only [id_comp] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hT) eNorm_lt_top)
  have hfin1' : (A a ∘L (T ∘L B a - T ∘L B₀)).nuclearENorm < ∞ := by
    have h1 := nuclearENorm_comp_comp_le (A a) (T ∘L B a - T ∘L B₀) (ContinuousLinearMap.id 𝕜 H)
    simp only [comp_id] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hfin1) eNorm_lt_top)
  have hfin2 : (A a ∘L (T ∘L B₀) - A₀ ∘L (T ∘L B₀)).nuclearENorm < ∞ := by
    rw [← sub_comp]
    have h1 := nuclearENorm_comp_comp_le (A a - A₀) (T ∘L B₀) (ContinuousLinearMap.id 𝕜 H)
    simp only [comp_id] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hTB₀_fin) eNorm_lt_top)
  have hterm1 : (A a ∘L (T ∘L B a - T ∘L B₀)).nuclearENorm.toReal ≤
      MA * (T ∘L B a - T ∘L B₀).nuclearENorm.toReal := by
    have h1 := nuclearENorm_comp_comp_le (A a) (T ∘L B a - T ∘L B₀) (ContinuousLinearMap.id 𝕜 H)
    simp only [comp_id] at h1
    have h2 : (A a ∘L (T ∘L B a - T ∘L B₀)).nuclearENorm ≤
        ‖A a‖ₑ * (T ∘L B a - T ∘L B₀).nuclearENorm := by
      refine h1.trans ?_
      exact mul_le_of_le_one_right' (by
        rw [eNorm_eq_nnNorm]
        exact_mod_cast norm_id_le (𝕜 := 𝕜) (E := H))
    have h3 : (A a ∘L (T ∘L B a - T ∘L B₀)).nuclearENorm.toReal ≤
        ‖A a‖ * (T ∘L B a - T ∘L B₀).nuclearENorm.toReal := by
      have hmul_ne : ‖A a‖ₑ * (T ∘L B a - T ∘L B₀).nuclearENorm ≠ ∞ :=
        ENNReal.mul_ne_top eNorm_ne_top hfin1.ne
      have hto := ENNReal.toReal_mono hmul_ne h2
      rwa [ENNReal.toReal_mul, toReal_eNorm] at hto
    exact h3.trans (mul_le_mul_of_nonneg_right (ha.trans (le_max_left _ _)) ENNReal.toReal_nonneg)
  have htri :
      (A a ∘L T ∘L B a - A₀ ∘L T ∘L B₀).nuclearENorm.toReal ≤
        (A a ∘L (T ∘L B a - T ∘L B₀)).nuclearENorm.toReal +
          (A a ∘L (T ∘L B₀) - A₀ ∘L (T ∘L B₀)).nuclearENorm.toReal := by
    rw [hdecomp, ← ENNReal.toReal_add hfin1'.ne hfin2.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1'.ne, hfin2.ne⟩)
      (nuclearENorm_add_le _ _)
  linarith

/-- **Strong convergence of canonical operator traces (left composition).** -/
theorem tendsto_operatorTrace_comp_left_of_tendsto_sot {T : E →L[𝕜] F}
    (hT : T.nuclearENorm < ∞) {l : Filter α} {B : α → F →L[𝕜] E} {B₀ : F →L[𝕜] E}
    (hbdd : ∃ C : ℝ, ∀ᶠ a in l, ‖B a‖ ≤ C)
    (hsot : ∀ y : F, Tendsto (fun a ↦ B a y) l (𝓝 (B₀ y))) :
    Tendsto (fun a ↦ (B a ∘L T).operatorTrace) l (𝓝 (B₀ ∘L T).operatorTrace) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
    (tendsto_nuclearENorm_toReal_comp_left_sub_zero hT hbdd hsot)
  have hmem_a := comp_left_mem_traceClass_of_nuclearENorm_lt_top hT (B a)
  have hmem_0 := comp_left_mem_traceClass_of_nuclearENorm_lt_top hT B₀
  have hmem_sub := Submodule.sub_mem _ hmem_a hmem_0
  have hsub : (B a ∘L T).operatorTrace - (B₀ ∘L T).operatorTrace =
      (B a ∘L T - B₀ ∘L T).operatorTrace := by
    have hadd := operatorTrace_add_of_mem_traceClass hmem_sub hmem_0
    have heq : B a ∘L T - B₀ ∘L T + B₀ ∘L T = B a ∘L T := sub_add_cancel _ _
    rw [heq] at hadd
    exact (eq_sub_of_add_eq hadd.symm).symm
  rw [hsub]
  exact norm_operatorTrace_le_nuclearENorm hmem_sub

/-- **Strong convergence of canonical operator traces (right composition via adjoints).** -/
theorem tendsto_operatorTrace_comp_right_of_tendsto_sot_adjoint {T : E →L[𝕜] F}
    (hT : T.nuclearENorm < ∞) {l : Filter α} {B : α → F →L[𝕜] E} {B₀ : F →L[𝕜] E}
    (hbdd : ∃ C : ℝ, ∀ᶠ a in l, ‖B a‖ ≤ C)
    (hsot_adj : ∀ x : E, Tendsto (fun a ↦ (B a).adjoint x) l (𝓝 (B₀.adjoint x))) :
    Tendsto (fun a ↦ (T ∘L B a).operatorTrace) l (𝓝 (T ∘L B₀).operatorTrace) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
    (tendsto_nuclearENorm_toReal_comp_right_sub_zero hT hbdd hsot_adj)
  have hmem_a := comp_right_mem_traceClass_of_nuclearENorm_lt_top hT (B a)
  have hmem_0 := comp_right_mem_traceClass_of_nuclearENorm_lt_top hT B₀
  have hmem_sub := Submodule.sub_mem _ hmem_a hmem_0
  have hsub : (T ∘L B a).operatorTrace - (T ∘L B₀).operatorTrace =
      (T ∘L B a - T ∘L B₀).operatorTrace := by
    have hadd := operatorTrace_add_of_mem_traceClass hmem_sub hmem_0
    have heq : T ∘L B a - T ∘L B₀ + T ∘L B₀ = T ∘L B a := sub_add_cancel _ _
    rw [heq] at hadd
    exact (eq_sub_of_add_eq hadd.symm).symm
  rw [hsub]
  exact norm_operatorTrace_le_nuclearENorm hmem_sub

/-- **Strong convergence of canonical operator traces (two-sided composition).** -/
theorem tendsto_operatorTrace_comp_two_sided_of_tendsto_sot [CompleteSpace G] {T : E →L[𝕜] F}
    (hT : T.nuclearENorm < ∞) {l : Filter α}
    {A : α → F →L[𝕜] G} {A₀ : F →L[𝕜] G}
    {B : α → G →L[𝕜] E} {B₀ : G →L[𝕜] E}
    (hA_bdd : ∃ C : ℝ, ∀ᶠ a in l, ‖A a‖ ≤ C)
    (hA_sot : ∀ y : F, Tendsto (fun a ↦ A a y) l (𝓝 (A₀ y)))
    (hB_bdd : ∃ C : ℝ, ∀ᶠ a in l, ‖B a‖ ≤ C)
    (hB_adj : ∀ x : E, Tendsto (fun a ↦ (B a).adjoint x) l (𝓝 (B₀.adjoint x))) :
    Tendsto (fun a ↦ (A a ∘L T ∘L B a).operatorTrace) l (𝓝 (A₀ ∘L T ∘L B₀).operatorTrace) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
    (tendsto_nuclearENorm_toReal_comp_two_sided_sub_zero hT hA_bdd hA_sot hB_bdd hB_adj)
  have hmem (L : F →L[𝕜] G) (R : G →L[𝕜] E) :
      L ∘L T ∘L R ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge G G).finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    exact (nuclearENorm_comp_comp_le L T R).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hT) eNorm_lt_top)
  have hmem_a := hmem (A a) (B a)
  have hmem_0 := hmem A₀ B₀
  have hmem_sub := Submodule.sub_mem _ hmem_a hmem_0
  have hsub : (A a ∘L T ∘L B a).operatorTrace - (A₀ ∘L T ∘L B₀).operatorTrace =
      (A a ∘L T ∘L B a - A₀ ∘L T ∘L B₀).operatorTrace := by
    have hadd := operatorTrace_add_of_mem_traceClass hmem_sub hmem_0
    have heq : A a ∘L T ∘L B a - A₀ ∘L T ∘L B₀ + A₀ ∘L T ∘L B₀ = A a ∘L T ∘L B a :=
      sub_add_cancel _ _
    rw [heq] at hadd
    exact (eq_sub_of_add_eq hadd.symm).symm
  rw [hsub]
  exact norm_operatorTrace_le_nuclearENorm hmem_sub

end TraceNormSOT

end ContinuousLinearMap

namespace TauCeti

section CarrierComposition

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {G : Type w} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Left composition of a trace-class carrier element by a bounded operator. -/
noncomputable def OperatorIdealFamily.traceClassLeftComp (A : F →L[𝕜] G)
    (T : ((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).Carrier) :
    ((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E G).Carrier :=
  ⟨A ∘L T.toContinuousLinearMap,
    (OperatorIdealFamily.traceClass.{u, v, w} 𝕜).comp_left_mem_finiteSubmodule A
      T.mem_finiteSubmodule⟩

/-- Right composition of a trace-class carrier element by a bounded operator. -/
noncomputable def OperatorIdealFamily.traceClassRightComp
    (T : ((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).Carrier)
    (B : H →L[𝕜] E) :
    ((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge H F).Carrier :=
  ⟨T.toContinuousLinearMap ∘L B,
    (OperatorIdealFamily.traceClass.{u, v, w} 𝕜).comp_right_mem_finiteSubmodule
      T.mem_finiteSubmodule B⟩

@[simp]
theorem OperatorIdealFamily.toContinuousLinearMap_traceClassLeftComp (A : F →L[𝕜] G)
    (T : ((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).Carrier) :
    (traceClassLeftComp A T).toContinuousLinearMap = A ∘L T.toContinuousLinearMap := (rfl)

@[simp]
theorem OperatorIdealFamily.toContinuousLinearMap_traceClassRightComp
    (T : ((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).Carrier)
    (B : H →L[𝕜] E) :
    (traceClassRightComp T B).toContinuousLinearMap = T.toContinuousLinearMap ∘L B := (rfl)

/-- Strong convergence of a uniformly eventually bounded family of left multipliers lifts to
convergence in the trace-class Banach carrier. -/
theorem OperatorIdealFamily.tendsto_traceClassLeftComp_of_tendsto_sot {α : Type*} {l : Filter α}
    (T : ((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).Carrier)
    {B : α → F →L[𝕜] G} {B₀ : F →L[𝕜] G}
    (hbdd : ∃ C : ℝ, ∀ᶠ a in l, ‖B a‖ ≤ C)
    (hsot : ∀ y : F, Tendsto (fun a ↦ B a y) l (𝓝 (B₀ y))) :
    Tendsto (fun a ↦ traceClassLeftComp (B a) T) l (𝓝 (traceClassLeftComp B₀ T)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hT : T.toContinuousLinearMap.nuclearENorm < ∞ := by
    simpa [OperatorIdealFamily.operatorGauge_apply, OperatorIdealFamily.gauge_traceClass] using
      T.gauge_lt_top
  simpa [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.gauge_traceClass] using
    ContinuousLinearMap.tendsto_nuclearENorm_toReal_comp_left_sub_zero hT hbdd hsot

/-- Strong convergence of adjoints of a uniformly eventually bounded family of right multipliers
lifts to convergence in the trace-class Banach carrier. -/
theorem OperatorIdealFamily.tendsto_traceClassRightComp_of_tendsto_sot_adjoint {α : Type*}
    {l : Filter α}
    (T : ((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).Carrier)
    {B : α → H →L[𝕜] E} {B₀ : H →L[𝕜] E}
    (hbdd : ∃ C : ℝ, ∀ᶠ a in l, ‖B a‖ ≤ C)
    (hsot_adj : ∀ x : E, Tendsto (fun a ↦ (B a).adjoint x) l (𝓝 (B₀.adjoint x))) :
    Tendsto (fun a ↦ traceClassRightComp T (B a)) l (𝓝 (traceClassRightComp T B₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hT : T.toContinuousLinearMap.nuclearENorm < ∞ := by
    simpa [OperatorIdealFamily.operatorGauge_apply, OperatorIdealFamily.gauge_traceClass] using
      T.gauge_lt_top
  simpa [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.gauge_traceClass] using
    ContinuousLinearMap.tendsto_nuclearENorm_toReal_comp_right_sub_zero hT hbdd hsot_adj

/-- Left composition of a nuclear operator in `NuclearOperator 𝕜 E F` by a bounded operator. -/
noncomputable def NuclearOperator.compLeft {D : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    {K L : Type*} [NormedAddCommGroup K] [NormedSpace 𝕜 K] [CompleteSpace K]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L] [CompleteSpace L]
    (A : K →L[𝕜] L) (T : NuclearOperator 𝕜 D K) : NuclearOperator 𝕜 D L :=
  NuclearOperator.mk' (comp_left_mem_nuclearOperators A T.toContinuousLinearMap_mem)

/-- Right composition of a nuclear operator in `NuclearOperator 𝕜 E F` by a bounded operator. -/
noncomputable def NuclearOperator.compRight {D K : Type*}
    [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace 𝕜 L] [CompleteSpace L]
    (T : NuclearOperator 𝕜 K L) (B : D →L[𝕜] K) : NuclearOperator 𝕜 D L :=
  NuclearOperator.mk' (comp_right_mem_nuclearOperators T.toContinuousLinearMap_mem B)

@[simp]
theorem NuclearOperator.toContinuousLinearMap_compLeft {D : Type*} [NormedAddCommGroup D]
    [NormedSpace 𝕜 D]
    {K L : Type*} [NormedAddCommGroup K] [NormedSpace 𝕜 K] [CompleteSpace K]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L] [CompleteSpace L]
    (A : K →L[𝕜] L) (T : NuclearOperator 𝕜 D K) :
    (T.compLeft A).toContinuousLinearMap = A ∘L T.toContinuousLinearMap :=
  NuclearOperator.toContinuousLinearMap_mk' _

@[simp]
theorem NuclearOperator.toContinuousLinearMap_compRight {D K : Type*}
    [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace 𝕜 L] [CompleteSpace L]
    (T : NuclearOperator 𝕜 K L) (B : D →L[𝕜] K) :
    (T.compRight B).toContinuousLinearMap = T.toContinuousLinearMap ∘L B :=
  NuclearOperator.toContinuousLinearMap_mk' _

/-- Strong convergence of a uniformly eventually bounded family of left multipliers lifts to
convergence in the projective Banach space `NuclearOperator 𝕜 E G` on Hilbert spaces. -/
theorem NuclearOperator.tendsto_compLeft_of_tendsto_sot {α : Type*} {l : Filter α}
    (T : NuclearOperator 𝕜 E F) {B : α → F →L[𝕜] G} {B₀ : F →L[𝕜] G}
    (hbdd : ∃ C : ℝ, ∀ᶠ a in l, ‖B a‖ ≤ C)
    (hsot : ∀ y : F, Tendsto (fun a ↦ B a y) l (𝓝 (B₀ y))) :
    Tendsto (fun a ↦ T.compLeft (B a)) l (𝓝 (T.compLeft B₀)) := by
  have htc := OperatorIdealFamily.tendsto_traceClassLeftComp_of_tendsto_sot
    (NuclearOperator.traceClassEquiv 𝕜 E F T) hbdd hsot
  have hsymm := ((NuclearOperator.traceClassEquiv 𝕜 E G).symm.continuous.tendsto _).comp htc
  have hlim :
      (NuclearOperator.traceClassEquiv 𝕜 E G).symm
          (OperatorIdealFamily.traceClassLeftComp B₀ (NuclearOperator.traceClassEquiv 𝕜 E F T)) =
        T.compLeft B₀ := by
    apply OperatorGauge.Carrier.ext
    simp
  rw [hlim] at hsymm
  refine hsymm.congr fun a ↦ ?_
  apply OperatorGauge.Carrier.ext
  simp

/-- Strong convergence of adjoints of a uniformly eventually bounded family of right multipliers
lifts to convergence in the projective Banach space `NuclearOperator 𝕜 H F` on Hilbert spaces. -/
theorem NuclearOperator.tendsto_compRight_of_tendsto_sot_adjoint {α : Type*} {l : Filter α}
    (T : NuclearOperator 𝕜 E F) {B : α → H →L[𝕜] E} {B₀ : H →L[𝕜] E}
    (hbdd : ∃ C : ℝ, ∀ᶠ a in l, ‖B a‖ ≤ C)
    (hsot_adj : ∀ x : E, Tendsto (fun a ↦ (B a).adjoint x) l (𝓝 (B₀.adjoint x))) :
    Tendsto (fun a ↦ T.compRight (B a)) l (𝓝 (T.compRight B₀)) := by
  have htc := OperatorIdealFamily.tendsto_traceClassRightComp_of_tendsto_sot_adjoint
    (NuclearOperator.traceClassEquiv 𝕜 E F T) hbdd hsot_adj
  have hsymm := ((NuclearOperator.traceClassEquiv 𝕜 H F).symm.continuous.tendsto _).comp htc
  have hlim :
      (NuclearOperator.traceClassEquiv 𝕜 H F).symm
          (OperatorIdealFamily.traceClassRightComp (NuclearOperator.traceClassEquiv 𝕜 E F T) B₀) =
        T.compRight B₀ := by
    apply OperatorGauge.Carrier.ext
    simp
  rw [hlim] at hsymm
  refine hsymm.congr fun a ↦ ?_
  apply OperatorGauge.Carrier.ext
  simp

end CarrierComposition

end TauCeti
