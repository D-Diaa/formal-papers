module

public import PaperLib.Dynamics.YoungTower.CylinderDistortion

import PaperLib.Dynamics.Birkhoff.BochnerErgodic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Sequences

/-!
# Canonical Log-Lipschitz Invariant Densities and Normalized Transfer Weights

Constructs the canonical positive uniformly bounded log-Lipschitz `L_m`-fixed density `ρ_*` of the
invariant measure `νbar` on any countable full-branch Gibbs–Markov map, together with the
normalized positive log-Lipschitz branch weights `J_*(j, y)` and multi-step weights `J_*(w, y)`
satisfying exact `νbar`-duality under standard Lean axioms.

## Main declarations

- `Dynamics.IsFullBranchGibbsMarkov.exists_lipschitz_density`: existence of a positive uniformly
  bounded log-Lipschitz `L_m`-fixed density `ρ_*` with `νbar = m.withDensity (ofReal ∘ ρ_*)`.
- `Dynamics.IsFullBranchGibbsMarkov.invDensity`, `Dynamics.IsFullBranchGibbsMarkov.invDensityLip`:
  canonical invariant density and its log-Lipschitz constant.
- `Dynamics.IsFullBranchGibbsMarkov.normWeight`, `Dynamics.IsFullBranchGibbsMarkov.normWeightLip`,
  `Dynamics.IsFullBranchGibbsMarkov.normWordWeight`: normalized single-step and multi-step branch
  weights, relative Lipschitz constant, unit-sum identity, and exact `νbar`-duality.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Dynamics

namespace IsFullBranchGibbsMarkov

variable {Q J : Type*} [MetricSpace Q] [CompleteSpace Q]
  [MeasurableSpace Q] [BorelSpace Q] [Countable J] [Nonempty J]
  {f : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β : ℝ}

private lemma abs_sub_le_of_abs_log_sub_le {a b M L d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haM : a ≤ M) (hbM : b ≤ M) (hlog : |Real.log a - Real.log b| ≤ L * d) :
    |a - b| ≤ M * L * d := by
  have hM0 : 0 ≤ M := ha.le.trans haM
  wlog hle : b ≤ a generalizing a b
  · rw [abs_sub_comm] at hlog ⊢; exact this hb ha hbM haM hlog (le_of_not_ge hle)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have hlog_pos : 0 ≤ Real.log a - Real.log b := sub_nonneg.mpr (Real.log_le_log hb hle)
  rw [abs_of_nonneg hlog_pos] at hlog
  have h1 : 1 - b / a ≤ Real.log (a / b) := by
    have hinv := Real.add_one_le_exp (-Real.log (a / b))
    rw [Real.exp_neg, Real.exp_log (div_pos ha hb), inv_div] at hinv; linarith
  rw [Real.log_div ha.ne' hb.ne'] at h1
  calc a - b = a * (1 - b / a) := by field_simp [ha.ne']
    _ ≤ a * (Real.log a - Real.log b) := mul_le_mul_of_nonneg_left h1 ha.le
    _ ≤ M * (L * d) := mul_le_mul haM hlog hlog_pos hM0
    _ = M * L * d := by ring

private lemma abs_sub_le_mul_of_abs_log_sub_le {a b L d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hL : 0 ≤ L) (hd1 : d ≤ 1) (hlog : |Real.log a - Real.log b| ≤ L * d) :
    |a - b| ≤ (L * Real.exp L) * b * d := by
  set u : ℝ := Real.log a - Real.log b
  have ha_eq : a = b * Real.exp u := by
    dsimp only [u]; rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb]; field_simp [hb.ne']
  have hu_le : |u| ≤ L := hlog.trans (mul_le_of_le_one_right hL hd1)
  have hexp_sub : |Real.exp u - 1| ≤ Real.exp L * |u| := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu0)), abs_of_nonneg hu0]
      have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      exact (by linarith : Real.exp u - 1 ≤ Real.exp u * u).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ((le_abs_self u).trans hu_le)) hu0)
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu0)), neg_sub,
        abs_of_nonpos hu0]
      nlinarith [Real.add_one_le_exp u, Real.one_le_exp hL]
  calc |a - b| = |b * (Real.exp u - 1)| := by rw [ha_eq]; ring_nf
    _ = b * |Real.exp u - 1| := by rw [abs_mul, abs_of_pos hb]
    _ ≤ b * (Real.exp L * (L * d)) :=
        mul_le_mul_of_nonneg_left
          (hexp_sub.trans (mul_le_mul_of_nonneg_left hlog (Real.exp_pos L).le)) hb.le
    _ = (L * Real.exp L) * b * d := by ring

private lemma setLIntegral_withDensity_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) {w φ : α → ℝ≥0∞} (hw : Measurable w) (hφ : Measurable φ) :
    ∫⁻ x in s, φ x ∂(μ.withDensity w) = ∫⁻ x in s, w x * φ x ∂μ := by
  rw [← lintegral_indicator hs, lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable
    (hφ.indicator hs).aemeasurable, ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx]

private lemma tendsto_tsum_of_dominated_nonneg {ι : Type*} {F : ℕ → ι → ℝ} {u g : ι → ℝ}
    (hg : Summable g) (hF0 : ∀ i j, 0 ≤ F i j) (hFle : ∀ i j, F i j ≤ g j)
    (htend : ∀ j, Tendsto (fun i ↦ F i j) atTop (𝓝 (u j))) :
    Summable u ∧ Tendsto (fun i ↦ ∑' j, F i j) atTop (𝓝 (∑' j, u j)) := by
  classical
  have hu0 : ∀ j, 0 ≤ u j := fun j ↦ ge_of_tendsto' (htend j) (fun i ↦ hF0 i j)
  have hule : ∀ j, u j ≤ g j := fun j ↦ le_of_tendsto' (htend j) (fun i ↦ hFle i j)
  have hu_sum : Summable u := Summable.of_nonneg_of_le hu0 hule hg
  have hFi_sum : ∀ i, Summable (F i) := fun i ↦ Summable.of_nonneg_of_le (hF0 i) (hFle i) hg
  refine ⟨hu_sum, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hε3 : 0 < ε / 3 := by linarith
  have hghas : Tendsto (fun s : Finset ι ↦ ∑ j ∈ s, g j) atTop (𝓝 (∑' j, g j)) := hg.hasSum
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hghas (ε / 3) hε3
  have htail_g : ∑' j : ↥(s : Set ι)ᶜ, g j < ε / 3 := by
    have hdist := hs s le_rfl
    rw [Real.dist_eq, ← hg.sum_add_tsum_compl (s := s)] at hdist
    have hnn : 0 ≤ ∑' j : ↥(s : Set ι)ᶜ, g j :=
      tsum_nonneg fun j ↦ (hu0 j.1).trans (hule j.1)
    linarith [abs_of_nonpos (by linarith : ∑ j ∈ s, g j -
      (∑ j ∈ s, g j + ∑' j : ↥(s : Set ι)ᶜ, g j) ≤ 0)]
  have hfin_tend : Tendsto (fun i ↦ ∑ j ∈ s, F i j) atTop (𝓝 (∑ j ∈ s, u j)) :=
    s.induction_on (by simp) fun a t hat ih ↦ by
      simp only [Finset.sum_insert hat]; exact (htend a).add ih
  obtain ⟨I₀, hI₀⟩ := Metric.tendsto_atTop.mp hfin_tend (ε / 3) hε3
  refine ⟨I₀, fun i hi ↦ ?_⟩
  rw [Real.dist_eq, ← (hFi_sum i).sum_add_tsum_compl (s := s),
    ← hu_sum.sum_add_tsum_compl (s := s)]
  have htFi0 : 0 ≤ ∑' j : ↥(s : Set ι)ᶜ, F i j := tsum_nonneg fun j ↦ hF0 i j.1
  have htFi : ∑' j : ↥(s : Set ι)ᶜ, F i j < ε / 3 :=
    (Summable.tsum_le_tsum (fun (j : ↥(s : Set ι)ᶜ) ↦ hFle i j.1)
      ((hFi_sum i).subtype _) (hg.subtype _)).trans_lt htail_g
  have htu0 : 0 ≤ ∑' j : ↥(s : Set ι)ᶜ, u j := tsum_nonneg fun j ↦ hu0 j.1
  have htu : ∑' j : ↥(s : Set ι)ᶜ, u j < ε / 3 :=
    (Summable.tsum_le_tsum (fun (j : ↥(s : Set ι)ᶜ) ↦ hule j.1)
      (hu_sum.subtype _) (hg.subtype _)).trans_lt htail_g
  have hmid : |(∑ j ∈ s, F i j) - (∑ j ∈ s, u j)| < ε / 3 := by
    simpa [Real.dist_eq] using hI₀ i hi
  have hsplit : (∑ j ∈ s, F i j + ∑' j : ↥(s : Set ι)ᶜ, F i j) -
      (∑ j ∈ s, u j + ∑' j : ↥(s : Set ι)ᶜ, u j) =
      ((∑ j ∈ s, F i j) - (∑ j ∈ s, u j)) +
        ((∑' j : ↥(s : Set ι)ᶜ, F i j) - (∑' j : ↥(s : Set ι)ᶜ, u j)) := by ring
  rw [hsplit]
  have htail_diff : |(∑' j : ↥(s : Set ι)ᶜ, F i j) - (∑' j : ↥(s : Set ι)ᶜ, u j)| <
      2 * (ε / 3) := by rw [abs_lt]; constructor <;> linarith
  linarith [abs_add_le ((∑ j ∈ s, F i j) - (∑ j ∈ s, u j))
    ((∑' j : ↥(s : Set ι)ᶜ, F i j) - (∑' j : ↥(s : Set ι)ᶜ, u j))]

private noncomputable def refIteratedDensity (h : IsFullBranchGibbsMarkov f m νbar P β)
    (n : ℕ) (y : Q) : ℝ :=
  (m.real Set.univ)⁻¹ * ∑' w : { w : List J // w.length = n }, h.wordJacobian w.1 y

private lemma summable_measureReal_wordPiece (h : IsFullBranchGibbsMarkov f m νbar P β) (n : ℕ) :
    Summable (fun w : { w : List J // w.length = n } ↦ m.real (wordPiece f P w.1)) ∧
      (∑' w : { w : List J // w.length = n }, m.real (wordPiece f P w.1)) = m.real Set.univ := by
  have : IsFiniteMeasure m := h.isFiniteMeasure_ref
  have hdisj := pairwise_disjoint_wordPiece_length (f := f) h.pairwise_disjoint n
  have hmeas : ∀ w : { w : List J // w.length = n }, MeasurableSet (wordPiece f P w.1) :=
    fun w ↦ measurableSet_wordPiece h.measurable_f h.measurableSet_piece w.1
  have htsum_m : (∑' w : { w : List J // w.length = n }, m (wordPiece f P w.1)) = m Set.univ := by
    rw [← measure_iUnion hdisj hmeas, iUnion_wordPiece_length (f := f) h.iUnion_piece n]
  refine ⟨ENNReal.summable_toReal (by rw [htsum_m]; exact measure_ne_top m Set.univ), ?_⟩
  simp_rw [measureReal_def]
  rw [← ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top m _, htsum_m]

private lemma summable_wordJacobian_length (h : IsFullBranchGibbsMarkov f m νbar P β)
    (n : ℕ) (y : Q) :
    Summable (fun w : { w : List J // w.length = n } ↦ h.wordJacobian w.1 y) :=
  Summable.of_nonneg_of_le (fun w ↦ (h.wordJacobian_pos w.1 y).le)
    (fun w ↦ (h.wordJacobian_bounds_of_measureReal w.1 y).2)
    ((h.summable_measureReal_wordPiece n).1.mul_left (h.renyiConst / m.real Set.univ))

private lemma refIteratedDensity_bounds (h : IsFullBranchGibbsMarkov f m νbar P β)
    (n : ℕ) (y : Q) :
    (h.renyiConst⁻¹ / m.real Set.univ) ≤ h.refIteratedDensity n y ∧
      h.refIteratedDensity n y ≤ (h.renyiConst / m.real Set.univ) := by
  have hmU : 0 < m.real Set.univ := h.measureReal_ref_univ_pos
  rcases h.summable_measureReal_wordPiece n with ⟨hreal_sum, htsum_real⟩
  constructor
  · have hlo := Summable.tsum_le_tsum
      (fun (w : { w : List J // w.length = n }) ↦ (h.wordJacobian_bounds_of_measureReal w.1 y).1)
      (hreal_sum.mul_left (h.renyiConst⁻¹ / m.real Set.univ))
      (h.summable_wordJacobian_length n y)
    rw [tsum_mul_left, htsum_real] at hlo
    dsimp only [refIteratedDensity]
    calc h.renyiConst⁻¹ / m.real Set.univ
        = (m.real Set.univ)⁻¹ * ((h.renyiConst⁻¹ / m.real Set.univ) * m.real Set.univ) := by
          field_simp [hmU.ne']
      _ ≤ (m.real Set.univ)⁻¹ * ∑' (w : { w : List J // w.length = n }), h.wordJacobian w.1 y :=
          mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hmU.le)
  · have hhi := Summable.tsum_le_tsum
      (fun (w : { w : List J // w.length = n }) ↦ (h.wordJacobian_bounds_of_measureReal w.1 y).2)
      (h.summable_wordJacobian_length n y)
      (hreal_sum.mul_left (h.renyiConst / m.real Set.univ))
    rw [tsum_mul_left, htsum_real] at hhi
    dsimp only [refIteratedDensity]
    calc (m.real Set.univ)⁻¹ * ∑' (w : { w : List J // w.length = n }), h.wordJacobian w.1 y
        ≤ (m.real Set.univ)⁻¹ * ((h.renyiConst / m.real Set.univ) * m.real Set.univ) :=
          mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hmU.le)
      _ = h.renyiConst / m.real Set.univ := by field_simp [hmU.ne']

private lemma refIteratedDensity_le_exp_mul (h : IsFullBranchGibbsMarkov f m νbar P β)
    (n : ℕ) (x y : Q) :
    h.refIteratedDensity n x ≤
      Real.exp ((h.jacDist / (1 - β)) * dist x y) * h.refIteratedDensity n y := by
  dsimp only [refIteratedDensity]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h.measureReal_ref_univ_pos.le)
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum
    (fun (w : { w : List J // w.length = n }) ↦ h.wordJacobian_le_exp_mul w.1 x y)
    (h.summable_wordJacobian_length n x)
    ((h.summable_wordJacobian_length n y).mul_left _)

private lemma continuous_refIteratedDensity (h : IsFullBranchGibbsMarkov f m νbar P β) (n : ℕ) :
    Continuous (h.refIteratedDensity n) := by
  set clo : ℝ := h.renyiConst⁻¹ / m.real Set.univ
  set chi : ℝ := h.renyiConst / m.real Set.univ
  set Llog : ℝ := h.jacDist / (1 - β)
  have hclo : 0 < clo := div_pos (inv_pos.mpr h.renyiConst_pos) h.measureReal_ref_univ_pos
  have hchi : 0 < chi := div_pos h.renyiConst_pos h.measureReal_ref_univ_pos
  have hLlog : 0 ≤ Llog := div_nonneg h.jacFun_spec.2.1 (sub_pos.mpr h.beta_lt_one).le
  have hlog : ∀ x y : Q,
      |Real.log (h.refIteratedDensity n x) - Real.log (h.refIteratedDensity n y)| ≤
        Llog * dist x y := fun x y ↦ by
    have hle : ∀ u v : Q,
        Real.log (h.refIteratedDensity n u) - Real.log (h.refIteratedDensity n v) ≤
          Llog * dist u v := fun u v ↦ by
      have hu : 0 < h.refIteratedDensity n u := hclo.trans_le (h.refIteratedDensity_bounds n u).1
      have hv : 0 < h.refIteratedDensity n v := hclo.trans_le (h.refIteratedDensity_bounds n v).1
      have h1 := Real.log_le_log hu (h.refIteratedDensity_le_exp_mul n u v)
      rw [Real.log_mul (Real.exp_pos _).ne' hv.ne', Real.log_exp] at h1; linarith
    rw [abs_le]
    exact ⟨by have h2 := hle y x; rw [dist_comm] at h2; linarith, hle x y⟩
  exact Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε / (chi * Llog + 1), div_pos hε (by positivity), fun y hy ↦ by
      rw [Real.dist_eq]
      have hlip := abs_sub_le_of_abs_log_sub_le
        (hclo.trans_le (h.refIteratedDensity_bounds n y).1)
        (hclo.trans_le (h.refIteratedDensity_bounds n x).1)
        (h.refIteratedDensity_bounds n y).2 (h.refIteratedDensity_bounds n x).2 (hlog y x)
      calc |h.refIteratedDensity n y - h.refIteratedDensity n x|
          ≤ (chi * Llog + 1) * dist y x :=
            hlip.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
        _ < (chi * Llog + 1) * (ε / (chi * Llog + 1)) :=
            mul_lt_mul_of_pos_left hy (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)⟩

private lemma exists_wordSnocEquiv (J : Type*) (n : ℕ) :
    ∃ e : (J × { w : List J // w.length = n }) ≃ { w : List J // w.length = n + 1 },
      ∀ (j : J) (u : { w : List J // w.length = n }), (e (j, u)).1 = u.1 ++ [j] := by
  let rev (k : ℕ) : { w : List J // w.length = k } ≃ { w : List J // w.length = k } :=
    { toFun := fun w ↦ ⟨w.1.reverse, by simp [w.2]⟩
      invFun := fun w ↦ ⟨w.1.reverse, by simp [w.2]⟩
      left_inv := fun w ↦ Subtype.ext w.1.reverse_reverse
      right_inv := fun w ↦ Subtype.ext w.1.reverse_reverse }
  let consEq : (J × { w : List J // w.length = n }) ≃ { w : List J // w.length = n + 1 } :=
    { toFun := fun p ↦ ⟨p.1 :: p.2.1, congrArg Nat.succ p.2.2⟩
      invFun := fun w ↦ match w with | ⟨j :: u, hw⟩ => (j, ⟨u, Nat.succ.inj hw⟩)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨w, hw⟩ ↦ by cases w with | nil => simp at hw | cons _ _ => rfl }
  refine ⟨(Equiv.prodCongr (Equiv.refl J) (rev n)).trans (consEq.trans (rev (n + 1))),
    fun j u ↦ ?_⟩
  change (j :: u.1.reverse).reverse = u.1 ++ [j]
  rw [List.reverse_cons, u.1.reverse_reverse]

private lemma summable_jacFun_inverseBranch (h : IsFullBranchGibbsMarkov f m νbar P β) (y : Q) :
    Summable (fun j : J ↦ h.jacFun (h.inverseBranch j y)) := by
  have heq : (fun j : J ↦ h.jacFun (h.inverseBranch j y)) =
      (fun w : { w : List J // w.length = 1 } ↦ h.wordJacobian w.1 y) ∘
        (fun j : J ↦ ⟨[j], rfl⟩) := by
    ext j; dsimp only [Function.comp_apply]
    rw [wordJacobian_cons, wordJacobian_nil, mul_one, wordBranch_cons, wordBranch_nil]
  rw [heq]
  exact (h.summable_wordJacobian_length 1 y).comp_injective fun _ _ h12 ↦ by
    simpa using congrArg Subtype.val h12

private lemma tsum_jacFun_mul_refIteratedDensity (h : IsFullBranchGibbsMarkov f m νbar P β)
    (n : ℕ) (y : Q) :
    ∑' j : J, h.jacFun (h.inverseBranch j y) * h.refIteratedDensity n (h.inverseBranch j y) =
      h.refIteratedDensity (n + 1) y := by
  obtain ⟨e, he⟩ := exists_wordSnocEquiv J n
  let F : J × { w : List J // w.length = n } → ℝ := fun p ↦
    h.jacFun (h.inverseBranch p.1 y) * h.wordJacobian p.2.1 (h.inverseBranch p.1 y)
  have hF_eq : ∀ p : J × { w : List J // w.length = n },
      F p = h.wordJacobian (e p).1 y := fun ⟨j, u⟩ ↦ by
    dsimp only [F]
    rw [he j u, h.wordJacobian_append u.1 [j] y, wordJacobian_cons, wordJacobian_nil,
      mul_one, wordBranch_cons, wordBranch_nil, mul_comm]
  have hF_sum : Summable F :=
    (e.summable_iff.mpr (h.summable_wordJacobian_length (n + 1) y)).congr fun p ↦ (hF_eq p).symm
  have hrow : ∀ j : J, Summable (fun u : { w : List J // w.length = n } ↦ F (j, u)) :=
    fun j ↦ (h.summable_wordJacobian_length n (h.inverseBranch j y)).mul_left
      (h.jacFun (h.inverseBranch j y))
  have hinner : ∑' j : J, ∑' u : { w : List J // w.length = n }, F (j, u) =
      ∑' w : { w : List J // w.length = n + 1 }, h.wordJacobian w.1 y :=
    (hF_sum.tsum_prod' hrow).symm.trans ((tsum_congr hF_eq).trans
      (e.tsum_eq fun (w : { w : List J // w.length = n + 1 }) ↦ h.wordJacobian w.1 y))
  have hlhs : (fun j : J ↦
      h.jacFun (h.inverseBranch j y) * h.refIteratedDensity n (h.inverseBranch j y)) =
      fun j ↦ (m.real Set.univ)⁻¹ * ∑' u : { w : List J // w.length = n }, F (j, u) :=
    funext fun j ↦ by
      dsimp only [refIteratedDensity, F]
      rw [← mul_assoc, mul_comm (h.jacFun _) (m.real Set.univ)⁻¹, mul_assoc, tsum_mul_left]
  rw [hlhs, tsum_mul_left, hinner]; rfl

private lemma lintegral_refIteratedDensity (h : IsFullBranchGibbsMarkov f m νbar P β) (n : ℕ) :
    ∫⁻ y, ENNReal.ofReal (h.refIteratedDensity n y) ∂m = 1 := by
  have : IsFiniteMeasure m := h.isFiniteMeasure_ref
  have hmU_pos : 0 < m Set.univ := h.measure_ref_univ_pos
  have hmU_top : m Set.univ ≠ ⊤ := measure_ne_top m Set.univ
  have hdisj := pairwise_disjoint_wordPiece_length (f := f) h.pairwise_disjoint n
  have hmeas : ∀ w : { w : List J // w.length = n }, MeasurableSet (wordPiece f P w.1) :=
    fun w ↦ measurableSet_wordPiece h.measurable_f h.measurableSet_piece w.1
  have hpt : ∀ y : Q, m Set.univ * ENNReal.ofReal (h.refIteratedDensity n y) =
      ∑' w : { w : List J // w.length = n }, ENNReal.ofReal (h.wordJacobian w.1 y) := fun y ↦ by
    dsimp only [refIteratedDensity]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr h.measureReal_ref_univ_pos.le),
      ENNReal.ofReal_inv_of_pos h.measureReal_ref_univ_pos, ofReal_measureReal,
      ← ENNReal.ofReal_tsum_of_nonneg
        (f := fun w : { w : List J // w.length = n } ↦ h.wordJacobian w.1 y)
        (fun w ↦ (h.wordJacobian_pos w.1 y).le) (h.summable_wordJacobian_length n y),
      ← mul_assoc, ENNReal.mul_inv_cancel hmU_pos.ne' hmU_top, one_mul]
  have hmul : m Set.univ * ∫⁻ y, ENNReal.ofReal (h.refIteratedDensity n y) ∂m = m Set.univ := by
    rw [← lintegral_const_mul (m Set.univ)
      (f := fun y ↦ ENNReal.ofReal (h.refIteratedDensity n y))
      (ENNReal.measurable_ofReal.comp (h.continuous_refIteratedDensity n).measurable)]
    simp_rw [hpt]
    rw [lintegral_tsum (f := fun (w : { w : List J // w.length = n }) a ↦
        ENNReal.ofReal (h.wordJacobian w.1 a)) fun w ↦
      (ENNReal.measurable_ofReal.comp (h.measurable_wordJacobian w.1)).aemeasurable]
    simp_rw [show ∀ w : { w : List J // w.length = n },
      ∫⁻ y, ENNReal.ofReal (h.wordJacobian w.1 y) ∂m = m (wordPiece f P w.1) from
        fun w ↦ (h.measure_wordPiece_eq_lintegral w.1).symm]
    rw [← measure_iUnion hdisj hmeas, iUnion_wordPiece_length (f := f) h.iUnion_piece n]
  calc ∫⁻ y, ENNReal.ofReal (h.refIteratedDensity n y) ∂m
      = (m Set.univ)⁻¹ * (m Set.univ * ∫⁻ y, ENNReal.ofReal (h.refIteratedDensity n y) ∂m) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hmU_pos.ne' hmU_top, one_mul]
    _ = (m Set.univ)⁻¹ * m Set.univ := by rw [hmul]
    _ = 1 := ENNReal.inv_mul_cancel hmU_pos.ne' hmU_top

private noncomputable def cesaroDensity (h : IsFullBranchGibbsMarkov f m νbar P β)
    (N : ℕ) (y : Q) : ℝ :=
  ((N : ℝ) + 1)⁻¹ * ∑ n ∈ Finset.range (N + 1), h.refIteratedDensity n y

private lemma continuous_cesaroDensity (h : IsFullBranchGibbsMarkov f m νbar P β) (N : ℕ) :
    Continuous (h.cesaroDensity N) := by
  have hsum : Continuous (fun y : Q ↦
      ∑ n ∈ Finset.range (N + 1), h.refIteratedDensity n y) :=
    (Finset.range (N + 1)).induction_on (by simpa using continuous_const) fun a s has ih ↦ by
      simp_rw [Finset.sum_insert has]
      exact (h.continuous_refIteratedDensity a).add ih
  exact continuous_const.mul hsum

private lemma cesaroDensity_bounds (h : IsFullBranchGibbsMarkov f m νbar P β) (N : ℕ) (y : Q) :
    (h.renyiConst⁻¹ / m.real Set.univ) ≤ h.cesaroDensity N y ∧
      h.cesaroDensity N y ≤ (h.renyiConst / m.real Set.univ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  constructor
  · dsimp only [cesaroDensity]
    calc h.renyiConst⁻¹ / m.real Set.univ
        = ((N : ℝ) + 1)⁻¹ * ∑ _n ∈ Finset.range (N + 1),
            (h.renyiConst⁻¹ / m.real Set.univ) := by
          simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hNpos.ne']
      _ ≤ ((N : ℝ) + 1)⁻¹ * ∑ n ∈ Finset.range (N + 1), h.refIteratedDensity n y :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun n _ ↦ (h.refIteratedDensity_bounds n y).1)
            (inv_nonneg.mpr hNpos.le)
  · dsimp only [cesaroDensity]
    calc ((N : ℝ) + 1)⁻¹ * ∑ n ∈ Finset.range (N + 1), h.refIteratedDensity n y
        ≤ ((N : ℝ) + 1)⁻¹ * ∑ _n ∈ Finset.range (N + 1),
            (h.renyiConst / m.real Set.univ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun n _ ↦ (h.refIteratedDensity_bounds n y).2)
            (inv_nonneg.mpr hNpos.le)
      _ = h.renyiConst / m.real Set.univ := by
          simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hNpos.ne']

private lemma abs_log_cesaroDensity_sub_le (h : IsFullBranchGibbsMarkov f m νbar P β)
    (N : ℕ) (x y : Q) :
    |Real.log (h.cesaroDensity N x) - Real.log (h.cesaroDensity N y)| ≤
      (h.jacDist / (1 - β)) * dist x y := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hclo : 0 < h.renyiConst⁻¹ / m.real Set.univ :=
    div_pos (inv_pos.mpr h.renyiConst_pos) h.measureReal_ref_univ_pos
  have hexp : ∀ u v : Q, h.cesaroDensity N u ≤
      Real.exp ((h.jacDist / (1 - β)) * dist u v) * h.cesaroDensity N v := fun u v ↦ by
    dsimp only [cesaroDensity]
    conv_rhs => rw [mul_left_comm, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun n _ ↦ h.refIteratedDensity_le_exp_mul n u v)
      (inv_nonneg.mpr hNpos.le)
  have hle : ∀ u v : Q, Real.log (h.cesaroDensity N u) - Real.log (h.cesaroDensity N v) ≤
      (h.jacDist / (1 - β)) * dist u v := fun u v ↦ by
    have hu : 0 < h.cesaroDensity N u := hclo.trans_le (h.cesaroDensity_bounds N u).1
    have hv : 0 < h.cesaroDensity N v := hclo.trans_le (h.cesaroDensity_bounds N v).1
    have h1 := Real.log_le_log hu (hexp u v)
    rw [Real.log_mul (Real.exp_pos _).ne' hv.ne', Real.log_exp] at h1; linarith
  rw [abs_le]
  exact ⟨by have h2 := hle y x; rw [dist_comm] at h2; linarith, hle x y⟩

private lemma tsum_jacFun_mul_cesaroDensity (h : IsFullBranchGibbsMarkov f m νbar P β)
    (N : ℕ) (y : Q) :
    ∑' j : J, h.jacFun (h.inverseBranch j y) * h.cesaroDensity N (h.inverseBranch j y) =
      h.cesaroDensity N y +
        ((N : ℝ) + 1)⁻¹ * (h.refIteratedDensity (N + 1) y - h.refIteratedDensity 0 y) := by
  have hterm_eq : (fun j : J ↦
      h.jacFun (h.inverseBranch j y) * h.cesaroDensity N (h.inverseBranch j y)) =
      fun j ↦ ((N : ℝ) + 1)⁻¹ * ∑ n ∈ Finset.range (N + 1),
        h.jacFun (h.inverseBranch j y) * h.refIteratedDensity n (h.inverseBranch j y) :=
    funext fun j ↦ by
      dsimp only [cesaroDensity]
      rw [← mul_assoc, mul_comm (h.jacFun _) ((N : ℝ) + 1)⁻¹, mul_assoc, Finset.mul_sum]
  have hsum_term : ∀ n ∈ Finset.range (N + 1),
      Summable (fun j : J ↦
        h.jacFun (h.inverseBranch j y) * h.refIteratedDensity n (h.inverseBranch j y)) :=
    fun n _ ↦ Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (h.jacFun_spec.2.2.1 _).le
        ((div_pos (inv_pos.mpr h.renyiConst_pos) h.measureReal_ref_univ_pos).le.trans
          (h.refIteratedDensity_bounds n _).1))
      (fun _ ↦ mul_le_mul_of_nonneg_left (h.refIteratedDensity_bounds n _).2
        (h.jacFun_spec.2.2.1 _).le)
      ((h.summable_jacFun_inverseBranch y).mul_right _)
  rw [hterm_eq, tsum_mul_left, Summable.tsum_finsetSum hsum_term]
  simp_rw [h.tsum_jacFun_mul_refIteratedDensity]
  have htele : (∑ n ∈ Finset.range (N + 1), h.refIteratedDensity (n + 1) y) =
      (∑ n ∈ Finset.range (N + 1), h.refIteratedDensity n y) +
        (h.refIteratedDensity (N + 1) y - h.refIteratedDensity 0 y) := by
    linarith [Finset.sum_range_succ (fun n ↦ h.refIteratedDensity n y) (N + 1),
      Finset.sum_range_succ' (fun n ↦ h.refIteratedDensity n y) (N + 1)]
  rw [htele, mul_add]; rfl

private lemma lintegral_finset_sum_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ℕ) (g : ℕ → α → ℝ≥0∞) (hg : ∀ k ∈ s, Measurable (g k)) :
    ∫⁻ x, (∑ k ∈ s, g k x) ∂μ = ∑ k ∈ s, ∫⁻ x, g k x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [lintegral_add_left (hg a (Finset.mem_insert_self a t)),
      ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)]

private lemma lintegral_cesaroDensity (h : IsFullBranchGibbsMarkov f m νbar P β) (N : ℕ) :
    ∫⁻ y, ENNReal.ofReal (h.cesaroDensity N y) ∂m = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hclo : 0 < h.renyiConst⁻¹ / m.real Set.univ :=
    div_pos (inv_pos.mpr h.renyiConst_pos) h.measureReal_ref_univ_pos
  have hpt : ∀ y : Q, ENNReal.ofReal ((N : ℝ) + 1) * ENNReal.ofReal (h.cesaroDensity N y) =
      ∑ n ∈ Finset.range (N + 1), ENNReal.ofReal (h.refIteratedDensity n y) := fun y ↦ by
    dsimp only [cesaroDensity]
    rw [← ENNReal.ofReal_mul hNpos.le, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul,
      ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hclo.le.trans (h.refIteratedDensity_bounds n y).1]
  have hmul : ENNReal.ofReal ((N : ℝ) + 1) * ∫⁻ y, ENNReal.ofReal (h.cesaroDensity N y) ∂m =
      ENNReal.ofReal ((N : ℝ) + 1) := by
    rw [← lintegral_const_mul (ENNReal.ofReal ((N : ℝ) + 1))
      (f := fun y ↦ ENNReal.ofReal (h.cesaroDensity N y))
      (ENNReal.measurable_ofReal.comp (h.continuous_cesaroDensity N).measurable)]
    simp_rw [hpt]
    rw [lintegral_finset_sum_apply m (Finset.range (N + 1))
      (fun n a ↦ ENNReal.ofReal (h.refIteratedDensity n a)) fun n _ ↦
      ENNReal.measurable_ofReal.comp (h.continuous_refIteratedDensity n).measurable]
    simp_rw [h.lintegral_refIteratedDensity]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← ENNReal.ofReal_natCast (N + 1), Nat.cast_add, Nat.cast_one]
  have hc_pos : ENNReal.ofReal ((N : ℝ) + 1) ≠ 0 := (ENNReal.ofReal_pos.mpr hNpos).ne'
  calc ∫⁻ y, ENNReal.ofReal (h.cesaroDensity N y) ∂m
      = (ENNReal.ofReal ((N : ℝ) + 1))⁻¹ *
          (ENNReal.ofReal ((N : ℝ) + 1) * ∫⁻ y, ENNReal.ofReal (h.cesaroDensity N y) ∂m) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc_pos ENNReal.ofReal_ne_top, one_mul]
    _ = 1 := by rw [hmul]; exact ENNReal.inv_mul_cancel hc_pos ENNReal.ofReal_ne_top

private lemma exists_fixed_lipschitz_prob_density (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∃ (ρstar : Q → ℝ) (clo chi Lρ : ℝ),
      Measurable ρstar ∧ 0 < clo ∧ clo ≤ chi ∧ 0 ≤ Lρ ∧
      (∀ y, clo ≤ ρstar y ∧ ρstar y ≤ chi) ∧
      (∀ x y, |Real.log (ρstar x) - Real.log (ρstar y)| ≤ Lρ * dist x y) ∧
      (∀ y, HasSum (fun j : J ↦ h.jacFun (h.inverseBranch j y) * ρstar (h.inverseBranch j y))
        (ρstar y)) ∧
      ∫⁻ x, ENNReal.ofReal (ρstar x) ∂m = 1 := by
  have : IsFiniteMeasure m := h.isFiniteMeasure_ref
  have : Nonempty Q := h.nonempty_space
  have : TopologicalSpace.SeparableSpace Q := h.separableSpace
  set clo : ℝ := h.renyiConst⁻¹ / m.real Set.univ
  set chi : ℝ := h.renyiConst / m.real Set.univ
  set Llog : ℝ := h.jacDist / (1 - β)
  have hclo : 0 < clo := div_pos (inv_pos.mpr h.renyiConst_pos) h.measureReal_ref_univ_pos
  have hchi : 0 < chi := div_pos h.renyiConst_pos h.measureReal_ref_univ_pos
  have hclo_le : clo ≤ chi := div_le_div_of_nonneg_right
    ((inv_le_one_of_one_le₀ h.one_le_renyiConst).trans h.one_le_renyiConst)
    h.measureReal_ref_univ_pos.le
  have hLlog : 0 ≤ Llog := div_nonneg h.jacFun_spec.2.1 (sub_pos.mpr h.beta_lt_one).le
  have hsN_lip : ∀ (N : ℕ) (x y : Q),
      |h.cesaroDensity N x - h.cesaroDensity N y| ≤ (chi * Llog) * dist x y := fun N x y ↦
    abs_sub_le_of_abs_log_sub_le (hclo.trans_le (h.cesaroDensity_bounds N x).1)
      (hclo.trans_le (h.cesaroDensity_bounds N y).1) (h.cesaroDensity_bounds N x).2
      (h.cesaroDensity_bounds N y).2 (h.abs_log_cesaroDensity_sub_le N x y)
  obtain ⟨dseq, hdseq⟩ := TopologicalSpace.exists_dense_seq Q
  let u : ℕ → (ℕ → Set.Icc clo chi) :=
    fun N k ↦ ⟨h.cesaroDensity N (dseq k), h.cesaroDensity_bounds N (dseq k)⟩
  obtain ⟨a_lim, _, φ_sub, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := u) (fun _ ↦ Set.mem_univ _)
  have hdseq_tend : ∀ k : ℕ, Tendsto (fun i : ℕ ↦ h.cesaroDensity (φ_sub i) (dseq k)) atTop
      (𝓝 (a_lim k : ℝ)) := fun k ↦ by
    have hproj : Continuous (fun g : ℕ → Set.Icc clo chi ↦ (g k : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply k)
    exact (hproj.tendsto a_lim).comp hφ_tend
  have hcauchy_all : ∀ y : Q, CauchySeq (fun i : ℕ ↦ h.cesaroDensity (φ_sub i) y) := fun y ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set δ : ℝ := ε / (3 * (chi * Llog + 1))
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hdseq y δ (div_pos hε (by positivity))
    obtain ⟨I₀, hI₀⟩ := Metric.cauchySeq_iff.mp (hdseq_tend k).cauchySeq (ε / 3) (by linarith)
    refine ⟨I₀, fun i hi j hj ↦ ?_⟩
    rw [Real.dist_eq]
    have h3 : (chi * Llog) * dist y (dseq k) < ε / 3 := calc
      (chi * Llog) * dist y (dseq k) ≤ (chi * Llog + 1) * dist y (dseq k) :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (chi * Llog + 1) * δ := mul_lt_mul_of_pos_left hk (by positivity)
      _ = ε / 3 := by
        dsimp only [δ]; field_simp [show (chi * Llog + 1 : ℝ) ≠ 0 by positivity]
    have h1 := (hsN_lip (φ_sub i) y (dseq k)).trans_lt h3
    have h2 := (hsN_lip (φ_sub j) y (dseq k)).trans_lt h3
    have hmid : |h.cesaroDensity (φ_sub i) (dseq k) - h.cesaroDensity (φ_sub j) (dseq k)| <
        ε / 3 := by simpa [Real.dist_eq] using hI₀ i hi j hj
    linarith [abs_sub_le (h.cesaroDensity (φ_sub i) y) (h.cesaroDensity (φ_sub i) (dseq k))
        (h.cesaroDensity (φ_sub j) y),
      abs_sub_le (h.cesaroDensity (φ_sub i) (dseq k)) (h.cesaroDensity (φ_sub j) (dseq k))
        (h.cesaroDensity (φ_sub j) y),
      abs_sub_comm (h.cesaroDensity (φ_sub j) (dseq k)) (h.cesaroDensity (φ_sub j) y)]
  let ρstar : Q → ℝ := fun y ↦ limUnder atTop (fun i : ℕ ↦ h.cesaroDensity (φ_sub i) y)
  have hρ_tend : ∀ y : Q, Tendsto (fun i : ℕ ↦ h.cesaroDensity (φ_sub i) y) atTop
      (𝓝 (ρstar y)) := fun y ↦ (hcauchy_all y).tendsto_limUnder
  have hρ_bounds : ∀ y : Q, clo ≤ ρstar y ∧ ρstar y ≤ chi := fun y ↦
    ⟨ge_of_tendsto' (hρ_tend y) fun i ↦ (h.cesaroDensity_bounds (φ_sub i) y).1,
      le_of_tendsto' (hρ_tend y) fun i ↦ (h.cesaroDensity_bounds (φ_sub i) y).2⟩
  have hρ_log : ∀ x y : Q, |Real.log (ρstar x) - Real.log (ρstar y)| ≤ Llog * dist x y :=
      fun x y ↦ by
    have htlog : Tendsto
        (fun i : ℕ ↦ |Real.log (h.cesaroDensity (φ_sub i) x) -
          Real.log (h.cesaroDensity (φ_sub i) y)|)
        atTop (𝓝 |Real.log (ρstar x) - Real.log (ρstar y)|) :=
      (((Real.continuousAt_log (hclo.trans_le (hρ_bounds x).1).ne').tendsto.comp
        (hρ_tend x)).sub
        ((Real.continuousAt_log (hclo.trans_le (hρ_bounds y).1).ne').tendsto.comp
          (hρ_tend y))).abs
    exact le_of_tendsto' htlog fun i ↦ h.abs_log_cesaroDensity_sub_le (φ_sub i) x y
  have hρ_cont : Continuous ρstar := Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε / (chi * Llog + 1), div_pos hε (by positivity), fun y hy ↦ by
      rw [Real.dist_eq]
      have hlip := abs_sub_le_of_abs_log_sub_le (hclo.trans_le (hρ_bounds y).1)
        (hclo.trans_le (hρ_bounds x).1) (hρ_bounds y).2 (hρ_bounds x).2 (hρ_log y x)
      calc |ρstar y - ρstar x| ≤ (chi * Llog + 1) * dist y x :=
            hlip.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
        _ < (chi * Llog + 1) * (ε / (chi * Llog + 1)) :=
            mul_lt_mul_of_pos_left hy (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)⟩
  have hρ_fix : ∀ y : Q,
      HasSum (fun j : J ↦ h.jacFun (h.inverseBranch j y) * ρstar (h.inverseBranch j y))
        (ρstar y) := fun y ↦ by
    obtain ⟨hsum_ρ, htsum_tend⟩ := tendsto_tsum_of_dominated_nonneg
      ((h.summable_jacFun_inverseBranch y).mul_right chi)
      (fun i _ ↦ mul_nonneg (h.jacFun_spec.2.2.1 _).le
        (hclo.le.trans (h.cesaroDensity_bounds (φ_sub i) _).1))
      (fun i _ ↦ mul_le_mul_of_nonneg_left (h.cesaroDensity_bounds (φ_sub i) _).2
        (h.jacFun_spec.2.2.1 _).le)
      (fun j ↦ (hρ_tend (h.inverseBranch j y)).const_mul (h.jacFun (h.inverseBranch j y)))
    have herr_lim : Tendsto
        (fun i : ℕ ↦ (1 / ((φ_sub i : ℝ) + 1)) * (2 * chi)) atTop (𝓝 0) := by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        hφ_mono.tendsto_atTop).mul_const (2 * chi)
    have herr_tend : Tendsto (fun i : ℕ ↦ ((φ_sub i : ℝ) + 1)⁻¹ *
        (h.refIteratedDensity (φ_sub i + 1) y - h.refIteratedDensity 0 y)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun i ↦ ?_) herr_lim
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      have hb1 := h.refIteratedDensity_bounds (φ_sub i + 1) y
      have hb0 := h.refIteratedDensity_bounds 0 y
      have hdiff : |h.refIteratedDensity (φ_sub i + 1) y - h.refIteratedDensity 0 y| ≤
          2 * chi := by rw [abs_le]; constructor <;> linarith
      simpa [one_div] using mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hrhs_tend : Tendsto (fun i : ℕ ↦
        ∑' j : J, h.jacFun (h.inverseBranch j y) *
          h.cesaroDensity (φ_sub i) (h.inverseBranch j y)) atTop (𝓝 (ρstar y)) := by
      simp_rw [h.tsum_jacFun_mul_cesaroDensity]
      simpa using (hρ_tend y).add herr_tend
    exact (tendsto_nhds_unique htsum_tend hrhs_tend) ▸ hsum_ρ.hasSum
  have hρ_lint : ∫⁻ x, ENNReal.ofReal (ρstar x) ∂m = 1 := by
    have hdom_int : ∫⁻ _x : Q, ENNReal.ofReal chi ∂m ≠ ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top m Set.univ)
    have hdom_tend : Tendsto
        (fun i : ℕ ↦ ∫⁻ x, ENNReal.ofReal (h.cesaroDensity (φ_sub i) x) ∂m)
        atTop (𝓝 (∫⁻ x, ENNReal.ofReal (ρstar x) ∂m)) :=
      tendsto_lintegral_of_dominated_convergence (fun _ : Q ↦ ENNReal.ofReal chi)
        (fun i ↦ ENNReal.measurable_ofReal.comp (h.continuous_cesaroDensity (φ_sub i)).measurable)
        (fun i ↦ ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (h.cesaroDensity_bounds _ x).2)
        hdom_int
        (ae_of_all _ fun x ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hρ_tend x))
    have hconst1 : Tendsto
        (fun i : ℕ ↦ ∫⁻ x, ENNReal.ofReal (h.cesaroDensity (φ_sub i) x) ∂m) atTop (𝓝 1) :=
      (tendsto_const_nhds (x := (1 : ℝ≥0∞))).congr fun i ↦
        (h.lintegral_cesaroDensity (φ_sub i)).symm
    exact tendsto_nhds_unique hdom_tend hconst1
  exact ⟨ρstar, clo, chi, Llog, hρ_cont.measurable, hclo, hclo_le, hLlog,
    hρ_bounds, hρ_log, hρ_fix, hρ_lint⟩

private lemma measurePreserving_withDensity_of_hasSum (h : IsFullBranchGibbsMarkov f m νbar P β)
    {ρstar : Q → ℝ} (hρm : Measurable ρstar) (hρ0 : ∀ y, 0 ≤ ρstar y)
    (hfix : ∀ y, HasSum (fun j : J ↦ h.jacFun (h.inverseBranch j y) * ρstar (h.inverseBranch j y))
      (ρstar y)) :
    MeasurePreserving f (m.withDensity fun x ↦ ENNReal.ofReal (ρstar x))
      (m.withDensity fun x ↦ ENNReal.ofReal (ρstar x)) := by
  refine ⟨h.measurable_f, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply h.measurable_f hB]
  have hcov : f ⁻¹' B = ⋃ j : J, (P j ∩ f ⁻¹' B) := by
    rw [← Set.iUnion_inter, h.iUnion_piece, Set.univ_inter]
  have hdisj : Pairwise (Disjoint on fun j : J ↦ P j ∩ f ⁻¹' B) := fun _ _ hij ↦
    (h.pairwise_disjoint hij).mono Set.inter_subset_left Set.inter_subset_left
  rw [hcov, measure_iUnion hdisj fun j ↦ (h.measurableSet_piece j).inter (h.measurable_f hB)]
  have hpiece : ∀ j : J,
      (m.withDensity fun x ↦ ENNReal.ofReal (ρstar x)) (P j ∩ f ⁻¹' B) =
      ∫⁻ y in B, ENNReal.ofReal (h.jacFun (h.inverseBranch j y) *
        ρstar (h.inverseBranch j y)) ∂m := fun j ↦ by
    rw [withDensity_apply _ ((h.measurableSet_piece j).inter (h.measurable_f hB)),
      h.setLIntegral_comp_inverseBranch j hB (φ := fun x ↦ ENNReal.ofReal (ρstar x))
        (ENNReal.measurable_ofReal.comp hρm)]
    exact setLIntegral_congr_fun hB fun y _ ↦
      (ENNReal.ofReal_mul (h.jacFun_spec.2.2.1 _).le).symm
  simp_rw [hpiece]
  rw [← lintegral_tsum
      (f := fun j y ↦ ENNReal.ofReal (h.jacFun (h.inverseBranch j y) * ρstar (h.inverseBranch j y)))
      fun j ↦ (ENNReal.measurable_ofReal.comp
        ((h.jacFun_spec.1.comp (h.measurable_inverseBranch j)).mul
          (hρm.comp (h.measurable_inverseBranch j)))).aemeasurable,
    withDensity_apply _ hB]
  refine setLIntegral_congr_fun hB fun y _ ↦ ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ mul_nonneg (h.jacFun_spec.2.2.1 _).le (hρ0 _)) (hfix y).summable, (hfix y).tsum_eq]

private lemma integral_finset_sum_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ℕ) (g : ℕ → α → ℝ) (hg : ∀ k ∈ s, Integrable (g k) μ) :
    Integrable (fun x ↦ ∑ k ∈ s, g k x) μ ∧
      ∫ x, (∑ k ∈ s, g k x) ∂μ = ∑ k ∈ s, ∫ x, g k x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    obtain ⟨hint_t, heq_t⟩ := ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
    have ha := hg a (Finset.mem_insert_self a t)
    simp_rw [Finset.sum_insert hat]
    exact ⟨ha.add hint_t, by rw [integral_add ha hint_t, heq_t]⟩

/-- **Existence of a positive uniformly bounded log-Lipschitz `L_m`-invariant density**:
For any full-branch Gibbs–Markov map `(f, m, νbar, P, β)`, there exist a Borel measurable density
`ρ_* : Q → ℝ` and constants `0 < c_lo ≤ c_hi` and `L_ρ ≥ 0` such that `c_lo ≤ ρ_* y ≤ c_hi`,
`|Real.log (ρ_* x) - Real.log (ρ_* y)| ≤ L_ρ * dist x y`,
`HasSum (fun j ↦ h.jacFun (h.inverseBranch j y) * ρ_* (h.inverseBranch j y)) (ρ_* y)` for all
`y : Q`, and `νbar = m.withDensity (fun x ↦ ENNReal.ofReal (ρ_* x))`. -/
theorem exists_lipschitz_density (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∃ (ρstar : Q → ℝ) (clo chi Lρ : ℝ),
      Measurable ρstar ∧ 0 < clo ∧ clo ≤ chi ∧ 0 ≤ Lρ ∧
      (∀ y, clo ≤ ρstar y ∧ ρstar y ≤ chi) ∧
      (∀ x y, |Real.log (ρstar x) - Real.log (ρstar y)| ≤ Lρ * dist x y) ∧
      (∀ y, HasSum (fun j : J ↦ h.jacFun (h.inverseBranch j y) * ρstar (h.inverseBranch j y))
        (ρstar y)) ∧
      νbar = m.withDensity (fun x ↦ ENNReal.ofReal (ρstar x)) := by
  have : IsFiniteMeasure m := h.isFiniteMeasure_ref
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  obtain ⟨ρstar, clo, chi, Lρ, hρm, hclo, hclo_le, hLρ, hρb, hρlog, hρfix, hρlint⟩ :=
    h.exists_fixed_lipschitz_prob_density
  refine ⟨ρstar, clo, chi, Lρ, hρm, hclo, hclo_le, hLρ, hρb, hρlog, hρfix, ?_⟩
  let μstar : Measure Q := m.withDensity (fun x ↦ ENNReal.ofReal (ρstar x))
  have : IsProbabilityMeasure μstar :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hρlint⟩
  have hmp_star : MeasurePreserving f μstar μstar :=
    h.measurePreserving_withDensity_of_hasSum hρm (fun y ↦ hclo.le.trans (hρb y).1) hρfix
  rcases h.exists_density with ⟨ρ, c₁, _, _, hc₁, _, hρ_orig, hν_eq⟩
  have hnull_le : ∀ {E : Set Q}, νbar E = 0 → μstar E = 0 := fun {E} hE ↦ by
    let Em : Set Q := toMeasurable νbar E
    have hEm_meas : MeasurableSet Em := measurableSet_toMeasurable νbar E
    have hEm_ν : νbar Em = 0 := by rwa [measure_toMeasurable]
    have hle : ENNReal.ofReal c₁ * m Em ≤ νbar Em := by
      rw [hν_eq, withDensity_apply _ hEm_meas, ← setLIntegral_const]
      exact setLIntegral_mono' hEm_meas fun x _ ↦ ENNReal.ofReal_le_ofReal (hρ_orig x).1
    rw [hEm_ν, nonpos_iff_eq_zero, mul_eq_zero] at hle
    have hmEm : m Em = 0 := hle.resolve_left (ENNReal.ofReal_pos.mpr hc₁).ne'
    refine measure_mono_null (subset_toMeasurable νbar E) ?_
    rw [withDensity_apply _ hEm_meas, Measure.restrict_eq_zero.mpr hmEm, lintegral_zero_measure]
  ext B hB
  let indB : Q → ℝ := B.indicator (1 : Q → ℝ)
  have hae_ν := h.ergodic.ae_tendsto_bochner_birkhoffAverage_integral
    ((integrable_const (1 : ℝ)).indicator hB)
  change ∀ᵐ x ∂νbar, Tendsto (fun n ↦ birkhoffAverage ℝ f indB n x) atTop
    (𝓝 (∫ y, indB y ∂νbar)) at hae_ν
  rw [show ∫ y, indB y ∂νbar = νbar.real B from integral_indicator_one hB] at hae_ν
  have hae_star : ∀ᵐ x ∂μstar,
      Tendsto (fun N ↦ birkhoffAverage ℝ f indB (N + 1) x) atTop (𝓝 (νbar.real B)) := by
    filter_upwards [ae_iff.mpr (hnull_le (ae_iff.mp hae_ν))] with x hx using
      hx.comp (tendsto_add_atTop_nat 1)
  have hfn : ∀ N : ℕ, birkhoffAverage ℝ f indB (N + 1) =
      fun x ↦ (((N + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), indB (f^[k] x) := fun _ ↦ by
    ext x; simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
  have hba_meas : ∀ N : ℕ, AEStronglyMeasurable (birkhoffAverage ℝ f indB (N + 1)) μstar :=
    fun N ↦ by
      rw [hfn N]
      exact ((Finset.measurable_sum _ fun k _ ↦
        (measurable_const.indicator hB).comp (h.measurable_f.iterate k)).const_mul
        _).aestronglyMeasurable
  have hba_bound : ∀ (N : ℕ) (x : Q), ‖birkhoffAverage ℝ f indB (N + 1) x‖ ≤ 1 := fun N x ↦ by
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    refine (MeasureTheory.norm_birkhoffAverage_le_birkhoffAverage_norm f indB (N + 1) x).trans ?_
    rw [birkhoffAverage, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    calc ((N : ℝ) + 1)⁻¹ * birkhoffSum f (fun y ↦ ‖indB y‖) (N + 1) x
        ≤ ((N : ℝ) + 1)⁻¹ * ∑ _k ∈ Finset.range (N + 1), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
            by_cases hk : f^[k] x ∈ B <;> simp [indB, hk]) (inv_nonneg.mpr hN.le)
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
            Nat.cast_one, mul_one]
          exact inv_mul_cancel₀ hN.ne'
  have hba_int_eq : ∀ N : ℕ, ∫ x, birkhoffAverage ℝ f indB (N + 1) x ∂μstar = μstar.real B :=
      fun N ↦ by
    have hN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hind_pre : ∀ k : ℕ, (fun x : Q ↦ indB (f^[k] x)) = (f^[k] ⁻¹' B).indicator (1 : Q → ℝ) :=
      fun k ↦ funext fun x ↦ by by_cases hx : f^[k] x ∈ B <;> simp [indB, hx]
    have hterm : ∀ k : ℕ, ∫ x, indB (f^[k] x) ∂μstar = μstar.real B := fun k ↦ by
      rw [hind_pre k, integral_indicator_one ((h.measurable_f.iterate k) hB),
        (hmp_star.iterate k).measureReal_preimage hB.nullMeasurableSet]
    rw [hfn N, integral_const_mul, (integral_finset_sum_apply μstar (Finset.range (N + 1))
      (fun k x ↦ indB (f^[k] x)) fun k _ ↦ by
        rw [hind_pre k]
        exact (integrable_const (1 : ℝ)).indicator ((h.measurable_f.iterate k) hB)).2]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hN.ne']
  have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hba_meas
    (integrable_const 1) (fun N ↦ ae_of_all _ (hba_bound N)) hae_star
  rw [integral_const, probReal_univ, one_smul] at hdom
  have hreal_eq : μstar.real B = νbar.real B :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun N ↦ (hba_int_eq N).symm) hdom
  rw [← ofReal_measureReal (μ := νbar) (s := B), ← ofReal_measureReal (μ := μstar) (s := B),
    hreal_eq]

/-- Canonical positive log-Lipschitz `L_m`-invariant density `ρ_* : Q → ℝ` of `νbar` relative to
`m`. -/
noncomputable def invDensity (h : IsFullBranchGibbsMarkov f m νbar P β) : Q → ℝ :=
  Classical.choose h.exists_lipschitz_density

private noncomputable def invDensityLo (h : IsFullBranchGibbsMarkov f m νbar P β) : ℝ :=
  Classical.choose (Classical.choose_spec h.exists_lipschitz_density)

private noncomputable def invDensityHi (h : IsFullBranchGibbsMarkov f m νbar P β) : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec h.exists_lipschitz_density))

/-- Log-Lipschitz constant `L_ρ ≥ 0` associated with `h.invDensity`. -/
noncomputable def invDensityLip (h : IsFullBranchGibbsMarkov f m νbar P β) : ℝ :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec h.exists_lipschitz_density)))

private lemma invDensity_spec (h : IsFullBranchGibbsMarkov f m νbar P β) :
    Measurable h.invDensity ∧ 0 < h.invDensityLo ∧ h.invDensityLo ≤ h.invDensityHi ∧
      0 ≤ h.invDensityLip ∧
      (∀ y, h.invDensityLo ≤ h.invDensity y ∧ h.invDensity y ≤ h.invDensityHi) ∧
      (∀ x y, |Real.log (h.invDensity x) - Real.log (h.invDensity y)| ≤
        h.invDensityLip * dist x y) ∧
      (∀ y, HasSum
        (fun j : J ↦ h.jacFun (h.inverseBranch j y) * h.invDensity (h.inverseBranch j y))
        (h.invDensity y)) ∧
      νbar = m.withDensity (fun x ↦ ENNReal.ofReal (h.invDensity x)) :=
  Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec h.exists_lipschitz_density)))

lemma invDensityLip_nonneg (h : IsFullBranchGibbsMarkov f m νbar P β) :
    0 ≤ h.invDensityLip := h.invDensity_spec.2.2.2.1

lemma invDensity_pos (h : IsFullBranchGibbsMarkov f m νbar P β) (y : Q) :
    0 < h.invDensity y := h.invDensity_spec.2.1.trans_le (h.invDensity_spec.2.2.2.2.1 y).1

lemma measurable_invDensity (h : IsFullBranchGibbsMarkov f m νbar P β) :
    Measurable h.invDensity := h.invDensity_spec.1

lemma inv_eq_withDensity_invDensity (h : IsFullBranchGibbsMarkov f m νbar P β) :
    νbar = m.withDensity (fun x ↦ ENNReal.ofReal (h.invDensity x)) :=
  h.invDensity_spec.2.2.2.2.2.2.2

/-- Normalized positive log-Lipschitz branch weight
`J_*(j, y) = ζ(g_j y) ρ_*(g_j y) / ρ_*(y)` of `(f, νbar)` on branch `j : J`. -/
noncomputable def normWeight (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) (y : Q) : ℝ :=
  (h.jacFun (h.inverseBranch j y) * h.invDensity (h.inverseBranch j y)) / h.invDensity y

/-- Relative Lipschitz constant of `h.normWeight`. -/
noncomputable def normWeightLip (h : IsFullBranchGibbsMarkov f m νbar P β) : ℝ :=
  let L := h.jacDist * β + h.invDensityLip * β + h.invDensityLip
  L * Real.exp L

lemma normWeightLip_nonneg (h : IsFullBranchGibbsMarkov f m νbar P β) : 0 ≤ h.normWeightLip := by
  dsimp only [normWeightLip]
  have := h.jacFun_spec.2.1; have := h.invDensityLip_nonneg; have := h.beta_pos.le
  positivity

lemma normWeight_pos (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) (y : Q) :
    0 < h.normWeight j y :=
  div_pos (mul_pos (h.jacFun_spec.2.2.1 _) (h.invDensity_pos _)) (h.invDensity_pos y)

lemma measurable_normWeight (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) :
    Measurable (h.normWeight j) :=
  (((h.jacFun_spec.1.comp (h.measurable_inverseBranch j)).mul
    (h.measurable_invDensity.comp (h.measurable_inverseBranch j))).div h.measurable_invDensity)

/-- Pointwise unit-sum normalization of `h.normWeight` on `Q`. -/
theorem hasSum_normWeight (h : IsFullBranchGibbsMarkov f m νbar P β) (y : Q) :
    HasSum (fun j : J ↦ h.normWeight j y) 1 := by
  have h1 := (h.invDensity_spec.2.2.2.2.2.2.1 y).div_const (h.invDensity y)
  rwa [div_self (h.invDensity_pos y).ne'] at h1

lemma summable_normWeight (h : IsFullBranchGibbsMarkov f m νbar P β) (y : Q) :
    Summable (fun j : J ↦ h.normWeight j y) := (h.hasSum_normWeight y).summable

@[simp] lemma tsum_normWeight (h : IsFullBranchGibbsMarkov f m νbar P β) (y : Q) :
    (∑' j : J, h.normWeight j y) = 1 := (h.hasSum_normWeight y).tsum_eq

lemma normWeight_le_one (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) (y : Q) :
    h.normWeight j y ≤ 1 := by
  rw [← h.tsum_normWeight y]
  exact (h.summable_normWeight y).le_tsum j fun k _ ↦ (h.normWeight_pos k y).le

lemma abs_log_normWeight_sub_le (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) (x y : Q) :
    |Real.log (h.normWeight j x) - Real.log (h.normWeight j y)| ≤
      (h.jacDist * β + h.invDensityLip * β + h.invDensityLip) * dist x y := by
  dsimp only [normWeight]
  rw [Real.log_div (mul_pos (h.jacFun_spec.2.2.1 _) (h.invDensity_pos _)).ne'
      (h.invDensity_pos x).ne',
    Real.log_div (mul_pos (h.jacFun_spec.2.2.1 _) (h.invDensity_pos _)).ne'
      (h.invDensity_pos y).ne',
    Real.log_mul (h.jacFun_spec.2.2.1 _).ne' (h.invDensity_pos _).ne',
    Real.log_mul (h.jacFun_spec.2.2.1 _).ne' (h.invDensity_pos _).ne']
  have h1 : |Real.log (h.jacFun (h.inverseBranch j x)) -
      Real.log (h.jacFun (h.inverseBranch j y))| ≤ h.jacDist * β * dist x y := by
    calc |Real.log (h.jacFun (h.inverseBranch j x)) -
            Real.log (h.jacFun (h.inverseBranch j y))|
        ≤ h.jacDist * dist (h.inverseBranch j x) (h.inverseBranch j y) :=
          h.jacFun_spec.2.2.2.1 j _ (h.inverseBranch_mem j x) _ (h.inverseBranch_mem j y)
      _ = h.jacDist * β * dist x y := by rw [h.dist_inverseBranch j x y]; ring
  have h2 : |Real.log (h.invDensity (h.inverseBranch j x)) -
      Real.log (h.invDensity (h.inverseBranch j y))| ≤ h.invDensityLip * β * dist x y := by
    calc |Real.log (h.invDensity (h.inverseBranch j x)) -
            Real.log (h.invDensity (h.inverseBranch j y))|
        ≤ h.invDensityLip * dist (h.inverseBranch j x) (h.inverseBranch j y) :=
          h.invDensity_spec.2.2.2.2.2.1 _ _
      _ = h.invDensityLip * β * dist x y := by rw [h.dist_inverseBranch j x y]; ring
  have h3 := h.invDensity_spec.2.2.2.2.2.1 x y
  have hsplit : (Real.log (h.jacFun (h.inverseBranch j x)) +
        Real.log (h.invDensity (h.inverseBranch j x)) - Real.log (h.invDensity x)) -
      (Real.log (h.jacFun (h.inverseBranch j y)) +
        Real.log (h.invDensity (h.inverseBranch j y)) - Real.log (h.invDensity y)) =
      (Real.log (h.jacFun (h.inverseBranch j x)) -
        Real.log (h.jacFun (h.inverseBranch j y))) +
      (Real.log (h.invDensity (h.inverseBranch j x)) -
        Real.log (h.invDensity (h.inverseBranch j y))) -
      (Real.log (h.invDensity x) - Real.log (h.invDensity y)) := by ring
  rw [hsplit]
  have hsub := abs_sub_le
    ((Real.log (h.jacFun (h.inverseBranch j x)) - Real.log (h.jacFun (h.inverseBranch j y))) +
      (Real.log (h.invDensity (h.inverseBranch j x)) -
        Real.log (h.invDensity (h.inverseBranch j y))))
    0 (Real.log (h.invDensity x) - Real.log (h.invDensity y))
  simp only [sub_zero, zero_sub, abs_neg] at hsub
  have hadd := abs_add_le
    (Real.log (h.jacFun (h.inverseBranch j x)) - Real.log (h.jacFun (h.inverseBranch j y)))
    (Real.log (h.invDensity (h.inverseBranch j x)) -
      Real.log (h.invDensity (h.inverseBranch j y)))
  have hrhs : (h.jacDist * β * dist x y) + (h.invDensityLip * β * dist x y) +
      (h.invDensityLip * dist x y) =
      (h.jacDist * β + h.invDensityLip * β + h.invDensityLip) * dist x y := by ring
  linarith

/-- Relative Lipschitz bound on `h.normWeight j`. -/
theorem abs_normWeight_sub_le (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) (x y : Q) :
    |h.normWeight j x - h.normWeight j y| ≤ h.normWeightLip * h.normWeight j y * dist x y := by
  have hL : 0 ≤ h.jacDist * β + h.invDensityLip * β + h.invDensityLip := by
    have := h.jacFun_spec.2.1; have := h.invDensityLip_nonneg; have := h.beta_pos.le; positivity
  exact abs_sub_le_mul_of_abs_log_sub_le (h.normWeight_pos j x) (h.normWeight_pos j y)
    hL (h.dist_le_one x y) (h.abs_log_normWeight_sub_le j x y)

/-- Multi-step normalized branch weight `J_*(w, y) = J_m(w, y) ρ_*(g_w y) / ρ_*(y)`. -/
noncomputable def normWordWeight (h : IsFullBranchGibbsMarkov f m νbar P β)
    (w : List J) (y : Q) : ℝ :=
  (h.wordJacobian w y * h.invDensity (h.wordBranch w y)) / h.invDensity y

@[simp] lemma normWordWeight_nil (h : IsFullBranchGibbsMarkov f m νbar P β) (y : Q) :
    h.normWordWeight [] y = 1 := by
  simp [normWordWeight, div_self (h.invDensity_pos y).ne']

lemma normWordWeight_cons (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) (w : List J) (y : Q) :
    h.normWordWeight (j :: w) y = h.normWeight j (h.wordBranch w y) * h.normWordWeight w y := by
  dsimp only [normWordWeight, normWeight]
  rw [wordJacobian_cons, wordBranch_cons]
  field_simp [(h.invDensity_pos (h.wordBranch w y)).ne', (h.invDensity_pos y).ne']

lemma normWordWeight_append (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∀ (w₁ w₂ : List J) (y : Q),
      h.normWordWeight (w₁ ++ w₂) y =
        h.normWordWeight w₁ (h.wordBranch w₂ y) * h.normWordWeight w₂ y
  | [], _, _ => by simp
  | j :: w₁, w₂, y => by
    rw [List.cons_append, normWordWeight_cons, normWordWeight_cons, h.wordBranch_append w₁ w₂ y,
      h.normWordWeight_append w₁ w₂ y, mul_assoc]

lemma normWordWeight_pos (h : IsFullBranchGibbsMarkov f m νbar P β) (w : List J) (y : Q) :
    0 < h.normWordWeight w y :=
  div_pos (mul_pos (h.wordJacobian_pos w y) (h.invDensity_pos _)) (h.invDensity_pos y)

lemma measurable_normWordWeight (h : IsFullBranchGibbsMarkov f m νbar P β) (w : List J) :
    Measurable (h.normWordWeight w) :=
  (((h.measurable_wordJacobian w).mul
    (h.measurable_invDensity.comp (h.measurable_wordBranch w))).div h.measurable_invDensity)

/-- Exact `ℝ≥0∞` `νbar`-change-of-variables along `h.wordBranch w`. -/
theorem setLIntegral_comp_wordBranch_inv (h : IsFullBranchGibbsMarkov f m νbar P β)
    (w : List J) {B : Set Q} (hB : MeasurableSet B) {φ : Q → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x in wordPiece f P w ∩ f^[w.length] ⁻¹' B, φ x ∂νbar =
      ∫⁻ y in B, ENNReal.ofReal (h.normWordWeight w y) * φ (h.wordBranch w y) ∂νbar := by
  let S : Set Q := wordPiece f P w ∩ f^[w.length] ⁻¹' B
  have hSm : MeasurableSet S :=
    (measurableSet_wordPiece h.measurable_f h.measurableSet_piece w).inter
      ((h.measurable_f.iterate w.length) hB)
  have hρ_meas : Measurable (fun x ↦ ENNReal.ofReal (h.invDensity x)) :=
    ENNReal.measurable_ofReal.comp h.measurable_invDensity
  let ψ : Q → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (h.normWordWeight w y) * φ (h.wordBranch w y)
  have hψ_meas : Measurable ψ :=
    (ENNReal.measurable_ofReal.comp (h.measurable_normWordWeight w)).mul
      (hφ.comp (h.measurable_wordBranch w))
  have hlhs : ∫⁻ x in S, φ x ∂νbar =
      ∫⁻ x in S, φ x ∂(m.withDensity fun x ↦ ENNReal.ofReal (h.invDensity x)) := by
    congr 2; exact h.inv_eq_withDensity_invDensity
  have hrhs : ∫⁻ y in B, ψ y ∂νbar =
      ∫⁻ y in B, ψ y ∂(m.withDensity fun x ↦ ENNReal.ofReal (h.invDensity x)) := by
    congr 2; exact h.inv_eq_withDensity_invDensity
  change ∫⁻ x in S, φ x ∂νbar = ∫⁻ y in B, ψ y ∂νbar
  rw [hlhs, hrhs, setLIntegral_withDensity_mul m hSm hρ_meas hφ,
    setLIntegral_withDensity_mul m hB hρ_meas hψ_meas]
  dsimp only [S]
  rw [h.setLIntegral_comp_wordBranch w hB (φ := fun x ↦ ENNReal.ofReal (h.invDensity x) * φ x)
    (hρ_meas.mul hφ)]
  refine setLIntegral_congr_fun hB fun y _ ↦ ?_
  dsimp only [ψ]
  have hid : h.wordJacobian w y * h.invDensity (h.wordBranch w y) =
      h.invDensity y * h.normWordWeight w y := by
    dsimp only [normWordWeight]; field_simp [(h.invDensity_pos y).ne']
  rw [← mul_assoc, ← ENNReal.ofReal_mul (h.wordJacobian_pos w y).le, hid,
    ENNReal.ofReal_mul (h.invDensity_pos y).le, mul_assoc]

lemma setLIntegral_comp_inverseBranch_inv (h : IsFullBranchGibbsMarkov f m νbar P β)
    (j : J) {B : Set Q} (hB : MeasurableSet B) {φ : Q → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x in P j ∩ f ⁻¹' B, φ x ∂νbar =
      ∫⁻ y in B, ENNReal.ofReal (h.normWeight j y) * φ (h.inverseBranch j y) ∂νbar := by
  have h1 := h.setLIntegral_comp_wordBranch_inv [j] hB hφ
  have hw : ∀ y, h.normWordWeight [j] y = h.normWeight j y := fun y ↦ by
    rw [normWordWeight_cons, wordBranch_nil, normWordWeight_nil, mul_one]
  simpa [wordPiece_cons, wordPiece_nil, Set.preimage_univ, Set.inter_univ, hw, wordBranch_cons,
    wordBranch_nil] using h1

lemma measure_inv_wordPiece_eq_lintegral (h : IsFullBranchGibbsMarkov f m νbar P β) (w : List J) :
    νbar (wordPiece f P w) = ∫⁻ y, ENNReal.ofReal (h.normWordWeight w y) ∂νbar := by
  simpa using h.setLIntegral_comp_wordBranch_inv w MeasurableSet.univ (φ := fun _ ↦ 1)
    measurable_const

lemma abs_log_normWordWeight_sub_le (h : IsFullBranchGibbsMarkov f m νbar P β)
    (w : List J) (x y : Q) :
    |Real.log (h.normWordWeight w x) - Real.log (h.normWordWeight w y)| ≤
      (h.jacDist / (1 - β) + 2 * h.invDensityLip) * dist x y := by
  dsimp only [normWordWeight]
  rw [Real.log_div (mul_pos (h.wordJacobian_pos w x) (h.invDensity_pos _)).ne'
      (h.invDensity_pos x).ne',
    Real.log_div (mul_pos (h.wordJacobian_pos w y) (h.invDensity_pos _)).ne'
      (h.invDensity_pos y).ne',
    Real.log_mul (h.wordJacobian_pos w x).ne' (h.invDensity_pos _).ne',
    Real.log_mul (h.wordJacobian_pos w y).ne' (h.invDensity_pos _).ne']
  have h1 := h.abs_log_wordJacobian_sub_le w x y
  have h2 : |Real.log (h.invDensity (h.wordBranch w x)) -
      Real.log (h.invDensity (h.wordBranch w y))| ≤ h.invDensityLip * dist x y := by
    calc |Real.log (h.invDensity (h.wordBranch w x)) -
            Real.log (h.invDensity (h.wordBranch w y))|
        ≤ h.invDensityLip * dist (h.wordBranch w x) (h.wordBranch w y) :=
          h.invDensity_spec.2.2.2.2.2.1 _ _
      _ = h.invDensityLip * β ^ w.length * dist x y := by rw [h.dist_wordBranch w x y]; ring
      _ ≤ h.invDensityLip * 1 * dist x y :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_one₀ h.beta_pos.le h.beta_lt_one.le)
              h.invDensityLip_nonneg) dist_nonneg
      _ = h.invDensityLip * dist x y := by ring
  have h3 := h.invDensity_spec.2.2.2.2.2.1 x y
  have hsplit : (Real.log (h.wordJacobian w x) +
        Real.log (h.invDensity (h.wordBranch w x)) - Real.log (h.invDensity x)) -
      (Real.log (h.wordJacobian w y) +
        Real.log (h.invDensity (h.wordBranch w y)) - Real.log (h.invDensity y)) =
      (Real.log (h.wordJacobian w x) - Real.log (h.wordJacobian w y)) +
      (Real.log (h.invDensity (h.wordBranch w x)) -
        Real.log (h.invDensity (h.wordBranch w y))) -
      (Real.log (h.invDensity x) - Real.log (h.invDensity y)) := by ring
  rw [hsplit]
  have hsub := abs_sub_le
    ((Real.log (h.wordJacobian w x) - Real.log (h.wordJacobian w y)) +
      (Real.log (h.invDensity (h.wordBranch w x)) -
        Real.log (h.invDensity (h.wordBranch w y))))
    0 (Real.log (h.invDensity x) - Real.log (h.invDensity y))
  simp only [sub_zero, zero_sub, abs_neg] at hsub
  have hadd := abs_add_le
    (Real.log (h.wordJacobian w x) - Real.log (h.wordJacobian w y))
    (Real.log (h.invDensity (h.wordBranch w x)) -
      Real.log (h.invDensity (h.wordBranch w y)))
  have hrhs : (h.jacDist / (1 - β)) * dist x y + h.invDensityLip * dist x y +
      h.invDensityLip * dist x y =
      (h.jacDist / (1 - β) + 2 * h.invDensityLip) * dist x y := by ring
  linarith

/-- Uniform two-sided comparison between `h.normWordWeight w y` and `νbar.real (wordPiece f P w)`.
-/
theorem normWordWeight_bounds (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∃ cW > 0, ∀ (w : List J) (y : Q),
      cW * νbar.real (wordPiece f P w) ≤ h.normWordWeight w y ∧
        h.normWordWeight w y ≤ cW⁻¹ * νbar.real (wordPiece f P w) := by
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  set LW : ℝ := h.jacDist / (1 - β) + 2 * h.invDensityLip
  have hLW : 0 ≤ LW := by
    dsimp only [LW]
    have := div_nonneg h.jacFun_spec.2.1 (sub_pos.mpr h.beta_lt_one).le
    have := h.invDensityLip_nonneg; linarith
  set D : ℝ := Real.exp LW
  have hD : 0 < D := Real.exp_pos LW
  have hratio : ∀ (w : List J) (u v : Q), h.normWordWeight w u ≤ D * h.normWordWeight w v :=
      fun w u v ↦ by
    have hlog : Real.log (h.normWordWeight w u) ≤ LW + Real.log (h.normWordWeight w v) := by
      have h1 := (abs_le.mp (h.abs_log_normWordWeight_sub_le w u v)).2
      have h2 : LW * dist u v ≤ LW := mul_le_of_le_one_right hLW (h.dist_le_one u v)
      linarith
    calc h.normWordWeight w u
        = Real.exp (Real.log (h.normWordWeight w u)) :=
          (Real.exp_log (h.normWordWeight_pos w u)).symm
      _ ≤ Real.exp (LW + Real.log (h.normWordWeight w v)) := Real.exp_le_exp.mpr hlog
      _ = D * h.normWordWeight w v := by
          rw [Real.exp_add, Real.exp_log (h.normWordWeight_pos w v)]
  refine ⟨D⁻¹, inv_pos.mpr hD, fun w y ↦ ?_⟩
  rw [inv_inv]
  have hwpos : 0 < h.normWordWeight w y := h.normWordWeight_pos w y
  have hup_lin : νbar (wordPiece f P w) ≤ ENNReal.ofReal (D * h.normWordWeight w y) := by
    rw [h.measure_inv_wordPiece_eq_lintegral w]
    exact (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hratio w z y)).trans_eq (by simp)
  have hlo_lin : ENNReal.ofReal (D⁻¹ * h.normWordWeight w y) ≤ νbar (wordPiece f P w) := by
    rw [h.measure_inv_wordPiece_eq_lintegral w]
    exact (by simp : ENNReal.ofReal (D⁻¹ * h.normWordWeight w y) =
      ∫⁻ _z, ENNReal.ofReal (D⁻¹ * h.normWordWeight w y) ∂νbar).trans_le
      (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal
        ((inv_mul_le_iff₀ hD).mpr (by linarith [hratio w y z])))
  have hreal_up : νbar.real (wordPiece f P w) ≤ D * h.normWordWeight w y := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup_lin
    rwa [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hto
  have hreal_lo : D⁻¹ * h.normWordWeight w y ≤ νbar.real (wordPiece f P w) := by
    have hto := ENNReal.toReal_mono (measure_ne_top νbar _) hlo_lin
    rwa [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hto
  exact ⟨(inv_mul_le_iff₀ hD).mpr (by linarith),
    by have := mul_le_mul_of_nonneg_left hreal_lo hD.le
       rwa [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul] at this⟩

end IsFullBranchGibbsMarkov

end Dynamics

end
