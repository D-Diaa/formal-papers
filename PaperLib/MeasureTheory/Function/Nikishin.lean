module

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Baire-Category Banach Principle and Nikishin Factorization on Hilbert Spaces

This file establishes the Baire-category Banach principle (continuity in measure at `0` for
countable suprema of subadditive positively homogeneous operators from pointwise a.e. finiteness)
and Nikishin's `p = 2` factorization theorem on real inner product spaces (covering real and
complex Hilbert spaces via real restriction of scalars): every subadditive, absolutely homogeneous
operator `T : H → X → ℝ≥0∞` continuous in measure at `0` on a finite measure space `(X, μ)`
becomes bounded into weak `L^{2,∞}(w dμ)` for a density `0 ≤ w ≤ 1` with `w > 0` a.e.

## Main declarations

* `MeasureTheory.exists_measure_lt_of_ae_iSup_lt_top`: Baire-category Banach principle yielding
  continuity in measure at `0` for `f ↦ ⨆ k, T k f`.
* `MeasureTheory.exists_measure_lt_of_lintegral_rpow_two_le`: `L²(μ)`-bounded corollary.
* `MeasureTheory.nikishin_finite_bernoulli_rademacher`: finite-family Bernoulli–Rademacher tail
  estimate.
* `MeasureTheory.exists_nikishin_weight_of_pos`: fixed-tolerance (`δ > 0`) Nikishin weight via
  Hahn–Banach separation, Banach–Alaoglu compactness in `WeakDual ℝ (Lp ℝ 1 μ)`, and
  Radon–Nikodym differentiation.
* `MeasureTheory.exists_nikishin_weight`: Nikishin's factorization theorem producing an a.e.
  positive weight `0 ≤ w ≤ 1` with weak-`L²` and `eLorentzNorm` bounds.
* `MeasureTheory.exists_nikishin_weight_iSup_of_lintegral_rpow_two_le`: combined Banach–Nikishin
  factorization for maximal operators of `L²(μ)`-bounded families.
* `MeasureTheory.nikishinInvOp`, `MeasureTheory.nikishin_witness_inv_not_unweighted_weak_l2`,
  `MeasureTheory.nikishin_witness_inv_weighted_weak_l2`: non-vacuity and sharpness witnesses
  (`T f x = |f| / x` on `(0, 1]` with weight `w(x) = x²`).
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators

namespace MeasureTheory

/-! ### Section 1: Baire-Category Banach Principle -/

private lemma measure_iSup_lt_eq_iSup_fin {H X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : ℕ → H → X → ℝ≥0∞} (f : H) (c : ℝ≥0∞) :
    μ {x | c < ⨆ k : ℕ, T k f x} = ⨆ M : ℕ, μ {x | c < ⨆ k < M, T k f x} := by
  have hmono : Monotone fun M : ℕ ↦ {x | c < ⨆ k < M, T k f x} := fun M₁ M₂ hM x hx ↦ by
    simp only [mem_ofPred_eq, lt_iSup_iff] at hx ⊢
    rcases hx with ⟨k, hk, hlt⟩; exact ⟨k, lt_of_lt_of_le hk hM, hlt⟩
  have hunion : {x | c < ⨆ k : ℕ, T k f x} = ⋃ M : ℕ, {x | c < ⨆ k < M, T k f x} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, lt_iSup_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  rw [hunion, hmono.measure_iUnion]

private lemma iSup_subadditive_homog {H X : Type*} [Add H] [SMul ℝ H] {T : ℕ → H → X → ℝ≥0∞}
    (hadd : ∀ k f g x, T k (f + g) x ≤ T k f x + T k g x)
    (hsmul : ∀ k (c : ℝ) (f : H) x, T k (c • f) x = ENNReal.ofReal |c| * T k f x) :
    (∀ f g x, (⨆ k, T k (f + g) x) ≤ (⨆ k, T k f x) + (⨆ k, T k g x)) ∧
    (∀ (c : ℝ) (f : H) x, (⨆ k, T k (c • f) x) = ENNReal.ofReal |c| * (⨆ k, T k f x)) :=
  ⟨fun f g x ↦ iSup_le fun k ↦ (hadd k f g x).trans
    (add_le_add (le_iSup (fun j ↦ T j f x) k) (le_iSup (fun j ↦ T j g x) k)),
   fun c f x ↦ by simp_rw [hsmul]; rw [ENNReal.mul_iSup]⟩

private lemma isClosed_sublevel_iSup {H X : Type*} [NormedAddCommGroup H] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : ℕ → H → X → ℝ≥0∞}
    (hadd : ∀ k f g x, T k (f + g) x ≤ T k f x + T k g x)
    (hcont : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ f : H, ‖f‖ ≤ δ → μ {x | ENNReal.ofReal ε < T k f x} ≤ ENNReal.ofReal ε)
    (n : ℕ) (η : ℝ≥0∞) : IsClosed {f : H | μ {x | (n : ℝ≥0∞) < ⨆ k, T k f x} ≤ η} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro f hf
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hf
  rw [measure_iSup_lt_eq_iSup_fin, lt_iSup_iff] at hf; rcases hf with ⟨M, hM⟩
  have hmono_seq : Monotone fun m : ℕ ↦
      {x | (n : ℝ≥0∞) + ((m : ℝ≥0∞) + 1)⁻¹ < ⨆ k < M, T k f x} := fun m₁ m₂ hm x hx ↦
    lt_of_le_of_lt (by gcongr) (show (n : ℝ≥0∞) + ((m₁ : ℝ≥0∞) + 1)⁻¹ < _ from hx)
  have hunion_seq : {x | (n : ℝ≥0∞) < ⨆ k < M, T k f x} =
      ⋃ m : ℕ, {x | (n : ℝ≥0∞) + ((m : ℝ≥0∞) + 1)⁻¹ < ⨆ k < M, T k f x} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hm⟩ ↦ lt_of_le_of_lt le_self_add hm⟩
    rcases ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hx).ne' with ⟨m, hm⟩
    refine ⟨m, lt_tsub_iff_left.mp (lt_of_le_of_lt ?_ hm)⟩
    by_cases hm0 : m = 0; · subst hm0; simp
    · gcongr; exact le_self_add
  rw [hunion_seq, hmono_seq.measure_iUnion, lt_iSup_iff] at hM; rcases hM with ⟨m, hm⟩
  set γ : ℝ := ((m : ℝ) + 1)⁻¹
  have hγ_eq : ENNReal.ofReal γ = ((m : ℝ≥0∞) + 1)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg m)
      zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  set gap : ℝ≥0∞ := μ {x | (n : ℝ≥0∞) + ENNReal.ofReal γ < ⨆ k < M, T k f x} - η
  have hgap_lt_top : gap < ∞ := lt_of_le_of_lt tsub_le_self (measure_lt_top μ _)
  have hg_pos : 0 < gap.toReal :=
    ENNReal.toReal_pos (tsub_pos_of_lt (hγ_eq.symm ▸ hm)).ne' hgap_lt_top.ne
  set ε : ℝ := min γ (gap.toReal / (2 * (M + 1 : ℝ)))
  have hMε_lt : (M : ℝ≥0∞) * ENNReal.ofReal ε < gap := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M),
      ← ENNReal.ofReal_toReal hgap_lt_top.ne, ENNReal.ofReal_lt_ofReal_iff hg_pos]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg M)).trans_lt <| by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  choose δ hδ_pos hδ_bound using fun k : Fin M ↦
    hcont k ε (lt_min (inv_pos.mpr (by positivity)) (div_pos hg_pos (by positivity)))
  set r : ℝ := if hM0 : M = 0 then 1 else Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hM0))) δ
  refine ⟨r, by by_cases hM0 : M = 0; · simp [r, hM0]
                · simp only [r, hM0, ↓reduceDIte, Finset.lt_inf'_iff]; exact fun k _ ↦ hδ_pos k,
    fun g hg ↦ ?_⟩
  simp only [mem_compl_iff, mem_ofPred_eq, not_le]
  have hfg : ∀ k : Fin M, ‖f - g‖ ≤ δ k := fun k ↦ by
    have hM0 : M ≠ 0 := Nat.pos_iff_ne_zero.mp (Fin.pos k)
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hg
    exact hg.le.trans <| by
      simp only [r, hM0, ↓reduceDIte]; exact Finset.inf'_le δ (Finset.mem_univ k)
  have hsub : {x | (n : ℝ≥0∞) + ENNReal.ofReal γ < ⨆ k < M, T k f x} ⊆
      {x | (n : ℝ≥0∞) < ⨆ k, T k g x} ∪ ⋃ k : Fin M, {x | ENNReal.ofReal ε < T k (f - g) x} := by
    intro x hx; by_contra hnot
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_lt, not_exists] at hnot
    simp only [mem_ofPred_eq, lt_iSup_iff] at hx; rcases hx with ⟨k, hkM, hkx⟩
    exact not_lt_of_ge (((by simpa [add_sub_cancel] using hadd k g (f - g) x : T k f x ≤ _).trans <|
      add_le_add ((le_iSup (fun j ↦ T j g x) k).trans hnot.1)
        ((hnot.2 ⟨k, hkM⟩).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))))) hkx
  have hmeas_le : μ {x | (n : ℝ≥0∞) + ENNReal.ofReal γ < ⨆ k < M, T k f x} ≤
      μ {x | (n : ℝ≥0∞) < ⨆ k, T k g x} + (M : ℝ≥0∞) * ENNReal.ofReal ε :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans <| add_le_add_right
      ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
        hδ_bound k (f - g) (hfg k)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))) _)
  by_contra hle; push Not at hle
  exact lt_irrefl _ <| (hmeas_le.trans (add_le_add_left hle _)).trans_lt <|
    (ENNReal.add_lt_add_left (lt_of_lt_of_le (hγ_eq.symm ▸ hm) (measure_lt_top μ _).le).ne
      hMε_lt).trans_eq (add_tsub_cancel_of_le (hγ_eq.symm ▸ hm).le)

section BaireBanachPrinciple

variable {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- **Baire-Category Banach Principle (Continuity in Measure from Pointwise a.e. Finiteness).**
Let `H` be a Banach space over `ℝ` (including any real or complex Hilbert space), `(X, μ)` a
finite measure space, and `(T k)_{k : ℕ}` a countable family of `μ`-a.e. measurable, subadditive,
absolutely homogeneous operators `H → X → ℝ≥0∞` continuous in measure at `0`. If
`T* f x = ⨆ k, T k f x` is finite `μ`-a.e. for every `f : H`, then `T*` is continuous in measure
at `0`: for all `ε > 0`, there is `C > 0` with `μ {x | ofReal (C * ‖f‖) < ⨆ k, T k f x} ≤ ε`. -/
theorem exists_measure_lt_of_ae_iSup_lt_top {T : ℕ → H → X → ℝ≥0∞}
    (hmeas : ∀ k f, AEMeasurable (T k f) μ)
    (hadd : ∀ k f g x, T k (f + g) x ≤ T k f x + T k g x)
    (hsmul : ∀ k (c : ℝ) (f : H) x, T k (c • f) x = ENNReal.ofReal |c| * T k f x)
    (hcont : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ f : H, ‖f‖ ≤ δ → μ {x | ENNReal.ofReal ε < T k f x} ≤ ENNReal.ofReal ε)
    (hfin : ∀ f : H, ∀ᵐ x ∂μ, (⨆ k, T k f x) < ∞) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ f : H, μ {x | ENNReal.ofReal (C * ‖f‖) < ⨆ k, T k f x} ≤ ε := by
  intro ε hε; obtain ⟨hsup_add, hsup_smul⟩ := iSup_subadditive_homog hadd hsmul
  by_cases hεtop : ε = ∞; · exact ⟨1, one_pos, fun _ ↦ hεtop ▸ le_top⟩
  set η : ℝ≥0∞ := ε / 2
  set F : ℕ → Set H := fun n ↦ {f : H | μ {x | (n : ℝ≥0∞) < ⨆ k, T k f x} ≤ η}
  have hF_cover : ⋃ n : ℕ, F n = Set.univ := by
    ext f; simp only [mem_iUnion, mem_univ, iff_true, F, mem_ofPred_eq]
    have hanti : Antitone fun n : ℕ ↦ {x | (n : ℝ≥0∞) < ⨆ k, T k f x} := fun m n hmn x hx ↦
      lt_of_le_of_lt (Nat.cast_le.mpr hmn) (show (n : ℝ≥0∞) < _ from hx)
    have hinter : ⋂ n : ℕ, {x | (n : ℝ≥0∞) < ⨆ k, T k f x} = {x | ⨆ k, T k f x = ∞} := by
      ext x; simp only [mem_iInter, mem_ofPred_eq]
      refine ⟨fun hx ↦ ?_, fun hx n ↦ hx ▸ ENNReal.natCast_lt_top n⟩
      by_contra hne; obtain ⟨n, hn⟩ := exists_nat_gt (⨆ k, T k f x).toReal
      refine not_lt_of_ge (le_of_lt ?_) (hx n)
      rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hn)).mpr hn
    have hnull : μ (⋂ n : ℕ, {x | (n : ℝ≥0∞) < ⨆ k, T k f x}) = 0 :=
      hinter ▸ measure_mono_null (fun x hx ↦ by simp [hx]) (ae_iff.mp (hfin f))
    obtain ⟨N, hN⟩ := ((hnull ▸ tendsto_measure_iInter_atTop
      (fun _ ↦ (AEMeasurable.iSup fun k ↦ hmeas k f).nullMeasurable measurableSet_Ioi)
      hanti ⟨0, (measure_lt_top μ _).ne⟩).eventually (gt_mem_nhds (ENNReal.half_pos hε.ne'))).exists
    exact ⟨N, hN.le⟩
  obtain ⟨n₀, f₀, hf₀⟩ :=
    nonempty_interior_of_iUnion_of_closed (fun n ↦ isClosed_sublevel_iSup hadd hcont n η) hF_cover
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior f₀ hf₀
  have hball_F : Metric.ball f₀ r ⊆ F n₀ := hball.trans interior_subset
  set C : ℝ := (2 * (n₀ : ℝ) + 1) / (r / 2)
  refine ⟨C, div_pos (by positivity) (by positivity), fun f ↦ ?_⟩
  by_cases hf0 : f = 0
  · subst hf0; simp [show ∀ x, (⨆ k, T k (0 : H) x) = 0 from fun x ↦ by
      simpa using hsup_smul 0 0 x]
  · have hnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    set s : ℝ := (r / 2) / ‖f‖; have hs_pos : 0 < s := div_pos (half_pos hr_pos) hnorm_pos
    set g : H := s • f
    have hfg_mem : f₀ + g ∈ F n₀ := hball_F <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs_pos.le, div_mul_cancel₀ _ hnorm_pos.ne']; linarith
    have hsub : {x | ENNReal.ofReal (C * ‖f‖) < ⨆ k, T k f x} ⊆
        {x | (n₀ : ℝ≥0∞) < ⨆ k, T k (f₀ + g) x} ∪ {x | (n₀ : ℝ≥0∞) < ⨆ k, T k f₀ x} := by
      intro x hx
      have hgx : (2 * (n₀ : ℝ≥0∞)) < ⨆ k, T k g x := by
        simp only [mem_ofPred_eq] at hx
        rw [show (⨆ k, T k g x) = ENNReal.ofReal s * (⨆ k, T k f x) by
          simpa [g, abs_of_pos hs_pos] using hsup_smul s f x]
        have hC_mul : s * (C * ‖f‖) = 2 * (n₀ : ℝ) + 1 := by
          dsimp [s, C]; field_simp [hnorm_pos.ne', (half_pos hr_pos).ne']
        calc (2 * (n₀ : ℝ≥0∞)) = ENNReal.ofReal (2 * (n₀ : ℝ)) := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal (2 * (n₀ : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)
          _ = ENNReal.ofReal s * ENNReal.ofReal (C * ‖f‖) := by
              rw [← hC_mul, ENNReal.ofReal_mul hs_pos.le]
          _ < ENNReal.ofReal s * (⨆ k, T k f x) :=
              ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top hx
      by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
      have hneg : (⨆ k, T k (-f₀) x) = ⨆ k, T k f₀ x := by simpa using hsup_smul (-1 : ℝ) f₀ x
      exact not_lt_of_ge
        ((by simpa [hneg] using hsup_add (f₀ + g) (-f₀) x : (⨆ k, T k g x) ≤ _).trans
          ((add_le_add hnot.1 hnot.2).trans_eq (two_mul _).symm)) hgx
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans <|
      (add_le_add hfg_mem (hball_F (Metric.mem_ball_self hr_pos))).trans_eq (ENNReal.add_halves ε))

/-- **`L²(μ)`-Bounded Corollary of the Baire-Category Banach Principle.**
If each `T k : H → X → ℝ≥0∞` in a countable family of `μ`-a.e. measurable, subadditive,
absolutely homogeneous operators satisfies
`∫⁻ x, (T k f x) ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (C_k ^ 2 * ‖f‖ ^ 2)` and `⨆ k, T k f` is finite
`μ`-a.e. for every `f : H`, then `f ↦ ⨆ k, T k f` is continuous in measure at `0`. -/
theorem exists_measure_lt_of_lintegral_rpow_two_le {T : ℕ → H → X → ℝ≥0∞}
    (hmeas : ∀ k f, AEMeasurable (T k f) μ)
    (hadd : ∀ k f g x, T k (f + g) x ≤ T k f x + T k g x)
    (hsmul : ∀ k (c : ℝ) (f : H) x, T k (c • f) x = ENNReal.ofReal |c| * T k f x)
    (hl2 : ∀ k, ∃ Ck : ℝ, 0 ≤ Ck ∧
      ∀ f : H, ∫⁻ x, (T k f x) ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (Ck ^ 2 * ‖f‖ ^ 2))
    (hfin : ∀ f : H, ∀ᵐ x ∂μ, (⨆ k, T k f x) < ∞) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ f : H, μ {x | ENNReal.ofReal (C * ‖f‖) < ⨆ k, T k f x} ≤ ε := by
  refine exists_measure_lt_of_ae_iSup_lt_top hmeas hadd hsmul (fun k ε hε ↦ ?_) hfin
  rcases hl2 k with ⟨Ck, hCk, hbound⟩
  refine ⟨ε ^ ((3 : ℝ) / 2) / (Ck + 1), div_pos (Real.rpow_pos_of_pos hε _) (by positivity),
    fun f hf ↦ ?_⟩
  have hmarkov : ENNReal.ofReal (ε ^ 2) * μ {x | ENNReal.ofReal ε < T k f x} ≤
      ∫⁻ x, (T k f x) ^ (2 : ℝ) ∂μ :=
    (mul_le_mul_right (measure_mono fun x hx ↦ by
      simp only [mem_ofPred_eq] at hx ⊢
      rw [← Real.rpow_two ε, ← ENNReal.ofReal_rpow_of_pos hε]
      exact ENNReal.rpow_le_rpow hx.le (by norm_num)) _).trans
      (mul_meas_ge_le_lintegral₀ ((hmeas k f).pow_const (2 : ℝ)) (ENNReal.ofReal (ε ^ 2)))
  have hreal : Ck ^ 2 * ‖f‖ ^ 2 ≤ ε ^ 2 * ε := by
    have h1 : Ck * ‖f‖ ≤ ε ^ ((3 : ℝ) / 2) := (mul_le_mul_of_nonneg_left hf hCk).trans <| by
      rw [show Ck * (ε ^ ((3 : ℝ) / 2) / (Ck + 1)) = (Ck / (Ck + 1)) * ε ^ ((3 : ℝ) / 2) by ring]
      exact (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith))
        (Real.rpow_nonneg hε.le _)).trans_eq (one_mul _)
    calc Ck ^ 2 * ‖f‖ ^ 2 = (Ck * ‖f‖) ^ 2 := by ring
      _ ≤ (ε ^ ((3 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (mul_nonneg hCk (norm_nonneg f)) h1 2
      _ = ε ^ 2 * ε := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hε.le]; norm_num
          rw [← Real.rpow_natCast ε 3]; norm_num; ring
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne'
    ENNReal.ofReal_ne_top).mp <| (hmarkov.trans (hbound f)).trans
      ((ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_mul (sq_nonneg ε)))

end BaireBanachPrinciple

/-! ### Section 2: Finite-Family Bernoulli–Rademacher Tail Estimate -/

private def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

private lemma rademacherSign_sq (b : Bool) : rademacherSign b ^ 2 = 1 := by
  cases b <;> norm_num [rademacherSign]

private lemma rademacher_weight_sum (N : ℕ) : ∑ _ε : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]

private lemma bernoulli_weight_nonneg {N : ℕ} {p : Fin N → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (B : Fin N → Bool) :
    0 ≤ ∏ j : Fin N, if B j then p j else 1 - p j :=
  Finset.prod_nonneg fun j _ ↦ by cases B j <;> simp [sub_nonneg.mpr (hp1 j), hp0 j]

private lemma bernoulli_weight_sum {N : ℕ} (p : Fin N → ℝ) :
    ∑ B : Fin N → Bool, (∏ j : Fin N, if B j then p j else 1 - p j) = 1 := by
  rw [← Fintype.prod_sum (fun j b ↦ if b = true then p j else 1 - p j)]; simp

private lemma bernoulli_marginal_true {N : ℕ} (p : Fin N → ℝ) (i : Fin N) :
    ∑ B : Fin N → Bool,
      (if B i then (1 : ℝ) else 0) * (∏ j : Fin N, if B j then p j else 1 - p j) = p i := by
  have h1 : ∀ B : Fin N → Bool,
      (if B i then (1 : ℝ) else 0) * (∏ j : Fin N, if B j then p j else 1 - p j) =
        ∏ j : Fin N, if j = i then (if B j = true then p j else 0)
          else (if B j = true then p j else 1 - p j) := fun B ↦ by
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]; symm
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i), ite_eq_left rfl,
      Finset.prod_congr rfl fun j hj ↦
        ite_eq_right (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hj).2)]
    cases B i <;> simp
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun j b ↦
    if j = i then (if b = true then p j else 0) else (if b = true then p j else 1 - p j)),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i),
    Finset.prod_eq_one fun j hj ↦ by simp [Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hj).2],
    mul_one]; simp

private lemma bernoulli_all_false_on {N : ℕ} (p : Fin N → ℝ) (J : Finset (Fin N)) :
    ∑ B : Fin N → Bool,
      (if ∀ j ∈ J, B j = false then (1 : ℝ) else 0) *
        (∏ j : Fin N, if B j then p j else 1 - p j) = ∏ j ∈ J, (1 - p j) := by
  have h1 : ∀ B : Fin N → Bool,
      (if ∀ j ∈ J, B j = false then (1 : ℝ) else 0) *
        (∏ j : Fin N, if B j then p j else 1 - p j) =
        ∏ j : Fin N, if j ∈ J then (if B j = true then 0 else 1 - p j)
          else (if B j = true then p j else 1 - p j) := fun B ↦ by
    by_cases hJ : ∀ j ∈ J, B j = false
    · rw [ite_eq_left hJ, one_mul]
      exact Finset.prod_congr rfl fun j _ ↦ by by_cases hj : j ∈ J <;> simp [hj, hJ]
    · rw [ite_eq_right hJ, zero_mul]; push Not at hJ; rcases hJ with ⟨j₀, hj₀, hB⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀)
        (by simp [hj₀, Bool.eq_true_of_not_eq_false hB])).symm
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun j b ↦
    if j ∈ J then (if b = true then 0 else 1 - p j) else (if b = true then p j else 1 - p j)),
    ← Finset.prod_mul_prod_compl J]
  have hcompl : ∏ j ∈ Jᶜ, ∑ b : Bool,
      (if j ∈ J then (if b = true then 0 else 1 - p j)
       else (if b = true then p j else 1 - p j)) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by simp [Finset.mem_compl.mp hj]
  rw [hcompl, mul_one]; exact Finset.prod_congr rfl fun j hj ↦ by simp [hj]

private lemma rademacher_orthogonal_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (v : Fin N → H) :
    ∑ ε : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ * ‖∑ j : Fin N, rademacherSign (ε j) • v j‖ ^ 2 =
      ∑ j : Fin N, ‖v j‖ ^ 2 := by
  have hexpand : ∀ ε : Fin N → Bool, ‖∑ j, rademacherSign (ε j) • v j‖ ^ 2 =
      ∑ i, ∑ j, rademacherSign (ε i) * rademacherSign (ε j) * @inner ℝ H _ (v i) (v j) :=
    fun ε ↦ by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hexpand, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm, Finset.sum_eq_single i]
  · simp_rw [← sq, rademacherSign_sq, one_mul, ← Finset.sum_mul, rademacher_weight_sum, one_mul]
    exact real_inner_self_eq_norm_sq (v i)
  · intro j _ hji
    have hzero : ∑ ε : Fin N → Bool, rademacherSign (ε i) * rademacherSign (ε j) = 0 := by
      rw [show ∑ ε : Fin N → Bool, rademacherSign (ε i) * rademacherSign (ε j) =
            ∏ k : Fin N, ∑ b : Bool,
              if k = i then rademacherSign b else if k = j then rademacherSign b else (1 : ℝ) by
          rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
          rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i),
            Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (by simp [hji] : j ∈ Finset.univ \ {i}),
            Finset.prod_eq_one fun k hk ↦ by
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hk
              simp [hk.1, hk.2],
            mul_one, ite_eq_left rfl, ite_eq_right hji, ite_eq_left rfl]]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [rademacherSign])
    rw [show ∑ ε : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ *
          (rademacherSign (ε i) * rademacherSign (ε j) * @inner ℝ H _ (v i) (v j)) =
        ((2 : ℝ) ^ N)⁻¹ * (∑ ε : Fin N → Bool, rademacherSign (ε i) * rademacherSign (ε j)) *
          @inner ℝ H _ (v i) (v j) by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hzero, mul_zero, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma rademacher_symm_lower {H X : Type*} [AddCommGroup H] [Module ℝ H]
    {T : H → X → ℝ≥0∞}
    (hadd : ∀ f g x, T (f + g) x ≤ T f x + T g x)
    (hsmul : ∀ (c : ℝ) (f : H) x, T (c • f) x = ENNReal.ofReal |c| * T f x)
    {N : ℕ} (v : Fin N → H) (x : X) {j₀ : Fin N} (hj₀ : 1 < T (v j₀) x) :
    (1 / 2 : ℝ) ≤ ∑ ε : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ *
      if 1 < T (∑ j : Fin N, rademacherSign (ε j) • v j) x then (1 : ℝ) else 0 := by
  classical
  let flip : (Fin N → Bool) → (Fin N → Bool) := fun ε ↦ Function.update ε j₀ !(ε j₀)
  have hflip_invol : Function.Involutive flip := fun ε ↦ by
    ext j; by_cases hj : j = j₀ <;> simp [flip, hj]
  have hflip_pair : ∀ ε : Fin N → Bool,
      1 < T (∑ j, rademacherSign (ε j) • v j) x ∨
      1 < T (∑ j, rademacherSign (flip ε j) • v j) x := fun ε ↦ by
    by_contra hnot; push Not at hnot
    set S1 : H := ∑ j, rademacherSign (ε j) • v j
    set S2 : H := ∑ j, rademacherSign (flip ε j) • v j
    have hdiff : S1 - S2 = (2 * rademacherSign (ε j₀)) • v j₀ := by
      dsimp [S1, S2]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
      · rw [← sub_smul]; congr 1; simp only [flip, Function.update_self]
        cases ε j₀ <;> norm_num [rademacherSign]
      · intro j _ hj; simp [flip, hj]
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    have h2v : T (S1 - S2) x = 2 * T (v j₀) x := by
      rw [hdiff, hsmul, show |2 * rademacherSign (ε j₀)| = 2 by
        cases ε j₀ <;> norm_num [rademacherSign], ENNReal.ofReal_ofNat]
    have hneg : T (-S2) x = T S2 x := by simpa using hsmul (-1 : ℝ) S2 x
    exact not_lt_of_ge
      (((by rw [← sub_eq_add_neg, h2v] : 2 * T (v j₀) x = T (S1 + (-S2)) x).trans_le
        (by simpa [hneg] using hadd S1 (-S2) x)).trans
        ((add_le_add hnot.1 hnot.2).trans_eq one_add_one_eq_two)) <| by
      simpa using ENNReal.mul_lt_mul_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hj₀
  set A : (Fin N → Bool) → ℝ := fun ε ↦ if 1 < T (∑ j, rademacherSign (ε j) • v j) x then 1 else 0
  have hsum_flip : ∑ ε : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ * A (flip ε) =
      ∑ ε : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ * A ε :=
    Fintype.sum_equiv (Equiv.ofBijective flip hflip_invol.bijective) _ _ fun _ ↦ rfl
  have htwo : (1 : ℝ) ≤ 2 * ∑ ε : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ * A ε :=
    calc (1 : ℝ) = ∑ _ε : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ := (rademacher_weight_sum N).symm
      _ ≤ ∑ ε : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ * (A ε + A (flip ε)) :=
          Finset.sum_le_sum fun ε _ ↦ by
            have hge1 : (1 : ℝ) ≤ A ε + A (flip ε) := by
              have hnn : ∀ ω, 0 ≤ A ω := fun ω ↦ by dsimp [A]; split_ifs <;> norm_num
              rcases hflip_pair ε with h | h
              · have := hnn (flip ε); simp only [A, ite_eq_left h] at *; linarith
              · have := hnn ε; simp only [A, ite_eq_left h] at *; linarith
            simpa using mul_le_mul_of_nonneg_left hge1 (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹)
      _ = 2 * ∑ ε : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ * A ε := by
          simp_rw [mul_add, Finset.sum_add_distrib, hsum_flip, two_mul]
  linarith

private lemma one_sub_prod_le_exp_bound {N : ℕ} {p : Fin N → ℝ} {J : Finset (Fin N)}
    (hp1 : ∀ j, p j ≤ 1) (hsum : 1 ≤ ∑ j ∈ J, p j) : (1 / 2 : ℝ) < 1 - ∏ j ∈ J, (1 - p j) := by
  have hprod_le : ∏ j ∈ J, (1 - p j) ≤ Real.exp (-∑ j ∈ J, p j) :=
    (Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr (hp1 j)) fun j _ ↦ by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p j)).trans_eq
      (by rw [← Real.exp_sum, Finset.sum_neg_distrib])
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_d9]
  linarith [Real.exp_le_exp.mpr (neg_le_neg hsum)]

private lemma bernoulli_rademacher_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (f : Fin N → H) (p : Fin N → ℝ) :
    ∑ ω : (Fin N → Bool) × (Fin N → Bool),
      ((2 : ℝ) ^ N)⁻¹ * (∏ j : Fin N, if ω.2 j then p j else 1 - p j) *
        ‖∑ j : Fin N, if ω.2 j then rademacherSign (ω.1 j) • f j else 0‖ ^ 2 =
      ∑ j : Fin N, p j * ‖f j‖ ^ 2 := by
  rw [Fintype.sum_prod_type_right]
  have hinner : ∀ B : Fin N → Bool,
      ∑ ε : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ * (∏ j : Fin N, if B j then p j else 1 - p j) *
          ‖∑ j : Fin N, if B j then rademacherSign (ε j) • f j else 0‖ ^ 2 =
        (∏ j : Fin N, if B j then p j else 1 - p j) *
          ∑ j : Fin N, (if B j then (1 : ℝ) else 0) * ‖f j‖ ^ 2 := fun B ↦ by
    let v : Fin N → H := fun j ↦ if B j then f j else 0
    have hFv : ∀ ε : Fin N → Bool, (∑ j, if B j then rademacherSign (ε j) • f j else 0) =
        ∑ j, rademacherSign (ε j) • v j :=
      fun ε ↦ Finset.sum_congr rfl fun j _ ↦ by cases hBj : B j <;> simp [v, hBj]
    rw [show ∑ ε : Fin N → Bool,
          ((2 : ℝ) ^ N)⁻¹ * (∏ j : Fin N, if B j then p j else 1 - p j) *
            ‖∑ j : Fin N, if B j then rademacherSign (ε j) • f j else 0‖ ^ 2 =
        (∏ j : Fin N, if B j then p j else 1 - p j) *
          ∑ ε : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ * ‖∑ j, rademacherSign (ε j) • v j‖ ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ε _ ↦ by rw [hFv ε]; ring,
      rademacher_orthogonal_sq v]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by cases hBj : B j <;> simp [v, hBj]
  simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← bernoulli_marginal_true p j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bernoulli_rademacher_pointwise_lower {H X : Type*} [AddCommGroup H] [Module ℝ H]
    {T : H → X → ℝ≥0∞}
    (hadd : ∀ f g x, T (f + g) x ≤ T f x + T g x)
    (hsmul : ∀ (c : ℝ) (f : H) x, T (c • f) x = ENNReal.ofReal |c| * T f x)
    {N : ℕ} (f : Fin N → H) {p : Fin N → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (x : X) (hsum_p : 1 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ 1 < T (f j) x), p j) :
    (1 / 4 : ℝ) ≤ ∑ ω : (Fin N → Bool) × (Fin N → Bool),
      ((2 : ℝ) ^ N)⁻¹ * (∏ j : Fin N, if ω.2 j then p j else 1 - p j) *
        (if 1 < T (∑ j : Fin N, if ω.2 j then rademacherSign (ω.1 j) • f j else 0) x
         then (1 : ℝ) else 0) := by
  classical
  set J : Finset (Fin N) := Finset.univ.filter fun j ↦ 1 < T (f j) x
  let wB : (Fin N → Bool) → ℝ := fun B ↦ ∏ j : Fin N, if B j then p j else 1 - p j
  have hwB_nn : ∀ B, 0 ≤ wB B := fun B ↦ bernoulli_weight_nonneg hp0 hp1 B
  rw [Fintype.sum_prod_type_right]
  have hB_lower : ∀ B : Fin N → Bool,
      (if ¬ (∀ j ∈ J, B j = false) then (1 / 2 : ℝ) else 0) * wB B ≤
        ∑ ε : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ * wB B *
          (if 1 < T (∑ j, if B j then rademacherSign (ε j) • f j else 0) x then 1 else 0) :=
    fun B ↦ by
    by_cases hB : ∀ j ∈ J, B j = false
    · rw [ite_eq_right (not_not.mpr hB), zero_mul]
      exact Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (mul_nonneg (by positivity) (hwB_nn B)) (by split_ifs <;> norm_num)
    · rw [ite_eq_left hB]; push Not at hB; rcases hB with ⟨j₀, hj₀J, hj₀B⟩
      let v : Fin N → H := fun j ↦ if B j then f j else 0
      have hvj₀ : 1 < T (v j₀) x := by
        simpa [v, Bool.eq_true_of_not_eq_false hj₀B] using (Finset.mem_filter.mp hj₀J).2
      have hFeq : ∀ ε : Fin N → Bool, (∑ j, if B j then rademacherSign (ε j) • f j else 0) =
          ∑ j, rademacherSign (ε j) • v j :=
        fun ε ↦ Finset.sum_congr rfl fun j _ ↦ by cases hBj : B j <;> simp [v, hBj]
      rw [show ∑ ε : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ * wB B *
            (if 1 < T (∑ j, if B j then rademacherSign (ε j) • f j else 0) x then 1 else 0) =
          (∑ ε : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ *
            (if 1 < T (∑ j, rademacherSign (ε j) • v j) x then 1 else 0)) * wB B by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ε _ ↦ by rw [hFeq ε]; ring]
      exact mul_le_mul_of_nonneg_right (rademacher_symm_lower hadd hsmul v x hvj₀) (hwB_nn B)
  have hprob_hit : 1 - ∏ j ∈ J, (1 - p j) =
      ∑ B : Fin N → Bool, (if ¬ (∀ j ∈ J, B j = false) then (1 : ℝ) else 0) * wB B := by
    calc 1 - ∏ j ∈ J, (1 - p j)
        = ∑ B : Fin N → Bool, wB B -
            ∑ B : Fin N → Bool, (if ∀ j ∈ J, B j = false then (1 : ℝ) else 0) * wB B := by
          rw [bernoulli_weight_sum p, bernoulli_all_false_on p J]
      _ = ∑ B : Fin N → Bool, (if ¬ (∀ j ∈ J, B j = false) then (1 : ℝ) else 0) * wB B := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun B _ ↦ by
            by_cases hB : ∀ j ∈ J, B j = false
            · rw [ite_eq_left hB, ite_eq_right (not_not.mpr hB)]; ring
            · rw [ite_eq_right hB, ite_eq_left hB]; ring
  calc (1 / 4 : ℝ) ≤ (1 / 2) * (1 - ∏ j ∈ J, (1 - p j)) := by
        nlinarith [one_sub_prod_le_exp_bound hp1 hsum_p]
    _ = ∑ B : Fin N → Bool, (if ¬ (∀ j ∈ J, B j = false) then (1 / 2 : ℝ) else 0) * wB B := by
        rw [hprob_hit, Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ ↦ by by_cases hB : ∀ j ∈ J, B j = false <;> simp [hB]
    _ ≤ _ := Finset.sum_le_sum fun B _ ↦ hB_lower B

section BernoulliRademacher

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- **Finite-Family Bernoulli–Rademacher Tail Estimate (Nikishin Step A).**
For a real inner product space `H`, probability space `(X, μ)`, and `μ`-a.e. measurable,
subadditive, absolutely homogeneous `T : H → X → ℝ≥0∞` satisfying
`μ {x | ofReal (Cε * ‖f‖) < T f x} ≤ ofReal (δ / 8)` (`δ, Cε > 0`), with `C := Cε * √(8 / δ)`,
any finite family `f : Fin N → H` and weights `α : Fin N → ℝ` (`α j ≥ 0`) satisfy
`μ {x | C ^ 2 * ∑ j, α j * ‖f j‖ ^ 2 < ∑ j, α j * (if 1 < T (f j) x then 1 else 0)} ≤ ofReal δ`. -/
theorem nikishin_finite_bernoulli_rademacher {T : H → X → ℝ≥0∞}
    (hmeas : ∀ f, AEMeasurable (T f) μ) (hadd : ∀ f g x, T (f + g) x ≤ T f x + T g x)
    (hsmul : ∀ (c : ℝ) (f : H) x, T (c • f) x = ENNReal.ofReal |c| * T f x)
    {δ Cε : ℝ} (hδ0 : 0 < δ) (hCε : 0 < Cε)
    (hcont_δ : ∀ f : H, μ {x | ENNReal.ofReal (Cε * ‖f‖) < T f x} ≤ ENNReal.ofReal (δ / 8))
    {N : ℕ} (f : Fin N → H) (α : Fin N → ℝ) (hα0 : ∀ j, 0 ≤ α j) :
    let C := Cε * Real.sqrt (8 / δ)
    let S := ∑ j : Fin N, α j * ‖f j‖ ^ 2
    μ {x | C ^ 2 * S < ∑ j : Fin N, α j * (if 1 < T (f j) x then 1 else 0)} ≤
      ENNReal.ofReal δ := by
  classical
  intro C S
  have hC_pos : 0 < C := mul_pos hCε (Real.sqrt_pos.mpr (by positivity))
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hα0 j) (sq_nonneg _)
  by_cases hS0 : S = 0
  · have hzero_j : ∀ j : Fin N, α j ≠ 0 → f j = 0 := fun j hαj ↦ by
      have hle : α j * ‖f j‖ ^ 2 ≤ S := Finset.single_le_sum (f := fun i ↦ α i * ‖f i‖ ^ 2)
        (fun i _ ↦ mul_nonneg (hα0 i) (sq_nonneg _)) (Finset.mem_univ j)
      have hterm : α j * ‖f j‖ ^ 2 = 0 := by linarith [mul_nonneg (hα0 j) (sq_nonneg ‖f j‖)]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hαj))
    have hT0 : ∀ x, T 0 x = 0 := fun x ↦ by simpa using hsmul 0 0 x
    have hempty : {x | C ^ 2 * S < ∑ j : Fin N, α j * (if 1 < T (f j) x then 1 else 0)} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, hS0, mul_zero]
      rw [Finset.sum_eq_zero fun j _ ↦ by
        by_cases hαj : α j = 0; · simp [hαj]
        · rw [hzero_j j hαj, hT0 x]; simp]
    rw [hempty, measure_empty]; exact bot_le
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
  set p : Fin N → ℝ := fun j ↦ min 1 (α j / (C ^ 2 * S))
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ le_min zero_le_one (div_nonneg (hα0 j) (by positivity))
  have hp1 : ∀ j, p j ≤ 1 := fun j ↦ min_le_left _ _
  let wt : (Fin N → Bool) × (Fin N → Bool) → ℝ :=
    fun ω ↦ ((2 : ℝ) ^ N)⁻¹ * ∏ j : Fin N, if ω.2 j then p j else 1 - p j
  let F : (Fin N → Bool) × (Fin N → Bool) → H :=
    fun ω ↦ ∑ j : Fin N, if ω.2 j then rademacherSign (ω.1 j) • f j else 0
  have hwt_nn : ∀ ω, 0 ≤ wt ω := fun ω ↦
    mul_nonneg (by positivity) (bernoulli_weight_nonneg hp0 hp1 ω.2)
  have hwt_sum : ∑ ω, wt ω = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ ε : Fin N → Bool, ∑ B : Fin N → Bool, wt (ε, B) = ((2 : ℝ) ^ N)⁻¹ := fun _ ↦ by
      dsimp only [wt]; rw [← Finset.mul_sum, bernoulli_weight_sum p, mul_one]
    simp_rw [hinner]; exact rademacher_weight_sum N
  have hE_norm_sq : ∑ ω, wt ω * ‖F ω‖ ^ 2 ≤ 1 / C ^ 2 := by
    rw [bernoulli_rademacher_norm_sq f p]
    calc ∑ j : Fin N, p j * ‖f j‖ ^ 2
        ≤ ∑ j : Fin N, (α j / (C ^ 2 * S)) * ‖f j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = S / (C ^ 2 * S) := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 1 / C ^ 2 := by field_simp [hS_pos.ne', hC_pos.ne']
  have hmarkov_norm : ∑ ω, wt ω * (if 1 < Cε * ‖F ω‖ then (1 : ℝ) else 0) ≤ δ / 8 :=
    calc ∑ ω, wt ω * (if 1 < Cε * ‖F ω‖ then (1 : ℝ) else 0)
        ≤ Cε ^ 2 * ∑ ω, wt ω * ‖F ω‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ω _ ↦ ?_
          have hpt : (if 1 < Cε * ‖F ω‖ then (1 : ℝ) else 0) ≤ Cε ^ 2 * ‖F ω‖ ^ 2 := by
            split_ifs with h; · nlinarith [pow_le_pow_left₀ zero_le_one h.le 2]
            · positivity
          exact (mul_le_mul_of_nonneg_left hpt (hwt_nn ω)).trans_eq (by ring)
      _ ≤ Cε ^ 2 * (1 / C ^ 2) := mul_le_mul_of_nonneg_left hE_norm_sq (sq_nonneg _)
      _ = δ / 8 := by
          rw [show C ^ 2 = Cε ^ 2 * (8 / δ) by
            dsimp [C]; rw [mul_pow, Real.sq_sqrt (by positivity)]]
          field_simp [hCε.ne', hδ0.ne']
  have hupper_exp :
      ∑ ω, ENNReal.ofReal (wt ω) * μ {x | 1 < T (F ω) x} ≤ ENNReal.ofReal (δ / 4) := by
    have hω_bound : ∀ ω, μ {x | 1 < T (F ω) x} ≤
        ENNReal.ofReal (δ / 8) + ENNReal.ofReal (if 1 < Cε * ‖F ω‖ then 1 else 0) := fun ω ↦ by
      by_cases hbig : 1 < Cε * ‖F ω‖
      · rw [ite_eq_left hbig, ENNReal.ofReal_one]; exact (prob_le_one (μ := μ)).trans le_add_self
      · rw [ite_eq_right hbig, ENNReal.ofReal_zero, add_zero]
        exact (measure_mono fun x hx ↦
          lt_of_le_of_lt (ENNReal.ofReal_le_one.mpr (not_lt.mp hbig)) hx).trans (hcont_δ (F ω))
    calc ∑ ω, ENNReal.ofReal (wt ω) * μ {x | 1 < T (F ω) x}
        ≤ ∑ ω, ENNReal.ofReal (wt ω) *
            (ENNReal.ofReal (δ / 8) + ENNReal.ofReal (if 1 < Cε * ‖F ω‖ then 1 else 0)) :=
          Finset.sum_le_sum fun ω _ ↦ mul_le_mul_right (hω_bound ω) _
      _ = ENNReal.ofReal (∑ ω, (wt ω * (δ / 8) + wt ω * (if 1 < Cε * ‖F ω‖ then 1 else 0))) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun ω _ ↦
            add_nonneg (mul_nonneg (hwt_nn ω) (by positivity))
              (mul_nonneg (hwt_nn ω) (by split_ifs <;> norm_num))]
          exact Finset.sum_congr rfl fun ω _ ↦ by
            rw [mul_add, ← ENNReal.ofReal_mul (hwt_nn ω), ← ENNReal.ofReal_mul (hwt_nn ω),
              ← ENNReal.ofReal_add (mul_nonneg (hwt_nn ω) (by positivity))
                (mul_nonneg (hwt_nn ω) (by split_ifs <;> norm_num))]
      _ ≤ ENNReal.ofReal (δ / 4) := ENNReal.ofReal_le_ofReal <| by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hwt_sum, one_mul]; linarith [hmarkov_norm]
  set E_bad : Set X := {x | C ^ 2 * S < ∑ j : Fin N, α j * (if 1 < T (f j) x then 1 else 0)}
  have hpoint_lower : ∀ x ∈ E_bad,
      ENNReal.ofReal (1 / 4 : ℝ) ≤ ∑ ω,
        ENNReal.ofReal (wt ω) * if 1 < T (F ω) x then (1 : ℝ≥0∞) else 0 := fun x hx ↦ by
    simp only [E_bad, mem_ofPred_eq] at hx
    set J : Finset (Fin N) := Finset.univ.filter fun j ↦ 1 < T (f j) x
    have hsum_p : 1 ≤ ∑ j ∈ J, p j := by
      by_cases hex : ∃ j ∈ J, 1 ≤ α j / (C ^ 2 * S)
      · rcases hex with ⟨j, hj, h1⟩
        exact (by simp [p, min_eq_left h1] : (1 : ℝ) = p j).trans_le
          (Finset.single_le_sum (fun i _ ↦ hp0 i) hj)
      · push Not at hex
        have hsum_J : ∑ j ∈ J, α j = ∑ j : Fin N, α j * (if 1 < T (f j) x then 1 else 0) := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
        rw [Finset.sum_congr rfl fun j hj ↦ min_eq_right (hex j hj).le, ← Finset.sum_div, hsum_J,
          one_le_div (by positivity)]
        exact hx.le
    calc ENNReal.ofReal (1 / 4 : ℝ)
        ≤ ENNReal.ofReal (∑ ω, wt ω * (if 1 < T (F ω) x then (1 : ℝ) else 0)) :=
          ENNReal.ofReal_le_ofReal
            (bernoulli_rademacher_pointwise_lower hadd hsmul f hp0 hp1 x hsum_p)
      _ = ∑ ω, ENNReal.ofReal (wt ω) * if 1 < T (F ω) x then (1 : ℝ≥0∞) else 0 := by
          rw [ENNReal.ofReal_sum_of_nonneg fun ω _ ↦
            mul_nonneg (hwt_nn ω) (by split_ifs <;> norm_num)]
          exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp
  have hfubini : ENNReal.ofReal (1 / 4 : ℝ) * μ E_bad ≤ ENNReal.ofReal (δ / 4) := by
    let g_term : (Fin N → Bool) × (Fin N → Bool) → X → ℝ≥0∞ := fun ω x ↦
      ENNReal.ofReal (wt ω) * Set.indicator {y | 1 < T (F ω) y} (fun _ ↦ (1 : ℝ≥0∞)) x
    have hset_meas : ∀ ω, NullMeasurableSet {y | (1 : ℝ≥0∞) < T (F ω) y} μ := fun ω ↦
      (hmeas (F ω)).nullMeasurable measurableSet_Ioi
    have hg_term_meas : ∀ ω, AEMeasurable (g_term ω) μ := fun ω ↦
      (aemeasurable_const.indicator₀ (hset_meas ω)).const_mul _
    exact ((mul_le_mul_right (measure_mono fun x hx ↦ by
        simpa [g_term, Set.indicator, mem_ofPred_eq] using hpoint_lower x hx) _).trans
      (mul_meas_ge_le_lintegral₀
        (Finset.aemeasurable_fun_sum Finset.univ fun ω _ ↦ hg_term_meas ω) _)).trans <|
      ((lintegral_finsetSum' Finset.univ fun ω _ ↦ hg_term_meas ω).trans <|
        Finset.sum_congr rfl fun ω _ ↦ by
          dsimp [g_term]
          rw [lintegral_const_mul'' _ (aemeasurable_const.indicator₀ (hset_meas ω)),
            lintegral_indicator₀ (hset_meas ω), setLIntegral_const, one_mul]).trans_le hupper_exp
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    ENNReal.ofReal_ne_top).mp <| hfubini.trans_eq
      (by rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf)

end BernoulliRademacher

/-! ### Section 3: Minimax Weight Extraction and Nikishin's Factorization Theorem -/

section MinimaxHelpers

variable {X : Type*} [MeasurableSpace X]

private lemma integrable_of_unit_weight {μ : Measure X} [IsFiniteMeasure μ] {w : X → ℝ}
    (hw_meas : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) : Integrable w μ :=
  Integrable.of_bound hw_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (hw0 x)]; exact hw1 x)

private lemma norm_integral_unit_weight_mul_le (μ : Measure X) {w : X → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (g : Lp ℝ 1 μ) :
    ‖∫ x, w x * g x ∂μ‖ ≤ 1 * ‖g‖ := by
  rw [one_mul, L1.norm_eq_integral_norm]
  exact (norm_integral_le_integral_norm _).trans <|
    integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (L1.integrable_coeFn g).norm
      (ae_of_all _ fun x ↦ by
        change ‖w x * g x‖ ≤ ‖g x‖; rw [norm_mul, Real.norm_of_nonneg (hw0 x)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw1 x))

private noncomputable def weakDualOfWeight (μ : Measure X) {w : X → ℝ} (hw_meas : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) : WeakDual ℝ (Lp ℝ 1 μ) :=
  let hint : ∀ g : Lp ℝ 1 μ, Integrable (fun x ↦ w x * g x) μ := fun g ↦
    (L1.integrable_coeFn g).mono (hw_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hw0 x)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw1 x))
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x, w x * g x ∂μ
      map_add' := fun g₁ g₂ ↦
        (integral_congr_ae <| (Lp.coeFn_add g₁ g₂).mono fun _ hx ↦ by
          rw [hx, Pi.add_apply, mul_add]).trans (integral_add (hint g₁) (hint g₂))
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact (integral_congr_ae <| (Lp.coeFn_smul c g).mono fun _ hx ↦ by
          rw [hx, Pi.smul_apply, smul_eq_mul]; ring).trans (integral_const_mul c _) }
    1 (norm_integral_unit_weight_mul_le μ hw0 hw1)

private lemma weakDualOfWeight_indicatorConstLp (μ : Measure X) [IsFiniteMeasure μ] {w : X → ℝ}
    (hw_meas : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) {s : Set X}
    (hs : MeasurableSet s) :
    weakDualOfWeight μ hw_meas hw0 hw1
      (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ)) = ∫ x in s, w x ∂μ := by
  change ∫ x, w x * (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ)) x ∂μ = ∫ x in s, w x ∂μ
  rw [← integral_indicator hs]
  refine integral_congr_ae <|
    (indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := measure_ne_top μ s) (c := (1 : ℝ))).mono
      fun x hx ↦ by dsimp only; rw [hx]; by_cases hxs : x ∈ s <;> simp [hxs]

private lemma sum_indicatorConstLp_disjoint (μ : Measure X) [IsFiniteMeasure μ] {f : ℕ → Set X}
    (hf : ∀ n, MeasurableSet (f n)) (hpair : Pairwise (Function.onFun Disjoint f)) (N : ℕ) :
    ∑ n ∈ Finset.range N, indicatorConstLp 1 (hf n) (measure_ne_top μ (f n)) (1 : ℝ) =
      indicatorConstLp 1 (MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hf n)
        (measure_ne_top μ (⋃ n ∈ Finset.range N, f n)) (1 : ℝ) := by
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]; ext1
    filter_upwards [Lp.coeFn_zero ℝ 1 μ,
      indicatorConstLp_coeFn (p := 1) (c := (1 : ℝ))] with x hx0 hx1; rw [hx0, hx1]; simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hdisj : Disjoint (⋃ n ∈ Finset.range N, f n) (f N) :=
      Set.disjoint_iUnion_left.mpr fun _ ↦ Set.disjoint_iUnion_left.mpr fun hn ↦
        hpair (Nat.ne_of_lt (Finset.mem_range.mp hn))
    have hunion : (⋃ n ∈ Finset.range (N + 1), f n) = (⋃ n ∈ Finset.range N, f n) ∪ f N := by
      ext x; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
      exact ⟨fun ⟨n, hn, hxn⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hn).elim
        (fun h ↦ Or.inl ⟨n, h, hxn⟩) (fun h ↦ Or.inr (h ▸ hxn)),
        fun h ↦ h.elim (fun ⟨n, hn, hxn⟩ ↦ ⟨n, Nat.lt_succ_of_lt hn, hxn⟩)
          (fun hxN ↦ ⟨N, Nat.lt_succ_self N, hxN⟩)⟩
    rw [← indicatorConstLp_disjoint_union (p := 1) (μ := μ)
      (MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hf n) (hf N)
      (measure_ne_top μ _) (measure_ne_top μ _) hdisj (1 : ℝ)]
    ext1; filter_upwards [indicatorConstLp_coeFn (p := 1) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 1) (c := (1 : ℝ))] with x hx1 hx2; rw [hx1, hx2, hunion]

private noncomputable def measureOfWeakDual (μ : Measure X) [IsFiniteMeasure μ]
    (ψ : WeakDual ℝ (Lp ℝ 1 μ))
    (hnonneg : ∀ (s : Set X) (hs : MeasurableSet s),
      0 ≤ ψ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ))) : Measure X :=
  Measure.ofMeasurable
    (fun s hs ↦ ENNReal.ofReal (ψ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ))))
    (by
      have h0 : indicatorConstLp 1 MeasurableSet.empty (measure_ne_top μ ∅) (1 : ℝ) = 0 := by
        ext1; filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := MeasurableSet.empty)
          (hμs := measure_ne_top μ ∅) (c := (1 : ℝ)), Lp.coeFn_zero ℝ 1 μ] with x hx1 hx2
        rw [hx1, hx2]; simp
      rw [h0, map_zero, ENNReal.ofReal_zero])
    (fun f hf hpair ↦ by
      have hψ_nn : ∀ n, 0 ≤ ψ (indicatorConstLp 1 (hf n) (measure_ne_top μ (f n)) (1 : ℝ)) :=
        fun n ↦ hnonneg (f n) (hf n)
      have htend_lp : Tendsto
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
            indicatorConstLp 1 (hf n) (measure_ne_top μ (f n)) (1 : ℝ))
          atTop (𝓝 (indicatorConstLp 1 (MeasurableSet.iUnion hf)
            (measure_ne_top μ (⋃ n, f n)) (1 : ℝ))) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        have hanti : Antitone fun N : ℕ ↦ (⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n :=
          fun M N hMN x hx ↦ ⟨hx.1, fun hM ↦ hx.2 <| by
            simp only [Set.mem_iUnion, Finset.mem_range] at hM ⊢
            rcases hM with ⟨n, hn, hxn⟩; exact ⟨n, lt_of_lt_of_le hn hMN, hxn⟩⟩
        have hinter : ⋂ N : ℕ, ((⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n) = ∅ := by
          ext x; simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range,
            Set.mem_empty_iff_false, iff_false, not_forall]
          by_cases hex : ∃ n, x ∈ f n
          · rcases hex with ⟨n, hxn⟩; exact ⟨n + 1, fun h ↦ h.2 ⟨n, Nat.lt_succ_self n, hxn⟩⟩
          · exact ⟨0, fun h ↦ hex h.1⟩
        have hreal_tend : Tendsto
            (fun N : ℕ ↦ μ.real ((⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n)) atTop (𝓝 0) :=
          ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
            ((hinter ▸ measure_empty (μ := μ)) ▸ tendsto_measure_iInter_atTop (fun N ↦
              ((MeasurableSet.iUnion hf).diff
                (MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hf n)).nullMeasurableSet)
              hanti ⟨0, measure_ne_top μ _⟩)).congr fun _ ↦ by simp [measureReal_def]
        obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hreal_tend) ε hε
        refine ⟨N₀, fun N hN ↦ ?_⟩
        rw [sum_indicatorConstLp_disjoint μ hf hpair N, dist_eq_norm]
        set U : Set X := ⋃ n, f n; set UN : Set X := ⋃ n ∈ Finset.range N, f n
        have hU_meas : MeasurableSet U := MeasurableSet.iUnion hf
        have hUN_meas : MeasurableSet UN :=
          MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hf n
        have hdiff_eq : indicatorConstLp 1 hU_meas (measure_ne_top μ U) (1 : ℝ) -
              indicatorConstLp 1 hUN_meas (measure_ne_top μ UN) (1 : ℝ) =
            indicatorConstLp 1 (hU_meas.diff hUN_meas) (measure_ne_top μ (U \ UN)) (1 : ℝ) := by
          have hunion : UN ∪ (U \ UN) = U :=
            Set.union_sdiff_cancel (Set.iUnion₂_subset fun n _ ↦ Set.subset_iUnion f n)
          have h1 := indicatorConstLp_disjoint_union (p := 1) (μ := μ)
            hUN_meas (hU_meas.diff hUN_meas) (measure_ne_top μ UN) (measure_ne_top μ (U \ UN))
            disjoint_sdiff_self_right (1 : ℝ)
          rw [show indicatorConstLp 1 (hUN_meas.union (hU_meas.diff hUN_meas)) (by finiteness)
                (1 : ℝ) = indicatorConstLp 1 hU_meas (measure_ne_top μ U) (1 : ℝ) by
            ext1; filter_upwards [indicatorConstLp_coeFn (p := 1) (c := (1 : ℝ)),
              indicatorConstLp_coeFn (p := 1) (c := (1 : ℝ))] with x hx1 hx2
            rw [hx1, hx2, hunion]] at h1
          exact sub_eq_of_eq_add' h1
        rw [norm_sub_rev, hdiff_eq, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
        simp only [norm_one, ENNReal.toReal_one, div_one, Real.rpow_one, one_mul]
        have hbound := hN₀ N hN
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hbound
      have hhasSum := (hasSum_iff_tendsto_nat_of_nonneg hψ_nn _).mpr <| by
        simpa [Function.comp_def, map_sum] using
          ((WeakDual.toStrongDual ψ).continuous.tendsto _).comp htend_lp
      rw [← ENNReal.ofReal_tsum_of_nonneg hψ_nn hhasSum.summable, hhasSum.tsum_eq])

private def unitWeightDual (μ : Measure X) [IsFiniteMeasure μ] (δ : ℝ) :
    Set (WeakDual ℝ (Lp ℝ 1 μ)) :=
  (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 1 μ)) 1) ∩
  (⋂ (s : Set X) (hs : MeasurableSet s), {ψ : WeakDual ℝ (Lp ℝ 1 μ) |
    0 ≤ ψ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ)) ∧
    ψ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ)) ≤ μ.real s}) ∩
  {ψ | 1 - δ ≤ ψ (indicatorConstLp 1 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ))}

private lemma isCompact_unitWeightDual (μ : Measure X) [IsFiniteMeasure μ] (δ : ℝ) :
    IsCompact (unitWeightDual μ δ) :=
  (WeakDual.isCompact_closedBall 0 1).of_isClosed_subset
    (((WeakDual.isClosed_closedBall 0 1).inter <| isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      (isClosed_le continuous_const (WeakBilin.eval_continuous _ _)).inter
        (isClosed_le (WeakBilin.eval_continuous _ _) continuous_const)).inter
      (isClosed_le continuous_const (WeakBilin.eval_continuous _ _)))
    (Set.inter_subset_left.trans Set.inter_subset_left)

private lemma weakDualOfWeight_mem_unitWeightDual (μ : Measure X) [IsFiniteMeasure μ] {δ : ℝ}
    {w : X → ℝ} (hw_meas : Measurable w) (hw_bounds : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hw_int : 1 - δ ≤ ∫ x, w x ∂μ) :
    weakDualOfWeight μ hw_meas (fun x ↦ (hw_bounds x).1) (fun x ↦ (hw_bounds x).2) ∈
      unitWeightDual μ δ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (norm_integral_unit_weight_mul_le μ (fun x ↦ (hw_bounds x).1) (fun x ↦ (hw_bounds x).2))
  · simp only [Set.mem_iInter, mem_ofPred_eq]; intro t ht
    rw [weakDualOfWeight_indicatorConstLp μ _ _ _ ht]
    exact ⟨setIntegral_nonneg ht fun x _ ↦ (hw_bounds x).1,
      (setIntegral_mono_on (integrable_of_unit_weight hw_meas (fun x ↦ (hw_bounds x).1)
        (fun x ↦ (hw_bounds x).2)).integrableOn
        (integrableOn_const (hs := measure_ne_top μ t)) ht fun x _ ↦ (hw_bounds x).2).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_one])⟩
  · simp only [mem_ofPred_eq]
    rwa [weakDualOfWeight_indicatorConstLp μ _ _ _ MeasurableSet.univ, setIntegral_univ]

private lemma exists_density_of_mem_unitWeightDual (μ : Measure X) [IsFiniteMeasure μ] {δ : ℝ}
    {ψ : WeakDual ℝ (Lp ℝ 1 μ)} (hψK : ψ ∈ unitWeightDual μ δ) :
    ∃ w : X → ℝ, Measurable w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ (1 - δ ≤ ∫ x, w x ∂μ) ∧
      (∀ (s : Set X) (hs : MeasurableSet s),
        (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) s =
          ENNReal.ofReal (ψ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ)))) ∧
      (∀ (s : Set X) (hs : MeasurableSet s),
        ∫ x in s, w x ∂μ = ψ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ))) := by
  have hψ_b : ∀ (t : Set X) (ht : MeasurableSet t),
      0 ≤ ψ (indicatorConstLp 1 ht (measure_ne_top μ t) (1 : ℝ)) ∧
      ψ (indicatorConstLp 1 ht (measure_ne_top μ t) (1 : ℝ)) ≤ μ.real t := fun t ht ↦ by
    have h := hψK.1.2; simp only [Set.mem_iInter, mem_ofPred_eq] at h; exact h t ht
  let ν : Measure X := measureOfWeakDual μ ψ fun t ht ↦ (hψ_b t ht).1
  have hν_apply : ∀ (s : Set X) (hs : MeasurableSet s),
      ν s = ENNReal.ofReal (ψ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ))) :=
    fun s hs ↦ Measure.ofMeasurable_apply s hs
  have hν_le : ν ≤ μ := Measure.le_iff.mpr fun s hs ↦
    (hν_apply s hs).trans_le <| (ENNReal.ofReal_le_ofReal (hψ_b s hs).2).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top μ s))
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν_le
  let w : X → ℝ := fun x ↦ min 1 (ν.rnDeriv μ x).toReal
  have hw_meas : Measurable w :=
    measurable_const.min (Measure.measurable_rnDeriv ν μ).ennreal_toReal
  have hw_bounds : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := fun x ↦
    ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩
  have hw_eq : ∀ (s : Set X) (hs : MeasurableSet s),
      (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) s =
        ENNReal.ofReal (ψ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ))) := fun s hs ↦ by
    have hae : (fun x ↦ ENNReal.ofReal (w x)) =ᵐ[μ] ν.rnDeriv μ :=
      (Measure.rnDeriv_le_one_of_le hν_le).mono fun x hx ↦ by
        simp only [w, min_eq_right (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx),
          ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hx)]
    rw [withDensity_congr_ae hae,
      Measure.withDensity_rnDeriv_eq ν μ (Measure.absolutelyContinuous_of_le hν_le), hν_apply s hs]
  have hw_setInt : ∀ (s : Set X) (hs : MeasurableSet s),
      ∫ x in s, w x ∂μ = ψ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ)) := fun s hs ↦ by
    have h1 := hw_eq s hs; rw [withDensity_apply _ hs] at h1
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (hw_bounds x).1)
      hw_meas.aestronglyMeasurable, h1, ENNReal.toReal_ofReal (hψ_b s hs).1]
  exact ⟨w, hw_meas, hw_bounds,
    by rw [← setIntegral_univ, hw_setInt Set.univ MeasurableSet.univ]; exact hψK.2,
    hw_eq, hw_setInt⟩

private lemma exists_measurable_superlevel_ae_eq {μ : Measure X} {g : X → ℝ≥0∞}
    (hg : AEMeasurable g μ) : ∃ s : Set X, MeasurableSet s ∧ {y | (1 : ℝ≥0∞) < g y} =ᵐ[μ] s := by
  obtain ⟨t, _, htm, hae⟩ := (hg.nullMeasurable measurableSet_Ioi).exists_measurable_subset_ae_eq
  exact ⟨t, htm, hae.symm⟩

private lemma nikishin_finite_zero_mem_closure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure X} [IsProbabilityMeasure μ] {T : H → X → ℝ≥0∞}
    (hmeas : ∀ f, AEMeasurable (T f) μ) (hadd : ∀ f g x, T (f + g) x ≤ T f x + T g x)
    (hsmul : ∀ (c : ℝ) (f : H) x, T (c • f) x = ENNReal.ofReal |c| * T f x)
    {δ Cε : ℝ} (hδ0 : 0 < δ) (hCε : 0 < Cε)
    (hcont_δ : ∀ f : H, μ {x | ENNReal.ofReal (Cε * ‖f‖) < T f x} ≤ ENNReal.ofReal (δ / 8))
    {N : ℕ} (f : Fin N → H) {sm : Fin N → Set X}
    (hsm_meas : ∀ j, MeasurableSet (sm j))
    (hsm_ae : ∀ j, {y | (1 : ℝ≥0∞) < T (f j) y} =ᵐ[μ] sm j) :
    let C := Cε * Real.sqrt (8 / δ)
    (0 : Fin N → ℝ) ∈ closure {v : Fin N → ℝ |
      ∃ w : X → ℝ, Measurable w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ (1 - δ ≤ ∫ x, w x ∂μ) ∧
        ∀ j : Fin N, (∫ x in sm j, w x ∂μ) - C ^ 2 * ‖f j‖ ^ 2 ≤ v j} := by
  classical
  intro C
  let φ : (X → ℝ) → (Fin N → ℝ) := fun w j ↦ (∫ x in sm j, w x ∂μ) - C ^ 2 * ‖f j‖ ^ 2
  let A : Set (Fin N → ℝ) := {v | ∃ w : X → ℝ, Measurable w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
    (1 - δ ≤ ∫ x, w x ∂μ) ∧ ∀ j, φ w j ≤ v j}
  by_contra hnot
  have hA_convex : Convex ℝ A := by
    rintro v₁ ⟨w₁, hm₁, hb₁, hi₁, hv₁⟩ v₂ ⟨w₂, hm₂, hb₂, hi₂, hv₂⟩ a b ha hb hab
    have hint1 : Integrable w₁ μ :=
      integrable_of_unit_weight hm₁ (fun x ↦ (hb₁ x).1) (fun x ↦ (hb₁ x).2)
    have hint2 : Integrable w₂ μ :=
      integrable_of_unit_weight hm₂ (fun x ↦ (hb₂ x).1) (fun x ↦ (hb₂ x).2)
    refine ⟨fun x ↦ a * w₁ x + b * w₂ x, (hm₁.const_mul a).add (hm₂.const_mul b), fun x ↦
      ⟨add_nonneg (mul_nonneg ha (hb₁ x).1) (mul_nonneg hb (hb₂ x).1), by
        nlinarith [(hb₁ x).2, (hb₂ x).2]⟩,
      by rw [integral_add (hint1.const_mul a) (hint2.const_mul b),
          integral_const_mul, integral_const_mul]; nlinarith, fun j ↦ ?_⟩
    dsimp [φ]; rw [integral_add (hint1.integrableOn.const_mul a) (hint2.integrableOn.const_mul b),
      integral_const_mul, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left (hv₁ j) ha; have h2 := mul_le_mul_of_nonneg_left (hv₂ j) hb
    dsimp [φ] at h1 h2; linarith [show (a + b) * (C ^ 2 * ‖f j‖ ^ 2) = C ^ 2 * ‖f j‖ ^ 2 by
      rw [hab, one_mul]]
  obtain ⟨L, u, hLu, hL0⟩ :=
    geometric_hahn_banach_closed_point hA_convex.closure isClosed_closure hnot
  rw [map_zero] at hL0
  let α : Fin N → ℝ := fun j ↦ -L (Pi.single j 1)
  have hL_eq : ∀ v : Fin N → ℝ, L v = -∑ j : Fin N, α j * v j := fun v ↦ by
    have hv : v = ∑ j : Fin N, v j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [map_smul, smul_eq_mul, α]; ring
  have hα_nonneg : ∀ j : Fin N, 0 ≤ α j := fun j ↦ by
    by_contra hneg; push Not at hneg
    set v₀ : Fin N → ℝ := φ (fun _ ↦ 1); set t : ℝ := max 0 ((u - L v₀ + 1) / (-α j))
    have ht0 : 0 ≤ t := le_max_left _ _
    have hlt : L (v₀ + t • Pi.single j (1 : ℝ)) < u := hLu _ <| subset_closure
      ⟨fun _ ↦ 1, measurable_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
        by rw [integral_const, probReal_univ, smul_eq_mul, mul_one]; linarith, fun k ↦ by
          by_cases hk : k = j; · subst hk; simp [v₀, ht0]
          · simp [v₀, hk]⟩
    rw [map_add, map_smul, smul_eq_mul, show L (Pi.single j 1) = -α j by simp [α]] at hlt
    have h2 : u - L v₀ + 1 ≤ t * (-α j) := by
      calc u - L v₀ + 1 = ((u - L v₀ + 1) / (-α j)) * (-α j) :=
            (div_mul_cancel₀ _ (by linarith : -α j ≠ 0)).symm
        _ ≤ t * (-α j) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    linarith
  set S : ℝ := ∑ j : Fin N, α j * ‖f j‖ ^ 2
  set E_bad_m : Set X :=
    {x | C ^ 2 * S < ∑ j : Fin N, α j * Set.indicator (sm j) (fun _ ↦ (1 : ℝ)) x}
  have hEm_meas : MeasurableSet E_bad_m := measurableSet_lt measurable_const
    (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_const.indicator (hsm_meas j)).const_mul _)
  have hEm_ae : E_bad_m =ᵐ[μ]
      {x | C ^ 2 * S < ∑ j : Fin N, α j * (if 1 < T (f j) x then 1 else 0)} := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hsm_ae j).mono fun x hx ↦ hx.symm] with x hx
    have hsum_eq : ∑ j : Fin N, α j * Set.indicator (sm j) (fun _ ↦ (1 : ℝ)) x =
        ∑ j : Fin N, α j * (if 1 < T (f j) x then 1 else 0) :=
      Finset.sum_congr rfl fun j _ ↦ congrArg (α j * ·) <| by
        by_cases hxj : x ∈ sm j
        · rw [Set.indicator_of_mem hxj]; exact (ite_eq_left ((hx j).mp hxj)).symm
        · rw [Set.indicator_of_notMem hxj]; exact (ite_eq_right (fun h ↦ hxj ((hx j).mpr h))).symm
    simp only [E_bad_m, mem_ofPred_eq, hsum_eq]
  have hEm_real : μ.real E_bad_m ≤ δ := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hδ0.le <| (measure_congr hEm_ae).trans_le
      (nikishin_finite_bernoulli_rademacher hmeas hadd hsmul hδ0 hCε hcont_δ f α hα_nonneg)
  let w_good : X → ℝ := E_bad_mᶜ.indicator (fun _ ↦ 1)
  have hpos : 0 < ∑ j : Fin N, α j * φ w_good j := by
    have hlt : L (φ w_good) < u := hLu _ (subset_closure ⟨w_good,
      measurable_const.indicator hEm_meas.compl,
      fun x ↦ by by_cases hx : x ∈ E_bad_mᶜ <;> simp [w_good, hx],
      by rw [integral_indicator hEm_meas.compl, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_compl hEm_meas, probReal_univ]; linarith, fun _ ↦ le_rfl⟩)
    rw [hL_eq] at hlt; linarith
  have hint_term : ∀ j : Fin N,
      Integrable (fun x ↦ α j * (w_good x * Set.indicator (sm j) (fun _ ↦ (1 : ℝ)) x)) μ :=
    fun j ↦ Integrable.of_bound
      ((((measurable_const.indicator hEm_meas.compl).mul
        (measurable_const.indicator (hsm_meas j))).const_mul _).aestronglyMeasurable) (α j)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hα_nonneg j)]
        have hw1 : |w_good x| ≤ 1 := by by_cases hx : x ∈ E_bad_mᶜ <;> simp [w_good, hx]
        have hs1 : |Set.indicator (sm j) (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
          by_cases hx : x ∈ sm j <;> simp [hx]
        exact mul_le_of_le_one_right (hα_nonneg j)
          ((mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)).trans (by linarith)))
  have hint_lhs : Integrable
      (fun x ↦ w_good x * ∑ j : Fin N, α j * Set.indicator (sm j) (fun _ ↦ (1 : ℝ)) x) μ := by
    simpa only [Finset.mul_sum, mul_left_comm] using
      integrable_finsetSum Finset.univ fun j _ ↦ hint_term j
  have hsum_int : ∑ j : Fin N, α j * (∫ x in sm j, w_good x ∂μ) =
      ∫ x, w_good x * (∑ j : Fin N, α j * Set.indicator (sm j) (fun _ ↦ (1 : ℝ)) x) ∂μ := by
    have h1 : ∑ j : Fin N, α j * (∫ x in sm j, w_good x ∂μ) =
        ∑ j : Fin N, ∫ x, α j * (w_good x * Set.indicator (sm j) (fun _ ↦ (1 : ℝ)) x) ∂μ :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← integral_indicator (hsm_meas j), ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hxj : x ∈ sm j <;> simp [hxj])
    rw [h1, ← integral_finsetSum Finset.univ fun j _ ↦ hint_term j]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [Finset.mul_sum, mul_left_comm])
  have hle0 : ∑ j : Fin N, α j * φ w_good j ≤ 0 :=
    calc ∑ j : Fin N, α j * φ w_good j
        = (∫ x, w_good x * (∑ j : Fin N, α j * Set.indicator (sm j) (fun _ ↦ (1 : ℝ)) x) ∂μ) -
            C ^ 2 * S := by
          simp_rw [φ, mul_sub, Finset.sum_sub_distrib, hsum_int, S, Finset.mul_sum, mul_left_comm]
      _ ≤ (∫ _x, (C ^ 2 * S) ∂μ) - C ^ 2 * S :=
          sub_le_sub_right (integral_mono hint_lhs (integrable_const _) fun x ↦ by
            by_cases hx : x ∈ E_bad_m
            · dsimp only [w_good]; rw [Set.indicator_of_notMem (not_not.mpr hx), zero_mul]
              exact mul_nonneg (sq_nonneg _)
                (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hα_nonneg j) (sq_nonneg _))
            · dsimp only [w_good]; rw [Set.indicator_of_mem hx, one_mul]; exact not_lt.mp hx) _
      _ = 0 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  linarith

private lemma nikishin_finite_minimax_weight {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure X} [IsProbabilityMeasure μ] {T : H → X → ℝ≥0∞}
    (hmeas : ∀ f, AEMeasurable (T f) μ) (hadd : ∀ f g x, T (f + g) x ≤ T f x + T g x)
    (hsmul : ∀ (c : ℝ) (f : H) x, T (c • f) x = ENNReal.ofReal |c| * T f x)
    {δ Cε : ℝ} (hδ0 : 0 < δ) (hCε : 0 < Cε)
    (hcont_δ : ∀ f : H, μ {x | ENNReal.ofReal (Cε * ‖f‖) < T f x} ≤ ENNReal.ofReal (δ / 8))
    {N : ℕ} (f : Fin N → H) :
    let C := Cε * Real.sqrt (8 / δ)
    ∃ w : X → ℝ, Measurable w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ (1 - δ ≤ ∫ x, w x ∂μ) ∧
      ∀ j : Fin N, ∫ x in {y | (1 : ℝ≥0∞) < T (f j) y}, w x ∂μ ≤ C ^ 2 * ‖f j‖ ^ 2 := by
  classical
  intro C
  choose sm hsm_meas hsm_ae using fun j : Fin N ↦ exists_measurable_superlevel_ae_eq (hmeas (f j))
  have h0_mem := nikishin_finite_zero_mem_closure hmeas hadd hsmul hδ0 hCε hcont_δ f hsm_meas hsm_ae
  choose wn hwn_meas hwn_bounds hwn_int hwn_le using fun n : ℕ ↦ show ∃ w : X → ℝ,
      Measurable w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ (1 - δ ≤ ∫ x, w x ∂μ) ∧
      ∀ j : Fin N, (∫ x in sm j, w x ∂μ) - C ^ 2 * ‖f j‖ ^ 2 ≤ ((n : ℝ) + 1)⁻¹ by
    obtain ⟨v, ⟨w, hwm, hwb, hwi, hvw⟩, hvdist⟩ :=
      Metric.mem_closure_iff.mp h0_mem ((n : ℝ) + 1)⁻¹ (inv_pos.mpr (by positivity))
    refine ⟨w, hwm, hwb, hwi, fun j ↦ (hvw j).trans ?_⟩
    rw [dist_zero_left] at hvdist
    exact (le_abs_self (v j)).trans ((norm_le_pi_norm v j).trans hvdist.le)
  let Fn : ℕ → Set (WeakDual ℝ (Lp ℝ 1 μ)) := fun n ↦
    ⋂ j : Fin N, {ψ | ψ (indicatorConstLp 1 (hsm_meas j) (measure_ne_top μ (sm j)) (1 : ℝ)) ≤
      C ^ 2 * ‖f j‖ ^ 2 + ((n : ℝ) + 1)⁻¹}
  have hnot_disj : ¬ Disjoint (unitWeightDual μ δ) (⋂ n : ℕ, Fn n) := fun hdisj ↦ by
    obtain ⟨u, hu⟩ := (isCompact_unitWeightDual μ δ).elim_finite_subfamily_closed Fn
      (fun n ↦ isClosed_iInter fun j ↦ isClosed_le (WeakBilin.eval_continuous _ _) continuous_const)
      hdisj
    set M : ℕ := u.sup id
    refine Set.disjoint_left.mp hu
      (weakDualOfWeight_mem_unitWeightDual μ (hwn_meas M) (hwn_bounds M) (hwn_int M)) ?_
    simp only [Set.mem_iInter, Fn, mem_ofPred_eq]; intro n hn j
    rw [weakDualOfWeight_indicatorConstLp μ _ _ _ (hsm_meas j)]
    have hinv : ((M : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ := by gcongr; exact Finset.le_sup (f := id) hn
    linarith [hwn_le M j]
  rcases Set.not_disjoint_iff.mp hnot_disj with ⟨ψ, hψK, hψF⟩
  obtain ⟨w, hw_meas, hw_bounds, hw_int, _, hw_setInt⟩ :=
    exists_density_of_mem_unitWeightDual μ hψK
  refine ⟨w, hw_meas, hw_bounds, hw_int, fun j ↦ ?_⟩
  rw [setIntegral_congr_set (hsm_ae j), hw_setInt (sm j) (hsm_meas j)]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hj_le : ψ (indicatorConstLp 1 (hsm_meas j) (measure_ne_top μ (sm j)) (1 : ℝ)) ≤
      C ^ 2 * ‖f j‖ ^ 2 + ((n : ℝ) + 1)⁻¹ := Set.mem_iInter.mp (Set.mem_iInter.mp hψF n) j
  rw [one_div] at hn; linarith

private lemma eLorentzNorm_two_top_le_of_mul_meas_lt_le {μ : Measure X} {g : X → ℝ≥0∞} {M : ℝ}
    (hM : 0 ≤ M) (hweak : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ 2) * μ {x | ENNReal.ofReal t < g x} ≤ ENNReal.ofReal (M ^ 2)) :
    eLorentzNorm g 2 ∞ μ ≤ ENNReal.ofReal M := by
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt g (by norm_num) (by norm_num)]
  refine iSup₂_le fun t ht ↦ ?_; rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos ht, ENNReal.ofReal_rpow_of_nonneg hM (by norm_num),
    Real.rpow_two, Real.rpow_two]
  exact hweak t ht

end MinimaxHelpers

section NikishinMain

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- **Fixed-Tolerance Nikishin Factorization Weight (Nikishin Step B).**
Let `H` be a real inner product space (including complex Hilbert spaces via real restriction of
scalars), `(X, μ)` a finite measure space, and `T : H → X → ℝ≥0∞` a `μ`-a.e. measurable,
subadditive, absolutely homogeneous operator continuous in measure at `0`. For every `δ > 0`,
there exist measurable `w : X → ℝ` (`0 ≤ w ≤ 1`), `∫ w dμ ≥ (1 - δ) μ(X)`, and `C > 0` with
`t² · (w dμ){t < T f} ≤ C² ‖f‖²` for all `f : H`, `t > 0`. -/
theorem exists_nikishin_weight_of_pos {T : H → X → ℝ≥0∞}
    (hmeas : ∀ f, AEMeasurable (T f) μ)
    (hadd : ∀ f g x, T (f + g) x ≤ T f x + T g x)
    (hsmul : ∀ (c : ℝ) (f : H) x, T (c • f) x = ENNReal.ofReal |c| * T f x)
    (hcont : ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ f : H, μ {x | ENNReal.ofReal (C * ‖f‖) < T f x} ≤ ε)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ (w : X → ℝ) (C : ℝ), Measurable w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ 0 < C ∧
      (1 - δ) * (μ Set.univ).toReal ≤ ∫ x, w x ∂μ ∧
      ∀ (f : H) (t : ℝ), 0 < t →
        ENNReal.ofReal (t ^ 2) *
          (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) {x | ENNReal.ofReal t < T f x} ≤
            ENNReal.ofReal (C ^ 2 * ‖f‖ ^ 2) := by
  classical
  by_cases hμ0 : μ = 0
  · subst hμ0; exact ⟨fun _ ↦ 1, 1, measurable_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩, one_pos,
      by simp, fun _ _ _ ↦ by simp⟩
  have hμ_pos : 0 < μ Set.univ := Measure.measure_univ_pos.mpr hμ0
  have hμ_top : μ Set.univ ≠ ∞ := measure_ne_top μ Set.univ
  have hμ_real_pos : 0 < (μ Set.univ).toReal := ENNReal.toReal_pos hμ_pos.ne' hμ_top
  set ν : Measure X := (μ Set.univ)⁻¹ • μ
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel hμ_pos.ne' hμ_top⟩
  have hmeas_ν : ∀ f, AEMeasurable (T f) ν := fun f ↦ (hmeas f).smul_measure _
  obtain ⟨Cε, hCε, hcont_μ⟩ := hcont (μ Set.univ * ENNReal.ofReal (δ / 8))
    (ENNReal.mul_pos hμ_pos.ne' (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  have hcont_ν : ∀ f : H, ν {x | ENNReal.ofReal (Cε * ‖f‖) < T f x} ≤ ENNReal.ofReal (δ / 8) :=
    fun f ↦ by
      simp only [ν, smul_apply, smul_eq_mul]
      exact (mul_le_mul_right (hcont_μ f) _).trans_eq <| by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hμ_pos.ne' hμ_top, one_mul]
  set C₁ : ℝ := Cε * Real.sqrt (8 / δ)
  choose rep hrep_meas hrep_ae using fun f : H ↦ exists_measurable_superlevel_ae_eq (hmeas_ν f)
  let Ef : H → Set (WeakDual ℝ (Lp ℝ 1 ν)) := fun f ↦
    {ψ | ψ (indicatorConstLp 1 (hrep_meas f) (measure_ne_top ν (rep f)) (1 : ℝ)) ≤ C₁ ^ 2 * ‖f‖ ^ 2}
  have hnot_disj : ¬ Disjoint (unitWeightDual ν δ) (⋂ f : H, Ef f) := fun hdisj ↦ by
    obtain ⟨u, hu⟩ := (isCompact_unitWeightDual ν δ).elim_finite_subfamily_closed Ef
      (fun f ↦ isClosed_le (WeakBilin.eval_continuous _ _) continuous_const) hdisj
    let e : Fin u.card ≃ u := (Fintype.equivFinOfCardEq (Fintype.card_coe u)).symm
    obtain ⟨w, hw_meas, hw_bounds, hw_int, hw_fin⟩ :=
      nikishin_finite_minimax_weight hmeas_ν hadd hsmul hδ0 hCε hcont_ν (fun j ↦ (e j).1)
    refine Set.disjoint_left.mp hu
      (weakDualOfWeight_mem_unitWeightDual ν hw_meas hw_bounds hw_int) ?_
    simp only [Set.mem_iInter, Ef, mem_ofPred_eq]; intro f hf
    rw [weakDualOfWeight_indicatorConstLp ν _ _ _ (hrep_meas f),
      setIntegral_congr_set (hrep_ae f).symm]
    simpa only [Equiv.apply_symm_apply] using hw_fin (e.symm ⟨f, hf⟩)
  rcases Set.not_disjoint_iff.mp hnot_disj with ⟨ψ, hψK, hψE⟩
  obtain ⟨w, hw_meas, hw_bounds, hν_int, hw_eq, _⟩ := exists_density_of_mem_unitWeightDual ν hψK
  set C : ℝ := C₁ * Real.sqrt (μ Set.univ).toReal
  refine ⟨w, C, hw_meas, hw_bounds,
    mul_pos (mul_pos hCε (Real.sqrt_pos.mpr (by positivity))) (Real.sqrt_pos.mpr hμ_real_pos),
    ?_, fun f t ht ↦ ?_⟩
  · have hscale_int : ∫ x, w x ∂ν = (μ Set.univ).toReal⁻¹ * ∫ x, w x ∂μ := by
      simp only [ν, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rw [hscale_int, inv_mul_eq_div, le_div_iff₀ hμ_real_pos] at hν_int; exact hν_int
  · set g : H := t⁻¹ • f
    have hset_eq : {x | ENNReal.ofReal t < T f x} = {x | (1 : ℝ≥0∞) < T g x} := by
      ext x; simp only [mem_ofPred_eq, g, hsmul, abs_of_pos (inv_pos.mpr ht)]
      rw [ENNReal.ofReal_inv_of_pos ht]
      refine ⟨fun h ↦ (ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht).ne'
        ENNReal.ofReal_ne_top).symm.trans_lt (ENNReal.mul_lt_mul_right
          (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht).ne') h), fun h ↦ ?_⟩
      have h' := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top h
      rwa [mul_one, ← mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top, one_mul] at h'
    have hν_with : (ν.withDensity (fun x ↦ ENNReal.ofReal (w x))) {x | (1 : ℝ≥0∞) < T g x} ≤
        ENNReal.ofReal (C₁ ^ 2 * ‖g‖ ^ 2) := by
      rw [measure_congr ((hrep_ae g).filter_mono (withDensity_absolutelyContinuous ν _).ae_le),
        hw_eq (rep g) (hrep_meas g)]
      exact ENNReal.ofReal_le_ofReal (Set.mem_iInter.mp hψE g)
    have hμ_with :
        (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) {x | (1 : ℝ≥0∞) < T g x} =
          μ Set.univ * (ν.withDensity (fun x ↦ ENNReal.ofReal (w x))) {x | (1 : ℝ≥0∞) < T g x} := by
      conv_lhs => rw [show μ = μ Set.univ • ν by
        simp only [ν, smul_smul, ENNReal.mul_inv_cancel hμ_pos.ne' hμ_top, one_smul],
        withDensity_smul_measure]
      simp [smul_apply, smul_eq_mul]
    rw [hset_eq, hμ_with]
    calc ENNReal.ofReal (t ^ 2) *
            (μ Set.univ * (ν.withDensity (fun x ↦ ENNReal.ofReal (w x))) {x | (1 : ℝ≥0∞) < T g x})
        ≤ ENNReal.ofReal (t ^ 2) * (μ Set.univ * ENNReal.ofReal (C₁ ^ 2 * ‖g‖ ^ 2)) :=
          mul_le_mul_right (mul_le_mul_right hν_with _) _
      _ = ENNReal.ofReal (t ^ 2 * ((μ Set.univ).toReal * (C₁ ^ 2 * ‖g‖ ^ 2))) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hμ_top]
          rw [← ENNReal.ofReal_mul hμ_real_pos.le, ← ENNReal.ofReal_mul (sq_nonneg t)]
      _ = ENNReal.ofReal (C ^ 2 * ‖f‖ ^ 2) := by
          congr 1; rw [show ‖g‖ ^ 2 = ‖f‖ ^ 2 / t ^ 2 by
            rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le, mul_pow, inv_pow,
              inv_mul_eq_div], show C ^ 2 = C₁ ^ 2 * (μ Set.univ).toReal by
            dsimp [C]; rw [mul_pow, Real.sq_sqrt hμ_real_pos.le]]; field_simp [ht.ne']

/-- **Nikishin's Factorization Theorem on Hilbert Spaces (`p = 2` Weak-`L²`).**
Let `H` be a real inner product space (covering real and complex Hilbert spaces via real
restriction of scalars), `(X, μ)` a finite measure space, and `T : H → X → ℝ≥0∞` a `μ`-a.e.
measurable, subadditive, absolutely homogeneous operator continuous in measure at `0`. Then there
exist a measurable weight `w : X → ℝ` with `0 ≤ w x ≤ 1`, `∀ᵐ x ∂μ, 0 < w x`, and `C > 0` such that
`t² · (w dμ){t < T f} ≤ C² ‖f‖²` for all `f : H`, `t > 0`, and equivalently
`eLorentzNorm (T f) 2 ∞ (μ.withDensity (ofReal ∘ w)) ≤ ofReal C * ‖f‖ₑ`. -/
theorem exists_nikishin_weight {T : H → X → ℝ≥0∞}
    (hmeas : ∀ f, AEMeasurable (T f) μ) (hadd : ∀ f g x, T (f + g) x ≤ T f x + T g x)
    (hsmul : ∀ (c : ℝ) (f : H) x, T (c • f) x = ENNReal.ofReal |c| * T f x)
    (hcont : ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ f : H, μ {x | ENNReal.ofReal (C * ‖f‖) < T f x} ≤ ε) :
    ∃ (w : X → ℝ) (C : ℝ), Measurable w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      (∀ᵐ x ∂μ, 0 < w x) ∧ 0 < C ∧
      (∀ (f : H) (t : ℝ), 0 < t →
        ENNReal.ofReal (t ^ 2) *
          (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) {x | ENNReal.ofReal t < T f x} ≤
            ENNReal.ofReal (C ^ 2 * ‖f‖ ^ 2)) ∧
      (∀ f : H, eLorentzNorm (T f) 2 ∞ (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) ≤
        ENNReal.ofReal C * ‖f‖ₑ) := by
  choose wk Ck hwk_meas hwk_bounds hCk_pos hwk_int hwk_weak using fun k : ℕ ↦
    exists_nikishin_weight_of_pos hmeas hadd hsmul hcont
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(k + 1 : ℤ)))
  let a : ℕ → ℝ := fun k ↦ ((2 : ℝ) ^ (k + 1))⁻¹ * (Ck k ^ 2 + 1)⁻¹
  have ha_pos : ∀ k, 0 < a k := fun k ↦ mul_pos (by positivity) (inv_pos.mpr (by positivity))
  have ha_le : ∀ k, a k ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := fun k ↦
    mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by nlinarith))
  have hgeom_sum : HasSum (fun k : ℕ ↦ ((2 : ℝ) ^ (k + 1))⁻¹) 1 :=
    (hasSum_geometric_two' (1 : ℝ)).congr_fun fun k ↦ by
      rw [div_eq_mul_inv, pow_succ', mul_inv, one_div]
  let w : X → ℝ := fun x ↦ ∑' k : ℕ, a k * wk k x
  have hw_summable : ∀ x, Summable (fun k : ℕ ↦ a k * wk k x) := fun x ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (ha_pos k).le (hwk_bounds k x).1)
      (fun k ↦ (mul_le_of_le_one_right (ha_pos k).le (hwk_bounds k x).2).trans (ha_le k))
      hgeom_sum.summable
  have hw_meas : Measurable w := measurable_of_tendsto_metrizable
    (fun n ↦ Finset.measurable_sum (Finset.range n) fun k _ ↦ (hwk_meas k).const_mul (a k))
    (tendsto_pi_nhds.mpr fun x ↦ (hw_summable x).hasSum.tendsto_sum_nat)
  have hw_bounds : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := fun x ↦
    ⟨tsum_nonneg fun k ↦ mul_nonneg (ha_pos k).le (hwk_bounds k x).1,
     (Summable.tsum_le_tsum (fun k ↦
       (mul_le_of_le_one_right (ha_pos k).le (hwk_bounds k x).2).trans (ha_le k))
       (hw_summable x) hgeom_sum.summable).trans_eq hgeom_sum.tsum_eq⟩
  have hw_pos_ae : ∀ᵐ x ∂μ, 0 < w x := by
    have hzero_sub : ∀ k : ℕ, {x | ¬ 0 < w x} ⊆ {x | wk k x = 0} := fun k x hx ↦ by
      simp only [mem_ofPred_eq, not_lt] at hx ⊢
      have hle : a k * wk k x ≤ 0 := (Summable.le_tsum (hw_summable x) k fun j _ ↦
        mul_nonneg (ha_pos j).le (hwk_bounds j x).1).trans hx
      exact (mul_eq_zero.mp <| le_antisymm hle
        (mul_nonneg (ha_pos k).le (hwk_bounds k x).1)).resolve_left (ha_pos k).ne'
    have hmeas_zero_k : ∀ k : ℕ,
        μ.real {x | wk k x = 0} ≤ ((2 : ℝ)⁻¹) ^ (k + 1) * (μ Set.univ).toReal := fun k ↦ by
      set Zk : Set X := {x | wk k x = 0}
      have hZk_meas : MeasurableSet Zk := measurableSet_eq_fun (hwk_meas k) measurable_const
      have hwk_int_le : ∫ x, wk k x ∂μ ≤ μ.real Zkᶜ :=
        (integral_mono (integrable_of_unit_weight (hwk_meas k) (fun x ↦ (hwk_bounds k x).1)
          (fun x ↦ (hwk_bounds k x).2)) ((integrable_const 1).indicator hZk_meas.compl) fun x ↦ by
            by_cases hx : x ∈ Zk
            · simp only [Zk, mem_ofPred_eq] at hx
              rw [hx, Set.indicator_of_notMem (not_not.mpr hx)]
            · rw [Set.indicator_of_mem hx]; exact (hwk_bounds k x).2).trans_eq <| by
          rw [integral_indicator hZk_meas.compl, setIntegral_const, smul_eq_mul, mul_one]
      have hpow : (2 : ℝ) ^ (-(k + 1 : ℤ)) = ((2 : ℝ)⁻¹) ^ (k + 1) := by
        rw [zpow_neg, inv_pow]; norm_cast
      have hcompl : μ.real Zkᶜ = (μ Set.univ).toReal - μ.real Zk := by
        rw [measureReal_compl hZk_meas, measureReal_def]
      linarith [hpow ▸ hwk_int k]
    have hreal0 : μ.real {x | ¬ 0 < w x} = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
      rw [zero_add]
      have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1) * (μ Set.univ).toReal)
          atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
          (by norm_num)).comp (tendsto_add_atTop_nat 1)).mul_const (μ Set.univ).toReal
      obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
      exact ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hzero_sub k))).trans
        (hmeas_zero_k k)).trans hk.le
    rw [measureReal_def] at hreal0
    exact ae_iff.mpr (((ENNReal.toReal_eq_zero_iff _).mp hreal0).resolve_right (measure_ne_top μ _))
  have hweak_bound : ∀ (f : H) (t : ℝ), 0 < t →
      ENNReal.ofReal (t ^ 2) *
        (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) {x | ENNReal.ofReal t < T f x} ≤
          ENNReal.ofReal ((1 : ℝ) ^ 2 * ‖f‖ ^ 2) := fun f t ht ↦ by
    have hset_null : NullMeasurableSet {x | ENNReal.ofReal t < T f x} μ :=
      (hmeas f).nullMeasurable measurableSet_Ioi
    have htsum_eq : (fun x ↦ ENNReal.ofReal (w x)) =
        fun x ↦ ∑' k : ℕ, ENNReal.ofReal (a k) * ENNReal.ofReal (wk k x) := funext fun x ↦ by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (ha_pos k).le (hwk_bounds k x).1)
        (hw_summable x)]
      congr 1; ext k; exact ENNReal.ofReal_mul (ha_pos k).le
    rw [withDensity_apply₀ _ hset_null, htsum_eq,
      lintegral_tsum (fun k ↦ ((hwk_meas k).ennreal_ofReal.const_mul _).aemeasurable),
      ← ENNReal.tsum_mul_left]
    calc ∑' k : ℕ, ENNReal.ofReal (t ^ 2) *
            ∫⁻ x in {x | ENNReal.ofReal t < T f x},
              ENNReal.ofReal (a k) * ENNReal.ofReal (wk k x) ∂μ
        = ∑' k : ℕ, ENNReal.ofReal (a k) * (ENNReal.ofReal (t ^ 2) *
            (μ.withDensity (fun x ↦ ENNReal.ofReal (wk k x))) {x | ENNReal.ofReal t < T f x}) := by
          congr 1; ext k
          rw [lintegral_const_mul _ (hwk_meas k).ennreal_ofReal, withDensity_apply₀ _ hset_null]
          ring
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (a k) * ENNReal.ofReal (Ck k ^ 2 * ‖f‖ ^ 2) :=
          tsum_le_tsum (fun k ↦ mul_le_mul_right (hwk_weak k f t ht) _)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1))⁻¹ * ‖f‖ ^ 2) :=
          tsum_le_tsum (fun k ↦ by
            rw [← ENNReal.ofReal_mul (ha_pos k).le]; refine ENNReal.ofReal_le_ofReal ?_
            have hfrac : Ck k ^ 2 / (Ck k ^ 2 + 1) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by linarith)
            have heq : a k * (Ck k ^ 2 * ‖f‖ ^ 2) =
                ((2 : ℝ) ^ (k + 1))⁻¹ * (Ck k ^ 2 / (Ck k ^ 2 + 1)) * ‖f‖ ^ 2 := by
              dsimp [a]; ring
            rw [heq]; exact mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right (by positivity) hfrac) (sq_nonneg _))
      _ = ENNReal.ofReal ((1 : ℝ) ^ 2 * ‖f‖ ^ 2) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (hgeom_sum.summable.mul_right (‖f‖ ^ 2)), tsum_mul_right, hgeom_sum.tsum_eq, one_pow]
  refine ⟨w, 1, hw_meas, hw_bounds, hw_pos_ae, one_pos, hweak_bound, fun f ↦ ?_⟩
  rw [ENNReal.ofReal_one, one_mul, ← ofReal_norm f]
  exact eLorentzNorm_two_top_le_of_mul_meas_lt_le (norm_nonneg f) fun t ht ↦ by
    simpa [one_pow, one_mul] using hweak_bound f t ht

/-- **Combined Banach–Nikishin Factorization Theorem for Countable Suprema.**
Let `H` be a real Hilbert space (or complex Hilbert space via real restriction of scalars),
`(X, μ)` a finite measure space, and `(T k)_{k : ℕ}` a countable family of `μ`-a.e. measurable,
subadditive, absolutely homogeneous, `L²(μ)`-bounded operators `H → X → ℝ≥0∞`. If
`T* f x = ⨆ k, T k f x` is finite `μ`-a.e. for every `f : H`, then there exist a measurable density
`0 ≤ w ≤ 1` with `∀ᵐ x ∂μ, 0 < w x` and `C > 0` such that `T*` maps `H` boundedly into weak
`L^{2,∞}(w dμ)`. -/
theorem exists_nikishin_weight_iSup_of_lintegral_rpow_two_le [CompleteSpace H]
    {T : ℕ → H → X → ℝ≥0∞} (hmeas : ∀ k f, AEMeasurable (T k f) μ)
    (hadd : ∀ k f g x, T k (f + g) x ≤ T k f x + T k g x)
    (hsmul : ∀ k (c : ℝ) (f : H) x, T k (c • f) x = ENNReal.ofReal |c| * T k f x)
    (hl2 : ∀ k, ∃ Ck : ℝ, 0 ≤ Ck ∧
      ∀ f : H, ∫⁻ x, (T k f x) ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (Ck ^ 2 * ‖f‖ ^ 2))
    (hfin : ∀ f : H, ∀ᵐ x ∂μ, (⨆ k, T k f x) < ∞) :
    ∃ (w : X → ℝ) (C : ℝ), Measurable w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      (∀ᵐ x ∂μ, 0 < w x) ∧ 0 < C ∧
      (∀ (f : H) (t : ℝ), 0 < t →
        ENNReal.ofReal (t ^ 2) *
          (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) {x | ENNReal.ofReal t < ⨆ k, T k f x} ≤
            ENNReal.ofReal (C ^ 2 * ‖f‖ ^ 2)) ∧
      (∀ f : H, eLorentzNorm (fun x ↦ ⨆ k, T k f x) 2 ∞
          (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) ≤
        ENNReal.ofReal C * ‖f‖ₑ) := by
  obtain ⟨hsup_add, hsup_smul⟩ := iSup_subadditive_homog hadd hsmul
  exact exists_nikishin_weight (fun f ↦ AEMeasurable.iSup fun k ↦ hmeas k f)
    hsup_add hsup_smul (exists_measure_lt_of_lintegral_rpow_two_le hmeas hadd hsmul hl2 hfin)

end NikishinMain

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

/-- The canonical non-weak-`L²` operator `T f x = |f| / x` on `(0, 1]` (zero outside `(0, 1]`),
witnessing non-vacuity of Nikishin's hypotheses and necessity of the weight `w`. -/
def nikishinInvOp (f : ℝ) (x : ℝ) : ℝ≥0∞ :=
  if 0 < x ∧ x ≤ 1 then ENNReal.ofReal (|f| / x) else 0

/-- **Sharpness witness (necessity of the weight in Nikishin's theorem).**
On `(0, 1]` with `μ = volume.restrict (Set.Ioc 0 1)`, `nikishinInvOp f x = |f| / x` is measurable,
subadditive, absolutely homogeneous, and continuous in measure at `0`, yet
`eLorentzNorm (nikishinInvOp 1) 2 ∞ μ = ∞`. -/
theorem nikishin_witness_inv_not_unweighted_weak_l2 :
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    (∀ f, Measurable (nikishinInvOp f)) ∧
    (∀ f g x, nikishinInvOp (f + g) x ≤ nikishinInvOp f x + nikishinInvOp g x) ∧
    (∀ (c f x : ℝ), nikishinInvOp (c • f) x = ENNReal.ofReal |c| * nikishinInvOp f x) ∧
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ f : ℝ, μ {x | ENNReal.ofReal (C * ‖f‖) < nikishinInvOp f x} ≤ ε) ∧
    eLorentzNorm (nikishinInvOp 1) 2 ∞ μ = ∞ := by
  intro μ
  refine ⟨fun f ↦ Measurable.ite measurableSet_Ioc
      ((measurable_const.div measurable_id).ennreal_ofReal) measurable_const,
    fun f g x ↦ by
      dsimp [nikishinInvOp]; split_ifs with hx
      · rw [← ENNReal.ofReal_add (div_nonneg (abs_nonneg f) hx.1.le)
          (div_nonneg (abs_nonneg g) hx.1.le), ← add_div]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (abs_add_le f g) hx.1.le)
      · simp,
    fun c f x ↦ by
      dsimp [nikishinInvOp]; split_ifs with hx
      · rw [abs_mul, mul_div_assoc, ENNReal.ofReal_mul (abs_nonneg c)]
      · simp,
    fun ε hε ↦ ?_, ?_⟩
  · by_cases hεtop : ε = ∞; · exact ⟨1, one_pos, fun _ ↦ hεtop ▸ le_top⟩
    set r : ℝ := min 1 ε.toReal
    have hr_pos : 0 < r := lt_min one_pos (ENNReal.toReal_pos hε.ne' hεtop)
    refine ⟨r⁻¹, inv_pos.mpr hr_pos, fun f ↦ ?_⟩
    by_cases hf0 : f = 0; · subst hf0; simp [nikishinInvOp]
    · have hsub : {x | ENNReal.ofReal (r⁻¹ * ‖f‖) < nikishinInvOp f x} ∩ Set.Ioc (0 : ℝ) 1 ⊆
          Set.Ioc (0 : ℝ) r := by
        rintro x ⟨hx, hx0, hx1⟩; have hmem : 0 < x ∧ x ≤ 1 := ⟨hx0, hx1⟩
        simp only [mem_ofPred_eq, nikishinInvOp, ite_eq_left hmem, Real.norm_eq_abs] at hx
        have hlt := (ENNReal.ofReal_lt_ofReal_iff (div_pos (abs_pos.mpr hf0) hx0)).mp hx
        rw [div_eq_mul_inv, mul_comm |f| x⁻¹, mul_lt_mul_iff_left₀ (abs_pos.mpr hf0),
          inv_lt_inv₀ hr_pos hx0] at hlt
        exact ⟨hx0, hlt.le⟩
      exact (by rw [Measure.restrict_apply' measurableSet_Ioc]; exact measure_mono hsub :
        μ _ ≤ volume (Set.Ioc (0 : ℝ) r)).trans <| by
          rw [Real.volume_Ioc, sub_zero]
          exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq (ENNReal.ofReal_toReal hεtop)
  · rw [eLorentzNorm_top_right_eq_iSup_meas_lt (nikishinInvOp 1) (by norm_num) (by norm_num),
      eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    set t : ℝ := max 2 (c.toReal ^ 2 + 1)
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hsub : Set.Ioo (0 : ℝ) t⁻¹ ⊆
        {x | ENNReal.ofReal t < ‖nikishinInvOp 1 x‖ₑ} ∩ Set.Ioc (0 : ℝ) 1 := by
      intro x ⟨hx0, hxt⟩
      have hx1 : x ≤ 1 := hxt.le.trans <| inv_le_one_of_one_le₀ (by
        linarith [le_max_left 2 (c.toReal ^ 2 + 1)])
      refine ⟨?_, hx0, hx1⟩; change ENNReal.ofReal t < nikishinInvOp 1 x
      rw [nikishinInvOp, ite_eq_left ⟨hx0, hx1⟩, abs_one,
        ENNReal.ofReal_lt_ofReal_iff (by positivity), one_div]
      exact (lt_inv_comm₀ hx0 ht_pos).mp hxt
    have hmeas_ge : ENNReal.ofReal t⁻¹ ≤ μ {x | ENNReal.ofReal t < ‖nikishinInvOp 1 x‖ₑ} :=
      (by rw [Real.volume_Ioo, sub_zero] :
        ENNReal.ofReal t⁻¹ = volume (Set.Ioo (0 : ℝ) t⁻¹)).trans_le
        (by rw [Measure.restrict_apply' measurableSet_Ioc]; exact measure_mono hsub)
    have hsqrt_eq : ENNReal.ofReal (Real.sqrt t) =
        ENNReal.ofReal t * (ENNReal.ofReal t⁻¹) ^ (2 : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr ht_pos), ← ENNReal.ofReal_mul ht_pos.le]
      congr 1; rw [Real.sqrt_eq_rpow, Real.inv_rpow ht_pos.le,
        show t * (t ^ (2 : ℝ)⁻¹)⁻¹ = t ^ (1 : ℝ) * t ^ (-(2 : ℝ)⁻¹) by
          rw [Real.rpow_one, Real.rpow_neg ht_pos.le], ← Real.rpow_add ht_pos]; norm_num
    calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne).symm
      _ < ENNReal.ofReal (Real.sqrt t) := (ENNReal.ofReal_lt_ofReal_iff
          (Real.sqrt_pos.mpr ht_pos)).mpr <| by
            rw [Real.lt_sqrt ENNReal.toReal_nonneg]; linarith [le_max_right 2 (c.toReal ^ 2 + 1)]
      _ ≤ ENNReal.ofReal t * (μ {x | ENNReal.ofReal t < ‖nikishinInvOp 1 x‖ₑ}) ^ (2 : ℝ)⁻¹ :=
          hsqrt_eq ▸ mul_le_mul_right (ENNReal.rpow_le_rpow hmeas_ge (by norm_num)) _
      _ ≤ ⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s *
            μ {x | ENNReal.ofReal s < ‖nikishinInvOp 1 x‖ₑ} ^ (2 : ℝ≥0∞)⁻¹.toReal := by
          rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
          exact le_iSup₂ (f := fun s (_ : s ∈ Ioi (0 : ℝ)) ↦ ENNReal.ofReal s *
            μ {x | ENNReal.ofReal s < ‖nikishinInvOp 1 x‖ₑ} ^ (2 : ℝ)⁻¹) t ht_pos

/-- **Positive weighted witness for Nikishin's theorem.**
With `w(x) = x²` on `(0, 1]`, `nikishinInvOp` (`f ↦ (x ↦ |f| / x)`) satisfies the weighted
Lorentz `L^{2,∞}` bound with `C = 1`. -/
theorem nikishin_witness_inv_weighted_weak_l2 :
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    let w : ℝ → ℝ := fun x ↦ if 0 < x ∧ x ≤ 1 then x ^ 2 else 0
    Measurable w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ᵐ x ∂μ, 0 < w x) ∧
    ∀ f : ℝ, eLorentzNorm (nikishinInvOp f) 2 ∞
      (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) ≤ ENNReal.ofReal 1 * ‖f‖ₑ := by
  intro μ w
  refine ⟨Measurable.ite measurableSet_Ioc (measurable_id.pow_const 2) measurable_const,
    fun x ↦ by dsimp [w]; split_ifs with hx; · exact ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩
               exact ⟨le_rfl, zero_le_one⟩,
    by rw [ae_restrict_iff' measurableSet_Ioc]; refine ae_of_all _ fun x hx ↦ ?_
       have hmem : 0 < x ∧ x ≤ 1 := hx; dsimp [w]; rw [ite_eq_left hmem]; exact sq_pos_of_pos hx.1,
    fun f ↦ ?_⟩
  rw [ENNReal.ofReal_one, one_mul, ← ofReal_norm f]
  refine eLorentzNorm_two_top_le_of_mul_meas_lt_le (norm_nonneg f) fun t ht ↦ ?_
  by_cases hf0 : f = 0
  · subst hf0
    have hempty : {x | ENNReal.ofReal t < nikishinInvOp 0 x} = ∅ := by ext x; simp [nikishinInvOp]
    rw [hempty, measure_empty, mul_zero]; exact bot_le
  · have hfpos : 0 < |f| := abs_pos.mpr hf0
    have hset_meas : MeasurableSet {x | ENNReal.ofReal t < nikishinInvOp f x} :=
      measurableSet_lt measurable_const (Measurable.ite measurableSet_Ioc
        ((measurable_const.div measurable_id).ennreal_ofReal) measurable_const)
    rw [withDensity_apply _ hset_meas]; set r : ℝ := min 1 (|f| / t)
    have hsub : {x | ENNReal.ofReal t < nikishinInvOp f x} ∩ Set.Ioc (0 : ℝ) 1 ⊆
        Set.Ioc (0 : ℝ) r := by
      rintro x ⟨hx, hx0, hx1⟩; have hmem : 0 < x ∧ x ≤ 1 := ⟨hx0, hx1⟩
      simp only [mem_ofPred_eq, nikishinInvOp, ite_eq_left hmem] at hx
      have hlt : t < |f| / x := (ENNReal.ofReal_lt_ofReal_iff (div_pos hfpos hx0)).mp hx
      exact ⟨hx0, le_min hx1 ((lt_div_iff₀ ht).mpr (by linarith [(lt_div_iff₀ hx0).mp hlt])).le⟩
    have hlint_le : ∫⁻ x in {x | ENNReal.ofReal t < nikishinInvOp f x},
        ENNReal.ofReal (w x) ∂μ ≤ ENNReal.ofReal (r ^ 2) * ENNReal.ofReal r :=
      calc ∫⁻ x in {x | ENNReal.ofReal t < nikishinInvOp f x}, ENNReal.ofReal (w x) ∂μ
          ≤ ∫⁻ x in Set.Ioc (0 : ℝ) r, ENNReal.ofReal (w x) ∂volume := by
            rw [Measure.restrict_restrict hset_meas]; exact lintegral_mono_set hsub
        _ ≤ ∫⁻ _x in Set.Ioc (0 : ℝ) r, ENNReal.ofReal (r ^ 2) ∂volume :=
            setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun x hx ↦
              ENNReal.ofReal_le_ofReal <| by
                have hmem : 0 < x ∧ x ≤ 1 := ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
                dsimp [w]; rw [ite_eq_left hmem]; exact pow_le_pow_left₀ hx.1.le hx.2 2)
        _ = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal r := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    calc ENNReal.ofReal (t ^ 2) *
            ∫⁻ x in {x | ENNReal.ofReal t < nikishinInvOp f x}, ENNReal.ofReal (w x) ∂μ
        ≤ ENNReal.ofReal (t ^ 2) * (ENNReal.ofReal (r ^ 2) * 1) :=
          (mul_le_mul_right hlint_le _).trans <| by
            gcongr; exact ENNReal.ofReal_le_one.mpr (min_le_left _ _)
      _ = ENNReal.ofReal (t ^ 2 * r ^ 2) := by rw [mul_one, ← ENNReal.ofReal_mul (sq_nonneg t)]
      _ ≤ ENNReal.ofReal (‖f‖ ^ 2) := ENNReal.ofReal_le_ofReal <| by
          have htr : t * r ≤ |f| := by
            have h := mul_le_mul_of_nonneg_left (min_le_right 1 (|f| / t)) ht.le
            rwa [mul_div_cancel₀ _ ht.ne'] at h
          rw [Real.norm_eq_abs, ← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg ht.le (lt_min one_pos (div_pos hfpos ht)).le) htr 2

end MeasureTheory
