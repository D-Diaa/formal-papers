module

public import PaperLib.Probability.Ergodic.ExtendedSubadditive
public import PaperLib.Topology.MetricSpace.WeakMetric
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# One-Dimensional $C^2$ Thompson Distortion Horofunctions

This module develops the one-dimensional Thompson-type derivative distortion metrics
`Metric.upperThompsonDistortion` and `Metric.thompsonDistortion` on closed intervals $[a, b]$ via
`derivWithin`, together with Arzelà–Ascoli sequential horofunction extraction for $C^2$ maps
(`Metric.exists_subseq_tendsto_upperThompsonDistortion_horofunction` and
`Metric.exists_subseq_tendsto_thompsonDistortion_horofunction`).

## Main declarations

- `Metric.upperThompsonDistortion`: one-sided Thompson derivative distortion
  $\log \sup_{x \in [a, b]} |g'(x) / f'(x)|$ via `derivWithin`.
- `Metric.thompsonDistortion`, `Metric.thompsonDistortion_eq_max`: full Thompson derivative
  distortion $\max\bigl(\log \sup_{x \in [a, b]} |g'(x) / f'(x)|,\;
  \log \sup_{x \in [a, b]} |f'(x) / g'(x)|\bigr)$.
- `Metric.exists_subseq_tendsto_upperThompsonDistortion_horofunction`: one-sided Arzelà–Ascoli
  horofunction limit under $\sup_I |g_n''| \le C_0 \sup_I |g_n'|$.
- `Metric.exists_subseq_tendsto_thompsonDistortion_horofunction`: two-sided Arzelà–Ascoli
  horofunction limit under the symmetric bounds $\sup_I |g_n''| \le C_0 \sup_I |g_n'|$ and
  $\sup_I |g_n'' / (g_n')^2| \le C_0 \sup_I |1 / g_n'|$.
-/

open Filter MeasureTheory Set Topology

namespace Metric

section ThompsonDistortion

/-- One-sided Thompson distortion on $[a, b]$ via `derivWithin`:
$d_1(f, g) = \log \sup_{x \in [a, b]} |g'(x) / f'(x)|$. -/
@[expose] public noncomputable def upperThompsonDistortion (a b : ℝ) (f g : ℝ → ℝ) : ℝ :=
  logSupRatio (fun x ↦ |derivWithin g (Set.Icc a b) x|)
    (fun x ↦ |derivWithin f (Set.Icc a b) x|) (Set.Icc a b)

/-- Definitional expansion of `Metric.upperThompsonDistortion`. -/
public theorem upperThompsonDistortion_def (a b : ℝ) (f g : ℝ → ℝ) :
    upperThompsonDistortion a b f g =
      logSupRatio (fun x ↦ |derivWithin g (Set.Icc a b) x|)
        (fun x ↦ |derivWithin f (Set.Icc a b) x|) (Set.Icc a b) := rfl

/-- Full Thompson distortion metric on $[a, b]$ via `derivWithin`:
$d(f, g) = \max\bigl(\log \sup_{x \in [a, b]} |g'(x) / f'(x)|,\;
\log \sup_{x \in [a, b]} |f'(x) / g'(x)|\bigr)$. -/
@[expose] public noncomputable def thompsonDistortion (a b : ℝ) (f g : ℝ → ℝ) : ℝ :=
  symLogSupRatio (fun x ↦ |derivWithin g (Set.Icc a b) x|)
    (fun x ↦ |derivWithin f (Set.Icc a b) x|) (Set.Icc a b)

/-- Definitional expansion of `Metric.thompsonDistortion`. -/
public theorem thompsonDistortion_def (a b : ℝ) (f g : ℝ → ℝ) :
    thompsonDistortion a b f g =
      symLogSupRatio (fun x ↦ |derivWithin g (Set.Icc a b) x|)
        (fun x ↦ |derivWithin f (Set.Icc a b) x|) (Set.Icc a b) := rfl

/-- Symmetry decomposition $d(f, g) = \max(d_1(f, g), d_1(g, f))$ for
`Metric.thompsonDistortion`. -/
public theorem thompsonDistortion_eq_max (a b : ℝ) (f g : ℝ → ℝ) :
    thompsonDistortion a b f g =
      max (upperThompsonDistortion a b f g) (upperThompsonDistortion a b g f) := by
  rw [thompsonDistortion, symLogSupRatio_eq_max_logSupRatio, upperThompsonDistortion,
    upperThompsonDistortion]

private lemma lipschitzWith_Icc_of_derivWithin_bound {a b C : ℝ} (hC : 0 ≤ C)
    {φ : ℝ → ℝ} (hdiff : DifferentiableOn ℝ φ (Set.Icc a b))
    (hbound : ∀ x ∈ Set.Icc a b, |derivWithin φ (Set.Icc a b) x| ≤ C) :
    LipschitzWith ⟨C, hC⟩ (fun x : Set.Icc a b ↦ φ x.1) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hf : ∀ z ∈ Set.Icc a b, ‖fderivWithin ℝ φ (Set.Icc a b) z‖ ≤ C := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun t ↦ ?_
    have hsmul : fderivWithin ℝ φ (Set.Icc a b) z t = t * derivWithin φ (Set.Icc a b) z := by
      have ht : t = t • (1 : ℝ) := ((smul_eq_mul t 1).trans (mul_one t)).symm
      conv_lhs => rw [ht, ContinuousLinearMap.map_smul, fderivWithin_derivWithin]
      rw [smul_eq_mul]
    rw [hsmul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm C |t|]
    exact mul_le_mul_of_nonneg_left (hbound z hz) (abs_nonneg t)
  change |φ x.1 - φ y.1| ≤ C * |x.1 - y.1|
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_fderivWithin_le hdiff hf (convex_Icc a b) y.2 x.2

private lemma exists_subseq_tendstoUniformly_of_lipschitzWith_Icc {a b C : ℝ}
    (hC : 0 ≤ C) (f : ℕ → Set.Icc a b → ℝ)
    (hlip : ∀ n, LipschitzWith ⟨C, hC⟩ (f n))
    (hrange : ∀ n x, f n x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (u : Set.Icc a b → ℝ) (φ : ℕ → ℕ),
      LipschitzWith ⟨C, hC⟩ u ∧
      (∀ x, u x ∈ Set.Icc (0 : ℝ) 1) ∧
      StrictMono φ ∧
      TendstoUniformly (fun k ↦ f (φ k)) u atTop := by
  let F : ℕ → C(Set.Icc a b, ℝ) := fun n ↦ ⟨f n, (hlip n).continuous⟩
  have hequi : Equicontinuous (fun n ↦ ⇑(F n)) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (C + 1), by positivity, fun x hx n ↦ ?_⟩
    have hle : dist (F n x₀) (F n x) ≤ C * dist x₀ x := (hlip n).dist_le_mul x₀ x
    have hlt : C * dist x₀ x < ε := by
      have h1 : C * dist x₀ x ≤ C * (ε / (C + 1)) := by
        rw [dist_comm]
        exact mul_le_mul_of_nonneg_left hx.le hC
      have h2 : C * (ε / (C + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      exact h1.trans_lt h2
    exact hle.trans_lt hlt
  have hcomp : IsCompact (closure (Set.range F)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi
      fun x ↦ ⟨Set.Icc 0 1, isCompact_Icc, fun n ↦ hrange n x⟩
  obtain ⟨U, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.isSeqCompact (fun n ↦ subset_closure ⟨n, rfl⟩)
  have hunif : TendstoUniformly (fun k ↦ f (φ k)) U atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
    refine eventually_atTop.mpr ⟨N, fun k hk x ↦ ?_⟩
    rw [dist_comm]
    exact (ContinuousMap.dist_apply_le_dist x).trans_lt (hN k hk)
  have hu_lip : LipschitzWith ⟨C, hC⟩ U := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hlim_dist : Tendsto (fun k ↦ dist (f (φ k) x) (f (φ k) y)) atTop (𝓝 (dist (U x) (U y))) :=
      (hunif.tendsto_at x).dist (hunif.tendsto_at y)
    exact le_of_tendsto hlim_dist (Eventually.of_forall fun k ↦ (hlip (φ k)).dist_le_mul x y)
  have hu_range : ∀ x, U x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    isClosed_Icc.mem_of_tendsto (hunif.tendsto_at x) (Eventually.of_forall fun k ↦ hrange (φ k) x)
  exact ⟨U, φ, hu_lip, hu_range, hφ_mono, hunif⟩

private lemma sSup_range_eq_one_of_tendstoUniformly {α : Type*} [Nonempty α]
    {f : ℕ → α → ℝ} {u : α → ℝ} (hunif : TendstoUniformly f u atTop)
    (h1 : ∀ n, sSup (Set.range (f n)) = 1)
    (hbdd_f : ∀ n, BddAbove (Set.range (f n))) (hbdd_u : BddAbove (Set.range u)) :
    sSup (Set.range u) = 1 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty u) ?_
    rintro _ ⟨x, rfl⟩
    have hle : ∀ n, f n x ≤ 1 := fun n ↦ (le_csSup (hbdd_f n) ⟨x, rfl⟩).trans_eq (h1 n)
    exact le_of_tendsto (hunif.tendsto_at x) (Eventually.of_forall hle)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformly_iff.mp hunif) (ε / 2) (by positivity))
    have hlt : 1 - ε / 2 < sSup (Set.range (f N)) := by rw [h1 N]; linarith
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (Set.range_nonempty (f N)) hlt
    have hdist : dist (u x) (f N x) < ε / 2 := hN N le_rfl x
    rw [Real.dist_eq] at hdist
    have hux : f N x - ε / 2 < u x := by linarith [(abs_sub_lt_iff.mp hdist).2]
    linarith [le_csSup hbdd_u ⟨x, rfl⟩]

private lemma tendsto_sSup_div_of_tendstoUniformly {a b : ℝ} (hab : a ≤ b)
    {uSeq : ℕ → Set.Icc a b → ℝ} {u : Set.Icc a b → ℝ}
    (hu_cont : Continuous u) (hunif : TendstoUniformly uSeq u atTop)
    {w : Set.Icc a b → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) :
    Tendsto (fun n ↦ sSup (Set.range fun x : Set.Icc a b ↦ uSeq n x / w x)) atTop
      (𝓝 (sSup (Set.range fun x : Set.Icc a b ↦ u x / w x))) := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  have hcomp_icc : IsCompact (Set.univ : Set (Set.Icc a b)) :=
    isCompact_iff_isCompact_univ.mp isCompact_Icc
  obtain ⟨x₀, _, hx₀⟩ := hcomp_icc.exists_isMinOn Set.univ_nonempty hw_cont.continuousOn
  have hm_pos : 0 < w x₀ := hw_pos x₀
  have hbdd_u : BddAbove (Set.range fun y : Set.Icc a b ↦ u y / w y) := by
    rw [← Set.image_univ]
    exact (hcomp_icc.image_of_continuousOn
      (hu_cont.div hw_cont fun y ↦ (hw_pos y).ne').continuousOn).bddAbove
  set S := sSup (Set.range fun y : Set.Icc a b ↦ u y / w y)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformly_iff.mp hunif) (ε * w x₀ / 2) (by positivity))
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hpoint : ∀ x, |uSeq n x / w x - u x / w x| ≤ ε / 2 := by
    intro x
    have h1 : |uSeq n x - u x| < ε * w x₀ / 2 := by
      simpa [Real.dist_eq, dist_comm] using hN n hn x
    have hwx : w x₀ ≤ w x := hx₀ (Set.mem_univ x)
    rw [← sub_div, abs_div, abs_of_pos (hw_pos x), div_le_iff₀ (hw_pos x)]
    have h2 : ε * w x₀ / 2 ≤ (ε / 2) * w x := by nlinarith
    exact h1.le.trans h2
  have hbdd_n : BddAbove (Set.range fun x : Set.Icc a b ↦ uSeq n x / w x) := by
    refine ⟨S + ε / 2, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hle1 : uSeq n x / w x ≤ u x / w x + ε / 2 := by linarith [(abs_sub_le_iff.mp (hpoint x)).1]
    have hle2 : u x / w x ≤ S := le_csSup hbdd_u ⟨x, rfl⟩
    linarith
  have hupper : sSup (Set.range fun x : Set.Icc a b ↦ uSeq n x / w x) ≤ S + ε / 2 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    linarith [(abs_sub_le_iff.mp (hpoint x)).1, le_csSup hbdd_u ⟨x, rfl⟩]
  have hlower : S - ε / 2 ≤ sSup (Set.range fun x : Set.Icc a b ↦ uSeq n x / w x) := by
    have hsub : S ≤ sSup (Set.range fun x : Set.Icc a b ↦ uSeq n x / w x) + ε / 2 := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      linarith [(abs_sub_le_iff.mp (hpoint x)).2, le_csSup hbdd_n ⟨x, rfl⟩]
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_sSup_mul_of_tendstoUniformly {a b : ℝ} (hab : a ≤ b)
    {vSeq : ℕ → Set.Icc a b → ℝ} {v : Set.Icc a b → ℝ}
    (hv_cont : Continuous v) (hunif : TendstoUniformly vSeq v atTop)
    {w : Set.Icc a b → ℝ} (hw_cont : Continuous w) (hw_nonneg : ∀ x, 0 ≤ w x) :
    Tendsto (fun n ↦ sSup (Set.range fun x : Set.Icc a b ↦ w x * vSeq n x)) atTop
      (𝓝 (sSup (Set.range fun x : Set.Icc a b ↦ w x * v x))) := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  have hcomp_icc : IsCompact (Set.univ : Set (Set.Icc a b)) :=
    isCompact_iff_isCompact_univ.mp isCompact_Icc
  obtain ⟨x₀, _, hx₀⟩ := hcomp_icc.exists_isMaxOn Set.univ_nonempty hw_cont.continuousOn
  have hM_pos : 0 < w x₀ + 1 := by linarith [hw_nonneg x₀]
  have hbdd_v : BddAbove (Set.range fun y : Set.Icc a b ↦ w y * v y) := by
    rw [← Set.image_univ]
    exact (hcomp_icc.image_of_continuousOn (hw_cont.mul hv_cont).continuousOn).bddAbove
  set S := sSup (Set.range fun y : Set.Icc a b ↦ w y * v y)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformly_iff.mp hunif) (ε / (2 * (w x₀ + 1))) (by positivity))
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hpoint : ∀ x, |w x * vSeq n x - w x * v x| ≤ ε / 2 := by
    intro x
    have h1 : |vSeq n x - v x| < ε / (2 * (w x₀ + 1)) := by
      simpa [Real.dist_eq, dist_comm] using hN n hn x
    have hwx0 : w x ≤ w x₀ := hx₀ (Set.mem_univ x)
    have hwx : w x ≤ w x₀ + 1 := by linarith
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw_nonneg x)]
    have h2 : w x * |vSeq n x - v x| ≤ (w x₀ + 1) * (ε / (2 * (w x₀ + 1))) :=
      mul_le_mul hwx h1.le (abs_nonneg _) hM_pos.le
    have h3 : (w x₀ + 1) * (ε / (2 * (w x₀ + 1))) = ε / 2 := by
      field_simp [hM_pos.ne']
    exact h2.trans_eq h3
  have hbdd_n : BddAbove (Set.range fun x : Set.Icc a b ↦ w x * vSeq n x) := by
    refine ⟨S + ε / 2, ?_⟩
    rintro _ ⟨x, rfl⟩
    linarith [(abs_sub_le_iff.mp (hpoint x)).1, le_csSup hbdd_v ⟨x, rfl⟩]
  have hupper : sSup (Set.range fun x : Set.Icc a b ↦ w x * vSeq n x) ≤ S + ε / 2 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    linarith [(abs_sub_le_iff.mp (hpoint x)).1, le_csSup hbdd_v ⟨x, rfl⟩]
  have hlower : S - ε / 2 ≤ sSup (Set.range fun x : Set.Icc a b ↦ w x * vSeq n x) := by
    have hsub : S ≤ sSup (Set.range fun x : Set.Icc a b ↦ w x * vSeq n x) + ε / 2 := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      linarith [(abs_sub_le_iff.mp (hpoint x)).2, le_csSup hbdd_n ⟨x, rfl⟩]
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

private lemma coe_log_sSup_div_eq_sSup_ereal {a b : ℝ} (hab : a ≤ b)
    {u w : Set.Icc a b → ℝ} (hu_cont : Continuous u) (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x)
    (hS_pos : 0 < sSup (Set.range fun x ↦ u x / w x)) :
    ((Real.log (sSup (Set.range fun x ↦ u x / w x)) : ℝ) : EReal) =
      sSup (Set.range fun x ↦ erealLog (u x) - (Real.log (w x) : EReal)) := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  have hcomp_icc : IsCompact (Set.univ : Set (Set.Icc a b)) :=
    isCompact_iff_isCompact_univ.mp isCompact_Icc
  set S := sSup (Set.range fun x ↦ u x / w x)
  have hcont_div : Continuous (fun x ↦ u x / w x) := hu_cont.div hw_cont fun x ↦ (hw_pos x).ne'
  have hbdd : BddAbove (Set.range fun x ↦ u x / w x) := by
    rw [← Set.image_univ]
    exact (hcomp_icc.image_of_continuousOn hcont_div.continuousOn).bddAbove
  obtain ⟨x₁, _, hx₁⟩ := hcomp_icc.exists_isMaxOn Set.univ_nonempty hcont_div.continuousOn
  have hS_eq : S = u x₁ / w x₁ := le_antisymm
    (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hx₁ (Set.mem_univ x)))
    (le_csSup hbdd ⟨x₁, rfl⟩)
  have hu₁_pos : 0 < u x₁ := by
    by_contra hle
    push Not at hle
    have : u x₁ / w x₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (hw_pos x₁).le
    linarith
  refine le_antisymm ?_ (sSup_le ?_)
  · refine le_trans ?_ (le_sSup ⟨x₁, rfl⟩)
    rw [hS_eq, Real.log_div hu₁_pos.ne' (hw_pos x₁).ne']
    change ((Real.log (u x₁) - Real.log (w x₁) : ℝ) : EReal) ≤
      erealLog (u x₁) - (Real.log (w x₁) : EReal)
    rw [erealLog_of_pos hu₁_pos, ← EReal.coe_sub]
  · rintro _ ⟨x, rfl⟩
    change erealLog (u x) - (Real.log (w x) : EReal) ≤ (Real.log S : EReal)
    by_cases hux : u x ≤ 0
    · rw [erealLog_of_nonpos hux]
      have hbot : (⊥ : EReal) - (Real.log (w x) : EReal) = ⊥ := by
        rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.bot_add]
      rw [hbot]
      exact bot_le
    · have hux_pos : 0 < u x := lt_of_not_ge hux
      rw [erealLog_of_pos hux_pos, ← EReal.coe_sub, ← Real.log_div hux_pos.ne' (hw_pos x).ne',
        EReal.coe_le_coe_iff]
      exact Real.log_le_log (div_pos hux_pos (hw_pos x)) (le_csSup hbdd ⟨x, rfl⟩)

private lemma coe_log_sSup_mul_eq_sSup_ereal {a b : ℝ} (hab : a ≤ b)
    {v w : Set.Icc a b → ℝ} (hv_cont : Continuous v) (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x)
    (hS_pos : 0 < sSup (Set.range fun x ↦ w x * v x)) :
    ((Real.log (sSup (Set.range fun x ↦ w x * v x)) : ℝ) : EReal) =
      sSup (Set.range fun x ↦ (Real.log (w x) : EReal) + erealLog (v x)) := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  have hcomp_icc : IsCompact (Set.univ : Set (Set.Icc a b)) :=
    isCompact_iff_isCompact_univ.mp isCompact_Icc
  set S := sSup (Set.range fun x ↦ w x * v x)
  have hcont_mul : Continuous (fun x ↦ w x * v x) := hw_cont.mul hv_cont
  have hbdd : BddAbove (Set.range fun x ↦ w x * v x) := by
    rw [← Set.image_univ]
    exact (hcomp_icc.image_of_continuousOn hcont_mul.continuousOn).bddAbove
  obtain ⟨x₁, _, hx₁⟩ := hcomp_icc.exists_isMaxOn Set.univ_nonempty hcont_mul.continuousOn
  have hS_eq : S = w x₁ * v x₁ := le_antisymm
    (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hx₁ (Set.mem_univ x)))
    (le_csSup hbdd ⟨x₁, rfl⟩)
  have hv₁_pos : 0 < v x₁ := by
    by_contra hle
    push Not at hle
    have : w x₁ * v x₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw_pos x₁).le hle
    linarith
  refine le_antisymm ?_ (sSup_le ?_)
  · refine le_trans ?_ (le_sSup ⟨x₁, rfl⟩)
    rw [hS_eq, Real.log_mul (hw_pos x₁).ne' hv₁_pos.ne']
    change ((Real.log (w x₁) + Real.log (v x₁) : ℝ) : EReal) ≤
      (Real.log (w x₁) : EReal) + erealLog (v x₁)
    rw [erealLog_of_pos hv₁_pos, ← EReal.coe_add]
  · rintro _ ⟨x, rfl⟩
    change (Real.log (w x) : EReal) + erealLog (v x) ≤ (Real.log S : EReal)
    by_cases hvx : v x ≤ 0
    · rw [erealLog_of_nonpos hvx, EReal.add_bot]
      exact bot_le
    · have hvx_pos : 0 < v x := lt_of_not_ge hvx
      rw [erealLog_of_pos hvx_pos, ← EReal.coe_add, ← Real.log_mul (hw_pos x).ne' hvx_pos.ne',
        EReal.coe_le_coe_iff]
      exact Real.log_le_log (mul_pos (hw_pos x) hvx_pos) (le_csSup hbdd ⟨x, rfl⟩)

private lemma sSup_image_div_pos {s : Set ℝ} (hs : s.Nonempty) (hbdd : BddAbove s)
    {c : ℝ} (hc : 0 < c) :
    sSup ((fun r ↦ r / c) '' s) = sSup s / c := by
  have hbdd_div : BddAbove ((fun r ↦ r / c) '' s) :=
    ⟨sSup s / c, by
      rintro _ ⟨y, hy, rfl⟩
      exact div_le_div_of_nonneg_right (le_csSup hbdd hy) hc.le⟩
  refine le_antisymm (csSup_le (hs.image _) ?_) ((div_le_iff₀ hc).mpr (csSup_le hs ?_))
  · rintro _ ⟨y, hy, rfl⟩
    exact div_le_div_of_nonneg_right (le_csSup hbdd hy) hc.le
  · intro y hy
    exact (div_le_iff₀ hc).mp (le_csSup hbdd_div ⟨y, hy, rfl⟩)

/-- **One-sided $C^2$ Thompson distortion horofunctions** (upper branch under the derivative bound
$\sup_I |g_n''| \le C_0 \sup_I |g_n'|$): for $a < b$, if $g_n$ are $C^2$ on $[a, b]$ with
$g_n' > 0$ and $|g_n''(x)| \le C_0 \sup_{y \in [a, b]} |g_n'(y)|$ on $[a, b]$, then there exist a
$C_0$-Lipschitz function $u : [a, b] \to [0, 1]$ with $\sup_{[a, b]} u = 1$ and a subsequence
$g_{n_k}$ such that
$d_1(f, g_{n_k}) - d_1(\mathrm{id}, g_{n_k}) \to \sup_{[a, b]} (\log_{\mathrm{ext}} u - \log |f'|)$
in `EReal` for every function $f$ with continuous nonvanishing `derivWithin` on $[a, b]$. -/
public theorem exists_subseq_tendsto_upperThompsonDistortion_horofunction
    {a b C₀ : ℝ} (hab : a < b) (hC₀ : 0 ≤ C₀)
    (g : ℕ → ℝ → ℝ)
    (hg_c2 : ∀ n, ContDiffOn ℝ 2 (g n) (Set.Icc a b))
    (hg_pos : ∀ n, ∀ x ∈ Set.Icc a b, 0 < derivWithin (g n) (Set.Icc a b) x)
    (hg_bound : ∀ n, ∀ x ∈ Set.Icc a b,
      |derivWithin (derivWithin (g n) (Set.Icc a b)) (Set.Icc a b) x| ≤
        C₀ * sSup ((fun y ↦ |derivWithin (g n) (Set.Icc a b) y|) '' Set.Icc a b)) :
    ∃ (u : Set.Icc a b → ℝ) (φ : ℕ → ℕ),
      LipschitzWith ⟨C₀, hC₀⟩ u ∧
      (∀ x, u x ∈ Set.Icc 0 1) ∧
      sSup (Set.range u) = 1 ∧
      StrictMono φ ∧
      ∀ f : ℝ → ℝ, ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b) →
        (∀ x ∈ Set.Icc a b, derivWithin f (Set.Icc a b) x ≠ 0) →
        Tendsto (fun k ↦
          ((upperThompsonDistortion a b f (g (φ k)) -
            upperThompsonDistortion a b id (g (φ k)) : ℝ) : EReal))
          atTop
          (𝓝 (sSup (Set.range fun x : Set.Icc a b ↦
            erealLog (u x) - (Real.log |derivWithin f (Set.Icc a b) x.1| : EReal)))) := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩⟩
  have hcomp_icc : IsCompact (Set.univ : Set (Set.Icc a b)) :=
    isCompact_iff_isCompact_univ.mp isCompact_Icc
  have hudiff : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  let dg : ℕ → ℝ → ℝ := fun n ↦ derivWithin (g n) (Set.Icc a b)
  let M : ℕ → ℝ := fun n ↦ sSup ((fun y ↦ |dg n y|) '' Set.Icc a b)
  have hdg_c1 : ∀ n, ContDiffOn ℝ 1 (dg n) (Set.Icc a b) := fun n ↦
    ContDiffOn.derivWithin (hg_c2 n) hudiff (by norm_num)
  have hdg_cont : ∀ n, ContinuousOn (dg n) (Set.Icc a b) := fun n ↦ (hdg_c1 n).continuousOn
  have hdg_diff : ∀ n, DifferentiableOn ℝ (dg n) (Set.Icc a b) := fun n ↦
    (hdg_c1 n).differentiableOn one_ne_zero
  have hM_eq : ∀ n, M n = Real.exp (upperThompsonDistortion a b id (g n)) := by
    intro n
    have himg_bdd : BddAbove ((fun y ↦ |dg n y|) '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn (hdg_cont n).abs).bddAbove
    have hM_pos : 0 < M n := lt_of_lt_of_le
      (abs_pos.mpr (hg_pos n a (Set.left_mem_Icc.mpr hab.le)).ne')
      (le_csSup himg_bdd ⟨a, Set.left_mem_Icc.mpr hab.le, rfl⟩)
    rw [upperThompsonDistortion, logSupRatio_def, supRatio_def]
    have hset : ratioSet (fun x ↦ |dg n x|) (fun x ↦ |derivWithin id (Set.Icc a b) x|)
        (Set.Icc a b) = (fun y ↦ |dg n y|) '' Set.Icc a b := by
      ext r
      simp only [ratioSet_def, Set.mem_image]
      refine exists_congr fun y ↦ and_congr_right fun hy ↦ ?_
      change |dg n y| / |derivWithin (fun z ↦ z) (Set.Icc a b) y| = r ↔ _
      rw [derivWithin_id' y (Set.Icc a b) (hudiff y hy)]
      simp
    rw [hset, Real.exp_log hM_pos]
  have hM_pos : ∀ n, 0 < M n := fun n ↦ by rw [hM_eq n]; exact Real.exp_pos _
  let uSeq : ℕ → Set.Icc a b → ℝ := fun n x ↦ dg n x.1 / M n
  have hu_lip : ∀ n, LipschitzWith ⟨C₀, hC₀⟩ (uSeq n) := by
    intro n
    refine lipschitzWith_Icc_of_derivWithin_bound hC₀ ((hdg_diff n).div_const (M n)) fun x hx ↦ ?_
    rw [derivWithin_div_const, abs_div, abs_of_pos (hM_pos n), div_le_iff₀ (hM_pos n)]
    simpa [M, dg, mul_comm] using hg_bound n x hx
  have hu_range : ∀ n x, uSeq n x ∈ Set.Icc (0 : ℝ) 1 := by
    intro n x
    have himg_bdd : BddAbove ((fun y ↦ |dg n y|) '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn (hdg_cont n).abs).bddAbove
    refine ⟨div_nonneg (hg_pos n x.1 x.2).le (hM_pos n).le, ?_⟩
    rw [div_le_one (hM_pos n)]
    calc dg n x.1 ≤ |dg n x.1| := le_abs_self _
      _ ≤ M n := le_csSup himg_bdd ⟨x.1, x.2, rfl⟩
  have hu_sup1 : ∀ n, sSup (Set.range (uSeq n)) = 1 := by
    intro n
    have himg_ne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
    obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
      isCompact_Icc.exists_isMaxOn himg_ne (hdg_cont n).abs
    have hbdd_img : BddAbove ((fun y ↦ |dg n y|) '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn (hdg_cont n).abs).bddAbove
    have hM_val : M n = dg n x_max := by
      have h1 : M n = |dg n x_max| := le_antisymm
        (csSup_le (himg_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hx_max hy))
        (le_csSup hbdd_img ⟨x_max, hx_max_mem, rfl⟩)
      exact h1.trans (abs_of_pos (hg_pos n x_max hx_max_mem))
    refine le_antisymm (csSup_le (Set.range_nonempty _)
      (by rintro _ ⟨x, rfl⟩; exact (hu_range n x).2)) ?_
    have hbdd_u : BddAbove (Set.range (uSeq n)) :=
      ⟨1, by rintro _ ⟨x, rfl⟩; exact (hu_range n x).2⟩
    have hval : uSeq n ⟨x_max, hx_max_mem⟩ = 1 := by
      simp only [uSeq, hM_val]
      exact div_self (hg_pos n x_max hx_max_mem).ne'
    exact hval ▸ le_csSup hbdd_u ⟨⟨x_max, hx_max_mem⟩, rfl⟩
  obtain ⟨u, φ, hu_lip_lim, hu_range_lim, hφ_mono, hunif⟩ :=
    exists_subseq_tendstoUniformly_of_lipschitzWith_Icc hC₀ uSeq hu_lip hu_range
  have hu_sup_lim : sSup (Set.range u) = 1 :=
    sSup_range_eq_one_of_tendstoUniformly hunif (fun k ↦ hu_sup1 (φ k))
      (fun k ↦ ⟨1, by rintro _ ⟨x, rfl⟩; exact (hu_range (φ k) x).2⟩)
      ⟨1, by rintro _ ⟨x, rfl⟩; exact (hu_range_lim x).2⟩
  refine ⟨u, φ, hu_lip_lim, hu_range_lim, hu_sup_lim, hφ_mono, fun f hf_cont hf_ne ↦ ?_⟩
  let df : Set.Icc a b → ℝ := fun x ↦ |derivWithin f (Set.Icc a b) x.1|
  have hdf_cont : Continuous df := hf_cont.abs.comp_continuous continuous_subtype_val fun x ↦ x.2
  have hdf_pos : ∀ x, 0 < df x := fun x ↦ abs_pos.mpr (hf_ne x.1 x.2)
  have hS_pos : 0 < sSup (Set.range fun x : Set.Icc a b ↦ u x / df x) := by
    obtain ⟨x_max, _, hx_max⟩ := hcomp_icc.exists_isMaxOn Set.univ_nonempty
      hu_lip_lim.continuous.continuousOn
    have hbdd_u : BddAbove (Set.range u) := ⟨1, by rintro _ ⟨x, rfl⟩; exact (hu_range_lim x).2⟩
    have hux1 : u x_max = 1 := by
      have : sSup (Set.range u) = u x_max := le_antisymm
        (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hx_max (Set.mem_univ x)))
        (le_csSup hbdd_u ⟨x_max, rfl⟩)
      linarith
    have hbdd_div : BddAbove (Set.range fun x : Set.Icc a b ↦ u x / df x) := by
      rw [← Set.image_univ]
      exact (hcomp_icc.image_of_continuousOn
        (hu_lip_lim.continuous.div hdf_cont fun x ↦ (hdf_pos x).ne').continuousOn).bddAbove
    have hpos_pt : 0 < u x_max / df x_max := div_pos (by linarith) (hdf_pos x_max)
    exact hpos_pt.trans_le (le_csSup hbdd_div ⟨x_max, rfl⟩)
  have hdiff_eq : ∀ n,
      upperThompsonDistortion a b f (g n) - upperThompsonDistortion a b id (g n) =
        Real.log (sSup (Set.range fun x : Set.Icc a b ↦ uSeq n x / df x)) := by
    intro n
    have hset1 : ratioSet (fun x ↦ |dg n x|) (fun x ↦ |derivWithin f (Set.Icc a b) x|)
        (Set.Icc a b) = Set.range (fun x : Set.Icc a b ↦ |dg n x.1| / df x) := by
      ext r; simp [ratioSet_def, df]
    have hset2 : Set.range (fun x : Set.Icc a b ↦ uSeq n x / df x) =
        (fun r ↦ r / M n) '' Set.range (fun x : Set.Icc a b ↦ |dg n x.1| / df x) := by
      ext r
      simp only [uSeq, Set.mem_range, Set.mem_image, Subtype.exists]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨|dg n x| / df ⟨x, hx⟩, ⟨x, hx, rfl⟩, ?_⟩
        rw [abs_of_pos (hg_pos n x hx)]; ring
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        rw [abs_of_pos (hg_pos n x hx)]; ring
    have hcont_n : Continuous (fun x : Set.Icc a b ↦ |dg n x.1| / df x) :=
      ((hdg_cont n).abs.comp_continuous continuous_subtype_val fun x ↦ x.2).div hdf_cont
        fun x ↦ (hdf_pos x).ne'
    have hbdd_n : BddAbove (Set.range fun x : Set.Icc a b ↦ |dg n x.1| / df x) := by
      rw [← Set.image_univ]
      exact (hcomp_icc.image_of_continuousOn hcont_n.continuousOn).bddAbove
    have hpos_n : 0 < sSup (Set.range fun x : Set.Icc a b ↦ |dg n x.1| / df x) := by
      have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
      exact lt_of_lt_of_le (div_pos (abs_pos.mpr (hg_pos n a ha_mem).ne') (hdf_pos ⟨a, ha_mem⟩))
        (le_csSup hbdd_n ⟨⟨a, ha_mem⟩, rfl⟩)
    have hsSup_div : sSup (Set.range fun x : Set.Icc a b ↦ uSeq n x / df x) =
        sSup (Set.range fun x : Set.Icc a b ↦ |dg n x.1| / df x) / M n := by
      rw [hset2, sSup_image_div_pos (Set.range_nonempty _) hbdd_n (hM_pos n)]
    have hlogM : Real.log (M n) = upperThompsonDistortion a b id (g n) := by
      rw [hM_eq n, Real.log_exp]
    rw [upperThompsonDistortion, logSupRatio_def, supRatio_def, hset1, hsSup_div,
      Real.log_div hpos_n.ne' (hM_pos n).ne', hlogM]
  have htend_real : Tendsto (fun k ↦ Real.log (sSup (Set.range fun x : Set.Icc a b ↦
      uSeq (φ k) x / df x))) atTop
      (𝓝 (Real.log (sSup (Set.range fun x : Set.Icc a b ↦ u x / df x)))) :=
    (Real.continuousAt_log hS_pos.ne').tendsto.comp
      (tendsto_sSup_div_of_tendstoUniformly hab.le hu_lip_lim.continuous hunif hdf_cont hdf_pos)
  have htend_ereal : Tendsto (fun k ↦
      ((upperThompsonDistortion a b f (g (φ k)) -
        upperThompsonDistortion a b id (g (φ k)) : ℝ) : EReal))
      atTop
      (𝓝 ((Real.log (sSup (Set.range fun x : Set.Icc a b ↦ u x / df x)) : ℝ) : EReal)) := by
    simp_rw [hdiff_eq]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp htend_real
  rwa [coe_log_sSup_div_eq_sSup_ereal hab.le hu_lip_lim.continuous hdf_cont hdf_pos hS_pos]
    at htend_ereal

/-- **Two-sided $C^2$ Thompson distortion horofunctions**: for $a < b$, if $g_n$ are $C^2$ on
$[a, b]$ with $g_n' > 0$, $d(\mathrm{id}, g_n) \to \infty$,
$|g_n''(x)| \le C_0 \sup_I |g_n'|$, and $|g_n''(x) / g_n'(x)^2| \le C_0 \sup_I |1 / g_n'|$, then
there exist $C_0$-Lipschitz functions $u, v : [a, b] \to [0, 1]$ with $u \cdot v = 0$,
$\sup_I \max(u, v) = 1$, and a subsequence $g_{n_k}$ such that
$d(f, g_{n_k}) - d(\mathrm{id}, g_{n_k}) \to
\sup_{[a, b]} \max(\log_{\mathrm{ext}} u - \log |f'|,\; \log |f'| + \log_{\mathrm{ext}} v)$
in `EReal` for every function $f$ with continuous nonvanishing `derivWithin` on $[a, b]$. -/
public theorem exists_subseq_tendsto_thompsonDistortion_horofunction
    {a b C₀ : ℝ} (hab : a < b) (hC₀ : 0 ≤ C₀)
    (g : ℕ → ℝ → ℝ)
    (hg_c2 : ∀ n, ContDiffOn ℝ 2 (g n) (Set.Icc a b))
    (hg_pos : ∀ n, ∀ x ∈ Set.Icc a b, 0 < derivWithin (g n) (Set.Icc a b) x)
    (hg_div : Tendsto (fun n ↦ thompsonDistortion a b id (g n)) atTop atTop)
    (hg_bound₁ : ∀ n, ∀ x ∈ Set.Icc a b,
      |derivWithin (derivWithin (g n) (Set.Icc a b)) (Set.Icc a b) x| ≤
        C₀ * sSup ((fun y ↦ |derivWithin (g n) (Set.Icc a b) y|) '' Set.Icc a b))
    (hg_bound₂ : ∀ n, ∀ x ∈ Set.Icc a b,
      |derivWithin (derivWithin (g n) (Set.Icc a b)) (Set.Icc a b) x /
        derivWithin (g n) (Set.Icc a b) x ^ 2| ≤
        C₀ * sSup ((fun y ↦ |(derivWithin (g n) (Set.Icc a b) y)⁻¹|) '' Set.Icc a b)) :
    ∃ (u v : Set.Icc a b → ℝ) (φ : ℕ → ℕ),
      LipschitzWith ⟨C₀, hC₀⟩ u ∧
      LipschitzWith ⟨C₀, hC₀⟩ v ∧
      (∀ x, u x ∈ Set.Icc 0 1) ∧
      (∀ x, v x ∈ Set.Icc 0 1) ∧
      (∀ x, u x * v x = 0) ∧
      sSup (Set.range fun x ↦ max (u x) (v x)) = 1 ∧
      StrictMono φ ∧
      ∀ f : ℝ → ℝ, ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b) →
        (∀ x ∈ Set.Icc a b, derivWithin f (Set.Icc a b) x ≠ 0) →
        Tendsto (fun k ↦
          ((thompsonDistortion a b f (g (φ k)) -
            thompsonDistortion a b id (g (φ k)) : ℝ) : EReal))
          atTop
          (𝓝 (sSup (Set.range fun x : Set.Icc a b ↦
            max
              (erealLog (u x) - (Real.log |derivWithin f (Set.Icc a b) x.1| : EReal))
              ((Real.log |derivWithin f (Set.Icc a b) x.1| : EReal) + erealLog (v x))))) := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩⟩
  have hcomp_icc : IsCompact (Set.univ : Set (Set.Icc a b)) :=
    isCompact_iff_isCompact_univ.mp isCompact_Icc
  have hudiff : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  let dg : ℕ → ℝ → ℝ := fun n ↦ derivWithin (g n) (Set.Icc a b)
  have hdg_c1 : ∀ n, ContDiffOn ℝ 1 (dg n) (Set.Icc a b) := fun n ↦
    ContDiffOn.derivWithin (hg_c2 n) hudiff (by norm_num)
  have hdg_cont : ∀ n, ContinuousOn (dg n) (Set.Icc a b) := fun n ↦ (hdg_c1 n).continuousOn
  have hdg_diff : ∀ n, DifferentiableOn ℝ (dg n) (Set.Icc a b) := fun n ↦
    (hdg_c1 n).differentiableOn one_ne_zero
  let A : ℕ → ℝ := fun n ↦ sSup ((fun y ↦ |dg n y|) '' Set.Icc a b)
  let B : ℕ → ℝ := fun n ↦ sSup ((fun y ↦ |(dg n y)⁻¹|) '' Set.Icc a b)
  let E : ℕ → ℝ := fun n ↦ Real.exp (thompsonDistortion a b id (g n))
  have hE_eq : ∀ n, E n = max (A n) (B n) := by
    intro n
    have himg1 : BddAbove ((fun y ↦ |dg n y|) '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn (hdg_cont n).abs).bddAbove
    have himg2 : BddAbove ((fun y ↦ |(dg n y)⁻¹|) '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn
        ((hdg_cont n).inv₀ fun y hy ↦ (hg_pos n y hy).ne').abs).bddAbove
    have hA_pos : 0 < A n := lt_of_lt_of_le
      (abs_pos.mpr (hg_pos n a (Set.left_mem_Icc.mpr hab.le)).ne')
      (le_csSup himg1 ⟨a, Set.left_mem_Icc.mpr hab.le, rfl⟩)
    have hB_pos : 0 < B n := lt_of_lt_of_le
      (abs_pos.mpr (inv_ne_zero (hg_pos n a (Set.left_mem_Icc.mpr hab.le)).ne'))
      (le_csSup himg2 ⟨a, Set.left_mem_Icc.mpr hab.le, rfl⟩)
    have hset1 : ratioSet (fun x ↦ |dg n x|) (fun x ↦ |derivWithin id (Set.Icc a b) x|)
        (Set.Icc a b) = (fun y ↦ |dg n y|) '' Set.Icc a b := by
      ext r; simp only [ratioSet_def, Set.mem_image]
      refine exists_congr fun y ↦ and_congr_right fun hy ↦ ?_
      change |dg n y| / |derivWithin (fun z ↦ z) (Set.Icc a b) y| = r ↔ _
      rw [derivWithin_id' y (Set.Icc a b) (hudiff y hy)]
      simp
    have hset2 : ratioSet (fun x ↦ |derivWithin id (Set.Icc a b) x|) (fun x ↦ |dg n x|)
        (Set.Icc a b) = (fun y ↦ |(dg n y)⁻¹|) '' Set.Icc a b := by
      ext r; simp only [ratioSet_def, Set.mem_image]
      refine exists_congr fun y ↦ and_congr_right fun hy ↦ ?_
      change |derivWithin (fun z ↦ z) (Set.Icc a b) y| / |dg n y| = r ↔ _
      rw [derivWithin_id' y (Set.Icc a b) (hudiff y hy)]
      simp [one_div]
    have hexp_max : ∀ x y : ℝ, Real.exp (max x y) = max (Real.exp x) (Real.exp y) := fun x y ↦ by
      rcases le_total x y with h | h <;> simp [h, Real.exp_le_exp]
    dsimp only [E]
    rw [thompsonDistortion_eq_max, upperThompsonDistortion, upperThompsonDistortion,
      logSupRatio_def, logSupRatio_def, supRatio_def, supRatio_def, hset1, hset2]
    change Real.exp (max (Real.log (A n)) (Real.log (B n))) = max (A n) (B n)
    rw [hexp_max (Real.log (A n)) (Real.log (B n)), Real.exp_log hA_pos, Real.exp_log hB_pos]
  have hE_pos : ∀ n, 0 < E n := fun n ↦ Real.exp_pos _
  have hA_le_E : ∀ n, A n ≤ E n := fun n ↦ (le_max_left _ _).trans_eq (hE_eq n).symm
  have hB_le_E : ∀ n, B n ≤ E n := fun n ↦ (le_max_right _ _).trans_eq (hE_eq n).symm
  let uSeq : ℕ → Set.Icc a b → ℝ := fun n x ↦ dg n x.1 / E n
  let vSeq : ℕ → Set.Icc a b → ℝ := fun n x ↦ (dg n x.1)⁻¹ / E n
  have hu_lip : ∀ n, LipschitzWith ⟨C₀, hC₀⟩ (uSeq n) := by
    intro n
    refine lipschitzWith_Icc_of_derivWithin_bound hC₀ ((hdg_diff n).div_const (E n)) fun x hx ↦ ?_
    rw [derivWithin_div_const, abs_div, abs_of_pos (hE_pos n), div_le_iff₀ (hE_pos n)]
    exact (hg_bound₁ n x hx).trans (mul_le_mul_of_nonneg_left (hA_le_E n) hC₀)
  have hv_lip : ∀ n, LipschitzWith ⟨C₀, hC₀⟩ (vSeq n) := by
    intro n
    have hinv_diff : DifferentiableOn ℝ (fun y ↦ (dg n y)⁻¹) (Set.Icc a b) :=
      (hdg_diff n).inv fun y hy ↦ (hg_pos n y hy).ne'
    refine lipschitzWith_Icc_of_derivWithin_bound hC₀ (hinv_diff.div_const (E n)) fun x hx ↦ ?_
    rw [derivWithin_div_const,
      derivWithin_fun_inv' (hdg_diff n x hx) (hg_pos n x hx).ne',
      abs_div, abs_of_pos (hE_pos n), div_le_iff₀ (hE_pos n), neg_div, abs_neg]
    exact (hg_bound₂ n x hx).trans (mul_le_mul_of_nonneg_left (hB_le_E n) hC₀)
  have hu_range : ∀ n x, uSeq n x ∈ Set.Icc (0 : ℝ) 1 := by
    intro n x
    have himg1 : BddAbove ((fun y ↦ |dg n y|) '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn (hdg_cont n).abs).bddAbove
    refine ⟨div_nonneg (hg_pos n x.1 x.2).le (hE_pos n).le, ?_⟩
    rw [div_le_one (hE_pos n)]
    exact (le_abs_self _).trans ((le_csSup himg1 ⟨x.1, x.2, rfl⟩).trans (hA_le_E n))
  have hv_range : ∀ n x, vSeq n x ∈ Set.Icc (0 : ℝ) 1 := by
    intro n x
    have himg2 : BddAbove ((fun y ↦ |(dg n y)⁻¹|) '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn
        ((hdg_cont n).inv₀ fun y hy ↦ (hg_pos n y hy).ne').abs).bddAbove
    refine ⟨div_nonneg (inv_nonneg.mpr (hg_pos n x.1 x.2).le) (hE_pos n).le, ?_⟩
    rw [div_le_one (hE_pos n)]
    exact (le_abs_self _).trans ((le_csSup himg2 ⟨x.1, x.2, rfl⟩).trans (hB_le_E n))
  obtain ⟨u, φ₁, hu_lip_lim, hu_range_lim, hφ₁_mono, hunif₁⟩ :=
    exists_subseq_tendstoUniformly_of_lipschitzWith_Icc hC₀ uSeq hu_lip hu_range
  obtain ⟨v, φ₂, hv_lip_lim, hv_range_lim, hφ₂_mono, hunif₂⟩ :=
    exists_subseq_tendstoUniformly_of_lipschitzWith_Icc hC₀
      (fun k ↦ vSeq (φ₁ k)) (fun k ↦ hv_lip (φ₁ k)) (fun k ↦ hv_range (φ₁ k))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hunif_u : TendstoUniformly (fun k ↦ uSeq (φ k)) u atTop := by
    rw [Metric.tendstoUniformly_iff] at hunif₁ ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif₁ ε hε)
    exact eventually_atTop.mpr ⟨N, fun k hk x ↦ hN (φ₂ k) (hk.trans (hφ₂_mono.id_le k)) x⟩
  have hunif_v : TendstoUniformly (fun k ↦ vSeq (φ k)) v atTop := hunif₂
  have huv_zero : ∀ x, u x * v x = 0 := by
    intro x
    have hprod_eq : (fun k ↦ uSeq (φ k) x * vSeq (φ k) x) =
        fun k ↦ Real.exp (-2 * thompsonDistortion a b id (g (φ k))) := by
      ext k
      have hdg_ne : dg (φ k) x.1 ≠ 0 := (hg_pos (φ k) x.1 x.2).ne'
      simp only [uSeq, vSeq, E]
      rw [div_mul_div_comm, mul_inv_cancel₀ hdg_ne, ← Real.exp_add, one_div, ← Real.exp_neg]
      congr 1; ring
    have hprod_lim : Tendsto (fun k ↦ uSeq (φ k) x * vSeq (φ k) x) atTop (𝓝 0) := by
      rw [hprod_eq]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.neg_mul_atTop (by norm_num) (hg_div.comp hφ_mono.tendsto_atTop))
    exact tendsto_nhds_unique ((hunif_u.tendsto_at x).mul (hunif_v.tendsto_at x)) hprod_lim
  have huv_sup1 : sSup (Set.range fun x ↦ max (u x) (v x)) = 1 := by
    have hunif_max : TendstoUniformly (fun k x ↦ max (uSeq (φ k) x) (vSeq (φ k) x))
        (fun x ↦ max (u x) (v x)) atTop := by
      rw [Metric.tendstoUniformly_iff] at hunif_u hunif_v ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hunif_u ε hε)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hunif_v ε hε)
      refine eventually_atTop.mpr ⟨max N₁ N₂, fun k hk x ↦ ?_⟩
      rw [Real.dist_eq]
      exact (abs_max_sub_max_le_max _ _ _ _).trans_lt (max_lt
        (by simpa [Real.dist_eq] using hN₁ k ((le_max_left N₁ N₂).trans hk) x)
        (by simpa [Real.dist_eq] using hN₂ k ((le_max_right N₁ N₂).trans hk) x))
    have hmax_seq1 : ∀ n, sSup (Set.range fun x ↦ max (uSeq n x) (vSeq n x)) = 1 := by
      intro n
      have hbdd_m : BddAbove (Set.range fun x ↦ max (uSeq n x) (vSeq n x)) :=
        ⟨1, by rintro _ ⟨x, rfl⟩; exact max_le (hu_range n x).2 (hv_range n x).2⟩
      refine le_antisymm (csSup_le (Set.range_nonempty _)
        (by rintro _ ⟨x, rfl⟩; exact max_le (hu_range n x).2 (hv_range n x).2)) ?_
      have himg_ne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
      rcases le_total (A n) (B n) with hAB | hBA
      · have hEB : E n = B n := (hE_eq n).trans (max_eq_right hAB)
        have hcont_inv : ContinuousOn (fun y ↦ |(dg n y)⁻¹|) (Set.Icc a b) :=
          ((hdg_cont n).inv₀ fun y hy ↦ (hg_pos n y hy).ne').abs
        obtain ⟨x_m, hx_m_mem, hx_m⟩ := isCompact_Icc.exists_isMaxOn himg_ne hcont_inv
        have hbdd2 : BddAbove ((fun y ↦ |(dg n y)⁻¹|) '' Set.Icc a b) :=
          (isCompact_Icc.image_of_continuousOn hcont_inv).bddAbove
        have hB_val : B n = (dg n x_m)⁻¹ := (le_antisymm
          (csSup_le (himg_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hx_m hy))
          (le_csSup hbdd2 ⟨x_m, hx_m_mem, rfl⟩)).trans
          (abs_of_pos (inv_pos.mpr (hg_pos n x_m hx_m_mem)))
        have hv1 : vSeq n ⟨x_m, hx_m_mem⟩ = 1 := by
          simp only [vSeq, hEB, hB_val]
          exact div_self (inv_ne_zero (hg_pos n x_m hx_m_mem).ne')
        exact le_trans (by simp [hv1]) (le_csSup hbdd_m ⟨⟨x_m, hx_m_mem⟩, rfl⟩)
      · have hEA : E n = A n := (hE_eq n).trans (max_eq_left hBA)
        obtain ⟨x_m, hx_m_mem, hx_m⟩ := isCompact_Icc.exists_isMaxOn himg_ne (hdg_cont n).abs
        have hbdd1 : BddAbove ((fun y ↦ |dg n y|) '' Set.Icc a b) :=
          (isCompact_Icc.image_of_continuousOn (hdg_cont n).abs).bddAbove
        have hA_val : A n = dg n x_m := (le_antisymm
          (csSup_le (himg_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hx_m hy))
          (le_csSup hbdd1 ⟨x_m, hx_m_mem, rfl⟩)).trans
          (abs_of_pos (hg_pos n x_m hx_m_mem))
        have hu1 : uSeq n ⟨x_m, hx_m_mem⟩ = 1 := by
          simp only [uSeq, hEA, hA_val]
          exact div_self (hg_pos n x_m hx_m_mem).ne'
        exact le_trans (by simp [hu1]) (le_csSup hbdd_m ⟨⟨x_m, hx_m_mem⟩, rfl⟩)
    exact sSup_range_eq_one_of_tendstoUniformly hunif_max (fun k ↦ hmax_seq1 (φ k))
      (fun k ↦ ⟨1, by rintro _ ⟨x, rfl⟩; exact max_le (hu_range (φ k) x).2 (hv_range (φ k) x).2⟩)
      ⟨1, by rintro _ ⟨x, rfl⟩; exact max_le (hu_range_lim x).2 (hv_range_lim x).2⟩
  refine ⟨u, v, φ, hu_lip_lim, hv_lip_lim, hu_range_lim, hv_range_lim, huv_zero, huv_sup1,
    hφ_mono, fun f hf_cont hf_ne ↦ ?_⟩
  let df : Set.Icc a b → ℝ := fun x ↦ |derivWithin f (Set.Icc a b) x.1|
  have hdf_cont : Continuous df := hf_cont.abs.comp_continuous continuous_subtype_val fun x ↦ x.2
  have hdf_pos : ∀ x, 0 < df x := fun x ↦ abs_pos.mpr (hf_ne x.1 x.2)
  let S₁ : ℕ → ℝ := fun n ↦ sSup (Set.range fun x : Set.Icc a b ↦ uSeq n x / df x)
  let S₂ : ℕ → ℝ := fun n ↦ sSup (Set.range fun x : Set.Icc a b ↦ df x * vSeq n x)
  let S₁_lim : ℝ := sSup (Set.range fun x : Set.Icc a b ↦ u x / df x)
  let S₂_lim : ℝ := sSup (Set.range fun x : Set.Icc a b ↦ df x * v x)
  have hS_lim_pos : 0 < max S₁_lim S₂_lim := by
    have hcont_max : Continuous (fun x : Set.Icc a b ↦ max (u x) (v x)) :=
      hu_lip_lim.continuous.max hv_lip_lim.continuous
    obtain ⟨x_m, _, hx_m⟩ := hcomp_icc.exists_isMaxOn Set.univ_nonempty hcont_max.continuousOn
    have hbdd_m : BddAbove (Set.range fun x : Set.Icc a b ↦ max (u x) (v x)) := by
      rw [← Set.image_univ]
      exact (hcomp_icc.image_of_continuousOn hcont_max.continuousOn).bddAbove
    have hmax1 : max (u x_m) (v x_m) = 1 := by
      have : sSup (Set.range fun x : Set.Icc a b ↦ max (u x) (v x)) = max (u x_m) (v x_m) :=
        le_antisymm (csSup_le (Set.range_nonempty _)
          (by rintro _ ⟨x, rfl⟩; exact hx_m (Set.mem_univ x))) (le_csSup hbdd_m ⟨x_m, rfl⟩)
      linarith
    have hbdd₁ : BddAbove (Set.range fun x : Set.Icc a b ↦ u x / df x) := by
      rw [← Set.image_univ]
      exact (hcomp_icc.image_of_continuousOn
        (hu_lip_lim.continuous.div hdf_cont fun x ↦ (hdf_pos x).ne').continuousOn).bddAbove
    have hbdd₂ : BddAbove (Set.range fun x : Set.Icc a b ↦ df x * v x) := by
      rw [← Set.image_univ]
      exact (hcomp_icc.image_of_continuousOn
        (hdf_cont.mul hv_lip_lim.continuous).continuousOn).bddAbove
    rcases max_choice (u x_m) (v x_m) with hm | hm
    · have hu1 : u x_m = 1 := hm.symm.trans hmax1
      have hlt : 0 < S₁_lim := lt_of_lt_of_le (div_pos (by linarith) (hdf_pos x_m))
        (le_csSup hbdd₁ ⟨x_m, rfl⟩)
      exact lt_of_lt_of_le hlt (le_max_left _ _)
    · have hv1 : v x_m = 1 := hm.symm.trans hmax1
      have hlt : 0 < S₂_lim := lt_of_lt_of_le (mul_pos (hdf_pos x_m) (by linarith))
        (le_csSup hbdd₂ ⟨x_m, rfl⟩)
      exact lt_of_lt_of_le hlt (le_max_right _ _)
  have hlog_max : ∀ {x y : ℝ}, 0 < x → 0 < y →
      max (Real.log x) (Real.log y) = Real.log (max x y) := by
    intro x y hx hy
    rcases le_total x y with h | h <;> simp [h, Real.log_le_log, hx, hy]
  have hdiff_eq : ∀ n,
      thompsonDistortion a b f (g n) - thompsonDistortion a b id (g n) =
        Real.log (max (S₁ n) (S₂ n)) := by
    intro n
    have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
    have hset1 : ratioSet (fun x ↦ |dg n x|) (fun x ↦ |derivWithin f (Set.Icc a b) x|)
        (Set.Icc a b) = Set.range (fun x : Set.Icc a b ↦ |dg n x.1| / df x) := by
      ext r; simp [ratioSet_def, df]
    have hset2 : ratioSet (fun x ↦ |derivWithin f (Set.Icc a b) x|) (fun x ↦ |dg n x|)
        (Set.Icc a b) = Set.range (fun x : Set.Icc a b ↦ df x * (dg n x.1)⁻¹) := by
      ext r
      simp only [ratioSet_def, Set.mem_image, Set.mem_range, Subtype.exists]
      constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
        rw [abs_of_pos (hg_pos n x hx), div_eq_mul_inv]
    have hcont₁ : Continuous (fun x : Set.Icc a b ↦ |dg n x.1| / df x) :=
      ((hdg_cont n).abs.comp_continuous continuous_subtype_val fun x ↦ x.2).div hdf_cont
        fun x ↦ (hdf_pos x).ne'
    have hcont₂ : Continuous (fun x : Set.Icc a b ↦ df x * (dg n x.1)⁻¹) :=
      hdf_cont.mul (((hdg_cont n).inv₀ fun x hx ↦ (hg_pos n x hx).ne').comp_continuous
        continuous_subtype_val fun x ↦ x.2)
    have hbdd₁ : BddAbove (Set.range fun x : Set.Icc a b ↦ |dg n x.1| / df x) := by
      rw [← Set.image_univ]
      exact (hcomp_icc.image_of_continuousOn hcont₁.continuousOn).bddAbove
    have hbdd₂ : BddAbove (Set.range fun x : Set.Icc a b ↦ df x * (dg n x.1)⁻¹) := by
      rw [← Set.image_univ]
      exact (hcomp_icc.image_of_continuousOn hcont₂.continuousOn).bddAbove
    have hpos₁ : 0 < sSup (Set.range fun x : Set.Icc a b ↦ |dg n x.1| / df x) :=
      lt_of_lt_of_le (div_pos (abs_pos.mpr (hg_pos n a ha_mem).ne') (hdf_pos ⟨a, ha_mem⟩))
        (le_csSup hbdd₁ ⟨⟨a, ha_mem⟩, rfl⟩)
    have hpos₂ : 0 < sSup (Set.range fun x : Set.Icc a b ↦ df x * (dg n x.1)⁻¹) :=
      lt_of_lt_of_le (mul_pos (hdf_pos ⟨a, ha_mem⟩) (inv_pos.mpr (hg_pos n a ha_mem)))
        (le_csSup hbdd₂ ⟨⟨a, ha_mem⟩, rfl⟩)
    have hsSup1 : S₁ n = sSup (Set.range fun x : Set.Icc a b ↦ |dg n x.1| / df x) / E n := by
      have himg : Set.range (fun x : Set.Icc a b ↦ uSeq n x / df x) =
          (fun r ↦ r / E n) '' Set.range (fun x : Set.Icc a b ↦ |dg n x.1| / df x) := by
        ext r; simp only [uSeq, Set.mem_range, Set.mem_image, Subtype.exists]
        constructor
        · rintro ⟨x, hx, rfl⟩; refine ⟨|dg n x| / df ⟨x, hx⟩, ⟨x, hx, rfl⟩, ?_⟩
          rw [abs_of_pos (hg_pos n x hx)]; ring
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; refine ⟨x, hx, ?_⟩
          rw [abs_of_pos (hg_pos n x hx)]; ring
      rw [show S₁ n = sSup (Set.range fun x : Set.Icc a b ↦ uSeq n x / df x) from rfl,
        himg, sSup_image_div_pos (Set.range_nonempty _) hbdd₁ (hE_pos n)]
    have hsSup2 : S₂ n = sSup (Set.range fun x : Set.Icc a b ↦ df x * (dg n x.1)⁻¹) / E n := by
      have himg : Set.range (fun x : Set.Icc a b ↦ df x * vSeq n x) =
          (fun r ↦ r / E n) '' Set.range (fun x : Set.Icc a b ↦ df x * (dg n x.1)⁻¹) := by
        ext r; simp only [vSeq, Set.mem_range, Set.mem_image, Subtype.exists]
        constructor
        · rintro ⟨x, hx, rfl⟩; refine ⟨df ⟨x, hx⟩ * (dg n x)⁻¹, ⟨x, hx, rfl⟩, ?_⟩; ring
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; refine ⟨x, hx, ?_⟩; ring
      rw [show S₂ n = sSup (Set.range fun x : Set.Icc a b ↦ df x * vSeq n x) from rfl,
        himg, sSup_image_div_pos (Set.range_nonempty _) hbdd₂ (hE_pos n)]
    have hS1_pos : 0 < S₁ n := by rw [hsSup1]; exact div_pos hpos₁ (hE_pos n)
    have hS2_pos : 0 < S₂ n := by rw [hsSup2]; exact div_pos hpos₂ (hE_pos n)
    rw [thompsonDistortion_eq_max, upperThompsonDistortion, upperThompsonDistortion,
      logSupRatio_def, logSupRatio_def, supRatio_def, supRatio_def, hset1, hset2]
    have hlog_max_eq : max
        (Real.log (sSup (Set.range fun x : Set.Icc a b ↦ |dg n x.1| / df x)))
        (Real.log (sSup (Set.range fun x : Set.Icc a b ↦ df x * (dg n x.1)⁻¹))) -
        thompsonDistortion a b id (g n) =
        Real.log (max (S₁ n) (S₂ n)) := by
      rw [← hlog_max hS1_pos hS2_pos, hsSup1, hsSup2,
        Real.log_div hpos₁.ne' (hE_pos n).ne', Real.log_div hpos₂.ne' (hE_pos n).ne',
        show Real.log (E n) = thompsonDistortion a b id (g n) from Real.log_exp _]
      rcases le_total
          (Real.log (sSup (Set.range fun x : Set.Icc a b ↦ |dg n x.1| / df x)))
          (Real.log (sSup (Set.range fun x : Set.Icc a b ↦ df x * (dg n x.1)⁻¹)))
        with h | h <;> simp [h]
    exact hlog_max_eq
  have htend_S₁ : Tendsto (fun k ↦ S₁ (φ k)) atTop (𝓝 S₁_lim) :=
    tendsto_sSup_div_of_tendstoUniformly hab.le hu_lip_lim.continuous hunif_u hdf_cont hdf_pos
  have htend_S₂ : Tendsto (fun k ↦ S₂ (φ k)) atTop (𝓝 S₂_lim) :=
    tendsto_sSup_mul_of_tendstoUniformly hab.le hv_lip_lim.continuous hunif_v hdf_cont
      (fun x ↦ (hdf_pos x).le)
  have htend_log : Tendsto (fun k ↦ Real.log (max (S₁ (φ k)) (S₂ (φ k)))) atTop
      (𝓝 (Real.log (max S₁_lim S₂_lim))) :=
    (Real.continuousAt_log hS_lim_pos.ne').tendsto.comp (htend_S₁.max htend_S₂)
  have htend_ereal : Tendsto (fun k ↦
      ((thompsonDistortion a b f (g (φ k)) -
        thompsonDistortion a b id (g (φ k)) : ℝ) : EReal))
      atTop
      (𝓝 ((Real.log (max S₁_lim S₂_lim) : ℝ) : EReal)) := by
    simp_rw [hdiff_eq]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp htend_log
  have hlim_eq : ((Real.log (max S₁_lim S₂_lim) : ℝ) : EReal) =
      sSup (Set.range fun x : Set.Icc a b ↦
        max (erealLog (u x) - (Real.log (df x) : EReal))
          ((Real.log (df x) : EReal) + erealLog (v x))) := by
    have hbdd₁ : BddAbove (Set.range fun x : Set.Icc a b ↦ u x / df x) := by
      rw [← Set.image_univ]
      exact (hcomp_icc.image_of_continuousOn
        (hu_lip_lim.continuous.div hdf_cont fun x ↦ (hdf_pos x).ne').continuousOn).bddAbove
    have hbdd₂ : BddAbove (Set.range fun x : Set.Icc a b ↦ df x * v x) := by
      rw [← Set.image_univ]
      exact (hcomp_icc.image_of_continuousOn
        (hdf_cont.mul hv_lip_lim.continuous).continuousOn).bddAbove
    refine le_antisymm ?_ (sSup_le ?_)
    · rcases le_total S₁_lim S₂_lim with h12 | h21
      · have hmax : max S₁_lim S₂_lim = S₂_lim := max_eq_right h12
        have hS₂_pos : 0 < S₂_lim := hmax ▸ hS_lim_pos
        rw [hmax, coe_log_sSup_mul_eq_sSup_ereal hab.le hv_lip_lim.continuous hdf_cont hdf_pos
          hS₂_pos]
        refine sSup_le ?_
        rintro _ ⟨x, rfl⟩
        exact le_trans (le_max_right _ _) (le_sSup ⟨x, rfl⟩)
      · have hmax : max S₁_lim S₂_lim = S₁_lim := max_eq_left h21
        have hS₁_pos : 0 < S₁_lim := hmax ▸ hS_lim_pos
        rw [hmax, coe_log_sSup_div_eq_sSup_ereal hab.le hu_lip_lim.continuous hdf_cont hdf_pos
          hS₁_pos]
        refine sSup_le ?_
        rintro _ ⟨x, rfl⟩
        exact le_trans (le_max_left _ _) (le_sSup ⟨x, rfl⟩)
    · rintro _ ⟨x, rfl⟩
      refine max_le ?_ ?_
      · by_cases hux : u x ≤ 0
        · rw [erealLog_of_nonpos hux]
          have hbot : (⊥ : EReal) - (Real.log (df x) : EReal) = ⊥ := by
            rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.bot_add]
          rw [hbot]; exact bot_le
        · have hux_pos : 0 < u x := lt_of_not_ge hux
          rw [erealLog_of_pos hux_pos, ← EReal.coe_sub, ← Real.log_div hux_pos.ne' (hdf_pos x).ne',
            EReal.coe_le_coe_iff]
          exact Real.log_le_log (div_pos hux_pos (hdf_pos x))
            ((le_csSup hbdd₁ ⟨x, rfl⟩).trans (le_max_left _ _))
      · by_cases hvx : v x ≤ 0
        · rw [erealLog_of_nonpos hvx, EReal.add_bot]; exact bot_le
        · have hvx_pos : 0 < v x := lt_of_not_ge hvx
          rw [erealLog_of_pos hvx_pos, ← EReal.coe_add, ← Real.log_mul (hdf_pos x).ne' hvx_pos.ne',
            EReal.coe_le_coe_iff]
          exact Real.log_le_log (mul_pos (hdf_pos x) hvx_pos)
            ((le_csSup hbdd₂ ⟨x, rfl⟩).trans (le_max_right _ _))
  exact hlim_eq ▸ htend_ereal

end ThompsonDistortion

end Metric
