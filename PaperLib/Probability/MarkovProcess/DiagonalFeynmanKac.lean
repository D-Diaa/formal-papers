/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.FirstPassageTransience
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.MarkovProcess.PathMarginals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Diagonal Killing and Feynman–Kac Formulas for Countable-State CTMCs

For a sub-conservative $Q$-matrix $Q$ on a countable discrete state space $S$ and a nonnegative
killing rate $c : S \to [0, \infty)$, this module establishes sample-path Feynman–Kac formulas
for $Q^c(x, y) = Q(x, y) - c(x)\,\delta_{x, y}$ and constant exponential killing $Q^{(q)}$
($q \ge 0$): `ennExpNeg` and `CTMCPath.pathIntegralCost`, transition-probability, pre-lifetime
filtration, and stopping-time Feynman–Kac formulas for `Q.diagKill c hc`, and semigroup,
resolvent Laplace-transform ($1/q$ transience for $q > 0$), and stopping/hitting-time Laplace
transforms for `Q.expKill hq`.
-/

public section

open MeasureTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology Interval

namespace ProbabilityTheory

/-! ### Extended exponential factor and shared dyadic measurability helpers -/

/-- Extended exponential decay factor `x ↦ e^{-x}` on `ℝ≥0∞`, taking `⊤` to `0`. -/
noncomputable def ennExpNeg (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then 0 else ENNReal.ofReal (Real.exp (-x.toReal))
/-- Definitional unfolding of `ProbabilityTheory.ennExpNeg`. -/
lemma ennExpNeg_def (x : ℝ≥0∞) :
    ennExpNeg x = if x = ⊤ then 0 else ENNReal.ofReal (Real.exp (-x.toReal)) := by
  unfold ennExpNeg; rfl
/-- `ennExpNeg 0 = 1`. -/
@[simp] lemma ennExpNeg_zero : ennExpNeg 0 = 1 := by simp [ennExpNeg_def]
/-- `ennExpNeg ⊤ = 0`. -/
@[simp] lemma ennExpNeg_top : ennExpNeg ⊤ = 0 := by simp [ennExpNeg_def]
/-- Evaluation of `ennExpNeg` on `ENNReal.ofReal r` for `0 ≤ r`. -/
lemma ennExpNeg_ofReal {r : ℝ} (hr : 0 ≤ r) :
    ennExpNeg (ENNReal.ofReal r) = ENNReal.ofReal (Real.exp (-r)) := by
  rw [ennExpNeg_def, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]
/-- Evaluation of `ennExpNeg` on a finite nonnegative real `(r : ℝ≥0)`. -/
lemma ennExpNeg_coe (r : ℝ≥0) :
    ennExpNeg (r : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
  simpa using ennExpNeg_ofReal r.coe_nonneg
/-- Multiplicativity of `ennExpNeg`: `ennExpNeg (x + y) = ennExpNeg x * ennExpNeg y`. -/
lemma ennExpNeg_add (x y : ℝ≥0∞) : ennExpNeg (x + y) = ennExpNeg x * ennExpNeg y := by
  by_cases hx : x = ⊤; · subst hx; simp
  by_cases hy : y = ⊤; · subst hy; simp
  rw [ennExpNeg_def, ite_eq_right (ENNReal.add_ne_top.mpr ⟨hx, hy⟩), ennExpNeg_def,
    ite_eq_right hx, ennExpNeg_def, ite_eq_right hy, ENNReal.toReal_add hx hy, neg_add,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
/-- `ennExpNeg x ≤ 1` for all `x : ℝ≥0∞`. -/
lemma ennExpNeg_le_one (x : ℝ≥0∞) : ennExpNeg x ≤ 1 := by
  rw [ennExpNeg_def]; split_ifs
  · exact zero_le
  · exact ENNReal.ofReal_le_one.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
/-- `ennExpNeg` is antitone on `ℝ≥0∞`. -/
lemma ennExpNeg_antitone : Antitone ennExpNeg := fun x y hxy ↦ by
  rw [ennExpNeg_def, ennExpNeg_def]; by_cases hy : y = ⊤; · subst hy; simp
  rw [ite_eq_right hy, ite_eq_right (ne_top_of_le_ne_top hy hxy)]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_mono hy hxy)))
/-- `ennExpNeg` is continuous on `ℝ≥0∞`. -/
lemma continuous_ennExpNeg : Continuous ennExpNeg := continuous_iff_continuousAt.mpr fun x ↦ by
  by_cases hx : x = ⊤
  · subst hx; rw [ContinuousAt, ennExpNeg_top]
    refine tendsto_order.2 ⟨fun _ ha ↦ absurd ha not_lt_bot, fun ε hε ↦ ?_⟩
    have h0 : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (Real.exp (-(M : ℝ)))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
    obtain ⟨M, hM⟩ := (h0.eventually (Iio_mem_nhds hε)).exists
    filter_upwards [Ioi_mem_nhds (ENNReal.coe_lt_top (r := (M : ℝ≥0)))] with y hy
    by_cases hy_top : y = ⊤; · simpa [hy_top] using hε
    rw [← ENNReal.coe_toNNReal hy_top, ennExpNeg_coe]
    have hM_le : (M : ℝ≥0) ≤ y.toNNReal := ENNReal.coe_le_coe.mp
      (by rw [ENNReal.coe_toNNReal hy_top, ENNReal.coe_natCast]; exact hy.le)
    exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (NNReal.coe_le_coe.mpr hM_le)))).trans_lt hM
  · refine ContinuousAt.congr (f := fun y : ℝ≥0∞ ↦ ENNReal.ofReal (Real.exp (-y.toReal)))
      (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt
        ).comp (ENNReal.continuousAt_toReal hx)) ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy; rw [ennExpNeg_def, ite_eq_right hy]
/-- `ennExpNeg` is measurable on `ℝ≥0∞`. -/
@[fun_prop] lemma measurable_ennExpNeg : Measurable ennExpNeg := continuous_ennExpNeg.measurable

private lemma mem_Ioc_toNNReal_le {u : ℝ} {t : ℝ≥0} (hu : u ∈ Set.Ioc (0 : ℝ) t) :
    u.toNNReal ≤ t := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hu.1.le]; exact hu.2)
private noncomputable def dyadicCeil (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((Nat.floor (t * (2 : ℝ≥0) ^ n) + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
private lemma dyadicCeil_ge (n : ℕ) (t : ℝ≥0) : t ≤ dyadicCeil n t :=
  (le_div_iff₀ (pow_pos two_pos n)).mpr (by simpa using (Nat.lt_floor_add_one _).le)
private lemma dyadicCeil_anti (t : ℝ≥0) (n : ℕ) : dyadicCeil (n + 1) t ≤ dyadicCeil n t := by
  have hlt : t * (2 : ℝ≥0) ^ (n + 1) < ((2 * (Nat.floor (t * (2 : ℝ≥0) ^ n) + 1) : ℕ) : ℝ≥0) := by
    rw [pow_succ, ← mul_assoc, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ≥0)]
    exact mul_lt_mul_of_pos_right (by simpa using Nat.lt_floor_add_one _) two_pos
  rw [dyadicCeil, dyadicCeil, pow_succ]
  refine (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.floor_lt zero_le).mpr hlt) zero_le
    : _ ≤ ((2 * (Nat.floor (t * (2 : ℝ≥0) ^ n) + 1) : ℕ) : ℝ≥0) / _).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ≥0)]; exact mul_div_mul_right _ _ two_ne_zero
private lemma tendsto_dyadicCeil (t : ℝ≥0) : Tendsto (fun n ↦ dyadicCeil n t) atTop (𝓝 t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n ↦ t + (1 / 2 : ℝ≥0) ^ n) ?_ (dyadicCeil_ge · t) fun n ↦ ?_
  · simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num))
  · rw [dyadicCeil, Nat.cast_add, Nat.cast_one, add_div]
    exact add_le_add ((div_le_iff₀ (pow_pos (two_pos : (0 : ℝ≥0) < 2) n)).mpr
      (Nat.floor_le zero_le)) (by simp)
private lemma dyadicCeil_lt_add (t : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, dyadicCeil n t < t + δ := Filter.eventually_atTop.mp
  ((tendsto_dyadicCeil t).eventually (Iio_mem_nhds (lt_add_of_pos_right t hδ)))
private lemma measurable_natFloor_mul_pow {α : Type*} {m : MeasurableSpace α} (n : ℕ)
    {f : α → ℝ≥0} (hf : Measurable[m] f) :
    @Measurable α ℕ m _ (fun a ↦ Nat.floor (f a * (2 : ℝ≥0) ^ n)) :=
  let _ := m; (Nat.floor_mono (R := ℝ≥0)).measurable.comp (hf.mul_const ((2 : ℝ≥0) ^ n))
private lemma measurableSet_singleton_opt {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (y : Option S) : MeasurableSet ({y} : Set (Option S)) := by
  cases y with | none => exact Option.measurableSet_none | some z =>
    simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
      (measurableSet_singleton z)
private lemma measurable_option_prod_left {S α β : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace α] [MeasurableSpace β]
    {g : α × Option S → β} (hg : ∀ y : Option S, Measurable (fun u ↦ g (u, y))) : Measurable g :=
  fun U hU ↦ by
    rw [show g ⁻¹' U = ⋃ y : Option S, ((fun u ↦ g (u, y)) ⁻¹' U) ×ˢ ({y} : Set (Option S)) by
      ext ⟨u, y⟩; simp]
    exact MeasurableSet.iUnion fun y ↦ (hg y hU).prod (measurableSet_singleton_opt y)
private lemma measurable_eval_prod_cap {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (mF : MeasurableSpace (CTMCPath S)) (cap : ℝ≥0 → ℝ≥0)
    (hcap_eval : ∀ r : ℝ≥0, Measurable[mF] (fun ω : CTMCPath S ↦ ω (cap r)))
    (hcap_lim : ∀ (ω : CTMCPath S) (s : ℝ≥0),
      ∀ᶠ n in atTop, ω (cap (dyadicCeil n s)) = ω (cap s)) :
    @Measurable (CTMCPath S × ℝ) (Option S) (mF.prod inferInstance) _
      (fun p ↦ p.1 (cap p.2.toNNReal)) := fun U _ ↦ by
  let _ := mF; have hfl_m (n : ℕ) : @Measurable (CTMCPath S × ℝ) ℕ (mF.prod inferInstance) _
      (fun p ↦ Nat.floor (p.2.toNNReal * (2 : ℝ≥0) ^ n)) :=
    measurable_natFloor_mul_pow n (measurable_real_toNNReal.comp (@measurable_snd _ ℝ mF _))
  have happrox (n : ℕ) (y : Option S) :
      MeasurableSet {p : CTMCPath S × ℝ | p.1 (cap (dyadicCeil n p.2.toNNReal)) = y} := by
    rw [show {p : CTMCPath S × ℝ | p.1 (cap (dyadicCeil n p.2.toNNReal)) = y} = ⋃ k : ℕ,
        ({p | Nat.floor (p.2.toNNReal * (2 : ℝ≥0) ^ n) = k} ∩
          {p | p.1 (cap (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)) = y}) by
      ext p; simp only [dyadicCeil, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, hk, h⟩ ↦ hk ▸ h⟩]
    exact MeasurableSet.iUnion fun k ↦ (hfl_m n (measurableSet_singleton k)).inter
      (((hcap_eval _).comp (@measurable_fst _ ℝ mF _)) (measurableSet_singleton_opt y))
  rw [show (fun p : CTMCPath S × ℝ ↦ p.1 (cap p.2.toNNReal)) ⁻¹' U =
      ⋃ y ∈ U, {p : CTMCPath S × ℝ | p.1 (cap p.2.toNNReal) = y} by ext p; simp]
  refine MeasurableSet.biUnion (Set.to_countable U) fun y _ ↦ ?_
  rw [show {p : CTMCPath S × ℝ | p.1 (cap p.2.toNNReal) = y} =
      ⋃ N : ℕ, ⋂ n ≥ N, {p | p.1 (cap (dyadicCeil n p.2.toNNReal)) = y} by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hcap_lim p.1 p.2.toNNReal)
    exact ⟨fun hp ↦ ⟨N₀, fun n hn ↦ (hN₀ n hn).trans hp⟩, fun ⟨N, hN⟩ ↦
      (hN₀ (max N N₀) (le_max_right _ _)).symm.trans (hN (max N N₀) (le_max_left _ _))⟩]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦ happrox n y
private lemma measurable_eval_prod {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] : Measurable (fun p : CTMCPath S × ℝ ↦ p.1 p.2.toNNReal) := by
  refine measurable_eval_prod_cap inferInstance id CTMCPath.measurable_eval fun ω s ↦ ?_
  obtain ⟨δ, hδ, hconst⟩ := ω.right_const s; obtain ⟨N, hN⟩ := dyadicCeil_lt_add s hδ
  exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hconst _ (dyadicCeil_ge n s) (hN n hn)⟩

/-! ### Additive path integral cost on `CTMCPath S` -/
namespace CTMCPath
section PathCost
variable {S : Type*}
/-- Additive integral path cost `∫_{0}^t c(ω(u)) du` in `ℝ≥0∞` (setting `none` to `0`
and truncating negative costs via `ENNReal.ofReal`). -/
noncomputable def pathIntegralCost (c : S → ℝ) (ω : CTMCPath S) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioc (0 : ℝ) (t : ℝ),
    match ω u.toNNReal with | none => 0 | some z => ENNReal.ofReal (c z)
/-- Definitional unfolding of `ProbabilityTheory.CTMCPath.pathIntegralCost`. -/
lemma pathIntegralCost_def (c : S → ℝ) (ω : CTMCPath S) (t : ℝ≥0) :
    pathIntegralCost c ω t = ∫⁻ u in Set.Ioc (0 : ℝ) (t : ℝ),
      match ω u.toNNReal with | none => 0 | some z => ENNReal.ofReal (c z) := by
  unfold pathIntegralCost; rfl
/-- Zero-horizon path cost vanishes: `pathIntegralCost c ω 0 = 0`. -/
@[simp] lemma pathIntegralCost_zero (c : S → ℝ) (ω : CTMCPath S) :
    pathIntegralCost c ω 0 = 0 := by
  rw [pathIntegralCost_def, NNReal.coe_zero, Set.Ioc_self, setLIntegral_empty]
/-- Additivity of `pathIntegralCost` under time concatenation. -/
lemma pathIntegralCost_add (c : S → ℝ) (ω : CTMCPath S) (s t : ℝ≥0) :
    pathIntegralCost c ω (s + t) = pathIntegralCost c ω s + pathIntegralCost c (ω.shift s) t := by
  have hunion : Set.Ioc (0 : ℝ) ((s + t : ℝ≥0) : ℝ) =
      Set.Ioc (0 : ℝ) s ∪ Set.Ioc (s : ℝ) ((s + t : ℝ≥0) : ℝ) :=
    (NNReal.coe_add s t ▸ Set.Ioc_union_Ioc_eq_Ioc s.coe_nonneg
      (le_add_of_nonneg_right t.coe_nonneg)).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) s) (Set.Ioc (s : ℝ) ((s + t : ℝ≥0) : ℝ)) :=
    Set.disjoint_left.mpr fun u h1 h2 ↦ absurd (h1.2.trans_lt h2.1) (lt_irrefl u)
  rw [pathIntegralCost_def, pathIntegralCost_def, pathIntegralCost_def, hunion,
    Measure.restrict_union hdisj measurableSet_Ioc, lintegral_add_measure]; congr 1
  have he := (measurePreserving_add_left volume (s : ℝ)).setLIntegral_comp_preimage_emb
    (Homeomorph.addLeft (s : ℝ)).measurableEmbedding
    (fun u : ℝ ↦ match ω u.toNNReal with | none => 0 | some z => ENNReal.ofReal (c z))
    (Set.Ioc (s : ℝ) ((s + t : ℝ≥0) : ℝ))
  rw [(show (fun v : ℝ ↦ (s : ℝ) + v) ⁻¹' Set.Ioc (s : ℝ) ((s + t : ℝ≥0) : ℝ) =
      Set.Ioc 0 (t : ℝ) by ext v; simp [NNReal.coe_add])] at he
  refine he.symm.trans (setLIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_)
  have hnn : ((s : ℝ) + v).toNNReal = v.toNNReal + s := by
    ext; rw [NNReal.coe_add, Real.coe_toNNReal _ (add_nonneg s.coe_nonneg hv.1.le),
      Real.coe_toNNReal _ hv.1.le, add_comm]
  rw [hnn, ← shift_apply]; rfl
/-- Evaluation of `pathIntegralCost c ω t` when `ω` stays at `x` throughout `[0, t]`. -/
lemma pathIntegralCost_const_of_stay (c : S → ℝ) (ω : CTMCPath S) (t : ℝ≥0) (x : S)
    (hc : 0 ≤ c x) (hstay : ∀ u ≤ t, ω u = some x) :
    pathIntegralCost c ω t = ENNReal.ofReal (c x * t) := by
  rw [pathIntegralCost_def, setLIntegral_congr_fun (g := fun _ ↦ ENNReal.ofReal (c x))
      measurableSet_Ioc fun u hu ↦ (by
    change (match ω u.toNNReal with | none => 0 | some z => ENNReal.ofReal (c z)) = _
    rw [hstay u.toNNReal (mem_Ioc_toNNReal_le hu)]),
    setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hc]
/-- For a constant nonnegative rate `q ≥ 0` and `(t : WithTop ℝ≥0) < ω.lifetime`,
`pathIntegralCost (fun _ ↦ q) ω t = ENNReal.ofReal (q * t)`. -/
lemma pathIntegralCost_const_of_lt_lifetime (q : ℝ) (hq : 0 ≤ q) (ω : CTMCPath S) (t : ℝ≥0)
    (ht : (t : WithTop ℝ≥0) < ω.lifetime) :
    pathIntegralCost (fun _ ↦ q) ω t = ENNReal.ofReal (q * t) := by
  rw [pathIntegralCost_def, setLIntegral_congr_fun (g := fun _ ↦ ENNReal.ofReal q)
      measurableSet_Ioc fun u hu ↦ (by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((ω.isSome_iff_lt_lifetime u.toNNReal).mpr
      ((WithTop.coe_le_coe.mpr (mem_Ioc_toNNReal_le hu)).trans_lt ht))
    change (match ω u.toNNReal with | none => 0 | some _ => ENNReal.ofReal q) = _; rw [hz]),
    setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hq]
/-- `ω ↦ pathIntegralCost c ω t` is measurable with respect to `ctmcFiltration t`. -/
lemma measurable_pathIntegralCost_ctmcFiltration [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (c : S → ℝ) (t : ℝ≥0) :
    Measurable[ctmcFiltration (S := S) t] (fun ω : CTMCPath S ↦ pathIntegralCost c ω t) := by
  let mF := ctmcFiltration (S := S) t
  let val : Option S → ℝ≥0∞ := fun | none => 0 | some z => ENNReal.ofReal (c z)
  have heval_m : @Measurable (CTMCPath S × ℝ) (Option S) (mF.prod inferInstance) _
      (fun p ↦ p.1 (min p.2.toNNReal t)) := by
    refine measurable_eval_prod_cap mF (fun r ↦ min r t)
      (fun r ↦ measurable_eval_ctmcFiltration (min_le_right r t)) fun ω s ↦ ?_
    by_cases hst : t ≤ s
    · exact .of_forall fun n ↦ by
        simp [min_eq_right hst, min_eq_right (hst.trans (dyadicCeil_ge n s))]
    · obtain ⟨δ, hδ, hconst⟩ := ω.right_const s; obtain ⟨N, hN⟩ := dyadicCeil_lt_add s hδ
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
        rw [min_eq_left (lt_of_not_ge hst).le, hconst _ (le_min (dyadicCeil_ge n s)
          (lt_of_not_ge hst).le) (lt_of_le_of_lt (min_le_left _ _) (hN n hn))]⟩
  have hf_m := ((Option.measurable_iff (f := val)).mpr (measurable_of_countable _)).comp heval_m
  rw [(show (fun ω : CTMCPath S ↦ pathIntegralCost c ω t) =
      fun ω ↦ ∫⁻ u in Set.Ioc (0 : ℝ) t, val (ω (min u.toNNReal t)) by
    funext ω; rw [pathIntegralCost_def]
    exact setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      change (match ω u.toNNReal with | none => 0 | some z => ENNReal.ofReal (c z)) = _
      rw [min_eq_left (mem_Ioc_toNNReal_le hu)])]
  exact hf_m.lintegral_prod_right'
/-- `ω ↦ pathIntegralCost c ω t` is measurable on `CTMCPath S`. -/
@[fun_prop] lemma measurable_pathIntegralCost [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (c : S → ℝ) (t : ℝ≥0) :
    Measurable (fun ω : CTMCPath S ↦ pathIntegralCost c ω t) :=
  (measurable_pathIntegralCost_ctmcFiltration c t).mono (ctmcFiltration.le t) le_rfl
/-- `t ↦ pathIntegralCost c ω t` is monotone nondecreasing on `ℝ≥0`. -/
lemma pathIntegralCost_mono (c : S → ℝ) (ω : CTMCPath S) :
    Monotone (fun t : ℝ≥0 ↦ pathIntegralCost c ω t) := fun _ _ hst ↦
  lintegral_mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hst))
/-- Right-local decomposition of `pathIntegralCost` under `ω.right_const t`. -/
lemma pathIntegralCost_eq_add_of_right_const (c : S → ℝ) (ω : CTMCPath S) (t : ℝ≥0)
    {δ : ℝ≥0} (hconst : ∀ s : ℝ≥0, t ≤ s → s < t + δ → ω s = ω t)
    {r : ℝ≥0} (htr : t ≤ r) (hrδ : r < t + δ) :
    pathIntegralCost c ω r = pathIntegralCost c ω t + (match ω t with
      | none => 0 | some z => ENNReal.ofReal (c z) * ENNReal.ofReal ((r : ℝ) - t)) := by
  conv_lhs => rw [(add_tsub_cancel_of_le htr).symm, pathIntegralCost_add]
  congr 1; rw [pathIntegralCost_def]
  have hcongr : (∫⁻ u in Set.Ioc (0 : ℝ) ((r - t : ℝ≥0) : ℝ),
        match ω.shift t u.toNNReal with | none => 0 | some z => ENNReal.ofReal (c z)) =
      ∫⁻ _ in Set.Ioc (0 : ℝ) ((r - t : ℝ≥0) : ℝ),
        (match ω t with | none => 0 | some z => ENNReal.ofReal (c z)) :=
    setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      change (match (ω.shift t) u.toNNReal with | none => 0 | some z => ENNReal.ofReal (c z)) = _
      rw [shift_apply, hconst (u.toNNReal + t) le_add_self (lt_of_le_of_lt
        ((add_le_add_left (mem_Ioc_toNNReal_le hu) t).trans_eq (tsub_add_cancel_of_le htr)) hrδ)]
  change (∫⁻ u in Set.Ioc (0 : ℝ) ((r - t : ℝ≥0) : ℝ),
      match ω.shift t u.toNNReal with | none => 0 | some z => ENNReal.ofReal (c z)) = _
  rw [hcongr, setLIntegral_const, Real.volume_Ioc, sub_zero, NNReal.coe_sub htr]; cases ω t <;> simp
/-- Right-continuity of `r ↦ pathIntegralCost c ω r` as `r ↓ t`. -/
lemma tendsto_pathIntegralCost_of_right_const (c : S → ℝ) (ω : CTMCPath S) (t : ℝ≥0)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ≥0}
    (hr_ge : ∀ᶠ i in l, t ≤ r i) (hr_lim : Tendsto r l (𝓝 t)) :
    Tendsto (fun i ↦ pathIntegralCost c ω (r i)) l (𝓝 (pathIntegralCost c ω t)) := by
  obtain ⟨δ, hδ, hconst⟩ := ω.right_const t; have h0 : Tendsto (fun i ↦ match ω t with
      | none => (0 : ℝ≥0∞)
      | some z => ENNReal.ofReal (c z) * ENNReal.ofReal ((r i : ℝ) - t)) l (𝓝 0) := by
    cases ω t with | none => exact tendsto_const_nhds | some z =>
      have hof : Tendsto (fun i ↦ ENNReal.ofReal ((r i : ℝ) - t)) l (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]; exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (by simpa using ((NNReal.continuous_coe.tendsto t).comp hr_lim).sub_const (t : ℝ))
      simpa [mul_zero] using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
        hof (Or.inr ENNReal.ofReal_ne_top)
  refine (by simpa only [add_zero] using
      (tendsto_const_nhds (x := pathIntegralCost c ω t)).add h0 :
    Tendsto (fun i ↦ pathIntegralCost c ω t + match ω t with
      | none => (0 : ℝ≥0∞) | some z => ENNReal.ofReal (c z) * ENNReal.ofReal ((r i : ℝ) - t))
      l (𝓝 (pathIntegralCost c ω t))).congr' ?_
  filter_upwards [hr_ge, hr_lim.eventually (isOpen_Iio.mem_nhds (lt_add_of_pos_right t hδ))]
    with i hge hlt; exact (pathIntegralCost_eq_add_of_right_const c ω t hconst hge hlt).symm
/-- Right-continuity of `r ↦ ennExpNeg (pathIntegralCost c ω r)` as `r ↓ t`. -/
lemma tendsto_ennExpNeg_pathIntegralCost_of_right_const (c : S → ℝ) (ω : CTMCPath S) (t : ℝ≥0)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ≥0}
    (hr_ge : ∀ᶠ i in l, t ≤ r i) (hr_lim : Tendsto r l (𝓝 t)) :
    Tendsto (fun i ↦ ennExpNeg (pathIntegralCost c ω (r i))) l
      (𝓝 (ennExpNeg (pathIntegralCost c ω t))) :=
  continuous_ennExpNeg.continuousAt.tendsto.comp
    (tendsto_pathIntegralCost_of_right_const c ω t hr_ge hr_lim)
/-- Joint measurability of `(ω, t) ↦ pathIntegralCost c ω t` on `CTMCPath S × ℝ≥0`. -/
lemma measurable_pathIntegralCost_prod [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (c : S → ℝ) :
    Measurable (fun p : CTMCPath S × ℝ≥0 ↦ pathIntegralCost c p.1 p.2) := by
  let approx (n : ℕ) (p : CTMCPath S × ℝ≥0) : ℝ≥0∞ := pathIntegralCost c p.1 (dyadicCeil n p.2)
  have happrox_m (n : ℕ) : Measurable (approx n) := by
    rw [(show approx n = fun p : CTMCPath S × ℝ≥0 ↦ ∑' k : ℕ,
        if Nat.floor (p.2 * (2 : ℝ≥0) ^ n) = k then
          pathIntegralCost c p.1 (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) else 0 by
      funext p; dsimp only [approx, dyadicCeil]; simp_rw [eq_comm (a := Nat.floor _), tsum_ite_eq])]
    exact Measurable.tsum fun k ↦ Measurable.ite
      ((measurableSet_singleton k).preimage (measurable_natFloor_mul_pow n measurable_snd))
      ((measurable_pathIntegralCost c _).comp measurable_fst) measurable_const
  rw [(show (fun p : CTMCPath S × ℝ≥0 ↦ pathIntegralCost c p.1 p.2) =
      fun p ↦ ⨅ n : ℕ, approx n p by
    funext p; exact tendsto_nhds_unique
      (tendsto_pathIntegralCost_of_right_const c p.1 p.2
        (.of_forall fun n ↦ dyadicCeil_ge n p.2) (tendsto_dyadicCeil p.2))
      (tendsto_atTop_iInf (antitone_nat_of_succ_le fun n ↦
        pathIntegralCost_mono c p.1 (dyadicCeil_anti p.2 n))))]
  exact Measurable.iInf happrox_m
end PathCost
end CTMCPath

/-! ### State-dependent diagonal killing Feynman–Kac formulas -/
namespace QMatrix
section JumpSeqPureHelpers
variable {S : Type*}
private def dkEventN (n : ℕ) (t : ℝ≥0) (y : S) : Set (ℕ → ℝ≥0∞ × Option S) :=
  {h | (t : ℝ≥0∞) < jumpSeqJumpTime h (n + 1) ∧ jumpSeqToPath h t = some y}
private lemma measurable_dkJumpTime [MeasurableSpace S] (n : ℕ) :
    Measurable (fun h : ℕ → ℝ≥0∞ × Option S ↦ jumpSeqJumpTime h n) := by
  induction n with | zero => simp [measurable_const] | succ _ ih =>
    simp_rw [jumpSeqJumpTime_succ]; exact ih.add (measurable_fst.comp (measurable_pi_apply _))
private lemma measurableSet_dkEventN [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (n : ℕ) (t : ℝ≥0) (y : S) : MeasurableSet (dkEventN n t y) :=
  (measurableSet_lt measurable_const (measurable_dkJumpTime (n + 1))).inter
    ((measurableSet_singleton_opt (some y)).preimage
      ((CTMCPath.measurable_eval t).comp (measurable_jumpSeqToPath (S := S))))
private def consZero {α : Type*} (x : α) (g : ℕ → α) : ℕ → α | 0 => x | k + 1 => g k
private lemma jumpSeqJumpTime_consZero (p q : ℝ≥0∞ × Option S) (g : ℕ → ℝ≥0∞ × Option S) (m : ℕ) :
    jumpSeqJumpTime (consZero p g) m = jumpSeqJumpTime (consZero q g) m := by
  induction m with | zero => simp | succ _ ih => simp [jumpSeqJumpTime_succ, ih, consZero]
private lemma jumpSeqToPath_consZero {p q : ℝ≥0∞ × Option S} (hpq : p.2 = q.2)
    (g : ℕ → ℝ≥0∞ × Option S) : jumpSeqToPath (consZero p g) = jumpSeqToPath (consZero q g) :=
  CTMCPath.ext fun t ↦ by
    have hiff : ∀ y, jumpSeqToPath (consZero p g) t = some y ↔
        jumpSeqToPath (consZero q g) t = some y := fun y ↦ by
      have hsnd : ∀ k : ℕ, (consZero p g k).2 = (consZero q g k).2 :=
        fun | 0 => hpq | _ + 1 => rfl
      simp only [jumpSeqToPath_eq_some_iff, jumpSeqJumpTime_consZero p q g, hsnd]
    cases h1 : jumpSeqToPath (consZero p g) t <;>
      cases h2 : jumpSeqToPath (consZero q g) t <;> simp_all
private lemma jumpSeqJumpTime_shift_add_dk (h : ℕ → ℝ≥0∞ × Option S) (m : ℕ) :
    jumpSeqJumpTime h (m + 1) = (h 1).1 + jumpSeqJumpTime (fun k ↦ h (k + 1)) m := by
  induction m with | zero => simp | succ _ ih =>
    rw [jumpSeqJumpTime_succ, ih, jumpSeqJumpTime_succ, add_assoc]
private lemma jumpSeqToPath_shift_add_dk {h : ℕ → ℝ≥0∞ × Option S} {t : ℝ≥0}
    (h0 : (h 0).2 ≠ none) (hle : (h 1).1 ≤ (t : ℝ≥0∞)) {y : S} :
    jumpSeqToPath h t = some y ↔
      jumpSeqToPath (fun k ↦ h (k + 1)) (t - (h 1).1.toNNReal) = some y := by
  set u : ℝ≥0 := (h 1).1.toNNReal; have hu_coe : (u : ℝ≥0∞) = (h 1).1 :=
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hle)
  have ht_eq : (t : ℝ≥0∞) = (u : ℝ≥0∞) + ((t - u : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le (ENNReal.coe_le_coe.mp (hu_coe.symm ▸ hle))]
  simp only [jumpSeqToPath_eq_some_iff]; constructor
  · rintro ⟨_ | k, hm1, hm2, hnone, hval⟩
    · exact absurd ((by simpa [jumpSeqJumpTime_succ] using hm2 : (t : ℝ≥0∞) < (h 1).1).trans_le
        hle) (lt_irrefl _)
    · rw [jumpSeqJumpTime_shift_add_dk, ← hu_coe, ht_eq] at hm1 hm2
      exact ⟨k, (ENNReal.add_le_add_iff_left ENNReal.coe_ne_top).mp hm1,
        (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).mp hm2,
        fun j hj ↦ hnone (j + 1) (by omega), hval⟩
  · rintro ⟨k, hk1, hk2, hnone, hval⟩
    refine ⟨k + 1, ?_, ?_, fun | 0 => fun _ ↦ h0 | _ + 1 => fun h' ↦ hnone _ (by omega), hval⟩
    · rw [jumpSeqJumpTime_shift_add_dk, ← hu_coe, ht_eq]; gcongr
    · rw [jumpSeqJumpTime_shift_add_dk, ← hu_coe, ht_eq]
      exact ENNReal.add_lt_add_left ENNReal.coe_ne_top hk2
private lemma jumpSeqToPath_shift_eq {h : ℕ → ℝ≥0∞ × Option S} {u : ℝ≥0}
    (h0 : (h 0).2 ≠ none) (hu : (h 1).1 = (u : ℝ≥0∞)) :
    (jumpSeqToPath h).shift u = jumpSeqToPath (fun k ↦ h (k + 1)) :=
  CTMCPath.ext fun t ↦ by
    have hiff : ∀ y, (jumpSeqToPath h).shift u t = some y ↔
        jumpSeqToPath (fun k ↦ h (k + 1)) t = some y := fun y ↦ by
      rw [CTMCPath.shift_apply,
        jumpSeqToPath_shift_add_dk h0 (by rw [hu, ENNReal.coe_le_coe]; exact le_add_self),
        show (h 1).1.toNNReal = u from by rw [hu, ENNReal.toNNReal_coe], add_tsub_cancel_right]
    cases h1 : (jumpSeqToPath h).shift u t <;> cases h2 : jumpSeqToPath (fun k ↦ h (k + 1)) t <;>
      simp_all
private lemma jumpSeqToPath_eq_some_of_lt_h1 {x y : S} {t : ℝ≥0} {h : ℕ → ℝ≥0∞ × Option S}
    (h0 : h 0 = (0, some x)) (hlt : (t : ℝ≥0∞) < (h 1).1) :
    jumpSeqToPath h t = some y ↔ x = y := by
  rw [jumpSeqToPath_eq_of_lt (n := 0) (by simp) (by simpa [jumpSeqJumpTime_succ] using hlt)
    (fun k hk ↦ by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp [h0]), h0]
  exact ⟨Option.some.inj, congrArg some⟩
private lemma pathIntegralCost_jumpSeq_split (c : S → ℝ) (hc : ∀ x, 0 ≤ c x)
    {h : ℕ → ℝ≥0∞ × Option S} {x : S} {t : ℝ≥0} (h0 : h 0 = (0, some x))
    (hle : (h 1).1 ≤ (t : ℝ≥0∞)) :
    CTMCPath.pathIntegralCost c (jumpSeqToPath h) t = ENNReal.ofReal (c x * (h 1).1.toNNReal) +
      CTMCPath.pathIntegralCost c (jumpSeqToPath (fun k ↦ h (k + 1))) (t - (h 1).1.toNNReal) := by
  set u : ℝ≥0 := (h 1).1.toNNReal; have hu_coe : (u : ℝ≥0∞) = (h 1).1 :=
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hle)
  have hut : u ≤ t := ENNReal.coe_le_coe.mp (hu_coe.symm ▸ hle)
  rw [show t = u + (t - u) from (add_tsub_cancel_of_le hut).symm, CTMCPath.pathIntegralCost_add,
    jumpSeqToPath_shift_eq (by simp [h0]) hu_coe.symm, CTMCPath.pathIntegralCost_def,
    add_tsub_cancel_of_le hut, ← setLIntegral_congr Ioo_ae_eq_Ioc,
    setLIntegral_congr_fun (g := fun _ ↦ ENNReal.ofReal (c x)) measurableSet_Ioo fun v hv ↦ by
      have hvt : (v.toNNReal : ℝ≥0∞) < jumpSeqJumpTime h 1 := by
        rw [jumpSeqJumpTime_succ, jumpSeqJumpTime_zero, zero_add, ← hu_coe,
          ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hv.1.le]; exact hv.2
      change (match jumpSeqToPath h v.toNNReal with
        | none => 0 | some z => ENNReal.ofReal (c z)) = _
      rw [jumpSeqToPath_eq_of_lt (n := 0) (by simp) hvt
        (fun k hk ↦ by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp [h0]), h0],
    setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (hc x)]
end JumpSeqPureHelpers

section DiagKillFeynmanKac
variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

private lemma lintegral_markovChainKernel_eq_jumpSeqLaw (p : ℝ≥0∞ × Option S)
    {F : (ℕ → ℝ≥0∞ × Option S) → ℝ≥0∞} (hF : Measurable F)
    (hF_eq : ∀ g : ℕ → ℝ≥0∞ × Option S, F (consZero p g) = F (consZero (0, p.2) g)) :
    ∫⁻ g, F g ∂(Q.jumpHoldKernel.markovChainKernel p) = ∫⁻ g, F g ∂(Q.jumpSeqLaw p.2) := by
  rw [Kernel.markovChainKernel_apply]
  set P₁ := markovChainLaw (Measure.dirac p) Q.jumpHoldKernel; set P₂ := Q.jumpSeqLaw p.2
  have hsing : MeasurableSet ({p} : Set (ℝ≥0∞ × Option S)) := Set.singleton_prod_singleton ▸
    (measurableSet_singleton p.1).prod (measurableSet_singleton_opt p.2)
  have hp0 : ∀ᵐ g ∂P₁, g 0 = p := by
    rw [ae_iff, show {g : ℕ → ℝ≥0∞ × Option S | ¬ g 0 = p} = (fun g ↦ g 0) ⁻¹' ({p}ᶜ) from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) hsing.compl,
      markovChainLaw_map_eval_zero (Measure.dirac p) Q.jumpHoldKernel,
      Measure.dirac_apply' _ hsing.compl]; simp
  have hmap (q : ℝ≥0∞ × Option S) :
      (markovChainLaw (Measure.dirac q) Q.jumpHoldKernel).map (TauCeti.Probability.shift _) =
        markovChainLaw (Q.jumpHoldKernel q) Q.jumpHoldKernel := by
    simpa [Measure.dirac_bind (Kernel.measurable _)] using
      Measure.markovChainLaw_map_shift_iterate (Measure.dirac q) Q.jumpHoldKernel 1
  have hm := TauCeti.Probability.measurable_shift (α := ℝ≥0∞ × Option S)
  have hmc (q : ℝ≥0∞ × Option S) : Measurable (consZero q) :=
    measurable_pi_iff.mpr fun | 0 => measurable_const | _ + 1 => measurable_pi_apply _
  calc ∫⁻ g, F g ∂P₁ = ∫⁻ g, F (consZero p (TauCeti.Probability.shift _ g)) ∂P₁ :=
        lintegral_congr_ae (hp0.mono fun g h0 ↦ by
          conv_lhs => rw [show g = consZero p (TauCeti.Probability.shift _ g) from
            funext fun | 0 => h0 | _ + 1 => rfl])
    _ = ∫⁻ g', F (consZero p g') ∂(P₁.map (TauCeti.Probability.shift _)) :=
        (lintegral_map (hF.comp (hmc p)) hm).symm
    _ = ∫⁻ g', F (consZero (0, p.2) g') ∂(P₂.map (TauCeti.Probability.shift _)) := by
        dsimp only [P₁, P₂]; rw [jumpSeqLaw_def, hmap p, hmap (0, p.2), Q.jumpHoldKernel_apply,
          Q.jumpHoldKernel_apply]; exact lintegral_congr hF_eq
    _ = ∫⁻ g, F (consZero (0, p.2) (TauCeti.Probability.shift _ g)) ∂P₂ :=
        lintegral_map (hF.comp (hmc (0, p.2))) hm
    _ = ∫⁻ g, F g ∂P₂ := lintegral_congr_ae ((Q.ctmcLaw_jumpSeq_ae_eval_zero p.2).mono
        fun g h0 ↦ by conv_rhs => rw [show g = consZero (0, p.2) (TauCeti.Probability.shift _ g)
          from funext fun | 0 => h0 | _ + 1 => rfl])
private lemma jumpSeqLaw_step_one_dk (x : Option S) :
    (Q.jumpSeqLaw x).map (fun h ↦ h 1) = (Q.holdMeasure x).prod (Q.jumpStateMeasure x) := by
  rw [jumpSeqLaw_def, Measure.markovChainLaw_map_eval (Measure.dirac (0, x)) Q.jumpHoldKernel 1,
    pow_one, Measure.dirac_bind (Kernel.measurable _)]; simp [Q.jumpHoldKernel_apply]
private lemma jumpSeqLaw_eval_one_shift_lintegral (x : S)
    {Ψ : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ h, Ψ (h 1, fun k ↦ h (k + 1)) ∂(Q.jumpSeqLaw (some x)) =
      ∫⁻ p, ∫⁻ g, Ψ (p, g) ∂(Q.jumpHoldKernel.markovChainKernel p)
        ∂((Q.holdMeasure (some x)).prod (Q.jumpStateMeasure (some x))) := by
  let proj : (Fin 2 → ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) →
      (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) := fun q ↦ (q.1 (Fin.last 1), q.2)
  have hproj : Measurable proj :=
    ((measurable_pi_apply (Fin.last 1)).comp measurable_fst).prodMk measurable_snd
  have hpref : Measurable (fun h : ℕ → ℝ≥0∞ × Option S ↦ fun i : Fin 2 ↦ h i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmap_last : ((Q.jumpSeqLaw (some x)).map fun h (i : Fin 2) ↦ h i.1).map
      (fun w ↦ w (Fin.last 1)) = (Q.holdMeasure (some x)).prod (Q.jumpStateMeasure (some x)) := by
    rw [Measure.map_map (measurable_pi_apply (Fin.last 1)) hpref]; exact Q.jumpSeqLaw_step_one_dk _
  change ∫⁻ h, (Ψ ∘ proj) (fun i : Fin 2 ↦ h i.1, fun k ↦ h (k + 1)) ∂(Q.jumpSeqLaw (some x)) = _
  rw [← lintegral_map (hΨ.comp hproj)
      (hpref.prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))),
    (show (fun h : ℕ → ℝ≥0∞ × Option S ↦ (fun i : Fin 2 ↦ h i.1, fun k ↦ h (k + 1))) =
        fun h ↦ (fun i : Fin 2 ↦ h i.1, (TauCeti.Probability.shift (ℝ≥0∞ × Option S))^[1] h) from
      funext fun h ↦ Prod.ext rfl (funext fun k ↦ by simp [TauCeti.Probability.shift_apply])),
    jumpSeqLaw_def, Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd _ _ 1,
    Measure.lintegral_compProd (hΨ.comp hproj), ← jumpSeqLaw_def, ← hmap_last]
  simp_rw [Kernel.comap_apply, Function.comp_apply, proj]
  exact (lintegral_map (Measurable.lintegral_kernel_prod_right' hΨ)
    (measurable_pi_apply (Fin.last 1))).symm
omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma holdMeasure_lintegral_Iic_coe_dk (x : S) (t : ℝ≥0) {f : ℝ≥0∞ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ u in Set.Iic (t : ℝ≥0∞), f u ∂(Q.holdMeasure (some x)) = ∫⁻ u in Set.Ioo (0 : ℝ) t,
      ENNReal.ofReal (Q.totalRate x * Real.exp (-Q.totalRate x * u)) * f (ENNReal.ofReal u) := by
  rcases eq_or_lt_of_le (Q.totalRate_nonneg x) with h0 | hpos
  · rw [setLIntegral_measure_zero _ _ (by
        rw [Q.holdMeasure_of_totalRate_eq_zero h0.symm, Measure.dirac_apply' _ measurableSet_Iic]
        simp), ← h0]; simp
  · rw [Q.holdMeasure_of_totalRate_pos hpos, ← lintegral_indicator measurableSet_Iic,
      lintegral_map (hf.indicator measurableSet_Iic) ENNReal.measurable_ofReal]
    change ∫⁻ a, ((Set.Iic (t : ℝ≥0∞)).indicator f ∘ ENNReal.ofReal) a
      ∂(volume.withDensity (fun u ↦ ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) u))) = _
    rw [lintegral_withDensity_eq_lintegral_mul volume
      (Measurable.ennreal_ofReal (measurable_exponentialPDFReal (Q.totalRate x)))
      ((hf.indicator measurableSet_Iic).comp ENNReal.measurable_ofReal)]
    simp_rw [Pi.mul_apply, Function.comp_apply]
    rw [← lintegral_add_compl _ (measurableSet_Ioo (a := (0 : ℝ)) (b := t)),
      (show ∫⁻ u in (Set.Ioo (0 : ℝ) t)ᶜ, ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) u) *
          (Set.Iic (t : ℝ≥0∞)).indicator f (ENNReal.ofReal u) = 0 by
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ u : ℝ ∂volume, u ≠ 0),
          ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ u : ℝ ∂volume, u ≠ (t : ℝ)),
          ae_restrict_mem measurableSet_Ioo.compl] with u hu0 hut hu_out
        rcases lt_or_gt_of_ne hu0 with hneg | hpos_u
        · change exponentialPDF (Q.totalRate x) u * _ = _; rw [exponentialPDF_of_neg hneg, zero_mul]
        · rw [Set.indicator_of_notMem (by
            simp only [Set.mem_Iic, not_le, ← ENNReal.ofReal_coe_nnreal]
            exact (ENNReal.ofReal_lt_ofReal_iff hpos_u).mpr
              (lt_of_le_of_ne (not_lt.mp fun h ↦ hu_out ⟨hpos_u, h⟩) hut.symm)), mul_zero]),
      add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hexp : ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) u) =
        ENNReal.ofReal (Q.totalRate x * Real.exp (-Q.totalRate x * u)) := by
      change exponentialPDF (Q.totalRate x) u = _; rw [exponentialPDF_of_nonneg hu.1.le, neg_mul]
    rw [hexp, Set.indicator_of_mem (by
      rw [Set.mem_Iic, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hu.2.le)]
omit [Countable S] [MeasurableSingletonClass S] in
private lemma jumpStateMeasure_lintegral_dk (x : S) {g : Option S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y', g y' ∂(Q.jumpStateMeasure (some x)) =
      if Q.totalRate x = 0 then g (some x)
      else ENNReal.ofReal (Q.cemeteryRate x / Q.totalRate x) * g none +
        ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
          (ENNReal.ofReal (Q x z / Q.totalRate x) * g (some z)) := by
  by_cases h0 : Q.totalRate x = 0
  · rw [ite_eq_left h0, Q.jumpStateMeasure_of_totalRate_eq_zero h0, lintegral_dirac' _ hg]
  · rw [ite_eq_right h0,
      Q.jumpStateMeasure_of_totalRate_pos (lt_of_le_of_ne (Q.totalRate_nonneg x) (Ne.symm h0)),
      lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hg, lintegral_sum_measure]
    congr 1; refine tsum_congr fun z ↦ ?_; rw [lintegral_smul_measure, lintegral_dirac' _ hg]
    by_cases hzx : z = x; · subst hzx; simp
    · rw [Set.indicator_of_mem (by simp [hzx]), ite_eq_right hzx, smul_eq_mul]
private lemma measurableSet_dkEventN_prod (n : ℕ) (t : ℝ≥0) (y : S) :
    MeasurableSet {q : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) |
      q.1.1 ≤ (t : ℝ≥0∞) ∧ q.2 ∈ dkEventN (S := S) n (t - q.1.1.toNNReal) y} := by
  have hm_sub : Measurable (fun q : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) ↦
      t - q.1.1.toNNReal) :=
    measurable_const.sub (ENNReal.measurable_toNNReal.comp (measurable_fst.comp measurable_fst))
  have hev_m : Measurable (fun q : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) ↦
      jumpSeqToPath q.2 (t - q.1.1.toNNReal)) := by
    rw [(show (fun q : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) ↦
          jumpSeqToPath q.2 (t - q.1.1.toNNReal)) = (fun p : CTMCPath S × ℝ ↦ p.1 p.2.toNNReal) ∘
          (fun q ↦ (jumpSeqToPath q.2, ((t - q.1.1.toNNReal : ℝ≥0) : ℝ))) from
      funext fun q ↦ by simp [Real.toNNReal_coe])]
    exact measurable_eval_prod.comp (((measurable_jumpSeqToPath (S := S)).comp
      measurable_snd).prodMk (NNReal.continuous_coe.measurable.comp hm_sub))
  exact (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter
    ((measurableSet_lt (ENNReal.continuous_coe.measurable.comp hm_sub)
      ((measurable_dkJumpTime (n + 1)).comp measurable_snd)).inter
      ((measurableSet_singleton_opt (some y)).preimage hev_m))
private lemma diagKill_nojump_lintegral (c : S → ℝ) (hc : ∀ x, 0 ≤ c x) (t : ℝ≥0) (x y : S)
    [Decidable (x = y)] :
    (∫⁻ h in {h : ℕ → ℝ≥0∞ × Option S | x = y ∧ (t : ℝ≥0∞) < (h 1).1},
      ennExpNeg (CTMCPath.pathIntegralCost c (jumpSeqToPath h) t) ∂(Q.jumpSeqLaw (some x))) =
    if x = y then ENNReal.ofReal (Real.exp (-(Q.diagKill c hc).totalRate x * t)) else 0 := by
  have hm1 : Measurable (fun h : ℕ → ℝ≥0∞ × Option S ↦ h 1) := measurable_pi_apply 1
  have hm_set : MeasurableSet {h : ℕ → ℝ≥0∞ × Option S | x = y ∧ (t : ℝ≥0∞) < (h 1).1} := by
    by_cases hxy : x = y
    · simpa [hxy] using measurableSet_lt measurable_const (measurable_fst.comp hm1)
    · simp [hxy]
  have hae : (fun h : ℕ → ℝ≥0∞ × Option S ↦
        ennExpNeg (CTMCPath.pathIntegralCost c (jumpSeqToPath h) t)) =ᵐ[
          (Q.jumpSeqLaw (some x)).restrict {h | x = y ∧ (t : ℝ≥0∞) < (h 1).1}]
      fun _ ↦ ENNReal.ofReal (Real.exp (-c x * t)) := by
    filter_upwards [ae_restrict_of_ae (Q.ctmcLaw_jumpSeq_ae_eval_zero (some x)),
      ae_restrict_mem hm_set] with h h0 hh
    rw [CTMCPath.pathIntegralCost_const_of_stay c (jumpSeqToPath h) t x (hc x) fun s hst ↦
        (jumpSeqToPath_eq_some_of_lt_h1 h0
          (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) hh.2)).mpr rfl,
      ennExpNeg_ofReal (mul_nonneg (hc x) t.coe_nonneg), neg_mul]
  rw [lintegral_congr_ae hae, setLIntegral_const]; by_cases hxy : x = y
  · subst hxy; rw [ite_eq_left rfl]; simp only [true_and]
    rw [show {h : ℕ → ℝ≥0∞ × Option S | (t : ℝ≥0∞) < (h 1).1} =
        (fun h ↦ h 1) ⁻¹' (Set.Ioi (t : ℝ≥0∞) ×ˢ (Set.univ : Set (Option S))) by ext h; simp,
      ← Measure.map_apply hm1 (measurableSet_Ioi.prod MeasurableSet.univ),
      Q.jumpSeqLaw_step_one_dk (some x), Measure.prod_prod, measure_univ, mul_one,
      Q.holdMeasure_Ioi_coe x t, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      Q.diagKill_totalRate c hc x]; congr 2; ring
  · rw [ite_eq_right hxy, (show {h : ℕ → ℝ≥0∞ × Option S | x = y ∧ (t : ℝ≥0∞) < (h 1).1} = ∅ by
      ext h; simp [hxy]), measure_empty, mul_zero]
private lemma diagKill_firstJump_prod_lintegral (c : S → ℝ) (hc : ∀ x, 0 ≤ c x)
    (n : ℕ) (t : ℝ≥0) (x y : S) :
    ∫⁻ p, (if p.1 ≤ (t : ℝ≥0∞) then (match p.2 with
        | none => (0 : ℝ≥0∞) | some z => ENNReal.ofReal (Real.exp (-c x * p.1.toNNReal)) *
            (Q.diagKill c hc).transProbStep n (t - p.1.toNNReal) z y)
        else 0) ∂((Q.holdMeasure (some x)).prod (Q.jumpStateMeasure (some x))) =
    ∫⁻ u in Set.Ioo (0 : ℝ) t, ENNReal.ofReal (Real.exp (-(Q.diagKill c hc).totalRate x * u)) *
      ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
        (ENNReal.ofReal ((Q.diagKill c hc) x z) *
          (Q.diagKill c hc).transProbStep n (t - u.toNNReal) z y) := by
  classical
  let Q' := Q.diagKill c hc
  let Φ : ℝ≥0∞ → Option S → ℝ≥0∞ := fun u y' ↦ if u ≤ (t : ℝ≥0∞) then match y' with
    | none => 0
    | some z => ENNReal.ofReal (Real.exp (-c x * u.toNNReal)) *
        Q'.transProbStep n (t - u.toNNReal) z y
    else 0
  have hm_exp : Measurable (fun u : ℝ≥0∞ ↦ ENNReal.ofReal (Real.exp (-c x * u.toNNReal))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (NNReal.continuous_coe.measurable.comp ENNReal.measurable_toNNReal)))
  have hm_ker : Measurable (fun p : ℝ≥0∞ × Option S ↦ Φ p.1 p.2) :=
    measurable_option_prod_left fun
      | none => Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const measurable_const
      | some z => Measurable.ite (measurableSet_le measurable_id measurable_const)
          (hm_exp.mul ((Q'.measurable_transProbStep n z y).comp
            (measurable_const.sub ENNReal.measurable_toNNReal))) measurable_const
  change ∫⁻ p, Φ p.1 p.2 ∂((Q.holdMeasure (some x)).prod (Q.jumpStateMeasure (some x))) = _
  rw [lintegral_prod _ hm_ker.aemeasurable]
  rcases eq_or_lt_of_le (Q.totalRate_nonneg x) with h0 | hpos
  · rw [Q.holdMeasure_of_totalRate_eq_zero h0.symm, lintegral_dirac' _ hm_ker.lintegral_prod_right',
      (lintegral_congr fun _ ↦ ite_eq_right (not_le.mpr ENNReal.coe_lt_top)).trans lintegral_zero]
    symm; refine (setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_).trans lintegral_zero
    rw [tsum_eq_zero_iff.mpr fun z ↦ ?_, mul_zero]; by_cases hzx : z = x; · simp [hzx]
    have hq := Q.abs_entry_le_totalRate x z; rw [← h0, abs_nonpos_iff] at hq
    rw [ite_eq_right hzx, show Q' x z = 0 from Q.diagKill_of_ne c hc (Ne.symm hzx) ▸ hq,
      ENNReal.ofReal_zero, zero_mul]
  · let inner (u : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-c x * u.toNNReal)) *
      ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
        (ENNReal.ofReal (Q x z / Q.totalRate x) * Q'.transProbStep n (t - u.toNNReal) z y)
    have heq_in : (fun u : ℝ≥0∞ ↦ ∫⁻ y', Φ u y' ∂(Q.jumpStateMeasure (some x))) =
        (Set.Iic (t : ℝ≥0∞)).indicator inner := by
      ext u; by_cases hu : u ≤ (t : ℝ≥0∞)
      · rw [Set.indicator_of_mem hu, lintegral_congr fun y' ↦ ite_eq_left hu,
          Q.jumpStateMeasure_lintegral_dk x
            (Option.measurable_iff.mpr (measurable_of_countable _)),
          ite_eq_right hpos.ne', mul_zero, zero_add]
        dsimp only [inner]; conv_rhs => rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun z ↦ ?_; by_cases hzx : z = x <;> [simp [hzx]; (simp [hzx]; ring)]
      · rw [Set.indicator_of_notMem hu, lintegral_congr fun y' ↦ ite_eq_right hu, lintegral_zero]
    have hf_m : Measurable inner := hm_exp.mul (Measurable.tsum fun z ↦ by
      by_cases hzx : z = x; · simp only [hzx, ↓reduceIte]; exact measurable_const
      · simp only [hzx, ↓reduceIte]; exact measurable_const.mul
          ((Q'.measurable_transProbStep n z y).comp
            (measurable_const.sub ENNReal.measurable_toNNReal)))
    rw [heq_in, lintegral_indicator measurableSet_Iic, Q.holdMeasure_lintegral_Iic_coe_dk x t hf_m]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_nn : (ENNReal.ofReal u).toNNReal = u.toNNReal := by
      conv_lhs => rw [← Real.coe_toNNReal u hu.1.le, ENNReal.ofReal_coe_nnreal,
        ENNReal.toNNReal_coe]
    dsimp only [inner]; rw [← mul_assoc, ← ENNReal.tsum_mul_left]
    conv_rhs => rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z ↦ ?_; by_cases hzx : z = x; · simp [hzx]
    simp only [hzx, ↓reduceIte, hu_nn, Real.coe_toNNReal _ hu.1.le, ← mul_assoc,
      Q.diagKill_of_ne c hc (Ne.symm hzx), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Q.totalRate_nonneg x) (Real.exp_nonneg _)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Q.totalRate_nonneg x) (Real.exp_nonneg _))
        (Real.exp_nonneg _))]
    refine congrArg (fun r ↦ ENNReal.ofReal r * Q'.transProbStep n (t - u.toNNReal) z y) ?_
    have hmul : Q.totalRate x * Real.exp (-Q.totalRate x * u) * Real.exp (-c x * u) *
        (Q x z / Q.totalRate x) = Real.exp (-Q.totalRate x * u) * Real.exp (-c x * u) * Q x z :=
      by field_simp [hpos.ne']
    rw [hmul, ← Real.exp_add, Q.diagKill_totalRate c hc x]; congr 2; ring
private lemma diagKill_eventN_succ_ae (t : ℝ≥0) (n : ℕ) (x y : S) :
    dkEventN (S := S) (n + 1) t y =ᵐ[Q.jumpSeqLaw (some x)]
      ({h | x = y ∧ (t : ℝ≥0∞) < (h 1).1} ∪ {h | (h 1).1 ≤ (t : ℝ≥0∞) ∧
        (fun k ↦ h (k + 1)) ∈ dkEventN (S := S) n (t - (h 1).1.toNNReal) y}) := by
  filter_upwards [Q.ctmcLaw_jumpSeq_ae_eval_zero (some x)] with h h0
  simp only [dkEventN, Set.mem_ofPred_eq, Set.mem_union]
  rcases lt_or_ge (t : ℝ≥0∞) (h 1).1 with hlt | hle
  · have hle2 : (t : ℝ≥0∞) < jumpSeqJumpTime h (n + 1 + 1) := lt_of_lt_of_le
      (by simpa [jumpSeqJumpTime_succ, jumpSeqJumpTime_zero] using hlt)
      (jumpSeqJumpTime_mono h (Nat.succ_le_succ (Nat.zero_le _)))
    exact ⟨fun ⟨_, hp⟩ ↦ Or.inl ⟨(jumpSeqToPath_eq_some_of_lt_h1 h0 hlt).mp hp, hlt⟩,
      fun h' ↦ h'.elim (fun ⟨rfl, _⟩ ↦ ⟨hle2, (jumpSeqToPath_eq_some_of_lt_h1 h0 hlt).mpr rfl⟩)
        fun ⟨hle', _⟩ ↦ absurd hlt (not_lt.mpr hle')⟩
  · have h1ne := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
    have ht_eq : (t : ℝ≥0∞) = ((h 1).1.toNNReal : ℝ≥0∞) +
        ((t - (h 1).1.toNNReal : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, add_tsub_cancel_of_le
        (ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal h1ne).symm ▸ hle))]
    have htime : (t : ℝ≥0∞) < jumpSeqJumpTime h (n + 1 + 1) ↔
        ((t - (h 1).1.toNNReal : ℝ≥0) : ℝ≥0∞) <
          jumpSeqJumpTime (fun k ↦ h (k + 1)) (n + 1) := by
      rw [jumpSeqJumpTime_shift_add_dk, ← ENNReal.coe_toNNReal h1ne, ht_eq]
      exact ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top
    have hpath := jumpSeqToPath_shift_add_dk (by simp [h0]) hle (y := y)
    exact ⟨fun ⟨ht', hp⟩ ↦ Or.inr ⟨hle, htime.mp ht', hpath.mp hp⟩, fun h' ↦ h'.elim
      (fun ⟨_, hlt⟩ ↦ absurd hlt (not_lt.mpr hle))
      fun ⟨_, ht', hp⟩ ↦ ⟨htime.mpr ht', hpath.mpr hp⟩⟩
private lemma diagKill_transProbStep_eq (c : S → ℝ) (hc : ∀ x, 0 ≤ c x) :
    ∀ (n : ℕ) (t : ℝ≥0) (x y : S), (∫⁻ h in dkEventN n t y,
      ennExpNeg (CTMCPath.pathIntegralCost c (jumpSeqToPath h) t) ∂(Q.jumpSeqLaw (some x))) =
        (Q.diagKill c hc).transProbStep n t x y := by
  classical
  let Q' := Q.diagKill c hc
  let cost (h : ℕ → ℝ≥0∞ × Option S) (s : ℝ≥0) :=
    ennExpNeg (CTMCPath.pathIntegralCost c (jumpSeqToPath h) s)
  intro n; induction n with
  | zero =>
      intro t x y; have hae : dkEventN (S := S) 0 t y =ᵐ[Q.jumpSeqLaw (some x)]
          {h | x = y ∧ (t : ℝ≥0∞) < (h 1).1} := by
        filter_upwards [Q.ctmcLaw_jumpSeq_ae_eval_zero (some x)] with h h0
        rcases lt_or_ge (t : ℝ≥0∞) (h 1).1 with hlt | hle
        · simp only [dkEventN, Set.mem_ofPred_eq, hlt, true_and, and_true,
            (by simpa [jumpSeqJumpTime_succ] using hlt : (t : ℝ≥0∞) < jumpSeqJumpTime h 1)]
          exact jumpSeqToPath_eq_some_of_lt_h1 h0 hlt
        · simp [dkEventN, jumpSeqJumpTime_succ, not_lt.mpr hle]
      rw [setLIntegral_congr hae, Q.diagKill_nojump_lintegral c hc, transProbStep_zero]
  | succ n ih =>
      intro t x y; let E₀ : Set (ℕ → ℝ≥0∞ × Option S) := {h | x = y ∧ (t : ℝ≥0∞) < (h 1).1}
      let E₁ : Set (ℕ → ℝ≥0∞ × Option S) := {h | (h 1).1 ≤ (t : ℝ≥0∞) ∧
        (fun k ↦ h (k + 1)) ∈ dkEventN (S := S) n (t - (h 1).1.toNNReal) y}
      let Ψ : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) → ℝ≥0∞ := fun q ↦
        if q.1.1 ≤ (t : ℝ≥0∞) ∧ q.2 ∈ dkEventN (S := S) n (t - q.1.1.toNNReal) y then
          ENNReal.ofReal (Real.exp (-c x * q.1.1.toNNReal)) * cost q.2 (t - q.1.1.toNNReal) else 0
      have hΨ_meas : Measurable Ψ := Measurable.ite (measurableSet_dkEventN_prod n t y)
        ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
          (NNReal.continuous_coe.measurable.comp (ENNReal.measurable_toNNReal.comp
            (measurable_fst.comp measurable_fst)))))).mul (measurable_ennExpNeg.comp
          ((CTMCPath.measurable_pathIntegralCost_prod c).comp
            (((measurable_jumpSeqToPath (S := S)).comp measurable_snd).prodMk
              (measurable_const.sub
                (ENNReal.measurable_toNNReal.comp (measurable_fst.comp measurable_fst)))))))
        measurable_const
      have hE₁_m : MeasurableSet E₁ := (measurableSet_dkEventN_prod n t y).preimage
        ((measurable_pi_apply 1).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
          : Measurable fun h : ℕ → ℝ≥0∞ × Option S ↦ (h 1, fun k ↦ h (k + 1)))
      have hpart2 : (∫⁻ h in E₁, cost h t ∂(Q.jumpSeqLaw (some x))) =
          ∫⁻ u in Set.Ioo (0 : ℝ) t, ENNReal.ofReal (Real.exp (-Q'.totalRate x * u)) *
            ∑' z : S, @ite _ (z = x) (Classical.propDecidable _) 0
              (ENNReal.ofReal (Q' x z) * Q'.transProbStep n (t - u.toNNReal) z y) := by
        have hae_E₁ : E₁.indicator (fun h ↦ cost h t) =ᵐ[Q.jumpSeqLaw (some x)]
            fun h ↦ Ψ (h 1, fun k ↦ h (k + 1)) := by
          filter_upwards [Q.ctmcLaw_jumpSeq_ae_eval_zero (some x)] with h h0; by_cases hh : h ∈ E₁
          · rw [Set.indicator_of_mem hh]; dsimp only [Ψ, cost]
            rw [ite_eq_left (⟨hh.1, hh.2⟩ : (h 1).1 ≤ (t : ℝ≥0∞) ∧ _),
              pathIntegralCost_jumpSeq_split c hc h0 hh.1, ennExpNeg_add,
              ennExpNeg_ofReal (mul_nonneg (hc x) (h 1).1.toNNReal.coe_nonneg), neg_mul]
          · rw [Set.indicator_of_notMem hh]; exact (ite_eq_right hh).symm
        rw [← lintegral_indicator hE₁_m, lintegral_congr_ae hae_E₁,
          Q.jumpSeqLaw_eval_one_shift_lintegral x hΨ_meas]
        simp_rw [(show ∀ p : ℝ≥0∞ × Option S,
            (∫⁻ g, Ψ (p, g) ∂(Q.jumpHoldKernel.markovChainKernel p)) =
              if p.1 ≤ (t : ℝ≥0∞) then (match p.2 with
                | none => 0 | some z => ENNReal.ofReal (Real.exp (-c x * p.1.toNNReal)) *
                    Q'.transProbStep n (t - p.1.toNNReal) z y) else 0 from fun p ↦ by
          by_cases hle : p.1 ≤ (t : ℝ≥0∞); swap; · simp [Ψ, hle]
          simp only [hle, ↓reduceIte]
          have hΨp_eq : ∀ g, Ψ (p, consZero p g) = Ψ (p, consZero (0, p.2) g) := fun g ↦ by
            have hj := jumpSeqToPath_consZero (p := p) (q := (0, p.2)) rfl g
            have hmem : consZero p g ∈ dkEventN (S := S) n (t - p.1.toNNReal) y ↔
                consZero (0, p.2) g ∈ dkEventN (S := S) n (t - p.1.toNNReal) y := by
              simp only [dkEventN, Set.mem_ofPred_eq, jumpSeqJumpTime_consZero p (0, p.2) g, hj]
            dsimp only [Ψ, cost]; by_cases h1 : p.1 ≤ (t : ℝ≥0∞) ∧
                consZero p g ∈ dkEventN (S := S) n (t - p.1.toNNReal) y
            · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, hmem.mp h1.2⟩, hj]
            · rw [ite_eq_right h1, ite_eq_right fun ⟨a, b⟩ ↦ h1 ⟨a, hmem.mpr b⟩]
          rw [Q.lintegral_markovChainKernel_eq_jumpSeqLaw (F := fun g ↦ Ψ (p, g)) p
            (hΨ_meas.comp (measurable_const.prodMk measurable_id)) hΨp_eq]
          cases hp2 : p.2 with
          | none =>
              refine (lintegral_congr_ae ?_).trans lintegral_zero
              filter_upwards [Q.ctmcLaw_jumpSeq_ae_eval_zero none] with g hg0
              have hnot : g ∉ dkEventN (S := S) n (t - p.1.toNNReal) y := fun ⟨_, hp⟩ ↦
                (jumpSeqToPath_eq_some_iff.mp hp).choose_spec.2.2.1 0 (Nat.zero_le _)
                  (by simp [hg0])
              simp [Ψ, hnot]
          | some z =>
              rw [(show (fun g : ℕ → ℝ≥0∞ × Option S ↦ Ψ (p, g)) =
                  (dkEventN n (t - p.1.toNNReal) y).indicator (fun g ↦
                    ENNReal.ofReal (Real.exp (-c x * p.1.toNNReal)) *
                      cost g (t - p.1.toNNReal)) by
                ext g; by_cases hg : g ∈ dkEventN (S := S) n (t - p.1.toNNReal) y <;>
                  simp [Ψ, cost, hle, hg]), lintegral_indicator (measurableSet_dkEventN _ _ _),
                lintegral_const_mul (f := fun g ↦ cost g (t - p.1.toNNReal)) _
                  (measurable_ennExpNeg.comp ((CTMCPath.measurable_pathIntegralCost c _).comp
                    (measurable_jumpSeqToPath (S := S)))), ih (t - p.1.toNNReal) z y])]
        exact Q.diagKill_firstJump_prod_lintegral c hc n t x y
      have hE₀_m : MeasurableSet E₀ := by
        by_cases hxy : x = y
        · simpa [E₀, hxy] using
            measurableSet_lt measurable_const (measurable_fst.comp (measurable_pi_apply 1))
        · simp [E₀, hxy]
      have hm_int : Measurable (fun h : ℕ → ℝ≥0∞ × Option S ↦ cost h t) := measurable_ennExpNeg.comp
        ((CTMCPath.measurable_pathIntegralCost c t).comp (measurable_jumpSeqToPath (S := S)))
      have hdisj : Disjoint E₀ E₁ :=
        Set.disjoint_left.mpr fun _ (h0 : _ ∈ E₀) (h1 : _ ∈ E₁) ↦ absurd h0.2 (not_lt.mpr h1.1)
      rw [setLIntegral_congr (Q.diagKill_eventN_succ_ae t n x y),
        ← lintegral_indicator (hE₀_m.union hE₁_m), Set.indicator_union_of_disjoint hdisj,
        lintegral_add_left (hm_int.indicator hE₀_m), lintegral_indicator hE₀_m,
        lintegral_indicator hE₁_m, Q.diagKill_nojump_lintegral c hc, hpart2, transProbStep_succ]
/-- **Transition-probability Feynman–Kac formula** for state-dependent diagonal killing
`Q.diagKill c hc`. -/
theorem diagKill_transProbENN_eq (c : S → ℝ) (hc : ∀ x, 0 ≤ c x) (t : ℝ≥0) (x y : S) :
    (Q.diagKill c hc).transProbENN t x y = ∫⁻ ω in {ω : CTMCPath S | ω t = some y},
      ennExpNeg (CTMCPath.pathIntegralCost c ω t) ∂(Q.ctmcLaw (some x)) := by
  rw [(Q.diagKill c hc).transProbENN_eq_iSup_transProbStep]
  simp_rw [← Q.diagKill_transProbStep_eq c hc, ← lintegral_indicator (measurableSet_dkEventN _ t y)]
  have hm_fk : Measurable (fun ω : CTMCPath S ↦ ennExpNeg (CTMCPath.pathIntegralCost c ω t)) :=
    measurable_ennExpNeg.comp (CTMCPath.measurable_pathIntegralCost c t)
  have hm_h : Measurable (fun h : ℕ → ℝ≥0∞ × Option S ↦
      ennExpNeg (CTMCPath.pathIntegralCost c (jumpSeqToPath h) t)) :=
    hm_fk.comp (measurable_jumpSeqToPath (S := S))
  have hmono : Monotone (fun n : ℕ ↦ dkEventN (S := S) n t y) := fun _ _ hmn _ ⟨hm, hp⟩ ↦
    ⟨lt_of_lt_of_le hm (jumpSeqJumpTime_mono _ (Nat.add_le_add_right hmn 1)), hp⟩
  have hUnion : (⋃ n : ℕ, dkEventN (S := S) n t y) =ᵐ[Q.jumpSeqLaw (some x)]
      {h : ℕ → ℝ≥0∞ × Option S | jumpSeqToPath h t = some y} := by
    filter_upwards with h; simp only [Set.mem_iUnion, dkEventN, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hp⟩ ↦ hp, fun hp ↦
      let ⟨n, _, h2, _, _⟩ := jumpSeqToPath_eq_some_iff.mp hp; ⟨n, h2, hp⟩⟩
  rw [← lintegral_iSup (fun n ↦ hm_h.indicator (measurableSet_dkEventN n t y))
      (fun _ _ hmn h ↦ Set.indicator_le_indicator_of_subset (hmono hmn) (fun _ ↦ zero_le) h),
    show (fun h ↦ ⨆ n, (dkEventN (S := S) n t y).indicator (fun h ↦
        ennExpNeg (CTMCPath.pathIntegralCost c (jumpSeqToPath h) t)) h) =
      (⋃ n : ℕ, dkEventN (S := S) n t y).indicator
        (fun h ↦ ennExpNeg (CTMCPath.pathIntegralCost c (jumpSeqToPath h) t)) by
      funext h; by_cases hh : h ∈ ⋃ n : ℕ, dkEventN (S := S) n t y
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hh; rw [Set.indicator_of_mem hh]
        exact le_antisymm (iSup_le fun m ↦ Set.indicator_le_self _ _ h)
          (le_iSup_of_le n (by rw [Set.indicator_of_mem hn]))
      · rw [Set.indicator_of_notMem hh]; exact le_antisymm (iSup_le fun n ↦ by
          rw [Set.indicator_of_notMem (fun hn ↦ hh (Set.mem_iUnion.mpr ⟨n, hn⟩))]) zero_le,
    lintegral_indicator (MeasurableSet.iUnion fun n ↦ measurableSet_dkEventN n t y),
    setLIntegral_congr hUnion, ctmcLaw_def]
  exact (setLIntegral_map ((measurableSet_singleton_opt (some y)).preimage
    (CTMCPath.measurable_eval t)) hm_fk (measurable_jumpSeqToPath (S := S))).symm
/-- Real-valued transition-probability Feynman–Kac formula for `Q.diagKill c hc`. -/
theorem diagKill_transProb_eq (c : S → ℝ) (hc : ∀ x, 0 ≤ c x) (t : ℝ≥0) (x y : S) :
    (Q.diagKill c hc).transProb t x y = (∫⁻ ω in {ω : CTMCPath S | ω t = some y},
      ennExpNeg (CTMCPath.pathIntegralCost c ω t) ∂(Q.ctmcLaw (some x))).toReal := by
  rw [transProb_def, Q.diagKill_transProbENN_eq c hc t x y]
private lemma ctmcLaw_lintegral_mul_shift (w : Option S) (s : ℝ≥0) {f g : CTMCPath S → ℝ≥0∞}
    (hf : Measurable[CTMCPath.ctmcFiltration s] f) (hg : Measurable g) :
    ∫⁻ ω, f ω * g (ω.shift s) ∂(Q.ctmcLaw w) =
      ∫⁻ ω, f ω * (∫⁻ ω', g ω' ∂(Q.ctmcLaw (ω s))) ∂(Q.ctmcLaw w) := by
  have hm_law : Measurable (fun ω : CTMCPath S ↦ Q.ctmcLaw (ω s)) :=
    Measure.measurable_of_measurable_coe _ fun U _ ↦ ((Option.measurable_iff
      (f := fun o : Option S ↦ Q.ctmcLaw o U)).mpr (measurable_of_countable _)).comp
        (CTMCPath.measurable_eval s)
  have hm_in : Measurable (fun ω : CTMCPath S ↦ ∫⁻ ω', g ω' ∂(Q.ctmcLaw (ω s))) :=
    ((Option.measurable_iff (f := fun o : Option S ↦ ∫⁻ ω', g ω' ∂(Q.ctmcLaw o))).mpr
      (measurable_of_countable _)).comp (CTMCPath.measurable_eval s)
  refine @Measurable.ennreal_induction (CTMCPath S) (CTMCPath.ctmcFiltration s)
    (fun f ↦ ∫⁻ ω, f ω * g (ω.shift s) ∂(Q.ctmcLaw w) =
      ∫⁻ ω, f ω * (∫⁻ ω', g ω' ∂(Q.ctmcLaw (ω s))) ∂(Q.ctmcLaw w)) ?_ ?_ ?_ f hf
  · intro a A hA; have hAf := CTMCPath.ctmcFiltration.le s A hA
    rw [show (fun ω : CTMCPath S ↦ A.indicator (fun _ ↦ a) ω * g (ω.shift s)) =
        A.indicator (fun ω ↦ a * g (ω.shift s)) by ext ω; by_cases h : ω ∈ A <;> simp [h],
      show (fun ω : CTMCPath S ↦ A.indicator (fun _ ↦ a) ω * (∫⁻ ω', g ω' ∂(Q.ctmcLaw (ω s)))) =
        A.indicator (fun ω ↦ a * (∫⁻ ω', g ω' ∂(Q.ctmcLaw (ω s)))) by
        ext ω; by_cases h : ω ∈ A <;> simp [h],
      lintegral_indicator hAf, lintegral_indicator hAf,
      lintegral_const_mul (f := fun ω : CTMCPath S ↦ g (CTMCPath.shift s ω)) a
        (hg.comp (CTMCPath.measurable_shift s)),
      lintegral_const_mul (f := fun ω : CTMCPath S ↦ ∫⁻ ω', g ω' ∂(Q.ctmcLaw (ω s))) a hm_in]
    congr 1; rw [← lintegral_map hg (CTMCPath.measurable_shift s),
      Q.ctmcLaw_restrict_map_shift w s hA,
      Measure.lintegral_bind hm_law.aemeasurable hg.aemeasurable]
  · intro f₁ f₂ _ hf₁ _ ih₁ ih₂
    have hf₁' : Measurable f₁ := hf₁.mono (CTMCPath.ctmcFiltration.le s) le_rfl
    simp only [Pi.add_apply, add_mul]
    rw [lintegral_add_left (f := fun ω : CTMCPath S ↦ f₁ ω * g (CTMCPath.shift s ω))
        (hf₁'.mul (hg.comp (CTMCPath.measurable_shift s))),
      lintegral_add_left (f := fun ω : CTMCPath S ↦ f₁ ω * (∫⁻ ω', g ω' ∂(Q.ctmcLaw (ω s))))
        (hf₁'.mul hm_in), ih₁, ih₂]
  · intro fn hfn hmono ih; simp only [ENNReal.iSup_mul]
    rw [lintegral_iSup (f := fun n (ω : CTMCPath S) ↦ fn n ω * g (CTMCPath.shift s ω))
        (fun n ↦ ((hfn n).mono (CTMCPath.ctmcFiltration.le s) le_rfl).mul
          (hg.comp (CTMCPath.measurable_shift s)))
        (fun _ _ hmn ω ↦ mul_le_mul_of_nonneg_right (hmono hmn ω) zero_le),
      lintegral_iSup (f := fun n (ω : CTMCPath S) ↦ fn n ω * (∫⁻ ω', g ω' ∂(Q.ctmcLaw (ω s))))
        (fun n ↦ ((hfn n).mono (CTMCPath.ctmcFiltration.le s) le_rfl).mul hm_in)
        (fun _ _ hmn ω ↦ mul_le_mul_of_nonneg_right (hmono hmn ω) zero_le)]; exact iSup_congr ih
private lemma diagKill_ctmcLaw_list_eq (c : S → ℝ) (hc : ∀ x, 0 ≤ c x) :
    ∀ (n : ℕ) (ts : List ℝ≥0) (t : ℝ≥0) (x y : S) (g : ℝ≥0 → S),
      ts.length = n → ts.Pairwise (· ≤ ·) → (∀ s ∈ ts, s ≤ t) →
        (Q.diagKill c hc).ctmcLaw (some x)
            ((⋂ s ∈ ts, {ω : CTMCPath S | ω s = some (g s)}) ∩ {ω | ω t = some y}) =
          ∫⁻ ω in (⋂ s ∈ ts, {ω : CTMCPath S | ω s = some (g s)}) ∩ {ω | ω t = some y},
            ennExpNeg (CTMCPath.pathIntegralCost c ω t) ∂(Q.ctmcLaw (some x)) := by
  let cost (ω : CTMCPath S) (s : ℝ≥0) := ennExpNeg (CTMCPath.pathIntegralCost c ω s)
  intro n; induction n with
  | zero =>
      intro ts t x y _ hlen _ _; obtain rfl : ts = [] := List.length_eq_zero_iff.mp hlen
      simp only [List.not_mem_nil, Set.iInter_of_empty, Set.iInter_univ, Set.univ_inter]
      rw [← transProbENN_def, Q.diagKill_transProbENN_eq c hc t x y]
  | succ n ih =>
      intro ts t x y g hlen hpw hbound; rcases ts with _ | ⟨s, ts⟩; · simp at hlen
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨hs_ts, hpw_ts⟩ := List.pairwise_cons.mp hpw
      have hst : s ≤ t := hbound s List.mem_cons_self; let Q' := Q.diagKill c hc
      let E : Set (CTMCPath S) := {ω | ω s = some (g s)}
      let B : Set (CTMCPath S) := (⋂ r ∈ ts.map (· - s),
        {ω' : CTMCPath S | ω' r = some (g (r + s))}) ∩ {ω' | ω' (t - s) = some y}
      have hE_filt : MeasurableSet[CTMCPath.ctmcFiltration s] E :=
        (measurableSet_singleton_opt (some (g s))).preimage
          (CTMCPath.measurable_eval_ctmcFiltration le_rfl)
      have hE_m : MeasurableSet E := CTMCPath.ctmcFiltration.le s E hE_filt
      have hB_m : MeasurableSet B := (MeasurableSet.biInter
        (ts.map (· - s)).finite_toSet.countable fun r _ ↦
          (measurableSet_singleton_opt (some (g (r + s)))).preimage
            (CTMCPath.measurable_eval r)).inter
        ((measurableSet_singleton_opt (some y)).preimage (CTMCPath.measurable_eval (t - s)))
      have hsplit : ((⋂ r ∈ s :: ts, {ω : CTMCPath S | ω r = some (g r)}) ∩ {ω | ω t = some y}) =
          E ∩ CTMCPath.shift s ⁻¹' B := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, List.mem_cons, Set.mem_ofPred_eq,
          Set.mem_preimage, E, B, List.mem_map, CTMCPath.shift_apply]
        exact ⟨fun ⟨hh, ht⟩ ↦ ⟨hh s (Or.inl rfl), fun u ⟨r, hr, hru⟩ ↦ by
            subst hru; simpa [tsub_add_cancel_of_le (hs_ts r hr)] using hh r (Or.inr hr),
          by simpa [tsub_add_cancel_of_le hst] using ht⟩,
          fun ⟨hsω, hts, ht⟩ ↦ ⟨fun r hr ↦ hr.elim (fun h ↦ h ▸ hsω) fun h ↦ by
            simpa [tsub_add_cancel_of_le (hs_ts r h)] using hts (r - s) ⟨r, h, rfl⟩,
          by simpa [tsub_add_cancel_of_le hst] using ht⟩⟩
      have hLHS : Q'.ctmcLaw (some x) (E ∩ CTMCPath.shift s ⁻¹' B) =
          (∫⁻ ω in E, cost ω s ∂(Q.ctmcLaw (some x))) *
            (∫⁻ ω' in B, cost ω' (t - s) ∂(Q.ctmcLaw (some (g s)))) := by
        rw [Q'.ctmcLaw_inter_preimage_shift (some x) s hE_filt hB_m,
          setLIntegral_congr_fun hE_m (fun ω hω ↦ by rw [hω]), setLIntegral_const, mul_comm,
          ← transProbENN_def, ← Q.diagKill_transProbENN_eq c hc s x (g s),
          ih (ts.map (· - s)) (t - s) (g s) y (fun u ↦ g (u + s)) (by simp [hlen])
            (hpw_ts.map (· - s) fun _ _ hab ↦ tsub_le_tsub_right hab s) (fun u hu ↦ by
              rcases List.mem_map.mp hu with ⟨r, hr, rfl⟩
              exact tsub_le_tsub_right (hbound r (List.mem_cons_of_mem s hr)) s)]
      let f := E.indicator fun ω : CTMCPath S ↦ cost ω s
      let gfn := B.indicator fun ω' : CTMCPath S ↦ cost ω' (t - s)
      have hf_filt : Measurable[CTMCPath.ctmcFiltration s] f := (measurable_ennExpNeg.comp
        (CTMCPath.measurable_pathIntegralCost_ctmcFiltration c s)).indicator hE_filt
      have hg_m : Measurable gfn := (measurable_ennExpNeg.comp
        (CTMCPath.measurable_pathIntegralCost c (t - s))).indicator hB_m
      have hRHS : (∫⁻ ω in E ∩ CTMCPath.shift s ⁻¹' B, cost ω t ∂(Q.ctmcLaw (some x))) =
          (∫⁻ ω in E, cost ω s ∂(Q.ctmcLaw (some x))) *
            (∫⁻ ω' in B, cost ω' (t - s) ∂(Q.ctmcLaw (some (g s)))) := by
        rw [← lintegral_indicator (hE_m.inter (hB_m.preimage (CTMCPath.measurable_shift s))),
          show (E ∩ CTMCPath.shift s ⁻¹' B).indicator (fun ω ↦ cost ω t) =
              fun ω ↦ f ω * gfn (ω.shift s) by
            funext ω; by_cases hωE : ω ∈ E <;> by_cases hωB : ω.shift s ∈ B
            · dsimp only [f, gfn]
              rw [Set.indicator_of_mem (⟨hωE, hωB⟩ : ω ∈ E ∩ CTMCPath.shift s ⁻¹' B),
                Set.indicator_of_mem hωE, Set.indicator_of_mem hωB]; dsimp only [cost]
              conv_lhs =>
                rw [← add_tsub_cancel_of_le hst, CTMCPath.pathIntegralCost_add, ennExpNeg_add]
            · simp [f, gfn, show ω ∉ E ∩ CTMCPath.shift s ⁻¹' B from fun h ↦ hωB h.2, hωB]
            all_goals simp [f, gfn, hωE, show ω ∉ E ∩ _ from fun h ↦ hωE h.1],
          Q.ctmcLaw_lintegral_mul_shift (some x) s hf_filt hg_m,
          show (fun ω : CTMCPath S ↦ f ω * (∫⁻ ω', gfn ω' ∂(Q.ctmcLaw (ω s)))) =
              fun ω ↦ f ω * ∫⁻ ω' in B, cost ω' (t - s) ∂(Q.ctmcLaw (some (g s))) by
            funext ω; by_cases hωE : ω ∈ E
            · have hωs : ω s = some (g s) := hωE
              dsimp only [gfn]; rw [hωs, lintegral_indicator hB_m]
            · simp [f, hωE],
          lintegral_mul_const _ (hf_filt.mono (CTMCPath.ctmcFiltration.le s) le_rfl)]
        dsimp only [f]; rw [lintegral_indicator hE_m]
      rw [hsplit, hLHS, hRHS]
/-- **Pre-lifetime filtration Feynman–Kac formula** for `Q.diagKill c hc`. -/
theorem diagKill_ctmcLaw_inter_lt_lifetime_eq (c : S → ℝ) (hc : ∀ x, 0 ≤ c x) (t : ℝ≥0) (x : S)
    {A : Set (CTMCPath S)} (hA : MeasurableSet[CTMCPath.ctmcFiltration t] A) :
    (Q.diagKill c hc).ctmcLaw (some x) (A ∩ {ω | (t : WithTop ℝ≥0) < ω.lifetime}) =
      ∫⁻ ω in A ∩ {ω | (t : WithTop ℝ≥0) < ω.lifetime},
        ennExpNeg (CTMCPath.pathIntegralCost c ω t) ∂(Q.ctmcLaw (some x)) := by
  let Q' := Q.diagKill c hc; let L : Set (CTMCPath S) := {ω | (t : WithTop ℝ≥0) < ω.lifetime}
  have hL_m : MeasurableSet L := measurableSet_lt measurable_const CTMCPath.measurable_lifetime
  let cyl (I : Finset ℝ≥0) (f : ℝ≥0 → Option S) : Set (CTMCPath S) := ⋂ s ∈ I, {ω | ω s = f s}
  let PiSet : Set (Set (CTMCPath S)) := {E | ∃ I f, (∀ s ∈ I, s ≤ t) ∧ E = cyl I f}
  have hPi_pi : IsPiSystem PiSet := by
    rintro _ ⟨I₁, f₁, hI₁, rfl⟩ _ ⟨I₂, f₂, hI₂, rfl⟩ ⟨ω₀, hω₀⟩
    have hagree : ∀ s ∈ I₁ ∩ I₂, f₁ s = f₂ s := fun s hs ↦
      ((Set.mem_iInter₂.mp hω₀.1) s (Finset.mem_inter.mp hs).1).symm.trans
        ((Set.mem_iInter₂.mp hω₀.2) s (Finset.mem_inter.mp hs).2)
    classical
    refine ⟨I₁ ∪ I₂, fun s ↦ if s ∈ I₁ then f₁ s else f₂ s,
      fun s hs ↦ (Finset.mem_union.mp hs).elim (hI₁ s) (hI₂ s), ?_⟩
    ext ω; simp only [cyl, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ s hs ↦ hs.elim (fun h ↦ by simp [h, h1 s h]) fun h ↦
        if hs1 : s ∈ I₁ then by simp [hs1, h1 s hs1] else by simp [hs1, h2 s h],
      fun hall ↦ ⟨fun s hs1 ↦ by simpa [hs1] using hall s (Or.inl hs1), fun s hs2 ↦
        if hs1 : s ∈ I₁ then by
          rw [← hagree s (Finset.mem_inter.mpr ⟨hs1, hs2⟩)]; simpa [hs1] using hall s (Or.inl hs1)
        else by simpa [hs1] using hall s (Or.inr hs2)⟩⟩
  have hmS_gen : CTMCPath.ctmcFiltration (S := S) t = MeasurableSpace.generateFrom PiSet := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [CTMCPath.ctmcFiltration_apply]
      refine iSup₂_le fun s hst ↦ MeasurableSpace.comap_le_iff_le_map.mpr fun U _ ↦ ?_
      change MeasurableSet[MeasurableSpace.generateFrom PiSet] ((fun ω : CTMCPath S ↦ ω s) ⁻¹' U)
      rw [show (fun ω : CTMCPath S ↦ ω s) ⁻¹' U = ⋃ y ∈ U, {ω | ω s = y} by ext ω; simp]
      exact @MeasurableSet.biUnion _ _ (MeasurableSpace.generateFrom PiSet)
        (fun y ↦ {ω : CTMCPath S | ω s = y}) (fun y ↦ y ∈ U) (Set.to_countable U) fun y _ ↦
          MeasurableSpace.measurableSet_generateFrom ⟨{s}, fun _ ↦ y,
            fun r hr ↦ by simp [Finset.mem_singleton.mp hr, hst], by ext ω; simp [cyl]⟩
    · rintro _ ⟨I, f, hI, rfl⟩; exact @MeasurableSet.biInter _ _ (CTMCPath.ctmcFiltration t)
        (fun s ↦ {ω : CTMCPath S | ω s = f s}) (fun s ↦ s ∈ I) (Set.to_countable _) fun s hs ↦
          (measurableSet_singleton_opt (f s)).preimage
            (CTMCPath.measurable_eval_ctmcFiltration (hI s hs))
  have hL_union : L = ⋃ y : S, {ω : CTMCPath S | ω t = some y} := by
    ext ω; simp only [L, Set.mem_ofPred_eq, Set.mem_iUnion, ← ω.isSome_iff_lt_lifetime t,
      Option.isSome_iff_exists]
  have hgen : ∀ E ∈ PiSet, Q'.ctmcLaw (some x) (E ∩ L) =
      ∫⁻ ω in E ∩ L, ennExpNeg (CTMCPath.pathIntegralCost c ω t) ∂(Q.ctmcLaw (some x)) := by
    rintro _ ⟨I, f, hI, rfl⟩; have hE_m : MeasurableSet (cyl I f) := CTMCPath.ctmcFiltration.le t _
      (hmS_gen ▸ MeasurableSpace.measurableSet_generateFrom ⟨I, f, hI, rfl⟩)
    have hdisj : Pairwise (Function.onFun Disjoint fun y : S ↦ cyl I f ∩ {ω | ω t = some y}) :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (Option.some.inj (h1.2.symm.trans h2.2))
    have hm_y (y : S) : MeasurableSet (cyl I f ∩ {ω | ω t = some y}) :=
      hE_m.inter ((measurableSet_singleton_opt (some y)).preimage (CTMCPath.measurable_eval t))
    rw [show cyl I f ∩ L = ⋃ y : S, cyl I f ∩ {ω | ω t = some y} by
        rw [hL_union, Set.inter_iUnion], measure_iUnion hdisj hm_y, lintegral_iUnion hm_y hdisj]
    refine tsum_congr fun y ↦ ?_; by_cases hnone : ∃ s ∈ I, f s = none
    · obtain ⟨s, hs, hfs⟩ := hnone
      have hemp : cyl I f ∩ {ω | ω t = some y} = ∅ := by
        ext ω; simp only [cyl, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hIω htω; have hn := ω.cemetery_absorbing (hI s hs) (by rw [hIω s hs, hfs])
        rw [htω] at hn; cases hn
      simp [hemp]
    · push Not at hnone; let g : ℝ≥0 → S := fun s ↦ (f s).getD y
      have hfg : ∀ s ∈ I, f s = some (g s) := fun s hs ↦ by
        cases hfs : f s with | none => exact absurd hfs (hnone s hs) | some _ => simp [g, hfs]
      rw [show cyl I f = ⋂ s ∈ I.sort (· ≤ ·), {ω : CTMCPath S | ω s = some (g s)} by
        ext ω; simp only [cyl, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_sort]
        exact ⟨fun h s hs ↦ hfg s hs ▸ h s hs, fun h s hs ↦ (hfg s hs).symm ▸ h s hs⟩]
      exact Q.diagKill_ctmcLaw_list_eq c hc (I.sort (· ≤ ·)).length (I.sort (· ≤ ·)) t x y g rfl
        (I.pairwise_sort (· ≤ ·)) fun s hs ↦ hI s ((I.mem_sort (· ≤ ·)).mp hs)
  refine @MeasurableSpace.induction_on_inter (CTMCPath S) (CTMCPath.ctmcFiltration t)
    (fun E _ ↦ Q'.ctmcLaw (some x) (E ∩ L) =
      ∫⁻ ω in E ∩ L, ennExpNeg (CTMCPath.pathIntegralCost c ω t) ∂(Q.ctmcLaw (some x)))
    PiSet hmS_gen hPi_pi (by simp) hgen ?_ ?_ A hA
  · intro E hEm ih; have hEf := CTMCPath.ctmcFiltration.le t E hEm
    have htot := hgen Set.univ ⟨∅, fun _ ↦ none, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      by ext ω; simp [cyl]⟩
    have hdisj : Disjoint (E ∩ L) (Eᶜ ∩ L) :=
      Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
    have hadd_lhs := measure_union (μ := Q'.ctmcLaw (some x)) hdisj (hEf.compl.inter hL_m)
    rw [← Set.union_inter_distrib_right, Set.union_compl_self] at hadd_lhs
    have hadd_rhs := lintegral_union (μ := Q.ctmcLaw (some x))
      (f := fun ω ↦ ennExpNeg (CTMCPath.pathIntegralCost c ω t)) (hEf.compl.inter hL_m) hdisj
    rw [← Set.union_inter_distrib_right, Set.union_compl_self] at hadd_rhs
    rw [← ih, ← htot, hadd_lhs] at hadd_rhs
    exact (ENNReal.add_right_inj (measure_ne_top _ _)).mp hadd_rhs
  · intro f hdisj hfm ih
    have hfmL (n) : MeasurableSet (f n ∩ L) := (CTMCPath.ctmcFiltration.le t _ (hfm n)).inter hL_m
    have hdisjL : Pairwise (Function.onFun Disjoint fun n ↦ f n ∩ L) :=
      fun _ _ hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
    rw [Set.iUnion_inter, measure_iUnion hdisjL hfmL, lintegral_iUnion hfmL hdisjL]
    exact tsum_congr ih
omit [Countable S] [MeasurableSingletonClass S] in
private lemma measurable_untopD_comp_dk {T : CTMCPath S → WithTop ℝ≥0} (hT_m : Measurable T) :
    Measurable (fun ω : CTMCPath S ↦ (T ω).untopD (0 : ℝ≥0)) := by
  have hT_nn : Measurable (fun x : WithTop ℝ≥0 ↦ x.untopD (0 : ℝ≥0)) :=
    measurable_of_Iic fun r ↦ by
      have heq : (fun x : WithTop ℝ≥0 ↦ x.untopD (0 : ℝ≥0)) ⁻¹' Set.Iic r =
          Set.Iic (r : WithTop ℝ≥0) ∪ {⊤} := by
        ext x; cases x with | top => simp | coe t =>
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff,
            WithTop.untopD_coe, WithTop.coe_le_coe, WithTop.coe_ne_top, or_false]
      rw [heq]; exact measurableSet_Iic.union (measurableSet_singleton ⊤)
  exact hT_nn.comp hT_m
omit [Countable S] [MeasurableSingletonClass S] in
private lemma isStoppingTime_lt_measurableSet {T : CTMCPath S → WithTop ℝ≥0}
    (hT : IsStoppingTime (CTMCPath.ctmcFiltration (S := S)) T) {r : ℝ≥0} (hr : 0 < r) :
    MeasurableSet[CTMCPath.ctmcFiltration r] {ω : CTMCPath S | T ω < (r : WithTop ℝ≥0)} := by
  rw [(show {ω : CTMCPath S | T ω < (r : WithTop ℝ≥0)} = ⋃ m : ℕ,
      {ω : CTMCPath S | T ω ≤ ((r - (1 : ℝ≥0) / ((m : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0)} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; cases hTw : T ω with
    | top => exact ⟨fun h ↦ absurd h (not_lt.mpr le_top),
        fun ⟨_, hm⟩ ↦ absurd (top_le_iff.mp hm) WithTop.coe_ne_top⟩
    | coe t =>
        simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe]
        refine ⟨fun hlt ↦ ?_, fun ⟨m, hm⟩ ↦ lt_of_le_of_lt hm (tsub_lt_self hr (by positivity))⟩
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (tsub_pos_of_lt hlt)
        exact ⟨m, le_tsub_of_add_le_right
          ((add_le_add_right (by simpa using hm : _ < _).le t).trans_eq
            (add_tsub_cancel_of_le hlt.le))⟩)]
  exact @MeasurableSet.iUnion (CTMCPath S) ℕ (CTMCPath.ctmcFiltration r) _ _ fun m ↦
    CTMCPath.ctmcFiltration.mono tsub_le_self _ (hT _)
omit [Countable S] [MeasurableSingletonClass S] in
private lemma stopping_dyadicCell_filt {T : CTMCPath S → WithTop ℝ≥0}
    (hT : IsStoppingTime (CTMCPath.ctmcFiltration (S := S)) T)
    {Γ : Set (CTMCPath S)} (hΓ : MeasurableSet[hT.measurableSpace] Γ) (n k : ℕ) :
    MeasurableSet[CTMCPath.ctmcFiltration (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)]
      (Γ ∩ {ω | (((k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : WithTop ℝ≥0) ≤ T ω ∧
        T ω < (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : WithTop ℝ≥0)}) := by
  let lo (j : ℕ) : ℝ≥0 := (j : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hlo_pos (j : ℕ) : 0 < lo (j + 1) := div_pos (by positivity) (pow_pos two_pos n)
  have hge : MeasurableSet[CTMCPath.ctmcFiltration (lo (k + 1))]
      {ω : CTMCPath S | (lo k : WithTop ℝ≥0) ≤ T ω} := by
    rw [(show {ω : CTMCPath S | (lo k : WithTop ℝ≥0) ≤ T ω} =
        ({ω : CTMCPath S | T ω < (lo k : WithTop ℝ≥0)})ᶜ by
      ext ω; exact (not_lt (a := T ω) (b := (lo k : WithTop ℝ≥0))).symm)]
    refine @MeasurableSet.compl _ _ (CTMCPath.ctmcFiltration (lo (k + 1))) ?_; rcases k with _ | k'
    · rw [(show {ω : CTMCPath S | T ω < (lo 0 : WithTop ℝ≥0)} = ∅ by
        ext ω; cases T ω <;> simp [lo])]
      exact @MeasurableSet.empty _ (CTMCPath.ctmcFiltration (lo 1))
    · exact CTMCPath.ctmcFiltration.mono
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (k' + 1)) zero_le) _
        (isStoppingTime_lt_measurableSet hT (hlo_pos k'))
  rw [(show Γ ∩ {ω | (lo k : WithTop ℝ≥0) ≤ T ω ∧ T ω < (lo (k + 1) : WithTop ℝ≥0)} =
      (Γ ∩ {ω | T ω ≤ (lo (k + 1) : WithTop ℝ≥0)}) ∩
        ({ω | (lo k : WithTop ℝ≥0) ≤ T ω} ∩ {ω | T ω < (lo (k + 1) : WithTop ℝ≥0)}) by
    ext ω; exact ⟨fun ⟨a, b, c⟩ ↦ ⟨⟨a, c.le⟩, b, c⟩, fun ⟨⟨a, _⟩, b, c⟩ ↦ ⟨a, b, c⟩⟩)]
  exact @MeasurableSet.inter _ (CTMCPath.ctmcFiltration (lo (k + 1))) _ _ (hΓ.2 (lo (k + 1)))
    (@MeasurableSet.inter _ (CTMCPath.ctmcFiltration (lo (k + 1))) _ _ hge
      (isStoppingTime_lt_measurableSet hT (hlo_pos k)))
/-- **Stopping-time Feynman–Kac formula** for `Q.diagKill c hc`. -/
theorem diagKill_ctmcLaw_stopping_inter_lt_lifetime_eq (c : S → ℝ) (hc : ∀ x, 0 ≤ c x) (x : S)
    {T : CTMCPath S → WithTop ℝ≥0} (hT : IsStoppingTime (CTMCPath.ctmcFiltration (S := S)) T)
    {Γ : Set (CTMCPath S)} (hΓ : MeasurableSet[hT.measurableSpace] Γ) :
    (Q.diagKill c hc).ctmcLaw (some x) (Γ ∩ {ω | T ω < ω.lifetime}) =
      ∫⁻ ω in Γ ∩ {ω | T ω < ω.lifetime},
        ennExpNeg (CTMCPath.pathIntegralCost c ω ((T ω).untopD 0)) ∂(Q.ctmcLaw (some x)) := by
  let Q' := Q.diagKill c hc; have hΓ_full := hT.measurableSpace_le Γ hΓ
  have hT_m := hT.measurable'; let lo (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0) ^ n
  let cell (n k : ℕ) : Set (CTMCPath S) :=
    {ω | (lo n k : WithTop ℝ≥0) ≤ T ω ∧ T ω < (lo n (k + 1) : WithTop ℝ≥0)}
  have hcell_filt (n k) := stopping_dyadicCell_filt hT hΓ n k
  have hcell_disj (n) : Pairwise (Function.onFun Disjoint fun k ↦ Γ ∩ cell n k) := fun i j h ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ (lt_or_gt_of_ne h).elim
      (fun hij ↦ absurd (h1.2.2.trans_le (WithTop.coe_le_coe.mpr
        (div_le_div_of_nonneg_right (by exact_mod_cast hij) zero_le))) (not_lt.mpr h2.2.1))
      (fun hji ↦ absurd (h2.2.2.trans_le (WithTop.coe_le_coe.mpr
        (div_le_div_of_nonneg_right (by exact_mod_cast hji) zero_le))) (not_lt.mpr h1.2.1))
  let dTimeOf (n : ℕ) (ω : CTMCPath S) : ℝ≥0 := dyadicCeil n ((T ω).untopD (0 : ℝ≥0))
  have hdTimeOf_eq (n k ω) (hω : ω ∈ cell n k) : dTimeOf n ω = lo n (k + 1) := by
    have hpow : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos two_pos n; cases hTw : T ω with
    | top => exact absurd hω.2 (by rw [hTw]; exact not_lt.mpr le_top)
    | coe t =>
        simp only [cell, lo, Set.mem_ofPred_eq, hTw, WithTop.coe_le_coe, WithTop.coe_lt_coe,
          div_le_iff₀ hpow, lt_div_iff₀ hpow] at hω; dsimp only [dTimeOf, dyadicCeil, lo]
        rw [hTw, WithTop.untopD_coe,
          (Nat.floor_eq_iff zero_le).mpr ⟨hω.1, by simpa [Nat.cast_add_one] using hω.2⟩]
  let E (n : ℕ) : Set (CTMCPath S) :=
    ⋃ k : ℕ, (Γ ∩ cell n k) ∩ {ω | (lo n (k + 1) : WithTop ℝ≥0) < ω.lifetime}
  have hcell_lt_m (n k) : MeasurableSet
      ((Γ ∩ cell n k) ∩ {ω : CTMCPath S | (lo n (k + 1) : WithTop ℝ≥0) < ω.lifetime}) :=
    (CTMCPath.ctmcFiltration.le (lo n (k + 1)) _ (hcell_filt n k)).inter
      (measurableSet_lt measurable_const CTMCPath.measurable_lifetime)
  have hE_eq (n) :
      E n = Γ ∩ {ω : CTMCPath S | T ω ≠ ⊤ ∧ (dTimeOf n ω : WithTop ℝ≥0) < ω.lifetime} := by
    ext ω; simp only [E, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨k, ⟨hΓ', hk⟩, hlt⟩ ↦ ⟨hΓ', fun ht ↦ absurd hk.2
          (by rw [ht]; exact not_lt.mpr le_top), (hdTimeOf_eq n k ω hk) ▸ hlt⟩,
      fun ⟨hΓ', hne, hlt⟩ ↦ ?_⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
    have hpow : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
    have hk : ω ∈ cell n (Nat.floor (t * (2 : ℝ≥0) ^ n)) := by
      simp only [cell, lo, Set.mem_ofPred_eq, ← ht, WithTop.coe_le_coe, WithTop.coe_lt_coe,
        div_le_iff₀ hpow, lt_div_iff₀ hpow, Nat.cast_add_one]
      exact ⟨Nat.floor_le zero_le, Nat.lt_floor_add_one _⟩
    exact ⟨_, ⟨hΓ', hk⟩, (hdTimeOf_eq n _ ω hk).symm ▸ hlt⟩
  have hE_mono : Monotone E := fun m n hmn ω hω ↦ by
    rw [hE_eq n]; rw [hE_eq m] at hω
    exact ⟨hω.1, hω.2.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr (antitone_nat_of_succ_le
      (f := fun k ↦ dyadicCeil k ((T ω).untopD (0 : ℝ≥0))) (dyadicCeil_anti _) hmn)) hω.2.2⟩
  have hE_union : (⋃ n : ℕ, E n) = Γ ∩ {ω : CTMCPath S | T ω < ω.lifetime} := by
    ext ω; simp only [Set.mem_iUnion, E, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, _, ⟨hΓ', hk⟩, hlt⟩ ↦ ⟨hΓ', hk.2.trans hlt⟩, fun ⟨hΓ', hlt⟩ ↦ ?_⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt); have hωt_ne : ω t ≠ none :=
      Option.isSome_iff_ne_none.mp ((ω.isSome_iff_lt_lifetime t).mpr (ht ▸ hlt))
    obtain ⟨δ, hδ, hconst⟩ := ω.right_const t; obtain ⟨N, hN⟩ := dyadicCeil_lt_add t hδ
    have hmemN : ω ∈ E N := (hE_eq N).symm ▸ ⟨hΓ', by rw [← ht]; exact WithTop.coe_ne_top,
      CTMCPath.lt_lifetime_of_ne_none (by
        change ω (dyadicCeil N ((T ω).untopD (0 : ℝ≥0))) ≠ none
        rw [← ht, WithTop.untopD_coe, hconst _ (dyadicCeil_ge N t) (hN N le_rfl)]; exact hωt_ne)⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmemN; exact ⟨N, k, hk⟩
  have hstep_n (n : ℕ) : Q'.ctmcLaw (some x) (E n) = ∫⁻ ω in E n,
      ennExpNeg (CTMCPath.pathIntegralCost c ω (dTimeOf n ω)) ∂(Q.ctmcLaw (some x)) := by
    have hdisjE : Pairwise (Function.onFun Disjoint fun k : ℕ ↦
        (Γ ∩ cell n k) ∩ {ω | (lo n (k + 1) : WithTop ℝ≥0) < ω.lifetime}) :=
      fun _ _ hij ↦ (hcell_disj n hij).mono Set.inter_subset_left Set.inter_subset_left
    dsimp only [E]; rw [measure_iUnion hdisjE (hcell_lt_m n),
      lintegral_iUnion (hcell_lt_m n) hdisjE]
    refine tsum_congr fun k ↦ ?_
    rw [Q.diagKill_ctmcLaw_inter_lt_lifetime_eq c hc (lo n (k + 1)) x (hcell_filt n k)]
    exact setLIntegral_congr_fun (hcell_lt_m n k) fun ω hω ↦ by rw [hdTimeOf_eq n k ω hω.1.2]
  have hLHS_lim : Tendsto (fun n ↦ Q'.ctmcLaw (some x) (E n)) atTop
      (𝓝 (Q'.ctmcLaw (some x) (Γ ∩ {ω | T ω < ω.lifetime}))) := by
    rw [← hE_union, hE_mono.measure_iUnion]
    exact tendsto_atTop_iSup fun _ _ hmn ↦ measure_mono (hE_mono hmn)
  let fn (n : ℕ) (ω : CTMCPath S) : ℝ≥0∞ :=
    (E n).indicator (fun ω ↦ ennExpNeg (CTMCPath.pathIntegralCost c ω (dTimeOf n ω))) ω
  let fLim (ω : CTMCPath S) : ℝ≥0∞ := (Γ ∩ {ω | T ω < ω.lifetime}).indicator
    (fun ω ↦ ennExpNeg (CTMCPath.pathIntegralCost c ω ((T ω).untopD (0 : ℝ≥0)))) ω
  have hd_m (n : ℕ) : Measurable (dTimeOf n) := (measurable_from_nat.comp
    ((measurable_natFloor_mul_pow n (measurable_untopD_comp_dk hT_m)).add_const 1)).div_const _
  have hRHS_lim : Tendsto (fun n ↦ ∫⁻ ω, fn n ω ∂(Q.ctmcLaw (some x))) atTop
      (𝓝 (∫⁻ ω, fLim ω ∂(Q.ctmcLaw (some x)))) :=
    tendsto_lintegral_of_dominated_convergence (μ := Q.ctmcLaw (some x)) (fun _ ↦ 1)
      (fun n ↦ (measurable_ennExpNeg.comp ((CTMCPath.measurable_pathIntegralCost_prod c).comp
        (measurable_id.prodMk (hd_m n)))).indicator (MeasurableSet.iUnion (hcell_lt_m n)))
      (fun n ↦ .of_forall fun ω ↦ (Set.indicator_le_self _ _ ω).trans (ennExpNeg_le_one _))
      (by simp) (.of_forall fun ω ↦ by
        by_cases hmem : ω ∈ Γ ∩ {ω | T ω < ω.lifetime}
        · have hmem' := hmem; rw [← hE_union, Set.mem_iUnion] at hmem; obtain ⟨N, hN⟩ := hmem
          change Tendsto (fun n ↦ fn n ω) atTop (𝓝 (fLim ω))
          rw [show fLim ω = ennExpNeg (CTMCPath.pathIntegralCost c ω ((T ω).untopD 0)) from
            Set.indicator_of_mem hmem' _]
          exact Tendsto.congr' ((Filter.eventually_atTop.mpr ⟨N, fun n hn ↦
              Set.indicator_of_mem (hE_mono hn hN) _⟩).mono fun _ h ↦ h.symm)
            (CTMCPath.tendsto_ennExpNeg_pathIntegralCost_of_right_const c ω ((T ω).untopD 0)
              (.of_forall fun n ↦ dyadicCeil_ge n ((T ω).untopD 0)) (tendsto_dyadicCeil _))
        · rw [show fLim ω = 0 from Set.indicator_of_notMem hmem _]
          simp only [show ∀ n, fn n ω = 0 from fun n ↦ Set.indicator_of_notMem
            (fun hn ↦ hmem (hE_union ▸ Set.mem_iUnion.mpr ⟨n, hn⟩)) _, tendsto_const_nhds])
  rw [tendsto_nhds_unique (hLHS_lim.congr fun n ↦
      (hstep_n n).trans (lintegral_indicator (MeasurableSet.iUnion (hcell_lt_m n)) _).symm)
    hRHS_lim]
  exact lintegral_indicator (hΓ_full.inter (measurableSet_lt hT_m CTMCPath.measurable_lifetime)) _
private lemma measurable_cost_eval_prod (c : S → ℝ) :
    Measurable (fun p : CTMCPath S × ℝ ↦
      match p.1 p.2.toNNReal with | none => (0 : ℝ) | some z => c z) :=
  ((Option.measurable_iff (f := fun | none => (0 : ℝ) | some z => c z)).mpr
    (measurable_of_countable _)).comp measurable_eval_prod
private lemma pathIntegralCost_jumpSeqToPath_eq_ofReal_intervalIntegral (c : S → ℝ)
    (hc : ∀ x, 0 ≤ c x) (h : ℕ → ℝ≥0∞ × Option S) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) < (jumpSeqToPath h).lifetime) :
    CTMCPath.pathIntegralCost c (jumpSeqToPath h) t = ENNReal.ofReal (∫ u in (0 : ℝ)..(t : ℝ),
      match jumpSeqToPath h u.toNNReal with | none => 0 | some z => c z) := by
  have ht_exp : (t : ℝ≥0∞) < jumpSeqExplosionTime h := by
    by_contra hle; push Not at hle
    exact absurd (lt_of_lt_of_le ht ((CTMCPath.eq_none_iff_lifetime_le (jumpSeqToPath h) t).mp
      (jumpSeqToPath_eq_none_of_explosion_le hle))) (lt_irrefl _)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (t : ℝ≥0∞) < jumpSeqJumpTime h (N + 1) := by
    rw [jumpSeqExplosionTime_def, lt_iSup_iff] at ht_exp
    obtain ⟨m, hm⟩ := ht_exp; cases m with | zero => simp at hm | succ N => exact ⟨N, hm⟩
  let M : ℝ := ∑ k ∈ Finset.range (N + 1), match (h k).2 with | none => 0 | some z => c z
  let f : ℝ → ℝ := fun u ↦ match jumpSeqToPath h u.toNNReal with | none => 0 | some z => c z
  have hf_nn : ∀ u : ℝ, 0 ≤ f u := fun u ↦ by
    dsimp only [f]; cases jumpSeqToPath h u.toNNReal <;> [exact le_rfl; exact hc _]
  have hint : IntegrableOn f (Set.Ioc (0 : ℝ) t) volume :=
    IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      ((measurable_cost_eval_prod c).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
        rw [Real.norm_of_nonneg (hf_nn u)]; dsimp only [f]
        cases hval : jumpSeqToPath h u.toNNReal with
        | none => exact Finset.sum_nonneg fun k _ ↦ by cases (h k).2 <;> [exact le_rfl; exact hc _]
        | some z =>
            rcases jumpSeqToPath_eq_some_iff.mp hval with ⟨k, hk1, _, _, hk_val⟩
            have hk_lt : k < N + 1 := by
              by_contra hk_ge; push Not at hk_ge
              exact absurd (lt_of_lt_of_le hN ((jumpSeqJumpTime_mono h hk_ge).trans hk1))
                (not_lt.mpr (ENNReal.coe_le_coe.mpr (mem_Ioc_toNNReal_le hu)))
            have hterm : c z = match (h k).2 with | none => 0 | some w => c w := by rw [hk_val]
            dsimp only; rw [hterm]; exact Finset.single_le_sum
              (f := fun j ↦ match (h j).2 with | none => (0 : ℝ) | some w => c w)
              (fun j _ ↦ by cases (h j).2 <;> [exact le_rfl; exact hc _])
              (Finset.mem_range.mpr hk_lt))
  rw [intervalIntegral.integral_of_le t.coe_nonneg,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall hf_nn), CTMCPath.pathIntegralCost_def]
  exact setLIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
    dsimp only [f]; cases jumpSeqToPath h u.toNNReal <;> simp
private lemma measurable_intervalIntegral_cost (c : S → ℝ) {T : CTMCPath S → WithTop ℝ≥0}
    (hT_m : Measurable T) :
    Measurable (fun ω : CTMCPath S ↦
      ∫ u in (0 : ℝ)..(((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ),
        match ω u.toNNReal with | none => 0 | some z => c z) := by
  let F : CTMCPath S × ℝ → ℝ := fun q ↦
    if (0 : ℝ) < q.2 ∧ q.2 ≤ (((T q.1).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) then
      (match q.1 q.2.toNNReal with | none => 0 | some z => c z) else 0
  have hF_m : Measurable F := Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (NNReal.continuous_coe.measurable.comp
        ((measurable_untopD_comp_dk hT_m).comp measurable_fst))))
    (measurable_cost_eval_prod c) measurable_const
  rw [(show (fun ω : CTMCPath S ↦ ∫ u in (0 : ℝ)..(((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ),
        match ω u.toNNReal with | none => 0 | some z => c z) = fun ω ↦ ∫ u : ℝ, F (ω, u) by
    funext ω; rw [intervalIntegral.integral_of_le ((T ω).untopD (0 : ℝ≥0)).coe_nonneg,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) (((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)
    · rw [Set.indicator_of_mem hu]; simp [F, hu.1, hu.2]
    · rw [Set.indicator_of_notMem hu]; simp only [F, Set.mem_Ioc] at hu ⊢
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)] )]
  exact hF_m.stronglyMeasurable.integral_prod_right'.measurable
/-- `ENNReal.ofReal` Bochner-integral stopping-time Feynman–Kac formula for `Q.diagKill c hc`. -/
theorem diagKill_ctmcLaw_stopping_inter_lt_lifetime_ofReal_eq (c : S → ℝ) (hc : ∀ x, 0 ≤ c x)
    (x : S) {T : CTMCPath S → WithTop ℝ≥0}
    (hT : IsStoppingTime (CTMCPath.ctmcFiltration (S := S)) T)
    {Γ : Set (CTMCPath S)} (hΓ : MeasurableSet[hT.measurableSpace] Γ) :
    (Q.diagKill c hc).ctmcLaw (some x) (Γ ∩ {ω | T ω < ω.lifetime}) =
      ∫⁻ ω in Γ ∩ {ω | T ω < ω.lifetime},
        ENNReal.ofReal (Real.exp (-∫ u in (0 : ℝ)..(((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ),
          match ω u.toNNReal with | none => 0 | some z => c z)) ∂(Q.ctmcLaw (some x)) := by
  have hT_m := hT.measurable'
  have hset_m : MeasurableSet (Γ ∩ {ω : CTMCPath S | T ω < ω.lifetime}) :=
    (hT.measurableSpace_le Γ hΓ).inter (measurableSet_lt hT_m CTMCPath.measurable_lifetime)
  let g_rhs : CTMCPath S → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp
    (-∫ u in (0 : ℝ)..(((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ),
      match ω u.toNNReal with | none => 0 | some z => c z))
  have hm_rhs : Measurable g_rhs := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_intervalIntegral_cost c hT_m).neg)
  have hm_lhs : Measurable (fun ω : CTMCPath S ↦
      ennExpNeg (CTMCPath.pathIntegralCost c ω ((T ω).untopD (0 : ℝ≥0)))) :=
    measurable_ennExpNeg.comp ((CTMCPath.measurable_pathIntegralCost_prod c).comp
      (measurable_id.prodMk (measurable_untopD_comp_dk hT_m)))
  have hRHS := setLIntegral_map (μ := Q.jumpSeqLaw (some x))
    hset_m hm_rhs (measurable_jumpSeqToPath (S := S))
  have hLHS := setLIntegral_map (μ := Q.jumpSeqLaw (some x))
    hset_m hm_lhs (measurable_jumpSeqToPath (S := S))
  rw [Q.diagKill_ctmcLaw_stopping_inter_lt_lifetime_eq c hc x hT hΓ, ctmcLaw_def, hLHS]
  dsimp only [g_rhs] at hRHS; erw [hRHS]
  refine setLIntegral_congr_fun
    (hset_m.preimage (measurable_jumpSeqToPath (S := S))) fun h hh ↦ ?_
  have hne : T (jumpSeqToPath h) ≠ (⊤ : WithTop ℝ≥0) := fun htop ↦
    absurd (htop ▸ hh.2 : (⊤ : WithTop ℝ≥0) < (jumpSeqToPath h).lifetime) (not_lt.mpr le_top)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
  have htu : (T (jumpSeqToPath h)).untopD (0 : ℝ≥0) = t := by rw [← ht, WithTop.untopD_coe]
  rw [htu, pathIntegralCost_jumpSeqToPath_eq_ofReal_intervalIntegral c hc h (ht ▸ hh.2)]
  have hnn : ∀ u : ℝ,
      0 ≤ (match jumpSeqToPath h u.toNNReal with | none => 0 | some z => c z) := fun u ↦ by
    cases jumpSeqToPath h u.toNNReal <;> [exact le_rfl; exact hc _]
  exact ennExpNeg_ofReal (intervalIntegral.integral_nonneg t.coe_nonneg fun u _ ↦ hnn u)
/-- Real-valued Bochner-integral stopping-time Feynman–Kac formula for `Q.diagKill c hc`. -/
theorem diagKill_ctmcLaw_stopping_inter_lt_lifetime_real_eq (c : S → ℝ) (hc : ∀ x, 0 ≤ c x)
    (x : S) {T : CTMCPath S → WithTop ℝ≥0}
    (hT : IsStoppingTime (CTMCPath.ctmcFiltration (S := S)) T)
    {Γ : Set (CTMCPath S)} (hΓ : MeasurableSet[hT.measurableSpace] Γ) :
    ((Q.diagKill c hc).ctmcLaw (some x)).real (Γ ∩ {ω | T ω < ω.lifetime}) =
      ∫ ω in Γ ∩ {ω | T ω < ω.lifetime},
        Real.exp (-∫ u in (0 : ℝ)..(((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ),
          match ω u.toNNReal with | none => 0 | some z => c z) ∂(Q.ctmcLaw (some x)) := by
  rw [Measure.real_def, Q.diagKill_ctmcLaw_stopping_inter_lt_lifetime_ofReal_eq c hc x hT hΓ]
  exact (integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
    (Real.measurable_exp.comp
      (measurable_intervalIntegral_cost c hT.measurable').neg).aestronglyMeasurable).symm
end DiagKillFeynmanKac

/-! ### Constant exponential killing (`Q.expKill hq`) -/
section ExpKillFeynmanKac
variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)
/-- Semigroup scaling under constant exponential killing in `ℝ≥0∞`. -/
theorem expKill_transProbENN_eq {q : ℝ} (hq : 0 ≤ q) (t : ℝ≥0) (x y : S) :
    (Q.expKill hq).transProbENN t x y =
      ENNReal.ofReal (Real.exp (-q * t)) * Q.transProbENN t x y := by
  rw [expKill_def, Q.diagKill_transProbENN_eq _ _ t x y]
  have heq : ∫⁻ ω in {ω : CTMCPath S | ω t = some y},
        ennExpNeg (CTMCPath.pathIntegralCost (fun _ ↦ q) ω t) ∂(Q.ctmcLaw (some x)) =
      ∫⁻ _ in {ω : CTMCPath S | ω t = some y},
        ENNReal.ofReal (Real.exp (-q * t)) ∂(Q.ctmcLaw (some x)) :=
    setLIntegral_congr_fun ((measurableSet_singleton_opt (some y)).preimage
      (CTMCPath.measurable_eval t)) fun ω hω ↦ by
      rw [CTMCPath.pathIntegralCost_const_of_lt_lifetime q hq ω t
          (CTMCPath.lt_lifetime_of_ne_none (by simp [Set.mem_ofPred_eq.mp hω])),
        ennExpNeg_ofReal (mul_nonneg hq t.coe_nonneg), neg_mul]
  rw [heq, setLIntegral_const, ← transProbENN_def]
/-- Real-valued semigroup scaling under constant exponential killing. -/
theorem expKill_transProb_eq {q : ℝ} (hq : 0 ≤ q) (t : ℝ≥0) (x y : S) :
    (Q.expKill hq).transProb t x y = Real.exp (-q * t) * Q.transProb t x y := by
  rw [transProb_def, Q.expKill_transProbENN_eq hq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ← transProb_def]
/-- Resolvent Laplace-transform formula for constant exponential killing in `ℝ≥0∞`. -/
theorem expKill_resolventENN_eq {q : ℝ} (hq : 0 ≤ q) (x y : S) :
    (Q.expKill hq).resolventENN x y = ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-q * t)) * Q.transProbENN t.toNNReal x y := by
  rw [resolventENN_def]; exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [Q.expKill_transProbENN_eq hq, Real.coe_toNNReal _ ht.le]
private lemma exp_neg_mul_integrableOn_and_integral_Ioi {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-q * u)) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-q * u) = q⁻¹ := by
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun r : ℝ ↦ -q⁻¹ * Real.exp (-q * r)) (Real.exp (-q * u)) u := fun u _ ↦
    (((hasDerivAt_id u).const_mul (-q)).exp.const_mul (-q⁻¹)).congr_deriv
      (by simp only [id_eq, mul_one]; field_simp [hq.ne'])
  have hlim : Tendsto (fun r : ℝ ↦ -q⁻¹ * Real.exp (-q * r)) atTop (𝓝 0) := by
    simpa [neg_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop hq tendsto_id)).const_mul (-q⁻¹)
  have hint := integrableOn_Ioi_deriv_of_nonneg (hderiv 0 le_rfl).continuousAt.continuousWithinAt
    (fun u hu ↦ hderiv u hu.le) (fun u _ ↦ (Real.exp_pos _).le) hlim
  exact ⟨hint, by simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim⟩
/-- Upper bound `(Q.expKill hq).resolventENN x y ≤ ENNReal.ofReal q⁻¹` for `q > 0`. -/
theorem expKill_resolventENN_le_inv {q : ℝ} (hq : 0 ≤ q) (hq_pos : 0 < q) (x y : S) :
    (Q.expKill hq).resolventENN x y ≤ ENNReal.ofReal q⁻¹ := by
  obtain ⟨hint, hval⟩ := exp_neg_mul_integrableOn_and_integral_Ioi hq_pos
  rw [Q.expKill_resolventENN_eq hq x y]
  refine (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun t _ ↦
    mul_le_of_le_one_right zero_le (Q.transProbENN_le_one t.toNNReal x y))).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ (Real.exp_pos _).le), hval]
/-- For `q > 0`, every resolvent entry `(Q.expKill hq).resolventENN x y` is finite. -/
lemma expKill_resolventENN_lt_top_of_pos {q : ℝ} (hq : 0 ≤ q) (hq_pos : 0 < q) (x y : S) :
    (Q.expKill hq).resolventENN x y < ⊤ :=
  lt_of_le_of_lt (Q.expKill_resolventENN_le_inv hq hq_pos x y) ENNReal.ofReal_lt_top
/-- For `q > 0`, every state `x : S` is transient for the killed chain `Q.expKill hq`. -/
theorem expKill_isTransientState_of_pos {q : ℝ} (hq : 0 ≤ q) (hq_pos : 0 < q) (x : S) :
    (Q.expKill hq).IsTransientState x :=
  (isTransientState_iff _ x).mpr (Q.expKill_resolventENN_lt_top_of_pos hq hq_pos x x).ne
/-- For `q > 0`, `t ↦ exp (-q * t) * Q.transProb t.toNNReal x y` is integrable on `(0, ∞)`. -/
lemma expKill_resolvent_integrableOn_of_pos {q : ℝ} (hq : 0 < q) (x y : S) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-q * t) * Q.transProb t.toNNReal x y) (Set.Ioi 0) :=
  (exp_neg_mul_integrableOn_and_integral_Ioi hq).1.mono'
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (Q.measurable_transProb_real x y)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Q.transProb_nonneg _ x y))]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Q.transProb_le_one t.toNNReal x y))
/-- Real-valued resolvent Laplace-transform formula for constant exponential killing. -/
theorem expKill_resolvent_eq {q : ℝ} (hq : 0 ≤ q) (x y : S) :
    (Q.expKill hq).resolvent x y =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-q * t) * Q.transProb t.toNNReal x y := by
  have hm : Measurable (fun t : ℝ ↦ Real.exp (-q * t) * Q.transProb t.toNNReal x y) :=
    (Real.measurable_exp.comp (measurable_id.const_mul (-q))).mul
      (Q.measurable_transProb_real x y)
  symm; refine (integral_eq_lintegral_of_nonneg_ae (.of_forall fun t : ℝ ↦ mul_nonneg
    (Real.exp_pos _).le (Q.transProb_nonneg t.toNNReal x y)) hm.aestronglyMeasurable).trans ?_
  rw [resolvent_def, Q.expKill_resolventENN_eq hq x y]
  refine congrArg ENNReal.toReal (setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, Q.ofReal_transProb]
/-- Stopping-time Laplace transform under constant exponential killing in `ℝ≥0∞`. -/
theorem expKill_ctmcLaw_stopping_inter_lt_lifetime_eq {q : ℝ} (hq : 0 ≤ q) (x : S)
    {T : CTMCPath S → WithTop ℝ≥0} (hT : IsStoppingTime (CTMCPath.ctmcFiltration (S := S)) T)
    {Γ : Set (CTMCPath S)} (hΓ : MeasurableSet[hT.measurableSpace] Γ) :
    (Q.expKill hq).ctmcLaw (some x) (Γ ∩ {ω | T ω < ω.lifetime}) =
      ∫⁻ ω in Γ ∩ {ω | T ω < ω.lifetime},
        ENNReal.ofReal (Real.exp (-q * (((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)))
          ∂(Q.ctmcLaw (some x)) := by
  rw [expKill_def, Q.diagKill_ctmcLaw_stopping_inter_lt_lifetime_eq _ _ x hT hΓ]
  refine setLIntegral_congr_fun ((hT.measurableSpace_le Γ hΓ).inter
    (measurableSet_lt hT.measurable' CTMCPath.measurable_lifetime)) fun ω hω ↦ ?_
  have hne : T ω ≠ (⊤ : WithTop ℝ≥0) := fun htop ↦
    absurd (htop ▸ hω.2 : (⊤ : WithTop ℝ≥0) < ω.lifetime) (not_lt.mpr le_top)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
  have htu : (T ω).untopD (0 : ℝ≥0) = t := by rw [← ht, WithTop.untopD_coe]
  rw [htu, CTMCPath.pathIntegralCost_const_of_lt_lifetime q hq ω t (ht ▸ hω.2),
    ennExpNeg_ofReal (mul_nonneg hq t.coe_nonneg), neg_mul]
/-- Real-valued stopping-time Laplace transform under constant exponential killing. -/
theorem expKill_ctmcLaw_stopping_inter_lt_lifetime_real_eq {q : ℝ} (hq : 0 ≤ q) (x : S)
    {T : CTMCPath S → WithTop ℝ≥0} (hT : IsStoppingTime (CTMCPath.ctmcFiltration (S := S)) T)
    {Γ : Set (CTMCPath S)} (hΓ : MeasurableSet[hT.measurableSpace] Γ) :
    ((Q.expKill hq).ctmcLaw (some x)).real (Γ ∩ {ω | T ω < ω.lifetime}) =
      ∫ ω in Γ ∩ {ω | T ω < ω.lifetime},
        Real.exp (-q * (((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) ∂(Q.ctmcLaw (some x)) := by
  rw [Measure.real_def, Q.expKill_ctmcLaw_stopping_inter_lt_lifetime_eq hq x hT hΓ]
  exact (integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
    (Real.measurable_exp.comp (measurable_const.mul (NNReal.continuous_coe.measurable.comp
      (measurable_untopD_comp_dk hT.measurable')))).aestronglyMeasurable).symm
/-- First-hitting-time Laplace transform under constant exponential killing in `ℝ≥0∞`. -/
theorem expKill_firstHitTime_eq {q : ℝ} (hq : 0 ≤ q) (B : Set S) (x : S) :
    (Q.expKill hq).ctmcLaw (some x) {ω : CTMCPath S | ω.firstHitTime B < ω.lifetime} =
      ∫⁻ ω in {ω : CTMCPath S | ω.firstHitTime B < ω.lifetime},
        ENNReal.ofReal (Real.exp (-q * (((ω.firstHitTime B).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)))
          ∂(Q.ctmcLaw (some x)) := by
  have hT := CTMCPath.isStoppingTime_firstHitTime (S := S) (Set.to_countable B).measurableSet
  simpa only [Set.univ_inter] using Q.expKill_ctmcLaw_stopping_inter_lt_lifetime_eq hq x hT
    (@MeasurableSet.univ _ hT.measurableSpace)
/-- Real-valued first-hitting-time Laplace transform under constant exponential killing. -/
theorem expKill_firstHitTime_real_eq {q : ℝ} (hq : 0 ≤ q) (B : Set S) (x : S) :
    ((Q.expKill hq).ctmcLaw (some x)).real {ω : CTMCPath S | ω.firstHitTime B < ω.lifetime} =
      ∫ ω in {ω : CTMCPath S | ω.firstHitTime B < ω.lifetime},
        Real.exp (-q * (((ω.firstHitTime B).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ))
          ∂(Q.ctmcLaw (some x)) := by
  have hT := CTMCPath.isStoppingTime_firstHitTime (S := S) (Set.to_countable B).measurableSet
  simpa only [Set.univ_inter] using Q.expKill_ctmcLaw_stopping_inter_lt_lifetime_real_eq hq x hT
    (@MeasurableSet.univ _ hT.measurableSpace)
end ExpKillFeynmanKac
end QMatrix
end ProbabilityTheory
