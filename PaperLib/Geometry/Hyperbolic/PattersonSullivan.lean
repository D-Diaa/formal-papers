module

public import PaperLib.Geometry.Hyperbolic.PattersonSullivan.PoincareBall
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Complex.Fuchsian.ProperAction

/-!
# Patterson–Sullivan Construction and Paradoxical Decompositions

Building on `PaperLib.Geometry.Hyperbolic.PattersonSullivan.PoincareBall`, this module
develops Patterson's slowly varying weight construction and weak-$*$ compactness extraction of a
compatible family of `D`-conformal densities indexed by a subset family (Culler–Shalen
Proposition 4.2), and Culler–Shalen's paradoxical decomposition of a Patterson–Sullivan density for
a discrete free group of hyperbolic isometries.

## Main declarations

* `PaperLib.HyperbolicConformal.exists_pattersonSullivan_family`: Patterson–Sullivan existence
  theorem for any infinite uniformly discrete subset `W ⊆ HypSpace m` (`1 ≤ m`) and subset family
  `ℬ` with `W ∈ ℬ`.
* `PaperLib.HyperbolicConformal.isUniformlyDiscrete_orbit_of_sep`,
  `PaperLib.HyperbolicConformal.exists_hypDist_pos_of_properlyDiscontinuousSMul`,
  `PaperLib.HyperbolicConformal.exists_hypDist_pos_of_discreteTopology_psl2R`: uniform orbit
  discreteness from positive basepoint displacement, proper discontinuity on `HypSpace m`, and
  discrete free Fuchsian subgroups of `PSL(2, ℝ)`.
* `PaperLib.HyperbolicConformal.exists_paradoxical_conformalDensity`,
  `PaperLib.HyperbolicConformal.exists_paradoxical_conformalDensity_of_discreteTopology`:
  paradoxical decomposition of a `Γ`-invariant `D`-conformal density for a discrete free group of
  isometries (with specialization to discrete free Fuchsian subgroups of `PSL(2, ℝ)`).

## References

* S. J. Patterson, *The limit set of a Fuchsian group*, Acta Math. 136 (1976), 241–273,
  DOI `10.1007/BF02392046`.
* D. Sullivan, *The density at infinity of a discrete group of hyperbolic motions*, Publ. Math.
  IHÉS 50 (1979), 171–202, DOI `10.1007/BF02684773`.
* P. J. Nicholls, *The Ergodic Theory of Discrete Groups*, Cambridge University Press, 1989,
  DOI `10.1017/CBO9780511600678`.
* M. Culler and P. B. Shalen, *Paradoxical decompositions, 2-generator Kleinian groups, and volumes
  of hyperbolic 3-manifolds*, J. Amer. Math. Soc. 5 (1992), 231–288,
  DOI `10.1090/S0894-0347-1992-1135928-4`.
* G. He, *Short curves on hyperbolic surfaces* (2017), `arXiv:1706.09069`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real InnerProductSpace MatrixGroups UpperHalfPlane
open scoped BoundedContinuousFunction

namespace PaperLib.HyperbolicConformal

open TauCeti TauCeti.Mostow TauCeti.Mostow.LorentzGroup

private abbrev ClosedUnitBall (m : ℕ) : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1

/-! ### Part 1: Patterson–Sullivan Construction with Subset Family -/

section PattersonSullivan

variable {m : ℕ}

private theorem exists_patterson_weight (hm : 1 ≤ m) {W : Set (HypSpace m)}
    (hW : IsUniformlyDiscrete W) (hinf : W.Infinite) :
    ∃ h : ℝ → ℝ, (∀ r, 0 < h r) ∧ Monotone h ∧
      (∀ t : ℝ, Tendsto (fun r ↦ h (r + t) / h r) atTop (𝓝 1)) ∧
      (∀ s : ℝ, criticalExponent W < s →
        Summable fun w : W ↦ h (hypDist (hypOrigin m) w) *
          Real.exp (-s * hypDist (hypOrigin m) w)) ∧
      ¬ Summable fun w : W ↦ h (hypDist (hypOrigin m) w) *
          Real.exp (-criticalExponent W * hypDist (hypOrigin m) w) := by
  classical
  set D := criticalExponent W; set o := hypOrigin m
  have hD0 : 0 ≤ D := (criticalExponent_mem_Icc hm hW).1
  by_cases hdiv : ¬ Summable fun w : W ↦ Real.exp (-D * hypDist o w)
  · exact ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, monotone_const, fun _ ↦ by simp,
      fun s hs ↦ by simpa using summable_of_criticalExponent_lt hm hW hs, by simpa using hdiv⟩
  push Not at hdiv
  have hDpos : 0 < D := by
    by_contra hle; have hDzero : D = 0 := le_antisymm (not_lt.mp hle) hD0
    have h1 : Summable fun _ : W ↦ (1 : ℝ) := by simpa [hDzero] using hdiv
    have hmem := h1.tendsto_cofinite_zero.eventually (Metric.ball_mem_nhds 0 zero_lt_one)
    have hfin : (Set.univ : Set W).Finite := (Filter.mem_cofinite.mp hmem).subset fun _ _ h ↦ by
      simp at h
    exact hinf ((hfin.image Subtype.val).subset fun w hw ↦ ⟨⟨w, hw⟩, trivial, rfl⟩)
  have hfin_lt : ∀ R : ℝ, {w : W | hypDist o w < R}.Finite := fun R ↦
    ((finite_inter_closedBall_of_isUniformlyDiscrete hW o R).subset
      (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w.2, (Set.mem_ofPred_eq.mp hw).le⟩)).of_finite_image
      Subtype.val_injective.injOn
  have hstep : ∀ (r₀ ε : ℝ), 0 ≤ r₀ → 0 < ε → ε < D →
      ∃ r₁ : ℝ, r₀ + 1 ≤ r₁ ∧
        1 ≤ ∑' w : W, if r₀ ≤ hypDist o w ∧ hypDist o w < r₁
          then Real.exp (-(D - ε) * hypDist o w) else 0 := by
    intro r₀ ε _hr₀ hε hεD
    have hnot : ¬ Summable fun w : W ↦ Real.exp (-(D - ε) * hypDist o w) :=
      not_summable_of_lt_criticalExponent (by linarith) (by linarith)
    have hnot' : ¬ Summable fun w : W ↦
        if r₀ ≤ hypDist o w then Real.exp (-(D - ε) * hypDist o w) else 0 := fun hs ↦ by
      have hdiff : Summable fun w : W ↦
          if hypDist o w < r₀ then Real.exp (-(D - ε) * hypDist o w) else 0 :=
        summable_of_ne_finset_zero (s := (hfin_lt r₀).toFinset) fun w hw ↦
          ite_eq_right (by simpa using hw)
      exact hnot ((hs.add hdiff).congr fun w ↦ by
        by_cases h : r₀ ≤ hypDist o w <;> simp [h, not_lt.mpr, not_le.mp])
    have ⟨F, hF⟩ : ∃ F : Finset W, 1 ≤ ∑ w ∈ F,
        if r₀ ≤ hypDist o w then Real.exp (-(D - ε) * hypDist o w) else 0 := by
      by_contra hall; push Not at hall
      exact hnot' (summable_of_sum_le (fun _ ↦ by split_ifs <;> positivity) fun F ↦ (hall F).le)
    set r₁ : ℝ := max (r₀ + 1) ((F.sup' (by
        by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; simp [hem] at hF; linarith)
      fun w ↦ hypDist o w) + 1)
    have hfin1 : {w : W | r₀ ≤ hypDist o w ∧ hypDist o w < r₁}.Finite :=
      (hfin_lt r₁).subset fun _ hw ↦ hw.2
    refine ⟨r₁, le_max_left _ _, ?_⟩
    rw [tsum_eq_sum (s := hfin1.toFinset) fun w hw ↦ ite_eq_right (by simpa using hw)]
    have hFsub : F.filter (fun w : W ↦ r₀ ≤ hypDist o w) ⊆ hfin1.toFinset := fun w hw ↦
      hfin1.mem_toFinset.mpr ⟨(Finset.mem_filter.mp hw).2, lt_of_lt_of_le
        (by linarith [Finset.le_sup' (f := fun u : W ↦ hypDist o u) (Finset.mem_filter.mp hw).1])
        (le_max_right _ _)⟩
    calc 1 ≤ ∑ w ∈ F.filter (fun w : W ↦ r₀ ≤ hypDist o w),
            Real.exp (-(D - ε) * hypDist o w) := by rwa [Finset.sum_filter]
      _ ≤ ∑ w ∈ hfin1.toFinset, Real.exp (-(D - ε) * hypDist o w) :=
          Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ ↦ (Real.exp_pos _).le
      _ = _ := Finset.sum_congr rfl fun w hw ↦ by
          have h := hfin1.mem_toFinset.mp hw; simp [h.1, h.2]
  set ε : ℕ → ℝ := fun n ↦ D / ((n : ℝ) + 2)
  have hε_pos : ∀ n, 0 < ε n := fun _ ↦ div_pos hDpos (by positivity)
  have hε_lt : ∀ n, ε n < D := fun _ ↦ div_lt_self hDpos (by linarith)
  have hε_anti : Antitone ε := fun i j hij ↦ div_le_div_of_nonneg_left hDpos.le
    (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat D).comp (tendsto_add_atTop_nat 2)).congr
      fun n ↦ by simp [ε]
  let seq : ℕ → {x : ℝ // 0 ≤ x} := Nat.rec ⟨0, le_rfl⟩ fun n x ↦
    ⟨Classical.choose (hstep x.1 (ε n) x.2 (hε_pos n) (hε_lt n)),
      by linarith [x.2, (Classical.choose_spec (hstep x.1 (ε n) x.2 (hε_pos n) (hε_lt n))).1]⟩
  let r : ℕ → ℝ := fun n ↦ (seq n).1
  have hr0 : r 0 = 0 := rfl
  have hr_inc : ∀ n, r n + 1 ≤ r (n + 1) := fun n ↦
    (Classical.choose_spec (hstep (seq n).1 (ε n) (seq n).2 (hε_pos n) (hε_lt n))).1
  have hr_sum : ∀ n, 1 ≤ ∑' w : W, if r n ≤ hypDist o w ∧ hypDist o w < r (n + 1)
      then Real.exp (-(D - ε n) * hypDist o w) else 0 := fun n ↦
    (Classical.choose_spec (hstep (seq n).1 (ε n) (seq n).2 (hε_pos n) (hε_lt n))).2
  have hr_ge_nat : ∀ n : ℕ, (n : ℝ) ≤ r n := fun n ↦ by
    induction n with
    | zero => simp [hr0]
    | succ k ih => push_cast; linarith [hr_inc k]
  have hr_strictMono : StrictMono r := strictMono_nat_of_lt_succ fun n ↦ by linarith [hr_inc n]
  have hE_ex : ∀ x : ℝ, ∃ n : ℕ, x < r (n + 1) := fun x ↦ ⟨Nat.floor (max x 0) + 1, by
    have h1 := (le_max_left x 0).trans_lt (Nat.lt_floor_add_one (max x 0))
    have h2 := hr_ge_nat (Nat.floor (max x 0) + 2); push_cast at h2; linarith⟩
  let E : ℕ → ℝ := Nat.rec 0 fun n acc ↦ acc + ε n * (r (n + 1) - r n)
  let idx : ℝ → ℕ := fun x ↦ Nat.find (hE_ex x)
  have hidx_lt : ∀ x, x < r (idx x + 1) := fun x ↦ Nat.find_spec (hE_ex x)
  have hidx_ge : ∀ {x : ℝ}, 0 ≤ x → r (idx x) ≤ x := fun {x} hx ↦ by
    rcases h : idx x with _ | k
    · linarith [hr0]
    · exact le_of_not_gt
        (Nat.find_min (hE_ex x) (show k < idx x by rw [h]; exact Nat.lt_succ_self k))
  let logh : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else E (idx x) + ε (idx x) * (x - r (idx x))
  have hlogh_eq : ∀ (k : ℕ) {x : ℝ}, r k ≤ x → x < r (k + 1) →
      logh x = E k + ε k * (x - r k) := by
    intro k x hkx hxk1
    by_cases hx0 : x ≤ 0
    · have hk0 : k = 0 := by
        by_contra hne
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        linarith [hr_ge_nat k]
      subst hk0; have hx : x = 0 := le_antisymm hx0 (by linarith [hr0])
      subst hx; simp [logh, E, hr0]
    · have hfind : idx x = k := le_antisymm (Nat.find_min' (hE_ex x) hxk1) (le_of_not_gt fun hlt ↦
        by linarith [hidx_lt x, hr_strictMono.monotone (Nat.succ_le_of_lt hlt)])
      simp [logh, hx0, hfind]
  have hseg : ∀ (n : ℕ) {a b : ℝ}, r n ≤ a → a ≤ b → b ≤ r (n + 1) →
      0 ≤ logh b - logh a ∧ logh b - logh a ≤ ε n * (b - a) := by
    intro n a b hna hab hbn1
    have heq_sub : logh b - logh a = ε n * (b - a) := by
      by_cases hb : b < r (n + 1)
      · rw [hlogh_eq n hna (hab.trans_lt hb), hlogh_eq n (hna.trans hab) hb]; ring
      · have hbeq : b = r (n + 1) := le_antisymm hbn1 (not_lt.mp hb); subst hbeq
        have hbn : logh (r (n + 1)) = E (n + 1) := by
          rw [hlogh_eq (n + 1) le_rfl (by linarith [hr_inc (n + 1)])]; simp
        by_cases ha : a < r (n + 1)
        · rw [hlogh_eq n hna ha, hbn]; dsimp only [E]; ring
        · have haeq : a = r (n + 1) := le_antisymm hab (not_lt.mp ha); subst haeq; ring
    rw [heq_sub]; exact ⟨mul_nonneg (hε_pos n).le (sub_nonneg.mpr hab), le_rfl⟩
  have hchain : ∀ (i j : ℕ), i ≤ j →
      ∀ {x y : ℝ}, r i ≤ x → x ≤ r (i + 1) → r j ≤ y → y ≤ r (j + 1) → x ≤ y →
        0 ≤ logh y - logh x ∧ logh y - logh x ≤ ε i * (y - x) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro x y hix _ _ hy1 hxy; exact hseg i hix hxy hy1
    | succ j hij ih =>
      intro x y hix hx1 hj1y hy2 _
      have h1 := ih hix hx1 (hr_strictMono.monotone (Nat.le_succ j)) le_rfl
        (hx1.trans (hr_strictMono.monotone (Nat.succ_le_succ hij)))
      have h2 := hseg (j + 1) le_rfl hj1y hy2
      exact ⟨by linarith, by nlinarith [hε_anti (hij.trans (Nat.le_succ j)), sub_nonneg.mpr hj1y]⟩
  have hlogh_le_add : ∀ (k : ℕ) {x y : ℝ}, r k ≤ x → x ≤ y →
      logh y - logh x ≤ ε k * (y - x) := by
    intro k x y hkx hxy
    have hx0 : 0 ≤ x := ((Nat.cast_nonneg k).trans (hr_ge_nat k)).trans hkx
    have hki : k ≤ idx x := le_of_not_gt fun hlt ↦
      by linarith [hidx_lt x, hr_strictMono.monotone (Nat.succ_le_of_lt hlt)]
    have hij : idx x ≤ idx y := le_of_not_gt fun hlt ↦
      by linarith [hidx_lt y, hidx_ge hx0, hr_strictMono.monotone (Nat.succ_le_of_lt hlt)]
    nlinarith [(hchain (idx x) (idx y) hij (hidx_ge hx0) (hidx_lt x).le (hidx_ge (hx0.trans hxy))
      (hidx_lt y).le hxy).2, hε_anti hki, sub_nonneg.mpr hxy]
  have hlogh_mono : Monotone logh := fun x y hxy ↦ by
    by_cases hx0 : x ≤ 0
    · rw [show logh x = 0 by simp [logh, hx0]]
      by_cases hy0 : y ≤ 0
      · simp [logh, hy0]
      · have hypos : 0 ≤ y := le_of_not_ge hy0
        have h00 : logh 0 = 0 := by simp [logh]
        linarith [(hchain 0 (idx y) (Nat.zero_le _) (by simp [hr0]) (by linarith [hr_inc 0, hr0])
          (hidx_ge hypos) (hidx_lt y).le hypos).1]
    · have hxpos : 0 ≤ x := le_of_not_ge hx0
      have hij : idx x ≤ idx y := le_of_not_gt fun hlt ↦
        by linarith [hidx_lt y, hidx_ge hxpos, hr_strictMono.monotone (Nat.succ_le_of_lt hlt)]
      linarith [(hchain (idx x) (idx y) hij (hidx_ge hxpos) (hidx_lt x).le
        (hidx_ge (hxpos.trans hxy)) (hidx_lt y).le hxy).1]
  have hE_ge : ∀ n : ℕ, ε n * r n ≤ E n := fun n ↦ by
    induction n with
    | zero => simp [E, hr0]
    | succ k ih =>
      dsimp only [E]
      nlinarith [hε_anti (Nat.le_succ k), (Nat.cast_nonneg k).trans (hr_ge_nat k), hr_inc k]
  let h : ℝ → ℝ := fun x ↦ Real.exp (logh x)
  refine ⟨h, fun _ ↦ Real.exp_pos _,
    fun _ _ hxy ↦ Real.exp_le_exp.mpr (hlogh_mono hxy), ?_, ?_, ?_⟩
  · intro t
    have hdiff : Tendsto (fun x ↦ logh (x + t) - logh x) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro η hη
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_tendsto) (η / (|t| + 1)) (by positivity)
      have hεN : ε N < η / (|t| + 1) := by
        simpa [Real.dist_eq, abs_of_pos (hε_pos N)] using hN N le_rfl
      have h2 : ε N * |t| < η := by
        have : ε N * |t| < (η / (|t| + 1)) * (|t| + 1) := by nlinarith [hε_pos N, abs_nonneg t]
        rwa [div_mul_cancel₀ η (by positivity)] at this
      refine ⟨r N + |t|, fun x hx ↦ ?_⟩
      rw [Real.dist_eq, sub_zero]
      by_cases ht : 0 ≤ t
      · rw [abs_of_nonneg (sub_nonneg.mpr (hlogh_mono (by linarith)))]
        have h1 := hlogh_le_add N (by linarith [abs_nonneg t]) (by linarith : x ≤ x + t)
        rw [abs_of_nonneg ht] at h2; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr (hlogh_mono (by linarith))), neg_sub]
        have h1 := hlogh_le_add N (by linarith [neg_abs_le t]) (by linarith : x + t ≤ x)
        rw [abs_of_neg (not_le.mp ht)] at h2; linarith
    simpa only [Real.exp_zero] using ((Real.continuous_exp.tendsto 0).comp hdiff).congr
      fun x ↦ by dsimp only [h, Function.comp_apply]; rw [Real.exp_sub]
  · intro s hs
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_tendsto) ((s - D) / 2) (by linarith)
    have hεN : ε N < (s - D) / 2 := by
      simpa [Real.dist_eq, abs_of_pos (hε_pos N)] using hN N le_rfl
    set C := h (r N)
    refine ((summable_of_criticalExponent_lt hm hW (by linarith : D < s - ε N)).mul_left
      C).of_nonneg_of_le (fun _ ↦ by positivity) fun w ↦ ?_
    have hbound : h (hypDist o w) ≤ C * Real.exp (ε N * hypDist o w) := by
      by_cases hx : hypDist o w ≤ r N
      · nlinarith [Real.exp_le_exp.mpr (hlogh_mono hx),
          Real.one_le_exp (mul_nonneg (hε_pos N).le (hypDist_nonneg o w)),
          Real.exp_pos (logh (r N))]
      · have hle := hlogh_le_add N le_rfl (le_of_not_ge hx)
        have hrN0 : 0 ≤ ε N * r N :=
          mul_nonneg (hε_pos N).le ((Nat.cast_nonneg N).trans (hr_ge_nat N))
        dsimp only [h, C]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc h (hypDist o w) * Real.exp (-s * hypDist o w)
        ≤ C * Real.exp (ε N * hypDist o w) * Real.exp (-s * hypDist o w) :=
          mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
      _ = C * Real.exp (-(s - ε N) * hypDist o w) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · intro hsum
    have hfin_shell : ∀ n : ℕ, {w : W | r n ≤ hypDist o w ∧ hypDist o w < r (n + 1)}.Finite :=
      fun n ↦ (hfin_lt (r (n + 1))).subset fun _ hw ↦ hw.2
    have hge_one : ∀ n : ℕ, 1 ≤ ∑ w ∈ (hfin_shell n).toFinset,
        h (hypDist o w) * Real.exp (-D * hypDist o w) := fun n ↦ by
      refine (hr_sum n).trans ?_
      rw [tsum_eq_sum (s := (hfin_shell n).toFinset) fun w hw ↦ ite_eq_right (by simpa using hw)]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      have hw' : r n ≤ hypDist o w ∧ hypDist o w < r (n + 1) :=
        (hfin_shell n).mem_toFinset.mp hw
      rw [ite_eq_left hw']; dsimp only [h]; rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by rw [hlogh_eq n hw'.1 hw'.2]; linarith [hE_ge n])
    set M := Nat.floor (∑' w : W, h (hypDist o w) * Real.exp (-D * hypDist o w)) + 1
    have hdisj : (Finset.range M : Set ℕ).PairwiseDisjoint fun n ↦ (hfin_shell n).toFinset := by
      intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro w hwi hwj
      have hi : r i ≤ hypDist o w ∧ hypDist o w < r (i + 1) :=
        (hfin_shell i).mem_toFinset.mp hwi
      have hj : r j ≤ hypDist o w ∧ hypDist o w < r (j + 1) :=
        (hfin_shell j).mem_toFinset.mp hwj
      rcases lt_or_gt_of_ne hij with hlt | hgt <;>
        linarith [hr_strictMono.monotone (Nat.succ_le_of_lt ‹_›)]
    have hsum_le := hsum.sum_le_tsum ((Finset.range M).biUnion fun n ↦ (hfin_shell n).toFinset)
      fun _ _ ↦ by positivity
    rw [Finset.sum_biUnion hdisj] at hsum_le
    have hM_le : (M : ℝ) ≤ ∑ n ∈ Finset.range M, ∑ w ∈ (hfin_shell n).toFinset,
        h (hypDist o w) * Real.exp (-D * hypDist o w) := by
      simpa using Finset.sum_le_sum fun n (_ : n ∈ Finset.range M) ↦ hge_one n
    have hM_gt : ∑' w : W, h (hypDist o w) * Real.exp (-D * hypDist o w) < (M : ℝ) := by
      dsimp only [M]; push_cast; exact Nat.lt_floor_add_one _
    linarith

private theorem comap_sphereToClosedBall_equivariant {D : ℝ} (g : LorentzGroup m)
    (ν₁ ν₂ : Measure (ClosedUnitBall m))
    (hmap₁ : Measure.map sphereToClosedBall (ν₁.comap sphereToClosedBall) = ν₁)
    (hmap₂ : Measure.map sphereToClosedBall (ν₂.comap sphereToClosedBall) = ν₂)
    (hmap_X : Measure.map (lorentzClosedBall g) ν₁ =
      ν₂.withDensity
        (fun v ↦ ENNReal.ofReal (extPoissonKernel (hypOrigin m) (g • hypOrigin m) v ^ D))) :
    Measure.map (fun θ : HypSphere m ↦ g • θ) (ν₁.comap sphereToClosedBall) =
      (ν₂.comap sphereToClosedBall).withDensity
        (fun θ ↦ ENNReal.ofReal (poissonKernel (hypOrigin m) (g • hypOrigin m) θ ^ D)) := by
  have hme : MeasurableEmbedding (sphereToClosedBall (m := m)) :=
    (continuous_sphereToClosedBall.isClosedEmbedding
      sphereToClosedBall_injective).measurableEmbedding
  have hmeas_g : Measurable (fun θ : HypSphere m ↦ g • θ) :=
    (continuous_lorentzAction_sphere g).measurable
  have hmeas_l : Measurable (lorentzClosedBall g) := (continuous_lorentzClosedBall g).measurable
  ext s hs
  have himg_comm : (lorentzClosedBall g) ⁻¹' (sphereToClosedBall '' s) ∩
      Set.range sphereToClosedBall = sphereToClosedBall '' ((fun θ ↦ g • θ) ⁻¹' s) := by
    ext v; constructor
    · rintro ⟨hv, θ, rfl⟩
      rw [Set.mem_preimage, lorentzClosedBall_sphereToClosedBall] at hv
      obtain ⟨θ', hθ's, heq⟩ := hv
      exact ⟨θ, by change g • θ ∈ s; rwa [← sphereToClosedBall_injective heq], rfl⟩
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨by rw [Set.mem_preimage, lorentzClosedBall_sphereToClosedBall]; exact ⟨g • θ, hθ, rfl⟩,
        θ, rfl⟩
  have hLHS : Measure.map (fun θ ↦ g • θ) (ν₁.comap sphereToClosedBall) s =
      Measure.map (lorentzClosedBall g) ν₁ (sphereToClosedBall '' s) := by
    conv_rhs => rw [← hmap₁]
    rw [Measure.map_apply hmeas_g hs, hme.comap_apply,
      Measure.map_apply hmeas_l (hme.measurableSet_image.mpr hs), hme.map_comap,
      Measure.restrict_apply (hmeas_l (hme.measurableSet_image.mpr hs)), himg_comm]
  have hRHS : (ν₂.comap sphereToClosedBall).withDensity
      (fun θ ↦ ENNReal.ofReal (poissonKernel (hypOrigin m) (g • hypOrigin m) θ ^ D)) s =
      (ν₂.withDensity
        (fun v ↦ ENNReal.ofReal (extPoissonKernel (hypOrigin m) (g • hypOrigin m) v ^ D)))
        (sphereToClosedBall '' s) := by
    rw [withDensity_apply _ hs]
    conv_rhs => rw [← hmap₂]
    rw [withDensity_apply _ (hme.measurableSet_image.mpr hs),
      setLIntegral_map (hme.measurableSet_image.mpr hs)
        ((continuous_extPoissonKernel (hypOrigin m) (g • hypOrigin m)).rpow_const
          (fun v ↦ Or.inl (extPoissonKernel_pos _ _ v).ne')).measurable.ennreal_ofReal
        hme.measurable, Set.preimage_image_eq s sphereToClosedBall_injective]
    exact setLIntegral_congr_fun hs fun θ _ ↦ by rw [extPoissonKernel_sphere]
  rw [hLHS, hRHS, hmap_X]

private theorem equivariance_limit_measure_X {W : Set (HypSpace m)} (hW : IsUniformlyDiscrete W)
    {D : ℝ} (hD0 : 0 ≤ D) {h : ℝ → ℝ} (hh_pos : ∀ r, 0 < h r) (hh_mono : Monotone h)
    (hh_sv : ∀ t : ℝ, Tendsto (fun r ↦ h (r + t) / h r) atTop (𝓝 1))
    {s : ℕ → ℝ} (hs_gt : ∀ n, D < s n) (hs_le1 : ∀ n, s n ≤ D + 1)
    {U : Filter ℕ} [NeBot U] (hs_U : Tendsto s U (𝓝 D))
    {Z : ℕ → ℝ} (hZ_pos : ∀ n, 0 < Z n)
    {B₁ B₂ : Set (HypSpace m)} (hB₁W : B₁ ⊆ W) (hB₂W : B₂ ⊆ W)
    (hsumW : ∀ n, Summable fun w : W ↦
      h (hypDist (hypOrigin m) w) * Real.exp (-s n * hypDist (hypOrigin m) w))
    (hB₂_le_Z : ∀ n, ∑' u : B₂,
      h (hypDist (hypOrigin m) u.1) * Real.exp (-s n * hypDist (hypOrigin m) u.1) ≤ Z n)
    (hfin_zero : ∀ S : Set (HypSpace m), S.Finite →
      Tendsto (fun n ↦ (Z n)⁻¹ * ∑' u : B₂,
        S.indicator (fun x ↦
          h (hypDist (hypOrigin m) x) * Real.exp (-s n * hypDist (hypOrigin m) x))
          u.1) U (𝓝 0))
    (ν₁ ν₂ : Measure (ClosedUnitBall m)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hlim₁ : ∀ f : ClosedUnitBall m →ᵇ ℝ,
      Tendsto (fun n ↦ (Z n)⁻¹ * ∑' w : B₁,
        (h (hypDist (hypOrigin m) w.1) * Real.exp (-s n * hypDist (hypOrigin m) w.1)) *
          f (poincareBallEmbed w.1)) U (𝓝 (∫ v, f v ∂ν₁)))
    (hlim₂ : ∀ f : ClosedUnitBall m →ᵇ ℝ,
      Tendsto (fun n ↦ (Z n)⁻¹ * ∑' u : B₂,
        (h (hypDist (hypOrigin m) u.1) * Real.exp (-s n * hypDist (hypOrigin m) u.1)) *
          f (poincareBallEmbed u.1)) U (𝓝 (∫ v, f v ∂ν₂)))
    (g : LorentzGroup m) (himg : (fun x ↦ g • x) '' B₁ = B₂) :
    Measure.map (lorentzClosedBall g) ν₁ =
      ν₂.withDensity
        (fun v ↦ ENNReal.ofReal (extPoissonKernel (hypOrigin m) (g • hypOrigin m) v ^ D)) := by
  classical
  set o : HypSpace m := hypOrigin m
  set wt : ℕ → HypSpace m → ℝ := fun n w ↦ h (hypDist o w) * Real.exp (-s n * hypDist o w)
  have hwt_pos : ∀ n w, 0 < wt n w := fun _ _ ↦ mul_pos (hh_pos _) (Real.exp_pos _)
  have hwt_sum_B : ∀ (n : ℕ) {B : Set (HypSpace m)}, B ⊆ W → Summable fun w : B ↦ wt n w :=
    fun n _ hBW ↦ (hsumW n).comp_injective (Set.inclusion_injective hBW)
  have hcont_K : Continuous (fun v : ClosedUnitBall m ↦ extPoissonKernel o (g • o) v ^ D) :=
    (continuous_extPoissonKernel o (g • o)).rpow_const fun v ↦
      Or.inl (extPoissonKernel_pos o (g • o) v).ne'
  have : IsFiniteMeasure (ν₂.withDensity
      (fun v ↦ ENNReal.ofReal (extPoissonKernel o (g • o) v ^ D))) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_K.continuousOn
    refine ⟨?_⟩
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono fun v ↦ ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (hC v (Set.mem_univ v)))) ?_
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν₂ _)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  rw [integral_map (continuous_lorentzClosedBall g).measurable.aemeasurable
    f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hcont_K.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (extPoissonKernel_pos o (g • o) _).le D),
    smul_eq_mul]
  let fg : ClosedUnitBall m →ᵇ ℝ :=
    f.compContinuous ⟨lorentzClosedBall g, continuous_lorentzClosedBall g⟩
  let fK : ClosedUnitBall m →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun v ↦ extPoissonKernel o (g • o) v ^ D * f v, hcont_K.mul f.continuous⟩
  have hdiff_zero : Tendsto (fun n ↦
      (Z n)⁻¹ * (∑' w : B₁, wt n w.1 * fg (poincareBallEmbed w.1)) -
      (Z n)⁻¹ * (∑' u : B₂, wt n u.1 * fK (poincareBallEmbed u.1))) U (𝓝 0) := by
    let e : B₁ ≃ B₂ :=
      { toFun := fun w ↦ ⟨g • w.1, himg ▸ ⟨w.1, w.2, rfl⟩⟩
        invFun := fun u ↦ ⟨g⁻¹ • u.1, by
          obtain ⟨w, hw, hgw⟩ := show u.1 ∈ (fun x ↦ g • x) '' B₁ from himg.symm ▸ u.2
          rwa [← hgw, inv_smul_smul]⟩
        left_inv := fun w ↦ Subtype.ext (inv_smul_smul g w.1)
        right_inv := fun u ↦ Subtype.ext (smul_inv_smul g u.1) }
    have hrew : ∀ n,
        (Z n)⁻¹ * (∑' w : B₁, wt n w.1 * fg (poincareBallEmbed w.1)) -
        (Z n)⁻¹ * (∑' u : B₂, wt n u.1 * fK (poincareBallEmbed u.1)) =
        (Z n)⁻¹ * ∑' u : B₂, wt n u.1 * f (poincareBallEmbed u.1) *
          ((h (hypDist (g • o) u.1) / h (hypDist o u.1)) *
            Real.exp (hypDist o u.1 - hypDist (g • o) u.1) ^ s n -
            extPoissonKernel o (g • o) (poincareBallEmbed u.1) ^ D) := fun n ↦ by
      rw [← mul_sub]; congr 1
      have hsum1 : Summable fun u : B₂ ↦
          wt n (e.symm u).1 * fg (poincareBallEmbed (e.symm u).1) :=
        ((hwt_sum_B n hB₁W).mul_right ‖fg‖).comp_injective e.symm.injective
          |>.of_norm_bounded fun u ↦ by
            rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hwt_pos n _)]
            exact mul_le_mul_of_nonneg_left (fg.norm_coe_le_norm _) (hwt_pos n _).le
      have hsum2 : Summable fun u : B₂ ↦ wt n u.1 * fK (poincareBallEmbed u.1) :=
        ((hwt_sum_B n hB₂W).mul_right ‖fK‖).of_norm_bounded fun u ↦ by
          rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hwt_pos n _)]
          exact mul_le_mul_of_nonneg_left (fK.norm_coe_le_norm _) (hwt_pos n _).le
      rw [← e.symm.tsum_eq, ← hsum1.tsum_sub hsum2]
      refine tsum_congr fun u ↦ ?_
      have hdist_eq : hypDist o (g⁻¹ • u.1) = hypDist (g • o) u.1 := by
        rw [← hypDist_smul g o (g⁻¹ • u.1), smul_inv_smul]
      have hfg_eq : fg (poincareBallEmbed (e.symm u).1) = f (poincareBallEmbed u.1) := by
        change f (lorentzClosedBall g (poincareBallEmbed (g⁻¹ • u.1))) = _
        rw [lorentzClosedBall_poincareBallEmbed, smul_inv_smul]
      have hterm1 : wt n (e.symm u).1 =
          wt n u.1 * ((h (hypDist (g • o) u.1) / h (hypDist o u.1)) *
            Real.exp (hypDist o u.1 - hypDist (g • o) u.1) ^ s n) := by
        change h (hypDist o (g⁻¹ • u.1)) * Real.exp (-s n * hypDist o (g⁻¹ • u.1)) = _
        rw [hdist_eq, ← Real.exp_mul]; dsimp only [wt]
        have hexp : Real.exp (-s n * hypDist o u.1) *
            Real.exp ((hypDist o u.1 - hypDist (g • o) u.1) * s n) =
            Real.exp (-s n * hypDist (g • o) u.1) := by rw [← Real.exp_add]; congr 1; ring
        rw [← hexp]; field_simp [(hh_pos _).ne']
      rw [hfg_eq, hterm1]
      change _ - wt n u.1 * (extPoissonKernel o (g • o) (poincareBallEmbed u.1) ^ D *
        f (poincareBallEmbed u.1)) = _
      ring
    rw [Metric.tendsto_nhds]; intro ε hε
    set t : ℝ := hypDist o (g • o); set K_max : ℝ := Real.exp t; set K_min : ℝ := Real.exp (-t)
    have hK_bounds : ∀ u : HypSpace m,
        K_min ≤ Real.exp (hypDist o u - hypDist (g • o) u) ∧
        Real.exp (hypDist o u - hypDist (g • o) u) ≤ K_max := fun u ↦
      ⟨Real.exp_le_exp.mpr (by
        have := hypDist_triangle (g • o) o u; rw [hypDist_comm (g • o) o] at this; linarith),
       Real.exp_le_exp.mpr (by linarith [hypDist_triangle o (g • o) u])⟩
    have hP_bounds : ∀ v : ClosedUnitBall m, K_min ≤ extPoissonKernel o (g • o) v ∧
        extPoissonKernel o (g • o) v ≤ K_max := extPoissonKernel_hypOrigin_mem_Icc (g • o)
    set η : ℝ := ε / (2 * (‖f‖ + 1)); have hη_pos : 0 < η := by positivity
    have huc : UniformContinuousOn (fun q : ℝ × ℝ ↦ q.1 ^ q.2)
        (Set.Icc K_min K_max ×ˢ Set.Icc D (D + 1)) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous <|
        continuousOn_fst.rpow continuousOn_snd fun q hq ↦
          Or.inl (lt_of_lt_of_le (Real.exp_pos (-t)) hq.1.1).ne'
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      Metric.uniformContinuousOn_iff.mp huc (η / 4) (by positivity)
    set B_pow : ℝ := Real.exp (t * (D + 1)); have hB_pow_pos : 0 < B_pow := Real.exp_pos _
    obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp (hh_sv t)) (η / (4 * B_pow)) (by positivity)
    obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp (hh_sv (-t))) (η / (4 * B_pow)) (by positivity)
    obtain ⟨R₃, hR₃⟩ := tendsto_exp_sub_dist_sub_extPoissonKernel o (g • o) δ₁ hδ₁_pos
    set R₀ : ℝ := max (max R₁ R₂) R₃
    have hratio_close : ∀ u : HypSpace m, R₀ ≤ hypDist o u →
        |h (hypDist (g • o) u) / h (hypDist o u) - 1| < η / (4 * B_pow) := fun u hu ↦ by
      have hlo : h (hypDist o u + (-t)) / h (hypDist o u) ≤
          h (hypDist (g • o) u) / h (hypDist o u) :=
        div_le_div_of_nonneg_right (hh_mono (by linarith [hypDist_triangle o (g • o) u]))
          (hh_pos _).le
      have hhi : h (hypDist (g • o) u) / h (hypDist o u) ≤
          h (hypDist o u + t) / h (hypDist o u) :=
        div_le_div_of_nonneg_right (hh_mono (by
          have := hypDist_triangle (g • o) o u; rw [hypDist_comm (g • o) o] at this; linarith))
          (hh_pos _).le
      have h1 := hR₁ (hypDist o u) ((le_max_left R₁ R₂).trans ((le_max_left _ R₃).trans hu))
      have h2 := hR₂ (hypDist o u) ((le_max_right R₁ R₂).trans ((le_max_left _ R₃).trans hu))
      rw [Real.dist_eq, abs_lt] at h1 h2; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hs_ev : ∀ᶠ n in U, |s n - D| < δ₁ := by
      filter_upwards [Metric.tendsto_nhds.mp hs_U δ₁ hδ₁_pos] with n hn
      simpa [Real.dist_eq] using hn
    set S₀ : Set (HypSpace m) := W ∩ {u | hypDist o u ≤ R₀}
    set M₀ : ℝ := (h (R₀ + t) / h 0) * B_pow + B_pow
    have hM₀_pos : 0 < M₀ := add_pos_of_nonneg_of_pos
      (mul_nonneg (div_nonneg (hh_pos _).le (hh_pos _).le) hB_pow_pos.le) hB_pow_pos
    have htail_ev := Metric.tendsto_nhds.mp
      (hfin_zero S₀ (finite_inter_closedBall_of_isUniformlyDiscrete hW o R₀))
      (ε / (2 * (‖f‖ + 1) * M₀)) (by positivity)
    filter_upwards [hs_ev, htail_ev] with n hsn htail_dist
    simp_rw [Set.indicator_apply] at htail_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hZ_pos n).le)
      (tsum_nonneg fun _ ↦ by
        split_ifs <;> [exact (hwt_pos n _).le; exact le_rfl]))] at htail_dist
    rw [Real.dist_eq, sub_zero, hrew n, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hZ_pos n).le)]
    have hs_Icc : s n ∈ Set.Icc D (D + 1) := ⟨(hs_gt n).le, hs_le1 n⟩
    have hpow_le : ∀ x ∈ Set.Icc K_min K_max, ∀ p ∈ Set.Icc D (D + 1), x ^ p ≤ B_pow :=
      fun x hx p hp ↦ (Real.rpow_le_rpow (lt_of_lt_of_le (Real.exp_pos (-t)) hx.1).le hx.2
        (hD0.trans hp.1)).trans <| by
          dsimp only [K_max]; rw [← Real.exp_mul]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp.2 (hypDist_nonneg _ _))
    have hterm_bound : ∀ u : B₂,
        ‖wt n u.1 * f (poincareBallEmbed u.1) *
          ((h (hypDist (g • o) u.1) / h (hypDist o u.1)) *
            Real.exp (hypDist o u.1 - hypDist (g • o) u.1) ^ s n -
            extPoissonKernel o (g • o) (poincareBallEmbed u.1) ^ D)‖ ≤
        (‖f‖ + 1) * (M₀ * (if u.1 ∈ S₀ then wt n u.1 else 0) + η * wt n u.1) := fun u ↦ by
      set A := h (hypDist (g • o) u.1) / h (hypDist o u.1)
      set P₁ := Real.exp (hypDist o u.1 - hypDist (g • o) u.1) ^ s n
      set P₂ := extPoissonKernel o (g • o) (poincareBallEmbed u.1) ^ D
      have hP₁_le : P₁ ≤ B_pow := hpow_le _ (hK_bounds u.1) (s n) hs_Icc
      have hP₂_le : P₂ ≤ B_pow :=
        hpow_le _ (hP_bounds (poincareBallEmbed u.1)) D ⟨le_rfl, by linarith⟩
      have hP₁_nn : 0 ≤ P₁ := Real.rpow_nonneg (Real.exp_pos _).le _
      have hP₂_nn : 0 ≤ P₂ := Real.rpow_nonneg (extPoissonKernel_pos _ _ _).le _
      have hf_le : ‖f (poincareBallEmbed u.1)‖ ≤ ‖f‖ + 1 :=
        (f.norm_coe_le_norm _).trans (by linarith)
      have hf_nn : 0 ≤ ‖f‖ + 1 := by linarith [norm_nonneg f]
      rw [norm_mul, norm_mul, Real.norm_eq_abs (wt n u.1), abs_of_pos (hwt_pos n u.1),
        Real.norm_eq_abs (A * P₁ - P₂)]
      by_cases hu : u.1 ∈ S₀
      · simp only [hu, ↓reduceIte]
        have hgu_le : hypDist (g • o) u.1 ≤ R₀ + t := by
          have htr := hypDist_triangle (g • o) o u.1
          rw [hypDist_comm (g • o) o] at htr; linarith [Set.mem_ofPred_eq.mp hu.2]
        have hA_le : A ≤ h (R₀ + t) / h 0 := div_le_div₀ (hh_pos _).le
          (hh_mono hgu_le) (hh_pos 0) (hh_mono (hypDist_nonneg _ _))
        have hdiff_le : |A * P₁ - P₂| ≤ M₀ := by
          have hA_nn : 0 ≤ A := div_nonneg (hh_pos _).le (hh_pos _).le
          have hsum_abs : |A * P₁ - P₂| ≤ A * P₁ + P₂ := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
          have := mul_le_mul hA_le hP₁_le hP₁_nn (div_nonneg (hh_pos _).le (hh_pos _).le)
          dsimp only [M₀]; linarith
        calc wt n u.1 * ‖f (poincareBallEmbed u.1)‖ * |A * P₁ - P₂|
            ≤ wt n u.1 * (‖f‖ + 1) * M₀ := mul_le_mul
              (mul_le_mul_of_nonneg_left hf_le (hwt_pos n u.1).le) hdiff_le
              (abs_nonneg _) (mul_nonneg (hwt_pos n u.1).le hf_nn)
          _ ≤ (‖f‖ + 1) * (M₀ * wt n u.1 + η * wt n u.1) := by
              linarith [mul_nonneg hf_nn (mul_nonneg hη_pos.le (hwt_pos n u.1).le)]
      · simp only [hu, ↓reduceIte, mul_zero, zero_add]
        have hdu : R₀ ≤ hypDist o u.1 := le_of_not_ge fun hle ↦ hu ⟨hB₂W u.2, hle⟩
        have hA_err := hratio_close u.1 hdu
        have hP_err : |P₁ - P₂| < η / 4 := by
          set q₁ : ℝ × ℝ := (Real.exp (hypDist o u.1 - hypDist (g • o) u.1), s n)
          set q₂ : ℝ × ℝ := (extPoissonKernel o (g • o) (poincareBallEmbed u.1), D)
          have hdist_q : dist q₁ q₂ < δ₁ := by
            rw [Prod.dist_eq]; exact max_lt_iff.mpr
              ⟨by rw [Real.dist_eq]; exact hR₃ u.1 ((le_max_right _ R₃).trans hdu), hsn⟩
          have huc_q := hδ₁ q₁ ⟨hK_bounds u.1, hs_Icc⟩ q₂
            ⟨hP_bounds (poincareBallEmbed u.1), ⟨le_rfl, by linarith⟩⟩ hdist_q
          rwa [Real.dist_eq] at huc_q
        have hdiff_le : |A * P₁ - P₂| ≤ η := by
          have htri : |A * P₁ - P₂| ≤ |A - 1| * P₁ + |P₁ - P₂| := by
            rw [show A * P₁ - P₂ = (A - 1) * P₁ + (P₁ - P₂) by ring]
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg hP₁_nn])
          have h1 := mul_le_mul hA_err.le hP₁_le hP₁_nn (by positivity)
          have h2 : (η / (4 * B_pow)) * B_pow = η / 4 := by
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hB_pow_pos.ne']
          linarith
        calc wt n u.1 * ‖f (poincareBallEmbed u.1)‖ * |A * P₁ - P₂|
            ≤ wt n u.1 * (‖f‖ + 1) * η := mul_le_mul
              (mul_le_mul_of_nonneg_left hf_le (hwt_pos n u.1).le) hdiff_le
              (abs_nonneg _) (mul_nonneg (hwt_pos n u.1).le hf_nn)
          _ = (‖f‖ + 1) * (η * wt n u.1) := by ring
    have hS_sum : Summable fun u : B₂ ↦ if u.1 ∈ S₀ then wt n u.1 else 0 :=
      (hwt_sum_B n hB₂W).of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> [exact (hwt_pos n _).le; exact le_rfl])
        (fun _ ↦ by split_ifs <;> [exact le_rfl; exact (hwt_pos n _).le])
    have hsum_rhs := ((hS_sum.mul_left M₀).add
      ((hwt_sum_B n hB₂W).mul_left η)).mul_left (‖f‖ + 1)
    have hsum_norm := hsum_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bound
    set T₀ : ℝ := ∑' u : B₂, if u.1 ∈ S₀ then wt n u.1 else 0
    have htsum_le : |∑' u : B₂, wt n u.1 * f (poincareBallEmbed u.1) *
          ((h (hypDist (g • o) u.1) / h (hypDist o u.1)) *
            Real.exp (hypDist o u.1 - hypDist (g • o) u.1) ^ s n -
            extPoissonKernel o (g • o) (poincareBallEmbed u.1) ^ D)| ≤
        (‖f‖ + 1) * (M₀ * T₀ + η * Z n) :=
      calc _ ≤ ∑' u : B₂, ‖wt n u.1 * f (poincareBallEmbed u.1) * _‖ :=
            norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' u : B₂,
              (‖f‖ + 1) * (M₀ * (if u.1 ∈ S₀ then wt n u.1 else 0) + η * wt n u.1) :=
            Summable.tsum_le_tsum hterm_bound hsum_norm hsum_rhs
        _ = (‖f‖ + 1) * (M₀ * T₀ + η * ∑' u : B₂, wt n u.1) := by
            rw [tsum_mul_left, Summable.tsum_add (hS_sum.mul_left M₀)
              ((hwt_sum_B n hB₂W).mul_left η), tsum_mul_left, tsum_mul_left]
        _ ≤ _ := by gcongr; exact hB₂_le_Z n
    have halg1 : (Z n)⁻¹ * ((‖f‖ + 1) * (M₀ * T₀ + η * Z n)) =
        (‖f‖ + 1) * M₀ * ((Z n)⁻¹ * T₀) + (‖f‖ + 1) * η := by
      have hZn : (Z n)⁻¹ * Z n = 1 := inv_mul_cancel₀ (hZ_pos n).ne'
      linear_combination (‖f‖ + 1) * η * hZn
    have halg2 : (‖f‖ + 1) * M₀ * (ε / (2 * (‖f‖ + 1) * M₀)) + (‖f‖ + 1) * η = ε := by
      dsimp only [η]
      have hf0 : ‖f‖ + 1 ≠ 0 := (by positivity : 0 < ‖f‖ + 1).ne'
      field_simp [hf0, hM₀_pos.ne']; ring
    have hf1_pos : 0 < ‖f‖ + 1 := by positivity
    calc (Z n)⁻¹ * |∑' u : B₂, _|
        ≤ (Z n)⁻¹ * ((‖f‖ + 1) * (M₀ * T₀ + η * Z n)) :=
          mul_le_mul_of_nonneg_left htsum_le (inv_nonneg.mpr (hZ_pos n).le)
      _ = (‖f‖ + 1) * M₀ * ((Z n)⁻¹ * T₀) + (‖f‖ + 1) * η := halg1
      _ < (‖f‖ + 1) * M₀ * (ε / (2 * (‖f‖ + 1) * M₀)) + (‖f‖ + 1) * η :=
          add_lt_add_left (mul_lt_mul_of_pos_left htail_dist (mul_pos hf1_pos hM₀_pos)) _
      _ = ε := halg2
  change ∫ v, fg v ∂ν₁ = ∫ v, fK v ∂ν₂
  linarith [tendsto_nhds_unique ((hlim₁ fg).sub (hlim₂ fK)) hdiff_zero]

/-- **Patterson–Sullivan theorem with subset family** (Culler–Shalen 1992, Proposition 4.2):
given `1 ≤ m`, an infinite uniformly discrete `W ⊆ HypSpace m`, and any family `ℬ` of
subsets of `W` with `W ∈ ℬ`, there exist `D ∈ [0, m]` and `M : Set (HypSpace m) →
ConformalDensity m D` with `(M W).totalMass (hypOrigin m) = 1`, strictly positive total mass
everywhere, zero on finite subsets, additive on disjoint unions, `LorentzGroup m`-equivariant, and
supported on `limitSet B` for every `B ∈ ℬ`. -/
theorem exists_pattersonSullivan_family (hm : 1 ≤ m) {W : Set (HypSpace m)}
    (hW : IsUniformlyDiscrete W) (hinf : W.Infinite)
    {ℬ : Set (Set (HypSpace m))} (hℬ_sub : ∀ B ∈ ℬ, B ⊆ W) (hW_mem : W ∈ ℬ) :
    ∃ (D : ℝ) (M : Set (HypSpace m) → ConformalDensity m D),
      (0 ≤ D ∧ D ≤ (m : ℝ)) ∧
      (M W).totalMass (hypOrigin m) = 1 ∧
      (∀ z : HypSpace m, 0 < (M W).totalMass z) ∧
      (∀ B ∈ ℬ, ∀ z : HypSpace m, (M B).measure z (limitSet B)ᶜ = 0) ∧
      (∀ B ∈ ℬ, ∀ z : HypSpace m, ((M B).measure z).support ⊆ limitSet B) ∧
      (∀ B ∈ ℬ, B.Finite → M B = ConformalDensity.zero) ∧
      (∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, ∀ B₃ ∈ ℬ, Disjoint B₁ B₂ → B₁ ∪ B₂ = B₃ →
        M B₃ = (M B₁).add (M B₂)) ∧
      (∀ (g : LorentzGroup m), ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, (fun x ↦ g • x) '' B₁ = B₂ →
        ∀ z : HypSpace m,
          Measure.map (fun θ : HypSphere m ↦ g • θ) ((M B₁).measure z) =
            (M B₂).measure (g • z)) := by
  classical
  set X := ClosedUnitBall m
  set o : HypSpace m := hypOrigin m; set D : ℝ := criticalExponent W
  have hD_Icc : 0 ≤ D ∧ D ≤ (m : ℝ) := criticalExponent_mem_Icc hm hW
  obtain ⟨h, hh_pos, hh_mono, hh_sv, hh_sum, hh_div⟩ := exists_patterson_weight hm hW hinf
  set s : ℕ → ℝ := fun n ↦ D + 1 / ((n : ℝ) + 1)
  have hs_gt : ∀ n, D < s n := fun n ↦ by
    dsimp only [s]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hs_le1 : ∀ n, s n ≤ D + 1 := fun n ↦ by
    have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by positivity)
    dsimp only [s]; linarith
  have hs_tendsto : Tendsto s atTop (𝓝 D) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp
    simpa [s] using tendsto_const_nhds.add h0
  set wt : ℕ → HypSpace m → ℝ := fun n w ↦ h (hypDist o w) * Real.exp (-s n * hypDist o w)
  have hwt_pos : ∀ n w, 0 < wt n w := fun _ _ ↦ mul_pos (hh_pos _) (Real.exp_pos _)
  have hwt_sum_W : ∀ n, Summable fun w : W ↦ wt n w := fun n ↦ hh_sum (s n) (hs_gt n)
  have hwt_sum_B : ∀ (n : ℕ) {B : Set (HypSpace m)}, B ⊆ W → Summable fun w : B ↦ wt n w :=
    fun n _ hBW ↦ (hwt_sum_W n).comp_injective (Set.inclusion_injective hBW)
  set Z : ℕ → ℝ := fun n ↦ ∑' w : W, wt n w
  have hZ_pos : ∀ n, 0 < Z n := fun n ↦ by
    obtain ⟨w₀, hw₀⟩ := hinf.nonempty
    exact lt_of_lt_of_le (hwt_pos n w₀)
      ((hwt_sum_W n).le_tsum ⟨w₀, hw₀⟩ fun _ _ ↦ (hwt_pos n _).le)
  have hB_le_Z : ∀ (n : ℕ) {B : Set (HypSpace m)}, B ⊆ W → ∑' w : B, wt n w.1 ≤ Z n :=
    fun n B hBW ↦ (hwt_sum_B n hBW).tsum_le_tsum_of_inj (Set.inclusion hBW)
      (Set.inclusion_injective hBW) (fun _ _ ↦ (hwt_pos n _).le) (fun _ ↦ le_rfl) (hwt_sum_W n)
  have hZ_atTop : Tendsto Z atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M
    have ⟨F, hF⟩ : ∃ F : Finset W,
        M + 1 ≤ ∑ w ∈ F, h (hypDist o w) * Real.exp (-D * hypDist o w) := by
      by_contra hall; push Not at hall
      exact hh_div (summable_of_sum_le (fun _ ↦ mul_nonneg (hh_pos _).le (Real.exp_pos _).le)
        fun F ↦ (hall F).le)
    have hlim : Tendsto (fun n ↦ ∑ w ∈ F, wt n w) atTop
        (𝓝 (∑ w ∈ F, h (hypDist o w) * Real.exp (-D * hypDist o w))) :=
      Finset.induction_on F (by simp) fun a s ha ih ↦ by
        simp_rw [Finset.sum_insert ha]
        exact (tendsto_const_nhds.mul
          ((Real.continuous_exp.tendsto _).comp (hs_tendsto.neg.mul tendsto_const_nhds))).add ih
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn; rw [Real.dist_eq, abs_lt] at hdist
    linarith [(hwt_sum_W n).sum_le_tsum F fun _ _ ↦ (hwt_pos n _).le]
  have hW_count : W.Countable := by
    rw [show W = ⋃ k : ℕ, W ∩ {w | hypDist o w ≤ (k : ℝ)} by
      ext w; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun hw ↦ ⟨Nat.ceil (hypDist o w), hw, Nat.le_ceil _⟩, fun ⟨_, hw, _⟩ ↦ hw⟩]
    exact Set.countable_iUnion fun k ↦
      (finite_inter_closedBall_of_isUniformlyDiscrete hW o k).countable
  let rawMeas : ℕ → ℬ → Measure X := fun n B ↦
    ENNReal.ofReal (Z n)⁻¹ • Measure.sum fun w : B.1 ↦
      ENNReal.ofReal (wt n w.1) • Measure.dirac (poincareBallEmbed w.1)
  have hraw_le_one : ∀ (n : ℕ) (B : ℬ), rawMeas n B Set.univ ≤ 1 := fun n B ↦ by
    dsimp only [rawMeas]
    rw [smul_apply, smul_eq_mul, Measure.sum_apply _ .univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .univ, Set.indicator_univ,
      Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (hwt_pos n _).le) (hwt_sum_B n (hℬ_sub B.1 B.2)),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (hZ_pos n).le), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      rw [← div_eq_inv_mul, div_le_one (hZ_pos n)]; exact hB_le_Z n (hℬ_sub B.1 B.2))
  let fm : ℕ → ℬ → FiniteMeasure X := fun n B ↦
    ⟨rawMeas n B, ⟨lt_of_le_of_lt (hraw_le_one n B) ENNReal.one_lt_top⟩⟩
  have hraw_integral : ∀ (n : ℕ) (B : ℬ) (f : X →ᵇ ℝ),
      ∫ v, f v ∂(fm n B : Measure X) =
        (Z n)⁻¹ * ∑' w : B.1, wt n w.1 * f (poincareBallEmbed w.1) := fun n B f ↦ by
    have : Countable B.1 := (hW_count.mono (hℬ_sub B.1 B.2)).to_subtype
    change ∫ v, f v ∂(rawMeas n B) = _; dsimp only [rawMeas]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (hZ_pos n).le), smul_eq_mul]
    congr 1
    have hf_sum : Summable fun w : B.1 ↦
        (ENNReal.ofReal (wt n w.1)).toReal * ‖f (poincareBallEmbed w.1)‖ :=
      ((hwt_sum_B n (hℬ_sub B.1 B.2)).mul_right ‖f‖).of_nonneg_of_le
        (fun _ ↦ by positivity) fun w ↦ by
          rw [ENNReal.toReal_ofReal (hwt_pos n w.1).le]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hwt_pos n w.1).le
    rw [integral_sum_dirac_eq_tsum (fun _ ↦ ENNReal.ofReal_ne_top) hf_sum]
    exact tsum_congr fun w ↦ by rw [ENNReal.toReal_ofReal (hwt_pos n w.1).le, smul_eq_mul]
  have hK_cpt : IsCompact (Set.univ.pi fun _ : ℬ ↦ {μ : FiniteMeasure X | μ.mass ≤ 1}) :=
    isCompact_univ_pi fun _ ↦ isCompact_setOfPred_finiteMeasure_le_of_compactSpace X 1
  obtain ⟨ν, _, hclust⟩ := hK_cpt.exists_clusterPt (f := Filter.map fm atTop)
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall fun n B _ ↦ by
      change (fm n B).mass ≤ 1
      rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]; exact hraw_le_one n B)))
  obtain ⟨U, hU_le, hU_tendsto⟩ := mapClusterPt_iff_ultrafilter.mp hclust
  have hU_int : ∀ (B : ℬ) (f : X →ᵇ ℝ),
      Tendsto (fun n ↦ ∫ v, f v ∂(fm n B : Measure X)) (U : Filter ℕ)
        (𝓝 (∫ v, f v ∂(ν B : Measure X))) := fun B f ↦
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ((tendsto_pi_nhds.mp hU_tendsto) B)) f
  have hZinv_U : Tendsto (fun n ↦ (Z n)⁻¹) (U : Filter ℕ) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hZ_atTop).mono_left hU_le
  have hs_U : Tendsto s (U : Filter ℕ) (𝓝 D) := hs_tendsto.mono_left hU_le
  have hfin_zero : ∀ (B : ℬ) (S : Set (HypSpace m)), S.Finite →
      Tendsto (fun n ↦ (Z n)⁻¹ * ∑' w : B.1, if w.1 ∈ S then wt n w.1 else 0)
        (U : Filter ℕ) (𝓝 0) := by
    intro B S hSfin
    set K : ℝ := ∑ w ∈ hSfin.toFinset, h (hypDist o w)
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
      mul_nonneg (inv_nonneg.mpr (hZ_pos n).le) (tsum_nonneg fun _ ↦ by
        split_ifs <;> [exact (hwt_pos n _).le; exact le_rfl]))
      (Filter.Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left ?_
        (inv_nonneg.mpr (hZ_pos n).le)) (by simpa using hZinv_U.mul_const K)
    have hSfinB : {w : B.1 | w.1 ∈ S}.Finite :=
      (hSfin.subset fun x hx ↦ by obtain ⟨w, hw, rfl⟩ := hx; exact hw).of_finite_image
        Subtype.val_injective.injOn
    rw [tsum_eq_sum (s := hSfinB.toFinset) fun w hw ↦ ite_eq_right (by simpa using hw)]
    calc ∑ w ∈ hSfinB.toFinset, (if w.1 ∈ S then wt n w.1 else 0)
        ≤ ∑ w ∈ hSfinB.toFinset, h (hypDist o w.1) := Finset.sum_le_sum fun w hw ↦ by
          have hwS : w.1 ∈ S := hSfinB.mem_toFinset.mp hw
          rw [ite_eq_left hwS]; dsimp only [wt]
          nlinarith [hh_pos (hypDist o w.1),
            Real.exp_le_one_iff.mpr (show -s n * hypDist o w.1 ≤ 0 by
              nlinarith [hs_gt n, hypDist_nonneg o w.1])]
      _ ≤ K := by
          rw [← Finset.sum_image (f := fun x ↦ h (hypDist o x)) (s := hSfinB.toFinset)
            (g := Subtype.val) fun _ _ _ _ heq ↦ Subtype.ext heq]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun _ _ _ ↦ (hh_pos _).le
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
          exact hSfin.mem_toFinset.mpr (hSfinB.mem_toFinset.mp hw)
  have hν_ball_zero : ∀ B : ℬ, (ν B : Measure X) {v : X | ‖v.1‖ < 1} = 0 := by
    intro B
    rw [show {v : X | ‖v.1‖ < 1} = ⋃ k : ℕ, {v : X | ‖v.1‖ ≤ 1 - 1 / ((k : ℝ) + 2)} by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun hv ↦ ?_, fun ⟨k, hk⟩ ↦ by
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hv)
      have h12 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact ⟨k, by linarith⟩, measure_iUnion_null_iff]; intro k
    set r : ℝ := 1 - 1 / ((k : ℝ) + 2); set ρ : ℝ := (1 + r) / 2
    have hr0 : 0 ≤ r := by
      dsimp only [r]; linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ (k : ℝ) + 2 by linarith)]
    have hr1 : r < 1 := by
      dsimp only [r]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    have hrρ : r < ρ := by dsimp only [ρ]; linarith
    have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
    let ramp : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun v ↦ max 0 (min 1 ((ρ - ‖v.1‖) / (ρ - r))),
        continuous_const.max (continuous_const.min
          ((continuous_const.sub continuous_subtype_val.norm).div_const (ρ - r)))⟩
    have hramp_nn : ∀ v : X, 0 ≤ ramp v := fun _ ↦ le_max_left _ _
    have hramp_le1 : ∀ v : X, ramp v ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left _ _)
    have hramp_one : ∀ v : X, ‖v.1‖ ≤ r → ramp v = 1 := fun v hv ↦ by
      change max 0 (min 1 _) = 1
      rw [min_eq_left ((one_le_div (by linarith)).mpr (by linarith)), max_eq_right zero_le_one]
    have hramp_zero : ∀ v : X, ρ ≤ ‖v.1‖ → ramp v = 0 := fun v hv ↦ by
      have h0 : (ρ - ‖v.1‖) / (ρ - r) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      change max 0 (min 1 _) = 0; rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]
    set R : ℝ := Real.arcosh ((1 + ρ) / (1 - ρ))
    set S_R : Set (HypSpace m) := W ∩ {w | hypDist o w ≤ R}
    have hramp_supp : ∀ w : B.1, w.1 ∉ S_R → ramp (poincareBallEmbed w.1) = 0 :=
      fun w hw ↦ by
        have hdw : R < hypDist o w.1 := not_le.mp fun hle ↦ hw ⟨hℬ_sub B.1 B.2 w.2, hle⟩
        have hge1 : 1 ≤ (1 + ρ) / (1 - ρ) :=
          (one_le_div (by linarith)).mpr (by dsimp only [ρ]; linarith)
        have hcosh_gt : (1 + ρ) / (1 - ρ) < hypTime w.1.ofWithMetric := by
          rw [hypTime_eq_cosh_hypDist w.1, ← Real.cosh_arcosh hge1]
          exact Real.cosh_lt_cosh.mpr (by
            rw [abs_of_nonneg (Real.arcosh_nonneg hge1), abs_of_nonneg (hypDist_nonneg o w.1)]
            exact hdw)
        apply hramp_zero
        rw [poincareBallEmbed_def, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (by linarith [hypTime_pos w.1.ofWithMetric])), ← div_eq_inv_mul,
          le_div_iff₀ (by linarith [hypTime_pos w.1.ofWithMetric])]
        have ht_gt := (div_lt_iff₀ (by linarith)).mp hcosh_gt
        have hsq : (ρ * (1 + hypTime w.1.ofWithMetric)) ^ 2 ≤ ‖w.1.ofWithMetric‖ ^ 2 := by
          have _hfac : (hypTime w.1.ofWithMetric ^ 2 - 1) -
              (ρ * (1 + hypTime w.1.ofWithMetric)) ^ 2 = (1 + hypTime w.1.ofWithMetric) *
                ((1 - ρ ^ 2) * hypTime w.1.ofWithMetric - (1 + ρ ^ 2)) := by ring
          have _hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith
          have hlin : (1 + ρ ^ 2) < (1 - ρ ^ 2) * hypTime w.1.ofWithMetric := by
            have h1 : (1 + ρ) * (1 + ρ) < (1 + ρ) * (hypTime w.1.ofWithMetric * (1 - ρ)) :=
              mul_lt_mul_of_pos_left ht_gt (by linarith)
            nlinarith [sq_nonneg ρ]
          nlinarith [hypTime_sq w.1.ofWithMetric, hypTime_pos w.1.ofWithMetric]
        exact le_of_sq_le_sq hsq (norm_nonneg _)
    have hint_zero : ∫ v, ramp v ∂(ν B : Measure X) = 0 := by
      refine le_antisymm (le_of_tendsto_of_tendsto (hU_int B ramp)
        (hfin_zero B S_R (finite_inter_closedBall_of_isUniformlyDiscrete hW o R)) ?_)
        (integral_nonneg hramp_nn)
      filter_upwards with n
      change ∫ v, ramp v ∂(fm n B : Measure X) ≤ _; rw [hraw_integral n B ramp]
      refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun w ↦ ?_)
        ((hwt_sum_B n (hℬ_sub B.1 B.2)).of_nonneg_of_le
          (fun w ↦ mul_nonneg (hwt_pos n w.1).le (hramp_nn _))
          (fun w ↦ mul_le_of_le_one_right (hwt_pos n w.1).le (hramp_le1 _)))
        ((hwt_sum_B n (hℬ_sub B.1 B.2)).of_nonneg_of_le
          (fun _ ↦ by split_ifs <;> [exact (hwt_pos n _).le; exact le_rfl])
          (fun _ ↦ by split_ifs <;> [exact le_rfl; exact (hwt_pos n _).le])))
        (inv_nonneg.mpr (hZ_pos n).le)
      by_cases hw : w.1 ∈ S_R
      · simp only [hw, ↓reduceIte]; exact mul_le_of_le_one_right (hwt_pos n w.1).le (hramp_le1 _)
      · simp only [hw, ↓reduceIte, hramp_supp w hw, mul_zero, le_rfl]
    set A : Set X := {v : X | ‖v.1‖ ≤ r}
    have hA_meas : MeasurableSet A :=
      (isClosed_le continuous_subtype_val.norm continuous_const).measurableSet
    have h2 : (ν B : Measure X) A ≤ ∫⁻ v, ENNReal.ofReal (ramp v) ∂(ν B : Measure X) :=
      calc (ν B : Measure X) A = ∫⁻ _ in A, 1 ∂(ν B : Measure X) := by simp
        _ = ∫⁻ v in A, ENNReal.ofReal (ramp v) ∂(ν B : Measure X) :=
            setLIntegral_congr_fun hA_meas fun v hv ↦ by rw [hramp_one v hv, ENNReal.ofReal_one]
        _ ≤ ∫⁻ v, ENNReal.ofReal (ramp v) ∂(ν B : Measure X) :=
            setLIntegral_le_lintegral A _
    have hlt : ∫⁻ v, ENNReal.ofReal (ramp v) ∂(ν B : Measure X) ≠ ∞ :=
      ne_of_lt <| lt_of_le_of_lt (lintegral_mono fun v ↦ ENNReal.ofReal_le_ofReal (hramp_le1 v))
        (by rw [ENNReal.ofReal_one, lintegral_const, one_mul]; exact measure_lt_top _ _)
    have hle : ((ν B : Measure X) A).toReal ≤ 0 := by
      rw [← hint_zero, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hramp_nn)
        ramp.continuous.aestronglyMeasurable]
      exact ENNReal.toReal_mono hlt h2
    exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle ENNReal.toReal_nonneg) |>.resolve_right
      (measure_ne_top _ _)
  have hme : MeasurableEmbedding (sphereToClosedBall (m := m)) :=
    (continuous_sphereToClosedBall.isClosedEmbedding
      sphereToClosedBall_injective).measurableEmbedding
  have hν_map_comap : ∀ B : ℬ,
      Measure.map sphereToClosedBall ((ν B : Measure X).comap sphereToClosedBall) =
        (ν B : Measure X) := fun B ↦ by
    rw [hme.map_comap]; refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff, range_sphereToClosedBall]
    rw [show {a : X | a ∉ {v : X | ‖v.1‖ = 1}} = {v : X | ‖v.1‖ < 1} by
      ext v; simp only [Set.mem_ofPred_eq]
      exact (lt_iff_le_and_ne.trans
        (and_iff_right_of_imp fun _ ↦ mem_closedBall_zero_iff.mp v.2)).symm]
    exact hν_ball_zero B
  have hμ₀_fin : ∀ B : ℬ,
      IsFiniteMeasure ((ν B : Measure X).comap sphereToClosedBall) := fun B ↦
    ⟨by rw [hme.comap_apply]; exact measure_lt_top (ν B : Measure X) _⟩
  let M : Set (HypSpace m) → ConformalDensity m D := fun B ↦
    if hB : B ∈ ℬ then
      @ConformalDensity.ofBaseMeasure m o ((ν ⟨B, hB⟩ : Measure X).comap sphereToClosedBall)
        (hμ₀_fin ⟨B, hB⟩) D
    else ConformalDensity.zero
  have hM_orig : ∀ B : ℬ,
      (M B.1).measure o = (ν B : Measure X).comap sphereToClosedBall := fun B ↦ by
    dsimp only [M]; rw [dite_eq_left B.2, ConformalDensity.ofBaseMeasure_measure_self]
  have hM_mass_W : (M W).totalMass o = 1 := by
    rw [ConformalDensity.totalMass_def, hM_orig ⟨W, hW_mem⟩]
    have h1 : ((ν ⟨W, hW_mem⟩ : Measure X).comap sphereToClosedBall) Set.univ =
        (ν ⟨W, hW_mem⟩ : Measure X) Set.univ := by
      conv_rhs => rw [← hν_map_comap ⟨W, hW_mem⟩]
      rw [hme.map_apply, Set.preimage_univ]
    rw [h1]
    have hlim := hU_int ⟨W, hW_mem⟩ (BoundedContinuousFunction.const X (1 : ℝ))
    have hconst : ∀ n, ∫ v, (BoundedContinuousFunction.const X (1 : ℝ)) v
        ∂(fm n ⟨W, hW_mem⟩ : Measure X) = 1 := fun n ↦ by
      rw [hraw_integral]; simp [Z, inv_mul_cancel₀ (hZ_pos n).ne']
    simp_rw [hconst] at hlim
    simpa [Measure.real] using (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  have hM_compl_null : ∀ B ∈ ℬ, ∀ z : HypSpace m, (M B).measure z (limitSet B)ᶜ = 0 := by
    intro B hB z
    refine conformalDensity_measure_compl_limitSet_eq_zero_of_ball (M B) (hM_orig ⟨B, hB⟩) ?_ z
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · have hν0 : (ν ⟨∅, hB⟩ : Measure X) = 0 := ext_of_forall_integral_eq_of_IsFiniteMeasure
        fun f ↦ by
          rw [integral_zero_measure]
          have h0 : ∀ n, ∫ v, f v ∂(fm n ⟨∅, hB⟩ : Measure X) = 0 := fun n ↦ by
            rw [hraw_integral]; simp
          exact tendsto_nhds_unique (hU_int ⟨∅, hB⟩ f) (by simp [h0])
      simp [hν0]
    · set K_B : Set X := closure (poincareBallEmbed '' B)
      have hK_ne : K_B.Nonempty := (hBne.image poincareBallEmbed).closure
      let f : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
        ⟨fun v ↦ Metric.infDist v K_B, Metric.continuous_infDist_pt K_B⟩
      have hf_zero : ∀ n, ∫ v, f v ∂(fm n ⟨B, hB⟩ : Measure X) = 0 := fun n ↦ by
        rw [hraw_integral]
        have hpt : ∀ w : B, f (poincareBallEmbed w.1) = 0 := fun w ↦
          Metric.infDist_zero_of_mem (subset_closure ⟨w.1, w.2, rfl⟩)
        simp [hpt]
      have hint0 : ∫ v, f v ∂(ν ⟨B, hB⟩ : Measure X) = 0 :=
        tendsto_nhds_unique (hU_int ⟨B, hB⟩ f) (by simp [hf_zero])
      have hae0 : f =ᵐ[(ν ⟨B, hB⟩ : Measure X)] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ Metric.infDist_nonneg)
          (f.integrable (ν ⟨B, hB⟩ : Measure X))).mp hint0
      rw [← compl_mem_ae_iff, compl_compl]
      exact hae0.mono fun v hv ↦ (isClosed_closure.mem_iff_infDist_zero hK_ne).mpr hv
  refine ⟨D, M, hD_Icc, hM_mass_W, ?_, hM_compl_null,
    fun B hB z ↦ support_subset_limitSet_of_compl_eq_zero (hM_compl_null B hB z), ?_, ?_, ?_⟩
  · intro z; rw [ConformalDensity.totalMass_eq_integral (M W) o z]
    have h1 : ∫ _ : HypSphere m, Real.exp (-|D| * hypDist o z) ∂((M W).measure o) =
        Real.exp (-|D| * hypDist o z) := by
      rw [integral_const, smul_eq_mul, Measure.real_def, ← ConformalDensity.totalMass_def,
        hM_mass_W, one_mul]
    refine lt_of_lt_of_le (Real.exp_pos _) (h1 ▸ integral_mono (integrable_const _)
      (((continuous_poissonKernel_snd o z).rpow_const fun θ ↦
        Or.inl (poissonKernel_pos o z θ).ne').integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun θ ↦ ?_)
    have hrecip : poissonKernel o z θ ^ D = (poissonKernel z o θ ^ D)⁻¹ := by
      rw [← Real.inv_rpow (poissonKernel_pos z o θ).le, poissonKernel_inv]
    have hle := poissonKernel_rpow_le_exp z o θ D; rw [hypDist_comm] at hle
    rw [hrecip, show -|D| * hypDist o z = -(|D| * hypDist o z) by ring, Real.exp_neg]
    exact inv_anti₀ (Real.rpow_pos_of_pos (poissonKernel_pos z o θ) D) hle
  · intro B hB hBfin
    have hν0 : (ν ⟨B, hB⟩ : Measure X) = 0 := by
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
      rw [integral_zero_measure]
      refine tendsto_nhds_unique (hU_int ⟨B, hB⟩ f) (squeeze_zero_norm'
        (Filter.Eventually.of_forall fun n ↦ ?_)
        (by simpa [Subtype.coe_prop] using (hfin_zero ⟨B, hB⟩ B hBfin).mul_const ‖f‖))
      rw [hraw_integral n ⟨B, hB⟩ f, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (hZ_pos n).le), mul_comm ((Z n)⁻¹ * _), mul_left_comm]
      have hsn : Summable fun w : B ↦ ‖wt n w.1 * f (poincareBallEmbed w.1)‖ :=
        ((hwt_sum_B n (hℬ_sub B hB)).mul_right ‖f‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          fun w ↦ by
            rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hwt_pos n w.1)]
            exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hwt_pos n w.1).le
      refine mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsn).trans ?_)
        (inv_nonneg.mpr (hZ_pos n).le)
      rw [← tsum_mul_left]
      exact Summable.tsum_le_tsum (fun w ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hwt_pos n w.1), mul_comm]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (hwt_pos n w.1).le)
        hsn ((hwt_sum_B n (hℬ_sub B hB)).mul_left ‖f‖)
    refine ConformalDensity.ext (funext fun z ↦ ?_)
    rw [ConformalDensity.zero_measure, (M B).conformal_law o z, hM_orig ⟨B, hB⟩, hν0,
      Measure.comap_zero, withDensity_zero_left]
  · intro B₁ hB₁ B₂ hB₂ B₃ hB₃ hdisj hunion
    subst hunion
    have hν_add : (ν ⟨B₁ ∪ B₂, hB₃⟩ : Measure X) =
        (ν ⟨B₁, hB₁⟩ : Measure X) + (ν ⟨B₂, hB₂⟩ : Measure X) := by
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
      rw [integral_add_measure (f.integrable _) (f.integrable _)]
      have hadd_n : ∀ n, ∫ v, f v ∂(fm n ⟨B₁ ∪ B₂, hB₃⟩ : Measure X) =
          ∫ v, f v ∂(fm n ⟨B₁, hB₁⟩ : Measure X) +
            ∫ v, f v ∂(fm n ⟨B₂, hB₂⟩ : Measure X) := fun n ↦ by
        rw [hraw_integral, hraw_integral, hraw_integral, ← mul_add]; congr 1
        let e : B₁ ⊕ B₂ ≃ (B₁ ∪ B₂ : Set _) := (Equiv.Set.union hdisj).symm
        let φ : (B₁ ∪ B₂ : Set _) → ℝ := fun w ↦ wt n w.1 * f (poincareBallEmbed w.1)
        have hsum3 : Summable φ :=
          ((hwt_sum_B n (hℬ_sub _ hB₃)).mul_right ‖f‖).of_norm_bounded fun w ↦ by
            rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hwt_pos n w.1)]
            exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hwt_pos n w.1).le
        have hsum_e : Summable (φ ∘ e) := hsum3.comp_injective e.injective
        change ∑' w : (B₁ ∪ B₂ : Set _), φ w =
          (∑' w : B₁, φ (e (Sum.inl w))) + ∑' w : B₂, φ (e (Sum.inr w))
        rw [← e.tsum_eq φ]
        exact Summable.tsum_sum (f := φ ∘ e) (hsum_e.comp_injective Sum.inl_injective)
          (hsum_e.comp_injective Sum.inr_injective)
      exact tendsto_nhds_unique (hU_int ⟨B₁ ∪ B₂, hB₃⟩ f)
        (((hU_int ⟨B₁, hB₁⟩ f).add (hU_int ⟨B₂, hB₂⟩ f)).congr fun n ↦
          (hadd_n n).symm)
    have hcomap_add : (ν ⟨B₁ ∪ B₂, hB₃⟩ : Measure X).comap sphereToClosedBall =
        (ν ⟨B₁, hB₁⟩ : Measure X).comap sphereToClosedBall +
          (ν ⟨B₂, hB₂⟩ : Measure X).comap sphereToClosedBall := by
      ext s _hs; simp only [hme.comap_apply, add_apply, hν_add]
    refine ConformalDensity.ext (funext fun z ↦ ?_)
    rw [ConformalDensity.add_measure, (M (B₁ ∪ B₂)).conformal_law o z,
      (M B₁).conformal_law o z, (M B₂).conformal_law o z, hM_orig ⟨B₁ ∪ B₂, hB₃⟩,
      hM_orig ⟨B₁, hB₁⟩, hM_orig ⟨B₂, hB₂⟩, hcomap_add, withDensity_add_measure]
  · intro g B₁ hB₁ B₂ hB₂ himg
    have hmap_X : Measure.map (lorentzClosedBall g) (ν ⟨B₁, hB₁⟩ : Measure X) =
        (ν ⟨B₂, hB₂⟩ : Measure X).withDensity
          (fun v ↦ ENNReal.ofReal (extPoissonKernel o (g • o) v ^ D)) :=
      equivariance_limit_measure_X hW hD_Icc.1 hh_pos hh_mono hh_sv hs_gt hs_le1 hs_U hZ_pos
        (hℬ_sub B₁ hB₁) (hℬ_sub B₂ hB₂) hwt_sum_W
        (fun n ↦ hB_le_Z n (hℬ_sub B₂ hB₂))
        (fun S hS ↦ (hfin_zero ⟨B₂, hB₂⟩ S hS).congr fun n ↦ by
          dsimp only [wt, o]; simp_rw [Set.indicator_apply])
        (ν ⟨B₁, hB₁⟩ : Measure X) (ν ⟨B₂, hB₂⟩ : Measure X)
        (fun f ↦ (hU_int ⟨B₁, hB₁⟩ f).congr fun n ↦ hraw_integral n ⟨B₁, hB₁⟩ f)
        (fun f ↦ (hU_int ⟨B₂, hB₂⟩ f).congr fun n ↦
          hraw_integral n ⟨B₂, hB₂⟩ f) g himg
    have horig : Measure.map (fun θ : HypSphere m ↦ g • θ) ((M B₁).measure o) =
        (M B₂).measure (g • o) := by
      rw [hM_orig ⟨B₁, hB₁⟩, (M B₂).conformal_law o (g • o), hM_orig ⟨B₂, hB₂⟩]
      exact comap_sphereToClosedBall_equivariant g (ν ⟨B₁, hB₁⟩ : Measure X)
        (ν ⟨B₂, hB₂⟩ : Measure X) (hν_map_comap ⟨B₁, hB₁⟩)
        (hν_map_comap ⟨B₂, hB₂⟩) hmap_X
    intro z; ext s hs
    have hmeas_g : Measurable (fun θ : HypSphere m ↦ g • θ) :=
      (continuous_lorentzAction_sphere g).measurable
    rw [Measure.map_apply hmeas_g hs, (M B₁).conformal_law o z, withDensity_apply _ (hmeas_g hs),
      (M B₂).conformal_law (g • o) (g • z), withDensity_apply _ hs, ← horig,
      setLIntegral_map hs (((continuous_poissonKernel_snd (g • o) (g • z)).rpow_const
        fun θ ↦ Or.inl (poissonKernel_pos _ _ θ).ne').measurable.ennreal_ofReal) hmeas_g]
    exact setLIntegral_congr_fun (hmeas_g hs) fun θ _ ↦ by rw [poissonKernel_smul]

end PattersonSullivan

/-! ### Part 2: Paradoxical Decomposition of Patterson–Sullivan Densities for Free Groups -/

section ParadoxicalDecomposition

/-- If a subgroup `Γ ≤ LorentzGroup m` displaces `z₀` by at least `δ > 0` on all `γ ∈ Γ \ {1}`,
then `γ ↦ γ • z₀` is injective on `Γ` and the orbit `(· • z₀) '' Γ` is uniformly discrete. -/
theorem isUniformlyDiscrete_orbit_of_sep {m : ℕ} (Γ : Subgroup (LorentzGroup m))
    (z₀ : HypSpace m) (hdisc : ∃ δ > 0, ∀ γ ∈ Γ, γ ≠ 1 → δ ≤ hypDist z₀ (γ • z₀)) :
    Set.InjOn (fun γ : LorentzGroup m ↦ γ • z₀) (Γ : Set (LorentzGroup m)) ∧
      IsUniformlyDiscrete ((fun γ : LorentzGroup m ↦ γ • z₀) '' (Γ : Set (LorentzGroup m))) := by
  obtain ⟨δ, hδ, hsep⟩ := hdisc
  have hinj : Set.InjOn (fun γ : LorentzGroup m ↦ γ • z₀) (Γ : Set (LorentzGroup m)) := by
    intro γ₁ hγ₁ γ₂ hγ₂ heq
    have heq' : γ₁ • z₀ = γ₂ • z₀ := heq
    by_contra hne
    have h1 : (γ₂⁻¹ * γ₁) • z₀ = z₀ := by rw [mul_smul, heq', inv_smul_smul]
    have hmem : γ₂⁻¹ * γ₁ ∈ Γ := Γ.mul_mem (Γ.inv_mem hγ₂) hγ₁
    have hne1 : γ₂⁻¹ * γ₁ ≠ 1 := fun h ↦ hne (inv_mul_eq_one.mp h).symm
    have hge := hsep (γ₂⁻¹ * γ₁) hmem hne1
    rw [h1, hypDist_self] at hge; linarith
  rw [isUniformlyDiscrete_def]
  refine ⟨hinj, δ, hδ, ?_⟩
  rintro _ ⟨γ₁, hγ₁, rfl⟩ _ ⟨γ₂, hγ₂, rfl⟩ hne
  have hne' : γ₂⁻¹ * γ₁ ≠ 1 := fun h ↦ hne (by rw [(inv_mul_eq_one.mp h).symm])
  have hge := hsep (γ₂⁻¹ * γ₁) (Γ.mul_mem (Γ.inv_mem hγ₂) hγ₁) hne'
  rw [← hypDist_smul γ₂ z₀ ((γ₂⁻¹ * γ₁) • z₀), mul_smul, smul_inv_smul, hypDist_comm] at hge
  exact hge

/-- Any free subgroup `(FreeGroup.lift g).range ≤ Γ` inside a subgroup `Γ ≤ LorentzGroup m` acting
properly discontinuously on `HypSpace m` is torsion-free and acts freely with uniform positive
displacement at every basepoint `z₀`. -/
theorem exists_hypDist_pos_of_properlyDiscontinuousSMul {m k : ℕ}
    (Γ : Subgroup (LorentzGroup m)) [ProperlyDiscontinuousSMul Γ (HypSpace m)]
    (g : Fin k → LorentzGroup m) (hfree : Function.Injective (FreeGroup.lift g))
    (hle : (FreeGroup.lift g).range ≤ Γ) (z₀ : HypSpace m) :
    ∃ δ > 0, ∀ γ ∈ (FreeGroup.lift g).range, γ ≠ 1 → δ ≤ hypDist z₀ (γ • z₀) := by
  classical
  set K : Set (HypSpace m) := {z | hypDist z₀ z ≤ 1}
  have hK : IsCompact K := isCompact_closedHypBall z₀ 1
  have hz₀K : z₀ ∈ K := by simp [K]
  set S : Set Γ := {γ : Γ | ((γ • ·) '' K ∩ K).Nonempty}
  have hSfin : S.Finite := ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK hK
  have hno_fix : ∀ γ ∈ (FreeGroup.lift g).range, γ ≠ 1 → γ • z₀ ≠ z₀ := by
    rintro _ ⟨w, rfl⟩ hne hfix
    have hw1 : w ≠ 1 := fun h ↦ hne (by simp [h])
    let γ₀ : Γ := ⟨FreeGroup.lift g w, hle ⟨w, rfl⟩⟩
    have hpow_fix : ∀ n : ℕ, (γ₀ ^ n) • z₀ = z₀ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_smul, ih]; exact hfix
    have hpow_mem : ∀ n : ℕ, γ₀ ^ n ∈ S := fun n ↦ ⟨z₀, ⟨z₀, hz₀K, hpow_fix n⟩, hz₀K⟩
    have : Finite S := hSfin.to_subtype
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦
      (⟨γ₀ ^ n, hpow_mem n⟩ : S))
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hval : (γ₀ ^ j : Γ).1 = (γ₀ ^ i : Γ).1 := congrArg (fun x : S ↦ x.1.1) heq.symm
    simp only [Subgroup.coe_pow, γ₀, ← map_pow] at hval
    have hw_pow : w ^ (j - i) = 1 := hfree (by
      rw [map_one, ← mul_left_inj (FreeGroup.lift g (w ^ i)), one_mul, ← map_mul,
        ← pow_add, Nat.sub_add_cancel hlt.le, hval])
    exact hw1 (pow_left_injective (Nat.sub_ne_zero_of_lt hlt) (by simp [hw_pow]))
  set T : Finset Γ := hSfin.toFinset.filter fun γ ↦ γ.1 • z₀ ≠ z₀
  by_cases hT : T.Nonempty
  · set δ : ℝ := min 1 (T.inf' hT fun γ ↦ hypDist z₀ (γ.1 • z₀))
    have hδ : 0 < δ := lt_min zero_lt_one ((Finset.lt_inf'_iff hT).mpr fun γ hγ ↦
      lt_of_le_of_ne (hypDist_nonneg _ _)
        (Ne.symm (hypDist_eq_zero.not.mpr (Ne.symm (Finset.mem_filter.mp hγ).2))))
    refine ⟨δ, hδ, fun γ hγ hne ↦ ?_⟩
    by_cases hle1 : hypDist z₀ (γ • z₀) ≤ 1
    · have hmemS : (⟨γ, hle hγ⟩ : Γ) ∈ S := ⟨γ • z₀, ⟨z₀, hz₀K, rfl⟩, hle1⟩
      have hmemT : (⟨γ, hle hγ⟩ : Γ) ∈ T :=
        Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr hmemS, hno_fix γ hγ hne⟩
      exact (min_le_right _ _).trans
        (Finset.inf'_le (fun u : Γ ↦ hypDist z₀ (u.1 • z₀)) hmemT)
    · exact (min_le_left _ _).trans (le_of_not_ge hle1)
  · refine ⟨1, zero_lt_one, fun γ hγ hne ↦ le_of_not_gt fun hlt ↦ hT ?_⟩
    exact ⟨⟨γ, hle hγ⟩, Finset.mem_filter.mpr
      ⟨hSfin.mem_toFinset.mpr ⟨γ • z₀, ⟨z₀, hz₀K, rfl⟩, hlt.le⟩,
        hno_fix γ hγ hne⟩⟩

/-- Every discrete free Fuchsian subgroup `(FreeGroup.lift g).range ≤ PSL(2, ℝ)` pushed forward
to `LorentzGroup 1` via `psl2RToLorentz1` has uniform positive displacement at every
`z₀ : HypSpace 1`. -/
theorem exists_hypDist_pos_of_discreteTopology_psl2R {k : ℕ} (g : Fin k → PSL(2, ℝ))
    (hfree : Function.Injective (FreeGroup.lift g))
    [DiscreteTopology (FreeGroup.lift g).range] (z₀ : HypSpace 1) :
    ∃ δ > 0, ∀ γ ∈ (FreeGroup.lift (psl2RToLorentz1 ∘ g)).range, γ ≠ 1 →
      δ ≤ hypDist z₀ (γ • z₀) := by
  classical
  set G : Subgroup PSL(2, ℝ) := (FreeGroup.lift g).range
  set x₀ : ℍ := upperHalfPlaneEquivHypSpace1.symm z₀
  have hx₀ : upperHalfPlaneEquivHypSpace1 x₀ = z₀ :=
    upperHalfPlaneEquivHypSpace1.apply_symm_apply z₀
  set K : Set ℍ := Metric.closedBall x₀ 1
  have hK : IsCompact K := isCompact_closedBall x₀ 1
  have hx₀K : x₀ ∈ K := Metric.mem_closedBall_self zero_le_one
  set S : Set G := {γ : G | ((γ • ·) '' K ∩ K).Nonempty}
  have hSfin : S.Finite := ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK hK
  have hcomp : FreeGroup.lift (psl2RToLorentz1 ∘ g) = psl2RToLorentz1.comp (FreeGroup.lift g) :=
    FreeGroup.ext_hom _ _ fun i ↦ by simp
  have hno_fix : ∀ w : FreeGroup (Fin k), w ≠ 1 → (FreeGroup.lift g w) • x₀ ≠ x₀ := by
    intro w hw1 hfix
    let γ₀ : G := ⟨FreeGroup.lift g w, ⟨w, rfl⟩⟩
    have hpow_fix : ∀ n : ℕ, (γ₀ ^ n) • x₀ = x₀ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_smul, ih]; exact hfix
    have hpow_mem : ∀ n : ℕ, γ₀ ^ n ∈ S :=
      fun n ↦ ⟨x₀, ⟨x₀, hx₀K, hpow_fix n⟩, hx₀K⟩
    have : Finite S := hSfin.to_subtype
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦
      (⟨γ₀ ^ n, hpow_mem n⟩ : S))
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hval : (γ₀ ^ j : G).1 = (γ₀ ^ i : G).1 := congrArg (fun x : S ↦ x.1.1) heq.symm
    simp only [Subgroup.coe_pow, γ₀, ← map_pow] at hval
    have hw_pow : w ^ (j - i) = 1 := hfree (by
      rw [map_one, ← mul_left_inj (FreeGroup.lift g (w ^ i)), one_mul, ← map_mul,
        ← pow_add, Nat.sub_add_cancel hlt.le, hval])
    exact hw1 (pow_left_injective (Nat.sub_ne_zero_of_lt hlt) (by simp [hw_pow]))
  set T : Finset G := hSfin.toFinset.filter fun γ ↦ γ.1 • x₀ ≠ x₀
  have hdist_eq : ∀ u : PSL(2, ℝ),
      hypDist z₀ (psl2RToLorentz1 u • z₀) = dist x₀ (u • x₀) := fun u ↦ by
    rw [← hx₀, ← upperHalfPlaneEquivHypSpace1_smul, hypDist_upperHalfPlaneEquivHypSpace1]
  by_cases hT : T.Nonempty
  · set δ : ℝ := min 1 (T.inf' hT fun γ ↦ dist x₀ (γ.1 • x₀))
    have hδ : 0 < δ := lt_min zero_lt_one ((Finset.lt_inf'_iff hT).mpr fun γ hγ ↦
      dist_pos.mpr (Finset.mem_filter.mp hγ).2.symm)
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨w, rfl⟩ hne
    rw [hcomp, MonoidHom.comp_apply, hdist_eq]
    have hw1 : w ≠ 1 := fun h ↦ hne (by simp [h])
    by_cases hle1 : dist x₀ (FreeGroup.lift g w • x₀) ≤ 1
    · have hmemK : FreeGroup.lift g w • x₀ ∈ K := by
        rwa [Metric.mem_closedBall, dist_comm]
      have hmemS : (⟨FreeGroup.lift g w, ⟨w, rfl⟩⟩ : G) ∈ S :=
        ⟨FreeGroup.lift g w • x₀, ⟨x₀, hx₀K, rfl⟩, hmemK⟩
      have hmemT : (⟨FreeGroup.lift g w, ⟨w, rfl⟩⟩ : G) ∈ T :=
        Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr hmemS, hno_fix w hw1⟩
      exact (min_le_right _ _).trans (Finset.inf'_le (fun u : G ↦ dist x₀ (u.1 • x₀)) hmemT)
    · exact (min_le_left _ _).trans (le_of_not_ge hle1)
  · refine ⟨1, zero_lt_one, ?_⟩
    rintro _ ⟨w, rfl⟩ hne
    rw [hcomp, MonoidHom.comp_apply, hdist_eq]
    have hw1 : w ≠ 1 := fun h ↦ hne (by simp [h])
    refine le_of_not_gt fun hlt ↦ hT ?_
    have hmemK : FreeGroup.lift g w • x₀ ∈ K := by
      rw [Metric.mem_closedBall, dist_comm]; exact hlt.le
    exact ⟨⟨FreeGroup.lift g w, ⟨w, rfl⟩⟩, Finset.mem_filter.mpr
      ⟨hSfin.mem_toFinset.mpr ⟨FreeGroup.lift g w • x₀, ⟨x₀, hx₀K, rfl⟩, hmemK⟩,
        hno_fix w hw1⟩⟩

/-- **Culler–Shalen Paradoxical Decomposition**:
given `1 ≤ m`, `2 ≤ k`, free generators `g : Fin k → LorentzGroup m` (`Function.Injective
(FreeGroup.lift g)`) with uniform positive displacement at `z₀`, there exist `D ∈ [0, m]`, a
`(FreeGroup.lift g).range`-invariant `D`-conformal density `M` normalized by `M.totalMass z₀ = 1`,
and `2k` conformal densities `M_pos, M_neg : Fin k → ConformalDensity m D` satisfying the exact
free-group paradoxical decomposition and Poisson-kernel mass identities. -/
theorem exists_paradoxical_conformalDensity {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    (g : Fin k → LorentzGroup m) (z₀ : HypSpace m)
    (hfree : Function.Injective (FreeGroup.lift g))
    (hdisc : ∃ δ > 0,
      ∀ γ ∈ (FreeGroup.lift g).range, γ ≠ 1 → δ ≤ hypDist z₀ (γ • z₀)) :
    ∃ (D : ℝ) (M : ConformalDensity m D) (M_pos M_neg : Fin k → ConformalDensity m D),
      (0 ≤ D ∧ D ≤ (m : ℝ)) ∧
      M.IsInvariant (FreeGroup.lift g).range ∧
      M.totalMass z₀ = 1 ∧
      (∀ z : HypSpace m,
        M.measure z = ∑ i : Fin k, ((M_pos i).measure z + (M_neg i).measure z)) ∧
      (∀ z : HypSpace m,
        M.totalMass z = ∑ i : Fin k, ((M_pos i).totalMass z + (M_neg i).totalMass z)) ∧
      (∀ (i : Fin k) (z : HypSpace m),
        Measure.map (fun θ : HypSphere m ↦ g i • θ) ((M_neg i).measure z) +
          (M_pos i).measure (g i • z) = M.measure (g i • z)) ∧
      (∀ (i : Fin k) (z : HypSpace m),
        Measure.map (fun θ : HypSphere m ↦ (g i)⁻¹ • θ) ((M_pos i).measure z) +
          (M_neg i).measure ((g i)⁻¹ • z) = M.measure ((g i)⁻¹ • z)) ∧
      (∀ (i : Fin k) (z : HypSpace m),
        ∫ θ, poissonKernel z ((g i)⁻¹ • z) θ ^ D ∂((M_neg i).measure z) =
          M.totalMass z - (M_pos i).totalMass z) ∧
      (∀ (i : Fin k) (z : HypSpace m),
        ∫ θ, poissonKernel z (g i • z) θ ^ D ∂((M_pos i).measure z) =
          M.totalMass z - (M_neg i).totalMass z) := by
  classical
  set Γ := (FreeGroup.lift g).range
  obtain ⟨hinj_Γ, hW_ud'⟩ := isUniformlyDiscrete_orbit_of_sep Γ z₀ hdisc
  let orb : FreeGroup (Fin k) → HypSpace m := fun w ↦ (FreeGroup.lift g w) • z₀
  have horb_inj : Function.Injective orb := fun w₁ w₂ heq ↦
    hfree (hinj_Γ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩ heq)
  set W : Set (HypSpace m) := Set.range orb
  have hW_eq : W = (fun γ : LorentzGroup m ↦ γ • z₀) '' (Γ : Set (LorentzGroup m)) := by
    ext x; simp only [W, orb, Set.mem_range, Set.mem_image, SetLike.mem_coe, Γ,
      MonoidHom.mem_range, exists_exists_eq_and]
  have hW_ud : IsUniformlyDiscrete W := hW_eq ▸ hW_ud'
  have hW_inf : W.Infinite := by
    have hinj_nat : Function.Injective
        (fun n : ℕ ↦ orb (FreeGroup.of ⟨0, by omega⟩ ^ n)) := fun n₁ n₂ heq ↦ by
      have hn := congrArg FreeGroup.norm (horb_inj heq)
      rwa [FreeGroup.norm_of_pow, FreeGroup.norm_of_pow] at hn
    exact (Set.infinite_range_of_injective hinj_nat).mono
      (by rintro _ ⟨n, rfl⟩; exact ⟨_, rfl⟩)
  let V : Fin k → Bool → Set (HypSpace m) :=
    fun i b ↦ orb '' {w : FreeGroup (Fin k) | w.toWord.head? = some (i, b)}
  have hV_sub : ∀ i b, V i b ⊆ W := fun _ _ ↦ Set.image_subset_range _ _
  have hz₀_mem : z₀ ∈ W := ⟨1, by simp [orb]⟩
  have hz₀_disj : ∀ i b, Disjoint ({z₀} : Set (HypSpace m)) (V i b) := by
    intro i b; rw [Set.disjoint_singleton_left]
    rintro ⟨w, hw, heq⟩
    have hw1 : w = 1 := horb_inj (by simpa [orb] using heq)
    subst hw1; simp at hw
  have hV_disj : ∀ i₁ b₁ i₂ b₂, (i₁, b₁) ≠ (i₂, b₂) →
      Disjoint (V i₁ b₁) (V i₂ b₂) := by
    intro i₁ b₁ i₂ b₂ hne; rw [Set.disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    cases horb_inj heq
    exact hne (Option.some.inj (hw₁.symm.trans hw₂))
  have hW_decomp : W = {z₀} ∪ ⋃ i : Fin k, (V i true ∪ V i false) := by
    ext x; constructor
    · rintro ⟨w, rfl⟩
      rcases hhd : w.toWord.head? with _ | ⟨i, b⟩
      · left; rw [Set.mem_singleton_iff]
        have hw1 : w = 1 := FreeGroup.toWord_eq_nil_iff.mp (List.head?_eq_none_iff.mp hhd)
        simp [orb, hw1]
      · right; refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        cases b
        · exact Or.inr ⟨w, hhd, rfl⟩
        · exact Or.inl ⟨w, hhd, rfl⟩
    · rintro (rfl | hx)
      · exact hz₀_mem
      · obtain ⟨i, hxi | hxi⟩ := Set.mem_iUnion.mp hx
        · exact hV_sub i true hxi
        · exact hV_sub i false hxi
  have hmk_lift : ∀ (i : Fin k) (b : Bool),
      FreeGroup.lift g (FreeGroup.mk [(i, b)]) = if b then g i else (g i)⁻¹ := fun i b ↦ by
    cases b
    · have : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [this, map_inv, FreeGroup.lift_apply_of]; rfl
    · exact FreeGroup.lift_apply_of
  have hshift : ∀ (i : Fin k) (b : Bool),
      (fun x : HypSpace m ↦ (if b then g i else (g i)⁻¹) • x) '' (V i (!b)) = W \ V i b := by
    intro i b; ext x; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      dsimp only
      have hmul : (if b then g i else (g i)⁻¹) • orb w = orb (FreeGroup.mk [(i, b)] * w) := by
        simp only [orb, map_mul, hmk_lift, mul_smul]
      rw [hmul]; refine ⟨⟨_, rfl⟩, ?_⟩
      rintro ⟨u, hu, heq⟩
      cases horb_inj heq
      have hred := FreeGroup.toWord_mk_mul_eq i b w
      have hw' : w.toWord.head? = some (i, !b) := hw
      rw [ite_eq_left hw'] at hred
      have hne_nil : w.toWord ≠ [] := fun h ↦ by simp [h] at hw'
      obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hne_nil
      have hhd : hd = (i, !b) := Option.some.inj (by simpa [hcons] using hw')
      subst hhd
      have hred_w : FreeGroup.IsReduced ((i, !b) :: tl) := hcons ▸ FreeGroup.isReduced_toWord
      rw [hcons, List.tail_cons] at hred
      have hu' : (FreeGroup.mk [(i, b)] * w).toWord.head? = some (i, b) := hu
      rw [hred] at hu'
      have htl_ne : tl ≠ [] := fun h ↦ by simp [h] at hu'
      obtain ⟨hd2, tl', htl⟩ := List.exists_cons_of_ne_nil htl_ne
      have hhd2 : hd2 = (i, b) := Option.some.inj (by simpa [htl] using hu')
      subst hhd2; rw [htl] at hred_w
      have hchain := List.isChain_cons_cons.mp hred_w
      exact by simp at hchain
    · rintro ⟨⟨u, rfl⟩, hnot⟩
      refine ⟨orb (FreeGroup.mk [(i, !b)] * u), ⟨FreeGroup.mk [(i, !b)] * u, ?_, rfl⟩, ?_⟩
      · change (FreeGroup.mk [(i, !b)] * u).toWord.head? = some (i, !b)
        rw [FreeGroup.toWord_mk_mul_eq, Bool.not_not]
        have hnu : u.toWord.head? ≠ some (i, b) := fun h ↦ hnot ⟨u, h, rfl⟩
        rw [ite_eq_right hnu]; rfl
      · dsimp only
        simp only [orb, map_mul, hmk_lift, ← mul_smul]
        cases b <;> simp
  have hW_inv : ∀ γ ∈ Γ, (fun x : HypSpace m ↦ γ • x) '' W = W := by
    rintro _ ⟨w₀, rfl⟩; ext x; constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨w₀ * w, by simp [orb, mul_smul]⟩
    · rintro ⟨w, rfl⟩
      exact ⟨orb (w₀⁻¹ * w), ⟨w₀⁻¹ * w, rfl⟩, by simp [orb, ← mul_smul]⟩
  obtain ⟨D, M₀, hD_Icc, _, hM₀_pos, _, _, hM₀_fin, hM₀_add, hM₀_eqv⟩ :=
    exists_pattersonSullivan_family hm hW_ud hW_inf
      (ℬ := Set.powerset W) (fun _ h ↦ h) Set.Subset.rfl
  have hc_pos : 0 < ((M₀ W).totalMass z₀)⁻¹ := inv_pos.mpr (hM₀_pos z₀)
  let c : ℝ≥0 := ⟨((M₀ W).totalMass z₀)⁻¹, hc_pos.le⟩
  let M : ConformalDensity m D := (M₀ W).smul c
  let M_pos : Fin k → ConformalDensity m D := fun i ↦ (M₀ (V i true)).smul c
  let M_neg : Fin k → ConformalDensity m D := fun i ↦ (M₀ (V i false)).smul c
  have hM_inv : M.IsInvariant Γ :=
    ConformalDensity.IsInvariant.smul c ((ConformalDensity.isInvariant_def Γ (M₀ W)).mpr
      fun γ hγ z ↦ hM₀_eqv γ W Set.Subset.rfl W Set.Subset.rfl (hW_inv γ hγ) z)
  have hM_z₀ : M.totalMass z₀ = 1 := by
    rw [ConformalDensity.totalMass_smul]
    exact inv_mul_cancel₀ (hM₀_pos z₀).ne'
  have hM₀_singleton : M₀ {z₀} = ConformalDensity.zero :=
    hM₀_fin {z₀} (Set.singleton_subset_iff.mpr hz₀_mem) (Set.finite_singleton z₀)
  have hM₀_pair : ∀ i : Fin k,
      M₀ (V i true ∪ V i false) = (M₀ (V i true)).add (M₀ (V i false)) := fun i ↦
    hM₀_add (V i true) (hV_sub i true) (V i false) (hV_sub i false) _
      (Set.union_subset (hV_sub i true) (hV_sub i false))
      (hV_disj i true i false (by simp)) rfl
  have hM₀_finset_union : ∀ S : Finset (Fin k),
      (M₀ (⋃ i ∈ S, (V i true ∪ V i false))).measure =
        fun z ↦ ∑ i ∈ S, ((M₀ (V i true)).measure z + (M₀ (V i false)).measure z) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
      rw [hM₀_fin ∅ (Set.empty_subset W) Set.finite_empty]
      funext z; exact ConformalDensity.zero_measure z
    | insert a s ha ih =>
      have hsub_a : V a true ∪ V a false ⊆ W :=
        Set.union_subset (hV_sub a true) (hV_sub a false)
      have hsub_s : (⋃ i ∈ s, (V i true ∪ V i false)) ⊆ W :=
        Set.iUnion₂_subset fun i _ ↦ Set.union_subset (hV_sub i true) (hV_sub i false)
      have hdisj_as : Disjoint (V a true ∪ V a false)
          (⋃ i ∈ s, (V i true ∪ V i false)) := by
        refine Disjoint.union_left ?_ ?_ <;> refine Set.disjoint_iUnion₂_right.mpr fun i hi ↦ ?_
        · have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
          exact (hV_disj a true i true (by simp [hne])).union_right
            (hV_disj a true i false (by simp [hne]))
        · have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
          exact (hV_disj a false i true (by simp [hne])).union_right
            (hV_disj a false i false (by simp [hne]))
      have hu : (⋃ i ∈ insert a s, (V i true ∪ V i false)) =
          (V a true ∪ V a false) ∪ ⋃ i ∈ s, (V i true ∪ V i false) :=
        Finset.set_biUnion_insert a s fun i ↦ V i true ∪ V i false
      have hadd := hM₀_add _ hsub_a _ hsub_s _ (hu ▸ Set.union_subset hsub_a hsub_s) hdisj_as
        hu.symm
      ext1 z; rw [hadd, ConformalDensity.add_measure, hM₀_pair a, ConformalDensity.add_measure,
        congrFun ih z, Finset.sum_insert ha]
  have hM_sum_meas : ∀ z : HypSpace m,
      M.measure z = ∑ i : Fin k, ((M_pos i).measure z + (M_neg i).measure z) := fun z ↦ by
    set U_all := ⋃ i : Fin k, (V i true ∪ V i false)
    have hU_sub : U_all ⊆ W :=
      Set.iUnion_subset fun i ↦ Set.union_subset (hV_sub i true) (hV_sub i false)
    have hdisj_z₀ : Disjoint ({z₀} : Set (HypSpace m)) U_all :=
      Set.disjoint_iUnion_right.mpr fun i ↦ (hz₀_disj i true).union_right (hz₀_disj i false)
    have hW_add := hM₀_add {z₀} (Set.singleton_subset_iff.mpr hz₀_mem) U_all hU_sub W
      Set.Subset.rfl hdisj_z₀ hW_decomp.symm
    have hU_eq : U_all = ⋃ i ∈ (Finset.univ : Finset (Fin k)),
        (V i true ∪ V i false) := by dsimp only [U_all]; simp
    dsimp only [M, M_pos, M_neg]
    rw [ConformalDensity.smul_measure, hW_add, ConformalDensity.add_measure, hM₀_singleton,
      ConformalDensity.zero_measure, zero_add, hU_eq, congrFun (hM₀_finset_union Finset.univ) z,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_add, ConformalDensity.smul_measure, ConformalDensity.smul_measure]
  have hM_sum_mass : ∀ z : HypSpace m,
      M.totalMass z = ∑ i : Fin k, ((M_pos i).totalMass z + (M_neg i).totalMass z) := fun z ↦ by
    have hm_eq : M.measure z Set.univ =
        ∑ i : Fin k, ((M_pos i).measure z Set.univ + (M_neg i).measure z Set.univ) := by
      rw [hM_sum_meas z]; simp
    rw [ConformalDensity.totalMass_def, hm_eq, ENNReal.toReal_sum fun i _ ↦
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← ConformalDensity.totalMass_def, ← ConformalDensity.totalMass_def]
  have hpara_pos : ∀ (i : Fin k) (z : HypSpace m),
      Measure.map (fun θ : HypSphere m ↦ g i • θ) ((M_neg i).measure z) +
        (M_pos i).measure (g i • z) = M.measure (g i • z) := fun i z ↦ by
    have hsplit := hM₀_add (W \ V i true) Set.sdiff_subset (V i true) (hV_sub i true) W
      Set.Subset.rfl disjoint_sdiff_self_left (Set.sdiff_union_of_subset (hV_sub i true))
    have heqv := hM₀_eqv (g i) (V i false) (hV_sub i false) (W \ V i true) Set.sdiff_subset
      (by simpa using hshift i true) z
    dsimp only [M, M_pos, M_neg]
    rw [ConformalDensity.smul_measure, ConformalDensity.smul_measure,
      ConformalDensity.smul_measure, Measure.map_smul (c : ℝ≥0∞) _,
      heqv, ← smul_add, ← ConformalDensity.add_measure, ← hsplit]
    exact (continuous_lorentzAction_sphere (g i)).measurable.aemeasurable
  have hpara_neg : ∀ (i : Fin k) (z : HypSpace m),
      Measure.map (fun θ : HypSphere m ↦ (g i)⁻¹ • θ) ((M_pos i).measure z) +
        (M_neg i).measure ((g i)⁻¹ • z) = M.measure ((g i)⁻¹ • z) := fun i z ↦ by
    have hsplit := hM₀_add (W \ V i false) Set.sdiff_subset (V i false) (hV_sub i false) W
      Set.Subset.rfl disjoint_sdiff_self_left (Set.sdiff_union_of_subset (hV_sub i false))
    have heqv := hM₀_eqv (g i)⁻¹ (V i true) (hV_sub i true) (W \ V i false) Set.sdiff_subset
      (by simpa using hshift i false) z
    dsimp only [M, M_pos, M_neg]
    rw [ConformalDensity.smul_measure, ConformalDensity.smul_measure,
      ConformalDensity.smul_measure, Measure.map_smul (c : ℝ≥0∞) _,
      heqv, ← smul_add, ← ConformalDensity.add_measure, ← hsplit]
    exact (continuous_lorentzAction_sphere (g i)⁻¹).measurable.aemeasurable
  refine ⟨D, M, M_pos, M_neg, hD_Icc, hM_inv, hM_z₀, hM_sum_meas, hM_sum_mass,
    hpara_pos, hpara_neg, ?_, ?_⟩
  · intro i z
    have hu := congrArg (fun μ : Measure (HypSphere m) ↦ (μ Set.univ).toReal)
      (hpara_pos i ((g i)⁻¹ • z))
    simp only [smul_inv_smul, add_apply,
      Measure.map_apply (continuous_lorentzAction_sphere (g i)).measurable .univ,
      Set.preimage_univ] at hu
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← ConformalDensity.totalMass_def, ← ConformalDensity.totalMass_def,
      ← ConformalDensity.totalMass_def,
      ConformalDensity.totalMass_eq_integral (M_neg i) z ((g i)⁻¹ • z)] at hu
    linarith
  · intro i z
    have hu := congrArg (fun μ : Measure (HypSphere m) ↦ (μ Set.univ).toReal)
      (hpara_neg i (g i • z))
    simp only [inv_smul_smul, add_apply,
      Measure.map_apply (continuous_lorentzAction_sphere (g i)⁻¹).measurable .univ,
      Set.preimage_univ] at hu
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← ConformalDensity.totalMass_def, ← ConformalDensity.totalMass_def,
      ← ConformalDensity.totalMass_def,
      ConformalDensity.totalMass_eq_integral (M_pos i) z (g i • z)] at hu
    linarith

/-- Specialization of `exists_paradoxical_conformalDensity` to any discrete free Fuchsian subgroup
of `PSL(2, ℝ)` on `HypSpace 1` (`m = 1`). -/
theorem exists_paradoxical_conformalDensity_of_discreteTopology {k : ℕ} (hk : 2 ≤ k)
    (g : Fin k → PSL(2, ℝ)) (z₀ : HypSpace 1)
    (hfree : Function.Injective (FreeGroup.lift g))
    [DiscreteTopology (FreeGroup.lift g).range] :
    ∃ (D : ℝ) (M : ConformalDensity 1 D) (M_pos M_neg : Fin k → ConformalDensity 1 D),
      (0 ≤ D ∧ D ≤ 1) ∧
      M.IsInvariant (FreeGroup.lift (psl2RToLorentz1 ∘ g)).range ∧
      M.totalMass z₀ = 1 ∧
      (∀ z : HypSpace 1,
        M.measure z = ∑ i : Fin k, ((M_pos i).measure z + (M_neg i).measure z)) ∧
      (∀ z : HypSpace 1,
        M.totalMass z = ∑ i : Fin k, ((M_pos i).totalMass z + (M_neg i).totalMass z)) ∧
      (∀ (i : Fin k) (z : HypSpace 1),
        Measure.map (fun θ : HypSphere 1 ↦ psl2RToLorentz1 (g i) • θ) ((M_neg i).measure z) +
          (M_pos i).measure (psl2RToLorentz1 (g i) • z) =
            M.measure (psl2RToLorentz1 (g i) • z)) ∧
      (∀ (i : Fin k) (z : HypSpace 1),
        Measure.map (fun θ : HypSphere 1 ↦ (psl2RToLorentz1 (g i))⁻¹ • θ)
            ((M_pos i).measure z) +
          (M_neg i).measure ((psl2RToLorentz1 (g i))⁻¹ • z) =
            M.measure ((psl2RToLorentz1 (g i))⁻¹ • z)) ∧
      (∀ (i : Fin k) (z : HypSpace 1),
        ∫ θ, poissonKernel z ((psl2RToLorentz1 (g i))⁻¹ • z) θ ^ D
            ∂((M_neg i).measure z) =
          M.totalMass z - (M_pos i).totalMass z) ∧
      (∀ (i : Fin k) (z : HypSpace 1),
        ∫ θ, poissonKernel z (psl2RToLorentz1 (g i) • z) θ ^ D ∂((M_pos i).measure z) =
          M.totalMass z - (M_neg i).totalMass z) := by
  have hcomp : FreeGroup.lift (psl2RToLorentz1 ∘ g) = psl2RToLorentz1.comp (FreeGroup.lift g) :=
    FreeGroup.ext_hom _ _ fun i ↦ by simp
  have hfree' : Function.Injective (FreeGroup.lift (psl2RToLorentz1 ∘ g)) := by
    rw [hcomp]; exact psl2RToLorentz1_injective.comp hfree
  simpa using exists_paradoxical_conformalDensity le_rfl hk (psl2RToLorentz1 ∘ g) z₀ hfree'
    (exists_hypDist_pos_of_discreteTopology_psl2R g hfree z₀)

end ParadoxicalDecomposition

end PaperLib.HyperbolicConformal

end
