module

public import PaperLib.Probability.TreeHeatKernel.Boundary
public import PaperLib.Probability.TreeHeatKernel.HeatSemigroup
public import PaperLib.Probability.TreeHeatKernel.Identification
public import PaperLib.Probability.TreeHeatKernel.SaddleEstimates

/-!
# $\ell^p$ Heat Kernel Norm Bounds and Medolla–Setti Concentration on Regular Trees

Sharp two-sided $\ell^p$ decay estimates and Medolla–Setti critical concentration regions for the
continuous-time heat kernel `SimpleGraph.graphHeatKernel` on a $(q + 1)$-regular tree (`2 ≤ q`)
across all exponents $1 \le p \le \infty$, built on the radial saddle-point infrastructure of
`PaperLib.Probability.TreeHeatKernel.SaddleEstimates`.

## Main declarations

* `SimpleGraph.treeHeatKernelLpNorm`: $\ell^p(V)$ norm $\|h_t(o, \cdot)\|_{\ell^p}$
  (`treeHeatKernelLpNorm_def`, `treeHeatKernelLpNorm_top`, `treeHeatKernelLpNorm_of_ne_top`,
  `treeHeatKernelLpNorm_ofReal`, `norm_graphHeatSemigroup_single_eq_treeHeatKernelLpNorm`,
  `treeHeatKernelLpNorm_one`, `treeHeatKernelLpNorm_top_eq_diag`).
* `SimpleGraph.summable_and_pos_tsum_graphHeatKernel_rpow`,
  `SimpleGraph.sSup_graphHeatKernel_dist_ge`, `SimpleGraph.tsum_graphHeatKernel_sq`:
  summability, tail supremum evaluation, and Chapman–Kolmogorov $\ell^2$ identity.
* `SimpleGraph.exists_heatKernel_lpNorm_bounds`: global two-sided $\ell^p$ norm bounds for `0 < t`
  across `1 ≤ p < 2`, `p = 2`, and `2 < p ≤ ∞`.
* `SimpleGraph.tendsto_heatKernel_medollaSetti_lt_two`,
  `SimpleGraph.tendsto_heatKernel_medollaSetti_eq_two`,
  `SimpleGraph.tendsto_heatKernel_medollaSetti_gt_two`,
  `SimpleGraph.tendsto_heatKernel_medollaSetti_top`: Medolla–Setti $\ell^p$ critical concentration
  across all regimes `1 ≤ p < 2`, `p = 2`, `2 < p < ∞`, and `p = ∞`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Real BigOperators

namespace SimpleGraph

variable {V : Type*} (T : SimpleGraph V) [∀ v, Fintype (T.neighborSet v)]

/-! ### $\ell^p$ Heat Kernel Norm Carrier and Basic Identities -/

/-- The $\ell^p(V)$ norm $\|h_t(o, \cdot)\|_{\ell^p}$ of the continuous-time graph heat kernel based
at `o : V`, for any exponent `p : ℝ≥0∞` and time `t : ℝ`. -/
@[expose] noncomputable def treeHeatKernelLpNorm (o : V) (p : ℝ≥0∞) (t : ℝ) : ℝ :=
  if p = ∞ then ⨆ x : V, |T.graphHeatKernel t o x|
  else (∑' x : V, |T.graphHeatKernel t o x| ^ p.toReal) ^ (1 / p.toReal)

/-- Definitional unfolding of `SimpleGraph.treeHeatKernelLpNorm`. -/
theorem treeHeatKernelLpNorm_def (o : V) (p : ℝ≥0∞) (t : ℝ) :
    T.treeHeatKernelLpNorm o p t = if p = ∞ then ⨆ x : V, |T.graphHeatKernel t o x|
      else (∑' x : V, |T.graphHeatKernel t o x| ^ p.toReal) ^ (1 / p.toReal) := rfl

@[simp, grind =] theorem treeHeatKernelLpNorm_top (o : V) (t : ℝ) :
    T.treeHeatKernelLpNorm o ∞ t = ⨆ x : V, |T.graphHeatKernel t o x| := by
  simp [treeHeatKernelLpNorm_def]

/-- Finite-exponent formula for `SimpleGraph.treeHeatKernelLpNorm`. -/
theorem treeHeatKernelLpNorm_of_ne_top (o : V) {p : ℝ≥0∞} (hp : p ≠ ∞) (t : ℝ) :
    T.treeHeatKernelLpNorm o p t =
      (∑' x : V, |T.graphHeatKernel t o x| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [treeHeatKernelLpNorm_def, ite_eq_right hp]

/-- Specialization of `SimpleGraph.treeHeatKernelLpNorm` to `ENNReal.ofReal p` (`0 ≤ p`). -/
theorem treeHeatKernelLpNorm_ofReal (o : V) {p : ℝ} (hp : 0 ≤ p) (t : ℝ) :
    T.treeHeatKernelLpNorm o (ENNReal.ofReal p) t =
      (∑' x : V, |T.graphHeatKernel t o x| ^ p) ^ (1 / p) := by
  rw [T.treeHeatKernelLpNorm_of_ne_top o ENNReal.ofReal_ne_top t, ENNReal.toReal_ofReal hp]

/-- Identification of `T.treeHeatKernelLpNorm o p t` with the `lp` norm of the heat semigroup
applied to a unit point mass at `o`. -/
theorem norm_graphHeatSemigroup_single_eq_treeHeatKernelLpNorm [DecidableEq V] {d : ℕ}
    (hReg : T.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)] (o : V) (t : ℝ) :
    ‖T.graphHeatSemigroup hReg p t (lp.single p o 1)‖ = T.treeHeatKernelLpNorm o p t := by
  let instNE : Nonempty V := ⟨o⟩; let g := T.graphHeatSemigroup hReg p t (lp.single p o 1)
  have hg (x : V) : ‖g x‖ = |T.graphHeatKernel t o x| := by
    rw [Real.norm_eq_abs, T.graphHeatSemigroup_single_apply hReg p t x o,
      T.graphHeatKernel_symm hReg t x o]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [lp.norm_eq_ciSup, T.treeHeatKernelLpNorm_top]; exact iSup_congr hg
  · have hp_pos : 0 < p.toReal :=
      zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p))
    rw [lp.norm_eq_tsum_rpow hp_pos, T.treeHeatKernelLpNorm_of_ne_top o hp_top]
    congr 1; exact tsum_congr fun x ↦ by rw [hg x]

/-- Unit $\ell^1$ mass $\|h_t(o, \cdot)\|_{\ell^1} = 1$ on any `d`-regular graph (`1 ≤ d`,
`0 ≤ t`). -/
theorem treeHeatKernelLpNorm_one {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 1 ≤ d)
    (o : V) {t : ℝ} (ht : 0 ≤ t) : T.treeHeatKernelLpNorm o 1 t = 1 := by
  rw [T.treeHeatKernelLpNorm_of_ne_top o ENNReal.one_ne_top t]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  simp_rw [abs_of_nonneg (T.graphHeatKernel_nonneg ht o _)]
  exact T.tsum_graphHeatKernel hReg hd t o

/-- On a $(q + 1)$-regular tree (`2 ≤ q`, `0 < t`), radial monotonicity identifies the
$\ell^\infty$ norm $\|h_t(o, \cdot)\|_{\ell^\infty}$ with the diagonal heat kernel $h_t(o, o)$. -/
theorem treeHeatKernelLpNorm_top_eq_diag {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {t : ℝ} (ht : 0 < t) :
    T.treeHeatKernelLpNorm o ∞ t = T.graphHeatKernel t o o := by
  let instNE : Nonempty V := ⟨o⟩
  have hle (x : V) : |T.graphHeatKernel t o x| ≤ T.graphHeatKernel t o o := by
    rw [abs_of_nonneg (T.graphHeatKernel_nonneg ht.le o x),
      T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht o x,
      T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht o o, T.dist_self]
    exact treeHeatKernelProfile_antitone hq ht (Nat.zero_le _)
  rw [T.treeHeatKernelLpNorm_top]; refine le_antisymm (ciSup_le hle) ?_
  exact (abs_of_nonneg (T.graphHeatKernel_nonneg ht.le o o)).symm.trans_le
    (le_ciSup ⟨T.graphHeatKernel t o o, by rintro _ ⟨x, rfl⟩; exact hle x⟩ o)

/-- Semigroup Plancherel identity $\sum_{x \in V} h_t(o, x)^2 = h_{2t}(o, o)$ on any `d`-regular
graph. -/
theorem tsum_graphHeatKernel_sq {d : ℕ} (hReg : T.IsRegularOfDegree d) (o : V) (t : ℝ) :
    (∑' x : V, (T.graphHeatKernel t o x) ^ 2) = T.graphHeatKernel (2 * t) o o := by
  rw [two_mul, T.graphHeatKernel_add t t o o]
  exact tsum_congr fun x ↦ by rw [T.graphHeatKernel_symm hReg t x o, sq]

private lemma diag_ge_exp_neg (o : V) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ T.graphHeatKernel t o o := by
  classical
  rw [T.graphHeatKernel_def]
  have hsum : Summable fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) * T.walkKernel n o o :=
    (Real.summable_pow_div_factorial t).of_nonneg_of_le
      (fun n ↦ mul_nonneg (by positivity) (T.walkKernel_nonneg n o o)) fun n ↦
        mul_le_of_le_one_right (by positivity) (T.walkKernel_le_one n o o)
  have h0 := hsum.le_tsum 0 fun n _ ↦ mul_nonneg (by positivity) (T.walkKernel_nonneg n o o)
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, T.walkKernel_zero, ↓reduceIte,
    mul_one] at h0
  nlinarith [Real.exp_pos (-t)]

private lemma lpNorm_small {d : ℕ} (hReg : T.IsRegularOfDegree d) (o : V) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {t : ℝ} (ht : 0 ≤ t) :
    T.graphHeatKernel t o o ≤ T.treeHeatKernelLpNorm o p t ∧ T.treeHeatKernelLpNorm o p t ≤ 1 := by
  classical
  let instF : Fact (1 ≤ p) := ⟨hp⟩; have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [← T.norm_graphHeatSemigroup_single_eq_treeHeatKernelLpNorm hReg p o t]
  let g := T.graphHeatSemigroup hReg p t (lp.single p o 1)
  have hle := lp.norm_apply_le_norm hp_pos.ne' g o
  rw [Real.norm_eq_abs, T.graphHeatSemigroup_single_apply hReg p t o o,
    abs_of_nonneg (T.graphHeatKernel_nonneg ht o o)] at hle
  refine ⟨hle, (ContinuousLinearMap.le_opNorm _ _).trans ?_⟩
  exact (mul_le_mul (T.norm_graphHeatSemigroup_le_one hReg p ht)
    (by rw [lp.norm_single hp_pos, norm_one]) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Summability and strict positivity of $\sum_{x \in V} h_t(o, x)^p$ for `1 ≤ p` and `t > 0` on a
$(q + 1)$-regular tree (`2 ≤ q`), guarding `tsum` and division denominators against totalized
defaults. -/
theorem summable_and_pos_tsum_graphHeatKernel_rpow {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 < t) :
    Summable (fun x : V ↦ (T.graphHeatKernel t o x) ^ p) ∧
      0 < ∑' x : V, (T.graphHeatKernel t o x) ^ p := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp; let pE : ℝ≥0∞ := ENNReal.ofReal p
  let instF : Fact (1 ≤ pE) := ⟨by simpa [pE] using ENNReal.ofReal_le_ofReal hp⟩
  have hmem := (T.graphHeatSemigroup hReg pE t (lp.single pE o 1)).2.summable
    (by simpa [pE, ENNReal.toReal_ofReal hp0.le] using hp0)
  rw [show (fun x : V ↦ ‖(T.graphHeatSemigroup hReg pE t (lp.single pE o 1)) x‖ ^ pE.toReal) =
      fun x : V ↦ (T.graphHeatKernel t o x) ^ p from funext fun x ↦ by
    rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs,
      T.graphHeatSemigroup_single_apply hReg pE t x o, T.graphHeatKernel_symm hReg t x o,
      abs_of_nonneg (T.graphHeatKernel_nonneg ht.le o x)]] at hmem
  have hdiag : 0 < (T.graphHeatKernel t o o) ^ p := by
    rw [T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht o o]
    exact Real.rpow_pos_of_pos (treeHeatKernelProfile_pos hq ht _) p
  exact ⟨hmem, lt_of_lt_of_le hdiag (hmem.le_tsum o fun x _ ↦
    Real.rpow_nonneg (T.graphHeatKernel_nonneg ht.le o x) p)⟩

/-- Nonemptiness, boundedness above, and exact evaluation of the tail supremum
$\sup_{d(o, x) \ge R} h_t(o, x) = h_t^{\mathrm{CMS}}(\lceil \max(R, 0) \rceil)$ (`2 ≤ q`, `0 < t`),
guarding `sSup` against totalized defaults. -/
theorem sSup_graphHeatKernel_dist_ge {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (R : ℝ) {t : ℝ} (ht : 0 < t) :
    ((T.graphHeatKernel t o) '' {x : V | R ≤ (T.dist o x : ℝ)}).Nonempty ∧
      BddAbove ((T.graphHeatKernel t o) '' {x : V | R ≤ (T.dist o x : ℝ)}) ∧
      sSup ((T.graphHeatKernel t o) '' {x : V | R ≤ (T.dist o x : ℝ)}) =
        treeHeatKernelProfile q t (Nat.ceil (max R 0)) := by
  let k : ℕ := Nat.ceil (max R 0)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by
    rw [T.card_treeSphere hTree hReg o k]; split_ifs <;> positivity :
      0 < (hTree.levelFinset o k).card)
  have hx₀_d : T.dist o x₀ = k := hTree.mem_levelFinset_iff.mp hx₀
  have hx₀_m : x₀ ∈ {x : V | R ≤ (T.dist o x : ℝ)} := by
    change R ≤ (T.dist o x₀ : ℝ); rw [hx₀_d]; exact (le_max_left R 0).trans (Nat.le_ceil _)
  have hne : ((T.graphHeatKernel t o) '' {x : V | R ≤ (T.dist o x : ℝ)}).Nonempty :=
    ⟨T.graphHeatKernel t o x₀, x₀, hx₀_m, rfl⟩
  have hub : ∀ y ∈ (T.graphHeatKernel t o) '' {x : V | R ≤ (T.dist o x : ℝ)},
      y ≤ treeHeatKernelProfile q t k := by
    rintro _ ⟨x, hx, rfl⟩; rw [T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht o x]
    exact treeHeatKernelProfile_antitone hq ht (Nat.ceil_le.mpr (max_le hx (Nat.cast_nonneg _)))
  refine ⟨hne, ⟨_, hub⟩, le_antisymm (csSup_le hne hub) ?_⟩
  have hle := le_csSup ⟨_, hub⟩ ⟨x₀, hx₀_m, rfl⟩
  rwa [T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht o x₀, hx₀_d] at hle

/-! ### Sphere Decomposition and Regime Estimates -/

private lemma card_level_bounds {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (n : ℕ) :
    (q : ℝ) ^ (n : ℝ) ≤ ((hTree.levelFinset o n).card : ℝ) ∧
      ((hTree.levelFinset o n).card : ℝ) ≤ 2 * (q : ℝ) ^ (n : ℝ) := by
  rw [T.card_treeSphere hTree hReg o n]; rcases eq_zero_or_pos n with rfl | hn; · simp
  · rw [ite_eq_right hn.ne', Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    rw [show (q : ℝ) ^ (n : ℝ) = (q : ℝ) * (q : ℝ) ^ (n - 1) by
      rw [Real.rpow_natCast, ← pow_succ', Nat.sub_add_cancel hn]]
    exact ⟨by nlinarith [pow_nonneg (show (0 : ℝ) ≤ q by linarith) (n - 1)],
      by nlinarith [pow_nonneg (show (0 : ℝ) ≤ q by linarith) (n - 1)]⟩

private def sphereMass (q : ℕ) (hTree : T.IsTree) (o : V) (p t : ℝ) (n : ℕ) : ℝ :=
  ((hTree.levelFinset o n).card : ℝ) * (treeHeatKernelProfile q t n) ^ p

private lemma sphereMass_nonneg {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree) (o : V) (p : ℝ) {t : ℝ}
    (ht : 0 < t) (n : ℕ) : 0 ≤ T.sphereMass q hTree o p t n :=
  mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (treeHeatKernelProfile_pos hq ht n).le p)

private lemma hasSum_level (hTree : T.IsTree) (o : V) (g : V → ℝ)
    (hg : Summable fun x : V ↦ ‖g x‖) :
    HasSum (fun n : ℕ ↦ ∑ x ∈ hTree.levelFinset o n, g x) (∑' x : V, g x) := by
  refine ((Equiv.sigmaFiberEquiv (T.dist o)).hasSum_iff.mpr (Summable.of_norm hg).hasSum).sigma
    fun n ↦ ?_
  rw [← Finset.sum_coe_sort (hTree.levelFinset o n)]
  exact (Equiv.subtypeEquivRight fun _ ↦ hTree.mem_levelFinset_iff.symm).hasSum_iff.mpr
    (hasSum_fintype _)

private lemma hasSum_sphereMass {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 < t) :
    HasSum (T.sphereMass q hTree o p t) (∑' x : V, (T.graphHeatKernel t o x) ^ p) := by
  have hfn : Summable (fun x : V ↦ ‖(T.graphHeatKernel t o x) ^ p‖) :=
    (T.summable_and_pos_tsum_graphHeatKernel_rpow hq hTree hReg o hp ht).1.congr fun x ↦
      (Real.norm_of_nonneg (Real.rpow_nonneg (T.graphHeatKernel_nonneg ht.le o x) p)).symm
  refine (T.hasSum_level hTree o _ hfn).congr_fun fun n ↦ ?_
  rw [Finset.sum_congr rfl fun x hx ↦ by
    rw [T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht o x,
      hTree.mem_levelFinset_iff.mp hx], Finset.sum_const, nsmul_eq_mul]; rfl

private lemma tsum_rpow_sphere_eq {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 < t)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑' x : V, if P (T.dist o x) then (T.graphHeatKernel t o x) ^ p else 0) =
      ∑' n : ℕ, if P n then T.sphereMass q hTree o p t n else 0 := by
  have hfull := (T.summable_and_pos_tsum_graphHeatKernel_rpow hq hTree hReg o hp ht).1
  have hsub : Summable fun x : V ↦ ‖if P (T.dist o x) then (T.graphHeatKernel t o x) ^ p else 0‖ :=
    hfull.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ by
      split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg (T.graphHeatKernel_nonneg ht.le o x) p),
        Real.rpow_nonneg (T.graphHeatKernel_nonneg ht.le o x) p]
  rw [← (T.hasSum_level hTree o _ hsub).tsum_eq]; refine tsum_congr fun n ↦ ?_
  rw [Finset.sum_congr rfl fun x hx ↦ show (if P (T.dist o x) then _ else 0) =
      if P n then (treeHeatKernelProfile q t n) ^ p else 0 by
    rw [T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht o x,
      hTree.mem_levelFinset_iff.mp hx], Finset.sum_const, nsmul_eq_mul]
  dsimp [sphereMass]; split_ifs <;> ring

private lemma exists_sphereMass_bounds {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ} (hp : 0 < p) :
    ∃ c_s C_s : ℝ, 0 < c_s ∧ 0 < C_s ∧ ∀ {t : ℝ}, 0 < t → ∀ n : ℕ,
      c_s * ((q : ℝ) ^ (n : ℝ) * (vertexXiRate q t n) ^ p) ≤ T.sphereMass q hTree o p t n ∧
        T.sphereMass q hTree o p t n ≤ C_s * ((q : ℝ) ^ (n : ℝ) * (vertexXiRate q t n) ^ p) := by
  obtain ⟨c₂, hc₂, C₂, hC₂, hxi⟩ := exists_vertexXiRate_bounds hq
  refine ⟨c₂ ^ p, 2 * C₂ ^ p, by positivity, by positivity, fun {t} ht n ↦ ?_⟩
  have hvp : 0 ≤ vertexXiRate q t n := vertexXiRate_nonneg q ht.le n
  obtain ⟨hcl, hcu⟩ := T.card_level_bounds (by omega) hTree hReg o n
  have hpl := (Real.mul_rpow hc₂.le hvp).symm.trans_le
    (Real.rpow_le_rpow (by positivity) (hxi ht n).1 hp.le)
  have hpu := (Real.rpow_le_rpow (treeHeatKernelProfile_pos hq ht n).le (hxi ht n).2 hp.le).trans_eq
    (Real.mul_rpow hC₂.le hvp)
  exact ⟨(by ring : _ = (q : ℝ) ^ (n : ℝ) * (c₂ ^ p * (vertexXiRate q t n) ^ p)).le.trans
    (mul_le_mul hcl hpl (by positivity) (Nat.cast_nonneg _)),
    (mul_le_mul hcu hpu (Real.rpow_nonneg (treeHeatKernelProfile_pos hq ht n).le p)
      (by positivity)).trans_eq (by ring)⟩

private lemma tendsto_sphere_ratio {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ} (hp : 1 ≤ p)
    (P : ℝ → ℕ → Prop) [∀ t, DecidablePred (P t)] {U : ℝ → ℝ} (hU : Tendsto U atTop (𝓝 0))
    (hbd : ∀ᶠ t in atTop, 0 < t ∧ (∑' n : ℕ, if ¬P t n then T.sphereMass q hTree o p t n else 0) ≤
      U t * ∑' x : V, (T.graphHeatKernel t o x) ^ p) :
    Tendsto (fun t ↦ (∑' x : V, if P t (T.dist o x) then (T.graphHeatKernel t o x) ^ p else 0) /
      (∑' x : V, (T.graphHeatKernel t o x) ^ p)) atTop (𝓝 1) := by
  have hcompl : Tendsto (fun t ↦ (∑' n : ℕ, if ¬P t n then T.sphereMass q hTree o p t n else 0) /
      (∑' x : V, (T.graphHeatKernel t o x) ^ p)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
      (hbd.mono fun t ⟨ht, _⟩ ↦ div_nonneg (tsum_nonneg fun n ↦ by
        split_ifs; · exact le_rfl
        · exact T.sphereMass_nonneg hq hTree o p ht n)
        (T.summable_and_pos_tsum_graphHeatKernel_rpow hq hTree hReg o hp ht).2.le)
      (hbd.mono fun t ⟨ht, hle⟩ ↦ (div_le_iff₀
        (T.summable_and_pos_tsum_graphHeatKernel_rpow hq hTree hReg o hp ht).2).mpr hle)
  rw [show (1 : ℝ) = 1 - 0 by ring]
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hcompl).congr' (hbd.mono fun t ⟨ht, _⟩ ↦ ?_)
  dsimp only
  have hfull_pos := (T.summable_and_pos_tsum_graphHeatKernel_rpow hq hTree hReg o hp ht).2
  have ha_hs := T.hasSum_sphereMass hq hTree hReg o hp ht
  have ha_nn := T.sphereMass_nonneg hq hTree o p ht
  have hs1 := summable_ite_of_nonneg ha_hs.summable ha_nn (P t)
  have hs2 := summable_ite_of_nonneg ha_hs.summable ha_nn (fun n ↦ ¬P t n)
  have hpart : (∑' n : ℕ, if P t n then T.sphereMass q hTree o p t n else 0) +
      (∑' n : ℕ, if ¬P t n then T.sphereMass q hTree o p t n else 0) =
      ∑' x : V, (T.graphHeatKernel t o x) ^ p := by
    rw [← hs1.tsum_add hs2, ← ha_hs.tsum_eq]
    exact tsum_congr fun n ↦ by by_cases h : P t n <;> simp [h]
  rw [T.tsum_rpow_sphere_eq hq hTree hReg o hp ht (P t), one_sub_div hfull_pos.ne']
  congr 1; linarith [hpart]

private lemma exists_gt_two_bounds {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ} (hp : 2 < p) :
    ∃ c_low C_up : ℝ, 0 < c_low ∧ 0 < C_up ∧ ∀ {t : ℝ}, 1 ≤ t →
      c_low * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-heatDecayRate q 2 * t)) ^ p ≤
        (∑' x : V, (T.graphHeatKernel t o x) ^ p) ∧
      ∀ R : ℝ, (∑' n : ℕ, if R ≤ (n : ℝ) then T.sphereMass q hTree o p t n else 0) ≤
        C_up * Real.exp (-(((p / 2 - 1) / 2) * Real.log q) * max R 0) *
          (t ^ (-(3 / 2 : ℝ)) * Real.exp (-heatDecayRate q 2 * t)) ^ p := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨c_d, hc_d, C_p, hC_p, hprof_ub, hdiag_lb⟩ := exists_profile_upper_and_diag_lower hq
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq0 : (0 : ℝ) < q := by linarith
  set a : ℝ := ((p / 2 - 1) / 2) * Real.log q
  have ha : 0 < a := mul_pos (by linarith) (Real.log_pos hq1)
  obtain ⟨M, hM, hpt, htail⟩ := exists_rpow_mul_exp_neg_tail_le hp0 ha
  have h1mr : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hmaj_all : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-2 * a * (n : ℝ)) :=
    ((tsum_exp_neg_mul_abs_sub_le ha 0).1.mul_left M).of_nonneg_of_le (fun _ ↦ by positivity)
      fun n ↦ (hpt n).trans_eq (by rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg n)])
  refine ⟨c_d ^ p, 2 * C_p ^ p * (M / (1 - Real.exp (-a))), by positivity, by positivity,
    fun {t} ht1 ↦ ?_⟩
  have ht : 0 < t := by linarith
  obtain ⟨Φ, hΦ, hΦ_eq⟩ : ∃ Φ > 0, Φ = t ^ (-(3 / 2 : ℝ)) * Real.exp (-heatDecayRate q 2 * t) :=
    ⟨_, by positivity, rfl⟩
  rw [← hΦ_eq]
  obtain ⟨hfull_sum, -⟩ := T.summable_and_pos_tsum_graphHeatKernel_rpow hq hTree hReg o hp1 ht
  refine ⟨?_, fun R ↦ ?_⟩
  · calc c_d ^ p * Φ ^ p = (c_d * Φ) ^ p := (Real.mul_rpow hc_d.le hΦ.le).symm
      _ ≤ (T.graphHeatKernel t o o) ^ p := by
          rw [T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht o o, T.dist_self]
          exact Real.rpow_le_rpow (by positivity) (hΦ_eq ▸ hdiag_lb ht1) hp0.le
      _ ≤ ∑' x : V, (T.graphHeatKernel t o x) ^ p :=
          hfull_sum.le_tsum o fun x _ ↦ Real.rpow_nonneg (T.graphHeatKernel_nonneg ht.le o x) p
  · let k : ℕ := Nat.ceil (max R 0)
    have htub (n : ℕ) : (if R ≤ (n : ℝ) then T.sphereMass q hTree o p t n else 0) ≤
        (2 * C_p ^ p * Φ ^ p) *
          (if k ≤ n then ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-2 * a * (n : ℝ)) else 0) := by
      by_cases hn : R ≤ (n : ℝ)
      · rw [ite_eq_left hn, ite_eq_left (Nat.ceil_le.mpr (max_le hn (Nat.cast_nonneg n)))]
        have hcard := (T.card_level_bounds (by omega) hTree hReg o n).2
        have hpr := Real.rpow_le_rpow (treeHeatKernelProfile_pos hq ht n).le
          (hΦ_eq ▸ hprof_ub ht n) hp0.le
        rw [Real.mul_rpow (by positivity) hΦ.le, Real.mul_rpow hC_p.le (by positivity),
          Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hq0.le _),
          ← Real.rpow_mul hq0.le] at hpr
        have hq_exp : (q : ℝ) ^ (n : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2 * p) =
            Real.exp (-2 * a * (n : ℝ)) := by
          rw [← Real.rpow_add hq0, Real.rpow_def_of_pos hq0]; congr 1; simp only [a]; ring
        exact (mul_le_mul hcard hpr (Real.rpow_nonneg (treeHeatKernelProfile_pos hq ht n).le p)
          (by positivity)).trans_eq
            (by linear_combination (2 * C_p ^ p * Φ ^ p * ((n + 1 : ℕ) : ℝ) ^ p) * hq_exp)
      · rw [ite_eq_right hn]; exact mul_nonneg (by positivity) (by split_ifs <;> positivity)
    have hlhs := summable_ite_of_nonneg (T.hasSum_sphereMass hq hTree hReg o hp1 ht).summable
      (T.sphereMass_nonneg hq hTree o p ht) (fun n ↦ R ≤ (n : ℝ))
    have hrhs := summable_ite_of_nonneg hmaj_all (fun _ ↦ by positivity) (fun n ↦ k ≤ n)
    have h2 := (htail k).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [Nat.le_ceil (max R 0)] : -a * (k : ℝ) ≤ -a * max R 0))
      (by positivity))
    exact ((hlhs.tsum_le_tsum htub (hrhs.mul_left _)).trans_eq tsum_mul_left).trans
      ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))

private lemma exists_lt_two_lower {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    ∃ T_l c_low : ℝ, 1 ≤ T_l ∧ 0 < c_low ∧ ∀ {t : ℝ}, T_l ≤ t →
      c_low * (t ^ ((1 - p) / 2) * Real.exp (-p * heatDecayRate q p * t)) ≤
        ∑' x : V, (T.graphHeatKernel t o x) ^ p := by
  have hp0 : 0 < p := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨c_s, _, hc_s, _, hsm⟩ := T.exists_sphereMass_bounds hq hTree hReg o hp0
  set γ₀ := realSphericalEigenvalue q 0
  have hγ₀ : 0 < γ₀ := (treeDiffusivity_rpow_identities (q := q) (by omega) one_pos).1
  set δ := 1 / p - 1 / 2; set z₀ := saddlePoint q δ
  have hδ : 0 ≤ δ := sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) hp2.le)
  have hz₀ : 0 < z₀ := pos_of_mul_pos_right (by
    have hev := (saddlePoint_and_phase_eval hq hp1 hp2.le 1).2.2.1; rw [mul_one] at hev
    exact hev.symm ▸ medollaSettiRadius_pos hq hp1 hp2)
    (treeDiffusivity_pos (q := q) (by omega) one_pos).le
  set c_pref : ℝ := z₀ * γ₀ ^ (1 / 2 : ℝ) / (2 + (z₀ + 4) ^ 2) ^ (1 / 4 : ℝ)
  have hc_pref : 0 < c_pref := by dsimp [c_pref]; positivity
  refine ⟨max 1 (1 / γ₀),
    c_s * (q : ℝ) ^ (-p * δ) * c_pref ^ p * Real.exp (-8 * p) * γ₀ ^ (1 / 2 : ℝ),
    le_max_left 1 _, by positivity, fun {t} hT ↦ ?_⟩
  obtain ⟨_, ht, hu, hu1, husq, -⟩ := treeDiffusivity_large_setup (q := q) (by omega) hT
  obtain ⟨_, _, _, _, hu_div⟩ := treeDiffusivity_rpow_identities (q := q) (by omega) ht
  set u := treeDiffusivity q t; have hu_eq : u = γ₀ * t := treeDiffusivity_def q t
  let E := Real.exp (-p * heatDecayRate q p * t); have hE : 0 < E := Real.exp_pos _
  let K₀ : ℕ := Nat.ceil (z₀ * u + u ^ (1 / 2 : ℝ)); let L : ℕ := Nat.ceil (u ^ (1 / 2 : ℝ))
  have hL_ge : u ^ (1 / 2 : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hK₀_lt : (K₀ : ℝ) ≤ z₀ * u + u ^ (1 / 2 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hL_lt : (L : ℝ) ≤ u ^ (1 / 2 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hu_half_ge1 : 1 ≤ u ^ (1 / 2 : ℝ) := Real.one_le_rpow hu1 (by positivity)
  have hu_half_le_u : u ^ (1 / 2 : ℝ) ≤ u :=
    (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)).trans_eq (Real.rpow_one u)
  have hlow_term (n : ℕ) (hn : n ∈ Finset.Ico K₀ (K₀ + L)) :
      c_s * (q : ℝ) ^ (-p * δ) * c_pref ^ p * Real.exp (-8 * p) * t ^ (-p / 2) * E ≤
        T.sphereMass q hTree o p t n := by
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn; set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_ge_base : z₀ * u + u ^ (1 / 2 : ℝ) ≤ m :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have hm_ge_zu : z₀ * u ≤ m := by linarith [show (0 : ℝ) ≤ u ^ (1 / 2 : ℝ) by positivity]
    have hm_sub_le : m - z₀ * u ≤ 4 * u ^ (1 / 2 : ℝ) := by
      have hcast := ((Nat.cast_le (α := ℝ)).mpr (show n + 1 ≤ K₀ + L by omega)).trans_eq
        (Nat.cast_add K₀ L)
      linarith
    have hm_le_u : m ≤ (z₀ + 4) * u := by linarith [add_mul z₀ 4 u]
    have h4_le : (1 + m ^ 2 + u ^ 2) ^ (1 / 4 : ℝ) ≤
        (2 + (z₀ + 4) ^ 2) ^ (1 / 4 : ℝ) * u ^ (1 / 2 : ℝ) :=
      rpow_one_fourth_le (by positivity) (by positivity) (by
        rw [mul_pow, ← Real.rpow_natCast ((2 + (z₀ + 4) ^ 2) ^ _), ← Real.rpow_mul (by positivity),
          show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one, ← Real.rpow_natCast (u ^ _),
          ← Real.rpow_mul hu.le, show (1 / 2 : ℝ) * (4 : ℕ) = (2 : ℕ) by norm_num,
          Real.rpow_natCast]
        have hm_sq := (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le_u 2).trans_eq (mul_pow _ _ 2)
        have hu_sq1 : 1 ≤ u ^ 2 := one_le_pow₀ hu1; ring_nf at hm_sq ⊢; linarith)
    have hd : c_pref * t ^ (-(1 / 2 : ℝ)) ≤ m / (t * (1 + m ^ 2 + u ^ 2) ^ (1 / 4 : ℝ)) :=
      (by rw [show (z₀ * u) / (t * ((2 + (z₀ + 4) ^ 2) ^ (1 / 4 : ℝ) * u ^ (1 / 2 : ℝ))) =
            (z₀ / (2 + (z₀ + 4) ^ 2) ^ (1 / 4 : ℝ)) * (u / (t * u ^ (1 / 2 : ℝ))) by ring, hu_div]
          dsimp [c_pref]; ring :
            (z₀ * u) / (t * ((2 + (z₀ + 4) ^ 2) ^ (1 / 4 : ℝ) * u ^ (1 / 2 : ℝ))) =
              c_pref * t ^ (-(1 / 2 : ℝ))).symm.trans_le
        (div_le_div₀ (by positivity) hm_ge_zu (by positivity)
          (mul_le_mul_of_nonneg_left h4_le ht.le))
    have hdiv_rpow : c_pref ^ p * t ^ (-p / 2) ≤
        (m / (t * (1 + m ^ 2 + u ^ 2) ^ (1 / 4 : ℝ))) ^ p :=
      (by rw [Real.mul_rpow hc_pref.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
          congr 2; ring : _ = (c_pref * t ^ (-(1 / 2 : ℝ))) ^ p).le.trans
        (Real.rpow_le_rpow (by positivity) hd hp0.le)
    have hphase_ub : saddlePhase q δ z₀ - saddlePhase q δ (m / u) ≤ 8 / u := by
      refine (saddlePhase_concavity_bounds hq hδ (m / u)).1.trans ?_
      have hmsq : (m - z₀ * u) ^ 2 ≤ 16 * u :=
        (pow_le_pow_left₀ (by linarith) hm_sub_le 2).trans_eq (by rw [mul_pow, husq]; ring)
      exact (by field_simp [hu.ne']; ring : _ = (m - z₀ * u) ^ 2 / (2 * u ^ 2)).le.trans
        ((div_le_div_of_nonneg_right hmsq (by positivity)).trans_eq (by field_simp [hu.ne']; ring))
    have hexp_ge : Real.exp (-8 * p) ≤
        Real.exp (-p * u * (saddlePhase q δ z₀ - saddlePhase q δ (m / u))) :=
      Real.exp_le_exp.mpr (by
        have hmul := mul_le_mul_of_nonneg_left hphase_ub (show 0 ≤ p * u by positivity)
        linarith [show (p * u) * (8 / u) = 8 * p by field_simp [hu.ne']])
    have hvp_ge : (q : ℝ) ^ (-p * δ) * c_pref ^ p * Real.exp (-8 * p) * t ^ (-p / 2) * E ≤
        (q : ℝ) ^ (n : ℝ) * (vertexXiRate q t n) ^ p := by
      rw [qpow_mul_vertexXiRate_rpow hq hp1 hp2.le ht n]
      exact (by dsimp [E]; ring : _ = (q : ℝ) ^ (-p * δ) * (c_pref ^ p * t ^ (-p / 2)) * E *
        Real.exp (-8 * p)).le.trans (mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiv_rpow (by positivity)) hE.le) hexp_ge
          (by positivity) (by positivity))
    exact (by ring : _ = c_s * ((q : ℝ) ^ (-p * δ) * c_pref ^ p * Real.exp (-8 * p) *
      t ^ (-p / 2) * E)).le.trans
        ((mul_le_mul_of_nonneg_left hvp_ge hc_s.le).trans (hsm ht n).1)
  have hfin_le := sum_le_hasSum (Finset.Ico K₀ (K₀ + L))
    (fun n _ ↦ T.sphereMass_nonneg hq hTree o p ht n)
    (T.hasSum_sphereMass hq hTree hReg o hp1 ht)
  have hsum_ico : (L : ℝ) * (c_s * (q : ℝ) ^ (-p * δ) * c_pref ^ p * Real.exp (-8 * p) *
      t ^ (-p / 2) * E) ≤ ∑ n ∈ Finset.Ico K₀ (K₀ + L), T.sphereMass q hTree o p t n := by
    simpa [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul] using
      Finset.sum_le_sum hlow_term
  have h1 : γ₀ ^ (1 / 2 : ℝ) * t ^ ((1 - p) / 2) = u ^ (1 / 2 : ℝ) * t ^ (-p / 2) := by
    rw [hu_eq, Real.mul_rpow hγ₀.le ht.le, mul_assoc, ← Real.rpow_add ht]; congr 2; ring
  have hcoef : c_s * (q : ℝ) ^ (-p * δ) * c_pref ^ p * Real.exp (-8 * p) * γ₀ ^ (1 / 2 : ℝ) *
      (t ^ ((1 - p) / 2) * E) = u ^ (1 / 2 : ℝ) *
      (c_s * (q : ℝ) ^ (-p * δ) * c_pref ^ p * Real.exp (-8 * p) * t ^ (-p / 2) * E) := by
    linear_combination (c_s * (q : ℝ) ^ (-p * δ) * c_pref ^ p * Real.exp (-8 * p) * E) * h1
  exact (hcoef.le.trans (mul_le_mul_of_nonneg_right hL_ge (by positivity))).trans
    (hsum_ico.trans hfin_le)

private lemma exists_eq_two_inner {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) :
    ∃ C_in : ℝ, 0 < C_in ∧ ∀ {t : ℝ}, 0 < t → ∀ R₁ : ℝ,
      (∑' n : ℕ, if (n : ℝ) < R₁ then T.sphereMass q hTree o 2 t n else 0) ≤
        C_in * (max (R₁ / t ^ (1 / 2 : ℝ)) 0 + (t ^ (1 / 2 : ℝ))⁻¹) ^ 3 *
          (t ^ (-(3 / 2 : ℝ)) * Real.exp (-2 * heatDecayRate q 2 * t)) := by
  obtain ⟨_, _, C_p, hC_p, hprof_ub, -⟩ := exists_profile_upper_and_diag_lower hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  refine ⟨2 * C_p ^ 2, by positivity, fun {t} ht R₁ ↦ ?_⟩
  let N₁ : ℕ := Nat.ceil (max R₁ 0)
  let φ := t ^ (-(3 / 2 : ℝ)) * Real.exp (-heatDecayRate q 2 * t)
  have hφ : 0 < φ := by dsimp [φ]; positivity
  rw [tsum_eq_sum (s := Finset.range N₁) fun n hn ↦ ite_eq_right fun hlt ↦
    hn (Finset.mem_range.mpr (Nat.lt_ceil.mpr (lt_of_lt_of_le hlt (le_max_left R₁ 0))))]
  have hterm (n : ℕ) (hn : n ∈ Finset.range N₁) :
      (if (n : ℝ) < R₁ then T.sphereMass q hTree o 2 t n else 0) ≤
        2 * C_p ^ 2 * (N₁ : ℝ) ^ 2 * φ ^ 2 := by
    by_cases hlt : (n : ℝ) < R₁
    · rw [ite_eq_left hlt]; dsimp [sphereMass]; rw [Real.rpow_two]
      have hm_le : ((n + 1 : ℕ) : ℝ) ≤ N₁ :=
        Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hn))
      have hpr : treeHeatKernelProfile q t n ≤ C_p * (N₁ : ℝ) * (q : ℝ) ^ (-(n : ℝ) / 2) * φ :=
        (hprof_ub ht n).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hm_le (by positivity)) hC_p.le) hφ.le).trans_eq (by ring))
      have hsq := pow_le_pow_left₀ (treeHeatKernelProfile_pos hq ht n).le hpr 2
      have hq_id : (q : ℝ) ^ (n : ℝ) * ((q : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = 1 := by
        rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
        convert Real.rpow_zero (q : ℝ); push_cast; ring
      exact (mul_le_mul (T.card_level_bounds (by omega) hTree hReg o n).2 hsq
        (sq_nonneg _) (by positivity)).trans_eq
        (by linear_combination (2 * C_p ^ 2 * (N₁ : ℝ) ^ 2 * φ ^ 2) * hq_id)
    · rw [ite_eq_right hlt]; positivity
  have hN_div : (N₁ : ℝ) / t ^ (1 / 2 : ℝ) ≤
      max (R₁ / t ^ (1 / 2 : ℝ)) 0 + (t ^ (1 / 2 : ℝ))⁻¹ := by
    have htp : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
    refine (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (le_max_right R₁ 0)).le
      htp.le).trans_eq ?_
    rw [add_div, one_div (t ^ (1 / 2 : ℝ))]; congr 1
    by_cases hr0 : 0 ≤ R₁
    · rw [max_eq_left hr0, max_eq_left (div_nonneg hr0 htp.le)]
    · rw [max_eq_right (le_of_not_ge hr0), zero_div,
        max_eq_right (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr0) htp.le)]
  have hcube : (N₁ : ℝ) ^ 3 * φ ^ 2 = ((N₁ : ℝ) / t ^ (1 / 2 : ℝ)) ^ 3 *
      (t ^ (-(3 / 2 : ℝ)) * Real.exp (-2 * heatDecayRate q 2 * t)) := by
    rw [show φ = t ^ (-(3 / 2 : ℝ)) * Real.exp (-heatDecayRate q 2 * t) from rfl, mul_pow,
      ← Real.rpow_natCast (t ^ _) 2, ← Real.rpow_mul ht.le, ← Real.exp_nat_mul, div_pow,
      ← Real.rpow_natCast (t ^ _) 3, ← Real.rpow_mul ht.le,
      show (1 / 2 : ℝ) * (3 : ℕ) = 3 / 2 by norm_num, div_eq_mul_inv ((N₁ : ℝ) ^ 3),
      ← Real.rpow_neg ht.le]
    have ht3 : t ^ (-(3 / 2 : ℝ) * (2 : ℕ)) = t ^ (-(3 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add ht]; congr 1; push_cast; ring
    have he2 : Real.exp ((2 : ℕ) * (-heatDecayRate q 2 * t)) =
        Real.exp (-2 * heatDecayRate q 2 * t) := by congr 1; push_cast; ring
    rw [ht3, he2]; ring
  refine ((Finset.sum_le_sum hterm).trans_eq ?_).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hN_div 3) (by positivity)) (by positivity))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linear_combination (2 * C_p ^ 2) * hcube

private lemma exists_le_two_tail {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ T_u C_G C_L κ_G κ_L : ℝ, 1 ≤ T_u ∧ 0 < C_G ∧ 0 < C_L ∧ 0 < κ_G ∧ 0 < κ_L ∧
      ∀ {t : ℝ}, T_u ≤ t → ∀ {ρ : ℝ}, 0 ≤ ρ →
        (∑' n : ℕ, if ρ ≤ |((n + 1 : ℕ) : ℝ) - saddlePoint q (1 / p - 1 / 2) * treeDiffusivity q t|
          then T.sphereMass q hTree o p t n else 0) ≤
        (C_G * Real.exp (-κ_G * (ρ / t ^ (1 / 2 : ℝ)) ^ 2) + C_L * Real.exp (-κ_L * t)) *
          (t ^ (saddleTimeExp p) * Real.exp (-p * heatDecayRate q p * t)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨_, C_s, _, hC_s, hsm⟩ := T.exists_sphereMass_bounds hq hTree hReg o hp0
  set γ₀ := realSphericalEigenvalue q 0
  have hγ₀ : 0 < γ₀ := (treeDiffusivity_rpow_identities (q := q) (by omega) one_pos).1
  set δ := 1 / p - 1 / 2; set z₀ := saddlePoint q δ; set c₀ := saddleCurv q δ
  have hδ : 0 ≤ δ := sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) hp2)
  obtain ⟨_, hc₀, -⟩ := saddlePoint_eta_and_sqrt hq hδ
  have hc_G : 0 < saddleGaussPref q p := saddleGaussPref_pos (by omega) hp0
  refine ⟨max 1 (1 / γ₀), C_s * (q : ℝ) ^ (-p * δ) * saddleGaussPref q p *
      (2 * Real.exp 1 * (1 + 1 / Real.sqrt (p * c₀ / 4))) * γ₀ ^ (1 / 2 : ℝ),
    C_s * (q : ℝ) ^ (-p * δ) * (1 + z₀) ^ 2 * (4 / (p * c₀)) ^ 2 *
      (2 * (1 + 4 / (p * c₀))), p * c₀ / (4 * γ₀), p * c₀ * γ₀ / 4,
    le_max_left 1 _, by positivity, by positivity, by positivity, by positivity,
    fun {t} hT {ρ} hρ ↦ ?_⟩
  obtain ⟨_, ht, hu, hu1, -⟩ := treeDiffusivity_large_setup (q := q) (by omega) hT
  set u := treeDiffusivity q t; have hu_eq : u = γ₀ * t := treeDiffusivity_def q t
  set E := Real.exp (-p * heatDecayRate q p * t)
  set Φ := t ^ (saddleTimeExp p) * E
  have ht_comb : t ^ (saddleTimeExp p - 1 / 2) * u ^ (1 / 2 : ℝ) =
      γ₀ ^ (1 / 2 : ℝ) * t ^ (saddleTimeExp p) := by
    rw [hu_eq, Real.mul_rpow hγ₀.le ht.le, mul_left_comm, ← Real.rpow_add ht]; congr 2; ring
  obtain ⟨hsum_G, hbd_G⟩ := tsum_exp_neg_mul_sq_sub_le (a := p * c₀ / 4) (by positivity) hu
    (z₀ * u - 1)
  obtain ⟨hsum_L, hbd_L⟩ := tsum_exp_neg_mul_abs_sub_le (c := p * c₀ / 4) (by positivity)
    (z₀ * u - 1)
  let K_G := C_s * (q : ℝ) ^ (-p * δ) * saddleGaussPref q p *
    Real.exp (-(p * c₀ / (4 * γ₀)) * (ρ / t ^ (1 / 2 : ℝ)) ^ 2) * t ^ (saddleTimeExp p - 1 / 2) * E
  let K_L := C_s * (q : ℝ) ^ (-p * δ) * (1 + z₀) ^ 2 * (4 / (p * c₀)) ^ 2 *
    Real.exp (-(p * c₀ * γ₀ / 4) * t) * Φ
  have hK_G_nn : 0 ≤ K_G := by dsimp [K_G]; positivity
  have hK_L_nn : 0 ≤ K_L := by dsimp [K_L, Φ]; positivity
  have hpt_out (n : ℕ) : (if ρ ≤ |((n + 1 : ℕ) : ℝ) - z₀ * u| then T.sphereMass q hTree o p t n
        else 0) ≤
      K_G * Real.exp (-(p * c₀ / 4) * ((n : ℝ) - (z₀ * u - 1)) ^ 2 / u) +
        K_L * Real.exp (-(p * c₀ / 4) * |(n : ℝ) - (z₀ * u - 1)|) := by
    by_cases hn : ρ ≤ |((n + 1 : ℕ) : ℝ) - z₀ * u|
    · rw [ite_eq_left hn]
      have hpt := saddle_tail_pointwise_le hq hp1 hp2 hT hρ n hn; dsimp only at hpt
      exact (hsm ht n).2.trans ((mul_le_mul_of_nonneg_left hpt hC_s.le).trans_eq
        (by dsimp [K_G, K_L, Φ]; ring))
    · rw [ite_eq_right hn]; positivity
  have hmaj_sum := (hsum_G.mul_left K_G).add (hsum_L.mul_left K_L)
  have hlhs_sum := summable_ite_of_nonneg (T.hasSum_sphereMass hq hTree hReg o hp1 ht).summable
    (T.sphereMass_nonneg hq hTree o p ht) (fun n ↦ ρ ≤ |((n + 1 : ℕ) : ℝ) - z₀ * u|)
  have htsum_le : (∑' n : ℕ, if ρ ≤ |((n + 1 : ℕ) : ℝ) - z₀ * u| then
        T.sphereMass q hTree o p t n else 0) ≤
      K_G * (2 * Real.exp 1 * (1 + Real.sqrt (u / (p * c₀ / 4)))) +
        K_L * (2 * (1 + 1 / (p * c₀ / 4))) := by
    refine ((hlhs_sum.tsum_le_tsum hpt_out hmaj_sum).trans_eq
      ((hsum_G.mul_left K_G).tsum_add (hsum_L.mul_left K_L))).trans ?_
    rw [tsum_mul_left, tsum_mul_left]
    exact add_le_add (mul_le_mul_of_nonneg_left hbd_G hK_G_nn)
      (mul_le_mul_of_nonneg_left hbd_L hK_L_nn)
  have hsqrt_ub : 1 + Real.sqrt (u / (p * c₀ / 4)) ≤
      (1 + 1 / Real.sqrt (p * c₀ / 4)) * u ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_div hu.le, ← Real.sqrt_eq_rpow u, add_mul, one_mul, one_div_mul_eq_div]
    linarith [Real.one_le_sqrt.mpr hu1]
  have hG_end : K_G * (2 * Real.exp 1 * (1 + Real.sqrt (u / (p * c₀ / 4)))) ≤
      (C_s * (q : ℝ) ^ (-p * δ) * saddleGaussPref q p *
        (2 * Real.exp 1 * (1 + 1 / Real.sqrt (p * c₀ / 4))) * γ₀ ^ (1 / 2 : ℝ)) *
        Real.exp (-(p * c₀ / (4 * γ₀)) * (ρ / t ^ (1 / 2 : ℝ)) ^ 2) * Φ :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_ub (by positivity))
      hK_G_nn).trans_eq (by
        dsimp [K_G, Φ]; linear_combination (C_s * (q : ℝ) ^ (-p * δ) * saddleGaussPref q p *
          Real.exp (-(p * c₀ / (4 * γ₀)) * (ρ / t ^ (1 / 2 : ℝ)) ^ 2) * E *
          (2 * Real.exp 1 * (1 + 1 / Real.sqrt (p * c₀ / 4)))) * ht_comb)
  have hL_end : K_L * (2 * (1 + 1 / (p * c₀ / 4))) =
      (C_s * (q : ℝ) ^ (-p * δ) * (1 + z₀) ^ 2 * (4 / (p * c₀)) ^ 2 *
        (2 * (1 + 4 / (p * c₀)))) * Real.exp (-(p * c₀ * γ₀ / 4) * t) * Φ := by
    dsimp [K_L]; field_simp [hp0.ne', hc₀.ne']
  linarith

private lemma tsum_sq_bounds {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) :
    ∃ c_2 C_2 : ℝ, 0 < c_2 ∧ 0 < C_2 ∧ ∀ {t : ℝ}, 1 ≤ t →
      c_2 * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-2 * heatDecayRate q 2 * t)) ≤
        (∑' x : V, (T.graphHeatKernel t o x) ^ 2) ∧
      (∑' x : V, (T.graphHeatKernel t o x) ^ 2) ≤
        C_2 * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-2 * heatDecayRate q 2 * t)) := by
  obtain ⟨c_d, hc_d, C_p, hC_p, hprof_ub, hdiag_lb⟩ := exists_profile_upper_and_diag_lower hq
  refine ⟨c_d * (2 : ℝ) ^ (-(3 / 2 : ℝ)), C_p * (2 : ℝ) ^ (-(3 / 2 : ℝ)),
    by positivity, by positivity, fun {t} ht1 ↦ ?_⟩
  have ht : 0 < t := by linarith
  have h2t : 0 < 2 * t := by positivity
  rw [T.tsum_graphHeatKernel_sq hReg o t,
    T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg h2t o o, T.dist_self]
  have hsc (K : ℝ) : K * ((2 * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-heatDecayRate q 2 * (2 * t))) =
      (K * (2 : ℝ) ^ (-(3 / 2 : ℝ))) *
        (t ^ (-(3 / 2 : ℝ)) * Real.exp (-2 * heatDecayRate q 2 * t)) := by
    rw [Real.mul_rpow zero_le_two ht.le,
      show -heatDecayRate q 2 * (2 * t) = -2 * heatDecayRate q 2 * t by ring]; ring
  have hub := (hprof_ub h2t 0).trans_eq (by
    rw [zero_add, Nat.cast_one, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one,
      mul_one, hsc C_p])
  exact ⟨(hsc c_d).symm.trans_le (hdiag_lb (by linarith)), hub⟩

/-! ### Sharp Two-Sided $\ell^p$ Norm Bounds -/

private lemma combine_lpNorm {d : ℕ} (hReg : T.IsRegularOfDegree d) (o : V) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (α b T₀ c_L C_L : ℝ) (hT₀ : 1 ≤ T₀) (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc_L : 0 < c_L) (hC_L : 0 < C_L)
    (hlarge : ∀ {t : ℝ}, T₀ ≤ t →
      c_L * (t ^ (-α) * Real.exp (-b * t)) ≤ T.treeHeatKernelLpNorm o p t ∧
        T.treeHeatKernelLpNorm o p t ≤ C_L * (t ^ (-α) * Real.exp (-b * t))) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 < t →
      c * (min 1 (t ^ (-α)) * Real.exp (-b * t)) ≤ T.treeHeatKernelLpNorm o p t ∧
        T.treeHeatKernelLpNorm o p t ≤ C * (min 1 (t ^ (-α)) * Real.exp (-b * t)) := by
  have hT₀_pos : 0 < T₀ := by linarith
  refine ⟨min c_L (Real.exp (-T₀)), by positivity, max C_L (T₀ ^ α * Real.exp T₀), by positivity,
    fun {t} ht ↦ ?_⟩
  set rate := min 1 (t ^ (-α)) * Real.exp (-b * t)
  have hrate_nn : 0 ≤ rate :=
    mul_nonneg (le_min zero_le_one (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le
  by_cases hT : T₀ ≤ t
  · have ht_le1 : t ^ (-α) ≤ 1 := by
      rw [Real.rpow_neg ht.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow (hT₀.trans hT) hα)
    have hrate_eq : rate = t ^ (-α) * Real.exp (-b * t) := by simp only [rate, min_eq_right ht_le1]
    obtain ⟨hl, hu⟩ := hlarge hT
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hrate_nn).trans (hrate_eq ▸ hl),
      (hrate_eq ▸ hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrate_nn)⟩
  · have hT' : t < T₀ := lt_of_not_ge hT
    have hsmall := T.lpNorm_small hReg o hp ht.le
    have hdiag := (Real.exp_le_exp.mpr (by linarith : -T₀ ≤ -t)).trans (T.diag_ge_exp_neg o ht.le)
    have hrate_le1 : rate ≤ 1 := (mul_le_mul (min_le_left 1 _)
      (Real.exp_le_one_iff.mpr (by nlinarith)) (Real.exp_pos _).le zero_le_one).trans_eq (mul_one 1)
    have hlow := ((mul_le_mul_of_nonneg_right (min_le_right c_L (Real.exp (-T₀))) hrate_nn).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le hrate_le1)).trans (hdiag.trans hsmall.1)
    have hmin_ge : T₀ ^ (-α) ≤ min 1 (t ^ (-α)) := le_min
      (by rw [Real.rpow_neg hT₀_pos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hT₀ hα))
      (by rw [Real.rpow_neg hT₀_pos.le, Real.rpow_neg ht.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ht α) (Real.rpow_le_rpow ht.le hT'.le hα))
    have hprod : (T₀ ^ α * Real.exp T₀) * (T₀ ^ (-α) * Real.exp (-T₀)) = 1 := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hT₀_pos, add_neg_cancel, Real.rpow_zero, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, mul_one]
    have hme : T₀ ^ (-α) * Real.exp (-T₀) ≤ rate := mul_le_mul hmin_ge
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
      (le_min zero_le_one (Real.rpow_nonneg ht.le _))
    exact ⟨hlow, hsmall.2.trans (hprod.symm.trans_le
      ((mul_le_mul_of_nonneg_left hme (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hrate_nn)))⟩

private lemma lpNorm_of_tsum (o : V) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {α b c C t : ℝ} (hc : 0 < c) (hC : 0 < C) (ht : 0 < t)
    (hl : c * (t ^ (-p.toReal * α) * Real.exp (-p.toReal * b * t)) ≤
      ∑' x : V, (T.graphHeatKernel t o x) ^ p.toReal)
    (hu : (∑' x : V, (T.graphHeatKernel t o x) ^ p.toReal) ≤
      C * (t ^ (-p.toReal * α) * Real.exp (-p.toReal * b * t))) :
    c ^ (1 / p.toReal) * (t ^ (-α) * Real.exp (-b * t)) ≤ T.treeHeatKernelLpNorm o p t ∧
      T.treeHeatKernelLpNorm o p t ≤ C ^ (1 / p.toReal) * (t ^ (-α) * Real.exp (-b * t)) := by
  have hpr : 0 < p.toReal := zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp_top hp1)
  have htsum_eq : (∑' x : V, |T.graphHeatKernel t o x| ^ p.toReal) =
      ∑' x : V, (T.graphHeatKernel t o x) ^ p.toReal :=
    tsum_congr fun x ↦ by rw [abs_of_nonneg (T.graphHeatKernel_nonneg ht.le o x)]
  have hexp_pow : (Real.exp (-p.toReal * b * t)) ^ (1 / p.toReal) = Real.exp (-b * t) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; field_simp [hpr.ne']
  have hscale {K : ℝ} (hK : 0 < K) : (K * (t ^ (-p.toReal * α) * Real.exp (-p.toReal * b * t))) ^
      (1 / p.toReal) = K ^ (1 / p.toReal) * (t ^ (-α) * Real.exp (-b * t)) := by
    rw [Real.mul_rpow hK.le (by positivity), Real.mul_rpow (Real.rpow_nonneg ht.le _)
      (Real.exp_pos _).le, ← Real.rpow_mul ht.le, hexp_pow,
      show (-p.toReal * α) * (1 / p.toReal) = -α by field_simp [hpr.ne']]
  rw [T.treeHeatKernelLpNorm_of_ne_top o hp_top t, htsum_eq]
  exact ⟨(hscale hc).symm.trans_le (Real.rpow_le_rpow (by positivity) hl (by positivity)),
    (Real.rpow_le_rpow (tsum_nonneg fun x ↦
      Real.rpow_nonneg (T.graphHeatKernel_nonneg ht.le o x) _) hu (by positivity)).trans_eq
      (hscale hC)⟩

/-- **Sharp global two-sided $\ell^p$ norm bounds for the tree heat kernel**: on a
$(q + 1)$-regular tree (`2 ≤ q`), for every `1 ≤ p ≤ ∞` there exist constants `0 < c, C` such that
for all `0 < t`, `T.treeHeatKernelLpNorm o p t` is comparable to
`min 1 (t ^ (-(1 - 1 / p.toReal) / 2)) * exp(-b_p t)` for `1 ≤ p < 2`,
`min 1 (t ^ (-3 / 4)) * exp(-b_2 t)` for `p = 2`, and
`min 1 (t ^ (-3 / 2)) * exp(-b_2 t)` for `2 < p ≤ ∞`. -/
theorem exists_heatKernel_lpNorm_bounds {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    let rate : ℝ → ℝ := fun t ↦
      if p < 2 then
        min 1 (t ^ (-(1 - 1 / p.toReal) / 2)) * Real.exp (-heatDecayRate q p.toReal * t)
      else if p = 2 then min 1 (t ^ (-(3 / 4 : ℝ))) * Real.exp (-heatDecayRate q 2 * t)
      else min 1 (t ^ (-(3 / 2 : ℝ))) * Real.exp (-heatDecayRate q 2 * t)
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 < t →
      c * rate t ≤ T.treeHeatKernelLpNorm o p t ∧ T.treeHeatKernelLpNorm o p t ≤ C * rate t := by
  intro rate
  have hb2 := heatDecayRate_bounds (q := q) (by omega) (by norm_num : (1 : ℝ) ≤ 2)
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp_rw [show ∀ t : ℝ, rate t = min 1 (t ^ (-(3 / 2 : ℝ))) *
        Real.exp (-heatDecayRate q 2 * t) from fun t ↦ by simp [rate]]
    obtain ⟨c_d, hc_d, C_p, hC_p, hprof_ub, hdiag_lb⟩ := exists_profile_upper_and_diag_lower hq
    refine T.combine_lpNorm hReg o hp (3 / 2) (heatDecayRate q 2) 1 c_d C_p
      le_rfl (by norm_num) hb2.1 hb2.2 hc_d hC_p fun {t} ht1 ↦ ?_
    have ht : 0 < t := lt_of_lt_of_le one_pos ht1
    rw [T.treeHeatKernelLpNorm_top_eq_diag hq hTree hReg o ht,
      T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht o o, T.dist_self]
    exact ⟨hdiag_lb ht1, (hprof_ub ht 0).trans_eq (by
      rw [zero_add, Nat.cast_one, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one,
        mul_one])⟩
  · have hpr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
    have hpr0 : 0 < p.toReal := by linarith
    by_cases hp_lt : p < 2
    · have hpr_lt : p.toReal < 2 := by
        simpa using (ENNReal.toReal_lt_toReal hp_top (by simp)).mpr hp_lt
      set α : ℝ := (1 - 1 / p.toReal) / 2
      have hrate (t : ℝ) : rate t = min 1 (t ^ (-α)) * Real.exp (-heatDecayRate q p.toReal * t) :=
        by dsimp [rate, α]; rw [ite_eq_left hp_lt, neg_div]
      simp_rw [hrate]
      have hbp := heatDecayRate_bounds (q := q) (by omega) hpr1
      have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hpr1 hpr0.le)) zero_le_two
      obtain ⟨T_l, c_low, hT_l, hc_low, hlow⟩ := T.exists_lt_two_lower hq hTree hReg o hpr1 hpr_lt
      obtain ⟨T_u, C_G, C_L, _, κ_L, _, hC_G, hC_L, _, hκ_L, hout⟩ :=
        T.exists_le_two_tail hq hTree hReg o hpr1 hpr_lt.le
      refine T.combine_lpNorm hReg o hp α (heatDecayRate q p.toReal)
        (max T_l T_u) (c_low ^ (1 / p.toReal)) ((C_G + C_L) ^ (1 / p.toReal))
        (hT_l.trans (le_max_left _ _)) hα hbp.1 hbp.2 (Real.rpow_pos_of_pos hc_low _)
        (Real.rpow_pos_of_pos (add_pos hC_G hC_L) _) fun {t} hT ↦ ?_
      have ht : 0 < t := lt_of_lt_of_le one_pos ((hT_l.trans (le_max_left _ _)).trans hT)
      have hl := hlow ((le_max_left _ _).trans hT)
      have hu0 := hout ((le_max_right _ _).trans hT) (le_rfl : (0 : ℝ) ≤ 0)
      simp only [abs_nonneg, ↓reduceIte, zero_div, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
        Real.exp_zero, mul_one, saddleTimeExp_of_lt_two hpr_lt] at hu0
      have hfull_eq := (T.hasSum_sphereMass hq hTree hReg o hpr1 ht).tsum_eq
      have hexp_le1 : Real.exp (-κ_L * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hexp_eq : -p.toReal * α = (1 - p.toReal) / 2 := by
        dsimp [α]; field_simp [hpr0.ne']; ring
      refine T.lpNorm_of_tsum o hp hp_top hc_low (add_pos hC_G hC_L) ht (by rwa [hexp_eq]) ?_
      rw [hexp_eq, ← hfull_eq]
      exact hu0.trans (mul_le_mul_of_nonneg_right
        (by linarith [mul_le_of_le_one_right hC_L.le hexp_le1]) (by positivity))
    · by_cases hp_eq : p = 2
      · subst hp_eq
        simp_rw [show ∀ t : ℝ, rate t = min 1 (t ^ (-(3 / 4 : ℝ))) *
          Real.exp (-heatDecayRate q 2 * t) from fun t ↦ by simp [rate]]
        obtain ⟨c_2, C_2, hc_2, hC_2, hsq⟩ := T.tsum_sq_bounds hq hTree hReg o
        refine T.combine_lpNorm hReg o hp (3 / 4) (heatDecayRate q 2) 1
          (c_2 ^ (1 / (2 : ℝ))) (C_2 ^ (1 / (2 : ℝ))) le_rfl (by norm_num) hb2.1 hb2.2
          (Real.rpow_pos_of_pos hc_2 _) (Real.rpow_pos_of_pos hC_2 _) fun {t} ht1 ↦ ?_
        obtain ⟨hl, hu⟩ := hsq ht1
        simpa only [ENNReal.toReal_ofNat] using
          T.lpNorm_of_tsum o hp hp_top hc_2 hC_2 (lt_of_lt_of_le one_pos ht1)
            (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
              show -(2 : ℝ) * (3 / 4) = -(3 / 2) by norm_num] using hl)
            (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
              show -(2 : ℝ) * (3 / 4) = -(3 / 2) by norm_num] using hu)
      · have hgt : 2 < p := lt_of_le_of_ne (not_lt.mp hp_lt) (Ne.symm hp_eq)
        have hpr_gt : 2 < p.toReal := by
          simpa using (ENNReal.toReal_lt_toReal (by simp) hp_top).mpr hgt
        simp_rw [show ∀ t : ℝ, rate t = min 1 (t ^ (-(3 / 2 : ℝ))) *
          Real.exp (-heatDecayRate q 2 * t) from fun t ↦ by
            dsimp [rate]; rw [ite_eq_right hp_lt, ite_eq_right hp_eq]]
        obtain ⟨c_low, C_up, hc_low, hC_up, hbd⟩ := T.exists_gt_two_bounds hq hTree hReg o hpr_gt
        refine T.combine_lpNorm hReg o hp (3 / 2) (heatDecayRate q 2) 1
          (c_low ^ (1 / p.toReal)) (C_up ^ (1 / p.toReal)) le_rfl (by norm_num) hb2.1 hb2.2
          (Real.rpow_pos_of_pos hc_low _) (Real.rpow_pos_of_pos hC_up _) fun {t} ht1 ↦ ?_
        have ht : 0 < t := lt_of_lt_of_le one_pos ht1
        obtain ⟨hl, htail⟩ := hbd ht1; have hu0 := htail 0
        simp only [Nat.cast_nonneg, ↓reduceIte, max_self, mul_zero, Real.exp_zero, mul_one] at hu0
        have hfull_eq := (T.hasSum_sphereMass hq hTree hReg o hpr1 ht).tsum_eq
        have hΦp_eq : (t ^ (-(3 / 2 : ℝ)) * Real.exp (-heatDecayRate q 2 * t)) ^ p.toReal =
            t ^ (-p.toReal * (3 / 2 : ℝ)) * Real.exp (-p.toReal * heatDecayRate q 2 * t) := by
          rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le, ← Real.rpow_mul ht.le,
            Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
          congr 1 <;> [congr 1; congr 1] <;> ring
        exact T.lpNorm_of_tsum o hp hp_top hc_low hC_up ht
          (by rwa [← hΦp_eq]) (by rw [← hΦp_eq, ← hfull_eq]; exact hu0)

/-! ### Medolla–Setti Critical $\ell^p$ Concentration Theorems -/

/-- **Medolla–Setti $\ell^p$ ballistic critical concentration for `1 ≤ p < 2`**: whenever
`r(t) / t ^ (1 / 2) → ∞` as `t → ∞`, the $\ell^p$ heat-kernel mass concentrates in the ballistic
annulus `|d(o, x) - R_p t| ≤ r(t)`. (No sublinear-width assumption `r(t) / t → 0` is needed.) -/
theorem tendsto_heatKernel_medollaSetti_lt_two {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    {r : ℝ → ℝ} (hr : Tendsto (fun t ↦ r t / t ^ (1 / 2 : ℝ)) atTop atTop) :
    Tendsto (fun t ↦ (∑' x : V, if |(T.dist o x : ℝ) - medollaSettiRadius q p * t| ≤ r t then
        (T.graphHeatKernel t o x) ^ p else 0) /
      (∑' x : V, (T.graphHeatKernel t o x) ^ p)) atTop (𝓝 1) := by
  obtain ⟨T_l, c_low, hT_l, hc_low, hlow⟩ := T.exists_lt_two_lower hq hTree hReg o hp1 hp2
  obtain ⟨T_u, C_G, C_L, κ_G, κ_L, _, hC_G, hC_L, hκ_G, hκ_L, hout⟩ :=
    T.exists_le_two_tail hq hTree hReg o hp1 hp2.le
  have hr_sq : Tendsto (fun t ↦ (r t / 2 / t ^ (1 / 2 : ℝ)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      ((Tendsto.const_mul_atTop (show (0 : ℝ) < 1 / 2 by positivity) hr).congr fun _ ↦ by ring)
  have hU : Tendsto (fun t ↦ (C_G * Real.exp (-κ_G * (r t / 2 / t ^ (1 / 2 : ℝ)) ^ 2) +
      C_L * Real.exp (-κ_L * t)) / c_low) atTop (𝓝 0) := by
    simpa using ((tendsto_const_mul_exp_neg_comp_atTop hκ_G hr_sq).add
      (tendsto_const_mul_exp_neg_comp_atTop hκ_L tendsto_id)).div_const c_low
  refine T.tendsto_sphere_ratio hq hTree hReg o hp1
    (fun t n ↦ |(n : ℝ) - medollaSettiRadius q p * t| ≤ r t) hU
    (((eventually_ge_atTop (max T_l T_u)).and (hr.eventually_ge_atTop 2)).mono fun t ⟨hT, hr2⟩ ↦ ?_)
  have ht1 : 1 ≤ t := (hT_l.trans (le_max_left _ _)).trans hT; have ht : 0 < t := by linarith
  refine ⟨ht, ?_⟩
  have hrt_ge2 : 2 ≤ r t := by
    linarith [(le_div_iff₀ (show 0 < t ^ (1 / 2 : ℝ) by positivity)).mp hr2,
      Real.one_le_rpow ht1 (show (0 : ℝ) ≤ 1 / 2 by positivity)]
  have hden := hlow ((le_max_left _ _).trans hT)
  have h_out := hout ((le_max_right _ _).trans hT) (by linarith : 0 ≤ r t / 2)
  rw [saddleTimeExp_of_lt_two hp2] at h_out
  have hzu_eq : saddlePoint q (1 / p - 1 / 2) * treeDiffusivity q t = medollaSettiRadius q p * t :=
    by linarith [(saddlePoint_and_phase_eval hq hp1 hp2.le t).2.2.1]
  have hmono := tsum_ite_mono (T.hasSum_sphereMass hq hTree hReg o hp1 ht).summable
    (T.sphereMass_nonneg hq hTree o p ht)
    (fun n ↦ ¬|(n : ℝ) - medollaSettiRadius q p * t| ≤ r t)
    (fun n ↦ r t / 2 ≤ |((n + 1 : ℕ) : ℝ) - saddlePoint q (1 / p - 1 / 2) * treeDiffusivity q t|)
    fun n hn ↦ by
      set z := saddlePoint q (1 / p - 1 / 2) * treeDiffusivity q t
      have hgt : r t < |(n : ℝ) - z| := by rw [show z = _ from hzu_eq]; exact lt_of_not_ge hn
      have htri : |(n : ℝ) - z| ≤ |((n + 1 : ℕ) : ℝ) - z| + 1 := by
        rw [show (n : ℝ) - z = (((n + 1 : ℕ) : ℝ) - z) - 1 by push_cast; ring]
        exact (abs_sub _ _).trans_eq (by simp)
      linarith
  set Φ := t ^ ((1 - p) / 2) * Real.exp (-p * heatDecayRate q p * t)
  exact (hmono.trans h_out).trans ((by dsimp [Φ]; field_simp [hc_low.ne'] : _ = (_ / c_low) *
    (c_low * Φ)).le.trans (mul_le_mul_of_nonneg_left hden (by positivity)))

/-- **Medolla–Setti $\ell^2$ diffusive critical concentration**
(`\label{prop:MedSe_ellp}` (ii), `\label{thm:thk-medolla-setti-concentration}` (ii)): whenever
`r₁(t) / t ^ (1 / 2) → 0` and `r₂(t) / t ^ (1 / 2) → ∞` as `t → ∞`, the $\ell^2$ heat-kernel mass
concentrates in the diffusive shell `r₁(t) ≤ d(o, x) ≤ r₂(t)`. -/
theorem tendsto_heatKernel_medollaSetti_eq_two {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {r₁ r₂ : ℝ → ℝ}
    (hr₁ : Tendsto (fun t ↦ r₁ t / t ^ (1 / 2 : ℝ)) atTop (𝓝 0))
    (hr₂ : Tendsto (fun t ↦ r₂ t / t ^ (1 / 2 : ℝ)) atTop atTop) :
    Tendsto (fun t ↦ (∑' x : V, if r₁ t ≤ (T.dist o x : ℝ) ∧ (T.dist o x : ℝ) ≤ r₂ t then
        (T.graphHeatKernel t o x) ^ 2 else 0) /
      (∑' x : V, (T.graphHeatKernel t o x) ^ 2)) atTop (𝓝 1) := by
  simp_rw [← Real.rpow_two]
  obtain ⟨c_low, _, hc_low, _, hlow⟩ := T.tsum_sq_bounds hq hTree hReg o
  obtain ⟨C_in, hC_in, hin⟩ := T.exists_eq_two_inner hq hTree hReg o
  obtain ⟨T_u, C_G, C_L, κ_G, κ_L, hT_u, hC_G, hC_L, hκ_G, hκ_L, hout⟩ :=
    T.exists_le_two_tail hq hTree hReg o (by norm_num) le_rfl
  have hin_lim : Tendsto (fun t ↦ max (r₁ t / t ^ (1 / 2 : ℝ)) 0 + (t ^ (1 / 2 : ℝ))⁻¹)
      atTop (𝓝 0) := by
    simpa using (hr₁.max (tendsto_const_nhds (x := (0 : ℝ)))).add
      (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by positivity)))
  have hr₂_max : Tendsto (fun t ↦ (max (r₂ t) 0 / t ^ (1 / 2 : ℝ)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp <| tendsto_atTop_mono' atTop
      (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦
        div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos ht _).le) hr₂
  have hU : Tendsto (fun t ↦
      (C_in * (max (r₁ t / t ^ (1 / 2 : ℝ)) 0 + (t ^ (1 / 2 : ℝ))⁻¹) ^ 3 +
        C_G * Real.exp (-κ_G * (max (r₂ t) 0 / t ^ (1 / 2 : ℝ)) ^ 2) +
        C_L * Real.exp (-κ_L * t)) / c_low) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦
        C_in * (max (r₁ t / t ^ (1 / 2 : ℝ)) 0 + (t ^ (1 / 2 : ℝ))⁻¹) ^ 3) atTop (𝓝 0) := by
      simpa using (hin_lim.pow 3).const_mul C_in
    simpa using ((h1.add (tendsto_const_mul_exp_neg_comp_atTop hκ_G hr₂_max)).add
      (tendsto_const_mul_exp_neg_comp_atTop hκ_L tendsto_id)).div_const c_low
  refine T.tendsto_sphere_ratio hq hTree hReg o (by norm_num)
    (fun t n ↦ r₁ t ≤ (n : ℝ) ∧ (n : ℝ) ≤ r₂ t) hU
    (eventually_ge_atTop T_u |>.mono fun t hT ↦ ?_)
  have ht1 : 1 ≤ t := hT_u.trans hT; have ht : 0 < t := by linarith
  refine ⟨ht, ?_⟩
  have hden : c_low * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-2 * heatDecayRate q 2 * t)) ≤
      ∑' x : V, (T.graphHeatKernel t o x) ^ (2 : ℝ) := by
    simpa only [Real.rpow_two] using (hlow ht1).1
  have h_in := hin ht (r₁ t)
  have h_out := hout hT (le_max_right (r₂ t) 0)
  rw [saddleTimeExp_two] at h_out
  set Φ := t ^ (-(3 / 2 : ℝ)) * Real.exp (-2 * heatDecayRate q 2 * t)
  have hsplit := tsum_ite_le_add (T.hasSum_sphereMass hq hTree hReg o (by norm_num) ht).summable
    (T.sphereMass_nonneg hq hTree o 2 ht) (fun n ↦ ¬(r₁ t ≤ (n : ℝ) ∧ (n : ℝ) ≤ r₂ t))
    (fun n ↦ (n : ℝ) < r₁ t)
    (fun n ↦
      max (r₂ t) 0 ≤ |((n + 1 : ℕ) : ℝ) - saddlePoint q (1 / 2 - 1 / 2) * treeDiffusivity q t|)
    fun n hn ↦ by
      by_cases h1 : r₁ t ≤ (n : ℝ)
      · right; rw [show (1 : ℝ) / 2 - 1 / 2 = 0 by norm_num, saddlePoint_zero, zero_mul, sub_zero,
          abs_of_nonneg (Nat.cast_nonneg _)]
        exact (max_le (le_of_not_ge fun h2 ↦ hn ⟨h1, h2⟩) (Nat.cast_nonneg n)).trans
          (by push_cast; linarith)
      · exact Or.inl (lt_of_not_ge h1)
  have hnum_le : (∑' n : ℕ, if ¬(r₁ t ≤ (n : ℝ) ∧ (n : ℝ) ≤ r₂ t) then
        T.sphereMass q hTree o 2 t n else 0) ≤
      (C_in * (max (r₁ t / t ^ (1 / 2 : ℝ)) 0 + (t ^ (1 / 2 : ℝ))⁻¹) ^ 3 +
        C_G * Real.exp (-κ_G * (max (r₂ t) 0 / t ^ (1 / 2 : ℝ)) ^ 2) +
        C_L * Real.exp (-κ_L * t)) * Φ := by linarith [h_in, h_out]
  exact hnum_le.trans ((by dsimp [Φ]; field_simp [hc_low.ne'] : _ = (_ / c_low) *
    (c_low * Φ)).le.trans (mul_le_mul_of_nonneg_left hden (by positivity)))

/-- **Medolla–Setti $\ell^p$ origin-ball critical concentration for `2 < p < ∞`**
(`\label{prop:MedSe_ellp}` (iii), `\label{thm:thk-medolla-setti-concentration}` (iii)): whenever
`r(t) → ∞` as `t → ∞`, the $\ell^p$ heat-kernel mass concentrates in the origin ball
`d(o, x) ≤ r(t)`. -/
theorem tendsto_heatKernel_medollaSetti_gt_two {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ} (hp : 2 < p) {r : ℝ → ℝ}
    (hr : Tendsto r atTop atTop) :
    Tendsto (fun t ↦
      (∑' x : V, if (T.dist o x : ℝ) ≤ r t then (T.graphHeatKernel t o x) ^ p else 0) /
        (∑' x : V, (T.graphHeatKernel t o x) ^ p)) atTop (𝓝 1) := by
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨c_low, C_up, hc_low, hC_up, hbd⟩ := T.exists_gt_two_bounds hq hTree hReg o hp
  set a : ℝ := ((p / 2 - 1) / 2) * Real.log q
  have ha : 0 < a := mul_pos (by linarith) (Real.log_pos (by exact_mod_cast (show 1 < q by omega)))
  refine T.tendsto_sphere_ratio hq hTree hReg o hp1 (fun t n ↦ (n : ℝ) ≤ r t)
    (tendsto_const_mul_exp_neg_comp_atTop (C := C_up / c_low) ha hr)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht1 ↦ ⟨by linarith, ?_⟩)
  have ht : 0 < t := by linarith
  obtain ⟨hden, htail⟩ := hbd ht1
  set Φ := t ^ (-(3 / 2 : ℝ)) * Real.exp (-heatDecayRate q 2 * t)
  have hΦ_nn : 0 ≤ Φ ^ p := Real.rpow_nonneg (by positivity : 0 ≤ Φ) p
  have h1 := tsum_ite_mono (T.hasSum_sphereMass hq hTree hReg o hp1 ht).summable
    (T.sphereMass_nonneg hq hTree o p ht) (fun n ↦ ¬(n : ℝ) ≤ r t) (fun n ↦ r t ≤ (n : ℝ))
    fun _ hn ↦ le_of_not_ge hn
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [le_max_left (r t) 0] : -a * max (r t) 0 ≤ -a * r t))
    hC_up.le) hΦ_nn
  exact (h1.trans ((htail (r t)).trans h2)).trans ((by field_simp [hc_low.ne'] :
    _ = ((C_up / c_low) * Real.exp (-a * r t)) * (c_low * _)).le.trans
      (mul_le_mul_of_nonneg_left hden (by positivity)))

/-- **Medolla–Setti $\ell^\infty$ critical concentration** (`\label{prop:MedSe_ellp}` (iii),
`\label{thm:thk-medolla-setti-concentration}` (iii), $p = \infty$): whenever `r(t) → ∞` as
`t → ∞`, `sSup {h_t(o, x) | r(t) ≤ d(o, x)} / ‖h_t(o, ·)‖_∞` converges to `0`. -/
theorem tendsto_heatKernel_medollaSetti_top {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {r : ℝ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun t ↦ sSup ((T.graphHeatKernel t o) '' {x : V | r t ≤ (T.dist o x : ℝ)}) /
      T.treeHeatKernelLpNorm o ∞ t) atTop (𝓝 0) := by
  obtain ⟨c_d, hc_d, C_p, hC_p, hprof_ub, hdiag_lb⟩ := exists_profile_upper_and_diag_lower hq
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq0 : (0 : ℝ) < q := by linarith
  set a : ℝ := Real.log q / 4; have ha : 0 < a := div_pos (Real.log_pos hq1) (by norm_num)
  obtain ⟨M, hM, hpt, -⟩ := exists_rpow_mul_exp_neg_tail_le one_pos ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_exp_neg_comp_atTop (C := C_p * M / c_d) ha hr)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht1 ↦ ?_)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht1 ↦ ?_)
  · have ht : 0 < t := by linarith
    rw [(T.sSup_graphHeatKernel_dist_ge hq hTree hReg o (r t) ht).2.2,
      T.treeHeatKernelLpNorm_top_eq_diag hq hTree hReg o ht,
      T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht o o]
    exact div_nonneg (treeHeatKernelProfile_pos hq ht _).le (treeHeatKernelProfile_pos hq ht _).le
  · have ht : 0 < t := by linarith
    let k : ℕ := Nat.ceil (max (r t) 0)
    rw [(T.sSup_graphHeatKernel_dist_ge hq hTree hReg o (r t) ht).2.2,
      T.treeHeatKernelLpNorm_top_eq_diag hq hTree hReg o ht,
      T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht o o, T.dist_self]
    obtain ⟨Φ, hΦ, hΦ_eq⟩ : ∃ Φ > 0, Φ = t ^ (-(3 / 2 : ℝ)) * Real.exp (-heatDecayRate q 2 * t) :=
      ⟨_, by positivity, rfl⟩
    have hq_exp : (q : ℝ) ^ (-(k : ℝ) / 2) = Real.exp (-2 * a * (k : ℝ)) := by
      rw [Real.rpow_def_of_pos hq0]; congr 1; simp only [a]; ring
    have hk_ge : r t ≤ (k : ℝ) := (le_max_left (r t) 0).trans (Nat.le_ceil _)
    calc treeHeatKernelProfile q t k / treeHeatKernelProfile q t 0
        ≤ (C_p * (((k + 1 : ℕ) : ℝ) * (q : ℝ) ^ (-(k : ℝ) / 2)) * Φ) / (c_d * Φ) :=
          div_le_div₀ (by positivity) (hΦ_eq ▸ hprof_ub ht k) (by positivity) (hΦ_eq ▸ hdiag_lb ht1)
      _ = (C_p / c_d) * (((k + 1 : ℕ) : ℝ) ^ (1 : ℝ) * Real.exp (-2 * a * (k : ℝ))) := by
          rw [Real.rpow_one, hq_exp]; field_simp [hc_d.ne', hΦ.ne']
      _ ≤ (C_p * M / c_d) * Real.exp (-a * r t) :=
          ((mul_le_mul_of_nonneg_left (hpt k) (by positivity)).trans_eq (by ring)).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))

/-- Concrete non-vacuity witness on the cubic homogeneous tree (`q = 2`,
`SimpleGraph.regularTreeGraph 3`), simultaneously instantiating `[Nontrivial]`, continuous-time heat
kernel identification, global $\ell^2$ norm bounds, and $\ell^2$ diffusive shell concentration. -/
theorem cubicTree_heatKernel_concentration_witness :
    Nontrivial (RegularTreeVertex 3) ∧
      (∀ {t : ℝ}, 0 < t → ∀ x y : RegularTreeVertex 3,
        (regularTreeGraph 3).graphHeatKernel t x y =
          treeHeatKernelProfile 2 t ((regularTreeGraph 3).dist x y)) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {t : ℝ}, 0 < t →
        let rate := min 1 (t ^ (-(3 / 4 : ℝ))) * Real.exp (-heatDecayRate 2 2 * t)
        c * rate ≤ (regularTreeGraph 3).treeHeatKernelLpNorm (regularTreeRoot 3) 2 t ∧
          (regularTreeGraph 3).treeHeatKernelLpNorm (regularTreeRoot 3) 2 t ≤ C * rate) ∧
      Tendsto (fun t ↦ (∑' x : RegularTreeVertex 3,
          if t ^ (1 / 4 : ℝ) ≤ ((regularTreeGraph 3).dist (regularTreeRoot 3) x : ℝ) ∧
            ((regularTreeGraph 3).dist (regularTreeRoot 3) x : ℝ) ≤ t ^ (3 / 4 : ℝ) then
            ((regularTreeGraph 3).graphHeatKernel t (regularTreeRoot 3) x) ^ 2 else 0) /
        (∑' x : RegularTreeVertex 3,
          ((regularTreeGraph 3).graphHeatKernel t (regularTreeRoot 3) x) ^ 2)) atTop (𝓝 1) := by
  have hTree := isTree_regularTreeGraph 3; have hReg := isRegularOfDegree_regularTreeGraph 3
  obtain ⟨c, hc, C, hC, hlp⟩ := (regularTreeGraph 3).exists_heatKernel_lpNorm_bounds
    (q := 2) le_rfl hTree hReg (regularTreeRoot 3) (p := 2) (by norm_num)
  have hr₁ : Tendsto (fun t : ℝ ↦ t ^ (1 / 4 : ℝ) / t ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by positivity)).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ by
        dsimp only; rw [← Real.rpow_sub ht]; norm_num)
  have hr₂ : Tendsto (fun t : ℝ ↦ t ^ (3 / 4 : ℝ) / t ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by positivity)).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ by
        dsimp only; rw [← Real.rpow_sub ht]; norm_num)
  refine ⟨⟨⟨RegularTreeBranch.base, RegularTreeBranch.branch 0 [], nofun⟩⟩,
    fun {t} ht x y ↦ ?_, ⟨c, C, hc, hC, fun {t} ht ↦ by simpa using hlp ht⟩,
    (regularTreeGraph 3).tendsto_heatKernel_medollaSetti_eq_two le_rfl hTree hReg
      (regularTreeRoot 3) hr₁ hr₂⟩
  classical
  exact (regularTreeGraph 3).graphHeatKernel_eq_treeHeatKernelProfile le_rfl hTree hReg ht x y

end SimpleGraph

end
