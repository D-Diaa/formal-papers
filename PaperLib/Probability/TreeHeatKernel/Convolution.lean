module

public import PaperLib.Probability.TreeHeatKernel.Boundary
public import PaperLib.Probability.TreeHeatKernel.HeatSemigroup
public import PaperLib.Probability.TreeHeatKernel.Identification
public import PaperLib.Probability.TreeHeatKernel.Spherical

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sphere-Average Eigenfunctions, Herz Majoration, Kunze–Stein, and Mass Functions on Regular Trees

Radial harmonic analysis, convolution bounds, weighted $\ell^1$ spaces, and $p$-mass functions on
locally finite $(q + 1)$-regular homogeneous trees `T : SimpleGraph V`.

## Main declarations
* `ProbabilityTheory.imaginarySphericalFun_recurrence`,
  `ProbabilityTheory.imaginarySphericalFun_mono_abs`, `ProbabilityTheory.treeDeltaExponent`.
* `SimpleGraph.sum_levelFinset_rpow_treeBusemann`, `SimpleGraph.sum_levelFinset_sphericalFun_dist`,
  `SimpleGraph.sum_levelFinset_imaginarySphericalFun_dist`,
  `SimpleGraph.integral_rpow_treeBusemann`, `SimpleGraph.sphericalFun_zero_dist_le`.
* `SimpleGraph.IsRadial`, `SimpleGraph.radialConv`, `SimpleGraph.herz_radial_conv_lp_le`,
  `SimpleGraph.norm_radialConv_le_herz`, `SimpleGraph.kunzeSteinConst`,
  `SimpleGraph.kunzeStein_radial_conv_sup_le`, `SimpleGraph.kunzeStein_radial_conv_le`.
* `SimpleGraph.expWeight`, `SimpleGraph.HasExpWeightSummable`,
  `SimpleGraph.HasSphericalWeightSummable`, `SimpleGraph.cylinderBusemannAvg`,
  `SimpleGraph.massFunction`, `SimpleGraph.altCritMassFunction`,
  `SimpleGraph.massFunction_eq_of_isRadial`, `SimpleGraph.abs_massFunction_sub_le_of_isRadial`,
  `SimpleGraph.massFunction_two_single_ne_altCritMassFunction`.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Finset ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
/-! ### 1. Imaginary Spherical Recurrence, Monotonicity, and Truncated Exponent $\delta_p$ -/
namespace ProbabilityTheory
private lemma q_pos_of_two_le {q : ℕ} (hq : 2 ≤ q) : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
private lemma one_le_q_of_one_le {q : ℕ} (hq : 1 ≤ q) : (1 : ℝ) ≤ q := by exact_mod_cast hq
/-- At distance $1$, $\varphi_{i\delta}(1) = (q^{1/2 + \delta} + q^{1/2 - \delta}) / (q + 1)$. -/
theorem imaginarySphericalFun_one {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) :
    imaginarySphericalFun q δ 1 = ((q : ℝ) ^ (1 / 2 + δ) + (q : ℝ) ^ (1 / 2 - δ)) / (q + 1) := by
  have hq0 := q_pos_of_two_le hq; have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  rw [imaginarySphericalFun_succ_eq_sum hq δ 0]
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_mul, range_zero, sum_empty, mul_zero,
    add_zero]
  have hq_pow : (q : ℝ) ^ (-(1 : ℝ) / 2) * (q : ℝ) = (q : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hq0.ne']; congr 1; ring
  rw [show (q : ℝ) ^ (-(1 : ℝ) / 2) * ((q : ℝ) / (q + 1) * ((q : ℝ) ^ δ + (q : ℝ) ^ (-δ))) =
      ((q : ℝ) ^ (-(1 : ℝ) / 2) * (q : ℝ)) * ((q : ℝ) ^ δ + (q : ℝ) ^ (-δ)) / (q + 1) by
        field_simp [hq1],
    hq_pow, mul_add, ← Real.rpow_add hq0, ← Real.rpow_add hq0, sub_eq_add_neg]
/-- Mean-operator eigenvalue recurrence for `imaginarySphericalFun` ($2 \le q$, $1 \le n$). -/
theorem imaginarySphericalFun_recurrence {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (q : ℝ) / (q + 1) * imaginarySphericalFun q δ (n + 1) +
      1 / ((q : ℝ) + 1) * imaginarySphericalFun q δ (n - 1) =
      imaginarySphericalFun q δ 1 * imaginarySphericalFun q δ n := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp only [imaginarySphericalFun_zero_param]
    rw [sphericalFun_one (by omega) 0]; exact sphericalFun_recurrence (by omega) 0 hn
  · have hq0 := q_pos_of_two_le hq; have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
    set A := Real.sqrt q * ((q : ℝ) ^ (1 / 2 + δ) - (q : ℝ) ^ (-(1 / 2) - δ)) /
      ((q + 1 : ℝ) * ((q : ℝ) ^ δ - (q : ℝ) ^ (-δ)))
    set B := Real.sqrt q * ((q : ℝ) ^ (1 / 2 - δ) - (q : ℝ) ^ (-(1 / 2) + δ)) /
      ((q + 1 : ℝ) * ((q : ℝ) ^ (-δ) - (q : ℝ) ^ δ))
    let r (s : ℝ) : ℝ := (q : ℝ) ^ (-1 / 2 + s)
    have hexp (m : ℕ) : imaginarySphericalFun q δ m = A * r δ ^ m + B * r (-δ) ^ m := by
      rw [imaginarySphericalFun_def, ite_eq_right hδ, mul_add]
      congr 1 <;> (dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le,
        mul_left_comm ((q : ℝ) ^ (-(m : ℝ) / 2)), ← Real.rpow_add hq0]; congr 2; ring)
    have hmode (s : ℝ) : (q : ℝ) / (q + 1) * r s ^ (n + 1) + 1 / ((q : ℝ) + 1) * r s ^ (n - 1) =
        (((q : ℝ) ^ (1 / 2 + s) + (q : ℝ) ^ (1 / 2 - s)) / (q + 1)) * r s ^ n := by
      have hrs : r s ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
      have hsub : r s ^ (n - 1) = r s ^ n * (r s)⁻¹ := by
        conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_inv_cancel_right₀ hrs]
      have h1 : (q : ℝ) * r s = (q : ℝ) ^ (1 / 2 + s) := by
        dsimp [r]; rw [mul_comm, ← Real.rpow_add_one hq0.ne']; congr 1; ring
      have h2 : (r s)⁻¹ = (q : ℝ) ^ (1 / 2 - s) := by
        dsimp [r]; rw [← Real.rpow_neg hq0.le]; congr 1; ring
      rw [pow_succ, hsub, ← h1, ← h2]; field_simp [hq1, hrs]
    have hm_pos := hmode δ; have hm_neg := hmode (-δ)
    simp only [sub_neg_eq_add, ← sub_eq_add_neg, add_comm ((q : ℝ) ^ (1 / 2 - δ))] at hm_neg
    rw [imaginarySphericalFun_one hq δ, hexp (n + 1), hexp (n - 1), hexp n]
    linear_combination A * hm_pos + B * hm_neg
private lemma rpow_add_rpow_neg_mono {q : ℕ} (hq : 1 ≤ q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (q : ℝ) ^ a + (q : ℝ) ^ (-a) ≤ (q : ℝ) ^ b + (q : ℝ) ^ (-b) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq1 := one_le_q_of_one_le hq
  have hprod := mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hq1 hab))
    (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith : -a - b ≤ 0)))
  have hexp1 : (q : ℝ) ^ b * (q : ℝ) ^ (-a - b) = (q : ℝ) ^ (-a) := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  have hexp2 : (q : ℝ) ^ a * (q : ℝ) ^ (-a - b) = (q : ℝ) ^ (-b) := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  nlinarith
/-- Monotonicity of `imaginarySphericalFun q δ n` in $|\delta|$ for $2 \le q$. -/
theorem imaginarySphericalFun_mono_abs {q : ℕ} (hq : 2 ≤ q) {δ₁ δ₂ : ℝ} (hδ : |δ₁| ≤ |δ₂|)
    (n : ℕ) : imaginarySphericalFun q δ₁ n ≤ imaginarySphericalFun q δ₂ n := by
  have hev (δ : ℝ) : imaginarySphericalFun q δ n = imaginarySphericalFun q |δ| n := by
    rcases abs_choice δ with h | h <;> simp [h]
  rw [hev δ₁, hev δ₂]; rcases n with _ | m
  · simp [imaginarySphericalFun_zero_dist hq]
  · rw [imaginarySphericalFun_succ_eq_sum hq |δ₁| m, imaginarySphericalFun_succ_eq_sum hq |δ₂| m]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.rpow_nonneg (q_pos_of_two_le hq).le _)
    · exact mul_le_mul_of_nonneg_left (rpow_add_rpow_neg_mono (by omega) (by positivity)
        (mul_le_mul_of_nonneg_left hδ (by positivity))) (by positivity)
    · refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg (sub_nonneg.mpr (one_le_q_of_one_le (by omega))) (by positivity))
      let c (j : ℕ) : ℝ := ((m - 1 : ℤ) : ℝ) - 2 * (j : ℝ)
      have hsym (u : ℝ) : 2 * ∑ j ∈ range m, (q : ℝ) ^ (c j * u) =
          ∑ j ∈ range m, ((q : ℝ) ^ (|c j| * u) + (q : ℝ) ^ (-(|c j| * u))) := by
        have hrev := sum_range_reflect (fun j : ℕ ↦ (q : ℝ) ^ (c j * u)) m
        have hps := sum_congr (s₁ := range m) rfl fun j hj ↦ (show
            (q : ℝ) ^ (c j * u) + (q : ℝ) ^ (c (m - 1 - j) * u) =
              (q : ℝ) ^ (|c j| * u) + (q : ℝ) ^ (-(|c j| * u)) by
          have := mem_range.mp hj
          rw [show c (m - 1 - j) = -c j by
            dsimp [c]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
            push_cast; ring, neg_mul]
          rcases abs_choice (c j) with h | h <;> simp [h, neg_mul, add_comm])
        rw [sum_add_distrib] at hps; linarith [hps, hrev]
      have hle2 := sum_le_sum fun j (_ : j ∈ range m) ↦ rpow_add_rpow_neg_mono (q := q) (by omega)
        (by positivity) (mul_le_mul_of_nonneg_left hδ (abs_nonneg (c j)))
      linarith [hsym |δ₁|, hsym |δ₂|]
/-- Uniform upper bound $\varphi_{i\delta}(n) \le 1$ whenever $2 \le q$ and $|\delta| \le 1 / 2$. -/
theorem imaginarySphericalFun_le_one {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ : |δ| ≤ 1 / 2) (n : ℕ) :
    imaginarySphericalFun q δ n ≤ 1 :=
  (imaginarySphericalFun_mono_abs hq (by simpa [abs_of_pos] using hδ) n).trans_eq
    (imaginarySphericalFun_half hq n)
/-- Antitonicity of the ground spherical function $n \mapsto \varphi_0(n)$ for $1 \le q$. -/
theorem antitone_sphericalFun_zero {q : ℕ} (hq : 1 ≤ q) : Antitone (sphericalFun q 0) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hqm1 : (0 : ℝ) ≤ (q : ℝ) - 1 := sub_nonneg.mpr (one_le_q_of_one_le hq)
  rw [sphericalFun_zero_param, sphericalFun_zero_param,
    show -((n + 1 : ℕ) : ℝ) / 2 = -(n : ℝ) / 2 + -(1 / 2 : ℝ) by push_cast; ring,
    Real.rpow_add hq0, Real.rpow_neg hq0.le, ← Real.sqrt_eq_rpow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (Real.sqrt_pos.mpr hq0)).mpr ?_)
    (Real.rpow_nonneg hq0.le _)
  have h2sq : 2 * Real.sqrt q ≤ (q : ℝ) + 1 := by
    linarith [sq_nonneg (Real.sqrt q - 1), Real.sq_sqrt hq0.le]
  have hbase : 2 * (q : ℝ) ≤ Real.sqrt q * ((q : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left h2sq (Real.sqrt_nonneg q)
    nlinarith [Real.mul_self_sqrt hq0.le]
  have hstep := le_mul_of_one_le_left (mul_nonneg hqm1 (Nat.cast_nonneg n))
    (Real.one_le_sqrt.mpr (one_le_q_of_one_le hq))
  have hcomb : ((q : ℝ) + 1) + ((q : ℝ) - 1) * ((n + 1 : ℕ) : ℝ) ≤
      Real.sqrt q * (((q : ℝ) + 1) + ((q : ℝ) - 1) * (n : ℝ)) := by push_cast; linarith
  have hdiv := div_le_div_of_nonneg_right hcomb hq1.le
  rwa [show (((q : ℝ) + 1) + ((q : ℝ) - 1) * ((n + 1 : ℕ) : ℝ)) / ((q : ℝ) + 1) =
        1 + ((q : ℝ) - 1) / (q + 1) * ((n + 1 : ℕ) : ℝ) by field_simp [hq1.ne'],
      show (Real.sqrt q * (((q : ℝ) + 1) + ((q : ℝ) - 1) * (n : ℝ))) / ((q : ℝ) + 1) =
        Real.sqrt q * (1 + ((q : ℝ) - 1) / (q + 1) * (n : ℝ)) by field_simp [hq1.ne']] at hdiv
theorem sphericalFun_zero_le_one {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : sphericalFun q 0 n ≤ 1 :=
  (antitone_sphericalFun_zero hq (Nat.zero_le n)).trans_eq (sphericalFun_zero_dist q 0)
theorem sphericalFun_zero_pos {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : 0 < sphericalFun q 0 n := by
  rw [sphericalFun_zero_param]
  exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg
      (div_nonneg (sub_nonneg.mpr (one_le_q_of_one_le hq)) (by positivity)) (Nat.cast_nonneg n)))
/-- The truncated spherical exponent $\delta_p = \max(1 / p - 1 / 2, 0)$ (`\label{eq:deltap}`). -/
def treeDeltaExponent (p : ℝ≥0∞) : ℝ := if p < 2 then 1 / p.toReal - 1 / 2 else 0
theorem treeDeltaExponent_def (p : ℝ≥0∞) :
    treeDeltaExponent p = if p < 2 then 1 / p.toReal - 1 / 2 else 0 := rfl
@[simp, grind =] theorem treeDeltaExponent_one : treeDeltaExponent 1 = 1 / 2 := by
  rw [treeDeltaExponent_def, ite_eq_left (by norm_num)]; norm_num
@[simp, grind =] theorem treeDeltaExponent_two : treeDeltaExponent 2 = 0 :=
  ite_eq_right (lt_irrefl _)
@[simp, grind =] theorem treeDeltaExponent_top : treeDeltaExponent ∞ = 0 :=
  ite_eq_right (not_lt_of_ge le_top)
theorem treeDeltaExponent_of_two_le {p : ℝ≥0∞} (hp : 2 ≤ p) : treeDeltaExponent p = 0 :=
  ite_eq_right (not_lt_of_ge hp)
theorem treeDeltaExponent_eq_neg_sphericalExponent {p : ℝ≥0∞} (hp : p ≤ 2) :
    treeDeltaExponent p = -sphericalExponent p.toReal := by
  rcases hp.lt_or_eq with hlt | rfl
  · rw [treeDeltaExponent_def, ite_eq_left hlt, sphericalExponent_def]; ring
  · simp
/-- For $1 \le p \le \infty$, `0 ≤ treeDeltaExponent p` and `treeDeltaExponent p ≤ 1 / 2`. -/
theorem treeDeltaExponent_mem_Icc {p : ℝ≥0∞} (hp : 1 ≤ p) :
    0 ≤ treeDeltaExponent p ∧ treeDeltaExponent p ≤ 1 / 2 := by
  rw [treeDeltaExponent_def]; split_ifs with hlt
  · have hp_top := ne_top_of_lt hlt
    have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
    have hp2 : p.toReal < 2 := by
      simpa using (ENNReal.toReal_lt_toReal hp_top ENNReal.ofNat_ne_top).mpr hlt
    exact ⟨by linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < p.toReal) hp2.le],
      by linarith [div_le_one_of_le₀ hp1 (by positivity : (0 : ℝ) ≤ p.toReal)]⟩
  · exact ⟨le_rfl, by norm_num⟩
theorem abs_treeDeltaExponent_le_half {p : ℝ≥0∞} (hp : 1 ≤ p) : |treeDeltaExponent p| ≤ 1 / 2 := by
  obtain ⟨h0, h1⟩ := treeDeltaExponent_mem_Icc hp; rwa [abs_of_nonneg h0]
theorem treeDeltaExponent_antitoneOn {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hle : p₁ ≤ p₂) :
    treeDeltaExponent p₂ ≤ treeDeltaExponent p₁ := by
  by_cases h2 : p₂ < 2
  · have h1 := hle.trans_lt h2
    have hp₁_pos : 0 < p₁.toReal := by
      linarith [show 1 ≤ p₁.toReal by simpa using ENNReal.toReal_mono (ne_top_of_lt h1) hp₁]
    rw [treeDeltaExponent_def, treeDeltaExponent_def, ite_eq_left h2, ite_eq_left h1]
    linarith [one_div_le_one_div_of_le hp₁_pos (ENNReal.toReal_mono (ne_top_of_lt h2) hle)]
  · rw [treeDeltaExponent_of_two_le (le_of_not_gt h2)]; exact (treeDeltaExponent_mem_Icc hp₁).1
end ProbabilityTheory
/-! ### 2. Sphere-Average Eigenfunction Identities and Boundary Integral Representation -/
namespace SimpleGraph
section LocallyFiniteEigenfunctions
variable {V : Type*} (T : SimpleGraph V) [∀ v, Fintype (T.neighborSet v)]
private lemma card_levelFinset_pos {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (n : ℕ) :
    (0 : ℝ) < (hTree.levelFinset o n).card := by
  rw [card_treeSphere T hTree hReg o n]; split_ifs <;> positivity
private lemma sum_levelFinset_const_of_eq (hTree : T.IsTree) (x : V) (n : ℕ) {g : V → ℝ} {c : ℝ}
    (h : ∀ y, T.dist x y = n → g y = c) :
    ∑ y ∈ hTree.levelFinset x n, g y = ((hTree.levelFinset x n).card : ℝ) * c := by
  rw [sum_congr rfl fun y hy ↦ h y (hTree.mem_levelFinset_iff.mp hy), sum_const, nsmul_eq_mul]
private lemma card_children_root {d : ℕ} (hTree : T.IsTree) (hReg : T.IsRegularOfDegree d) (x : V) :
    (hTree.childrenFinset x x).card = d := by
  rw [show hTree.childrenFinset x x = T.neighborFinset x by
    ext; simp [hTree.mem_childrenFinset_iff, hTree.isChild_def],
    T.card_neighborFinset_eq_degree, hReg x]
private lemma neighborFinset_eq_insert_treeParent [DecidableEq V] (hTree : T.IsTree) {x y : V}
    (hy : y ≠ x) : T.neighborFinset y = insert (hTree.treeParent x y) (hTree.childrenFinset x y) ∧
      hTree.treeParent x y ∉ hTree.childrenFinset x y := by
  have hpar_not : hTree.treeParent x y ∉ hTree.childrenFinset x y := fun hc ↦
    (hTree.isChild_treeParent hy).ne <| hTree.isAncestor_antisymm
      (hTree.isChild_treeParent hy).isAncestor (hTree.mem_childrenFinset_iff.mp hc).isAncestor
  refine ⟨?_, hpar_not⟩
  ext w; simp only [mem_neighborFinset, mem_insert, hTree.mem_childrenFinset_iff]
  exact ⟨fun hadj ↦ ((hTree.adj_iff_isChild_or_isChild (o := x)).mp hadj).elim Or.inr
    fun hp ↦ Or.inl (hTree.isAncestor_treeParent_of_isChild hp).symm,
    fun h ↦ h.elim (fun h' ↦ h' ▸ (hTree.adj_treeParent hy).symm) IsTree.IsChild.adj⟩
private lemma card_children_ne_root {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) {x u : V} (hu : u ≠ x) :
    (hTree.childrenFinset x u).card = q := by
  classical
  obtain ⟨hunion, hpar_not⟩ := neighborFinset_eq_insert_treeParent T hTree hu
  have hdeg := (T.card_neighborFinset_eq_degree u).trans (hReg u)
  rw [hunion, card_insert_of_notMem hpar_not] at hdeg; omega
private lemma sum_levelFinset_sum_neighborFinset {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (x : V) (F : V → ℝ) (m : ℕ) :
    ∑ y ∈ hTree.levelFinset x (m + 1), ∑ w ∈ T.neighborFinset y, F w =
      (∑ w ∈ hTree.levelFinset x (m + 2), F w) +
        (if m = 0 then (q + 1 : ℝ) else q) * ∑ u ∈ hTree.levelFinset x m, F u := by
  classical
  have hdisj (n : ℕ) : (hTree.levelFinset x n : Set V).PairwiseDisjoint
      (hTree.childrenFinset x) := fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
    hne <| (hTree.mem_childrenFinset_iff.mp hw₁).unique_parent (hTree.mem_childrenFinset_iff.mp hw₂)
  have hsplit : ∀ y ∈ hTree.levelFinset x (m + 1), ∑ w ∈ T.neighborFinset y, F w =
      F (hTree.treeParent x y) + ∑ w ∈ hTree.childrenFinset x y, F w := fun y hy ↦ by
    obtain ⟨hunion, hpar_not⟩ := neighborFinset_eq_insert_treeParent T hTree fun (h : y = x) ↦ by
      have hd := hTree.mem_levelFinset_iff.mp hy; rw [h, dist_self] at hd; omega
    rw [hunion, sum_insert hpar_not]
  rw [sum_congr rfl hsplit, sum_add_distrib, add_comm]; congr 1
  · rw [hTree.levelFinset_succ_eq_biUnion_childrenFinset x (m + 1), sum_biUnion (hdisj (m + 1))]
  · rw [hTree.levelFinset_succ_eq_biUnion_childrenFinset x m, sum_biUnion (hdisj m),
      sum_congr rfl fun u (_ : u ∈ hTree.levelFinset x m) ↦ (show
        ∑ y ∈ hTree.childrenFinset x u, F (hTree.treeParent x y) =
          ((hTree.childrenFinset x u).card : ℝ) * F u by
        rw [sum_congr rfl fun y hy ↦ by
            have hc := hTree.mem_childrenFinset_iff.mp hy
            rw [(hTree.isChild_treeParent hc.ne_root).unique_parent hc],
          sum_const, nsmul_eq_mul])]
    rcases m with _ | k
    · simp [hTree.levelFinset_zero, card_children_root T hTree hReg x]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, mul_sum]; refine sum_congr rfl fun u hu ↦ ?_
      rw [card_children_ne_root T hTree hReg fun (h : u = x) ↦ by
        have hd := hTree.mem_levelFinset_iff.mp hu; rw [h, dist_self] at hd; omega]
private lemma sum_levelFinset_eigen_aux {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) {F : V → ℝ} {Φ : ℕ → ℝ} {μ : ℝ}
    (hF : ∀ y, T.graphMeanOp F y = μ * F y) (hΦ0 : Φ 0 = 1) (hΦ1 : Φ 1 = μ)
    (hrec : ∀ m : ℕ, 1 ≤ m →
      (q : ℝ) / (q + 1) * Φ (m + 1) + 1 / ((q : ℝ) + 1) * Φ (m - 1) = μ * Φ m) (n : ℕ) :
    ∑ y ∈ hTree.levelFinset x n, F y = ((hTree.levelFinset o n).card : ℝ) * Φ n * F x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hsum_nb (y : V) : ∑ w ∈ T.neighborFinset y, F w = ((q : ℝ) + 1) * μ * F y := by
      have hm := congrArg (((q + 1 : ℕ) : ℝ) * ·) (hF y)
      rw [graphMeanOp_def, T.card_neighborFinset_eq_degree, hReg y, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul] at hm
      simpa [Nat.cast_add, Nat.cast_one, mul_assoc] using hm
    rcases n with _ | _ | m
    · simp [hTree.levelFinset_zero, hΦ0]
    · rw [show hTree.levelFinset x 1 = T.neighborFinset x by
        ext; simp [hTree.mem_levelFinset_iff, T.dist_eq_one_iff_adj],
        hsum_nb x, card_treeSphere T hTree hReg o 1, hΦ1]; simp [mul_assoc]
    · have hstep := sum_levelFinset_sum_neighborFinset T hTree hReg x F m
      rw [show ∑ y ∈ hTree.levelFinset x (m + 1), ∑ w ∈ T.neighborFinset y, F w =
            ((q : ℝ) + 1) * μ * ∑ y ∈ hTree.levelFinset x (m + 1), F y by
          rw [sum_congr rfl fun y _ ↦ hsum_nb y, ← mul_sum],
        ih (m + 1) (by omega), ih m (by omega)] at hstep
      have hc1 : (if m = 0 then (q + 1 : ℝ) else q) * ((hTree.levelFinset o m).card : ℝ) =
          ((hTree.levelFinset o (m + 1)).card : ℝ) := by
        rcases m with _ | k
        · simp [card_treeSphere T hTree hReg o]
        · simp [card_treeSphere T hTree hReg o, pow_succ]; ring
      have hc2 : ((hTree.levelFinset o (m + 2)).card : ℝ) =
          (q : ℝ) * ((hTree.levelFinset o (m + 1)).card : ℝ) := by
        cases m <;> (simp [card_treeSphere T hTree hReg o, pow_succ]; ring)
      have hr' : (q : ℝ) * Φ (m + 2) + Φ m = ((q : ℝ) + 1) * μ * Φ (m + 1) := by
        have hr := hrec (m + 1) (by omega); rw [Nat.add_sub_cancel] at hr
        field_simp [show (q : ℝ) + 1 ≠ 0 by positivity] at hr; linarith
      rw [← mul_assoc _ (((hTree.levelFinset o m).card : ℝ) * Φ m),
        ← mul_assoc _ ((hTree.levelFinset o m).card : ℝ), hc1] at hstep; rw [hc2]
      linear_combination -hstep + ((hTree.levelFinset o (m + 1)).card : ℝ) * F x * hr'.symm
/-- Exact neighbor sum of $y \mapsto q^{\alpha h_\omega(y)}$ on a $(q + 1)$-regular tree. -/
theorem sum_neighborFinset_rpow_treeBusemann {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) (ω : T.TreeBoundary) (α : ℝ) :
    ∑ y ∈ T.neighborFinset x, (q : ℝ) ^ (α * (T.treeBusemann o ω y : ℝ)) =
      ((q : ℝ) ^ α + (q : ℝ) ^ (1 - α)) * (q : ℝ) ^ (α * (T.treeBusemann o ω x : ℝ)) := by
  classical
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  let sPlus := (T.neighborFinset x).filter fun y ↦ T.treeBusemann o ω y = T.treeBusemann o ω x + 1
  let sMinus := (T.neighborFinset x).filter fun y ↦ T.treeBusemann o ω y = T.treeBusemann o ω x - 1
  obtain ⟨hcPlus, hcMinus⟩ := T.card_filter_neighborFinset_treeBusemann_eq_add_one hTree hReg o x ω
  have hunion : T.neighborFinset x = sPlus ∪ sMinus := by
    ext y; simp only [sPlus, sMinus, mem_union, mem_filter, mem_neighborFinset]
    exact ⟨fun hadj ↦ (T.treeBusemann_adj_eq hTree o ω hadj).elim
      (fun h ↦ Or.inl ⟨hadj, h.2⟩) (fun h ↦ Or.inr ⟨hadj, h.2⟩), fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint sPlus sMinus := Finset.disjoint_left.mpr fun _ hp hm ↦ by
    have := (mem_filter.mp hp).2; have := (mem_filter.mp hm).2; omega
  rw [hunion, sum_union hdisj,
    show ∑ y ∈ sPlus, (q : ℝ) ^ (α * (T.treeBusemann o ω y : ℝ)) =
      (q : ℝ) ^ (α * ((T.treeBusemann o ω x : ℝ) + 1)) by
      rw [sum_congr rfl fun y hy ↦ by rw [(mem_filter.mp hy).2], sum_const, hcPlus, one_smul]
      push_cast; rfl,
    show ∑ y ∈ sMinus, (q : ℝ) ^ (α * (T.treeBusemann o ω y : ℝ)) =
      (q : ℝ) * (q : ℝ) ^ (α * ((T.treeBusemann o ω x : ℝ) - 1)) by
      rw [sum_congr rfl fun y hy ↦ by rw [(mem_filter.mp hy).2], sum_const, hcMinus, nsmul_eq_mul]
      push_cast; rfl,
    mul_add, mul_one, Real.rpow_add hq0, mul_sub, mul_one, Real.rpow_sub hq0, mul_div_left_comm,
    show (q : ℝ) / (q : ℝ) ^ α = (q : ℝ) ^ (1 - α) by
      rw [div_eq_mul_inv, ← Real.rpow_neg hq0.le, mul_comm, ← Real.rpow_add_one hq0.ne',
        sub_eq_neg_add]]
  ring
/-- The Busemann exponential $y \mapsto q^{\alpha h_\omega(y)}$ is a `graphMeanOp` eigenfunction
with eigenvalue $\varphi_{i(1/2 - \alpha)}(1)$ for $2 \le q$. -/
theorem graphMeanOp_rpow_treeBusemann {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) (ω : T.TreeBoundary) (α : ℝ) :
    T.graphMeanOp (fun y ↦ (q : ℝ) ^ (α * (T.treeBusemann o ω y : ℝ))) x =
      imaginarySphericalFun q (1 / 2 - α) 1 * (q : ℝ) ^ (α * (T.treeBusemann o ω x : ℝ)) := by
  rw [graphMeanOp_def, T.card_neighborFinset_eq_degree, hReg x,
    T.sum_neighborFinset_rpow_treeBusemann (by omega) hTree hReg o x ω α,
    imaginarySphericalFun_one hq (1 / 2 - α),
    show (1 : ℝ) / 2 + (1 / 2 - α) = 1 - α by ring, show (1 : ℝ) / 2 - (1 / 2 - α) = α by ring]
  push_cast; field_simp [show (q : ℝ) + 1 ≠ 0 by positivity]; ring
/-- Sphere-average eigenfunction identity for Busemann exponentials ($2 \le q$). -/
theorem sum_levelFinset_rpow_treeBusemann {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) (ω : T.TreeBoundary) (α : ℝ) (n : ℕ) :
    ∑ y ∈ hTree.levelFinset x n, (q : ℝ) ^ (α * (T.treeBusemann o ω y : ℝ)) =
      ((hTree.levelFinset o n).card : ℝ) * imaginarySphericalFun q (1 / 2 - α) n *
        (q : ℝ) ^ (α * (T.treeBusemann o ω x : ℝ)) :=
  sum_levelFinset_eigen_aux T hTree hReg o x
    (fun y ↦ T.graphMeanOp_rpow_treeBusemann hq hTree hReg o y ω α)
    (imaginarySphericalFun_zero_dist hq _) rfl (fun _ hm ↦ imaginarySphericalFun_recurrence hq _ hm)
    n
private lemma sum_neighborFinset_comp_dist {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (z x : V) (Φ : ℕ → ℝ) :
    T.graphMeanOp (fun y ↦ Φ (T.dist z y)) x = if T.dist z x = 0 then Φ 1
      else (q : ℝ) / (q + 1) * Φ (T.dist z x + 1) + 1 / ((q : ℝ) + 1) * Φ (T.dist z x - 1) := by
  classical
  have hqp1 : (q : ℝ) + 1 ≠ 0 := by positivity
  rw [graphMeanOp_def, T.card_neighborFinset_eq_degree, hReg x]
  by_cases hzx0 : T.dist z x = 0
  · obtain rfl := hTree.connected.dist_eq_zero_iff.mp hzx0; simp only [dist_self, ↓reduceIte]
    rw [sum_congr rfl fun y hy ↦ by
        rw [T.dist_eq_one_iff_adj.mpr ((T.mem_neighborFinset z y).mp hy)],
      sum_const, T.card_neighborFinset_eq_degree, hReg z, nsmul_eq_mul]
    push_cast; field_simp [hqp1]
  · simp only [hzx0, ↓reduceIte]
    have hxz : x ≠ z := fun h ↦ hzx0 (by rw [h, dist_self])
    obtain ⟨hunion, hpar_not⟩ := neighborFinset_eq_insert_treeParent T hTree hxz
    rw [hunion, sum_insert hpar_not, show T.dist z (hTree.treeParent z x) = T.dist z x - 1 by
        have := (hTree.isChild_iff_adj_and_dist_eq.mp (hTree.isChild_treeParent hxz)).2; omega,
      sum_congr rfl fun w hw ↦ by
        rw [(hTree.isChild_iff_adj_and_dist_eq.mp (hTree.mem_childrenFinset_iff.mp hw)).2],
      sum_const, card_children_ne_root T hTree hReg hxz, nsmul_eq_mul]
    push_cast; field_simp [hqp1]; ring
/-- Sphere-average product identity for real spherical functions ($1 \le q$). -/
theorem sum_levelFinset_sphericalFun_dist {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o z x : V) (lam : ℝ) (n : ℕ) :
    ∑ y ∈ hTree.levelFinset x n, sphericalFun q lam (T.dist z y) =
      ((hTree.levelFinset o n).card : ℝ) * sphericalFun q lam n *
        sphericalFun q lam (T.dist z x) :=
  sum_levelFinset_eigen_aux T hTree hReg o x (T.graphMeanOp_sphericalFun_dist hq hTree hReg z lam)
    (sphericalFun_zero_dist q lam) (sphericalFun_one hq lam)
    (fun _ hm ↦ sphericalFun_recurrence hq lam hm) n
/-- Any translated imaginary spherical function $y \mapsto \varphi_{i\delta}(d(z, y))$ is an
eigenfunction of `graphMeanOp` with eigenvalue $\varphi_{i\delta}(1)$ ($2 \le q$). -/
theorem graphMeanOp_imaginarySphericalFun_dist {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (z : V) (δ : ℝ) (x : V) :
    T.graphMeanOp (fun y ↦ imaginarySphericalFun q δ (T.dist z y)) x =
      imaginarySphericalFun q δ 1 * imaginarySphericalFun q δ (T.dist z x) := by
  rw [sum_neighborFinset_comp_dist T hTree hReg z x (imaginarySphericalFun q δ)]; split_ifs with h0
  · rw [h0, imaginarySphericalFun_zero_dist hq, mul_one]
  · exact imaginarySphericalFun_recurrence hq δ (Nat.one_le_iff_ne_zero.mpr h0)
/-- Sphere-average product identity for imaginary spherical functions ($2 \le q$). -/
theorem sum_levelFinset_imaginarySphericalFun_dist {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o z x : V) (δ : ℝ) (n : ℕ) :
    ∑ y ∈ hTree.levelFinset x n, imaginarySphericalFun q δ (T.dist z y) =
      ((hTree.levelFinset o n).card : ℝ) * imaginarySphericalFun q δ n *
        imaginarySphericalFun q δ (T.dist z x) :=
  sum_levelFinset_eigen_aux T hTree hReg o x
    (T.graphMeanOp_imaginarySphericalFun_dist hq hTree hReg z δ)
    (imaginarySphericalFun_zero_dist hq δ) rfl (fun _ hm ↦ imaginarySphericalFun_recurrence hq δ hm)
    n
/-- Harmonic-measure Poisson integral representation of imaginary spherical functions
(`\label{eq:integralrepspherical}`, $2 \le q$). -/
theorem integral_rpow_treeBusemann {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) (α : ℝ) :
    ∫ ω, (q : ℝ) ^ (α * (T.treeBusemann o ω x : ℝ)) ∂(T.harmonicMeasure o) =
      imaginarySphericalFun q (1 / 2 - α) (T.dist o x) := by
  let hprob := T.isProbabilityMeasure_harmonicMeasure (by omega) hTree hReg o
  let n := T.dist o x; let F : ℤ → ℝ := fun k ↦ (q : ℝ) ^ (α * (k : ℝ))
  have hsum_int :
      ∑ y ∈ hTree.levelFinset o n, ∫ ω, F (T.treeBusemann o ω y) ∂(T.harmonicMeasure o) =
        ((hTree.levelFinset o n).card : ℝ) * imaginarySphericalFun q (1 / 2 - α) n := by
    rw [← integral_finsetSum _ fun y _ ↦ T.integrable_comp_treeBusemann (by omega) hTree hReg o y F]
    have hpt (ω : T.TreeBoundary) : ∑ y ∈ hTree.levelFinset o n, F (T.treeBusemann o ω y) =
        ((hTree.levelFinset o n).card : ℝ) * imaginarySphericalFun q (1 / 2 - α) n := by
      simpa [F, T.treeBusemann_self] using
        T.sum_levelFinset_rpow_treeBusemann hq hTree hReg o o ω α n
    simp_rw [hpt]; simp
  rw [sum_levelFinset_const_of_eq T hTree o n
    (c := ∫ ω, F (T.treeBusemann o ω x) ∂(T.harmonicMeasure o)) fun y hy ↦ by
      rw [T.integral_treeBusemann_level_sum (by omega) hTree hReg o y F,
        T.integral_treeBusemann_level_sum (by omega) hTree hReg o x F, hy]] at hsum_int
  exact mul_left_cancel₀ (card_levelFinset_pos T (by omega) hTree hReg o n).ne' hsum_int
end LocallyFiniteEigenfunctions

/-- Translation bound for the ground spherical function (`\label{eq:phi_quot_bdd}`): on any
connected graph `T` and $1 \le q$, $\varphi_0(d(x, y)) \le q^{d(o, y) / 2} \varphi_0(d(o, x))$. -/
theorem sphericalFun_zero_dist_le {V : Type*} (T : SimpleGraph V) {q : ℕ} (hq : 1 ≤ q)
    (hConn : T.Connected) (o x y : V) :
    sphericalFun q 0 (T.dist x y) ≤
      (q : ℝ) ^ ((T.dist o y : ℝ) / 2) * sphericalFun q 0 (T.dist o x) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqm1 : (0 : ℝ) ≤ (q : ℝ) - 1 := sub_nonneg.mpr hq1
  set a := T.dist o x; set b := T.dist o y; set m := T.dist x y
  have htri : a ≤ m + b := by
    have ht := hConn.dist_triangle (u := o) (v := y) (w := x)
    rw [T.dist_comm (u := y) (v := x)] at ht; dsimp [a, b, m]; omega
  by_cases hab : a ≤ b
  · refine (sphericalFun_zero_le_one hq m).trans ?_
    rw [sphericalFun_zero_param, ← mul_assoc, ← Real.rpow_add hq0]
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hq1 (by linarith [show (a : ℝ) ≤ b by exact_mod_cast hab]))
      (le_add_of_nonneg_right (mul_nonneg (div_nonneg hqm1 (by positivity)) (Nat.cast_nonneg a)))
  · refine (antitone_sphericalFun_zero hq (show a - b ≤ m by omega)).trans ?_
    rw [sphericalFun_zero_param, sphericalFun_zero_param, ← mul_assoc, ← Real.rpow_add hq0,
      Nat.cast_sub (by omega), show -((a : ℝ) - (b : ℝ)) / 2 = (b : ℝ) / 2 + -(a : ℝ) / 2 by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (by linarith [Nat.cast_nonneg (α := ℝ) b]) (div_nonneg hqm1 (by positivity))) 1)
      (Real.rpow_nonneg hq0.le _)
/-! ### 3. Radial Functions, Sphere Decomposition, and Radial Convolution -/
section RadialDefs
variable {V : Type*} (T : SimpleGraph V)
/-- A function `f : V → α` on `T` is radial around `o : V` if `f x` depends only on `T.dist o x`. -/
def IsRadial {α : Type*} (o : V) (f : V → α) : Prop :=
  ∀ ⦃x y : V⦄, T.dist o x = T.dist o y → f x = f y
theorem isRadial_def {α : Type*} (o : V) (f : V → α) :
    T.IsRadial o f ↔ ∀ ⦃x y : V⦄, T.dist o x = T.dist o y → f x = f y := Iff.rfl
@[simp] theorem isRadial_const {α} (o : V) (c : α) : T.IsRadial o (fun _ ↦ c) := fun _ _ _ ↦ rfl
@[simp] theorem isRadial_zero {α} [Zero α] (o : V) : T.IsRadial o (0 : V → α) := fun _ _ _ ↦ rfl
theorem isRadial_comp_dist {α} (o : V) (k : ℕ → α) : T.IsRadial o (fun x ↦ k (T.dist o x)) :=
  fun _ _ hd ↦ congrArg k hd
/-- Canonical radial profile on `ℕ` of `f : V → ℝ` around `o : V`. -/
def radialProfile (o : V) (f : V → ℝ) (n : ℕ) : ℝ :=
  @dite _ (∃ y : V, T.Reachable o y ∧ T.dist o y = n) (Classical.propDecidable _)
    (fun h ↦ f (Classical.choose h)) (fun _ ↦ 0)
theorem radialProfile_def (o : V) (f : V → ℝ) (n : ℕ) :
    T.radialProfile o f n = @dite _ (∃ y : V, T.Reachable o y ∧ T.dist o y = n)
      (Classical.propDecidable _) (fun h ↦ f (Classical.choose h)) (fun _ ↦ 0) := rfl
@[simp, grind =] theorem radialProfile_zero_dist (o : V) (f : V → ℝ) :
    T.radialProfile o f 0 = f o := by
  have hex : ∃ y : V, T.Reachable o y ∧ T.dist o y = 0 := ⟨o, Reachable.refl o, T.dist_self⟩
  simp only [radialProfile_def, hex, ↓reduceDIte]; obtain ⟨hr, hd⟩ := Classical.choose_spec hex
  by_contra hne; exact (hr.pos_dist_of_ne (fun h ↦ hne (congrArg f h.symm))).ne' hd
/-- Convolution of `f : V → ℝ` with a radial profile `k : ℕ → ℝ` (`\label{convradial}`). -/
def radialConv (f : V → ℝ) (k : ℕ → ℝ) (x : V) : ℝ := ∑' y : V, f y * k (T.dist x y)
theorem radialConv_def (f : V → ℝ) (k : ℕ → ℝ) (x : V) :
    T.radialConv f k x = ∑' y : V, f y * k (T.dist x y) := rfl
@[simp, grind =] theorem radialConv_zero_left (k : ℕ → ℝ) : T.radialConv 0 k = 0 := by
  ext; simp [radialConv_def]
@[simp, grind =] theorem radialConv_zero_right (f : V → ℝ) : T.radialConv f 0 = 0 := by
  ext; simp [radialConv_def]
end RadialDefs
section RadialAlgebra
variable {V : Type*} {T : SimpleGraph V} {o : V}
theorem IsRadial.abs {f : V → ℝ} (hf : T.IsRadial o f) : T.IsRadial o (fun x ↦ |f x|) :=
  fun _ _ hd ↦ congrArg _ (hf hd)
theorem IsRadial.radialProfile_dist {f : V → ℝ} (hf : T.IsRadial o f) {x : V}
    (hr : T.Reachable o x) : T.radialProfile o f (T.dist o x) = f x := by
  have hex : ∃ y : V, T.Reachable o y ∧ T.dist o y = T.dist o x := ⟨x, hr, rfl⟩
  simp only [radialProfile_def, hex, ↓reduceDIte]; exact hf (Classical.choose_spec hex).2
end RadialAlgebra
section RadialLocallyFinite
variable {V : Type*} (T : SimpleGraph V) [∀ v, Fintype (T.neighborSet v)]
theorem radialProfile_comp_dist {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (k : ℕ → ℝ) (n : ℕ) :
    T.radialProfile o (fun x ↦ k (T.dist o x)) n = k n := by
  obtain ⟨y, hy⟩ := card_pos.mp (by exact_mod_cast card_levelFinset_pos T hq hTree hReg o n)
  have hex : ∃ z : V, T.Reachable o z ∧ T.dist o z = n :=
    ⟨y, hTree.connected o y, hTree.mem_levelFinset_iff.mp hy⟩
  simp only [radialProfile_def, hex, ↓reduceDIte, (Classical.choose_spec hex).2]
private def sigmaLevelEquiv (hTree : T.IsTree) (x : V) : (Σ n : ℕ, ↥(hTree.levelFinset x n)) ≃ V :=
  ⟨fun p ↦ p.2.1, fun y ↦ ⟨T.dist x y, y, hTree.mem_levelFinset_iff.mpr rfl⟩,
    fun ⟨_, _, hy⟩ ↦ Sigma.subtype_ext (hTree.mem_levelFinset_iff.mp hy) rfl, fun _ ↦ rfl⟩
/-- Sphere-partition summability criterion for nonnegative functions on a locally finite tree. -/
theorem summable_iff_summable_sum_levelFinset_of_nonneg (hTree : T.IsTree) (x : V) {g : V → ℝ}
    (hg : ∀ y, 0 ≤ g y) : Summable g ↔ Summable fun n : ℕ ↦ ∑ y ∈ hTree.levelFinset x n, g y := by
  rw [← (sigmaLevelEquiv T hTree x).summable_iff, Function.comp_def,
    summable_sigma_of_nonneg (f := fun p ↦ g (sigmaLevelEquiv T hTree x p)) fun _ ↦ hg _]
  exact ⟨fun ⟨_, h⟩ ↦ h.congr fun n ↦ Finset.tsum_subtype (hTree.levelFinset x n) g,
    fun h ↦ ⟨fun _ ↦ (hasSum_fintype _).summable,
      h.congr fun n ↦ (Finset.tsum_subtype (hTree.levelFinset x n) g).symm⟩⟩
/-- Sphere-partition `tsum` decomposition on a locally finite tree. -/
theorem tsum_eq_tsum_sum_levelFinset (hTree : T.IsTree) (x : V) {g : V → ℝ} (hg : Summable g) :
    ∑' y : V, g y = ∑' n : ℕ, ∑ y ∈ hTree.levelFinset x n, g y := by
  have hcomp : Summable fun c ↦ g (sigmaLevelEquiv T hTree x c) :=
    hg.comp_injective (sigmaLevelEquiv T hTree x).injective
  rw [← (sigmaLevelEquiv T hTree x).tsum_eq, hcomp.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  exact tsum_congr fun n ↦ Finset.tsum_subtype (hTree.levelFinset x n) g
private lemma summable_and_tsum_of_isRadial_kernel (hTree : T.IsTree) (o : V) {K : V → ℝ}
    {Φ : ℕ → ℝ} (hK : ∀ y, 0 ≤ K y) (hΦ : ∀ n, 0 ≤ Φ n)
    (hsphere : ∀ n, ∑ y ∈ hTree.levelFinset o n, K y = ((hTree.levelFinset o n).card : ℝ) * Φ n)
    {f : V → ℝ} (hf_rad : T.IsRadial o f) (hf_sum : Summable fun y : V ↦ |f y| * Φ (T.dist o y)) :
    (Summable fun y : V ↦ |f y * K y|) ∧
      (∑' y : V, f y * K y) = ∑' y : V, f y * Φ (T.dist o y) := by
  have hsphere_mul {g : V → ℝ} (hg : T.IsRadial o g) (n : ℕ) :
      ∑ y ∈ hTree.levelFinset o n, g y * K y =
        ∑ y ∈ hTree.levelFinset o n, g y * Φ (T.dist o y) := by
    have hg_eq (y : V) (hd : T.dist o y = n) : g y = T.radialProfile o g n :=
      hd ▸ (hg.radialProfile_dist (hTree.connected o y)).symm
    rw [sum_congr rfl fun y hy ↦ by rw [hg_eq y (hTree.mem_levelFinset_iff.mp hy)], ← mul_sum,
      hsphere n, sum_levelFinset_const_of_eq T hTree o n fun y hd ↦ by rw [hg_eq y hd, hd]]; ring
  have habs_sum : Summable fun y : V ↦ |f y| * K y :=
    (T.summable_iff_summable_sum_levelFinset_of_nonneg hTree o
      fun y ↦ mul_nonneg (abs_nonneg _) (hK y)).mpr <|
      ((T.summable_iff_summable_sum_levelFinset_of_nonneg hTree o
        fun _ ↦ mul_nonneg (abs_nonneg _) (hΦ _)).mp hf_sum).congr fun n ↦
          (hsphere_mul hf_rad.abs n).symm
  have hprod_abs : Summable fun y : V ↦ |f y * K y| :=
    habs_sum.congr fun y ↦ by rw [abs_mul, abs_of_nonneg (hK y)]
  have hPhi_abs : Summable fun y : V ↦ |f y * Φ (T.dist o y)| :=
    hf_sum.congr fun y ↦ by rw [abs_mul, abs_of_nonneg (hΦ _)]
  refine ⟨hprod_abs, ?_⟩
  rw [T.tsum_eq_tsum_sum_levelFinset hTree o hprod_abs.of_abs,
    T.tsum_eq_tsum_sum_levelFinset hTree o hPhi_abs.of_abs]
  exact tsum_congr (hsphere_mul hf_rad)
/-- Basepoint-independence of summability and `tsum` for radial kernels on a `d`-regular tree. -/
theorem summable_and_tsum_comp_dist_eq (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d)
    (o x : V) (k : ℕ → ℝ) :
    (Summable (fun y : V ↦ k (T.dist x y)) ↔ Summable (fun y : V ↦ k (T.dist o y))) ∧
      ∑' y : V, k (T.dist x y) = ∑' y : V, k (T.dist o y) := by
  obtain ⟨φ, hx, _⟩ := exists_iso_of_isTree_isRegularOfDegree_dist_eq hTree hReg
    (by simp : T.dist x x = T.dist o o)
  have heq : (fun z : V ↦ k (T.dist x (φ.symm z))) = fun z : V ↦ k (T.dist o z) := by
    ext z; congr 1; rw [← φ.dist_eq x (φ.symm z), hx, φ.apply_symm_apply]
  have hiff := (φ.symm.toEquiv.summable_iff (f := fun y : V ↦ k (T.dist x y))).symm
  exact ⟨by simpa only [Function.comp_def, RelIso.coe_fn_toEquiv, heq] using hiff,
    by rw [← φ.symm.toEquiv.tsum_eq]; simp only [RelIso.coe_fn_toEquiv, heq]⟩
/-- Radiality of `radialConv` on a `d`-regular tree when `f` is radial around `o`. -/
theorem isRadial_radialConv (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) {o : V}
    {f : V → ℝ} (hf : T.IsRadial o f) (k : ℕ → ℝ) : T.IsRadial o (T.radialConv f k) := by
  intro x₁ x₂ hdist
  obtain ⟨φ, ho, hx⟩ := exists_iso_of_isTree_isRegularOfDegree_dist_eq hTree hReg hdist
  rw [radialConv_def, radialConv_def]; conv_rhs => rw [← φ.toEquiv.tsum_eq]
  refine (tsum_congr fun z ↦ ?_).symm; rw [RelIso.coe_fn_toEquiv]; congr 1
  · exact hf (by nth_rw 1 [← ho]; exact φ.dist_eq o z)
  · congr 1; nth_rw 1 [← hx]; exact φ.dist_eq x₁ z
/-- Commutativity of radial convolution on a `d`-regular tree. -/
theorem radialConv_comm (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (o : V)
    (k₁ k₂ : ℕ → ℝ) (x : V) : (∑' y : V, k₁ (T.dist o y) * k₂ (T.dist x y)) =
      ∑' y : V, k₂ (T.dist o y) * k₁ (T.dist x y) := by
  obtain ⟨φ, ho, hx⟩ := exists_iso_of_isTree_isRegularOfDegree_dist_eq hTree hReg
    (T.dist_comm (u := o) (v := x))
  rw [← φ.toEquiv.tsum_eq]; refine tsum_congr fun z ↦ ?_
  rw [RelIso.coe_fn_toEquiv,
    show T.dist o (φ z) = T.dist x z by nth_rw 1 [← hx]; exact φ.dist_eq x z,
    show T.dist x (φ z) = T.dist o z by nth_rw 1 [← ho]; exact φ.dist_eq o z, mul_comm]
end RadialLocallyFinite
/-! ### 4. Herz's *Principe de Majoration* and the Kunze–Stein Phenomenon -/
/-- The Kunze–Stein constant $C_s = \|\varphi_0\|_{\ell^s(\mathcal{T})}$ (`\label{eq:KS}`). -/
def kunzeSteinConst {V : Type*} (T : SimpleGraph V) (o : V) (q : ℕ) (s : ℝ) : ℝ :=
  (∑' x : V, (sphericalFun q 0 (T.dist o x)) ^ s) ^ (1 / s)
theorem kunzeSteinConst_def {V : Type*} (T : SimpleGraph V) (o : V) (q : ℕ) (s : ℝ) :
    T.kunzeSteinConst o q s = (∑' x : V, (sphericalFun q 0 (T.dist o x)) ^ s) ^ (1 / s) := rfl
section HerzAndKunzeStein
variable {V : Type*} (T : SimpleGraph V) [∀ v, Fintype (T.neighborSet v)]
private lemma abs_tsum_le_tsum_abs {g : V → ℝ} (hg : Summable fun y : V ↦ |g y|) :
    |∑' y : V, g y| ≤ ∑' y : V, |g y| := by
  simpa only [Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm (f := g) (by simpa only [Real.norm_eq_abs] using hg)
private lemma sum_finset_herz_rpow_le {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ} (hp1 : 1 ≤ p) {k : ℕ → ℝ}
    (hk_nn : ∀ n, 0 ≤ k n) (hk : Summable fun x : V ↦
      k (T.dist o x) * imaginarySphericalFun q (sphericalExponent p) (T.dist o x))
    (f : V → ℝ) (A S : Finset V) : ∑ x ∈ A, (∑ y ∈ S, k (T.dist x y) * |f y|) ^ p ≤
      (∑' x : V, k (T.dist o x) * imaginarySphericalFun q (sphericalExponent p) (T.dist o x)) ^ p *
        ∑ y ∈ S, |f y| ^ p := by
  classical
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  set Hk := ∑' x : V, k (T.dist o x) * imaginarySphericalFun q (sphericalExponent p) (T.dist o x)
  have hHk_nn : 0 ≤ Hk := tsum_nonneg fun _ ↦
    mul_nonneg (hk_nn _) (imaginarySphericalFun_pos hq _ _).le
  let ω : T.TreeBoundary := Classical.choice (T.nonempty_treeBoundary (by omega) hTree hReg o)
  have hker_bound (α : ℝ)
      (hα : imaginarySphericalFun q (1 / 2 - α) = imaginarySphericalFun q (sphericalExponent p))
      (w : V) (F : Finset V) :
      ∑ z ∈ F, k (T.dist w z) * (q : ℝ) ^ (α * (T.treeBusemann o ω z : ℝ)) ≤
        Hk * (q : ℝ) ^ (α * (T.treeBusemann o ω w : ℝ)) := by
    let R := F.sup (T.dist w) + 1
    have hdisj (x₀ : V) : (range R : Set ℕ).PairwiseDisjoint (hTree.levelFinset x₀) :=
      fun _ _ _ _ hne ↦ hTree.disjoint_levelFinset_of_ne x₀ hne
    have hle1 := sum_le_sum_of_subset_of_nonneg
      (f := fun z ↦ k (T.dist w z) * (q : ℝ) ^ (α * (T.treeBusemann o ω z : ℝ)))
      (s := F) (t := (range R).biUnion (hTree.levelFinset w))
      (fun z hz ↦ mem_biUnion.mpr ⟨T.dist w z, mem_range.mpr (Nat.lt_succ_of_le (le_sup hz)),
        hTree.mem_levelFinset_iff.mpr rfl⟩)
      fun z _ _ ↦ mul_nonneg (hk_nn _) (Real.rpow_nonneg hq0.le _)
    rw [sum_biUnion (hdisj w), sum_congr rfl fun n (_ : n ∈ range R) ↦ (show
        ∑ z ∈ hTree.levelFinset w n, k (T.dist w z) * (q : ℝ) ^ (α * (T.treeBusemann o ω z : ℝ)) =
          (∑ z ∈ hTree.levelFinset o n,
            k (T.dist o z) * imaginarySphericalFun q (sphericalExponent p) (T.dist o z)) *
            (q : ℝ) ^ (α * (T.treeBusemann o ω w : ℝ)) by
        rw [sum_congr rfl fun z hz ↦ by rw [hTree.mem_levelFinset_iff.mp hz], ← mul_sum,
          T.sum_levelFinset_rpow_treeBusemann hq hTree hReg o w ω α n, hα,
          sum_levelFinset_const_of_eq T hTree o n fun _ hd ↦ by rw [hd]]; ring),
      ← sum_mul, ← sum_biUnion (hdisj o)] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_right
      (hk.sum_le_tsum _ fun _ _ ↦ mul_nonneg (hk_nn _) (imaginarySphericalFun_pos hq _ _).le)
      (Real.rpow_nonneg hq0.le _))
  let u (z : V) : ℝ := (q : ℝ) ^ ((1 / p) * (T.treeBusemann o ω z : ℝ))
  have hu_pos (z : V) : 0 < u z := Real.rpow_pos_of_pos hq0 _
  have hu_row (x : V) : ∑ y ∈ S, k (T.dist x y) * u y ≤ Hk * u x :=
    hker_bound (1 / p) (by rw [sphericalExponent_def]) x S
  have hu_col (y : V) : ∑ x ∈ A, k (T.dist x y) * (u x) ^ (p - 1) ≤ Hk * (u y) ^ (p - 1) := by
    have hup (z : V) : (u z) ^ (p - 1) = (q : ℝ) ^ ((1 - 1 / p) * (T.treeBusemann o ω z : ℝ)) := by
      dsimp only [u]; rw [← Real.rpow_mul hq0.le]; congr 1; field_simp [hp_pos.ne']
    simp_rw [hup, T.dist_comm (v := y)]; refine hker_bound (1 - 1 / p) (funext fun n ↦ ?_) y A
    rw [show (1 : ℝ) / 2 - (1 - 1 / p) = -sphericalExponent p by rw [sphericalExponent_def]; ring,
      imaginarySphericalFun_neg]
  have hx_bound : ∀ x ∈ A, (∑ y ∈ S, k (T.dist x y) * |f y|) ^ p ≤ Hk ^ (p - 1) * (u x) ^ (p - 1) *
      ∑ y ∈ S, k (T.dist x y) * (u y) ^ (1 - p) * |f y| ^ p := fun x _ ↦ by
    have hhold := Real.inner_le_weight_mul_Lp_of_nonneg S hp1 (fun y ↦ k (T.dist x y) * u y)
      (fun y ↦ |f y| / u y) (fun y ↦ mul_nonneg (hk_nn _) (hu_pos y).le)
      (fun y ↦ div_nonneg (abs_nonneg _) (hu_pos y).le)
    rw [sum_congr rfl fun y _ ↦ (show (k (T.dist x y) * u y) * (|f y| / u y) =
          k (T.dist x y) * |f y| by field_simp [(hu_pos y).ne']),
      sum_congr rfl fun y _ ↦ (show (k (T.dist x y) * u y) * (|f y| / u y) ^ p =
          k (T.dist x y) * (u y) ^ (1 - p) * |f y| ^ p by
        rw [Real.div_rpow (abs_nonneg _) (hu_pos y).le, Real.rpow_sub (hu_pos y), Real.rpow_one]
        ring)] at hhold
    have hp_rpow := Real.rpow_le_rpow
      (sum_nonneg fun y _ ↦ mul_nonneg (hk_nn _) (abs_nonneg _)) hhold hp_pos.le
    have hw_nn : 0 ≤ ∑ y ∈ S, k (T.dist x y) * u y :=
      sum_nonneg fun y _ ↦ mul_nonneg (hk_nn _) (hu_pos y).le
    have hf_nn : 0 ≤ ∑ y ∈ S, k (T.dist x y) * (u y) ^ (1 - p) * |f y| ^ p :=
      sum_nonneg fun y _ ↦ mul_nonneg (mul_nonneg (hk_nn _) (Real.rpow_nonneg (hu_pos y).le _))
        (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.mul_rpow (Real.rpow_nonneg hw_nn _) (Real.rpow_nonneg hf_nn _), ← Real.rpow_mul hw_nn,
      ← Real.rpow_mul hf_nn, show (1 - p⁻¹) * p = p - 1 by field_simp [hp_pos.ne'],
      inv_mul_cancel₀ hp_pos.ne', Real.rpow_one] at hp_rpow
    exact hp_rpow.trans (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow hw_nn (hu_row x) (sub_nonneg.mpr hp1)).trans_eq
        (Real.mul_rpow hHk_nn (hu_pos x).le)) hf_nn)
  refine (sum_le_sum hx_bound).trans ?_
  rw [show ∑ x ∈ A, Hk ^ (p - 1) * (u x) ^ (p - 1) *
        (∑ y ∈ S, k (T.dist x y) * (u y) ^ (1 - p) * |f y| ^ p) =
      Hk ^ (p - 1) * ∑ y ∈ S, |f y| ^ p * (u y) ^ (1 - p) *
        ∑ x ∈ A, k (T.dist x y) * (u x) ^ (p - 1) by
    simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun y (_ : y ∈ S) ↦ ?_)
    (Real.rpow_nonneg hHk_nn _)).trans_eq
    (by rw [← mul_sum, ← mul_assoc, ← Real.rpow_add_one' hHk_nn (by linarith), sub_add_cancel])
  refine (mul_le_mul_of_nonneg_left (hu_col y) (mul_nonneg
    (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hu_pos y).le _))).trans_eq ?_
  rw [mul_left_comm (_ * _), mul_assoc (|f y| ^ p), ← Real.rpow_add (hu_pos y),
    show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero, mul_one]
/-- **Herz's *principe de majoration*** on homogeneous trees ($2 \le q$, $1 \le p$). -/
theorem herz_radial_conv_lp_le {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ} (hp1 : 1 ≤ p) {k : ℕ → ℝ}
    (hk_nn : ∀ n, 0 ≤ k n) (hk : Summable fun x : V ↦
      k (T.dist o x) * imaginarySphericalFun q (sphericalExponent p) (T.dist o x))
    {f : V → ℝ} (hf : Summable fun y : V ↦ |f y| ^ p) :
    (∀ x, Summable fun y : V ↦ |k (T.dist x y) * f y|) ∧
      (Summable fun x : V ↦ |∑' y : V, k (T.dist x y) * f y| ^ p) ∧
      ∑' x : V, |∑' y : V, k (T.dist x y) * f y| ^ p ≤
        (∑' x : V, k (T.dist o x) * imaginarySphericalFun q (sphericalExponent p) (T.dist o x)) ^
          p * ∑' y : V, |f y| ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  set Hk := ∑' x : V, k (T.dist o x) * imaginarySphericalFun q (sphericalExponent p) (T.dist o x)
  have hHk_nn : 0 ≤ Hk := tsum_nonneg fun _ ↦
    mul_nonneg (hk_nn _) (imaginarySphericalFun_pos hq _ _).le
  set B := Hk ^ p * ∑' y : V, |f y| ^ p
  have hB_nn : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hHk_nn _)
    (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hfin (A S : Finset V) : ∑ x ∈ A, (∑ y ∈ S, k (T.dist x y) * |f y|) ^ p ≤ B :=
    (sum_finset_herz_rpow_le T hq hTree hReg o hp1 hk_nn hk f A S).trans
      (mul_le_mul_of_nonneg_left (hf.sum_le_tsum S fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg hHk_nn _))
  have hsum_abs (x : V) : Summable fun y : V ↦ |k (T.dist x y) * f y| := by
    refine summable_of_sum_le (fun _ ↦ abs_nonneg _) (c := 1 + B) fun S ↦ ?_
    rw [sum_congr rfl fun y _ ↦ by rw [abs_mul, abs_of_nonneg (hk_nn _)]]
    have h1 : (∑ y ∈ S, k (T.dist x y) * |f y|) ^ p ≤ B := by simpa using hfin {x} S
    by_cases hs : ∑ y ∈ S, k (T.dist x y) * |f y| ≤ 1
    · linarith
    · exact (show ∑ y ∈ S, k (T.dist x y) * |f y| ≤ (∑ y ∈ S, k (T.dist x y) * |f y|) ^ p by
        simpa using Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hs) hp1).trans
        (h1.trans (by linarith))
  have hsum_y (x : V) : Summable fun y : V ↦ k (T.dist x y) * |f y| := by
    simpa only [abs_mul, abs_of_nonneg (hk_nn _)] using hsum_abs x
  have hA_bound (A : Finset V) : ∑ x ∈ A, |∑' y : V, k (T.dist x y) * f y| ^ p ≤ B :=
    (sum_le_sum fun x _ ↦ Real.rpow_le_rpow (abs_nonneg _)
      ((abs_tsum_le_tsum_abs (hsum_abs x)).trans_eq
        (tsum_congr fun _ ↦ by rw [abs_mul, abs_of_nonneg (hk_nn _)])) hp_pos.le).trans <|
      le_of_tendsto' (tendsto_finsetSum A fun x _ ↦
        (Real.continuous_rpow_const hp_pos.le).continuousAt.tendsto.comp (hsum_y x).hasSum)
        (hfin A)
  exact ⟨hsum_abs, summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hA_bound,
    Real.tsum_le_of_sum_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hA_bound⟩
private lemma norm_radialConv_rpow_le_herz_aux {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    {k : ℕ → ℝ} (hk : Summable fun x : V ↦
      |k (T.dist o x)| * imaginarySphericalFun q (treeDeltaExponent p) (T.dist o x))
    {f : V → ℝ} (hf : Memℓp f p) :
    (Summable fun x : V ↦ ‖T.radialConv f k x‖ ^ p.toReal) ∧
      ∑' x : V, ‖T.radialConv f k x‖ ^ p.toReal ≤
        (∑' x : V, |k (T.dist o x)| * imaginarySphericalFun q (treeDeltaExponent p)
          (T.dist o x)) ^ p.toReal * ∑' y : V, ‖f y‖ ^ p.toReal := by
  have hp_top := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
  have hk' : Summable fun x : V ↦
      |k (T.dist o x)| * imaginarySphericalFun q (sphericalExponent p.toReal) (T.dist o x) := by
    simpa [treeDeltaExponent_eq_neg_sphericalExponent hp2, imaginarySphericalFun_neg] using hk
  have hf_sum : Summable fun y : V ↦ |f y| ^ p.toReal := by
    simpa [Real.norm_eq_abs] using hf.summable hp_pos
  obtain ⟨hsum_xy, hsum_c, hbd_c⟩ := T.herz_radial_conv_lp_le hq hTree hReg o hp1
    (k := fun n ↦ |k n|) (fun _ ↦ abs_nonneg _) hk'
    (f := fun y ↦ |f y|) (by simpa [abs_abs] using hf_sum)
  have hpt (x : V) :
      ‖T.radialConv f k x‖ ^ p.toReal ≤ abs (∑' y : V, |k (T.dist x y)| * |f y|) ^ p.toReal := by
    rw [Real.norm_eq_abs, radialConv_def]; refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le
    have habs : Summable fun y : V ↦ |f y * k (T.dist x y)| := by
      simpa only [abs_mul, abs_abs, mul_comm] using hsum_xy x
    exact (abs_tsum_le_tsum_abs habs).trans
      ((tsum_congr fun _ ↦ by rw [abs_mul, mul_comm]).trans_le (le_abs_self _))
  have hsum_lhs := Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hpt hsum_c
  refine ⟨hsum_lhs, (Summable.tsum_le_tsum hpt hsum_lhs hsum_c).trans (hbd_c.trans_eq ?_)⟩
  simp [treeDeltaExponent_eq_neg_sphericalExponent hp2, Real.norm_eq_abs]
/-- `Memℓp` membership of `T.radialConv f k` for $1 \le p \le 2$ (`p : ℝ≥0∞`) via Herz. -/
theorem memℓp_radialConv_of_herz {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    {k : ℕ → ℝ} (hk : Summable fun x : V ↦
      |k (T.dist o x)| * imaginarySphericalFun q (treeDeltaExponent p) (T.dist o x))
    {f : V → ℝ} (hf : Memℓp f p) : Memℓp (T.radialConv f k) p :=
  memℓp_gen (norm_radialConv_rpow_le_herz_aux T hq hTree hReg o hp2 hk hf).1
/-- $\ell^p$-norm bound for `T.radialConv f k` ($1 \le p \le 2$, `p : ℝ≥0∞`) via Herz. -/
theorem norm_radialConv_le_herz {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    {k : ℕ → ℝ} (hk : Summable fun x : V ↦
      |k (T.dist o x)| * imaginarySphericalFun q (treeDeltaExponent p) (T.dist o x))
    (f : lp (fun _ : V ↦ ℝ) p) :
    ‖(⟨T.radialConv f k, T.memℓp_radialConv_of_herz hq hTree hReg o hp2 hk f.2⟩ :
        lp (fun _ : V ↦ ℝ) p)‖ ≤
      (∑' x : V, |k (T.dist o x)| * imaginarySphericalFun q (treeDeltaExponent p) (T.dist o x)) *
        ‖f‖ := by
  have hp_top := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le <| by
    simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  have hHk_nn : 0 ≤ ∑' x : V,
      |k (T.dist o x)| * imaginarySphericalFun q (treeDeltaExponent p) (T.dist o x) :=
    tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (imaginarySphericalFun_pos hq _ _).le
  obtain ⟨hsum, hbd⟩ := norm_radialConv_rpow_le_herz_aux T hq hTree hReg o hp2 hk f.2
  refine lp.norm_le_of_forall_sum_le hp_pos (mul_nonneg hHk_nn (norm_nonneg f)) fun S ↦ ?_
  refine (hsum.sum_le_tsum S fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans (hbd.trans_eq ?_)
  rw [Real.mul_rpow hHk_nn (norm_nonneg f), lp.norm_rpow_eq_tsum hp_pos f]
/-- Summability of $x \mapsto \varphi_0(d(o, x))^s$ on a $(q + 1)$-regular tree ($2 \le q$,
$2 < s$). -/
theorem summable_sphericalFun_zero_rpow {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {s : ℝ} (hs : 2 < s) :
    Summable fun x : V ↦ (sphericalFun q 0 (T.dist o x)) ^ s := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hs_pos : 0 < s := by linarith
  rw [T.summable_iff_summable_sum_levelFinset_of_nonneg hTree o fun _ ↦
    Real.rpow_nonneg (sphericalFun_zero_pos (by omega) _).le s]
  set r : ℝ := (q : ℝ) ^ (1 - s / 2)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
  let M : ℕ := Nat.ceil s
  have hbase : Summable fun k : ℕ ↦ (k : ℝ) ^ M * r ^ k := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one M (by rwa [Real.norm_of_nonneg hr_pos.le])
  refine Summable.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (sphericalFun_zero_pos (by omega) _).le s) (fun n ↦ ?_)
    ((summable_nat_add_iff 1).mpr hbase |>.mul_left ((q + 1 : ℝ) * r⁻¹))
  rw [sum_levelFinset_const_of_eq T hTree o n fun _ hd ↦ by rw [hd]]
  have hcard_le : ((hTree.levelFinset o n).card : ℝ) ≤ ((q : ℝ) + 1) * (q : ℝ) ^ (n : ℝ) := by
    rw [card_treeSphere T hTree hReg o n, Real.rpow_natCast]; split_ifs with hn0
    · subst hn0; simp
    · push_cast; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1.le (Nat.sub_le n 1))
        (by positivity)
  have hphi_le :
      (sphericalFun q 0 n) ^ s ≤ ((n + 1 : ℕ) : ℝ) ^ M * (q : ℝ) ^ (-(s / 2) * (n : ℝ)) := by
    refine ((Real.rpow_le_rpow (sphericalFun_zero_pos (by omega) n).le
        (sphericalFun_zero_comparison hq n).1 hs_pos.le).trans_eq
        (Real.mul_rpow (by positivity) (Real.rpow_nonneg hq0.le _))).trans
      (mul_le_mul ?_ ?_ (Real.rpow_nonneg (Real.rpow_nonneg hq0.le _) _) (by positivity))
    · rw [show 1 + (n : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.le_add_left 1 n) (Nat.le_ceil s)
    · rw [← Real.rpow_mul hq0.le]; exact le_of_eq (by congr 1; ring)
  refine (mul_le_mul hcard_le hphi_le (Real.rpow_nonneg (sphericalFun_zero_pos (by omega) n).le s)
    (by positivity)).trans_eq ?_
  have hr_pow : r ^ (n + 1) = r * ((q : ℝ) ^ (n : ℝ) * (q : ℝ) ^ (-(s / 2) * (n : ℝ))) := by
    rw [pow_succ', show r ^ n = (q : ℝ) ^ ((1 - s / 2) * (n : ℝ)) by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]]
    congr 1; rw [← Real.rpow_add hq0]; congr 1; ring
  rw [hr_pow]; field_simp [hr_pos.ne']
theorem one_le_kunzeSteinConst {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {s : ℝ} (hs : 2 < s) :
    1 ≤ T.kunzeSteinConst o q s := by
  have h1 : (1 : ℝ) ≤ ∑' x : V, (sphericalFun q 0 (T.dist o x)) ^ s := by
    simpa using (T.summable_sphericalFun_zero_rpow hq hTree hReg o hs).sum_le_tsum {o} fun _ _ ↦
      Real.rpow_nonneg (sphericalFun_zero_pos (by omega) _).le s
  rw [kunzeSteinConst_def]; exact Real.one_le_rpow h1 (one_div_nonneg.mpr (by linarith))
/-- Strict positivity $0 < C_s$ of `kunzeSteinConst` ($2 \le q$, $2 < s$). -/
theorem kunzeSteinConst_pos {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {s : ℝ} (hs : 2 < s) :
    0 < T.kunzeSteinConst o q s :=
  zero_lt_one.trans_le (T.one_le_kunzeSteinConst hq hTree hReg o hs)
/-- Endpoint Kunze–Stein inequality at $s = \infty$ (`\label{eq:KS}`). -/
theorem kunzeStein_radial_conv_sup_le (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d)
    (o : V) {f : V → ℝ} (hf : Summable fun x : V ↦ |f x| ^ 2)
    {k : ℕ → ℝ} (hk : Summable fun y : V ↦ |k (T.dist o y)| ^ 2) (x : V) :
    (Summable fun y : V ↦ |f y * k (T.dist x y)|) ∧
      |∑' y : V, f y * k (T.dist x y)| ≤
        (∑' z : V, |f z| ^ 2) ^ (1 / 2 : ℝ) * (∑' y : V, |k (T.dist o y)| ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨hk_x_iff, hk_x_eq⟩ := T.summable_and_tsum_comp_dist_eq hTree hReg o x (fun n ↦ |k n| ^ 2)
  obtain ⟨hsum_abs, hcs⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun y ↦ abs_nonneg (f y))
    (fun y ↦ abs_nonneg (k (T.dist x y))) (by simpa [Real.rpow_two] using hf)
    (by simpa [Real.rpow_two] using hk_x_iff.mpr hk)
  have hsum_prod : Summable fun y : V ↦ |f y * k (T.dist x y)| := by simpa [abs_mul] using hsum_abs
  exact ⟨hsum_prod, (abs_tsum_le_tsum_abs hsum_prod).trans
    (by simpa only [abs_mul, Real.rpow_two, hk_x_eq] using hcs)⟩
/-- **Kunze–Stein phenomenon** for radial $\ell^2$ functions on homogeneous trees
(`\label{eq:KS}`, $2 \le q$, $2 < s < \infty$). -/
theorem kunzeStein_radial_conv_le {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {s : ℝ} (hs : 2 < s)
    {f : V → ℝ} (hf_rad : T.IsRadial o f) (hf2 : Summable fun x : V ↦ |f x| ^ 2)
    {k : ℕ → ℝ} (hk2 : Summable fun y : V ↦ |k (T.dist o y)| ^ 2) :
    T.IsRadial o (fun x ↦ ∑' y : V, f y * k (T.dist x y)) ∧
      (Summable fun x : V ↦ |∑' y : V, f y * k (T.dist x y)| ^ s) ∧
      (∑' x : V, |∑' y : V, f y * k (T.dist x y)| ^ s) ^ (1 / s) ≤
        T.kunzeSteinConst o q s * (∑' x : V, |f x| ^ 2) ^ (1 / 2 : ℝ) *
          (∑' y : V, |k (T.dist o y)| ^ 2) ^ (1 / 2 : ℝ) := by
  classical
  have hs_pos : 0 < s := by linarith
  let s' : ℝ := s / (s - 1)
  have hs'_conj : s'.HolderConjugate s := Real.holderConjugate_iff.mpr
    ⟨by dsimp [s']; rw [lt_div_iff₀ (by linarith)]; linarith, by
      dsimp [s']; field_simp [hs_pos.ne', (show s - 1 ≠ 0 by linarith)]; ring⟩
  let G (x : V) : ℝ := ∑' y : V, |f y| * |k (T.dist x y)|
  have hG_nn (x : V) : 0 ≤ G x := tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hG_rad : T.IsRadial o G := T.isRadial_radialConv hTree hReg hf_rad.abs (fun n ↦ |k n|)
  have hG_sum (x : V) : Summable fun y : V ↦ |f y| * |k (T.dist x y)| := by
    simpa only [abs_mul] using (T.kunzeStein_radial_conv_sup_le hTree hReg o hf2 hk2 x).1
  set Cs := T.kunzeSteinConst o q s
  have hCs_pos : 0 < Cs := T.kunzeSteinConst_pos hq hTree hReg o hs
  set Nf := (∑' x : V, |f x| ^ 2) ^ (1 / 2 : ℝ)
  set Nk := (∑' y : V, |k (T.dist o y)| ^ 2) ^ (1 / 2 : ℝ)
  have hNf_nn : 0 ≤ Nf := Real.rpow_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) _
  have hNk_nn : 0 ≤ Nk := Real.rpow_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) _
  have hA (A : Finset V) : ∑ x ∈ A, |∑' y : V, f y * k (T.dist x y)| ^ s ≤ (Cs * Nf * Nk) ^ s := by
    refine (sum_le_sum fun x _ ↦ Real.rpow_le_rpow (abs_nonneg _)
      ((abs_tsum_le_tsum_abs (T.kunzeStein_radial_conv_sup_le hTree hReg o hf2 hk2 x).1).trans_eq
        (tsum_congr fun _ ↦ abs_mul _ _)) hs_pos.le).trans ?_
    set M := ∑ x ∈ A, G x ^ s
    have hM_nn : 0 ≤ M := sum_nonneg fun x _ ↦ Real.rpow_nonneg (hG_nn x) s
    rcases hM_nn.eq_or_lt with hM0 | hM_pos
    · rw [← hM0]; exact Real.rpow_nonneg (by positivity) s
    · let v (x : V) : ℝ := if x ∈ A then G x ^ (s - 1) else 0
      have hv_nn (x : V) : 0 ≤ v x := by dsimp [v]; split_ifs; exacts [by positivity, le_rfl]
      let BR := (range (A.sup (T.dist o) + 1)).biUnion (hTree.levelFinset o)
      let kv (n : ℕ) : ℝ := ((hTree.levelFinset o n).card : ℝ)⁻¹ * ∑ w ∈ hTree.levelFinset o n, v w
      have hkv_nn (n : ℕ) : 0 ≤ kv n :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun w _ ↦ hv_nn w)
      have hkv_supp (x : V) (hx : x ∉ BR) : kv (T.dist o x) = 0 := by
        dsimp [kv]; rw [sum_eq_zero fun w hw ↦ ?_, mul_zero]
        have hwA : w ∉ A := fun hw' ↦ hx <| mem_biUnion.mpr ⟨T.dist o x, mem_range.mpr (by
          have := hTree.mem_levelFinset_iff.mp hw; have := le_sup (f := T.dist o) hw'; omega),
          hTree.mem_levelFinset_iff.mpr rfl⟩
        simp [v, hwA]
      have hkv_fin {g : V → ℝ} : Summable fun x : V ↦ g x * kv (T.dist o x) :=
        summable_of_ne_finset_zero (s := BR) fun x hx ↦ by rw [hkv_supp x hx, mul_zero]
      have hkv_sphere (n : ℕ) :
          ∑ w ∈ hTree.levelFinset o n, v w = ((hTree.levelFinset o n).card : ℝ) * kv n := by
        dsimp [kv]
        rw [← mul_assoc, mul_inv_cancel₀ (card_levelFinset_pos T (by omega) hTree hReg o n).ne',
          one_mul]
      have hpair_M : M = ∑ x ∈ BR, G x * kv (T.dist o x) := by
        have hG_kv :=
          (summable_and_tsum_of_isRadial_kernel T hTree o hv_nn hkv_nn hkv_sphere hG_rad hkv_fin).2
        rw [tsum_eq_sum (s := A) fun x hx ↦ by simp [v, hx],
          tsum_eq_sum (s := BR) fun x hx ↦ by rw [hkv_supp x hx, mul_zero]] at hG_kv
        rw [← hG_kv]; exact sum_congr rfl fun x hx ↦ by
          simp only [v, hx, ↓reduceIte]
          rw [← Real.rpow_one_add' (hG_nn x) (by linarith), add_sub_cancel]
      have hM_eq_tsum : M = ∑' y : V, |f y| * ∑' z : V, kv (T.dist y z) * |k (T.dist o z)| := by
        rw [hpair_M, sum_congr rfl fun x (_ : x ∈ BR) ↦ (show G x * kv (T.dist o x) =
            ∑' y : V, |f y| * (kv (T.dist o x) * |k (T.dist x y)|) by
          dsimp [G]; rw [← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring),
          ← Summable.tsum_finsetSum fun x _ ↦
            ((hG_sum x).mul_left (kv (T.dist o x))).congr fun _ ↦ by ring]
        refine tsum_congr fun y ↦ ?_; rw [← mul_sum]; congr 1
        rw [show ∑ x ∈ BR, kv (T.dist o x) * |k (T.dist x y)| =
            ∑' x : V, kv (T.dist o x) * |k (T.dist y x)| by
          rw [tsum_eq_sum (s := BR) fun x hx ↦ by rw [hkv_supp x hx, zero_mul]]
          exact sum_congr rfl fun x _ ↦ by rw [T.dist_comm (u := x) (v := y)],
          T.radialConv_comm hTree hReg o kv (fun n ↦ |k n|) y]
        exact tsum_congr fun _ ↦ mul_comm _ _
      have hkv_herz : Summable fun x : V ↦
          kv (T.dist o x) * imaginarySphericalFun q (sphericalExponent 2) (T.dist o x) :=
        summable_of_ne_finset_zero (s := BR) fun x hx ↦ by rw [hkv_supp x hx, zero_mul]
      obtain ⟨hherz_l2, hherz_bound⟩ := (T.herz_radial_conv_lp_le hq hTree hReg o
        (by norm_num : (1 : ℝ) ≤ 2) hkv_nn hkv_herz (f := fun z ↦ |k (T.dist o z)|)
        (by simpa [abs_abs, Real.rpow_two] using hk2)).2
      let W (y : V) : ℝ := ∑' z : V, kv (T.dist y z) * |k (T.dist o z)|
      have hW_nn (y : V) : 0 ≤ W y := tsum_nonneg fun _ ↦ mul_nonneg (hkv_nn _) (abs_nonneg _)
      have hcs := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
        (fun y ↦ abs_nonneg (f y)) hW_nn (by simpa [Real.rpow_two] using hf2)
        (hherz_l2.congr fun y ↦ by rw [abs_of_nonneg (hW_nn y)])
      set Hkv :=
        ∑' x : V, kv (T.dist o x) * imaginarySphericalFun q (sphericalExponent 2) (T.dist o x)
      have hHkv_nn : 0 ≤ Hkv := tsum_nonneg fun _ ↦
        mul_nonneg (hkv_nn _) (imaginarySphericalFun_pos hq _ _).le
      have hHkv_eq : Hkv = ∑ x ∈ A, v x * sphericalFun q 0 (T.dist o x) := by
        have hphi_kv := (summable_and_tsum_of_isRadial_kernel T hTree o hv_nn hkv_nn hkv_sphere
          (T.isRadial_comp_dist o (sphericalFun q 0)) hkv_fin).2
        rw [tsum_eq_sum (s := A) fun x hx ↦ by simp [v, hx]] at hphi_kv
        dsimp [Hkv]; simp only [sphericalExponent_two, imaginarySphericalFun_zero_param]
        exact (tsum_congr fun _ ↦ mul_comm _ _).trans
          (hphi_kv.symm.trans (sum_congr rfl fun _ _ ↦ mul_comm _ _))
      have hHkv_le : Hkv ≤ Cs * M ^ (1 - 1 / s) := by
        rw [hHkv_eq]
        refine (Real.inner_le_Lp_mul_Lq_of_nonneg hs'_conj (s := A) (fun x _ ↦ hv_nn x)
          (fun _ _ ↦ (sphericalFun_zero_pos (by omega) _).le)).trans ?_
        have hs'1 : 1 / s' = 1 - 1 / s := by
          dsimp [s']; field_simp [hs_pos.ne', (show s - 1 ≠ 0 by linarith)]
        rw [sum_congr rfl fun x hx ↦ (show v x ^ s' = G x ^ s by
            simp only [v, hx, ↓reduceIte, ← Real.rpow_mul (hG_nn x)]
            congr 1; dsimp [s']; field_simp [(show s - 1 ≠ 0 by linarith)]), hs'1, mul_comm Cs]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sphericalFun_zero_pos (by omega) _).le s)
          ((T.summable_sphericalFun_zero_rpow hq hTree hReg o hs).sum_le_tsum A fun _ _ ↦
            Real.rpow_nonneg (sphericalFun_zero_pos (by omega) _).le s)
          (one_div_nonneg.mpr hs_pos.le)) (Real.rpow_nonneg hM_nn _)
      have hW_norm_le : (∑' y : V, W y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ Hkv * Nk := by
        have h1 : ∑' y : V, W y ^ (2 : ℝ) ≤ Hkv ^ (2 : ℝ) * ∑' z : V, |k (T.dist o z)| ^ 2 :=
          (le_of_eq (tsum_congr fun y ↦ by rw [← abs_of_nonneg (hW_nn y)])).trans
            (hherz_bound.trans (le_of_eq (by congr 2; ext z; rw [abs_abs, Real.rpow_two])))
        have hr := Real.rpow_le_rpow (tsum_nonneg fun y ↦ Real.rpow_nonneg (hW_nn y) 2) h1
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [Real.mul_rpow (Real.rpow_nonneg hHkv_nn 2) (tsum_nonneg fun _ ↦ sq_nonneg _),
          ← Real.rpow_mul hHkv_nn, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hr
      have hM_root : M ^ (1 / s) ≤ Cs * Nf * Nk := by
        rw [show (∑' y : V, |f y| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = Nf by simp [Nf]] at hcs
        apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hM_pos (1 - 1 / s))
        calc M ^ (1 / s) * M ^ (1 - 1 / s) = ∑' y : V, |f y| * W y := by
              rw [← Real.rpow_add hM_pos, show 1 / s + (1 - 1 / s) = 1 by ring, Real.rpow_one,
                hM_eq_tsum]
          _ ≤ Nf * (Hkv * Nk) := hcs.trans (mul_le_mul_of_nonneg_left hW_norm_le hNf_nn)
          _ ≤ (Cs * M ^ (1 - 1 / s)) * (Nf * Nk) := by
            simpa [mul_assoc, mul_left_comm, mul_comm] using
              mul_le_mul_of_nonneg_right hHkv_le (mul_nonneg hNf_nn hNk_nn)
          _ = (Cs * Nf * Nk) * M ^ (1 - 1 / s) := by ring
      have hpow_s := Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) hM_root hs_pos.le
      rwa [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hs_pos.ne', Real.rpow_one] at hpow_s
  refine ⟨T.isRadial_radialConv hTree hReg hf_rad k,
    summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hA, ?_⟩
  have hfinal := Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Real.tsum_le_of_sum_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hA)
    (one_div_nonneg.mpr hs_pos.le)
  rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hs_pos.ne', Real.rpow_one] at hfinal
end HerzAndKunzeStein
/-! ### 5. Weighted Spaces $\ell^1(w_p)$, $\ell^1_{\delta_p}$, and $p$-Mass Functions -/
section WeightedDefs
variable {V : Type*} (T : SimpleGraph V)
/-- Exponential weight $w_p(y) = q^{\min(1 / p, 1 / 2) \, d(o, y)}$ on `T` (`\label{eq:defwp}`). -/
def expWeight (o : V) (q : ℕ) (p : ℝ≥0∞) (y : V) : ℝ :=
  (q : ℝ) ^ ((if p < 2 then 1 / p.toReal else 1 / 2) * (T.dist o y : ℝ))
theorem expWeight_def (o : V) (q : ℕ) (p : ℝ≥0∞) (y : V) : T.expWeight o q p y =
    (q : ℝ) ^ ((if p < 2 then 1 / p.toReal else 1 / 2) * (T.dist o y : ℝ)) := rfl
@[simp, grind =] theorem expWeight_self (o : V) (q : ℕ) (p : ℝ≥0∞) : T.expWeight o q p o = 1 := by
  simp [expWeight_def]
theorem expWeight_of_lt_two (o : V) (q : ℕ) {p : ℝ≥0∞} (hp : p < 2) (y : V) :
    T.expWeight o q p y = (q : ℝ) ^ ((1 / p.toReal) * (T.dist o y : ℝ)) := by
  rw [expWeight_def, ite_eq_left hp]
theorem expWeight_of_two_le (o : V) (q : ℕ) {p : ℝ≥0∞} (hp : 2 ≤ p) (y : V) :
    T.expWeight o q p y = (q : ℝ) ^ ((1 / 2 : ℝ) * (T.dist o y : ℝ)) := by
  rw [expWeight_def, ite_eq_right (not_lt_of_ge hp)]
@[simp] theorem expWeight_two (o : V) (q : ℕ) (y : V) :
    T.expWeight o q 2 y = (q : ℝ) ^ ((1 / 2 : ℝ) * (T.dist o y : ℝ)) :=
  T.expWeight_of_two_le o q le_rfl y
theorem expWeight_eq_rpow_treeDeltaExponent (o : V) (q : ℕ) (p : ℝ≥0∞) (y : V) :
    T.expWeight o q p y = (q : ℝ) ^ ((1 / 2 + treeDeltaExponent p) * (T.dist o y : ℝ)) := by
  rw [expWeight_def, treeDeltaExponent_def]; congr 1; split_ifs <;> ring
theorem one_le_expWeight {q : ℕ} (hq : 1 ≤ q) (o : V) {p : ℝ≥0∞} (hp : 1 ≤ p) (y : V) :
    1 ≤ T.expWeight o q p y := by
  rw [expWeight_eq_rpow_treeDeltaExponent]
  exact Real.one_le_rpow (by exact_mod_cast hq)
    (mul_nonneg (by linarith [(treeDeltaExponent_mem_Icc hp).1]) (Nat.cast_nonneg _))
theorem expWeight_pos {q : ℕ} (hq : 1 ≤ q) (o : V) (p : ℝ≥0∞) (y : V) :
    0 < T.expWeight o q p y := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
/-- Membership predicate for the weighted $\ell^1(w_p)$ space (`\label{eq:defwp}`). -/
def HasExpWeightSummable (o : V) (q : ℕ) (p : ℝ≥0∞) (f : V → ℝ) : Prop :=
  Summable fun y : V ↦ |f y| * T.expWeight o q p y
theorem hasExpWeightSummable_def (o : V) (q : ℕ) (p : ℝ≥0∞) (f : V → ℝ) :
    T.HasExpWeightSummable o q p f ↔ Summable fun y : V ↦ |f y| * T.expWeight o q p y := Iff.rfl
@[simp] theorem hasExpWeightSummable_zero (o : V) (q : ℕ) (p : ℝ≥0∞) :
    T.HasExpWeightSummable o q p 0 := by simp [HasExpWeightSummable]
theorem hasExpWeightSummable_of_finite_support (o : V) (q : ℕ) (p : ℝ≥0∞) {f : V → ℝ}
    (hfin : (Function.support f).Finite) : T.HasExpWeightSummable o q p f :=
  summable_of_ne_finset_zero (s := hfin.toFinset) fun y hy ↦ by
    simp [show f y = 0 by simpa using hy]
/-- Membership predicate for the spherically weighted space $\ell^1_{\delta_p}(\mathcal{T})$
(`\label{eq:defdeltap}`). -/
def HasSphericalWeightSummable (o : V) (q : ℕ) (p : ℝ≥0∞) (f : V → ℝ) : Prop :=
  Summable fun y : V ↦ |f y| * imaginarySphericalFun q (treeDeltaExponent p) (T.dist o y)
theorem hasSphericalWeightSummable_def (o : V) (q : ℕ) (p : ℝ≥0∞) (f : V → ℝ) :
    T.HasSphericalWeightSummable o q p f ↔
      Summable fun y : V ↦ |f y| * imaginarySphericalFun q (treeDeltaExponent p) (T.dist o y) :=
  Iff.rfl
@[simp] theorem hasSphericalWeightSummable_zero (o : V) (q : ℕ) (p : ℝ≥0∞) :
    T.HasSphericalWeightSummable o q p 0 := by simp [HasSphericalWeightSummable]
theorem hasSphericalWeightSummable_of_finite_support (o : V) (q : ℕ) (p : ℝ≥0∞) {f : V → ℝ}
    (hfin : (Function.support f).Finite) : T.HasSphericalWeightSummable o q p f :=
  summable_of_ne_finset_zero (s := hfin.toFinset) fun y hy ↦ by
    simp [show f y = 0 by simpa using hy]
theorem hasSphericalWeightSummable_one_iff {q : ℕ} (hq : 2 ≤ q) (o : V) (f : V → ℝ) :
    T.HasSphericalWeightSummable o q 1 f ↔ Summable fun y : V ↦ |f y| := by
  simp_rw [hasSphericalWeightSummable_def, treeDeltaExponent_one, imaginarySphericalFun_half hq,
    mul_one]
theorem hasSphericalWeightSummable_of_summable_abs {q : ℕ} (hq : 2 ≤ q) (o : V) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : V → ℝ} (hf : Summable fun y : V ↦ |f y|) :
    T.HasSphericalWeightSummable o q p f :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (imaginarySphericalFun_pos hq _ _).le)
    (fun _ ↦ mul_le_of_le_one_right (abs_nonneg _)
      (imaginarySphericalFun_le_one hq (abs_treeDeltaExponent_le_half hp) _)) hf
/-- Cylinder Busemann average $\fint_{\Omega(o, x)} q^{\alpha h_\omega(y)} \, d\nu_o(\omega)$ on
`T.treeCylinder o x` (`\label{eq:massfct1to2}`, `\label{eq:M2}`). -/
def cylinderBusemannAvg (o : V) (q : ℕ) (α : ℝ) (x y : V) : ℝ :=
  ((T.harmonicMeasure o).real (T.treeCylinder o x))⁻¹ *
    ∫ ω in T.treeCylinder o x, (q : ℝ) ^ (α * (T.treeBusemann o ω y : ℝ)) ∂(T.harmonicMeasure o)
theorem cylinderBusemannAvg_def (o : V) (q : ℕ) (α : ℝ) (x y : V) :
    T.cylinderBusemannAvg o q α x y = ((T.harmonicMeasure o).real (T.treeCylinder o x))⁻¹ *
      ∫ ω in T.treeCylinder o x, (q : ℝ) ^ (α * (T.treeBusemann o ω y : ℝ))
        ∂(T.harmonicMeasure o) := rfl
theorem cylinderBusemannAvg_nonneg (o : V) (q : ℕ) (α : ℝ) (x y : V) :
    0 ≤ T.cylinderBusemannAvg o q α x y :=
  mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    (setIntegral_nonneg (measurableSet_treeCylinder T o x) fun _ _ ↦
      Real.rpow_nonneg (Nat.cast_nonneg q) _)
/-- The $p$-mass function $M_p f$ (`\label{eq:massfct1to2}`, `\label{eq:massfct>2}`). -/
def massFunction (o : V) (q : ℕ) (p : ℝ≥0∞) (f : V → ℝ) (x : V) : ℝ :=
  if p < 2 then ∑' y : V, f y * T.cylinderBusemannAvg o q (1 / p.toReal) x y
  else (sphericalFun q 0 (T.dist o x))⁻¹ * ∑' y : V, f y * sphericalFun q 0 (T.dist x y)
theorem massFunction_def (o : V) (q : ℕ) (p : ℝ≥0∞) (f : V → ℝ) (x : V) :
    T.massFunction o q p f x = if p < 2 then
      ∑' y : V, f y * T.cylinderBusemannAvg o q (1 / p.toReal) x y
    else (sphericalFun q 0 (T.dist o x))⁻¹ * ∑' y : V, f y * sphericalFun q 0 (T.dist x y) := rfl
theorem massFunction_of_lt_two (o : V) (q : ℕ) {p : ℝ≥0∞} (hp : p < 2) (f : V → ℝ) (x : V) :
    T.massFunction o q p f x = ∑' y : V, f y * T.cylinderBusemannAvg o q (1 / p.toReal) x y :=
  ite_eq_left hp
theorem massFunction_of_two_le (o : V) (q : ℕ) {p : ℝ≥0∞} (hp : 2 ≤ p) (f : V → ℝ) (x : V) :
    T.massFunction o q p f x =
      (sphericalFun q 0 (T.dist o x))⁻¹ * ∑' y : V, f y * sphericalFun q 0 (T.dist x y) :=
  ite_eq_right (not_lt_of_ge hp)
@[simp, grind =] theorem massFunction_zero (o : V) (q : ℕ) (p : ℝ≥0∞) :
    T.massFunction o q p 0 = 0 := by ext; simp [massFunction_def]
/-- Alternative critical $2$-mass function (`\label{eq:M2}` second expression). -/
def altCritMassFunction (o : V) (q : ℕ) (f : V → ℝ) (x : V) : ℝ :=
  ∑' y : V, f y * T.cylinderBusemannAvg o q (1 / 2) x y
theorem altCritMassFunction_def (o : V) (q : ℕ) (f : V → ℝ) (x : V) :
    T.altCritMassFunction o q f x = ∑' y : V, f y * T.cylinderBusemannAvg o q (1 / 2) x y := rfl
@[simp, grind =] theorem altCritMassFunction_zero (o : V) (q : ℕ) :
    T.altCritMassFunction o q 0 = 0 := by ext; simp [altCritMassFunction_def]
private def massKernel (o : V) (q : ℕ) (p : ℝ≥0∞) (x y : V) : ℝ :=
  if p < 2 then T.cylinderBusemannAvg o q (1 / p.toReal) x y
  else (sphericalFun q 0 (T.dist o x))⁻¹ * sphericalFun q 0 (T.dist x y)
private lemma massFunction_eq_tsum_massKernel (o : V) (q : ℕ) (p : ℝ≥0∞) (f : V → ℝ) (x : V) :
    T.massFunction o q p f x = ∑' y : V, f y * massKernel T o q p x y := by
  rw [massFunction_def]; split_ifs with h <;>
    simp only [massKernel, h, ↓reduceIte, mul_left_comm (f _), tsum_mul_left]
private lemma massKernel_nonneg {q : ℕ} (hq : 1 ≤ q) (o : V) (p : ℝ≥0∞) (x y : V) :
    0 ≤ massKernel T o q p x y := by
  dsimp [massKernel]; split_ifs
  exacts [T.cylinderBusemannAvg_nonneg o q _ x y,
    mul_nonneg (inv_nonneg.mpr (sphericalFun_zero_pos hq _).le) (sphericalFun_zero_pos hq _).le]
end WeightedDefs

section WeightedAlgebra
variable {V : Type*} {T : SimpleGraph V} {o : V} {q : ℕ}
theorem HasExpWeightSummable.neg {p : ℝ≥0∞} {f : V → ℝ} (hf : T.HasExpWeightSummable o q p f) :
    T.HasExpWeightSummable o q p (-f) := hf.congr fun _ ↦ by simp
theorem HasExpWeightSummable.add (hq : 1 ≤ q) {p : ℝ≥0∞} {f g : V → ℝ}
    (hf : T.HasExpWeightSummable o q p f) (hg : T.HasExpWeightSummable o q p g) :
    T.HasExpWeightSummable o q p (f + g) :=
  Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (abs_nonneg _) (T.expWeight_pos hq o p y).le)
    (fun y ↦ (mul_le_mul_of_nonneg_right (abs_add_le (f y) (g y))
      (T.expWeight_pos hq o p y).le).trans_eq (add_mul _ _ _)) (Summable.add hf hg)
theorem HasExpWeightSummable.sub (hq : 1 ≤ q) {p : ℝ≥0∞} {f g : V → ℝ}
    (hf : T.HasExpWeightSummable o q p f) (hg : T.HasExpWeightSummable o q p g) :
    T.HasExpWeightSummable o q p (f - g) := sub_eq_add_neg f g ▸ hf.add hq hg.neg
theorem HasExpWeightSummable.summable_abs (hq : 1 ≤ q) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : V → ℝ}
    (hf : T.HasExpWeightSummable o q p f) : Summable fun y : V ↦ |f y| :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun y ↦ le_mul_of_one_le_right (abs_nonneg _) (T.one_le_expWeight hq o hp y)) hf
theorem HasSphericalWeightSummable.neg {p : ℝ≥0∞} {f : V → ℝ}
    (hf : T.HasSphericalWeightSummable o q p f) : T.HasSphericalWeightSummable o q p (-f) :=
  hf.congr fun _ ↦ by simp
theorem HasSphericalWeightSummable.add (hq : 2 ≤ q) {p : ℝ≥0∞} {f g : V → ℝ}
    (hf : T.HasSphericalWeightSummable o q p f) (hg : T.HasSphericalWeightSummable o q p g) :
    T.HasSphericalWeightSummable o q p (f + g) :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (imaginarySphericalFun_pos hq _ _).le)
    (fun y ↦ (mul_le_mul_of_nonneg_right (abs_add_le (f y) (g y))
      (imaginarySphericalFun_pos hq _ _).le).trans_eq (add_mul _ _ _)) (Summable.add hf hg)
theorem HasSphericalWeightSummable.sub (hq : 2 ≤ q) {p : ℝ≥0∞} {f g : V → ℝ}
    (hf : T.HasSphericalWeightSummable o q p f) (hg : T.HasSphericalWeightSummable o q p g) :
    T.HasSphericalWeightSummable o q p (f - g) := sub_eq_add_neg f g ▸ hf.add hq hg.neg
theorem HasSphericalWeightSummable.mono (hq : 2 ≤ q) {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁)
    (hle : p₁ ≤ p₂) {f : V → ℝ} (hf : T.HasSphericalWeightSummable o q p₁ f) :
    T.HasSphericalWeightSummable o q p₂ f :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (imaginarySphericalFun_pos hq _ _).le)
    (fun _ ↦ mul_le_mul_of_nonneg_left (imaginarySphericalFun_mono_abs hq (by
      rw [abs_of_nonneg (treeDeltaExponent_mem_Icc (hp₁.trans hle)).1,
        abs_of_nonneg (treeDeltaExponent_mem_Icc hp₁).1]
      exact treeDeltaExponent_antitoneOn hp₁ hle) _) (abs_nonneg _)) hf
theorem HasExpWeightSummable.hasSphericalWeightSummable (hq : 2 ≤ q) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : V → ℝ} (hf : T.HasExpWeightSummable o q p f) : T.HasSphericalWeightSummable o q p f :=
  T.hasSphericalWeightSummable_of_summable_abs hq o hp (hf.summable_abs (by omega) hp)
end WeightedAlgebra
section MassFunctionTheorems
variable {V : Type*} (T : SimpleGraph V) [∀ v, Fintype (T.neighborSet v)]
private lemma harmonicMeasure_real_treeCylinder_pos {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) :
    0 < (T.harmonicMeasure o).real (T.treeCylinder o x) := by
  rcases eq_or_ne o x with rfl | hx
  · simp [Measure.real, T.harmonicMeasure_treeCylinder_root hq hTree hReg o]
  · rw [Measure.real, T.harmonicMeasure_treeCylinder hq hTree hReg o hx.symm]
    exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by positivity)))
/-- Upper bound $\fint_{\Omega(o, x)} q^{\alpha h_\omega(y)} \, d\nu_o \le q^{\alpha d(o, y)}$. -/
theorem cylinderBusemannAvg_le_rpow {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {α : ℝ} (hα : 0 ≤ α) (x y : V) :
    T.cylinderBusemannAvg o q α x y ≤ (q : ℝ) ^ (α * (T.dist o y : ℝ)) := by
  let hprob := T.isProbabilityMeasure_harmonicMeasure hq hTree hReg o
  have hpos := harmonicMeasure_real_treeCylinder_pos T hq hTree hReg o x
  have hle_int : ∫ ω in T.treeCylinder o x, (q : ℝ) ^ (α * (T.treeBusemann o ω y : ℝ))
      ∂(T.harmonicMeasure o) ≤
      (T.harmonicMeasure o).real (T.treeCylinder o x) * (q : ℝ) ^ (α * (T.dist o y : ℝ)) :=
    (setIntegral_mono_on (T.integrable_comp_treeBusemann hq hTree hReg o y
        (fun k : ℤ ↦ (q : ℝ) ^ (α * (k : ℝ)))).integrableOn
      (integrable_const _).integrableOn (measurableSet_treeCylinder T o x) fun ω _ ↦
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (mul_le_mul_of_nonneg_left
          (show (T.treeBusemann o ω y : ℝ) ≤ T.dist o y by
            exact_mod_cast (le_abs_self _).trans (T.abs_treeBusemann_le o ω y)) hα)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])
  rw [cylinderBusemannAvg_def]
  exact (mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hpos.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul])
@[simp] theorem cylinderBusemannAvg_root {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (α : ℝ) (y : V) :
    T.cylinderBusemannAvg o q α o y = imaginarySphericalFun q (1 / 2 - α) (T.dist o y) := by
  let hprob := T.isProbabilityMeasure_harmonicMeasure (by omega) hTree hReg o
  simp [cylinderBusemannAvg_def, treeCylinder_self hTree, Measure.real,
    T.integral_rpow_treeBusemann hq hTree hReg o y α]
/-- Sphere sum of `cylinderBusemannAvg` around `o` at any cylinder center `x` ($2 \le q$). -/
theorem sum_levelFinset_cylinderBusemannAvg {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o x : V) (α : ℝ) (n : ℕ) :
    ∑ y ∈ hTree.levelFinset o n, T.cylinderBusemannAvg o q α x y =
      ((hTree.levelFinset o n).card : ℝ) * imaginarySphericalFun q (1 / 2 - α) n := by
  let hprob := T.isProbabilityMeasure_harmonicMeasure (by omega) hTree hReg o
  have hpos := harmonicMeasure_real_treeCylinder_pos T (by omega) hTree hReg o x
  simp only [cylinderBusemannAvg_def, ← mul_sum]
  rw [← integral_finsetSum _ fun y _ ↦ (T.integrable_comp_treeBusemann (by omega) hTree hReg o y
      (fun k : ℤ ↦ (q : ℝ) ^ (α * (k : ℝ)))).integrableOn]
  have hpt (ω : T.TreeBoundary) :
      ∑ y ∈ hTree.levelFinset o n, (q : ℝ) ^ (α * (T.treeBusemann o ω y : ℝ)) =
        ((hTree.levelFinset o n).card : ℝ) * imaginarySphericalFun q (1 / 2 - α) n := by
    simpa [T.treeBusemann_self] using T.sum_levelFinset_rpow_treeBusemann hq hTree hReg o o ω α n
  simp_rw [hpt]; rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
/-- Exact horocycle stabilization of `cylinderBusemannAvg` when `T.dist o y ≤ T.dist o x`
($1 \le q$). -/
theorem cylinderBusemannAvg_eq_of_dist_le {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) {o x y : V} (hle : T.dist o y ≤ T.dist o x) (α : ℝ) :
    T.cylinderBusemannAvg o q α x y = (q : ℝ) ^ (α * ((T.dist o x : ℝ) - (T.dist y x : ℝ))) := by
  let hprob := T.isProbabilityMeasure_harmonicMeasure hq hTree hReg o
  have hpos := harmonicMeasure_real_treeCylinder_pos T hq hTree hReg o x
  have heq : Set.EqOn (fun ω ↦ (q : ℝ) ^ (α * (T.treeBusemann o ω y : ℝ)))
      (fun _ ↦ (q : ℝ) ^ (α * ((T.dist o x : ℝ) - (T.dist y x : ℝ)))) (T.treeCylinder o x) :=
    fun ω hω ↦ by dsimp only; rw [treeBusemann_eq_of_mem_treeCylinder hTree hle hω]; push_cast; rfl
  rw [cylinderBusemannAvg_def, setIntegral_congr_fun (measurableSet_treeCylinder T o x) heq,
    setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
private lemma massKernel_le_expWeight {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (p : ℝ≥0∞) (x y : V) :
    massKernel T o q p x y ≤ T.expWeight o q p y := by
  dsimp [massKernel]; split_ifs with hlt
  · rw [T.expWeight_of_lt_two o q hlt]
    exact T.cylinderBusemannAvg_le_rpow hq hTree hReg o (by positivity) x y
  · rw [T.expWeight_of_two_le o q (le_of_not_gt hlt)]
    have hpos := sphericalFun_zero_pos hq (T.dist o x)
    refine (mul_le_mul_of_nonneg_left (T.sphericalFun_zero_dist_le hq hTree.connected o x y)
      (inv_nonneg.mpr hpos.le)).trans_eq ?_
    rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]; congr 1; ring
private lemma sum_levelFinset_massKernel {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (p : ℝ≥0∞) (x : V) (n : ℕ) :
    ∑ y ∈ hTree.levelFinset o n, massKernel T o q p x y =
      ((hTree.levelFinset o n).card : ℝ) * imaginarySphericalFun q (treeDeltaExponent p) n := by
  dsimp [massKernel]; split_ifs with hlt
  · rw [T.sum_levelFinset_cylinderBusemannAvg hq hTree hReg o x (1 / p.toReal) n,
      treeDeltaExponent_eq_neg_sphericalExponent hlt.le, imaginarySphericalFun_neg,
      sphericalExponent_def]
  · rw [← mul_sum, T.sum_levelFinset_sphericalFun_dist (by omega) hTree hReg o x o 0 n,
      T.dist_comm (u := x) (v := o), treeDeltaExponent_of_two_le (le_of_not_gt hlt),
      imaginarySphericalFun_zero_param]
    linear_combination ((hTree.levelFinset o n).card : ℝ) * sphericalFun q 0 n *
      inv_mul_cancel₀ (sphericalFun_zero_pos (q := q) (by omega) (T.dist o x)).ne'
@[simp] theorem massFunction_root {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (p : ℝ≥0∞) (f : V → ℝ) :
    T.massFunction o q p f o =
      ∑' y : V, f y * imaginarySphericalFun q (treeDeltaExponent p) (T.dist o y) := by
  rw [massFunction_def]; split_ifs with hlt
  · simp_rw [treeDeltaExponent_eq_neg_sphericalExponent hlt.le,
      T.cylinderBusemannAvg_root hq hTree hReg o, imaginarySphericalFun_neg, sphericalExponent_def]
  · simp [treeDeltaExponent_of_two_le (le_of_not_gt hlt)]
@[simp] theorem altCritMassFunction_root {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (f : V → ℝ) :
    T.altCritMassFunction o q f o = ∑' y : V, f y * sphericalFun q 0 (T.dist o y) := by
  simp [altCritMassFunction_def, T.cylinderBusemannAvg_root hq hTree hReg o]
/-- Pointwise boundedness $|M_p f(x)| \le \|f\|_{\ell^1(w_p)}$ (`\label{eq:massfct1to2}`,
`\label{eq:massfct>2}`, $1 \le q$). -/
theorem abs_massFunction_le_tsum_expWeight {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (p : ℝ≥0∞) {f : V → ℝ}
    (hf : T.HasExpWeightSummable o q p f) (x : V) :
    |T.massFunction o q p f x| ≤ ∑' y : V, |f y| * T.expWeight o q p y := by
  rw [massFunction_eq_tsum_massKernel]
  have hdom (y : V) : |f y * massKernel T o q p x y| ≤ |f y| * T.expWeight o q p y := by
    rw [abs_mul, abs_of_nonneg (massKernel_nonneg T hq o p x y)]
    exact mul_le_mul_of_nonneg_left (massKernel_le_expWeight T hq hTree hReg o p x y) (abs_nonneg _)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hdom hf
  exact (abs_tsum_le_tsum_abs hsum).trans (Summable.tsum_le_tsum hdom hsum hf)
/-- `T.massFunction o q p f` belongs to $\ell^\infty(V)$ for all $f \in \ell^1(w_p)$. -/
theorem memℓp_infty_massFunction {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (p : ℝ≥0∞) {f : V → ℝ}
    (hf : T.HasExpWeightSummable o q p f) : Memℓp (T.massFunction o q p f) ∞ :=
  memℓp_infty ⟨∑' y : V, |f y| * T.expWeight o q p y, Set.forall_mem_range.mpr fun x ↦ by
    simpa only [Real.norm_eq_abs] using T.abs_massFunction_le_tsum_expWeight hq hTree hReg o p hf x⟩
/-- Linearity of `massFunction` under subtraction on $\ell^1(w_p)$. -/
theorem massFunction_sub_of_hasExpWeightSummable {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (p : ℝ≥0∞) {f g : V → ℝ}
    (hf : T.HasExpWeightSummable o q p f) (hg : T.HasExpWeightSummable o q p g) (x : V) :
    T.massFunction o q p (f - g) x = T.massFunction o q p f x - T.massFunction o q p g x := by
  have hsum_fn {h : V → ℝ} (hh : T.HasExpWeightSummable o q p h) :
      Summable fun y : V ↦ h y * massKernel T o q p x y :=
    (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun y ↦ by
      rw [abs_mul, abs_of_nonneg (massKernel_nonneg T hq o p x y)]
      exact mul_le_mul_of_nonneg_left (massKernel_le_expWeight T hq hTree hReg o p x y)
        (abs_nonneg _)) hh).of_abs
  simp only [massFunction_eq_tsum_massKernel, Pi.sub_apply, sub_mul]
  exact (hsum_fn hf).tsum_sub (hsum_fn hg)
/-- Uniform $\ell^\infty$ contraction $|M_p f(x) - M_p g(x)| \le \|f - g\|_{\ell^1(w_p)}$ on
$\ell^1(w_p)$ ($1 \le q$). -/
theorem abs_massFunction_sub_le_tsum_expWeight {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (p : ℝ≥0∞) {f g : V → ℝ}
    (hf : T.HasExpWeightSummable o q p f) (hg : T.HasExpWeightSummable o q p g) (x : V) :
    |T.massFunction o q p f x - T.massFunction o q p g x| ≤
      ∑' y : V, |f y - g y| * T.expWeight o q p y := by
  rw [← T.massFunction_sub_of_hasExpWeightSummable hq hTree hReg o p hf hg x]
  exact T.abs_massFunction_le_tsum_expWeight hq hTree hReg o p (hf.sub hq hg) x
/-- **Radial constancy of the $p$-mass function**: for radial $f \in \ell^1_{\delta_p}(\mathcal{T})$
($2 \le q$), $M_p f(x) = \sum_{y \in V} f(y) \varphi_{i\delta_p}(d(o, y))$ for all $x \in V$. -/
theorem massFunction_eq_of_isRadial {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (p : ℝ≥0∞) {f : V → ℝ}
    (hf_rad : T.IsRadial o f) (hf : T.HasSphericalWeightSummable o q p f) (x : V) :
    T.massFunction o q p f x =
      ∑' y : V, f y * imaginarySphericalFun q (treeDeltaExponent p) (T.dist o y) := by
  rw [massFunction_eq_tsum_massKernel]
  exact (summable_and_tsum_of_isRadial_kernel T hTree o (massKernel_nonneg T (by omega) o p x)
    (fun n ↦ (imaginarySphericalFun_pos hq _ n).le)
    (sum_levelFinset_massKernel T hq hTree hReg o p x) hf_rad hf).2
/-- At $p = 1$, for radial $f \in \ell^1(V)$, $M_1 f(x) = \sum_{y \in V} f(y)$ ($2 \le q$). -/
theorem massFunction_one_eq_tsum_of_isRadial {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {f : V → ℝ} (hf_rad : T.IsRadial o f)
    (hf : Summable fun y : V ↦ |f y|) (x : V) : T.massFunction o q 1 f x = ∑' y : V, f y := by
  rw [T.massFunction_eq_of_isRadial hq hTree hReg o 1 hf_rad
    ((T.hasSphericalWeightSummable_one_iff hq o f).mpr hf) x]
  simp_rw [treeDeltaExponent_one, imaginarySphericalFun_half hq, mul_one]
/-- Radial contraction $|M_p f(x) - M_p g(x)| \le \mathcal{H}(|f - g|)(i\delta_p)$ for radial
$f, g \in \ell^1_{\delta_p}(\mathcal{T})$ (`\label{thm:9}`, $2 \le q$). -/
theorem abs_massFunction_sub_le_of_isRadial {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (p : ℝ≥0∞) {f g : V → ℝ}
    (hf_rad : T.IsRadial o f) (hf : T.HasSphericalWeightSummable o q p f)
    (hg_rad : T.IsRadial o g) (hg : T.HasSphericalWeightSummable o q p g) (x : V) :
    |T.massFunction o q p f x - T.massFunction o q p g x| ≤
      ∑' y : V, |f y - g y| * imaginarySphericalFun q (treeDeltaExponent p) (T.dist o y) := by
  let Φ := imaginarySphericalFun q (treeDeltaExponent p)
  have hΦ (n : ℕ) : 0 ≤ Φ n := (imaginarySphericalFun_pos hq _ n).le
  have hfn {h : V → ℝ} (hh : T.HasSphericalWeightSummable o q p h) :
      Summable fun y : V ↦ h y * Φ (T.dist o y) :=
    (hh.congr fun y ↦ (show |h y * Φ (T.dist o y)| = |h y| * Φ (T.dist o y) by
      rw [abs_mul, abs_of_nonneg (hΦ _)]).symm).of_abs
  have hsub : Summable fun y : V ↦ |(f y - g y) * Φ (T.dist o y)| :=
    (hf.sub hq hg).congr fun y ↦ by rw [Pi.sub_apply, abs_mul, abs_of_nonneg (hΦ _)]
  rw [T.massFunction_eq_of_isRadial hq hTree hReg o p hf_rad hf x,
    T.massFunction_eq_of_isRadial hq hTree hReg o p hg_rad hg x]
  change |∑' y : V, f y * Φ (T.dist o y) - ∑' y : V, g y * Φ (T.dist o y)| ≤ _
  rw [← (hfn hf).tsum_sub (hfn hg), show (fun y ↦ f y * Φ (T.dist o y) - g y * Φ (T.dist o y)) =
    fun y ↦ (f y - g y) * Φ (T.dist o y) by ext; ring]
  exact (abs_tsum_le_tsum_abs hsub).trans_eq <|
    tsum_congr fun _ ↦ by rw [abs_mul, abs_of_nonneg (hΦ _)]
/-- For radial $f \in \ell^1_{\delta_2}(\mathcal{T})$, `altCritMassFunction` is globally constant
and equal to `massFunction` at $p = 2$ (`\label{eq:M2}`, $2 \le q$). -/
theorem altCritMassFunction_eq_of_isRadial {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {f : V → ℝ} (hf_rad : T.IsRadial o f)
    (hf : T.HasSphericalWeightSummable o q 2 f) (x : V) :
    T.altCritMassFunction o q f x = (∑' y : V, f y * sphericalFun q 0 (T.dist o y)) ∧
      T.altCritMassFunction o q f x = T.massFunction o q 2 f x := by
  have hf0 : Summable fun y : V ↦ |f y| * sphericalFun q 0 (T.dist o y) := by
    simpa [hasSphericalWeightSummable_def] using hf
  have h1 : T.altCritMassFunction o q f x = ∑' y : V, f y * sphericalFun q 0 (T.dist o y) := by
    rw [altCritMassFunction_def]
    refine (summable_and_tsum_of_isRadial_kernel T hTree o (T.cylinderBusemannAvg_nonneg o q _ x)
      (fun n ↦ (sphericalFun_zero_pos (by omega) n).le) (fun n ↦ ?_) hf_rad hf0).2
    simpa using T.sum_levelFinset_cylinderBusemannAvg hq hTree hReg o x (1 / 2) n
  refine ⟨h1, h1.trans ?_⟩; rw [T.massFunction_eq_of_isRadial hq hTree hReg o 2 hf_rad hf x]; simp
/-- Point-mass non-coincidence at $p = 2$ (`\label{eq:M2}`): for $2 \le q$ and `T.Adj o y`, the two
critical mass formulas on $\delta_y$ disagree at `y` ($(q + 1) / (2 \sqrt{q}) \ne \sqrt{q}$). -/
theorem massFunction_two_single_ne_altCritMassFunction [DecidableEq V] {q : ℕ} (hq : 2 ≤ q)
    (hTree : T.IsTree) (hReg : T.IsRegularOfDegree (q + 1)) {o y : V} (hadj : T.Adj o y) :
    T.massFunction o q 2 (Pi.single y 1) y ≠ T.altCritMassFunction o q (Pi.single y 1) y := by
  have hd : T.dist o y = 1 := T.dist_eq_one_iff_adj.mpr hadj
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hm1 : T.massFunction o q 2 (Pi.single y 1) y = ((q : ℝ) + 1) / (2 * Real.sqrt q) := by
    rw [T.massFunction_of_two_le o q le_rfl,
      tsum_eq_single y fun z hz ↦ by simp [Pi.single_eq_of_ne hz], Pi.single_eq_same, one_mul,
      T.dist_self, sphericalFun_zero_dist, mul_one, hd, sphericalFun_one (by omega) 0,
      realSphericalEigenvalue_zero]
    exact inv_div _ _
  have hm2 : T.altCritMassFunction o q (Pi.single y 1) y = Real.sqrt q := by
    rw [altCritMassFunction_def, tsum_eq_single y fun z hz ↦ by simp [Pi.single_eq_of_ne hz],
      Pi.single_eq_same, one_mul, T.cylinderBusemannAvg_eq_of_dist_le (by omega) hTree hReg le_rfl,
      T.dist_self, hd]; simp [Real.sqrt_eq_rpow]
  rw [hm1, hm2]; intro heq
  have hmul : (q : ℝ) + 1 = 2 * (Real.sqrt q * Real.sqrt q) := by
    field_simp [hsq.ne'] at heq; linarith
  rw [Real.mul_self_sqrt hq0.le] at hmul; linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
/-- Strict inclusion $\ell^1(w_p) \subsetneq \ell^1_{\delta_p, \mathrm{rad}}(\mathcal{T})$ on every
$(q + 1)$-regular homogeneous tree ($2 \le q$, $1 \le p \le \infty$). -/
theorem exists_isRadial_hasSphericalWeightSummable_not_hasExpWeightSummable {q : ℕ} (hq : 2 ≤ q)
    (hTree : T.IsTree) (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ f : V → ℝ, T.IsRadial o f ∧ T.HasSphericalWeightSummable o q p f ∧
      ¬ T.HasExpWeightSummable o q p f := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  let γ : ℝ := 1 / 2 + treeDeltaExponent p
  have hγ_half : 1 / 2 ≤ γ := le_add_of_nonneg_right (treeDeltaExponent_mem_Icc hp).1
  let g (n : ℕ) : ℝ := (((hTree.levelFinset o n).card : ℝ) * (q : ℝ) ^ (γ * (n : ℝ)))⁻¹
  let f (x : V) : ℝ := g (T.dist o x)
  have hg_nn (n : ℕ) : 0 ≤ g n := inv_nonneg.mpr (by positivity)
  refine ⟨f, T.isRadial_comp_dist o g, ?_, ?_⟩
  · rw [hasSphericalWeightSummable_def, T.summable_iff_summable_sum_levelFinset_of_nonneg hTree o
      fun _ ↦ mul_nonneg (abs_nonneg _) (imaginarySphericalFun_pos hq _ _).le]
    refine Summable.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦
        mul_nonneg (abs_nonneg _) (imaginarySphericalFun_pos hq _ _).le) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (Real.rpow_nonneg hq0.le _)
        (Real.rpow_lt_one_of_one_lt_of_neg hq1 (by norm_num : -(1 / 2 : ℝ) < 0)))
    have hc_pos := card_levelFinset_pos T (by omega) hTree hReg o n
    rw [sum_levelFinset_const_of_eq T hTree o n (c := g n * imaginarySphericalFun q
        (treeDeltaExponent p) n) fun y hd ↦ by dsimp [f]; rw [hd, abs_of_nonneg (hg_nn n)],
      ← mul_assoc]
    refine (mul_le_of_le_one_right (by positivity)
      (imaginarySphericalFun_le_one hq (abs_treeDeltaExponent_le_half hp) n)).trans ?_
    rw [show ((hTree.levelFinset o n).card : ℝ) * g n = ((q : ℝ) ^ (γ * (n : ℝ)))⁻¹ by
        dsimp [g]; rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul],
      ← Real.rpow_neg hq0.le, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    exact Real.rpow_le_rpow_of_exponent_le hq1.le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  · rw [hasExpWeightSummable_def, T.summable_iff_summable_sum_levelFinset_of_nonneg hTree o
      fun y ↦ mul_nonneg (abs_nonneg _) (T.expWeight_pos (by omega) o p y).le]
    intro hsum
    have hsphere_eq (n : ℕ) :
        ∑ y ∈ hTree.levelFinset o n, |f y| * T.expWeight o q p y = (1 : ℝ) := by
      have hc_pos := card_levelFinset_pos T (by omega) hTree hReg o n
      have hqn_pos : (0 : ℝ) < (q : ℝ) ^ (γ * (n : ℝ)) := Real.rpow_pos_of_pos hq0 _
      rw [sum_levelFinset_const_of_eq T hTree o n (c := g n * (q : ℝ) ^ (γ * (n : ℝ)))
        fun y hd ↦ by dsimp [f, γ]; rw [expWeight_eq_rpow_treeDeltaExponent, hd,
          abs_of_nonneg (hg_nn n)]]
      dsimp [g]; field_simp [hc_pos.ne', hqn_pos.ne']
    exact (by simp : ¬ Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0))
      (hsum.congr hsphere_eq).tendsto_atTop_zero
end MassFunctionTheorems
/-- Concrete non-vacuity witness on the $3$-regular homogeneous tree `regularTreeBranchGraph 2`
($q = 2$): verifies `IsTree`, `IsRegularOfDegree 3`, positivity of `kunzeSteinConst`, strict
inclusion $\ell^1(w_p) \subsetneq \ell^1_{\delta_p, \mathrm{rad}}$, and point-mass non-coincidence
at $p = 2$. -/
theorem exists_witness_regularTreeBranchGraph_two :
    (regularTreeBranchGraph 2).IsTree ∧ (regularTreeBranchGraph 2).IsRegularOfDegree 3 ∧
      0 < (regularTreeBranchGraph 2).kunzeSteinConst .base 2 3 ∧
      (∃ f : RegularTreeBranch 2 → ℝ, (regularTreeBranchGraph 2).IsRadial .base f ∧
        (regularTreeBranchGraph 2).HasSphericalWeightSummable .base 2 2 f ∧
        ¬ (regularTreeBranchGraph 2).HasExpWeightSummable .base 2 2 f) ∧
      ∃ y : RegularTreeBranch 2,
        (regularTreeBranchGraph 2).massFunction .base 2 2 (Pi.single y 1) y ≠
          (regularTreeBranchGraph 2).altCritMassFunction .base 2 (Pi.single y 1) y := by
  have hTree : (regularTreeBranchGraph 2).IsTree := isTree_regularTreeGraph 3
  have hReg : (regularTreeBranchGraph 2).IsRegularOfDegree 3 := degree_regularTreeGraph 3
  exact ⟨hTree, hReg,
    (regularTreeBranchGraph 2).kunzeSteinConst_pos (by omega) hTree hReg .base (by norm_num),
    (regularTreeBranchGraph 2).exists_isRadial_hasSphericalWeightSummable_not_hasExpWeightSummable
      (by omega) hTree hReg .base (by norm_num),
    .branch 0 [], (regularTreeBranchGraph 2).massFunction_two_single_ne_altCritMassFunction
      (by omega) hTree hReg (by simp [regularTreeBranchGraph_adj])⟩
end SimpleGraph
end
