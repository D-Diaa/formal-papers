module

public import PaperLib.Probability.TreeHeatKernel.BesselAsymptotics
public import PaperLib.Probability.TreeHeatKernel.Boundary
public import PaperLib.Probability.TreeHeatKernel.Spherical
public import PaperLib.Probability.TreeHeatKernel.HeatSemigroup

/-!
# Identification of the Continuous-Time Tree Heat Kernel with the CMS Profile

Identification of the operator-defined continuous-time heat kernel `SimpleGraph.graphHeatKernel` on
an arbitrary $(q + 1)$-regular tree (`2 ≤ q`) with the Cowling–Meda–Setti (CMS) radial profile
`ProbabilityTheory.treeHeatKernelProfile`, bridged to `PaperLib.Lattice.heatKernel (1 / 2)` via
`Lattice.contSrw1D_eq_latticeHeatKernel`.

## Main declarations

* `Lattice.contSrw1D_eq_latticeHeatKernel`, `Lattice.contSrw_one_eq_latticeHeatKernel`:
  identifications of `TauCeti.Probability.contSrw1D` and `TauCeti.Probability.contSrw 1` with
  `PaperLib.Lattice.heatKernel (1 / 2)`.
* `SimpleGraph.graphMeanOp_sphericalFun_dist`: radial eigenfunction identity
  $(M \varphi_\lambda(d(o, \cdot)))(x) = \gamma(\lambda) \varphi_\lambda(d(o, x))$ (`1 ≤ q`).
* `SimpleGraph.graphHeatKernel_eq_spectralIntegral`: Plancherel spherical Fourier inversion formula
  for `SimpleGraph.graphHeatKernel t x y` (`2 ≤ q`, all `t : ℝ`).
* `SimpleGraph.graphHeatKernel_eq_treeHeatKernelProfile`: exact identification
  `T.graphHeatKernel t x y = treeHeatKernelProfile q t (T.dist x y)` (`2 ≤ q`, `0 < t`).
* `SimpleGraph.graphHeatKernel_eq_besselDiff`,
  `SimpleGraph.graphHeatKernel_eq_latticeHeatKernel_diff`,
  `SimpleGraph.graphHeatKernel_eq_latticeHeatKernel_series`: Bessel-difference and 1D lattice heat
  kernel series representations of `SimpleGraph.graphHeatKernel`.
* `SimpleGraph.graphHeatKernel_two_sided_bounds`,
  `SimpleGraph.graphHeatKernel_two_sided_bounds_dist`: global two-sided bounds on
  `SimpleGraph.graphHeatKernel` in ground-spherical and distance-exponential forms.
* `SimpleGraph.tsum_treeHeatKernelProfile_mul_eq_graphHeatSemigroup`: radial kernel representation
  of `SimpleGraph.graphHeatSemigroup` on $\ell^p(V)$.
* `SimpleGraph.cubicTree_graphHeatKernel_identification_witness`: non-vacuity witness on the cubic
  tree `SimpleGraph.regularTreeGraph 3` (`q = 2`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Real BigOperators

namespace Lattice

/-- Identification of `TauCeti.Probability.contSrw1D s j` with
`PaperLib.Lattice.heatKernel (1 / 2) j s` for all `s : ℝ` and `j : ℤ`. -/
theorem contSrw1D_eq_latticeHeatKernel (s : ℝ) (j : ℤ) :
    TauCeti.Probability.contSrw1D s j = PaperLib.Lattice.heatKernel (1 / 2) j s := by
  rw [TauCeti.Probability.contSrw1D_eq_exp_mul_besselI, PaperLib.Lattice.heatKernel_def,
    show -2 * (1 / 2 : ℝ) * s = -s by ring, show 2 * (1 / 2 : ℝ) * s = s by ring]
  congr 1; obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · simp [Int.natAbs_natCast]
  · rw [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Real.besselI_neg_int, Int.cast_natCast]

/-- Identification of the 1D specialization `TauCeti.Probability.contSrw 1 s (fun _ ↦ j)` with
`PaperLib.Lattice.heatKernel (1 / 2) j s`. -/
theorem contSrw_one_eq_latticeHeatKernel (j : ℤ) (s : ℝ) :
    TauCeti.Probability.contSrw 1 s (fun _ ↦ j) = PaperLib.Lattice.heatKernel (1 / 2) j s := by
  rw [TauCeti.Probability.contSrw_def]; simp [contSrw1D_eq_latticeHeatKernel]

end Lattice

namespace SimpleGraph

private lemma continuous_realSphericalEigenvalue {q : ℕ} :
    Continuous (realSphericalEigenvalue q) := by
  rw [funext (realSphericalEigenvalue_def q)]; fun_prop

private lemma continuous_plancherelDensity_param {q : ℕ} (hq : 2 ≤ q) :
    Continuous (plancherelDensity q) := by
  rw [funext (plancherelDensity_def q)]
  exact Continuous.div (by fun_prop) (by fun_prop) fun lam ↦ by
    simpa [mul_assoc] using (plancherelDenom_pos hq (lam * Real.log q)).ne'

private lemma spherical_plancherel_le {q : ℕ} (hq : 2 ≤ q) (lam : ℝ) (m : ℕ) :
    |sphericalFun q lam m| * plancherelDensity q lam ≤
      sphericalFun q 0 m * (4 * ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : plancherelDensity q lam ≤ 4 * ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 := by
    rw [plancherelDensity_eq_sin_cos]; set θ := lam * Real.log q
    have hd : ((q : ℝ) - 1) ^ 2 ≤ ((q : ℝ) + 1) ^ 2 * Real.sin θ ^ 2 +
        ((q : ℝ) - 1) ^ 2 * Real.cos θ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
    have hs : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hs (by positivity))
      (sq_pos_of_pos (by linarith)) hd).trans_eq (by ring)
  have hphi := abs_sphericalFun_le (q := q) (by omega) lam m
  exact mul_le_mul hphi hden (plancherelDensity_nonneg hq lam) ((abs_nonneg _).trans hphi)

private lemma abs_realSphericalEigenvalue_le_one {q : ℕ} (hq : 1 ≤ q) (lam : ℝ) :
    |realSphericalEigenvalue q lam| ≤ 1 := by
  rw [realSphericalEigenvalue_def, abs_mul, abs_of_nonneg (by positivity)]
  have hc : 2 * Real.sqrt q / ((q : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr
    (by nlinarith [sq_nonneg (Real.sqrt q - 1), Real.sq_sqrt (Nat.cast_nonneg q)])
  exact (mul_le_mul hc (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private def spectralWalkCoeff (q n m : ℕ) : ℝ :=
  ((q : ℝ) * Real.log q / (2 * Real.pi * (q + 1))) * ∫ lam in (0 : ℝ)..(Real.pi / Real.log q),
    (realSphericalEigenvalue q lam) ^ n * sphericalFun q lam m * plancherelDensity q lam

private lemma spectralWalkCoeff_zero {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    spectralWalkCoeff q 0 m = if m = 0 then 1 else 0 := by
  have hq1 : 1 ≤ q := by omega
  let tseq : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have ht_pos (j : ℕ) : 0 < tseq j := by dsimp [tseq]; positivity
  have ht_lim : Tendsto tseq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let B : ℝ := sphericalFun q 0 m * (4 * ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2)
  have hspec : Tendsto (fun j ↦ treeHeatKernelProfile q (tseq j) m)
      atTop (𝓝 (spectralWalkCoeff q 0 m)) := by
    rw [funext fun j ↦ treeHeatKernelProfile_eq_spectralIntegral hq (ht_pos j) m]
    refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_
      intervalIntegrable_const ?_).const_mul _
    · exact Eventually.of_forall fun _ ↦ (((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_realSphericalEigenvalue))).mul
        (continuous_sphericalFun q m)).mul
          (continuous_plancherelDensity_param hq)).aestronglyMeasurable
    · refine Eventually.of_forall fun j ↦ ae_of_all _ fun lam _ ↦ ?_
      have heig := (abs_le.mp (abs_realSphericalEigenvalue_le_one hq1 lam)).2
      have hexp : Real.exp (-tseq j * (1 - realSphericalEigenvalue q lam)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht_pos j])
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (plancherelDensity_nonneg hq lam), mul_assoc]
      exact (mul_le_mul hexp (spherical_plancherel_le hq lam m)
        (mul_nonneg (abs_nonneg _) (plancherelDensity_nonneg hq lam)) zero_le_one).trans_eq
        (one_mul B)
    · refine ae_of_all _ fun lam _ ↦ ?_
      have h1 := (Real.continuous_exp.tendsto 0).comp
        (by simpa using ht_lim.neg.mul_const (1 - realSphericalEigenvalue q lam))
      rw [Real.exp_zero] at h1
      simpa [pow_zero] using
        (h1.mul_const (sphericalFun q lam m)).mul_const (plancherelDensity q lam)
  have hlat : Tendsto (fun j ↦ treeHeatKernelProfile q (tseq j) m)
      atTop (𝓝 (if m = 0 then 1 else 0)) := by
    rw [funext fun j ↦ treeHeatKernelProfile_eq_contSrw1D_diff hq (ht_pos j) m]
    have hu_lim : Tendsto (fun j ↦ treeDiffusivity q (tseq j)) atTop (𝓝 0) := by
      rw [funext fun j ↦ treeDiffusivity_def q (tseq j)]
      simpa using ht_lim.const_mul (realSphericalEigenvalue q 0)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have htsum_lim := tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (inv_nonneg.mpr hq_pos.le)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < q by omega)))).mul_left (2 : ℝ))
      (fun k : ℕ ↦
        (((TauCeti.Probability.continuous_contSrw1D (m + 2 * k : ℕ)).continuousAt.tendsto.comp
          hu_lim).sub ((TauCeti.Probability.continuous_contSrw1D
            (m + 2 * k + 2 : ℕ)).continuousAt.tendsto.comp hu_lim)).const_mul
              ((q : ℝ) ^ (-(k : ℝ))))
      (Eventually.of_forall fun j k ↦ by
        have hu_nn := (treeDiffusivity_pos hq1 (ht_pos j)).le
        dsimp only [Function.comp_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq_pos _),
          Real.rpow_neg hq_pos.le, Real.rpow_natCast, ← inv_pow, mul_comm (2 : ℝ)]
        refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩)
          (pow_nonneg (inv_nonneg.mpr hq_pos.le) k)
        · linarith [TauCeti.Probability.contSrw1D_nonneg hu_nn (m + 2 * k : ℕ),
            TauCeti.Probability.contSrw1D_le_one hu_nn (m + 2 * k + 2 : ℕ)]
        · linarith [TauCeti.Probability.contSrw1D_le_one hu_nn (m + 2 * k : ℕ),
            TauCeti.Probability.contSrw1D_nonneg hu_nn (m + 2 * k + 2 : ℕ)])
    have hval0 : (∑' k : ℕ, (q : ℝ) ^ (-(k : ℝ)) *
        (TauCeti.Probability.contSrw1D 0 (m + 2 * k : ℕ) -
          TauCeti.Probability.contSrw1D 0 (m + 2 * k + 2 : ℕ))) = if m = 0 then 1 else 0 := by
      simp only [TauCeti.Probability.contSrw1D_zero_time, Nat.cast_eq_zero]
      by_cases hm : m = 0
      · subst hm; simp only [↓reduceIte, zero_add]; rw [tsum_eq_single 0]; · norm_num
        · intro k hk; simp [hk]
      · rw [ite_eq_right hm]; refine (tsum_congr fun k ↦ ?_).trans tsum_zero
        rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, mul_zero]
    rw [hval0] at htsum_lim
    have hexp_lim : Tendsto (fun j ↦ Real.exp (-(1 - realSphericalEigenvalue q 0) * tseq j) *
        (q : ℝ) ^ (-(m : ℝ) / 2)) atTop (𝓝 ((q : ℝ) ^ (-(m : ℝ) / 2))) := by
      simpa using ((Real.continuous_exp.tendsto 0).comp
        (by simpa using ht_lim.const_mul (-(1 - realSphericalEigenvalue q 0)))).mul_const _
    refine (hexp_lim.mul htsum_lim).trans ?_; by_cases hm : m = 0 <;> simp [hm]
  exact tendsto_nhds_unique hspec hlat

private lemma neighborFinset_eq_insert_parent {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] [DecidableEq V] (hTree : T.IsTree) {o u : V} (hu : u ≠ o) :
    T.neighborFinset u = insert (hTree.treeParent o u) (hTree.childrenFinset o u) := by
  ext w; simp only [mem_neighborFinset, Finset.mem_insert, hTree.mem_childrenFinset_iff]
  exact ⟨fun hadj ↦ ((hTree.adj_iff_isChild_or_isChild (o := o)).mp hadj).elim Or.inr
    fun hp ↦ Or.inl (hTree.isAncestor_treeParent_of_isChild hp).symm,
    fun h ↦ h.elim (fun h' ↦ h' ▸ (hTree.adj_treeParent hu).symm) IsTree.IsChild.adj⟩

private lemma card_childrenFinset_ne_root {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) {o u : V} (hu : u ≠ o) :
    (hTree.childrenFinset o u).card = q := by
  classical
  have hdeg := (T.card_neighborFinset_eq_degree u).trans (hReg u)
  have hpar : hTree.treeParent o u ∉ hTree.childrenFinset o u := fun hc ↦
    (hTree.isChild_treeParent hu).ne <| hTree.isAncestor_antisymm
      (hTree.isChild_treeParent hu).isAncestor (hTree.mem_childrenFinset_iff.mp hc).isAncestor
  rw [neighborFinset_eq_insert_parent hTree hu, Finset.card_insert_of_notMem hpar] at hdeg; omega

variable {V : Type*} (T : SimpleGraph V) [∀ v, Fintype (T.neighborSet v)]

private lemma graphMeanOp_comp_dist {q : ℕ} (hTree : T.IsTree) (hReg : T.IsRegularOfDegree (q + 1))
    (o : V) (g : ℕ → ℝ) (x : V) :
    T.graphMeanOp (fun z ↦ g (T.dist o z)) x = if T.dist o x = 0 then g 1
      else ((q : ℝ) / (q + 1)) * g (T.dist o x + 1) + (1 / ((q : ℝ) + 1)) * g (T.dist o x - 1) := by
  classical
  have hcard : ((T.neighborFinset x).card : ℝ) = (q : ℝ) + 1 := by
    exact_mod_cast (T.card_neighborFinset_eq_degree x).trans (hReg x)
  have hqp1 : (q : ℝ) + 1 ≠ 0 := by positivity
  by_cases hxo : x = o
  · subst hxo; rw [T.dist_self]; simp only [↓reduceIte]; rw [T.graphMeanOp_def, hcard]
    rw [Finset.sum_congr rfl fun y hy ↦ by
      rw [T.dist_eq_one_iff_adj.mpr ((T.mem_neighborFinset x y).mp hy)],
      Finset.sum_const, nsmul_eq_mul, hcard, inv_mul_cancel_left₀ hqp1]
  · have hdp : 0 < T.dist o x := hTree.connected.pos_dist_of_ne (Ne.symm hxo)
    have hpar : hTree.treeParent o x ∉ hTree.childrenFinset o x := fun hc ↦
      (hTree.isChild_treeParent hxo).ne <| hTree.isAncestor_antisymm
        (hTree.isChild_treeParent hxo).isAncestor (hTree.mem_childrenFinset_iff.mp hc).isAncestor
    rw [ite_eq_right hdp.ne', T.graphMeanOp_def, hcard, neighborFinset_eq_insert_parent hTree hxo,
      Finset.sum_insert hpar]
    have hpd : T.dist o (hTree.treeParent o x) = T.dist o x - 1 := by
      have hp := (hTree.isChild_iff_adj_and_dist_eq.mp (hTree.isChild_treeParent hxo)).2; omega
    rw [hpd, Finset.sum_congr rfl fun y hy ↦ by
        rw [(hTree.isChild_iff_adj_and_dist_eq.mp (hTree.mem_childrenFinset_iff.mp hy)).2],
      Finset.sum_const, nsmul_eq_mul, card_childrenFinset_ne_root hTree hReg hxo]
    field_simp [hqp1]; ring

/-- Radial eigenfunction property of `sphericalFun` under `T.graphMeanOp` on a $(q + 1)$-regular
tree (`1 ≤ q`). -/
theorem graphMeanOp_sphericalFun_dist {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (lam : ℝ) (x : V) :
    T.graphMeanOp (fun z ↦ sphericalFun q lam (T.dist o z)) x =
      realSphericalEigenvalue q lam * sphericalFun q lam (T.dist o x) := by
  rw [graphMeanOp_comp_dist T hTree hReg o _ x]
  by_cases hn : T.dist o x = 0
  · rw [hn]; simp [sphericalFun_one hq]
  · rw [ite_eq_right hn]; exact sphericalFun_recurrence hq lam (Nat.one_le_iff_ne_zero.mpr hn)

private lemma walkKernel_eq_spectralWalkCoeff {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (n : ℕ) (x : V) :
    T.walkKernel n x o = spectralWalkCoeff q n (T.dist o x) := by
  classical
  have hint (k m : ℕ) : IntervalIntegrable
      (fun lam ↦ (realSphericalEigenvalue q lam) ^ k * sphericalFun q lam m *
        plancherelDensity q lam) volume 0 (Real.pi / Real.log q) :=
    (((continuous_realSphericalEigenvalue (q := q).pow k).mul
      (continuous_sphericalFun q m)).mul
        (continuous_plancherelDensity_param hq)).intervalIntegrable 0 (Real.pi / Real.log q)
  induction n generalizing x with
  | zero =>
    rw [T.walkKernel_zero, spectralWalkCoeff_zero hq]
    simp [hTree.connected.dist_eq_zero_iff, eq_comm]
  | succ n ih =>
    rw [T.walkKernel_succ, ← T.graphMeanOp_def, funext ih, graphMeanOp_comp_dist T hTree hReg o _ x]
    by_cases hn0 : T.dist o x = 0
    · rw [hn0]; simp only [↓reduceIte]; dsimp [spectralWalkCoeff]; congr 1
      exact intervalIntegral.integral_congr fun lam _ ↦ by
        rw [sphericalFun_one (by omega), sphericalFun_zero_dist, pow_succ, mul_one]
    · rw [ite_eq_right hn0]; dsimp [spectralWalkCoeff]
      set c : ℝ := (q : ℝ) * Real.log q / (2 * Real.pi * (q + 1))
      rw [show ∀ a I₁ b I₂ : ℝ, a * (c * I₁) + b * (c * I₂) = c * (a * I₁ + b * I₂) from
        fun _ _ _ _ ↦ by ring]; congr 1
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hint n (T.dist o x + 1)).const_mul _)
          ((hint n (T.dist o x - 1)).const_mul _)]
      exact intervalIntegral.integral_congr fun lam _ ↦ by
        linear_combination ((realSphericalEigenvalue q lam) ^ n * plancherelDensity q lam) *
          sphericalFun_recurrence (q := q) (by omega) lam (Nat.one_le_iff_ne_zero.mpr hn0)

/-- **Spherical Fourier inversion formula for `SimpleGraph.graphHeatKernel`**
(`\label{inversionT}`). -/
theorem graphHeatKernel_eq_spectralIntegral {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (t : ℝ) (x y : V) :
    T.graphHeatKernel t x y = ((q : ℝ) * Real.log q / (2 * Real.pi * (q + 1))) *
      ∫ lam in (0 : ℝ)..(Real.pi / Real.log q),
        Real.exp (-t * (1 - realSphericalEigenvalue q lam)) *
          sphericalFun q lam (T.dist x y) * plancherelDensity q lam := by
  have hb_nn : (0 : ℝ) ≤ Real.pi / Real.log q :=
    div_nonneg Real.pi_pos.le (Real.log_pos (by exact_mod_cast (show 1 < q by omega))).le
  rw [T.graphHeatKernel_def]
  simp_rw [fun n : ℕ ↦ (T.walkKernel_symm hReg n x y).trans
    (walkKernel_eq_spectralWalkCoeff T hq hTree hReg x n y)]
  let F : ℕ → ℝ → ℝ := fun n lam ↦ (t ^ n / (n.factorial : ℝ)) *
    ((realSphericalEigenvalue q lam) ^ n * sphericalFun q lam (T.dist x y) *
      plancherelDensity q lam)
  have hFc (n : ℕ) : Continuous (F n) := continuous_const.mul
    (((continuous_realSphericalEigenvalue.pow n).mul (continuous_sphericalFun q (T.dist x y))).mul
      (continuous_plancherelDensity_param hq))
  let B : ℝ := sphericalFun q 0 (T.dist x y) * (4 * ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2)
  have hFb (n : ℕ) (lam : ℝ) : ‖F n lam‖ ≤ (|t| ^ n / (n.factorial : ℝ)) * B := by
    rw [Real.norm_eq_abs]; dsimp only [F]; rw [abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_mul,
      abs_mul, abs_pow, abs_of_nonneg (plancherelDensity_nonneg hq lam), mul_assoc (_ ^ n)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (mul_le_mul
      (pow_le_one₀ (abs_nonneg _) (abs_realSphericalEigenvalue_le_one (by omega) lam))
      (spherical_plancherel_le hq lam (T.dist x y))
      (mul_nonneg (abs_nonneg _) (plancherelDensity_nonneg hq lam)) zero_le_one).trans_eq
      (one_mul B)
  have hswap : (∑' n : ℕ, ∫ lam in (0 : ℝ)..(Real.pi / Real.log q), F n lam) =
      ∫ lam in (0 : ℝ)..(Real.pi / Real.log q), ∑' n : ℕ, F n lam := by
    simp_rw [intervalIntegral.integral_of_le hb_nn]
    exact integral_tsum_of_summable_integral_norm (fun n ↦ (hFc n).integrableOn_Ioc)
      ((((Real.summable_pow_div_factorial |t|).mul_right B).mul_left
        (Real.pi / Real.log q)).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        fun n ↦ (setIntegral_mono_on ((hFc n).norm.integrableOn_Ioc)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
          (fun lam _ ↦ hFb n lam)).trans_eq (by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hb_nn, smul_eq_mul]))
  simp_rw [fun n : ℕ ↦ show (t ^ n / (n.factorial : ℝ)) * spectralWalkCoeff q n (T.dist x y) =
      ((q : ℝ) * Real.log q / (2 * Real.pi * (q + 1))) *
        ∫ lam in (0 : ℝ)..(Real.pi / Real.log q), F n lam by
    dsimp [spectralWalkCoeff, F]; rw [← mul_assoc, mul_comm (t ^ n / (n.factorial : ℝ)), mul_assoc,
      ← intervalIntegral.integral_const_mul], tsum_mul_left, hswap]
  rw [← mul_assoc, mul_comm (Real.exp (-t)), mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun lam _ ↦ ?_
  have hexp_sum : HasSum (fun n : ℕ ↦ (t * realSphericalEigenvalue q lam) ^ n / (n.factorial : ℝ))
      (Real.exp (t * realSphericalEigenvalue q lam)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp _
  rw [((hexp_sum.mul_right
      (sphericalFun q lam (T.dist x y) * plancherelDensity q lam)).tsum_eq.symm.trans
    (tsum_congr fun n ↦ by dsimp [F]; rw [mul_pow]; ring)).symm, ← mul_assoc, ← Real.exp_add,
    show -t + t * realSphericalEigenvalue q lam = -t * (1 - realSphericalEigenvalue q lam) by ring]
  ring

/-- **Identification of `SimpleGraph.graphHeatKernel` with `treeHeatKernelProfile`** (`t > 0`). -/
theorem graphHeatKernel_eq_treeHeatKernelProfile {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) {t : ℝ} (ht : 0 < t) (x y : V) :
    T.graphHeatKernel t x y = treeHeatKernelProfile q t (T.dist x y) := by
  rw [T.graphHeatKernel_eq_spectralIntegral hq hTree hReg t x y,
    treeHeatKernelProfile_eq_spectralIntegral hq ht (T.dist x y)]

/-- **Bessel-difference series for `SimpleGraph.graphHeatKernel`** (`\label{heatkernel}` (i)). -/
theorem graphHeatKernel_eq_besselDiff {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) {t : ℝ} (ht : 0 < t) (x y : V) :
    T.graphHeatKernel t x y = Real.exp (-t) * (q : ℝ) ^ (-(T.dist x y : ℝ) / 2) *
      ∑' k : ℕ, (q : ℝ) ^ (-(k : ℝ)) *
        (Real.besselI ((T.dist x y + 2 * k : ℕ) : ℝ) (treeDiffusivity q t) -
          Real.besselI ((T.dist x y + 2 * k + 2 : ℕ) : ℝ) (treeDiffusivity q t)) := by
  rw [T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht x y,
    treeHeatKernelProfile_eq_besselDiff hq ht]

/-- **Lattice heat kernel difference series for `graphHeatKernel`** (`\label{heatkernel}` (i)). -/
theorem graphHeatKernel_eq_latticeHeatKernel_diff {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) {t : ℝ} (ht : 0 < t) (x y : V) :
    T.graphHeatKernel t x y = Real.exp (-(1 - realSphericalEigenvalue q 0) * t) *
      (q : ℝ) ^ (-(T.dist x y : ℝ) / 2) * ∑' k : ℕ, (q : ℝ) ^ (-(k : ℝ)) *
        (PaperLib.Lattice.heatKernel (1 / 2) (T.dist x y + 2 * k : ℕ) (treeDiffusivity q t) -
          PaperLib.Lattice.heatKernel (1 / 2) (T.dist x y + 2 * k + 2 : ℕ)
            (treeDiffusivity q t)) := by
  rw [T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht x y,
    treeHeatKernelProfile_eq_contSrw1D_diff hq ht]
  simp_rw [Lattice.contSrw1D_eq_latticeHeatKernel]

/-- **Positive-term lattice series for `graphHeatKernel`** (`\label{heatkernel}` (ii)). -/
theorem graphHeatKernel_eq_latticeHeatKernel_series {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) {t : ℝ} (ht : 0 < t) (x y : V) :
    T.graphHeatKernel t x y = (2 * Real.exp (-(1 - realSphericalEigenvalue q 0) * t) /
      treeDiffusivity q t) * (q : ℝ) ^ (-(T.dist x y : ℝ) / 2) *
        ∑' k : ℕ, (q : ℝ) ^ (-(k : ℝ)) * ((T.dist x y + 2 * k + 1 : ℕ) : ℝ) *
          PaperLib.Lattice.heatKernel (1 / 2) (T.dist x y + 2 * k + 1 : ℕ)
            (treeDiffusivity q t) := by
  rw [T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht x y,
    treeHeatKernelProfile_eq_contSrw1D_series hq ht]
  simp_rw [Lattice.contSrw1D_eq_latticeHeatKernel]

/-- **Global two-sided bounds on `graphHeatKernel` in ground-spherical form**
(`\label{heatkernel}` (iii) and `\label{eq:phi0_asympt}`). -/
theorem graphHeatKernel_two_sided_bounds {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) {t : ℝ} (ht : 0 < t) (x y : V) :
    ((q + 1 : ℝ) / Real.sqrt q) * (Real.exp (-(1 - realSphericalEigenvalue q 0) * t) / t) *
        sphericalFun q 0 (T.dist x y) *
        PaperLib.Lattice.heatKernel (1 / 2) (T.dist x y + 1 : ℕ) (treeDiffusivity q t) ≤
        T.graphHeatKernel t x y ∧
    T.graphHeatKernel t x y ≤ (Real.sqrt q * ((q : ℝ) + 1) ^ 3 / ((q : ℝ) - 1) ^ 3) *
        (Real.exp (-(1 - realSphericalEigenvalue q 0) * t) / t) * sphericalFun q 0 (T.dist x y) *
        PaperLib.Lattice.heatKernel (1 / 2) (T.dist x y + 1 : ℕ) (treeDiffusivity q t) := by
  rw [T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht x y,
    ← Lattice.contSrw1D_eq_latticeHeatKernel]
  exact treeHeatKernelProfile_two_sided_bounds_contSrw1D hq ht (T.dist x y)

/-- **Global two-sided bounds on `graphHeatKernel` in `(1 + d(x, y)) q^{-d(x, y)/2}` form**
(`\label{heatkernel}` (iii)). -/
theorem graphHeatKernel_two_sided_bounds_dist {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) {t : ℝ} (ht : 0 < t) (x y : V) :
    ((q + 1 : ℝ) / Real.sqrt q) * (Real.exp (-(1 - realSphericalEigenvalue q 0) * t) / t) *
        ((1 + (T.dist x y : ℝ)) * (q : ℝ) ^ (-(T.dist x y : ℝ) / 2)) *
        PaperLib.Lattice.heatKernel (1 / 2) (T.dist x y + 1 : ℕ) (treeDiffusivity q t) ≤
        T.graphHeatKernel t x y ∧
    T.graphHeatKernel t x y ≤ ((q : ℝ) * ((q : ℝ) + 1) ^ 2 / (Real.sqrt q * ((q : ℝ) - 1) ^ 2)) *
        (Real.exp (-(1 - realSphericalEigenvalue q 0) * t) / t) *
        ((1 + (T.dist x y : ℝ)) * (q : ℝ) ^ (-(T.dist x y : ℝ) / 2)) *
        PaperLib.Lattice.heatKernel (1 / 2) (T.dist x y + 1 : ℕ) (treeDiffusivity q t) := by
  rw [T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht x y]
  have hlat : Real.exp (-(1 - realSphericalEigenvalue q 0) * t) / t *
      PaperLib.Lattice.heatKernel (1 / 2) (T.dist x y + 1 : ℕ) (treeDiffusivity q t) =
      (Real.exp (-t) / t) * Real.besselI ((T.dist x y + 1 : ℕ) : ℝ) (treeDiffusivity q t) := by
    rw [PaperLib.Lattice.heatKernel_def, treeDiffusivity_def]
    have hexp : Real.exp (-(1 - realSphericalEigenvalue q 0) * t) *
        Real.exp (-2 * (1 / 2 : ℝ) * (realSphericalEigenvalue q 0 * t)) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show 2 * (1 / 2 : ℝ) * (realSphericalEigenvalue q 0 * t) =
      realSphericalEigenvalue q 0 * t by ring, Int.cast_natCast]
    linear_combination (Real.besselI ((T.dist x y + 1 : ℕ) : ℝ)
      (realSphericalEigenvalue q 0 * t) / t) * hexp
  obtain ⟨hlb, hub⟩ := treeHeatKernelProfile_two_sided_bounds hq ht (T.dist x y)
  exact ⟨(by linear_combination (((q + 1 : ℝ) / Real.sqrt q) *
      ((1 + (T.dist x y : ℝ)) * (q : ℝ) ^ (-(T.dist x y : ℝ) / 2))) * hlat : _ = _).le.trans hlb,
    hub.trans (by linear_combination -(((q : ℝ) * ((q : ℝ) + 1) ^ 2 /
      (Real.sqrt q * ((q : ℝ) - 1) ^ 2)) *
        ((1 + (T.dist x y : ℝ)) * (q : ℝ) ^ (-(T.dist x y : ℝ) / 2))) * hlat : _ = _).le⟩

/-- Radial kernel expansion of `T.graphHeatSemigroup hReg p t f x` via `treeHeatKernelProfile`
(`\label{thm:thk-kernel-properties}`). -/
theorem tsum_treeHeatKernelProfile_mul_eq_graphHeatSemigroup {q : ℕ} (hq : 2 ≤ q)
    (hTree : T.IsTree) (hReg : T.IsRegularOfDegree (q + 1)) (p : ℝ≥0∞) [Fact (1 ≤ p)] {t : ℝ}
    (ht : 0 < t) (f : lp (fun _ : V ↦ ℝ) p) (x : V) :
    (∑' y : V, f y * treeHeatKernelProfile q t (T.dist x y)) =
      T.graphHeatSemigroup hReg p t f x := by
  rw [← T.tsum_graphHeatSemigroup hReg p t f x]
  exact tsum_congr fun y ↦ by
    rw [T.graphHeatKernel_eq_treeHeatKernelProfile hq hTree hReg ht x y, mul_comm]

/-- Non-vacuity witness on the cubic tree `SimpleGraph.regularTreeGraph 3` (`q = 2`). -/
theorem cubicTree_graphHeatKernel_identification_witness :
    Nontrivial (RegularTreeVertex 3) ∧
      ∀ {t : ℝ}, 0 < t → ∀ x y : RegularTreeVertex 3,
        (regularTreeGraph 3).graphHeatKernel t x y =
          treeHeatKernelProfile 2 t ((regularTreeGraph 3).dist x y) := by
  refine ⟨⟨⟨RegularTreeBranch.base, RegularTreeBranch.branch 0 [], nofun⟩⟩, fun {t} ht x y ↦ ?_⟩
  classical
  exact (regularTreeGraph 3).graphHeatKernel_eq_treeHeatKernelProfile le_rfl
    (isTree_regularTreeGraph 3) (isRegularOfDegree_regularTreeGraph 3) ht x y

end SimpleGraph

end
