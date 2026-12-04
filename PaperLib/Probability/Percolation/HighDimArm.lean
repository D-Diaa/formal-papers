/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Percolation.SphereRadius

import PaperLib.Probability.Percolation.PhaseDichotomy

/-!
# One-Arm Percolation Sphere Comparison and Low-Dimensional Sharpness

Building on `PaperLib.Probability.Percolation.SphereRadius` and
`PaperLib.Probability.Percolation.PhaseDichotomy`, this module establishes unconditional
shortest-path lower bounds across all dimensions $d \ge 1$, comparison inclusions between
graph-distance ($\ell_1$) spheres and $\ell_\infty$ spheres on the nearest-neighbor integer
lattice `SimpleGraph.intLatticeGraph d`, and low-dimensional hypothesis-sharpness counterexamples
in dimensions $d = 0$ and $d = 1$, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Unconditional shortest-path and critical lower bounds for all $d \ge 1$**:
   `SimpleGraph.pow_le_bondSphereTheta_of_nonempty`,
   `SimpleGraph.intLatticeGraph_graphDistSphere_nonempty`,
   `SimpleGraph.pow_le_intLatticeGraph_bondSphereTheta`,
   `SimpleGraph.intLatticeGraph_bondSphereTheta_pos`,
   `SimpleGraph.intLatticeGraph_critical_bondSphereTheta_pos`, and
   `SimpleGraph.pow_one_div_le_intLatticeGraph_critical_bondSphereTheta`.
2. **Comparison between $\ell_1$ (graph-distance) and $\ell_\infty$ spheres on $\mathbb{Z}^d$**:
   `SimpleGraph.bondReachSetEvent_intLInfSphere_subset_graphDistSphere`,
   `SimpleGraph.bondReachSetEvent_graphDistSphere_subset_intLInfSphere`,
   `SimpleGraph.bondMeasure_real_intLInfSphere_le_bondSphereTheta`, and
   `SimpleGraph.bondSphereTheta_le_bondMeasure_real_intLInfSphere`.
3. **Hypothesis-sharpness counterexamples in low dimensions ($d = 0$ and $d = 1$)**:
   `SimpleGraph.intLatticeGraph_zero_graphDistSphere_eq_empty`,
   `SimpleGraph.intLatticeGraph_zero_bondSphereTheta_eq_zero`,
   `SimpleGraph.intLatticeGraph_one_critical_bondSphereTheta`,
   `SimpleGraph.not_exists_critical_oneArm_upper_dim_one`,
   `SimpleGraph.not_exists_subcritical_oneArm_upper_dim_one`,
   `SimpleGraph.not_exists_critical_oneArm_lower_dim_zero`, and
   `SimpleGraph.not_exists_subcritical_oneArm_lower_dim_zero`.

## Main results

- `SimpleGraph.pow_le_intLatticeGraph_bondSphereTheta`,
  `SimpleGraph.pow_one_div_le_intLatticeGraph_critical_bondSphereTheta`: unconditional $p^n$ and
  $(2d - 1)^{-n}$ lower bounds on $\theta_n(\mathbb{Z}^d, x, p)$ and
  $\theta_n(\mathbb{Z}^d, x, p_c)$.
- `SimpleGraph.bondReachSetEvent_intLInfSphere_subset_graphDistSphere`,
  `SimpleGraph.bondReachSetEvent_graphDistSphere_subset_intLInfSphere`: $\ell_\infty$-sphere and
  $\ell_1$-sphere reachability inclusions on $\mathbb{Z}^d$.
- `SimpleGraph.not_exists_critical_oneArm_upper_dim_one`,
  `SimpleGraph.not_exists_subcritical_oneArm_upper_dim_one`,
  `SimpleGraph.not_exists_critical_oneArm_lower_dim_zero`,
  `SimpleGraph.not_exists_subcritical_oneArm_lower_dim_zero`: low-dimensional counterexamples
  demonstrating the failure of high-dimensional mean-field one-arm bounds in dimensions
  $d \in \{0, 1\}$.

## References

- G. Grimmett, *Percolation*, Springer, 1999, `doi:10.1007/978-3-662-03981-6`.
- B. Bollobás and O. Riordan, *Percolation*, Cambridge University Press, 2006,
  `doi:10.1017/cbo9781139167383`.
- M. Aizenman and D. J. Barsky, *Sharpness of the phase transition in percolation models*,
  Communications in Mathematical Physics (1987), `doi:10.1007/bf01212322`.
- E. H. Lieb, *A refinement of Simon's correlation inequality*, Communications in Mathematical
  Physics (1980), `doi:10.1007/bf01982712`.

## Tags

percolation, integer lattice, one-arm probability, sphere comparison
-/

public section

namespace SimpleGraph

open Combinatorics.Grid MeasureTheory

/-! ### Unconditional shortest-path and critical lower bounds -/

section RayLowerBounds

/-- On any simple graph $G$, if the distance-$n$ sphere around $v$ is nonempty and $p \in [0, 1]$,
then $p^n \le \theta_n(G, v, p)$. -/
theorem pow_le_bondSphereTheta_of_nonempty {V : Type*} (G : SimpleGraph V) {v : V} {n : ℕ}
    (hS : (G.graphDistSphere v n).Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    p ^ n ≤ G.bondSphereTheta v n p := by
  obtain ⟨u, hu⟩ := hS
  let q : unitInterval := ⟨p, hp⟩
  have hpow : p ^ n ≤ G.bondTwoPoint q v u := by
    simpa only [hu.2] using G.pow_dist_le_bondTwoPoint q hu.1
  refine hpow.trans ?_
  rw [G.bondTwoPoint_def, G.bondSphereTheta_of_mem_Icc v n hp]
  exact measureReal_mono fun _ hω ↦ ⟨u, hu, hω⟩

/-- For every dimension $d \ge 1$, vertex $x \in \mathbb{Z}^d$, and radius $n \in \mathbb{N}$, the
graph-distance sphere `(intLatticeGraph d).graphDistSphere x n` is nonempty. -/
theorem intLatticeGraph_graphDistSphere_nonempty {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ) (n : ℕ) :
    ((intLatticeGraph d).graphDistSphere x n).Nonempty := by
  refine ⟨x + intAxisPoint d ⟨0, hd⟩ (n : ℤ), ?_⟩
  rw [intLatticeGraph_graphDistSphere_eq]
  exact add_intAxisPoint_mem_intL1Sphere x ⟨0, hd⟩ n

/-- **Unconditional ray lower bound on $\mathbb{Z}^d$**: for every dimension $d \ge 1$, vertex
$x \in \mathbb{Z}^d$, radius $n \in \mathbb{N}$, and parameter $p \in [0, 1]$,
$p^n \le \theta_n(\mathbb{Z}^d, x, p)$. -/
theorem pow_le_intLatticeGraph_bondSphereTheta {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ) (n : ℕ)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    p ^ n ≤ (intLatticeGraph d).bondSphereTheta x n p :=
  (intLatticeGraph d).pow_le_bondSphereTheta_of_nonempty
    (intLatticeGraph_graphDistSphere_nonempty hd x n) hp

/-- For every dimension $d \ge 1$, vertex $x \in \mathbb{Z}^d$, radius $n \in \mathbb{N}$, and
parameter $p > 0$, the sphere connection probability $\theta_n(\mathbb{Z}^d, x, p)$ is strictly
positive. -/
theorem intLatticeGraph_bondSphereTheta_pos {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ) (n : ℕ)
    {p : ℝ} (hp : 0 < p) :
    0 < (intLatticeGraph d).bondSphereTheta x n p := by
  let q : ℝ := min p 1
  have hq_pos : 0 < q := lt_min hp zero_lt_one
  have hq_Icc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq_pos.le, min_le_right p 1⟩
  exact (pow_pos hq_pos n).trans_le
    ((pow_le_intLatticeGraph_bondSphereTheta hd x n hq_Icc).trans
      ((intLatticeGraph d).bondSphereTheta_mono x n (min_le_left p 1)))

/-- For every dimension $d \ge 1$, vertex $x \in \mathbb{Z}^d$, and radius $n \in \mathbb{N}$, the
critical sphere connection probability $\theta_n(\mathbb{Z}^d, x, p_c^{\mathrm{bond}}(\mathbb{Z}^d,
x))$ is strictly positive. -/
theorem intLatticeGraph_critical_bondSphereTheta_pos {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ)
    (n : ℕ) :
    0 < (intLatticeGraph d).bondSphereTheta x n ((intLatticeGraph d).bondCritProb x) := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < 1 / (2 * (d : ℝ) - 1) := div_pos zero_lt_one (by linarith)
  exact intLatticeGraph_bondSphereTheta_pos hd x n
    (hpos.trans_le (one_div_two_mul_sub_one_le_intLatticeGraph_bondCritProb hd x))

/-- **Unconditional Hammersley-ray critical lower bound on $\mathbb{Z}^d$**: for every dimension
$d \ge 2$, vertex $x \in \mathbb{Z}^d$, and radius $n \in \mathbb{N}$,
$(1 / (2d - 1))^n \le \theta_n(\mathbb{Z}^d, x, p_c^{\mathrm{bond}}(\mathbb{Z}^d, x))$. -/
theorem pow_one_div_le_intLatticeGraph_critical_bondSphereTheta {d : ℕ} (hd : 2 ≤ d)
    (x : Fin d → ℤ) (n : ℕ) :
    (1 / (2 * (d : ℝ) - 1)) ^ n ≤
      (intLatticeGraph d).bondSphereTheta x n ((intLatticeGraph d).bondCritProb x) := by
  have hd1 : 1 ≤ d := by omega
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr_Icc : (1 : ℝ) / (2 * (d : ℝ) - 1) ∈ Set.Icc 0 1 :=
    ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  exact (pow_le_intLatticeGraph_bondSphereTheta hd1 x n hr_Icc).trans
    ((intLatticeGraph d).bondSphereTheta_mono x n
      (one_div_two_mul_sub_one_le_intLatticeGraph_bondCritProb hd1 x))

end RayLowerBounds

/-! ### Comparison between $\ell_1$ (graph-distance) and $\ell_\infty$ spheres on $\mathbb{Z}^d$ -/

section SphereComparison

/-- On $\mathbb{Z}^d$, reaching the $\ell_\infty$ sphere `intLInfSphere x n` of radius $n$ implies
reaching the graph-distance ($\ell_1$) sphere `(intLatticeGraph d).graphDistSphere x n`. -/
theorem bondReachSetEvent_intLInfSphere_subset_graphDistSphere (d : ℕ) (x : Fin d → ℤ) (n : ℕ) :
    (intLatticeGraph d).bondReachSetEvent x
      (Combinatorics.Grid.intLInfSphere x n : Set (Fin d → ℤ)) ⊆
      (intLatticeGraph d).bondReachSetEvent x ((intLatticeGraph d).graphDistSphere x n) := by
  rintro ω ⟨z, hz, hrz⟩
  have hn : n ≤ (intLatticeGraph d).dist x z := by
    rw [intLatticeGraph_dist_eq_intL1Dist, ← mem_intLInfSphere.mp hz]
    exact intLInfDist_le_intL1Dist x z
  exact (intLatticeGraph d).mem_bondReachSetEvent_graphDistSphere_of_reachable hrz hn

/-- On $\mathbb{Z}^d$ with $d \ge 1$ and $n \ge d$, reaching the graph-distance ($\ell_1$) sphere
`(intLatticeGraph d).graphDistSphere x n` implies reaching the $\ell_\infty$ sphere
`intLInfSphere x (n / d)`. -/
theorem bondReachSetEvent_graphDistSphere_subset_intLInfSphere {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d → ℤ) {n : ℕ} (hn : d ≤ n) :
    (intLatticeGraph d).bondReachSetEvent x ((intLatticeGraph d).graphDistSphere x n) ⊆
      (intLatticeGraph d).bondReachSetEvent x
        (Combinatorics.Grid.intLInfSphere x (n / d) : Set (Fin d → ℤ)) := by
  classical
  rintro ω ⟨z, hz, ⟨w⟩⟩
  have hdiv_pos : 1 ≤ n / d := Nat.div_pos hn hd
  have hdiv_le : n / d ≤ intLInfDist x z := by
    have hmul : n ≤ d * intLInfDist x z := by
      have hz1 : intL1Dist x z = n := by
        simpa only [intLatticeGraph_graphDistSphere_eq, Finset.mem_coe, mem_intL1Sphere] using hz
      exact hz1 ▸ intL1Dist_le_mul_intLInfDist x z
    exact (Nat.div_le_div_right hmul).trans_eq (Nat.mul_div_right _ hd)
  have hstep : ∀ ⦃u y : Fin d → ℤ⦄, ((intLatticeGraph d).bondOpenGraph ω).Adj u y →
      intLInfDist x y ≤ intLInfDist x u + 1 :=
    fun _ _ hadj ↦ intLInfDist_le_add_one_of_adj x hadj.1.symm
  obtain ⟨_, b, _, _, hb_supp, _, _, hfb⟩ :=
    Walk.exists_dart_of_step_le_one hstep w (r := n / d - 1) (by simp) (by omega)
  refine ⟨b, ?_, ⟨w.takeUntil b hb_supp⟩⟩
  rw [Finset.mem_coe, mem_intLInfSphere]
  omega

/-- For every $d \in \mathbb{N}$, $x \in \mathbb{Z}^d$, $n \in \mathbb{N}$, and $p \in [0, 1]$,
the probability of reaching `intLInfSphere x n` is at most $\theta_n(\mathbb{Z}^d, x, p)$. -/
theorem bondMeasure_real_intLInfSphere_le_bondSphereTheta (d : ℕ) (x : Fin d → ℤ) (n : ℕ)
    (p : unitInterval) :
    ((intLatticeGraph d).bondMeasure p).real
      ((intLatticeGraph d).bondReachSetEvent x
        (Combinatorics.Grid.intLInfSphere x n : Set (Fin d → ℤ))) ≤
      (intLatticeGraph d).bondSphereTheta x n (p : ℝ) := by
  rw [(intLatticeGraph d).bondSphereTheta_coe x n p]
  exact measureReal_mono (bondReachSetEvent_intLInfSphere_subset_graphDistSphere d x n)

/-- For every $d \ge 1$, $x \in \mathbb{Z}^d$, $n \ge d$, and $p \in [0, 1]$,
$\theta_n(\mathbb{Z}^d, x, p)$ is bounded above by the probability of reaching
`intLInfSphere x (n / d)`. -/
theorem bondSphereTheta_le_bondMeasure_real_intLInfSphere {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ)
    {n : ℕ} (hn : d ≤ n) (p : unitInterval) :
    (intLatticeGraph d).bondSphereTheta x n (p : ℝ) ≤
      ((intLatticeGraph d).bondMeasure p).real
        ((intLatticeGraph d).bondReachSetEvent x
          (Combinatorics.Grid.intLInfSphere x (n / d) : Set (Fin d → ℤ))) := by
  rw [(intLatticeGraph d).bondSphereTheta_coe x n p]
  exact measureReal_mono (bondReachSetEvent_graphDistSphere_subset_intLInfSphere hd x hn)

end SphereComparison

/-! ### Low-dimensional hypothesis-sharpness counterexamples ($d = 0$ and $d = 1$) -/

section LowDimCounterexamples

private lemma lt_natCeil_add_one_sq (M : ℝ) : M < ((⌈M⌉₊ + 1 : ℕ) : ℝ) ^ 2 := by
  have hn_ge : (1 : ℝ) ≤ ((⌈M⌉₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left 1 ⌈M⌉₊
  have hM_lt : M < ((⌈M⌉₊ + 1 : ℕ) : ℝ) := by
    have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    push_cast
    linarith
  nlinarith

/-- On $\mathbb{Z}^0$, every positive-radius graph-distance sphere is empty. -/
@[simp]
theorem intLatticeGraph_zero_graphDistSphere_eq_empty (x : Fin 0 → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (intLatticeGraph 0).graphDistSphere x n = ∅ := by
  ext u
  simp only [mem_graphDistSphere, Set.mem_empty_iff_false, iff_false, not_and]
  intro _
  rw [Subsingleton.elim u x, dist_self]
  omega

/-- On $\mathbb{Z}^0$, $\theta_n(\mathbb{Z}^0, x, p) = 0$ for every $x \in \mathbb{Z}^0$,
$n \ge 1$, and $p \in \mathbb{R}$. -/
@[simp]
theorem intLatticeGraph_zero_bondSphereTheta_eq_zero (x : Fin 0 → ℤ) {n : ℕ} (hn : 1 ≤ n)
    (p : ℝ) :
    (intLatticeGraph 0).bondSphereTheta x n p = 0 := by
  rw [bondSphereTheta_def]
  split_ifs
  · rfl
  · rw [intLatticeGraph_zero_graphDistSphere_eq_empty x hn, bondReachSetEvent_empty,
      measureReal_empty]

/-- On $\mathbb{Z}^1$, $\theta_n(\mathbb{Z}^1, x, p_c^{\mathrm{bond}}(\mathbb{Z}^1, x)) = 1$ for
every $x \in \mathbb{Z}^1$ and $n \ge 1$. -/
theorem intLatticeGraph_one_critical_bondSphereTheta (x : Fin 1 → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (intLatticeGraph 1).bondSphereTheta x n ((intLatticeGraph 1).bondCritProb x) = 1 := by
  rw [intLatticeGraph_one_bondCritProb x,
    intLatticeGraph_one_bondSphereTheta x hn ⟨zero_le_one, le_rfl⟩]
  norm_num

/-- **Sharpness of high dimension ($d = 1$, critical upper bound)**: on $\mathbb{Z}^1$, there is no
constant $C > 0$ satisfying $\theta_n(\mathbb{Z}^1, 0, p_c^{\mathrm{bond}}(\mathbb{Z}^1, 0)) \le
C / n^2$ for all $n \ge 1$. -/
theorem not_exists_critical_oneArm_upper_dim_one :
    ¬ ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (intLatticeGraph 1).bondSphereTheta 0 n ((intLatticeGraph 1).bondCritProb 0) ≤
        C / (n : ℝ) ^ 2 := by
  rintro ⟨C, _, hbound⟩
  let n : ℕ := ⌈C⌉₊ + 1
  have hn : 1 ≤ n := Nat.le_add_left 1 ⌈C⌉₊
  have hC_lt_sq : C < (n : ℝ) ^ 2 := lt_natCeil_add_one_sq C
  have hle := hbound n hn
  rw [intLatticeGraph_one_critical_bondSphereTheta 0 hn] at hle
  have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hsq_le : 1 * (n : ℝ) ^ 2 ≤ C := (le_div_iff₀ hsq_pos).mp hle
  linarith

/-- **Sharpness of high dimension ($d = 1$, subcritical near-critical upper bound)**: on
$\mathbb{Z}^1$, there do not exist constants $c, C, \varepsilon_0 > 0$ such that
$\theta_n(\mathbb{Z}^1, 0, p_c^{\mathrm{bond}}(\mathbb{Z}^1, 0) - \varepsilon) \le
\frac{C}{n^2} \exp(-c \varepsilon^{1/2} n)$ for all $\varepsilon \in (0, \varepsilon_0)$ and
$n \ge 1$. -/
theorem not_exists_subcritical_oneArm_upper_dim_one :
    ¬ ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ n : ℕ, 1 ≤ n →
        (intLatticeGraph 1).bondSphereTheta 0 n ((intLatticeGraph 1).bondCritProb 0 - ε) ≤
          C / (n : ℝ) ^ 2 * Real.exp (-c * ε ^ ((1 : ℝ) / 2) * (n : ℝ)) := by
  rintro ⟨c, hc, C, hC, ε₀, hε₀, hbound⟩
  -- Step 1: Choose $n \ge 1$ large enough that $C / n^2 < 1 / 2$.
  let n : ℕ := ⌈2 * C⌉₊ + 1
  have hn : 1 ≤ n := Nat.le_add_left 1 ⌈2 * C⌉₊
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2C_lt_sq : 2 * C < (n : ℝ) ^ 2 := lt_natCeil_add_one_sq (2 * C)
  have hdiv_lt : C / (n : ℝ) ^ 2 < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    linarith
  -- Step 2: Choose $\varepsilon \in (0, \varepsilon_0)$ with $n \varepsilon \le 1 / 2$, so
  -- $\theta_n(\mathbb{Z}^1, 0, 1 - \varepsilon) \ge (1 - \varepsilon)^n \ge 1 - n \varepsilon
  -- \ge 1 / 2$.
  let ε : ℝ := min (ε₀ / 2) (1 / (2 * (n : ℝ)))
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (div_pos zero_lt_one (by positivity))
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hε_le_inv : ε ≤ 1 / (2 * (n : ℝ)) := min_le_right _ _
  have hnε_le : (n : ℝ) * ε ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hε_le_inv hn_pos.le
    have hsimp : (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 := by field_simp [hn_pos.ne']
    linarith
  have hε_le_half : ε ≤ 1 / 2 := by nlinarith
  have hmem : 1 - ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hbern : (1 : ℝ) / 2 ≤ (1 - ε) ^ n := by
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -ε) n
    have h2 : (1 : ℝ) / 2 ≤ 1 + (n : ℝ) * (-ε) := by linarith
    simpa only [sub_eq_add_neg] using h2.trans h1
  have htheta_ge : (1 : ℝ) / 2 ≤
      (intLatticeGraph 1).bondSphereTheta 0 n ((intLatticeGraph 1).bondCritProb 0 - ε) := by
    rw [intLatticeGraph_one_bondCritProb 0]
    exact hbern.trans (pow_le_intLatticeGraph_bondSphereTheta le_rfl 0 n hmem)
  -- Step 3: Compare against the hypothesized upper bound, which is strictly below $1 / 2$.
  have hexp_le : Real.exp (-c * ε ^ ((1 : ℝ) / 2) * (n : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hrpow : 0 ≤ ε ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hε_pos.le _
    have hprod : 0 ≤ c * ε ^ ((1 : ℝ) / 2) * (n : ℝ) :=
      mul_nonneg (mul_nonneg hc.le hrpow) hn_pos.le
    linarith
  have hrhs_lt : C / (n : ℝ) ^ 2 * Real.exp (-c * ε ^ ((1 : ℝ) / 2) * (n : ℝ)) < 1 / 2 :=
    (mul_le_of_le_one_right (div_nonneg hC.le (by positivity)) hexp_le).trans_lt hdiv_lt
  linarith [hbound ε hε_pos hε_lt n hn]

/-- **Sharpness of high dimension ($d = 0$, critical lower bound)**: on $\mathbb{Z}^0$, there is no
constant $c > 0$ satisfying $c / n^2 \le \theta_n(\mathbb{Z}^0, 0, p_c^{\mathrm{bond}}(\mathbb{Z}^0,
0))$ for all $n \ge 1$. -/
theorem not_exists_critical_oneArm_lower_dim_zero :
    ¬ ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      c / (n : ℝ) ^ 2 ≤
        (intLatticeGraph 0).bondSphereTheta 0 n ((intLatticeGraph 0).bondCritProb 0) := by
  rintro ⟨c, hc, hbound⟩
  have hle := hbound 1 le_rfl
  rw [intLatticeGraph_zero_bondSphereTheta_eq_zero 0 le_rfl] at hle
  norm_num at hle
  linarith

/-- **Sharpness of high dimension ($d = 0$, subcritical near-critical lower bound)**: on
$\mathbb{Z}^0$, there do not exist constants $c, C, \varepsilon_0 > 0$ such that
$\frac{c}{n^2} \exp(-C \varepsilon^{1/2} n) \le
\theta_n(\mathbb{Z}^0, 0, p_c^{\mathrm{bond}}(\mathbb{Z}^0, 0) - \varepsilon)$ for all
$\varepsilon \in (0, \varepsilon_0)$ and $n \ge 1$. -/
theorem not_exists_subcritical_oneArm_lower_dim_zero :
    ¬ ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ n : ℕ, 1 ≤ n →
        c / (n : ℝ) ^ 2 * Real.exp (-C * ε ^ ((1 : ℝ) / 2) * (n : ℝ)) ≤
          (intLatticeGraph 0).bondSphereTheta 0 n ((intLatticeGraph 0).bondCritProb 0 - ε) := by
  rintro ⟨c, hc, C, _, ε₀, hε₀, hbound⟩
  have hle := hbound (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀) 1 le_rfl
  rw [intLatticeGraph_zero_bondSphereTheta_eq_zero 0 le_rfl] at hle
  have hpos : 0 < c / ((1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-C * (ε₀ / 2) ^ ((1 : ℝ) / 2) * ((1 : ℕ) : ℝ)) := by positivity
  linarith

end LowDimCounterexamples

end SimpleGraph
