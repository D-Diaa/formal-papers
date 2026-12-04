module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Discrete Monge–Ampère Equation and Maximum Principle on Integer Lattice Balls

Discrete Dirichlet Monge–Ampère existence/uniqueness theory (Perron's method) and the discrete
Aleksandrov–Bakelman–Pucci / Krylov / Lawler maximum principle on integer lattice $\ell^1$-balls
$D_n = \{x \in \mathbb{Z}^d : \|x\|_1 \le n\}$.

## Main declarations

* `PaperLib.ProbabilityTheory.latticeL1Norm`, `PaperLib.ProbabilityTheory.latticeBall`,
  `PaperLib.ProbabilityTheory.latticeSphere`, `PaperLib.ProbabilityTheory.latticeBallInterior`,
  `PaperLib.ProbabilityTheory.div_pow_le_card_latticeBall`
* `PaperLib.ProbabilityTheory.latticeSecondDiff`,
  `PaperLib.ProbabilityTheory.IsDiscreteConcaveOnBall`,
  `PaperLib.ProbabilityTheory.discreteMongeAmpere`,
  `PaperLib.ProbabilityTheory.weighted_sum_neg_secondDiff_ge_geomMean`,
  `PaperLib.ProbabilityTheory.sum_mul_neg_secondDiff_ge_geomMean`
* `PaperLib.ProbabilityTheory.IsMongeAmpereSupersolOnBall`,
  `PaperLib.ProbabilityTheory.mongeAmpereBarrier`,
  `PaperLib.ProbabilityTheory.exists_mongeAmpereSupersolOnBall`,
  `PaperLib.ProbabilityTheory.perronSol`,
  `PaperLib.ProbabilityTheory.isMongeAmpereSupersolOnBall_perronSol`,
  `PaperLib.ProbabilityTheory.abs_discreteMongeAmpere_perronSol_rpow_eq`,
  `PaperLib.ProbabilityTheory.le_on_latticeBall_of_discreteMongeAmpere_ge`,
  `PaperLib.ProbabilityTheory.eq_perronSol_on_latticeBall`
* `PaperLib.ProbabilityTheory.subdiffBox`,
  `PaperLib.ProbabilityTheory.volume_subdiffBox_of_concave`,
  `PaperLib.ProbabilityTheory.mem_subdiffBox_of_affine_touch`,
  `PaperLib.ProbabilityTheory.concavity_abp_max_le`,
  `PaperLib.ProbabilityTheory.perronSol_le_two_mul_radius_mul_lpNorm`,
  `PaperLib.ProbabilityTheory.exists_const_gt_one_perronSol_le_sq_radius_norm`
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Lattice $\ell^1$-Balls, Spheres, Interiors, and Volume Bounds -/

/-- The $\ell^1$-norm $\|x\|_1 = \sum_{i=1}^d |x_i|$ of a lattice vector `x : Fin d → ℤ`. -/
def latticeL1Norm {d : ℕ} (x : Fin d → ℤ) : ℕ := ∑ i : Fin d, (x i).natAbs

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.latticeL1Norm`. -/
theorem latticeL1Norm_def {d : ℕ} (x : Fin d → ℤ) :
    latticeL1Norm x = ∑ i : Fin d, (x i).natAbs := by rfl

@[simp, grind =] theorem latticeL1Norm_zero {d : ℕ} : latticeL1Norm (0 : Fin d → ℤ) = 0 := by
  simp [latticeL1Norm]

@[simp, grind =] theorem latticeL1Norm_neg {d : ℕ} (x : Fin d → ℤ) :
    latticeL1Norm (-x) = latticeL1Norm x := by simp [latticeL1Norm]

/-- Triangle inequality $\|x + y\|_1 \le \|x\|_1 + \|y\|_1$ for `latticeL1Norm`. -/
theorem latticeL1Norm_add_le {d : ℕ} (x y : Fin d → ℤ) :
    latticeL1Norm (x + y) ≤ latticeL1Norm x + latticeL1Norm y := by
  rw [latticeL1Norm_def, latticeL1Norm_def, latticeL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (x i) (y i)

@[simp, grind =] theorem latticeL1Norm_single {d : ℕ} (i : Fin d) (k : ℤ) :
    latticeL1Norm (Pi.single i k) = k.natAbs := by
  rw [latticeL1Norm_def, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
    fun hi ↦ absurd (Finset.mem_univ i) hi, Pi.single_eq_same]

private lemma cast_latticeL1Norm_eq_sum_abs {d : ℕ} (x : Fin d → ℤ) :
    (latticeL1Norm x : ℝ) = ∑ i : Fin d, |(x i : ℝ)| := by
  rw [latticeL1Norm_def, Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total 0 (x i) with h | h
  · rw [← Int.cast_natCast, Int.natAbs_of_nonneg h, abs_of_nonneg (by exact_mod_cast h)]
  · rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h, Int.cast_neg,
      abs_of_nonpos (by exact_mod_cast h)]

/-- The closed integer lattice $\ell^1$-ball $D_n = \{x \in \mathbb{Z}^d : \|x\|_1 \le n\}$. -/
def latticeBall (d n : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
    fun x ↦ latticeL1Norm x ≤ n

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.latticeBall`. -/
theorem latticeBall_def (d n : ℕ) :
    latticeBall d n = (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
      fun x ↦ latticeL1Norm x ≤ n := by rfl

@[simp, grind =] theorem mem_latticeBall {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeBall d n ↔ latticeL1Norm x ≤ n := by
  rw [latticeBall_def, Finset.mem_filter, and_iff_right_iff_imp]
  intro hx; rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
  have := (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (x j).natAbs) (Finset.mem_univ i)).trans hx
  omega

/-- The integer lattice $\ell^1$-sphere $\partial D_n = \{x \in \mathbb{Z}^d : \|x\|_1 = n\}$. -/
def latticeSphere (d n : ℕ) : Finset (Fin d → ℤ) :=
  (latticeBall d n).filter fun x ↦ latticeL1Norm x = n

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.latticeSphere`. -/
theorem latticeSphere_def (d n : ℕ) :
    latticeSphere d n = (latticeBall d n).filter fun x ↦ latticeL1Norm x = n := by rfl

@[simp, grind =] theorem mem_latticeSphere {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeSphere d n ↔ latticeL1Norm x = n := by
  rw [latticeSphere_def, Finset.mem_filter, mem_latticeBall, and_iff_right_iff_imp]; omega

/-- The interior $D_n^\circ = \{x \in \mathbb{Z}^d : \|x\|_1 < n\}$ of the lattice $\ell^1$-ball. -/
def latticeBallInterior (d n : ℕ) : Finset (Fin d → ℤ) :=
  (latticeBall d n).filter fun x ↦ latticeL1Norm x < n

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.latticeBallInterior`. -/
theorem latticeBallInterior_def (d n : ℕ) :
    latticeBallInterior d n = (latticeBall d n).filter fun x ↦ latticeL1Norm x < n := by rfl

@[simp, grind =] theorem mem_latticeBallInterior {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeBallInterior d n ↔ latticeL1Norm x < n := by
  rw [latticeBallInterior_def, Finset.mem_filter, mem_latticeBall, and_iff_right_iff_imp]; omega

private lemma latticeBall_nonempty (d n : ℕ) : (latticeBall d n).Nonempty := ⟨0, by simp⟩

/-- The interior $D_n^\circ$ and boundary sphere $\partial D_n$ are disjoint. -/
theorem disjoint_latticeBallInterior_latticeSphere (d n : ℕ) :
    Disjoint (latticeBallInterior d n) (latticeSphere d n) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  rw [mem_latticeBallInterior] at hx₁; rw [mem_latticeSphere] at hx₂; omega

/-- Partition of the closed lattice ball: $D_n^\circ \cup \partial D_n = D_n$. -/
theorem latticeBallInterior_union_latticeSphere (d n : ℕ) :
    latticeBallInterior d n ∪ latticeSphere d n = latticeBall d n := by
  ext x; simp only [Finset.mem_union, mem_latticeBallInterior, mem_latticeSphere, mem_latticeBall]
  omega

/-- Set-difference characterization $D_n \setminus \partial D_n = D_n^\circ$. -/
theorem latticeBallInterior_sdiff (d n : ℕ) :
    latticeBall d n \ latticeSphere d n = latticeBallInterior d n := by
  ext x; simp only [Finset.mem_sdiff, mem_latticeBall, mem_latticeSphere, mem_latticeBallInterior]
  omega

/-- Every positive unit neighbor $x + e_i$ of $x \in D_n^\circ$ belongs to $D_n$. -/
theorem add_single_mem_latticeBall_of_mem_interior {d n : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ latticeBallInterior d n) (i : Fin d) : x + Pi.single i 1 ∈ latticeBall d n := by
  rw [mem_latticeBallInterior] at hx; rw [mem_latticeBall]
  have hle := latticeL1Norm_add_le x (Pi.single i 1); rw [latticeL1Norm_single] at hle; omega

/-- Every negative unit neighbor $x - e_i$ of $x \in D_n^\circ$ belongs to $D_n$. -/
theorem sub_single_mem_latticeBall_of_mem_interior {d n : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ latticeBallInterior d n) (i : Fin d) : x - Pi.single i 1 ∈ latticeBall d n := by
  rw [mem_latticeBallInterior] at hx; rw [mem_latticeBall, sub_eq_add_neg]
  have hle := latticeL1Norm_add_le x (-Pi.single i 1)
  rw [latticeL1Norm_neg, latticeL1Norm_single] at hle; omega

private lemma card_latticeBall_le (d n : ℕ) : (latticeBall d n).card ≤ (2 * n + 1) ^ d := by
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1; omega

/-- Coordinate-cube lower bound $(n / d)^d \le |D_n|$ on the cardinality of $D_n$ for $d \ge 1$. -/
theorem div_pow_le_card_latticeBall {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ((n : ℝ) / (d : ℝ)) ^ d ≤ ((latticeBall d n).card : ℝ) := by
  let C : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (0 : ℤ) ((n / d : ℕ) : ℤ)
  have hsub : C ⊆ latticeBall d n := fun x hx ↦ by
    rw [Fintype.mem_piFinset] at hx; rw [mem_latticeBall, latticeL1Norm_def]
    have hcoord : ∀ i : Fin d, (x i).natAbs ≤ n / d := fun i ↦ by
      have hi := Finset.mem_Icc.mp (hx i); omega
    exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans
      ((by simp : ∑ _ : Fin d, (n / d) = d * (n / d)).trans_le (Nat.mul_div_le n d))
  have hcard : C.card = (n / d + 1) ^ d := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_le : (n : ℝ) / (d : ℝ) ≤ ((n / d + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    have h1 := Nat.div_add_mod n d; have h2 := Nat.mod_lt n (by omega : 0 < d)
    exact_mod_cast (by nlinarith : n < (n / d + 1) * d).le
  exact (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg n) hd_pos.le) hdiv_le d).trans
    (by rw [← Nat.cast_pow, ← hcard]; exact Nat.cast_le.mpr (Finset.card_le_card hsub))

/-! ### 2. Discrete Concavity, Monge–Ampère Operator, and Weighted AM–GM -/

/-- Second-order difference $\Delta_i z(x) = z(x + e_i) + z(x - e_i) - 2 z(x)$ along `i : Fin d`. -/
def latticeSecondDiff {d : ℕ} (i : Fin d) (z : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  z (x + Pi.single i 1) + z (x - Pi.single i 1) - 2 * z x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.latticeSecondDiff`. -/
theorem latticeSecondDiff_def {d : ℕ} (i : Fin d) (z : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    latticeSecondDiff i z x = z (x + Pi.single i 1) + z (x - Pi.single i 1) - 2 * z x := by rfl

/-- Discrete concavity on $D_n$: $z \ge 0$ on $D_n$ and $\Delta_i z \le 0$ on $D_n^\circ$. -/
def IsDiscreteConcaveOnBall (d n : ℕ) (z : (Fin d → ℤ) → ℝ) : Prop :=
  (∀ x ∈ latticeBall d n, 0 ≤ z x) ∧
    ∀ x ∈ latticeBallInterior d n, ∀ i : Fin d, latticeSecondDiff i z x ≤ 0

/-- Definitional expansion of `PaperLib.ProbabilityTheory.IsDiscreteConcaveOnBall`. -/
theorem isDiscreteConcaveOnBall_def (d n : ℕ) (z : (Fin d → ℤ) → ℝ) :
    IsDiscreteConcaveOnBall d n z ↔ (∀ x ∈ latticeBall d n, 0 ≤ z x) ∧
      ∀ x ∈ latticeBallInterior d n, ∀ i : Fin d, latticeSecondDiff i z x ≤ 0 := Iff.rfl

@[grind =] theorem isDiscreteConcaveOnBall_iff {d n : ℕ} {z : (Fin d → ℤ) → ℝ} :
    IsDiscreteConcaveOnBall d n z ↔ (∀ x ∈ latticeBall d n, 0 ≤ z x) ∧
      ∀ x ∈ latticeBallInterior d n, ∀ i : Fin d, latticeSecondDiff i z x ≤ 0 := Iff.rfl

/-- The discrete Monge–Ampère operator $M z(x) = \prod_{i=1}^d \Delta_i z(x)$ on $\mathbb{Z}^d$. -/
def discreteMongeAmpere {d : ℕ} (z : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  ∏ i : Fin d, latticeSecondDiff i z x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.discreteMongeAmpere`. -/
theorem discreteMongeAmpere_def {d : ℕ} (z : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    discreteMongeAmpere z x = ∏ i : Fin d, latticeSecondDiff i z x := by rfl

private lemma abs_discreteMongeAmpere_of_nonpos {d : ℕ} {z : (Fin d → ℤ) → ℝ} {x : Fin d → ℤ}
    (hz : ∀ i : Fin d, latticeSecondDiff i z x ≤ 0) :
    |discreteMongeAmpere z x| = ∏ i : Fin d, -latticeSecondDiff i z x := by
  rw [discreteMongeAmpere_def, Finset.abs_prod]
  exact Finset.prod_congr rfl fun i _ ↦ abs_of_nonpos (hz i)

/-- Formula $|M z(x)| = \prod_{i=1}^d (-\Delta_i z(x))$ for discrete concave `z` on $D_n^\circ$. -/
theorem abs_discreteMongeAmpere_of_concave {d n : ℕ} {z : (Fin d → ℤ) → ℝ}
    (hz : IsDiscreteConcaveOnBall d n z) {x : Fin d → ℤ} (hx : x ∈ latticeBallInterior d n) :
    |discreteMongeAmpere z x| = ∏ i : Fin d, -latticeSecondDiff i z x :=
  abs_discreteMongeAmpere_of_nonpos (hz.2 x hx)

private lemma abs_discreteMongeAmpere_le_of_secondDiff_le {d : ℕ} {u v : (Fin d → ℤ) → ℝ}
    {x : Fin d → ℤ} (hv : ∀ i : Fin d, latticeSecondDiff i v x ≤ 0)
    (huv : ∀ i : Fin d, latticeSecondDiff i u x ≤ latticeSecondDiff i v x) :
    |discreteMongeAmpere v x| ≤ |discreteMongeAmpere u x| := by
  rw [abs_discreteMongeAmpere_of_nonpos hv,
    abs_discreteMongeAmpere_of_nonpos fun i ↦ (huv i).trans (hv i)]
  exact Finset.prod_le_prod₀ (fun i _ ↦ neg_nonneg.mpr (hv i)) fun i _ ↦ neg_le_neg (huv i)

/-- Weighted AM–GM lower bound: for $d \ge 1$, $w_i \ge 0$, and $\Delta_i z(x) \le 0$,
$d (\prod_{i=1}^d w_i)^{1/d} |M z(x)|^{1/d} \le \sum_{i=1}^d w_i (-\Delta_i z(x))$. -/
theorem weighted_sum_neg_secondDiff_ge_geomMean {d : ℕ} (hd : 1 ≤ d) {w : Fin d → ℝ}
    (hw : ∀ i : Fin d, 0 ≤ w i) {z : (Fin d → ℤ) → ℝ} {x : Fin d → ℤ}
    (hz : ∀ i : Fin d, latticeSecondDiff i z x ≤ 0) :
    (d : ℝ) * ((∏ i : Fin d, w i) ^ (1 / (d : ℝ)) *
        |discreteMongeAmpere z x| ^ (1 / (d : ℝ))) ≤
      ∑ i : Fin d, w i * (-latticeSecondDiff i z x) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let p : ℝ := 1 / (d : ℝ)
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin d ↦ p)
    (fun i : Fin d ↦ w i * (-latticeSecondDiff i z x)) (fun _ _ ↦ one_div_nonneg.mpr hd_pos.le)
    (by simp [p, hd_pos.ne']) (fun i _ ↦ mul_nonneg (hw i) (neg_nonneg.mpr (hz i)))
  have hlhs : ∏ i : Fin d, (w i * (-latticeSecondDiff i z x)) ^ p =
      (∏ i : Fin d, w i) ^ p * |discreteMongeAmpere z x| ^ p := by
    rw [show ∏ i : Fin d, (w i * (-latticeSecondDiff i z x)) ^ p =
        (∏ i : Fin d, w i ^ p) * ∏ i : Fin d, (-latticeSecondDiff i z x) ^ p by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ Real.mul_rpow (hw i) (neg_nonneg.mpr (hz i)),
      Real.finsetProd_rpow _ _ (fun i _ ↦ hw i),
      Real.finsetProd_rpow _ _ (fun i _ ↦ neg_nonneg.mpr (hz i)),
      abs_discreteMongeAmpere_of_nonpos hz]
  rw [hlhs, ← Finset.mul_sum] at hamgm
  refine (mul_le_mul_of_nonneg_left hamgm hd_pos.le).trans_eq ?_
  rw [← mul_assoc]; simp [p, hd_pos.ne']

/-- Dimension-dropped corollary of `weighted_sum_neg_secondDiff_ge_geomMean`: for $d \ge 1$,
$(\prod_{i=1}^d w_i)^{1/d} |M z(x)|^{1/d} \le \sum_{i=1}^d w_i (-\Delta_i z(x))$. -/
theorem sum_mul_neg_secondDiff_ge_geomMean {d : ℕ} (hd : 1 ≤ d) {w : Fin d → ℝ}
    (hw : ∀ i : Fin d, 0 ≤ w i) {z : (Fin d → ℤ) → ℝ} {x : Fin d → ℤ}
    (hz : ∀ i : Fin d, latticeSecondDiff i z x ≤ 0) :
    (∏ i : Fin d, w i) ^ (1 / (d : ℝ)) * |discreteMongeAmpere z x| ^ (1 / (d : ℝ)) ≤
      ∑ i : Fin d, w i * (-latticeSecondDiff i z x) := by
  have h0 : 0 ≤ (∏ i : Fin d, w i) ^ (1 / (d : ℝ)) * |discreteMongeAmpere z x| ^ (1 / (d : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hw i) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
  exact (le_mul_of_one_le_left h0 (Nat.one_le_cast.mpr hd)).trans
    (weighted_sum_neg_secondDiff_ge_geomMean hd hw hz)

/-! ### 3. Perron's Method: Existence, Infimum Characterization, and Uniqueness -/

/-- Discrete Monge–Ampère supersolutions on $D_n$: discrete concave on $D_n$, zero on
$\partial D_n$, and satisfying $\mathrm{rhs}(x) \le |M u(x)|^{1/d}$ on $D_n^\circ$. -/
def IsMongeAmpereSupersolOnBall (d n : ℕ) (rhs u : (Fin d → ℤ) → ℝ) : Prop :=
  IsDiscreteConcaveOnBall d n u ∧ (∀ x ∈ latticeSphere d n, u x = 0) ∧
    ∀ x ∈ latticeBallInterior d n, rhs x ≤ |discreteMongeAmpere u x| ^ (1 / (d : ℝ))

/-- Definitional expansion of `PaperLib.ProbabilityTheory.IsMongeAmpereSupersolOnBall`. -/
theorem isMongeAmpereSupersolOnBall_def (d n : ℕ) (rhs u : (Fin d → ℤ) → ℝ) :
    IsMongeAmpereSupersolOnBall d n rhs u ↔
      IsDiscreteConcaveOnBall d n u ∧ (∀ x ∈ latticeSphere d n, u x = 0) ∧
        ∀ x ∈ latticeBallInterior d n, rhs x ≤ |discreteMongeAmpere u x| ^ (1 / (d : ℝ)) := Iff.rfl

@[grind =] theorem isMongeAmpereSupersolOnBall_iff {d n : ℕ} {rhs u : (Fin d → ℤ) → ℝ} :
    IsMongeAmpereSupersolOnBall d n rhs u ↔
      IsDiscreteConcaveOnBall d n u ∧ (∀ x ∈ latticeSphere d n, u x = 0) ∧
        ∀ x ∈ latticeBallInterior d n, rhs x ≤ |discreteMongeAmpere u x| ^ (1 / (d : ℝ)) := Iff.rfl

/-- The quadratic radial barrier $u(x) = n(n + 1) - \|x\|_1 (\|x\|_1 + 1)$ on $\mathbb{Z}^d$. -/
def mongeAmpereBarrier (d n : ℕ) (x : Fin d → ℤ) : ℝ :=
  (n * (n + 1) : ℝ) - (latticeL1Norm x : ℝ) * ((latticeL1Norm x : ℝ) + 1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.mongeAmpereBarrier`. -/
theorem mongeAmpereBarrier_def (d n : ℕ) (x : Fin d → ℤ) :
    mongeAmpereBarrier d n x =
      (n * (n + 1) : ℝ) - (latticeL1Norm x : ℝ) * ((latticeL1Norm x : ℝ) + 1) := by rfl

private lemma mongeAmpereBarrier_nonneg {d n : ℕ} {x : Fin d → ℤ} (hx : x ∈ latticeBall d n) :
    0 ≤ mongeAmpereBarrier d n x := by
  rw [mem_latticeBall] at hx; rw [mongeAmpereBarrier_def]
  nlinarith [Nat.cast_le (α := ℝ).mpr hx, Nat.cast_nonneg (α := ℝ) (latticeL1Norm x)]

private lemma mongeAmpereBarrier_eq_zero_of_mem_sphere {d n : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ latticeSphere d n) : mongeAmpereBarrier d n x = 0 := by
  rw [mem_latticeSphere] at hx; rw [mongeAmpereBarrier_def, hx]; ring

private lemma latticeL1Norm_add_single_split {d : ℕ} (x : Fin d → ℤ) (i : Fin d) (k : ℤ) :
    latticeL1Norm (x + Pi.single i k) + (x i).natAbs = latticeL1Norm x + (x i + k).natAbs := by
  let y : Fin d → ℤ := x + Pi.single i k
  change latticeL1Norm y + (x i).natAbs = latticeL1Norm x + (x i + k).natAbs
  rw [latticeL1Norm_def, latticeL1Norm_def, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j ↦ (x j).natAbs) (Finset.mem_univ i)]
  have heq : ∑ j ∈ Finset.univ.erase i, (y j).natAbs = ∑ j ∈ Finset.univ.erase i, (x j).natAbs :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp only [y, Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
  have hi : y i = x i + k := by simp [y]
  rw [heq, hi]; omega

/-- Uniform strict concavity $\Delta_i u \le -2$ of `mongeAmpereBarrier d n` on $\mathbb{Z}^d$. -/
theorem latticeSecondDiff_mongeAmpereBarrier_le_neg_two {d : ℕ} (n : ℕ) (i : Fin d)
    (x : Fin d → ℤ) : latticeSecondDiff i (mongeAmpereBarrier d n) x ≤ -2 := by
  have hplus := latticeL1Norm_add_single_split x i 1
  have hminus : latticeL1Norm (x - Pi.single i 1) + (x i).natAbs =
      latticeL1Norm x + (x i - 1).natAbs := by
    have heq : x - (Pi.single i 1 : Fin d → ℤ) = x + Pi.single i (-1) := by
      ext j; by_cases hji : j = i <;> simp [hji, sub_eq_add_neg]
    simpa [heq, sub_eq_add_neg] using latticeL1Norm_add_single_split x i (-1)
  rw [latticeSecondDiff_def, mongeAmpereBarrier_def, mongeAmpereBarrier_def, mongeAmpereBarrier_def]
  by_cases hx0 : x i = 0
  · have hp : latticeL1Norm (x + Pi.single i 1) = latticeL1Norm x + 1 := by rw [hx0] at hplus; omega
    have hm : latticeL1Norm (x - Pi.single i 1) = latticeL1Norm x + 1 := by
      rw [hx0] at hminus; omega
    rw [hp, hm]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (latticeL1Norm x)]
  · have hcases :
        (latticeL1Norm (x + Pi.single i 1) = latticeL1Norm x + 1 ∧
          latticeL1Norm (x - Pi.single i 1) + 1 = latticeL1Norm x) ∨
        (latticeL1Norm (x + Pi.single i 1) + 1 = latticeL1Norm x ∧
          latticeL1Norm (x - Pi.single i 1) = latticeL1Norm x + 1) := by omega
    rcases hcases with ⟨hp, hm⟩ | ⟨hp, hm⟩
    · nlinarith [show (latticeL1Norm (x + Pi.single i 1) : ℝ) = (latticeL1Norm x : ℝ) + 1 from
        by exact_mod_cast hp,
        show (latticeL1Norm (x - Pi.single i 1) : ℝ) + 1 = (latticeL1Norm x : ℝ) from
          by exact_mod_cast hm]
    · nlinarith [show (latticeL1Norm (x + Pi.single i 1) : ℝ) + 1 = (latticeL1Norm x : ℝ) from
        by exact_mod_cast hp,
        show (latticeL1Norm (x - Pi.single i 1) : ℝ) = (latticeL1Norm x : ℝ) + 1 from
          by exact_mod_cast hm]

private lemma isDiscreteConcaveOnBall_mongeAmpereBarrier (d n : ℕ) :
    IsDiscreteConcaveOnBall d n (mongeAmpereBarrier d n) :=
  ⟨fun _ hx ↦ mongeAmpereBarrier_nonneg hx,
    fun x _ i ↦ (latticeSecondDiff_mongeAmpereBarrier_le_neg_two n i x).trans (by norm_num)⟩

private lemma rpow_natCast_mul_one_div {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a) :
    (a ^ d) ^ (1 / (d : ℝ)) = a := by
  rw [← Real.rpow_natCast a d, ← Real.rpow_mul ha,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

/-- Nonemptiness of the Monge–Ampère supersolution class for any right-hand side `rhs` when
$d \ge 1$, constructed by scaling `mongeAmpereBarrier d n`. -/
theorem exists_mongeAmpereSupersolOnBall {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    (rhs : (Fin d → ℤ) → ℝ) : ∃ u, IsMongeAmpereSupersolOnBall d n rhs u := by
  let M : ℝ := ∑ y ∈ latticeBallInterior d n, max 0 (rhs y)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  let u : (Fin d → ℤ) → ℝ := fun x ↦ (M / 2) * mongeAmpereBarrier d n x
  have hdiff : ∀ x : Fin d → ℤ, ∀ i : Fin d, latticeSecondDiff i u x ≤ -M := fun x i ↦ by
    have h2 := latticeSecondDiff_mongeAmpereBarrier_le_neg_two n i x
    rw [latticeSecondDiff_def] at h2 ⊢; dsimp only [u]; nlinarith
  refine ⟨u, ⟨fun x hx ↦ mul_nonneg (by positivity) (mongeAmpereBarrier_nonneg hx),
    fun x _ i ↦ (hdiff x i).trans (by linarith)⟩,
    fun x hx ↦ by simp [u, mongeAmpereBarrier_eq_zero_of_mem_sphere hx], fun x hx ↦ ?_⟩
  have hrhs_le : rhs x ≤ M :=
    (le_max_right 0 (rhs x)).trans (Finset.single_le_sum (fun y _ ↦ le_max_left 0 (rhs y)) hx)
  have hprod : M ^ d ≤ |discreteMongeAmpere u x| := by
    rw [abs_discreteMongeAmpere_of_nonpos fun i ↦ (hdiff x i).trans (by linarith)]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ hM)
      fun i _ ↦ (by linarith [hdiff x i] : M ≤ -latticeSecondDiff i u x)
  exact hrhs_le.trans ((rpow_natCast_mul_one_div hd hM).symm.trans_le
    (Real.rpow_le_rpow (pow_nonneg hM d) hprod (by positivity)))

/-- Pointwise minimum stability of `IsMongeAmpereSupersolOnBall`. -/
theorem IsMongeAmpereSupersolOnBall.inf {d n : ℕ} {rhs u v : (Fin d → ℤ) → ℝ}
    (hu : IsMongeAmpereSupersolOnBall d n rhs u)
    (hv : IsMongeAmpereSupersolOnBall d n rhs v) :
    IsMongeAmpereSupersolOnBall d n rhs (u ⊓ v) := by
  have hstep : ∀ {f g : (Fin d → ℤ) → ℝ} {x : Fin d → ℤ},
      IsMongeAmpereSupersolOnBall d n rhs f → x ∈ latticeBallInterior d n → f x ≤ g x →
      (∀ i : Fin d, latticeSecondDiff i (f ⊓ g) x ≤ 0) ∧
        rhs x ≤ |discreteMongeAmpere (f ⊓ g) x| ^ (1 / (d : ℝ)) := fun {f g x} hf hx hfg ↦ by
    have hdiff : ∀ i : Fin d, latticeSecondDiff i (f ⊓ g) x ≤ latticeSecondDiff i f x := fun i ↦ by
      rw [latticeSecondDiff_def, latticeSecondDiff_def]
      linarith [show (f ⊓ g) x = f x from inf_eq_left.mpr hfg,
        show (f ⊓ g) (x + Pi.single i 1) ≤ f (x + Pi.single i 1) from inf_le_left,
        show (f ⊓ g) (x - Pi.single i 1) ≤ f (x - Pi.single i 1) from inf_le_left]
    exact ⟨fun i ↦ (hdiff i).trans (hf.1.2 x hx i), (hf.2.2 x hx).trans
      (Real.rpow_le_rpow (abs_nonneg _)
        (abs_discreteMongeAmpere_le_of_secondDiff_le (hf.1.2 x hx) hdiff) (by positivity))⟩
  refine ⟨⟨fun x hx ↦ le_inf (hu.1.1 x hx) (hv.1.1 x hx), fun x hx i ↦ ?_⟩,
    fun x hx ↦ by simp [Pi.inf_apply, hu.2.1 x hx, hv.2.1 x hx], fun x hx ↦ ?_⟩
  · exact (le_total (u x) (v x)).elim (fun h ↦ (hstep hu hx h).1 i)
      fun h ↦ by simpa only [inf_comm] using (hstep hv hx h).1 i
  · exact (le_total (u x) (v x)).elim (fun h ↦ (hstep hu hx h).2)
      fun h ↦ by simpa only [inf_comm] using (hstep hv hx h).2

private lemma isMongeAmpereSupersolOnBall_finsetInf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {d n : ℕ} {rhs : (Fin d → ℤ) → ℝ} {f : ι → (Fin d → ℤ) → ℝ}
    (hf : ∀ a ∈ s, IsMongeAmpereSupersolOnBall d n rhs (f a)) :
    IsMongeAmpereSupersolOnBall d n rhs (s.inf' hs f) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t _ ht ih =>
    rw [Finset.inf'_cons ht]
    exact (hf a (Finset.mem_cons_self a t)).inf (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- The Perron lower-envelope solution on $D_n$ (extended by `0` outside $D_n$). -/
noncomputable def perronSol (d n : ℕ) (rhs : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  if x ∈ latticeBall d n then
    sInf ((fun u : (Fin d → ℤ) → ℝ ↦ u x) '' {u | IsMongeAmpereSupersolOnBall d n rhs u})
  else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.perronSol`. -/
theorem perronSol_def (d n : ℕ) (rhs : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    perronSol d n rhs x = if x ∈ latticeBall d n then
      sInf ((fun u : (Fin d → ℤ) → ℝ ↦ u x) '' {u | IsMongeAmpereSupersolOnBall d n rhs u})
    else 0 := by rfl

/-- The Perron envelope `perronSol d n rhs` lies below every Monge–Ampère supersolution on $D_n$. -/
theorem perronSol_le_of_supersol {d n : ℕ} {rhs u : (Fin d → ℤ) → ℝ}
    (hu : IsMongeAmpereSupersolOnBall d n rhs u) {x : Fin d → ℤ} (hx : x ∈ latticeBall d n) :
    perronSol d n rhs x ≤ u x := by
  rw [perronSol_def, ite_eq_left hx]
  exact csInf_le ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact hv.1.1 x hx⟩ ⟨u, hu, rfl⟩

private lemma perronSol_nonneg {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (rhs : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) : 0 ≤ perronSol d n rhs x := by
  rw [perronSol_def]; split_ifs with hx
  · obtain ⟨u₀, hu₀⟩ := exists_mongeAmpereSupersolOnBall hd n rhs
    exact le_csInf ⟨u₀ x, ⟨u₀, hu₀, rfl⟩⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hu.1.1 x hx)
  · exact le_rfl

/-- For $d \ge 1$, the Perron envelope `perronSol d n rhs` is itself a discrete Monge–Ampère
supersolution on $D_n$. -/
theorem isMongeAmpereSupersolOnBall_perronSol {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    (rhs : (Fin d → ℤ) → ℝ) : IsMongeAmpereSupersolOnBall d n rhs (perronSol d n rhs) := by
  let z := perronSol d n rhs
  obtain ⟨u₀, hu₀⟩ := exists_mongeAmpereSupersolOnBall hd n rhs
  have hseq : ∀ k : ℕ, ∃ w, IsMongeAmpereSupersolOnBall d n rhs w ∧
      ∀ y ∈ latticeBall d n, z y ≤ w y ∧ w y ≤ z y + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hall : ∀ y : {y // y ∈ latticeBall d n},
        ∃ u, IsMongeAmpereSupersolOnBall d n rhs u ∧ u y.1 < z y.1 + 1 / ((k : ℝ) + 1) := by
      rintro ⟨y, hy⟩
      have hne : ((fun u : (Fin d → ℤ) → ℝ ↦ u y) ''
          {u | IsMongeAmpereSupersolOnBall d n rhs u}).Nonempty := ⟨u₀ y, ⟨u₀, hu₀, rfl⟩⟩
      have hlt : sInf ((fun u : (Fin d → ℤ) → ℝ ↦ u y) ''
          {u | IsMongeAmpereSupersolOnBall d n rhs u}) < z y + 1 / ((k : ℝ) + 1) := by
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        dsimp only [z]; rw [perronSol_def, ite_eq_left hy]; linarith
      obtain ⟨_, ⟨u, hu, rfl⟩, huy⟩ := exists_lt_of_csInf_lt hne hlt; exact ⟨u, hu, huy⟩
    choose f hf_super hf_lt using hall
    let hs := (latticeBall_nonempty d n).attach
    let w := (latticeBall d n).attach.inf' hs f
    have hw := isMongeAmpereSupersolOnBall_finsetInf' hs fun y _ ↦ hf_super y
    exact ⟨w, hw, fun y hy ↦ ⟨perronSol_le_of_supersol hw hy,
      ((show w ≤ f ⟨y, hy⟩ from Finset.inf'_le f (Finset.mem_attach _ ⟨y, hy⟩)) y).trans
        (hf_lt ⟨y, hy⟩).le⟩⟩
  choose w hw_super hw_approx using hseq
  have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htendsto : ∀ y ∈ latticeBall d n, Tendsto (fun k : ℕ ↦ w k y) atTop (𝓝 (z y)) := fun y hy ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add h0) (fun k ↦ (hw_approx k y hy).1)
      (fun k ↦ (hw_approx k y hy).2)
  have htendsto_diff : ∀ x ∈ latticeBallInterior d n, ∀ i : Fin d,
      Tendsto (fun k : ℕ ↦ latticeSecondDiff i (w k) x) atTop (𝓝 (latticeSecondDiff i z x)) := by
    intro x hx i
    have hxB : x ∈ latticeBall d n := by rw [mem_latticeBallInterior] at hx; simp; omega
    exact ((htendsto _ (add_single_mem_latticeBall_of_mem_interior hx i)).add
      (htendsto _ (sub_single_mem_latticeBall_of_mem_interior hx i))).sub
      (tendsto_const_nhds.mul (htendsto _ hxB))
  refine ⟨⟨fun x _ ↦ perronSol_nonneg hd n rhs x, fun x hx i ↦
    le_of_tendsto (htendsto_diff x hx i) (Eventually.of_forall fun k ↦ (hw_super k).1.2 x hx i)⟩,
    fun x hx ↦ le_antisymm ((perronSol_le_of_supersol hu₀
      (by rw [mem_latticeSphere] at hx; simp [hx])).trans_eq (hu₀.2.1 x hx))
      (perronSol_nonneg hd n rhs x), fun x hx ↦ ?_⟩
  rcases le_or_gt (rhs x) 0 with hneg | hpos
  · exact hneg.trans (Real.rpow_nonneg (abs_nonneg _) _)
  · have htendsto_abs := continuous_abs.continuousAt.tendsto.comp
      (tendsto_finsetProd Finset.univ fun i _ ↦ htendsto_diff x hx i)
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_le : rhs x ^ d ≤ |discreteMongeAmpere z x| :=
      ge_of_tendsto htendsto_abs <| Eventually.of_forall fun k ↦ by
        have hk := pow_le_pow_left₀ hpos.le ((hw_super k).2.2 x hx) d
        rw [← Real.rpow_natCast (_ ^ (1 / (d : ℝ))) d, ← Real.rpow_mul (abs_nonneg _),
          one_div_mul_cancel hd_ne, Real.rpow_one, discreteMongeAmpere_def] at hk
        exact hk
    exact (rpow_natCast_mul_one_div hd hpos.le).symm.trans_le
      (Real.rpow_le_rpow (pow_nonneg hpos.le d) hpow_le (by positivity))

/-- Perron lowering: when $d \ge 1$ and $\mathrm{rhs} \ge 0$ on $D_n^\circ$, the Perron envelope
solves $|M(\mathrm{perronSol})(x)|^{1/d} = \mathrm{rhs}(x)$ identically on $D_n^\circ$. -/
theorem abs_discreteMongeAmpere_perronSol_rpow_eq {d n : ℕ} (hd : 1 ≤ d)
    {rhs : (Fin d → ℤ) → ℝ} (hrhs : ∀ x ∈ latticeBallInterior d n, 0 ≤ rhs x) :
    ∀ x ∈ latticeBallInterior d n,
      |discreteMongeAmpere (perronSol d n rhs) x| ^ (1 / (d : ℝ)) = rhs x := by
  classical
  let z := perronSol d n rhs
  have hz := isMongeAmpereSupersolOnBall_perronSol hd n rhs
  intro x₀ hx₀; refine le_antisymm ?_ (hz.2.2 x₀ hx₀); by_contra! hlt
  have hp_pos : 0 < 1 / (d : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  let M : ℝ := |discreteMongeAmpere z x₀| ^ (1 / (d : ℝ))
  have hM_pos : 0 < M := (hrhs x₀ hx₀).trans_lt hlt
  have hma_pos : 0 < |discreteMongeAmpere z x₀| := by
    by_contra! hle
    have hM0 : M = 0 := by
      dsimp only [M]; rw [le_antisymm hle (abs_nonneg _), Real.zero_rpow hp_pos.ne']
    linarith
  rw [abs_discreteMongeAmpere_of_concave hz.1 hx₀] at hma_pos
  have hneg_pos : ∀ i : Fin d, 0 < -latticeSecondDiff i z x₀ := fun i ↦ by
    by_contra! hle
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (le_antisymm hle (neg_nonneg.mpr (hz.1.2 x₀ hx₀ i)))] at hma_pos
    exact lt_irrefl 0 hma_pos
  let i₀ : Fin d := ⟨0, hd⟩
  have hzx₀_pos : 0 < z x₀ := by
    have hi₀ := hneg_pos i₀; rw [latticeSecondDiff_def] at hi₀
    linarith [hz.1.1 _ (add_single_mem_latticeBall_of_mem_interior hx₀ i₀),
      hz.1.1 _ (sub_single_mem_latticeBall_of_mem_interior hx₀ i₀)]
  let δ₀ : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ fun i ↦ -latticeSecondDiff i z x₀
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hneg_pos i
  let θ : ℝ := (rhs x₀ + M) / (2 * M)
  have hθ_pos : 0 < θ := div_pos (by linarith [hrhs x₀ hx₀]) (by positivity)
  have hθ_lt : θ < 1 := (div_lt_one (by positivity)).mpr (by change rhs x₀ + M < 2 * M; linarith)
  let β : ℝ := max (z x₀ / 2) (z x₀ - (1 - θ) * δ₀ / 2)
  have hβ_pos : 0 < β := (half_pos hzx₀_pos).trans_le (le_max_left _ _)
  have hβ_lt : β < z x₀ := max_lt (half_lt_self hzx₀_pos)
    (sub_lt_self _ (half_pos (mul_pos (sub_pos.mpr hθ_lt) hδ₀_pos)))
  let z' : (Fin d → ℤ) → ℝ := Function.update z x₀ β
  have hz'_le : ∀ y : Fin d → ℤ, z' y ≤ z y := fun y ↦ by
    rcases eq_or_ne y x₀ with rfl | hy
    · simp [z', hβ_lt.le]
    · simp [z', hy]
  have hz'_diff_x₀ : ∀ i : Fin d,
      θ * (-latticeSecondDiff i z x₀) ≤ -latticeSecondDiff i z' x₀ := fun i ↦ by
    have hadd_ne : x₀ + Pi.single i 1 ≠ x₀ := fun h ↦ by have hi := congr_fun h i; simp at hi
    have hsub_ne : x₀ - Pi.single i 1 ≠ x₀ := fun h ↦ by have hi := congr_fun h i; simp at hi
    have hδ_le : δ₀ ≤ -latticeSecondDiff i z x₀ := Finset.inf'_le _ (Finset.mem_univ i)
    have hβ_ge : z x₀ - (1 - θ) * δ₀ / 2 ≤ β := le_max_right _ _
    rw [latticeSecondDiff_def] at hδ_le; rw [latticeSecondDiff_def, latticeSecondDiff_def]
    simp only [z', Function.update_self, Function.update_of_ne hadd_ne,
      Function.update_of_ne hsub_ne]; nlinarith [sub_pos.mpr hθ_lt]
  have hle_diff_ne : ∀ {y : Fin d → ℤ}, y ≠ x₀ → ∀ i : Fin d,
      latticeSecondDiff i z' y ≤ latticeSecondDiff i z y := fun {y} hyx i ↦ by
    rw [latticeSecondDiff_def, latticeSecondDiff_def]
    linarith [hz'_le (y + Pi.single i 1), hz'_le (y - Pi.single i 1),
      show z' y = z y from Function.update_of_ne hyx _ _]
  have hz'_super : IsMongeAmpereSupersolOnBall d n rhs z' := by
    refine ⟨⟨fun y hy ↦ ?_, fun y hy i ↦ ?_⟩, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rcases eq_or_ne y x₀ with rfl | hyx
      · simp [z', hβ_pos.le]
      · simpa [z', hyx] using hz.1.1 y hy
    · rcases eq_or_ne y x₀ with rfl | hyx
      · linarith [hz'_diff_x₀ i, mul_pos hθ_pos (hneg_pos i)]
      · exact (hle_diff_ne hyx i).trans (hz.1.2 y hy i)
    · have hyx : y ≠ x₀ := fun h ↦
        Finset.disjoint_left.mp (disjoint_latticeBallInterior_latticeSphere d n) hx₀ (h ▸ hy)
      simpa [z', hyx] using hz.2.1 y hy
    · rcases eq_or_ne y x₀ with rfl | hyx
      · have hprod : θ ^ d * |discreteMongeAmpere z y| ≤ |discreteMongeAmpere z' y| := by
          rw [abs_discreteMongeAmpere_of_concave hz.1 hy,
            abs_discreteMongeAmpere_of_nonpos fun i ↦
              by linarith [hz'_diff_x₀ i, mul_pos hθ_pos (hneg_pos i)],
            show θ ^ d = ∏ _i : Fin d, θ by simp, ← Finset.prod_mul_distrib]
          exact Finset.prod_le_prod₀ (fun i _ ↦ (mul_pos hθ_pos (hneg_pos i)).le)
            fun i _ ↦ hz'_diff_x₀ i
        have hrpow : θ * M ≤ |discreteMongeAmpere z' y| ^ (1 / (d : ℝ)) := by
          rw [show θ * M = (θ ^ d * |discreteMongeAmpere z y|) ^ (1 / (d : ℝ)) by
            rw [Real.mul_rpow (pow_nonneg hθ_pos.le d) (abs_nonneg _),
              rpow_natCast_mul_one_div hd hθ_pos.le]]
          exact Real.rpow_le_rpow (mul_nonneg (pow_nonneg hθ_pos.le d) (abs_nonneg _)) hprod
            hp_pos.le
        have hθM : θ * M = (rhs y + M) / 2 := by simp only [θ]; field_simp [hM_pos.ne']
        exact (by linarith [show rhs y < M from hlt] : rhs y ≤ θ * M).trans hrpow
      · exact (hz.2.2 y hy).trans (Real.rpow_le_rpow (abs_nonneg _)
          (abs_discreteMongeAmpere_le_of_secondDiff_le (hz.1.2 y hy) (hle_diff_ne hyx)) hp_pos.le)
  have hx₀B : x₀ ∈ latticeBall d n := by rw [mem_latticeBallInterior] at hx₀; simp; omega
  have hle_z' := perronSol_le_of_supersol hz'_super hx₀B
  simp only [z', Function.update_self] at hle_z'; linarith

/-- Degenerate-elliptic comparison principle on $D_n$: for $d \ge 1$, if `v` is discrete concave on
$D_n$, $u \le v$ on $\partial D_n$, and $|M u(x)| \le |M v(x)|$ on $D_n^\circ$, then $u \le v$ on
all of $D_n$. -/
theorem le_on_latticeBall_of_discreteMongeAmpere_ge {d n : ℕ} (hd : 1 ≤ d)
    {u v : (Fin d → ℤ) → ℝ} (hv : IsDiscreteConcaveOnBall d n v)
    (hbdry : ∀ x ∈ latticeSphere d n, u x ≤ v x)
    (hma : ∀ x ∈ latticeBallInterior d n,
      |discreteMongeAmpere u x| ≤ |discreteMongeAmpere v x|) :
    ∀ x ∈ latticeBall d n, u x ≤ v x := by
  classical
  let diff : (Fin d → ℤ) → ℝ := fun x ↦ u x - v x
  let M : ℝ := (latticeBall d n).sup' (latticeBall_nonempty d n) diff
  suffices hM : M ≤ 0 from fun x hx ↦ by linarith [show u x - v x ≤ M from Finset.le_sup' diff hx]
  by_contra! hM_pos
  let S : Finset (Fin d → ℤ) := (latticeBall d n).filter fun x ↦ diff x = M
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx, hxM⟩ := Finset.exists_mem_eq_sup' (latticeBall_nonempty d n) diff
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxM.symm⟩⟩
  obtain ⟨xStar, hxStarS, hxStar_max⟩ :=
    Finset.exists_max_image S (fun x : Fin d → ℤ ↦ ∑ j : Fin d, x j) hS_ne
  obtain ⟨hxStarB, hxStarEq⟩ := Finset.mem_filter.mp hxStarS
  have hxStarInt : xStar ∈ latticeBallInterior d n := by
    have hunion : xStar ∈ latticeBallInterior d n ∪ latticeSphere d n := by
      rwa [latticeBallInterior_union_latticeSphere]
    exact (Finset.mem_union.mp hunion).elim id fun hsph ↦ by
      linarith [hbdry xStar hsph, show u xStar - v xStar = M from hxStarEq]
  have hstrict_diff : ∀ i : Fin d, latticeSecondDiff i u xStar < latticeSecondDiff i v xStar := by
    intro i
    have hxpB := add_single_mem_latticeBall_of_mem_interior hxStarInt i
    have hxmB := sub_single_mem_latticeBall_of_mem_interior hxStarInt i
    have hxp_notS : xStar + Pi.single i 1 ∉ S := fun hmem ↦ by
      have hle := hxStar_max (xStar + Pi.single i 1) hmem
      have hsum : ∑ j : Fin d, (xStar + (Pi.single i 1 : Fin d → ℤ)) j =
          (∑ j : Fin d, xStar j) + 1 := by
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℤ) hji 1)
          fun hi ↦ absurd (Finset.mem_univ i) hi, Pi.single_eq_same]
      omega
    have hxp_lt : diff (xStar + Pi.single i 1) < M :=
      lt_of_le_of_ne (Finset.le_sup' diff hxpB) fun heq ↦
        hxp_notS (Finset.mem_filter.mpr ⟨hxpB, heq⟩)
    have hxm_le : diff (xStar - Pi.single i 1) ≤ M := Finset.le_sup' diff hxmB
    rw [latticeSecondDiff_def, latticeSecondDiff_def]
    simp only [diff] at hxp_lt hxm_le hxStarEq; linarith
  have hu_nonpos : ∀ i : Fin d, latticeSecondDiff i u xStar ≤ 0 := fun i ↦
    ((hstrict_diff i).trans_le (hv.2 xStar hxStarInt i)).le
  have hprod_lt : |discreteMongeAmpere v xStar| < |discreteMongeAmpere u xStar| := by
    rw [abs_discreteMongeAmpere_of_concave hv hxStarInt,
      abs_discreteMongeAmpere_of_nonpos hu_nonpos]
    let i₀ : Fin d := ⟨0, hd⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ -latticeSecondDiff i u xStar)
        (Finset.mem_univ i₀)]
    have herase_le := Finset.prod_le_prod₀ (s := Finset.univ.erase i₀)
      (fun i _ ↦ neg_nonneg.mpr (hv.2 xStar hxStarInt i)) fun i _ ↦ neg_le_neg (hstrict_diff i).le
    have herase_pos : 0 < ∏ i ∈ Finset.univ.erase i₀, -latticeSecondDiff i u xStar :=
      Finset.prod_pos fun i _ ↦ neg_pos.mpr ((hstrict_diff i).trans_le (hv.2 xStar hxStarInt i))
    exact (mul_le_mul_of_nonneg_left herase_le (neg_nonneg.mpr (hv.2 xStar hxStarInt i₀))).trans_lt
      (mul_lt_mul_of_pos_right (neg_lt_neg (hstrict_diff i₀)) herase_pos)
  exact (hprod_lt.trans_le (hma xStar hxStarInt)).false

private lemma rpow_one_div_eq_iff {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (1 / (d : ℝ)) = b ↔ a = b ^ d := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rpow_natCast_mul_one_div hd hb⟩
  rw [← h, ← Real.rpow_natCast, ← Real.rpow_mul ha,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

/-- Uniqueness on $D_n$ for the discrete Dirichlet Monge–Ampère problem: for $d \ge 1$, any discrete
concave function `u` on $D_n$ vanishing on $\partial D_n$ and satisfying
$|M u(x)|^{1/d} = \mathrm{rhs}(x)$ on $D_n^\circ$ coincides with `perronSol d n rhs` on $D_n$. -/
theorem eq_perronSol_on_latticeBall {d n : ℕ} (hd : 1 ≤ d) {rhs u : (Fin d → ℤ) → ℝ}
    (hu : IsDiscreteConcaveOnBall d n u) (hbdry : ∀ x ∈ latticeSphere d n, u x = 0)
    (heq : ∀ x ∈ latticeBallInterior d n,
      |discreteMongeAmpere u x| ^ (1 / (d : ℝ)) = rhs x) :
    ∀ x ∈ latticeBall d n, u x = perronSol d n rhs x := by
  have hu_super : IsMongeAmpereSupersolOnBall d n rhs u :=
    ⟨hu, hbdry, fun x hx ↦ (heq x hx).symm.le⟩
  have hz := isMongeAmpereSupersolOnBall_perronSol hd n rhs
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hma_le : ∀ x ∈ latticeBallInterior d n,
      |discreteMongeAmpere u x| ≤ |discreteMongeAmpere (perronSol d n rhs) x| := fun x hx ↦ by
    have hle := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _)
      ((heq x hx).trans_le (hz.2.2 x hx)) d
    simpa only [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hd_ne,
      Real.rpow_one] using hle
  have hle := le_on_latticeBall_of_discreteMongeAmpere_ge hd hz.1
    (fun x hx ↦ by rw [hbdry x hx, hz.2.1 x hx]) hma_le
  exact fun x hx ↦ le_antisymm (hle x hx) (perronSol_le_of_supersol hu_super hx)

/-! ### 4. Discrete Aleksandrov–Bakelman–Pucci / Lawler Maximum Principle -/

/-- Discrete subdifferential box $I(x) = \{a \in \mathbb{R}^d : \forall i,\, z(x + e_i) - z(x) \le
a_i \le z(x) - z(x - e_i)\}$. -/
def subdiffBox {d : ℕ} (z : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : Set (Fin d → ℝ) :=
  {a | ∀ i : Fin d, z (x + Pi.single i 1) - z x ≤ a i ∧ a i ≤ z x - z (x - Pi.single i 1)}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.subdiffBox`. -/
theorem subdiffBox_def {d : ℕ} (z : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    subdiffBox z x =
      {a | ∀ i : Fin d, z (x + Pi.single i 1) - z x ≤ a i ∧ a i ≤ z x - z (x - Pi.single i 1)} :=
  by rfl

@[simp, grind =] theorem mem_subdiffBox {d : ℕ} {z : (Fin d → ℤ) → ℝ} {x : Fin d → ℤ}
    {a : Fin d → ℝ} : a ∈ subdiffBox z x ↔
      ∀ i : Fin d, z (x + Pi.single i 1) - z x ≤ a i ∧ a i ≤ z x - z (x - Pi.single i 1) :=
  Iff.rfl

/-- Lebesgue volume formula $\mathrm{vol}(I(x)) = |M z(x)|$ for discrete concave `z` on
$D_n^\circ$. -/
theorem volume_subdiffBox_of_concave {d n : ℕ} {z : (Fin d → ℤ) → ℝ}
    (hz : IsDiscreteConcaveOnBall d n z) {x : Fin d → ℤ} (hx : x ∈ latticeBallInterior d n) :
    volume (subdiffBox z x) = ENNReal.ofReal |discreteMongeAmpere z x| := by
  have hIcc : subdiffBox z x = Set.Icc (fun i : Fin d ↦ z (x + Pi.single i 1) - z x)
      (fun i : Fin d ↦ z x - z (x - Pi.single i 1)) := by
    ext a; simp only [mem_subdiffBox, Set.mem_Icc, Pi.le_def, forall_and]
  rw [hIcc, Real.volume_Icc_pi, abs_discreteMongeAmpere_of_concave hz hx,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ neg_nonneg.mpr (hz.2 x hx i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; rw [latticeSecondDiff_def]; ring

private lemma sum_mul_coord_add_single {d : ℕ} (a : Fin d → ℝ) (x : Fin d → ℤ) (i : Fin d)
    (k : ℤ) : ∑ j : Fin d, a j * (((x + (Pi.single i k : Fin d → ℤ)) j : ℤ) : ℝ) =
      (∑ j : Fin d, a j * (x j : ℝ)) + a i * (k : ℝ) := by
  have hterm : ∀ j : Fin d, a j * (((x + (Pi.single i k : Fin d → ℤ)) j : ℤ) : ℝ) =
      a j * (x j : ℝ) + if j = i then a i * (k : ℝ) else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_add, ↓reduceIte]; ring
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero, ite_eq_right hji]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Affine supporting-hyperplane touching lemma: if $r(x) = \sum_{i=1}^d a_i x_i + b$ dominates `z`
on $D_n$ and touches `z` at $x_0 \in D_n^\circ$, then $a \in I(x_0)$. -/
theorem mem_subdiffBox_of_affine_touch {d n : ℕ} {z : (Fin d → ℤ) → ℝ} {a : Fin d → ℝ}
    {b : ℝ} {x₀ : Fin d → ℤ} (hx₀ : x₀ ∈ latticeBallInterior d n)
    (hge : ∀ x ∈ latticeBall d n, z x ≤ (∑ i : Fin d, a i * (x i : ℝ)) + b)
    (heq : z x₀ = (∑ i : Fin d, a i * (x₀ i : ℝ)) + b) : a ∈ subdiffBox z x₀ := by
  rw [mem_subdiffBox]; intro i
  have hxp := hge (x₀ + Pi.single i 1) (add_single_mem_latticeBall_of_mem_interior hx₀ i)
  have hxm := hge (x₀ - Pi.single i 1) (sub_single_mem_latticeBall_of_mem_interior hx₀ i)
  have heq_sub : x₀ - (Pi.single i 1 : Fin d → ℤ) = x₀ + Pi.single i (-1) := by
    ext j; by_cases hji : j = i <;> simp [hji, sub_eq_add_neg]
  rw [sum_mul_coord_add_single a x₀ i 1, Int.cast_one, mul_one] at hxp
  have hsub_sum : ∑ j : Fin d, a j * (((x₀ - (Pi.single i 1 : Fin d → ℤ)) j : ℤ) : ℝ) =
      (∑ j : Fin d, a j * (x₀ j : ℝ)) - a i := by
    rw [heq_sub, sum_mul_coord_add_single a x₀ i (-1), Int.cast_neg, Int.cast_one]; ring
  rw [hsub_sum] at hxm; constructor <;> linarith

/-- Discrete Aleksandrov–Bakelman–Pucci maximum principle on $D_n$: for $d \ge 1$ and any discrete
concave function `z` on $D_n$ vanishing on $\partial D_n$,
$z(x) \le 2 n (\sum_{y \in D_n^\circ} |M z(y)|)^{1/d}$ for all $x \in D_n$. -/
theorem concavity_abp_max_le {d n : ℕ} (hd : 1 ≤ d) {z : (Fin d → ℤ) → ℝ}
    (hz : IsDiscreteConcaveOnBall d n z) (hbdry : ∀ x ∈ latticeSphere d n, z x = 0) :
    ∀ x ∈ latticeBall d n,
      z x ≤ 2 * (n : ℝ) * (∑ y ∈ latticeBallInterior d n, |discreteMongeAmpere z y|) ^
        (1 / (d : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · intro x hx
    have hxsph : x ∈ latticeSphere d 0 := by
      rw [mem_latticeBall] at hx; rw [mem_latticeSphere]; omega
    simp [hbdry x hxsph]
  let M : ℝ := (latticeBall d n).sup' (latticeBall_nonempty d n) z
  have hsum_nonneg : 0 ≤ ∑ y ∈ latticeBallInterior d n, |discreteMongeAmpere z y| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hM_le : M ≤ 0
  · exact fun x hx ↦ (Finset.le_sup' z hx).trans
      (hM_le.trans (mul_nonneg (by positivity) (Real.rpow_nonneg hsum_nonneg _)))
  push Not at hM_le
  obtain ⟨xStar, hxStarB, hxStarEq⟩ := Finset.exists_mem_eq_sup' (latticeBall_nonempty d n) z
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let r : ℝ := M / (4 * (n : ℝ))
  have hr_pos : 0 < r := by positivity
  let A : Set (Fin d → ℝ) := Set.Icc (fun _ : Fin d ↦ -r) (fun _ : Fin d ↦ r)
  have hA_sub : A ⊆ ⋃ y ∈ latticeBallInterior d n, subdiffBox z y := by
    intro a ha; rw [Set.mem_Icc] at ha
    have ha_abs : ∀ i : Fin d, |a i| ≤ r := fun i ↦ abs_le.mpr ⟨ha.1 i, ha.2 i⟩
    let g : (Fin d → ℤ) → ℝ := fun y ↦ z y - ∑ i : Fin d, a i * (y i : ℝ)
    obtain ⟨x₀, hx₀B, hx₀Max⟩ := Finset.exists_mem_eq_sup' (latticeBall_nonempty d n) g
    have hge : ∀ y ∈ latticeBall d n, z y ≤ (∑ i : Fin d, a i * (y i : ℝ)) + g x₀ := fun y hy ↦ by
      have hle : g y ≤ g x₀ := (Finset.le_sup' g hy).trans_eq hx₀Max
      simp only [g] at hle ⊢; linarith
    have heq : z x₀ = (∑ i : Fin d, a i * (x₀ i : ℝ)) + g x₀ := by simp only [g]; ring
    have htouch_star : g xStar ≤ g x₀ := (Finset.le_sup' g hxStarB).trans_eq hx₀Max
    have hdot_bound : ∑ i : Fin d, a i * ((xStar i : ℝ) - (x₀ i : ℝ)) ≤ M / 2 := by
      have hxStar_norm : (latticeL1Norm xStar : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (mem_latticeBall.mp hxStarB)
      have hx₀_norm : (latticeL1Norm x₀ : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (mem_latticeBall.mp hx₀B)
      calc
        ∑ i : Fin d, a i * ((xStar i : ℝ) - (x₀ i : ℝ)) ≤
            ∑ i : Fin d, r * (|(xStar i : ℝ)| + |(x₀ i : ℝ)|) :=
          Finset.sum_le_sum fun i _ ↦ ((le_abs_self _).trans_eq (abs_mul _ _)).trans
            (mul_le_mul (ha_abs i) (abs_sub _ _) (abs_nonneg _) hr_pos.le)
        _ = r * ((latticeL1Norm xStar : ℝ) + (latticeL1Norm x₀ : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← cast_latticeL1Norm_eq_sum_abs,
            ← cast_latticeL1Norm_eq_sum_abs]
        _ ≤ r * (2 * (n : ℝ)) := by nlinarith
        _ = M / 2 := by simp only [r]; field_simp [hnR_pos.ne']; ring
    have hzx₀_pos : 0 < z x₀ := by
      have h2 : (∑ i : Fin d, a i * (xStar i : ℝ)) - ∑ i : Fin d, a i * (x₀ i : ℝ) =
          ∑ i : Fin d, a i * ((xStar i : ℝ) - (x₀ i : ℝ)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm
      simp only [g] at htouch_star; linarith
    have hx₀Int : x₀ ∈ latticeBallInterior d n := by
      have hunion : x₀ ∈ latticeBallInterior d n ∪ latticeSphere d n := by
        rwa [latticeBallInterior_union_latticeSphere]
      exact (Finset.mem_union.mp hunion).elim id fun hsph ↦ by linarith [hbdry x₀ hsph]
    exact Set.mem_biUnion hx₀Int (mem_subdiffBox_of_affine_touch hx₀Int hge heq)
  have hvol_A : volume A = ENNReal.ofReal ((M / (2 * (n : ℝ))) ^ d) := by
    rw [Real.volume_Icc_pi]
    have hside : r - -r = M / (2 * (n : ℝ)) := by simp only [r]; field_simp [hnR_pos.ne']; ring
    rw [hside, ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hvol_le : ENNReal.ofReal ((M / (2 * (n : ℝ))) ^ d) ≤
      ENNReal.ofReal (∑ y ∈ latticeBallInterior d n, |discreteMongeAmpere z y|) :=
    hvol_A.symm.trans_le <| (measure_mono hA_sub).trans <|
      (measure_biUnion_finset_le (latticeBallInterior d n) (subdiffBox z)).trans_eq <|
        (Finset.sum_congr rfl fun y hy ↦ volume_subdiffBox_of_concave hz hy).trans
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _).symm
  have h0 : 0 ≤ M / (2 * (n : ℝ)) := by positivity
  have hdiv_le : M / (2 * (n : ℝ)) ≤
      (∑ y ∈ latticeBallInterior d n, |discreteMongeAmpere z y|) ^ (1 / (d : ℝ)) :=
    (rpow_natCast_mul_one_div hd h0).symm.trans_le (Real.rpow_le_rpow (pow_nonneg h0 d)
      ((ENNReal.ofReal_le_ofReal_iff hsum_nonneg).mp hvol_le) (by positivity))
  exact fun x hx ↦ (Finset.le_sup' z hx).trans
    ((div_le_iff₀' (by positivity : 0 < 2 * (n : ℝ))).mp hdiv_le)

/-- Unnormalized $\ell^d(D_n^\circ)$ ABP bound for `perronSol`: for $d \ge 1$ and $\mathrm{rhs} \ge
0$ on $D_n^\circ$, $\mathrm{perronSol}(x) \le 2 n (\sum_{y \in D_n^\circ} \mathrm{rhs}(y)^d)^{1/d}$
on $D_n$. -/
theorem perronSol_le_two_mul_radius_mul_lpNorm {d n : ℕ} (hd : 1 ≤ d)
    {rhs : (Fin d → ℤ) → ℝ} (hrhs : ∀ x ∈ latticeBallInterior d n, 0 ≤ rhs x) :
    ∀ x ∈ latticeBall d n, perronSol d n rhs x ≤
      2 * (n : ℝ) * (∑ y ∈ latticeBallInterior d n, rhs y ^ d) ^ (1 / (d : ℝ)) := by
  have hz := isMongeAmpereSupersolOnBall_perronSol hd n rhs
  have heq := abs_discreteMongeAmpere_perronSol_rpow_eq hd hrhs
  have hsum_eq : ∑ y ∈ latticeBallInterior d n, |discreteMongeAmpere (perronSol d n rhs) y| =
      ∑ y ∈ latticeBallInterior d n, rhs y ^ d :=
    Finset.sum_congr rfl fun y hy ↦
      (rpow_one_div_eq_iff hd (abs_nonneg _) (hrhs y hy)).mp (heq y hy)
  exact fun x hx ↦ by simpa only [hsum_eq] using concavity_abp_max_le hd hz.1 hz.2.1 x hx

/-- Lawler's normalized $D_n$-average maximum principle: for every dimension $d \ge 1$, there exists
$c_3 > 1$ such that for all $n \ge 1$, all $\mathrm{rhs} \ge 0$ on $D_n^\circ$, and all $x \in D_n$,
$\mathrm{perronSol}(x) \le c_3 n^2 (|D_n|^{-1} \sum_{y \in D_n^\circ} \mathrm{rhs}(y)^d)^{1/d}$. -/
theorem exists_const_gt_one_perronSol_le_sq_radius_norm {d : ℕ} (hd : 1 ≤ d) :
    ∃ c₃ : ℝ, 1 < c₃ ∧ ∀ n ≥ 1, ∀ rhs : (Fin d → ℤ) → ℝ,
      (∀ x ∈ latticeBallInterior d n, 0 ≤ rhs x) → ∀ x ∈ latticeBall d n,
        perronSol d n rhs x ≤ c₃ * (n : ℝ) ^ 2 *
          (((latticeBall d n).card : ℝ)⁻¹ *
            ∑ y ∈ latticeBallInterior d n, rhs y ^ d) ^ (1 / (d : ℝ)) := by
  refine ⟨6, by norm_num, fun n hn rhs hrhs x hx ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_pos : (0 : ℝ) < ((latticeBall d n).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (latticeBall_nonempty d n))
  have hcard_le : ((latticeBall d n).card : ℝ) ≤ (3 * (n : ℝ)) ^ d := by
    exact_mod_cast (card_latticeBall_le d n).trans (Nat.pow_le_pow_left (by omega) d)
  have hinv_ge : (3 * (n : ℝ))⁻¹ ≤ (((latticeBall d n).card : ℝ)⁻¹) ^ (1 / (d : ℝ)) := by
    rw [← rpow_natCast_mul_one_div hd (by positivity : 0 ≤ (3 * (n : ℝ))⁻¹)]
    exact Real.rpow_le_rpow (by positivity) (by rw [inv_pow]; exact inv_anti₀ hcard_pos hcard_le)
      (by positivity)
  have hS_nonneg : 0 ≤ ∑ y ∈ latticeBallInterior d n, rhs y ^ d :=
    Finset.sum_nonneg fun y hy ↦ pow_nonneg (hrhs y hy) d
  calc
    perronSol d n rhs x ≤
        2 * (n : ℝ) * (∑ y ∈ latticeBallInterior d n, rhs y ^ d) ^ (1 / (d : ℝ)) :=
      perronSol_le_two_mul_radius_mul_lpNorm hd hrhs x hx
    _ = 6 * (n : ℝ) ^ 2 * (3 * (n : ℝ))⁻¹ *
          (∑ y ∈ latticeBallInterior d n, rhs y ^ d) ^ (1 / (d : ℝ)) := by
      congr 1; field_simp [hn_pos.ne']; ring
    _ ≤ 6 * (n : ℝ) ^ 2 * (((latticeBall d n).card : ℝ)⁻¹) ^ (1 / (d : ℝ)) *
          (∑ y ∈ latticeBallInterior d n, rhs y ^ d) ^ (1 / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv_ge (by positivity : 0 ≤ 6 * (n : ℝ) ^ 2))
        (Real.rpow_nonneg hS_nonneg _)
    _ = 6 * (n : ℝ) ^ 2 * (((latticeBall d n).card : ℝ)⁻¹ *
          ∑ y ∈ latticeBallInterior d n, rhs y ^ d) ^ (1 / (d : ℝ)) := by
      rw [mul_assoc, ← Real.mul_rpow (inv_nonneg.mpr hcard_pos.le) hS_nonneg]

/-! ### 5. Concrete Multi-Dimensional Benchmark Witnesses -/

/-- For $d \ge 1$ and $n \ge 1$, the subtype of Monge–Ampère supersolutions on $D_n$ is genuinely
nontrivial. -/
theorem nontrivial_mongeAmpereSupersolOnBall {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (rhs : (Fin d → ℤ) → ℝ) :
    Nontrivial {u : (Fin d → ℤ) → ℝ // IsMongeAmpereSupersolOnBall d n rhs u} := by
  obtain ⟨u, hu⟩ := exists_mongeAmpereSupersolOnBall hd n rhs
  have hb := isDiscreteConcaveOnBall_mongeAmpereBarrier d n
  have hub : IsMongeAmpereSupersolOnBall d n rhs (u + mongeAmpereBarrier d n) := by
    have hdiff : ∀ x ∈ latticeBallInterior d n, ∀ i : Fin d,
        latticeSecondDiff i (u + mongeAmpereBarrier d n) x ≤ latticeSecondDiff i u x :=
      fun x hx i ↦ by
        have hb2 := hb.2 x hx i; rw [latticeSecondDiff_def] at hb2
        simp only [latticeSecondDiff_def, Pi.add_apply]; linarith
    refine ⟨⟨fun x hx ↦ add_nonneg (hu.1.1 x hx) (hb.1 x hx),
      fun x hx i ↦ (hdiff x hx i).trans (hu.1.2 x hx i)⟩,
      fun x hx ↦ by simp [hu.2.1 x hx, mongeAmpereBarrier_eq_zero_of_mem_sphere hx], fun x hx ↦ ?_⟩
    exact (hu.2.2 x hx).trans (Real.rpow_le_rpow (abs_nonneg _)
      (abs_discreteMongeAmpere_le_of_secondDiff_le (hu.1.2 x hx) (hdiff x hx)) (by positivity))
  refine ⟨⟨u, hu⟩, ⟨u + mongeAmpereBarrier d n, hub⟩, fun heq ↦ ?_⟩
  have h0 := congr_fun (Subtype.ext_iff.mp heq) 0
  simp only [Pi.add_apply, mongeAmpereBarrier_def, latticeL1Norm_zero, Nat.cast_zero, zero_mul,
    sub_zero] at h0
  linarith [show (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) by positivity]

/-- Concrete `Nontrivial` instance on 2D Monge–Ampère supersolutions on $D_2$ with constant
right-hand side `4`. -/
instance instNontrivialMongeAmpereSupersolTwoTwo :
    Nontrivial {u : (Fin 2 → ℤ) → ℝ // IsMongeAmpereSupersolOnBall 2 2 (fun _ ↦ 4) u} :=
  nontrivial_mongeAmpereSupersolOnBall (by decide) (by decide) (fun _ ↦ 4)

/-- Closed-form 2D Dirichlet Monge–Ampère benchmark: on $D_2 \subseteq \mathbb{Z}^2$, the quadratic
barrier $u(x) = 6 - \|x\|_1(\|x\|_1 + 1)$ has constant interior Monge–Ampère determinant
$|M u(x)| = 16$, so `perronSol 2 2 (fun _ ↦ 4)` coincides identically with `mongeAmpereBarrier 2 2`
on $D_2$. -/
theorem perronSol_two_two_const_four_eq_barrier :
    (∀ x ∈ latticeBall 2 2, perronSol 2 2 (fun _ ↦ 4) x = mongeAmpereBarrier 2 2 x) ∧
      perronSol 2 2 (fun _ ↦ 4) 0 = 6 := by
  have heq_on : ∀ x ∈ latticeBall 2 2,
      mongeAmpereBarrier 2 2 x = perronSol 2 2 (fun _ ↦ 4) x := by
    refine eq_perronSol_on_latticeBall (by decide) (isDiscreteConcaveOnBall_mongeAmpereBarrier 2 2)
      (fun _ hx ↦ mongeAmpereBarrier_eq_zero_of_mem_sphere hx) fun x hx ↦ ?_
    rw [mem_latticeBallInterior, latticeL1Norm_def, Fin.sum_univ_two] at hx
    have hma : |discreteMongeAmpere (mongeAmpereBarrier 2 2) x| = 16 := by
      rw [discreteMongeAmpere_def, Fin.prod_univ_two]
      have hx0 : x 0 = -1 ∨ x 0 = 0 ∨ x 0 = 1 := by omega
      have hx1 : x 1 = -1 ∨ x 1 = 0 ∨ x 1 = 1 := by omega
      rcases hx0 with h0 | h0 | h0 <;> rcases hx1 with h1 | h1 | h1 <;> first
        | (exfalso; rw [h0, h1] at hx; omega)
        | (simp only [latticeSecondDiff_def, mongeAmpereBarrier_def, latticeL1Norm_def,
            Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, h0, h1]; norm_num)
    rw [hma]
    exact (rpow_one_div_eq_iff (d := 2) (b := 4) (by decide) (by norm_num) (by norm_num)).mpr
      (by norm_num)
  refine ⟨fun x hx ↦ (heq_on x hx).symm, ?_⟩
  rw [← heq_on 0 (by simp), mongeAmpereBarrier_def, latticeL1Norm_zero]; norm_num

end PaperLib.ProbabilityTheory
