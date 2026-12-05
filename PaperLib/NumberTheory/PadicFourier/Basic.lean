module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P2.CanonicalAddChar
public import PaperLib.NumberTheory.LocalField.LocalFourier
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Canonical $p$-adic Fourier Analysis on $\mathbb{Q}_p^n$

This module develops canonical self-dual Fourier analysis, Haar measure normalization,
ultrametric balls and spheres, dilation and translation laws, Plancherel/Parseval duality,
punctured/zero-integral Schwartz bijectivity, $L^2$-density, and Schwartz convolution on
finite-dimensional $p$-adic vector spaces $\mathbb{Q}_p^n = (\mathrm{Fin}\,n \to \mathbb{Q}_p)$
equipped with the supremum norm.

## Main declarations

* `PadicAnalysis.padicBall`, `PadicAnalysis.padicSphere`,
  `PadicAnalysis.padicBall_eq_localLatticeBox`,
  `PadicAnalysis.padicSphere_eq_sdiff`, `PadicAnalysis.isOpen_padicBall`,
  `PadicAnalysis.isCompact_padicBall`,
  `PadicAnalysis.measurableSet_padicBall`, `PadicAnalysis.isOpen_padicSphere`,
  `PadicAnalysis.isCompact_padicSphere`,
  `PadicAnalysis.measurableSet_padicSphere`, `PadicAnalysis.pairwiseDisjoint_padicSphere`,
  `PadicAnalysis.iUnion_padicSphere_eq_compl_zero`, `PadicAnalysis.norm_eq_zpow_of_ne_zero`,
  `PadicAnalysis.norm_sub_eq_max_of_ne_norm`, `PadicAnalysis.norm_add_eq_max_of_ne_norm`:
  ultrametric closed
  balls and spheres on $\mathbb{Q}_p^n$ and their topological, measure-theoretic, and isosceles
  properties.
* `PadicAnalysis.padicDot`, `PadicAnalysis.norm_padicDot_le`, `PadicAnalysis.padicDotBilin`,
  `PadicAnalysis.padicDotBilin_isSymm`, `PadicAnalysis.padicDotBilin_nondegenerate`: canonical
  dot-product
  pairing on $\mathbb{Q}_p^n$ and its ultrametric Cauchy--Schwarz bound.
* `PadicAnalysis.padicAddHaar`, `PadicAnalysis.padicAddHaar_integerBox`,
  `PadicAnalysis.padicAddHaar_one_eq_map`,
  `PadicAnalysis.integral_padicAddHaar_one`, `PadicAnalysis.padicAddHaar_padicBall`,
  `PadicAnalysis.padicAddHaar_real_padicBall`, `PadicAnalysis.padicAddHaar_padicSphere`,
  `PadicAnalysis.padicAddHaar_real_padicSphere`, `PadicAnalysis.padicAddHaar_smul_units`,
  `PadicAnalysis.padicAddHaar_smul`, `PadicAnalysis.integral_padicAddHaar_smul_units`,
  `PadicAnalysis.integral_padicAddHaar_smul`: canonical product additive Haar measure on
  $\mathbb{Q}_p^n$
  normalized by $\mu(\mathbb{Z}_p^n) = 1$, exact ball and sphere volumes, and homogeneous dilation
  scaling.
* `PadicAnalysis.padicFourier`, `PadicAnalysis.padicFourier_eq_localFourierTransform`,
  `PadicAnalysis.padicFourier_zero`, `PadicAnalysis.padicFourier_smul`,
  `PadicAnalysis.padicFourier_add`,
  `PadicAnalysis.padicFourier_dilate`, `PadicAnalysis.padicFourier_add_right`,
  `PadicAnalysis.padicFourier_mul_addChar`, `PadicAnalysis.padicFourier_indicator_padicBall`,
  `PadicAnalysis.padicFourier_mem_localSchwartz`, `PadicAnalysis.padicFourier_padicFourier`,
  `PadicAnalysis.padicFourier_inv`, `PadicAnalysis.integral_norm_sq_padicFourier`,
  `PadicAnalysis.integral_padicFourier_mul_conj`,
  `PadicAnalysis.padicFourier_zeroIntegral_bijective_punctured`,
  `PadicAnalysis.dense_localSchwartz_padicLp`,
  `PadicAnalysis.dense_zeroIntegralLocalSchwartz_padicLp`: canonical dot-product Fourier transform
  with
  respect to Tate's additive character $\psi_p$, exact ball-indicator duality, self-dual inversion,
  Plancherel and Parseval identities, punctured/zero-integral bijection, and $L^2$-density.
* `PadicAnalysis.padicConv`, `PadicAnalysis.padicConv_comm`,
  `PadicAnalysis.padicConv_mem_localSchwartz`,
  `PadicAnalysis.padicFourier_padicConv`: Schwartz convolution on $\mathbb{Q}_p^n$ and the Fourier
  convolution theorem.
* `PadicAnalysis.padicBall_zero_measure_two`, `PadicAnalysis.padicFourier_indicator_unitBall_two`,
  `PadicAnalysis.padicSphere_one_measure_two`: concrete $2$-adic non-vacuity witnesses.
-/

@[expose] public section

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace PadicAnalysis

/-! ### Ultrametric Balls, Spheres, and Dot Product on $\mathbb{Q}_p^n$ -/

section UltrametricBallsAndDot

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

/-- The closed ultrametric ball $B_p^n(\gamma) = \{x \in \mathbb{Q}_p^n \mid \|x\| \le p^\gamma\}$
of radius $p^\gamma$ ($\gamma \in \mathbb{Z}$) with respect to the supremum norm on
$\mathbb{Q}_p^n$. -/
def padicBall (γ : ℤ) : Set (Fin n → ℚ_[p]) :=
  {x : Fin n → ℚ_[p] | ‖x‖ ≤ (p : ℝ) ^ γ}

/-- Definitional formula for `PadicAnalysis.padicBall`. -/
theorem padicBall_def (γ : ℤ) :
    padicBall p n γ = {x : Fin n → ℚ_[p] | ‖x‖ ≤ (p : ℝ) ^ γ} := rfl

/-- Membership characterization of `PadicAnalysis.padicBall`. -/
@[simp, grind =]
theorem mem_padicBall_iff {γ : ℤ} {x : Fin n → ℚ_[p]} :
    x ∈ padicBall p n γ ↔ ‖x‖ ≤ (p : ℝ) ^ γ := Iff.rfl

/-- Zero belongs to every closed ultrametric ball `padicBall p n γ`. -/
theorem zero_mem_padicBall (γ : ℤ) : (0 : Fin n → ℚ_[p]) ∈ padicBall p n γ := by
  rw [mem_padicBall_iff, norm_zero]
  exact zpow_nonneg (Nat.cast_nonneg p) γ

/-- Monotonicity of `padicBall p n` in the radius exponent $\gamma \in \mathbb{Z}$. -/
theorem padicBall_monotone : Monotone (padicBall p n) := by
  intro a b hab x hx
  rw [mem_padicBall_iff] at hx ⊢
  exact hx.trans (zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) hab)

/-- The ultrametric sphere $S_p^n(\gamma) = \{x \in \mathbb{Q}_p^n \mid \|x\| = p^\gamma\}$
of radius $p^\gamma$ ($\gamma \in \mathbb{Z}$) with respect to the supremum norm on
$\mathbb{Q}_p^n$. -/
def padicSphere (γ : ℤ) : Set (Fin n → ℚ_[p]) :=
  {x : Fin n → ℚ_[p] | ‖x‖ = (p : ℝ) ^ γ}

/-- Definitional formula for `PadicAnalysis.padicSphere`. -/
theorem padicSphere_def (γ : ℤ) :
    padicSphere p n γ = {x : Fin n → ℚ_[p] | ‖x‖ = (p : ℝ) ^ γ} := rfl

/-- Membership characterization of `PadicAnalysis.padicSphere`. -/
@[simp, grind =]
theorem mem_padicSphere_iff {γ : ℤ} {x : Fin n → ℚ_[p]} :
    x ∈ padicSphere p n γ ↔ ‖x‖ = (p : ℝ) ^ γ := Iff.rfl

/-- Zero does not belong to any ultrametric sphere `padicSphere p n γ`. -/
theorem zero_notMem_padicSphere (γ : ℤ) : (0 : Fin n → ℚ_[p]) ∉ padicSphere p n γ := by
  rw [mem_padicSphere_iff, norm_zero]
  exact (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos : (0 : ℝ) < p) γ).ne'.symm

/-- Every element of `padicSphere p n γ` is nonzero. -/
theorem ne_zero_of_mem_padicSphere {γ : ℤ} {x : Fin n → ℚ_[p]} (hx : x ∈ padicSphere p n γ) :
    x ≠ 0 := by
  rintro rfl
  exact zero_notMem_padicSphere p n γ hx

/-- Identification of `padicBall p n γ` with the fractional coordinate lattice
`localLatticeBox ℚ_[p] n (-γ)`. -/
theorem padicBall_eq_localLatticeBox (γ : ℤ) :
    padicBall p n γ = (localLatticeBox ℚ_[p] n (-γ) : Set (Fin n → ℚ_[p])) := by
  ext x
  rw [mem_padicBall_iff, SetLike.mem_coe, mem_localLatticeBox_iff,
    pi_norm_le_iff_of_nonneg (zpow_nonneg (Nat.cast_nonneg p) γ)]
  refine forall_congr' fun i ↦ ?_
  rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg, Padic.natCard_residueField p]
  have hcast : (normalizedAbsoluteValue ℚ_[p] (x i) ≤ (p : ℚ≥0) ^ γ) ↔
      ((normalizedAbsoluteValue ℚ_[p] (x i) : ℚ≥0) : ℝ) ≤ ((p : ℚ≥0) ^ γ : ℝ) := by
    rw [← NNRat.cast_le (K := ℝ)]
    push_cast
    rfl
  rw [hcast]
  have hlhs : ((normalizedAbsoluteValue ℚ_[p] (x i) : ℚ≥0) : ℝ) = ‖x i‖ := by
    rw [show ((normalizedAbsoluteValue ℚ_[p] (x i) : ℚ≥0) : ℝ) =
        ((normalizedAbsoluteValue ℚ_[p] (x i) : ℝ≥0) : ℝ) from rfl,
      Padic.normalizedAbsoluteValue_eq_nnnorm p (x i), coe_nnNorm]
  have hrhs : ((p : ℚ≥0) ^ γ : ℝ) = (p : ℝ) ^ γ := by push_cast; rfl
  rw [hlhs, hrhs]

/-- For $n \ge 1$, the supremum norm of any nonzero $x \in \mathbb{Q}_p^n$ is an integer power
$p^\gamma$. -/
theorem norm_eq_zpow_of_ne_zero (hn : 1 ≤ n) {x : Fin n → ℚ_[p]} (hx : x ≠ 0) :
    ∃ γ : ℤ, ‖x‖ = (p : ℝ) ^ γ := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨⟨i, hi⟩, -⟩ := IsGreatest.pi_norm x
  dsimp only at hi
  have hxi : x i ≠ 0 := fun h0 ↦
    hx (norm_eq_zero.mp (by rw [← hi, h0, norm_zero]))
  exact ⟨-(x i).valuation, hi.symm.trans (Padic.norm_eq_zpow_neg_valuation hxi)⟩

/-- Shell decomposition $S_p^n(\gamma) = B_p^n(\gamma) \setminus B_p^n(\gamma - 1)$ for
$n \ge 1$. -/
theorem padicSphere_eq_sdiff (hn : 1 ≤ n) (γ : ℤ) :
    padicSphere p n γ = padicBall p n γ \ padicBall p n (γ - 1) := by
  ext x
  rw [Set.mem_sdiff, mem_padicSphere_iff, mem_padicBall_iff, mem_padicBall_iff]
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [norm_zero, not_le]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    exact ⟨fun h ↦ ((zpow_pos hp_pos γ).ne' h.symm).elim,
      fun ⟨_, hlt⟩ ↦ (lt_asymm hlt (zpow_pos hp_pos (γ - 1))).elim⟩
  · obtain ⟨k, hk⟩ := norm_eq_zpow_of_ne_zero p n hn hx
    have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
    have hmono := zpow_right_strictMono₀ hp1
    rw [hk, hmono.injective.eq_iff, hmono.le_iff_le, hmono.le_iff_le]
    omega

/-- Every closed ultrametric ball `padicBall p n γ` is open in $\mathbb{Q}_p^n$. -/
theorem isOpen_padicBall (γ : ℤ) : IsOpen (padicBall p n γ) := by
  rw [padicBall_eq_localLatticeBox]
  exact isOpen_localLatticeBox n (-γ)

/-- Every closed ultrametric ball `padicBall p n γ` is compact in $\mathbb{Q}_p^n$. -/
theorem isCompact_padicBall (γ : ℤ) : IsCompact (padicBall p n γ) := by
  rw [padicBall_eq_localLatticeBox]
  exact isCompact_localLatticeBox n (-γ)

/-- Every closed ultrametric ball `padicBall p n γ` is Borel measurable. -/
theorem measurableSet_padicBall [MeasurableSpace (Fin n → ℚ_[p])]
    [OpensMeasurableSpace (Fin n → ℚ_[p])] (γ : ℤ) :
    MeasurableSet (padicBall p n γ) :=
  (isOpen_padicBall p n γ).measurableSet

/-- For $n \ge 1$, every ultrametric sphere `padicSphere p n γ` is open in $\mathbb{Q}_p^n$. -/
theorem isOpen_padicSphere (hn : 1 ≤ n) (γ : ℤ) : IsOpen (padicSphere p n γ) := by
  rw [padicSphere_eq_sdiff p n hn γ]
  exact (isOpen_padicBall p n γ).sdiff (isCompact_padicBall p n (γ - 1)).isClosed

/-- For $n \ge 1$, every ultrametric sphere `padicSphere p n γ` is compact in $\mathbb{Q}_p^n$. -/
theorem isCompact_padicSphere (hn : 1 ≤ n) (γ : ℤ) : IsCompact (padicSphere p n γ) := by
  rw [padicSphere_eq_sdiff p n hn γ]
  exact (isCompact_padicBall p n γ).diff (isOpen_padicBall p n (γ - 1))

/-- For $n \ge 1$, every ultrametric sphere `padicSphere p n γ` is Borel measurable. -/
theorem measurableSet_padicSphere (hn : 1 ≤ n) [MeasurableSpace (Fin n → ℚ_[p])]
    [OpensMeasurableSpace (Fin n → ℚ_[p])] (γ : ℤ) :
    MeasurableSet (padicSphere p n γ) :=
  (isOpen_padicSphere p n hn γ).measurableSet

/-- Ultrametric spheres of distinct radii are pairwise disjoint. -/
theorem pairwiseDisjoint_padicSphere :
    Pairwise (Function.onFun Disjoint (padicSphere p n)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  rw [mem_padicSphere_iff] at hxi hxj
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ne : (p : ℝ) ≠ 1 := Nat.cast_ne_one.mpr (Fact.out : p.Prime).ne_one
  exact hij ((zpow_right_inj₀ hp_pos hp_ne).mp (hxi.symm.trans hxj))

/-- For $n \ge 1$, $\mathbb{Q}_p^n \setminus \{0\}$ is partitioned by the spheres
`padicSphere p n γ` ($\gamma \in \mathbb{Z}$). -/
theorem iUnion_padicSphere_eq_compl_zero (hn : 1 ≤ n) :
    (⋃ γ : ℤ, padicSphere p n γ) = ({0}ᶜ : Set (Fin n → ℚ_[p])) := by
  ext x
  rw [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ne_zero_of_mem_padicSphere p n hγ, fun hx ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := norm_eq_zpow_of_ne_zero p n hn hx
  exact ⟨γ, (mem_padicSphere_iff p n).mpr hγ⟩

/-- Isosceles triangle equality for differences in $\mathbb{Q}_p^n$: if $\|x\| \ne \|y\|$, then
$\|x - y\| = \max(\|x\|, \|y\|)$. -/
theorem norm_sub_eq_max_of_ne_norm {x y : Fin n → ℚ_[p]} (h : ‖x‖ ≠ ‖y‖) :
    ‖x - y‖ = max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using h)

/-- Isosceles triangle equality for sums in $\mathbb{Q}_p^n$: if $\|x\| \ne \|y\|$, then
$\|x + y\| = \max(\|x\|, \|y\|)$. -/
theorem norm_add_eq_max_of_ne_norm {x y : Fin n → ℚ_[p]} (h : ‖x‖ ≠ ‖y‖) :
    ‖x + y‖ = max ‖x‖ ‖y‖ :=
  IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h

section DotProduct

variable {p n}

/-- Canonical dot product $\langle x, y \rangle = \sum_{i=0}^{n-1} x_i y_i$ on
$\mathbb{Q}_p^n = (\mathrm{Fin}\,n \to \mathbb{Q}_p)$. -/
noncomputable def padicDot (x y : Fin n → ℚ_[p]) : ℚ_[p] :=
  ∑ i : Fin n, x i * y i

/-- Definitional formula for `PadicAnalysis.padicDot`. -/
theorem padicDot_def (x y : Fin n → ℚ_[p]) :
    padicDot x y = ∑ i : Fin n, x i * y i := rfl

/-- Symmetry of `PadicAnalysis.padicDot`. -/
theorem padicDot_comm (x y : Fin n → ℚ_[p]) : padicDot x y = padicDot y x := by
  simp only [padicDot, mul_comm]

/-- Left additivity of `PadicAnalysis.padicDot`. -/
@[simp]
theorem padicDot_add_left (x y z : Fin n → ℚ_[p]) :
    padicDot (x + y) z = padicDot x z + padicDot y z := by
  simp [padicDot, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `PadicAnalysis.padicDot`. -/
@[simp]
theorem padicDot_add_right (x y z : Fin n → ℚ_[p]) :
    padicDot x (y + z) = padicDot x y + padicDot x z := by
  simp [padicDot, mul_add, Finset.sum_add_distrib]

/-- Left scalar linearity of `PadicAnalysis.padicDot`. -/
@[simp]
theorem padicDot_smul_left (c : ℚ_[p]) (x y : Fin n → ℚ_[p]) :
    padicDot (c • x) y = c * padicDot x y := by
  simp [padicDot, Finset.mul_sum, mul_assoc]

/-- Right scalar linearity of `PadicAnalysis.padicDot`. -/
@[simp]
theorem padicDot_smul_right (c : ℚ_[p]) (x y : Fin n → ℚ_[p]) :
    padicDot x (c • y) = c * padicDot x y := by
  simp [padicDot, Finset.mul_sum, mul_left_comm]

/-- Left negation of `PadicAnalysis.padicDot`. -/
@[simp]
theorem padicDot_neg_left (x y : Fin n → ℚ_[p]) :
    padicDot (-x) y = -padicDot x y := by
  simp [padicDot]

/-- Right negation of `PadicAnalysis.padicDot`. -/
@[simp]
theorem padicDot_neg_right (x y : Fin n → ℚ_[p]) :
    padicDot x (-y) = -padicDot x y := by
  simp [padicDot]

/-- Left zero of `PadicAnalysis.padicDot`. -/
@[simp]
theorem padicDot_zero_left (y : Fin n → ℚ_[p]) : padicDot (0 : Fin n → ℚ_[p]) y = 0 := by
  simp [padicDot]

/-- Right zero of `PadicAnalysis.padicDot`. -/
@[simp]
theorem padicDot_zero_right (x : Fin n → ℚ_[p]) : padicDot x (0 : Fin n → ℚ_[p]) = 0 := by
  simp [padicDot]

/-- Ultrametric Cauchy--Schwarz inequality: $\|\langle x, y \rangle\|_p \le \|x\| \cdot \|y\|$. -/
theorem norm_padicDot_le (x y : Fin n → ℚ_[p]) : ‖padicDot x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [padicDot_def]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg x) (norm_nonneg y)) fun i _ ↦ ?_
  rw [norm_mul]
  exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)

end DotProduct

/-- The canonical dot product on $\mathbb{Q}_p^n$ bundled as a $\mathbb{Q}_p$-bilinear form. -/
noncomputable def padicDotBilin : LinearMap.BilinForm ℚ_[p] (Fin n → ℚ_[p]) where
  toFun x :=
    { toFun := fun y ↦ padicDot x y
      map_add' := padicDot_add_right x
      map_smul' := fun c y ↦ by simp [smul_eq_mul] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ padicDot_add_left x₁ x₂ y
  map_smul' c x := LinearMap.ext fun y ↦ by simp [smul_eq_mul]

/-- Evaluation of `PadicAnalysis.padicDotBilin`. -/
@[simp, grind =]
theorem padicDotBilin_apply (x y : Fin n → ℚ_[p]) :
    padicDotBilin p n x y = padicDot x y := rfl

/-- `padicDotBilin p n` is symmetric. -/
theorem padicDotBilin_isSymm : (padicDotBilin p n).IsSymm :=
  ⟨fun x y ↦ padicDot_comm x y⟩

/-- `padicDotBilin p n` is nondegenerate. -/
theorem padicDotBilin_nondegenerate : (padicDotBilin p n).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · ext i
    have hi := hx (Pi.single i (1 : ℚ_[p]))
    simpa [padicDotBilin, padicDot, Pi.single_apply] using hi
  · ext i
    have hi := hy (Pi.single i (1 : ℚ_[p]))
    simpa [padicDotBilin, padicDot, Pi.single_apply] using hi

end UltrametricBallsAndDot

/-! ### Canonical Additive Haar Measure on $\mathbb{Q}_p^n$ -/

section PadicAddHaar

private lemma ennreal_natCast_zpow_toReal (p : ℕ) (hp : 0 < p) (m : ℤ) :
    ((p : ℝ≥0∞) ^ m).toReal = (p : ℝ) ^ m := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have heq : (p : ℝ≥0∞) ^ m = ENNReal.ofReal ((p : ℝ) ^ m) := by
    rw [← Real.rpow_intCast, ← ENNReal.ofReal_rpow_of_pos hp_pos, ENNReal.ofReal_natCast,
      ENNReal.rpow_intCast]
  rw [heq, ENNReal.toReal_ofReal (zpow_nonneg hp_pos.le m)]

private lemma ennreal_natCast_zpow_mul (p : ℕ) (hp : 0 < p) (a b : ℤ) :
    ((p : ℝ≥0∞) ^ a) ^ b = (p : ℝ≥0∞) ^ (a * b) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have ha : ENNReal.ofReal ((p : ℝ) ^ a) = (p : ℝ≥0∞) ^ a := by
    rw [← Real.rpow_intCast (p : ℝ) a, ← ENNReal.ofReal_rpow_of_pos hp_pos, ENNReal.ofReal_natCast,
      ENNReal.rpow_intCast]
  have hb : ENNReal.ofReal (((p : ℝ) ^ a) ^ b) = (ENNReal.ofReal ((p : ℝ) ^ a)) ^ b := by
    rw [← Real.rpow_intCast ((p : ℝ) ^ a) b, ← ENNReal.ofReal_rpow_of_pos (zpow_pos hp_pos a),
      ENNReal.rpow_intCast]
  have hab : ENNReal.ofReal ((p : ℝ) ^ (a * b)) = (p : ℝ≥0∞) ^ (a * b) := by
    rw [← Real.rpow_intCast (p : ℝ) (a * b), ← ENNReal.ofReal_rpow_of_pos hp_pos,
      ENNReal.ofReal_natCast, ENNReal.rpow_intCast]
  rw [← ha, ← hb, ← hab, ← zpow_mul]

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (n : ℕ)

/-- The canonical product additive Haar measure $\mu_p^n$ on $\mathbb{Q}_p^n$, normalized so that
$\mu_p^n(\mathbb{Z}_p^n) = 1$. -/
noncomputable def padicAddHaar : Measure (Fin n → ℚ_[p]) :=
  Measure.pi (fun _ : Fin n ↦ TauCeti.localAddHaar ℚ_[p])

/-- Definitional formula for `PadicAnalysis.padicAddHaar`. -/
theorem padicAddHaar_def :
    padicAddHaar p n = Measure.pi (fun _ : Fin n ↦ TauCeti.localAddHaar ℚ_[p]) := rfl

/-- `padicAddHaar p n` gives mass $1$ to `integerBox ℚ_[p] (Fin n)`. -/
@[simp, grind =]
theorem padicAddHaar_integerBox :
    padicAddHaar p n (integerBox ℚ_[p] (Fin n)) = 1 := by
  rw [padicAddHaar_def, integerBox_def, Measure.pi_pi]
  simp

private noncomputable def integerBoxPositiveCompacts :
    TopologicalSpace.PositiveCompacts (Fin n → ℚ_[p]) :=
  ⟨⟨integerBox ℚ_[p] (Fin n), isCompact_integerBox⟩, by
    rw [isOpen_integerBox.interior_eq]
    exact ⟨0, mem_integerBox.mpr fun _ ↦ zero_mem _⟩⟩

private theorem isAddLeftInvariant_padicAddHaar :
    IsAddLeftInvariant (padicAddHaar p n) := by
  rw [← forall_measure_preimage_add_iff]
  intro g A hA
  have hmap : (padicAddHaar p n).map (fun h : Fin n → ℚ_[p] ↦ g + h) = padicAddHaar p n := by
    rw [padicAddHaar_def]
    have _ : ∀ i : Fin n,
        SigmaFinite ((TauCeti.localAddHaar ℚ_[p]).map (fun x : ℚ_[p] ↦ g i + x)) :=
      fun i ↦ by rw [map_add_left_eq_self]; infer_instance
    have hpi := Measure.pi_map_pi (μ := fun _ : Fin n ↦ TauCeti.localAddHaar ℚ_[p])
      (f := fun (i : Fin n) (x : ℚ_[p]) ↦ g i + x)
      (fun i ↦ (measurable_const_add (g i)).aemeasurable)
    have hcomp : (fun (x : Fin n → ℚ_[p]) (i : Fin n) ↦ g i + x i) = fun x ↦ g + x := by
      ext x i
      rfl
    rw [hcomp] at hpi
    rw [hpi]
    congr 1
    ext1 i
    exact map_add_left_eq_self (TauCeti.localAddHaar ℚ_[p]) (g i)
  rw [← Measure.map_apply (measurable_const_add g) hA, hmap]

/-- `padicAddHaar p n` is an additive Haar measure on $\mathbb{Q}_p^n$. -/
instance instIsAddHaarMeasurePadicAddHaar : (padicAddHaar p n).IsAddHaarMeasure := by
  have _ : IsAddLeftInvariant (padicAddHaar p n) := isAddLeftInvariant_padicAddHaar p n
  refine Measure.isAddHaarMeasure_of_isCompact_nonempty_interior (padicAddHaar p n)
    (integerBoxPositiveCompacts p n) (integerBoxPositiveCompacts p n).isCompact
    (integerBoxPositiveCompacts p n).interior_nonempty ?_ ?_
  · change padicAddHaar p n (integerBox ℚ_[p] (Fin n)) ≠ 0
    rw [padicAddHaar_integerBox]
    exact one_ne_zero
  · change padicAddHaar p n (integerBox ℚ_[p] (Fin n)) ≠ ∞
    rw [padicAddHaar_integerBox]
    exact ENNReal.one_ne_top

/-- `padicAddHaar p n` is $\sigma$-finite on $\mathbb{Q}_p^n$. -/
instance instSigmaFinitePadicAddHaar : SigmaFinite (padicAddHaar p n) := by
  rw [padicAddHaar_def]
  infer_instance

/-- `padicAddHaar p n` is a regular Borel measure on $\mathbb{Q}_p^n$. -/
instance instRegularPadicAddHaar : Regular (padicAddHaar p n) := by
  refine Measure.regular_of_isAddLeftInvariant
    (integerBoxPositiveCompacts p n).isCompact
    (integerBoxPositiveCompacts p n).interior_nonempty ?_
  change padicAddHaar p n (integerBox ℚ_[p] (Fin n)) ≠ ∞
  rw [padicAddHaar_integerBox]
  exact ENNReal.one_ne_top

/-- In dimension $n = 1$, `padicAddHaar p 1` is the pushforward of `localAddHaar ℚ_[p]` under
`x ↦ (fun _ : Fin 1 ↦ x)`. -/
theorem padicAddHaar_one_eq_map :
    padicAddHaar p 1 = (TauCeti.localAddHaar ℚ_[p]).map (fun x : ℚ_[p] ↦ fun _ : Fin 1 ↦ x) := by
  rw [padicAddHaar_def]
  exact (MeasureTheory.measurePreserving_funUnique
    (TauCeti.localAddHaar ℚ_[p]) (Fin 1)).symm.map_eq.symm

/-- Integration against `padicAddHaar p 1` reduces to integration against
`localAddHaar ℚ_[p]`. -/
theorem integral_padicAddHaar_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 1 → ℚ_[p]) → E) :
    ∫ x, f x ∂(padicAddHaar p 1) =
      ∫ t : ℚ_[p], f (fun _ : Fin 1 ↦ t) ∂(TauCeti.localAddHaar ℚ_[p]) := by
  rw [padicAddHaar_one_eq_map]
  exact integral_map_equiv (MeasurableEquiv.funUnique (Fin 1) ℚ_[p]).symm f

/-- Haar volume of the closed ultrametric ball:
$\mu_p^n(B_p^n(\gamma)) = p^{n \gamma}$ for every $\gamma \in \mathbb{Z}$. -/
@[simp, grind =]
theorem padicAddHaar_padicBall (γ : ℤ) :
    padicAddHaar p n (padicBall p n γ) = (p : ℝ≥0∞) ^ ((n : ℤ) * γ) := by
  rw [padicBall_eq_localLatticeBox, localLatticeBox_def, AddSubgroup.coe_pi,
    padicAddHaar_def, Measure.pi_pi]
  simp_rw [valuationBallAddSubgroup_def, localAddHaar_valuationBall,
    Padic.natCard_residueField p, neg_neg]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← zpow_natCast,
    ennreal_natCast_zpow_mul p (Fact.out : p.Prime).pos γ (n : ℤ), mul_comm γ (n : ℤ)]

/-- Real Haar volume of the closed ultrametric ball:
$\mu_p^n(B_p^n(\gamma)) = p^{n \gamma}$ in $\mathbb{R}$ for every $\gamma \in \mathbb{Z}$. -/
@[simp, grind =]
theorem padicAddHaar_real_padicBall (γ : ℤ) :
    (padicAddHaar p n).real (padicBall p n γ) = (p : ℝ) ^ ((n : ℤ) * γ) := by
  rw [Measure.real, padicAddHaar_padicBall]
  exact ennreal_natCast_zpow_toReal p (Fact.out : p.Prime).pos ((n : ℤ) * γ)

/-- Haar volume of the ultrametric sphere for $n \ge 1$:
$\mu_p^n(S_p^n(\gamma)) = (1 - p^{-n})\,p^{n \gamma}$ for every $\gamma \in \mathbb{Z}$. -/
@[simp, grind =]
theorem padicAddHaar_padicSphere (hn : 1 ≤ n) (γ : ℤ) :
    padicAddHaar p n (padicSphere p n γ) =
      (1 - (p : ℝ≥0∞) ^ (-(n : ℤ))) * (p : ℝ≥0∞) ^ ((n : ℤ) * γ) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_top : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
  have hsub : padicBall p n (γ - 1) ⊆ padicBall p n γ :=
    padicBall_monotone p n (by omega)
  have hfin : padicAddHaar p n (padicBall p n (γ - 1)) ≠ ∞ := by
    rw [padicAddHaar_padicBall]
    exact ENNReal.zpow_ne_top hp0 hp_top _
  rw [padicSphere_eq_sdiff p n hn γ,
    measure_sdiff hsub (measurableSet_padicBall p n (γ - 1)).nullMeasurableSet hfin,
    padicAddHaar_padicBall, padicAddHaar_padicBall]
  have hsplit : (p : ℝ≥0∞) ^ ((n : ℤ) * (γ - 1)) =
      (p : ℝ≥0∞) ^ (-(n : ℤ)) * (p : ℝ≥0∞) ^ ((n : ℤ) * γ) := by
    rw [show (n : ℤ) * (γ - 1) = -(n : ℤ) + (n : ℤ) * γ by ring, ENNReal.zpow_add hp0 hp_top]
  rw [hsplit, ENNReal.sub_mul (fun _ _ ↦ ENNReal.zpow_ne_top hp0 hp_top _), one_mul]

/-- Real Haar volume of the ultrametric sphere for $n \ge 1$:
$\mu_p^n(S_p^n(\gamma)) = (1 - p^{-n})\,p^{n \gamma}$ in $\mathbb{R}$ for every
$\gamma \in \mathbb{Z}$. -/
@[simp, grind =]
theorem padicAddHaar_real_padicSphere (hn : 1 ≤ n) (γ : ℤ) :
    (padicAddHaar p n).real (padicSphere p n γ) =
      (1 - (p : ℝ) ^ (-(n : ℤ))) * (p : ℝ) ^ ((n : ℤ) * γ) := by
  have hle : (p : ℝ≥0∞) ^ (-(n : ℤ)) ≤ 1 := by
    rw [ENNReal.zpow_neg, zpow_natCast]
    exact ENNReal.inv_le_one.mpr (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le))
  rw [Measure.real, padicAddHaar_padicSphere p n hn γ, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
    ennreal_natCast_zpow_toReal p (Fact.out : p.Prime).pos (-(n : ℤ)),
    ennreal_natCast_zpow_toReal p (Fact.out : p.Prime).pos ((n : ℤ) * γ)]

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma units_smul_integerBox_eq_padicBall (t : ℚ_[p]ˣ) :
    t • integerBox ℚ_[p] (Fin n) = padicBall p n (-(t : ℚ_[p]).valuation) := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem, mem_integerBox, mem_padicBall_iff,
    pi_norm_le_iff_of_nonneg (zpow_nonneg (Nat.cast_nonneg p) _)]
  refine forall_congr' fun i ↦ ?_
  change (t⁻¹ • x i : ℚ_[p]) ∈ (𝒪[ℚ_[p]] : Set ℚ_[p]) ↔ _
  rw [← valuationBall_zero, mem_valuationBall_iff_normalizedAbsoluteValue_le,
    Padic.natCard_residueField p, neg_zero, zpow_zero]
  have hcast : (normalizedAbsoluteValue ℚ_[p] (t⁻¹ • x i) ≤ 1) ↔
      ((normalizedAbsoluteValue ℚ_[p] (t⁻¹ • x i) : ℚ≥0) : ℝ) ≤ 1 := by
    rw [← NNRat.cast_le (K := ℝ)]
    push_cast
    rfl
  rw [hcast]
  have hlhs : ((normalizedAbsoluteValue ℚ_[p] (t⁻¹ • x i) : ℚ≥0) : ℝ) = ‖t⁻¹ • x i‖ := by
    rw [show ((normalizedAbsoluteValue ℚ_[p] (t⁻¹ • x i) : ℚ≥0) : ℝ) =
        ((normalizedAbsoluteValue ℚ_[p] (t⁻¹ • x i) : ℝ≥0) : ℝ) from rfl,
      Padic.normalizedAbsoluteValue_eq_nnnorm p (t⁻¹ • x i), coe_nnNorm]
  rw [hlhs, Units.smul_def, smul_eq_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
    Padic.norm_eq_zpow_neg_valuation t.ne_zero,
    inv_mul_le_one₀ (zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _)]

/-- Dilation scaling of `padicAddHaar p n` by a $p$-adic unit $t \in \mathbb{Q}_p^\times$:
$\mu_p^n(t \cdot s) = \|t\|_p^n\,\mu_p^n(s)$. -/
theorem padicAddHaar_smul_units (t : ℚ_[p]ˣ) (s : Set (Fin n → ℚ_[p])) :
    padicAddHaar p n ((t : ℚ_[p]) • s) = (‖(t : ℚ_[p])‖₊ : ℝ≥0∞) ^ n * padicAddHaar p n s := by
  have hchar : distribHaarChar (Fin n → ℚ_[p]) t = ‖(t : ℚ_[p])‖₊ ^ n := by
    refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := padicAddHaar p n)
      (s := integerBox ℚ_[p] (Fin n))
      (by rw [padicAddHaar_integerBox]; exact one_ne_zero)
      (by rw [padicAddHaar_integerBox]; exact ENNReal.one_ne_top) ?_
    rw [units_smul_integerBox_eq_padicBall, padicAddHaar_padicBall, padicAddHaar_integerBox,
      mul_one]
    have hnorm : (‖(t : ℚ_[p])‖₊ : ℝ≥0∞) = (p : ℝ≥0∞) ^ (-(t : ℚ_[p]).valuation) := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Padic.norm_eq_zpow_neg_valuation t.ne_zero,
        ← Real.rpow_intCast, ← ENNReal.ofReal_rpow_of_pos hp_pos, ENNReal.ofReal_natCast,
        ENNReal.rpow_intCast]
    rw [ENNReal.coe_pow, hnorm, ← zpow_natCast,
      ennreal_natCast_zpow_mul p (Fact.out : p.Prime).pos (-(t : ℚ_[p]).valuation) (n : ℤ),
      mul_comm]
  change padicAddHaar p n (t • s) = _
  rw [← distribHaarChar_mul (padicAddHaar p n) t s, hchar, ENNReal.coe_pow]

private lemma padicAddHaar_univ_eq_top (hn : n ≠ 0) :
    padicAddHaar p n Set.univ = ∞ := by
  by_contra hfin
  have hle : ∀ γ : ℤ, (p : ℝ≥0∞) ^ ((n : ℤ) * γ) ≤ padicAddHaar p n Set.univ := fun γ ↦ by
    rw [← padicAddHaar_padicBall p n γ]
    exact measure_mono (Set.subset_univ _)
  have hlt : padicAddHaar p n Set.univ < ∞ := lt_top_iff_ne_top.mpr hfin
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hlt.ne
  have hp_ge : (2 : ℝ≥0∞) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpow : (p : ℝ≥0∞) ^ ((n : ℤ) * (N : ℤ)) ≥ (N : ℝ≥0∞) := by
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have h1 : (N : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ N := by
      exact_mod_cast (Nat.lt_pow_self (n := N) one_lt_two).le
    have h2 : (2 : ℝ≥0∞) ^ N ≤ (p : ℝ≥0∞) ^ ((n : ℤ) * (N : ℤ)) := by
      rw [← Int.natCast_mul, zpow_natCast]
      calc (2 : ℝ≥0∞) ^ N ≤ (2 : ℝ≥0∞) ^ (n * N) :=
            pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_left N hn1)
        _ ≤ (p : ℝ≥0∞) ^ (n * N) := pow_le_pow_left' hp_ge (n * N)
    exact h1.trans h2
  exact not_lt_of_ge (hpow.trans (hle N)) hN

/-- General dilation scaling of `padicAddHaar p n` by any scalar $t \in \mathbb{Q}_p$:
$\mu_p^n(t \cdot s) = \|t\|_p^n\,\mu_p^n(s)$. -/
theorem padicAddHaar_smul (t : ℚ_[p]) (s : Set (Fin n → ℚ_[p])) :
    padicAddHaar p n (t • s) = (‖t‖₊ : ℝ≥0∞) ^ n * padicAddHaar p n s := by
  rcases eq_or_ne t 0 with rfl | ht
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · rw [zero_smul_set hs]
      have hzero : padicAddHaar p n ({0} : Set (Fin n → ℚ_[p])) = (0 : ℝ≥0∞) ^ n := by
        rw [padicAddHaar_def, Measure.pi_singleton]
        change ∏ _ : Fin n, TauCeti.localAddHaar ℚ_[p] {0} = (0 : ℝ≥0∞) ^ n
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField]
      change padicAddHaar p n ({0} : Set (Fin n → ℚ_[p])) = _
      rw [hzero, nnNorm_zero, ENNReal.coe_zero]
      rcases eq_or_ne n 0 with rfl | hn
      · have huniv0 : (padicAddHaar p 0) Set.univ = 1 := by
          rw [← Subsingleton.eq_univ_of_nonempty
            (⟨0, mem_integerBox.mpr fun i ↦ Fin.elim0 i⟩ : (integerBox ℚ_[p] (Fin 0)).Nonempty),
            padicAddHaar_integerBox]
        simp [Subsingleton.eq_univ_of_nonempty hs, huniv0]
      · simp [zero_pow hn]
  · simpa using padicAddHaar_smul_units p n (Units.mk0 t ht) s

/-- Change of variables under unit dilation in integrals against `padicAddHaar p n`. -/
theorem integral_padicAddHaar_smul_units {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin n → ℚ_[p]) → E) (t : ℚ_[p]ˣ) :
    ∫ x, f ((t : ℚ_[p]) • x) ∂(padicAddHaar p n) =
      (‖(t : ℚ_[p])‖⁻¹ ^ n) • ∫ x, f x ∂(padicAddHaar p n) := by
  let e : (Fin n → ℚ_[p]) ≃ₜ (Fin n → ℚ_[p]) :=
    Homeomorph.smulOfNeZero (t : ℚ_[p]) t.ne_zero
  have hmap : (padicAddHaar p n).map e = (((‖(t : ℚ_[p])‖₊ : ℝ≥0∞)⁻¹) ^ n) • padicAddHaar p n := by
    ext s hs
    have hpre : e ⁻¹' s = ((t⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) • s := by
      ext x
      simp only [e, Homeomorph.smulOfNeZero_apply, mem_preimage, mem_smul_set]
      refine ⟨fun hx ↦ ⟨(t : ℚ_[p]) • x, hx, ?_⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
      · rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      · rwa [show (t : ℚ_[p]) • x = y by
          rw [← hxy, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]]
    rw [Measure.map_apply e.continuous.measurable hs, hpre, padicAddHaar_smul_units,
      smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, nnNorm_inv,
      ENNReal.coe_inv (nnNorm_ne_zero_iff.mpr t.ne_zero)]
  have heq := integral_map_equiv e.toMeasurableEquiv (μ := padicAddHaar p n) f
  change ∫ u, f u ∂((padicAddHaar p n).map e) = ∫ x, f ((t : ℚ_[p]) • x) ∂(padicAddHaar p n) at heq
  rw [hmap, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.coe_toReal,
    coe_nnNorm] at heq
  exact heq.symm

/-- Change of variables under scalar dilation in integrals against `padicAddHaar p n`. -/
theorem integral_padicAddHaar_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin n → ℚ_[p]) → E) (t : ℚ_[p]) :
    ∫ x, f (t • x) ∂(padicAddHaar p n) =
      (‖t‖⁻¹ ^ n) • ∫ x, f x ∂(padicAddHaar p n) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rcases eq_or_ne n 0 with rfl | hn
    · simp only [zero_smul, norm_zero, inv_zero, pow_zero, one_smul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      rw [Subsingleton.elim x 0]
    · simp only [zero_smul, norm_zero, inv_zero, zero_pow hn]
      by_cases hf0 : f 0 = 0
      · simp [hf0]
      · have hnot : ¬ Integrable (fun _ : Fin n → ℚ_[p] ↦ f 0) (padicAddHaar p n) := by
          rw [integrable_const_iff]
          rintro (h0 | huniv)
          · exact hf0 h0
          · exact absurd (padicAddHaar_univ_eq_top p n hn) huniv.measure_univ_lt_top.ne
        rw [integral_undef hnot]
  · simpa using integral_padicAddHaar_smul_units p n f (Units.mk0 t ht)

end PadicAddHaar

/-! ### Canonical $p$-adic Fourier Transform, Ball Duality, and Plancherel/Parseval -/

section PadicFourierTransform

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (n : ℕ)

/-- Canonical $p$-adic Fourier transform on $\mathbb{Q}_p^n = (\mathrm{Fin}\,n \to \mathbb{Q}_p)$
with respect to Tate's additive character $\psi_p$, the dot product `padicDot`, and the canonical
product Haar measure `padicAddHaar p n`:
$$\mathcal{F}_p f(y) = \int_{\mathbb{Q}_p^n} f(x)\,\psi_p(\langle x, y \rangle)\,d\mu_p^n(x).$$ -/
noncomputable def padicFourier (f : (Fin n → ℚ_[p]) → ℂ) (y : Fin n → ℚ_[p]) : ℂ :=
  ∫ x, f x * TauCeti.padicCanonicalAddChar p (padicDot x y) ∂(padicAddHaar p n)

/-- Definitional formula for `PadicAnalysis.padicFourier`. -/
theorem padicFourier_def (f : (Fin n → ℚ_[p]) → ℂ) (y : Fin n → ℚ_[p]) :
    padicFourier p n f y =
      ∫ x, f x * TauCeti.padicCanonicalAddChar p (padicDot x y) ∂(padicAddHaar p n) := rfl

/-- Bridge identifying `PadicAnalysis.padicFourier` with `TauCeti.localFourierTransform`. -/
theorem padicFourier_eq_localFourierTransform (f : (Fin n → ℚ_[p]) → ℂ) :
    padicFourier p n f =
      localFourierTransform (padicDotBilin p n) (padicCanonicalAddChar p)
        (padicAddHaar p n) f := rfl

/-- Evaluating `padicFourier p n f` at $y = 0$ yields $\int_{\mathbb{Q}_p^n} f\,d\mu_p^n$. -/
@[simp, grind =]
theorem padicFourier_zero (f : (Fin n → ℚ_[p]) → ℂ) :
    padicFourier p n f 0 = ∫ x, f x ∂(padicAddHaar p n) := by
  rw [padicFourier_eq_localFourierTransform, localFourierTransform_zero]

/-- Complex scalar homogeneity of `PadicAnalysis.padicFourier`. -/
theorem padicFourier_smul (c : ℂ) (f : (Fin n → ℚ_[p]) → ℂ) :
    padicFourier p n (c • f) = c • padicFourier p n f := by
  rw [padicFourier_eq_localFourierTransform, localFourierTransform_smul]
  rfl

/-- Additivity of `PadicAnalysis.padicFourier` on $C_c^\infty(\mathbb{Q}_p^n)$. -/
theorem padicFourier_add {f g : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) (hg : g ∈ localSchwartz (Fin n → ℚ_[p])) :
    padicFourier p n (f + g) = padicFourier p n f + padicFourier p n g := by
  have hcont : Continuous (padicCanonicalAddChar p) :=
    (isSmoothUnitaryAddChar_iff.mp (isSmoothUnitaryAddChar_padicCanonicalAddChar p)).1
  rw [padicFourier_eq_localFourierTransform,
    localFourierTransform_add (padicDotBilin p n) hcont (padicAddHaar p n) hf hg]
  rfl

/-- Negation linearity of `PadicAnalysis.padicFourier`. -/
theorem padicFourier_neg (f : (Fin n → ℚ_[p]) → ℂ) :
    padicFourier p n (-f) = -padicFourier p n f := by
  rw [show -f = (-1 : ℂ) • f by ext x; simp, padicFourier_smul, neg_one_smul]

/-- Subtraction linearity of `PadicAnalysis.padicFourier` on $C_c^\infty(\mathbb{Q}_p^n)$. -/
theorem padicFourier_sub {f g : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) (hg : g ∈ localSchwartz (Fin n → ℚ_[p])) :
    padicFourier p n (f - g) = padicFourier p n f - padicFourier p n g := by
  rw [sub_eq_add_neg, padicFourier_add p n hf (neg_mem hg), padicFourier_neg, sub_eq_add_neg]

/-- Unit dilation equivariance for `PadicAnalysis.padicFourier`. -/
theorem padicFourier_dilate_units (f : (Fin n → ℚ_[p]) → ℂ) (t : ℚ_[p]ˣ)
    (y : Fin n → ℚ_[p]) :
    padicFourier p n (fun x ↦ f ((t : ℚ_[p]) • x)) y =
      ((‖(t : ℚ_[p])‖⁻¹ ^ n : ℝ) : ℂ) *
        padicFourier p n f (((t⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) • y) := by
  rw [padicFourier_eq_localFourierTransform,
    localFourierTransform_dilate (padicDotBilin p n) (padicCanonicalAddChar p)
      (padicAddHaar p n) f t y]
  congr 2
  rw [show (normalizedAbsoluteValue ℚ_[p] (t : ℚ_[p]) : ℝ) =
      ((normalizedAbsoluteValue ℚ_[p] (t : ℚ_[p]) : ℝ≥0) : ℝ) from rfl,
    Padic.normalizedAbsoluteValue_eq_nnnorm p (t : ℚ_[p]), coe_nnNorm]
  push_cast
  rfl

/-- General scalar dilation equivariance for `PadicAnalysis.padicFourier`:
$\mathcal{F}_p(x \mapsto f(t x))(y) = \|t\|_p^{-n}\,\mathcal{F}_p f(t^{-1} y)$ for all
$t \in \mathbb{Q}_p$. -/
theorem padicFourier_dilate (f : (Fin n → ℚ_[p]) → ℂ) (t : ℚ_[p]) (y : Fin n → ℚ_[p]) :
    padicFourier p n (fun x ↦ f (t • x)) y =
      ((‖t‖⁻¹ ^ n : ℝ) : ℂ) * padicFourier p n f (t⁻¹ • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rcases eq_or_ne n 0 with rfl | hn
    · simp only [zero_smul, norm_zero, inv_zero, pow_zero, Complex.ofReal_one, one_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
    · simp only [zero_smul, norm_zero, inv_zero, zero_pow hn, Complex.ofReal_zero, zero_mul]
      rw [padicFourier_def]
      by_cases hf0 : f 0 = 0
      · simp [hf0]
      · have hnot : ¬ Integrable (fun x : Fin n → ℚ_[p] ↦
            f 0 * padicCanonicalAddChar p (padicDot x y)) (padicAddHaar p n) := by
          intro hint
          have hnorm : Integrable (fun _ : Fin n → ℚ_[p] ↦ ‖f 0‖) (padicAddHaar p n) := by
            refine hint.norm.congr (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [norm_mul, (isSmoothUnitaryAddChar_iff.mp
              (isSmoothUnitaryAddChar_padicCanonicalAddChar p)).2.1, mul_one]
          rw [integrable_const_iff] at hnorm
          rcases hnorm with h0 | huniv
          · exact hf0 (norm_eq_zero.mp h0)
          · exact absurd (padicAddHaar_univ_eq_top p n hn) huniv.measure_univ_lt_top.ne
        exact integral_undef hnot
  · simpa using padicFourier_dilate_units p n f (Units.mk0 t ht) y

/-- Right translation equivariance for `PadicAnalysis.padicFourier`:
$\mathcal{F}_p(x \mapsto f(x + b))(y) = \psi_p(-\langle b, y \rangle)\,\mathcal{F}_p f(y)$. -/
theorem padicFourier_add_right (f : (Fin n → ℚ_[p]) → ℂ) (b y : Fin n → ℚ_[p]) :
    padicFourier p n (fun x ↦ f (x + b)) y =
      padicCanonicalAddChar p (-padicDot b y) * padicFourier p n f y := by
  rw [padicFourier_def, padicFourier_def, ← integral_const_mul]
  have hrew : (fun x : Fin n → ℚ_[p] ↦
      f (x + b) * padicCanonicalAddChar p (padicDot x y)) =
      fun x ↦ padicCanonicalAddChar p (-padicDot b y) *
        (f (x + b) * padicCanonicalAddChar p (padicDot (x + b) y)) := by
    ext x
    rw [padicDot_add_left, AddChar.map_add_eq_mul]
    have hinv : padicCanonicalAddChar p (-padicDot b y) *
        padicCanonicalAddChar p (padicDot b y) = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    calc f (x + b) * padicCanonicalAddChar p (padicDot x y)
        = f (x + b) * padicCanonicalAddChar p (padicDot x y) * 1 := (mul_one _).symm
      _ = f (x + b) * padicCanonicalAddChar p (padicDot x y) *
            (padicCanonicalAddChar p (-padicDot b y) * padicCanonicalAddChar p (padicDot b y)) := by
          rw [hinv]
      _ = padicCanonicalAddChar p (-padicDot b y) *
            (f (x + b) * (padicCanonicalAddChar p (padicDot x y) *
              padicCanonicalAddChar p (padicDot b y))) := by ring
  rw [hrew, integral_add_right_eq_self
    (fun u ↦ padicCanonicalAddChar p (-padicDot b y) *
      (f u * padicCanonicalAddChar p (padicDot u y))) b]

/-- Left translation equivariance for `PadicAnalysis.padicFourier`:
$\mathcal{F}_p(x \mapsto f(b + x))(y) = \psi_p(-\langle b, y \rangle)\,\mathcal{F}_p f(y)$. -/
theorem padicFourier_add_left (f : (Fin n → ℚ_[p]) → ℂ) (b y : Fin n → ℚ_[p]) :
    padicFourier p n (fun x ↦ f (b + x)) y =
      padicCanonicalAddChar p (-padicDot b y) * padicFourier p n f y := by
  simpa only [add_comm b] using padicFourier_add_right p n f b y

/-- Phase-shift (character multiplication) equivariance for `PadicAnalysis.padicFourier`:
$\mathcal{F}_p(x \mapsto f(x)\,\psi_p(\langle x, a \rangle))(y) = \mathcal{F}_p f(y + a)$. -/
theorem padicFourier_mul_addChar (f : (Fin n → ℚ_[p]) → ℂ) (a y : Fin n → ℚ_[p]) :
    padicFourier p n (fun x ↦ f x * padicCanonicalAddChar p (padicDot x a)) y =
      padicFourier p n f (y + a) := by
  simp_rw [padicFourier_def, mul_assoc, ← AddChar.map_add_eq_mul, ← padicDot_add_right,
    add_comm a y]

/-- **Exact ball/character duality:** for every radius exponent $\gamma \in \mathbb{Z}$,
$$\mathcal{F}_p(\mathbf{1}_{B_p^n(\gamma)})(y) = p^{n \gamma}\,\mathbf{1}_{B_p^n(-\gamma)}(y).$$ -/
theorem padicFourier_indicator_padicBall (γ : ℤ) (y : Fin n → ℚ_[p]) :
    padicFourier p n ((padicBall p n γ).indicator (fun _ ↦ (1 : ℂ))) y =
      ((p : ℝ) ^ ((n : ℤ) * γ) : ℂ) *
        (padicBall p n (-γ)).indicator (fun _ ↦ (1 : ℂ)) y := by
  have hmeas : MeasurableSet (padicBall p n γ) := measurableSet_padicBall p n γ
  rw [padicFourier_def]
  have hind : (fun x : Fin n → ℚ_[p] ↦
      (padicBall p n γ).indicator (fun _ ↦ (1 : ℂ)) x *
        padicCanonicalAddChar p (padicDot x y)) =
      (padicBall p n γ).indicator (fun x ↦ padicCanonicalAddChar p (padicDot x y)) := by
    ext x
    by_cases hx : x ∈ padicBall p n γ <;> simp [hx]
  rw [hind, integral_indicator hmeas]
  by_cases hy : y ∈ padicBall p n (-γ)
  · rw [Set.indicator_of_mem hy, mul_one]
    have htriv : Set.EqOn (fun x ↦ padicCanonicalAddChar p (padicDot x y)) (fun _ ↦ 1)
        (padicBall p n γ) := by
      intro x hx
      rw [mem_padicBall_iff] at hx hy
      refine padicCanonicalAddChar_apply_of_norm_le_one p ?_
      refine (norm_padicDot_le x y).trans ?_
      calc ‖x‖ * ‖y‖ ≤ (p : ℝ) ^ γ * (p : ℝ) ^ (-γ) :=
            mul_le_mul hx hy (norm_nonneg y) (zpow_nonneg (Nat.cast_nonneg p) γ)
        _ = 1 := by
            rw [← zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
              add_neg_cancel, zpow_zero]
    rw [setIntegral_congr_fun hmeas htriv, setIntegral_const, Complex.real_smul, mul_one,
      padicAddHaar_real_padicBall]
    push_cast
    rfl
  · rw [Set.indicator_of_notMem hy, mul_zero]
    rw [mem_padicBall_iff, pi_norm_le_iff_of_nonneg (zpow_nonneg (Nat.cast_nonneg p) (-γ))] at hy
    push Not at hy
    obtain ⟨i₀, hi₀⟩ := hy
    have hyi₀_ne : y i₀ ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hi₀
      exact not_lt_of_ge (zpow_nonneg (Nat.cast_nonneg p) (-γ)) hi₀
    let k : ℤ := -(y i₀).valuation - 1
    let u : Fin n → ℚ_[p] := Pi.single i₀ ((p : ℚ_[p]) ^ k)
    have hu_mem : u ∈ padicBall p n γ := by
      rw [mem_padicBall_iff, Pi.norm_single, Padic.norm_p_zpow]
      refine zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) ?_
      have hk_lt : (-γ : ℤ) < -(y i₀).valuation := by
        rw [Padic.norm_eq_zpow_neg_valuation hyi₀_ne] at hi₀
        exact (zpow_right_strictMono₀
          (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)).lt_iff_lt.mp hi₀
      omega
    have huy_ne : padicCanonicalAddChar p (padicDot u y) ≠ 1 := by
      rw [ne_eq, padicCanonicalAddChar_eq_one_iff_norm_le_one p, not_le]
      have hdot : padicDot u y = (p : ℚ_[p]) ^ k * y i₀ := by
        simp [padicDot, u, Pi.single_apply]
      rw [hdot, norm_mul, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation hyi₀_ne,
        ← zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
        show -k + -(y i₀).valuation = 1 by omega, zpow_one]
      exact Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
    set I : ℂ := ∫ x in padicBall p n γ, padicCanonicalAddChar p (padicDot x y) ∂(padicAddHaar p n)
    have hshift : padicCanonicalAddChar p (padicDot u y) * I = I := by
      dsimp only [I]
      rw [← integral_const_mul]
      have hprod_eq : (fun x : Fin n → ℚ_[p] ↦
          padicCanonicalAddChar p (padicDot u y) * padicCanonicalAddChar p (padicDot x y)) =
          fun x ↦ padicCanonicalAddChar p (padicDot (x + u) y) := funext fun x ↦ by
        rw [padicDot_add_left, add_comm (padicDot x y) (padicDot u y), AddChar.map_add_eq_mul]
      rw [hprod_eq, ← integral_indicator hmeas, ← integral_indicator hmeas]
      have hbox_iff (x : Fin n → ℚ_[p]) : x ∈ padicBall p n γ ↔ x + u ∈ padicBall p n γ := by
        have hu_box : u ∈ localLatticeBox ℚ_[p] n (-γ) := by
          rwa [← SetLike.mem_coe, ← padicBall_eq_localLatticeBox]
        rw [padicBall_eq_localLatticeBox]
        exact ⟨fun hx ↦ (localLatticeBox ℚ_[p] n (-γ)).add_mem hx hu_box, fun hxu ↦ by
          simpa using (localLatticeBox ℚ_[p] n (-γ)).sub_mem hxu hu_box⟩
      have hind_shift (x : Fin n → ℚ_[p]) :
          (padicBall p n γ).indicator
              (fun z ↦ padicCanonicalAddChar p (padicDot (z + u) y)) x =
            (padicBall p n γ).indicator
              (fun z ↦ padicCanonicalAddChar p (padicDot z y)) (x + u) := by
        by_cases hx : x ∈ padicBall p n γ
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hbox_iff x).mp hx)]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hbox_iff x).mpr hx)]
      simp_rw [hind_shift]
      exact integral_add_right_eq_self
        ((padicBall p n γ).indicator fun z ↦ padicCanonicalAddChar p (padicDot z y)) u
    have hzero : (padicCanonicalAddChar p (padicDot u y) - 1) * I = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr huy_ne)

omit [BorelSpace ℚ_[p]] in
private lemma localFourierTransform_neg_padicDotBilin (μ : Measure (Fin n → ℚ_[p]))
    (g : (Fin n → ℚ_[p]) → ℂ) (y : Fin n → ℚ_[p]) :
    localFourierTransform (-(padicDotBilin p n).flip) (padicCanonicalAddChar p) μ g y =
      localFourierTransform (padicDotBilin p n) (padicCanonicalAddChar p) μ g (-y) := by
  rw [localFourierTransform_def, localFourierTransform_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hflip : (-(padicDotBilin p n).flip) x y = padicDotBilin p n x (-y) := by
    change -(padicDot y x) = padicDot x (-y)
    rw [padicDot_comm y x, padicDot_neg_right]
  dsimp only
  rw [hflip]

private lemma poonenTate_selfDual_measure_eq_padicAddHaar :
    ∃ (μ : Measure (Fin n → ℚ_[p])) (_ : μ.IsAddHaarMeasure),
      μ = padicAddHaar p n ∧
      (∀ f ∈ localSchwartz (Fin n → ℚ_[p]),
        padicFourier p n f ∈ localSchwartz (Fin n → ℚ_[p]) ∧
        padicFourier p n (padicFourier p n f) = (fun x ↦ f (-x)) ∧
        (∀ x, padicFourier p n (fun y ↦ padicFourier p n f (-y)) x = f x)) ∧
      (∀ f ∈ localSchwartz (Fin n → ℚ_[p]),
        ∫ y, ‖padicFourier p n f y‖ ^ 2 ∂(padicAddHaar p n) =
          ∫ x, ‖f x‖ ^ 2 ∂(padicAddHaar p n)) ∧
      Dense {g : Lp ℂ 2 (padicAddHaar p n) |
        ∃ (f : (Fin n → ℚ_[p]) → ℂ) (hf : f ∈ localSchwartz (Fin n → ℚ_[p])),
          g = (localSchwartz_memLp (padicAddHaar p n) hf).toLp f} := by
  obtain ⟨μ, μ', hμ, _, hsymm, hinv, hplanch, hdense_S, _⟩ :=
    poonenTate_local_fourier_plancherel
      (isSmoothUnitaryAddChar_padicCanonicalAddChar p)
      (padicDotBilin_nondegenerate p n)
  have hμμ' : μ = μ' := hsymm (Or.inl (padicDotBilin_isSymm p n))
  have hμ_eq : μ = padicAddHaar p n := by
    let _ : μ.IsAddHaarMeasure := hμ
    let K₀ := integerBoxPositiveCompacts p n
    have huniq_μ : μ = μ K₀ • addHaarMeasure K₀ := Measure.addHaarMeasure_unique μ K₀
    have huniq_std : padicAddHaar p n = addHaarMeasure K₀ := by
      have h1 := Measure.addHaarMeasure_unique (padicAddHaar p n) K₀
      have hK₀ : padicAddHaar p n K₀ = 1 := padicAddHaar_integerBox p n
      rwa [hK₀, one_smul] at h1
    have hsmul : μ = μ (integerBox ℚ_[p] (Fin n)) • padicAddHaar p n := by
      conv_lhs => rw [huniq_μ, ← huniq_std]
      rfl
    have hpos_m : μ (integerBox ℚ_[p] (Fin n)) ≠ 0 :=
      isOpen_integerBox.measure_ne_zero μ ⟨0, mem_integerBox.mpr fun _ ↦ zero_mem _⟩
    have hfin_m : μ (integerBox ℚ_[p] (Fin n)) ≠ ∞ :=
      isCompact_integerBox.measure_lt_top.ne
    set c : ℝ := (μ (integerBox ℚ_[p] (Fin n))).toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos hpos_m hfin_m
    have hμ_ofReal : μ = ENNReal.ofReal c • padicAddHaar p n := by
      rw [hsmul, ENNReal.ofReal_toReal hfin_m]
    have hscale (g : (Fin n → ℚ_[p]) → ℂ) (y : Fin n → ℚ_[p]) :
        localFourierTransform (padicDotBilin p n) (padicCanonicalAddChar p) μ g y =
          (c : ℂ) * padicFourier p n g y := by
      rw [localFourierTransform_def, hμ_ofReal, integral_smul_measure,
        ENNReal.toReal_ofReal hc_pos.le, Complex.real_smul]
      rfl
    let f₀ : (Fin n → ℚ_[p]) → ℂ := (padicBall p n 0).indicator (fun _ ↦ (1 : ℂ))
    have hf₀_mem : f₀ ∈ localSchwartz (Fin n → ℚ_[p]) :=
      localSchwartz_indicator_isCompact_isOpen (isCompact_padicBall p n 0)
        (isOpen_padicBall p n 0) 1
    have hFf₀ : padicFourier p n f₀ = f₀ := by
      ext y
      simpa [f₀] using padicFourier_indicator_padicBall p n 0 y
    have hinv_f₀ := congrFun (hinv f₀ hf₀_mem).2.2.1 0
    rw [← hμμ', localFourierTransform_neg_padicDotBilin, neg_zero] at hinv_f₀
    have hF_μ_f₀ : localFourierTransform (padicDotBilin p n) (padicCanonicalAddChar p) μ f₀ =
        fun y ↦ (c : ℂ) * f₀ y := by
      ext y
      rw [hscale f₀ y, hFf₀]
    rw [hF_μ_f₀, hscale] at hinv_f₀
    have hF_cf₀ : padicFourier p n (fun y ↦ (c : ℂ) * f₀ y) 0 = (c : ℂ) := by
      have hsm : (fun y ↦ (c : ℂ) * f₀ y) = (c : ℂ) • f₀ := by ext y; simp
      rw [hsm, padicFourier_smul, Pi.smul_apply, hFf₀, smul_eq_mul]
      simp [f₀]
    rw [hF_cf₀] at hinv_f₀
    have hf₀_zero : f₀ 0 = 1 := Set.indicator_of_mem (zero_mem_padicBall p n 0) _
    rw [hf₀_zero] at hinv_f₀
    have hcc : c * c = 1 := by exact_mod_cast hinv_f₀
    have hc_one : c = 1 := by nlinarith
    rw [hμ_ofReal, hc_one, ENNReal.ofReal_one, one_smul]
  have hμ'_eq : μ' = padicAddHaar p n := hμμ'.symm.trans hμ_eq
  subst hμ_eq
  subst hμ'_eq
  refine ⟨padicAddHaar p n, hμ, rfl, fun f hf ↦ ?_, fun f hf ↦ ?_, hdense_S⟩
  · obtain ⟨hFs, _, hinv1, hinv2⟩ := hinv f hf
    refine ⟨hFs, ?_, fun x ↦ ?_⟩
    · ext x
      have h1 := congrFun hinv1 (-x)
      rwa [localFourierTransform_neg_padicDotBilin, neg_neg] at h1
    · have h2 := congrFun hinv2 x
      have hsub : localFourierTransform (-(padicDotBilin p n).flip) (padicCanonicalAddChar p)
          (padicAddHaar p n) f = fun y ↦ padicFourier p n f (-y) := by
        ext y
        exact localFourierTransform_neg_padicDotBilin p n (padicAddHaar p n) f y
      rwa [hsub] at h2
  · exact hplanch f hf

/-- The canonical $p$-adic Fourier transform preserves $C_c^\infty(\mathbb{Q}_p^n)$. -/
theorem padicFourier_mem_localSchwartz {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) :
    padicFourier p n f ∈ localSchwartz (Fin n → ℚ_[p]) := by
  obtain ⟨_, _, _, hinv, _, _⟩ := poonenTate_selfDual_measure_eq_padicAddHaar p n
  exact (hinv f hf).1

/-- **Self-dual Fourier inversion:** for $f \in C_c^\infty(\mathbb{Q}_p^n)$ and
$x \in \mathbb{Q}_p^n$, $\mathcal{F}_p(\mathcal{F}_p f)(x) = f(-x)$. -/
theorem padicFourier_padicFourier {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) (x : Fin n → ℚ_[p]) :
    padicFourier p n (padicFourier p n f) x = f (-x) := by
  obtain ⟨_, _, _, hinv, _, _⟩ := poonenTate_selfDual_measure_eq_padicAddHaar p n
  exact congrFun (hinv f hf).2.1 x

/-- **Fourier inversion at $-x$:** for $f \in C_c^\infty(\mathbb{Q}_p^n)$,
$\mathcal{F}_p(\mathcal{F}_p f)(-x) = f(x)$. -/
theorem padicFourier_padicFourier_neg {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) (x : Fin n → ℚ_[p]) :
    padicFourier p n (padicFourier p n f) (-x) = f x := by
  simpa using padicFourier_padicFourier p n hf (-x)

/-- **Fourier inversion via reflection:** for $f \in C_c^\infty(\mathbb{Q}_p^n)$,
$\mathcal{F}_p(y \mapsto \mathcal{F}_p f(-y))(x) = f(x)$. -/
theorem padicFourier_neg_padicFourier {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) (x : Fin n → ℚ_[p]) :
    padicFourier p n (fun y ↦ padicFourier p n f (-y)) x = f x := by
  obtain ⟨_, _, _, hinv, _, _⟩ := poonenTate_selfDual_measure_eq_padicAddHaar p n
  exact (hinv f hf).2.2 x

/-- **Fourier inversion integral formula:** for $f \in C_c^\infty(\mathbb{Q}_p^n)$ and
$x \in \mathbb{Q}_p^n$,
$$\int_{\mathbb{Q}_p^n} \mathcal{F}_p f(y)\,\overline{\psi_p(\langle x, y \rangle)}\,d\mu_p^n(y)
  = f(x).$$ -/
theorem padicFourier_inv {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) (x : Fin n → ℚ_[p]) :
    ∫ y, padicFourier p n f y * star (padicCanonicalAddChar p (padicDot x y))
      ∂(padicAddHaar p n) = f x := by
  have hψ := isSmoothUnitaryAddChar_padicCanonicalAddChar p
  have hrew : (fun y : Fin n → ℚ_[p] ↦
      padicFourier p n f y * star (padicCanonicalAddChar p (padicDot x y))) =
      fun y ↦ padicFourier p n f y * padicCanonicalAddChar p (padicDot y (-x)) := by
    ext y
    rw [← hψ.apply_neg, padicDot_comm x y, padicDot_neg_right]
  rw [hrew, ← padicFourier_def, padicFourier_padicFourier_neg p n hf x]

/-- **Plancherel isometry:** for every $f \in C_c^\infty(\mathbb{Q}_p^n)$,
$$\int_{\mathbb{Q}_p^n} \|\mathcal{F}_p f(y)\|^2\,d\mu_p^n(y)
  = \int_{\mathbb{Q}_p^n} \|f(x)\|^2\,d\mu_p^n(x).$$ -/
theorem integral_norm_sq_padicFourier {f : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) :
    ∫ y, ‖padicFourier p n f y‖ ^ 2 ∂(padicAddHaar p n) =
      ∫ x, ‖f x‖ ^ 2 ∂(padicAddHaar p n) := by
  obtain ⟨_, _, _, _, hplanch, _⟩ := poonenTate_selfDual_measure_eq_padicAddHaar p n
  exact hplanch f hf

private lemma integrable_mul_star_of_mem_localSchwartz {f g : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) (hg : g ∈ localSchwartz (Fin n → ℚ_[p])) :
    Integrable (fun x ↦ f x * star (g x)) (padicAddHaar p n) :=
  (hf.1.continuous.mul (continuous_star.comp hg.1.continuous)).integrable_of_hasCompactSupport
    hf.2.mul_right

private lemma integral_norm_sq_complex_eq_ofReal {f : (Fin n → ℚ_[p]) → ℂ} :
    ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂(padicAddHaar p n) =
      ((∫ x, ‖f x‖ ^ 2 ∂(padicAddHaar p n) : ℝ) : ℂ) :=
  integral_complex_ofReal

private lemma complex_polarization_identity (z w : ℂ) :
    2 * (z * star w) =
      ((‖z + w‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((‖z + Complex.I * w‖ ^ 2 : ℝ) : ℂ) -
        (1 + Complex.I) * (((‖z‖ ^ 2 : ℝ) : ℂ) + ((‖w‖ ^ 2 : ℝ) : ℂ)) := by
  simp only [← Complex.normSq_eq_norm_sq]
  apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring

/-- **Parseval identity:** for all $f, g \in C_c^\infty(\mathbb{Q}_p^n)$,
$$\int_{\mathbb{Q}_p^n} \mathcal{F}_p f(y)\,\overline{\mathcal{F}_p g(y)}\,d\mu_p^n(y)
  = \int_{\mathbb{Q}_p^n} f(x)\,\overline{g(x)}\,d\mu_p^n(x).$$ -/
theorem integral_padicFourier_mul_conj {f g : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) (hg : g ∈ localSchwartz (Fin n → ℚ_[p])) :
    ∫ y, padicFourier p n f y * star (padicFourier p n g y) ∂(padicAddHaar p n) =
      ∫ x, f x * star (g x) ∂(padicAddHaar p n) := by
  set μ := padicAddHaar p n
  have hFf : padicFourier p n f ∈ localSchwartz (Fin n → ℚ_[p]) :=
    padicFourier_mem_localSchwartz p n hf
  have hFg : padicFourier p n g ∈ localSchwartz (Fin n → ℚ_[p]) :=
    padicFourier_mem_localSchwartz p n hg
  have hig : Complex.I • g ∈ localSchwartz (Fin n → ℚ_[p]) :=
    (localSchwartz (Fin n → ℚ_[p])).smul_mem Complex.I hg
  have hFig : Complex.I • padicFourier p n g ∈ localSchwartz (Fin n → ℚ_[p]) :=
    (localSchwartz (Fin n → ℚ_[p])).smul_mem Complex.I hFg
  have hnorm_int {φ : (Fin n → ℚ_[p]) → ℂ} (hφ : φ ∈ localSchwartz (Fin n → ℚ_[p])) :
      Integrable (fun x ↦ ((‖φ x‖ ^ 2 : ℝ) : ℂ)) μ := by
    simp_rw [Complex.ofReal_pow, ← Complex.conj_mul', ← RCLike.star_def, mul_comm (star _)]
    exact integrable_mul_star_of_mem_localSchwartz p n hφ hφ
  have hpol_int {φ ψ : (Fin n → ℚ_[p]) → ℂ}
      (hφ : φ ∈ localSchwartz (Fin n → ℚ_[p])) (hψ : ψ ∈ localSchwartz (Fin n → ℚ_[p])) :
      2 * ∫ x, φ x * star (ψ x) ∂μ =
        ((∫ x, ‖(φ + ψ) x‖ ^ 2 ∂μ : ℝ) : ℂ) +
          Complex.I * ((∫ x, ‖(φ + Complex.I • ψ) x‖ ^ 2 ∂μ : ℝ) : ℂ) -
          (1 + Complex.I) * (((∫ x, ‖φ x‖ ^ 2 ∂μ : ℝ) : ℂ) +
            ((∫ x, ‖ψ x‖ ^ 2 ∂μ : ℝ) : ℂ)) := by
    have hiψ : Complex.I • ψ ∈ localSchwartz (Fin n → ℚ_[p]) :=
      (localSchwartz (Fin n → ℚ_[p])).smul_mem Complex.I hψ
    rw [← integral_const_mul]
    simp_rw [complex_polarization_identity]
    have hnorm_add : Integrable (fun x ↦ ((‖φ x + ψ x‖ ^ 2 : ℝ) : ℂ)) μ :=
      hnorm_int (add_mem hφ hψ)
    have hnorm_iadd : Integrable (fun x ↦ ((‖φ x + Complex.I * ψ x‖ ^ 2 : ℝ) : ℂ)) μ :=
      hnorm_int (add_mem hφ hiψ)
    have h12 : Integrable (fun x ↦ ((‖φ x + ψ x‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖φ x + Complex.I * ψ x‖ ^ 2 : ℝ) : ℂ)) μ :=
      hnorm_add.add (hnorm_iadd.const_mul Complex.I)
    have h34 : Integrable (fun x ↦ (1 + Complex.I) *
        (((‖φ x‖ ^ 2 : ℝ) : ℂ) + ((‖ψ x‖ ^ 2 : ℝ) : ℂ))) μ :=
      ((hnorm_int hφ).add (hnorm_int hψ)).const_mul (1 + Complex.I)
    rw [integral_sub h12 h34, integral_add hnorm_add (hnorm_iadd.const_mul Complex.I),
      integral_const_mul, integral_const_mul, integral_add (hnorm_int hφ) (hnorm_int hψ),
      integral_norm_sq_complex_eq_ofReal, integral_norm_sq_complex_eq_ofReal,
      integral_norm_sq_complex_eq_ofReal, integral_norm_sq_complex_eq_ofReal]
    rfl
  have h1 := hpol_int hFf hFg
  have h2 := hpol_int hf hg
  rw [← padicFourier_add p n hf hg, ← padicFourier_smul, ← padicFourier_add p n hf hig,
    integral_norm_sq_padicFourier p n (add_mem hf hg),
    integral_norm_sq_padicFourier p n (add_mem hf hig),
    integral_norm_sq_padicFourier p n hf,
    integral_norm_sq_padicFourier p n hg] at h1
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (h1.trans h2.symm)

/-- **Self-adjointness of `padicFourier`:** for all $f, g \in C_c^\infty(\mathbb{Q}_p^n)$,
$$\int_{\mathbb{Q}_p^n} \mathcal{F}_p f(y)\,g(y)\,d\mu_p^n(y)
  = \int_{\mathbb{Q}_p^n} f(x)\,\mathcal{F}_p g(x)\,d\mu_p^n(x).$$ -/
theorem integral_padicFourier_mul {f g : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) (hg : g ∈ localSchwartz (Fin n → ℚ_[p])) :
    ∫ y, padicFourier p n f y * g y ∂(padicAddHaar p n) =
      ∫ x, f x * padicFourier p n g x ∂(padicAddHaar p n) := by
  let h : (Fin n → ℚ_[p]) → ℂ := fun y ↦ star (padicFourier p n g y)
  have hFg : padicFourier p n g ∈ localSchwartz (Fin n → ℚ_[p]) :=
    padicFourier_mem_localSchwartz p n hg
  have hh_mem : h ∈ localSchwartz (Fin n → ℚ_[p]) := by
    rw [mem_localSchwartz_iff]
    exact ⟨hFg.1.comp star, hFg.2.comp_left (by simp : star (0 : ℂ) = 0)⟩
  have hFh : padicFourier p n h = fun x ↦ star (g x) := by
    ext x
    have h1 := congrArg star (padicFourier_inv p n hg x)
    rw [RCLike.star_def, ← integral_conj, ← RCLike.star_def] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [h]
    rw [star_mul', star_star, padicDot_comm x y]
  have hp := integral_padicFourier_mul_conj p n hf hh_mem
  rw [hFh] at hp
  simpa [h] using hp

/-- **Punctured / zero-integral Fourier--Plancherel bijection:** `padicFourier p n` restricts to an
$L^2$-isometric $\mathbb{C}$-linear isomorphism
$\mathcal{S}_0(\mathbb{Q}_p^n, \mu_p^n) \simeq_{\mathbb{C}}
  C_c^\infty(\mathbb{Q}_p^n \setminus \{0\})$. -/
theorem padicFourier_zeroIntegral_bijective_punctured :
    ∃ (e : zeroIntegralLocalSchwartz (Fin n → ℚ_[p]) (padicAddHaar p n) ≃ₗ[ℂ]
          puncturedLocalSchwartz (Fin n → ℚ_[p])),
      (∀ f : zeroIntegralLocalSchwartz (Fin n → ℚ_[p]) (padicAddHaar p n),
        (e f : (Fin n → ℚ_[p]) → ℂ) = padicFourier p n f.1) ∧
      (∀ g : puncturedLocalSchwartz (Fin n → ℚ_[p]),
        (e.symm g : (Fin n → ℚ_[p]) → ℂ) = fun x ↦ padicFourier p n g.1 (-x)) ∧
      (∀ f : zeroIntegralLocalSchwartz (Fin n → ℚ_[p]) (padicAddHaar p n),
        ∫ y, ‖(e f : (Fin n → ℚ_[p]) → ℂ) y‖ ^ 2 ∂(padicAddHaar p n) =
          ∫ x, ‖f.1 x‖ ^ 2 ∂(padicAddHaar p n)) := by
  have hfwd (f : (Fin n → ℚ_[p]) → ℂ)
      (hf : f ∈ zeroIntegralLocalSchwartz (Fin n → ℚ_[p]) (padicAddHaar p n)) :
      padicFourier p n f ∈ puncturedLocalSchwartz (Fin n → ℚ_[p]) := by
    rcases mem_zeroIntegralLocalSchwartz_iff.mp hf with ⟨hf_s, hf_int⟩
    rwa [mem_puncturedLocalSchwartz_iff_apply_zero (padicFourier_mem_localSchwartz p n hf_s),
      padicFourier_zero]
  have hbwd (g : (Fin n → ℚ_[p]) → ℂ) (hg : g ∈ puncturedLocalSchwartz (Fin n → ℚ_[p])) :
      (fun x ↦ padicFourier p n g (-x)) ∈
        zeroIntegralLocalSchwartz (Fin n → ℚ_[p]) (padicAddHaar p n) := by
    have hg_s : g ∈ localSchwartz (Fin n → ℚ_[p]) := (mem_puncturedLocalSchwartz_iff.mp hg).1
    have hFg_s : padicFourier p n g ∈ localSchwartz (Fin n → ℚ_[p]) :=
      padicFourier_mem_localSchwartz p n hg_s
    refine mem_zeroIntegralLocalSchwartz_iff.mpr
      ⟨localSchwartz_comp_homeomorph hFg_s (Homeomorph.neg _), ?_⟩
    rw [integral_neg_eq_self, ← padicFourier_zero p n (padicFourier p n g),
      padicFourier_padicFourier p n hg_s 0, neg_zero]
    exact (mem_puncturedLocalSchwartz_iff_apply_zero hg_s).mp hg
  let e : zeroIntegralLocalSchwartz (Fin n → ℚ_[p]) (padicAddHaar p n) ≃ₗ[ℂ]
      puncturedLocalSchwartz (Fin n → ℚ_[p]) :=
    { toFun := fun f ↦ ⟨padicFourier p n f.1, hfwd f.1 f.2⟩
      map_add' := fun f g ↦ Subtype.ext (padicFourier_add p n
        (mem_zeroIntegralLocalSchwartz_iff.mp f.2).1
        (mem_zeroIntegralLocalSchwartz_iff.mp g.2).1)
      map_smul' := fun c f ↦ Subtype.ext (padicFourier_smul p n c f.1)
      invFun := fun g ↦ ⟨fun x ↦ padicFourier p n g.1 (-x), hbwd g.1 g.2⟩
      left_inv := fun f ↦ Subtype.ext (funext fun x ↦ by
        dsimp only
        rw [padicFourier_padicFourier p n (mem_zeroIntegralLocalSchwartz_iff.mp f.2).1 (-x),
          neg_neg])
      right_inv := fun g ↦ Subtype.ext (funext fun x ↦ by
        dsimp only
        exact padicFourier_neg_padicFourier p n (mem_puncturedLocalSchwartz_iff.mp g.2).1 x) }
  exact ⟨e, fun _ ↦ rfl, fun _ ↦ rfl, fun f ↦
    integral_norm_sq_padicFourier p n (mem_zeroIntegralLocalSchwartz_iff.mp f.2).1⟩

/-- **Density of $C_c^\infty(\mathbb{Q}_p^n)$ in $L^2(\mathbb{Q}_p^n, \mu_p^n)$.** -/
theorem dense_localSchwartz_padicLp :
    Dense {g : Lp ℂ 2 (padicAddHaar p n) |
      ∃ (f : (Fin n → ℚ_[p]) → ℂ) (hf : f ∈ localSchwartz (Fin n → ℚ_[p])),
        g = (localSchwartz_memLp (padicAddHaar p n) hf).toLp f} := by
  obtain ⟨_, _, _, _, _, hdense⟩ := poonenTate_selfDual_measure_eq_padicAddHaar p n
  exact hdense

/-- **Density of $\mathcal{S}_0(\mathbb{Q}_p^n, \mu_p^n)$ in $L^2(\mathbb{Q}_p^n, \mu_p^n)$ for
$n \ge 1$.** -/
theorem dense_zeroIntegralLocalSchwartz_padicLp (hn : 1 ≤ n) :
    Dense {g : Lp ℂ 2 (padicAddHaar p n) |
      ∃ (f : (Fin n → ℚ_[p]) → ℂ)
        (hf : f ∈ zeroIntegralLocalSchwartz (Fin n → ℚ_[p]) (padicAddHaar p n)),
        g = (localSchwartz_memLp (padicAddHaar p n) hf.1).toLp f} :=
  localFourierTransform_zeroIntegral_dense hn (isSmoothUnitaryAddChar_padicCanonicalAddChar p)
    (padicDotBilin_nondegenerate p n) (padicAddHaar p n)

end PadicFourierTransform

/-! ### Schwartz Convolution and Concrete Non-Vacuity Witnesses -/

section PadicConvolutionAndWitnesses

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (n : ℕ)

/-- Additive convolution $(f * g)(x) = \int_{\mathbb{Q}_p^n} f(y)\,g(x - y)\,d\mu_p^n(y)$ on
$\mathbb{Q}_p^n$. -/
noncomputable def padicConv (f g : (Fin n → ℚ_[p]) → ℂ) (x : Fin n → ℚ_[p]) : ℂ :=
  ∫ y, f y * g (x - y) ∂(padicAddHaar p n)

/-- Definitional formula for `PadicAnalysis.padicConv`. -/
theorem padicConv_def (f g : (Fin n → ℚ_[p]) → ℂ) (x : Fin n → ℚ_[p]) :
    padicConv p n f g x = ∫ y, f y * g (x - y) ∂(padicAddHaar p n) := rfl

private instance instIsNegInvariantPadicAddHaar :
    Measure.IsNegInvariant (padicAddHaar p n) where
  neg_eq_self := by
    ext s hs
    change (padicAddHaar p n).map Neg.neg s = padicAddHaar p n s
    rw [Measure.map_apply measurable_neg hs,
      show Neg.neg ⁻¹' s = ((-1 : ℚ_[p]ˣ) : ℚ_[p]) • s by
        ext x
        simp only [mem_preimage, mem_smul_set, Units.val_neg, Units.val_one, neg_smul, one_smul]
        exact ⟨fun hx ↦ ⟨-x, hx, neg_neg x⟩,
          fun ⟨y, hy, hyx⟩ ↦ show -x ∈ s by rw [← hyx, neg_neg]; exact hy⟩,
      padicAddHaar_smul_units]
    simp

/-- Commutativity of `PadicAnalysis.padicConv`: $f * g = g * f$. -/
theorem padicConv_comm (f g : (Fin n → ℚ_[p]) → ℂ) :
    padicConv p n f g = padicConv p n g f := by
  ext x
  rw [padicConv_def, padicConv_def,
    ← integral_sub_left_eq_self (fun y ↦ g y * f (x - y)) (padicAddHaar p n) x]
  simp_rw [sub_sub_cancel, mul_comm]

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma exists_ball_translation_invariant_of_mem_localSchwartz
    {g : (Fin n → ℚ_[p]) → ℂ} (hg : g ∈ localSchwartz (Fin n → ℚ_[p])) :
    ∃ γ : ℤ, ∀ w h : Fin n → ℚ_[p], h ∈ padicBall p n γ → g (w + h) = g w := by
  classical
  have hloc (z : Fin n → ℚ_[p]) : ∃ γ : ℤ, ∀ w, w - z ∈ padicBall p n γ → g w = g z := by
    have hev : {w : Fin n → ℚ_[p] | g w = g z} ∈ 𝓝 (z + 0) := by
      rw [add_zero]
      exact hg.1.eventually_eq z
    have hcont : ContinuousAt (fun u : Fin n → ℚ_[p] ↦ z + u) 0 :=
      (continuous_const.add continuous_id).continuousAt
    obtain ⟨m, hm⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero (hcont.preimage_mem_nhds hev)
    refine ⟨-m, fun w hw ↦ ?_⟩
    rw [padicBall_eq_localLatticeBox, neg_neg] at hw
    simpa [add_sub_cancel] using hm hw
  choose γ_fn hγ_fn using hloc
  obtain ⟨I, -, hI_cov⟩ := hg.2.isCompact.elim_nhds_subcover
    (fun z ↦ z +ᵥ padicBall p n (γ_fn z)) fun z _ ↦ by
    have himg : z +ᵥ padicBall p n (γ_fn z) = (fun w ↦ w - z) ⁻¹' padicBall p n (γ_fn z) := by
      ext w
      simp only [mem_vadd_set, vadd_eq_add, mem_preimage]
      exact ⟨fun ⟨u, hu, huw⟩ ↦ by simpa [← huw] using hu,
        fun hw ↦ ⟨w - z, hw, add_sub_cancel z w⟩⟩
    rw [himg]
    exact ((isOpen_padicBall p n (γ_fn z)).preimage
      (continuous_id.sub continuous_const)).mem_nhds
      (by simpa using zero_mem_padicBall p n (γ_fn z))
  rcases I.eq_empty_or_nonempty with rfl | hI_ne
  · refine ⟨0, fun w h _ ↦ ?_⟩
    have hsupp_empty : tsupport g = ∅ := Set.subset_empty_iff.mp (by simpa using hI_cov)
    have hzero (u : Fin n → ℚ_[p]) : g u = 0 :=
      image_eq_zero_of_notMem_tsupport (by rw [hsupp_empty]; exact Set.notMem_empty u)
    rw [hzero (w + h), hzero w]
  · refine ⟨I.inf' hI_ne γ_fn, fun w h hh ↦ ?_⟩
    have hball_add (z : Fin n → ℚ_[p]) (hz : z ∈ I) :
        w ∈ z +ᵥ padicBall p n (γ_fn z) ↔ w + h ∈ z +ᵥ padicBall p n (γ_fn z) := by
      have hle : (p : ℝ) ^ (I.inf' hI_ne γ_fn) ≤ (p : ℝ) ^ (γ_fn z) :=
        zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
          (Finset.inf'_le γ_fn hz)
      have hh_z : h ∈ padicBall p n (γ_fn z) :=
        (mem_padicBall_iff p n).mpr ((mem_padicBall_iff p n).mp hh |>.trans hle)
      rw [padicBall_eq_localLatticeBox] at hh_z ⊢
      simp only [mem_vadd_set, vadd_eq_add, SetLike.mem_coe]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u + h, (localLatticeBox ℚ_[p] n (-γ_fn z)).add_mem hu hh_z, by abel⟩
      · rintro ⟨u, hu, heq⟩
        refine ⟨u - h, (localLatticeBox ℚ_[p] n (-γ_fn z)).sub_mem hu hh_z, ?_⟩
        linear_combination heq
    by_cases hw : ∃ z ∈ I, w ∈ z +ᵥ padicBall p n (γ_fn z)
    · rcases hw with ⟨z, hz, hwz⟩
      have hwhz := (hball_add z hz).mp hwz
      rcases mem_vadd_set.mp hwz with ⟨u₁, hu₁, rfl⟩
      rcases mem_vadd_set.mp hwhz with ⟨u₂, hu₂, hEq⟩
      rw [vadd_eq_add] at hEq ⊢
      change z + u₂ = z + u₁ + h at hEq
      rw [← hEq, hγ_fn z (z + u₂) (by simpa using hu₂), hγ_fn z (z + u₁) (by simpa using hu₁)]
    · have hw_out : w ∉ tsupport g := fun hmem ↦ by
        obtain ⟨z, hz, hwz⟩ := Set.mem_iUnion₂.mp (hI_cov hmem)
        exact hw ⟨z, hz, hwz⟩
      have hwh_out : w + h ∉ tsupport g := fun hmem ↦ by
        obtain ⟨z, hz, hwhz⟩ := Set.mem_iUnion₂.mp (hI_cov hmem)
        exact hw ⟨z, hz, (hball_add z hz).mpr hwhz⟩
      rw [image_eq_zero_of_notMem_tsupport hwh_out, image_eq_zero_of_notMem_tsupport hw_out]

/-- Convolution preserves the Schwartz--Bruhat space $C_c^\infty(\mathbb{Q}_p^n)$. -/
theorem padicConv_mem_localSchwartz {f g : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) (hg : g ∈ localSchwartz (Fin n → ℚ_[p])) :
    padicConv p n f g ∈ localSchwartz (Fin n → ℚ_[p]) := by
  rw [mem_localSchwartz_iff, IsLocallyConstant.iff_eventually_eq]
  refine ⟨fun x ↦ ?_, ?_⟩
  · obtain ⟨γ, hγ⟩ := exists_ball_translation_invariant_of_mem_localSchwartz p n hg
    have hnhds : x +ᵥ padicBall p n γ ∈ 𝓝 x := by
      have himg : x +ᵥ padicBall p n γ = (fun w ↦ w - x) ⁻¹' padicBall p n γ := by
        ext w
        simp only [mem_vadd_set, vadd_eq_add, mem_preimage]
        exact ⟨fun ⟨u, hu, huw⟩ ↦ by simpa [← huw] using hu,
          fun hw ↦ ⟨w - x, hw, add_sub_cancel x w⟩⟩
      rw [himg]
      exact ((isOpen_padicBall p n γ).preimage
        (continuous_id.sub continuous_const)).mem_nhds
        (by simpa using zero_mem_padicBall p n γ)
    filter_upwards [hnhds] with x' hx'
    rcases mem_vadd_set.mp hx' with ⟨h, hh, rfl⟩
    rw [vadd_eq_add, padicConv_def, padicConv_def]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [show x + h - y = (x - y) + h by abel, hγ (x - y) h hh]
  · refine HasCompactSupport.of_support_subset_isCompact (hf.2.isCompact.add hg.2.isCompact)
      fun x hx ↦ ?_
    by_contra hx_not
    refine hx ?_
    rw [padicConv_def]
    have hzero : (fun y : Fin n → ℚ_[p] ↦ f y * g (x - y)) = 0 := by
      ext y
      simp only [Pi.zero_apply]
      by_cases hy : y ∈ tsupport f
      · have hxy : x - y ∉ tsupport g := fun hmem ↦
          hx_not ⟨y, hy, x - y, hmem, add_sub_cancel y x⟩
        rw [image_eq_zero_of_notMem_tsupport hxy, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    rw [hzero]
    simp

/-- **Fourier convolution theorem:** for all $f, g \in C_c^\infty(\mathbb{Q}_p^n)$ and
$y \in \mathbb{Q}_p^n$, $\mathcal{F}_p(f * g)(y) = \mathcal{F}_p f(y)\,\mathcal{F}_p g(y)$. -/
theorem padicFourier_padicConv {f g : (Fin n → ℚ_[p]) → ℂ}
    (hf : f ∈ localSchwartz (Fin n → ℚ_[p])) (hg : g ∈ localSchwartz (Fin n → ℚ_[p]))
    (y : Fin n → ℚ_[p]) :
    padicFourier p n (padicConv p n f g) y = padicFourier p n f y * padicFourier p n g y := by
  set μ := padicAddHaar p n
  have hψ_cont : Continuous (padicCanonicalAddChar p) :=
    (isSmoothUnitaryAddChar_iff.mp (isSmoothUnitaryAddChar_padicCanonicalAddChar p)).1
  have hdot_cont : Continuous (fun p' : (Fin n → ℚ_[p]) × (Fin n → ℚ_[p]) ↦
      padicDot p'.1 p'.2) := by
    simp only [padicDot]
    fun_prop
  let F : (Fin n → ℚ_[p]) × (Fin n → ℚ_[p]) → ℂ :=
    fun p' ↦ f p'.2 * g (p'.1 - p'.2) * padicCanonicalAddChar p (padicDot p'.1 y)
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun p' : (Fin n → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ f p'.2) :=
      hf.1.continuous.comp continuous_snd
    have h2 : Continuous (fun p' : (Fin n → ℚ_[p]) × (Fin n → ℚ_[p]) ↦ g (p'.1 - p'.2)) :=
      hg.1.continuous.comp (continuous_fst.sub continuous_snd)
    have h3 : Continuous (fun p' : (Fin n → ℚ_[p]) × (Fin n → ℚ_[p]) ↦
        padicCanonicalAddChar p (padicDot p'.1 y)) :=
      hψ_cont.comp (hdot_cont.comp (continuous_fst.prodMk continuous_const))
    exact (h1.mul h2).mul h3
  have hF_supp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hf.2.isCompact.add hg.2.isCompact).prod hf.2.isCompact) fun p' hp' ↦ ?_
    rw [Function.mem_support] at hp'
    by_contra hp'_not
    refine hp' ?_
    dsimp only [F]
    rw [Set.mem_prod, not_and_or] at hp'_not
    rcases hp'_not with hx_not | hz_not
    · by_cases hz : p'.2 ∈ tsupport f
      · have hxz : p'.1 - p'.2 ∉ tsupport g := fun hmem ↦
          hx_not ⟨p'.2, hz, p'.1 - p'.2, hmem, add_sub_cancel p'.2 p'.1⟩
        rw [image_eq_zero_of_notMem_tsupport hxz, mul_zero, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz_not, zero_mul, zero_mul]
  have hF_int : Integrable F (μ.prod μ) :=
    hF_cont.integrable_of_hasCompactSupport hF_supp
  rw [padicFourier_def]
  have hinner : (fun x : Fin n → ℚ_[p] ↦
      padicConv p n f g x * padicCanonicalAddChar p (padicDot x y)) =
      fun x ↦ ∫ z, F (x, z) ∂μ := by
    ext x
    rw [padicConv_def, ← integral_mul_const]
  rw [hinner, integral_integral_swap hF_int]
  have hswap : (fun z : Fin n → ℚ_[p] ↦ ∫ x, F (x, z) ∂μ) =
      fun z ↦ (f z * padicCanonicalAddChar p (padicDot z y)) * padicFourier p n g y := by
    ext z
    dsimp only [F]
    have hsplit (x : Fin n → ℚ_[p]) :
        f z * g (x - z) * padicCanonicalAddChar p (padicDot x y) =
          (f z * padicCanonicalAddChar p (padicDot z y)) *
            (g (x - z) * padicCanonicalAddChar p (padicDot (x - z) y)) := by
      have hdot : padicDot x y = padicDot (x - z) y + padicDot z y := by
        rw [← padicDot_add_left, sub_add_cancel]
      rw [hdot, AddChar.map_add_eq_mul]
      ring
    simp_rw [hsplit]
    rw [integral_const_mul, integral_sub_right_eq_self
      (fun u ↦ g u * padicCanonicalAddChar p (padicDot u y)) z]
    dsimp only [μ]
    rw [← padicFourier_def]
  rw [hswap, integral_mul_const]
  dsimp only [μ]
  rw [← padicFourier_def]

/-- **Concrete $2$-adic non-vacuity witness (unit ball volume):** on $\mathbb{Q}_2^n$, the closed
unit ball $B_2^n(0) = \mathbb{Z}_2^n$ has Haar measure $1$. -/
theorem padicBall_zero_measure_two (n : ℕ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    padicAddHaar 2 n (padicBall 2 n 0) = 1 ∧
      (padicAddHaar 2 n).real (padicBall 2 n 0) = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  simp

/-- **Concrete $2$-adic non-vacuity witness (self-dual unit ball indicator):** on $\mathbb{Q}_2^n$,
$\mathcal{F}_2(\mathbf{1}_{B_2^n(0)}) = \mathbf{1}_{B_2^n(0)}$. -/
theorem padicFourier_indicator_unitBall_two (n : ℕ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    padicFourier 2 n ((padicBall 2 n 0).indicator (fun _ ↦ (1 : ℂ))) =
      (padicBall 2 n 0).indicator (fun _ ↦ (1 : ℂ)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  ext y
  simp [padicFourier_indicator_padicBall]

/-- **Concrete $2$-adic non-vacuity witness (sphere volume):** on $\mathbb{Q}_2^2$, the sphere
$S_2^2(1) = \{x \in \mathbb{Q}_2^2 \mid \|x\| = 2\}$ is nonempty and has Haar measure
$(1 - 2^{-2}) \cdot 2^2 = 3$. -/
theorem padicSphere_one_measure_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    ((fun _ : Fin 2 ↦ (2 : ℚ_[2])⁻¹) ∈ padicSphere 2 2 1) ∧
      padicAddHaar 2 2 (padicSphere 2 2 1) = 3 ∧
      (padicAddHaar 2 2).real (padicSphere 2 2 1) = 3 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_padicSphere_iff, pi_norm_const, norm_inv,
      show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) from rfl, Padic.norm_p]
    norm_num
  · rw [padicAddHaar_padicSphere 2 2 (by decide) 1]
    have h2 : ((2 : ℕ) : ℝ≥0∞) = 2 := rfl
    have hm2 : (-((2 : ℕ) : ℤ)) = (-2 : ℤ) := rfl
    have h2z : ((2 : ℕ) : ℤ) * 1 = (2 : ℤ) := rfl
    rw [h2, hm2, h2z, ENNReal.zpow_neg]
    norm_num
    rw [show (1 - (4 : ℝ≥0∞)⁻¹) * 4 = 4 - (4 : ℝ≥0∞)⁻¹ * 4 by
        rw [ENNReal.sub_mul (fun _ _ ↦ by norm_num), one_mul],
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    exact ENNReal.sub_eq_of_eq_add (by norm_num) (by norm_num)
  · rw [padicAddHaar_real_padicSphere 2 2 (by decide) 1]
    norm_num

end PadicConvolutionAndWitnesses

end PadicAnalysis
