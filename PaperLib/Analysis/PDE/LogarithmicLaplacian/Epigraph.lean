module

public import PaperLib.Analysis.PDE.LogarithmicLaplacian.Defs
public import Mathlib.Analysis.Normed.Lp.ProdLp

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Logarithmic Laplacian: Hyperplane Reflections and Lipschitz Coercive Epigraphs

This module develops coordinate splitting on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), hyperplane
reflections across $\{x \mid x_n = \lambda\}$, open lower half-spaces, and the geometry of
Lipschitz coercive epigraphs $\Omega_\varphi = \{x \in \mathbb{R}^n \mid x_n > \varphi(x')\}$.

It provides the volume-preserving measurable splitting between $\mathbb{R}^n$ and
$\mathbb{R}^{n-1} \times \mathbb{R}$ (working uniformly down to $n = 1$), the exact Euclidean
reflection distance identity, and the full geometric characterization of coercive Lipschitz
epigraphs, their sublevel slices $H_\lambda$, reflected epigraphs $\widetilde{\Omega}_\lambda$,
reflection gap sets $A_\lambda \cap \Sigma_\lambda$, exterior sets $D_\lambda$, null boundaries
$\partial\Omega_\varphi$, and asymptotic interior balls $B_r(R e_n) \subseteq \Omega_\varphi$.

## Main declarations

- `PaperLib.PDE.lastCoord`, `PaperLib.PDE.initCoords`, `PaperLib.PDE.snocCoord`,
  `PaperLib.PDE.lastUnitVec`, `PaperLib.PDE.lastSplitEquiv`,
  `PaperLib.PDE.lastSplitMeasurableEquiv`,
  `PaperLib.PDE.measurePreserving_lastSplitMeasurableEquiv`: coordinate splitting of
  `EuclideanSpace ℝ (Fin n)` into `EuclideanSpace ℝ (Fin (n - 1))` and `ℝ` and its
  volume-preservation theorem.
- `PaperLib.PDE.hyperplaneReflect`,
  `PaperLib.PDE.norm_sub_hyperplaneReflect_sq_sub_norm_sub_sq`, `PaperLib.PDE.lowerHalfSpace`,
  `PaperLib.PDE.hyperplaneSlice`, `PaperLib.PDE.volume_hyperplaneSlice_eq_zero`,
  `PaperLib.PDE.dist_lt_dist_hyperplaneReflect`: affine isometry reflection across
  $\{x_n = \lambda\}$, half-spaces, and reflection distance comparison.
- `PaperLib.PDE.IsLipschitzCoerciveEpigraph`, `PaperLib.PDE.epigraphSet`,
  `PaperLib.PDE.epigraphInf`, `PaperLib.PDE.epigraphSlice`, `PaperLib.PDE.reflectedEpigraph`,
  `PaperLib.PDE.reflectedGapSet`, `PaperLib.PDE.exteriorHalfSet`: Lipschitz coercive epigraph
  predicates and partition sets.
- `PaperLib.PDE.IsLipschitzCoerciveEpigraph.exists_eq_epigraphInf`,
  `PaperLib.PDE.isOpen_epigraphSet_of_continuous`, `PaperLib.PDE.epigraphInf_lt_lastCoord_of_mem`,
  `PaperLib.PDE.isOpen_epigraphSlice`, `PaperLib.PDE.epigraphSlice_nonempty`,
  `PaperLib.PDE.isBounded_epigraphSlice`, `PaperLib.PDE.isCompact_closure_epigraphSlice`,
  `PaperLib.PDE.epigraphSlice_subset_reflectedEpigraph`,
  `PaperLib.PDE.epigraphSlice_union_reflectedGapSet_inter_union_exteriorHalfSet`,
  `PaperLib.PDE.volume_frontier_epigraphSet_eq_zero`,
  `PaperLib.PDE.exists_ball_subset_reflectedGapSet_inter_lowerHalfSpace`,
  `PaperLib.PDE.exists_closedBall_subset_epigraphSet`,
  `PaperLib.PDE.exists_ball_subset_epigraphSet`: geometric properties of Lipschitz coercive
  epigraphs and reflection slices.
- `PaperLib.PDE.isLipschitzCoerciveEpigraph_norm`, `PaperLib.PDE.epigraphInf_norm`: concrete cone
  epigraph example $\varphi(x') = \|x'\|$ with infimum $0$.

## References

- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, doi:10.1007/978-3-642-61798-0.
- G. Leoni, *A First Course in Sobolev Spaces*, American Mathematical Society, 2017,
  doi:10.1090/gsm/181.
- B. Gidas, W.-M. Ni, and L. Nirenberg, *Symmetry and related properties via the maximum
  principle*, Comm. Math. Phys. (1979), doi:10.1007/bf01221125.
- H. Chen and T. Weth, *The Dirichlet problem for the logarithmic Laplacian*, Comm. Partial
  Differential Equations (2019), doi:10.1080/03605302.2019.1611851.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Coordinate splitting on `EuclideanSpace ℝ (Fin n)` -/

section CoordinateSplitting

variable {n : ℕ}

local notation "ℝ^[" m "]" => EuclideanSpace ℝ (Fin m)

/-- The last coordinate $x_n$ of a point $x \in \mathbb{R}^n$ ($n \ge 1$). -/
def lastCoord (hn : 1 ≤ n) (x : ℝ^[n]) : ℝ :=
  x ⟨n - 1, Nat.sub_lt hn one_pos⟩

/-- Definitional unfolding of `lastCoord`. -/
theorem lastCoord_def (hn : 1 ≤ n) (x : ℝ^[n]) :
    lastCoord hn x = x ⟨n - 1, Nat.sub_lt hn one_pos⟩ := by rfl

/-- The first $n - 1$ coordinates $x' \in \mathbb{R}^{n-1}$ of $x \in \mathbb{R}^n$ ($n \ge 1$). -/
def initCoords (hn : 1 ≤ n) (x : ℝ^[n]) : ℝ^[n - 1] :=
  WithLp.toLp 2 fun i : Fin (n - 1) ↦ x ⟨i.1, Nat.lt_trans i.2 (Nat.sub_lt hn one_pos)⟩

/-- Definitional unfolding of `initCoords`. -/
theorem initCoords_def (hn : 1 ≤ n) (x : ℝ^[n]) :
    initCoords hn x =
      WithLp.toLp 2 fun i : Fin (n - 1) ↦ x ⟨i.1, Nat.lt_trans i.2 (Nat.sub_lt hn one_pos)⟩ := by
  rfl

@[simp, grind =]
theorem initCoords_apply (hn : 1 ≤ n) (x : ℝ^[n]) (i : Fin (n - 1)) :
    initCoords hn x i = x ⟨i.1, Nat.lt_trans i.2 (Nat.sub_lt hn one_pos)⟩ := by rfl

/-- Append a last coordinate $t \in \mathbb{R}$ to $x' \in \mathbb{R}^{n-1}$ ($n \ge 1$) to form
$(x', t) \in \mathbb{R}^n$. -/
def snocCoord (hn : 1 ≤ n) (x' : ℝ^[n - 1]) (t : ℝ) : ℝ^[n] :=
  WithLp.toLp 2 fun i : Fin n ↦
    Fin.snoc (α := fun _ : Fin ((n - 1) + 1) ↦ ℝ) (WithLp.ofLp x') t
      (i.cast (Nat.sub_add_cancel hn).symm)

/-- Definitional unfolding of `snocCoord`. -/
theorem snocCoord_def (hn : 1 ≤ n) (x' : ℝ^[n - 1]) (t : ℝ) :
    snocCoord hn x' t =
      WithLp.toLp 2 fun i : Fin n ↦
        Fin.snoc (α := fun _ : Fin ((n - 1) + 1) ↦ ℝ) (WithLp.ofLp x') t
          (i.cast (Nat.sub_add_cancel hn).symm) := by
  rfl

theorem snocCoord_apply_of_lt (hn : 1 ≤ n) (x' : ℝ^[n - 1]) (t : ℝ) {i : Fin n}
    (hi : i.1 < n - 1) :
    snocCoord hn x' t i = x' ⟨i.1, hi⟩ := by
  have hcast : i.cast (Nat.sub_add_cancel hn).symm = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
  change Fin.snoc (α := fun _ : Fin ((n - 1) + 1) ↦ ℝ) x'.ofLp t
      (i.cast (Nat.sub_add_cancel hn).symm) = x'.ofLp ⟨i.1, hi⟩
  rw [hcast, Fin.snoc_castSucc]

theorem snocCoord_apply_last (hn : 1 ≤ n) (x' : ℝ^[n - 1]) (t : ℝ) :
    snocCoord hn x' t ⟨n - 1, Nat.sub_lt hn one_pos⟩ = t := by
  have hcast :
      (⟨n - 1, Nat.sub_lt hn one_pos⟩ : Fin n).cast (Nat.sub_add_cancel hn).symm =
        Fin.last (n - 1) :=
    Fin.ext rfl
  simp [snocCoord_def, hcast]

@[simp, grind =]
theorem lastCoord_snocCoord (hn : 1 ≤ n) (x' : ℝ^[n - 1]) (t : ℝ) :
    lastCoord hn (snocCoord hn x' t) = t := by
  rw [lastCoord_def, snocCoord_apply_last]

@[simp, grind =]
theorem initCoords_snocCoord (hn : 1 ≤ n) (x' : ℝ^[n - 1]) (t : ℝ) :
    initCoords hn (snocCoord hn x' t) = x' := by
  ext i
  rw [initCoords_apply]
  exact snocCoord_apply_of_lt hn x' t i.2

@[simp, grind =]
theorem snocCoord_initCoords_lastCoord (hn : 1 ≤ n) (x : ℝ^[n]) :
    snocCoord hn (initCoords hn x) (lastCoord hn x) = x := by
  ext i
  have hi_lt : i.1 < n := i.2
  by_cases hi : i.1 < n - 1
  · rw [snocCoord_apply_of_lt hn _ _ hi, initCoords_apply]
  · have hi_eq : i = ⟨n - 1, Nat.sub_lt hn one_pos⟩ := Fin.ext (by dsimp; omega)
    subst hi_eq
    rw [snocCoord_apply_last, lastCoord_def]

@[simp]
theorem snocCoord_inj (hn : 1 ≤ n) {x' y' : ℝ^[n - 1]} {t s : ℝ} :
    snocCoord hn x' t = snocCoord hn y' s ↔ x' = y' ∧ t = s := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · simpa using congrArg (initCoords hn) h
  · simpa using congrArg (lastCoord hn) h
  · rintro ⟨rfl, rfl⟩; rfl

/-- Two points in $\mathbb{R}^n$ ($n \ge 1$) are equal iff their `initCoords` and `lastCoord`
agree. -/
theorem eq_iff_initCoords_and_lastCoord (hn : 1 ≤ n) {x y : ℝ^[n]} :
    x = y ↔ initCoords hn x = initCoords hn y ∧ lastCoord hn x = lastCoord hn y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    calc x = snocCoord hn (initCoords hn x) (lastCoord hn x) :=
          (snocCoord_initCoords_lastCoord hn x).symm
      _ = snocCoord hn (initCoords hn y) (lastCoord hn y) := by rw [h1, h2]
      _ = y := snocCoord_initCoords_lastCoord hn y

@[simp, grind =]
theorem lastCoord_zero (hn : 1 ≤ n) : lastCoord hn (0 : ℝ^[n]) = 0 := by rfl

@[simp, grind =]
theorem lastCoord_add (hn : 1 ≤ n) (x y : ℝ^[n]) :
    lastCoord hn (x + y) = lastCoord hn x + lastCoord hn y := by rfl

@[simp, grind =]
theorem lastCoord_sub (hn : 1 ≤ n) (x y : ℝ^[n]) :
    lastCoord hn (x - y) = lastCoord hn x - lastCoord hn y := by rfl

@[simp, grind =]
theorem lastCoord_neg (hn : 1 ≤ n) (x : ℝ^[n]) : lastCoord hn (-x) = -lastCoord hn x := by rfl

@[simp, grind =]
theorem lastCoord_smul (hn : 1 ≤ n) (c : ℝ) (x : ℝ^[n]) :
    lastCoord hn (c • x) = c * lastCoord hn x := by rfl

@[simp, grind =]
theorem initCoords_zero (hn : 1 ≤ n) : initCoords hn (0 : ℝ^[n]) = 0 := by ext i; rfl

@[simp, grind =]
theorem initCoords_add (hn : 1 ≤ n) (x y : ℝ^[n]) :
    initCoords hn (x + y) = initCoords hn x + initCoords hn y := by ext i; rfl

@[simp, grind =]
theorem initCoords_sub (hn : 1 ≤ n) (x y : ℝ^[n]) :
    initCoords hn (x - y) = initCoords hn x - initCoords hn y := by ext i; rfl

@[simp, grind =]
theorem initCoords_neg (hn : 1 ≤ n) (x : ℝ^[n]) :
    initCoords hn (-x) = -initCoords hn x := by ext i; rfl

@[simp, grind =]
theorem initCoords_smul (hn : 1 ≤ n) (c : ℝ) (x : ℝ^[n]) :
    initCoords hn (c • x) = c • initCoords hn x := by ext i; rfl

theorem snocCoord_zero_zero (hn : 1 ≤ n) :
    snocCoord hn (0 : ℝ^[n - 1]) 0 = 0 := by
  rw [eq_iff_initCoords_and_lastCoord hn]; simp

@[simp]
theorem snocCoord_add (hn : 1 ≤ n) (x' y' : ℝ^[n - 1]) (t s : ℝ) :
    snocCoord hn x' t + snocCoord hn y' s = snocCoord hn (x' + y') (t + s) := by
  rw [eq_iff_initCoords_and_lastCoord hn]; simp

@[simp]
theorem snocCoord_sub (hn : 1 ≤ n) (x' y' : ℝ^[n - 1]) (t s : ℝ) :
    snocCoord hn x' t - snocCoord hn y' s = snocCoord hn (x' - y') (t - s) := by
  rw [eq_iff_initCoords_and_lastCoord hn]; simp

@[simp]
theorem snocCoord_neg (hn : 1 ≤ n) (x' : ℝ^[n - 1]) (t : ℝ) :
    -snocCoord hn x' t = snocCoord hn (-x') (-t) := by
  rw [eq_iff_initCoords_and_lastCoord hn]; simp

@[simp]
theorem snocCoord_smul (hn : 1 ≤ n) (c : ℝ) (x' : ℝ^[n - 1]) (t : ℝ) :
    c • snocCoord hn x' t = snocCoord hn (c • x') (c * t) := by
  rw [eq_iff_initCoords_and_lastCoord hn]; simp

/-- The $n$-th standard unit basis vector $e_n \in \mathbb{R}^n$ ($n \ge 1$). -/
def lastUnitVec (hn : 1 ≤ n) : ℝ^[n] :=
  EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ 1

/-- Definitional unfolding of `lastUnitVec`. -/
theorem lastUnitVec_def (hn : 1 ≤ n) :
    lastUnitVec hn = EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn one_pos⟩ 1 := by rfl

@[simp, grind =]
theorem lastCoord_lastUnitVec (hn : 1 ≤ n) : lastCoord hn (lastUnitVec hn) = 1 := by
  simp [lastCoord_def, lastUnitVec_def]

@[simp, grind =]
theorem initCoords_lastUnitVec (hn : 1 ≤ n) : initCoords hn (lastUnitVec hn) = 0 := by
  ext i
  have hne : (⟨i.1, Nat.lt_trans i.2 (Nat.sub_lt hn one_pos)⟩ : Fin n) ≠
      ⟨n - 1, Nat.sub_lt hn one_pos⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  simp [initCoords_apply, lastUnitVec_def, hne]

@[simp]
theorem norm_lastUnitVec (hn : 1 ≤ n) : ‖lastUnitVec hn‖ = 1 := by
  simp [lastUnitVec_def]

/-- The last unit basis vector $e_n$ ($n \ge 1$) is nonzero. -/
theorem lastUnitVec_ne_zero (hn : 1 ≤ n) : lastUnitVec hn ≠ 0 := by
  intro h
  have h1 := norm_lastUnitVec hn
  rw [h, norm_zero] at h1
  norm_num at h1

@[simp]
theorem inner_lastUnitVec_right (hn : 1 ≤ n) (x : ℝ^[n]) :
    ⟪x, lastUnitVec hn⟫ = lastCoord hn x := by
  rw [lastUnitVec_def, EuclideanSpace.inner_single_right]
  simp [lastCoord_def]

@[simp]
theorem inner_lastUnitVec_left (hn : 1 ≤ n) (x : ℝ^[n]) :
    ⟪lastUnitVec hn, x⟫ = lastCoord hn x := by
  rw [real_inner_comm, inner_lastUnitVec_right]

@[simp]
theorem snocCoord_zero_left (hn : 1 ≤ n) (t : ℝ) :
    snocCoord hn 0 t = t • lastUnitVec hn := by
  rw [eq_iff_initCoords_and_lastCoord hn]; simp

@[fun_prop]
theorem continuous_lastCoord (hn : 1 ≤ n) : Continuous (lastCoord hn) := by
  change Continuous fun x : ℝ^[n] ↦ x ⟨n - 1, Nat.sub_lt hn one_pos⟩
  exact PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn one_pos⟩

@[fun_prop]
theorem measurable_lastCoord (hn : 1 ≤ n) : Measurable (lastCoord hn) :=
  (continuous_lastCoord hn).measurable

@[fun_prop]
theorem continuous_initCoords (hn : 1 ≤ n) : Continuous (initCoords hn) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨i.1, Nat.lt_trans i.2 (Nat.sub_lt hn one_pos)⟩

@[fun_prop]
theorem measurable_initCoords (hn : 1 ≤ n) : Measurable (initCoords hn) :=
  (continuous_initCoords hn).measurable

@[fun_prop]
theorem continuous_snocCoord (hn : 1 ≤ n) :
    Continuous (fun p : ℝ^[n - 1] × ℝ ↦ snocCoord hn p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hi_lt : i.1 < n := i.2
  by_cases hi : i.1 < n - 1
  · have hfn : (fun p : ℝ^[n - 1] × ℝ ↦ snocCoord hn p.1 p.2 i) = fun p ↦ p.1 ⟨i.1, hi⟩ :=
      funext fun p ↦ snocCoord_apply_of_lt hn p.1 p.2 hi
    change Continuous fun p : ℝ^[n - 1] × ℝ ↦ snocCoord hn p.1 p.2 i
    rw [hfn]
    exact (PiLp.continuous_apply 2 (fun _ : Fin (n - 1) ↦ ℝ) ⟨i.1, hi⟩).comp continuous_fst
  · have hi_eq : i = ⟨n - 1, Nat.sub_lt hn one_pos⟩ := Fin.ext (by dsimp; omega)
    subst hi_eq
    have hfn :
        (fun p : ℝ^[n - 1] × ℝ ↦ snocCoord hn p.1 p.2 ⟨n - 1, Nat.sub_lt hn one_pos⟩) =
          Prod.snd :=
      funext fun p ↦ snocCoord_apply_last hn p.1 p.2
    change Continuous fun p : ℝ^[n - 1] × ℝ ↦
      snocCoord hn p.1 p.2 ⟨n - 1, Nat.sub_lt hn one_pos⟩
    rw [hfn]
    exact continuous_snd

@[fun_prop]
theorem measurable_snocCoord (hn : 1 ≤ n) :
    Measurable (fun p : ℝ^[n - 1] × ℝ ↦ snocCoord hn p.1 p.2) :=
  (continuous_snocCoord hn).measurable

/-- Pythagorean decomposition of the squared Euclidean norm into `initCoords` and `lastCoord`. -/
theorem norm_sq_eq_initCoords_sq_add_lastCoord_sq (hn : 1 ≤ n) (x : ℝ^[n]) :
    ‖x‖ ^ 2 = ‖initCoords hn x‖ ^ 2 + lastCoord hn x ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
  rw [← Equiv.sum_comp e (fun i ↦ x i ^ 2), Fin.sum_univ_castSucc]
  congr 1

@[simp]
theorem norm_snocCoord_sq (hn : 1 ≤ n) (x' : ℝ^[n - 1]) (t : ℝ) :
    ‖snocCoord hn x' t‖ ^ 2 = ‖x'‖ ^ 2 + t ^ 2 := by
  rw [norm_sq_eq_initCoords_sq_add_lastCoord_sq hn, initCoords_snocCoord, lastCoord_snocCoord]

/-- The norm of the first $n - 1$ coordinates is bounded by the Euclidean norm. -/
theorem norm_initCoords_le (hn : 1 ≤ n) (x : ℝ^[n]) : ‖initCoords hn x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_initCoords_sq_add_lastCoord_sq hn]
  linarith [sq_nonneg (lastCoord hn x)]

/-- The absolute value of the last coordinate is bounded by the Euclidean norm. -/
theorem abs_lastCoord_le (hn : 1 ≤ n) (x : ℝ^[n]) : |lastCoord hn x| ≤ ‖x‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, norm_sq_eq_initCoords_sq_add_lastCoord_sq hn]
  linarith [sq_nonneg ‖initCoords hn x‖]

/-- Linear isometry equivalence splitting `EuclideanSpace ℝ (Fin n)` ($n \ge 1$) into
`WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)`. -/
def lastSplitEquiv (hn : 1 ≤ n) : ℝ^[n] ≃ₗᵢ[ℝ] WithLp 2 (ℝ^[n - 1] × ℝ) where
  toFun x := WithLp.toLp 2 (initCoords hn x, lastCoord hn x)
  invFun p := snocCoord hn p.fst p.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := snocCoord_initCoords_lastCoord hn x
  right_inv p := by
    apply WithLp.ofLp_injective
    exact Prod.ext (initCoords_snocCoord hn p.fst p.snd) (lastCoord_snocCoord hn p.fst p.snd)
  norm_map' x := by
    change ‖WithLp.toLp 2 (initCoords hn x, lastCoord hn x)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change ‖initCoords hn x‖ ^ 2 + ‖lastCoord hn x‖ ^ 2 = ‖x‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, norm_sq_eq_initCoords_sq_add_lastCoord_sq hn]

@[simp]
theorem lastSplitEquiv_apply (hn : 1 ≤ n) (x : ℝ^[n]) :
    lastSplitEquiv hn x = WithLp.toLp 2 (initCoords hn x, lastCoord hn x) := by rfl

@[simp]
theorem lastSplitEquiv_symm_apply (hn : 1 ≤ n) (p : WithLp 2 (ℝ^[n - 1] × ℝ)) :
    (lastSplitEquiv hn).symm p = snocCoord hn p.fst p.snd := by rfl

/-- Measurable equivalence splitting `EuclideanSpace ℝ (Fin n)` ($n \ge 1$) into
`EuclideanSpace ℝ (Fin (n - 1)) × ℝ`. -/
def lastSplitMeasurableEquiv (hn : 1 ≤ n) : ℝ^[n] ≃ᵐ ℝ^[n - 1] × ℝ where
  toFun x := (initCoords hn x, lastCoord hn x)
  invFun p := snocCoord hn p.1 p.2
  left_inv x := snocCoord_initCoords_lastCoord hn x
  right_inv p := by ext <;> simp
  measurable_toFun := (measurable_initCoords hn).prodMk (measurable_lastCoord hn)
  measurable_invFun := measurable_snocCoord hn

@[simp]
theorem lastSplitMeasurableEquiv_apply (hn : 1 ≤ n) (x : ℝ^[n]) :
    lastSplitMeasurableEquiv hn x = (initCoords hn x, lastCoord hn x) := by rfl

@[simp]
theorem lastSplitMeasurableEquiv_symm_apply (hn : 1 ≤ n) (p : ℝ^[n - 1] × ℝ) :
    (lastSplitMeasurableEquiv hn).symm p = snocCoord hn p.1 p.2 := by rfl

/-- Splitting off the last coordinate of `EuclideanSpace ℝ (Fin n)` ($n \ge 1$) is volume-preserving
onto the product Lebesgue measure on `EuclideanSpace ℝ (Fin (n - 1)) × ℝ`. -/
theorem measurePreserving_lastSplitMeasurableEquiv (hn : 1 ≤ n) :
    MeasurePreserving (lastSplitMeasurableEquiv hn) volume (volume.prod volume) := by
  let eFin : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
  let e1 : ℝ^[n] ≃ᵐ (Fin n → ℝ) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  let e2 : (Fin n → ℝ) ≃ᵐ (Fin ((n - 1) + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eFin.symm
  let e3 : (Fin ((n - 1) + 1) → ℝ) ≃ᵐ ℝ × (Fin (n - 1) → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((n - 1) + 1) ↦ ℝ) (Fin.last (n - 1))
  let e4 : ℝ × (Fin (n - 1) → ℝ) ≃ᵐ (Fin (n - 1) → ℝ) × ℝ := MeasurableEquiv.prodComm
  let e5 : (Fin (n - 1) → ℝ) × ℝ ≃ᵐ ℝ^[n - 1] × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin (n - 1) → ℝ)).prodCongr (MeasurableEquiv.refl ℝ)
  have h1 : MeasurePreserving e1 volume volume := PiLp.volume_preserving_ofLp (Fin n)
  have h2 : MeasurePreserving e2 volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin ((n - 1) + 1) ↦ ℝ) eFin.symm
  have h3 : MeasurePreserving e3 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin ((n - 1) + 1) ↦ ℝ) (Fin.last (n - 1))
  have h4 : MeasurePreserving e4 (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have h5 : MeasurePreserving e5 (volume.prod volume) (volume.prod volume) :=
    (PiLp.volume_preserving_toLp (Fin (n - 1))).prod (MeasurePreserving.id volume)
  have hcomp := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  convert hcomp using 1
  ext x i
  · have hpi : e2 x.ofLp i.castSucc = x.ofLp (eFin i.castSucc) := by
      simpa [e2, MeasurableEquiv.coe_piCongrLeft] using
        Equiv.piCongrLeft_apply_apply (fun _ : Fin ((n - 1) + 1) ↦ ℝ) eFin.symm x.ofLp
          (eFin i.castSucc)
    have hidx : (⟨i.1, Nat.lt_trans i.2 (Nat.sub_lt hn one_pos)⟩ : Fin n) = eFin i.castSucc :=
      Fin.ext rfl
    change x.ofLp ⟨i.1, Nat.lt_trans i.2 (Nat.sub_lt hn one_pos)⟩ =
      e2 x.ofLp ((Fin.last (n - 1)).succAbove i)
    rw [Fin.succAbove_last, hpi, hidx]
  · have hpi : e2 x.ofLp (Fin.last (n - 1)) = x.ofLp (eFin (Fin.last (n - 1))) := by
      simpa [e2, MeasurableEquiv.coe_piCongrLeft] using
        Equiv.piCongrLeft_apply_apply (fun _ : Fin ((n - 1) + 1) ↦ ℝ) eFin.symm x.ofLp
          (eFin (Fin.last (n - 1)))
    have hidx : (⟨n - 1, Nat.sub_lt hn one_pos⟩ : Fin n) = eFin (Fin.last (n - 1)) := Fin.ext rfl
    change x.ofLp ⟨n - 1, Nat.sub_lt hn one_pos⟩ = e2 x.ofLp (Fin.last (n - 1))
    rw [hpi, hidx]

end CoordinateSplitting

/-! ### Hyperplane reflections and half-spaces -/

section HyperplaneReflect

variable {n : ℕ}

local notation "ℝ^[" m "]" => EuclideanSpace ℝ (Fin m)

/-- Orthogonal reflection across the affine hyperplane $\{x \in \mathbb{R}^n \mid x_n = \lambda\}$,
given by $x^\lambda = (x', 2\lambda - x_n)$. -/
def hyperplaneReflect (hn : 1 ≤ n) (lam : ℝ) : ℝ^[n] ≃ᵃⁱ[ℝ] ℝ^[n] where
  toFun x := snocCoord hn (initCoords hn x) (2 * lam - lastCoord hn x)
  invFun x := snocCoord hn (initCoords hn x) (2 * lam - lastCoord hn x)
  left_inv x := by simp [snocCoord_initCoords_lastCoord]
  right_inv x := by simp [snocCoord_initCoords_lastCoord]
  linear :=
    { toFun := fun x ↦ snocCoord hn (initCoords hn x) (-lastCoord hn x)
      invFun := fun x ↦ snocCoord hn (initCoords hn x) (-lastCoord hn x)
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_add' := fun x y ↦ by simp; abel
      map_smul' := fun c x ↦ by simp }
  map_vadd' p v := by
    simp only [Equiv.coe_fn_mk, vadd_eq_add, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, initCoords_add, lastCoord_add, snocCoord_add]
    congr 1
    ring
  norm_map v := by
    change ‖snocCoord hn (initCoords hn v) (-lastCoord hn v)‖ = ‖v‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_snocCoord_sq, neg_sq,
      ← norm_sq_eq_initCoords_sq_add_lastCoord_sq hn v]

/-- Coordinate evaluation of `hyperplaneReflect`. -/
theorem hyperplaneReflect_apply (hn : 1 ≤ n) (lam : ℝ) (x : ℝ^[n]) :
    hyperplaneReflect hn lam x =
      snocCoord hn (initCoords hn x) (2 * lam - lastCoord hn x) := by rfl

@[simp, grind =]
theorem hyperplaneReflect_lastCoord (hn : 1 ≤ n) (lam : ℝ) (x : ℝ^[n]) :
    lastCoord hn (hyperplaneReflect hn lam x) = 2 * lam - lastCoord hn x := by
  simp [hyperplaneReflect_apply]

@[simp, grind =]
theorem hyperplaneReflect_initCoords (hn : 1 ≤ n) (lam : ℝ) (x : ℝ^[n]) :
    initCoords hn (hyperplaneReflect hn lam x) = initCoords hn x := by
  simp [hyperplaneReflect_apply]

/-- Hyperplane reflection is involutive. -/
theorem hyperplaneReflect_involutive (hn : 1 ≤ n) (lam : ℝ) :
    Function.Involutive (hyperplaneReflect hn lam) := by
  intro x
  rw [eq_iff_initCoords_and_lastCoord hn]
  simp

@[simp, grind =]
theorem hyperplaneReflect_hyperplaneReflect (hn : 1 ≤ n) (lam : ℝ) (x : ℝ^[n]) :
    hyperplaneReflect hn lam (hyperplaneReflect hn lam x) = x :=
  hyperplaneReflect_involutive hn lam x

@[simp]
theorem hyperplaneReflect_symm (hn : 1 ≤ n) (lam : ℝ) :
    (hyperplaneReflect hn lam).symm = hyperplaneReflect hn lam :=
  AffineIsometryEquiv.ext fun _ ↦ rfl

theorem hyperplaneReflect_eq_self_iff (hn : 1 ≤ n) (lam : ℝ) (x : ℝ^[n]) :
    hyperplaneReflect hn lam x = x ↔ lastCoord hn x = lam := by
  rw [eq_iff_initCoords_and_lastCoord hn, hyperplaneReflect_initCoords, hyperplaneReflect_lastCoord]
  constructor
  · rintro ⟨_, h⟩; linarith
  · intro h; exact ⟨rfl, by linarith⟩

/-- Exact Euclidean squared-distance identity under hyperplane reflection:
$\|x - y^\lambda\|^2 - \|x - y\|^2 = 4 (\lambda - x_n)(\lambda - y_n)$. -/
theorem norm_sub_hyperplaneReflect_sq_sub_norm_sub_sq (hn : 1 ≤ n) (lam : ℝ) (x y : ℝ^[n]) :
    ‖x - hyperplaneReflect hn lam y‖ ^ 2 - ‖x - y‖ ^ 2 =
      4 * (lam - lastCoord hn x) * (lam - lastCoord hn y) := by
  rw [norm_sq_eq_initCoords_sq_add_lastCoord_sq hn (x - hyperplaneReflect hn lam y),
    norm_sq_eq_initCoords_sq_add_lastCoord_sq hn (x - y)]
  simp only [initCoords_sub, hyperplaneReflect_initCoords, lastCoord_sub,
    hyperplaneReflect_lastCoord]
  ring

/-- The open lower half-space $\Sigma_\lambda = \{x \in \mathbb{R}^n \mid x_n < \lambda\}$. -/
def lowerHalfSpace (hn : 1 ≤ n) (lam : ℝ) : Set ℝ^[n] :=
  {x | lastCoord hn x < lam}

/-- Definitional unfolding of `lowerHalfSpace`. -/
theorem lowerHalfSpace_def (hn : 1 ≤ n) (lam : ℝ) :
    lowerHalfSpace hn lam = {x | lastCoord hn x < lam} := by rfl

@[simp, grind =]
theorem mem_lowerHalfSpace_iff (hn : 1 ≤ n) (lam : ℝ) (x : ℝ^[n]) :
    x ∈ lowerHalfSpace hn lam ↔ lastCoord hn x < lam :=
  Iff.rfl

theorem hyperplaneReflect_mem_lowerHalfSpace_iff (hn : 1 ≤ n) (lam : ℝ) (x : ℝ^[n]) :
    hyperplaneReflect hn lam x ∈ lowerHalfSpace hn lam ↔ lam < lastCoord hn x := by
  simp only [mem_lowerHalfSpace_iff, hyperplaneReflect_lastCoord]
  constructor <;> intro h <;> linarith

/-- The hyperplane slice $T_\lambda = \{x \in \mathbb{R}^n \mid x_n = \lambda\}$. -/
def hyperplaneSlice (hn : 1 ≤ n) (lam : ℝ) : Set ℝ^[n] :=
  {x | lastCoord hn x = lam}

/-- Definitional unfolding of `hyperplaneSlice`. -/
theorem hyperplaneSlice_def (hn : 1 ≤ n) (lam : ℝ) :
    hyperplaneSlice hn lam = {x | lastCoord hn x = lam} := by rfl

@[simp, grind =]
theorem mem_hyperplaneSlice_iff (hn : 1 ≤ n) (lam : ℝ) (x : ℝ^[n]) :
    x ∈ hyperplaneSlice hn lam ↔ lastCoord hn x = lam :=
  Iff.rfl

/-- The open lower half-space $\Sigma_\lambda$ is open. -/
theorem isOpen_lowerHalfSpace (hn : 1 ≤ n) (lam : ℝ) : IsOpen (lowerHalfSpace hn lam) :=
  isOpen_lt (continuous_lastCoord hn) continuous_const

/-- The hyperplane slice $T_\lambda$ is closed. -/
theorem isClosed_hyperplaneSlice (hn : 1 ≤ n) (lam : ℝ) : IsClosed (hyperplaneSlice hn lam) :=
  isClosed_eq (continuous_lastCoord hn) continuous_const

/-- The closure of $\Sigma_\lambda$ is the closed half-space $\{x \mid x_n \le \lambda\}$. -/
theorem closure_lowerHalfSpace (hn : 1 ≤ n) (lam : ℝ) :
    closure (lowerHalfSpace hn lam) = {x | lastCoord hn x ≤ lam} := by
  apply Subset.antisymm
  · refine closure_minimal (fun x hx ↦ le_of_lt (mem_lowerHalfSpace_iff hn lam x |>.mp hx)) ?_
    exact isClosed_le (continuous_lastCoord hn) continuous_const
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨x - (ε / 2) • lastUnitVec hn, ?_, ?_⟩
    · simp only [mem_lowerHalfSpace_iff, lastCoord_sub, lastCoord_smul, lastCoord_lastUnitVec,
        mul_one]
      linarith [mem_ofPred_eq.mp hx]
    · rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hε), norm_lastUnitVec, mul_one]
      linarith

/-- The topological frontier of $\Sigma_\lambda$ is the hyperplane $T_\lambda$. -/
theorem frontier_lowerHalfSpace (hn : 1 ≤ n) (lam : ℝ) :
    frontier (lowerHalfSpace hn lam) = hyperplaneSlice hn lam := by
  rw [frontier, (isOpen_lowerHalfSpace hn lam).interior_eq, closure_lowerHalfSpace]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, mem_lowerHalfSpace_iff, mem_hyperplaneSlice_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- Every hyperplane $\{x \in \mathbb{R}^n \mid x_n = \lambda\}$ ($n \ge 1$) has Lebesgue measure
zero. -/
theorem volume_hyperplaneSlice_eq_zero (hn : 1 ≤ n) (lam : ℝ) :
    volume (hyperplaneSlice hn lam) = 0 := by
  have heq : hyperplaneSlice hn lam = {y : ℝ^[n] | ⟪y, lastUnitVec hn⟫ = lam} := by
    ext y; simp
  rw [heq]
  exact Measure.addHaar_setOf_inner_eq volume (lastUnitVec_ne_zero hn) lam

/-- If $x, y \in \Sigma_\lambda$, then $x$ is strictly closer to $y$ than to $y^\lambda$. -/
theorem dist_lt_dist_hyperplaneReflect (hn : 1 ≤ n) {lam : ℝ} {x y : ℝ^[n]}
    (hx : x ∈ lowerHalfSpace hn lam) (hy : y ∈ lowerHalfSpace hn lam) :
    dist x y < dist x (hyperplaneReflect hn lam y) := by
  have hx' : 0 < lam - lastCoord hn x := sub_pos.mpr hx
  have hy' : 0 < lam - lastCoord hn y := sub_pos.mpr hy
  have hsq : ‖x - y‖ ^ 2 < ‖x - hyperplaneReflect hn lam y‖ ^ 2 := by
    have hid := norm_sub_hyperplaneReflect_sq_sub_norm_sub_sq hn lam x y
    have hpos : 0 < 4 * (lam - lastCoord hn x) * (lam - lastCoord hn y) := by positivity
    linarith
  rw [dist_eq_norm, dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

end HyperplaneReflect

/-! ### Lipschitz coercive epigraphs and slice sets -/

section EpigraphDefs

variable {n : ℕ}

local notation "ℝ^[" m "]" => EuclideanSpace ℝ (Fin m)

/-- A function $\varphi : \mathbb{R}^{n-1} \to \mathbb{R}$ defines a Lipschitz coercive epigraph if
it is globally Lipschitz and $\varphi(x') \to +\infty$ as $\|x'\| \to \infty$. -/
def IsLipschitzCoerciveEpigraph {n : ℕ} (φ : ℝ^[n - 1] → ℝ) : Prop :=
  (∃ K : ℝ≥0, LipschitzWith K φ) ∧ Tendsto φ (comap norm atTop) atTop

@[grind =]
theorem isLipschitzCoerciveEpigraph_iff {φ : ℝ^[n - 1] → ℝ} :
    IsLipschitzCoerciveEpigraph φ ↔
      (∃ K : ℝ≥0, LipschitzWith K φ) ∧ Tendsto φ (comap norm atTop) atTop :=
  Iff.rfl

/-- Any Lipschitz coercive epigraph function is continuous. -/
theorem IsLipschitzCoerciveEpigraph.continuous {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) : Continuous φ := by
  obtain ⟨⟨_, hK⟩, _⟩ := hφ
  exact hK.continuous

/-- Coercivity gives a uniform norm threshold above which $\varphi(x') \ge M$. -/
theorem IsLipschitzCoerciveEpigraph.exists_ge_of_norm_ge {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) (M : ℝ) :
    ∃ R : ℝ, ∀ x' : ℝ^[n - 1], R ≤ ‖x'‖ → M ≤ φ x' := by
  have hev : ∀ᶠ x' : ℝ^[n - 1] in comap norm atTop, M ≤ φ x' :=
    hφ.2.eventually (eventually_ge_atTop M)
  rcases Filter.mem_comap.mp hev with ⟨s, hs, hsub⟩
  rcases Filter.mem_atTop_sets.mp hs with ⟨R, hR⟩
  exact ⟨R, fun x' hx' ↦ hsub (hR ‖x'‖ hx')⟩

/-- A Lipschitz coercive epigraph function attains a global minimum on $\mathbb{R}^{n-1}$. -/
theorem IsLipschitzCoerciveEpigraph.exists_min {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) :
    ∃ x₀' : ℝ^[n - 1], ∀ x' : ℝ^[n - 1], φ x₀' ≤ φ x' := by
  obtain ⟨R, hR⟩ := hφ.exists_ge_of_norm_ge (φ 0)
  let R' : ℝ := max R 0
  have hcomp : IsCompact (closedBall (0 : ℝ^[n - 1]) R') := isCompact_closedBall 0 R'
  have hne : (closedBall (0 : ℝ^[n - 1]) R').Nonempty := ⟨0, mem_closedBall_self (le_max_right R 0)⟩
  obtain ⟨x₀', hx₀'_mem, hx₀'_min⟩ := hcomp.exists_isMinOn hne hφ.continuous.continuousOn
  refine ⟨x₀', fun x' ↦ ?_⟩
  by_cases hx' : ‖x'‖ ≤ R'
  · exact hx₀'_min (by simpa [mem_closedBall, dist_zero_right] using hx')
  · have hR_le : R ≤ ‖x'‖ := le_trans (le_max_left R 0) (le_of_not_ge hx')
    exact le_trans (hx₀'_min (mem_closedBall_self (le_max_right R 0))) (hR x' hR_le)

/-- The range of a Lipschitz coercive epigraph function is bounded below. -/
theorem IsLipschitzCoerciveEpigraph.bddBelow_range {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) : BddBelow (Set.range φ) := by
  obtain ⟨x₀', hx₀'⟩ := hφ.exists_min
  exact ⟨φ x₀', fun _ ⟨x', hx'⟩ ↦ hx' ▸ hx₀' x'⟩

/-- The open epigraph $\Omega_\varphi = \{x \in \mathbb{R}^n \mid \varphi(x') < x_n\}$. -/
def epigraphSet (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) : Set ℝ^[n] :=
  {x | φ (initCoords hn x) < lastCoord hn x}

/-- Definitional unfolding of `epigraphSet`. -/
theorem epigraphSet_def (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) :
    epigraphSet hn φ = {x | φ (initCoords hn x) < lastCoord hn x} := by rfl

@[simp, grind =]
theorem mem_epigraphSet_iff (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (x : ℝ^[n]) :
    x ∈ epigraphSet hn φ ↔ φ (initCoords hn x) < lastCoord hn x :=
  Iff.rfl

/-- The epigraph infimum $l = \inf_{x' \in \mathbb{R}^{n-1}} \varphi(x')$. -/
def epigraphInf {n : ℕ} (φ : ℝ^[n - 1] → ℝ) : ℝ :=
  sInf (Set.range φ)

/-- Definitional unfolding of `epigraphInf`. -/
theorem epigraphInf_def (φ : ℝ^[n - 1] → ℝ) :
    epigraphInf φ = sInf (Set.range φ) := by rfl

/-- The epigraph sublevel slice $H_\lambda = \{x \in \Omega_\varphi \mid x_n < \lambda\}$. -/
def epigraphSlice (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) : Set ℝ^[n] :=
  {x ∈ epigraphSet hn φ | lastCoord hn x < lam}

/-- Definitional unfolding of `epigraphSlice`. -/
theorem epigraphSlice_def (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) :
    epigraphSlice hn φ lam = {x ∈ epigraphSet hn φ | lastCoord hn x < lam} := by rfl

@[simp, grind =]
theorem mem_epigraphSlice_iff (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) (x : ℝ^[n]) :
    x ∈ epigraphSlice hn φ lam ↔
      φ (initCoords hn x) < lastCoord hn x ∧ lastCoord hn x < lam :=
  Iff.rfl

theorem epigraphSlice_eq_inter_lowerHalfSpace (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) :
    epigraphSlice hn φ lam = epigraphSet hn φ ∩ lowerHalfSpace hn lam := by rfl

/-- The reflected epigraph $\widetilde{\Omega}_\lambda = \{x^\lambda \mid x \in \Omega_\varphi\}$.
-/
def reflectedEpigraph (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) : Set ℝ^[n] :=
  hyperplaneReflect hn lam '' epigraphSet hn φ

/-- Definitional unfolding of `reflectedEpigraph`. -/
theorem reflectedEpigraph_def (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) :
    reflectedEpigraph hn φ lam = hyperplaneReflect hn lam '' epigraphSet hn φ := by rfl

@[simp, grind =]
theorem mem_reflectedEpigraph_iff (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) (x : ℝ^[n]) :
    x ∈ reflectedEpigraph hn φ lam ↔ hyperplaneReflect hn lam x ∈ epigraphSet hn φ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [hyperplaneReflect_hyperplaneReflect] using hy
  · intro hx
    exact ⟨hyperplaneReflect hn lam x, hx, hyperplaneReflect_hyperplaneReflect hn lam x⟩

theorem mem_reflectedEpigraph_iff_lt (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) (x : ℝ^[n]) :
    x ∈ reflectedEpigraph hn φ lam ↔ φ (initCoords hn x) < 2 * lam - lastCoord hn x := by
  simp

/-- The reflection gap set $A_\lambda = \widetilde{\Omega}_\lambda \setminus \Omega_\varphi$. -/
def reflectedGapSet (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) : Set ℝ^[n] :=
  reflectedEpigraph hn φ lam \ epigraphSet hn φ

/-- Definitional unfolding of `reflectedGapSet`. -/
theorem reflectedGapSet_def (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) :
    reflectedGapSet hn φ lam = reflectedEpigraph hn φ lam \ epigraphSet hn φ := by rfl

@[simp, grind =]
theorem mem_reflectedGapSet_iff (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) (x : ℝ^[n]) :
    x ∈ reflectedGapSet hn φ lam ↔
      x ∈ reflectedEpigraph hn φ lam ∧ x ∉ epigraphSet hn φ :=
  Iff.rfl

/-- The exterior half-space complement
$D_\lambda = \Sigma_\lambda \setminus \widetilde{\Omega}_\lambda$. -/
def exteriorHalfSet (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) : Set ℝ^[n] :=
  lowerHalfSpace hn lam \ reflectedEpigraph hn φ lam

/-- Definitional unfolding of `exteriorHalfSet`. -/
theorem exteriorHalfSet_def (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) :
    exteriorHalfSet hn φ lam = lowerHalfSpace hn lam \ reflectedEpigraph hn φ lam := by rfl

@[simp, grind =]
theorem mem_exteriorHalfSet_iff (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) (x : ℝ^[n]) :
    x ∈ exteriorHalfSet hn φ lam ↔
      x ∈ lowerHalfSpace hn lam ∧ x ∉ reflectedEpigraph hn φ lam :=
  Iff.rfl

end EpigraphDefs

/-! ### Geometry of Lipschitz coercive epigraphs and reflection slices -/

section EpigraphGeometry

variable {n : ℕ}

local notation "ℝ^[" m "]" => EuclideanSpace ℝ (Fin m)

/-- The epigraph infimum bounds $\varphi(x')$ from below for every $x'$. -/
theorem IsLipschitzCoerciveEpigraph.epigraphInf_le {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) (x' : ℝ^[n - 1]) :
    epigraphInf φ ≤ φ x' :=
  csInf_le hφ.bddBelow_range ⟨x', rfl⟩

/-- Part (i): a Lipschitz coercive epigraph function attains its global minimum `epigraphInf φ`. -/
theorem IsLipschitzCoerciveEpigraph.exists_eq_epigraphInf {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) :
    ∃ x₀' : ℝ^[n - 1], φ x₀' = epigraphInf φ := by
  obtain ⟨x₀', hx₀'⟩ := hφ.exists_min
  refine ⟨x₀', le_antisymm ?_ (hφ.epigraphInf_le x₀')⟩
  exact le_csInf (Set.range_nonempty φ) fun _ ⟨x', hx'⟩ ↦ hx' ▸ hx₀' x'

/-- Part (i): for any continuous $\varphi$, $\Omega_\varphi$ is open. -/
theorem isOpen_epigraphSet_of_continuous (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : Continuous φ) : IsOpen (epigraphSet hn φ) :=
  isOpen_lt (hφ.comp (continuous_initCoords hn)) (continuous_lastCoord hn)

/-- The epigraph of a Lipschitz coercive function is open. -/
theorem IsLipschitzCoerciveEpigraph.isOpen_epigraphSet (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) : IsOpen (epigraphSet hn φ) :=
  isOpen_epigraphSet_of_continuous hn hφ.continuous

/-- Part (i): every $x \in \Omega_\varphi$ satisfies $x_n > \inf \varphi$. -/
theorem epigraphInf_lt_lastCoord_of_mem (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {x : ℝ^[n]} (hx : x ∈ epigraphSet hn φ) :
    epigraphInf φ < lastCoord hn x :=
  lt_of_le_of_lt (hφ.epigraphInf_le (initCoords hn x)) hx

/-- The sublevel slice $H_\lambda$ of any continuous epigraph is open. -/
theorem isOpen_epigraphSlice_of_continuous (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : Continuous φ) (lam : ℝ) : IsOpen (epigraphSlice hn φ lam) :=
  (isOpen_epigraphSet_of_continuous hn hφ).inter (isOpen_lowerHalfSpace hn lam)

/-- Part (ii): for every $\lambda$, the sublevel slice $H_\lambda$ is open. -/
theorem isOpen_epigraphSlice (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) (lam : ℝ) : IsOpen (epigraphSlice hn φ lam) :=
  isOpen_epigraphSlice_of_continuous hn hφ.continuous lam

/-- Part (ii): for every $\lambda > \inf \varphi$, $H_\lambda$ is nonempty. -/
theorem epigraphSlice_nonempty (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {lam : ℝ} (hlam : epigraphInf φ < lam) :
    (epigraphSlice hn φ lam).Nonempty := by
  obtain ⟨x₀', hx₀'⟩ := hφ.exists_eq_epigraphInf
  refine ⟨snocCoord hn x₀' ((epigraphInf φ + lam) / 2), ?_⟩
  simp only [mem_epigraphSlice_iff, initCoords_snocCoord, lastCoord_snocCoord, hx₀']
  constructor <;> linarith

/-- Part (ii): for every $\lambda$, $H_\lambda$ is bounded. -/
theorem isBounded_epigraphSlice (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) (lam : ℝ) :
    Bornology.IsBounded (epigraphSlice hn φ lam) := by
  obtain ⟨R, hR⟩ := hφ.exists_ge_of_norm_ge lam
  let M : ℝ := √((max R 0) ^ 2 + (max |epigraphInf φ| |lam|) ^ 2)
  refine isBounded_iff_subset_closedBall (0 : ℝ^[n]) |>.mpr ⟨M, fun x hx ↦ ?_⟩
  rw [mem_epigraphSlice_iff] at hx
  have hinit : ‖initCoords hn x‖ < max R 0 := by
    by_contra hle
    push Not at hle
    have h1 : R ≤ ‖initCoords hn x‖ := le_trans (le_max_left R 0) hle
    have := hR (initCoords hn x) h1
    linarith [hx.1, hx.2]
  have hl : epigraphInf φ < lastCoord hn x := epigraphInf_lt_lastCoord_of_mem hn hφ hx.1
  have hlast : |lastCoord hn x| ≤ max |epigraphInf φ| |lam| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (epigraphInf φ), le_max_left |epigraphInf φ| |lam|]
    · linarith [le_abs_self lam, le_max_right |epigraphInf φ| |lam|]
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_sq_eq_initCoords_sq_add_lastCoord_sq hn]
  have hsq1 : ‖initCoords hn x‖ ^ 2 ≤ (max R 0) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hinit.le 2
  have hsq2 : lastCoord hn x ^ 2 ≤ (max |epigraphInf φ| |lam|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hlast 2
  linarith

/-- Part (ii): $\overline{H_\lambda}$ is compact. -/
theorem isCompact_closure_epigraphSlice (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) (lam : ℝ) :
    IsCompact (closure (epigraphSlice hn φ lam)) :=
  (isBounded_epigraphSlice hn hφ lam).isCompact_closure

/-- Part (iii): $H_\lambda \subseteq \widetilde{\Omega}_\lambda$. -/
theorem epigraphSlice_subset_reflectedEpigraph (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) :
    epigraphSlice hn φ lam ⊆ reflectedEpigraph hn φ lam := by
  intro x hx
  rw [mem_epigraphSlice_iff] at hx
  rw [mem_reflectedEpigraph_iff_lt]
  linarith

/-- Every sublevel slice $H_\lambda$ is contained in $\Sigma_\lambda$. -/
theorem epigraphSlice_subset_lowerHalfSpace (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) :
    epigraphSlice hn φ lam ⊆ lowerHalfSpace hn lam := fun _ hx ↦ hx.2

/-- Explicit coordinate characterization of $A_\lambda \cap \Sigma_\lambda$. -/
theorem reflectedGapSet_inter_lowerHalfSpace (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) :
    reflectedGapSet hn φ lam ∩ lowerHalfSpace hn lam =
      {x | lastCoord hn x ≤ φ (initCoords hn x) ∧
        φ (initCoords hn x) < 2 * lam - lastCoord hn x} := by
  ext x
  simp only [mem_inter_iff, mem_reflectedGapSet_iff, mem_reflectedEpigraph_iff_lt,
    mem_epigraphSet_iff, not_lt, mem_lowerHalfSpace_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩; exact ⟨⟨h1, h2⟩, by linarith⟩

/-- The exterior set $D_\lambda$ is contained in $\Sigma_\lambda$. -/
theorem exteriorHalfSet_subset_lowerHalfSpace (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) :
    exteriorHalfSet hn φ lam ⊆ lowerHalfSpace hn lam := fun _ hx ↦ hx.1

/-- $H_\lambda$ and $A_\lambda \cap \Sigma_\lambda$ are disjoint. -/
theorem disjoint_epigraphSlice_reflectedGapSet_inter_lowerHalfSpace (hn : 1 ≤ n)
    (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) :
    Disjoint (epigraphSlice hn φ lam) (reflectedGapSet hn φ lam ∩ lowerHalfSpace hn lam) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.1.2 hx1.1

/-- $H_\lambda$ and $D_\lambda$ are disjoint. -/
theorem disjoint_epigraphSlice_exteriorHalfSet (hn : 1 ≤ n) (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) :
    Disjoint (epigraphSlice hn φ lam) (exteriorHalfSet hn φ lam) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦
    hx2.2 (epigraphSlice_subset_reflectedEpigraph hn φ lam hx1)

/-- $A_\lambda \cap \Sigma_\lambda$ and $D_\lambda$ are disjoint. -/
theorem disjoint_reflectedGapSet_inter_lowerHalfSpace_exteriorHalfSet (hn : 1 ≤ n)
    (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) :
    Disjoint (reflectedGapSet hn φ lam ∩ lowerHalfSpace hn lam) (exteriorHalfSet hn φ lam) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1.1.1

/-- Part (iii): $H_\lambda$, $A_\lambda \cap \Sigma_\lambda$, and $D_\lambda$ form an exact
pairwise-disjoint partition of $\Sigma_\lambda$. -/
theorem epigraphSlice_union_reflectedGapSet_inter_union_exteriorHalfSet (hn : 1 ≤ n)
    (φ : ℝ^[n - 1] → ℝ) (lam : ℝ) :
    epigraphSlice hn φ lam ∪ (reflectedGapSet hn φ lam ∩ lowerHalfSpace hn lam) ∪
        exteriorHalfSet hn φ lam =
      lowerHalfSpace hn lam := by
  ext x
  simp only [mem_union, mem_epigraphSlice_iff, mem_inter_iff, mem_reflectedGapSet_iff,
    mem_reflectedEpigraph_iff_lt, mem_epigraphSet_iff, mem_lowerHalfSpace_iff,
    mem_exteriorHalfSet_iff]
  tauto

/-- The closure of the open epigraph of a continuous function is $\{x \mid \varphi(x') \le x_n\}$.
-/
theorem closure_epigraphSet_of_continuous (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : Continuous φ) :
    closure (epigraphSet hn φ) = {x | φ (initCoords hn x) ≤ lastCoord hn x} := by
  apply Subset.antisymm
  · refine closure_minimal (fun x hx ↦ le_of_lt (mem_epigraphSet_iff hn φ x |>.mp hx)) ?_
    exact isClosed_le (hφ.comp (continuous_initCoords hn)) (continuous_lastCoord hn)
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨x + (ε / 2) • lastUnitVec hn, ?_, ?_⟩
    · simp only [mem_epigraphSet_iff, initCoords_add, initCoords_smul, initCoords_lastUnitVec,
        smul_zero, add_zero, lastCoord_add, lastCoord_smul, lastCoord_lastUnitVec, mul_one]
      linarith [mem_ofPred_eq.mp hx]
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hε), norm_lastUnitVec, mul_one]
      linarith

/-- The frontier of the epigraph of a continuous function is the graph $\{x \mid \varphi(x') =
x_n\}$. -/
theorem frontier_epigraphSet_of_continuous (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : Continuous φ) :
    frontier (epigraphSet hn φ) = {x | φ (initCoords hn x) = lastCoord hn x} := by
  rw [frontier, (isOpen_epigraphSet_of_continuous hn hφ).interior_eq,
    closure_epigraphSet_of_continuous hn hφ]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, mem_epigraphSet_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- The boundary $\partial\Omega_\varphi$ of any continuous epigraph has Lebesgue measure zero. -/
theorem volume_frontier_epigraphSet_eq_zero_of_continuous (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : Continuous φ) :
    volume (frontier (epigraphSet hn φ)) = 0 := by
  rw [frontier_epigraphSet_of_continuous hn hφ]
  let S : Set (ℝ^[n - 1] × ℝ) := {p | φ p.1 = p.2}
  have hS_closed : IsClosed S := isClosed_eq (hφ.comp continuous_fst) continuous_snd
  have hpre : lastSplitMeasurableEquiv hn ⁻¹' S = {x | φ (initCoords hn x) = lastCoord hn x} := by
    ext x; rfl
  rw [← hpre, (measurePreserving_lastSplitMeasurableEquiv hn).measure_preimage
    hS_closed.measurableSet.nullMeasurableSet]
  rw [Measure.prod_apply hS_closed.measurableSet]
  have hslice : ∀ x' : ℝ^[n - 1], volume (Prod.mk x' ⁻¹' S) = 0 := by
    intro x'
    have hsing : Prod.mk x' ⁻¹' S = ({φ x'} : Set ℝ) := by
      ext t; simp [S, eq_comm]
    rw [hsing, Real.volume_singleton]
  simp [hslice]

/-- Part (iii): the boundary $\partial\Omega_\varphi$ of a Lipschitz coercive epigraph has Lebesgue
measure zero. -/
theorem volume_frontier_epigraphSet_eq_zero (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) :
    volume (frontier (epigraphSet hn φ)) = 0 :=
  volume_frontier_epigraphSet_eq_zero_of_continuous hn hφ.continuous

/-- Part (iii): removing the null boundary $\partial\Omega_\varphi \cap \Sigma_\lambda$ partitions
$\Sigma_\lambda \setminus (\partial\Omega_\varphi \cap \Sigma_\lambda)$ into $H_\lambda$, the open
interior part of $A_\lambda \cap \Sigma_\lambda$, and $D_\lambda$. -/
theorem epigraphSlice_union_reflectedGapSet_sdiff_frontier_union_exteriorHalfSet (hn : 1 ≤ n)
    {φ : ℝ^[n - 1] → ℝ} (hφ : Continuous φ) (lam : ℝ) :
    epigraphSlice hn φ lam ∪
        ((reflectedGapSet hn φ lam ∩ lowerHalfSpace hn lam) \ frontier (epigraphSet hn φ)) ∪
        exteriorHalfSet hn φ lam =
      lowerHalfSpace hn lam \ (frontier (epigraphSet hn φ) ∩ lowerHalfSpace hn lam) := by
  rw [frontier_epigraphSet_of_continuous hn hφ]
  ext x
  simp only [mem_union, Set.mem_sdiff, mem_epigraphSlice_iff, mem_inter_iff,
    mem_reflectedGapSet_iff, mem_reflectedEpigraph_iff_lt, mem_epigraphSet_iff,
    mem_lowerHalfSpace_iff, mem_exteriorHalfSet_iff, mem_ofPred_eq]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, hne⟩) | ⟨h1, h2⟩)
    · exact ⟨h2, fun ⟨heq, _⟩ ↦ h1.ne heq⟩
    · exact ⟨h3, fun ⟨heq, _⟩ ↦ hne heq⟩
    · exact ⟨h1, fun ⟨heq, _⟩ ↦ h2 (by linarith)⟩
  · rintro ⟨hsig, hne⟩
    have hnot : φ (initCoords hn x) ≠ lastCoord hn x := fun heq ↦ hne ⟨heq, hsig⟩
    rcases lt_trichotomy (φ (initCoords hn x)) (lastCoord hn x) with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hlt, hsig⟩)
    · exact absurd heq hnot
    · by_cases href : φ (initCoords hn x) < 2 * lam - lastCoord hn x
      · exact Or.inl (Or.inr ⟨⟨⟨href, not_lt_of_gt hgt⟩, hsig⟩, hnot⟩)
      · exact Or.inr ⟨hsig, href⟩

/-- Part (iii): for every $\lambda > \inf \varphi$, $A_\lambda \cap \Sigma_\lambda$ has nonempty
interior (contains an open ball of positive radius). -/
theorem exists_ball_subset_reflectedGapSet_inter_lowerHalfSpace (hn : 1 ≤ n)
    {φ : ℝ^[n - 1] → ℝ} (hφ : IsLipschitzCoerciveEpigraph φ) {lam : ℝ}
    (hlam : epigraphInf φ < lam) :
    ∃ x₀ : ℝ^[n], ∃ r > 0,
      Metric.ball x₀ r ⊆ reflectedGapSet hn φ lam ∩ lowerHalfSpace hn lam := by
  obtain ⟨x₀', hx₀'⟩ := hφ.exists_eq_epigraphInf
  let δ : ℝ := (lam - epigraphInf φ) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hlam)
  let x₀ : ℝ^[n] := snocCoord hn x₀' (epigraphInf φ - δ)
  let U : Set ℝ^[n] :=
    {x | lastCoord hn x < φ (initCoords hn x) ∧ φ (initCoords hn x) < 2 * lam - lastCoord hn x}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_lastCoord hn) (hφ.continuous.comp (continuous_initCoords hn))).inter
      (isOpen_lt (hφ.continuous.comp (continuous_initCoords hn))
        (continuous_const.sub (continuous_lastCoord hn)))
  have hx₀_U : x₀ ∈ U := by
    simp only [U, x₀, mem_ofPred_eq, initCoords_snocCoord, lastCoord_snocCoord, hx₀']
    constructor <;> linarith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀_U
  refine ⟨x₀, r, hr_pos, hr_sub.trans ?_⟩
  rw [reflectedGapSet_inter_lowerHalfSpace]
  intro x hx
  exact ⟨hx.1.le, hx.2⟩

/-- Part (iv): for any $r > 0$, there exists $R_1$ such that $\overline{B_r(R e_n)} \subseteq
\Omega_\varphi$ for all $R \ge R_1$. -/
theorem exists_closedBall_subset_epigraphSet (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {r : ℝ} (hr : 0 < r) :
    ∃ R₁ : ℝ, ∀ R ≥ R₁, Metric.closedBall (R • lastUnitVec hn) r ⊆ epigraphSet hn φ := by
  obtain ⟨⟨K, hK⟩, _⟩ := hφ
  refine ⟨φ 0 + (K : ℝ) * r + 2 * r, fun R hR x hx ↦ ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hx
  have hinit_norm : ‖initCoords hn x‖ ≤ r := by
    calc ‖initCoords hn x‖
      = ‖initCoords hn (x - R • lastUnitVec hn)‖ := by simp
      _ ≤ ‖x - R • lastUnitVec hn‖ := norm_initCoords_le hn _
      _ ≤ r := hx
  have hphi_le : φ (initCoords hn x) ≤ φ 0 + (K : ℝ) * r := by
    have hdist : dist (φ (initCoords hn x)) (φ 0) ≤ (K : ℝ) * dist (initCoords hn x) 0 :=
      hK.dist_le_mul (initCoords hn x) 0
    rw [Real.dist_eq, dist_zero_right] at hdist
    have hmul : (K : ℝ) * ‖initCoords hn x‖ ≤ (K : ℝ) * r :=
      mul_le_mul_of_nonneg_left hinit_norm K.coe_nonneg
    linarith [(abs_le.mp hdist).2]
  have hlast_ge : R - r ≤ lastCoord hn x := by
    have habs : |lastCoord hn x - R| ≤ r := by
      calc |lastCoord hn x - R|
        = |lastCoord hn (x - R • lastUnitVec hn)| := by simp
        _ ≤ ‖x - R • lastUnitVec hn‖ := abs_lastCoord_le hn _
        _ ≤ r := hx
    linarith [(abs_le.mp habs).1]
  rw [mem_epigraphSet_iff]
  linarith

/-- Part (iv): for any $r > 0$, there exists $R_1$ such that $B_r(R e_n) \subseteq \Omega_\varphi$
for all $R \ge R_1$. -/
theorem exists_ball_subset_epigraphSet (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {r : ℝ} (hr : 0 < r) :
    ∃ R₁ : ℝ, ∀ R ≥ R₁, Metric.ball (R • lastUnitVec hn) r ⊆ epigraphSet hn φ := by
  obtain ⟨R₁, hR₁⟩ := exists_closedBall_subset_epigraphSet hn hφ hr
  exact ⟨R₁, fun R hR ↦ Metric.ball_subset_closedBall.trans (hR₁ R hR)⟩

end EpigraphGeometry

/-! ### Concrete intended-domain witness -/

section Witness

local notation "ℝ^[" m "]" => EuclideanSpace ℝ (Fin m)

/-- The Euclidean norm $\varphi(x') = \|x'\|$ on $\mathbb{R}^{n-1}$ defines a Lipschitz coercive
epigraph for every $n \in \mathbb{N}$ (in particular every $n \ge 1$). -/
theorem isLipschitzCoerciveEpigraph_norm (n : ℕ) :
    IsLipschitzCoerciveEpigraph (n := n) (fun x' : ℝ^[n - 1] ↦ ‖x'‖) := by
  refine ⟨⟨1, LipschitzWith.of_dist_le_mul fun x' y' ↦ ?_⟩, Filter.tendsto_comap⟩
  simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x' y'

/-- The cone epigraph function $\varphi(x') = \|x'\|$ has infimum $0$. -/
theorem epigraphInf_norm (n : ℕ) :
    epigraphInf (n := n) (fun x' : ℝ^[n - 1] ↦ ‖x'‖) = 0 := by
  apply le_antisymm
  · exact csInf_le (isLipschitzCoerciveEpigraph_norm n).bddBelow_range ⟨0, norm_zero⟩
  · exact le_csInf (Set.range_nonempty _) fun _ ⟨x', hx'⟩ ↦ hx' ▸ norm_nonneg x'

/-- Joint intended-domain witness for all $n \ge 1$ (including $n = 1$): on the cone epigraph
$\varphi(x') = \|x'\|$, the infimum is $0$, $e_n \in H_2$, and $-e_n \in A_2 \cap \Sigma_2$. -/
private theorem coneEpigraph_witness {n : ℕ} (hn : 1 ≤ n) :
    let φ : ℝ^[n - 1] → ℝ := fun x' ↦ ‖x'‖
    IsLipschitzCoerciveEpigraph φ ∧
      epigraphInf φ = 0 ∧
      lastUnitVec hn ∈ epigraphSlice hn φ 2 ∧
      (-lastUnitVec hn) ∈ reflectedGapSet hn φ 2 ∩ lowerHalfSpace hn 2 := by
  refine ⟨isLipschitzCoerciveEpigraph_norm n, epigraphInf_norm n, ?_, ?_⟩
  · simp [mem_epigraphSlice_iff]
  · simp [reflectedGapSet_inter_lowerHalfSpace]
    norm_num

/-- Base-case ($n = 1$) verification of volume-preserving coordinate splitting and the concrete
cone epigraph witness. -/
private theorem epigraph_dim_one_witness :
    MeasurePreserving (lastSplitMeasurableEquiv (n := 1) (le_refl 1)) volume
        (volume.prod volume) ∧
      IsLipschitzCoerciveEpigraph (n := 1) (fun x' : ℝ^[0] ↦ ‖x'‖) ∧
      lastUnitVec (n := 1) (le_refl 1) ∈ epigraphSlice (n := 1) (le_refl 1) (fun x' ↦ ‖x'‖) 2 :=
  ⟨measurePreserving_lastSplitMeasurableEquiv (le_refl 1),
    isLipschitzCoerciveEpigraph_norm 1,
    (coneEpigraph_witness (le_refl 1)).2.2.1⟩

end Witness

end PaperLib.PDE
