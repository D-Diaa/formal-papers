module

public import PaperLib.Probability.ParabolicSPDE.GaussianTestSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Floor

/-!
# Clamped Lattice Random Walk and Initial Measure Discretization

This module defines the finite spatial box lattice `Lat d n` approximating $\mathbb{R}^d$, the
clamped lazy random walk transition `rwStep` and its adjoint `rwOp`, and the nearest-grid initial
measure discretization `initWeights`.

## Main results

* `Lat`, `gridPt`, `rwOp`, `rwStep`: clamped lazy random walk with mesh $\varepsilon_n = 1/(n+1)$,
  time step $\delta_n = 1 / K_n$, exact duality `sum_rwStep_mul`, and exact mass conservation
  `sum_rwStep`.
* `rwOp_sub_laplacian_tendsto_zero`: uniform-in-space convergence of $(P^{\mathrm{rw}}_n f - f) /
  \delta_n$ to $\Delta f$ for every `c : TestFnCode d`.
* `rwOp_radialCutoff_sub_le`: uniform-in-$n$ radial barrier drift bound using norm-shrinking
  clamping.
* `snapToGrid`, `initWeights`, `tendsto_sum_initWeights_mul`, and
  `initWeights_radialCutoff_uniform_decay`: mass-preserving initial discretization with weak
  convergence on all bounded continuous functions and uniform-in-$n$ radial tail decay.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian TauCeti
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Spatial Lattice, Time Step, and Clamped Lazy Random Walk -/

section LatticeRW

/-- Spatial half-box grid radius `(n + 1) ^ 2` at discretization level `n`. -/
def latRadius (n : ℕ) : ℕ := (n + 1) ^ 2

/-- Spatial mesh size `1 / (n + 1)` at discretization level `n`. -/
noncomputable def latMesh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Finite spatial lattice `Fin d → Fin (2 * latRadius n + 1)` at level `n`. -/
abbrev Lat (d n : ℕ) := Fin d → Fin (2 * latRadius n + 1)

/-- One-dimensional grid coordinate in `[-(n + 1), n + 1]` with spacing `latMesh n`. -/
noncomputable def gridCoord (n : ℕ) (k : Fin (2 * latRadius n + 1)) : ℝ :=
  ((k.1 : ℝ) - (latRadius n : ℝ)) * latMesh n

/-- Spatial embedding of lattice site `z : Lat d n` into `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gridPt (d n : ℕ) (z : Lat d n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ gridCoord n (z i)

/-- Clamped upward neighbor index on `Fin (2 * latRadius n + 1)`. -/
def clampInc {n : ℕ} (k : Fin (2 * latRadius n + 1)) : Fin (2 * latRadius n + 1) :=
  if h : k.1 + 1 < 2 * latRadius n + 1 then ⟨k.1 + 1, h⟩ else k

/-- Clamped downward neighbor index on `Fin (2 * latRadius n + 1)`. -/
def clampDec {n : ℕ} (k : Fin (2 * latRadius n + 1)) : Fin (2 * latRadius n + 1) :=
  if h : 0 < k.1 then ⟨k.1 - 1, by omega⟩ else k

/-- Positive-direction clamped lattice neighbor along coordinate `i`. -/
def nbrPlus {d n : ℕ} (z : Lat d n) (i : Fin d) : Lat d n :=
  Function.update z i (clampInc (z i))

/-- Negative-direction clamped lattice neighbor along coordinate `i`. -/
def nbrMinus {d n : ℕ} (z : Lat d n) (i : Fin d) : Lat d n :=
  Function.update z i (clampDec (z i))

/-- Number of time steps per unit time at discretization level `n`. -/
noncomputable def stepCount (d n : ℕ) (C_g : ℝ) : ℕ :=
  4 * (2 * d + 1) * (Nat.ceil (max C_g 0) + 1) * (n + 1) ^ 2 + 1

/-- Time step `δ_n = 1 / stepCount d n C_g`. -/
noncomputable def timeStep (d n : ℕ) (C_g : ℝ) : ℝ :=
  1 / (stepCount d n C_g : ℝ)

/-- Per-direction lazy random walk jump probability `p_n = δ_n / ε_n ^ 2`. -/
noncomputable def jumpProb (d n : ℕ) (C_g : ℝ) : ℝ :=
  timeStep d n C_g / (latMesh n) ^ 2

lemma latMesh_pos (n : ℕ) : 0 < latMesh n := by
  unfold latMesh; positivity

lemma latMesh_le_one (n : ℕ) : latMesh n ≤ 1 := by
  unfold latMesh
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma stepCount_pos (d n : ℕ) (C_g : ℝ) : 0 < stepCount d n C_g := by
  unfold stepCount; omega

lemma timeStep_pos (d n : ℕ) (C_g : ℝ) : 0 < timeStep d n C_g := by
  unfold timeStep
  exact one_div_pos.mpr (Nat.cast_pos.mpr (stepCount_pos d n C_g))

lemma timeStep_le_one (d n : ℕ) (C_g : ℝ) : timeStep d n C_g ≤ 1 := by
  unfold timeStep
  rw [div_le_one (Nat.cast_pos.mpr (stepCount_pos d n C_g))]
  exact_mod_cast stepCount_pos d n C_g

lemma stepCount_mul_timeStep (d n : ℕ) (C_g : ℝ) :
    (stepCount d n C_g : ℝ) * timeStep d n C_g = 1 := by
  unfold timeStep
  have hpos : (stepCount d n C_g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (stepCount_pos d n C_g).ne'
  field_simp [hpos]

lemma jumpProb_pos (d n : ℕ) (C_g : ℝ) : 0 < jumpProb d n C_g :=
  div_pos (timeStep_pos d n C_g) (sq_pos_of_pos (latMesh_pos n))

lemma jumpProb_eq (d n : ℕ) (C_g : ℝ) :
    jumpProb d n C_g = ((n : ℝ) + 1) ^ 2 / (stepCount d n C_g : ℝ) := by
  unfold jumpProb timeStep latMesh
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn]

lemma two_mul_d_mul_jumpProb_le (d n : ℕ) (C_g : ℝ) :
    2 * (d : ℝ) * jumpProb d n C_g ≤ 1 / 4 := by
  rw [jumpProb_eq, mul_div_assoc',
    div_le_div_iff₀ (Nat.cast_pos.mpr (stepCount_pos d n C_g)) (by norm_num)]
  have hceil : (1 : ℝ) ≤ (Nat.ceil (max C_g 0) : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (max C_g 0))]
  have hsc :
      4 * (2 * (d : ℝ) + 1) * ((Nat.ceil (max C_g 0) : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 + 1 =
      (stepCount d n C_g : ℝ) := by
    unfold stepCount; push_cast; ring
  rw [← hsc]
  have h1 : 4 * (2 * (d : ℝ)) * ((n : ℝ) + 1) ^ 2 ≤
      4 * (2 * (d : ℝ) + 1) * ((Nat.ceil (max C_g 0) : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 := by
    have h2d : 2 * (d : ℝ) ≤ (2 * (d : ℝ) + 1) * ((Nat.ceil (max C_g 0) : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    nlinarith [sq_nonneg ((n : ℝ) + 1)]
  linarith

lemma stayProb_nonneg (d n : ℕ) (C_g : ℝ) :
    0 ≤ 1 - 2 * (d : ℝ) * jumpProb d n C_g := by
  linarith [two_mul_d_mul_jumpProb_le d n C_g]

lemma timeStep_mul_Cg_mul_le (d n : ℕ) (C_g : ℝ) :
    timeStep d n C_g * ((n : ℝ) + 1) * C_g ≤ 1 / 4 := by
  unfold timeStep
  rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div,
    div_le_div_iff₀ (Nat.cast_pos.mpr (stepCount_pos d n C_g)) (by norm_num)]
  have hsc :
      4 * (2 * (d : ℝ) + 1) * ((Nat.ceil (max C_g 0) : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 + 1 =
      (stepCount d n C_g : ℝ) := by
    unfold stepCount; push_cast; ring
  rw [← hsc]
  have hceil : C_g ≤ (Nat.ceil (max C_g 0) : ℝ) + 1 := by
    have h1 : C_g ≤ max C_g 0 := le_max_left _ _
    have h2 : max C_g 0 ≤ (Nat.ceil (max C_g 0) : ℝ) := Nat.le_ceil _
    linarith
  have hd1 : (1 : ℝ) ≤ 2 * (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn2 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hmul : C_g * ((n : ℝ) + 1) ≤
      (2 * (d : ℝ) + 1) * ((Nat.ceil (max C_g 0) : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 := by
    calc C_g * ((n : ℝ) + 1)
        ≤ ((Nat.ceil (max C_g 0) : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 :=
          mul_le_mul hceil hn2 (by positivity) (by positivity)
      _ ≤ (2 * (d : ℝ) + 1) * (((Nat.ceil (max C_g 0) : ℝ) + 1) * ((n : ℝ) + 1) ^ 2) :=
          le_mul_of_one_le_left (by positivity) hd1
      _ = _ := by ring
  nlinarith

lemma tendsto_timeStep_zero (d : ℕ) (C_g : ℝ) :
    Tendsto (fun n ↦ timeStep d n C_g) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ (timeStep_pos d n C_g).le) (fun n ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  unfold timeStep
  gcongr
  have h1 : n + 1 ≤ stepCount d n C_g := by
    unfold stepCount
    have hc : 1 ≤ 4 * (2 * d + 1) * (Nat.ceil (max C_g 0) + 1) :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) (Nat.succ_pos _)
    nlinarith
  exact_mod_cast h1

lemma tendsto_latMesh_zero : Tendsto latMesh atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma abs_gridCoord_le (n : ℕ) (k : Fin (2 * latRadius n + 1)) :
    |gridCoord n k| ≤ (n : ℝ) + 1 := by
  have hk_nat : k.1 ≤ 2 * latRadius n := by omega
  unfold latRadius at hk_nat
  have hk : (k.1 : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ 2 := by exact_mod_cast hk_nat
  have hrad : (latRadius n : ℝ) = ((n : ℝ) + 1) ^ 2 := by unfold latRadius; push_cast; ring
  unfold gridCoord latMesh
  rw [hrad]
  have h1 : |(k.1 : ℝ) - ((n : ℝ) + 1) ^ 2| ≤ ((n : ℝ) + 1) ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.1]
  rw [abs_mul, abs_of_pos (one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc |(k.1 : ℝ) - ((n : ℝ) + 1) ^ 2| * (1 / ((n : ℝ) + 1))
      ≤ ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1)) := by gcongr
    _ = (n : ℝ) + 1 := by field_simp [hn.ne']

lemma gridCoord_clampInc_of_lt {n : ℕ} {k : Fin (2 * latRadius n + 1)}
    (hk : k.1 < 2 * latRadius n) :
    gridCoord n (clampInc k) = gridCoord n k + latMesh n := by
  have hlt : k.1 + 1 < 2 * latRadius n + 1 := by omega
  unfold clampInc gridCoord
  simp only [hlt, ↓reduceDIte]
  push_cast; ring

lemma gridCoord_clampDec_of_pos {n : ℕ} {k : Fin (2 * latRadius n + 1)}
    (hk : 0 < k.1) :
    gridCoord n (clampDec k) = gridCoord n k - latMesh n := by
  unfold clampDec gridCoord
  simp only [hk, ↓reduceDIte]
  have hcast : ((k.1 - 1 : ℕ) : ℝ) = (k.1 : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hk)]; simp
  rw [hcast]; ring

lemma gridCoord_zero (n : ℕ) :
    gridCoord n ⟨0, by omega⟩ = -((n : ℝ) + 1) := by
  unfold gridCoord latRadius latMesh
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp [hn]; ring

lemma gridCoord_max (n : ℕ) :
    gridCoord n ⟨2 * latRadius n, by omega⟩ = (n : ℝ) + 1 := by
  unfold gridCoord latRadius latMesh
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp [hn]; ring

lemma abs_gridCoord_clampInc_le (n : ℕ) (k : Fin (2 * latRadius n + 1)) :
    |gridCoord n (clampInc k)| ≤ |gridCoord n k + latMesh n| := by
  by_cases hk : k.1 < 2 * latRadius n
  · rw [gridCoord_clampInc_of_lt hk]
  · have hval : k.1 = 2 * latRadius n := by have := k.2; omega
    have hk_eq : k = ⟨2 * latRadius n, by omega⟩ := Fin.ext hval
    have hnot : ¬ (2 * latRadius n + 1 < 2 * latRadius n + 1) := lt_irrefl _
    rw [hk_eq]
    unfold clampInc
    simp only [hnot, ↓reduceDIte, gridCoord_max]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
      abs_of_pos (add_pos (by positivity) (latMesh_pos n))]
    linarith [latMesh_pos n]

lemma abs_gridCoord_clampDec_le (n : ℕ) (k : Fin (2 * latRadius n + 1)) :
    |gridCoord n (clampDec k)| ≤ |gridCoord n k - latMesh n| := by
  by_cases hk : 0 < k.1
  · rw [gridCoord_clampDec_of_pos hk]
  · have hval : k.1 = 0 := by omega
    have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hval
    have hnot : ¬ (0 < 0) := lt_irrefl _
    rw [hk_eq]
    unfold clampDec
    simp only [hnot, ↓reduceDIte, gridCoord_zero]
    rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hneg : -((n : ℝ) + 1) - latMesh n < 0 := by
      linarith [latMesh_pos n, Nat.cast_nonneg (α := ℝ) n]
    rw [abs_of_neg hneg]
    linarith [latMesh_pos n]

lemma gridPt_nbrPlus_of_lt {d n : ℕ} (z : Lat d n) (i : Fin d)
    (hi : (z i).1 < 2 * latRadius n) :
    gridPt d n (nbrPlus z i) =
      gridPt d n z + latMesh n • EuclideanSpace.basisFun (Fin d) ℝ i := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [gridPt, nbrPlus, gridCoord_clampInc_of_lt hi, EuclideanSpace.basisFun_apply]
  · simp [gridPt, nbrPlus, EuclideanSpace.basisFun_apply, hji]

lemma gridPt_nbrMinus_of_pos {d n : ℕ} (z : Lat d n) (i : Fin d)
    (hi : 0 < (z i).1) :
    gridPt d n (nbrMinus z i) =
      gridPt d n z - latMesh n • EuclideanSpace.basisFun (Fin d) ℝ i := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [gridPt, nbrMinus, gridCoord_clampDec_of_pos hi, EuclideanSpace.basisFun_apply]
  · simp [gridPt, nbrMinus, EuclideanSpace.basisFun_apply, hji]

lemma norm_gridPt_nbrPlus_sub_le {d n : ℕ} (z : Lat d n) (i : Fin d) :
    ‖gridPt d n (nbrPlus z i) - gridPt d n z‖ ≤ latMesh n := by
  by_cases hi : (z i).1 < 2 * latRadius n
  · rw [gridPt_nbrPlus_of_lt z i hi, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (latMesh_pos n), (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i, mul_one]
  · have hnot : ¬ ((z i).1 + 1 < 2 * latRadius n + 1) := by omega
    have hclamp : clampInc (z i) = z i := by
      unfold clampInc; simp [hnot]
    have hsame : nbrPlus z i = z := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [nbrPlus, hclamp]
      · simp [nbrPlus, hji]
    rw [hsame, sub_self, norm_zero]
    exact (latMesh_pos n).le

lemma norm_gridPt_nbrMinus_sub_le {d n : ℕ} (z : Lat d n) (i : Fin d) :
    ‖gridPt d n (nbrMinus z i) - gridPt d n z‖ ≤ latMesh n := by
  by_cases hi : 0 < (z i).1
  · rw [gridPt_nbrMinus_of_pos z i hi, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (latMesh_pos n), (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i, mul_one]
  · have hclamp : clampDec (z i) = z i := by
      unfold clampDec; simp [hi]
    have hsame : nbrMinus z i = z := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [nbrMinus, hclamp]
      · simp [nbrMinus, hji]
    rw [hsame, sub_self, norm_zero]
    exact (latMesh_pos n).le

lemma norm_gridPt_nbrPlus_le {d n : ℕ} (z : Lat d n) (i : Fin d) :
    ‖gridPt d n (nbrPlus z i)‖ ≤
      ‖gridPt d n z + latMesh n • EuclideanSpace.basisFun (Fin d) ℝ i‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp only [gridPt, nbrPlus, Function.update_self, PiLp.toLp_apply, PiLp.add_apply,
      PiLp.smul_apply, EuclideanSpace.basisFun_apply, Real.norm_eq_abs]
    have h1 : (EuclideanSpace.single j (1 : ℝ)).ofLp j = 1 := by simp
    rw [h1, smul_eq_mul, mul_one]
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (abs_gridCoord_clampInc_le n (z j))
  · simp [gridPt, nbrPlus, EuclideanSpace.basisFun_apply, hji]

lemma norm_gridPt_nbrMinus_le {d n : ℕ} (z : Lat d n) (i : Fin d) :
    ‖gridPt d n (nbrMinus z i)‖ ≤
      ‖gridPt d n z - latMesh n • EuclideanSpace.basisFun (Fin d) ℝ i‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp only [gridPt, nbrMinus, Function.update_self, PiLp.toLp_apply, PiLp.sub_apply,
      PiLp.smul_apply, EuclideanSpace.basisFun_apply, Real.norm_eq_abs]
    have h1 : (EuclideanSpace.single j (1 : ℝ)).ofLp j = 1 := by simp
    rw [h1, smul_eq_mul, mul_one]
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (abs_gridCoord_clampDec_le n (z j))
  · simp [gridPt, nbrMinus, EuclideanSpace.basisFun_apply, hji]

/-- Adjoint one-step lazy random-walk operator acting on test functions `f : ℝ^d → ℝ`. -/
noncomputable def rwOp (d n : ℕ) (C_g : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : Lat d n) : ℝ :=
  (1 - 2 * (d : ℝ) * jumpProb d n C_g) * f (gridPt d n z) +
    jumpProb d n C_g * ∑ i : Fin d,
      (f (gridPt d n (nbrPlus z i)) + f (gridPt d n (nbrMinus z i)))

/-- Forward one-step clamped lazy random-walk transition acting on lattice weight vectors. -/
noncomputable def rwStep (d n : ℕ) (C_g : ℝ) (y : Lat d n → ℝ) (z : Lat d n) : ℝ :=
  (1 - 2 * (d : ℝ) * jumpProb d n C_g) * y z +
    jumpProb d n C_g * ∑ i : Fin d,
      ((∑ w : Lat d n, if nbrPlus w i = z then y w else 0) +
        (∑ w : Lat d n, if nbrMinus w i = z then y w else 0))

@[simp]
lemma rwOp_const (d n : ℕ) (C_g c : ℝ) (z : Lat d n) :
    rwOp d n C_g (fun _ ↦ c) z = c := by
  unfold rwOp
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma rwStep_def (d n : ℕ) (C_g : ℝ) (y : Lat d n → ℝ) (z : Lat d n) :
    rwStep d n C_g y z =
      (1 - 2 * (d : ℝ) * jumpProb d n C_g) * y z +
        jumpProb d n C_g * ∑ i : Fin d,
          ((∑ w : Lat d n, if nbrPlus w i = z then y w else 0) +
            (∑ w : Lat d n, if nbrMinus w i = z then y w else 0)) :=
  rfl

lemma rwOp_nonneg {d n : ℕ} {C_g : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (z : Lat d n) :
    0 ≤ rwOp d n C_g f z := by
  unfold rwOp
  exact add_nonneg (mul_nonneg (stayProb_nonneg d n C_g) (hf _))
    (mul_nonneg (jumpProb_pos d n C_g).le
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (hf _) (hf _)))

lemma rwOp_le_one {d n : ℕ} {C_g : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, f x ≤ 1) (z : Lat d n) :
    rwOp d n C_g f z ≤ 1 := by
  calc rwOp d n C_g f z
      ≤ (1 - 2 * (d : ℝ) * jumpProb d n C_g) * 1 +
          jumpProb d n C_g * ∑ _i : Fin d, ((1 : ℝ) + 1) := by
        unfold rwOp
        exact add_le_add (mul_le_mul_of_nonneg_left (hf _) (stayProb_nonneg d n C_g))
          (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun _ _ ↦ add_le_add (hf _) (hf _)) (jumpProb_pos d n C_g).le)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma rwStep_nonneg {d n : ℕ} {C_g : ℝ} {y : Lat d n → ℝ}
    (hy : ∀ z, 0 ≤ y z) (z : Lat d n) :
    0 ≤ rwStep d n C_g y z := by
  unfold rwStep
  refine add_nonneg (mul_nonneg (stayProb_nonneg d n C_g) (hy z))
    (mul_nonneg (jumpProb_pos d n C_g).le (Finset.sum_nonneg fun i _ ↦
      add_nonneg (Finset.sum_nonneg fun w _ ↦ by split_ifs <;> [exact hy w; exact le_rfl])
        (Finset.sum_nonneg fun w _ ↦ by split_ifs <;> [exact hy w; exact le_rfl])))

/-- Exact duality between forward `rwStep` and backward `rwOp`. -/
theorem sum_rwStep_mul (d n : ℕ) (C_g : ℝ) (y : Lat d n → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ z : Lat d n, rwStep d n C_g y z * f (gridPt d n z) =
      ∑ w : Lat d n, y w * rwOp d n C_g f w := by
  have hdir : ∀ (nbr : Lat d n → Fin d → Lat d n),
      ∑ z : Lat d n, jumpProb d n C_g *
          (∑ i : Fin d, ∑ w : Lat d n, if nbr w i = z then y w else 0) * f (gridPt d n z) =
        ∑ w : Lat d n, y w * (jumpProb d n C_g * ∑ i : Fin d, f (gridPt d n (nbr w i))) := by
    intro nbr
    calc ∑ z : Lat d n, jumpProb d n C_g *
            (∑ i : Fin d, ∑ w : Lat d n, if nbr w i = z then y w else 0) * f (gridPt d n z)
        = ∑ z : Lat d n, ∑ i : Fin d, ∑ w : Lat d n,
            jumpProb d n C_g * ((if nbr w i = z then y w else 0) * f (gridPt d n z)) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
      _ = ∑ w : Lat d n, ∑ i : Fin d, ∑ z : Lat d n,
            jumpProb d n C_g * ((if nbr w i = z then y w else 0) * f (gridPt d n z)) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ w : Lat d n, y w * (jumpProb d n C_g * ∑ i : Fin d, f (gridPt d n (nbr w i))) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  unfold rwStep rwOp
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun z _ ↦ by ring
  · rw [hdir nbrPlus, hdir nbrMinus]

@[simp]
lemma sum_rwStep (d n : ℕ) (C_g : ℝ) (y : Lat d n → ℝ) :
    ∑ z : Lat d n, rwStep d n C_g y z = ∑ w : Lat d n, y w := by
  simpa only [mul_one, rwOp_const] using sum_rwStep_mul d n C_g y (fun _ ↦ 1)

lemma abs_rwOp_le {d n : ℕ} {C_g M : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, |f x| ≤ M) (z : Lat d n) :
    |rwOp d n C_g f z| ≤ M := by
  unfold rwOp
  calc |(1 - 2 * (d : ℝ) * jumpProb d n C_g) * f (gridPt d n z) +
          jumpProb d n C_g * ∑ i : Fin d,
            (f (gridPt d n (nbrPlus z i)) + f (gridPt d n (nbrMinus z i)))|
      ≤ |(1 - 2 * (d : ℝ) * jumpProb d n C_g) * f (gridPt d n z)| +
          |jumpProb d n C_g * ∑ i : Fin d,
            (f (gridPt d n (nbrPlus z i)) + f (gridPt d n (nbrMinus z i)))| := abs_add_le _ _
    _ = (1 - 2 * (d : ℝ) * jumpProb d n C_g) * |f (gridPt d n z)| +
          jumpProb d n C_g * |∑ i : Fin d,
            (f (gridPt d n (nbrPlus z i)) + f (gridPt d n (nbrMinus z i)))| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (stayProb_nonneg d n C_g),
          abs_of_pos (jumpProb_pos d n C_g)]
    _ ≤ (1 - 2 * (d : ℝ) * jumpProb d n C_g) * M +
          jumpProb d n C_g * ∑ _i : Fin d, (M + M) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hf _) (stayProb_nonneg d n C_g))
          (mul_le_mul_of_nonneg_left ?_ (jumpProb_pos d n C_g).le)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          (abs_add_le _ _).trans (add_le_add (hf _) (hf _)))
    _ = M := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma rwOp_sub_self_eq (d n : ℕ) (C_g : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : Lat d n) :
    rwOp d n C_g f z - f (gridPt d n z) =
      jumpProb d n C_g * ∑ i : Fin d,
        (f (gridPt d n (nbrPlus z i)) + f (gridPt d n (nbrMinus z i)) -
          2 * f (gridPt d n z)) := by
  unfold rwOp
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

lemma abs_rwOp_sub_self_le_of_lip {d n : ℕ} {C_g L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) (z : Lat d n) :
    |rwOp d n C_g f z - f (gridPt d n z)| ≤ L * latMesh n := by
  rw [rwOp_sub_self_eq, abs_mul, abs_of_pos (jumpProb_pos d n C_g)]
  have hsum : |∑ i : Fin d, (f (gridPt d n (nbrPlus z i)) + f (gridPt d n (nbrMinus z i)) -
      2 * f (gridPt d n z))| ≤ 2 * (d : ℝ) * (L * latMesh n) := by
    calc |∑ i : Fin d, _|
        ≤ ∑ i : Fin d, |f (gridPt d n (nbrPlus z i)) + f (gridPt d n (nbrMinus z i)) -
            2 * f (gridPt d n z)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (2 * (L * latMesh n)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsplit : f (gridPt d n (nbrPlus z i)) + f (gridPt d n (nbrMinus z i)) -
              2 * f (gridPt d n z) =
              (f (gridPt d n (nbrPlus z i)) - f (gridPt d n z)) +
                (f (gridPt d n (nbrMinus z i)) - f (gridPt d n z)) := by ring
          rw [hsplit]
          have h1 := (hf _ _).trans
            (mul_le_mul_of_nonneg_left (norm_gridPt_nbrPlus_sub_le z i) hL)
          have h2 := (hf _ _).trans
            (mul_le_mul_of_nonneg_left (norm_gridPt_nbrMinus_sub_le z i) hL)
          linarith [abs_add_le (f (gridPt d n (nbrPlus z i)) - f (gridPt d n z))
            (f (gridPt d n (nbrMinus z i)) - f (gridPt d n z))]
      _ = 2 * (d : ℝ) * (L * latMesh n) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc jumpProb d n C_g * |∑ i : Fin d, _|
      ≤ jumpProb d n C_g * (2 * (d : ℝ) * (L * latMesh n)) :=
        mul_le_mul_of_nonneg_left hsum (jumpProb_pos d n C_g).le
    _ = (2 * (d : ℝ) * jumpProb d n C_g) * (L * latMesh n) := by ring
    _ ≤ (1 / 4) * (L * latMesh n) :=
        mul_le_mul_of_nonneg_right (two_mul_d_mul_jumpProb_le d n C_g)
          (mul_nonneg hL (latMesh_pos n).le)
    _ ≤ L * latMesh n := by nlinarith [mul_nonneg hL (latMesh_pos n).le]

/-- Uniform-in-space convergence of the clamped lazy random walk generator `(rwOp f - f) / δ_n`
to the Euclidean Laplacian `Δ f` for every `c : TestFnCode d`. -/
theorem rwOp_sub_laplacian_tendsto_zero {d : ℕ} (C_g : ℝ) (c : TestFnCode d) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ z : Lat d n,
      |(rwOp d n C_g (testFnEval c) z - testFnEval c (gridPt d n z)) / timeStep d n C_g -
        Δ (testFnEval c) (gridPt d n z)| ≤ ε := by
  intro ε hε
  obtain ⟨C₃, hC₃, hbd₃⟩ := exists_norm_iteratedFDeriv_three_le_testFnEval c
  let ε' : ℝ := ε / (2 * (d : ℝ) + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨N₁, hN₁⟩ := boundary_decay_testFnEval c ε' hε'
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (d : ℝ) * C₃ / ε)
  refine ⟨max 1 (max N₁ N₂), fun n hn z ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnN₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnN₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hdiv : (rwOp d n C_g (testFnEval c) z - testFnEval c (gridPt d n z)) / timeStep d n C_g =
      ∑ i : Fin d, (testFnEval c (gridPt d n (nbrPlus z i)) +
        testFnEval c (gridPt d n (nbrMinus z i)) - 2 * testFnEval c (gridPt d n z)) /
        (latMesh n) ^ 2 := by
    rw [rwOp_sub_self_eq, jumpProb, ← Finset.sum_div]
    have ht : timeStep d n C_g ≠ 0 := (timeStep_pos d n C_g).ne'
    have hm : (latMesh n) ^ 2 ≠ 0 := (sq_pos_of_pos (latMesh_pos n)).ne'
    field_simp [ht, hm]
  rw [hdiv]
  by_cases hint : ∀ i : Fin d, 0 < (z i).1 ∧ (z i).1 < 2 * latRadius n
  · have hsum_eq : ∑ i : Fin d, (testFnEval c (gridPt d n (nbrPlus z i)) +
        testFnEval c (gridPt d n (nbrMinus z i)) - 2 * testFnEval c (gridPt d n z)) /
        (latMesh n) ^ 2 =
        ∑ i : Fin d, (testFnEval c (gridPt d n z +
          latMesh n • EuclideanSpace.basisFun (Fin d) ℝ i) +
          testFnEval c (gridPt d n z -
          latMesh n • EuclideanSpace.basisFun (Fin d) ℝ i) -
          2 * testFnEval c (gridPt d n z)) / (latMesh n) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [gridPt_nbrPlus_of_lt z i (hint i).2, gridPt_nbrMinus_of_pos z i (hint i).1]
    rw [hsum_eq]
    have hcd3 : ContDiff ℝ 3 (testFnEval c) := contDiff_testFnEval c
    have hfd := abs_secondDiff_sub_laplacian_le hcd3 hC₃ hbd₃ (gridPt d n z) (latMesh_pos n)
    refine hfd.trans ?_
    have hgt : 2 * (d : ℝ) * C₃ / ε < (n : ℝ) + 1 := by
      have : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₂
      linarith
    have hmul : 2 * (d : ℝ) * C₃ ≤ ε * ((n : ℝ) + 1) := by
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    unfold latMesh
    rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    exact hmul
  · push Not at hint
    obtain ⟨j, hj⟩ := hint
    have hj_bd : |gridCoord n (z j)| = (n : ℝ) + 1 := by
      by_cases h0 : (z j).1 = 0
      · have hzeq : z j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hzeq, gridCoord_zero, abs_neg, abs_of_pos (by positivity)]
      · have hval : (z j).1 = 2 * latRadius n := by
          have hpos : 0 < (z j).1 := Nat.pos_of_ne_zero h0
          have hge := hj hpos
          have hlt := (z j).2
          omega
        have hmax : z j = ⟨2 * latRadius n, by omega⟩ := Fin.ext hval
        rw [hmax, gridCoord_max, abs_of_pos (by positivity)]
    have hnorm_z : (n : ℝ) + 1 ≤ ‖gridPt d n z‖ := by
      rw [← hj_bd]
      have hcoord := PiLp.norm_apply_le (gridPt d n z) j
      simpa [gridPt, Real.norm_eq_abs] using hcoord
    have hstep_le : ∀ w : EuclideanSpace ℝ (Fin d),
        ‖w - gridPt d n z‖ ≤ latMesh n →
        |testFnEval c w - testFnEval c (gridPt d n z)| / (latMesh n) ^ 2 ≤ ε' := by
      intro w hw
      have hseg : ∀ u ∈ segment ℝ (gridPt d n z) w, ((n : ℝ) + 1) / 2 ≤ ‖u‖ := by
        intro u hu
        rw [segment_eq_image] at hu
        obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hu
        have hdiff : ‖(1 - t) • gridPt d n z + t • w - gridPt d n z‖ ≤ latMesh n := by
          have heq : (1 - t) • gridPt d n z + t • w - gridPt d n z =
              t • (w - gridPt d n z) := by module
          rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
          calc t * ‖w - gridPt d n z‖ ≤ 1 * latMesh n :=
                mul_le_mul ht1 hw (norm_nonneg _) zero_le_one
            _ = latMesh n := one_mul _
        have htri : ‖gridPt d n z‖ - ‖(1 - t) • gridPt d n z + t • w - gridPt d n z‖ ≤
            ‖(1 - t) • gridPt d n z + t • w‖ := by
          have := norm_sub_norm_le (gridPt d n z) ((1 - t) • gridPt d n z + t • w)
          rw [norm_sub_rev] at this
          linarith
        have hmesh_half : latMesh n ≤ ((n : ℝ) + 1) / 2 := by
          unfold latMesh
          have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
            linarith
          rw [div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
        linarith
      have hmvt : ‖testFnEval c w - testFnEval c (gridPt d n z)‖ ≤
          (ε' / ((n : ℝ) + 1)) * ‖w - gridPt d n z‖ := by
        refine Convex.norm_image_sub_le_of_norm_fderiv_le (f := testFnEval c)
          (s := segment ℝ (gridPt d n z) w)
          (fun u _ ↦ ((contDiff_testFnEval c (n := 1)).differentiable one_ne_zero u))
          (fun u hu ↦ ?_) (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
        have hdec := (hN₁ n hnN₁ u (hseg u hu)).1
        exact (le_div_iff₀' (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr hdec
      rw [Real.norm_eq_abs] at hmvt
      have hsq : (latMesh n) ^ 2 = latMesh n / ((n : ℝ) + 1) := by
        unfold latMesh; ring
      rw [div_le_iff₀ (sq_pos_of_pos (latMesh_pos n)), hsq]
      calc |testFnEval c w - testFnEval c (gridPt d n z)|
          ≤ (ε' / ((n : ℝ) + 1)) * ‖w - gridPt d n z‖ := hmvt
        _ ≤ (ε' / ((n : ℝ) + 1)) * latMesh n :=
            mul_le_mul_of_nonneg_left hw (by positivity)
        _ = ε' * (latMesh n / ((n : ℝ) + 1)) := by ring
    have hΔz : |Δ (testFnEval c) (gridPt d n z)| ≤ ε' :=
      (hN₁ n hnN₁ (gridPt d n z) (by linarith)).2
    have hsum_bd : |∑ i : Fin d, (testFnEval c (gridPt d n (nbrPlus z i)) +
        testFnEval c (gridPt d n (nbrMinus z i)) - 2 * testFnEval c (gridPt d n z)) /
        (latMesh n) ^ 2| ≤ 2 * (d : ℝ) * ε' := by
      calc |∑ i : Fin d, _|
          ≤ ∑ i : Fin d, |(testFnEval c (gridPt d n (nbrPlus z i)) +
              testFnEval c (gridPt d n (nbrMinus z i)) - 2 * testFnEval c (gridPt d n z)) /
              (latMesh n) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, (2 * ε') := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hsplit : (testFnEval c (gridPt d n (nbrPlus z i)) +
                testFnEval c (gridPt d n (nbrMinus z i)) - 2 * testFnEval c (gridPt d n z)) /
                (latMesh n) ^ 2 =
                (testFnEval c (gridPt d n (nbrPlus z i)) - testFnEval c (gridPt d n z)) /
                  (latMesh n) ^ 2 +
                (testFnEval c (gridPt d n (nbrMinus z i)) - testFnEval c (gridPt d n z)) /
                  (latMesh n) ^ 2 := by ring
            rw [hsplit]
            have h1 := hstep_le _ (norm_gridPt_nbrPlus_sub_le z i)
            have h2 := hstep_le _ (norm_gridPt_nbrMinus_sub_le z i)
            have hsq_pos : 0 < (latMesh n) ^ 2 := sq_pos_of_pos (latMesh_pos n)
            rw [← abs_of_pos hsq_pos, ← abs_div] at h1 h2
            linarith [abs_add_le
              ((testFnEval c (gridPt d n (nbrPlus z i)) - testFnEval c (gridPt d n z)) /
                (latMesh n) ^ 2)
              ((testFnEval c (gridPt d n (nbrMinus z i)) - testFnEval c (gridPt d n z)) /
                (latMesh n) ^ 2)]
        _ = 2 * (d : ℝ) * ε' := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have htotal : (2 * (d : ℝ) + 1) * ε' = ε := by
      dsimp only [ε']
      have hpos : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpos]
    linarith [abs_sub
      (∑ i : Fin d, (testFnEval c (gridPt d n (nbrPlus z i)) +
        testFnEval c (gridPt d n (nbrMinus z i)) - 2 * testFnEval c (gridPt d n z)) /
        (latMesh n) ^ 2)
      (Δ (testFnEval c) (gridPt d n z))]

/-- Uniform-in-`n` radial barrier drift bound for the clamped lazy random walk: clamping only
shrinks Euclidean norm, so
`rwOp (covRadialCutoff R) z - covRadialCutoff R (gridPt z) ≤ δ_n * C / R^2`
for all `n, C_g, R > 0, z`. -/
theorem rwOp_radialCutoff_sub_le (d : ℕ) :
    ∃ C_rad ≥ 0, ∀ (n : ℕ) (C_g : ℝ) {R : ℝ}, 0 < R → ∀ z : Lat d n,
      rwOp d n C_g (covRadialCutoff R) z - covRadialCutoff R (gridPt d n z) ≤
        timeStep d n C_g * (C_rad / R ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := exists_secondDiff_radialCutoff_bound d
  refine ⟨(d : ℝ) * C, mul_nonneg (Nat.cast_nonneg d) hC, fun n C_g R hR z ↦ ?_⟩
  rw [rwOp_sub_self_eq, jumpProb]
  have hle_sum : ∑ i : Fin d, (covRadialCutoff R (gridPt d n (nbrPlus z i)) +
        covRadialCutoff R (gridPt d n (nbrMinus z i)) - 2 * covRadialCutoff R (gridPt d n z)) ≤
      ((d : ℝ) * C / R ^ 2) * (latMesh n) ^ 2 := by
    calc ∑ i : Fin d, _
        ≤ ∑ i : Fin d, (covRadialCutoff R (gridPt d n z +
              latMesh n • EuclideanSpace.basisFun (Fin d) ℝ i) +
            covRadialCutoff R (gridPt d n z -
              latMesh n • EuclideanSpace.basisFun (Fin d) ℝ i) -
            2 * covRadialCutoff R (gridPt d n z)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hp := covRadialCutoff_mono_norm hR (norm_gridPt_nbrPlus_le z i)
          have hm := covRadialCutoff_mono_norm hR (norm_gridPt_nbrMinus_le z i)
          linarith
      _ ≤ ∑ _i : Fin d, ((C / R ^ 2) * (latMesh n) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            (le_abs_self _).trans (hbd hR (gridPt d n z) i (latMesh_pos n))
      _ = ((d : ℝ) * C / R ^ 2) * (latMesh n) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hm : latMesh n ≠ 0 := (latMesh_pos n).ne'
  calc timeStep d n C_g / (latMesh n) ^ 2 * ∑ i : Fin d, _
      ≤ timeStep d n C_g / (latMesh n) ^ 2 * (((d : ℝ) * C / R ^ 2) * (latMesh n) ^ 2) :=
        mul_le_mul_of_nonneg_left hle_sum
          (div_pos (timeStep_pos d n C_g) (sq_pos_of_pos (latMesh_pos n))).le
    _ = timeStep d n C_g * ((d : ℝ) * C / R ^ 2) := by field_simp [hm]

end LatticeRW

/-! ### 2. Initial Measure Discretization -/

section InitDiscretization

/-- Snap a real coordinate `r` to the nearest grid index in `Fin (2 * latRadius n + 1)`. -/
noncomputable def snapCoord (n : ℕ) (r : ℝ) : Fin (2 * latRadius n + 1) :=
  ⟨min (2 * latRadius n) (Int.toNat (Int.floor (r / latMesh n + (latRadius n : ℝ) + 1 / 2))),
    Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- Snap a point `x ∈ ℝ^d` to the nearest lattice site in `Lat d n`. -/
noncomputable def snapToGrid (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Lat d n :=
  fun i ↦ snapCoord n (x i)

lemma measurable_snapCoord (n : ℕ) : Measurable (snapCoord n) := by
  let toFin : ℕ → Fin (2 * latRadius n + 1) :=
    fun m ↦ ⟨min (2 * latRadius n) m, Nat.lt_succ_of_le (min_le_left _ _)⟩
  have heq : snapCoord n = toFin ∘ Int.toNat ∘ Int.floor ∘
      (fun r : ℝ ↦ r / latMesh n + (latRadius n : ℝ) + 1 / 2) := rfl
  rw [heq]
  exact (measurable_of_countable toFin).comp
    ((measurable_of_countable Int.toNat).comp
      (Int.measurable_floor.comp
        (((measurable_id.div_const (latMesh n)).add measurable_const).add measurable_const)))

lemma measurable_snapToGrid (d n : ℕ) : Measurable (snapToGrid d n) :=
  Measurable.of_eval fun i ↦
    (measurable_snapCoord n).comp (EuclideanSpace.proj i).continuous.measurable

lemma abs_gridCoord_snapCoord_sub_le {n : ℕ} {r : ℝ} (hr : |r| ≤ (n : ℝ) + 1) :
    |gridCoord n (snapCoord n r) - r| ≤ latMesh n := by
  set y : ℝ := r / latMesh n + (latRadius n : ℝ)
  have hdiv_r : r / latMesh n = r * ((n : ℝ) + 1) := by
    unfold latMesh; rw [one_div, div_inv_eq_mul]
  have hrad : (latRadius n : ℝ) = ((n : ℝ) + 1) ^ 2 := by unfold latRadius; push_cast; ring
  have hy0 : 0 ≤ y := by
    have hrm : -(latRadius n : ℝ) ≤ r / latMesh n := by
      rw [hdiv_r, hrad]
      have := (abs_le.mp hr).1
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hy2 : y ≤ (2 * latRadius n : ℕ) := by
    have hrm : r / latMesh n ≤ (latRadius n : ℝ) := by
      rw [hdiv_r, hrad]
      have := (abs_le.mp hr).2
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    push_cast; linarith
  set m : ℤ := Int.floor (y + 1 / 2)
  have hm_nonneg : 0 ≤ m := Int.floor_nonneg.mpr (by linarith)
  have hm_le : m ≤ (2 * latRadius n : ℕ) := by
    have hlt : (m : ℝ) ≤ y + 1 / 2 := Int.floor_le _
    have hlt2 : (m : ℝ) < ((2 * latRadius n : ℕ) : ℝ) + 1 := by linarith
    have hint : m < ((2 * latRadius n : ℕ) : ℤ) + 1 := by exact_mod_cast hlt2
    omega
  have hmin : min (2 * latRadius n) (Int.toNat m) = Int.toNat m :=
    min_eq_right (by omega)
  have hcast : ((Int.toNat m : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hm_nonneg
  have hsnap : gridCoord n (snapCoord n r) = ((m : ℝ) - (latRadius n : ℝ)) * latMesh n := by
    unfold gridCoord snapCoord
    dsimp only
    rw [hmin, hcast]
  rw [hsnap]
  have hdiff : ((m : ℝ) - (latRadius n : ℝ)) * latMesh n - r = ((m : ℝ) - y) * latMesh n := by
    dsimp only [y]
    have hpos := (latMesh_pos n).ne'
    field_simp [hpos]; ring
  rw [hdiff, abs_mul, abs_of_pos (latMesh_pos n)]
  have hfl1 : (m : ℝ) ≤ y + 1 / 2 := Int.floor_le _
  have hfl2 : y + 1 / 2 - 1 < (m : ℝ) := Int.sub_one_lt_floor _
  have habs : |(m : ℝ) - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  calc |(m : ℝ) - y| * latMesh n ≤ 1 * latMesh n :=
        mul_le_mul_of_nonneg_right habs (latMesh_pos n).le
    _ = latMesh n := one_mul _

lemma abs_gridCoord_snapCoord_le (n : ℕ) (r : ℝ) :
    |gridCoord n (snapCoord n r)| ≤ |r| + latMesh n := by
  by_cases hr : |r| ≤ (n : ℝ) + 1
  · linarith [abs_sub_abs_le_abs_sub (gridCoord n (snapCoord n r)) r,
      abs_gridCoord_snapCoord_sub_le hr]
  · push Not at hr
    linarith [abs_gridCoord_le n (snapCoord n r), latMesh_pos n]

lemma norm_gridPt_snapToGrid_sub_le {d n : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ (n : ℝ) + 1) :
    ‖gridPt d n (snapToGrid d n x) - x‖ ≤ Real.sqrt d * latMesh n := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (latMesh_pos n).le),
    EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ i : Fin d, ‖(gridPt d n (snapToGrid d n x) - x) i‖ ^ 2
      ≤ ∑ _i : Fin d, (latMesh n) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : |x i| ≤ (n : ℝ) + 1 :=
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans hx
        simpa [gridPt, snapToGrid, Real.norm_eq_abs] using
          (sq_le_sq₀ (abs_nonneg _) (latMesh_pos n).le).mpr (abs_gridCoord_snapCoord_sub_le hi)
    _ = (d : ℝ) * (latMesh n) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma norm_gridPt_snapToGrid_le (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gridPt d n (snapToGrid d n x)‖ ≤ ‖x‖ + Real.sqrt d := by
  have h1 : ‖gridPt d n (snapToGrid d n x)‖ ^ 2 ≤ (‖x‖ + Real.sqrt d) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, ‖gridPt d n (snapToGrid d n x) i‖ ^ 2 ≤
        (|x i| + 1) ^ 2 := fun i ↦ by
      have ha : |gridCoord n (snapCoord n (x i))| ≤ |x i| + 1 :=
        (abs_gridCoord_snapCoord_le n (x i)).trans (by linarith [latMesh_le_one n])
      simpa [gridPt, snapToGrid, Real.norm_eq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr ha
    have hcs : ∑ i : Fin d, |x i| ≤ Real.sqrt d * ‖x‖ := by
      have hsq : (∑ i : Fin d, |x i| * (1 : ℝ)) ^ 2 ≤
          (∑ i : Fin d, |x i| ^ 2) * (∑ _i : Fin d, (1 : ℝ) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |x i|) (fun _ ↦ 1)
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsq
      have hnorm : ∑ i : Fin d, |x i| ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
      rw [hnorm] at hsq
      have hsq' : (∑ i : Fin d, |x i|) ^ 2 ≤ (Real.sqrt d * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; linarith
      exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).mp hsq'
    calc ∑ i : Fin d, ‖gridPt d n (snapToGrid d n x) i‖ ^ 2
        ≤ ∑ i : Fin d, (|x i| + 1) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin d, |x i| ^ 2) + 2 * (∑ i : Fin d, |x i|) + (d : ℝ) := by
          simp_rw [add_sq, one_pow, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = ‖x‖ ^ 2 + 2 * (∑ i : Fin d, |x i|) + (Real.sqrt d) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg d)]
          simp [Real.norm_eq_abs]
      _ ≤ ‖x‖ ^ 2 + 2 * (Real.sqrt d * ‖x‖) + (Real.sqrt d) ^ 2 := by linarith
      _ = (‖x‖ + Real.sqrt d) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h1

/-- Initial lattice weights obtained by pushing `μ` forward through `snapToGrid d n`. -/
noncomputable def initWeights (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (z : Lat d n) : ℝ :=
  (μ (snapToGrid d n ⁻¹' {z})).toReal

lemma initWeights_nonneg (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (z : Lat d n) :
    0 ≤ initWeights d n μ z := ENNReal.toReal_nonneg

/-- Exact pairing identity between `initWeights` and `μ` composed with `snapToGrid`. -/
theorem sum_initWeights_mul {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ z : Lat d n, initWeights d n μ z * f (gridPt d n z) =
      ∫ x, f (gridPt d n (snapToGrid d n x)) ∂μ := by
  have hpart :
      (⋃ z ∈ (Finset.univ : Finset (Lat d n)), snapToGrid d n ⁻¹' {z}) = Set.univ := by
    ext x; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Lat d n)))
      (fun z ↦ snapToGrid d n ⁻¹' {z}) := by
    intro z₁ _ z₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x h1 h2
    exact hne (Eq.trans (Set.mem_singleton_iff.mp h1).symm (Set.mem_singleton_iff.mp h2))
  have hm : ∀ z ∈ (Finset.univ : Finset (Lat d n)),
      MeasurableSet (snapToGrid d n ⁻¹' {z}) := fun z _ ↦
    measurable_snapToGrid d n (measurableSet_singleton z)
  have hint : ∀ z ∈ (Finset.univ : Finset (Lat d n)),
      IntegrableOn (fun x ↦ f (gridPt d n (snapToGrid d n x)))
        (snapToGrid d n ⁻¹' {z}) μ := by
    intro z _
    have hcongr : EqOn (fun _ ↦ f (gridPt d n z))
        (fun x ↦ f (gridPt d n (snapToGrid d n x))) (snapToGrid d n ⁻¹' {z}) := by
      intro x hx
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
      dsimp only
      rw [hx]
    exact (integrableOn_const (hs := measure_ne_top μ _)).congr_fun hcongr
      (hm z (Finset.mem_univ _))
  rw [← setIntegral_univ, ← hpart, integral_biUnion_finset Finset.univ hm hdisj hint]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hcongr : EqOn (fun x ↦ f (gridPt d n (snapToGrid d n x)))
      (fun _ ↦ f (gridPt d n z)) (snapToGrid d n ⁻¹' {z}) := by
    intro x hx
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    dsimp only
    rw [hx]
  rw [setIntegral_congr_fun (hm z (Finset.mem_univ _)) hcongr, setIntegral_const, smul_eq_mul,
    Measure.real_def]
  rfl

@[simp]
lemma sum_initWeights {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] :
    ∑ z : Lat d n, initWeights d n μ z = (μ Set.univ).toReal := by
  have h := sum_initWeights_mul (d := d) (n := n) μ (fun _ ↦ 1)
  simpa [Measure.real_def] using h

/-- Weak convergence of `initWeights` to `μ` on every bounded continuous function. -/
theorem tendsto_sum_initWeights_mul {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∃ M, ∀ x, |f x| ≤ M) :
    Tendsto (fun n ↦ ∑ z : Lat d n, initWeights d n μ z * f (gridPt d n z))
      atTop (𝓝 (measurePairing f μ)) := by
  obtain ⟨M, hM⟩ := hf_bdd
  simp_rw [sum_initWeights_mul]
  rw [measurePairing_def]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ (hf_cont.measurable.comp ((measurable_of_countable (gridPt d n)).comp
      (measurable_snapToGrid d n))).aestronglyMeasurable)
    (integrable_const M)
    (fun n ↦ ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hM _)
    (ae_of_all _ fun x ↦ ?_)
  refine (hf_cont.continuousAt.tendsto).comp ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ‖x‖
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.sqrt d / ε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hx : ‖x‖ ≤ (n : ℝ) + 1 := by
    have : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left _ _).trans hn
    linarith
  rw [dist_eq_norm]
  refine (norm_gridPt_snapToGrid_sub_le hx).trans_lt ?_
  have hgt : Real.sqrt d / ε < (n : ℝ) + 1 := by
    have : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
    linarith
  unfold latMesh
  rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have := (div_lt_iff₀ hε).mp hgt
  linarith

/-- Uniform-in-`n` radial tail decay of the discretized initial weights `initWeights`. -/
theorem initWeights_radialCutoff_uniform_decay {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] :
    ∀ ε > 0, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ n : ℕ,
      ∑ z : Lat d n, initWeights d n μ z * covRadialCutoff R (gridPt d n z) ≤ ε := by
  intro ε hε
  have hdec : Tendsto (fun m : ℕ ↦ μ {x : EuclideanSpace ℝ (Fin d) | (m : ℝ) < ‖x‖})
      atTop (𝓝 0) := by
    have hempty : (⋂ m : ℕ, {x : EuclideanSpace ℝ (Fin d) | (m : ℝ) < ‖x‖}) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      exact exists_nat_ge ‖x‖
    have hanti :
        Antitone (fun m : ℕ ↦ {x : EuclideanSpace ℝ (Fin d) | (m : ℝ) < ‖x‖}) :=
      fun m₁ m₂ hm x hx ↦ (Nat.cast_le (α := ℝ).mpr hm).trans_lt hx
    have h := tendsto_measure_iInter_atTop
      (fun m ↦ (isOpen_lt continuous_const continuous_norm).nullMeasurableSet)
      hanti ⟨0, measure_ne_top μ _⟩
    simpa only [Function.comp_def, hempty, measure_empty] using h
  have hreal :
      Tendsto (fun m : ℕ ↦ (μ {x : EuclideanSpace ℝ (Fin d) | (m : ℝ) < ‖x‖}).toReal)
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdec
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hreal ε hε
  have hm_le : (μ {x : EuclideanSpace ℝ (Fin d) | (m : ℝ) < ‖x‖}).toReal ≤ ε := by
    have := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at this
    exact this.le
  refine ⟨max (4 * (m : ℝ)) (max (4 * Real.sqrt d) 1), by positivity, fun R hR n ↦ ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hRm : 4 * (m : ℝ) ≤ R := (le_max_left _ _).trans hR
  have hRd : 4 * Real.sqrt d ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  rw [sum_initWeights_mul]
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | (m : ℝ) < ‖x‖}
  have hS_meas : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hle : ∫ x, covRadialCutoff R (gridPt d n (snapToGrid d n x)) ∂μ ≤
      ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ covRadialCutoff_nonneg R _)
      ((integrable_const (1 : ℝ)).indicator hS_meas) (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact covRadialCutoff_le_one R _
    · rw [Set.indicator_of_notMem hx]
      have hnorm : ‖x‖ ≤ (m : ℝ) := not_lt.mp hx
      have hsnap : ‖gridPt d n (snapToGrid d n x)‖ ≤ R / 2 := by
        calc ‖gridPt d n (snapToGrid d n x)‖
            ≤ ‖x‖ + Real.sqrt d := norm_gridPt_snapToGrid_le d n x
          _ ≤ (m : ℝ) + Real.sqrt d := by linarith
          _ ≤ R / 4 + R / 4 := by linarith
          _ = R / 2 := by ring
      dsimp only
      rw [covRadialCutoff_eq_zero_of_norm_le hRpos hsnap]
  refine hle.trans ?_
  rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_one, Measure.real_def]
  exact hm_le

end InitDiscretization

end ProbabilityTheory
