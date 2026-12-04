module

public import PaperLib.NumericalAnalysis.Approximation.Tanh.Gates
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Constant-Overhead Width `tanh` Emulation of Sparse Multivariate Chebyshev Sums

This module builds a sequential constant-overhead width register machine out of the depth-two
`Real.tanh` identity and polarization multiplication gates from
`PaperLib.NumericalAnalysis.Approximation.Tanh.Gates` (`idTanhANN` and `mulTanhANN`),
proving that
sparse multivariate Chebyshev expansions of sparsity and `ℓ¹`-degree at most `n` on `[-1, 1]^J` can
be uniformly approximated in the Euclidean `ℓ²`-norm to arbitrary accuracy `δ > 0` by `Real.tanh`
neural networks of depth at most `4 * n ^ 2 + 2` and total width at most `J + m + 6`.

## Main declarations

- **Parallel identity-multiplication core and Horner register step (`namespace NeuralNetwork`)**:
  `NeuralNetwork.idMulParallelTanhANN`, `NeuralNetwork.hornerState`,
  `NeuralNetwork.hornerStepMap`, `NeuralNetwork.hornerStepTanhANN`,
  `NeuralNetwork.dims_hornerStepTanhANN`, `NeuralNetwork.totalWidth_hornerStepTanhANN`,
  `NeuralNetwork.tendstoUniformlyOn_hornerStepTanhANN_closedBall`.
- **Univariate Horner polynomial and Chebyshev evaluation in `d` steps**:
  `NeuralNetwork.hornerPolyTanhANN`, `NeuralNetwork.length_hornerPolyTanhANN`,
  `NeuralNetwork.totalWidth_hornerPolyTanhANN_le`,
  `NeuralNetwork.tendstoUniformlyOn_hornerPolyTanhANN_closedBall`,
  `NeuralNetwork.chebyshevCoordTanhANN`,
  `NeuralNetwork.tendstoUniformlyOn_chebyshevCoordTanhANN_closedBall`.
- **Single-multi-index Chebyshev product and accumulation**:
  `NeuralNetwork.regState`, `NeuralNetwork.prodUpdateTanhANN`, `NeuralNetwork.accResetTanhANN`,
  `NeuralNetwork.multiIndexSteps`, `NeuralNetwork.multiIndexSteps_le`,
  `NeuralNetwork.multiIndexTermTanhANN`, `NeuralNetwork.length_multiIndexTermTanhANN`,
  `NeuralNetwork.totalWidth_multiIndexTermTanhANN_le`,
  `NeuralNetwork.tendstoUniformlyOn_multiIndexTermTanhANN_closedBall`.
- **Sparse multivariate Chebyshev sum approximation and asymptotic complexity**:
  `NeuralNetwork.exists_tanhANN_chebyshevSum_approx`,
  `NeuralNetwork.exists_mem_tanhEuclidArchClass_chebyshevSum_approx`,
  `NeuralNetwork.chebyshev_depth_isBigO_sq`, `NeuralNetwork.chebyshev_width_isBigO_logb`.
-/

public section

open scoped Asymptotics BigOperators Matrix Polynomial Topology

namespace NeuralNetwork

/-! ### 1. Endpoint-Indexed Composition and Continuity Helpers -/

/-- Endpoint-witnessed wrapper around `ANN` for internal composition chains. -/
private structure Net (m n : ℕ) where
  net : ANN
  inDim_eq : net.inDim = m
  outDim_eq : net.outDim = n

namespace Net

private noncomputable def eval {m n : ℕ} (F : Net m n) : (Fin m → ℝ) → (Fin n → ℝ) :=
  F.net.realizeAt Real.tanh F.inDim_eq F.outDim_eq

private def ofAffine {m n : ℕ} (L : AffineLayer m n) : Net m n :=
  ⟨ANN.single L, rfl, rfl⟩

private lemma eval_ofAffine {m n : ℕ} (L : AffineLayer m n) :
    (ofAffine L).eval = L.eval := rfl

private lemma length_ofAffine {m n : ℕ} (L : AffineLayer m n) :
    (ofAffine L).net.length = 1 := rfl

private lemma totalWidth_ofAffine {m n : ℕ} (L : AffineLayer m n) :
    (ofAffine L).net.totalWidth = max m n :=
  ANN.totalWidth_single L

private def comp {m k n : ℕ} (G : Net k n) (F : Net m k) : Net m n where
  net := G.net.comp F.net (G.inDim_eq.trans F.outDim_eq.symm)
  inDim_eq := F.inDim_eq
  outDim_eq := G.outDim_eq

private lemma eval_comp {m k n : ℕ} (G : Net k n) (F : Net m k) (x : Fin m → ℝ) :
    (G.comp F).eval x = G.eval (F.eval x) :=
  ANN.realizeAt_comp G.net F.net (G.inDim_eq.trans F.outDim_eq.symm) Real.tanh
    F.inDim_eq F.outDim_eq G.inDim_eq G.outDim_eq x

private lemma length_comp {m k n : ℕ} (G : Net k n) (F : Net m k) :
    (G.comp F).net.length = G.net.length + F.net.length - 1 :=
  ANN.length_comp G.net F.net (G.inDim_eq.trans F.outDim_eq.symm)

private lemma totalWidth_comp_le {m k n : ℕ} (G : Net k n) (F : Net m k) :
    (G.comp F).net.totalWidth ≤ max F.net.totalWidth G.net.totalWidth :=
  ANN.totalWidth_comp G.net F.net (G.inDim_eq.trans F.outDim_eq.symm)

end Net

private lemma continuous_fin_append {X : Type*} [TopologicalSpace X] {p q : ℕ}
    {f : X → Fin p → ℝ} {g : X → Fin q → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ Fin.append (f x) (g x)) := by
  refine continuous_pi fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [Fin.append_left]
    exact (continuous_apply i).comp hf
  · simp only [Fin.append_right]
    exact (continuous_apply j).comp hg

private lemma continuous_singleton_vec {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) : Continuous (fun x ↦ (![f x] : Fin 1 → ℝ)) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  simpa using hf

private lemma tendstoUniformlyOn_ofAffine_closedBall {m n : ℕ} (L : AffineLayer m n) (R : ℝ) :
    TendstoUniformlyOn (fun _ : ℝ ↦ (Net.ofAffine L).eval) L.eval
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall 0 R) :=
  Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
    Filter.Eventually.of_forall fun _ _ _ ↦ by simpa [Net.eval_ofAffine] using hε

private lemma tendstoUniformlyOn_net_comp_closedBall {d₁ d₂ d₃ : ℕ}
    (G : ℝ → Net d₂ d₃) (F : ℝ → Net d₁ d₂)
    {G₀ : (Fin d₂ → ℝ) → (Fin d₃ → ℝ)} {F₀ : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)}
    (hG : ∀ R : ℝ, TendstoUniformlyOn (fun h ↦ (G h).eval) G₀
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall 0 R))
    (hF : ∀ R : ℝ, TendstoUniformlyOn (fun h ↦ (F h).eval) F₀
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall 0 R))
    (hG₀ : Continuous G₀) (hF₀ : Continuous F₀) (R : ℝ) :
    TendstoUniformlyOn (fun h ↦ ((G h).comp (F h)).eval) (fun x ↦ G₀ (F₀ x))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall 0 R) := by
  refine (tendstoUniformlyOn_comp_closedBall hG hF hG₀ hF₀ R).congr ?_
  exact Filter.Eventually.of_forall fun h x _ ↦ ((G h).eval_comp (F h) x).symm

/-- Coordinate selection matrix whose `i`-th row is the standard basis vector `e_{col i}`. -/
def selectMatrix {p q : ℕ} (col : Fin p → Fin q) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i r ↦ if r = col i then 1 else 0

@[simp, grind =]
lemma mulVec_selectMatrix {p q : ℕ} (col : Fin p → Fin q) (x : Fin q → ℝ) :
    (selectMatrix col).mulVec x = fun i ↦ x (col i) := by
  ext i
  simp [selectMatrix, Matrix.mulVec, dotProduct]

private lemma norm_select_le {p q : ℕ} (col : Fin p → Fin q) (x : Fin q → ℝ) :
    ‖(fun i ↦ x (col i))‖ ≤ ‖x‖ :=
  pi_norm_le_iff_of_nonneg (norm_nonneg x) |>.mpr fun i ↦ norm_le_pi_norm x (col i)

private lemma split_fin_append {p q : ℕ} (u : Fin (p + q) → ℝ) :
    Fin.append (fun i : Fin p ↦ u (Fin.castAdd q i))
      (fun j : Fin q ↦ u (Fin.natAdd p j)) = u := by
  ext k
  exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k

/-! ### 2. Parallel Identity-Multiplication Core and Horner Register Step -/

/-- Parallel composition `(idTanhANN d h).parallel₂ (mulTanhANN h)` with `inDim = d + 2`,
`outDim = d + 1`, `length = 2`, and `dims = [d + 2, d + 4, d + 1]`. -/
noncomputable def idMulParallelTanhANN (d : ℕ) (h : ℝ) : ANN :=
  (idTanhANN d h).parallel₂ (mulTanhANN h)
    ((length_idTanhANN d h).trans (length_mulTanhANN h).symm)

@[simp, grind =]
lemma inDim_idMulParallelTanhANN (d : ℕ) (h : ℝ) :
    (idMulParallelTanhANN d h).inDim = d + 2 := by rfl

@[simp, grind =]
lemma outDim_idMulParallelTanhANN (d : ℕ) (h : ℝ) :
    (idMulParallelTanhANN d h).outDim = d + 1 := by rfl

@[simp, grind =]
lemma length_idMulParallelTanhANN (d : ℕ) (h : ℝ) :
    (idMulParallelTanhANN d h).length = 2 := by
  rw [idMulParallelTanhANN, ANN.length_parallel₂, length_idTanhANN]

@[simp, grind =]
lemma dims_idMulParallelTanhANN (d : ℕ) (h : ℝ) :
    (idMulParallelTanhANN d h).dims = [d + 2, d + 4, d + 1] := by
  rw [ANN.dims_of_length_eq_two (length_idMulParallelTanhANN d h)]
  rw [idMulParallelTanhANN, ANN.inDim_parallel₂, ANN.dimAt_parallel₂, ANN.outDim_parallel₂]
  simp

@[simp, grind =]
lemma totalWidth_idMulParallelTanhANN (d : ℕ) (h : ℝ) :
    (idMulParallelTanhANN d h).totalWidth = d + 4 := by
  rw [ANN.totalWidth_def, dims_idMulParallelTanhANN]
  simp

private noncomputable def idMulParallelNet (d : ℕ) (h : ℝ) : Net (d + 2) (d + 1) :=
  ⟨idMulParallelTanhANN d h, rfl, rfl⟩

/-- Target limit map `(u : Fin (d + 2) → ℝ) ↦ Fin.append (u_head) ![u_d * u_{d+1}]` of
`idMulParallelTanhANN d h`. -/
def idMulParallelMap (d : ℕ) (u : Fin (d + 2) → ℝ) : Fin (d + 1) → ℝ :=
  Fin.append (fun i : Fin d ↦ u (Fin.castAdd 2 i))
    ![u (Fin.natAdd d 0) * u (Fin.natAdd d 1)]

private lemma continuous_idMulParallelMap (d : ℕ) : Continuous (idMulParallelMap d) :=
  continuous_fin_append (continuous_pi fun i ↦ continuous_apply (Fin.castAdd 2 i))
    (continuous_singleton_vec
      ((continuous_apply (Fin.natAdd d 0)).mul (continuous_apply (Fin.natAdd d 1))))

/-- As `h → 0+`, `(idMulParallelTanhANN d h)` converges uniformly on closed balls to
`idMulParallelMap d`. -/
theorem tendstoUniformlyOn_idMulParallelTanhANN_closedBall (d : ℕ) (R : ℝ) :
    TendstoUniformlyOn
      (fun h ↦ (idMulParallelTanhANN d h).realizeAt Real.tanh
        (inDim_idMulParallelTanhANN d h) (outDim_idMulParallelTanhANN d h))
      (idMulParallelMap d)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall (0 : Fin (d + 2) → ℝ) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hid := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_idTanhANN_closedBall d R) ε hε
  have hmul := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_mulTanhANN_closedBall R) ε hε
  filter_upwards [hid, hmul] with h hhid hhmul u hu
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  let u₁ : Fin d → ℝ := fun i ↦ u (Fin.castAdd 2 i)
  let u₂ : Fin 2 → ℝ := fun j ↦ u (Fin.natAdd d j)
  have hu₁ : u₁ ∈ Metric.closedBall (0 : Fin d → ℝ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_select_le _ u).trans hu
  have hu₂ : u₂ ∈ Metric.closedBall (0 : Fin 2 → ℝ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_select_le _ u).trans hu
  have hreal : (idMulParallelTanhANN d h).realizeAt Real.tanh
      (inDim_idMulParallelTanhANN d h) (outDim_idMulParallelTanhANN d h) u =
      Fin.append ((idTanhANN d h).realizeAt Real.tanh
          (inDim_idTanhANN d h) (outDim_idTanhANN d h) u₁)
        ((mulTanhANN h).realizeAt Real.tanh
          (inDim_mulTanhANN h) (outDim_mulTanhANN h) u₂) := by
    change (idMulParallelTanhANN d h).realize Real.tanh u = _
    conv_lhs => rw [← split_fin_append u]
    exact ANN.realize_parallel₂ (idTanhANN d h) (mulTanhANN h) _ Real.tanh u₁ u₂
  rw [hreal, dist_pi_lt_iff hε]
  intro k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [idMulParallelMap, Fin.append_left]
    exact (dist_pi_lt_iff hε).mp (hhid u₁ hu₁) i
  · fin_cases j
    simp only [idMulParallelMap, Fin.zero_eta, Fin.append_right, Matrix.cons_val_zero]
    have hm := (dist_pi_lt_iff hε).mp (hhmul u₂ hu₂) 0
    simpa [u₂] using hm

/-! #### Horner Register State and `hornerStepTanhANN` -/

/-- Three-block register state `(y, acc, w) ∈ ℝ^{J + m + 1}` for univariate Horner evaluation. -/
def hornerState {J m : ℕ} (y : Fin J → ℝ) (acc : Fin m → ℝ) (w : ℝ) : Fin (J + m + 1) → ℝ :=
  Fin.append (Fin.append y acc) ![w]

/-- Extract the input block `y : Fin J → ℝ` from `s : Fin (J + m + 1) → ℝ`. -/
def hornerY {J m : ℕ} (s : Fin (J + m + 1) → ℝ) : Fin J → ℝ :=
  fun j ↦ s (Fin.castAdd 1 (Fin.castAdd m j))

/-- Extract the accumulator block `acc : Fin m → ℝ` from `s : Fin (J + m + 1) → ℝ`. -/
def hornerAcc {J m : ℕ} (s : Fin (J + m + 1) → ℝ) : Fin m → ℝ :=
  fun k ↦ s (Fin.castAdd 1 (Fin.natAdd J k))

/-- Extract the scalar Horner register `w : ℝ` from `s : Fin (J + m + 1) → ℝ`. -/
def hornerW {J m : ℕ} (s : Fin (J + m + 1) → ℝ) : ℝ :=
  s (Fin.natAdd (J + m) 0)

@[simp, grind =]
lemma hornerY_hornerState {J m : ℕ} (y : Fin J → ℝ) (acc : Fin m → ℝ) (w : ℝ) :
    hornerY (hornerState y acc w) = y := by
  ext j; simp [hornerY, hornerState]

@[simp, grind =]
lemma hornerAcc_hornerState {J m : ℕ} (y : Fin J → ℝ) (acc : Fin m → ℝ) (w : ℝ) :
    hornerAcc (hornerState y acc w) = acc := by
  ext k; simp [hornerAcc, hornerState]

@[simp, grind =]
lemma hornerW_hornerState {J m : ℕ} (y : Fin J → ℝ) (acc : Fin m → ℝ) (w : ℝ) :
    hornerW (hornerState y acc w) = w := by
  simp [hornerW, hornerState]

@[simp]
lemma hornerState_eta {J m : ℕ} (s : Fin (J + m + 1) → ℝ) :
    hornerState (hornerY s) (hornerAcc s) (hornerW s) = s := by
  have h1 : Fin.append (hornerY s) (hornerAcc s) = fun i : Fin (J + m) ↦ s (Fin.castAdd 1 i) :=
    split_fin_append (fun i : Fin (J + m) ↦ s (Fin.castAdd 1 i))
  have h2 : (![hornerW s] : Fin 1 → ℝ) = fun j : Fin 1 ↦ s (Fin.natAdd (J + m) j) := by
    ext j; fin_cases j; rfl
  rw [hornerState, h1, h2]
  exact split_fin_append s

private lemma continuous_hornerState_mk {X : Type*} [TopologicalSpace X] {J m : ℕ}
    {fy : X → Fin J → ℝ} {facc : X → Fin m → ℝ} {fw : X → ℝ}
    (hy : Continuous fy) (hacc : Continuous facc) (hw : Continuous fw) :
    Continuous (fun x ↦ hornerState (fy x) (facc x) (fw x)) :=
  continuous_fin_append (continuous_fin_append hy hacc) (continuous_singleton_vec hw)

private lemma continuous_hornerY (J m : ℕ) : Continuous (hornerY (J := J) (m := m)) :=
  continuous_pi fun j ↦ continuous_apply (Fin.castAdd 1 (Fin.castAdd m j))

private lemma continuous_hornerAcc (J m : ℕ) : Continuous (hornerAcc (J := J) (m := m)) :=
  continuous_pi fun k ↦ continuous_apply (Fin.castAdd 1 (Fin.natAdd J k))

private lemma continuous_hornerW (J m : ℕ) : Continuous (hornerW (J := J) (m := m)) :=
  continuous_apply (Fin.natAdd (J + m) 0)

/-- Ideal Horner register transition `(y, acc, w) ↦ (y, acc, y j * w + α)` on `ℝ^{J + m + 1}`. -/
def hornerStepMap (J m : ℕ) (j : Fin J) (α : ℝ) (s : Fin (J + m + 1) → ℝ) :
    Fin (J + m + 1) → ℝ :=
  hornerState (hornerY s) (hornerAcc s) (hornerY s j * hornerW s + α)

@[simp, grind =]
lemma hornerStepMap_hornerState (J m : ℕ) (j : Fin J) (α : ℝ)
    (y : Fin J → ℝ) (acc : Fin m → ℝ) (w : ℝ) :
    hornerStepMap J m j α (hornerState y acc w) = hornerState y acc (y j * w + α) := by
  simp [hornerStepMap]

private lemma continuous_hornerStepMap (J m : ℕ) (j : Fin J) (α : ℝ) :
    Continuous (hornerStepMap J m j α) :=
  continuous_hornerState_mk (continuous_hornerY J m) (continuous_hornerAcc J m)
    ((((continuous_apply j).comp (continuous_hornerY J m)).mul (continuous_hornerW J m)).add
      continuous_const)

/-- Coordinate selection map feeding `(y, acc)` to `idTanhANN (J + m)` and `(y j, w)` to
`mulTanhANN`. -/
def hornerSelectCol (J m : ℕ) (j : Fin J) : Fin ((J + m) + 2) → Fin (J + m + 1) :=
  Fin.addCases (fun i : Fin (J + m) ↦ Fin.castAdd 1 i)
    ![Fin.castAdd 1 (Fin.castAdd m j), Fin.natAdd (J + m) 0]

private noncomputable def hornerStepNet (J m : ℕ) (j : Fin J) (α h : ℝ) :
    Net (J + m + 1) (J + m + 1) :=
  (Net.ofAffine ⟨1, Fin.append (0 : Fin (J + m) → ℝ) ![α]⟩).comp
    ((idMulParallelNet (J + m) h).comp
      (Net.ofAffine ⟨selectMatrix (hornerSelectCol J m j), 0⟩))

/-- Depth-2 `Real.tanh` Horner register-step network `hornerStepTanhANN J m j α h` on
`ℝ^{J + m + 1}`, with `inDim = J + m + 1`, `outDim = J + m + 1`, `length = 2`, hidden width
`J + m + 4`, and `totalWidth = J + m + 4`. -/
noncomputable def hornerStepTanhANN (J m : ℕ) (j : Fin J) (α h : ℝ) : ANN :=
  (hornerStepNet J m j α h).net

@[simp, grind =]
lemma inDim_hornerStepTanhANN (J m : ℕ) (j : Fin J) (α h : ℝ) :
    (hornerStepTanhANN J m j α h).inDim = J + m + 1 :=
  (hornerStepNet J m j α h).inDim_eq

@[simp, grind =]
lemma outDim_hornerStepTanhANN (J m : ℕ) (j : Fin J) (α h : ℝ) :
    (hornerStepTanhANN J m j α h).outDim = J + m + 1 :=
  (hornerStepNet J m j α h).outDim_eq

@[simp, grind =]
theorem length_hornerStepTanhANN (J m : ℕ) (j : Fin J) (α h : ℝ) :
    (hornerStepTanhANN J m j α h).length = 2 := by
  rw [hornerStepTanhANN, hornerStepNet, Net.length_comp, Net.length_comp,
    Net.length_ofAffine, Net.length_ofAffine]
  exact length_idMulParallelTanhANN (J + m) h

@[simp, grind =]
theorem dims_hornerStepTanhANN (J m : ℕ) (j : Fin J) (α h : ℝ) :
    (hornerStepTanhANN J m j α h).dims = [J + m + 1, J + m + 4, J + m + 1] := by
  rw [hornerStepTanhANN, hornerStepNet, Net.comp, Net.comp, Net.ofAffine, Net.ofAffine,
    ANN.dims_comp, ANN.dims_comp, idMulParallelNet, dims_idMulParallelTanhANN]
  simp

@[simp, grind =]
theorem totalWidth_hornerStepTanhANN (J m : ℕ) (j : Fin J) (α h : ℝ) :
    (hornerStepTanhANN J m j α h).totalWidth = J + m + 4 := by
  rw [ANN.totalWidth_def, dims_hornerStepTanhANN]
  simp

/-- As `h → 0+`, `(hornerStepTanhANN J m j α h).realizeAt Real.tanh` converges uniformly on every
closed ball in `Fin (J + m + 1) → ℝ` to `hornerStepMap J m j α`. -/
theorem tendstoUniformlyOn_hornerStepTanhANN_closedBall (J m : ℕ) (j : Fin J) (α R : ℝ) :
    TendstoUniformlyOn
      (fun h ↦ (hornerStepTanhANN J m j α h).realizeAt Real.tanh
        (inDim_hornerStepTanhANN J m j α h) (outDim_hornerStepTanhANN J m j α h))
      (hornerStepMap J m j α)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall (0 : Fin (J + m + 1) → ℝ) R) := by
  let L_in : AffineLayer (J + m + 1) ((J + m) + 2) := ⟨selectMatrix (hornerSelectCol J m j), 0⟩
  let L_out : AffineLayer (J + m + 1) (J + m + 1) :=
    ⟨1, Fin.append (0 : Fin (J + m) → ℝ) ![α]⟩
  have h1 := fun S : ℝ ↦
    tendstoUniformlyOn_net_comp_closedBall (idMulParallelNet (J + m)) (fun _ ↦ Net.ofAffine L_in)
      (tendstoUniformlyOn_idMulParallelTanhANN_closedBall (J + m))
      (tendstoUniformlyOn_ofAffine_closedBall L_in)
      (continuous_idMulParallelMap (J + m)) L_in.continuous_eval S
  have h2 := tendstoUniformlyOn_net_comp_closedBall
    (fun _ ↦ Net.ofAffine L_out)
    (fun h ↦ (idMulParallelNet (J + m) h).comp (Net.ofAffine L_in))
    (tendstoUniformlyOn_ofAffine_closedBall L_out) h1
    L_out.continuous_eval ((continuous_idMulParallelMap (J + m)).comp L_in.continuous_eval) R
  refine h2.congr_right fun s _ ↦ ?_
  dsimp only [L_out, L_in]
  ext r
  simp only [AffineLayer.eval_def, Matrix.one_mulVec, mulVec_selectMatrix, idMulParallelMap,
    hornerStepMap, hornerState, Pi.add_apply]
  refine Fin.addCases (fun i ↦ ?_) (fun q ↦ ?_) r
  · simp only [Fin.append_left, Pi.zero_apply, add_zero, hornerSelectCol, Fin.addCases_left]
    exact Fin.addCases (fun _ ↦ by simp [hornerY]) (fun _ ↦ by simp [hornerAcc]) i
  · fin_cases q
    simp [hornerSelectCol, hornerY, hornerW]

/-! ### 3. Univariate Horner Polynomial and Chebyshev Evaluation in `d` Steps -/

/-- Single-layer affine layer setting `w := c₀` on `ℝ^{J + m + 1}`. -/
def hornerInitWLayer (J m : ℕ) (c₀ : ℝ) : AffineLayer (J + m + 1) (J + m + 1) where
  weight := Matrix.of fun r s ↦
    Fin.addCases (fun i : Fin (J + m) ↦ if s = Fin.castAdd 1 i then (1 : ℝ) else 0)
      (fun _ : Fin 1 ↦ 0) r
  bias := Fin.append (0 : Fin (J + m) → ℝ) ![c₀]

private lemma eval_hornerInitWLayer (J m : ℕ) (c₀ : ℝ) (s : Fin (J + m + 1) → ℝ) :
    (hornerInitWLayer J m c₀).eval s = hornerState (hornerY s) (hornerAcc s) c₀ := by
  ext r
  simp only [hornerInitWLayer, AffineLayer.eval_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.add_apply, hornerState]
  refine Fin.addCases (fun i ↦ ?_) (fun q ↦ ?_) r
  · simp only [Fin.addCases_left, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Fin.append_left, Pi.zero_apply, add_zero]
    exact Fin.addCases (fun _ ↦ by simp [hornerY]) (fun _ ↦ by simp [hornerAcc]) i
  · fin_cases q
    simp

private noncomputable def hornerStepsNet (J m : ℕ) (j : Fin J) (P : ℝ[X]) (d : ℕ) :
    ℕ → ℝ → Net (J + m + 1) (J + m + 1)
  | 0, h =>
      (hornerStepNet J m j (P.coeff (d - 1)) h).comp
        (Net.ofAffine (hornerInitWLayer J m (P.coeff d)))
  | r + 1, h =>
      (hornerStepNet J m j (P.coeff (d - 2 - r)) h).comp
        (hornerStepsNet J m j P d r h)

private lemma length_hornerStepsNet (J m : ℕ) (j : Fin J) (P : ℝ[X]) (d r : ℕ) (h : ℝ) :
    (hornerStepsNet J m j P d r h).net.length = r + 2 := by
  induction r with
  | zero =>
    rw [hornerStepsNet, Net.length_comp, Net.length_ofAffine]
    exact length_hornerStepTanhANN J m j (P.coeff (d - 1)) h
  | succ r ih =>
    rw [hornerStepsNet, Net.length_comp, ih]
    have hs := length_hornerStepTanhANN J m j (P.coeff (d - 2 - r)) h
    change (hornerStepTanhANN J m j (P.coeff (d - 2 - r)) h).length + (r + 2) - 1 = r + 3
    omega

private lemma totalWidth_hornerStepsNet_le (J m : ℕ) (j : Fin J) (P : ℝ[X]) (d r : ℕ) (h : ℝ) :
    (hornerStepsNet J m j P d r h).net.totalWidth ≤ J + m + 4 := by
  induction r with
  | zero =>
    refine (Net.totalWidth_comp_le _ _).trans ?_
    rw [Net.totalWidth_ofAffine]
    have hs := totalWidth_hornerStepTanhANN J m j (P.coeff (d - 1)) h
    change max _ (hornerStepTanhANN J m j (P.coeff (d - 1)) h).totalWidth ≤ _
    omega
  | succ r ih =>
    refine (Net.totalWidth_comp_le _ _).trans (max_le ih ?_)
    exact (totalWidth_hornerStepTanhANN J m j (P.coeff (d - 2 - r)) h).le

/-- Partial Horner sum `∑ i ∈ Finset.range (k + 1), P.coeff (d - k + i) * t ^ i`. -/
noncomputable def hornerPartial (P : ℝ[X]) (d k : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), P.coeff (d - k + i) * t ^ i

private lemma hornerPartial_zero (P : ℝ[X]) (d : ℕ) (t : ℝ) :
    hornerPartial P d 0 t = P.coeff d := by
  simp [hornerPartial]

private lemma hornerPartial_succ (P : ℝ[X]) {d k : ℕ} (hk : k + 1 ≤ d) (t : ℝ) :
    t * hornerPartial P d k t + P.coeff (d - 1 - k) = hornerPartial P d (k + 1) t := by
  conv_rhs => rw [hornerPartial, Finset.sum_range_succ', pow_zero, mul_one, add_zero]
  conv_lhs => rw [hornerPartial, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : d - k + i = d - (k + 1) + (i + 1) := by omega
    rw [hidx, pow_succ']
    ring
  · congr 1
    omega

private lemma hornerPartial_self {P : ℝ[X]} {d : ℕ} (hdeg : P.natDegree ≤ d) (t : ℝ) :
    hornerPartial P d d t = P.eval t := by
  rw [hornerPartial, Nat.sub_self, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  simp

private lemma continuous_poly_eval (P : ℝ[X]) : Continuous (fun t : ℝ ↦ P.eval t) := by
  have h : (fun t : ℝ ↦ P.eval t) = fun t ↦ hornerPartial P P.natDegree P.natDegree t := by
    ext t; exact (hornerPartial_self le_rfl t).symm
  rw [h]
  unfold hornerPartial
  fun_prop

private lemma continuous_hornerPartialState (J m : ℕ) (j : Fin J) (P : ℝ[X]) (d k : ℕ) :
    Continuous (fun s : Fin (J + m + 1) → ℝ ↦
      hornerState (hornerY s) (hornerAcc s) (hornerPartial P d k (hornerY s j))) := by
  have hp : Continuous (fun t : ℝ ↦ hornerPartial P d k t) := by
    unfold hornerPartial; fun_prop
  exact continuous_hornerState_mk (continuous_hornerY J m) (continuous_hornerAcc J m)
    (hp.comp ((continuous_apply j).comp (continuous_hornerY J m)))

private lemma tendstoUniformlyOn_hornerStepsNet_closedBall (J m : ℕ) (j : Fin J) (P : ℝ[X])
    {d r : ℕ} (hr : r + 1 ≤ d) (R : ℝ) :
    TendstoUniformlyOn (fun h ↦ (hornerStepsNet J m j P d r h).eval)
      (fun s ↦ hornerState (hornerY s) (hornerAcc s) (hornerPartial P d (r + 1) (hornerY s j)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall (0 : Fin (J + m + 1) → ℝ) R) := by
  induction r generalizing R with
  | zero =>
    let L_init := hornerInitWLayer J m (P.coeff d)
    have hcomp := tendstoUniformlyOn_net_comp_closedBall
      (hornerStepNet J m j (P.coeff (d - 1))) (fun _ ↦ Net.ofAffine L_init)
      (tendstoUniformlyOn_hornerStepTanhANN_closedBall J m j (P.coeff (d - 1)))
      (tendstoUniformlyOn_ofAffine_closedBall L_init)
      (continuous_hornerStepMap J m j (P.coeff (d - 1))) L_init.continuous_eval R
    refine hcomp.congr_right fun s _ ↦ ?_
    dsimp only [L_init]
    rw [eval_hornerInitWLayer, hornerStepMap_hornerState, ← hornerPartial_zero P d (hornerY s j)]
    have hstep := hornerPartial_succ P hr (hornerY s j)
    rw [Nat.sub_zero] at hstep
    rw [hstep]
  | succ r ih =>
    have hcomp := tendstoUniformlyOn_net_comp_closedBall
      (hornerStepNet J m j (P.coeff (d - 2 - r))) (hornerStepsNet J m j P d r)
      (tendstoUniformlyOn_hornerStepTanhANN_closedBall J m j (P.coeff (d - 2 - r)))
      (ih (by omega))
      (continuous_hornerStepMap J m j (P.coeff (d - 2 - r)))
      (continuous_hornerPartialState J m j P d (r + 1)) R
    refine hcomp.congr_right fun s _ ↦ ?_
    dsimp only
    have hsub : d - 2 - r = d - 1 - (r + 1) := by omega
    rw [hornerStepMap_hornerState, hsub, hornerPartial_succ P hr]

/-- `d`-step Horner network on `ℝ^{J + m + 1}` evaluating a univariate polynomial `P(y j)` of
degree at most `d` (`1 ≤ d`) into the register `w`. -/
noncomputable def hornerPolyTanhANN (J m : ℕ) (j : Fin J) (P : ℝ[X]) (d : ℕ) (h : ℝ) : ANN :=
  (hornerStepsNet J m j P d (d - 1) h).net

@[simp, grind =]
lemma inDim_hornerPolyTanhANN (J m : ℕ) (j : Fin J) (P : ℝ[X]) (d : ℕ) (h : ℝ) :
    (hornerPolyTanhANN J m j P d h).inDim = J + m + 1 :=
  (hornerStepsNet J m j P d (d - 1) h).inDim_eq

@[simp, grind =]
lemma outDim_hornerPolyTanhANN (J m : ℕ) (j : Fin J) (P : ℝ[X]) (d : ℕ) (h : ℝ) :
    (hornerPolyTanhANN J m j P d h).outDim = J + m + 1 :=
  (hornerStepsNet J m j P d (d - 1) h).outDim_eq

/-- For `1 ≤ d`, `hornerPolyTanhANN` uses `d` register steps and has depth `d + 1`. -/
theorem length_hornerPolyTanhANN (J m : ℕ) (j : Fin J) (P : ℝ[X]) {d : ℕ} (hd : 1 ≤ d) (h : ℝ) :
    (hornerPolyTanhANN J m j P d h).length = d + 1 := by
  rw [hornerPolyTanhANN, length_hornerStepsNet]
  omega

/-- Total width of `hornerPolyTanhANN` is at most `J + m + 4`. -/
theorem totalWidth_hornerPolyTanhANN_le (J m : ℕ) (j : Fin J) (P : ℝ[X]) (d : ℕ) (h : ℝ) :
    (hornerPolyTanhANN J m j P d h).totalWidth ≤ J + m + 4 :=
  totalWidth_hornerStepsNet_le J m j P d (d - 1) h

/-- As `h → 0+`, `hornerPolyTanhANN J m j P d h` (`1 ≤ d`, `P.natDegree ≤ d`) converges uniformly
on every closed ball to `s ↦ hornerState (hornerY s) (hornerAcc s) (P.eval (hornerY s j))`. -/
theorem tendstoUniformlyOn_hornerPolyTanhANN_closedBall (J m : ℕ) (j : Fin J) {P : ℝ[X]} {d : ℕ}
    (hd : 1 ≤ d) (hdeg : P.natDegree ≤ d) (R : ℝ) :
    TendstoUniformlyOn
      (fun h ↦ (hornerPolyTanhANN J m j P d h).realizeAt Real.tanh
        (inDim_hornerPolyTanhANN J m j P d h) (outDim_hornerPolyTanhANN J m j P d h))
      (fun s ↦ hornerState (hornerY s) (hornerAcc s) (P.eval (hornerY s j)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall (0 : Fin (J + m + 1) → ℝ) R) := by
  have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hd
  refine (tendstoUniformlyOn_hornerStepsNet_closedBall J m j P (d := d) (r := d - 1)
    (by omega) R).congr_right fun s _ ↦ ?_
  dsimp only
  rw [hsub, hornerPartial_self hdeg]

/-- `d`-step Horner network evaluating the first-kind Chebyshev polynomial
`(Polynomial.Chebyshev.T ℝ d).eval (y j)` into register `w`. -/
noncomputable def chebyshevCoordTanhANN (J m : ℕ) (j : Fin J) (d : ℕ) (h : ℝ) : ANN :=
  hornerPolyTanhANN J m j (Polynomial.Chebyshev.T ℝ d) d h

@[simp, grind =]
lemma inDim_chebyshevCoordTanhANN (J m : ℕ) (j : Fin J) (d : ℕ) (h : ℝ) :
    (chebyshevCoordTanhANN J m j d h).inDim = J + m + 1 :=
  inDim_hornerPolyTanhANN _ _ _ _ _ _

@[simp, grind =]
lemma outDim_chebyshevCoordTanhANN (J m : ℕ) (j : Fin J) (d : ℕ) (h : ℝ) :
    (chebyshevCoordTanhANN J m j d h).outDim = J + m + 1 :=
  outDim_hornerPolyTanhANN _ _ _ _ _ _

theorem length_chebyshevCoordTanhANN (J m : ℕ) (j : Fin J) {d : ℕ} (hd : 1 ≤ d) (h : ℝ) :
    (chebyshevCoordTanhANN J m j d h).length = d + 1 :=
  length_hornerPolyTanhANN J m j _ hd h

theorem totalWidth_chebyshevCoordTanhANN_le (J m : ℕ) (j : Fin J) (d : ℕ) (h : ℝ) :
    (chebyshevCoordTanhANN J m j d h).totalWidth ≤ J + m + 4 :=
  totalWidth_hornerPolyTanhANN_le J m j _ d h

/-- As `h → 0+`, `chebyshevCoordTanhANN J m j d h` (`1 ≤ d`) converges uniformly on closed balls to
`s ↦ hornerState (hornerY s) (hornerAcc s) ((Polynomial.Chebyshev.T ℝ d).eval (hornerY s j))`. -/
theorem tendstoUniformlyOn_chebyshevCoordTanhANN_closedBall (J m : ℕ) (j : Fin J) {d : ℕ}
    (hd : 1 ≤ d) (R : ℝ) :
    TendstoUniformlyOn
      (fun h ↦ (chebyshevCoordTanhANN J m j d h).realizeAt Real.tanh
        (inDim_chebyshevCoordTanhANN J m j d h) (outDim_chebyshevCoordTanhANN J m j d h))
      (fun s ↦ hornerState (hornerY s) (hornerAcc s)
        ((Polynomial.Chebyshev.T ℝ d).eval (hornerY s j)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall (0 : Fin (J + m + 1) → ℝ) R) :=
  tendstoUniformlyOn_hornerPolyTanhANN_closedBall J m j hd
    (by simp [Polynomial.Chebyshev.natDegree_T]) R

/-! ### 4. Two-Scratch-Register State and Multi-Index Chebyshev Emulation -/

/-- Four-block register state `(y, acc, p, w) ∈ ℝ^{J + (m + 1) + 1}`, storing input `y : Fin J → ℝ`,
running sum `acc : Fin m → ℝ`, running product `p : ℝ`, and Horner scratch register `w : ℝ`. -/
def regState {J m : ℕ} (y : Fin J → ℝ) (acc : Fin m → ℝ) (p w : ℝ) :
    Fin (J + (m + 1) + 1) → ℝ :=
  hornerState y (Fin.append acc ![p]) w

/-- Extract input `y : Fin J → ℝ` from `s : Fin (J + (m + 1) + 1) → ℝ`. -/
def regY {J m : ℕ} (s : Fin (J + (m + 1) + 1) → ℝ) : Fin J → ℝ := hornerY s

/-- Extract running sum `acc : Fin m → ℝ` from `s : Fin (J + (m + 1) + 1) → ℝ`. -/
def regAcc {J m : ℕ} (s : Fin (J + (m + 1) + 1) → ℝ) : Fin m → ℝ :=
  fun k ↦ hornerAcc s (Fin.castAdd 1 k)

/-- Extract running product `p : ℝ` from `s : Fin (J + (m + 1) + 1) → ℝ`. -/
def regP {J m : ℕ} (s : Fin (J + (m + 1) + 1) → ℝ) : ℝ :=
  hornerAcc s (Fin.natAdd m 0)

/-- Extract Horner scratch register `w : ℝ` from `s : Fin (J + (m + 1) + 1) → ℝ`. -/
def regW {J m : ℕ} (s : Fin (J + (m + 1) + 1) → ℝ) : ℝ := hornerW s

@[simp] lemma regY_regState {J m : ℕ} (y : Fin J → ℝ) (acc : Fin m → ℝ) (p w : ℝ) :
    regY (regState y acc p w) = y := by simp [regY, regState]

@[simp] lemma regAcc_regState {J m : ℕ} (y : Fin J → ℝ) (acc : Fin m → ℝ) (p w : ℝ) :
    regAcc (regState y acc p w) = acc := by ext k; simp [regAcc, regState]

@[simp] lemma regP_regState {J m : ℕ} (y : Fin J → ℝ) (acc : Fin m → ℝ) (p w : ℝ) :
    regP (regState y acc p w) = p := by simp [regP, regState]

@[simp] lemma regW_regState {J m : ℕ} (y : Fin J → ℝ) (acc : Fin m → ℝ) (p w : ℝ) :
    regW (regState y acc p w) = w := by simp [regW, regState]

private lemma hornerAcc_eq_append {J m : ℕ} (s : Fin (J + (m + 1) + 1) → ℝ) :
    hornerAcc s = Fin.append (regAcc s) ![regP s] := by
  have hp : (![regP s] : Fin 1 → ℝ) = fun q : Fin 1 ↦ hornerAcc s (Fin.natAdd m q) := by
    ext q; fin_cases q; rfl
  change _ = Fin.append (fun k ↦ hornerAcc s (Fin.castAdd 1 k)) ![regP s]
  rw [hp]
  exact (split_fin_append (hornerAcc s)).symm

private lemma continuous_regState_mk {X : Type*} [TopologicalSpace X] {J m : ℕ}
    {fy : X → Fin J → ℝ} {facc : X → Fin m → ℝ} {fp fw : X → ℝ}
    (hy : Continuous fy) (hacc : Continuous facc) (hp : Continuous fp) (hw : Continuous fw) :
    Continuous (fun x ↦ regState (fy x) (facc x) (fp x) (fw x)) :=
  continuous_hornerState_mk hy (continuous_fin_append hacc (continuous_singleton_vec hp)) hw

private lemma continuous_regY (J m : ℕ) : Continuous (regY (J := J) (m := m)) :=
  continuous_hornerY J (m + 1)

private lemma continuous_regAcc (J m : ℕ) : Continuous (regAcc (J := J) (m := m)) :=
  continuous_pi fun k ↦ (continuous_apply (Fin.castAdd 1 k)).comp (continuous_hornerAcc J (m + 1))

private lemma continuous_regP (J m : ℕ) : Continuous (regP (J := J) (m := m)) :=
  (continuous_apply (Fin.natAdd m 0)).comp (continuous_hornerAcc J (m + 1))

private lemma continuous_regW (J m : ℕ) : Continuous (regW (J := J) (m := m)) :=
  continuous_hornerW J (m + 1)

/-- Ideal product-update map `(y, acc, p, w) ↦ (y, acc, p * w, 0)` on `ℝ^{J + (m + 1) + 1}`. -/
def prodUpdateMap (J m : ℕ) (s : Fin (J + (m + 1) + 1) → ℝ) : Fin (J + (m + 1) + 1) → ℝ :=
  regState (regY s) (regAcc s) (regP s * regW s) 0

private lemma continuous_prodUpdateMap (J m : ℕ) : Continuous (prodUpdateMap J m) :=
  continuous_regState_mk (continuous_regY J m) (continuous_regAcc J m)
    ((continuous_regP J m).mul (continuous_regW J m)) continuous_const

/-- Selection of `(y, acc)` followed by `(p, w)` from `Fin (J + (m + 1) + 1)`. -/
def prodSelectCol (J m : ℕ) : Fin ((J + m) + 2) → Fin (J + (m + 1) + 1) :=
  Fin.addCases
    (Fin.addCases
      (fun j : Fin J ↦ Fin.castAdd 1 (Fin.castAdd (m + 1) j))
      (fun k : Fin m ↦ Fin.castAdd 1 (Fin.natAdd J (Fin.castAdd 1 k))))
    ![Fin.castAdd 1 (Fin.natAdd J (Fin.natAdd m 0)), Fin.natAdd (J + (m + 1)) 0]

/-- Zero-padding matrix mapping `(y, acc, pw) ∈ ℝ^{(J + m) + 1}` to `(y, acc, pw, 0)`. -/
def prodPadMatrix (J m : ℕ) : Matrix (Fin (J + (m + 1) + 1)) (Fin ((J + m) + 1)) ℝ :=
  Matrix.of fun r c ↦
    Fin.addCases
      (Fin.addCases
        (fun j : Fin J ↦ if c = Fin.castAdd 1 (Fin.castAdd m j) then (1 : ℝ) else 0)
        (Fin.addCases
          (fun k : Fin m ↦ if c = Fin.castAdd 1 (Fin.natAdd J k) then (1 : ℝ) else 0)
          (fun _ : Fin 1 ↦ if c = Fin.natAdd (J + m) 0 then (1 : ℝ) else 0)))
      (fun _ : Fin 1 ↦ 0) r

private noncomputable def prodUpdateNet (J m : ℕ) (h : ℝ) :
    Net (J + (m + 1) + 1) (J + (m + 1) + 1) :=
  (Net.ofAffine ⟨prodPadMatrix J m, 0⟩).comp
    ((idMulParallelNet (J + m) h).comp
      (Net.ofAffine ⟨selectMatrix (prodSelectCol J m), 0⟩))

/-- Depth-2 product-update network `prodUpdateTanhANN J m h` on `ℝ^{J + (m + 1) + 1}` with
`length = 2` and `totalWidth ≤ J + m + 6`. -/
noncomputable def prodUpdateTanhANN (J m : ℕ) (h : ℝ) : ANN :=
  (prodUpdateNet J m h).net

@[simp, grind =]
lemma inDim_prodUpdateTanhANN (J m : ℕ) (h : ℝ) :
    (prodUpdateTanhANN J m h).inDim = J + (m + 1) + 1 :=
  (prodUpdateNet J m h).inDim_eq

@[simp, grind =]
lemma outDim_prodUpdateTanhANN (J m : ℕ) (h : ℝ) :
    (prodUpdateTanhANN J m h).outDim = J + (m + 1) + 1 :=
  (prodUpdateNet J m h).outDim_eq

@[simp, grind =]
lemma length_prodUpdateTanhANN (J m : ℕ) (h : ℝ) :
    (prodUpdateTanhANN J m h).length = 2 := by
  rw [prodUpdateTanhANN, prodUpdateNet, Net.length_comp, Net.length_comp,
    Net.length_ofAffine, Net.length_ofAffine]
  exact length_idMulParallelTanhANN (J + m) h

theorem totalWidth_prodUpdateTanhANN_le (J m : ℕ) (h : ℝ) :
    (prodUpdateTanhANN J m h).totalWidth ≤ J + m + 6 := by
  refine (Net.totalWidth_comp_le _ _).trans (max_le ?_ ?_)
  · refine (Net.totalWidth_comp_le _ _).trans (max_le ?_ ?_)
    · rw [Net.totalWidth_ofAffine]; omega
    · exact (totalWidth_idMulParallelTanhANN (J + m) h).trans_le (by omega)
  · rw [Net.totalWidth_ofAffine]; omega

/-- As `h → 0+`, `prodUpdateTanhANN J m h` converges uniformly on closed balls to
`prodUpdateMap J m`. -/
theorem tendstoUniformlyOn_prodUpdateTanhANN_closedBall (J m : ℕ) (R : ℝ) :
    TendstoUniformlyOn
      (fun h ↦ (prodUpdateTanhANN J m h).realizeAt Real.tanh
        (inDim_prodUpdateTanhANN J m h) (outDim_prodUpdateTanhANN J m h))
      (prodUpdateMap J m)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall (0 : Fin (J + (m + 1) + 1) → ℝ) R) := by
  let L_in : AffineLayer (J + (m + 1) + 1) ((J + m) + 2) := ⟨selectMatrix (prodSelectCol J m), 0⟩
  let L_out : AffineLayer ((J + m) + 1) (J + (m + 1) + 1) := ⟨prodPadMatrix J m, 0⟩
  have h1 := fun S : ℝ ↦
    tendstoUniformlyOn_net_comp_closedBall (idMulParallelNet (J + m)) (fun _ ↦ Net.ofAffine L_in)
      (tendstoUniformlyOn_idMulParallelTanhANN_closedBall (J + m))
      (tendstoUniformlyOn_ofAffine_closedBall L_in)
      (continuous_idMulParallelMap (J + m)) L_in.continuous_eval S
  have h2 := tendstoUniformlyOn_net_comp_closedBall
    (fun _ ↦ Net.ofAffine L_out)
    (fun h ↦ (idMulParallelNet (J + m) h).comp (Net.ofAffine L_in))
    (tendstoUniformlyOn_ofAffine_closedBall L_out) h1
    L_out.continuous_eval ((continuous_idMulParallelMap (J + m)).comp L_in.continuous_eval) R
  refine h2.congr_right fun s _ ↦ ?_
  dsimp only [L_out, L_in]
  ext r
  simp only [AffineLayer.eval_def, add_zero, mulVec_selectMatrix, prodPadMatrix,
    Matrix.mulVec, dotProduct, Matrix.of_apply, prodUpdateMap, regState, hornerState,
    idMulParallelMap]
  refine Fin.addCases (fun i ↦ ?_) (fun q ↦ ?_) r
  · refine Fin.addCases (fun _ ↦ ?_) (fun km1 ↦ ?_) i
    · simp [prodSelectCol, regY, hornerY]
    · refine Fin.addCases (fun _ ↦ ?_) (fun q1 ↦ ?_) km1
      · simp [prodSelectCol, regAcc, hornerAcc]
      · fin_cases q1
        simp [prodSelectCol, regP, regW, hornerAcc, hornerW]
  · fin_cases q
    simp

/-! #### Accumulation-and-Reset Step and Initial `p := 1` Reset -/

/-- Ideal accumulation-and-reset map `(y, acc, p, w) ↦ (y, acc + p • γ, 1, 0)`. -/
def accResetMap (J m : ℕ) (γ : Fin m → ℝ) (s : Fin (J + (m + 1) + 1) → ℝ) :
    Fin (J + (m + 1) + 1) → ℝ :=
  regState (regY s) (fun k ↦ regAcc s k + regP s * γ k) 1 0

private lemma continuous_accResetMap (J m : ℕ) (γ : Fin m → ℝ) :
    Continuous (accResetMap J m γ) :=
  continuous_regState_mk (continuous_regY J m)
    (continuous_pi fun k ↦
      ((continuous_apply k).comp (continuous_regAcc J m)).add
        ((continuous_regP J m).mul continuous_const))
    continuous_const continuous_const

/-- Affine layer realizing `accResetMap J m γ` directly on `ℝ^{J + (m + 1) + 1}`. -/
def accResetLayer (J m : ℕ) (γ : Fin m → ℝ) :
    AffineLayer (J + (m + 1) + 1) (J + (m + 1) + 1) where
  weight := Matrix.of fun r c ↦
    Fin.addCases
      (Fin.addCases
        (fun j : Fin J ↦ if c = Fin.castAdd 1 (Fin.castAdd (m + 1) j) then (1 : ℝ) else 0)
        (Fin.addCases
          (fun k : Fin m ↦
            (if c = Fin.castAdd 1 (Fin.natAdd J (Fin.castAdd 1 k)) then (1 : ℝ) else 0) +
              (if c = Fin.castAdd 1 (Fin.natAdd J (Fin.natAdd m 0)) then γ k else 0))
          (fun _ : Fin 1 ↦ 0)))
      (fun _ : Fin 1 ↦ 0) r
  bias := regState 0 0 1 0

private lemma eval_accResetLayer (J m : ℕ) (γ : Fin m → ℝ) (s : Fin (J + (m + 1) + 1) → ℝ) :
    (accResetLayer J m γ).eval s = accResetMap J m γ s := by
  ext r
  simp only [accResetLayer, AffineLayer.eval_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.add_apply, accResetMap, regState, hornerState]
  refine Fin.addCases (fun i ↦ ?_) (fun q ↦ ?_) r
  · refine Fin.addCases (fun _ ↦ ?_) (fun km1 ↦ ?_) i
    · simp [regY, hornerY]
    · refine Fin.addCases (fun k ↦ ?_) (fun q1 ↦ ?_) km1
      · simp only [Fin.addCases_left, Fin.addCases_right, add_mul, Finset.sum_add_distrib,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Fin.append_left, Fin.append_right, Pi.zero_apply, add_zero, regAcc, regP, hornerAcc]
        ring
      · fin_cases q1; simp
  · fin_cases q; simp

private noncomputable def accResetNet (J m : ℕ) (γ : Fin m → ℝ) (h : ℝ) :
    Net (J + (m + 1) + 1) (J + (m + 1) + 1) :=
  (Net.ofAffine (accResetLayer J m γ)).comp ⟨idTanhANN (J + (m + 1) + 1) h, rfl, rfl⟩

/-- Depth-2 `Real.tanh` accumulation-and-reset network `accResetTanhANN J m γ h` with `length = 2`
and `totalWidth ≤ J + m + 6`. -/
noncomputable def accResetTanhANN (J m : ℕ) (γ : Fin m → ℝ) (h : ℝ) : ANN :=
  (accResetNet J m γ h).net

@[simp, grind =]
lemma inDim_accResetTanhANN (J m : ℕ) (γ : Fin m → ℝ) (h : ℝ) :
    (accResetTanhANN J m γ h).inDim = J + (m + 1) + 1 := by rfl

@[simp, grind =]
lemma outDim_accResetTanhANN (J m : ℕ) (γ : Fin m → ℝ) (h : ℝ) :
    (accResetTanhANN J m γ h).outDim = J + (m + 1) + 1 := by rfl

@[simp, grind =]
lemma length_accResetTanhANN (J m : ℕ) (γ : Fin m → ℝ) (h : ℝ) :
    (accResetTanhANN J m γ h).length = 2 := by
  rw [accResetTanhANN, accResetNet, Net.length_comp, Net.length_ofAffine]
  exact length_idTanhANN (J + (m + 1) + 1) h

theorem totalWidth_accResetTanhANN_le (J m : ℕ) (γ : Fin m → ℝ) (h : ℝ) :
    (accResetTanhANN J m γ h).totalWidth ≤ J + m + 6 := by
  refine (Net.totalWidth_comp_le _ _).trans (max_le ?_ ?_)
  · exact (totalWidth_idTanhANN (J + (m + 1) + 1) h).trans_le (by omega)
  · rw [Net.totalWidth_ofAffine]; omega

/-- As `h → 0+`, `accResetTanhANN J m γ h` converges uniformly on closed balls to
`accResetMap J m γ`. -/
theorem tendstoUniformlyOn_accResetTanhANN_closedBall (J m : ℕ) (γ : Fin m → ℝ) (R : ℝ) :
    TendstoUniformlyOn
      (fun h ↦ (accResetTanhANN J m γ h).realizeAt Real.tanh
        (inDim_accResetTanhANN J m γ h) (outDim_accResetTanhANN J m γ h))
      (accResetMap J m γ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall (0 : Fin (J + (m + 1) + 1) → ℝ) R) := by
  have hcomp := tendstoUniformlyOn_net_comp_closedBall
    (fun _ ↦ Net.ofAffine (accResetLayer J m γ))
    (fun h ↦ ⟨idTanhANN (J + (m + 1) + 1) h, rfl, rfl⟩)
    (tendstoUniformlyOn_ofAffine_closedBall (accResetLayer J m γ))
    (tendstoUniformlyOn_idTanhANN_closedBall (J + (m + 1) + 1))
    (accResetLayer J m γ).continuous_eval continuous_id R
  refine hcomp.congr_right fun s _ ↦ ?_
  exact eval_accResetLayer J m γ s

/-- Single-layer affine reset setting `p := 1` and `w := 0` while preserving `(y, acc)`. -/
def resetProdOneLayer (J m : ℕ) : AffineLayer (J + (m + 1) + 1) (J + (m + 1) + 1) where
  weight := Matrix.of fun r c ↦
    Fin.addCases
      (Fin.addCases
        (fun j : Fin J ↦ if c = Fin.castAdd 1 (Fin.castAdd (m + 1) j) then (1 : ℝ) else 0)
        (Fin.addCases
          (fun k : Fin m ↦
            if c = Fin.castAdd 1 (Fin.natAdd J (Fin.castAdd 1 k)) then (1 : ℝ) else 0)
          (fun _ : Fin 1 ↦ 0)))
      (fun _ : Fin 1 ↦ 0) r
  bias := regState 0 0 1 0

private lemma eval_resetProdOneLayer (J m : ℕ) (s : Fin (J + (m + 1) + 1) → ℝ) :
    (resetProdOneLayer J m).eval s = regState (regY s) (regAcc s) 1 0 := by
  ext r
  simp only [resetProdOneLayer, AffineLayer.eval_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.add_apply, regState, hornerState]
  refine Fin.addCases (fun i ↦ ?_) (fun q ↦ ?_) r
  · refine Fin.addCases (fun _ ↦ by simp [regY, hornerY]) (fun km1 ↦ ?_) i
    exact Fin.addCases (fun _ ↦ by simp [regAcc, hornerAcc])
      (fun q1 ↦ by fin_cases q1; simp) km1
  · fin_cases q; simp

/-! #### Single-Multi-Index Chebyshev Factor Product and Accumulation -/

/-- Canonical list of active coordinates `{j : Fin J | ν j ≠ 0}`. -/
def activeCoords {J : ℕ} (ν : Fin J → ℕ) : List (Fin J) :=
  (List.finRange J).filter fun j ↦ decide (ν j ≠ 0)

/-- Number of depth-2 register steps used to evaluate and accumulate a multi-index `ν` over a
coordinate list `l`. -/
def listTermSteps {J : ℕ} (ν : Fin J → ℕ) : List (Fin J) → ℕ
  | [] => 1
  | j :: rest => max (ν j) 1 + 1 + listTermSteps ν rest

/-- Total number of depth-2 register steps for multi-index `ν`. -/
def multiIndexSteps {J : ℕ} (ν : Fin J → ℕ) : ℕ :=
  listTermSteps ν (activeCoords ν)

theorem multiIndexSteps_pos {J : ℕ} (ν : Fin J → ℕ) : 1 ≤ multiIndexSteps ν := by
  unfold multiIndexSteps
  induction activeCoords ν with
  | nil => simp [listTermSteps]
  | cons _ _ ih => simp only [listTermSteps]; omega

private lemma sum_filter_le_sum {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tail ih =>
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      exact Nat.add_le_add_left ih (f a)
    · rw [List.filter_cons_of_neg hp, List.map_cons, List.sum_cons]
      exact ih.trans (Nat.le_add_left _ _)

private lemma list_map_prod_eq_finset_prod {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (f : α → ℝ) : (l.map f).prod = ∏ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a tail ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, htail⟩
    simp [ha, ih htail]

private lemma list_map_sum_eq_finset_sum {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (f : α → ℝ) : (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a tail ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, htail⟩
    simp [ha, ih htail]

/-- Evaluating and accumulating a single multi-index `ν` uses at most `2 * (∑ j, ν j) + 1`
register steps. -/
theorem multiIndexSteps_le {J : ℕ} (ν : Fin J → ℕ) :
    multiIndexSteps ν ≤ 2 * (∑ j : Fin J, ν j) + 1 := by
  have hlist : ∀ l : List (Fin J), (∀ j ∈ l, ν j ≠ 0) →
      listTermSteps ν l ≤ (l.map fun j ↦ 2 * ν j).sum + 1 := by
    intro l hl
    induction l with
    | nil => simp [listTermSteps]
    | cons j rest ih =>
      have hj : 1 ≤ ν j := Nat.one_le_iff_ne_zero.mpr (hl j List.mem_cons_self)
      have hrest := ih fun i hi ↦ hl i (List.mem_cons_of_mem j hi)
      simp only [listTermSteps, List.map_cons, List.sum_cons]
      omega
  have hact : ∀ j ∈ activeCoords ν, ν j ≠ 0 := fun j hj ↦ by
    simpa [activeCoords] using (List.mem_filter.mp hj).2
  calc multiIndexSteps ν
      ≤ ((activeCoords ν).map fun j ↦ 2 * ν j).sum + 1 := hlist (activeCoords ν) hact
    _ ≤ ((List.finRange J).map fun j ↦ 2 * ν j).sum + 1 :=
        Nat.add_le_add_right (sum_filter_le_sum (List.finRange J) _ _) 1
    _ = (∑ j : Fin J, 2 * ν j) + 1 := by rw [Fin.sum_univ_def]
    _ = 2 * (∑ j : Fin J, ν j) + 1 := by rw [Finset.mul_sum]

private noncomputable def chebyshevCoordNet (J m : ℕ) (j : Fin J) (d : ℕ) (h : ℝ) :
    Net (J + m + 1) (J + m + 1) :=
  ⟨chebyshevCoordTanhANN J m j d h,
    inDim_chebyshevCoordTanhANN J m j d h, outDim_chebyshevCoordTanhANN J m j d h⟩

private noncomputable def termFromListNet (J m : ℕ) (ν : Fin J → ℕ) (γ : Fin m → ℝ) :
    List (Fin J) → ℝ → Net (J + (m + 1) + 1) (J + (m + 1) + 1)
  | [], h => accResetNet J m γ h
  | j :: rest, h =>
      (termFromListNet J m ν γ rest h).comp
        ((prodUpdateNet J m h).comp (chebyshevCoordNet J (m + 1) j (max (ν j) 1) h))

private lemma length_termFromListNet (J m : ℕ) (ν : Fin J → ℕ) (γ : Fin m → ℝ)
    (l : List (Fin J)) (h : ℝ) :
    (termFromListNet J m ν γ l h).net.length = listTermSteps ν l + 1 := by
  induction l with
  | nil =>
    rw [termFromListNet, listTermSteps]
    exact length_accResetTanhANN J m γ h
  | cons j rest ih =>
    rw [termFromListNet, listTermSteps, Net.length_comp, Net.length_comp, ih]
    have hp := length_prodUpdateTanhANN J m h
    have hc := length_chebyshevCoordTanhANN J (m + 1) j (le_max_right (ν j) 1) h
    change (listTermSteps ν rest + 1) +
      ((prodUpdateTanhANN J m h).length +
        (chebyshevCoordTanhANN J (m + 1) j (max (ν j) 1) h).length - 1) - 1 = _
    omega

private lemma totalWidth_termFromListNet_le (J m : ℕ) (ν : Fin J → ℕ) (γ : Fin m → ℝ)
    (l : List (Fin J)) (h : ℝ) :
    (termFromListNet J m ν γ l h).net.totalWidth ≤ J + m + 6 := by
  induction l with
  | nil => exact totalWidth_accResetTanhANN_le J m γ h
  | cons j rest ih =>
    refine (Net.totalWidth_comp_le _ _).trans (max_le ?_ ih)
    refine (Net.totalWidth_comp_le _ _).trans (max_le ?_ (totalWidth_prodUpdateTanhANN_le J m h))
    exact (totalWidth_chebyshevCoordTanhANN_le J (m + 1) j (max (ν j) 1) h).trans (by omega)

/-- Product of univariate Chebyshev factors over a list `l` of coordinates. -/
noncomputable def chebyshevListProd {J : ℕ} (ν : Fin J → ℕ) (l : List (Fin J)) (y : Fin J → ℝ) :
    ℝ :=
  (l.map fun j ↦ (Polynomial.Chebyshev.T ℝ (max (ν j) 1)).eval (y j)).prod

private lemma continuous_chebyshevListProd {J : ℕ} (ν : Fin J → ℕ) (l : List (Fin J)) :
    Continuous (chebyshevListProd ν l) := by
  induction l with
  | nil =>
    have h : chebyshevListProd ν [] = fun _ ↦ 1 := rfl
    rw [h]; exact continuous_const
  | cons j rest ih =>
    have h : chebyshevListProd ν (j :: rest) = fun y ↦
        (Polynomial.Chebyshev.T ℝ (max (ν j) 1)).eval (y j) * chebyshevListProd ν rest y := rfl
    rw [h]
    exact ((continuous_poly_eval _).comp (continuous_apply j)).mul ih

private lemma continuous_termFromListMap (J m : ℕ) (ν : Fin J → ℕ) (γ : Fin m → ℝ)
    (l : List (Fin J)) :
    Continuous (fun s : Fin (J + (m + 1) + 1) → ℝ ↦
      regState (regY s)
        (fun k ↦ regAcc s k + (regP s * chebyshevListProd ν l (regY s)) * γ k) 1 0) :=
  continuous_regState_mk (continuous_regY J m)
    (continuous_pi fun k ↦
      ((continuous_apply k).comp (continuous_regAcc J m)).add
        (((continuous_regP J m).mul
          ((continuous_chebyshevListProd ν l).comp (continuous_regY J m))).mul continuous_const))
    continuous_const continuous_const

private lemma tendstoUniformlyOn_termFromListNet_closedBall (J m : ℕ) (ν : Fin J → ℕ)
    (γ : Fin m → ℝ) (l : List (Fin J)) (R : ℝ) :
    TendstoUniformlyOn (fun h ↦ (termFromListNet J m ν γ l h).eval)
      (fun s ↦ regState (regY s)
        (fun k ↦ regAcc s k + (regP s * chebyshevListProd ν l (regY s)) * γ k) 1 0)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall (0 : Fin (J + (m + 1) + 1) → ℝ) R) := by
  induction l generalizing R with
  | nil =>
    refine (tendstoUniformlyOn_accResetTanhANN_closedBall J m γ R).congr_right fun s _ ↦ ?_
    simp [accResetMap, chebyshevListProd]
  | cons j rest ih =>
    let d := max (ν j) 1
    have hd : 1 ≤ d := le_max_right (ν j) 1
    have hcheb_cont : Continuous (fun s : Fin (J + (m + 1) + 1) → ℝ ↦
        hornerState (hornerY s) (hornerAcc s)
          ((Polynomial.Chebyshev.T ℝ d).eval (hornerY s j))) :=
      continuous_hornerState_mk (continuous_hornerY J (m + 1)) (continuous_hornerAcc J (m + 1))
        ((continuous_poly_eval _).comp ((continuous_apply j).comp (continuous_hornerY J (m + 1))))
    have h1 := fun S : ℝ ↦
      tendstoUniformlyOn_net_comp_closedBall
        (prodUpdateNet J m) (chebyshevCoordNet J (m + 1) j d)
        (tendstoUniformlyOn_prodUpdateTanhANN_closedBall J m)
        (tendstoUniformlyOn_chebyshevCoordTanhANN_closedBall J (m + 1) j hd)
        (continuous_prodUpdateMap J m) hcheb_cont S
    have h2 := tendstoUniformlyOn_net_comp_closedBall
      (termFromListNet J m ν γ rest)
      (fun h ↦ (prodUpdateNet J m h).comp (chebyshevCoordNet J (m + 1) j d h))
      ih h1
      (continuous_termFromListMap J m ν γ rest)
      ((continuous_prodUpdateMap J m).comp hcheb_cont) R
    refine h2.congr_right fun s _ ↦ ?_
    dsimp only
    have hmid : hornerState (hornerY s) (hornerAcc s)
        ((Polynomial.Chebyshev.T ℝ d).eval (hornerY s j)) =
        regState (regY s) (regAcc s) (regP s)
          ((Polynomial.Chebyshev.T ℝ d).eval (regY s j)) := by
      rw [regState, ← hornerAcc_eq_append s, regY]
    rw [hmid]
    simp [prodUpdateMap, chebyshevListProd, d, mul_assoc]

private lemma chebyshevListProd_activeCoords {J : ℕ} (ν : Fin J → ℕ) (y : Fin J → ℝ) :
    chebyshevListProd ν (activeCoords ν) y =
      ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j) := by
  let S : Finset (Fin J) := Finset.univ.filter fun j ↦ ν j ≠ 0
  have hnodup : (activeCoords ν).Nodup := (List.nodup_finRange J).filter _
  have htoFinset : (activeCoords ν).toFinset = S := by
    ext j; simp [activeCoords, S]
  rw [chebyshevListProd, list_map_prod_eq_finset_prod hnodup, htoFinset]
  have hmax : ∏ j ∈ S, (Polynomial.Chebyshev.T ℝ (max (ν j) 1)).eval (y j) =
      ∏ j ∈ S, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj1 : (1 : ℤ) ≤ (ν j : ℤ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hj).2
    rw [max_eq_left hj1]
  rw [hmax]
  refine Finset.prod_subset (Finset.filter_subset _ _) fun j _ hjnot ↦ ?_
  have hj0 : ν j = 0 := by simpa [S] using hjnot
  simp [hj0]

private noncomputable def multiIndexTermNet (J m : ℕ) (ν : Fin J → ℕ) (γ : Fin m → ℝ) (h : ℝ) :
    Net (J + (m + 1) + 1) (J + (m + 1) + 1) :=
  (termFromListNet J m ν γ (activeCoords ν) h).comp (Net.ofAffine (resetProdOneLayer J m))

/-- Network evaluating `∏ j, T_{ν j}(y j)` across `{j | ν j ≠ 0}` and adding `c ν` into `acc` on
`ℝ^{J + (m + 1) + 1}` in `multiIndexSteps ν ≤ 2 * (∑ j, ν j) + 1` steps. -/
noncomputable def multiIndexTermTanhANN (J m : ℕ) (ν : Fin J → ℕ) (γ : Fin m → ℝ) (h : ℝ) : ANN :=
  (multiIndexTermNet J m ν γ h).net

@[simp, grind =]
lemma inDim_multiIndexTermTanhANN (J m : ℕ) (ν : Fin J → ℕ) (γ : Fin m → ℝ) (h : ℝ) :
    (multiIndexTermTanhANN J m ν γ h).inDim = J + (m + 1) + 1 := by rfl

@[simp, grind =]
lemma outDim_multiIndexTermTanhANN (J m : ℕ) (ν : Fin J → ℕ) (γ : Fin m → ℝ) (h : ℝ) :
    (multiIndexTermTanhANN J m ν γ h).outDim = J + (m + 1) + 1 :=
  (multiIndexTermNet J m ν γ h).outDim_eq

/-- Depth of `multiIndexTermTanhANN` equals `multiIndexSteps ν + 1`. -/
theorem length_multiIndexTermTanhANN (J m : ℕ) (ν : Fin J → ℕ) (γ : Fin m → ℝ) (h : ℝ) :
    (multiIndexTermTanhANN J m ν γ h).length = multiIndexSteps ν + 1 := by
  rw [multiIndexTermTanhANN, multiIndexTermNet, Net.length_comp,
    length_termFromListNet, Net.length_ofAffine]
  rfl

/-- Total width of `multiIndexTermTanhANN` is at most `J + m + 6`. -/
theorem totalWidth_multiIndexTermTanhANN_le (J m : ℕ) (ν : Fin J → ℕ) (γ : Fin m → ℝ) (h : ℝ) :
    (multiIndexTermTanhANN J m ν γ h).totalWidth ≤ J + m + 6 := by
  refine (Net.totalWidth_comp_le _ _).trans (max_le ?_ ?_)
  · rw [Net.totalWidth_ofAffine]; omega
  · exact totalWidth_termFromListNet_le J m ν γ (activeCoords ν) h

/-- Ideal single-multi-index update map adding `(∏ j, T_{ν j}(y j)) • γ` to `acc`. -/
noncomputable def multiIndexTermMap (J m : ℕ) (ν : Fin J → ℕ) (γ : Fin m → ℝ)
    (s : Fin (J + (m + 1) + 1) → ℝ) : Fin (J + (m + 1) + 1) → ℝ :=
  regState (regY s)
    (fun k ↦ regAcc s k +
      (∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (regY s j)) * γ k) 1 0

private lemma continuous_multiIndexTermMap (J m : ℕ) (ν : Fin J → ℕ) (γ : Fin m → ℝ) :
    Continuous (multiIndexTermMap J m ν γ) := by
  have heq : multiIndexTermMap J m ν γ =
      (fun s : Fin (J + (m + 1) + 1) → ℝ ↦
        regState (regY s)
          (fun k ↦ regAcc s k +
            (regP s * chebyshevListProd ν (activeCoords ν) (regY s)) * γ k) 1 0) ∘
        (resetProdOneLayer J m).eval := by
    ext s r
    simp [multiIndexTermMap, eval_resetProdOneLayer, chebyshevListProd_activeCoords]
  rw [heq]
  exact (continuous_termFromListMap J m ν γ (activeCoords ν)).comp
    (resetProdOneLayer J m).continuous_eval

/-- As `h → 0+`, `multiIndexTermTanhANN J m ν γ h` converges uniformly on closed balls to
`multiIndexTermMap J m ν γ`. -/
theorem tendstoUniformlyOn_multiIndexTermTanhANN_closedBall (J m : ℕ) (ν : Fin J → ℕ)
    (γ : Fin m → ℝ) (R : ℝ) :
    TendstoUniformlyOn
      (fun h ↦ (multiIndexTermTanhANN J m ν γ h).realizeAt Real.tanh
        (inDim_multiIndexTermTanhANN J m ν γ h) (outDim_multiIndexTermTanhANN J m ν γ h))
      (multiIndexTermMap J m ν γ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall (0 : Fin (J + (m + 1) + 1) → ℝ) R) := by
  have hcomp := tendstoUniformlyOn_net_comp_closedBall
    (termFromListNet J m ν γ (activeCoords ν))
    (fun _ ↦ Net.ofAffine (resetProdOneLayer J m))
    (tendstoUniformlyOn_termFromListNet_closedBall J m ν γ (activeCoords ν))
    (tendstoUniformlyOn_ofAffine_closedBall (resetProdOneLayer J m))
    (continuous_termFromListMap J m ν γ (activeCoords ν))
    (resetProdOneLayer J m).continuous_eval R
  refine hcomp.congr_right fun s _ ↦ ?_
  dsimp only
  simp [multiIndexTermMap, eval_resetProdOneLayer, chebyshevListProd_activeCoords]

/-! ### 5. Sequencing Over `Λ` and Main Sparse Chebyshev Approximation Theorem -/

/-- Initial affine embedding `y ↦ regState y 0 1 0` from `ℝ^J` to `ℝ^{J + (m + 1) + 1}`. -/
def initRegLayer (J m : ℕ) : AffineLayer J (J + (m + 1) + 1) where
  weight := Matrix.of fun r j ↦
    Fin.addCases
      (Fin.addCases (fun i : Fin J ↦ if j = i then (1 : ℝ) else 0) (fun _ : Fin (m + 1) ↦ 0))
      (fun _ : Fin 1 ↦ 0) r
  bias := regState 0 0 1 0

private lemma eval_initRegLayer (J m : ℕ) (y : Fin J → ℝ) :
    (initRegLayer J m).eval y = regState y 0 1 0 := by
  ext r
  simp only [initRegLayer, AffineLayer.eval_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.add_apply, regState, hornerState]
  refine Fin.addCases (fun i ↦ ?_) (fun q ↦ ?_) r
  · refine Fin.addCases (fun _ ↦ by simp) (fun km1 ↦ ?_) i
    exact Fin.addCases (fun _ ↦ by simp) (fun q1 ↦ by fin_cases q1; simp) km1
  · fin_cases q; simp

/-- Final readout layer `s ↦ regAcc s` projecting `ℝ^{J + (m + 1) + 1}` onto `ℝ^m`. -/
def readoutAccLayer (J m : ℕ) : AffineLayer (J + (m + 1) + 1) m where
  weight := selectMatrix fun k : Fin m ↦ Fin.castAdd 1 (Fin.natAdd J (Fin.castAdd 1 k))
  bias := 0

private lemma eval_readoutAccLayer (J m : ℕ) (s : Fin (J + (m + 1) + 1) → ℝ) :
    (readoutAccLayer J m).eval s = regAcc s := by
  ext k
  simp [readoutAccLayer, regAcc, hornerAcc]

private noncomputable def multiIndexChainNet (J m : ℕ) (c : (Fin J → ℕ) → Fin m → ℝ) :
    (ν : Fin J → ℕ) → List (Fin J → ℕ) → ℝ → Net (J + (m + 1) + 1) (J + (m + 1) + 1)
  | ν, [], h => multiIndexTermNet J m ν (c ν) h
  | ν, ν' :: rest, h =>
      (multiIndexChainNet J m c ν' rest h).comp (multiIndexTermNet J m ν (c ν) h)

private lemma length_multiIndexChainNet (J m : ℕ) (c : (Fin J → ℕ) → Fin m → ℝ)
    (ν : Fin J → ℕ) (rest : List (Fin J → ℕ)) (h : ℝ) :
    (multiIndexChainNet J m c ν rest h).net.length =
      1 + ((ν :: rest).map multiIndexSteps).sum := by
  induction rest generalizing ν with
  | nil =>
    rw [multiIndexChainNet]
    have hl := length_multiIndexTermTanhANN J m ν (c ν) h
    change (multiIndexTermTanhANN J m ν (c ν) h).length = _
    simp only [hl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  | cons ν' tail ih =>
    rw [multiIndexChainNet, Net.length_comp, ih ν']
    have hl := length_multiIndexTermTanhANN J m ν (c ν) h
    have hpos := multiIndexSteps_pos ν'
    change (1 + ((ν' :: tail).map multiIndexSteps).sum) +
      (multiIndexTermTanhANN J m ν (c ν) h).length - 1 = _
    simp only [hl, List.map_cons, List.sum_cons]
    omega

private lemma totalWidth_multiIndexChainNet_le (J m : ℕ) (c : (Fin J → ℕ) → Fin m → ℝ)
    (ν : Fin J → ℕ) (rest : List (Fin J → ℕ)) (h : ℝ) :
    (multiIndexChainNet J m c ν rest h).net.totalWidth ≤ J + m + 6 := by
  induction rest generalizing ν with
  | nil => exact totalWidth_multiIndexTermTanhANN_le J m ν (c ν) h
  | cons ν' tail ih =>
    exact (Net.totalWidth_comp_le _ _).trans
      (max_le (totalWidth_multiIndexTermTanhANN_le J m ν (c ν) h) (ih ν'))

/-- Sum of Chebyshev terms over a list `L : List (Fin J → ℕ)`. -/
noncomputable def chebyshevListSum {J m : ℕ} (c : (Fin J → ℕ) → Fin m → ℝ)
    (L : List (Fin J → ℕ)) (y : Fin J → ℝ) (k : Fin m) : ℝ :=
  (L.map fun ν ↦ c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j)).sum

private lemma continuous_chebyshevListSum {J m : ℕ} (c : (Fin J → ℕ) → Fin m → ℝ)
    (L : List (Fin J → ℕ)) (k : Fin m) :
    Continuous (fun y : Fin J → ℝ ↦ chebyshevListSum c L y k) := by
  induction L with
  | nil =>
    have h : (fun y : Fin J → ℝ ↦ chebyshevListSum c [] y k) = fun _ ↦ 0 := rfl
    rw [h]; exact continuous_const
  | cons ν rest ih =>
    have h : (fun y : Fin J → ℝ ↦ chebyshevListSum c (ν :: rest) y k) = fun y ↦
        (c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j)) +
          chebyshevListSum c rest y k := rfl
    rw [h]
    have hprod : Continuous (fun y : Fin J → ℝ ↦
        ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j)) := by
      have heq : (fun y : Fin J → ℝ ↦
          ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j)) =
          chebyshevListProd ν (activeCoords ν) := by
        ext y; exact (chebyshevListProd_activeCoords ν y).symm
      rw [heq]
      exact continuous_chebyshevListProd ν (activeCoords ν)
    exact (continuous_const.mul hprod).add ih

private lemma continuous_chainMap (J m : ℕ) (c : (Fin J → ℕ) → Fin m → ℝ)
    (L : List (Fin J → ℕ)) :
    Continuous (fun s : Fin (J + (m + 1) + 1) → ℝ ↦
      regState (regY s) (fun k ↦ regAcc s k + chebyshevListSum c L (regY s) k) 1 0) :=
  continuous_regState_mk (continuous_regY J m)
    (continuous_pi fun k ↦
      ((continuous_apply k).comp (continuous_regAcc J m)).add
        ((continuous_chebyshevListSum c L k).comp (continuous_regY J m)))
    continuous_const continuous_const

private lemma tendstoUniformlyOn_multiIndexChainNet_closedBall (J m : ℕ)
    (c : (Fin J → ℕ) → Fin m → ℝ) (ν : Fin J → ℕ) (rest : List (Fin J → ℕ)) (R : ℝ) :
    TendstoUniformlyOn (fun h ↦ (multiIndexChainNet J m c ν rest h).eval)
      (fun s ↦ regState (regY s)
        (fun k ↦ regAcc s k + chebyshevListSum c (ν :: rest) (regY s) k) 1 0)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall (0 : Fin (J + (m + 1) + 1) → ℝ) R) := by
  induction rest generalizing ν R with
  | nil =>
    refine (tendstoUniformlyOn_multiIndexTermTanhANN_closedBall J m ν (c ν) R).congr_right
      fun s _ ↦ ?_
    simp [multiIndexTermMap, chebyshevListSum, mul_comm]
  | cons ν' tail ih =>
    have hcomp := tendstoUniformlyOn_net_comp_closedBall
      (multiIndexChainNet J m c ν' tail) (multiIndexTermNet J m ν (c ν))
      (ih ν') (tendstoUniformlyOn_multiIndexTermTanhANN_closedBall J m ν (c ν))
      (continuous_chainMap J m c (ν' :: tail))
      (continuous_multiIndexTermMap J m ν (c ν)) R
    refine hcomp.congr_right fun s _ ↦ ?_
    dsimp only
    simp [multiIndexTermMap, chebyshevListSum, add_assoc, mul_comm]

private lemma norm_toLp_le_mul_pi_norm {m : ℕ} (u : Fin m → ℝ) :
    ‖WithLp.toLp 2 u‖ ≤ (m + 1 : ℝ) * ‖u‖ := by
  have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ ((m + 1 : ℝ) * ‖u‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin m, (WithLp.toLp 2 u).ofLp i ^ 2
        = ∑ i : Fin m, ‖u i‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _ : Fin m, ‖u‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
      _ = (m : ℝ) * ‖u‖ ^ 2 := by simp
      _ ≤ (m + 1 : ℝ) ^ 2 * ‖u‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith
      _ = ((m + 1 : ℝ) * ‖u‖) ^ 2 := by ring
  have h1 : 0 ≤ ‖WithLp.toLp 2 u‖ := norm_nonneg _
  have h2 : 0 ≤ (m + 1 : ℝ) * ‖u‖ := by positivity
  nlinarith

private lemma sum_map_le_length_mul {α : Type*} (L : List α) (f : α → ℕ) (B : ℕ)
    (hf : ∀ x ∈ L, f x ≤ B) : (L.map f).sum ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a tail ih =>
    have ha : f a ≤ B := hf a List.mem_cons_self
    have htail : (tail.map f).sum ≤ tail.length * B :=
      ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc f a + (tail.map f).sum ≤ B + tail.length * B := Nat.add_le_add ha htail
      _ = (tail.length + 1) * B := by ring

/-- **Constant-Overhead Width `tanh` Emulation of Sparse Multivariate Chebyshev Sums**:
for any input dimension `J`, output dimension `m`, sparsity/degree bound `n ≥ 1`, finite multi-index
set `Λ ⊆ (Fin J → ℕ)` with `Λ.card ≤ n` and `∀ ν ∈ Λ, ∑ j, ν j ≤ n`, vector coefficients
`c : (Fin J → ℕ) → Fin m → ℝ`, and `δ > 0`, there exists a `Real.tanh` neural network `Φ : ANN` with
`Φ.inDim = J`, `Φ.outDim = m`, depth `Φ.length ≤ 4 * n ^ 2 + 2` (independent of `J`, `m`, `c`,
`δ`), total width `Φ.totalWidth ≤ J + m + 6` (independent of `n`, `c`, `δ`), and uniform `ℓ²` error
at most `δ` across `[-1, 1]^J`. -/
theorem exists_tanhANN_chebyshevSum_approx (J m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (Λ : Finset (Fin J → ℕ)) (hcard : Λ.card ≤ n) (hdeg : ∀ ν ∈ Λ, ∑ j : Fin J, ν j ≤ n)
    (c : (Fin J → ℕ) → Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Φ : ANN) (hin : Φ.inDim = J) (hout : Φ.outDim = m),
      Φ.length ≤ 4 * n ^ 2 + 2 ∧
      Φ.totalWidth ≤ J + m + 6 ∧
      ∀ y ∈ Set.pi Set.univ (fun _ : Fin J ↦ Set.Icc (-1 : ℝ) 1),
        ‖WithLp.toLp 2 (Φ.realizeAt Real.tanh hin hout y) -
          WithLp.toLp 2 (fun k ↦
            ∑ ν ∈ Λ, c ν k *
              ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j))‖ ≤ δ := by
  cases hlist : Λ.toList with
  | nil =>
    have hΛ : Λ = ∅ := Finset.toList_eq_nil.mp hlist
    subst hΛ
    let Φ₀ : Net J m := Net.ofAffine ⟨0, 0⟩
    refine ⟨Φ₀.net, Φ₀.inDim_eq, Φ₀.outDim_eq, ?_, ?_, ?_⟩
    · rw [Net.length_ofAffine]
      nlinarith
    · rw [Net.totalWidth_ofAffine]
      omega
    · intro y _
      have hz : Φ₀.eval y = (fun _ ↦ 0) := by
        ext k; simp [Φ₀, Net.eval_ofAffine]
      change ‖WithLp.toLp 2 (Φ₀.eval y) - _‖ ≤ δ
      rw [hz]
      simpa using hδ.le
  | cons ν rest =>
    let fullNet : ℝ → Net J m := fun h ↦
      (Net.ofAffine (readoutAccLayer J m)).comp
        ((multiIndexChainNet J m c ν rest h).comp (Net.ofAffine (initRegLayer J m)))
    have hsum_steps : ((ν :: rest).map multiIndexSteps).sum ≤ (ν :: rest).length * (2 * n + 1) :=
      sum_map_le_length_mul (ν :: rest) multiIndexSteps (2 * n + 1) fun μ hμ ↦ by
        have hμΛ : μ ∈ Λ := Finset.mem_toList.mp (hlist ▸ hμ)
        exact (multiIndexSteps_le μ).trans (by have := hdeg μ hμΛ; omega)
    have hlen_list : (ν :: rest).length ≤ n := by
      rw [← hlist, Finset.length_toList]
      exact hcard
    have hlen_full : ∀ h, (fullNet h).net.length ≤ 4 * n ^ 2 + 2 := fun h ↦ by
      rw [Net.length_comp, Net.length_comp, Net.length_ofAffine, Net.length_ofAffine,
        length_multiIndexChainNet]
      have hsub : 1 + (1 + ((ν :: rest).map multiIndexSteps).sum + 1 - 1) - 1 =
          1 + ((ν :: rest).map multiIndexSteps).sum := by omega
      rw [hsub]
      have hmul : (ν :: rest).length * (2 * n + 1) ≤ n * (2 * n + 1) :=
        Nat.mul_le_mul_right (2 * n + 1) hlen_list
      nlinarith
    have hw_full : ∀ h, (fullNet h).net.totalWidth ≤ J + m + 6 := fun h ↦ by
      refine (Net.totalWidth_comp_le _ _).trans (max_le ?_ ?_)
      · refine (Net.totalWidth_comp_le _ _).trans
          (max_le ?_ (totalWidth_multiIndexChainNet_le J m c ν rest h))
        rw [Net.totalWidth_ofAffine]; omega
      · rw [Net.totalWidth_ofAffine]; omega
    let target : (Fin J → ℝ) → (Fin m → ℝ) := fun y k ↦
      ∑ μ ∈ Λ, c μ k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (μ j)).eval (y j)
    have htarget_eq : ∀ y : Fin J → ℝ,
        (fun k ↦ chebyshevListSum c (ν :: rest) y k) = target y := fun y ↦ by
      have hto : Λ.toList.toFinset = Λ := by ext μ; simp
      ext k
      change (List.map _ (ν :: rest)).sum = ∑ μ ∈ Λ, _
      rw [← hlist, list_map_sum_eq_finset_sum Λ.nodup_toList, hto]
    have h1 := fun S : ℝ ↦
      tendstoUniformlyOn_net_comp_closedBall
        (multiIndexChainNet J m c ν rest) (fun _ ↦ Net.ofAffine (initRegLayer J m))
        (tendstoUniformlyOn_multiIndexChainNet_closedBall J m c ν rest)
        (tendstoUniformlyOn_ofAffine_closedBall (initRegLayer J m))
        (continuous_chainMap J m c (ν :: rest)) (initRegLayer J m).continuous_eval S
    have h2 := fun S : ℝ ↦
      tendstoUniformlyOn_net_comp_closedBall
        (fun _ ↦ Net.ofAffine (readoutAccLayer J m))
        (fun h ↦ (multiIndexChainNet J m c ν rest h).comp (Net.ofAffine (initRegLayer J m)))
        (tendstoUniformlyOn_ofAffine_closedBall (readoutAccLayer J m))
        h1 (readoutAccLayer J m).continuous_eval
        ((continuous_chainMap J m c (ν :: rest)).comp (initRegLayer J m).continuous_eval) S
    have hK : IsCompact (Set.pi Set.univ (fun _ : Fin J ↦ Set.Icc (-1 : ℝ) 1)) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : Fin J → ℝ)
    have hunif_ball : TendstoUniformlyOn (fun h ↦ (fullNet h).eval) target
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (Metric.closedBall (0 : Fin J → ℝ) R₀) := by
      refine (h2 R₀).congr_right fun y _ ↦ ?_
      dsimp only
      rw [eval_initRegLayer, eval_readoutAccLayer]
      simp [htarget_eq y]
    have hunif := hunif_ball.mono hKR₀
    set ε : ℝ := δ / (m + 1 : ℝ)
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hev := (Metric.tendstoUniformlyOn_iff.mp hunif ε hε).and self_mem_nhdsWithin
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨h, hh_err, _hh_pos⟩ := hev.exists
    refine ⟨(fullNet h).net, (fullNet h).inDim_eq, (fullNet h).outDim_eq,
      hlen_full h, hw_full h, fun y hy ↦ ?_⟩
    have hdist : ‖(fullNet h).eval y - target y‖ < ε := by
      simpa [dist_eq_norm, norm_sub_rev] using hh_err y hy
    change ‖WithLp.toLp 2 ((fullNet h).eval y) - WithLp.toLp 2 (target y)‖ ≤ δ
    have hlp : ‖WithLp.toLp 2 ((fullNet h).eval y) - WithLp.toLp 2 (target y)‖ =
        ‖WithLp.toLp 2 ((fullNet h).eval y - target y)‖ := rfl
    rw [hlp]
    calc ‖WithLp.toLp 2 ((fullNet h).eval y - target y)‖
        ≤ (m + 1 : ℝ) * ‖(fullNet h).eval y - target y‖ := norm_toLp_le_mul_pi_norm _
      _ ≤ (m + 1 : ℝ) * ε := mul_le_mul_of_nonneg_left hdist.le (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)

/-- Architecture-class formulation of `exists_tanhANN_chebyshevSum_approx` inside
`tanhEuclidArchClass (4 * n ^ 2 + 2) (J + m + 6) J m`. -/
theorem exists_mem_tanhEuclidArchClass_chebyshevSum_approx (J m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (Λ : Finset (Fin J → ℕ)) (hcard : Λ.card ≤ n) (hdeg : ∀ ν ∈ Λ, ∑ j : Fin J, ν j ≤ n)
    (c : (Fin J → ℕ) → Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f ∈ tanhEuclidArchClass (4 * n ^ 2 + 2) (J + m + 6) J m,
      ∀ y : EuclideanSpace ℝ (Fin J),
        (∀ j : Fin J, y j ∈ Set.Icc (-1 : ℝ) 1) →
          ‖f y - WithLp.toLp 2 (fun k ↦
            ∑ ν ∈ Λ, c ν k *
              ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j))‖ ≤ δ := by
  obtain ⟨Φ, hin, hout, hlen, hw, herr⟩ :=
    exists_tanhANN_chebyshevSum_approx J m hn Λ hcard hdeg c hδ
  refine ⟨fun x ↦ WithLp.toLp 2 (Φ.realizeAt Real.tanh hin hout x.ofLp),
    ⟨Φ, hin, hout, hlen, hw, rfl⟩, fun y hy ↦ herr y.ofLp fun j _ ↦ hy j⟩

/-! ### 6. Asymptotic Depth and Width Scaling -/

/-- For fixed `J, m`, the depth bound `4 * n ^ 2 + 2` satisfies `O(n ^ 2)` as `n → ∞`. -/
theorem chebyshev_depth_isBigO_sq :
    (fun n : ℕ ↦ ((4 * n ^ 2 + 2 : ℕ) : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 6 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  push_cast
  nlinarith

/-- For fixed `J, m`, the constant-overhead total width `J + m + 6` satisfies `O(log₂ n)` as
`n → ∞`. -/
theorem chebyshev_width_isBigO_logb (J m : ℕ) :
    (fun _ : ℕ ↦ ((J + m + 6 : ℕ) : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound ((J + m + 6 : ℕ) : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 1 ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn_real
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (zero_le_one.trans hlog)]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) hlog

end NeuralNetwork
