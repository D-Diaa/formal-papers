/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Optimization.LinearProgramming.MatrixMultLP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear Program Solving in Matrix Multiplication Time (Pillar)

This module isolates the peer-reviewed `megatheorem` for deterministic box-constrained linear
program solving in matrix multiplication time on a two-bank Real-RAM
(`matrixMultTime_boxLP_solver`), together with its `@[megatheorem_corollary]` consequences
(`matrixMultTime_boxLP_computableInTime` and `matrixMultTime_boxLP_solver_equiv`) over the pure
standard-Lean-axiom carriers in `PaperLib.Optimization.LinearProgramming.MatrixMultLP`.

## Main results

- `PaperLib.Optimization.LinearProgramming.matrixMultTime_boxLP_solver`: deterministic
  matrix-multiplication-time Real-RAM LP solver (`megatheorem`).
- `PaperLib.Optimization.LinearProgramming.matrixMultTime_boxLP_computableInTime`: asymptotic
  `RealRAM.ComputableInTime` formulation (`@[megatheorem_corollary]`).
- `PaperLib.Optimization.LinearProgramming.matrixMultTime_boxLP_solver_equiv`: universe-polymorphic
  transfer to arbitrary finite constraint and variable index types (`@[megatheorem_corollary]`).

## References

- M. B. Cohen, Y. T. Lee, and Z. Song, "Solving Linear Programs in the Current Matrix
  Multiplication Time", *Journal of the ACM* **68** (2021), no. 1, Art. 3, 1--39,
  doi:10.1145/3424305 (preliminary version in *Proc. 51st Annual ACM SIGACT Symposium on Theory of
  Computing (STOC 2019)*, pp. 938--942, doi:10.1145/3313276.3316303).
- J. van den Brand, "A Deterministic Linear Program Solver in Current Matrix Multiplication
  Time", *Proc. 2020 ACM-SIAM Symposium on Discrete Algorithms (SODA 2020)*, SIAM, 2020,
  pp. 259--278, doi:10.1137/1.9781611975994.19 (ISBN 978-1-61197-599-4).
- J. Alman and V. Vassilevska Williams, "A Refined Laser Method and Faster Matrix
  Multiplication", *Proc. 2021 ACM-SIAM Symposium on Discrete Algorithms (SODA 2021)*, SIAM, 2021,
  pp. 522--539, doi:10.1137/1.9781611976465.32 (ISBN 978-1-61197-646-5).
-/

public section

namespace PaperLib.Optimization.LinearProgramming

open PaperLib.Computability
open scoped Matrix

/-- **Deterministic Box-Constrained Linear Program Solving in Matrix Multiplication Time**:

There exist a fixed two-bank Real-RAM program `prog` and a universal constant `C > 0` such that
for every admissible, feasible box-constrained linear program `L` ($m, n \ge 1$, $R \ge 2$,
$|A_{ij}|, |b_i|, |c_j| \le R$, $d = \max(m, n, 2)$) and every accuracy $0 < \delta \le 1/2$,
`prog` started from `encodeBoxLP L δ` halts in $t \le C \cdot d^{2.373} (\log_2(R/\delta) + 1)^2$
steps with decoded output vector $x \in [0, R]^n$ satisfying $A x \ge b - \delta \cdot \mathbf{1}$
and $c^\top x \le \mathrm{OPT}(L) + \delta R d$.

References:
- M. B. Cohen, Y. T. Lee, and Z. Song, "Solving Linear Programs in the Current Matrix
  Multiplication Time", *Journal of the ACM* **68** (2021), no. 1, Art. 3, 1--39,
  doi:10.1145/3424305 (preliminary version in *Proc. STOC 2019*, pp. 938--942,
  doi:10.1145/3313276.3316303).
- J. van den Brand, "A Deterministic Linear Program Solver in Current Matrix Multiplication
  Time", *Proc. 2020 ACM-SIAM Symposium on Discrete Algorithms (SODA 2020)*, SIAM, 2020,
  pp. 259--278, doi:10.1137/1.9781611975994.19 (ISBN 978-1-61197-599-4).
- J. Alman and V. Vassilevska Williams, "A Refined Laser Method and Faster Matrix
  Multiplication", *Proc. 2021 ACM-SIAM Symposium on Discrete Algorithms (SODA 2021)*, SIAM, 2021,
  pp. 522--539, doi:10.1137/1.9781611976465.32 (ISBN 978-1-61197-646-5). -/
megatheorem matrixMultTime_boxLP_solver :
    ∃ (prog : List RealRAM.Instr) (C : ℝ), 0 < C ∧
      ∀ (L : BoxLP) (δ : ℝ),
        L.IsAdmissible →
        L.feasibleSet.Nonempty →
        0 < δ →
        δ ≤ 1 / 2 →
        let sInit := RealRAM.State.init (encodeBoxLP L δ).fst (encodeBoxLP L δ).snd
        ∃ t : ℕ,
          (t : ℝ) ≤ C * (L.ambientDim : ℝ) ^ (2.373 : ℝ) *
            (Real.logb 2 (L.R / δ) + 1) ^ 2 ∧
          RealRAM.HaltsIn prog sInit t ∧
          let x := decodeVector L.n (RealRAM.run prog t sInit)
          (∀ j : Fin L.n, 0 ≤ x j ∧ x j ≤ L.R) ∧
          (∀ i : Fin L.m, L.b i - δ ≤ (L.A *ᵥ x) i) ∧
          L.c ⬝ᵥ x ≤ L.optVal + δ * L.R * (L.ambientDim : ℝ)

/-- Asymptotic `RealRAM.ComputableInTime` formulation of `matrixMultTime_boxLP_solver`. -/
@[megatheorem_corollary]
theorem matrixMultTime_boxLP_computableInTime :
    RealRAM.ComputableInTime encodeAdmissibleLP vectorOutputSpec lpStepBudget
      (fun inst out ↦
        ∃ h : out.fst = inst.lp.n,
          let v : Fin inst.lp.n → ℝ := fun j ↦ out.snd (j.cast h.symm)
          v ∈ inst.lp.approxFeasibleSet inst.delta ∧
          inst.lp.c ⬝ᵥ v ≤
            inst.lp.optVal + inst.delta * inst.lp.R * (inst.lp.ambientDim : ℝ)) := by
  rw [RealRAM.computableInTime_iff]
  obtain ⟨prog, C, hCpos, hSolver⟩ := matrixMultTime_boxLP_solver
  let CN : ℕ := Nat.ceil C
  have hCNpos : 0 < CN := Nat.ceil_pos.mpr hCpos
  refine ⟨prog, CN, hCNpos, fun inst ↦ ?_⟩
  obtain ⟨t, htReal, hHalts, hxBox, hxCon, hxObj⟩ :=
    hSolver inst.lp inst.delta inst.admissible inst.nonempty inst.deltaPos inst.deltaLe
  have hProdNonneg :
      0 ≤ (inst.lp.ambientDim : ℝ) ^ (2.373 : ℝ) *
        (Real.logb 2 (inst.lp.R / inst.delta) + 1) ^ 2 := by
    positivity
  have hC_le : C ≤ (CN : ℝ) := Nat.le_ceil C
  have hB_le :
      (inst.lp.ambientDim : ℝ) ^ (2.373 : ℝ) * (Real.logb 2 (inst.lp.R / inst.delta) + 1) ^ 2 ≤
        (lpStepBudget inst : ℝ) :=
    Nat.le_ceil _
  have ht_le_real : (t : ℝ) ≤ ((CN * lpStepBudget inst + CN : ℕ) : ℝ) := by
    have hmul :
        C * (inst.lp.ambientDim : ℝ) ^ (2.373 : ℝ) *
          (Real.logb 2 (inst.lp.R / inst.delta) + 1) ^ 2 ≤
          (CN : ℝ) * (lpStepBudget inst : ℝ) := by
      rw [mul_assoc]
      exact mul_le_mul hC_le hB_le hProdNonneg (by positivity)
    have hadd : (CN : ℝ) * (lpStepBudget inst : ℝ) ≤
        ((CN * lpStepBudget inst + CN : ℕ) : ℝ) := by
      push_cast
      linarith
    exact le_trans htReal (le_trans hmul hadd)
  have ht_le : t ≤ CN * lpStepBudget inst + CN := by exact_mod_cast ht_le_real
  refine ⟨t, ht_le, hHalts, ⟨inst.lp.n, decodeVector inst.lp.n
    (RealRAM.run prog t (RealRAM.State.init (encodeAdmissibleLP inst).fst
      (encodeAdmissibleLP inst).snd))⟩, ?_, fun _ ↦ rfl⟩
  exact ⟨rfl, (BoxLP.mem_approxFeasibleSet_iff inst.lp inst.delta _).mpr ⟨hxBox, hxCon⟩, hxObj⟩

/-- Universe-polymorphic transfer of `matrixMultTime_boxLP_solver` to arbitrary finite
constraint and variable index types `ι : Type u` and `κ : Type v` equipped with equivalences
`e₁ : ι ≃ Fin m` and `e₂ : κ ≃ Fin n`. -/
@[megatheorem_corollary]
theorem matrixMultTime_boxLP_solver_equiv.{u, v} :
    ∃ (prog : List RealRAM.Instr) (C : ℝ), 0 < C ∧
      ∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
        {m n : ℕ} (e₁ : ι ≃ Fin m) (e₂ : κ ≃ Fin n)
        (A : Matrix ι κ ℝ) (b : ι → ℝ) (c : κ → ℝ) (R δ : ℝ),
        1 ≤ m →
        1 ≤ n →
        2 ≤ R →
        (∀ i k, |A i k| ≤ R) →
        (∀ i, |b i| ≤ R) →
        (∀ k, |c k| ≤ R) →
        (∃ x : κ → ℝ, (∀ k, 0 ≤ x k ∧ x k ≤ R) ∧ ∀ i, b i ≤ (A *ᵥ x) i) →
        0 < δ →
        δ ≤ 1 / 2 →
        let L := transportBoxLP e₁ e₂ A b c R
        let sInit := RealRAM.State.init (encodeBoxLP L δ).fst (encodeBoxLP L δ).snd
        ∃ t : ℕ,
          (t : ℝ) ≤ C * (max (Fintype.card ι) (max (Fintype.card κ) 2) : ℝ) ^ (2.373 : ℝ) *
            (Real.logb 2 (R / δ) + 1) ^ 2 ∧
          RealRAM.HaltsIn prog sInit t ∧
          let x : κ → ℝ := fun k ↦ decodeVector n (RealRAM.run prog t sInit) (e₂ k)
          (∀ k, 0 ≤ x k ∧ x k ≤ R) ∧
          (∀ i, b i - δ ≤ (A *ᵥ x) i) ∧
          c ⬝ᵥ x ≤
            sInf ((fun y : κ → ℝ ↦ c ⬝ᵥ y) ''
              {y | (∀ k, 0 ≤ y k ∧ y k ≤ R) ∧ ∀ i, b i ≤ (A *ᵥ y) i}) +
              δ * R * (max (Fintype.card ι) (max (Fintype.card κ) 2) : ℝ) := by
  obtain ⟨prog, C, hCpos, hSolver⟩ := matrixMultTime_boxLP_solver
  refine ⟨prog, C, hCpos, fun {ι κ} _ _ {m n} e₁ e₂ A b c R δ hm hn hR hA hb hc hFeas
      hδ0 hδhalf ↦ ?_⟩
  let L := transportBoxLP e₁ e₂ A b c R
  have hAdmL : L.IsAdmissible :=
    transportBoxLP_isAdmissible e₁ e₂ A b c R hm hn hR hA hb hc
  have hdim : L.ambientDim = max (Fintype.card ι) (max (Fintype.card κ) 2) :=
    transportBoxLP_ambientDim e₁ e₂ A b c R
  have hdimR :
      (L.ambientDim : ℝ) = max (Fintype.card ι : ℝ) (max (Fintype.card κ : ℝ) 2) := by
    exact_mod_cast hdim
  have hFeasL : L.feasibleSet.Nonempty :=
    transportBoxLP_feasibleSet_nonempty e₁ e₂ A b c R hFeas
  have hOpt_eq :
      L.optVal =
        sInf ((fun y : κ → ℝ ↦ c ⬝ᵥ y) ''
          {y | (∀ k, 0 ≤ y k ∧ y k ≤ R) ∧ ∀ i, b i ≤ (A *ᵥ y) i}) :=
    transportBoxLP_optVal e₁ e₂ A b c R
  obtain ⟨t, htBound, hHalts, hxBox, hxCon, hxObj⟩ :=
    hSolver L δ hAdmL hFeasL hδ0 hδhalf
  let sInit := RealRAM.State.init (encodeBoxLP L δ).fst (encodeBoxLP L δ).snd
  let x : κ → ℝ := fun k ↦ decodeVector n (RealRAM.run prog t sInit) (e₂ k)
  have hx_comp : (fun j ↦ x (e₂.symm j)) = decodeVector n (RealRAM.run prog t sInit) := by
    funext j
    simp [x, Equiv.apply_symm_apply]
  refine ⟨t, ?_, hHalts, ?_, ?_, ?_⟩
  · simpa [hdim] using htBound
  · intro k; exact hxBox (e₂ k)
  · intro i
    have hxCon' :
        b i - δ ≤ (L.A *ᵥ decodeVector n (RealRAM.run prog t sInit)) (e₁ i) := by
      have hbi := hxCon (e₁ i)
      rwa [transportBoxLP_b_apply, Equiv.symm_apply_apply] at hbi
    have hmv := transportBoxLP_mulVec_apply e₁ e₂ A b c R x i
    rw [hx_comp] at hmv
    change b i - δ ≤ (A *ᵥ x) i
    rw [← hmv]
    exact hxCon'
  · have hd := transportBoxLP_dotProduct e₁ e₂ A b c R x
    rw [hx_comp] at hd
    change c ⬝ᵥ x ≤
      sInf ((fun y : κ → ℝ ↦ c ⬝ᵥ y) ''
        {y | (∀ k, 0 ≤ y k ∧ y k ≤ R) ∧ ∀ i, b i ≤ (A *ᵥ y) i}) +
        δ * R * (max (Fintype.card ι : ℝ) (max (Fintype.card κ : ℝ) 2))
    rw [← hd, ← hOpt_eq, ← hdimR]
    exact hxObj

end PaperLib.Optimization.LinearProgramming
