/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.HypoellipticDiffusion.NorrisBound

/-!
# Multi-Step Controllability Norris Iteration

This module iterates the quantitative single-step Norris bound `norris_step_combined` along a
general finite-alphabet controllability word hierarchy over nested middle-half subintervals to
derive uniform fixed-direction super-polynomial small-ball tail bounds for the Malliavin
controllability Gramian of linear stochastic matrix flows under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.nestedInterval`, `PaperLib.ProbabilityTheory.nestedLeft`,
  `PaperLib.ProbabilityTheory.nestedRight`: nested middle-half subintervals of `[0, t]`.
- `PaperLib.ProbabilityTheory.norrisThresh`, `PaperLib.ProbabilityTheory.norrisCoeff`:
  recursive ninth-power threshold ladder and prefactor sequence.
- `PaperLib.ProbabilityTheory.wordCtrlOp`, `PaperLib.ProbabilityTheory.ctrlWordVec`,
  `PaperLib.ProbabilityTheory.ctrlWordProc`, `PaperLib.ProbabilityTheory.ctrlDepthEnergy`:
  general linear matrix-flow controllability word vectors, scalar projections, and depth-`j`
  $L^2$-energies on nested subintervals.

## Main results

- `PaperLib.ProbabilityTheory.scale_ctrlDepthEnergy_zero_le_gramian`: depth-`0` energy domination
  by a PSD-lower-bounded Malliavin Gramian.
- `PaperLib.ProbabilityTheory.norris_ctrlDepth_step`: single-depth probability bound from depth `j`
  to depth `j + 1`.
- `PaperLib.ProbabilityTheory.exists_gramian_fixed_dir_tail_of_ctrl`: uniform fixed-direction
  super-polynomial small-ball bound for the Malliavin Gramian of a general bounded coerced matrix
  Itô flow satisfying a finite-depth controllability lower bound.
- `PaperLib.ProbabilityTheory.exists_clampedGramian_fixed_dir_tail`: specialization to
  `clampedInvFlowMat` / `clampedFlowMat` under two-sided exponential single-step bounds.
- `PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.exists_gramian_fixed_dir_tail`:
  instantiation to hypoelliptic boundary-driven Langevin diffusions.

## References

- James R. Norris, *Simplified Malliavin calculus*, Séminaire de Probabilités XX, Springer, 1986,
  pp. 101–130, doi:10.1007/bfb0075716.
- Shigeo Kusuoka and Daniel W. Stroock, *Applications of the Malliavin Calculus, Part I*,
  Stochastic Analysis, Elsevier, 1984, pp. 271–306, doi:10.1016/s0924-6509(08)70397-0.
- Shigeo Kusuoka and Daniel W. Stroock, *Applications of the Malliavin calculus. II*,
  J. Fac. Sci. Univ. Tokyo Sect. 1A Math. 32 (1985), 1–76, doi:10.15083/00039520.
- Lars Hörmander, *Hypoelliptic second order differential equations*, Acta Math. 119 (1967),
  147–171, doi:10.1007/bf02392081.
- David Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006,
  doi:10.1007/3-540-28329-3.
- Cédric Bernardin and Stefano Olla, *Fourier's Law for a Microscopic Model of Heat Conduction*,
  J. Statist. Phys. 121 (2005), 271–289, doi:10.1007/s10955-005-7578-9.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Topology Matrix

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Nested Middle-Half Intervals and Norris Threshold Ladder -/

section NestedIntervalsAndThresholds

/-- Pair `(nestedLeft t j, nestedRight t j)` of endpoints of the `j`-th nested middle-half
subinterval of `[0, t]`. -/
@[expose]
def nestedInterval (t : ℝ≥0) : ℕ → ℝ≥0 × ℝ≥0
  | 0 => (0, t)
  | j + 1 => let p := nestedInterval t j; (midLeft p.fst p.snd, midRight p.fst p.snd)

/-- Left endpoint of the `j`-th nested middle-half subinterval of `[0, t]`. -/
@[expose]
def nestedLeft (t : ℝ≥0) (j : ℕ) : ℝ≥0 := (nestedInterval t j).fst

/-- Right endpoint of the `j`-th nested middle-half subinterval of `[0, t]`. -/
@[expose]
def nestedRight (t : ℝ≥0) (j : ℕ) : ℝ≥0 := (nestedInterval t j).snd

@[simp] lemma nestedLeft_zero (t : ℝ≥0) : nestedLeft t 0 = 0 := rfl

@[simp] lemma nestedRight_zero (t : ℝ≥0) : nestedRight t 0 = t := rfl

@[simp] lemma nestedLeft_succ (t : ℝ≥0) (j : ℕ) :
    nestedLeft t (j + 1) = midLeft (nestedLeft t j) (nestedRight t j) := rfl

@[simp] lemma nestedRight_succ (t : ℝ≥0) (j : ℕ) :
    nestedRight t (j + 1) = midRight (nestedLeft t j) (nestedRight t j) := rfl

lemma nestedLeft_le_nestedRight (t : ℝ≥0) : ∀ j : ℕ, nestedLeft t j ≤ nestedRight t j
  | 0 => zero_le
  | j + 1 => midLeft_le_midRight (nestedLeft_le_nestedRight t j)

lemma nestedRight_sub_nestedLeft (t : ℝ≥0) :
    ∀ j : ℕ, ((nestedRight t j : ℝ) - (nestedLeft t j : ℝ)) = (t : ℝ) / 2 ^ j
  | 0 => by simp only [nestedLeft_zero, nestedRight_zero, NNReal.coe_zero, sub_zero, pow_zero,
      div_one]
  | j + 1 => by
    have hle := nestedLeft_le_nestedRight t j
    have ih := nestedRight_sub_nestedLeft t j
    change ((midRight (nestedLeft t j) (nestedRight t j) : ℝ) -
        (midLeft (nestedLeft t j) (nestedRight t j) : ℝ)) = (t : ℝ) / 2 ^ (j + 1)
    rw [midRight_sub_midLeft hle, ih]
    ring

lemma nestedLeft_lt_nestedRight {t : ℝ≥0} (ht : 0 < t) (j : ℕ) :
    nestedLeft t j < nestedRight t j := by
  rw [← NNReal.coe_lt_coe, ← sub_pos, nestedRight_sub_nestedLeft]
  have ht' : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  positivity

lemma nestedLeft_mono (t : ℝ≥0) : Monotone (nestedLeft t) :=
  monotone_nat_of_le_succ fun j ↦ left_le_midLeft (nestedLeft t j) (nestedRight t j)

lemma nestedRight_anti (t : ℝ≥0) : Antitone (nestedRight t) :=
  antitone_nat_of_succ_le fun j ↦ midRight_le_right (nestedLeft t j) (nestedRight t j)

lemma nestedRight_le (t : ℝ≥0) (j : ℕ) : nestedRight t j ≤ t :=
  nestedRight_anti t (Nat.zero_le j)

lemma Ioc_nested_subset_of_le (t : ℝ≥0) {i j : ℕ} (hij : i ≤ j) :
    Set.Ioc (nestedLeft t j) (nestedRight t j) ⊆ Set.Ioc (nestedLeft t i) (nestedRight t i) :=
  Set.Ioc_subset_Ioc (nestedLeft_mono t hij) (nestedRight_anti t hij)

/-- Recursive threshold ladder for multi-step Norris induction:
$\theta_N(0, \varepsilon) = \varepsilon$, $\theta_N(r + 1, \varepsilon) =
(\theta_N(r, \varepsilon) / N)^9$. -/
@[expose]
def norrisThresh (N : ℝ) : ℕ → ℝ → ℝ
  | 0, ε => ε
  | r + 1, ε => (norrisThresh N r ε / N) ^ 9

/-- Explicit prefactor of `norrisThresh N r ε = norrisCoeff N r * ε ^ (9 ^ r)`. -/
@[expose]
def norrisCoeff (N : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => (norrisCoeff N r / N) ^ 9

lemma norrisCoeff_pos {N : ℝ} (hN : 0 < N) : ∀ r : ℕ, 0 < norrisCoeff N r
  | 0 => zero_lt_one
  | r + 1 => pow_pos (div_pos (norrisCoeff_pos hN r) hN) 9

lemma norrisThresh_eq_mul_pow (N : ℝ) (ε : ℝ) :
    ∀ r : ℕ, norrisThresh N r ε = norrisCoeff N r * ε ^ (9 ^ r)
  | 0 => by simp only [norrisThresh, norrisCoeff, pow_zero, pow_one, one_mul]
  | r + 1 => by
    simp only [norrisThresh, norrisCoeff, norrisThresh_eq_mul_pow N ε r]
    rw [mul_div_right_comm, mul_pow, ← pow_mul, ← pow_succ]

lemma norrisThresh_pos {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) (r : ℕ) :
    0 < norrisThresh N r ε := by
  rw [norrisThresh_eq_mul_pow]
  exact mul_pos (norrisCoeff_pos hN r) (pow_pos hε _)

lemma norrisThresh_le {N ε : ℝ} (hN : 1 ≤ N) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ r : ℕ, norrisThresh N r ε ≤ ε
  | 0 => le_rfl
  | r + 1 => by
    have hih : norrisThresh N r ε ≤ ε := norrisThresh_le hN hε0 hε1 r
    have hnn : 0 ≤ norrisThresh N r ε := by
      rw [norrisThresh_eq_mul_pow]
      exact mul_nonneg (norrisCoeff_pos (lt_of_lt_of_le zero_lt_one hN) r).le (pow_nonneg hε0 _)
    have hdiv : norrisThresh N r ε / N ≤ ε :=
      (div_le_self hnn hN).trans hih
    have hdiv_le1 : norrisThresh N r ε / N ≤ 1 := hdiv.trans hε1
    have hpow : (norrisThresh N r ε / N) ^ 9 ≤ norrisThresh N r ε / N := by
      have h := pow_le_pow_of_le_one (div_nonneg hnn (by linarith)) hdiv_le1 (by decide : 1 ≤ 9)
      simpa only [pow_one] using h
    exact hpow.trans hdiv

end NestedIntervalsAndThresholds

/-! ### Section 2: General Linear Matrix-Flow Controllability Norris Iteration -/

section GeneralControllabilityNorris

variable {ι κ μ : Type*}

/-- Elementary controllability operator associated to drift matrix `D'` and diffusion matrices
`N : κ → Matrix ι ι ℝ`: `none` applies `D'.mulVec`, while `some k` applies `(N k).mulVec`. -/
@[expose]
def wordCtrlOp [Fintype ι] (D' : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) :
    Option κ → (ι → ℝ) → (ι → ℝ)
  | none => D'.mulVec
  | some k => (N k).mulVec

@[simp, grind =] lemma wordCtrlOp_none [Fintype ι]
    (D' : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (v : ι → ℝ) :
    wordCtrlOp D' N none v = D'.mulVec v := rfl

@[simp, grind =] lemma wordCtrlOp_some [Fintype ι]
    (D' : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (k : κ) (v : ι → ℝ) :
    wordCtrlOp D' N (some k) v = (N k).mulVec v := rfl

/-- General controllability word vector of depth `j` obtained by iteratively applying
`wordCtrlOp D' N` along `w : Fin j → Option κ` to an initial forcing vector `g m`. -/
@[expose]
def ctrlWordVec [Fintype ι] (D' : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (g : μ → (ι → ℝ)) : ∀ {j : ℕ}, (Fin j → Option κ) → μ → (ι → ℝ)
  | 0, _, m => g m
  | _ + 1, w, m => wordCtrlOp D' N (w 0) (ctrlWordVec D' N g (fun r ↦ w r.succ) m)

@[simp, grind =] lemma ctrlWordVec_zero [Fintype ι]
    (D' : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (g : μ → (ι → ℝ))
    (w : Fin 0 → Option κ) (m : μ) :
    ctrlWordVec D' N g w m = g m := rfl

@[simp, grind =] lemma ctrlWordVec_succ [Fintype ι]
    (D' : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (g : μ → (ι → ℝ))
    {j : ℕ} (w : Fin (j + 1) → Option κ) (m : μ) :
    ctrlWordVec D' N g w m =
      wordCtrlOp D' N (w 0) (ctrlWordVec D' N g (fun r ↦ w r.succ) m) := rfl

lemma ctrlWordVec_cons_none [Fintype ι]
    (D' : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (g : μ → (ι → ℝ))
    {j : ℕ} (w : Fin j → Option κ) (m : μ) :
    ctrlWordVec D' N g (Fin.cons none w) m = D'.mulVec (ctrlWordVec D' N g w m) := by
  rw [ctrlWordVec_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, wordCtrlOp_none]

lemma ctrlWordVec_cons_some [Fintype ι]
    (D' : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (g : μ → (ι → ℝ))
    {j : ℕ} (k : κ) (w : Fin j → Option κ) (m : μ) :
    ctrlWordVec D' N g (Fin.cons (some k) w) m = (N k).mulVec (ctrlWordVec D' N g w m) := by
  rw [ctrlWordVec_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, wordCtrlOp_some]

/-- Scalar projection of a matrix flow `Ψ` applied to a controllability word vector:
$Z_{v, w, m}(s, \omega) = v^\top \Psi_s(\omega)\, \mathrm{ctrlWordVec}(D', N, g, w, m)$. -/
@[expose]
def ctrlWordProc [Fintype ι]
    (Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ)
    (D' : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (g : μ → (ι → ℝ))
    (v : ι → ℝ) {j : ℕ} (w : Fin j → Option κ) (m : μ)
    (s : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
  dotProduct v ((Ψ s ω).mulVec (ctrlWordVec D' N g w m))

lemma ctrlWordProc_eq_dotProduct_transpose [Fintype ι]
    (Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ)
    (D' : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (g : μ → (ι → ℝ))
    (v : ι → ℝ) {j : ℕ} (w : Fin j → Option κ) (m : μ)
    (s : ℝ≥0) (ω : MultiWienerSpace κ) :
    ctrlWordProc Ψ D' N g v w m s ω =
      dotProduct (ctrlWordVec D' N g w m) ((Ψ s ω)ᵀ.mulVec v) := by
  rw [ctrlWordProc, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma sum_sum_mul_entry_eq_dotProduct_mulVec [Fintype ι]
    (M : Matrix ι ι ℝ) (v u : ι → ℝ) :
    ∑ a : ι, ∑ c : ι, (v a * u c) * M a c = dotProduct v (M.mulVec u) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- For any fixed vectors `v, u : ι → ℝ` and matrix Itô process `Ψ` with initial value `Ψ₀`,
drift `Ψ * D'`, and diffusions `-(Ψ * N k)`, the scalar projection `t ↦ vᵀ Ψ_t u` is a bounded
multi-Brownian Itô process with initial value `vᵀ Ψ₀ u`, drift `vᵀ Ψ_s (D' u)`, and diffusions
`-vᵀ Ψ_s (N_k u)`. -/
lemma isBoundedMultiItoProcess_dotProduct_mulVec [Fintype ι] [Fintype κ]
    {Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    {Ψ₀ : MultiWienerSpace κ → Matrix ι ι ℝ}
    {D' : Matrix ι ι ℝ} {N : κ → Matrix ι ι ℝ}
    (hΨ : ∀ a b : ι, IsBoundedMultiItoProcess
      (fun t ω ↦ Ψ t ω a b) (fun ω ↦ Ψ₀ ω a b)
      (fun s ω ↦ (Ψ s ω * D') a b)
      (fun k s ω ↦ -((Ψ s ω * N k) a b)))
    (v u : ι → ℝ) :
    IsBoundedMultiItoProcess
      (fun t ω ↦ dotProduct v ((Ψ t ω).mulVec u))
      (fun ω ↦ dotProduct v ((Ψ₀ ω).mulVec u))
      (fun s ω ↦ dotProduct v ((Ψ s ω).mulVec (D'.mulVec u)))
      (fun k s ω ↦ -dotProduct v ((Ψ s ω).mulVec ((N k).mulVec u))) := by
  have hrow (a : ι) := isBoundedMultiItoProcess_finsetSum (κ := κ) Finset.univ
    (X := fun c t ω ↦ (v a * u c) * Ψ t ω a c)
    (X₀ := fun c ω ↦ (v a * u c) * Ψ₀ ω a c)
    (a := fun c s ω ↦ (v a * u c) * (Ψ s ω * D') a c)
    (b := fun c k s ω ↦ (v a * u c) * -((Ψ s ω * N k) a c))
    fun c _ ↦ (hΨ a c).const_mul (v a * u c)
  have htot := isBoundedMultiItoProcess_finsetSum (κ := κ) Finset.univ
    (X := fun a t ω ↦ ∑ c : ι, (v a * u c) * Ψ t ω a c)
    (X₀ := fun a ω ↦ ∑ c : ι, (v a * u c) * Ψ₀ ω a c)
    (a := fun a s ω ↦ ∑ c : ι, (v a * u c) * (Ψ s ω * D') a c)
    (b := fun a k s ω ↦ ∑ c : ι, (v a * u c) * -((Ψ s ω * N k) a c))
    fun a _ ↦ hrow a
  have hXeq : (fun t ω ↦ ∑ a : ι, ∑ c : ι, (v a * u c) * Ψ t ω a c) =
      fun t ω ↦ dotProduct v ((Ψ t ω).mulVec u) :=
    funext fun t ↦ funext fun ω ↦ sum_sum_mul_entry_eq_dotProduct_mulVec (Ψ t ω) v u
  have h0eq : (fun ω ↦ ∑ a : ι, ∑ c : ι, (v a * u c) * Ψ₀ ω a c) =
      fun ω ↦ dotProduct v ((Ψ₀ ω).mulVec u) :=
    funext fun ω ↦ sum_sum_mul_entry_eq_dotProduct_mulVec (Ψ₀ ω) v u
  have hAeq : (fun s ω ↦ ∑ a : ι, ∑ c : ι, (v a * u c) * (Ψ s ω * D') a c) =
      fun s ω ↦ dotProduct v ((Ψ s ω).mulVec (D'.mulVec u)) :=
    funext fun s ↦ funext fun ω ↦ by
      rw [sum_sum_mul_entry_eq_dotProduct_mulVec (Ψ s ω * D') v u, Matrix.mulVec_mulVec]
  have hBeq : (fun k s ω ↦ ∑ a : ι, ∑ c : ι, (v a * u c) * -((Ψ s ω * N k) a c)) =
      fun k s ω ↦ -dotProduct v ((Ψ s ω).mulVec ((N k).mulVec u)) :=
    funext fun k ↦ funext fun s ↦ funext fun ω ↦ by
      simp_rw [mul_neg, Finset.sum_neg_distrib]
      rw [sum_sum_mul_entry_eq_dotProduct_mulVec (Ψ s ω * N k) v u, Matrix.mulVec_mulVec]
  rwa [hXeq, h0eq, hAeq, hBeq] at htot

/-- Each controllability word process `ctrlWordProc Ψ D' N g v w m` is a bounded multi-Brownian
Itô process whose drift and diffusions are depth-`(j + 1)` controllability word processes. -/
lemma isBoundedMultiItoProcess_ctrlWordProc [Fintype ι] [Fintype κ]
    {Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    {Ψ₀ : MultiWienerSpace κ → Matrix ι ι ℝ}
    {D' : Matrix ι ι ℝ} {N : κ → Matrix ι ι ℝ}
    (hΨ : ∀ a b : ι, IsBoundedMultiItoProcess
      (fun t ω ↦ Ψ t ω a b) (fun ω ↦ Ψ₀ ω a b)
      (fun s ω ↦ (Ψ s ω * D') a b)
      (fun k s ω ↦ -((Ψ s ω * N k) a b)))
    (g : μ → (ι → ℝ)) (v : ι → ℝ) {j : ℕ} (w : Fin j → Option κ) (m : μ) :
    IsBoundedMultiItoProcess
      (ctrlWordProc Ψ D' N g v w m)
      (fun ω ↦ dotProduct v ((Ψ₀ ω).mulVec (ctrlWordVec D' N g w m)))
      (ctrlWordProc Ψ D' N g v (Fin.cons none w) m)
      (fun k s ω ↦ -ctrlWordProc Ψ D' N g v (Fin.cons (some k) w) m s ω) := by
  have h := isBoundedMultiItoProcess_dotProduct_mulVec hΨ v (ctrlWordVec D' N g w m)
  have hA : (fun s ω ↦ dotProduct v ((Ψ s ω).mulVec (D'.mulVec (ctrlWordVec D' N g w m)))) =
      ctrlWordProc Ψ D' N g v (Fin.cons none w) m :=
    funext fun s ↦ funext fun ω ↦ by
      simp only [ctrlWordProc, ctrlWordVec_cons_none]
  have hB : (fun k s ω ↦
        -dotProduct v ((Ψ s ω).mulVec ((N k).mulVec (ctrlWordVec D' N g w m)))) =
      fun k s ω ↦ -ctrlWordProc Ψ D' N g v (Fin.cons (some k) w) m s ω :=
    funext fun k ↦ funext fun s ↦ funext fun ω ↦ by
      simp only [ctrlWordProc, ctrlWordVec_cons_some]
  rwa [hA, hB] at h

/-- Uniform deterministic bound for all controllability word processes up to depth `J` on `[0, T]`
and all vectors `v` with `dotProduct v v ≤ 1`. -/
lemma exists_ctrlWordProc_bound [Fintype ι] [Finite κ] [Finite μ]
    (Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ)
    (D' : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (g : μ → (ι → ℝ))
    (T : ℝ≥0) (J : ℕ)
    (hΨ_bdd : ∃ E : ℝ, 0 ≤ E ∧ ∀ s ≤ T, ∀ ω, ∀ a c : ι, |Ψ s ω a c| ≤ E) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (v : ι → ℝ), dotProduct v v ≤ 1 →
      ∀ (j : ℕ), j ≤ J → ∀ (w : Fin j → Option κ) (m : μ)
        (s : ℝ≥0), s ≤ T → ∀ ω : MultiWienerSpace κ,
          |ctrlWordProc Ψ D' N g v w m s ω| ≤ M := by
  have : Fintype κ := Fintype.ofFinite κ
  have : Fintype μ := Fintype.ofFinite μ
  obtain ⟨E, hE_nonneg, hΨ_le⟩ := hΨ_bdd
  let U : ℝ := 1 + ∑ n : Fin (J + 1), ∑ w : Fin n → Option κ, ∑ m : μ,
    ∑ c : ι, |ctrlWordVec D' N g w m c|
  let M : ℝ := max 1 ((Fintype.card ι : ℝ) * E * U)
  refine ⟨M, le_max_left _ _, fun v hv j hj w m s hs ω ↦ ?_⟩
  have hU_le : ∑ c : ι, |ctrlWordVec D' N g w m c| ≤ U := by
    let n : Fin (J + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have h1 : ∑ c : ι, |ctrlWordVec D' N g w m c| ≤
        ∑ m' : μ, ∑ c : ι, |ctrlWordVec D' N g w m' c| :=
      Finset.single_le_sum (f := fun m' : μ ↦ ∑ c : ι, |ctrlWordVec D' N g w m' c|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ m)
    have h2 : ∑ m' : μ, ∑ c : ι, |ctrlWordVec D' N g w m' c| ≤
        ∑ w' : Fin n → Option κ, ∑ m' : μ, ∑ c : ι, |ctrlWordVec D' N g w' m' c| :=
      Finset.single_le_sum
        (f := fun w' : Fin n → Option κ ↦ ∑ m' : μ, ∑ c : ι, |ctrlWordVec D' N g w' m' c|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ w)
    have h3 : ∑ w' : Fin n → Option κ, ∑ m' : μ, ∑ c : ι, |ctrlWordVec D' N g w' m' c| ≤
        ∑ n' : Fin (J + 1), ∑ w' : Fin n' → Option κ, ∑ m' : μ,
          ∑ c : ι, |ctrlWordVec D' N g w' m' c| :=
      Finset.single_le_sum
        (f := fun n' : Fin (J + 1) ↦
          ∑ w' : Fin n' → Option κ, ∑ m' : μ, ∑ c : ι, |ctrlWordVec D' N g w' m' c|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ n)
    dsimp only [U]
    linarith
  have hv_le (a : ι) : |v a| ≤ 1 := by
    have hsq : (v a) ^ 2 ≤ 1 := (sq_le_dotProduct_self v a).trans hv
    nlinarith [sq_abs (v a), abs_nonneg (v a)]
  have hinner (a : ι) : |((Ψ s ω).mulVec (ctrlWordVec D' N g w m)) a| ≤ E * U := by
    rw [Matrix.mulVec]
    calc |∑ c : ι, Ψ s ω a c * ctrlWordVec D' N g w m c|
        ≤ ∑ c : ι, |Ψ s ω a c * ctrlWordVec D' N g w m c| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c : ι, |Ψ s ω a c| * |ctrlWordVec D' N g w m c| := by simp_rw [abs_mul]
      _ ≤ ∑ c : ι, E * |ctrlWordVec D' N g w m c| :=
          Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_right (hΨ_le s hs ω a c) (abs_nonneg _)
      _ = E * ∑ c : ι, |ctrlWordVec D' N g w m c| := (Finset.mul_sum _ _ _).symm
      _ ≤ E * U := mul_le_mul_of_nonneg_left hU_le hE_nonneg
  have hmain : |ctrlWordProc Ψ D' N g v w m s ω| ≤ (Fintype.card ι : ℝ) * E * U := by
    rw [ctrlWordProc, dotProduct]
    calc |∑ a : ι, v a * ((Ψ s ω).mulVec (ctrlWordVec D' N g w m)) a|
        ≤ ∑ a : ι, |v a * ((Ψ s ω).mulVec (ctrlWordVec D' N g w m)) a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : ι, |v a| * |((Ψ s ω).mulVec (ctrlWordVec D' N g w m)) a| := by
          simp_rw [abs_mul]
      _ ≤ ∑ _a : ι, 1 * (E * U) :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul (hv_le a) (hinner a) (abs_nonneg _) zero_le_one
      _ = (Fintype.card ι : ℝ) * E * U := by
          simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  exact hmain.trans (le_max_right _ _)

/-- Total $L^2$-energy of all depth-`j` controllability word processes on the `j`-th nested
subinterval `(nestedLeft t j, nestedRight t j]`. -/
@[expose]
def ctrlDepthEnergy [Fintype ι] [Fintype κ] [Fintype μ]
    (Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ)
    (D' : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (g : μ → (ι → ℝ))
    (t : ℝ≥0) (v : ι → ℝ) (j : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
  ∑ w : Fin j → Option κ, ∑ m : μ,
    ∫ s in Set.Ioc (nestedLeft t j) (nestedRight t j),
      (ctrlWordProc Ψ D' N g v w m s ω) ^ 2 ∂TauCeti.nnvolume

/-- Unfolding `ctrlDepthEnergy` at depth `0` onto `(0, t]` and initial forcing vectors `g`. -/
lemma ctrlDepthEnergy_zero [Fintype ι] [Fintype κ] [Fintype μ]
    (Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ)
    (D' : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (g : μ → (ι → ℝ))
    (t : ℝ≥0) (v : ι → ℝ) (ω : MultiWienerSpace κ) :
    ctrlDepthEnergy Ψ D' N g t v 0 ω =
      ∑ m : μ, ∫ s in Set.Ioc 0 t,
        (dotProduct (g m) ((Ψ s ω)ᵀ.mulVec v)) ^ 2 ∂TauCeti.nnvolume := by
  rw [ctrlDepthEnergy, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [nestedLeft_zero, nestedRight_zero]
  simp_rw [ctrlWordProc_eq_dotProduct_transpose, ctrlWordVec_zero]

/-- At depth `0`, the controllability energy is dominated by the Malliavin Gramian quadratic form
for any matrix `Q` lower-bounding `c_Q * ∑ m, (dotProduct (g m) y) ^ 2` along any continuous
sample path of `Ψ`. -/
lemma scale_ctrlDepthEnergy_zero_le_gramian [Fintype ι] [Fintype κ] [Fintype μ]
    (Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ)
    (D' : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (g : μ → (ι → ℝ))
    {Q : Matrix ι ι ℝ} (c_Q : ℝ)
    (hQ : ∀ y : ι → ℝ, c_Q * ∑ m : μ, (dotProduct (g m) y) ^ 2 ≤ dotProduct y (Q.mulVec y))
    {ω : MultiWienerSpace κ} (hcont : Continuous (fun s : ℝ≥0 ↦ Ψ s ω))
    (t : ℝ≥0) (v : ι → ℝ) :
    c_Q * ctrlDepthEnergy Ψ D' N g t v 0 ω ≤
      dotProduct v ((Matrix.of fun a b ↦
        ∫ s in Set.Ioc 0 t, (Ψ s ω * Q * (Ψ s ω)ᵀ) a b ∂TauCeti.nnvolume).mulVec v) := by
  let y : ℝ≥0 → (ι → ℝ) := fun s ↦ (Ψ s ω)ᵀ.mulVec v
  have hent (a b : ι) : Continuous (fun s : ℝ≥0 ↦ Ψ s ω a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp hcont)
  have hy_cont (i : ι) : Continuous (fun s : ℝ≥0 ↦ y s i) := by
    simp only [y, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    fun_prop
  have hm_int (m : μ) :
      IntegrableOn (fun s : ℝ≥0 ↦ (dotProduct (g m) (y s)) ^ 2) (Set.Ioc 0 t) TauCeti.nnvolume :=
    integrableOn_Ioc_nnvolume_of_continuous (by simp only [dotProduct]; fun_prop) t
  have hprod_cont : Continuous (fun s : ℝ≥0 ↦ Ψ s ω * Q * (Ψ s ω)ᵀ) := by
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    have hrew : (fun s : ℝ≥0 ↦ (Ψ s ω * Q * (Ψ s ω)ᵀ) a b) =
        fun s ↦ ∑ d : ι, ∑ c : ι, Ψ s ω a c * Q c d * Ψ s ω b d :=
      funext fun s ↦ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [hrew]
    fun_prop
  have hgram_eq :
      dotProduct v ((Matrix.of fun a b ↦
        ∫ s in Set.Ioc 0 t, (Ψ s ω * Q * (Ψ s ω)ᵀ) a b ∂TauCeti.nnvolume).mulVec v) =
        ∫ s in Set.Ioc 0 t, dotProduct (y s) (Q.mulVec (y s)) ∂TauCeti.nnvolume := by
    rw [dotProduct_matrix_integral_mulVec hprod_cont t v]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
  rw [ctrlDepthEnergy_zero, hgram_eq, ← integral_finsetSum Finset.univ fun m _ ↦ hm_int m,
    ← integral_const_mul]
  have hIntL : IntegrableOn (fun s : ℝ≥0 ↦ c_Q * ∑ m : μ, (dotProduct (g m) (y s)) ^ 2)
      (Set.Ioc 0 t) TauCeti.nnvolume :=
    (integrable_finsetSum Finset.univ fun m _ ↦ hm_int m).const_mul c_Q
  have hIntR : IntegrableOn (fun s : ℝ≥0 ↦ dotProduct (y s) (Q.mulVec (y s)))
      (Set.Ioc 0 t) TauCeti.nnvolume := by
    refine integrableOn_Ioc_nnvolume_of_continuous ?_ t
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  exact setIntegral_mono_on hIntL hIntR measurableSet_Ioc fun s _ ↦ hQ (y s)

/-- Single depth transition of the controllability Norris bound from depth `j` to depth `j + 1`
for a general bounded matrix Itô process `Ψ` and finite forcing family `g : μ → (ι → ℝ)`. -/
lemma norris_ctrlDepth_step [Fintype ι] [Fintype κ] [Fintype μ]
    {Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    {Ψ₀ : MultiWienerSpace κ → Matrix ι ι ℝ}
    {D' : Matrix ι ι ℝ} {N : κ → Matrix ι ι ℝ}
    (hΨ : ∀ a b : ι, IsBoundedMultiItoProcess
      (fun t ω ↦ Ψ t ω a b) (fun ω ↦ Ψ₀ ω a b)
      (fun s ω ↦ (Ψ s ω * D') a b)
      (fun k s ω ↦ -((Ψ s ω * N k) a b)))
    (g : μ → (ι → ℝ))
    {t : ℝ≥0} (ht : 0 < t) (v : ι → ℝ) {j J : ℕ} (hj : j ≤ J)
    {M : ℝ} (hM1 : 1 ≤ M)
    (hMbdd : ∀ (m : ℕ), m ≤ j + 2 → ∀ (w : Fin m → Option κ) (a : μ)
      (s : ℝ≥0), s ≤ t → ∀ ω : MultiWienerSpace κ,
        |ctrlWordProc Ψ D' N g v w a s ω| ≤ M)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ min 1 (((nestedRight t j : ℝ) - (nestedLeft t j : ℝ)) /
      (65536 * ((Fintype.card κ : ℝ) + 1) ^ 2 * M ^ 2 *
        (2 + ((nestedRight t j : ℝ) - (nestedLeft t j : ℝ))) ^ 2))) :
    multiWienerMeasure κ {ω |
      ctrlDepthEnergy Ψ D' N g t v j ω ≤ δ ^ 9 ∧
      ((Fintype.card μ : ℝ) * ((Fintype.card κ : ℝ) + 1) ^ J) * δ <
        ctrlDepthEnergy Ψ D' N g t v (j + 1) ω} ≤
      ENNReal.ofReal
        (4 * ((Fintype.card μ : ℝ) * ((Fintype.card κ : ℝ) + 1) ^ J) *
          Real.exp (-(1 / (100000 * ((Fintype.card κ : ℝ) + 1) * M ^ 2 * δ)))) := by
  let N_cnt : ℝ := (Fintype.card μ : ℝ) * ((Fintype.card κ : ℝ) + 1) ^ J
  let Kκ : ℝ := (Fintype.card κ : ℝ) + 1
  set a : ℝ≥0 := nestedLeft t j
  set b : ℝ≥0 := nestedRight t j
  have hab : a < b := nestedLeft_lt_nestedRight ht j
  have hb_le : b ≤ t := nestedRight_le t j
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  have hN_ge : (Fintype.card ((Fin j → Option κ) × μ) : ℝ) ≤ N_cnt := by
    have hcard : Fintype.card ((Fin j → Option κ) × μ) =
        Fintype.card μ * (Fintype.card κ + 1) ^ j := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
        mul_comm]
    rw [hcard]
    have hpow : (Fintype.card κ + 1) ^ j ≤ (Fintype.card κ + 1) ^ J :=
      Nat.pow_le_pow_right (Nat.succ_pos _) hj
    have hnat : Fintype.card μ * (Fintype.card κ + 1) ^ j ≤
        Fintype.card μ * (Fintype.card κ + 1) ^ J :=
      Nat.mul_le_mul_left (Fintype.card μ) hpow
    dsimp only [N_cnt]
    exact_mod_cast hnat
  have hsplit (ω : MultiWienerSpace κ) :
      ctrlDepthEnergy Ψ D' N g t v (j + 1) ω =
        ∑ p : (Fin j → Option κ) × μ,
          ∫ s in Set.Ioc (midLeft a b) (midRight a b),
            ((ctrlWordProc Ψ D' N g v (Fin.cons none p.fst) p.snd s ω) ^ 2 +
              ∑ k : κ, (-ctrlWordProc Ψ D' N g v (Fin.cons (some k) p.fst) p.snd s ω) ^ 2)
              ∂TauCeti.nnvolume := by
    rw [ctrlDepthEnergy]
    change ∑ w' : Fin (j + 1) → Option κ, ∑ m : μ,
        ∫ s in Set.Ioc (midLeft a b) (midRight a b),
          (ctrlWordProc Ψ D' N g v w' m s ω) ^ 2 ∂TauCeti.nnvolume = _
    let e : Option κ × (Fin j → Option κ) ≃ (Fin (j + 1) → Option κ) :=
      Fin.consEquiv (fun _ ↦ Option κ)
    rw [← Equiv.sum_comp e]
    simp only [e, Fin.consEquiv_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fintype.sum_option]
    have hint_w' (op : Option κ) :
        IntegrableOn (fun s : ℝ≥0 ↦ (ctrlWordProc Ψ D' N g v (Fin.cons op w) m s ω) ^ 2)
          (Set.Ioc (midLeft a b) (midRight a b)) TauCeti.nnvolume := by
      have hp :=
        (isBoundedMultiItoProcess_ctrlWordProc hΨ g v (Fin.cons op w) m).isStronglyPredictable_X
      refine integrableOn_Ioc_of_meas_bound (M := M ^ 2)
        ((measurable_eval_of_isStronglyPredictable hp ω).pow_const 2) fun s hs ↦ ?_
      have hst : s ≤ t := hs.trans ((midRight_le_right a b).trans hb_le)
      have hbd := hMbdd (j + 1) (by omega) (Fin.cons op w) m s hst ω
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (hbd.trans (le_abs_self M))
    simp_rw [neg_sq]
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_w' (some k),
      ← integral_add (hint_w' none)
        (integrable_finsetSum Finset.univ fun k _ ↦ hint_w' (some k))]
  let Bad : ((Fin j → Option κ) × μ) → Set (MultiWienerSpace κ) := fun p ↦
    {ω | (∫ s in Set.Ioc a b, (ctrlWordProc Ψ D' N g v p.fst p.snd s ω) ^ 2 ∂TauCeti.nnvolume) ≤
        δ ^ 9 ∧
      δ < ∫ s in Set.Ioc (midLeft a b) (midRight a b),
        ((ctrlWordProc Ψ D' N g v (Fin.cons none p.fst) p.snd s ω) ^ 2 +
          ∑ k : κ, (-ctrlWordProc Ψ D' N g v (Fin.cons (some k) p.fst) p.snd s ω) ^ 2)
          ∂TauCeti.nnvolume}
  have hsub : {ω | ctrlDepthEnergy Ψ D' N g t v j ω ≤ δ ^ 9 ∧
        N_cnt * δ < ctrlDepthEnergy Ψ D' N g t v (j + 1) ω} ⊆
      ⋃ p : (Fin j → Option κ) × μ, Bad p := by
    intro ω ⟨hE_le, hE_gt⟩
    rw [Set.mem_iUnion]
    by_contra hnone
    push Not at hnone
    have hall : ∀ p : (Fin j → Option κ) × μ,
        ∫ s in Set.Ioc (midLeft a b) (midRight a b),
          ((ctrlWordProc Ψ D' N g v (Fin.cons none p.fst) p.snd s ω) ^ 2 +
            ∑ k : κ, (-ctrlWordProc Ψ D' N g v (Fin.cons (some k) p.fst) p.snd s ω) ^ 2)
            ∂TauCeti.nnvolume ≤ δ := by
      intro p
      have hterm_le : (∫ s in Set.Ioc a b,
            (ctrlWordProc Ψ D' N g v p.fst p.snd s ω) ^ 2 ∂TauCeti.nnvolume) ≤
          ctrlDepthEnergy Ψ D' N g t v j ω := by
        rw [ctrlDepthEnergy]
        have h1 : (∫ s in Set.Ioc a b,
              (ctrlWordProc Ψ D' N g v p.fst p.snd s ω) ^ 2 ∂TauCeti.nnvolume) ≤
            ∑ m : μ, ∫ s in Set.Ioc a b,
              (ctrlWordProc Ψ D' N g v p.fst m s ω) ^ 2 ∂TauCeti.nnvolume :=
          Finset.single_le_sum
            (f := fun m : μ ↦ ∫ s in Set.Ioc a b,
              (ctrlWordProc Ψ D' N g v p.fst m s ω) ^ 2 ∂TauCeti.nnvolume)
            (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ p.snd)
        have h2 : ∑ m : μ, ∫ s in Set.Ioc a b,
              (ctrlWordProc Ψ D' N g v p.fst m s ω) ^ 2 ∂TauCeti.nnvolume ≤
            ∑ w : Fin j → Option κ, ∑ m : μ,
              ∫ s in Set.Ioc a b, (ctrlWordProc Ψ D' N g v w m s ω) ^ 2 ∂TauCeti.nnvolume :=
          Finset.single_le_sum
            (f := fun w : Fin j → Option κ ↦ ∑ m : μ,
              ∫ s in Set.Ioc a b, (ctrlWordProc Ψ D' N g v w m s ω) ^ 2 ∂TauCeti.nnvolume)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            (Finset.mem_univ p.fst)
        exact h1.trans h2
      have hnot : ¬ (δ < ∫ s in Set.Ioc (midLeft a b) (midRight a b),
          ((ctrlWordProc Ψ D' N g v (Fin.cons none p.fst) p.snd s ω) ^ 2 +
            ∑ k : κ, (-ctrlWordProc Ψ D' N g v (Fin.cons (some k) p.fst) p.snd s ω) ^ 2)
            ∂TauCeti.nnvolume) :=
        fun hgt ↦ hnone p ⟨hterm_le.trans hE_le, hgt⟩
      exact le_of_not_gt hnot
    have hsum_le : ctrlDepthEnergy Ψ D' N g t v (j + 1) ω ≤ N_cnt * δ := by
      rw [hsplit ω]
      calc ∑ p : (Fin j → Option κ) × μ,
              ∫ s in Set.Ioc (midLeft a b) (midRight a b),
                ((ctrlWordProc Ψ D' N g v (Fin.cons none p.fst) p.snd s ω) ^ 2 +
                  ∑ k : κ, (-ctrlWordProc Ψ D' N g v (Fin.cons (some k) p.fst) p.snd s ω) ^ 2)
                  ∂TauCeti.nnvolume
          ≤ ∑ _p : (Fin j → Option κ) × μ, δ := Finset.sum_le_sum fun p _ ↦ hall p
        _ = (Fintype.card ((Fin j → Option κ) × μ) : ℝ) * δ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N_cnt * δ := mul_le_mul_of_nonneg_right hN_ge hδ_pos.le
    linarith
  have hsingle (p : (Fin j → Option κ) × μ) :
      multiWienerMeasure κ (Bad p) ≤
        ENNReal.ofReal (4 * Real.exp (-(1 / (100000 * Kκ * M ^ 2 * δ)))) := by
    refine norris_step_combined
      (isBoundedMultiItoProcess_ctrlWordProc hΨ g v p.fst p.snd)
      (isBoundedMultiItoProcess_ctrlWordProc hΨ g v (Fin.cons none p.fst) p.snd)
      hab hM1
      (fun s hs ω ↦ hMbdd j (by omega) p.fst p.snd s (hs.trans hb_le) ω)
      (fun s hs ω ↦ hMbdd (j + 1) (by omega) (Fin.cons none p.fst) p.snd s (hs.trans hb_le) ω)
      (fun k s hs ω ↦ by
        rw [abs_neg]
        exact hMbdd (j + 1) (by omega) (Fin.cons (some k) p.fst) p.snd s (hs.trans hb_le) ω)
      (fun s hs ω ↦ hMbdd (j + 2) le_rfl (Fin.cons none (Fin.cons none p.fst)) p.snd s
        (hs.trans hb_le) ω)
      (fun k s hs ω ↦ by
        rw [abs_neg]
        exact hMbdd (j + 2) le_rfl (Fin.cons (some k) (Fin.cons none p.fst)) p.snd s
          (hs.trans hb_le) ω)
      hδ_pos hδ_le
  calc multiWienerMeasure κ {ω | ctrlDepthEnergy Ψ D' N g t v j ω ≤ δ ^ 9 ∧
          N_cnt * δ < ctrlDepthEnergy Ψ D' N g t v (j + 1) ω}
      ≤ multiWienerMeasure κ (⋃ p : (Fin j → Option κ) × μ, Bad p) := measure_mono hsub
    _ ≤ ∑ p : (Fin j → Option κ) × μ, multiWienerMeasure κ (Bad p) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : (Fin j → Option κ) × μ,
          ENNReal.ofReal (4 * Real.exp (-(1 / (100000 * Kκ * M ^ 2 * δ)))) :=
        Finset.sum_le_sum fun p _ ↦ hsingle p
    _ = ENNReal.ofReal ((Fintype.card ((Fin j → Option κ) × μ) : ℝ) *
          (4 * Real.exp (-(1 / (100000 * Kκ * M ^ 2 * δ))))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (4 * N_cnt * Real.exp (-(1 / (100000 * Kκ * M ^ 2 * δ)))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp_nn : 0 ≤ 4 * Real.exp (-(1 / (100000 * Kκ * M ^ 2 * δ))) := by positivity
        have := mul_le_mul_of_nonneg_right hN_ge hexp_nn
        linarith

/-- **Uniform fixed-direction small-ball tail bound from finite-depth controllability**:
for any bounded coerced matrix Itô process `Ψ` with drift `Ψ * D'` and diffusions `-(Ψ * N k)`,
any covariance `Q` lower-bounding `c_Q * ∑ m, (dotProduct (g m) y) ^ 2` with `c_Q > 0`, and any
controllability depth `J : ℕ` where the word vectors `ctrlWordVec D' N g` satisfy a uniform
$\ell^2$ lower bound, the Malliavin Gramian satisfies a uniform fixed-direction super-polynomial
small-ball bound at every `t > 0`. -/
theorem exists_gramian_fixed_dir_tail_of_ctrl
    [Fintype ι] [Fintype κ] [Fintype μ] [Nonempty μ]
    {Ψ : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    {Ψ₀ : MultiWienerSpace κ → Matrix ι ι ℝ}
    {D' : Matrix ι ι ℝ} {N : κ → Matrix ι ι ℝ}
    (hΨ_ito : ∀ a b : ι, IsBoundedMultiItoProcess
      (fun t ω ↦ Ψ t ω a b) (fun ω ↦ Ψ₀ ω a b)
      (fun s ω ↦ (Ψ s ω * D') a b)
      (fun k s ω ↦ -((Ψ s ω * N k) a b)))
    (g : μ → (ι → ℝ)) {Q : Matrix ι ι ℝ} {c_Q : ℝ} (hc_Q : 0 < c_Q)
    (hQ : ∀ y : ι → ℝ, c_Q * ∑ m : μ, (dotProduct (g m) y) ^ 2 ≤ dotProduct y (Q.mulVec y))
    (J : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hctrl : ∀ y : ι → ℝ, c₀ * dotProduct y y ≤
      ∑ m : Fin (J + 1), ∑ w : Fin m → Option κ, ∑ a : μ,
        (dotProduct (ctrlWordVec D' N g w a) y) ^ 2)
    {t : ℝ≥0} (ht : 0 < t)
    (hΨ_bdd : ∃ E : ℝ, 0 ≤ E ∧ ∀ s ≤ t, ∀ ω, ∀ a c : ι, |Ψ s ω a c| ≤ E)
    (hΨ_coerc : ∃ c_inv : ℝ, 0 < c_inv ∧ ∀ᵐ ω ∂(multiWienerMeasure κ),
      Continuous (fun s : ℝ≥0 ↦ Ψ s ω) ∧
      ∀ s ≤ t, ∀ v : ι → ℝ,
        c_inv * dotProduct v v ≤ dotProduct ((Ψ s ω)ᵀ.mulVec v) ((Ψ s ω)ᵀ.mulVec v)) :
    ∃ (c_t C_dir c_exp ε₀ : ℝ),
      0 < c_t ∧ 0 < C_dir ∧ 0 < c_exp ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ (v : ι → ℝ), dotProduct v v = 1 → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        multiWienerMeasure κ {ω |
          dotProduct v ((Matrix.of fun a b ↦
            ∫ s in Set.Ioc 0 t, (Ψ s ω * Q * (Ψ s ω)ᵀ) a b ∂TauCeti.nnvolume).mulVec v) ≤
            c_t * ε ^ (9 ^ J)} ≤
        ENNReal.ofReal (C_dir * Real.exp (-(c_exp / ε))) := by
  let N_cnt : ℝ := (Fintype.card μ : ℝ) * ((Fintype.card κ : ℝ) + 1) ^ J
  have hN1 : 1 ≤ N_cnt := by
    have h1 : 1 ≤ Fintype.card μ * (Fintype.card κ + 1) ^ J :=
      Nat.mul_pos Fintype.card_pos (Nat.one_le_pow _ _ (Nat.succ_pos _))
    dsimp only [N_cnt]
    exact_mod_cast h1
  have hN_pos : 0 < N_cnt := lt_of_lt_of_le zero_lt_one hN1
  let Kκ : ℝ := (Fintype.card κ : ℝ) + 1
  have hKκ_pos : 0 < Kκ := by dsimp only [Kκ]; positivity
  obtain ⟨M, hM1, hMbdd⟩ := exists_ctrlWordProc_bound Ψ D' N g t (J + 2) hΨ_bdd
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  obtain ⟨c_inv, hc_inv_pos, hcoerc⟩ := hΨ_coerc
  let c_t : ℝ := c_Q * norrisCoeff N_cnt J
  have hc_t_pos : 0 < c_t := mul_pos hc_Q (norrisCoeff_pos hN_pos J)
  let C_dir : ℝ := 4 * ((J : ℝ) + 1) * N_cnt
  have hC_dir_pos : 0 < C_dir := by dsimp only [C_dir]; positivity
  let c_exp : ℝ := 1 / (100000 * Kκ * M ^ 2)
  have hc_exp_pos : 0 < c_exp := by dsimp only [c_exp]; positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  let ε₁ : ℝ := ((t : ℝ) / 2 ^ J) / (65536 * Kκ ^ 2 * M ^ 2 * (2 + (t : ℝ)) ^ 2)
  let ε₂ : ℝ := c₀ * c_inv * ((t : ℝ) / 2 ^ J) / (2 * ((J : ℝ) + 1))
  let ε₀ : ℝ := min 1 (min ε₁ ε₂)
  have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; positivity
  have hε₂_pos : 0 < ε₂ := by dsimp only [ε₂]; positivity
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (lt_min hε₁_pos hε₂_pos)
  refine ⟨c_t, C_dir, c_exp, ε₀, hc_t_pos, hC_dir_pos, hc_exp_pos, hε₀_pos, min_le_left _ _, ?_⟩
  intro v hv ε hε_pos hε_le
  have hε1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  have hε_ε₁ : ε ≤ ε₁ := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_ε₂ : ε ≤ ε₂ := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let δ : Fin J → ℝ := fun j ↦ norrisThresh N_cnt (J - 1 - j.val) ε / N_cnt
  have hδ_pos (j : Fin J) : 0 < δ j := div_pos (norrisThresh_pos hN_pos hε_pos _) hN_pos
  have hδ_le_ε (j : Fin J) : δ j ≤ ε :=
    (div_le_self (norrisThresh_pos hN_pos hε_pos _).le hN1).trans
      (norrisThresh_le hN1 hε_pos.le hε1 _)
  let Bad : Fin J → Set (MultiWienerSpace κ) := fun j ↦
    {ω | ctrlDepthEnergy Ψ D' N g t v j.val ω ≤ (δ j) ^ 9 ∧
      N_cnt * δ j < ctrlDepthEnergy Ψ D' N g t v (j.val + 1) ω}
  let GoodPath : Set (MultiWienerSpace κ) :=
    {ω | Continuous (fun s : ℝ≥0 ↦ Ψ s ω) ∧
      ∀ s ≤ t, ∀ u : ι → ℝ,
        c_inv * dotProduct u u ≤ dotProduct ((Ψ s ω)ᵀ.mulVec u) ((Ψ s ω)ᵀ.mulVec u)}
  have hGood_ae : multiWienerMeasure κ GoodPathᶜ = 0 := ae_iff.mp hcoerc
  have hsub : {ω | dotProduct v ((Matrix.of fun a b ↦
        ∫ s in Set.Ioc 0 t, (Ψ s ω * Q * (Ψ s ω)ᵀ) a b ∂TauCeti.nnvolume).mulVec v) ≤
        c_t * ε ^ (9 ^ J)} ⊆
      (⋃ j : Fin J, Bad j) ∪ GoodPathᶜ := by
    intro ω hω
    by_cases hG : ω ∈ GoodPath
    · left
      by_contra hnotBad
      rw [Set.mem_iUnion] at hnotBad
      push Not at hnotBad
      have hE0 : ctrlDepthEnergy Ψ D' N g t v 0 ω ≤ norrisThresh N_cnt J ε := by
        have hcmp := scale_ctrlDepthEnergy_zero_le_gramian Ψ D' N g c_Q hQ hG.left t v
        have hct : c_t * ε ^ (9 ^ J) = c_Q * norrisThresh N_cnt J ε := by
          dsimp only [c_t]
          rw [norrisThresh_eq_mul_pow, mul_assoc]
        rw [hct] at hω
        exact le_of_mul_le_mul_left (hcmp.trans hω) hc_Q
      have hind : ∀ j : ℕ, j ≤ J →
          ctrlDepthEnergy Ψ D' N g t v j ω ≤ norrisThresh N_cnt (J - j) ε := by
        intro j
        induction j with
        | zero => intro _; simpa only [Nat.sub_zero] using hE0
        | succ k ih =>
          intro hkJ
          have hklt : k < J := Nat.lt_of_succ_le hkJ
          have hEk : ctrlDepthEnergy Ψ D' N g t v k ω ≤ norrisThresh N_cnt (J - k) ε :=
            ih (Nat.le_of_lt hklt)
          have hsub_eq : J - k = (J - 1 - k) + 1 := by omega
          have hsub_eq2 : J - (k + 1) = J - 1 - k := by omega
          have hEk' : ctrlDepthEnergy Ψ D' N g t v k ω ≤ (δ ⟨k, hklt⟩) ^ 9 := by
            rw [hsub_eq] at hEk
            exact hEk
          have hnot : ¬ (N_cnt * δ ⟨k, hklt⟩ < ctrlDepthEnergy Ψ D' N g t v (k + 1) ω) :=
            fun hgt ↦ hnotBad ⟨k, hklt⟩ ⟨hEk', hgt⟩
          have hle := le_of_not_gt hnot
          have hmul : N_cnt * δ ⟨k, hklt⟩ = norrisThresh N_cnt (J - (k + 1)) ε := by
            dsimp only [δ]
            rw [hsub_eq2, mul_div_cancel₀ _ hN_pos.ne']
          rwa [hmul] at hle
      have hint (m : Fin (J + 1)) (w : Fin m → Option κ) (a : μ) :
          IntegrableOn (fun s : ℝ≥0 ↦ (ctrlWordProc Ψ D' N g v w a s ω) ^ 2)
            (Set.Ioc (nestedLeft t J) (nestedRight t J)) TauCeti.nnvolume := by
        have hp := (isBoundedMultiItoProcess_ctrlWordProc hΨ_ito g v w a).isStronglyPredictable_X
        refine integrableOn_Ioc_of_meas_bound (M := M ^ 2)
          ((measurable_eval_of_isStronglyPredictable hp ω).pow_const 2) fun s hs ↦ ?_
        have hbd := hMbdd v hv.le m.val (by omega) w a s (hs.trans (nestedRight_le t J)) ω
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (hbd.trans (le_abs_self M))
      have htot_upper :
          ∫ s in Set.Ioc (nestedLeft t J) (nestedRight t J),
            (∑ m : Fin (J + 1), ∑ w : Fin m → Option κ, ∑ a : μ,
              (ctrlWordProc Ψ D' N g v w a s ω) ^ 2) ∂TauCeti.nnvolume ≤ ((J : ℝ) + 1) * ε := by
        rw [integral_finsetSum Finset.univ fun m _ ↦
          integrable_finsetSum Finset.univ fun w _ ↦
            integrable_finsetSum Finset.univ fun a _ ↦ hint m w a]
        calc ∑ m : Fin (J + 1),
                ∫ s in Set.Ioc (nestedLeft t J) (nestedRight t J),
                  (∑ w : Fin m → Option κ, ∑ a : μ,
                    (ctrlWordProc Ψ D' N g v w a s ω) ^ 2) ∂TauCeti.nnvolume
            = ∑ m : Fin (J + 1), ∑ w : Fin m → Option κ, ∑ a : μ,
                ∫ s in Set.Ioc (nestedLeft t J) (nestedRight t J),
                  (ctrlWordProc Ψ D' N g v w a s ω) ^ 2 ∂TauCeti.nnvolume := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [integral_finsetSum Finset.univ fun w _ ↦
                  integrable_finsetSum Finset.univ fun a _ ↦ hint m w a]
                refine Finset.sum_congr rfl fun w _ ↦
                  integral_finsetSum Finset.univ fun a _ ↦ hint m w a
          _ ≤ ∑ m : Fin (J + 1), ctrlDepthEnergy Ψ D' N g t v m.val ω := by
                refine Finset.sum_le_sum fun m _ ↦ ?_
                rw [ctrlDepthEnergy]
                refine Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
                have hint_m : IntegrableOn (fun s : ℝ≥0 ↦ (ctrlWordProc Ψ D' N g v w a s ω) ^ 2)
                    (Set.Ioc (nestedLeft t m.val) (nestedRight t m.val)) TauCeti.nnvolume := by
                  have hp :=
                    (isBoundedMultiItoProcess_ctrlWordProc hΨ_ito g v w a).isStronglyPredictable_X
                  refine integrableOn_Ioc_of_meas_bound (M := M ^ 2)
                    ((measurable_eval_of_isStronglyPredictable hp ω).pow_const 2) fun s hs ↦ ?_
                  have hbd := hMbdd v hv.le m.val (by omega) w a s
                    (hs.trans (nestedRight_le t m.val)) ω
                  rw [abs_of_nonneg (sq_nonneg _)]
                  exact sq_le_sq.mpr (hbd.trans (le_abs_self M))
                exact setIntegral_mono_set hint_m
                  (Eventually.of_forall fun _ ↦ sq_nonneg _)
                  (Eventually.of_forall (Ioc_nested_subset_of_le t (Nat.le_of_lt_succ m.isLt)))
          _ ≤ ∑ _m : Fin (J + 1), ε :=
                Finset.sum_le_sum fun m _ ↦
                  (hind m.val (Nat.le_of_lt_succ m.isLt)).trans
                    (norrisThresh_le hN1 hε_pos.le hε1 _)
          _ = ((J : ℝ) + 1) * ε := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Nat.cast_add, Nat.cast_one]
      have htot_lower :
          c₀ * c_inv * ((t : ℝ) / 2 ^ J) ≤
            ∫ s in Set.Ioc (nestedLeft t J) (nestedRight t J),
              (∑ m : Fin (J + 1), ∑ w : Fin m → Option κ, ∑ a : μ,
                (ctrlWordProc Ψ D' N g v w a s ω) ^ 2) ∂TauCeti.nnvolume := by
        have hpt (s : ℝ≥0) (hs : s ∈ Set.Ioc (nestedLeft t J) (nestedRight t J)) :
            c₀ * c_inv ≤ ∑ m : Fin (J + 1), ∑ w : Fin m → Option κ, ∑ a : μ,
              (ctrlWordProc Ψ D' N g v w a s ω) ^ 2 := by
          let y : ι → ℝ := (Ψ s ω)ᵀ.mulVec v
          have hst : s ≤ t := hs.right.trans (nestedRight_le t J)
          have hy_ge : c_inv ≤ dotProduct y y := by
            have hle := hG.right s hst v
            rwa [hv, mul_one] at hle
          have h1 : c₀ * c_inv ≤ c₀ * dotProduct y y := mul_le_mul_of_nonneg_left hy_ge hc₀.le
          have h2 := hctrl y
          have h3 : (∑ m : Fin (J + 1), ∑ w : Fin m → Option κ, ∑ a : μ,
                (dotProduct (ctrlWordVec D' N g w a) y) ^ 2) =
              ∑ m : Fin (J + 1), ∑ w : Fin m → Option κ, ∑ a : μ,
                (ctrlWordProc Ψ D' N g v w a s ω) ^ 2 := by
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun w _ ↦
              Finset.sum_congr rfl fun a _ ↦ ?_
            rw [ctrlWordProc_eq_dotProduct_transpose]
          linarith
        have hint_sum : IntegrableOn (fun s : ℝ≥0 ↦
            ∑ m : Fin (J + 1), ∑ w : Fin m → Option κ, ∑ a : μ,
              (ctrlWordProc Ψ D' N g v w a s ω) ^ 2)
            (Set.Ioc (nestedLeft t J) (nestedRight t J)) TauCeti.nnvolume :=
          integrable_finsetSum Finset.univ fun m _ ↦
            integrable_finsetSum Finset.univ fun w _ ↦
              integrable_finsetSum Finset.univ fun a _ ↦ hint m w a
        have hconst : ∫ _s in Set.Ioc (nestedLeft t J) (nestedRight t J), (c₀ * c_inv)
              ∂TauCeti.nnvolume =
            c₀ * c_inv * ((t : ℝ) / 2 ^ J) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, TauCeti.nnvolume_Ioc,
            ENNReal.coe_toReal, NNReal.coe_sub (nestedLeft_le_nestedRight t J),
            nestedRight_sub_nestedLeft, mul_comm]
        rw [← hconst]
        exact setIntegral_mono_on
          (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top))
          hint_sum measurableSet_Ioc hpt
      have hcontra : ((J : ℝ) + 1) * ε ≤ c₀ * c_inv * ((t : ℝ) / 2 ^ J) / 2 := by
        have hpos : (0 : ℝ) < 2 * ((J : ℝ) + 1) := by positivity
        have h1 := (le_div_iff₀ hpos).mp hε_ε₂
        linarith
      have hlen_pos : 0 < c₀ * c_inv * ((t : ℝ) / 2 ^ J) := by positivity
      linarith
    · exact Or.inr hG
  have hstep (j : Fin J) :
      multiWienerMeasure κ (Bad j) ≤
        ENNReal.ofReal (4 * N_cnt * Real.exp (-(c_exp / ε))) := by
    have hδ_cond : δ j ≤ min 1 (((nestedRight t j.val : ℝ) - (nestedLeft t j.val : ℝ)) /
        (65536 * Kκ ^ 2 * M ^ 2 *
          (2 + ((nestedRight t j.val : ℝ) - (nestedLeft t j.val : ℝ))) ^ 2)) := by
      refine le_min ((hδ_le_ε j).trans hε1) ((hδ_le_ε j).trans (hε_ε₁.trans ?_))
      rw [nestedRight_sub_nestedLeft]
      have hpow_le : (2 : ℝ) ^ j.val ≤ (2 : ℝ) ^ J :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt j.isLt)
      have hnum : (t : ℝ) / 2 ^ J ≤ (t : ℝ) / 2 ^ j.val :=
        div_le_div_of_nonneg_left ht_pos.le (by positivity) hpow_le
      have hL_le_t : (t : ℝ) / 2 ^ j.val ≤ (t : ℝ) :=
        div_le_self ht_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have hden : 65536 * Kκ ^ 2 * M ^ 2 * (2 + (t : ℝ) / 2 ^ j.val) ^ 2 ≤
          65536 * Kκ ^ 2 * M ^ 2 * (2 + (t : ℝ)) ^ 2 := by
        gcongr
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have h1 := norris_ctrlDepth_step hΨ_ito g ht v (Nat.le_of_lt j.isLt) hM1
      (fun m hm w a s hs ω ↦ hMbdd v hv.le m (by omega) w a s hs ω) (hδ_pos j) hδ_cond
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hδp := hδ_pos j
    have hexp_le : c_exp / ε ≤ 1 / (100000 * Kκ * M ^ 2 * δ j) := by
      dsimp only [c_exp]
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (hδ_le_ε j) (by positivity))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hexp_le)) (by positivity)
  calc multiWienerMeasure κ {ω | dotProduct v ((Matrix.of fun a b ↦
          ∫ s in Set.Ioc 0 t, (Ψ s ω * Q * (Ψ s ω)ᵀ) a b ∂TauCeti.nnvolume).mulVec v) ≤
          c_t * ε ^ (9 ^ J)}
      ≤ multiWienerMeasure κ ((⋃ j : Fin J, Bad j) ∪ GoodPathᶜ) := measure_mono hsub
    _ ≤ multiWienerMeasure κ (⋃ j : Fin J, Bad j) + multiWienerMeasure κ GoodPathᶜ :=
        measure_union_le _ _
    _ = multiWienerMeasure κ (⋃ j : Fin J, Bad j) := by rw [hGood_ae, add_zero]
    _ ≤ ∑ j : Fin J, multiWienerMeasure κ (Bad j) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin J, ENNReal.ofReal (4 * N_cnt * Real.exp (-(c_exp / ε))) :=
        Finset.sum_le_sum fun j _ ↦ hstep j
    _ = ENNReal.ofReal ((J : ℝ) * (4 * N_cnt * Real.exp (-(c_exp / ε)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (C_dir * Real.exp (-(c_exp / ε))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp_nn : 0 ≤ 4 * N_cnt * Real.exp (-(c_exp / ε)) := by positivity
        have hJle : (J : ℝ) ≤ (J : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
        calc (J : ℝ) * (4 * N_cnt * Real.exp (-(c_exp / ε)))
            ≤ ((J : ℝ) + 1) * (4 * N_cnt * Real.exp (-(c_exp / ε))) :=
              mul_le_mul_of_nonneg_right hJle hexp_nn
          _ = C_dir * Real.exp (-(c_exp / ε)) := by dsimp only [C_dir]; ring

/-- **Uniform fixed-direction small-ball tail bound for clamped inverse flows**: instantiates
`exists_gramian_fixed_dir_tail_of_ctrl` to `clampedInvFlowMat M N rInv` under two-sided
single-step exponential $\ell^2$ growth/coercivity bounds for `(M, N)`. -/
theorem exists_clampedGramian_fixed_dir_tail
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype μ] [Nonempty μ]
    (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {rFwd rInv : ℝ} (hrFwd : 0 ≤ rFwd) (hrInv : 0 ≤ rInv)
    (hFwd : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (rFwd * h) * dotProduct v v)
    (hInv : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      Real.exp (-(rInv * h)) * dotProduct v v ≤
        dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v))
    (g : μ → (ι → ℝ)) {Q : Matrix ι ι ℝ} {c_Q : ℝ} (hc_Q : 0 < c_Q)
    (hQ : ∀ y : ι → ℝ, c_Q * ∑ m : μ, (dotProduct (g m) y) ^ 2 ≤ dotProduct y (Q.mulVec y))
    (J : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hctrl : ∀ y : ι → ℝ, c₀ * dotProduct y y ≤
      ∑ m : Fin (J + 1), ∑ w : Fin m → Option κ, ∑ a : μ,
        (dotProduct (ctrlWordVec (-M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N g w a) y) ^ 2)
    {t : ℝ≥0} (ht : 0 < t) :
    ∃ (c_t C_dir c_exp ε₀ : ℝ),
      0 < c_t ∧ 0 < C_dir ∧ 0 < c_exp ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ (v : ι → ℝ), dotProduct v v = 1 → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        multiWienerMeasure κ {ω |
          dotProduct v ((Matrix.of fun a b ↦ ∫ s in Set.Ioc 0 t,
            (clampedInvFlowMat M N rInv s ω * Q *
              (clampedInvFlowMat M N rInv s ω)ᵀ) a b ∂TauCeti.nnvolume).mulVec v) ≤
            c_t * ε ^ (9 ^ J)} ≤
        ENNReal.ofReal (C_dir * Real.exp (-(c_exp / ε))) := by
  have hΨ_ito := isBoundedMultiItoProcess_clampedInvFlowMat M N hrFwd hrInv hFwd hInv
  have hΨ_bdd : ∃ E : ℝ, 0 ≤ E ∧
      ∀ s ≤ t, ∀ ω, ∀ a c : ι, |clampedInvFlowMat M N rInv s ω a c| ≤ E := by
    refine ⟨Real.exp ((rInv / 2) * (t : ℝ)), (Real.exp_pos _).le, fun s hs ω a c ↦ ?_⟩
    have h1 := abs_clampedInvFlowMat_le M N rInv s ω a c
    have h2 : (rInv / 2) * (s : ℝ) ≤ (rInv / 2) * (t : ℝ) :=
      mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) (div_nonneg hrInv zero_le_two)
    exact h1.trans (Real.exp_le_exp.mpr h2)
  have hΨ_coerc : ∃ c_inv : ℝ, 0 < c_inv ∧ ∀ᵐ ω ∂(multiWienerMeasure κ),
      Continuous (fun s : ℝ≥0 ↦ clampedInvFlowMat M N rInv s ω) ∧
      ∀ s ≤ t, ∀ v : ι → ℝ,
        c_inv * dotProduct v v ≤
          dotProduct ((clampedInvFlowMat M N rInv s ω)ᵀ.mulVec v)
            ((clampedInvFlowMat M N rInv s ω)ᵀ.mulVec v) := by
    refine ⟨Real.exp (-(rFwd * (t : ℝ))), Real.exp_pos _, ?_⟩
    filter_upwards [ae_forall_clampedFlowMat_props M N hrFwd hrInv hFwd hInv] with ω hω
    refine ⟨hω.2.1, fun s hs v ↦ ?_⟩
    have hinv : (clampedFlowMat M N rFwd s ω)ᵀ.mulVec
        ((clampedInvFlowMat M N rInv s ω)ᵀ.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, (hω.2.2.2.2.1 s).1,
        Matrix.transpose_one, Matrix.one_mulVec]
    have hle := (hω.2.2.2.2.2.1 s ((clampedInvFlowMat M N rInv s ω)ᵀ.mulVec v)).2.2
    rw [hinv] at hle
    have hexp : Real.exp (rFwd * (s : ℝ)) ≤ Real.exp (rFwd * (t : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) hrFwd)
    have hle2 : dotProduct v v ≤ Real.exp (rFwd * (t : ℝ)) *
        dotProduct ((clampedInvFlowMat M N rInv s ω)ᵀ.mulVec v)
          ((clampedInvFlowMat M N rInv s ω)ᵀ.mulVec v) :=
      hle.trans (mul_le_mul_of_nonneg_right hexp
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hle2 (Real.exp_pos (-(rFwd * (t : ℝ)))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  exact exists_gramian_fixed_dir_tail_of_ctrl hΨ_ito g hc_Q hQ J hc₀ hctrl ht hΨ_bdd hΨ_coerc

end GeneralControllabilityNorris

/-! ### Section 3: Boundary Langevin Instantiation -/

section BoundaryLangevinNorris

open BoundaryLangevinDiffusion

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private lemma ctrlVec_eq_ctrlWordVec (B : BoundaryLangevinDiffusion ι κ) :
    ∀ {j : ℕ} (w : Fin j → Option κ) (b : Bool),
      B.ctrlVec w b = ctrlWordVec B.matDAdj B.matN B.bathBasisVec w b
  | 0, _, _ => rfl
  | _ + 1, w, b => by
    rw [BoundaryLangevinDiffusion.ctrlVec_succ, ctrlWordVec_succ,
      ctrlVec_eq_ctrlWordVec B (fun r ↦ w r.succ) b]
    cases w 0 <;> rfl

/-- **Uniform fixed-direction small-ball tail bound for `B.gramianMat t ω`**: under parabolic
hypoellipticity, for every `t > 0` there exist constants `c_t, C_dir, c_exp > 0` and `ε₀ ∈ (0, 1]`
such that uniformly for every unit vector `v` and every `ε ∈ (0, ε₀]`,
$\mathbb{P}(v^\top K_t v \le c_t \varepsilon^{9^{|\iota|}}) \le
C_{\mathrm{dir}} \exp(-c_{\mathrm{exp}}/\varepsilon)$. -/
theorem BoundaryLangevinDiffusion.exists_gramian_fixed_dir_tail
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ≥0} (ht : 0 < t) :
    ∃ (c_t C_dir c_exp ε₀ : ℝ),
      0 < c_t ∧ 0 < C_dir ∧ 0 < c_exp ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ (v : ι → ℝ), dotProduct v v = 1 → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        multiWienerMeasure κ {ω |
          dotProduct v ((gramianMat B t ω).mulVec v) ≤ c_t * ε ^ (9 ^ Fintype.card ι)} ≤
        ENNReal.ofReal (C_dir * Real.exp (-(c_exp / ε))) := by
  have hrInv : 0 ≤ B.scale * B.γTilde := mul_nonneg B.scale_pos.le B.γTilde_pos.le
  have hFwd : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat B.matM B.matN h δ).mulVec v)
        ((expStepMat B.matM B.matN h δ).mulVec v) ≤ Real.exp (0 * h) * dotProduct v v := by
    intro h hh δ v
    rw [zero_mul, Real.exp_zero, one_mul, expStepMat_def]
    exact (B.dotProduct_exp_stepGenMat_bounds hA₀ hX hh δ v).2
  have hInv : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      Real.exp (-(B.scale * B.γTilde * h)) * dotProduct v v ≤
        dotProduct ((expStepMat B.matM B.matN h δ).mulVec v)
          ((expStepMat B.matM B.matN h δ).mulVec v) := by
    intro h hh δ v
    rw [expStepMat_def, mul_comm (B.scale * B.γTilde) h]
    exact (B.dotProduct_exp_stepGenMat_bounds hA₀ hX hh δ v).1
  let c_Q : ℝ := B.scale * B.γTilde * min (B.TMinus : ℝ) (B.TPlus : ℝ)
  have hc_Q : 0 < c_Q := by
    have h1 := B.scale_pos
    have h2 := B.γTilde_pos
    have h3 : (0 : ℝ) < min (B.TMinus : ℝ) (B.TPlus : ℝ) :=
      lt_min (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TMinus_ne_zero))
        (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TPlus_ne_zero))
    dsimp only [c_Q]
    positivity
  have hQ : ∀ y : ι → ℝ,
      c_Q * ∑ m : Bool, (dotProduct (B.bathBasisVec m) y) ^ 2 ≤ dotProduct y (B.matQ.mulVec y) := by
    intro y
    rw [Fintype.sum_bool]
    have hT : dotProduct (B.bathBasisVec true) y = y B.iPlus := by
      simp only [BoundaryLangevinDiffusion.bathBasisVec_true, dotProduct, Pi.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hF : dotProduct (B.bathBasisVec false) y = y B.iMinus := by
      simp only [BoundaryLangevinDiffusion.bathBasisVec_false, dotProduct, Pi.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hT, hF, B.dotProduct_matQ_mulVec]
    have hsg : 0 ≤ B.scale * B.γTilde := hrInv
    have h1 : B.scale * B.γTilde * min (B.TMinus : ℝ) (B.TPlus : ℝ) * (y B.iMinus) ^ 2 ≤
        B.scale * B.γTilde * (B.TMinus : ℝ) * (y B.iMinus) ^ 2 := by
      gcongr; exact min_le_left _ _
    have h2 : B.scale * B.γTilde * min (B.TMinus : ℝ) (B.TPlus : ℝ) * (y B.iPlus) ^ 2 ≤
        B.scale * B.γTilde * (B.TPlus : ℝ) * (y B.iPlus) ^ 2 := by
      gcongr; exact min_le_right _ _
    dsimp only [c_Q]
    linarith
  obtain ⟨c₀, hc₀, hc₀_lb⟩ := B.exists_ctrl_energy_lower_bound hA₀ hX
  have hctrl : ∀ y : ι → ℝ, c₀ * dotProduct y y ≤
      ∑ m : Fin (Fintype.card ι + 1), ∑ w : Fin m → Option κ, ∑ b : Bool,
        (dotProduct (ctrlWordVec (-B.matM + (1 / 2 : ℝ) • ∑ k : κ, B.matN k * B.matN k)
          B.matN B.bathBasisVec w b) y) ^ 2 := by
    intro y
    have hrew : (∑ m : Fin (Fintype.card ι + 1), ∑ w : Fin m → Option κ, ∑ b : Bool,
          (dotProduct (ctrlWordVec (-B.matM + (1 / 2 : ℝ) • ∑ k : κ, B.matN k * B.matN k)
            B.matN B.bathBasisVec w b) y) ^ 2) =
        ∑ m : Fin (Fintype.card ι + 1), ∑ w : Fin m → Option κ, ∑ b : Bool,
          (dotProduct (B.ctrlVec w b) y) ^ 2 := by
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun w _ ↦
        Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← B.matDAdj_def, ← ctrlVec_eq_ctrlWordVec B w b]
    rw [hrew]
    exact hc₀_lb y
  exact exists_clampedGramian_fixed_dir_tail B.matM B.matN le_rfl hrInv hFwd hInv
    B.bathBasisVec hc_Q hQ (Fintype.card ι) hc₀ hctrl ht

end BoundaryLangevinNorris

end PaperLib.ProbabilityTheory
