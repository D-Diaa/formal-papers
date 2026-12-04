module

public import PaperLib.Dynamics.Nonautonomous.BackwardContraction.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.VectorField

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.GroupTheory.Perm.Basic

/-!
# Second-Order Taylor Expansions and Lie-Bracket Commutators of Euler Step Compositions

This module develops second-order asymptotic expansions in the step size `h` around `0` for
arbitrary finite compositions of explicit Euler steps `T_i(θ) = θ + h • V_i(θ)` along `C²` vector
fields `V_i` on a real normed space `E`:

1. **List-indexed Euler step compositions** (`PaperLib.Analysis.eulerStep`,
   `PaperLib.Analysis.eulerStepList`, `PaperLib.Analysis.eulerFirstOrderSum`,
   `PaperLib.Analysis.eulerSecondOrderSum`): recursive composition of Euler steps along an index
   list `l : List ι`, identification with `PaperLib.Dynamics.backwardSeqIter` and
   `PaperLib.Dynamics.forwardSeqIter`, and first- and second-order Taylor sums.
2. **Second-order expansion of arbitrary compositions**
   (`PaperLib.Analysis.isBigO_eulerStepList_sub_taylor_two`): for any finite list
   `l = [i_0, …, i_{k-1}]` of vector fields `C²` at `θ`,
   `T_{i_0} ∘ ⋯ ∘ T_{i_{k-1}}(θ) = θ + h • ∑ u, V_{l[u]}(θ) +`
   `h^2 • ∑_{u < v} DV_{l[u]}(θ)(V_{l[v]}(θ)) + O(h^3)` as `h → 0`.
3. **Backward vs. forward Lie-bracket commutator** (`PaperLib.Analysis.vectorFieldBracket`,
   `PaperLib.Analysis.vectorFieldBracket_eq_lieBracket`,
   `PaperLib.Analysis.isBigO_backwardEuler_sub_forwardEuler`): the difference between the backward
   Euler iterate `T_0 ∘ ⋯ ∘ T_{n-1}(θ)` and the forward Euler iterate `T_{n-1} ∘ ⋯ ∘ T_0(θ)`
   equals `h^2 • ∑_{i < j} [V_i, V_j](θ) + O(h^3)`, where
   `[V, W](θ) = DV(θ)(W θ) - DW(θ)(V θ)`.
4. **Small-batch and permutation-averaged expansions**
   (`PaperLib.Analysis.isBigO_smallBatchEuler_sub_taylor_two`,
   `PaperLib.Analysis.isBigO_permAvgEuler_sub_taylor_two`): forward small-batch composition
   `(I + h' V_{c-1}) ∘ ⋯ ∘ (I + h' V_0)(θ)` has second-order term
   `h'^2 • ∑_{i < j} DV_j(θ)(V_i θ)`, while averaging over all permutations `σ ∈ Perm(Fin c)`
   symmetrizes the second-order term to `(1 / 2) • h'^2 • ∑_{i ≠ j} DV_i(θ)(V_j θ) + O(h'^3)`.

## Main definitions

- `PaperLib.Analysis.eulerStep`, `PaperLib.Analysis.eulerStepList`: explicit Euler step and
  list-indexed Euler step composition.
- `PaperLib.Analysis.eulerFirstOrderSum`, `PaperLib.Analysis.eulerSecondOrderSum`: first- and
  second-order Taylor sums of Euler step compositions.
- `PaperLib.Analysis.vectorFieldBracket`: vector-field Lie-bracket commutator.

## Main results

- `PaperLib.Analysis.eulerStep_apply`, `PaperLib.Analysis.eulerStep_zero`,
  `PaperLib.Analysis.eulerStepList_nil`, `PaperLib.Analysis.eulerStepList_cons`,
  `PaperLib.Analysis.eulerStepList_eval_zero`,
  `PaperLib.Analysis.eulerStepList_backwardSeqIter`,
  `PaperLib.Analysis.eulerStepList_forwardSeqIter`: recursion and sequence-iteration identities.
- `PaperLib.Analysis.eulerFirstOrderSum_nil`, `PaperLib.Analysis.eulerFirstOrderSum_cons`,
  `PaperLib.Analysis.eulerSecondOrderSum_nil`, `PaperLib.Analysis.eulerSecondOrderSum_cons`:
  first- and second-order Taylor sum recursions.
- `PaperLib.Analysis.vectorFieldBracket_def`,
  `PaperLib.Analysis.vectorFieldBracket_eq_lieBracket`: definitional and Mathlib Lie-bracket
  identities.
- `PaperLib.Analysis.isBigO_eulerStepList_sub_taylor_two`: second-order Taylor expansion of
  arbitrary Euler step compositions.
- `PaperLib.Analysis.isBigO_backwardEuler_sub_forwardEuler`: backward-versus-forward Lie-bracket
  commutator expansion.
- `PaperLib.Analysis.isBigO_smallBatchEuler_sub_taylor_two`,
  `PaperLib.Analysis.isBigO_permAvgEuler_sub_taylor_two`: small-batch and permutation-averaged
  second-order expansions.

## References

* E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration*, Springer-Verlag, Berlin,
  2002, doi:10.1007/978-3-662-05018-7.
* L. Perko, *Differential Equations and Dynamical Systems*, Springer-Verlag, New York, 2001,
  doi:10.1007/978-1-4613-0003-8.
-/

public section

open Asymptotics Filter PaperLib.Dynamics Topology
open scoped BigOperators ContDiff

namespace PaperLib.Analysis

section Definitions

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Single explicit Euler step `θ + h • V θ` along a vector field `V : E → E` with step size
`h : ℝ`. -/
def eulerStep (V : E → E) (h : ℝ) (θ : E) : E :=
  θ + h • V θ

@[grind =]
lemma eulerStep_apply (V : E → E) (h : ℝ) (θ : E) :
    eulerStep V h θ = θ + h • V θ := by rfl

lemma eulerStep_zero (V : E → E) (θ : E) :
    eulerStep V 0 θ = θ := by simp [eulerStep]

/-- Composition of explicit Euler steps along a finite index list `l : List ι`, applied right to
left: `eulerStepList V [i₀, i₁] h θ = eulerStep (V i₀) h (eulerStep (V i₁) h θ)`. -/
def eulerStepList (V : ι → E → E) : List ι → ℝ → E → E
  | [], _, θ => θ
  | i :: l, h, θ => eulerStep (V i) h (eulerStepList V l h θ)

@[simp, grind =]
lemma eulerStepList_nil (V : ι → E → E) (h : ℝ) (θ : E) :
    eulerStepList V [] h θ = θ := by rfl

@[simp, grind =]
lemma eulerStepList_cons (V : ι → E → E) (i : ι) (l : List ι) (h : ℝ) (θ : E) :
    eulerStepList V (i :: l) h θ = eulerStep (V i) h (eulerStepList V l h θ) := by rfl

@[simp, grind =]
lemma eulerStepList_eval_zero (V : ι → E → E) (l : List ι) (θ : E) :
    eulerStepList V l 0 θ = θ := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih, eulerStep_zero]

private lemma eulerStepList_map {κ : Type*}
    (V : κ → E → E) (g : ι → κ) (l : List ι) (h : ℝ) (θ : E) :
    eulerStepList V (l.map g) h θ = eulerStepList (fun i ↦ V (g i)) l h θ := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Evaluating `eulerStepList` along `[0, 1, …, n - 1]` reproduces `backwardSeqIter`. -/
theorem eulerStepList_backwardSeqIter (V : ℕ → E → E) (n : ℕ) (h : ℝ) (θ : E) :
    eulerStepList V (List.ofFn (fun i : Fin n ↦ i.val)) h θ =
      backwardSeqIter (fun i ↦ eulerStep (V i) h) n θ := by
  induction n generalizing V with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, eulerStepList_cons, backwardSeqIter_succ_left]
    simp only [Fin.val_zero, Fin.val_succ]
    have hmap : List.ofFn (fun i : Fin n ↦ i.val + 1) =
        (List.ofFn (fun i : Fin n ↦ i.val)).map (· + 1) := List.map_ofFn.symm
    rw [hmap, eulerStepList_map]
    exact congrArg (eulerStep (V 0) h) (ih (fun k ↦ V (k + 1)))

/-- Evaluating `eulerStepList` along `[n - 1, …, 1, 0]` reproduces `forwardSeqIter`. -/
theorem eulerStepList_forwardSeqIter (V : ℕ → E → E) (n : ℕ) (h : ℝ) (θ : E) :
    eulerStepList V (List.ofFn (fun i : Fin n ↦ (Fin.rev i).val)) h θ =
      forwardSeqIter (fun i ↦ eulerStep (V i) h) n θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, eulerStepList_cons, forwardSeqIter_succ]
    simp only [Fin.rev_zero, Fin.val_last, Fin.rev_succ, Fin.val_castSucc]
    exact congrArg (eulerStep (V n) h) ih

end Definitions

section FirstOrderSum

variable {ι E : Type*} [AddCommGroup E]

/-- First-order Taylor coefficient `∑ u, V l[u] θ` of `eulerStepList V l h θ`. -/
def eulerFirstOrderSum (V : ι → E → E) (l : List ι) (θ : E) : E :=
  ∑ u : Fin l.length, V l[u] θ

@[simp, grind =]
lemma eulerFirstOrderSum_nil (V : ι → E → E) (θ : E) :
    eulerFirstOrderSum V [] θ = 0 := by
  simp [eulerFirstOrderSum]

@[simp]
lemma eulerFirstOrderSum_cons (V : ι → E → E) (i : ι) (l : List ι) (θ : E) :
    eulerFirstOrderSum V (i :: l) θ = V i θ + eulerFirstOrderSum V l θ := by
  simp [eulerFirstOrderSum, Fin.sum_univ_succ]

private lemma eulerFirstOrderSum_ofFn
    (V : ι → E → E) {m : ℕ} (f : Fin m → ι) (θ : E) :
    eulerFirstOrderSum V (List.ofFn f) θ = ∑ i : Fin m, V (f i) θ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, eulerFirstOrderSum_cons, Fin.sum_univ_succ, ih]

end FirstOrderSum

section TaylorTwo

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order Taylor coefficient `∑_{u < v} DV_{l[u]}(θ)(V_{l[v]} θ)` of `eulerStepList V l h θ`.
-/
noncomputable def eulerSecondOrderSum (V : ι → E → E) (l : List ι) (θ : E) : E :=
  ∑ u : Fin l.length, ∑ v : Fin l.length,
    if u < v then fderiv ℝ (V l[u]) θ (V l[v] θ) else 0

@[simp, grind =]
lemma eulerSecondOrderSum_nil (V : ι → E → E) (θ : E) :
    eulerSecondOrderSum V [] θ = 0 := by
  simp [eulerSecondOrderSum]

@[simp]
lemma eulerSecondOrderSum_cons (V : ι → E → E) (i : ι) (l : List ι) (θ : E) :
    eulerSecondOrderSum V (i :: l) θ =
      fderiv ℝ (V i) θ (eulerFirstOrderSum V l θ) + eulerSecondOrderSum V l θ := by
  simp only [eulerSecondOrderSum, eulerFirstOrderSum, List.length_cons]
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp [Fin.succ_pos, map_sum]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_lt_succ_iff]

/-- Vector field Lie bracket `[V, W](θ) = DV(θ)(W θ) - DW(θ)(V θ)`. -/
noncomputable def vectorFieldBracket (V W : E → E) (θ : E) : E :=
  fderiv ℝ V θ (W θ) - fderiv ℝ W θ (V θ)

theorem vectorFieldBracket_def (V W : E → E) (θ : E) :
    vectorFieldBracket V W θ = fderiv ℝ V θ (W θ) - fderiv ℝ W θ (V θ) := by rfl

/-- Bridge to Mathlib's `VectorField.lieBracket`: `[V, W](θ) = VectorField.lieBracket ℝ W V θ`. -/
theorem vectorFieldBracket_eq_lieBracket (V W : E → E) (θ : E) :
    vectorFieldBracket V W θ = VectorField.lieBracket ℝ W V θ := by rfl

private lemma isBigO_sub_fderiv_of_contDiffAt_two {f : E → E} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    (fun y ↦ f y - f x - fderiv ℝ f x (y - x)) =O[𝓝 x] fun y ↦ ‖y - x‖ ^ 2 := by
  have hf_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by norm_num)
  have hf_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    hf_ev.mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  obtain ⟨C, hC0, hC⟩ := hf'_diff.isBigO_sub.exists_nonneg
  have hev : ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ C * ‖y - x‖ :=
    hf_diff.and hC.bound
  obtain ⟨r, hr0, hr⟩ := Metric.nhds_basis_ball.eventually_iff.1 hev
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Metric.nhds_basis_ball.eventually_iff.2 ⟨r, hr0, fun y hy ↦ ?_⟩⟩
  let g : E → E := fun z ↦ f z - f x - fderiv ℝ f x (z - x)
  have hsub : Metric.closedBall x ‖y - x‖ ⊆ Metric.ball x r := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    exact hz.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  have hg_diff : ∀ z ∈ Metric.closedBall x ‖y - x‖, DifferentiableAt ℝ g z := by
    intro z hz
    exact ((hr (hsub hz)).1.sub_const _).sub
      ((fderiv ℝ f x).differentiableAt.comp z
        ((differentiableAt_id : DifferentiableAt ℝ id z).sub_const x))
  have hg_bound : ∀ z ∈ Metric.closedBall x ‖y - x‖, ‖fderiv ℝ g z‖ ≤ C * ‖y - x‖ := by
    intro z hz
    have hzd : DifferentiableAt ℝ f z := (hr (hsub hz)).1
    have hderiv_eq : fderiv ℝ g z = fderiv ℝ f z - fderiv ℝ f x := by
      have h1 : HasFDerivAt (fun z ↦ f z - f x - fderiv ℝ f x (z - x))
          (fderiv ℝ f z - fderiv ℝ f x) z :=
        (hzd.hasFDerivAt.sub_const (f x)).sub
          ((fderiv ℝ f x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x))
      exact h1.fderiv
    rw [hderiv_eq]
    have hz_ball : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖z - x‖ := (hr (hsub hz)).2
    have hz_norm : ‖z - x‖ ≤ ‖y - x‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    exact hz_ball.trans (mul_le_mul_of_nonneg_left hz_norm hC0)
  have hy_mem : y ∈ Metric.closedBall x ‖y - x‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have hmv := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le
    hg_diff hg_bound (Metric.mem_closedBall_self (norm_nonneg _)) hy_mem
  have hg_x : g x = 0 := by simp [g]
  rw [hg_x, sub_zero] at hmv
  simpa [g, sq, mul_assoc, abs_of_nonneg (norm_nonneg _)] using hmv

private lemma isBigO_smul_taylor_one_comp {f : E → E} {θ : E}
    (hf : ContDiffAt ℝ 2 f θ) {X : ℝ → E}
    (hX : (fun h : ℝ ↦ X h - θ) =O[𝓝 0] (fun h : ℝ ↦ h)) :
    (fun h : ℝ ↦ h • (f (X h) - f θ - fderiv ℝ f θ (X h - θ))) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 3) := by
  have htend : Tendsto X (𝓝 0) (𝓝 θ) := by
    have h0 : Tendsto (fun h : ℝ ↦ X h - θ) (𝓝 0) (𝓝 0) :=
      hX.trans_tendsto tendsto_id
    simpa using h0.add_const θ
  have hrem : (fun h : ℝ ↦ f (X h) - f θ - fderiv ℝ f θ (X h - θ)) =O[𝓝 0]
      (fun h : ℝ ↦ ‖X h - θ‖ ^ 2) :=
    (isBigO_sub_fderiv_of_contDiffAt_two hf).comp_tendsto htend
  have hsq : (fun h : ℝ ↦ ‖X h - θ‖ ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
    have hn : (fun h : ℝ ↦ ‖X h - θ‖) =O[𝓝 0] (fun h : ℝ ↦ ‖h‖) := hX.norm_norm
    simpa using hn.pow 2
  have hquad : (fun h : ℝ ↦ f (X h) - f θ - fderiv ℝ f θ (X h - θ)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 2) :=
    hrem.trans hsq
  have hid : (fun h : ℝ ↦ h) =O[𝓝 0] (fun h : ℝ ↦ h) := isBigO_refl _ _
  have hsmul := hid.smul hquad
  refine hsmul.congr' EventuallyEq.rfl (Eventually.of_forall fun h ↦ ?_)
  simp [pow_succ']

private lemma isBigO_id_nhds_zero_one :
    (fun h : ℝ ↦ h) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, (Metric.tendsto_nhds.1 tendsto_id 1 one_pos).mono fun h hh ↦ ?_⟩
  simpa using hh.le

private lemma isBigO_id_smul_const (c : E) :
    (fun h : ℝ ↦ h • c) =O[𝓝 0] (fun h : ℝ ↦ h) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖c‖, Eventually.of_forall fun h ↦ ?_⟩
  simp [norm_smul, mul_comm]

private lemma isBigO_sq_smul_const (c : E) :
    (fun h : ℝ ↦ h ^ 2 • c) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖c‖, Eventually.of_forall fun h ↦ ?_⟩
  simp [norm_smul, mul_comm]

/-- **Second-Order Taylor Expansion of Euler Step Compositions.**
For any finite index list `l : List ι` and family of vector fields `V : ι → E → E` that are `C²`
at `θ`, `eulerStepList V l h θ = θ + h • eulerFirstOrderSum V l θ +`
`h ^ 2 • eulerSecondOrderSum V l θ + O(h ^ 3)` as `h → 0`. -/
theorem isBigO_eulerStepList_sub_taylor_two (V : ι → E → E) (l : List ι) (θ : E)
    (hV : ∀ i ∈ l, ContDiffAt ℝ 2 (V i) θ) :
    (fun h : ℝ ↦ eulerStepList V l h θ -
      (θ + h • eulerFirstOrderSum V l θ + h ^ 2 • eulerSecondOrderSum V l θ))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  induction l with
  | nil =>
    simp only [eulerStepList_nil, eulerFirstOrderSum_nil, smul_zero, add_zero,
      eulerSecondOrderSum_nil, sub_self]
    exact isBigO_zero _ _
  | cons i l ih =>
    have hi : ContDiffAt ℝ 2 (V i) θ := hV i List.mem_cons_self
    have hl : ∀ j ∈ l, ContDiffAt ℝ 2 (V j) θ :=
      fun j hj ↦ hV j (List.mem_cons_of_mem i hj)
    have hR1 : (fun h : ℝ ↦ eulerStepList V l h θ -
        (θ + h • eulerFirstOrderSum V l θ + h ^ 2 • eulerSecondOrderSum V l θ))
        =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := ih hl
    have hsq_to_id : (fun h : ℝ ↦ h ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h) := by
      simpa [sq] using (isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).mul isBigO_id_nhds_zero_one
    have hcub_to_sq : (fun h : ℝ ↦ h ^ 3) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
      have h1 : (fun h : ℝ ↦ h ^ 2 * h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2 * 1) :=
        (isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).mul isBigO_id_nhds_zero_one
      simpa [pow_succ] using h1
    have hcub_to_id : (fun h : ℝ ↦ h ^ 3) =O[𝓝 0] (fun h : ℝ ↦ h) :=
      hcub_to_sq.trans hsq_to_id
    have hX_sub : (fun h : ℝ ↦ eulerStepList V l h θ - θ) =O[𝓝 0] (fun h : ℝ ↦ h) := by
      have hdecomp : (fun h : ℝ ↦ eulerStepList V l h θ - θ) =
          (fun h : ℝ ↦ (eulerStepList V l h θ -
            (θ + h • eulerFirstOrderSum V l θ + h ^ 2 • eulerSecondOrderSum V l θ)) +
            (h • eulerFirstOrderSum V l θ + h ^ 2 • eulerSecondOrderSum V l θ)) := by
        ext h
        abel
      rw [hdecomp]
      refine (hR1.trans hcub_to_id).add ?_
      exact (isBigO_id_smul_const _).add ((isBigO_sq_smul_const _).trans hsq_to_id)
    have hTaylor1 := isBigO_smul_taylor_one_comp hi hX_sub
    have hR2 : (fun h : ℝ ↦ h • fderiv ℝ (V i) θ
        (eulerStepList V l h θ - (θ + h • eulerFirstOrderSum V l θ))) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ 3) := by
      have hinner : (fun h : ℝ ↦ eulerStepList V l h θ -
          (θ + h • eulerFirstOrderSum V l θ)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
        have hdecomp : (fun h : ℝ ↦ eulerStepList V l h θ -
            (θ + h • eulerFirstOrderSum V l θ)) =
            (fun h : ℝ ↦ (eulerStepList V l h θ -
              (θ + h • eulerFirstOrderSum V l θ + h ^ 2 • eulerSecondOrderSum V l θ)) +
              h ^ 2 • eulerSecondOrderSum V l θ) := by
          ext h
          abel
        rw [hdecomp]
        exact (hR1.trans hcub_to_sq).add (isBigO_sq_smul_const _)
      have hlin : (fun h : ℝ ↦ fderiv ℝ (V i) θ
          (eulerStepList V l h θ - (θ + h • eulerFirstOrderSum V l θ))) =O[𝓝 0]
          (fun h : ℝ ↦ h ^ 2) :=
        ((fderiv ℝ (V i) θ).isBigO_comp _ _).trans hinner
      have hsmul := (isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).smul hlin
      refine hsmul.congr' EventuallyEq.rfl (Eventually.of_forall fun h ↦ ?_)
      simp [pow_succ']
    have htotal : (fun h : ℝ ↦ eulerStepList V (i :: l) h θ -
        (θ + h • eulerFirstOrderSum V (i :: l) θ + h ^ 2 • eulerSecondOrderSum V (i :: l) θ)) =
        (fun h : ℝ ↦ (eulerStepList V l h θ -
          (θ + h • eulerFirstOrderSum V l θ + h ^ 2 • eulerSecondOrderSum V l θ)) +
          h • (V i (eulerStepList V l h θ) - V i θ -
            fderiv ℝ (V i) θ (eulerStepList V l h θ - θ)) +
          h • fderiv ℝ (V i) θ
            (eulerStepList V l h θ - (θ + h • eulerFirstOrderSum V l θ))) := by
      ext h
      set X := eulerStepList V l h θ
      set S1 := eulerFirstOrderSum V l θ
      have hlin1 : fderiv ℝ (V i) θ (X - θ) =
          fderiv ℝ (V i) θ (X - (θ + h • S1)) + h • fderiv ℝ (V i) θ S1 := by
        have hsub : X - θ = (X - (θ + h • S1)) + h • S1 := by abel
        rw [hsub, map_add, map_smul]
      simp only [eulerStepList_cons, eulerStep_apply, eulerFirstOrderSum_cons,
        eulerSecondOrderSum_cons]
      rw [smul_add, smul_add, hlin1]
      simp only [smul_sub, smul_add, smul_smul, ← sq]
      abel
    rw [htotal]
    exact (hR1.add hTaylor1).add hR2

private lemma eulerSecondOrderSum_ofFn
    (V : ι → E → E) {m : ℕ} (f : Fin m → ι) (θ : E) :
    eulerSecondOrderSum V (List.ofFn f) θ =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then fderiv ℝ (V (f i)) θ (V (f j) θ) else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, eulerSecondOrderSum_cons, eulerFirstOrderSum_ofFn, ih, Fin.sum_univ_succ]
    congr 1
    · rw [Fin.sum_univ_succ]
      simp [Fin.succ_pos, map_sum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_lt_succ_iff]

/-- **Backward vs. Forward Lie-Bracket Expansion.**
For a sequence `V : ℕ → E → E` of vector fields that are `C²` at `θ`, the difference between the
`n`-step backward Euler iterate and `n`-step forward Euler iterate satisfies
`backwardEuler - forwardEuler - h ^ 2 • ∑_{i < j} [V_i, V_j](θ) = O(h ^ 3)` as `h → 0`. -/
theorem isBigO_backwardEuler_sub_forwardEuler (V : ℕ → E → E) (n : ℕ) (θ : E)
    (hV : ∀ i < n, ContDiffAt ℝ 2 (V i) θ) :
    (fun h : ℝ ↦
      backwardSeqIter (fun i ↦ eulerStep (V i) h) n θ -
      forwardSeqIter (fun i ↦ eulerStep (V i) h) n θ -
      h ^ 2 • ∑ i : Fin n, ∑ j : Fin n,
        if i < j then vectorFieldBracket (V i.val) (V j.val) θ else 0)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  let lBwd : List ℕ := List.ofFn (fun i : Fin n ↦ i.val)
  let lFwd : List ℕ := List.ofFn (fun i : Fin n ↦ (Fin.rev i).val)
  have hbwd_eq : ∀ h, backwardSeqIter (fun i ↦ eulerStep (V i) h) n θ =
      eulerStepList V lBwd h θ :=
    fun h ↦ (eulerStepList_backwardSeqIter V n h θ).symm
  have hfwd_eq : ∀ h, forwardSeqIter (fun i ↦ eulerStep (V i) h) n θ =
      eulerStepList V lFwd h θ :=
    fun h ↦ (eulerStepList_forwardSeqIter V n h θ).symm
  have hVbwd : ∀ i ∈ lBwd, ContDiffAt ℝ 2 (V i) θ := by
    intro i hi
    rw [List.mem_ofFn] at hi
    obtain ⟨u, rfl⟩ := hi
    exact hV u.val u.isLt
  have hVfwd : ∀ i ∈ lFwd, ContDiffAt ℝ 2 (V i) θ := by
    intro i hi
    rw [List.mem_ofFn] at hi
    obtain ⟨u, rfl⟩ := hi
    exact hV (Fin.rev u).val (Fin.rev u).isLt
  have hTB := isBigO_eulerStepList_sub_taylor_two V lBwd θ hVbwd
  have hTF := isBigO_eulerStepList_sub_taylor_two V lFwd θ hVfwd
  have h1_eq : eulerFirstOrderSum V lBwd θ = eulerFirstOrderSum V lFwd θ := by
    rw [eulerFirstOrderSum_ofFn V (fun i : Fin n ↦ i.val),
      eulerFirstOrderSum_ofFn V (fun i : Fin n ↦ (Fin.rev i).val)]
    exact (Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ V i.val θ)).symm
  have h2_bwd : eulerSecondOrderSum V lBwd θ =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then fderiv ℝ (V i.val) θ (V j.val θ) else 0 :=
    eulerSecondOrderSum_ofFn V (fun i : Fin n ↦ i.val) θ
  have h2_fwd : eulerSecondOrderSum V lFwd θ =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then fderiv ℝ (V j.val) θ (V i.val θ) else 0 := by
    rw [eulerSecondOrderSum_ofFn V (fun i : Fin n ↦ (Fin.rev i).val) θ]
    refine (Fintype.sum_equiv Fin.revPerm _
      (fun j : Fin n ↦ ∑ i : Fin n,
        if i < j then fderiv ℝ (V j.val) θ (V i.val θ) else 0) fun u ↦ ?_).trans
      Finset.sum_comm
    refine Fintype.sum_equiv Fin.revPerm _ _ fun v ↦ ?_
    simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
  have hbr_eq : (∑ i : Fin n, ∑ j : Fin n,
      if i < j then vectorFieldBracket (V i.val) (V j.val) θ else 0) =
      eulerSecondOrderSum V lBwd θ - eulerSecondOrderSum V lFwd θ := by
    rw [h2_bwd, h2_fwd, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rfl
    · simp
  have hdiff : (fun h : ℝ ↦
      backwardSeqIter (fun i ↦ eulerStep (V i) h) n θ -
      forwardSeqIter (fun i ↦ eulerStep (V i) h) n θ -
      h ^ 2 • ∑ i : Fin n, ∑ j : Fin n,
        if i < j then vectorFieldBracket (V i.val) (V j.val) θ else 0) =
      (fun h : ℝ ↦ (eulerStepList V lBwd h θ -
        (θ + h • eulerFirstOrderSum V lBwd θ + h ^ 2 • eulerSecondOrderSum V lBwd θ)) -
        (eulerStepList V lFwd h θ -
        (θ + h • eulerFirstOrderSum V lFwd θ + h ^ 2 • eulerSecondOrderSum V lFwd θ))) := by
    ext h
    rw [hbwd_eq, hfwd_eq, hbr_eq, h1_eq, smul_sub]
    abel
  rw [hdiff]
  exact hTB.sub hTF

/-- **Forward Small-Batch Second-Order Expansion.**
For `c` vector fields `V : Fin c → E → E` that are `C²` at `θ`, the forward composition
`(I + h' V_{c-1}) ∘ ⋯ ∘ (I + h' V_0)(θ)` satisfies
`forwardSeqIter (fun i ↦ eulerStep (V i) h') c θ =`
`θ + h' • ∑ i, V i θ + h'^2 • ∑_{i < j} DV_j(θ)(V_i θ) + O(h'^3)` as `h' → 0`. -/
theorem isBigO_smallBatchEuler_sub_taylor_two (c : ℕ) (V : Fin c → E → E) (θ : E)
    (hV : ∀ i : Fin c, ContDiffAt ℝ 2 (V i) θ) :
    (fun h' : ℝ ↦
      eulerStepList V (List.ofFn Fin.rev) h' θ -
      (θ + h' • (∑ i : Fin c, V i θ) +
        h' ^ 2 • (∑ i : Fin c, ∑ j : Fin c,
          if i < j then fderiv ℝ (V j) θ (V i θ) else 0)))
      =O[𝓝 0] (fun h' : ℝ ↦ h' ^ 3) := by
  let l := List.ofFn (Fin.rev : Fin c → Fin c)
  have hl : ∀ i ∈ l, ContDiffAt ℝ 2 (V i) θ := fun i _ ↦ hV i
  have hT := isBigO_eulerStepList_sub_taylor_two V l θ hl
  have h1 : eulerFirstOrderSum V l θ = ∑ i : Fin c, V i θ := by
    rw [eulerFirstOrderSum_ofFn V Fin.rev θ]
    exact Equiv.sum_comp Fin.revPerm (fun i : Fin c ↦ V i θ)
  have h2 : eulerSecondOrderSum V l θ =
      ∑ i : Fin c, ∑ j : Fin c, if i < j then fderiv ℝ (V j) θ (V i θ) else 0 := by
    rw [eulerSecondOrderSum_ofFn V Fin.rev θ]
    refine (Fintype.sum_equiv Fin.revPerm _
      (fun j : Fin c ↦ ∑ i : Fin c,
        if i < j then fderiv ℝ (V j) θ (V i θ) else 0) fun u ↦ ?_).trans
      Finset.sum_comm
    refine Fintype.sum_equiv Fin.revPerm _ _ fun v ↦ ?_
    simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
  simpa [l, h1, h2] using hT

private lemma sum_perm_apply_lt_eq_half {c : ℕ} (A : Fin c → Fin c → E) :
    (∑ σ : Equiv.Perm (Fin c), ∑ u : Fin c, ∑ v : Fin c,
      if u < v then A (σ u) (σ v) else 0) =
    (Nat.factorial c) • ((2 : ℝ)⁻¹ • ∑ i : Fin c, ∑ j : Fin c, if i ≠ j then A i j else 0) := by
  by_cases hc : c ≤ 1
  · have hlt_empty : ∀ u v : Fin c, ¬ (u < v) := fun u v huv ↦ by omega
    have hne_empty : ∀ i j : Fin c, ¬ (i ≠ j) := fun i j hij ↦ hij (Fin.ext (by omega))
    simp [hlt_empty, hne_empty]
  · push Not at hc
    have hswap : ∀ u v : Fin c, u ≠ v → ∀ i₁ j₁ i₂ j₂ : Fin c, i₁ ≠ j₁ → i₂ ≠ j₂ →
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin c) ↦ σ u = i₁ ∧ σ v = j₁)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin c) ↦ σ u = i₂ ∧ σ v = j₂)).card := by
      intro u v _ i₁ j₁ i₂ j₂ hij₁ hij₂
      let τ₁ := Equiv.swap i₁ i₂
      let τ := Equiv.swap (τ₁ j₁) j₂ * τ₁
      have hτ₁_ne : τ₁ j₁ ≠ i₂ := by
        intro h
        have h' : τ₁ j₁ = τ₁ i₁ := h.trans (Equiv.swap_apply_left i₁ i₂).symm
        exact hij₁ (τ₁.injective h').symm
      have hτi : τ i₁ = i₂ := by
        simp only [τ, τ₁, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hτ₁_ne.symm hij₂
      have hτj : τ j₁ = j₂ := by
        simp only [τ, τ₁, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply] at hσ ⊢
        exact ⟨hσ.1 ▸ hτi, hσ.2 ▸ hτj⟩
      · intro σ₁ _ σ₂ _ h
        exact mul_left_cancel h
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        refine ⟨τ⁻¹ * σ, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
        exact ⟨(Equiv.symm_apply_eq τ).2 (hσ.1.symm ▸ hτi.symm),
          (Equiv.symm_apply_eq τ).2 (hσ.2.symm ▸ hτj.symm)⟩
    have hfiber : ∀ u v : Fin c, u ≠ v → ∀ i j : Fin c, i ≠ j →
        c * (c - 1) * (Finset.univ.filter (fun σ : Equiv.Perm (Fin c) ↦ σ u = i ∧ σ v = j)).card =
          Nat.factorial c := by
      intro u v huv i j hij
      let S : Finset (Fin c × Fin c) := Finset.univ.filter (fun p : Fin c × Fin c ↦ p.1 ≠ p.2)
      have hScard : S.card = c * (c - 1) := by
        have huniv : (Finset.univ : Finset (Fin c × Fin c)).card = c * c := by simp
        have hdiag : (Finset.univ.filter (fun p : Fin c × Fin c ↦ p.1 = p.2)).card = c := by
          have hbij : (Finset.univ.filter (fun p : Fin c × Fin c ↦ p.1 = p.2)).card =
              (Finset.univ : Finset (Fin c)).card := by
            refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
            · intro p _; exact Finset.mem_univ _
            · intro p₁ hp₁ p₂ hp₂ h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
              ext
              · exact congrArg Fin.val h
              · exact congrArg Fin.val (hp₁.symm.trans (h.trans hp₂))
            · intro a _; exact ⟨(a, a), by simp, rfl⟩
          simpa using hbij
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin c × Fin c))) (p := fun p : Fin c × Fin c ↦ p.1 = p.2)
        have hS_eq : S = Finset.univ.filter (fun p : Fin c × Fin c ↦ ¬ p.1 = p.2) := rfl
        rw [hdiag, huniv, ← hS_eq] at hsplit
        have hcc : c * c = c + c * (c - 1) := by
          cases c with
          | zero => omega
          | succ m => simp [Nat.mul_succ]; ring
        omega
      have hpart : (∑ p ∈ S,
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin c) ↦ σ u = p.1 ∧ σ v = p.2)).card) =
          (Finset.univ : Finset (Equiv.Perm (Fin c))).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext σ
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, S,
            Prod.exists]
          exact ⟨fun _ ↦ trivial,
            fun _ ↦ ⟨σ u, σ v, fun h ↦ huv (σ.injective h), rfl, rfl⟩⟩
        · intro p₁ _ p₂ _ hp
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro σ h₁ h₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact hp (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2))
      have hconst : ∀ p ∈ S,
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin c) ↦ σ u = p.1 ∧ σ v = p.2)).card =
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin c) ↦ σ u = i ∧ σ v = j)).card :=
        fun p hp ↦ hswap u v huv p.1 p.2 i j (Finset.mem_filter.1 hp).2 hij
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hScard,
        Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hpart
      exact hpart
    have hpair_sum : ∀ u v : Fin c, u ≠ v →
        (∑ σ : Equiv.Perm (Fin c), A (σ u) (σ v)) =
        ∑ i : Fin c, ∑ j : Fin c,
          if i ≠ j then
            ((Finset.univ.filter (fun σ : Equiv.Perm (Fin c) ↦ σ u = i ∧ σ v = j)).card : ℕ) •
              A i j
          else 0 := by
      intro u v huv
      have hsplit : ∀ σ : Equiv.Perm (Fin c),
          A (σ u) (σ v) = ∑ i : Fin c, ∑ j : Fin c,
            if i ≠ j then (if σ u = i ∧ σ v = j then A i j else 0) else 0 := by
        intro σ
        rw [Finset.sum_eq_single (σ u)]
        · rw [Finset.sum_eq_single (σ v)]
          · have huv' : σ u ≠ σ v := fun h ↦ huv (σ.injective h)
            simp [huv']
          · intro j _ hj
            split_ifs with hij hmem
            · exact absurd hmem.2.symm hj
            · rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hij hmem
          · exact absurd hmem.1.symm hi
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hsplit]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Finset.sum_ite, Finset.filter_and]
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, u]
      rw [Finset.sum_comm]
    have hinner_eq : ∀ u v : Fin c, u < v →
        (∑ σ : Equiv.Perm (Fin c), A (σ u) (σ v)) =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin c) ↦ σ u = ⟨0, by omega⟩ ∧
          σ v = ⟨1, by omega⟩)).card •
          ∑ i : Fin c, ∑ j : Fin c, if i ≠ j then A i j else 0 := by
      intro u v huv
      rw [hpair_sum u v huv.ne, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · congr 1
        exact hswap u v huv.ne i j ⟨0, by omega⟩ ⟨1, by omega⟩ hij (by simp)
      · simp
    have hite_sum : ∀ u v : Fin c,
        (∑ σ : Equiv.Perm (Fin c), if u < v then A (σ u) (σ v) else 0) =
        if u < v then ∑ σ : Equiv.Perm (Fin c), A (σ u) (σ v) else 0 := by
      intro u v
      split_ifs <;> simp
    simp_rw [hite_sum]
    have hreplace : (∑ u : Fin c, ∑ v : Fin c,
        if u < v then ∑ σ : Equiv.Perm (Fin c), A (σ u) (σ v) else 0) =
        (∑ u : Fin c, ∑ v : Fin c,
          if u < v then
            (Finset.univ.filter (fun σ : Equiv.Perm (Fin c) ↦ σ u = ⟨0, by omega⟩ ∧
              σ v = ⟨1, by omega⟩)).card
          else 0) •
          ∑ i : Fin c, ∑ j : Fin c, if i ≠ j then A i j else 0 := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with huv
      · exact hinner_eq u v huv
      · simp
    rw [hreplace]
    set K : Fin c → Fin c → ℕ := fun u v ↦
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin c) ↦ σ u = ⟨0, by omega⟩ ∧
        σ v = ⟨1, by omega⟩)).card
    have hK_eq : ∀ u v : Fin c, u < v → c * (c - 1) * K u v = Nat.factorial c :=
      fun u v huv ↦ hfiber u v huv.ne ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    have hlt_count : 2 * (∑ u : Fin c, ∑ v : Fin c, if u < v then 1 else 0) = c * (c - 1) := by
      have h1 : (∑ u : Fin c, ∑ v : Fin c, if u < v then 1 else 0) =
          (∑ u : Fin c, ∑ v : Fin c, if v < u then 1 else 0) := by
        rw [Finset.sum_comm]
      have h2 : (∑ u : Fin c, ∑ v : Fin c, if u < v then 1 else 0) +
          (∑ u : Fin c, ∑ v : Fin c, if v < u then 1 else 0) =
          ∑ u : Fin c, ∑ v : Fin c, if u ≠ v then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rcases lt_trichotomy u v with hlt | rfl | hgt
        · simp [hlt, hlt.not_gt, hlt.ne]
        · simp
        · simp [hgt, hgt.not_gt, hgt.ne']
      have h3 : (∑ u : Fin c, ∑ v : Fin c, if u ≠ v then (1 : ℕ) else 0) = c * (c - 1) := by
        have hrow : ∀ u : Fin c, (∑ v : Fin c, if u ≠ v then (1 : ℕ) else 0) = c - 1 := by
          intro u
          have hsub : (∑ v : Fin c, if u ≠ v then (1 : ℕ) else 0) +
              (∑ v : Fin c, if u = v then (1 : ℕ) else 0) = ∑ _v : Fin c, 1 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases huv : u = v <;> simp [huv]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
            Finset.card_fin, smul_eq_mul, mul_one] at hsub
          omega
        simp_rw [hrow]
        simp
      omega
    have htotal_nat : 2 * (∑ u : Fin c, ∑ v : Fin c, if u < v then K u v else 0) =
        Nat.factorial c := by
      have hmul : c * (c - 1) * (2 * ∑ u : Fin c, ∑ v : Fin c, if u < v then K u v else 0) =
          c * (c - 1) * Nat.factorial c := by
        calc
          c * (c - 1) * (2 * ∑ u : Fin c, ∑ v : Fin c, if u < v then K u v else 0)
              = 2 * (∑ u : Fin c, ∑ v : Fin c,
                if u < v then c * (c - 1) * K u v else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            simp_rw [Finset.mul_sum, mul_ite, mul_zero, mul_left_comm]
          _ = 2 * (∑ u : Fin c, ∑ v : Fin c, if u < v then Nat.factorial c else 0) := by
            congr 3
            ext u
            congr 2
            ext v
            split_ifs with huv
            · exact hK_eq u v huv
            · rfl
          _ = (2 * ∑ u : Fin c, ∑ v : Fin c, if u < v then 1 else 0) * Nat.factorial c := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_ite, mul_one, mul_zero,
              ite_mul, zero_mul]
          _ = c * (c - 1) * Nat.factorial c := by rw [hlt_count]
      have hpos : 0 < c * (c - 1) := Nat.mul_pos (by omega) (by omega)
      exact Nat.mul_left_cancel hpos hmul
    have hcast : ((∑ u : Fin c, ∑ v : Fin c, if u < v then K u v else 0 : ℕ) : ℝ) =
        (Nat.factorial c : ℝ) * (2 : ℝ)⁻¹ := by
      have hreal : (2 : ℝ) * ((∑ u : Fin c, ∑ v : Fin c, if u < v then K u v else 0 : ℕ) : ℝ) =
          (Nat.factorial c : ℝ) := by
        exact_mod_cast htotal_nat
      linarith
    rw [← Nat.cast_smul_eq_nsmul ℝ, hcast, ← smul_smul, Nat.cast_smul_eq_nsmul ℝ]

/-- **Permutation-Averaged Second-Order Expansion.**
Averaging the `c`-step Euler composition over all permutations `σ ∈ Equiv.Perm (Fin c)` yields
`((Nat.factorial c : ℝ)⁻¹ • ∑ σ, eulerStepList V (List.ofFn σ) h' θ) =`
`θ + h' • ∑ i, V i θ + ((2 : ℝ)⁻¹ * h'^2) • ∑_{i ≠ j} DV_i(θ)(V_j θ) + O(h'^3)` as `h' → 0`. -/
theorem isBigO_permAvgEuler_sub_taylor_two (c : ℕ) (V : Fin c → E → E) (θ : E)
    (hV : ∀ i : Fin c, ContDiffAt ℝ 2 (V i) θ) :
    (fun h' : ℝ ↦
      (Nat.factorial c : ℝ)⁻¹ • (∑ σ : Equiv.Perm (Fin c), eulerStepList V (List.ofFn σ) h' θ) -
      (θ + h' • (∑ i : Fin c, V i θ) +
        ((2 : ℝ)⁻¹ * h' ^ 2) • (∑ i : Fin c, ∑ j : Fin c,
          if i ≠ j then fderiv ℝ (V i) θ (V j θ) else 0)))
      =O[𝓝 0] (fun h' : ℝ ↦ h' ^ 3) := by
  have hterm : ∀ σ : Equiv.Perm (Fin c),
      (fun h' : ℝ ↦ eulerStepList V (List.ofFn σ) h' θ -
        (θ + h' • (∑ i : Fin c, V i θ) +
          h' ^ 2 • (∑ u : Fin c, ∑ v : Fin c,
            if u < v then fderiv ℝ (V (σ u)) θ (V (σ v) θ) else 0)))
        =O[𝓝 0] (fun h' : ℝ ↦ h' ^ 3) := by
    intro σ
    have hT := isBigO_eulerStepList_sub_taylor_two V (List.ofFn σ) θ (fun i _ ↦ hV i)
    have h1 : eulerFirstOrderSum V (List.ofFn σ) θ = ∑ i : Fin c, V i θ := by
      rw [eulerFirstOrderSum_ofFn V σ θ]
      exact Equiv.sum_comp σ (fun i : Fin c ↦ V i θ)
    have h2 : eulerSecondOrderSum V (List.ofFn σ) θ =
        ∑ u : Fin c, ∑ v : Fin c, if u < v then fderiv ℝ (V (σ u)) θ (V (σ v) θ) else 0 :=
      eulerSecondOrderSum_ofFn V σ θ
    simpa [h1, h2] using hT
  have hsum : (fun h' : ℝ ↦ ∑ σ : Equiv.Perm (Fin c),
      (eulerStepList V (List.ofFn σ) h' θ -
        (θ + h' • (∑ i : Fin c, V i θ) +
          h' ^ 2 • (∑ u : Fin c, ∑ v : Fin c,
            if u < v then fderiv ℝ (V (σ u)) θ (V (σ v) θ) else 0))))
      =O[𝓝 0] (fun h' : ℝ ↦ h' ^ 3) := by
    refine (Asymptotics.IsBigO.sum fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin c)))) ↦
      hterm σ).congr' (Eventually.of_forall fun h' ↦ ?_) EventuallyEq.rfl
    simp
  have hscaled := hsum.const_smul_left (Nat.factorial c : ℝ)⁻¹
  have hfact_ne : (Nat.factorial c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero c)
  have hcomb := sum_perm_apply_lt_eq_half (fun i j : Fin c ↦ fderiv ℝ (V i) θ (V j θ))
  refine hscaled.congr' (Eventually.of_forall fun h' ↦ ?_) EventuallyEq.rfl
  dsimp only [Pi.smul_apply]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Finset.smul_sum]
  rw [hcomb, smul_sub, smul_add, smul_add, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hfact_ne, one_smul,
    smul_smul, inv_mul_cancel₀ hfact_ne, one_smul, smul_comm (h' ^ 2),
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hfact_ne, one_smul,
    smul_smul, mul_comm ((2 : ℝ)⁻¹) (h' ^ 2)]

end TaylorTwo

end PaperLib.Analysis
