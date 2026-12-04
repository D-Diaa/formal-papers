module

public import PaperLib.Dynamics.Nonautonomous.DiscreteDichotomy.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Discrete Green's Operator, Closed-Graph Solvers, and Perron Decay Estimates

Shared discrete Green's formula, Banach-space closed-graph inhomogeneous difference-equation
solver, Perron-Henry exponential decay extraction via finite test orbits, and step-invariance
properties of forward and backward bounded-orbit subspaces for nonautonomous systems
`x (n + 1) = A n (x n)`.

## Main declarations

- `PaperLib.Dynamics.intGreenSol`: discrete Green's-function solution of
  `x (n + 1) = A n (x n) + y n` under a uniform exponential dichotomy on `J`.
- `PaperLib.Dynamics.norm_intGreenSol_le`, `PaperLib.Dynamics.bddAbove_intGreenSol`,
  `PaperLib.Dynamics.intGreenSol_step`, `PaperLib.Dynamics.intGreenSol_Ici_zero`,
  `PaperLib.Dynamics.proj_zero_intGreenSol_Ici_zero`: norm bounds, inhomogeneous recurrence, and
  initial-projection properties of `intGreenSol`.
- `PaperLib.Dynamics.intStepSolCLM`: closed-graph bounded linear solution operator on bounded
  sequences.
- `PaperLib.Dynamics.intEvol_norm_le_of_perronTest`,
  `PaperLib.Dynamics.intEvolBack_norm_le_of_perronTest`: exponential decay of stable forward
  orbits and backward unstable evolutions extracted from a bounded solution operator via
  unit-bounded test perturbations.
- `PaperLib.Dynamics.hasIntExpDichotomy_of_decay`: assembly of `HasIntExpDichotomy` from invariant
  idempotent projections and exponential bounds.
- `PaperLib.Dynamics.step_mem_intStableSubspace`, `PaperLib.Dynamics.step_mem_intUnstableSubspace`,
  `PaperLib.Dynamics.exists_zero_tail_intUnstableSubspace`,
  `PaperLib.Dynamics.exists_preimage_intUnstableSubspace`: step invariance and tail construction
  for bounded-orbit subspaces.
-/

public section

open BoundedContinuousFunction Filter Topology

namespace PaperLib.Dynamics

section PrivateHelpers

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

private noncomputable def bddSeqOfBdd {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {f : α → X} (hbdd : BddAbove (Set.range fun n ↦ ‖f n‖)) : α →ᵇ X := by
  classical
  exact ofNormedAddCommGroupDiscrete f (max 0 (Classical.choose hbdd)) fun n ↦
    le_max_of_le_right (Classical.choose_spec hbdd ⟨n, rfl⟩)

private lemma tendsto_eval_bcf {α : Type*} [TopologicalSpace α] {u : ℕ → (α →ᵇ X)}
    {f : α →ᵇ X} (hu : Tendsto u atTop (𝓝 f)) (n : α) :
    Tendsto (fun k ↦ u k n) atTop (𝓝 (f n)) :=
  (tendsto_pi_nhds.mp ((BoundedContinuousFunction.continuous_coe.tendsto f).comp hu)) n

private lemma geom_decay_forward {u : ℕ → ℝ} {N : ℕ} {M : ℝ} (hM : 1 < M)
    (hu_pos : ∀ k ≤ N, 0 < u k)
    (hsum : ∀ m ≤ N, u m * (∑ k ∈ Finset.range (m + 1), (u k)⁻¹) ≤ M) :
    u N ≤ M * (1 - 1 / M) ^ N * u 0 := by
  let S : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range (m + 1), (u k)⁻¹
  let r : ℝ := 1 - 1 / M
  have hM0 : 0 < M := by linarith
  have hr0 : 0 < r := sub_pos.mpr ((div_lt_one hM0).mpr hM)
  have hrec : ∀ m ≤ N, S 0 ≤ r ^ m * S m := fun m ↦ by
    induction m with
    | zero => intro _; simp [S]
    | succ m ih =>
      intro hm1
      have hu1 := hu_pos (m + 1) hm1
      have hSdiff : S (m + 1) - S m = (u (m + 1))⁻¹ := by simp [S, Finset.sum_range_succ]
      have hdiv : S (m + 1) / M ≤ (u (m + 1))⁻¹ := (div_le_iff₀ hM0).mpr <|
        (show S (m + 1) = (u (m + 1))⁻¹ * (u (m + 1) * S (m + 1)) by
          rw [← mul_assoc, inv_mul_cancel₀ hu1.ne', one_mul]).symm ▸
        mul_le_mul_of_nonneg_left (hsum (m + 1) hm1) (by positivity)
      have hstep : S m ≤ r * S (m + 1) := by
        linarith [show r * S (m + 1) = S (m + 1) - S (m + 1) / M by dsimp [r]; ring]
      exact (ih (Nat.le_of_succ_le hm1)).trans
        ((mul_le_mul_of_nonneg_left hstep (pow_nonneg hr0.le m)).trans_eq
          (by rw [pow_succ, mul_assoc]))
  have hu0 := hu_pos 0 (Nat.zero_le N)
  have huN := hu_pos N le_rfl
  calc u N = (u N * S 0) * u 0 := by simp [S, mul_assoc, inv_mul_cancel₀ hu0.ne']
    _ ≤ (r ^ N * (u N * S N)) * u 0 := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (hrec N le_rfl) huN.le).trans_eq (by ring)) hu0.le
    _ ≤ (r ^ N * M) * u 0 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hsum N le_rfl) (pow_nonneg hr0.le N)) hu0.le
    _ = M * r ^ N * u 0 := by ring

private lemma geom_decay_backward {u : ℕ → ℝ} {N : ℕ} {M : ℝ} (hM : 0 < M)
    (hu_pos : ∀ k ≤ N, 0 < u k)
    (hsum : ∀ m < N, u m * (∑ k ∈ Finset.Ico (m + 1) (N + 1), (u k)⁻¹) ≤ M) :
    u 0 ≤ M * (1 + 1 / M) * ((1 + 1 / M)⁻¹) ^ N * u N := by
  let T : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Ico m (N + 1), (u k)⁻¹
  let q : ℝ := 1 + 1 / M
  have hq0 : 0 < q := by dsimp [q]; positivity
  by_cases hN0 : N = 0
  · subst hN0
    have hc : 1 ≤ M * q := by dsimp [q]; field_simp; linarith
    simpa [q] using le_mul_of_one_le_left (hu_pos 0 le_rfl).le hc
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hrec : ∀ d ≤ N, q ^ d * T N ≤ T (N - d) := fun d ↦ by
      induction d with
      | zero => intro _; simp [T]
      | succ d ih =>
        intro hd1
        let m : ℕ := N - (d + 1)
        have hmN : m < N := by omega
        have hum := hu_pos m hmN.le
        have hTdiff : T m - T (m + 1) = (u m)⁻¹ := by
          dsimp [T]; rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m < N + 1)]; ring
        have hdiv : T (m + 1) / M ≤ (u m)⁻¹ := (div_le_iff₀ hM).mpr <|
          (show T (m + 1) = (u m)⁻¹ * (u m * T (m + 1)) by
            rw [← mul_assoc, inv_mul_cancel₀ hum.ne', one_mul]).symm ▸
          mul_le_mul_of_nonneg_left (hsum m hmN) (by positivity)
        have hstep : q * T (m + 1) ≤ T m := by
          linarith [show q * T (m + 1) = T (m + 1) + T (m + 1) / M by dsimp [q]; ring]
        calc q ^ (d + 1) * T N = q * (q ^ d * T N) := by rw [pow_succ', mul_assoc]
          _ ≤ q * T (m + 1) := by
              rw [show m + 1 = N - d by omega]
              exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hd1)) hq0.le
          _ ≤ T m := hstep
    have hTN : T N = (u N)⁻¹ := by simp [T, Nat.Ico_succ_singleton]
    have hu0 := hu_pos 0 (Nat.zero_le N)
    have huN := hu_pos N le_rfl
    have h1 : u 0 * q ^ (N - 1) ≤ M * u N :=
      calc u 0 * q ^ (N - 1) = u 0 * (q ^ (N - 1) * T N) * u N := by
            rw [hTN]; field_simp [huN.ne']
        _ ≤ u 0 * T 1 * u N := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by simpa [show N - (N - 1) = 1 by omega] using hrec (N - 1) (Nat.sub_le N 1))
            hu0.le) huN.le
        _ ≤ M * u N := mul_le_mul_of_nonneg_right (hsum 0 hNpos) huN.le
    have hpow : (q⁻¹) ^ (N - 1) = q * (q⁻¹) ^ N := by
      conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ', ← mul_assoc,
        mul_inv_cancel₀ hq0.ne', one_mul]
    calc u 0 = (u 0 * q ^ (N - 1)) * (q⁻¹) ^ (N - 1) := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0.ne', one_pow, mul_one]
      _ ≤ (M * u N) * (q⁻¹) ^ (N - 1) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (inv_nonneg.mpr hq0.le) _)
      _ = M * q * (q⁻¹) ^ N * u N := by rw [hpow]; ring

private lemma inv_one_add_inv_pow_eq_exp {M : ℝ} (hM : 0 < M) (N : ℕ) :
    ((1 + 1 / M)⁻¹) ^ N = Real.exp (-Real.log (1 + 1 / M) * (N : ℝ)) := by
  rw [mul_comm (-Real.log (1 + 1 / M)) (N : ℝ), Real.exp_nat_mul, Real.exp_neg,
    Real.exp_log (by positivity)]

end PrivateHelpers

section PrivateTestOrbits

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private noncomputable def forwardTestY (A : ℤ → X →L[𝕜] X) (w₀ : X) (n : ℤ) (m' : ℕ)
    (j : ℤ) : X :=
  if n - 1 ≤ j ∧ j < n + (m' : ℤ) then
    ((‖intEvol A (j + 1) n w₀‖⁻¹ : ℝ) : 𝕜) • intEvol A (j + 1) n w₀
  else 0

private noncomputable def forwardTestX (A : ℤ → X →L[𝕜] X) (w₀ : X) (n : ℤ) (m' : ℕ)
    (j : ℤ) : X :=
  if j < n then 0
  else ((∑ r ∈ Finset.range (min ((j - n).toNat + 1) (m' + 1)),
    ‖intEvol A (n + (r : ℤ)) n w₀‖⁻¹ : ℝ) : 𝕜) • intEvol A j n w₀

private lemma norm_forwardTestY_le (A : ℤ → X →L[𝕜] X) (w₀ : X) (n : ℤ) (m' : ℕ) (j : ℤ) :
    ‖forwardTestY (𝕜 := 𝕜) A w₀ n m' j‖ ≤ 1 := by
  dsimp [forwardTestY]; split_ifs
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    by_cases hz : ‖intEvol A (j + 1) n w₀‖ = 0 <;> simp [hz]
  · simp

private noncomputable def forwardTestYBcf {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (fα : α → ℤ) (A : ℤ → X →L[𝕜] X) (w₀ : X) (n : ℤ) (m' : ℕ) : α →ᵇ X :=
  bddSeqOfBdd (f := fun a ↦ forwardTestY (𝕜 := 𝕜) A w₀ n m' (fα a))
    ⟨1, by rintro _ ⟨a, rfl⟩; exact norm_forwardTestY_le A w₀ n m' (fα a)⟩

private lemma forwardTestYBcf_apply {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (fα : α → ℤ) (A : ℤ → X →L[𝕜] X) (w₀ : X) (n : ℤ) (m' : ℕ) (a : α) :
    forwardTestYBcf (𝕜 := 𝕜) fα A w₀ n m' a = forwardTestY (𝕜 := 𝕜) A w₀ n m' (fα a) := rfl

private lemma norm_forwardTestX_at (A : ℤ → X →L[𝕜] X) (w₀ : X) (n : ℤ) (m' : ℕ) :
    ‖forwardTestX (𝕜 := 𝕜) A w₀ n m' (n + (m' : ℤ))‖ =
      ‖intEvol A (n + (m' : ℤ)) n w₀‖ *
        ∑ r ∈ Finset.range (m' + 1), ‖intEvol A (n + (r : ℤ)) n w₀‖⁻¹ := by
  have hnn : 0 ≤ ∑ r ∈ Finset.range (m' + 1), ‖intEvol A (n + (r : ℤ)) n w₀‖⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  simp only [forwardTestX, show ¬ (n + (m' : ℤ) < n) by omega, ↓reduceIte,
    show (n + (m' : ℤ) - n).toNat = m' by omega, min_self, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg hnn, mul_comm]

private lemma forwardTestX_step (A : ℤ → X →L[𝕜] X) (w₀ : X) (n : ℤ) (m' : ℕ) (j : ℤ) :
    forwardTestX (𝕜 := 𝕜) A w₀ n m' (j + 1) =
      A j (forwardTestX (𝕜 := 𝕜) A w₀ n m' j) + forwardTestY (𝕜 := 𝕜) A w₀ n m' j := by
  rcases lt_trichotomy (j + 1) n with hj1 | hj1 | hj1
  · simp [forwardTestX, forwardTestY, hj1, show j < n by omega, show ¬ (n - 1 ≤ j) by omega]
  · rw [show j = n - 1 by omega]
    simp [forwardTestX, forwardTestY, show n - 1 < n + (m' : ℤ) by omega]
  · have hev : intEvol A (j + 1) n w₀ = A j (intEvol A j n w₀) :=
      DFunLike.congr_fun (intEvol_add_one_left A (by omega)) w₀
    by_cases hjm : j < n + (m' : ℤ)
    · have hX1 : forwardTestX (𝕜 := 𝕜) A w₀ n m' (j + 1) =
          ((∑ r ∈ Finset.range ((j - n).toNat + 2),
            ‖intEvol A (n + (r : ℤ)) n w₀‖⁻¹ : ℝ) : 𝕜) • intEvol A (j + 1) n w₀ := by
        simp only [forwardTestX, show ¬ (j + 1 < n) by omega, ↓reduceIte,
          show (j + 1 - n).toNat = (j - n).toNat + 1 by omega,
          Nat.min_eq_left (by omega : (j - n).toNat + 1 + 1 ≤ m' + 1)]
      have hX0 : forwardTestX (𝕜 := 𝕜) A w₀ n m' j =
          ((∑ r ∈ Finset.range ((j - n).toNat + 1),
            ‖intEvol A (n + (r : ℤ)) n w₀‖⁻¹ : ℝ) : 𝕜) • intEvol A j n w₀ := by
        simp only [forwardTestX, show ¬ (j < n) by omega, ↓reduceIte,
          Nat.min_eq_left (by omega : (j - n).toNat + 1 ≤ m' + 1)]
      have hY : forwardTestY (𝕜 := 𝕜) A w₀ n m' j =
          ((‖intEvol A (j + 1) n w₀‖⁻¹ : ℝ) : 𝕜) • intEvol A (j + 1) n w₀ := by
        rw [forwardTestY, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, hjm⟩ h]
      rw [hX1, hX0, hY, map_smul, ← hev, ← add_smul, ← RCLike.ofReal_add,
        Finset.sum_range_succ, show n + (((j - n).toNat + 1 : ℕ) : ℤ) = j + 1 by omega]
    · simp only [forwardTestX, forwardTestY, show ¬ (j + 1 < n) by omega, show ¬ (j < n) by omega,
        hjm, and_false, ↓reduceIte, add_zero,
        Nat.min_eq_right (by omega : m' + 1 ≤ (j + 1 - n).toNat + 1),
        Nat.min_eq_right (by omega : m' + 1 ≤ (j - n).toNat + 1), map_smul, hev]

private noncomputable def backwardTestY (z : ℤ → X) (m : ℤ) (m' N : ℕ) (j : ℤ) : X :=
  if m + (m' : ℤ) ≤ j ∧ j < m + (N : ℤ) then
    ((-(‖z (j + 1)‖⁻¹) : ℝ) : 𝕜) • z (j + 1)
  else 0

private noncomputable def backwardTestX (z : ℤ → X) (m : ℤ) (m' N : ℕ) (j : ℤ) : X :=
  if j ≤ m + (N : ℤ) then
    ((∑ k ∈ Finset.Ico (max (m' + 1) ((j - m).toNat + 1)) (N + 1),
      ‖z (m + (k : ℤ))‖⁻¹ : ℝ) : 𝕜) • z j
  else 0

private lemma norm_backwardTestY_le (z : ℤ → X) (m : ℤ) (m' N : ℕ) (j : ℤ) :
    ‖backwardTestY (𝕜 := 𝕜) z m m' N j‖ ≤ 1 := by
  dsimp [backwardTestY]; split_ifs
  · rw [norm_smul, RCLike.norm_ofReal, abs_neg, abs_of_nonneg (by positivity)]
    by_cases hz : ‖z (j + 1)‖ = 0 <;> simp [hz]
  · simp

private noncomputable def backwardTestYBcf {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (fα : α → ℤ) (z : ℤ → X) (m : ℤ) (m' N : ℕ) : α →ᵇ X :=
  bddSeqOfBdd (f := fun a ↦ backwardTestY (𝕜 := 𝕜) z m m' N (fα a))
    ⟨1, by rintro _ ⟨a, rfl⟩; exact norm_backwardTestY_le z m m' N (fα a)⟩

private lemma backwardTestYBcf_apply {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (fα : α → ℤ) (z : ℤ → X) (m : ℤ) (m' N : ℕ) (a : α) :
    backwardTestYBcf (𝕜 := 𝕜) fα z m m' N a = backwardTestY (𝕜 := 𝕜) z m m' N (fα a) := rfl

private lemma norm_backwardTestX_at (z : ℤ → X) (m : ℤ) {m' N : ℕ} (hmN : m' ≤ N) :
    ‖backwardTestX (𝕜 := 𝕜) z m m' N (m + (m' : ℤ))‖ =
      ‖z (m + (m' : ℤ))‖ * ∑ k ∈ Finset.Ico (m' + 1) (N + 1), ‖z (m + (k : ℤ))‖⁻¹ := by
  have hnn : 0 ≤ ∑ k ∈ Finset.Ico (m' + 1) (N + 1), ‖z (m + (k : ℤ))‖⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  simp only [backwardTestX, show m + (m' : ℤ) ≤ m + (N : ℤ) by omega, ↓reduceIte,
    show (m + (m' : ℤ) - m).toNat = m' by omega, max_self, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg hnn, mul_comm]

private lemma backwardTestX_step {A : ℤ → X →L[𝕜] X} {z : ℤ → X} {m : ℤ} {m' N : ℕ}
    (hmN : m' < N) {j : ℤ} (hj : j < m + (N : ℤ) → z (j + 1) = A j (z j)) :
    backwardTestX (𝕜 := 𝕜) z m m' N (j + 1) =
      A j (backwardTestX (𝕜 := 𝕜) z m m' N j) + backwardTestY (𝕜 := 𝕜) z m m' N j := by
  by_cases h1 : j < m + (m' : ℤ)
  · simp [backwardTestX, backwardTestY, show j + 1 ≤ m + (N : ℤ) by omega,
      show j ≤ m + (N : ℤ) by omega, show ¬ (m + (m' : ℤ) ≤ j) by omega,
      Nat.max_eq_left (by omega : (j + 1 - m).toNat + 1 ≤ m' + 1),
      Nat.max_eq_left (by omega : (j - m).toNat + 1 ≤ m' + 1), map_smul, hj (by omega)]
  · by_cases h2 : j < m + (N : ℤ)
    · have hsum : ∑ k ∈ Finset.Ico ((j - m).toNat + 1) (N + 1), ‖z (m + (k : ℤ))‖⁻¹ =
          ‖z (j + 1)‖⁻¹ + ∑ k ∈ Finset.Ico ((j - m).toNat + 2) (N + 1), ‖z (m + (k : ℤ))‖⁻¹ := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : (j - m).toNat + 1 < N + 1),
          show m + (((j - m).toNat + 1 : ℕ) : ℤ) = j + 1 by omega]
      have hX1 : backwardTestX (𝕜 := 𝕜) z m m' N (j + 1) =
          ((∑ k ∈ Finset.Ico ((j - m).toNat + 2) (N + 1), ‖z (m + (k : ℤ))‖⁻¹ : ℝ) : 𝕜) •
            z (j + 1) := by
        simp only [backwardTestX, show j + 1 ≤ m + (N : ℤ) by omega, ↓reduceIte,
          show (j + 1 - m).toNat = (j - m).toNat + 1 by omega,
          Nat.max_eq_right (by omega : m' + 1 ≤ (j - m).toNat + 1 + 1)]
      have hX0 : backwardTestX (𝕜 := 𝕜) z m m' N j =
          ((∑ k ∈ Finset.Ico ((j - m).toNat + 1) (N + 1), ‖z (m + (k : ℤ))‖⁻¹ : ℝ) : 𝕜) •
            z j := by
        simp only [backwardTestX, h2.le, ↓reduceIte,
          Nat.max_eq_right (by omega : m' + 1 ≤ (j - m).toNat + 1)]
      have hY : backwardTestY (𝕜 := 𝕜) z m m' N j =
          ((-(‖z (j + 1)‖⁻¹) : ℝ) : 𝕜) • z (j + 1) := by
        rw [backwardTestY, ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_of_not_gt h1, h2⟩ h]
      rw [hX1, hX0, hY, map_smul, ← hj h2, ← add_smul, ← RCLike.ofReal_add, hsum]; ring_nf
    · simp only [backwardTestX, backwardTestY, show ¬ (j + 1 ≤ m + (N : ℤ)) by omega, h2,
        and_false, ↓reduceIte, add_zero]
      split_ifs with hjN
      · rw [Nat.max_eq_right (by omega : m' + 1 ≤ (j - m).toNat + 1),
          show (j - m).toNat + 1 = N + 1 by omega, Finset.Ico_self, Finset.sum_empty,
          RCLike.ofReal_zero, zero_smul, map_zero]
      · rw [map_zero]

end PrivateTestOrbits

/-! ### 1. Discrete Green's Operator -/

section GreenFormula

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

private noncomputable def greenStableTerm (A P : ℤ → X →L[𝕜] X) (y : ℤ → X) (n : ℤ) (k : ℕ) :
    X :=
  ((intEvol A n (n - (k : ℤ))).comp (P (n - (k : ℤ)))) (y (n - 1 - (k : ℤ)))

private noncomputable def greenUnstableTerm (A P : ℤ → X →L[𝕜] X) (y : ℤ → X) (n : ℤ)
    (k : ℕ) : X :=
  intEvolBack A P n (n + 1 + (k : ℤ)) (y (n + (k : ℤ)))

/-- Discrete Green's-function solution of the inhomogeneous difference equation
`x (n + 1) = A n (x n) + y n` on `J` relative to an exponential dichotomy projection family `P`. -/
@[expose] noncomputable def intGreenSol (J : Set ℤ) (A P : ℤ → X →L[𝕜] X) (y : ℤ → X) (n : ℤ) :
    X :=
  (∑' k : ℕ, (stepDomain J).indicator
      (fun _ ↦ ((intEvol A n (n - (k : ℤ))).comp (P (n - (k : ℤ)))) (y (n - 1 - (k : ℤ))))
      (n - 1 - (k : ℤ))) -
    ∑' k : ℕ, (stepDomain J).indicator
      (fun _ ↦ intEvolBack A P n (n + 1 + (k : ℤ)) (y (n + (k : ℤ)))) (n + (k : ℤ))

/-- Unfolding identity for `intGreenSol`. -/
theorem intGreenSol_def (J : Set ℤ) (A P : ℤ → X →L[𝕜] X) (y : ℤ → X) (n : ℤ) :
    intGreenSol J A P y n =
      (∑' k : ℕ, (stepDomain J).indicator
          (fun _ ↦ ((intEvol A n (n - (k : ℤ))).comp (P (n - (k : ℤ)))) (y (n - 1 - (k : ℤ))))
          (n - 1 - (k : ℤ))) -
        ∑' k : ℕ, (stepDomain J).indicator
          (fun _ ↦ intEvolBack A P n (n + 1 + (k : ℤ)) (y (n + (k : ℤ)))) (n + (k : ℤ)) := rfl

private lemma summable_green_majorant (K M : ℝ) {α : ℝ} (hα : 0 < α) :
    Summable (fun k : ℕ ↦ (K * M) * (Real.exp (-α)) ^ k) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))).mul_left (K * M)

private lemma norm_greenStable_if_le {J : Set ℤ} {A P : ℤ → X →L[𝕜] X} {K α M : ℝ}
    (hd : HasIntExpDichotomyWith J A P K α) (hM0 : 0 ≤ M) {y : ℤ → X}
    (hM : ∀ j ∈ stepDomain J, ‖y j‖ ≤ M) {n : ℤ} (hn : n ∈ J) (k : ℕ) :
    ‖(stepDomain J).indicator (fun _ ↦ greenStableTerm A P y n k) (n - 1 - (k : ℤ))‖ ≤
      (K * M) * (Real.exp (-α)) ^ k := by
  by_cases hk : n - 1 - (k : ℤ) ∈ stepDomain J
  · rw [Set.indicator_of_mem hk]
    have hnk : n - (k : ℤ) ∈ J := by
      simpa [show n - 1 - (k : ℤ) + 1 = n - (k : ℤ) by omega] using (mem_stepDomain_iff.mp hk).2
    have h2 := hd.norm_stable_le hn hnk (by omega)
    rw [show ((n : ℝ) - ((n - (k : ℤ) : ℤ) : ℝ)) = (k : ℝ) by push_cast; ring,
      mul_comm (-α) (k : ℝ), Real.exp_nat_mul] at h2
    exact (ContinuousLinearMap.le_opNorm _ _).trans <| (mul_le_mul h2 (hM _ hk) (norm_nonneg _)
      (mul_nonneg hd.pos_K.le (pow_nonneg (Real.exp_pos _).le _))).trans_eq (by ring)
  · rw [Set.indicator_of_notMem hk, norm_zero]
    exact mul_nonneg (mul_nonneg hd.pos_K.le hM0) (pow_nonneg (Real.exp_pos _).le _)

private lemma norm_greenUnstable_if_le {J : Set ℤ} {A P : ℤ → X →L[𝕜] X} {K α M : ℝ}
    (hd : HasIntExpDichotomyWith J A P K α) (hM0 : 0 ≤ M) {y : ℤ → X}
    (hM : ∀ j ∈ stepDomain J, ‖y j‖ ≤ M) {n : ℤ} (hn : n ∈ J) (k : ℕ) :
    ‖(stepDomain J).indicator (fun _ ↦ greenUnstableTerm A P y n k) (n + (k : ℤ))‖ ≤
      (K * M) * (Real.exp (-α)) ^ k := by
  by_cases hk : n + (k : ℤ) ∈ stepDomain J
  · rw [Set.indicator_of_mem hk]
    have hnk : n + 1 + (k : ℤ) ∈ J := by
      rw [add_right_comm n 1 (k : ℤ)]; exact (mem_stepDomain_iff.mp hk).2
    have h2 := hd.norm_unstable_le hn hnk (by omega)
    have hexp : Real.exp (-α * ((k : ℝ) + 1)) ≤ (Real.exp (-α)) ^ k := by
      rw [mul_add, mul_one, Real.exp_add, mul_comm (-α) (k : ℝ), Real.exp_nat_mul]
      exact mul_le_of_le_one_right (pow_nonneg (Real.exp_pos _).le _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd.pos_α.le))
    rw [show (((n + 1 + (k : ℤ) : ℤ) : ℝ) - (n : ℝ)) = (k : ℝ) + 1 by push_cast; ring] at h2
    exact (ContinuousLinearMap.le_opNorm _ _).trans <| (mul_le_mul
      (h2.trans (mul_le_mul_of_nonneg_left hexp hd.pos_K.le)) (hM _ hk) (norm_nonneg _)
      (mul_nonneg hd.pos_K.le (pow_nonneg (Real.exp_pos _).le _))).trans_eq (by ring)
  · rw [Set.indicator_of_notMem hk, norm_zero]
    exact mul_nonneg (mul_nonneg hd.pos_K.le hM0) (pow_nonneg (Real.exp_pos _).le _)

private lemma norm_tsum_le_geom {f : ℕ → X} {K M α : ℝ} (hα : 0 < α)
    (hf : ∀ k : ℕ, ‖f k‖ ≤ (K * M) * (Real.exp (-α)) ^ k) :
    ‖∑' k : ℕ, f k‖ ≤ ∑' k : ℕ, (K * M) * (Real.exp (-α)) ^ k :=
  have hsn : Summable fun k : ℕ ↦ ‖f k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf (summable_green_majorant K M hα)
  (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hf (summable_green_majorant K M hα))

/-- Pointwise norm bound on `intGreenSol` on `J` for forcing bounded by `M` on `stepDomain J`. -/
theorem norm_intGreenSol_le {J : Set ℤ} {A P : ℤ → X →L[𝕜] X} {K α M : ℝ}
    (hd : HasIntExpDichotomyWith J A P K α) (hM0 : 0 ≤ M) {y : ℤ → X}
    (hM : ∀ j ∈ stepDomain J, ‖y j‖ ≤ M) {n : ℤ} (hn : n ∈ J) :
    ‖intGreenSol J A P y n‖ ≤ 2 * ∑' k : ℕ, (K * M) * (Real.exp (-α)) ^ k := by
  rw [intGreenSol_def]
  exact (norm_sub_le _ _).trans <| (add_le_add
    (norm_tsum_le_geom hd.pos_α (norm_greenStable_if_le hd hM0 hM hn))
    (norm_tsum_le_geom hd.pos_α (norm_greenUnstable_if_le hd hM0 hM hn))).trans_eq
    (two_mul _).symm

/-- Boundedness of `intGreenSol` on `J` for uniformly bounded forcing on `stepDomain J`. -/
theorem bddAbove_intGreenSol {J : Set ℤ} {A P : ℤ → X →L[𝕜] X} {K α M : ℝ}
    (hd : HasIntExpDichotomyWith J A P K α) (hM0 : 0 ≤ M) {y : ℤ → X}
    (hM : ∀ j ∈ stepDomain J, ‖y j‖ ≤ M) :
    BddAbove ((fun n ↦ ‖intGreenSol J A P y n‖) '' J) :=
  ⟨2 * ∑' k : ℕ, (K * M) * (Real.exp (-α)) ^ k, by
    rintro _ ⟨n, hn, rfl⟩; exact norm_intGreenSol_le hd hM0 hM hn⟩

/-- On a Banach space `X`, `intGreenSol` solves the inhomogeneous recurrence
`x (n + 1) = A n (x n) + y n` for every `n ∈ stepDomain J`. -/
theorem intGreenSol_step [CompleteSpace X] {J : Set ℤ} (hJ : J.OrdConnected)
    {A P : ℤ → X →L[𝕜] X} {K α M : ℝ} (hd : HasIntExpDichotomyWith J A P K α) (hM0 : 0 ≤ M)
    {y : ℤ → X} (hM : ∀ j ∈ stepDomain J, ‖y j‖ ≤ M) {n : ℤ} (hn : n ∈ stepDomain J) :
    intGreenSol J A P y (n + 1) = A n (intGreenSol J A P y n) + y n := by
  have hnJ : n ∈ J := (mem_stepDomain_iff.mp hn).1
  have hn1J : n + 1 ∈ J := (mem_stepDomain_iff.mp hn).2
  have hst : ∀ {m}, m ∈ J → Summable (fun k : ℕ ↦
      (stepDomain J).indicator (fun _ ↦ greenStableTerm A P y m k) (m - 1 - (k : ℤ))) :=
    fun hm ↦
      (summable_green_majorant K M hd.pos_α).of_norm_bounded (norm_greenStable_if_le hd hM0 hM hm)
  have hun : Summable (fun k : ℕ ↦
      (stepDomain J).indicator (fun _ ↦ greenUnstableTerm A P y n k) (n + (k : ℤ))) :=
    (summable_green_majorant K M hd.pos_α).of_norm_bounded (norm_greenUnstable_if_le hd hM0 hM hnJ)
  have hS1 : (∑' k : ℕ, (stepDomain J).indicator (fun _ ↦ greenStableTerm A P y (n + 1) k)
      (n + 1 - 1 - (k : ℤ))) = P (n + 1) (y n) + A n (∑' k : ℕ,
        (stepDomain J).indicator (fun _ ↦ greenStableTerm A P y n k) (n - 1 - (k : ℤ))) := by
    rw [(hst hn1J).tsum_eq_zero_add, (A n).map_tsum (hst hnJ)]
    have hz : (stepDomain J).indicator (fun _ ↦ greenStableTerm A P y (n + 1) 0)
        (n + 1 - 1 - ((0 : ℕ) : ℤ)) = P (n + 1) (y n) := by
      simp [Set.indicator_of_mem hn, greenStableTerm]
    have hshift : (∑' k : ℕ, (stepDomain J).indicator
        (fun _ ↦ greenStableTerm A P y (n + 1) (k + 1))
        (n + 1 - 1 - ((k + 1 : ℕ) : ℤ))) =
        ∑' k : ℕ, A n ((stepDomain J).indicator (fun _ ↦ greenStableTerm A P y n k)
          (n - 1 - (k : ℤ))) := tsum_congr fun k ↦ by
      have h1 : n + 1 - 1 - ((k + 1 : ℕ) : ℤ) = n - 1 - (k : ℤ) := by omega
      have h2 : n + 1 - ((k + 1 : ℕ) : ℤ) = n - (k : ℤ) := by omega
      rw [h1]; by_cases hk : n - 1 - (k : ℤ) ∈ stepDomain J
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
        dsimp only [greenStableTerm]; rw [h1, h2, ← ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.comp_assoc, ← intEvol_add_one_left A (by omega : n - (k : ℤ) ≤ n)]
      · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, map_zero]
    rw [hz, hshift]
  have hU : A n (∑' k : ℕ, (stepDomain J).indicator (fun _ ↦ greenUnstableTerm A P y n k)
      (n + (k : ℤ))) = (y n - P (n + 1) (y n)) + ∑' k : ℕ,
      (stepDomain J).indicator (fun _ ↦ greenUnstableTerm A P y (n + 1) k) (n + 1 + (k : ℤ)) := by
    rw [hun.tsum_eq_zero_add, map_add, show (∑' k : ℕ, (stepDomain J).indicator
        (fun _ ↦ greenUnstableTerm A P y n (k + 1)) (n + ((k + 1 : ℕ) : ℤ))) =
        ∑' k : ℕ, ((fun j : ℕ ↦ (stepDomain J).indicator
          (fun _ ↦ greenUnstableTerm A P y n j) (n + (j : ℤ))) ∘ Nat.succ) k from rfl,
      (A n).map_tsum (hun.comp_injective Nat.succ_injective)]
    have hz : A n ((stepDomain J).indicator (fun _ ↦ greenUnstableTerm A P y n 0)
        (n + ((0 : ℕ) : ℤ))) = y n - P (n + 1) (y n) := by
      simp only [Nat.cast_zero, add_zero, Set.indicator_of_mem hn, greenUnstableTerm]
      simpa [intEvol_add_one_self] using DFunLike.congr_fun
        (intEvol_comp_intEvolBack (by omega : n ≤ n + 1) (hd.idempotent hn1J)
          (hd.isIntKerIso_intEvol hJ hn1J hnJ (by omega))) (y n)
    have hshift : (∑' k : ℕ, A n (((fun j : ℕ ↦ (stepDomain J).indicator
        (fun _ ↦ greenUnstableTerm A P y n j) (n + (j : ℤ))) ∘ Nat.succ) k)) =
        ∑' k : ℕ, (stepDomain J).indicator (fun _ ↦ greenUnstableTerm A P y (n + 1) k)
          (n + 1 + (k : ℤ)) := tsum_congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [show n + ((k + 1 : ℕ) : ℤ) = n + 1 + (k : ℤ) by omega]
      by_cases hk : n + 1 + (k : ℤ) ∈ stepDomain J
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
        have hkJ : n + 1 + 1 + (k : ℤ) ∈ J := by
          rw [add_right_comm (n + 1) 1 (k : ℤ)]; exact (mem_stepDomain_iff.mp hk).2
        have hb := DFunLike.congr_fun
          (intEvol_comp_intEvolBack_le (by omega : n ≤ n + 1) (by omega) (hd.idempotent hn1J)
            (hd.idempotent hkJ) (hd.isIntKerIso_intEvol hJ hn1J hnJ (by omega))
            (hd.isIntKerIso_intEvol hJ hkJ hn1J (by omega))) (y (n + 1 + (k : ℤ)))
        simp only [ContinuousLinearMap.comp_apply, intEvol_add_one_self] at hb
        simpa [greenUnstableTerm, show n + 1 + ((k : ℤ) + 1) = n + 1 + 1 + (k : ℤ) by omega,
          show n + ((k : ℤ) + 1) = n + 1 + (k : ℤ) by omega] using hb
      · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, map_zero]
    rw [hz, hshift]
  simp only [intGreenSol_def]
  change (∑' k : ℕ, (stepDomain J).indicator (fun _ ↦ greenStableTerm A P y (n + 1) k)
      (n + 1 - 1 - (k : ℤ))) -
    (∑' k : ℕ, (stepDomain J).indicator (fun _ ↦ greenUnstableTerm A P y (n + 1) k)
      (n + 1 + (k : ℤ))) =
    A n ((∑' k : ℕ, (stepDomain J).indicator (fun _ ↦ greenStableTerm A P y n k)
      (n - 1 - (k : ℤ))) -
      ∑' k : ℕ, (stepDomain J).indicator (fun _ ↦ greenUnstableTerm A P y n k)
        (n + (k : ℤ))) + y n
  rw [map_sub, hS1, hU]; abel

/-- Evaluation formula for `intGreenSol` at `n = 0` on the forward half-line `Set.Ici 0`. -/
theorem intGreenSol_Ici_zero (A P : ℤ → X →L[𝕜] X) (y : ℤ → X) :
    intGreenSol (Set.Ici 0) A P y 0 =
      - ∑' k : ℕ, intEvolBack A P 0 ((k : ℤ) + 1) (y k) := by
  rw [intGreenSol_def]
  have h0 : (∑' k : ℕ, (stepDomain (Set.Ici 0)).indicator
      (fun _ ↦ ((intEvol A 0 (0 - (k : ℤ))).comp (P (0 - (k : ℤ)))) (y (0 - 1 - (k : ℤ))))
      ((0 : ℤ) - 1 - (k : ℤ))) = 0 := by
    have hfun : (fun k : ℕ ↦ (stepDomain (Set.Ici 0)).indicator
        (fun _ ↦ ((intEvol A 0 (0 - (k : ℤ))).comp (P (0 - (k : ℤ)))) (y (0 - 1 - (k : ℤ))))
        ((0 : ℤ) - 1 - (k : ℤ))) = fun _ ↦ 0 := funext fun k ↦
      Set.indicator_of_notMem (fun h ↦ by rw [stepDomain_Ici, Set.mem_Ici] at h; omega) _
    rw [hfun, tsum_zero]
  have h1 : (∑' k : ℕ, (stepDomain (Set.Ici 0)).indicator
      (fun _ ↦ intEvolBack A P 0 (0 + 1 + (k : ℤ)) (y (0 + (k : ℤ)))) ((0 : ℤ) + (k : ℤ))) =
      ∑' k : ℕ, intEvolBack A P 0 ((k : ℤ) + 1) (y k) := tsum_congr fun k ↦ by
    rw [Set.indicator_of_mem (by simp [stepDomain_Ici, Int.natCast_nonneg k])]
    simp [add_comm 1 (k : ℤ)]
  rw [h0, h1, zero_sub]

/-- On a Banach space `X`, the initial value `intGreenSol (Set.Ici 0) A P y 0` lies in the
kernel of `P 0`. -/
theorem proj_zero_intGreenSol_Ici_zero [CompleteSpace X] {A P : ℤ → X →L[𝕜] X} {K α M : ℝ}
    (hd : HasIntExpDichotomyWith (Set.Ici 0) A P K α) (hM0 : 0 ≤ M) {y : ℤ → X}
    (hM : ∀ j ∈ Set.Ici (0 : ℤ), ‖y j‖ ≤ M) :
    P 0 (intGreenSol (Set.Ici 0) A P y 0) = 0 := by
  rw [intGreenSol_Ici_zero, map_neg]
  have hMy : ∀ j ∈ stepDomain (Set.Ici (0 : ℤ)), ‖y j‖ ≤ M := fun j hj ↦
    hM j (stepDomain_subset _ hj)
  have hsum : Summable fun k : ℕ ↦ intEvolBack A P 0 ((k : ℤ) + 1) (y k) := by
    refine (summable_green_majorant K M hd.pos_α).of_norm_bounded fun k ↦ ?_
    have hk := norm_greenUnstable_if_le hd hM0 hMy (Set.mem_Ici.mpr le_rfl) k
    simpa [stepDomain_Ici, Int.natCast_nonneg k, greenUnstableTerm, add_comm 1 (k : ℤ)] using hk
  rw [(P 0).map_tsum hsum]
  have hterm : ∀ k : ℕ, P 0 (intEvolBack A P 0 ((k : ℤ) + 1) (y k)) = 0 := fun k ↦ by
    have hp := DFunLike.congr_fun (proj_comp_intEvolBack (by omega : (0 : ℤ) ≤ (k : ℤ) + 1)
      (hd.idempotent (Set.mem_Ici.mpr (by omega)))
      (hd.isIntKerIso_intEvol Set.ordConnected_Ici (Set.mem_Ici.mpr (by omega))
        (Set.mem_Ici.mpr le_rfl) (by omega))) (y k)
    simpa using hp
  simp [hterm]

end GreenFormula

/-! ### 2. Closed-Graph Step Solver and Perron Decay Extraction -/

section StepSolver

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Bounded linear solution operator on bounded sequences for an inhomogeneous linear difference
equation with closed boundary constraint `x b₀ ∈ Z`, constructed via the Closed Graph Theorem. -/
noncomputable def intStepSolCLM [CompleteSpace X] {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] (A : ℤ → X →L[𝕜] X) (Z : Submodule 𝕜 X)
    (hZ : IsClosed (Z : Set X)) (b₀ : β) (i₀ i₁ : α → β) (idx : α → ℤ)
    (pick : (α →ᵇ X) → (β →ᵇ X))
    (hpick : ∀ y, pick y b₀ ∈ Z ∧ ∀ a, pick y (i₁ a) = A (idx a) (pick y (i₀ a)) + y a)
    (huniq : ∀ y (x : β →ᵇ X), x b₀ ∈ Z → (∀ a, x (i₁ a) = A (idx a) (x (i₀ a)) + y a) →
      x = pick y) : (α →ᵇ X) →L[𝕜] (β →ᵇ X) :=
  ContinuousLinearMap.ofSeqClosedGraph
    (g := { toFun := pick
            map_add' := fun y₁ y₂ ↦ (huniq _ _ (Z.add_mem (hpick y₁).1 (hpick y₂).1) fun a ↦ by
              simp [(hpick y₁).2 a, (hpick y₂).2 a, map_add]; abel).symm
            map_smul' := fun c y ↦ (huniq _ _ (Z.smul_mem c (hpick y).1) fun a ↦ by
              simp [(hpick y).2 a, map_smul, smul_add]).symm })
    fun u y x hu hx ↦ huniq y x
      (hZ.mem_of_tendsto (tendsto_eval_bcf hx b₀) (Eventually.of_forall fun k ↦ (hpick (u k)).1))
      fun a ↦ tendsto_nhds_unique (tendsto_eval_bcf hx (i₁ a))
        ((((A (idx a)).continuous.tendsto (x (i₀ a))).comp (tendsto_eval_bcf hx (i₀ a)) |>.add
          (tendsto_eval_bcf hu a)).congr fun k ↦ ((hpick (u k)).2 a).symm)

@[simp]
theorem intStepSolCLM_apply [CompleteSpace X] {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] (A : ℤ → X →L[𝕜] X) (Z : Submodule 𝕜 X)
    (hZ : IsClosed (Z : Set X)) (b₀ : β) (i₀ i₁ : α → β) (idx : α → ℤ)
    (pick : (α →ᵇ X) → (β →ᵇ X))
    (hpick : ∀ y, pick y b₀ ∈ Z ∧ ∀ a, pick y (i₁ a) = A (idx a) (pick y (i₀ a)) + y a)
    (huniq : ∀ y (x : β →ᵇ X), x b₀ ∈ Z → (∀ a, x (i₁ a) = A (idx a) (x (i₀ a)) + y a) →
      x = pick y) (y : α →ᵇ X) :
    intStepSolCLM A Z hZ b₀ i₀ i₁ idx pick hpick huniq y = pick y :=
  congrFun (ContinuousLinearMap.coeFn_ofSeqClosedGraph (𝕜 := 𝕜) (g := _) _) y

end StepSolver

section PerronDecay

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Forward exponential decay of `intEvol A m n w₀` extracted from a bounded linear operator `Γ`
on bounded sequences satisfying `‖Γ‖ ≤ M` via Perron-Henry unit-bounded test perturbations. -/
theorem intEvol_norm_le_of_perronTest {α β : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [TopologicalSpace β] (Γ : (α →ᵇ X) →L[𝕜] (β →ᵇ X)) (fα : α → ℤ) (A : ℤ → X →L[𝕜] X)
    (w₀ v : X) {m n : ℤ} (hnm : n ≤ m) {M C : ℝ} (hM : 1 < M) (hC : 0 ≤ C) (hΓ : ‖Γ‖ ≤ M)
    (hw₀ : ‖w₀‖ ≤ C * ‖v‖)
    (hmatch : ∀ m' ≤ (m - n).toNat, ∀ (C₀ : ℝ),
      ∀ (y : ℤ → X) (yB : α →ᵇ X) (x : ℤ → X),
        (∀ j, ‖y j‖ ≤ 1) → (∀ a, yB a = y (fα a)) → (∀ j < n, x j = 0) →
        (∀ j : ℤ, x (j + 1) = A j (x j) + y j) →
        (∀ j ≥ n, ∃ c : ℝ, 0 ≤ c ∧ c ≤ C₀ ∧ x j = (c : 𝕜) • intEvol A j n w₀) →
        ∃ b : β, x (n + (m' : ℤ)) = Γ yB b) :
    ‖intEvol A m n w₀‖ ≤
      (M * C) * Real.exp (-Real.log (1 + 1 / M) * ((m : ℝ) - (n : ℝ))) * ‖v‖ := by
  let N : ℕ := (m - n).toNat
  have hm_eq : m = n + (N : ℤ) := by omega
  rw [show ((m : ℝ) - (n : ℝ)) = (N : ℝ) by rw [hm_eq]; push_cast; ring, hm_eq]
  by_cases hzN : intEvol A (n + (N : ℤ)) n w₀ = 0
  · rw [hzN, norm_zero]; positivity
  · have hne : ∀ k ≤ N, intEvol A (n + (k : ℤ)) n w₀ ≠ 0 := fun k hk hzk ↦ hzN <| by
      rw [← intEvol_comp_apply A (by omega : n ≤ n + (k : ℤ))
        (by omega : n + (k : ℤ) ≤ n + (N : ℤ)) w₀, hzk, map_zero]
    have hdec := geom_decay_forward hM (fun k hk ↦ norm_pos_iff.mpr (hne k hk)) fun m' hm' ↦ by
      rw [← norm_forwardTestX_at (𝕜 := 𝕜) A w₀ n m']
      let C₀ := ∑ r ∈ Finset.range (m' + 1), ‖intEvol A (n + (r : ℤ)) n w₀‖⁻¹
      let yB := forwardTestYBcf (𝕜 := 𝕜) fα A w₀ n m'
      rcases hmatch m' hm' C₀ (forwardTestY (𝕜 := 𝕜) A w₀ n m') yB
        (forwardTestX (𝕜 := 𝕜) A w₀ n m') (norm_forwardTestY_le A w₀ n m')
        (fun a ↦ forwardTestYBcf_apply fα A w₀ n m' a)
        (fun j hj ↦ by simp [forwardTestX, hj]) (forwardTestX_step A w₀ n m')
        fun j hj ↦ ⟨∑ r ∈ Finset.range (min ((j - n).toNat + 1) (m' + 1)),
          ‖intEvol A (n + (r : ℤ)) n w₀‖⁻¹, Finset.sum_nonneg fun _ _ ↦ by positivity,
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right _ _))
            fun _ _ _ ↦ by positivity,
          by simp [forwardTestX, not_lt.mpr hj]⟩ with ⟨b, hb⟩
      rw [hb]
      refine ((Γ yB).norm_coe_le_norm b).trans ((Γ.le_opNorm yB).trans ?_)
      have hyB : ‖yB‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun a ↦
        norm_forwardTestY_le A w₀ n m' (fα a)
      simpa [mul_one] using mul_le_mul hΓ hyB (norm_nonneg yB) (by linarith)
    have h1M : 1 - 1 / M ≤ (1 + 1 / M)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity : 0 < 1 + 1 / M)]; nlinarith [sq_nonneg (1 / M)]
    have hpow : (1 - 1 / M) ^ N ≤ Real.exp (-Real.log (1 + 1 / M) * (N : ℝ)) := by
      rw [← inv_one_add_inv_pow_eq_exp (by linarith)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hM.le)) h1M N
    calc ‖intEvol A (n + (N : ℤ)) n w₀‖ ≤ M * (1 - 1 / M) ^ N * ‖w₀‖ := by simpa using hdec
      _ ≤ M * Real.exp (-Real.log (1 + 1 / M) * (N : ℝ)) * (C * ‖v‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (by linarith)) hw₀ (norm_nonneg _)
            (by positivity)
      _ = (M * C) * Real.exp (-Real.log (1 + 1 / M) * (N : ℝ)) * ‖v‖ := by ring

/-- Backward exponential decay of `intEvolBack A P m n v` extracted from a bounded linear operator
`Γ` on bounded sequences satisfying `‖Γ‖ ≤ M` via Perron-Henry unit-bounded test
perturbations. -/
theorem intEvolBack_norm_le_of_perronTest {α β : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [TopologicalSpace β] {J : Set ℤ} (hJ : J.OrdConnected)
    (Γ : (α →ᵇ X) →L[𝕜] (β →ᵇ X)) (S : Set ℤ) (fα : α → ℤ) {A P : ℤ → X →L[𝕜] X}
    (hPidem : ∀ k ∈ J, IsIdempotentElem (P k))
    (hPiso : ∀ k ∈ stepDomain J, IsIntKerIso (A k) (P k) (P (k + 1)))
    {m n : ℤ} (hm : m ∈ J) (hn : n ∈ J) (hmn : m ≤ n) {M C : ℝ} (hM : 1 < M) (hC : 0 ≤ C)
    (hΓ : ‖Γ‖ ≤ M) (v : X) {z : ℤ → X} (hzm_ker : P m (z m) = 0)
    (hzn : z n = (ContinuousLinearMap.id 𝕜 X - P n) v) (hz_end : ‖z n‖ ≤ C * ‖v‖)
    (hmS : ∀ k : ℤ, m ≤ k → k < n → k ∈ S) (hfα : ∀ a, fα a ∈ S)
    (hzstep : ∀ k ∈ S, k < n → z (k + 1) = A k (z k))
    (hmatch : ∀ m' < (n - m).toNat, ∀ (c₀ : ℝ), 0 ≤ c₀ →
      ∀ (y : ℤ → X) (yB : α →ᵇ X) (x : ℤ → X),
        (∀ j, ‖y j‖ ≤ 1) → (∀ a, yB a = y (fα a)) →
        (∀ j ≥ n, x j = 0) → (∀ j ≤ m, x j = (c₀ : 𝕜) • z j) →
        (∀ a : α, x (fα a + 1) = A (fα a) (x (fα a)) + yB a) →
        ∃ b : β, x (m + (m' : ℤ)) = Γ yB b) :
    ‖intEvolBack A P m n v‖ ≤
      (M * (1 + 1 / M) * C) * Real.exp (-Real.log (1 + 1 / M) * ((n : ℝ) - (m : ℝ))) * ‖v‖ := by
  let N : ℕ := (n - m).toNat
  have hn_eq : n = m + (N : ℤ) := by omega
  have hevIso : ∀ {a b : ℤ}, a ∈ J → b ∈ J → a ≤ b → IsIntKerIso (intEvol A b a) (P a) (P b) :=
    fun ha hb hab ↦ intEvol_isIntKerIso_of_ordConnected hJ hPiso hb ha hab
  have hzstep_mn : ∀ k : ℤ, m ≤ k → k < n → z (k + 1) = A k (z k) := fun k hmk hkn ↦
    hzstep k (hmS k hmk hkn) hkn
  have hzm : z m = intEvolBack A P m n v := by
    have hev_z : intEvol A n m (z m) = (ContinuousLinearMap.id 𝕜 X - P n) v := by
      rw [← eq_intEvol_apply_of_ordConnected Set.ordConnected_Icc
        (fun k hk ↦ hzstep_mn k hk.1.1 (by have := hk.2.2; omega)) ⟨hmn, le_rfl⟩ ⟨le_rfl, hmn⟩ hmn,
        hzn]
    have hrec := DFunLike.congr_fun
      (intEvolBack_comp_intEvol_sub_proj hmn (hPidem m hm) (hPidem n hn) (hevIso hm hn hmn)) (z m)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hrec
    change intEvolBack A P m n (intEvol A n m (z m - P m (z m))) = z m - P m (z m) at hrec
    rw [hzm_ker, sub_zero, hev_z] at hrec
    have hid := DFunLike.congr_fun (intEvolBack_comp_id_sub_proj hmn (hPidem n hn)
      (hevIso hm hn hmn)) v
    rw [← hid]; exact hrec.symm
  rw [← hzm, show ((n : ℝ) - (m : ℝ)) = (N : ℝ) by rw [hn_eq]; push_cast; ring]
  by_cases hzm0 : z m = 0
  · rw [hzm0, norm_zero]; positivity
  · have hz_pos : ∀ k ≤ N, 0 < ‖z (m + (k : ℤ))‖ := fun k hk ↦
      norm_pos_iff.mpr fun hzk ↦ hzm0 <| by
      have hz_mk := eq_intEvol_apply_of_ordConnected Set.ordConnected_Icc
        (fun j hj ↦ hzstep_mn j hj.1.1 (by have := hj.2.2; omega))
        ⟨by omega, le_rfl⟩ ⟨le_rfl, by omega⟩ (by omega : m ≤ m + (k : ℤ))
      have hzm_ker' : z m ∈ LinearMap.ker (P m : X →ₗ[𝕜] X) :=
        hzm ▸ intEvolBack_apply_mem_ker hmn (hPidem n hn) (hevIso hm hn hmn) v
      rcases hevIso hm (hJ.out hm hn ⟨by omega, by omega⟩) (by omega : m ≤ m + (k : ℤ)) with
        ⟨e, he⟩
      exact congrArg Subtype.val (e.injective ((Subtype.ext (((he ⟨z m, hzm_ker'⟩).trans
        hz_mk.symm).trans hzk)).trans (map_zero e).symm))
    have hdec := geom_decay_backward (M := M) (by linarith) hz_pos fun m' hmN ↦ by
      rw [← norm_backwardTestX_at (𝕜 := 𝕜) z m hmN.le]
      let c₀ := ∑ k ∈ Finset.Ico (m' + 1) (N + 1), ‖z (m + (k : ℤ))‖⁻¹
      have hc₀ : 0 ≤ c₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
      let yB := backwardTestYBcf (𝕜 := 𝕜) fα z m m' N
      rcases hmatch m' hmN c₀ hc₀ (backwardTestY (𝕜 := 𝕜) z m m' N) yB
        (backwardTestX (𝕜 := 𝕜) z m m' N) (norm_backwardTestY_le z m m' N)
        (fun a ↦ backwardTestYBcf_apply fα z m m' N a)
        (fun j hj ↦ by
          by_cases hlt : n < j
          · simp [backwardTestX, show ¬ (j ≤ m + (N : ℤ)) by omega]
          · have hjn : j = m + (N : ℤ) := le_antisymm (not_lt.mp hlt) hj |>.trans hn_eq
            rw [hjn]; dsimp only [backwardTestX]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
              show (m + (N : ℤ) - m).toNat = N by omega,
              Nat.max_eq_right (by omega : m' + 1 ≤ N + 1), Finset.Ico_self, Finset.sum_empty,
              RCLike.ofReal_zero, zero_smul])
        (fun j hj ↦ by
          simp [backwardTestX, show j ≤ m + (N : ℤ) by omega,
            show (j - m).toNat = 0 by omega, c₀])
        (fun a ↦ by
          rw [backwardTestX_step (N := N) hmN fun hlt ↦
            hzstep (fα a) (hfα a) (hn_eq ▸ hlt), backwardTestYBcf_apply]) with ⟨b, hb⟩
      rw [hb]
      refine ((Γ yB).norm_coe_le_norm b).trans ((Γ.le_opNorm yB).trans ?_)
      have hyB : ‖yB‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun a ↦
        norm_backwardTestY_le z m m' N (fα a)
      simpa [mul_one] using mul_le_mul hΓ hyB (norm_nonneg yB) (by linarith)
    rw [show ‖z (m + ((0 : ℕ) : ℤ))‖ = ‖z m‖ by simp,
      show ‖z (m + (N : ℤ))‖ = ‖z n‖ by rw [← hn_eq]] at hdec
    calc ‖z m‖ ≤ M * (1 + 1 / M) * ((1 + 1 / M)⁻¹) ^ N * ‖z n‖ := hdec
      _ ≤ (M * (1 + 1 / M) * C) * Real.exp (-Real.log (1 + 1 / M) * (N : ℝ)) * ‖v‖ := by
          rw [← inv_one_add_inv_pow_eq_exp (by linarith)]
          exact (mul_le_mul_of_nonneg_left hz_end (by positivity)).trans_eq (by ring)

end PerronDecay

section DecayAssembly

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Constructs a `HasIntExpDichotomy` witness on `J` from projection idempotence, step
intertwining with kernel-restriction isomorphisms, and pointwise forward/backward exponential
decay estimates. -/
theorem hasIntExpDichotomy_of_decay {J : Set ℤ} {A P : ℤ → X →L[𝕜] X}
    {K₁ K₂ α : ℝ} (hK₁ : 0 < K₁) (hα : 0 < α) (hPidem : ∀ n ∈ J, IsIdempotentElem (P n))
    (hPstep : ∀ n ∈ stepDomain J,
      (A n).comp (P n) = (P (n + 1)).comp (A n) ∧ IsIntKerIso (A n) (P n) (P (n + 1)))
    (hfwd : ∀ m ∈ J, ∀ n ∈ J, n ≤ m → ∀ v : X,
      ‖((intEvol A m n).comp (P n)) v‖ ≤ K₁ * Real.exp (-α * ((m : ℝ) - (n : ℝ))) * ‖v‖)
    (hbwd : ∀ m ∈ J, ∀ n ∈ J, m ≤ n → ∀ v : X,
      ‖intEvolBack A P m n v‖ ≤ K₂ * Real.exp (-α * ((n : ℝ) - (m : ℝ))) * ‖v‖) :
    HasIntExpDichotomy J A :=
  ⟨P, max K₁ K₂, α, lt_max_of_lt_left hK₁, hα, hPidem, hPstep,
    fun m hm n hn hnm ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      (hfwd m hm n hn hnm v).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) (Real.exp_pos _).le) (norm_nonneg v)),
    fun m hm n hn hmn ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      (hbwd m hm n hn hmn v).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) (Real.exp_pos _).le) (norm_nonneg v))⟩

end DecayAssembly

/-! ### 3. Step Invariance of Bounded-Orbit Subspaces -/

section BoundedOrbitSteps

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Forward step invariance of the forward bounded-orbit subspace `intStableSubspace A J`. -/
theorem step_mem_intStableSubspace {J : Set ℤ} {A : ℤ → X →L[𝕜] X} (n : ℤ) {v : X}
    (hv : v ∈ intStableSubspace A J n) : A n v ∈ intStableSubspace A J (n + 1) := by
  rcases hv with ⟨M, hM⟩
  refine ⟨max 0 M, ?_⟩
  rintro _ ⟨m, ⟨hmJ, hm⟩, rfl⟩
  dsimp only
  rw [← ContinuousLinearMap.comp_apply, intEvol_add_one_right A hm]
  exact le_max_of_le_right (hM ⟨m, ⟨hmJ, by omega⟩, rfl⟩)

/-- Forward step invariance of the backward bounded-orbit subspace `intUnstableSubspace A J`. -/
theorem step_mem_intUnstableSubspace {J : Set ℤ} {A : ℤ → X →L[𝕜] X} {n : ℤ}
    {v : X} (hv : v ∈ intUnstableSubspace A J n) : A n v ∈ intUnstableSubspace A J (n + 1) := by
  rw [mem_intUnstableSubspace_iff] at hv ⊢
  rcases hv with ⟨x, ⟨M, hM⟩, hxn, hxstep⟩
  refine ⟨fun k ↦ if k ≤ n then x k else A n v, ⟨max M ‖A n v‖, ?_⟩, by simp, fun k hk hkn1 ↦ ?_⟩
  · rintro _ ⟨k, ⟨hkJ, _⟩, rfl⟩; dsimp only; split_ifs with hkn
    · exact le_max_of_le_left (hM ⟨k, ⟨hkJ, hkn⟩, rfl⟩)
    · exact le_max_of_le_right le_rfl
  · by_cases hkn : k < n
    · simp only [show k + 1 ≤ n by omega, ↓reduceIte, hkn.le, hxstep k hk hkn]
    · simp [show k = n by omega, hxn]

/-- Extending a backward-bounded orbit ending at `v ∈ ker (A n)` by zeros for indices `k > n`
produces a global homogeneous trajectory bounded on `Set.Iic n`. -/
theorem exists_zero_tail_intUnstableSubspace {J : Set ℤ} {A : ℤ → X →L[𝕜] X} {n : ℤ}
    (hdown : ∀ k ≤ n, k ∈ J) {v : X} (hv : v ∈ intUnstableSubspace A J n) (hAv : A n v = 0) :
    ∃ z' : ℤ → X, BddAbove ((fun k ↦ ‖z' k‖) '' Set.Iic n) ∧ z' n = v ∧
      (∀ k > n, z' k = 0) ∧ ∀ k : ℤ, z' (k + 1) = A k (z' k) := by
  rw [mem_intUnstableSubspace_iff] at hv
  rcases hv with ⟨z, ⟨M, hM⟩, hzn, hzstep⟩
  refine ⟨fun k ↦ if k ≤ n then z k else 0, ⟨max 0 M, ?_⟩, by simp [hzn],
    fun k hk ↦ by simp [not_le.mpr hk], fun k ↦ ?_⟩
  · rintro _ ⟨k, hk, rfl⟩; simp only [Set.mem_Iic.mp hk, ↓reduceIte]
    exact le_max_of_le_right (hM ⟨k, ⟨hdown k (Set.mem_Iic.mp hk), Set.mem_Iic.mp hk⟩, rfl⟩)
  · rcases lt_trichotomy k n with hkn | rfl | hkn
    · have hst := hzstep k (mem_stepDomain_iff.mpr ⟨hdown k hkn.le, hdown (k + 1) (by omega)⟩) hkn
      simp [show k + 1 ≤ n by omega, hkn.le, hst]
    · simp [show ¬ (k + 1 ≤ k) by omega, hzn, hAv]
    · simp [show ¬ (k + 1 ≤ n) by omega, show ¬ (k ≤ n) by omega]

/-- Preimage existence under `A n` on `intUnstableSubspace` when `J` is downward closed below
`n + 1`. -/
theorem exists_preimage_intUnstableSubspace {J : Set ℤ} {A : ℤ → X →L[𝕜] X} {n : ℤ}
    (hdown : ∀ k ≤ n + 1, k ∈ J) {w : X} (hw : w ∈ intUnstableSubspace A J (n + 1)) :
    ∃ v ∈ intUnstableSubspace A J n, A n v = w := by
  rw [mem_intUnstableSubspace_iff] at hw
  rcases hw with ⟨z, ⟨M, hM⟩, hzw, hzstep⟩
  refine ⟨z n, mem_intUnstableSubspace_iff.mpr ⟨z, ⟨M, fun _ ⟨k, ⟨hkJ, hk⟩, h⟩ ↦
    hM ⟨k, ⟨hkJ, hk.trans (by omega)⟩, h⟩⟩, rfl, fun k hk hkn ↦ hzstep k hk (by omega)⟩, ?_⟩
  simpa [hzw] using
    (hzstep n (mem_stepDomain_iff.mpr ⟨hdown n (by omega), hdown (n + 1) le_rfl⟩) (by omega)).symm

end BoundedOrbitSteps

end PaperLib.Dynamics
