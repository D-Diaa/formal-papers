module

public import PaperLib.Probability.InteractingParticleSystem.NetworkMeanField.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Dobrushin Influence Propagation and Semigroup Covariance Bounds for Network IPS

This module establishes quantitative propagation-of-influence and covariance evolution estimates
for finite-state continuous-time interacting particle systems on weighted networks
`(V, B, qSelf, qPair)`:

1. **Dobrushin basic-coupling influence bound**
   (`ProbabilityTheory.abs_exp_networkGenerator_mulVec_sub_le`,
   `ProbabilityTheory.abs_exp_networkGenerator_mulVec_update_sub_le`):
   via a conservative basic-coupling jump generator on `(V → S) × (V → S)` and Poisson
   uniformization, if an observable `f : (V → S) → ℝ` has single-coordinate Lipschitz weights
   `v₀ : V → ℝ`, then at any time `t ≥ 0` the semigroup action
   `NormedSpace.exp (t • networkGenerator B qSelf qPair) *ᵥ f` has single-coordinate Lipschitz
   weights bounded by `v₀ ᵥ* NormedSpace.exp (t • (((Fintype.card S : ℝ) * qMax) • B))`.
2. **Carré du Champ semigroup covariance evolution bound**
   (`ProbabilityTheory.abs_cov_networkCTMCLaw_sub_init_le`):
   differentiating `r ↦ ν_{t - r}((P_r f)(P_r g))` along `r ∈ [0, t]` expresses the change in
   covariance between time `0` and time `t` through single-site jump differences of `P_r f` and
   `P_r g`, yielding an explicit bilinear bound proportional to `gMax * ∑ i, vF i`.
3. **Non-vacuity and sharpness witnesses**
   (`ProbabilityTheory.exp_networkGenerator_zero_interaction_update_witness`,
   `ProbabilityTheory.cov_networkCTMCLaw_dirac_zero_rates_eq_zero`):
   decoupled zero-interaction locality witness and zero-rate covariance vanishing witness.

## Main declarations

* `ProbabilityTheory.weightedHammingDist`, `ProbabilityTheory.weightedHammingDist_def`,
  `ProbabilityTheory.weightedHammingDist_apply`: weighted Hamming pseudometric on `V → S`.
* `ProbabilityTheory.abs_exp_networkGenerator_mulVec_sub_le`,
  `ProbabilityTheory.abs_exp_networkGenerator_mulVec_update_sub_le`: Dobrushin matrix-exponential
  propagation of coordinate influences for `networkGenerator`.
* `ProbabilityTheory.abs_cov_networkCTMCLaw_sub_init_le`: Carré du Champ covariance evolution bound
  between initial and time-`t` laws under `networkCTMCLaw`.
* `ProbabilityTheory.exp_networkGenerator_zero_interaction_update_witness`,
  `ProbabilityTheory.cov_networkCTMCLaw_dirac_zero_rates_eq_zero`: non-vacuity and sharpness
  witnesses.
-/

public section

open scoped BigOperators Matrix
open Finset

namespace ProbabilityTheory

/-! ### 1. Entrywise Nonnegative Matrix Exponential Row and Column Bounds -/

section MatrixExpBounds

private lemma hasSum_exp_matrix {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k) (NormedSpace.exp A) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A

private lemma isEntrywiseNonneg_pow_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsEntrywiseNonneg) (hBA : (B - A).IsEntrywiseNonneg) :
    ∀ k : ℕ, (B ^ k - A ^ k).IsEntrywiseNonneg := by
  have hB : B.IsEntrywiseNonneg := fun i j ↦ by
    have h1 := hA i j
    have h2 : 0 ≤ B i j - A i j := hBA i j
    linarith
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hsplit : B ^ (k + 1) - A ^ (k + 1) = (B - A) * B ^ k + A * (B ^ k - A ^ k) := by
      rw [pow_succ', pow_succ', sub_mul, mul_sub, sub_add_sub_cancel]
    rw [hsplit]
    exact (hBA.mul (hB.pow k)).add (hA.mul ih)

private lemma exp_le_exp_of_sub_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsEntrywiseNonneg) (hBA : (B - A).IsEntrywiseNonneg)
    (i j : n) :
    NormedSpace.exp A i j ≤ NormedSpace.exp B i j := by
  let evalIJ : Matrix n n ℝ →+ ℝ := ⟨⟨fun M ↦ M i j, rfl⟩, fun _ _ ↦ rfl⟩
  have hcont : Continuous evalIJ := continuous_apply_apply i j
  have hsub := ((hasSum_exp_matrix B).sub (hasSum_exp_matrix A)).map evalIJ hcont
  have hnn : 0 ≤ (NormedSpace.exp B - NormedSpace.exp A) i j :=
    ge_of_tendsto' hsub fun s ↦ Finset.sum_nonneg fun k _ ↦ by
      change 0 ≤ ((k.factorial : ℝ)⁻¹ • B ^ k - (k.factorial : ℝ)⁻¹ • A ^ k) i j
      rw [← smul_sub, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (isEntrywiseNonneg_pow_sub hA hBA k i j)
  simpa [Matrix.sub_apply] using hnn

private lemma sum_exp_smul_row_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsEntrywiseNonneg) {μ : ℝ}
    (hrow : ∀ i : n, ∑ j : n, M i j ≤ μ) {r : ℝ} (hr : 0 ≤ r) (i : n) :
    ∑ j : n, NormedSpace.exp (r • M) i j ≤ Real.exp (r * μ) := by
  let d : n → ℝ := fun k ↦ μ - ∑ j : n, M k j
  have hd : ∀ k : n, 0 ≤ d k := fun k ↦ sub_nonneg.mpr (hrow k)
  let Mext : Matrix n n ℝ := M + Matrix.diagonal d
  have hsub_nn : (r • Mext - r • M).IsEntrywiseNonneg := by
    have heq : r • Mext - r • M = r • Matrix.diagonal d := by
      simp [Mext, smul_add]
    rw [heq]
    exact (Matrix.IsEntrywiseNonneg.diagonal hd).smul hr
  have hpt : ∀ j : n, NormedSpace.exp (r • M) i j ≤ NormedSpace.exp (r • Mext) i j :=
    fun j ↦ exp_le_exp_of_sub_nonneg (hM.smul hr) hsub_nn i j
  let Qext : Matrix n n ℝ := Mext - μ • (1 : Matrix n n ℝ)
  have hQ_row : ∀ k : n, ∑ j : n, Qext k j = 0 := fun k ↦ by
    simp only [Qext, Mext, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hdiag_sum : ∑ j : n, Matrix.diagonal d k j = d k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Matrix.diagonal_apply_ne _ hjk.symm]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hone_sum : ∑ j : n, μ * (1 : Matrix n n ℝ) k j = μ := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Matrix.one_apply_ne hjk.symm]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hdiag_sum, hone_sum]
    dsimp [d]
    ring
  have hdecomp : r • Mext = (r * μ) • (1 : Matrix n n ℝ) + r • Qext := by
    ext a b
    simp only [Qext, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hexp_ext : NormedSpace.exp (r • Mext) =
      Real.exp (r * μ) • NormedSpace.exp (r • Qext) := by
    rw [hdecomp, Matrix.exp_add_of_commute _ _ ((Commute.one_left (r • Qext)).smul_left (r * μ)),
      Matrix.exp_smul_one, Matrix.smul_mul, Matrix.one_mul]
  calc ∑ j : n, NormedSpace.exp (r • M) i j
      ≤ ∑ j : n, NormedSpace.exp (r • Mext) i j := Finset.sum_le_sum fun j _ ↦ hpt j
    _ = Real.exp (r * μ) * ∑ j : n, NormedSpace.exp (r • Qext) i j := by
          simp [hexp_ext, Finset.mul_sum]
    _ = Real.exp (r * μ) := by
          rw [Matrix.sum_exp_smul_row_eq_one hQ_row r i, mul_one]

private lemma exp_transpose_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (i j : n) :
    NormedSpace.exp (Aᵀ) i j = NormedSpace.exp A j i := by
  let evalIJ : Matrix n n ℝ →+ ℝ := ⟨⟨fun M ↦ M i j, rfl⟩, fun _ _ ↦ rfl⟩
  let evalJI : Matrix n n ℝ →+ ℝ := ⟨⟨fun M ↦ M j i, rfl⟩, fun _ _ ↦ rfl⟩
  have hcontIJ : Continuous evalIJ := continuous_apply_apply i j
  have hcontJI : Continuous evalJI := continuous_apply_apply j i
  have h1 := (hasSum_exp_matrix Aᵀ).map evalIJ hcontIJ
  have h2 := (hasSum_exp_matrix A).map evalJI hcontJI
  have hcongr : (evalIJ ∘ fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (Aᵀ) ^ k) =
      (evalJI ∘ fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k) := by
    funext k
    change (((k.factorial : ℝ)⁻¹) • (Aᵀ) ^ k) i j = (((k.factorial : ℝ)⁻¹) • A ^ k) j i
    rw [← Matrix.transpose_pow]
    rfl
  rw [hcongr] at h1
  exact h1.unique h2

private lemma sum_exp_smul_col_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsEntrywiseNonneg) {μ : ℝ}
    (hcol : ∀ j : n, ∑ i : n, M i j ≤ μ) {r : ℝ} (hr : 0 ≤ r) (j : n) :
    ∑ i : n, NormedSpace.exp (r • M) i j ≤ Real.exp (r * μ) := by
  have htr : ∑ i : n, NormedSpace.exp (r • M) i j =
      ∑ i : n, NormedSpace.exp (r • Mᵀ) j i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsmul : (r • M)ᵀ = r • Mᵀ := Matrix.transpose_smul r M
    rw [← exp_transpose_apply (r • M) j i, hsmul]
  rw [htr]
  exact sum_exp_smul_row_le hM.transpose (fun k ↦ hcol k) hr j

/-- Dot-product growth bound for entrywise nonnegative matrix exponentials: if `M` has row sums at
most `μIn` (`0 ≤ μIn`) and column sums at most `μOut` (`0 ≤ μOut`), and `vF vG : n → ℝ` satisfy
`0 ≤ vF i` and `0 ≤ vG i ≤ gMax` (`0 ≤ gMax`), then for `0 ≤ r`,
`∑ k : n, (vF ᵥ* NormedSpace.exp (r • M)) k * (vG ᵥ* NormedSpace.exp (r • M)) k ≤
  Real.exp (r * (μIn + μOut)) * gMax * ∑ i : n, vF i`. -/
theorem sum_vecMul_exp_smul_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsEntrywiseNonneg) {μIn μOut : ℝ}
    (hrow : ∀ i : n, ∑ k : n, M i k ≤ μIn)
    (hcol : ∀ j : n, ∑ i : n, M i j ≤ μOut)
    {vF vG : n → ℝ} {gMax : ℝ} (hvF : ∀ i : n, 0 ≤ vF i)
    (hgMax : 0 ≤ gMax) (hvG_le : ∀ i : n, vG i ≤ gMax) {r : ℝ} (hr : 0 ≤ r) :
    ∑ k : n, (vF ᵥ* NormedSpace.exp (r • M)) k * (vG ᵥ* NormedSpace.exp (r • M)) k ≤
      Real.exp (r * (μIn + μOut)) * gMax * ∑ i : n, vF i := by
  set uF := vF ᵥ* NormedSpace.exp (r • M)
  set uG := vG ᵥ* NormedSpace.exp (r • M)
  have huF_nn : ∀ k : n, 0 ≤ uF k := fun k ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hvF i) ((hM.smul hr).exp i k)
  have huF_sum : ∑ k : n, uF k ≤ Real.exp (r * μIn) * ∑ i : n, vF i := by
    calc ∑ k : n, uF k
        = ∑ i : n, vF i * ∑ k : n, NormedSpace.exp (r • M) i k := by
            simp only [uF, Matrix.vecMul, dotProduct, Finset.mul_sum]
            exact Finset.sum_comm
      _ ≤ ∑ i : n, vF i * Real.exp (r * μIn) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (sum_exp_smul_row_le hM hrow hr i) (hvF i)
      _ = Real.exp (r * μIn) * ∑ i : n, vF i := by rw [← Finset.sum_mul, mul_comm]
  have huG_max : ∀ k : n, uG k ≤ Real.exp (r * μOut) * gMax := fun k ↦ by
    calc uG k
        = ∑ i : n, vG i * NormedSpace.exp (r • M) i k := rfl
      _ ≤ ∑ i : n, gMax * NormedSpace.exp (r • M) i k :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hvG_le i) ((hM.smul hr).exp i k)
      _ = gMax * ∑ i : n, NormedSpace.exp (r • M) i k := (Finset.mul_sum ..).symm
      _ ≤ gMax * Real.exp (r * μOut) :=
            mul_le_mul_of_nonneg_left (sum_exp_smul_col_le hM hcol hr k) hgMax
      _ = Real.exp (r * μOut) * gMax := mul_comm _ _
  calc ∑ k : n, uF k * uG k
      ≤ ∑ k : n, uF k * (Real.exp (r * μOut) * gMax) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (huG_max k) (huF_nn k)
    _ = (Real.exp (r * μOut) * gMax) * ∑ k : n, uF k := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ (Real.exp (r * μOut) * gMax) * (Real.exp (r * μIn) * ∑ i : n, vF i) :=
        mul_le_mul_of_nonneg_left huF_sum (by positivity)
    _ = (Real.exp (r * μOut) * Real.exp (r * μIn)) * (gMax * ∑ i : n, vF i) := by ring
    _ = Real.exp (r * (μIn + μOut)) * gMax * ∑ i : n, vF i := by
        rw [← Real.exp_add, show r * μOut + r * μIn = r * (μIn + μOut) by ring]
        ring

end MatrixExpBounds

/-! ### 2. Weighted Hamming Pseudometric and Dobrushin Basic Coupling -/

section DobrushinCoupling

variable {V S : Type*}

/-- Weighted Hamming pseudometric on configurations `η ζ : V → S`:
`weightedHammingDist w (η, ζ) = ∑ i : V, w i * (if η i = ζ i then 0 else 1)`. -/
def weightedHammingDist [Fintype V] [DecidableEq S] (w : V → ℝ)
    (p : (V → S) × (V → S)) : ℝ :=
  ∑ i : V, w i * if p.1 i = p.2 i then 0 else 1

/-- Definitional unfolding of `ProbabilityTheory.weightedHammingDist`. -/
theorem weightedHammingDist_def [Fintype V] [DecidableEq S] (w : V → ℝ) :
    weightedHammingDist w =
      fun p : (V → S) × (V → S) ↦ ∑ i : V, w i * if p.1 i = p.2 i then 0 else 1 := by
  unfold weightedHammingDist; rfl

/-- Pointwise evaluation of `ProbabilityTheory.weightedHammingDist`. -/
@[simp, grind =]
theorem weightedHammingDist_apply [Fintype V] [DecidableEq S] (w : V → ℝ)
    (η ζ : V → S) :
    weightedHammingDist w (η, ζ) = ∑ i : V, w i * if η i = ζ i then 0 else 1 := by
  unfold weightedHammingDist; rfl

private def coupledRawRate [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (p p' : (V → S) × (V → S)) : ℝ :=
  ∑ j : V, ∑ s' : S,
    let a₁ := if s' = p.1 j then 0 else networkNodeRate B qSelf qPair p.1 j (p.1 j) s'
    let a₂ := if s' = p.2 j then 0 else networkNodeRate B qSelf qPair p.2 j (p.2 j) s'
    (if p' = (Function.update p.1 j s', Function.update p.2 j s') then min a₁ a₂ else 0) +
      (if p' = (Function.update p.1 j s', p.2) then a₁ - min a₁ a₂ else 0) +
      (if p' = (p.1, Function.update p.2 j s') then a₂ - min a₁ a₂ else 0)

private noncomputable def coupledGen [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ) :
    Matrix ((V → S) × (V → S)) ((V → S) × (V → S)) ℝ :=
  jumpRateMatrix (coupledRawRate B qSelf qPair)

private lemma isMarkovGenerator_coupledGen [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {qSelf : S → S → ℝ} (hqS : ∀ s s', s ≠ s' → 0 ≤ qSelf s s')
    {qPair : S → S → S → ℝ} (hqP : ∀ sTil s s', s ≠ s' → 0 ≤ qPair sTil s s') :
    (coupledGen B qSelf qPair).IsMarkovGenerator := by
  rw [coupledGen, Matrix.isMarkovGenerator_jumpRateMatrix_iff]
  refine hasNonnegOffDiag_of_nonneg fun p p' ↦ ?_
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun s' _ ↦ ?_
  have ha₁ : 0 ≤ (if s' = p.1 j then 0 else networkNodeRate B qSelf qPair p.1 j (p.1 j) s') := by
    split_ifs with h1
    · exact le_rfl
    · exact (isMarkovGenerator_networkNodeRate hB hqS hqP p.1 j).offDiag (Ne.symm h1)
  have ha₂ : 0 ≤ (if s' = p.2 j then 0 else networkNodeRate B qSelf qPair p.2 j (p.2 j) s') := by
    split_ifs with h2
    · exact le_rfl
    · exact (isMarkovGenerator_networkNodeRate hB hqS hqP p.2 j).offDiag (Ne.symm h2)
  set a₁ := if s' = p.1 j then 0 else networkNodeRate B qSelf qPair p.1 j (p.1 j) s'
  set a₂ := if s' = p.2 j then 0 else networkNodeRate B qSelf qPair p.2 j (p.2 j) s'
  have hm0 : 0 ≤ min a₁ a₂ := le_min ha₁ ha₂
  have hm1 : 0 ≤ a₁ - min a₁ a₂ := sub_nonneg.mpr (min_le_left a₁ a₂)
  have hm2 : 0 ≤ a₂ - min a₁ a₂ := sub_nonneg.mpr (min_le_right a₁ a₂)
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · split_ifs <;> [exact hm0; exact le_rfl]
  · split_ifs <;> [exact hm1; exact le_rfl]
  · split_ifs <;> [exact hm2; exact le_rfl]

private lemma coupledGen_mulVec_apply [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (H : ((V → S) × (V → S)) → ℝ) (p : (V → S) × (V → S)) :
    (coupledGen B qSelf qPair *ᵥ H) p =
      ∑ j : V, ∑ s' : S,
        let a₁ := if s' = p.1 j then 0 else networkNodeRate B qSelf qPair p.1 j (p.1 j) s'
        let a₂ := if s' = p.2 j then 0 else networkNodeRate B qSelf qPair p.2 j (p.2 j) s'
        (min a₁ a₂ * (H (Function.update p.1 j s', Function.update p.2 j s') - H p) +
          (a₁ - min a₁ a₂) * (H (Function.update p.1 j s', p.2) - H p) +
          (a₂ - min a₁ a₂) * (H (p.1, Function.update p.2 j s') - H p)) := by
  rw [coupledGen, jumpRateMatrix_mulVec_apply, jumpGenerator_apply]
  simp only [coupledRawRate, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma networkGenerator_mulVec_apply [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (g : (V → S) → ℝ) (η : V → S) :
    (networkGenerator B qSelf qPair *ᵥ g) η =
      ∑ j : V, ∑ s' : S,
        (if s' = η j then 0 else networkNodeRate B qSelf qPair η j (η j) s') *
          (g (Function.update η j s') - g η) := by
  change ∑ ξ' : V → S, networkGenerator B qSelf qPair η ξ' * g ξ' = _
  rw [sum_networkGenerator_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hzero : ∑ s' : S, networkNodeRate B qSelf qPair η j (η j) s' * g η = 0 := by
    rw [← Finset.sum_mul, sum_networkNodeRate, zero_mul]
  calc ∑ s' : S, networkNodeRate B qSelf qPair η j (η j) s' * g (Function.update η j s')
      = ∑ s' : S, networkNodeRate B qSelf qPair η j (η j) s' * g (Function.update η j s') -
          ∑ s' : S, networkNodeRate B qSelf qPair η j (η j) s' * g η := by rw [hzero, sub_zero]
    _ = ∑ s' : S, networkNodeRate B qSelf qPair η j (η j) s' *
          (g (Function.update η j s') - g η) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s' _ ↦ (mul_sub _ _ _).symm
    _ = ∑ s' : S, (if s' = η j then 0 else networkNodeRate B qSelf qPair η j (η j) s') *
          (g (Function.update η j s') - g η) := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          by_cases hs : s' = η j
          · subst hs; simp
          · simp [hs]

private lemma coupledGen_mulVec_fst [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ) (g : (V → S) → ℝ) :
    coupledGen B qSelf qPair *ᵥ (fun p ↦ g p.1) =
      fun p ↦ (networkGenerator B qSelf qPair *ᵥ g) p.1 := by
  ext p
  rw [coupledGen_mulVec_apply, networkGenerator_mulVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  dsimp only
  ring

private lemma coupledGen_mulVec_snd [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ) (g : (V → S) → ℝ) :
    coupledGen B qSelf qPair *ᵥ (fun p ↦ g p.2) =
      fun p ↦ (networkGenerator B qSelf qPair *ᵥ g) p.2 := by
  ext p
  rw [coupledGen_mulVec_apply, networkGenerator_mulVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  dsimp only
  ring

private lemma exp_coupledGen_mulVec_fst [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ) (t : ℝ) (f : (V → S) → ℝ) :
    NormedSpace.exp (t • coupledGen B qSelf qPair) *ᵥ (fun p ↦ f p.1) =
      fun p ↦ (NormedSpace.exp (t • networkGenerator B qSelf qPair) *ᵥ f) p.1 := by
  set Qc := coupledGen B qSelf qPair
  set Q := networkGenerator B qSelf qPair
  have hpow : ∀ n : ℕ, ((t • Qc) ^ n) *ᵥ (fun p ↦ f p.1) =
      fun p ↦ (((t • Q) ^ n) *ᵥ f) p.1 := by
    intro n
    induction n with
    | zero => ext p; simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.smul_mulVec,
        coupledGen_mulVec_fst]
      ext p
      simp [Q, pow_succ', ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
  ext p
  let actC : Matrix ((V → S) × (V → S)) ((V → S) × (V → S)) ℝ →+ ℝ :=
    ⟨⟨fun M ↦ (M *ᵥ (fun q ↦ f q.1)) p, by simp⟩, fun M₁ M₂ ↦ by simp [Matrix.add_mulVec]⟩
  let actQ : Matrix (V → S) (V → S) ℝ →+ ℝ :=
    ⟨⟨fun M ↦ (M *ᵥ f) p.1, by simp⟩, fun M₁ M₂ ↦ by simp [Matrix.add_mulVec]⟩
  have hcontC : Continuous actC :=
    continuous_finsetSum _ fun q _ ↦ (continuous_apply_apply p q).mul continuous_const
  have hcontQ : Continuous actQ :=
    continuous_finsetSum _ fun ξ _ ↦ (continuous_apply_apply p.1 ξ).mul continuous_const
  have h1 := (hasSum_exp_matrix (t • Qc)).map actC hcontC
  have h2 := (hasSum_exp_matrix (t • Q)).map actQ hcontQ
  have hcongr : (actC ∘ fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (t • Qc) ^ n) =
      (actQ ∘ fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (t • Q) ^ n) := by
    funext n
    simp only [Function.comp_def, actC, actQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Matrix.smul_mulVec, Pi.smul_apply, hpow n]
  rw [hcongr] at h1
  exact h1.unique h2

private lemma exp_coupledGen_mulVec_snd [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ) (t : ℝ) (f : (V → S) → ℝ) :
    NormedSpace.exp (t • coupledGen B qSelf qPair) *ᵥ (fun p ↦ f p.2) =
      fun p ↦ (NormedSpace.exp (t • networkGenerator B qSelf qPair) *ᵥ f) p.2 := by
  set Qc := coupledGen B qSelf qPair
  set Q := networkGenerator B qSelf qPair
  have hpow : ∀ n : ℕ, ((t • Qc) ^ n) *ᵥ (fun p ↦ f p.2) =
      fun p ↦ (((t • Q) ^ n) *ᵥ f) p.2 := by
    intro n
    induction n with
    | zero => ext p; simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.smul_mulVec,
        coupledGen_mulVec_snd]
      ext p
      simp [Q, pow_succ', ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
  ext p
  let actC : Matrix ((V → S) × (V → S)) ((V → S) × (V → S)) ℝ →+ ℝ :=
    ⟨⟨fun M ↦ (M *ᵥ (fun q ↦ f q.2)) p, by simp⟩, fun M₁ M₂ ↦ by simp [Matrix.add_mulVec]⟩
  let actQ : Matrix (V → S) (V → S) ℝ →+ ℝ :=
    ⟨⟨fun M ↦ (M *ᵥ f) p.2, by simp⟩, fun M₁ M₂ ↦ by simp [Matrix.add_mulVec]⟩
  have hcontC : Continuous actC :=
    continuous_finsetSum _ fun q _ ↦ (continuous_apply_apply p q).mul continuous_const
  have hcontQ : Continuous actQ :=
    continuous_finsetSum _ fun ξ _ ↦ (continuous_apply_apply p.2 ξ).mul continuous_const
  have h1 := (hasSum_exp_matrix (t • Qc)).map actC hcontC
  have h2 := (hasSum_exp_matrix (t • Q)).map actQ hcontQ
  have hcongr : (actC ∘ fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (t • Qc) ^ n) =
      (actQ ∘ fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (t • Q) ^ n) := by
    funext n
    simp only [Function.comp_def, actC, actQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Matrix.smul_mulVec, Pi.smul_apply, hpow n]
  rw [hcongr] at h1
  exact h1.unique h2

private lemma coupledGen_mulVec_weightedHammingDist_le [Fintype V] [DecidableEq V] [Fintype S]
    [DecidableEq S]
    {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {qSelf : S → S → ℝ} (hqS : ∀ s s', s ≠ s' → 0 ≤ qSelf s s')
    {qPair : S → S → S → ℝ} {qMax : ℝ} (hqMax : 0 ≤ qMax)
    (hqP : ∀ sTil s s', s ≠ s' → 0 ≤ qPair sTil s s' ∧ qPair sTil s s' ≤ qMax)
    {w : V → ℝ} (hw : ∀ i : V, 0 ≤ w i) (p : (V → S) × (V → S)) :
    (coupledGen B qSelf qPair *ᵥ weightedHammingDist w) p ≤
      weightedHammingDist (w ᵥ* (((Fintype.card S : ℝ) * qMax) • B)) p := by
  rcases p with ⟨η, ζ⟩
  rw [coupledGen_mulVec_apply]
  have hsite (j : V) :
      (∑ s' : S,
        let a₁ := if s' = η j then 0 else networkNodeRate B qSelf qPair η j (η j) s'
        let a₂ := if s' = ζ j then 0 else networkNodeRate B qSelf qPair ζ j (ζ j) s'
        (min a₁ a₂ *
            (weightedHammingDist w (Function.update η j s', Function.update ζ j s') -
              weightedHammingDist w (η, ζ)) +
          (a₁ - min a₁ a₂) *
            (weightedHammingDist w (Function.update η j s', ζ) -
              weightedHammingDist w (η, ζ)) +
          (a₂ - min a₁ a₂) *
            (weightedHammingDist w (η, Function.update ζ j s') -
              weightedHammingDist w (η, ζ)))) ≤
      w j * (((Fintype.card S : ℝ) * qMax) *
        ∑ m : V, B j m * if η m = ζ m then 0 else 1) := by
    have hterm (s' : S) :
        let a₁ := if s' = η j then 0 else networkNodeRate B qSelf qPair η j (η j) s'
        let a₂ := if s' = ζ j then 0 else networkNodeRate B qSelf qPair ζ j (ζ j) s'
        (min a₁ a₂ *
            (weightedHammingDist w (Function.update η j s', Function.update ζ j s') -
              weightedHammingDist w (η, ζ)) +
          (a₁ - min a₁ a₂) *
            (weightedHammingDist w (Function.update η j s', ζ) -
              weightedHammingDist w (η, ζ)) +
          (a₂ - min a₁ a₂) *
            (weightedHammingDist w (η, Function.update ζ j s') -
              weightedHammingDist w (η, ζ))) ≤
        w j * (qMax * ∑ m : V, B j m * if η m = ζ m then 0 else 1) := by
      set a₁ := if s' = η j then 0 else networkNodeRate B qSelf qPair η j (η j) s'
      set a₂ := if s' = ζ j then 0 else networkNodeRate B qSelf qPair ζ j (ζ j) s'
      have ha₁ : 0 ≤ a₁ := by
        dsimp [a₁]; split_ifs with h1
        · exact le_rfl
        · exact (isMarkovGenerator_networkNodeRate hB hqS
            (fun u s₁ s₂ hne ↦ (hqP u s₁ s₂ hne).1) η j).offDiag (Ne.symm h1)
      have ha₂ : 0 ≤ a₂ := by
        dsimp [a₂]; split_ifs with h2
        · exact le_rfl
        · exact (isMarkovGenerator_networkNodeRate hB hqS
            (fun u s₁ s₂ hne ↦ (hqP u s₁ s₂ hne).1) ζ j).offDiag (Ne.symm h2)
      have hm0 : 0 ≤ min a₁ a₂ := le_min ha₁ ha₂
      have hm1 : 0 ≤ a₁ - min a₁ a₂ := sub_nonneg.mpr (min_le_left a₁ a₂)
      have hm2 : 0 ≤ a₂ - min a₁ a₂ := sub_nonneg.mpr (min_le_right a₁ a₂)
      have hdiff_joint :
          weightedHammingDist w (Function.update η j s', Function.update ζ j s') -
            weightedHammingDist w (η, ζ) ≤ 0 := by
        simp only [weightedHammingDist_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_nonpos fun i _ ↦ ?_
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, ↓reduceIte, mul_zero, zero_sub, neg_nonpos]
          split_ifs <;> [simp; exact mul_nonneg (hw i) zero_le_one]
        · simp [Function.update_of_ne hij]
      have hdiff_left :
          weightedHammingDist w (Function.update η j s', ζ) - weightedHammingDist w (η, ζ) =
            w j * ((if s' = ζ j then 0 else 1) - (if η j = ζ j then 0 else 1)) := by
        simp only [weightedHammingDist_apply, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single j]
        · simp [Function.update_self, mul_sub]
        · intro i _ hij; simp [Function.update_of_ne hij]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      have hdiff_right :
          weightedHammingDist w (η, Function.update ζ j s') - weightedHammingDist w (η, ζ) =
            w j * ((if η j = s' then 0 else 1) - (if η j = ζ j then 0 else 1)) := by
        simp only [weightedHammingDist_apply, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single j]
        · simp [Function.update_self, mul_sub]
        · intro i _ hij; simp [Function.update_of_ne hij]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      have h1_nonpos : min a₁ a₂ *
          (weightedHammingDist w (Function.update η j s', Function.update ζ j s') -
            weightedHammingDist w (η, ζ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hm0 hdiff_joint
      rw [hdiff_left, hdiff_right]
      by_cases hηζ : η j = ζ j
      · have habs_sum : (a₁ - min a₁ a₂) + (a₂ - min a₁ a₂) = |a₁ - a₂| := by
          rcases le_total a₁ a₂ with hle | hle
          · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
          · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
        have hl_le : w j * ((if s' = ζ j then (0 : ℝ) else 1) - (if η j = ζ j then 0 else 1)) ≤
            w j := by
          simp only [hηζ, ↓reduceIte, sub_zero]
          split_ifs <;> [simp [hw j]; linarith [hw j]]
        have hr_le : w j * ((if η j = s' then (0 : ℝ) else 1) - (if η j = ζ j then 0 else 1)) ≤
            w j := by
          simp only [hηζ, ↓reduceIte, sub_zero]
          split_ifs <;> [simp [hw j]; linarith [hw j]]
        have habs_rate : |a₁ - a₂| ≤ qMax * ∑ m : V, B j m * if η m = ζ m then 0 else 1 := by
          dsimp only [a₁, a₂]
          rw [← hηζ]
          by_cases hs : s' = η j
          · simp only [hs, ↓reduceIte, sub_self, abs_zero]
            exact mul_nonneg hqMax (Finset.sum_nonneg fun m _ ↦
              mul_nonneg (hB j m) (by split_ifs <;> norm_num))
          · simp only [hs, ↓reduceIte, networkNodeRate_apply, add_sub_add_left_eq_sub,
              ← Finset.sum_sub_distrib]
            calc |∑ m : V, (B j m * diagZeroPairRate qPair (η m) (η j) s' -
                    B j m * diagZeroPairRate qPair (ζ m) (η j) s')|
                ≤ ∑ m : V, |B j m * (diagZeroPairRate qPair (η m) (η j) s' -
                    diagZeroPairRate qPair (ζ m) (η j) s')| := by
                  simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ m : V, B j m * (qMax * if η m = ζ m then 0 else 1) := by
                  refine Finset.sum_le_sum fun m _ ↦ ?_
                  rw [abs_mul, abs_of_nonneg (hB j m)]
                  refine mul_le_mul_of_nonneg_left ?_ (hB j m)
                  by_cases hm : η m = ζ m
                  · simp [hm]
                  · simp only [hm, ↓reduceIte, mul_one,
                      diagZeroPairRate_of_ne qPair _ (Ne.symm hs)]
                    have hq1 := hqP (η m) (η j) s' (Ne.symm hs)
                    have hq2 := hqP (ζ m) (η j) s' (Ne.symm hs)
                    exact abs_le.mpr ⟨by linarith, by linarith⟩
              _ = qMax * ∑ m : V, B j m * if η m = ζ m then 0 else 1 := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun m _ ↦ by ring
        calc min a₁ a₂ *
              (weightedHammingDist w (Function.update η j s', Function.update ζ j s') -
                weightedHammingDist w (η, ζ)) +
              (a₁ - min a₁ a₂) *
                (w j * ((if s' = ζ j then 0 else 1) - (if η j = ζ j then 0 else 1))) +
              (a₂ - min a₁ a₂) *
                (w j * ((if η j = s' then 0 else 1) - (if η j = ζ j then 0 else 1)))
            ≤ 0 + (a₁ - min a₁ a₂) * w j + (a₂ - min a₁ a₂) * w j :=
              add_le_add (add_le_add h1_nonpos (mul_le_mul_of_nonneg_left hl_le hm1))
                (mul_le_mul_of_nonneg_left hr_le hm2)
          _ = w j * |a₁ - a₂| := by rw [zero_add, ← add_mul, habs_sum, mul_comm]
          _ ≤ w j * (qMax * ∑ m : V, B j m * if η m = ζ m then 0 else 1) :=
              mul_le_mul_of_nonneg_left habs_rate (hw j)
      · have hl_np : w j * ((if s' = ζ j then (0 : ℝ) else 1) - (if η j = ζ j then 0 else 1)) ≤
            0 := by
          simp only [hηζ, ↓reduceIte]
          refine mul_nonpos_of_nonneg_of_nonpos (hw j) ?_
          split_ifs <;> norm_num
        have hr_np : w j * ((if η j = s' then (0 : ℝ) else 1) - (if η j = ζ j then 0 else 1)) ≤
            0 := by
          simp only [hηζ, ↓reduceIte]
          refine mul_nonpos_of_nonneg_of_nonpos (hw j) ?_
          split_ifs <;> norm_num
        calc _ ≤ 0 + 0 + 0 :=
            add_le_add (add_le_add h1_nonpos (mul_nonpos_of_nonneg_of_nonpos hm1 hl_np))
              (mul_nonpos_of_nonneg_of_nonpos hm2 hr_np)
          _ = 0 := by norm_num
          _ ≤ w j * (qMax * ∑ m : V, B j m * if η m = ζ m then 0 else 1) :=
            mul_nonneg (hw j) (mul_nonneg hqMax (Finset.sum_nonneg fun m _ ↦
              mul_nonneg (hB j m) (by split_ifs <;> norm_num)))
    calc _ ≤ ∑ _s' : S, (w j * (qMax * ∑ m : V, B j m * if η m = ζ m then 0 else 1)) :=
          Finset.sum_le_sum fun s' _ ↦ hterm s'
      _ = w j * (((Fintype.card S : ℝ) * qMax) *
            ∑ m : V, B j m * if η m = ζ m then 0 else 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  refine (Finset.sum_le_sum fun j _ ↦ hsite j).trans_eq ?_
  simp only [weightedHammingDist_apply, Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Dobrushin matrix-exponential influence bound** for `networkGenerator`: if an observable
`f : (V → S) → ℝ` satisfies `|f η - f ζ| ≤ weightedHammingDist v₀ (η, ζ)` for nonnegative weights
`v₀ : V → ℝ`, then at every `t ≥ 0` the semigroup evolution `exp (t • Q) *ᵥ f` satisfies
`|(exp (t • Q) *ᵥ f) η - (exp (t • Q) *ᵥ f) ζ| ≤
  weightedHammingDist (v₀ ᵥ* exp (t • ((|S| * qMax) • B))) (η, ζ)`. -/
theorem abs_exp_networkGenerator_mulVec_sub_le [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {qSelf : S → S → ℝ} (hqS : ∀ s s', s ≠ s' → 0 ≤ qSelf s s')
    {qPair : S → S → S → ℝ} {qMax : ℝ} (hqMax : 0 ≤ qMax)
    (hqP : ∀ sTil s s', s ≠ s' → 0 ≤ qPair sTil s s' ∧ qPair sTil s s' ≤ qMax)
    {f : (V → S) → ℝ} {v₀ : V → ℝ} (hv₀ : ∀ i : V, 0 ≤ v₀ i)
    (hf : ∀ η ζ : V → S, |f η - f ζ| ≤ weightedHammingDist v₀ (η, ζ))
    {t : ℝ} (ht : 0 ≤ t) (η ζ : V → S) :
    |(NormedSpace.exp (t • networkGenerator B qSelf qPair) *ᵥ f) η -
      (NormedSpace.exp (t • networkGenerator B qSelf qPair) *ᵥ f) ζ| ≤
      weightedHammingDist
        (v₀ ᵥ* NormedSpace.exp (t • (((Fintype.card S : ℝ) * qMax) • B))) (η, ζ) := by
  set Qc := coupledGen B qSelf qPair
  set M : Matrix V V ℝ := ((Fintype.card S : ℝ) * qMax) • B
  have hQc : Qc.IsMarkovGenerator :=
    isMarkovGenerator_coupledGen hB hqS (fun u s₁ s₂ hne ↦ (hqP u s₁ s₂ hne).1)
  have hM_nn : M.IsEntrywiseNonneg := fun i j ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hqMax) (hB i j)
  let Λ : ℝ := 1 + ∑ q : (V → S) × (V → S), Matrix.departureRate Qc q
  have hdep_nn : ∀ q, 0 ≤ Matrix.departureRate Qc q :=
    fun q ↦ Matrix.departureRate_nonneg hQc.isMetzler q
  have hΛ_pos : 0 < Λ := by
    have : 0 ≤ ∑ q : (V → S) × (V → S), Matrix.departureRate Qc q :=
      Finset.sum_nonneg fun q _ ↦ hdep_nn q
    linarith
  have hΛ_bd : ∀ q, Matrix.departureRate Qc q ≤ Λ := fun q ↦ by
    have hle := Finset.single_le_sum (fun q' _ ↦ hdep_nn q') (Finset.mem_univ q)
    linarith
  set PΛ := Matrix.uniformizedChain Qc Λ
  set MΛ := Matrix.uniformizedChain M Λ
  have hPΛ_stoch : IsStochasticMatrix PΛ :=
    Matrix.isStochasticMatrix_uniformizedChain hQc hΛ_pos hΛ_bd
  have hMΛ_nn : MΛ.IsEntrywiseNonneg := fun i j ↦ by
    dsimp only [MΛ]
    rw [Matrix.uniformizedChain_apply, Matrix.one_apply]
    refine add_nonneg ?_ (mul_nonneg (inv_nonneg.mpr hΛ_pos.le) (hM_nn i j))
    split_ifs <;> norm_num
  have hone_step : ∀ {w : V → ℝ}, (∀ i, 0 ≤ w i) → ∀ p : (V → S) × (V → S),
      (PΛ *ᵥ weightedHammingDist w) p ≤ weightedHammingDist (w ᵥ* MΛ) p := by
    intro w hw p
    simp only [PΛ, MΛ, Matrix.uniformizedChain_def, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul_add,
      Matrix.vecMul_one, Matrix.vecMul_smul]
    have hstep := coupledGen_mulVec_weightedHammingDist_le hB hqS hqMax hqP hw p
    have hlin : ∀ w₁ w₂ : V → ℝ, ∀ c : ℝ,
        weightedHammingDist (w₁ + c • w₂) p =
          weightedHammingDist w₁ p + c * weightedHammingDist w₂ p := fun w₁ w₂ c ↦ by
      rcases p with ⟨η', ζ'⟩
      simp only [weightedHammingDist_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hlin]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hΛ_pos.le))
  have hpow_le : ∀ n : ℕ, ∀ p : (V → S) × (V → S),
      ((PΛ ^ n) *ᵥ weightedHammingDist v₀) p ≤ weightedHammingDist (v₀ ᵥ* (MΛ ^ n)) p := by
    intro n
    induction n with
    | zero => intro p; simp
    | succ n ih =>
      intro p
      have hw_nn : ∀ i : V, 0 ≤ (v₀ ᵥ* (MΛ ^ n)) i := fun i ↦
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hv₀ k) ((hMΛ_nn.pow n) k i)
      rw [pow_succ' PΛ n, ← Matrix.mulVec_mulVec]
      have hmono : (PΛ *ᵥ ((PΛ ^ n) *ᵥ weightedHammingDist v₀)) p ≤
          (PΛ *ᵥ weightedHammingDist (v₀ ᵥ* (MΛ ^ n))) p :=
        Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_left (ih q) (hPΛ_stoch.nonneg p q)
      refine hmono.trans ((hone_step hw_nn p).trans_eq ?_)
      rw [pow_succ MΛ n, ← Matrix.vecMul_vecMul]
  have hexp_le : (NormedSpace.exp (t • Qc) *ᵥ weightedHammingDist v₀) (η, ζ) ≤
      weightedHammingDist (v₀ ᵥ* NormedSpace.exp (t • M)) (η, ζ) := by
    let actL : Matrix ((V → S) × (V → S)) ((V → S) × (V → S)) ℝ →+ ℝ :=
      ⟨⟨fun A ↦ (A *ᵥ weightedHammingDist v₀) (η, ζ), by simp⟩,
        fun A₁ A₂ ↦ by simp [Matrix.add_mulVec]⟩
    let actR : Matrix V V ℝ →+ ℝ :=
      ⟨⟨fun A ↦ weightedHammingDist (v₀ ᵥ* A) (η, ζ), by
          simp [weightedHammingDist_apply]⟩,
        fun A₁ A₂ ↦ by
          simp only [weightedHammingDist_apply, Matrix.vecMul_add, Pi.add_apply, add_mul,
            Finset.sum_add_distrib]⟩
    have hcontL : Continuous actL :=
      continuous_finsetSum _ fun q _ ↦ (continuous_apply_apply (η, ζ) q).mul continuous_const
    have hcontR : Continuous actR := by
      refine continuous_finsetSum _ fun i _ ↦ ?_
      refine Continuous.mul ?_ continuous_const
      exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_apply_apply k i)
    have hsumL := (Matrix.hasSum_exp_smul_uniformizedChain Qc hΛ_pos.ne' t).map actL hcontL
    have hsumR := (Matrix.hasSum_exp_smul_uniformizedChain M hΛ_pos.ne' t).map actR hcontR
    refine hasSum_le (fun n ↦ ?_) hsumL hsumR
    simp only [Function.comp_def, actL, actR, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.vecMul_smul]
    have hcoeff_nn : 0 ≤ Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) :=
      mul_nonneg (Real.exp_pos _).le
        (div_nonneg (pow_nonneg (mul_nonneg hΛ_pos.le ht) n) (Nat.cast_nonneg _))
    have hlinR : ∀ c : ℝ, ∀ u : V → ℝ,
        weightedHammingDist (c • u) (η, ζ) = c * weightedHammingDist u (η, ζ) := fun c u ↦ by
      simp only [weightedHammingDist_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [hlinR]
    exact mul_le_mul_of_nonneg_left (hpow_le n (η, ζ)) hcoeff_nn
  have hproj :
      (NormedSpace.exp (t • networkGenerator B qSelf qPair) *ᵥ f) η -
        (NormedSpace.exp (t • networkGenerator B qSelf qPair) *ᵥ f) ζ =
      (NormedSpace.exp (t • Qc) *ᵥ (fun p ↦ f p.1 - f p.2)) (η, ζ) := by
    have hsub : (fun p : (V → S) × (V → S) ↦ f p.1 - f p.2) =
        (fun p ↦ f p.1) - (fun p ↦ f p.2) := rfl
    rw [hsub, Matrix.mulVec_sub, Pi.sub_apply, exp_coupledGen_mulVec_fst,
      exp_coupledGen_mulVec_snd]
  have hQc_stoch : IsStochasticMatrix (NormedSpace.exp (t • Qc)) :=
    Matrix.isStochasticMatrix_exp_smul hQc ht
  rw [hproj]
  calc |(NormedSpace.exp (t • Qc) *ᵥ (fun p ↦ f p.1 - f p.2)) (η, ζ)|
      ≤ ∑ q : (V → S) × (V → S),
          |NormedSpace.exp (t • Qc) (η, ζ) q * (f q.1 - f q.2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q : (V → S) × (V → S),
          NormedSpace.exp (t • Qc) (η, ζ) q * |f q.1 - f q.2| :=
        Finset.sum_congr rfl fun q _ ↦ by
          rw [abs_mul, abs_of_nonneg (hQc_stoch.nonneg _ _)]
    _ ≤ (NormedSpace.exp (t • Qc) *ᵥ weightedHammingDist v₀) (η, ζ) :=
        Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_left (hf q.1 q.2) (hQc_stoch.nonneg _ _)
    _ ≤ weightedHammingDist (v₀ ᵥ* NormedSpace.exp (t • M)) (η, ζ) := hexp_le

/-- Single-site flip specialization of `abs_exp_networkGenerator_mulVec_sub_le`: updating site `k`
changes `(exp (t • Q) *ᵥ f) η` by at most `(v₀ ᵥ* exp (t • ((|S| * qMax) • B))) k`. -/
theorem abs_exp_networkGenerator_mulVec_update_sub_le [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {qSelf : S → S → ℝ} (hqS : ∀ s s', s ≠ s' → 0 ≤ qSelf s s')
    {qPair : S → S → S → ℝ} {qMax : ℝ} (hqMax : 0 ≤ qMax)
    (hqP : ∀ sTil s s', s ≠ s' → 0 ≤ qPair sTil s s' ∧ qPair sTil s s' ≤ qMax)
    {f : (V → S) → ℝ} {v₀ : V → ℝ} (hv₀ : ∀ i : V, 0 ≤ v₀ i)
    (hf : ∀ η ζ : V → S, |f η - f ζ| ≤ weightedHammingDist v₀ (η, ζ))
    {t : ℝ} (ht : 0 ≤ t) (η : V → S) (k : V) (u : S) :
    |(NormedSpace.exp (t • networkGenerator B qSelf qPair) *ᵥ f) (Function.update η k u) -
      (NormedSpace.exp (t • networkGenerator B qSelf qPair) *ᵥ f) η| ≤
      (v₀ ᵥ* NormedSpace.exp (t • (((Fintype.card S : ℝ) * qMax) • B))) k := by
  set w := v₀ ᵥ* NormedSpace.exp (t • (((Fintype.card S : ℝ) * qMax) • B))
  have hw_nn : ∀ i : V, 0 ≤ w i := fun i ↦ by
    have hM_nn : (t • (((Fintype.card S : ℝ) * qMax) • B)).IsEntrywiseNonneg := fun a b ↦
      mul_nonneg ht (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hqMax) (hB a b))
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hv₀ m) (hM_nn.exp m i)
  refine (abs_exp_networkGenerator_mulVec_sub_le hB hqS hqMax hqP hv₀ hf ht
    (Function.update η k u) η).trans ?_
  rw [weightedHammingDist_apply, Finset.sum_eq_single k]
  · simp only [Function.update_self]
    split_ifs
    · rw [mul_zero]; exact hw_nn k
    · rw [mul_one]
  · intro i _ hik; simp [Function.update_of_ne hik]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

end DobrushinCoupling

/-! ### 3. Carré du Champ Semigroup Covariance Evolution Bound -/

section CarreDuChampCovariance

private lemma sum_vecMul_mul_eq_dotProduct_mulVec {Ω : Type*} [Fintype Ω]
    (ν : Ω → ℝ) (A : Matrix Ω Ω ℝ) (f : Ω → ℝ) :
    ∑ ξ : Ω, (ν ᵥ* A) ξ * f ξ = ∑ ξ : Ω, ν ξ * (A *ᵥ f) ξ := by
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma carre_du_champ_algebra {Ω : Type*} [Fintype Ω]
    (Q : Matrix Ω Ω ℝ) (hrow : ∀ ξ : Ω, ∑ ξ' : Ω, Q ξ ξ' = 0)
    (μ F G : Ω → ℝ) :
    -(∑ ξ' : Ω, (μ ᵥ* Q) ξ' * (F ξ' * G ξ')) +
      ∑ ξ : Ω, μ ξ * ((Q *ᵥ F) ξ * G ξ + F ξ * (Q *ᵥ G) ξ) =
      -(∑ ξ : Ω, μ ξ * ∑ ξ' : Ω, Q ξ ξ' * ((F ξ' - F ξ) * (G ξ' - G ξ))) := by
  have h1 : ∑ ξ' : Ω, (μ ᵥ* Q) ξ' * (F ξ' * G ξ') =
      ∑ ξ : Ω, μ ξ * ∑ ξ' : Ω, Q ξ ξ' * (F ξ' * G ξ') :=
    sum_vecMul_mul_eq_dotProduct_mulVec μ Q (fun ξ' ↦ F ξ' * G ξ')
  rw [h1]
  have hpt (ξ : Ω) :
      -(μ ξ * ∑ ξ' : Ω, Q ξ ξ' * (F ξ' * G ξ')) +
        μ ξ * ((Q *ᵥ F) ξ * G ξ + F ξ * (Q *ᵥ G) ξ) =
      -(μ ξ * ∑ ξ' : Ω, Q ξ ξ' * ((F ξ' - F ξ) * (G ξ' - G ξ))) := by
    have hz : ∑ ξ' : Ω, Q ξ ξ' * (F ξ * G ξ) = 0 := by
      rw [← Finset.sum_mul, hrow ξ, zero_mul]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    have hexpand : ∑ ξ' : Ω, Q ξ ξ' * ((F ξ' - F ξ) * (G ξ' - G ξ)) =
        (∑ ξ' : Ω, Q ξ ξ' * (F ξ' * G ξ')) -
          (∑ ξ' : Ω, Q ξ ξ' * F ξ' * G ξ) -
          F ξ * (∑ ξ' : Ω, Q ξ ξ' * G ξ') +
          ∑ ξ' : Ω, Q ξ ξ' * (F ξ * G ξ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ξ' _ ↦ by ring
    rw [hexpand, hz, add_zero]
    ring
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ξ _ ↦ hpt ξ

/-- **Carré du Champ covariance evolution bound** for `networkCTMCLaw`: for any initial
distribution `ν₀` (`IsProbDist ν₀`), observables `f g : (V → S) → ℝ` with coordinate
Lipschitz weights `vF vG : V → ℝ` (`vG i ≤ gMax`), and `t ≥ 0`, the difference between the
covariance of `(f, g)` under `networkCTMCLaw B qSelf qPair ν₀ t` and the covariance of
`((exp (t • Q) *ᵥ f), (exp (t • Q) *ᵥ g))` under `ν₀` is bounded in absolute value by
`t * (|S| * qMax * (1 + cIn)) * exp (t * (|S| * qMax * (cIn + cOut))) * gMax * ∑ i, vF i`. -/
theorem abs_cov_networkCTMCLaw_sub_init_le {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {qSelf : S → S → ℝ} {qPair : S → S → S → ℝ} {qMax cIn cOut : ℝ}
    (hqMax : 0 ≤ qMax) (hcIn : 0 ≤ cIn) (hcOut : 0 ≤ cOut)
    (hqS : ∀ s s', s ≠ s' → 0 ≤ qSelf s s' ∧ qSelf s s' ≤ qMax)
    (hqP : ∀ sTil s s', s ≠ s' → 0 ≤ qPair sTil s s' ∧ qPair sTil s s' ≤ qMax)
    (hB_in : ∀ i : V, ∑ j : V, B i j ≤ cIn)
    (hB_out : ∀ j : V, ∑ i : V, B i j ≤ cOut)
    {ν₀ : (V → S) → ℝ} (hν₀ : IsProbDist ν₀)
    {f g : (V → S) → ℝ} {vF vG : V → ℝ} {gMax : ℝ}
    (hvF : ∀ i : V, 0 ≤ vF i) (hvG : ∀ i : V, 0 ≤ vG i) (hgMax : 0 ≤ gMax)
    (hvG_le : ∀ i : V, vG i ≤ gMax)
    (hf : ∀ η ζ : V → S, |f η - f ζ| ≤ weightedHammingDist vF (η, ζ))
    (hg : ∀ η ζ : V → S, |g η - g ζ| ≤ weightedHammingDist vG (η, ζ))
    {t : ℝ} (ht : 0 ≤ t) :
    let Q := networkGenerator B qSelf qPair
    let νt := networkCTMCLaw B qSelf qPair ν₀ t
    let Ptf := NormedSpace.exp (t • Q) *ᵥ f
    let Ptg := NormedSpace.exp (t • Q) *ᵥ g
    |((∑ ξ : V → S, νt ξ * (f ξ * g ξ)) -
        (∑ ξ : V → S, νt ξ * f ξ) * (∑ ξ : V → S, νt ξ * g ξ)) -
      ((∑ ξ : V → S, ν₀ ξ * (Ptf ξ * Ptg ξ)) -
        (∑ ξ : V → S, ν₀ ξ * Ptf ξ) * (∑ ξ : V → S, ν₀ ξ * Ptg ξ))| ≤
      t * ((Fintype.card S : ℝ) * qMax * (1 + cIn)) *
        Real.exp (t * ((Fintype.card S : ℝ) * qMax * (cIn + cOut))) *
        gMax * (∑ i : V, vF i) := by
  intro Q νt Ptf Ptg
  have hQ_gen : Q.IsMarkovGenerator :=
    isMarkovGenerator_networkGenerator hB (fun s₁ s₂ hne ↦ (hqS s₁ s₂ hne).1)
      (fun u s₁ s₂ hne ↦ (hqP u s₁ s₂ hne).1)
  have hEf : ∑ ξ : V → S, νt ξ * f ξ = ∑ ξ : V → S, ν₀ ξ * Ptf ξ := by
    dsimp only [νt, Ptf, Q]
    rw [networkCTMCLaw_def]
    exact sum_vecMul_mul_eq_dotProduct_mulVec ν₀ _ f
  have hEg : ∑ ξ : V → S, νt ξ * g ξ = ∑ ξ : V → S, ν₀ ξ * Ptg ξ := by
    dsimp only [νt, Ptg, Q]
    rw [networkCTMCLaw_def]
    exact sum_vecMul_mul_eq_dotProduct_mulVec ν₀ _ g
  let φ : ℝ → ℝ := fun r ↦
    ∑ ξ : V → S, (ν₀ ᵥ* NormedSpace.exp ((t - r) • Q)) ξ *
      ((NormedSpace.exp (r • Q) *ᵥ f) ξ * (NormedSpace.exp (r • Q) *ᵥ g) ξ)
  have hφ0 : φ 0 = ∑ ξ : V → S, νt ξ * (f ξ * g ξ) := by
    simp [φ, νt, Q, networkCTMCLaw_def]
  have hφt : φ t = ∑ ξ : V → S, ν₀ ξ * (Ptf ξ * Ptg ξ) := by
    simp [φ, Ptf, Ptg]
  have hlhs_eq :
      ((∑ ξ : V → S, νt ξ * (f ξ * g ξ)) -
          (∑ ξ : V → S, νt ξ * f ξ) * (∑ ξ : V → S, νt ξ * g ξ)) -
        ((∑ ξ : V → S, ν₀ ξ * (Ptf ξ * Ptg ξ)) -
          (∑ ξ : V → S, ν₀ ξ * Ptf ξ) * (∑ ξ : V → S, ν₀ ξ * Ptg ξ)) =
      φ 0 - φ t := by
    rw [hEf, hEg, hφ0, hφt]
    ring
  rw [hlhs_eq, abs_sub_comm]
  set K : ℝ := ((Fintype.card S : ℝ) * qMax * (1 + cIn)) *
    Real.exp (t * ((Fintype.card S : ℝ) * qMax * (cIn + cOut))) *
    gMax * (∑ i : V, vF i)
  let φ' : ℝ → ℝ := fun r ↦
    -(∑ ξ : V → S, (ν₀ ᵥ* NormedSpace.exp ((t - r) • Q)) ξ *
      ∑ ξ' : V → S, Q ξ ξ' *
        (((NormedSpace.exp (r • Q) *ᵥ f) ξ' - (NormedSpace.exp (r • Q) *ᵥ f) ξ) *
          ((NormedSpace.exp (r • Q) *ᵥ g) ξ' - (NormedSpace.exp (r • Q) *ᵥ g) ξ)))
  have hderiv : ∀ r : ℝ, HasDerivAt φ (φ' r) r := fun r ↦ by
    have hd_nu : ∀ ξ : V → S,
        HasDerivAt (fun u ↦ (ν₀ ᵥ* NormedSpace.exp ((t - u) • Q)) ξ)
          (-(((ν₀ ᵥ* NormedSpace.exp ((t - r) • Q)) ᵥ* Q) ξ)) r := fun ξ ↦ by
      have hsub_d : HasDerivAt (fun u : ℝ ↦ t - u) (0 - 1 : ℝ) r :=
        (hasDerivAt_const r t).sub (hasDerivAt_id r)
      have hsum : HasDerivAt
          (fun u ↦ ∑ η : V → S, ν₀ η * NormedSpace.exp ((t - u) • Q) η ξ)
          (∑ η : V → S, ν₀ η * ((NormedSpace.exp ((t - r) • Q) * Q) η ξ * (0 - 1))) r :=
        HasDerivAt.fun_sum fun η (_ : η ∈ Finset.univ) ↦
          ((Matrix.hasDerivAt_exp_smul_const_apply Q (t - r) η ξ).comp r hsub_d).const_mul (ν₀ η)
      have hrhs : (∑ η : V → S, ν₀ η * ((NormedSpace.exp ((t - r) • Q) * Q) η ξ * (0 - 1))) =
          -(((ν₀ ᵥ* NormedSpace.exp ((t - r) • Q)) ᵥ* Q) ξ) := by
        have h01 : (0 - 1 : ℝ) = -1 := by norm_num
        rw [h01]
        simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
          mul_assoc, mul_neg, mul_one, Finset.sum_neg_distrib]
        congr 1
        rw [Finset.sum_comm]
      rw [hrhs] at hsum
      exact hsum
    have hd_mulVec : ∀ (h : (V → S) → ℝ) (ξ : V → S),
        HasDerivAt (fun u ↦ (NormedSpace.exp (u • Q) *ᵥ h) ξ)
          ((Q *ᵥ (NormedSpace.exp (r • Q) *ᵥ h)) ξ) r := fun h ξ ↦ by
      have hsum : HasDerivAt
          (fun u ↦ ∑ η : V → S, NormedSpace.exp (u • Q) ξ η * h η)
          (∑ η : V → S, (NormedSpace.exp (r • Q) * Q) ξ η * h η) r :=
        HasDerivAt.fun_sum fun η (_ : η ∈ Finset.univ) ↦
          (Matrix.hasDerivAt_exp_smul_const_apply Q r ξ η).mul_const (h η)
      have hrhs : (∑ η : V → S, (NormedSpace.exp (r • Q) * Q) ξ η * h η) =
          (Q *ᵥ (NormedSpace.exp (r • Q) *ᵥ h)) ξ := by
        rw [Matrix.exp_smul_mul_self Q r]
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
          mul_assoc]
        rw [Finset.sum_comm]
      rw [hrhs] at hsum
      exact hsum
    have hsum_all : HasDerivAt φ
        (∑ ξ : V → S,
          (-(((ν₀ ᵥ* NormedSpace.exp ((t - r) • Q)) ᵥ* Q) ξ) *
              ((NormedSpace.exp (r • Q) *ᵥ f) ξ * (NormedSpace.exp (r • Q) *ᵥ g) ξ) +
            (ν₀ ᵥ* NormedSpace.exp ((t - r) • Q)) ξ *
              ((Q *ᵥ (NormedSpace.exp (r • Q) *ᵥ f)) ξ * (NormedSpace.exp (r • Q) *ᵥ g) ξ +
                (NormedSpace.exp (r • Q) *ᵥ f) ξ *
                  (Q *ᵥ (NormedSpace.exp (r • Q) *ᵥ g)) ξ))) r :=
      HasDerivAt.fun_sum fun ξ (_ : ξ ∈ Finset.univ) ↦
        (hd_nu ξ).mul ((hd_mulVec f ξ).mul (hd_mulVec g ξ))
    have halg :
        (∑ ξ : V → S,
          (-(((ν₀ ᵥ* NormedSpace.exp ((t - r) • Q)) ᵥ* Q) ξ) *
              ((NormedSpace.exp (r • Q) *ᵥ f) ξ * (NormedSpace.exp (r • Q) *ᵥ g) ξ) +
            (ν₀ ᵥ* NormedSpace.exp ((t - r) • Q)) ξ *
              ((Q *ᵥ (NormedSpace.exp (r • Q) *ᵥ f)) ξ * (NormedSpace.exp (r • Q) *ᵥ g) ξ +
                (NormedSpace.exp (r • Q) *ᵥ f) ξ *
                  (Q *ᵥ (NormedSpace.exp (r • Q) *ᵥ g)) ξ))) = φ' r := by
      simp only [neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      exact carre_du_champ_algebra Q hQ_gen.row_sum _ _ _
    rw [halg] at hsum_all
    exact hsum_all
  have hbd : ∀ r ∈ Set.Icc 0 t, |φ' r| ≤ K := by
    intro r hr
    set μ := ν₀ ᵥ* NormedSpace.exp ((t - r) • Q)
    set Fr := NormedSpace.exp (r • Q) *ᵥ f
    set Gr := NormedSpace.exp (r • Q) *ᵥ g
    set M : Matrix V V ℝ := ((Fintype.card S : ℝ) * qMax) • B
    have hM_nn : M.IsEntrywiseNonneg := fun i j ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hqMax) (hB i j)
    have hμ_prob : IsProbDist μ :=
      Matrix.isProbDist_vecMul_exp_smul hQ_gen (sub_nonneg.mpr hr.2) hν₀
    set uF := vF ᵥ* NormedSpace.exp (r • M)
    set uG := vG ᵥ* NormedSpace.exp (r • M)
    have huF_nn : ∀ k : V, 0 ≤ uF k := fun k ↦
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hvF i) ((hM_nn.smul hr.1).exp i k)
    have huG_nn : ∀ k : V, 0 ≤ uG k := fun k ↦
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hvG i) ((hM_nn.smul hr.1).exp i k)
    have hrow_M : ∀ i : V, ∑ k : V, M i k ≤ (Fintype.card S : ℝ) * qMax * cIn := fun i ↦ by
      simp only [M, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hB_in i) (mul_nonneg (Nat.cast_nonneg _) hqMax)
    have hcol_M : ∀ j : V, ∑ i : V, M i j ≤ (Fintype.card S : ℝ) * qMax * cOut := fun j ↦ by
      simp only [M, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hB_out j) (mul_nonneg (Nat.cast_nonneg _) hqMax)
    have hdot_uFuG : ∑ k : V, uF k * uG k ≤
        Real.exp (t * ((Fintype.card S : ℝ) * qMax * (cIn + cOut))) *
          gMax * ∑ i : V, vF i := by
      have h1 := sum_vecMul_exp_smul_mul_le hM_nn hrow_M hcol_M hvF hgMax hvG_le hr.1
      have hexp_le : Real.exp (r * ((Fintype.card S : ℝ) * qMax * cIn +
          (Fintype.card S : ℝ) * qMax * cOut)) ≤
          Real.exp (t * ((Fintype.card S : ℝ) * qMax * (cIn + cOut))) := by
        refine Real.exp_le_exp.mpr ?_
        have hnn : 0 ≤ (Fintype.card S : ℝ) * qMax * (cIn + cOut) := by positivity
        calc r * ((Fintype.card S : ℝ) * qMax * cIn + (Fintype.card S : ℝ) * qMax * cOut)
            = r * ((Fintype.card S : ℝ) * qMax * (cIn + cOut)) := by ring
          _ ≤ t * ((Fintype.card S : ℝ) * qMax * (cIn + cOut)) :=
              mul_le_mul_of_nonneg_right hr.2 hnn
      exact h1.trans (by
        have hfac : 0 ≤ gMax * ∑ i : V, vF i :=
          mul_nonneg hgMax (Finset.sum_nonneg fun i _ ↦ hvF i)
        have hm := mul_le_mul_of_nonneg_right hexp_le hfac
        linarith)
    have hinner_bd : ∀ ξ : V → S,
        |∑ ξ' : V → S, Q ξ ξ' * ((Fr ξ' - Fr ξ) * (Gr ξ' - Gr ξ))| ≤ K := fun ξ ↦ by
      rw [sum_networkGenerator_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hk_bd : ∀ k : V,
          |∑ s' : S, networkNodeRate B qSelf qPair ξ k (ξ k) s' *
              ((Fr (Function.update ξ k s') - Fr ξ) * (Gr (Function.update ξ k s') - Gr ξ))| ≤
          ((Fintype.card S : ℝ) * qMax * (1 + cIn)) * (uF k * uG k) := fun k ↦ by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hs_bd : ∀ s' : S,
            |networkNodeRate B qSelf qPair ξ k (ξ k) s' *
                ((Fr (Function.update ξ k s') - Fr ξ) * (Gr (Function.update ξ k s') - Gr ξ))| ≤
            (qMax * (1 + cIn)) * (uF k * uG k) := fun s' ↦ by
          by_cases hs : s' = ξ k
          · subst hs
            simp only [Function.update_eq_self, sub_self, mul_zero, abs_zero]
            exact mul_nonneg (mul_nonneg hqMax (by linarith))
              (mul_nonneg (huF_nn k) (huG_nn k))
          · have hrate_nn : 0 ≤ networkNodeRate B qSelf qPair ξ k (ξ k) s' :=
              (isMarkovGenerator_networkNodeRate hB
                (fun s₁ s₂ hne ↦ (hqS s₁ s₂ hne).1)
                (fun u s₁ s₂ hne ↦ (hqP u s₁ s₂ hne).1) ξ k).offDiag (Ne.symm hs)
            have hrate_le : networkNodeRate B qSelf qPair ξ k (ξ k) s' ≤ qMax * (1 + cIn) := by
              rw [networkNodeRate_apply, diagZeroSelfRate_of_ne qSelf (Ne.symm hs)]
              have h1 : qSelf (ξ k) s' ≤ qMax := (hqS (ξ k) s' (Ne.symm hs)).2
              have h2 : ∑ j : V, B k j * diagZeroPairRate qPair (ξ j) (ξ k) s' ≤ cIn * qMax := by
                calc ∑ j : V, B k j * diagZeroPairRate qPair (ξ j) (ξ k) s'
                    ≤ ∑ j : V, B k j * qMax := Finset.sum_le_sum fun j _ ↦ by
                      rw [diagZeroPairRate_of_ne qPair (ξ j) (Ne.symm hs)]
                      exact mul_le_mul_of_nonneg_left (hqP (ξ j) (ξ k) s' (Ne.symm hs)).2 (hB k j)
                  _ = (∑ j : V, B k j) * qMax := (Finset.sum_mul ..).symm
                  _ ≤ cIn * qMax := mul_le_mul_of_nonneg_right (hB_in k) hqMax
              linarith
            have hdF : |Fr (Function.update ξ k s') - Fr ξ| ≤ uF k :=
              abs_exp_networkGenerator_mulVec_update_sub_le hB
                (fun s₁ s₂ hne ↦ (hqS s₁ s₂ hne).1) hqMax hqP hvF hf hr.1 ξ k s'
            have hdG : |Gr (Function.update ξ k s') - Gr ξ| ≤ uG k :=
              abs_exp_networkGenerator_mulVec_update_sub_le hB
                (fun s₁ s₂ hne ↦ (hqS s₁ s₂ hne).1) hqMax hqP hvG hg hr.1 ξ k s'
            rw [abs_mul, abs_mul, abs_of_nonneg hrate_nn]
            exact mul_le_mul hrate_le
              (mul_le_mul hdF hdG (abs_nonneg _) (huF_nn k))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
        calc ∑ s' : S, |networkNodeRate B qSelf qPair ξ k (ξ k) s' *
                ((Fr (Function.update ξ k s') - Fr ξ) * (Gr (Function.update ξ k s') - Gr ξ))|
            ≤ ∑ _s' : S, (qMax * (1 + cIn)) * (uF k * uG k) :=
              Finset.sum_le_sum fun s' _ ↦ hs_bd s'
          _ = ((Fintype.card S : ℝ) * qMax * (1 + cIn)) * (uF k * uG k) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      calc ∑ k : V, |∑ s' : S, networkNodeRate B qSelf qPair ξ k (ξ k) s' *
              ((Fr (Function.update ξ k s') - Fr ξ) * (Gr (Function.update ξ k s') - Gr ξ))|
          ≤ ∑ k : V, ((Fintype.card S : ℝ) * qMax * (1 + cIn)) * (uF k * uG k) :=
            Finset.sum_le_sum fun k _ ↦ hk_bd k
        _ = ((Fintype.card S : ℝ) * qMax * (1 + cIn)) * ∑ k : V, uF k * uG k :=
            (Finset.mul_sum ..).symm
        _ ≤ K := by
            dsimp only [K]
            have hfac_nn : 0 ≤ (Fintype.card S : ℝ) * qMax * (1 + cIn) := by positivity
            linarith [mul_le_mul_of_nonneg_left hdot_uFuG hfac_nn]
    dsimp only [φ']
    rw [abs_neg]
    calc |∑ ξ : V → S, μ ξ * ∑ ξ' : V → S, Q ξ ξ' * ((Fr ξ' - Fr ξ) * (Gr ξ' - Gr ξ))|
        ≤ ∑ ξ : V → S, |μ ξ * ∑ ξ' : V → S, Q ξ ξ' * ((Fr ξ' - Fr ξ) * (Gr ξ' - Gr ξ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ξ : V → S, μ ξ * |∑ ξ' : V → S, Q ξ ξ' * ((Fr ξ' - Fr ξ) * (Gr ξ' - Gr ξ))| :=
          Finset.sum_congr rfl fun ξ _ ↦ by rw [abs_mul, abs_of_nonneg (hμ_prob.nonneg ξ)]
      _ ≤ ∑ ξ : V → S, μ ξ * K :=
          Finset.sum_le_sum fun ξ _ ↦ mul_le_mul_of_nonneg_left (hinner_bd ξ) (hμ_prob.nonneg ξ)
      _ = K := by rw [← Finset.sum_mul, hμ_prob.sum_eq_one, one_mul]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := φ') (s := Set.Icc 0 t) (C := K)
    (fun r _ ↦ (hderiv r).hasDerivWithinAt)
    (fun r hr ↦ by simpa only [Real.norm_eq_abs] using hbd r hr)
    (convex_Icc 0 t) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hmvt
  exact hmvt.trans_eq (by dsimp [K]; ring)

end CarreDuChampCovariance

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Zero-interaction locality witness**: when `B = 0`, updating site `1` in `Fin 2 → Bool` has
zero influence on the site-`0` indicator under `NormedSpace.exp (t • networkGenerator 0 qSelf 0)`
for all `t ≥ 0`. -/
theorem exp_networkGenerator_zero_interaction_update_witness (qSelf : Bool → Bool → ℝ)
    (hqS : ∀ s s', s ≠ s' → 0 ≤ qSelf s s') {t : ℝ} (ht : 0 ≤ t) (η : Fin 2 → Bool) (u : Bool) :
    |(NormedSpace.exp (t • networkGenerator (0 : Matrix (Fin 2) (Fin 2) ℝ) qSelf 0) *ᵥ
        siteStateIndicator (0 : Fin 2) true) (Function.update η 1 u) -
      (NormedSpace.exp (t • networkGenerator (0 : Matrix (Fin 2) (Fin 2) ℝ) qSelf 0) *ᵥ
        siteStateIndicator (0 : Fin 2) true) η| = 0 := by
  let v₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hv₀ : ∀ i : Fin 2, 0 ≤ v₀ i := fun i ↦ by dsimp [v₀]; split_ifs <;> norm_num
  have hf : ∀ η₁ η₂ : Fin 2 → Bool,
      |siteStateIndicator (0 : Fin 2) true η₁ - siteStateIndicator (0 : Fin 2) true η₂| ≤
        weightedHammingDist v₀ (η₁, η₂) := fun η₁ η₂ ↦ by
    rw [weightedHammingDist_apply, Fin.sum_univ_two]
    simp only [v₀, siteStateIndicator_apply]
    by_cases h0 : η₁ 0 = η₂ 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, one_mul]
      by_cases h1 : η₁ 0 = true <;> by_cases h2 : η₂ 0 = true <;> simp [h1, h2]
  have hle := abs_exp_networkGenerator_mulVec_update_sub_le (B := (0 : Matrix (Fin 2) (Fin 2) ℝ))
    (fun _ _ ↦ le_rfl) hqS (qMax := 0) le_rfl (fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩) hv₀ hf ht η 1 u
  have hrhs : (v₀ ᵥ* NormedSpace.exp (t • (((Fintype.card Bool : ℝ) * 0) •
      (0 : Matrix (Fin 2) (Fin 2) ℝ)))) 1 = 0 := by
    simp [v₀, Matrix.vecMul, dotProduct]
  rw [hrhs] at hle
  exact le_antisymm hle (abs_nonneg _)

/-- **Sharpness witness at zero rates**: when `qSelf = 0` and `qPair = 0`, the covariance of any
two observables under `networkCTMCLaw` started from a point mass at `s₀` vanishes identically for
all `t : ℝ`. -/
theorem cov_networkCTMCLaw_dirac_zero_rates_eq_zero {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] (B : Matrix V V ℝ) (s₀ : V → S) (f g : (V → S) → ℝ) (t : ℝ) :
    let ν₀ : (V → S) → ℝ := fun ξ ↦ if ξ = s₀ then 1 else 0
    let νt := networkCTMCLaw B 0 0 ν₀ t
    (∑ ξ : V → S, νt ξ * (f ξ * g ξ)) -
      (∑ ξ : V → S, νt ξ * f ξ) * (∑ ξ : V → S, νt ξ * g ξ) = 0 := by
  intro ν₀ νt
  have hgen0 : networkGenerator B (0 : S → S → ℝ) 0 = 0 := by
    ext ξ ξ'
    simp [networkGenerator_def, diagZeroSelfRate_def, diagZeroPairRate_def]
  have hνt : νt = ν₀ := by simp [νt, networkCTMCLaw_def, hgen0]
  simp [hνt, ν₀]

end Witnesses

end ProbabilityTheory
