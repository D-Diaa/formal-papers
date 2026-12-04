module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.AlmostDiagonal
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Annulus
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Ball
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.ChangeOfVariables
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Delta
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.FourierMultiplier
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LineDeriv
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Little
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Multiplication
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Norming
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Product

/-!
# Bony Paraproducts, Resonant Thresholds, and Paracontrolled Commutators

This module formalizes the dyadic shell calculus of Bony paraproducts, near-diagonal resonant
pairings, Young's sharp $\alpha + \beta > 0$ convergence threshold versus $\alpha + \beta \le 0$
divergence, and the Gubinelli–Imkeller–Perkowski paracontrolled commutator reduction on real
Banach spaces and Banach algebras, bridged to Littlewood–Paley blocks in `TauCeti.BesovSpace`.

## Main declarations

* `ProbabilityTheory.HasDyadicRegularityWith`, `ProbabilityTheory.MemDyadicBesov`,
  `ProbabilityTheory.dyadicBesovSeminorm`, `ProbabilityTheory.dyadicBesovSubmodule`,
  `ProbabilityTheory.hasDyadicRegularityWith_besovSpace_block`: dyadic Besov–Hölder–Zygmund shell
  bounds, seminorms, submodules, and the `TauCeti.BesovSpace.block` bridge.
* `ProbabilityTheory.dyadicLowSum`, `ProbabilityTheory.dyadicParaproduct`,
  `ProbabilityTheory.resonantWindow`, `ProbabilityTheory.dyadicResonantShell`,
  `ProbabilityTheory.dyadicResonantPairing`: low-frequency sums, Bony paraproducts, and
  near-diagonal $|j - k| \le 1$ resonant shells and pairings.
* `ProbabilityTheory.bony_sum_range_eq`,
  `ProbabilityTheory.hasDyadicRegularityWith_dyadicParaproduct_of_pos`,
  `ProbabilityTheory.hasDyadicRegularityWith_dyadicParaproduct_of_neg`,
  `ProbabilityTheory.norm_dyadicParaproduct_of_zero_le`,
  `ProbabilityTheory.memDyadicBesov_dyadicParaproduct_of_zero`: finite-cutoff Bony decomposition
  and paraproduct regularity across $\alpha > 0$, $\alpha < 0$, and $\alpha = 0$.
* `ProbabilityTheory.norm_dyadicResonantShell_le`, `ProbabilityTheory.summable_dyadicResonantShell`,
  `ProbabilityTheory.norm_dyadicResonantPairing_le`,
  `ProbabilityTheory.norm_tsum_from_dyadicResonantShell_le`,
  `ProbabilityTheory.exists_not_summable_dyadicResonantShell_of_nonpos`: sharp $\alpha + \beta > 0$
  resonant convergence, integrated and tail bounds, and $\alpha + \beta \le 0$ divergence.
* `ProbabilityTheory.dyadicSum`, `ProbabilityTheory.paraproductCommutatorShell`,
  `ProbabilityTheory.paraproductCommutator`, `ProbabilityTheory.paraproductCommutatorShell_eq`,
  `ProbabilityTheory.norm_paraproductCommutatorShell_le`,
  `ProbabilityTheory.summable_paraproductCommutatorShell`,
  `ProbabilityTheory.sum_resonantShell_paracontrolled_sub_eq`,
  `ProbabilityTheory.tendsto_sum_resonantShell_paracontrolled_sub`: Gubinelli–Imkeller–Perkowski
  dyadic commutator gain and paracontrolled resonant renormalization on Banach algebras.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Private geometric and dyadic power helpers -/

private lemma two_rpow_neg_mul_eq_pow (α : ℝ) (j : ℕ) :
    (2 : ℝ) ^ (-(j : ℝ) * α) = ((2 : ℝ) ^ (-α)) ^ j := by
  rw [← Real.rpow_mul_natCast zero_le_two]; congr 1; ring

private lemma two_rpow_mul_two_rpow_neg (α : ℝ) (j : ℕ) :
    (2 : ℝ) ^ ((j : ℝ) * α) * (2 : ℝ) ^ (-(j : ℝ) * α) = 1 := by
  rw [← Real.rpow_add two_pos, show (j : ℝ) * α + -(j : ℝ) * α = 0 by ring, Real.rpow_zero]

private lemma sum_two_rpow_neg_le_of_pos {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 : ℝ) ^ (-(i : ℝ) * α) ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ := by
  have hr₀ : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
  have hr₁ : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα)
  simp_rw [two_rpow_neg_mul_eq_pow]
  rw [geom_sum_eq hr₁.ne, div_eq_mul_inv]
  have hneg : (((2 : ℝ) ^ (-α)) ^ n - 1) * ((2 : ℝ) ^ (-α) - 1)⁻¹ =
      (1 - ((2 : ℝ) ^ (-α)) ^ n) * (1 - (2 : ℝ) ^ (-α))⁻¹ := by
    rw [← neg_sub 1 (((2 : ℝ) ^ (-α)) ^ n), ← neg_sub (1 : ℝ) ((2 : ℝ) ^ (-α)), inv_neg,
      neg_mul_neg]
  rw [hneg]
  exact (mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hr₀ n])
    (inv_nonneg.2 (sub_pos.2 hr₁).le)).trans_eq (one_mul _)

private lemma sum_two_rpow_neg_le_of_neg {α : ℝ} (hα : α < 0) (j : ℕ) :
    ∑ i ∈ Finset.range (j - 1), (2 : ℝ) ^ (-(i : ℝ) * α) ≤
      (2 : ℝ) ^ α / (1 - (2 : ℝ) ^ α) * (2 : ℝ) ^ (-(j : ℝ) * α) := by
  have h1 : 0 < 1 - (2 : ℝ) ^ α := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hα)
  by_cases hj : 1 ≤ j
  · have hr₁ : 1 < (2 : ℝ) ^ (-α) := Real.one_lt_rpow one_lt_two (neg_pos.2 hα)
    have hden_pos : 0 < (2 : ℝ) ^ (-α) - 1 := sub_pos.2 hr₁
    have hlhs : ∑ i ∈ Finset.range (j - 1), (2 : ℝ) ^ (-(i : ℝ) * α) =
        (((2 : ℝ) ^ (-α)) ^ (j - 1) - 1) / ((2 : ℝ) ^ (-α) - 1) := by
      simp_rw [two_rpow_neg_mul_eq_pow]; exact geom_sum_eq hr₁.ne' (j - 1)
    have hpow : ((2 : ℝ) ^ (-α)) ^ (j - 1) = (2 : ℝ) ^ α * (2 : ℝ) ^ (-(j : ℝ) * α) := by
      rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos]
      congr 1; rw [Nat.cast_sub hj, Nat.cast_one]; ring
    have hmul : (2 : ℝ) ^ (2 * α) * ((2 : ℝ) ^ (-α) - 1) = (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ α) := by
      rw [mul_sub, mul_one, ← Real.rpow_add two_pos, mul_sub, mul_one, ← Real.rpow_add two_pos]
      rw [show 2 * α + -α = α by ring, show α + α = 2 * α by ring]
    have h2α_le : (2 : ℝ) ^ (2 * α) ≤ (2 : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hquot :
        (2 : ℝ) ^ (2 * α) * ((2 : ℝ) ^ (-α) - 1) / (1 - (2 : ℝ) ^ α) = (2 : ℝ) ^ α := by
      rw [hmul, mul_div_cancel_right₀ _ h1.ne']
    rw [hlhs]
    calc
      (((2 : ℝ) ^ (-α)) ^ (j - 1) - 1) / ((2 : ℝ) ^ (-α) - 1)
        ≤ ((2 : ℝ) ^ (-α)) ^ (j - 1) / ((2 : ℝ) ^ (-α) - 1) := by gcongr; linarith
      _ = (2 : ℝ) ^ (2 * α) / (1 - (2 : ℝ) ^ α) * (2 : ℝ) ^ (-(j : ℝ) * α) := by
          rw [div_eq_iff hden_pos.ne', hpow]
          nth_rw 1 [← hquot]
          ring
      _ ≤ (2 : ℝ) ^ α / (1 - (2 : ℝ) ^ α) * (2 : ℝ) ^ (-(j : ℝ) * α) := by gcongr
  · obtain rfl : j = 0 := by omega
    simp only [Nat.zero_sub, Finset.range_zero, Finset.sum_empty]; positivity

private lemma exists_nat_sub_mul_two_rpow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ((j - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * ε) ≤ C := by
  have hb : 0 < Real.log 2 * ε := mul_pos (Real.log_pos one_lt_two) hε
  have h1 := ((isLittleO_rpow_exp_pos_mul_atTop (1 : ℝ) hb).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun j : ℕ ↦ (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * ε)) atTop (𝓝 0) :=
    h1.congr fun j ↦ by
      dsimp
      rw [Real.rpow_one, Real.rpow_def_of_pos two_pos, div_eq_mul_inv, ← Real.exp_neg]
      congr 2; ring
  have hlim :
      Tendsto (fun j : ℕ ↦ ((j - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * ε)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity)
      (fun j ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) (by positivity)) h0
  obtain ⟨C, hC⟩ := hlim.bddAbove_range
  exact ⟨max C 0, le_max_right C 0, fun j ↦ (hC ⟨j, rfl⟩).trans (le_max_left C 0)⟩

/-! ### Weighted dyadic shell spaces and `TauCeti.BesovSpace` bridge -/

section DyadicBesov

variable {E₁ : Type*} [SeminormedAddCommGroup E₁]

/-- A sequence of dyadic shells `u : ℕ → E₁` has **dyadic regularity `α` with constant `M`** when
`‖u j‖ ≤ M * 2 ^ (-j * α)` for every shell index `j : ℕ`. -/
def HasDyadicRegularityWith (α M : ℝ) (u : ℕ → E₁) : Prop :=
  ∀ j : ℕ, ‖u j‖ ≤ M * (2 : ℝ) ^ (-(j : ℝ) * α)

/-- Definitional unfolding of `HasDyadicRegularityWith`. -/
theorem hasDyadicRegularityWith_def (α M : ℝ) (u : ℕ → E₁) :
    HasDyadicRegularityWith α M u = ∀ j : ℕ, ‖u j‖ ≤ M * (2 : ℝ) ^ (-(j : ℝ) * α) := rfl

/-- Characterization of `HasDyadicRegularityWith` by shell-wise $2^{-j \alpha}$ decay. -/
@[simp, grind =]
theorem hasDyadicRegularityWith_iff {α M : ℝ} {u : ℕ → E₁} :
    HasDyadicRegularityWith α M u ↔ ∀ j : ℕ, ‖u j‖ ≤ M * (2 : ℝ) ^ (-(j : ℝ) * α) := Iff.rfl

/-- Equivalent weighted-block form: `2 ^ (j * α) * ‖u j‖ ≤ M` for all `j : ℕ`. -/
theorem hasDyadicRegularityWith_iff_rpow_mul_norm_le {α M : ℝ} {u : ℕ → E₁} :
    HasDyadicRegularityWith α M u ↔ ∀ j : ℕ, (2 : ℝ) ^ ((j : ℝ) * α) * ‖u j‖ ≤ M := by
  refine forall_congr' fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_left hj (by positivity)).trans_eq <| by
      rw [mul_left_comm, two_rpow_mul_two_rpow_neg, mul_one]
  · refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hj (by positivity))
    rw [mul_comm ((2 : ℝ) ^ ((j : ℝ) * α)) ‖u j‖, mul_assoc, two_rpow_mul_two_rpow_neg, mul_one]

/-- Any dyadic regularity constant `M` for `HasDyadicRegularityWith α M u` is nonnegative. -/
theorem HasDyadicRegularityWith.nonneg {α M : ℝ} {u : ℕ → E₁}
    (hu : HasDyadicRegularityWith α M u) : 0 ≤ M :=
  (norm_nonneg (u 0)).trans (by simpa using hu 0)

/-- Monotonicity of `HasDyadicRegularityWith` in the constant `M ≤ M'`. -/
theorem HasDyadicRegularityWith.mono_const {α M M' : ℝ} {u : ℕ → E₁}
    (hu : HasDyadicRegularityWith α M u) (hM : M ≤ M') : HasDyadicRegularityWith α M' u :=
  fun j ↦ (hu j).trans (mul_le_mul_of_nonneg_right hM (by positivity))

/-- Antitonicity of `HasDyadicRegularityWith` in the regularity exponent `α' ≤ α`. -/
theorem HasDyadicRegularityWith.mono_exponent {α α' M : ℝ} {u : ℕ → E₁}
    (hu : HasDyadicRegularityWith α M u) (hα : α' ≤ α) : HasDyadicRegularityWith α' M u :=
  fun j ↦ (hu j).trans <| mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) j]))
    hu.nonneg

/-- The zero shell sequence satisfies `HasDyadicRegularityWith α M 0` for every `0 ≤ M`. -/
theorem HasDyadicRegularityWith.zero (α : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    HasDyadicRegularityWith α M (0 : ℕ → E₁) :=
  fun _ ↦ by simpa using mul_nonneg hM (by positivity)

/-- The zero shell sequence satisfies `HasDyadicRegularityWith α 0 0`. -/
theorem hasDyadicRegularityWith_zero_const (α : ℝ) :
    HasDyadicRegularityWith α 0 (0 : ℕ → E₁) := HasDyadicRegularityWith.zero α le_rfl

/-- Subadditivity of `HasDyadicRegularityWith` under addition of dyadic shell sequences. -/
theorem HasDyadicRegularityWith.add {α M₁ M₂ : ℝ} {u v : ℕ → E₁}
    (hu : HasDyadicRegularityWith α M₁ u) (hv : HasDyadicRegularityWith α M₂ v) :
    HasDyadicRegularityWith α (M₁ + M₂) (u + v) := fun j ↦
  (norm_add_le (u j) (v j)).trans <| (add_le_add (hu j) (hv j)).trans_eq (by ring)

/-- Invariance of `HasDyadicRegularityWith` under negation of a dyadic shell sequence. -/
theorem HasDyadicRegularityWith.neg {α M : ℝ} {u : ℕ → E₁}
    (hu : HasDyadicRegularityWith α M u) : HasDyadicRegularityWith α M (-u) :=
  fun j ↦ by simpa using hu j

/-- Closure of `HasDyadicRegularityWith` under subtraction of dyadic shell sequences. -/
theorem HasDyadicRegularityWith.sub {α M₁ M₂ : ℝ} {u v : ℕ → E₁}
    (hu : HasDyadicRegularityWith α M₁ u) (hv : HasDyadicRegularityWith α M₂ v) :
    HasDyadicRegularityWith α (M₁ + M₂) (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

/-- Closure of `HasDyadicRegularityWith` under scalar multiplication over a seminormed ring. -/
theorem HasDyadicRegularityWith.smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E₁]
    [NormSMulClass 𝕜 E₁] {α M : ℝ} {u : ℕ → E₁} (c : 𝕜)
    (hu : HasDyadicRegularityWith α M u) : HasDyadicRegularityWith α (‖c‖ * M) (c • u) :=
  fun j ↦ (norm_smul c (u j)).le.trans <|
    (mul_le_mul_of_nonneg_left (hu j) (norm_nonneg c)).trans_eq (by ring)

/-- Membership in the **weighted dyadic Besov–Hölder–Zygmund shell space** `ℬ^α(E₁)`: there exists
`M ≥ 0` such that `‖u j‖ ≤ M * 2 ^ (-j * α)` for all `j : ℕ`. -/
def MemDyadicBesov (α : ℝ) (u : ℕ → E₁) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ HasDyadicRegularityWith α M u

/-- Definitional unfolding of `MemDyadicBesov`. -/
theorem memDyadicBesov_def (α : ℝ) (u : ℕ → E₁) :
    MemDyadicBesov α u = ∃ M : ℝ, 0 ≤ M ∧ HasDyadicRegularityWith α M u := rfl

/-- Characterization of `MemDyadicBesov` by existence of a nonnegative regularity constant. -/
@[simp, grind =]
theorem memDyadicBesov_iff {α : ℝ} {u : ℕ → E₁} :
    MemDyadicBesov α u ↔ ∃ M : ℝ, 0 ≤ M ∧ HasDyadicRegularityWith α M u := Iff.rfl

/-- Any sequence satisfying `HasDyadicRegularityWith α M u` belongs to `MemDyadicBesov α`. -/
theorem HasDyadicRegularityWith.memDyadicBesov {α M : ℝ} {u : ℕ → E₁}
    (hu : HasDyadicRegularityWith α M u) : MemDyadicBesov α u := ⟨M, hu.nonneg, hu⟩

/-- The zero shell sequence belongs to `MemDyadicBesov α`. -/
theorem MemDyadicBesov.zero (α : ℝ) : MemDyadicBesov α (0 : ℕ → E₁) :=
  ⟨0, le_rfl, hasDyadicRegularityWith_zero_const α⟩

/-- Closure of `MemDyadicBesov α` under addition of dyadic shell sequences. -/
theorem MemDyadicBesov.add {α : ℝ} {u v : ℕ → E₁}
    (hu : MemDyadicBesov α u) (hv : MemDyadicBesov α v) : MemDyadicBesov α (u + v) := by
  rcases hu with ⟨M₁, hM₁, hu⟩; rcases hv with ⟨M₂, hM₂, hv⟩
  exact ⟨M₁ + M₂, add_nonneg hM₁ hM₂, hu.add hv⟩

/-- Closure of `MemDyadicBesov α` under negation of a dyadic shell sequence. -/
theorem MemDyadicBesov.neg {α : ℝ} {u : ℕ → E₁} (hu : MemDyadicBesov α u) :
    MemDyadicBesov α (-u) := by rcases hu with ⟨M, hM, hu⟩; exact ⟨M, hM, hu.neg⟩

/-- Closure of `MemDyadicBesov α` under subtraction of dyadic shell sequences. -/
theorem MemDyadicBesov.sub {α : ℝ} {u v : ℕ → E₁}
    (hu : MemDyadicBesov α u) (hv : MemDyadicBesov α v) : MemDyadicBesov α (u - v) := by
  rcases hu with ⟨M₁, hM₁, hu⟩; rcases hv with ⟨M₂, hM₂, hv⟩
  exact ⟨M₁ + M₂, add_nonneg hM₁ hM₂, hu.sub hv⟩

/-- Closure of `MemDyadicBesov α` under scalar multiplication over a seminormed ring. -/
theorem MemDyadicBesov.smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E₁]
    [NormSMulClass 𝕜 E₁] {α : ℝ} {u : ℕ → E₁} (c : 𝕜) (hu : MemDyadicBesov α u) :
    MemDyadicBesov α (c • u) := by
  rcases hu with ⟨M, hM, hu⟩; exact ⟨‖c‖ * M, mul_nonneg (norm_nonneg c) hM, hu.smul c⟩

/-- Embedding of dyadic Besov shell spaces `MemDyadicBesov α → MemDyadicBesov α'` (`α' ≤ α`). -/
theorem MemDyadicBesov.mono {α α' : ℝ} {u : ℕ → E₁}
    (hu : MemDyadicBesov α u) (hα : α' ≤ α) : MemDyadicBesov α' u := by
  rcases hu with ⟨M, hM, hu⟩; exact ⟨M, hM, hu.mono_exponent hα⟩

variable (E₁) in
/-- The `𝕜`-submodule of dyadic shell sequences in `ℕ → E₁` having dyadic Besov regularity `α`. -/
def dyadicBesovSubmodule (𝕜 : Type*) [SeminormedRing 𝕜] [Module 𝕜 E₁]
    [NormSMulClass 𝕜 E₁] (α : ℝ) : Submodule 𝕜 (ℕ → E₁) where
  carrier := {u | MemDyadicBesov α u}
  zero_mem' := MemDyadicBesov.zero α
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.smul c

/-- Membership in `dyadicBesovSubmodule` is equivalent to `MemDyadicBesov`. -/
@[simp, grind =]
theorem mem_dyadicBesovSubmodule_iff {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E₁]
    [NormSMulClass 𝕜 E₁] {α : ℝ} {u : ℕ → E₁} :
    u ∈ dyadicBesovSubmodule E₁ 𝕜 α ↔ MemDyadicBesov α u := Iff.rfl

/-- The **dyadic `α`-seminorm** `‖u‖_{ℬ^α} = ⨆ j : ℕ, 2 ^ (j * α) * ‖u j‖` on dyadic shell
sequences `u : ℕ → E₁`. -/
noncomputable def dyadicBesovSeminorm (α : ℝ) (u : ℕ → E₁) : ℝ :=
  ⨆ j : ℕ, (2 : ℝ) ^ ((j : ℝ) * α) * ‖u j‖

/-- Definitional unfolding of `dyadicBesovSeminorm`. -/
theorem dyadicBesovSeminorm_def (α : ℝ) (u : ℕ → E₁) :
    dyadicBesovSeminorm α u = ⨆ j : ℕ, (2 : ℝ) ^ ((j : ℝ) * α) * ‖u j‖ := rfl

/-- Nonnegativity of `dyadicBesovSeminorm α u`. -/
theorem dyadicBesovSeminorm_nonneg (α : ℝ) (u : ℕ → E₁) : 0 ≤ dyadicBesovSeminorm α u :=
  Real.iSup_nonneg fun j ↦ mul_nonneg (by positivity) (norm_nonneg (u j))

/-- The dyadic Besov seminorm of the zero shell sequence vanishes. -/
@[simp, grind =]
theorem dyadicBesovSeminorm_zero (α : ℝ) : dyadicBesovSeminorm α (0 : ℕ → E₁) = 0 := by
  simp [dyadicBesovSeminorm]

/-- Boundedness above of `{2 ^ (j * α) * ‖u j‖ | j : ℕ}` for `u` in `MemDyadicBesov α`. -/
theorem MemDyadicBesov.bddAbove_range_rpow_mul_norm {α : ℝ} {u : ℕ → E₁}
    (hu : MemDyadicBesov α u) :
    BddAbove (Set.range fun j : ℕ ↦ (2 : ℝ) ^ ((j : ℝ) * α) * ‖u j‖) := by
  rcases hu with ⟨M, _, hM⟩
  exact ⟨M, by rintro _ ⟨j, rfl⟩; exact (hasDyadicRegularityWith_iff_rpow_mul_norm_le.1 hM) j⟩

/-- Every `u` in `ℬ^α(E₁)` satisfies `HasDyadicRegularityWith` with optimal constant
`dyadicBesovSeminorm α u`. -/
theorem hasDyadicRegularityWith_dyadicBesovSeminorm {α : ℝ} {u : ℕ → E₁}
    (hu : MemDyadicBesov α u) :
    HasDyadicRegularityWith α (dyadicBesovSeminorm α u) u :=
  hasDyadicRegularityWith_iff_rpow_mul_norm_le.2 fun j ↦ le_ciSup hu.bddAbove_range_rpow_mul_norm j

/-- For `u` in `ℬ^α(E₁)`, `dyadicBesovSeminorm α u ≤ M` iff `u` has dyadic regularity `α` with
constant `M`. -/
theorem dyadicBesovSeminorm_le_iff {α M : ℝ} {u : ℕ → E₁} (hu : MemDyadicBesov α u) :
    dyadicBesovSeminorm α u ≤ M ↔ HasDyadicRegularityWith α M u :=
  ⟨(hasDyadicRegularityWith_dyadicBesovSeminorm hu).mono_const,
    fun h ↦ ciSup_le (hasDyadicRegularityWith_iff_rpow_mul_norm_le.1 h)⟩

/-- Combined membership and seminorm bound characterization of `HasDyadicRegularityWith α M u`
for `0 ≤ M`. -/
theorem memDyadicBesov_and_dyadicBesovSeminorm_le_iff {α M : ℝ} {u : ℕ → E₁} (hM : 0 ≤ M) :
    MemDyadicBesov α u ∧ dyadicBesovSeminorm α u ≤ M ↔ HasDyadicRegularityWith α M u :=
  ⟨fun ⟨hu, hle⟩ ↦ (dyadicBesovSeminorm_le_iff hu).1 hle,
    fun h ↦ ⟨⟨M, hM, h⟩, ciSup_le (hasDyadicRegularityWith_iff_rpow_mul_norm_le.1 h)⟩⟩

end DyadicBesov

section BesovBridgeAndWitnesses

/-- **Bridge from `TauCeti.BesovSpace` to dyadic shell regularity.** For any
`u : TauCeti.BesovSpace F φ α p q`, `u.block` satisfies `HasDyadicRegularityWith α ‖u‖`. -/
theorem hasDyadicRegularityWith_besovSpace_block {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {φ : ContDiffBump (0 : E)}
    {α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : TauCeti.BesovSpace F φ α p q) :
    HasDyadicRegularityWith α ‖u‖ (fun j ↦ u.block j) :=
  hasDyadicRegularityWith_iff_rpow_mul_norm_le.2 fun j ↦ by
    simpa [mul_comm] using u.rpow_mul_norm_block_le j

/-- For `q = ∞`, the `TauCeti.BesovSpace` norm coincides identically with `dyadicBesovSeminorm α`
of the Littlewood–Paley block sequence. -/
theorem dyadicBesovSeminorm_besovSpace_block_top {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {φ : ContDiffBump (0 : E)}
    {α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : TauCeti.BesovSpace F φ α p ∞) :
    dyadicBesovSeminorm α (fun j ↦ u.block j) = ‖u‖ := by
  rw [dyadicBesovSeminorm, TauCeti.BesovSpace.norm_eq_ciSup]; simp_rw [mul_comm _ α]

/-- The scalar dyadic profile `j ↦ 2 ^ (-j * α)` satisfies `HasDyadicRegularityWith α 1`. -/
theorem hasDyadicRegularityWith_two_rpow_neg (α : ℝ) :
    HasDyadicRegularityWith α 1 (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℝ) * α)) := fun _ ↦ by
  rw [Real.norm_of_nonneg (by positivity), one_mul]

/-- Positive `[Nontrivial]` witness: for every `α : ℝ`, there exists a nonzero sequence in
`MemDyadicBesov α`. -/
theorem exists_ne_zero_memDyadicBesov (α : ℝ) : ∃ u : ℕ → ℝ, u ≠ 0 ∧ MemDyadicBesov α u :=
  ⟨fun j ↦ (2 : ℝ) ^ (-(j : ℝ) * α), fun h ↦ by simpa using congr_fun h 0,
    (hasDyadicRegularityWith_two_rpow_neg α).memDyadicBesov⟩

/-- Negative `[Nontrivial]` witness: for every `α : ℝ`, `j ↦ 2 ^ (j * (1 - α))` does not belong to
`MemDyadicBesov α`. -/
theorem exists_not_memDyadicBesov (α : ℝ) :
    ∃ u : ℕ → ℝ, ¬ MemDyadicBesov α u := by
  refine ⟨fun j : ℕ ↦ (2 : ℝ) ^ ((j : ℝ) * (1 - α)), ?_⟩
  rintro ⟨M, _, hM⟩
  obtain ⟨j, hjM⟩ := exists_nat_gt M
  have hj := (hasDyadicRegularityWith_iff_rpow_mul_norm_le.1 hM) j
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_add two_pos] at hj
  have hexp : (j : ℝ) * α + (j : ℝ) * (1 - α) = (j : ℝ) := by ring
  rw [hexp, Real.rpow_natCast] at hj
  linarith [show (j : ℝ) < (2 : ℝ) ^ j by exact_mod_cast j.lt_two_pow_self]

end BesovBridgeAndWitnesses

/-! ### Low-frequency shell sums, paraproduct shells, and near-diagonal resonant pairings -/

section ParaproductDefs

/-- The low-frequency dyadic partial sum $S_{j-1} u = \sum_{i=0}^{j-2} u_i$ over
`Finset.range (j - 1)`, vanishing at $j = 0$ and $j = 1$. -/
def dyadicLowSum {V : Type*} [AddCommMonoid V] (u : ℕ → V) (j : ℕ) : V :=
  ∑ i ∈ Finset.range (j - 1), u i

/-- Definitional unfolding of `dyadicLowSum`. -/
theorem dyadicLowSum_def {V : Type*} [AddCommMonoid V] (u : ℕ → V) (j : ℕ) :
    dyadicLowSum u j = ∑ i ∈ Finset.range (j - 1), u i := rfl

/-- The low-frequency partial sum vanishes at shell `0`. -/
@[simp, grind =]
theorem dyadicLowSum_zero {V : Type*} [AddCommMonoid V] (u : ℕ → V) : dyadicLowSum u 0 = 0 := by
  simp [dyadicLowSum]

/-- The low-frequency partial sum vanishes at shell `1`. -/
@[simp, grind =]
theorem dyadicLowSum_one {V : Type*} [AddCommMonoid V] (u : ℕ → V) : dyadicLowSum u 1 = 0 := by
  simp [dyadicLowSum]

/-- Formula for `dyadicLowSum u (j + 2)` as the sum over `Finset.range (j + 1)`. -/
@[simp, grind =]
theorem dyadicLowSum_succ_succ {V : Type*} [AddCommMonoid V] (u : ℕ → V) (j : ℕ) :
    dyadicLowSum u (j + 2) = ∑ i ∈ Finset.range (j + 1), u i := by simp [dyadicLowSum]

variable {E₁ E₂ E : Type*} [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **dyadic Bony paraproduct shell sequence** $\mathcal{T}_B(u, v)_j = B(S_{j-1} u, v_j)$
pairing low frequencies of `u` with shell `j` of `v` via a continuous bilinear map `B`. -/
def dyadicParaproduct (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (u : ℕ → E₁) (v : ℕ → E₂) (j : ℕ) : E :=
  B (dyadicLowSum u j) (v j)

/-- Definitional unfolding of `dyadicParaproduct`. -/
theorem dyadicParaproduct_def (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (u : ℕ → E₁) (v : ℕ → E₂) :
    dyadicParaproduct B u v = fun j ↦ B (dyadicLowSum u j) (v j) := rfl

/-- Evaluation of `dyadicParaproduct B u v` at shell `j`. -/
@[simp, grind =]
theorem dyadicParaproduct_apply (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (u : ℕ → E₁) (v : ℕ → E₂) (j : ℕ) :
    dyadicParaproduct B u v j = B (dyadicLowSum u j) (v j) := rfl

/-- Vanishing of `dyadicParaproduct B u v` at shell `0`. -/
@[grind =]
theorem dyadicParaproduct_zero (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (u : ℕ → E₁) (v : ℕ → E₂) :
    dyadicParaproduct B u v 0 = 0 := by simp [dyadicParaproduct]

/-- Vanishing of `dyadicParaproduct B u v` at shell `1`. -/
@[grind =]
theorem dyadicParaproduct_one (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (u : ℕ → E₁) (v : ℕ → E₂) :
    dyadicParaproduct B u v 1 = 0 := by simp [dyadicParaproduct]

/-- The near-diagonal **resonant interaction window** `{k ∈ ℕ | |j - k| ≤ 1}` around shell `j`,
realized as `Finset.Icc (j - 1) (j + 1)`. -/
def resonantWindow (j : ℕ) : Finset ℕ := Finset.Icc (j - 1) (j + 1)

/-- Definitional unfolding of `resonantWindow`. -/
theorem resonantWindow_def (j : ℕ) : resonantWindow j = Finset.Icc (j - 1) (j + 1) := rfl

/-- Membership characterization of `resonantWindow j` as `|j - k| ≤ 1`. -/
@[simp, grind =]
theorem mem_resonantWindow_iff {j k : ℕ} :
    k ∈ resonantWindow j ↔ |(j : ℤ) - (k : ℤ)| ≤ 1 := by
  rw [resonantWindow, Finset.mem_Icc, abs_le]; omega

/-- At `j = 0`, `resonantWindow 0` consists of shells `{0, 1}`. -/
theorem resonantWindow_zero : resonantWindow 0 = {0, 1} := by
  ext k; rw [mem_resonantWindow_iff, Finset.mem_insert, Finset.mem_singleton, abs_le]; omega

/-- At `j + 1`, `resonantWindow (j + 1)` consists of adjacent shells `{j, j + 1, j + 2}`. -/
theorem resonantWindow_succ (j : ℕ) : resonantWindow (j + 1) = {j, j + 1, j + 2} := by
  ext k; simp only [mem_resonantWindow_iff, Finset.mem_insert, Finset.mem_singleton, abs_le]; omega

/-- The **near-diagonal resonant shell** $\mathcal{R}_B(u, v)_j = \sum_{|j - k| \le 1} B(u_j, v_k)$
at frequency shell `j`. -/
def dyadicResonantShell (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (u : ℕ → E₁) (v : ℕ → E₂) (j : ℕ) : E :=
  ∑ k ∈ resonantWindow j, B (u j) (v k)

/-- Definitional unfolding of `dyadicResonantShell`. -/
theorem dyadicResonantShell_def (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (u : ℕ → E₁) (v : ℕ → E₂) :
    dyadicResonantShell B u v = fun j ↦ ∑ k ∈ resonantWindow j, B (u j) (v k) := rfl

/-- Evaluation of `dyadicResonantShell B u v` at shell `j`. -/
@[simp, grind =]
theorem dyadicResonantShell_apply (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (u : ℕ → E₁) (v : ℕ → E₂) (j : ℕ) :
    dyadicResonantShell B u v j = ∑ k ∈ resonantWindow j, B (u j) (v k) := rfl

/-- Explicit two-term resonant shell formula at `j = 0`. -/
theorem dyadicResonantShell_zero (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (u : ℕ → E₁) (v : ℕ → E₂) :
    dyadicResonantShell B u v 0 = B (u 0) (v 0) + B (u 0) (v 1) := by
  rw [dyadicResonantShell, resonantWindow_zero, Finset.sum_pair zero_ne_one]

/-- Explicit three-term resonant shell formula at `j + 1`. -/
theorem dyadicResonantShell_succ (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (u : ℕ → E₁) (v : ℕ → E₂) (j : ℕ) :
    dyadicResonantShell B u v (j + 1) =
      B (u (j + 1)) (v j) + B (u (j + 1)) (v (j + 1)) + B (u (j + 1)) (v (j + 2)) := by
  rw [dyadicResonantShell, resonantWindow_succ, Finset.sum_insert, Finset.sum_pair, add_assoc]
  · omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- The **integrated resonant pairing** $\Pi_B(u, v) = \sum_{j=0}^\infty \mathcal{R}_B(u, v)_j$,
meaningful whenever `Summable (dyadicResonantShell B u v)`. -/
noncomputable def dyadicResonantPairing (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (u : ℕ → E₁) (v : ℕ → E₂) : E :=
  ∑' j : ℕ, dyadicResonantShell B u v j

/-- Definitional unfolding of `dyadicResonantPairing`. -/
theorem dyadicResonantPairing_def (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (u : ℕ → E₁) (v : ℕ → E₂) :
    dyadicResonantPairing B u v = ∑' j : ℕ, dyadicResonantShell B u v j := rfl

end ParaproductDefs

/-! ### Exact finite-truncation Bony decomposition and paraproduct regularity -/

section BonyRegularity

private lemma norm_dyadicLowSum_le {F₁ : Type*} [SeminormedAddCommGroup F₁]
    {α M : ℝ} {u : ℕ → F₁} (hu : HasDyadicRegularityWith α M u) (j : ℕ) :
    ‖dyadicLowSum u j‖ ≤ M * ∑ i ∈ Finset.range (j - 1), (2 : ℝ) ^ (-(i : ℝ) * α) := by
  rw [dyadicLowSum, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hu i)

variable {E₁ E₂ E : Type*} [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma clm_map_sum_left {ι : Type*} (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (s : Finset ι)
    (f : ι → E₁) (y : E₂) : B (∑ i ∈ s, f i) y = ∑ i ∈ s, B (f i) y := by
  rw [map_sum B f s, FunLike.coe_sum, Finset.sum_apply]

/-- **Exact finite-truncation Bony decomposition.** For every cutoff `N : ℕ`, the bilinear pairing
of partial sums `B (∑_{j < N} u j) (∑_{k < N} v k)` splits identically into the two paraproduct
sums plus the near-diagonal resonant sum `{0 ≤ j, k < N | |j - k| ≤ 1}`. -/
theorem bony_sum_range_eq (B : E₁ →L[ℝ] E₂ →L[ℝ] E) (u : ℕ → E₁) (v : ℕ → E₂) (N : ℕ) :
    B (∑ j ∈ Finset.range N, u j) (∑ k ∈ Finset.range N, v k) =
      (∑ j ∈ Finset.range N, dyadicParaproduct B u v j) +
      (∑ k ∈ Finset.range N, dyadicParaproduct B.flip v u k) +
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter
        (fun p ↦ |(p.1 : ℤ) - (p.2 : ℤ)| ≤ 1), B (u p.1) (v p.2) := by
  let S : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N
  let S₁ : Finset (ℕ × ℕ) := S.filter (fun p ↦ p.1 + 2 ≤ p.2)
  let S₂ : Finset (ℕ × ℕ) := S.filter (fun p ↦ p.2 + 2 ≤ p.1)
  let S₃ : Finset (ℕ × ℕ) := S.filter (fun p ↦ |(p.1 : ℤ) - (p.2 : ℤ)| ≤ 1)
  have hlhs : B (∑ j ∈ Finset.range N, u j) (∑ k ∈ Finset.range N, v k) =
      ∑ p ∈ S, B (u p.1) (v p.2) := by
    rw [clm_map_sum_left]; simp_rw [map_sum]; rw [Finset.sum_product]
  have hs₁ : ∑ j ∈ Finset.range N, dyadicParaproduct B u v j = ∑ p ∈ S₁, B (u p.1) (v p.2) := by
    simp only [dyadicParaproduct, dyadicLowSum, clm_map_sum_left]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ (x.2, x.1)) ?_ (fun _ _ _ _ h ↦ by ext <;> simp_all) ?_
      (fun _ _ ↦ rfl)
    · intro x hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [S₁, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · intro p hp; simp only [S₁, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨⟨p.2, p.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
  have hs₂ : ∑ k ∈ Finset.range N, dyadicParaproduct B.flip v u k =
      ∑ p ∈ S₂, B (u p.1) (v p.2) := by
    simp_rw [dyadicParaproduct, dyadicLowSum, ContinuousLinearMap.flip_apply, map_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ (x.1, x.2)) ?_ (fun _ _ _ _ h ↦ by ext <;> simp_all) ?_
      (fun _ _ ↦ rfl)
    · intro x hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [S₂, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · intro p hp; simp only [S₂, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨⟨p.1, p.2⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
  rw [hlhs, hs₁, hs₂]
  have hdisj₁₂ : Disjoint S₁ S₂ := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ by omega
  have hdisj₁₂₃ : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.2 fun _ hp₁₂ hp₃ ↦ by
    simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter, abs_le] at hp₁₂ hp₃; omega
  have hunion : S₁ ∪ S₂ ∪ S₃ = S := by
    ext p; simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter, abs_le]
    exact ⟨fun h ↦ by rcases h with ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp, fun hp ↦
      if h1 : p.1 + 2 ≤ p.2 then Or.inl (Or.inl ⟨hp, h1⟩)
      else if h2 : p.2 + 2 ≤ p.1 then Or.inl (Or.inr ⟨hp, h2⟩)
      else Or.inr ⟨hp, by omega⟩⟩
  rw [← Finset.sum_union hdisj₁₂, ← Finset.sum_union hdisj₁₂₃, hunion]

/-- **Paraproduct regularity for `0 < α`.** When `u` has positive dyadic regularity `α > 0` with
constant `M_u` and `v` has dyadic regularity `β` with constant `M_v`, `dyadicParaproduct B u v`
has dyadic regularity `β` with constant `‖B‖ * M_u * M_v / (1 - 2 ^ (-α))`. -/
theorem hasDyadicRegularityWith_dyadicParaproduct_of_pos (B : E₁ →L[ℝ] E₂ →L[ℝ] E)
    {α β M_u M_v : ℝ} {u : ℕ → E₁} {v : ℕ → E₂} (hα : 0 < α)
    (hu : HasDyadicRegularityWith α M_u u) (hv : HasDyadicRegularityWith β M_v v) :
    HasDyadicRegularityWith β (‖B‖ * M_u * M_v / (1 - (2 : ℝ) ^ (-α)))
      (dyadicParaproduct B u v) := by
  have hMu : 0 ≤ M_u := hu.nonneg
  intro j
  have hr₁ : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα)
  have hlow : ‖dyadicLowSum u j‖ ≤ M_u * (1 - (2 : ℝ) ^ (-α))⁻¹ :=
    (norm_dyadicLowSum_le hu j).trans
      (mul_le_mul_of_nonneg_left (sum_two_rpow_neg_le_of_pos hα (j - 1)) hMu)
  refine (B.le_opNorm₂ (dyadicLowSum u j) (v j)).trans <|
    (mul_le_mul (mul_le_mul_of_nonneg_left hlow (norm_nonneg B)) (hv j) (norm_nonneg _)
      (mul_nonneg (norm_nonneg B) (mul_nonneg hMu (inv_nonneg.2 (sub_pos.2 hr₁).le)))).trans_eq
      (by ring)

/-- Membership form of `hasDyadicRegularityWith_dyadicParaproduct_of_pos`: for `0 < α`,
`u ∈ ℬ^α(E₁)` and `v ∈ ℬ^β(E₂)` imply `dyadicParaproduct B u v ∈ ℬ^β(E)`. -/
theorem memDyadicBesov_dyadicParaproduct_of_pos (B : E₁ →L[ℝ] E₂ →L[ℝ] E)
    {α β : ℝ} {u : ℕ → E₁} {v : ℕ → E₂} (hα : 0 < α)
    (hu : MemDyadicBesov α u) (hv : MemDyadicBesov β v) :
    MemDyadicBesov β (dyadicParaproduct B u v) := by
  rcases hu with ⟨M_u, _, hu⟩; rcases hv with ⟨M_v, _, hv⟩
  exact (hasDyadicRegularityWith_dyadicParaproduct_of_pos B hα hu hv).memDyadicBesov

/-- **Paraproduct regularity for `α < 0`.** When `u` has negative dyadic regularity `α < 0` with
constant `M_u` and `v` has dyadic regularity `β` with constant `M_v`, `dyadicParaproduct B u v`
has dyadic regularity `α + β` with constant `2 ^ α * ‖B‖ * M_u * M_v / (1 - 2 ^ α)`. -/
theorem hasDyadicRegularityWith_dyadicParaproduct_of_neg (B : E₁ →L[ℝ] E₂ →L[ℝ] E)
    {α β M_u M_v : ℝ} {u : ℕ → E₁} {v : ℕ → E₂} (hα : α < 0)
    (hu : HasDyadicRegularityWith α M_u u) (hv : HasDyadicRegularityWith β M_v v) :
    HasDyadicRegularityWith (α + β)
      ((2 : ℝ) ^ α * ‖B‖ * M_u * M_v / (1 - (2 : ℝ) ^ α)) (dyadicParaproduct B u v) := by
  have hMu : 0 ≤ M_u := hu.nonneg
  have hden : 0 ≤ 1 - (2 : ℝ) ^ α :=
    (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hα)).le
  intro j
  have hlow := (norm_dyadicLowSum_le hu j).trans
    (mul_le_mul_of_nonneg_left (sum_two_rpow_neg_le_of_neg hα j) hMu)
  refine (B.le_opNorm₂ (dyadicLowSum u j) (v j)).trans <|
    (mul_le_mul (mul_le_mul_of_nonneg_left hlow (norm_nonneg B)) (hv j)
      (norm_nonneg _) (by positivity)).trans_eq ?_
  calc
    ‖B‖ * (M_u * ((2 : ℝ) ^ α / (1 - (2 : ℝ) ^ α) * (2 : ℝ) ^ (-(j : ℝ) * α))) *
        (M_v * (2 : ℝ) ^ (-(j : ℝ) * β))
      = (2 : ℝ) ^ α * ‖B‖ * M_u * M_v / (1 - (2 : ℝ) ^ α) *
          ((2 : ℝ) ^ (-(j : ℝ) * α) * (2 : ℝ) ^ (-(j : ℝ) * β)) := by ring
    _ = _ := by rw [← Real.rpow_add two_pos]; congr 2; ring

/-- Membership form of `hasDyadicRegularityWith_dyadicParaproduct_of_neg`: for `α < 0`,
`u ∈ ℬ^α(E₁)` and `v ∈ ℬ^β(E₂)` imply `dyadicParaproduct B u v ∈ ℬ^{α + β}(E)`. -/
theorem memDyadicBesov_dyadicParaproduct_of_neg (B : E₁ →L[ℝ] E₂ →L[ℝ] E)
    {α β : ℝ} {u : ℕ → E₁} {v : ℕ → E₂} (hα : α < 0)
    (hu : MemDyadicBesov α u) (hv : MemDyadicBesov β v) :
    MemDyadicBesov (α + β) (dyadicParaproduct B u v) := by
  rcases hu with ⟨M_u, _, hu⟩; rcases hv with ⟨M_v, _, hv⟩
  exact (hasDyadicRegularityWith_dyadicParaproduct_of_neg B hα hu hv).memDyadicBesov

/-- **Paraproduct shell bound at critical regularity `α = 0`.** When `u` is bounded shellwise by
`M_u` (`HasDyadicRegularityWith 0 M_u u`) and `v` has dyadic regularity `β` with constant `M_v`,
`‖dyadicParaproduct B u v j‖ ≤ ‖B‖ * M_u * M_v * (j - 1 : ℕ) * 2 ^ (-j * β)`. -/
theorem norm_dyadicParaproduct_of_zero_le (B : E₁ →L[ℝ] E₂ →L[ℝ] E)
    {β M_u M_v : ℝ} {u : ℕ → E₁} {v : ℕ → E₂}
    (hu : HasDyadicRegularityWith 0 M_u u) (hv : HasDyadicRegularityWith β M_v v) (j : ℕ) :
    ‖dyadicParaproduct B u v j‖ ≤
      ‖B‖ * M_u * M_v * ((j - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * β) := by
  have hMu : 0 ≤ M_u := hu.nonneg
  have hlow : ‖dyadicLowSum u j‖ ≤ M_u * ((j - 1 : ℕ) : ℝ) := by
    simpa using norm_dyadicLowSum_le hu j
  exact (B.le_opNorm₂ (dyadicLowSum u j) (v j)).trans <|
    (mul_le_mul (mul_le_mul_of_nonneg_left hlow (norm_nonneg B)) (hv j)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- **Paraproduct Besov membership at `α = 0`.** When `u ∈ ℬ^0(E₁)` and `v ∈ ℬ^β(E₂)`, the
logarithmic prefactor `(j - 1)` is absorbed into `ℬ^{β - ε}(E)` for every `0 < ε`. -/
theorem memDyadicBesov_dyadicParaproduct_of_zero (B : E₁ →L[ℝ] E₂ →L[ℝ] E)
    {β ε : ℝ} {u : ℕ → E₁} {v : ℕ → E₂} (hε : 0 < ε)
    (hu : MemDyadicBesov 0 u) (hv : MemDyadicBesov β v) :
    MemDyadicBesov (β - ε) (dyadicParaproduct B u v) := by
  rcases hu with ⟨M_u, hMu, hu⟩; rcases hv with ⟨M_v, hMv, hv⟩
  obtain ⟨C, hC, hC_le⟩ := exists_nat_sub_mul_two_rpow_le hε
  refine ⟨‖B‖ * M_u * M_v * C, by positivity, fun j ↦ ?_⟩
  have hsplit : (2 : ℝ) ^ (-(j : ℝ) * β) =
      (2 : ℝ) ^ (-(j : ℝ) * ε) * (2 : ℝ) ^ (-(j : ℝ) * (β - ε)) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  refine (norm_dyadicParaproduct_of_zero_le B hu hv j).trans ?_
  rw [hsplit, show ‖B‖ * M_u * M_v * ((j - 1 : ℕ) : ℝ) *
      ((2 : ℝ) ^ (-(j : ℝ) * ε) * (2 : ℝ) ^ (-(j : ℝ) * (β - ε))) =
    ‖B‖ * M_u * M_v * (((j - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * ε)) *
      (2 : ℝ) ^ (-(j : ℝ) * (β - ε)) by ring]
  gcongr; exact hC_le j

end BonyRegularity

/-! ### Sharp resonant convergence threshold (`α + β > 0` vs. `α + β ≤ 0`) -/

section ResonantThreshold

private lemma sum_two_rpow_resonantWindow_le (β : ℝ) (j : ℕ) :
    ∑ k ∈ resonantWindow j, (2 : ℝ) ^ (-(k : ℝ) * β) ≤
      ((2 : ℝ) ^ β + 1 + (2 : ℝ) ^ (-β)) * (2 : ℝ) ^ (-(j : ℝ) * β) := by
  rcases j with _ | j
  · rw [resonantWindow_zero, Finset.sum_pair zero_ne_one]
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one, Nat.cast_one,
      neg_one_mul]
    linarith [show 0 ≤ (2 : ℝ) ^ β by positivity]
  · rw [resonantWindow_succ, Finset.sum_insert, Finset.sum_pair]
    · apply le_of_eq
      have h0 : (2 : ℝ) ^ (-(j : ℝ) * β) = (2 : ℝ) ^ β * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * β) := by
        rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
      have h2 : (2 : ℝ) ^ (-((j + 2 : ℕ) : ℝ) * β) =
          (2 : ℝ) ^ (-β) * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * β) := by
        rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
      rw [h0, h2]; ring
    · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- For positive dyadic regularity `0 < α`, the norm sequence `j ↦ ‖u j‖` is summable. -/
theorem summable_norm_of_hasDyadicRegularityWith_pos {F₁ : Type*} [SeminormedAddCommGroup F₁]
    {α M : ℝ} {u : ℕ → F₁} (hα : 0 < α) (hu : HasDyadicRegularityWith α M u) :
    Summable (fun j : ℕ ↦ ‖u j‖) := by
  have hr₁ : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα)
  refine Summable.of_nonneg_of_le (fun j ↦ norm_nonneg (u j)) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) hr₁).mul_left M)
  rw [← two_rpow_neg_mul_eq_pow]; exact hu j

/-- In a complete seminormed group, any dyadic sequence with `0 < α` is summable. -/
theorem summable_of_hasDyadicRegularityWith_pos {F₁ : Type*} [SeminormedAddCommGroup F₁]
    [CompleteSpace F₁] {α M : ℝ} {u : ℕ → F₁} (hα : 0 < α)
    (hu : HasDyadicRegularityWith α M u) : Summable u :=
  (summable_norm_of_hasDyadicRegularityWith_pos hα hu).of_norm

private lemma norm_tsum_nat_add_le_of_hasDyadicRegularityWith_pos {F₁ : Type*}
    [SeminormedAddCommGroup F₁] {α M : ℝ} {u : ℕ → F₁} (hα : 0 < α)
    (hu : HasDyadicRegularityWith α M u) (m : ℕ) :
    ‖∑' i : ℕ, u (i + m)‖ ≤
      M / (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(m : ℝ) * α) := by
  have hr₀ : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
  have hr₁ : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα)
  have hsum_norm : Summable (fun i : ℕ ↦ ‖u (i + m)‖) :=
    (summable_norm_of_hasDyadicRegularityWith_pos hα hu).comp_injective (add_left_injective m)
  have hgeom : Summable (fun i : ℕ ↦ (M * (2 : ℝ) ^ (-(m : ℝ) * α)) * ((2 : ℝ) ^ (-α)) ^ i) :=
    (summable_geometric_of_lt_one hr₀ hr₁).mul_left _
  calc
    ‖∑' i : ℕ, u (i + m)‖ ≤ ∑' i : ℕ, ‖u (i + m)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' i : ℕ, (M * (2 : ℝ) ^ (-(m : ℝ) * α)) * ((2 : ℝ) ^ (-α)) ^ i :=
        Summable.tsum_le_tsum (fun i ↦ (hu (i + m)).trans_eq <| by
          rw [← two_rpow_neg_mul_eq_pow, mul_assoc, ← Real.rpow_add two_pos]
          congr 2; push_cast; ring) hsum_norm hgeom
    _ = (M * (2 : ℝ) ^ (-(m : ℝ) * α)) * (1 - (2 : ℝ) ^ (-α))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]
    _ = M / (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(m : ℝ) * α) := by ring

section BilinearResonant

variable {E₁ E₂ E : Type*} [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Single-shell resonant bound (`HasDyadicRegularityWith` form).** For all exponents `α, β : ℝ`,
`dyadicResonantShell B u v` has dyadic regularity `α + β` with constant
`‖B‖ * M_u * M_v * (2 ^ β + 1 + 2 ^ (-β))`. -/
theorem norm_dyadicResonantShell_le (B : E₁ →L[ℝ] E₂ →L[ℝ] E)
    {α β M_u M_v : ℝ} {u : ℕ → E₁} {v : ℕ → E₂}
    (hu : HasDyadicRegularityWith α M_u u) (hv : HasDyadicRegularityWith β M_v v) (j : ℕ) :
    ‖dyadicResonantShell B u v j‖ ≤
      ‖B‖ * M_u * M_v * ((2 : ℝ) ^ β + 1 + (2 : ℝ) ^ (-β)) *
        (2 : ℝ) ^ (-(j : ℝ) * (α + β)) := by
  have hMu : 0 ≤ M_u := hu.nonneg
  have hMv : 0 ≤ M_v := hv.nonneg
  have hv_sum : ∑ k ∈ resonantWindow j, ‖v k‖ ≤
      M_v * (((2 : ℝ) ^ β + 1 + (2 : ℝ) ^ (-β)) * (2 : ℝ) ^ (-(j : ℝ) * β)) := by
    refine (Finset.sum_le_sum fun k _ ↦ hv k).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_two_rpow_resonantWindow_le β j) hMv
  calc
    ‖dyadicResonantShell B u v j‖
      ≤ (‖B‖ * ‖u j‖) * ∑ k ∈ resonantWindow j, ‖v k‖ := by
        rw [Finset.mul_sum]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ B.le_opNorm₂ (u j) (v k))
    _ ≤ (‖B‖ * (M_u * (2 : ℝ) ^ (-(j : ℝ) * α))) *
          (M_v * (((2 : ℝ) ^ β + 1 + (2 : ℝ) ^ (-β)) * (2 : ℝ) ^ (-(j : ℝ) * β))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hu j) (norm_nonneg B)) hv_sum
          (Finset.sum_nonneg fun k _ ↦ norm_nonneg (v k))
          (mul_nonneg (norm_nonneg B) (mul_nonneg hMu (by positivity)))
    _ = ‖B‖ * M_u * M_v * ((2 : ℝ) ^ β + 1 + (2 : ℝ) ^ (-β)) *
          ((2 : ℝ) ^ (-(j : ℝ) * α) * (2 : ℝ) ^ (-(j : ℝ) * β)) := by ring
    _ = _ := by rw [← Real.rpow_add two_pos]; congr 2; ring

/-- **Absolute summability of the resonant series above Young's threshold `0 < α + β`.** -/
theorem summable_norm_dyadicResonantShell (B : E₁ →L[ℝ] E₂ →L[ℝ] E)
    {α β : ℝ} {u : ℕ → E₁} {v : ℕ → E₂} (hαβ : 0 < α + β)
    (hu : MemDyadicBesov α u) (hv : MemDyadicBesov β v) :
    Summable (fun j : ℕ ↦ ‖dyadicResonantShell B u v j‖) := by
  rcases hu with ⟨M_u, _, hu⟩; rcases hv with ⟨M_v, _, hv⟩
  exact summable_norm_of_hasDyadicRegularityWith_pos hαβ (norm_dyadicResonantShell_le B hu hv)

/-- **Convergence of the resonant series in a Banach space when `0 < α + β`.** -/
theorem summable_dyadicResonantShell [CompleteSpace E] (B : E₁ →L[ℝ] E₂ →L[ℝ] E)
    {α β : ℝ} {u : ℕ → E₁} {v : ℕ → E₂} (hαβ : 0 < α + β)
    (hu : MemDyadicBesov α u) (hv : MemDyadicBesov β v) :
    Summable (dyadicResonantShell B u v) :=
  (summable_norm_dyadicResonantShell B hαβ hu hv).of_norm

/-- **Integrated resonant pairing bound when `0 < α + β`.** -/
theorem norm_dyadicResonantPairing_le (B : E₁ →L[ℝ] E₂ →L[ℝ] E)
    {α β M_u M_v : ℝ} {u : ℕ → E₁} {v : ℕ → E₂} (hαβ : 0 < α + β)
    (hu : HasDyadicRegularityWith α M_u u) (hv : HasDyadicRegularityWith β M_v v) :
    ‖dyadicResonantPairing B u v‖ ≤
      ‖B‖ * M_u * M_v * ((2 : ℝ) ^ β + 1 + (2 : ℝ) ^ (-β)) / (1 - (2 : ℝ) ^ (-(α + β))) := by
  simpa [dyadicResonantPairing] using norm_tsum_nat_add_le_of_hasDyadicRegularityWith_pos hαβ
    (norm_dyadicResonantShell_le B hu hv) 0

/-- **Geometric tail decay of the resonant series when `0 < α + β`.** The remainder starting at
shell `m` decays as $O(2^{-m(\alpha + \beta)})$. -/
theorem norm_tsum_from_dyadicResonantShell_le (B : E₁ →L[ℝ] E₂ →L[ℝ] E)
    {α β M_u M_v : ℝ} {u : ℕ → E₁} {v : ℕ → E₂} (hαβ : 0 < α + β)
    (hu : HasDyadicRegularityWith α M_u u) (hv : HasDyadicRegularityWith β M_v v) (m : ℕ) :
    ‖∑' j : ℕ, dyadicResonantShell B u v (j + m)‖ ≤
      ‖B‖ * M_u * M_v * ((2 : ℝ) ^ β + 1 + (2 : ℝ) ^ (-β)) /
        (1 - (2 : ℝ) ^ (-(α + β))) * (2 : ℝ) ^ (-(m : ℝ) * (α + β)) :=
  norm_tsum_nat_add_le_of_hasDyadicRegularityWith_pos hαβ (norm_dyadicResonantShell_le B hu hv) m

end BilinearResonant

/-- **Sharp resonant divergence for `α + β ≤ 0`.** The canonical scalar sequences
`u j = 2 ^ (-j * α)` and `v j = 2 ^ (-j * β)` lie in `ℬ^α(ℝ)` and `ℬ^β(ℝ)` with `1 ≤ R(u, v)_j`
for all `j`, so `dyadicResonantShell` is not summable in `ℝ`. -/
theorem exists_not_summable_dyadicResonantShell_of_nonpos {α β : ℝ} (hαβ : α + β ≤ 0) :
    let u : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-(j : ℝ) * α)
    let v : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-(j : ℝ) * β)
    MemDyadicBesov α u ∧ MemDyadicBesov β v ∧
      (∀ j : ℕ, 1 ≤ dyadicResonantShell (ContinuousLinearMap.mul ℝ ℝ) u v j) ∧
      ¬ Summable (dyadicResonantShell (ContinuousLinearMap.mul ℝ ℝ) u v) := by
  dsimp only
  set u : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-(j : ℝ) * α)
  set v : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-(j : ℝ) * β)
  have hshell_ge : ∀ j : ℕ, 1 ≤ dyadicResonantShell (ContinuousLinearMap.mul ℝ ℝ) u v j := by
    intro j
    have hj_mem : j ∈ resonantWindow j := by rw [mem_resonantWindow_iff]; simp
    have hnonneg : ∀ k ∈ resonantWindow j, 0 ≤ ContinuousLinearMap.mul ℝ ℝ (u j) (v k) :=
      fun k _ ↦ by simp only [ContinuousLinearMap.mul_apply', u, v]; positivity
    calc
      (1 : ℝ) ≤ (2 : ℝ) ^ (-(j : ℝ) * (α + β)) :=
        Real.one_le_rpow one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
      _ = ContinuousLinearMap.mul ℝ ℝ (u j) (v j) := by
        simp only [ContinuousLinearMap.mul_apply', u, v, ← Real.rpow_add two_pos]; congr 1; ring
      _ ≤ dyadicResonantShell (ContinuousLinearMap.mul ℝ ℝ) u v j :=
        Finset.single_le_sum hnonneg hj_mem
  refine ⟨(hasDyadicRegularityWith_two_rpow_neg α).memDyadicBesov,
    (hasDyadicRegularityWith_two_rpow_neg β).memDyadicBesov, hshell_ge, fun hsum ↦ ?_⟩
  obtain ⟨N, hN⟩ := (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)).exists
  linarith [hshell_ge N]

end ResonantThreshold

/-! ### Gubinelli–Imkeller–Perkowski dyadic commutator and paracontrolled reduction -/

section ParacontrolledCommutator

/-- The integrated sum $\Sigma(f) = \sum_{i=0}^\infty f_i$ of a dyadic shell sequence
`f : ℕ → A`. -/
noncomputable def dyadicSum {A : Type*} [AddCommMonoid A] [TopologicalSpace A] (f : ℕ → A) : A :=
  ∑' i : ℕ, f i

/-- Definitional unfolding of `dyadicSum`. -/
theorem dyadicSum_def {A : Type*} [AddCommMonoid A] [TopologicalSpace A] (f : ℕ → A) :
    dyadicSum f = ∑' i : ℕ, f i := rfl

/-- High-frequency tail decay: for `0 < α` and `HasDyadicRegularityWith α M_f f` in a Banach
space, `‖dyadicLowSum f j - dyadicSum f‖ ≤ 2 ^ α * M_f / (1 - 2 ^ (-α)) * 2 ^ (-j * α)`. -/
theorem norm_dyadicLowSum_sub_dyadicSum_le {A : Type*} [NormedAddCommGroup A] [CompleteSpace A]
    {α M_f : ℝ} {f : ℕ → A} (hα : 0 < α) (hf : HasDyadicRegularityWith α M_f f) (j : ℕ) :
    ‖dyadicLowSum f j - dyadicSum f‖ ≤
      (2 : ℝ) ^ α * M_f / (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(j : ℝ) * α) := by
  have hMf : 0 ≤ M_f := hf.nonneg
  have hsplit := (summable_of_hasDyadicRegularityWith_pos hα hf).sum_add_tsum_nat_add (j - 1)
  have hsub : dyadicLowSum f j - dyadicSum f = -∑' i : ℕ, f (i + (j - 1)) := by
    rw [dyadicLowSum, dyadicSum, ← hsplit, sub_add_cancel_left]
  have hden : 0 < 1 - (2 : ℝ) ^ (-α) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα))
  rw [hsub, norm_neg]
  have hexp_le : (2 : ℝ) ^ (-((j - 1 : ℕ) : ℝ) * α) ≤ (2 : ℝ) ^ α * (2 : ℝ) ^ (-(j : ℝ) * α) := by
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rcases j with _ | j
    · simp only [Nat.zero_sub, Nat.cast_zero, neg_zero, zero_mul, add_zero]; exact hα.le
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; linarith
  exact (norm_tsum_nat_add_le_of_hasDyadicRegularityWith_pos hα hf (j - 1)).trans <|
    (mul_le_mul_of_nonneg_left hexp_le (div_nonneg hMf hden.le)).trans_eq (by ring)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The **Gubinelli–Imkeller–Perkowski dyadic commutator shell**
$\mathcal{C}(f, g, h)_j = \mathcal{R}(\mathcal{T}(f, g), h)_j - \Sigma(f)\,\mathcal{R}(g, h)_j$
in a real normed algebra `A`. -/
noncomputable def paraproductCommutatorShell (f g h : ℕ → A) (j : ℕ) : A :=
  dyadicResonantShell (ContinuousLinearMap.mul ℝ A)
    (dyadicParaproduct (ContinuousLinearMap.mul ℝ A) f g) h j -
    dyadicSum f * dyadicResonantShell (ContinuousLinearMap.mul ℝ A) g h j

/-- Definitional unfolding of `paraproductCommutatorShell`. -/
theorem paraproductCommutatorShell_def (f g h : ℕ → A) :
    paraproductCommutatorShell f g h = fun j ↦
      dyadicResonantShell (ContinuousLinearMap.mul ℝ A)
        (dyadicParaproduct (ContinuousLinearMap.mul ℝ A) f g) h j -
        dyadicSum f * dyadicResonantShell (ContinuousLinearMap.mul ℝ A) g h j := rfl

/-- Evaluation of `paraproductCommutatorShell f g h` at shell `j`. -/
@[simp, grind =]
theorem paraproductCommutatorShell_apply (f g h : ℕ → A) (j : ℕ) :
    paraproductCommutatorShell f g h j =
      dyadicResonantShell (ContinuousLinearMap.mul ℝ A)
        (dyadicParaproduct (ContinuousLinearMap.mul ℝ A) f g) h j -
        dyadicSum f * dyadicResonantShell (ContinuousLinearMap.mul ℝ A) g h j := rfl

/-- The **integrated paraproduct commutator**
$\mathbf{C}(f, g, h) = \sum_{j=0}^\infty \mathcal{C}(f, g, h)_j$. -/
noncomputable def paraproductCommutator (f g h : ℕ → A) : A :=
  ∑' j : ℕ, paraproductCommutatorShell f g h j

/-- Definitional unfolding of `paraproductCommutator`. -/
theorem paraproductCommutator_def (f g h : ℕ → A) :
    paraproductCommutator f g h = ∑' j : ℕ, paraproductCommutatorShell f g h j := rfl

/-- The integrated paraproduct commutator vanishes when the left argument is zero. -/
@[simp, grind =]
theorem paraproductCommutator_zero_left (g h : ℕ → A) :
    paraproductCommutator 0 g h = 0 := by
  simp [paraproductCommutator, paraproductCommutatorShell, dyadicSum, dyadicResonantShell,
    dyadicLowSum]

/-- **Associative factorization of the dyadic commutator shell** as
`(dyadicLowSum f j - dyadicSum f) * dyadicResonantShell (ContinuousLinearMap.mul ℝ A) g h j`. -/
theorem paraproductCommutatorShell_eq (f g h : ℕ → A) (j : ℕ) :
    paraproductCommutatorShell f g h j =
      (dyadicLowSum f j - dyadicSum f) *
        dyadicResonantShell (ContinuousLinearMap.mul ℝ A) g h j := by
  rw [paraproductCommutatorShell, sub_mul]; congr 1
  simp only [dyadicResonantShell, dyadicParaproduct, ContinuousLinearMap.mul_apply',
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- **Exact finite-cutoff paracontrolled reduction.** For `u = T(u', g) + uSharp`, subtracting
`dyadicSum u' * ∑_{j < N} R(g, h)_j` cancels the singular resonant piece on every cutoff `N`. -/
theorem sum_resonantShell_paracontrolled_sub_eq (u' g uSharp h : ℕ → A) (N : ℕ) :
    (∑ j ∈ Finset.range N, dyadicResonantShell (ContinuousLinearMap.mul ℝ A)
        (dyadicParaproduct (ContinuousLinearMap.mul ℝ A) u' g + uSharp) h j) -
      dyadicSum u' * (∑ j ∈ Finset.range N,
        dyadicResonantShell (ContinuousLinearMap.mul ℝ A) g h j) =
      (∑ j ∈ Finset.range N, paraproductCommutatorShell u' g h j) +
        (∑ j ∈ Finset.range N, dyadicResonantShell (ContinuousLinearMap.mul ℝ A) uSharp h j) := by
  have hadd : ∀ j, dyadicResonantShell (ContinuousLinearMap.mul ℝ A)
      (dyadicParaproduct (ContinuousLinearMap.mul ℝ A) u' g + uSharp) h j =
      dyadicResonantShell (ContinuousLinearMap.mul ℝ A)
        (dyadicParaproduct (ContinuousLinearMap.mul ℝ A) u' g) h j +
      dyadicResonantShell (ContinuousLinearMap.mul ℝ A) uSharp h j := fun j ↦ by
    simp only [dyadicResonantShell, Pi.add_apply, map_add, FunLike.coe_add, Finset.sum_add_distrib]
  simp_rw [hadd]
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  simp only [paraproductCommutatorShell, Finset.sum_sub_distrib]
  abel

section CompleteBanachAlgebra

variable [CompleteSpace A]

/-- **Regularizing three-term shell estimate for `paraproductCommutatorShell`** at exponent
`α + β + γ` whenever `0 < α`. -/
theorem norm_paraproductCommutatorShell_le {α β γ M_f M_g M_h : ℝ} {f g h : ℕ → A}
    (hα : 0 < α) (hf : HasDyadicRegularityWith α M_f f)
    (hg : HasDyadicRegularityWith β M_g g) (hh : HasDyadicRegularityWith γ M_h h) (j : ℕ) :
    ‖paraproductCommutatorShell f g h j‖ ≤
      (2 : ℝ) ^ α * M_f * M_g * M_h * ((2 : ℝ) ^ γ + 1 + (2 : ℝ) ^ (-γ)) /
        (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) := by
  have hMf : 0 ≤ M_f := hf.nonneg
  have hMg : 0 ≤ M_g := hg.nonneg
  have hMh : 0 ≤ M_h := hh.nonneg
  have hden : 0 < 1 - (2 : ℝ) ^ (-α) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα))
  have hres : ‖dyadicResonantShell (ContinuousLinearMap.mul ℝ A) g h j‖ ≤
      M_g * M_h * ((2 : ℝ) ^ γ + 1 + (2 : ℝ) ^ (-γ)) * (2 : ℝ) ^ (-(j : ℝ) * (β + γ)) :=
    (norm_dyadicResonantShell_le (ContinuousLinearMap.mul ℝ A) hg hh j).trans <| by
      refine (?_ : _ ≤ 1 * M_g * M_h * ((2 : ℝ) ^ γ + 1 + (2 : ℝ) ^ (-γ)) *
        (2 : ℝ) ^ (-(j : ℝ) * (β + γ))).trans_eq (by ring)
      gcongr; exact ContinuousLinearMap.opNorm_mul_le ℝ A
  rw [paraproductCommutatorShell_eq]
  refine (norm_mul_le _ _).trans <|
    (mul_le_mul (norm_dyadicLowSum_sub_dyadicSum_le hα hf j) hres
      (norm_nonneg _) (by positivity)).trans_eq ?_
  calc
    ((2 : ℝ) ^ α * M_f / (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(j : ℝ) * α)) *
        (M_g * M_h * ((2 : ℝ) ^ γ + 1 + (2 : ℝ) ^ (-γ)) * (2 : ℝ) ^ (-(j : ℝ) * (β + γ)))
      = (2 : ℝ) ^ α * M_f * M_g * M_h * ((2 : ℝ) ^ γ + 1 + (2 : ℝ) ^ (-γ)) /
          (1 - (2 : ℝ) ^ (-α)) *
          ((2 : ℝ) ^ (-(j : ℝ) * α) * (2 : ℝ) ^ (-(j : ℝ) * (β + γ))) := by ring
    _ = _ := by rw [← Real.rpow_add two_pos]; congr 2; ring

/-- **Absolute summability of the Gubinelli–Imkeller–Perkowski commutator shells** whenever
`0 < α` and `0 < α + β + γ`. -/
theorem summable_norm_paraproductCommutatorShell {α β γ : ℝ} {f g h : ℕ → A}
    (hα : 0 < α) (hαβγ : 0 < α + β + γ)
    (hf : MemDyadicBesov α f) (hg : MemDyadicBesov β g) (hh : MemDyadicBesov γ h) :
    Summable (fun j : ℕ ↦ ‖paraproductCommutatorShell f g h j‖) := by
  rcases hf with ⟨M_f, _, hf⟩; rcases hg with ⟨M_g, _, hg⟩; rcases hh with ⟨M_h, _, hh⟩
  exact summable_norm_of_hasDyadicRegularityWith_pos hαβγ
    (norm_paraproductCommutatorShell_le hα hf hg hh)

/-- **Convergence of the paraproduct commutator series in a Banach algebra** whenever `0 < α` and
`0 < α + β + γ`. -/
theorem summable_paraproductCommutatorShell {α β γ : ℝ} {f g h : ℕ → A}
    (hα : 0 < α) (hαβγ : 0 < α + β + γ)
    (hf : MemDyadicBesov α f) (hg : MemDyadicBesov β g) (hh : MemDyadicBesov γ h) :
    Summable (paraproductCommutatorShell f g h) :=
  (summable_norm_paraproductCommutatorShell hα hαβγ hf hg hh).of_norm

/-- **Trilinear norm bound on the integrated paraproduct commutator `paraproductCommutator`.** -/
theorem norm_paraproductCommutator_le {α β γ M_f M_g M_h : ℝ} {f g h : ℕ → A}
    (hα : 0 < α) (hαβγ : 0 < α + β + γ)
    (hf : HasDyadicRegularityWith α M_f f) (hg : HasDyadicRegularityWith β M_g g)
    (hh : HasDyadicRegularityWith γ M_h h) :
    ‖paraproductCommutator f g h‖ ≤
      (2 : ℝ) ^ α * M_f * M_g * M_h * ((2 : ℝ) ^ γ + 1 + (2 : ℝ) ^ (-γ)) /
        ((1 - (2 : ℝ) ^ (-α)) * (1 - (2 : ℝ) ^ (-(α + β + γ)))) := by
  simpa only [paraproductCommutator, add_zero, Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero,
    mul_one, div_div] using norm_tsum_nat_add_le_of_hasDyadicRegularityWith_pos hαβγ
      (norm_paraproductCommutatorShell_le hα hf hg hh) 0

/-- **Paracontrolled convergence theorem.** For `u = T(u', g) + uSharp` with `u' ∈ ℬ^α(A)`
(`0 < α`), `g ∈ ℬ^β(A)`, `uSharp ∈ ℬ^{α + β}(A)`, and `h ∈ ℬ^γ(A)` (`0 < α + β + γ`), the
renormalized cutoff resonant sums converge in `A` to `C(u', g, h) + Π(uSharp, h)`. -/
theorem tendsto_sum_resonantShell_paracontrolled_sub {α β γ : ℝ}
    {u u' g uSharp h : ℕ → A} (hα : 0 < α) (hαβγ : 0 < α + β + γ)
    (hu : u = dyadicParaproduct (ContinuousLinearMap.mul ℝ A) u' g + uSharp)
    (hu' : MemDyadicBesov α u') (hg : MemDyadicBesov β g)
    (huSharp : MemDyadicBesov (α + β) uSharp) (hh : MemDyadicBesov γ h) :
    Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range N, dyadicResonantShell (ContinuousLinearMap.mul ℝ A) u h j) -
        dyadicSum u' * ∑ j ∈ Finset.range N,
          dyadicResonantShell (ContinuousLinearMap.mul ℝ A) g h j) atTop
      (𝓝 (paraproductCommutator u' g h +
        dyadicResonantPairing (ContinuousLinearMap.mul ℝ A) uSharp h)) := by
  subst hu
  have hcomm_sum : Summable (paraproductCommutatorShell u' g h) :=
    summable_paraproductCommutatorShell hα hαβγ hu' hg hh
  have hrem_sum : Summable (dyadicResonantShell (ContinuousLinearMap.mul ℝ A) uSharp h) :=
    summable_dyadicResonantShell (ContinuousLinearMap.mul ℝ A) hαβγ huSharp hh
  have htend := (hcomm_sum.hasSum.tendsto_sum_nat).add (hrem_sum.hasSum.tendsto_sum_nat)
  simp_rw [sum_resonantShell_paracontrolled_sub_eq]
  exact htend

end CompleteBanachAlgebra

end ParacontrolledCommutator

end ProbabilityTheory
