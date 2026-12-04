module

public import PaperLib.Probability.AntiConcentration.LeastCommonDenom

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Subvector Least Common Denominator Bounds and Rudelson–Vershynin Nets

Reusable anti-concentration and net-approximation infrastructure building on
`PaperLib.Probability.AntiConcentration.LeastCommonDenom`:

1. **LCD attainment and unnormalized subvector LCD**:
   - `ProbabilityTheory.torusNorm_leastCommonDenom_le`: closedness-attainment bound
     `torusNorm (D • v) ≤ min (γ * ‖D • v‖₂) √(α n)` for
     `D = leastCommonDenom α γ v`.
   - `ProbabilityTheory.unnormSubvectorLCD`: unnormalized subvector LCD
     `inf_{|I| ≥ (1 - 2μ)n} leastCommonDenom α γ (restrictVec I v)` (`eq:Dhat-def`),
     together with monotonicity, attainment `unnormSubvectorLCD_exists_min`, and comparison bridges
     to the normalized `ProbabilityTheory.subvectorLCD`.
2. **Flat-subset lower bounds (`\label{lem:LwO-application}`)**:
   - `ProbabilityTheory.unnormSubvectorLCD_ge_of_flat_subset`: `(2 κ₁)⁻¹ √n` lower bound for
     flat coordinates of cardinality `d`.
   - `ProbabilityTheory.subvectorLCD_ge_of_flat_subset`: `(κ₀ / (2 κ₁)) √(d / 2)` lower
     bound for the normalized `subvectorLCD`.
3. **Rudelson–Vershynin net `G_ε` (`\label{eq:Gepsdef}`, `\label{fact:RVnetsize}`,
   `\label{lem:RVnetapprox}`)**:
   - `ProbabilityTheory.rvLatticePts`, `ProbabilityTheory.rvEmbed`, `ProbabilityTheory.rvNet`,
     unit-norm property `mem_rvNet_norm_eq_one`, approximation `rvNet_approx`, cardinality bound
     `rvNet_card_le`, internal subset net `rvNet_approx_subset`, and a `[Nontrivial]` witness in
     `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ProbabilityTheory.torusNorm_leastCommonDenom_le`.
* `ProbabilityTheory.unnormSubvectorLCD`, `ProbabilityTheory.unnormSubvectorLCD_exists_min`,
  `ProbabilityTheory.subvectorLCD_le_unnormSubvectorLCD`,
  `ProbabilityTheory.mul_unnormSubvectorLCD_le_subvectorLCD`.
* `ProbabilityTheory.unnormSubvectorLCD_ge_of_flat_subset`,
  `ProbabilityTheory.subvectorLCD_ge_of_flat_subset`.
* `ProbabilityTheory.rvLatticePts`, `ProbabilityTheory.rvEmbed`, `ProbabilityTheory.rvNet`,
  `ProbabilityTheory.mem_rvNet_norm_eq_one`, `ProbabilityTheory.rvNet_approx`,
  `ProbabilityTheory.rvNet_card_le`, `ProbabilityTheory.rvNet_approx_subset`,
  `ProbabilityTheory.rvNet_nontrivial_witness`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. LCD attainment and unnormalized subvector LCD -/

section SubvectorLCDBounds

/-- **Closedness attainment for `leastCommonDenom`**: when `0 < α`, `0 < γ ≤ 1`, and `v ≠ 0`,
`D = leastCommonDenom α γ v` satisfies `0 < D` and
`torusNorm (D • v) ≤ min (γ * ‖WithLp.toLp 2 (D • v)‖) (Real.sqrt (α * n))`. -/
theorem torusNorm_leastCommonDenom_le {n : ℕ} {α γ : ℝ} {v : Fin n → ℝ}
    (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hv : v ≠ 0) :
    torusNorm (leastCommonDenom α γ v • v) ≤
      min (γ * ‖WithLp.toLp 2 (leastCommonDenom α γ v • v)‖) (Real.sqrt (α * n)) := by
  let S : Set ℝ := {t : ℝ | 0 < t ∧
    torusNorm (t • v) < min (γ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α * n))}
  let T : Set ℝ := Set.Ici ((2 * ‖v‖)⁻¹ : ℝ) ∩ {t : ℝ |
    torusNorm (t • v) ≤ min (γ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α * n))}
  have hT_closed : IsClosed T := by
    refine (isClosed_Ici (a := ((2 * ‖v‖)⁻¹ : ℝ))).inter (isClosed_le ?_ ?_)
    · exact continuous_torusNorm.comp (continuous_id.smul continuous_const)
    · have hnorm_cont : Continuous (fun t : ℝ ↦ ‖WithLp.toLp 2 (t • v)‖) := by
        have heq : (fun t : ℝ ↦ ‖WithLp.toLp 2 (t • v)‖) =
            fun t ↦ |t| * ‖WithLp.toLp 2 v‖ := by
          ext t; rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
        rw [heq]; fun_prop
      exact (continuous_const.mul hnorm_cont).min continuous_const
  have hS_ne : S.Nonempty := leastCommonDenom_set_nonempty hα hγ0 hv
  have hbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.le⟩
  have hS_sub : S ⊆ T := by
    intro t ht
    refine ⟨?_, ht.2.le⟩
    have hge := leastCommonDenom_ge_inv_two_max_abs hα hγ0 hγ1 hv
    rw [leastCommonDenom_def] at hge
    exact hge.trans (csInf_le hbdd ht)
  have hD_mem : leastCommonDenom α γ v ∈ T := by
    rw [leastCommonDenom_def, ← hT_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right (sInf S) hε)
    refine ⟨t, hS_sub htS, ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd htS))]
    linarith
  exact hD_mem.2

/-- The unnormalized **subvector Least Common Denominator** (`eq:Dhat-def`):
`inf { leastCommonDenom α γ (restrictVec I v) : |I| ≥ (1 - 2 * μ) * n }`. -/
def unnormSubvectorLCD {n : ℕ} (α γ μ : ℝ) (v : Fin n → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ I : Finset (Fin n), (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ) ∧
    d = leastCommonDenom α γ (restrictVec I v)}

/-- Definitional expansion of `ProbabilityTheory.unnormSubvectorLCD`. -/
theorem unnormSubvectorLCD_def {n : ℕ} (α γ μ : ℝ) (v : Fin n → ℝ) :
    unnormSubvectorLCD α γ μ v =
      sInf {d : ℝ | ∃ I : Finset (Fin n), (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ) ∧
        d = leastCommonDenom α γ (restrictVec I v)} := rfl

/-- `unnormSubvectorLCD α γ μ v` is always nonnegative. -/
theorem unnormSubvectorLCD_nonneg {n : ℕ} (α γ μ : ℝ) (v : Fin n → ℝ) :
    0 ≤ unnormSubvectorLCD α γ μ v := by
  refine Real.sInf_nonneg ?_
  rintro d ⟨I, _, rfl⟩
  exact leastCommonDenom_nonneg α γ _

@[simp, grind =]
theorem unnormSubvectorLCD_zero {n : ℕ} (α γ μ : ℝ) :
    unnormSubvectorLCD α γ μ (0 : Fin n → ℝ) = 0 := by
  apply le_antisymm _ (unnormSubvectorLCD_nonneg α γ μ 0)
  rw [unnormSubvectorLCD_def]
  by_cases hne : ∃ I : Finset (Fin n), (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ)
  · rcases hne with ⟨I, hI⟩
    refine csInf_le ⟨0, ?_⟩ ⟨I, hI, by simp⟩
    rintro d ⟨J, _, rfl⟩; exact leastCommonDenom_nonneg α γ _
  · have hempty : {d : ℝ | ∃ I : Finset (Fin n),
        (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ) ∧
        d = leastCommonDenom α γ (restrictVec I (0 : Fin n → ℝ))} = ∅ := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨I, hI, _⟩; exact hne ⟨I, hI⟩
    rw [hempty, Real.sInf_empty]

@[simp, grind =]
theorem unnormSubvectorLCD_neg {n : ℕ} (α γ μ : ℝ) (v : Fin n → ℝ) :
    unnormSubvectorLCD α γ μ (-v) = unnormSubvectorLCD α γ μ v := by
  simp only [unnormSubvectorLCD_def, restrictVec_neg, leastCommonDenom_neg]

/-- Upper bound on `unnormSubvectorLCD α γ μ v` from a single subset `I` of cardinality at least
`(1 - 2 * μ) * n`. -/
theorem unnormSubvectorLCD_le_of_card_ge {n : ℕ} (α γ μ : ℝ) (v : Fin n → ℝ)
    {I : Finset (Fin n)} (hI : (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ)) :
    unnormSubvectorLCD α γ μ v ≤ leastCommonDenom α γ (restrictVec I v) := by
  refine csInf_le ⟨0, ?_⟩ ⟨I, hI, rfl⟩
  rintro d ⟨J, _, rfl⟩
  exact leastCommonDenom_nonneg α γ _

/-- Lower bound criterion for `unnormSubvectorLCD α γ μ v` when `0 ≤ μ`. -/
theorem le_unnormSubvectorLCD_of_forall {n : ℕ} {α γ μ B : ℝ} (hμ : 0 ≤ μ)
    (v : Fin n → ℝ)
    (h : ∀ I : Finset (Fin n), (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ) →
      B ≤ leastCommonDenom α γ (restrictVec I v)) :
    B ≤ unnormSubvectorLCD α γ μ v := by
  have huniv : (1 - 2 * μ) * (n : ℝ) ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine le_csInf ⟨_, Finset.univ, huniv, rfl⟩ ?_
  rintro d ⟨I, hI, rfl⟩
  exact h I hI

/-- `unnormSubvectorLCD α γ μ v` is attained at some subset `I` with
`(1 - 2 * μ) * n ≤ I.card` whenever `0 ≤ μ`. -/
theorem unnormSubvectorLCD_exists_min {n : ℕ} {α γ μ : ℝ} (hμ : 0 ≤ μ)
    (v : Fin n → ℝ) :
    ∃ I : Finset (Fin n), (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ) ∧
      unnormSubvectorLCD α γ μ v = leastCommonDenom α γ (restrictVec I v) := by
  let S : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun I ↦ (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ)
  have hSne : S.Nonempty := ⟨Finset.univ, by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_univ, Fintype.card_fin]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
  obtain ⟨I, hIS, hImin⟩ :=
    S.exists_min_image (fun I ↦ leastCommonDenom α γ (restrictVec I v)) hSne
  have hI_mem : (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ) := (Finset.mem_filter.mp hIS).2
  refine ⟨I, hI_mem, le_antisymm (unnormSubvectorLCD_le_of_card_ge α γ μ v hI_mem) ?_⟩
  exact le_unnormSubvectorLCD_of_forall hμ v fun J hJ ↦
    hImin J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)

/-- `unnormSubvectorLCD α γ μ v` is antitone in `α` on `(0, ∞)` when `0 ≤ μ`. -/
theorem unnormSubvectorLCD_anti_left {n : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    (hα : α₁ ≤ α₂) (γ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (v : Fin n → ℝ) :
    unnormSubvectorLCD α₂ γ μ v ≤ unnormSubvectorLCD α₁ γ μ v :=
  le_unnormSubvectorLCD_of_forall hμ v fun _ hI ↦
    (unnormSubvectorLCD_le_of_card_ge α₂ γ μ v hI).trans
      (leastCommonDenom_anti_left hα₁ hα γ _)

/-- `unnormSubvectorLCD α γ μ v` is antitone in `γ` on `(0, ∞)` when `0 ≤ μ`. -/
theorem unnormSubvectorLCD_anti_right {n : ℕ} (α : ℝ) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁)
    (hγ : γ₁ ≤ γ₂) {μ : ℝ} (hμ : 0 ≤ μ) (v : Fin n → ℝ) :
    unnormSubvectorLCD α γ₂ μ v ≤ unnormSubvectorLCD α γ₁ μ v :=
  le_unnormSubvectorLCD_of_forall hμ v fun _ hI ↦
    (unnormSubvectorLCD_le_of_card_ge α γ₂ μ v hI).trans
      (leastCommonDenom_anti_right α hγ₁ hγ _)

/-- `unnormSubvectorLCD α γ μ v` is antitone in `μ` on `[0, ∞)`. -/
theorem unnormSubvectorLCD_anti_mu {n : ℕ} (α γ : ℝ) {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ : μ₁ ≤ μ₂) (v : Fin n → ℝ) :
    unnormSubvectorLCD α γ μ₂ v ≤ unnormSubvectorLCD α γ μ₁ v :=
  le_unnormSubvectorLCD_of_forall hμ₁ v fun _ hI ↦
    unnormSubvectorLCD_le_of_card_ge α γ μ₂ v
      ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hI)

/-- Comparison between normalized `subvectorLCD` and unnormalized `unnormSubvectorLCD` when
`‖v‖₂ ≤ 1`: `subvectorLCD α γ μ v ≤ unnormSubvectorLCD α γ μ v`. -/
theorem subvectorLCD_le_unnormSubvectorLCD {n : ℕ} (α γ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    {v : Fin n → ℝ} (hv : ‖WithLp.toLp 2 v‖ ≤ 1) :
    subvectorLCD α γ μ v ≤ unnormSubvectorLCD α γ μ v := by
  refine le_unnormSubvectorLCD_of_forall hμ v fun I hI ↦
    (subvectorLCD_le_of_card_ge α γ μ v hI).trans ?_
  split_ifs with hz
  · exact leastCommonDenom_nonneg α γ _
  · have hnorm_pos : 0 < ‖WithLp.toLp 2 (restrictVec I v)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    rw [leastCommonDenom_smul_pos α γ (inv_pos.mpr hnorm_pos), inv_inv]
    exact mul_le_of_le_one_left (leastCommonDenom_nonneg α γ _)
      ((norm_restrictVec_le I v).trans hv)

/-- Reverse comparison when every large subvector `v_I` has norm at least `ρ`:
`ρ * unnormSubvectorLCD α γ μ v ≤ subvectorLCD α γ μ v`. -/
theorem mul_unnormSubvectorLCD_le_subvectorLCD {n : ℕ} (α γ : ℝ) {μ ρ : ℝ}
    (hμ : 0 ≤ μ) (hρ : 0 < ρ) {v : Fin n → ℝ}
    (hvI : ∀ I : Finset (Fin n), (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ) →
      ρ ≤ ‖WithLp.toLp 2 (restrictVec I v)‖) :
    ρ * unnormSubvectorLCD α γ μ v ≤ subvectorLCD α γ μ v := by
  refine le_subvectorLCD_of_forall hμ v fun I hI ↦ ?_
  have hnorm_ge := hvI I hI
  have hnorm_pos : 0 < ‖WithLp.toLp 2 (restrictVec I v)‖ := hρ.trans_le hnorm_ge
  simp only [hnorm_pos.ne', ↓reduceIte]
  rw [leastCommonDenom_smul_pos α γ (inv_pos.mpr hnorm_pos), inv_inv]
  exact mul_le_mul hnorm_ge (unnormSubvectorLCD_le_of_card_ge α γ μ v hI)
    (unnormSubvectorLCD_nonneg α γ μ v) hnorm_pos.le

private lemma inter_flat_card_and_norm_ge {n d : ℕ} {μ κ₀ : ℝ} (hn : 0 < n)
    (hμ_lt : μ < (d : ℝ) / (4 * n)) {v : Fin n → ℝ} {D I : Finset (Fin n)}
    (hD_card : D.card = d) (hI_card : (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ))
    (hD_lo : ∀ i ∈ D, κ₀ / Real.sqrt n ≤ |v i|) (hκ₀ : 0 ≤ κ₀) :
    (d : ℝ) / 2 ≤ ((I ∩ D).card : ℝ) ∧
      κ₀ * Real.sqrt ((d : ℝ) / (2 * n)) ≤
        ‖WithLp.toLp 2 (restrictVec (I ∩ D) (restrictVec I v))‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2μ : 2 * μ * (n : ℝ) < (d : ℝ) / 2 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * n)).mp hμ_lt; linarith
  have hID_card : (d : ℝ) / 2 ≤ ((I ∩ D).card : ℝ) := by
    have hunion_r : ((I ∪ D).card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ (I ∪ D)).trans_eq (Fintype.card_fin n)
    have hcast :
        ((I ∪ D).card : ℝ) + ((I ∩ D).card : ℝ) = (I.card : ℝ) + (D.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter I D
    rw [hD_card] at hcast; linarith
  refine ⟨hID_card, le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_⟩
  rw [norm_restrictVec_sq]
  have hterm :
      ∀ i ∈ I ∩ D, κ₀ ^ 2 / (n : ℝ) ≤ (restrictVec I v i) ^ 2 := fun i hi ↦ by
    rcases Finset.mem_inter.mp hi with ⟨hiI, hiD⟩
    simp only [restrictVec_apply, hiI, ↓reduceIte, ← sq_abs (v i)]
    have hsq := pow_le_pow_left₀ (by positivity) (hD_lo i hiD) 2
    rwa [div_pow, Real.sq_sqrt hn_pos.le] at hsq
  calc (κ₀ * Real.sqrt ((d : ℝ) / (2 * n))) ^ 2
      = ((d : ℝ) / 2) * (κ₀ ^ 2 / (n : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    _ ≤ ((I ∩ D).card : ℝ) * (κ₀ ^ 2 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hID_card (by positivity)
    _ = ∑ _i ∈ I ∩ D, (κ₀ ^ 2 / (n : ℝ)) := by simp
    _ ≤ ∑ i ∈ I ∩ D, (restrictVec I v i) ^ 2 := Finset.sum_le_sum hterm

/-- **Flat-subset lower bound on `unnormSubvectorLCD` (`\label{lem:LwO-application}`)**:
if `‖v‖₂ ≤ 1`, `v` has `d` flat coordinates `D` with
`κ₀ / √n ≤ |v i| ≤ κ₁ / √n`, `0 ≤ μ < d / (4 * n)`, and
`0 < γ < κ₀ √(d / (2 * n))`, then
`(2 * κ₁)⁻¹ * √n ≤ unnormSubvectorLCD α γ μ v`. -/
theorem unnormSubvectorLCD_ge_of_flat_subset {n d : ℕ} {α γ μ κ₀ κ₁ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ0 : 0 ≤ μ) (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁)
    (hn : 0 < n) (hd : 0 < d) (hμ_lt : μ < (d : ℝ) / (4 * n))
    (hγ_lt : γ < κ₀ * Real.sqrt ((d : ℝ) / (2 * n)))
    {v : Fin n → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ ≤ 1)
    {D : Finset (Fin n)} (hD_card : D.card = d)
    (hD_flat : ∀ i ∈ D, κ₀ / Real.sqrt n ≤ |v i| ∧ |v i| ≤ κ₁ / Real.sqrt n) :
    (2 * κ₁)⁻¹ * Real.sqrt n ≤ unnormSubvectorLCD α γ μ v := by
  have hsqrtn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  refine le_unnormSubvectorLCD_of_forall hμ0 v fun I hI ↦ ?_
  have hID_norm := (inter_flat_card_and_norm_ge hn hμ_lt hD_card hI
    (fun i hi ↦ (hD_flat i hi).1) hκ₀.le).2
  have hD_norm : γ * ‖WithLp.toLp 2 (restrictVec I v)‖ ≤
      ‖WithLp.toLp 2 (restrictVec (I ∩ D) (restrictVec I v))‖ :=
    (mul_le_of_le_one_right hγ.le ((norm_restrictVec_le I v).trans hv_norm)).trans
      (hγ_lt.le.trans hID_norm)
  have hvI_ne : restrictVec I v ≠ 0 := fun h0 ↦ by
    have hnorm0 : ‖WithLp.toLp 2 (restrictVec (I ∩ D) (restrictVec I v))‖ = 0 := by simp [h0]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    linarith [(by positivity : 0 < κ₀ * Real.sqrt ((d : ℝ) / (2 * n)))]
  have hD_abs : ∀ i ∈ I ∩ D, |restrictVec I v i| ≤ κ₁ / Real.sqrt n := fun i hi ↦ by
    rcases Finset.mem_inter.mp hi with ⟨hiI, hiD⟩
    simp only [restrictVec_apply, hiI, ↓reduceIte]
    exact (hD_flat i hiD).2
  refine le_trans ?_ (inv_two_mul_le_leastCommonDenom_of_restrictVec hα hγ hvI_ne
    (div_pos hκ₁ hsqrtn) hD_abs hD_norm)
  rw [show (2 * (κ₁ / Real.sqrt n))⁻¹ = (2 * κ₁)⁻¹ * Real.sqrt n by
    field_simp [hκ₁.ne', hsqrtn.ne']]

/-- **Flat-subset lower bound on normalized `subvectorLCD`**: under the same flat-coordinate
hypotheses, `(κ₀ / (2 * κ₁)) * Real.sqrt ((d : ℝ) / 2) ≤ subvectorLCD α γ μ v`. -/
theorem subvectorLCD_ge_of_flat_subset {n d : ℕ} {α γ μ κ₀ κ₁ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ0 : 0 ≤ μ) (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁)
    (hn : 0 < n) (hd : 0 < d) (hμ_lt : μ < (d : ℝ) / (4 * n))
    (hγ_lt : γ < κ₀ * Real.sqrt ((d : ℝ) / (2 * n)))
    {v : Fin n → ℝ} (hv_norm : ‖WithLp.toLp 2 v‖ ≤ 1)
    {D : Finset (Fin n)} (hD_card : D.card = d)
    (hD_flat : ∀ i ∈ D, κ₀ / Real.sqrt n ≤ |v i| ∧ |v i| ≤ κ₁ / Real.sqrt n) :
    (κ₀ / (2 * κ₁)) * Real.sqrt ((d : ℝ) / 2) ≤ subvectorLCD α γ μ v := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hρ_pos : 0 < κ₀ * Real.sqrt ((d : ℝ) / (2 * n)) := by positivity
  have h1 := mul_unnormSubvectorLCD_le_subvectorLCD α γ hμ0 hρ_pos fun I hI ↦
    (inter_flat_card_and_norm_ge hn hμ_lt hD_card hI
      (fun i hi ↦ (hD_flat i hi).1) hκ₀.le).2.trans (norm_restrictVec_le _ _)
  have h2 := unnormSubvectorLCD_ge_of_flat_subset hα hγ hμ0 hκ₀ hκ₁ hn hd hμ_lt hγ_lt
    hv_norm hD_card hD_flat
  have hmul : (κ₀ * Real.sqrt ((d : ℝ) / (2 * n))) * ((2 * κ₁)⁻¹ * Real.sqrt n) =
      (κ₀ / (2 * κ₁)) * Real.sqrt ((d : ℝ) / 2) := by
    rw [show (d : ℝ) / (2 * (n : ℝ)) = ((d : ℝ) / 2) / (n : ℝ) by ring,
      Real.sqrt_div (by positivity)]
    field_simp [hκ₁.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  exact hmul ▸ (mul_le_mul_of_nonneg_left h2 hρ_pos.le).trans h1

end SubvectorLCDBounds

/-! ### 2. Finite Gaussian sum bound and Rudelson–Vershynin net `G_ε` -/

section RVNet

/-- A 1D finite Gaussian sum bound: for `a > 0` and any `M : ℕ`,
`∑ k ∈ Icc (-M : ℤ) M, exp (-a * k ^ 2) ≤ 1 + √(π / a)`. -/
theorem sum_Icc_exp_neg_sq_le {a : ℝ} (ha : 0 < a) (M : ℕ) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-a * (k : ℝ) ^ 2) ≤
      1 + Real.sqrt (π / a) := by
  have hint_pos : ∀ k : ℕ, 1 ≤ k → Real.exp (-a * (k : ℝ) ^ 2) ≤
      ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), Real.exp (-a * x ^ 2) := fun k hk ↦ by
    have hcont : Continuous (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) := by fun_prop
    have hmono : ∀ x ∈ Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ),
        Real.exp (-a * (k : ℝ) ^ 2) ≤ Real.exp (-a * x ^ 2) := fun x hx ↦
      Real.exp_le_exp.mpr <| by
        have hsq : x ^ 2 ≤ (k : ℝ) ^ 2 :=
          pow_le_pow_left₀ (le_trans (Nat.cast_nonneg _) hx.1) hx.2 2
        nlinarith
    simpa [intervalIntegral.integral_const, sub_eq_add_neg, Nat.cast_sub hk] using
      intervalIntegral.integral_mono_on (μ := volume) (by exact_mod_cast Nat.sub_le k 1)
        intervalIntegrable_const (hcont.intervalIntegrable _ _) hmono
  have hsum_pos :
      ∑ k ∈ Finset.Icc 1 M, Real.exp (-a * (k : ℝ) ^ 2) ≤ Real.sqrt (π / a) / 2 := by
    have htele : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N,
          ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), Real.exp (-a * x ^ 2) =
        ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-a * x ^ 2) := fun N ↦ by
      induction N with
      | zero => simp
      | succ m ih =>
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih, add_comm]
        exact intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
    have hIoi : ∫ x in (0 : ℝ)..(M : ℝ), Real.exp (-a * x ^ 2) ≤
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) := by
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg M)]
      exact setIntegral_mono_set
        (integrableOn_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 0)
          |>.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (Eventually.of_forall Set.Ioc_subset_Ioi_self)
    have hgauss : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) = Real.sqrt (π / a) / 2 := by
      have hg := integral_gaussian a
      have hpres :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (Homeomorph.neg ℝ).measurableEmbedding (fun x ↦ Real.exp (-a * x ^ 2)) (Set.Iic 0)
      simp only [neg_preimage, neg_Iic, neg_zero] at hpres
      have hIic : ∫ x in Set.Iic (0 : ℝ), Real.exp (-a * x ^ 2) =
          ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) := by
        refine hpres.symm.trans ?_
        rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring_nf
      have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2
      have hadd := setIntegral_union hdisj
        measurableSet_Ioi (integrable_exp_neg_mul_sq ha).integrableOn
        (integrable_exp_neg_mul_sq ha).integrableOn
      rw [Set.Iic_union_Ioi, setIntegral_univ] at hadd; linarith
    exact (Finset.sum_le_sum fun k hk ↦ hint_pos k (Finset.mem_Icc.mp hk).1).trans
      ((htele M) ▸ hIoi.trans hgauss.le)
  let posI := (Finset.Icc 1 M).image (fun k : ℕ ↦ (k : ℤ))
  let negI := (Finset.Icc 1 M).image (fun k : ℕ ↦ -(k : ℤ))
  have hsplit_Icc : Finset.Icc (-(M : ℤ)) (M : ℤ) = insert 0 (posI ∪ negI) := by
    ext z; simp only [posI, negI, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image]
    constructor
    · intro hz; rcases lt_trichotomy z 0 with hz0 | rfl | hz0
      · exact Or.inr (Or.inr ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩)
    · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
  have h0_nmem : (0 : ℤ) ∉ posI ∪ negI := by
    simp only [posI, negI, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or,
      not_exists, not_and]
    constructor <;> intro _ _ _ <;> omega
  have hdisj : Disjoint posI negI := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [posI, negI, Finset.mem_image, Finset.mem_Icc] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, _⟩; omega
  rw [hsplit_Icc, Finset.sum_insert h0_nmem, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  have hneg_eq : ∑ k ∈ Finset.Icc 1 M, Real.exp (-a * ((-(k : ℤ) : ℤ) : ℝ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 M, Real.exp (-a * (k : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
  have hpos_eq : ∑ k ∈ Finset.Icc 1 M, Real.exp (-a * ((k : ℤ) : ℝ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 M, Real.exp (-a * (k : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
  rw [hneg_eq, hpos_eq]
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero]
  linarith

/-- Integer lattice points representing `ℤ^I ⊕ √α ℤ^{I^c}` inside `B_n(0, ε⁻¹)`. -/
def rvLatticePts (α ε : ℝ) {n : ℕ} (I : Finset (Fin n)) : Finset (Fin n → ℤ) :=
  let M : ℕ := Nat.ceil (ε⁻¹ / min 1 (Real.sqrt α)) + 1
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun k ↦
    k ≠ 0 ∧
      ∑ i : Fin n,
        (if i ∈ I then (k i : ℝ) else Real.sqrt α * (k i : ℝ)) ^ 2 ≤ ε⁻¹ ^ 2

/-- Definitional expansion of `ProbabilityTheory.rvLatticePts`. -/
theorem rvLatticePts_def (α ε : ℝ) {n : ℕ} (I : Finset (Fin n)) :
    rvLatticePts α ε I =
      let M : ℕ := Nat.ceil (ε⁻¹ / min 1 (Real.sqrt α)) + 1
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun k ↦
        k ≠ 0 ∧
          ∑ i : Fin n,
            (if i ∈ I then (k i : ℝ) else Real.sqrt α * (k i : ℝ)) ^ 2 ≤ ε⁻¹ ^ 2 := rfl

@[simp, grind =]
theorem mem_rvLatticePts_iff {α ε : ℝ} {n : ℕ} {I : Finset (Fin n)} {k : Fin n → ℤ} :
    k ∈ rvLatticePts α ε I ↔
      (∀ i : Fin n, |k i| ≤ (Nat.ceil (ε⁻¹ / min 1 (Real.sqrt α)) + 1 : ℤ)) ∧
        k ≠ 0 ∧
        ∑ i : Fin n,
          (if i ∈ I then (k i : ℝ) else Real.sqrt α * (k i : ℝ)) ^ 2 ≤ ε⁻¹ ^ 2 := by
  simp only [rvLatticePts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ by have := h1 i; omega, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ by have := h1 i; omega, h2, h3⟩⟩

/-- Embedding of `ℤ^I ⊕ √α ℤ^{I^c}` coordinates into `EuclideanSpace ℝ (Fin n)`. -/
def rvEmbed (α : ℝ) {n : ℕ} (I : Finset (Fin n)) (k : Fin n → ℤ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if i ∈ I then (k i : ℝ) else Real.sqrt α * (k i : ℝ)

/-- Definitional expansion of `ProbabilityTheory.rvEmbed`. -/
theorem rvEmbed_def (α : ℝ) {n : ℕ} (I : Finset (Fin n)) (k : Fin n → ℤ) :
    rvEmbed α I k =
      WithLp.toLp 2 fun i : Fin n ↦
        if i ∈ I then (k i : ℝ) else Real.sqrt α * (k i : ℝ) := rfl

@[simp, grind =]
theorem rvEmbed_apply (α : ℝ) {n : ℕ} (I : Finset (Fin n)) (k : Fin n → ℤ) (i : Fin n) :
    rvEmbed α I k i = if i ∈ I then (k i : ℝ) else Real.sqrt α * (k i : ℝ) := rfl

@[simp, grind =]
theorem rvEmbed_zero (α : ℝ) {n : ℕ} (I : Finset (Fin n)) :
    rvEmbed α I (0 : Fin n → ℤ) = 0 := by ext i; simp

@[simp, grind =]
theorem rvEmbed_neg (α : ℝ) {n : ℕ} (I : Finset (Fin n)) (k : Fin n → ℤ) :
    rvEmbed α I (-k) = -rvEmbed α I k := by
  ext i; simp only [PiLp.neg_apply, rvEmbed_apply, Pi.neg_apply, Int.cast_neg]; split_ifs <;> ring

private lemma rvEmbed_norm_sq {α : ℝ} {n : ℕ} (I : Finset (Fin n)) (k : Fin n → ℤ) :
    ‖rvEmbed α I k‖ ^ 2 =
      ∑ i : Fin n, (if i ∈ I then (k i : ℝ) else Real.sqrt α * (k i : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [rvEmbed, Real.norm_eq_abs]

private lemma rvEmbed_ne_zero {α : ℝ} (hα : 0 < α) {n : ℕ} (I : Finset (Fin n))
    {k : Fin n → ℤ} (hk : k ≠ 0) : rvEmbed α I k ≠ 0 := fun h0 ↦ hk <| by
  ext i
  have hi : rvEmbed α I k i = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h0
  rw [rvEmbed_apply] at hi
  split_ifs at hi with hI
  · exact_mod_cast hi
  · rcases mul_eq_zero.mp hi with h1 | h2
    · exact absurd h1 (Real.sqrt_pos.mpr hα).ne'
    · exact_mod_cast h2

/-- The Rudelson–Vershynin net `G_ε` (`eq:Gepsdef`): union over `|I| ≥ (1 - 2μ)n` of
normalized pts `{p / ‖p‖₂ : p ∈ (ℤ^I ⊕ √α ℤ^{I^c}) ∩ B_n(0, ε⁻¹) \ {0}}`. -/
def rvNet (α μ ε : ℝ) (n : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  let setsI := Finset.univ.filter fun I : Finset (Fin n) ↦ (1 - 2 * μ) * n ≤ I.card
  setsI.biUnion fun I ↦
    (rvLatticePts α ε I).image fun k ↦ ‖rvEmbed α I k‖⁻¹ • rvEmbed α I k

/-- Definitional expansion of `ProbabilityTheory.rvNet`. -/
theorem rvNet_def (α μ ε : ℝ) (n : ℕ) :
    rvNet α μ ε n =
      let setsI := Finset.univ.filter fun I : Finset (Fin n) ↦ (1 - 2 * μ) * n ≤ I.card
      setsI.biUnion fun I ↦
        (rvLatticePts α ε I).image fun k ↦ ‖rvEmbed α I k‖⁻¹ • rvEmbed α I k := rfl

@[simp, grind =]
theorem mem_rvNet_iff {α μ ε : ℝ} {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ rvNet α μ ε n ↔
      ∃ I : Finset (Fin n), (1 - 2 * μ) * n ≤ I.card ∧
        ∃ k ∈ rvLatticePts α ε I, ‖rvEmbed α I k‖⁻¹ • rvEmbed α I k = u := by
  simp only [rvNet_def, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]

private lemma mem_rvNet_of_lattice {α μ ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {n : ℕ}
    {I : Finset (Fin n)} (hI : (1 - 2 * μ) * n ≤ I.card)
    {k : Fin n → ℤ} (hk0 : k ≠ 0) (hk_norm : ‖rvEmbed α I k‖ ≤ ε⁻¹) :
    ‖rvEmbed α I k‖⁻¹ • rvEmbed α I k ∈ rvNet α μ ε n := by
  refine mem_rvNet_iff.mpr ⟨I, hI, k, mem_rvLatticePts_iff.mpr ⟨fun i ↦ ?_, hk0, ?_⟩, rfl⟩
  · have hmin_pos : 0 < min (1 : ℝ) (Real.sqrt α) := lt_min zero_lt_one (Real.sqrt_pos.mpr hα)
    have hcomp : |rvEmbed α I k i| ≤ ε⁻¹ :=
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (rvEmbed α I k) i)).trans hk_norm
    have hk_abs : |(k i : ℝ)| ≤ ε⁻¹ / min 1 (Real.sqrt α) := by
      rw [rvEmbed_apply] at hcomp
      split_ifs at hcomp with hi
      · exact hcomp.trans ((le_div_iff₀ hmin_pos).mpr
          (mul_le_of_le_one_right (inv_pos.mpr hε).le (min_le_left _ _)))
      · have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
        rw [abs_mul, abs_of_pos hsqrt_pos] at hcomp
        exact ((le_div_iff₀ hsqrt_pos).mpr (by linarith)).trans
          (div_le_div_of_nonneg_left (inv_pos.mpr hε).le hmin_pos (min_le_right _ _))
    have hM : ε⁻¹ / min 1 (Real.sqrt α) ≤
        ((Nat.ceil (ε⁻¹ / min 1 (Real.sqrt α)) + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact_mod_cast hk_abs.trans hM
  · rw [← rvEmbed_norm_sq I k]; exact pow_le_pow_left₀ (norm_nonneg _) hk_norm 2

/-- Every point of `rvNet α μ ε n` lies on the Euclidean unit sphere (`0 < α`). -/
theorem mem_rvNet_norm_eq_one {α μ ε : ℝ} (hα : 0 < α) {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ rvNet α μ ε n) : ‖u‖ = 1 := by
  obtain ⟨I, _, k, hk_mem, rfl⟩ := mem_rvNet_iff.mp hu
  have hv0 := rvEmbed_ne_zero hα I (mem_rvLatticePts_iff.mp hk_mem).2.1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]

/-- Approximation of unit vectors with `unnormSubvectorLCD α γ μ v ∈ [(4ε)⁻¹, (2ε)⁻¹]`
by `rvNet` within `16 ε √(α n)` (`\label{lem:RVnetapprox}` Step 1). -/
theorem rvNet_approx {n : ℕ} {α γ μ ε : ℝ} (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 ≤ μ) (hε : 0 < ε) (hε_bd : ε ≤ γ / (4 * Real.sqrt (α * n))) (hn : 0 < n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (hlcd_lo : (4 * ε)⁻¹ ≤ unnormSubvectorLCD α γ μ v)
    (hlcd_hi : unnormSubvectorLCD α γ μ v ≤ (2 * ε)⁻¹) :
    ∃ u ∈ rvNet α μ ε n, ‖u - v‖ ≤ 16 * ε * Real.sqrt (α * n) := by
  obtain ⟨I, hI_card, hI_eq⟩ := unnormSubvectorLCD_exists_min hμ0 (α := α) (γ := γ) v
  set D : ℝ := unnormSubvectorLCD α γ μ v
  have hD_pos : 0 < D := lt_of_lt_of_le (inv_pos.mpr (by positivity)) hlcd_lo
  have hvI_ne : restrictVec I v ≠ 0 := by
    intro h0
    rw [hI_eq, h0, leastCommonDenom_zero α γ] at hlcd_lo
    linarith [inv_pos.mpr (by positivity : 0 < 4 * ε)]
  have hvI_norm_pos : 0 < ‖WithLp.toLp 2 (restrictVec I v)‖ :=
    norm_pos_iff.mpr (fun h0 ↦ hvI_ne (congrArg WithLp.ofLp h0))
  have htorus : torusNorm (D • restrictVec I v) ≤
      min (γ * ‖WithLp.toLp 2 (D • restrictVec I v)‖) (Real.sqrt (α * n)) := by
    rw [hI_eq]
    exact torusNorm_leastCommonDenom_le hα hγ0 hγ1.le hvI_ne
  have hk_raw_ne : ∃ i ∈ I, round (D * v i) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have htorus_eq :
        torusNorm (D • restrictVec I v) = D * ‖WithLp.toLp 2 (restrictVec I v)‖ := by
      rw [torusNorm_def]
      have hsq : ∑ i : Fin n, torusDist ((D • restrictVec I v) i) ^ 2 =
          D ^ 2 * ∑ i : Fin n, ‖restrictVec I v i‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ I
        · simp [torusDist_def, hi, hnone i hi, Real.norm_eq_abs, mul_pow]
        · simp [hi]
      rw [hsq, ← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (restrictVec I v)),
        Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD_pos.le, Real.sqrt_sq (norm_nonneg _)]
    have hle : D * ‖WithLp.toLp 2 (restrictVec I v)‖ ≤
        γ * (D * ‖WithLp.toLp 2 (restrictVec I v)‖) := by
      calc D * ‖WithLp.toLp 2 (restrictVec I v)‖
          = torusNorm (D • restrictVec I v) := htorus_eq.symm
        _ ≤ γ * ‖WithLp.toLp 2 (D • restrictVec I v)‖ := htorus.trans (min_le_left _ _)
        _ = γ * (D * ‖WithLp.toLp 2 (restrictVec I v)‖) := by
            rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hD_pos.le]
    have hpos : 0 < D * ‖WithLp.toLp 2 (restrictVec I v)‖ := mul_pos hD_pos hvI_norm_pos
    nlinarith
  let k : Fin n → ℤ := fun i ↦
    if i ∈ I then round (D * v i) else round (D * v i / Real.sqrt α)
  have hk_ne : k ≠ 0 := by
    obtain ⟨i₀, hi₀, hri₀⟩ := hk_raw_ne
    intro hk0
    have hki := congrFun hk0 i₀
    dsimp [k] at hki; simp only [hi₀, ↓reduceIte] at hki; exact hri₀ hki
  have hk_coord_Ic : ∀ i ∉ I, |D * v i - Real.sqrt α * (k i : ℝ)| ≤ Real.sqrt α / 2 :=
    fun i hi ↦ by
      dsimp [k]; simp only [hi, ↓reduceIte]
      have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
      rw [show D * v i - Real.sqrt α * (round (D * v i / Real.sqrt α) : ℝ) =
          Real.sqrt α * (D * v i / Real.sqrt α - round (D * v i / Real.sqrt α)) by
        field_simp [hsqrt_pos.ne'], abs_mul, abs_of_pos hsqrt_pos]
      exact (mul_le_mul_of_nonneg_left (abs_sub_round _) hsqrt_pos.le).trans_eq (by ring)
  have hkI_sq : ∑ i ∈ I, (D * v i - (k i : ℝ)) ^ 2 ≤ α * n := by
    have h1 : ∑ i ∈ I, (D * v i - (k i : ℝ)) ^ 2 =
        ∑ i ∈ I, torusDist ((D • restrictVec I v) i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by dsimp [k]; simp [hi, torusDist_def, sq_abs]
    have h2 : ∑ i ∈ I, torusDist ((D • restrictVec I v) i) ^ 2 ≤
        torusNorm (D • restrictVec I v) ^ 2 := by
      rw [torusNorm_sq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have h3 : torusNorm (D • restrictVec I v) ^ 2 ≤ α * n :=
      (pow_le_pow_left₀ (torusNorm_nonneg _) (htorus.trans (min_le_right _ _)) 2).trans_eq
        (Real.sq_sqrt (by positivity))
    exact h1 ▸ h2.trans h3
  have hkIc_sq :
      ∑ i ∈ Finset.univ \ I, (D * v i - Real.sqrt α * (k i : ℝ)) ^ 2 ≤ α * n / 4 := by
    have hterm : ∀ i ∈ Finset.univ \ I, (D * v i - Real.sqrt α * (k i : ℝ)) ^ 2 ≤ α / 4 :=
      fun i hi ↦ by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _)
          (hk_coord_Ic i (Finset.mem_sdiff.mp hi).2) 2).trans_eq
            (by rw [div_pow, Real.sq_sqrt hα.le]; norm_num)
    calc ∑ i ∈ Finset.univ \ I, (D * v i - Real.sqrt α * (k i : ℝ)) ^ 2
        ≤ ∑ _i ∈ Finset.univ \ I, α / 4 := Finset.sum_le_sum hterm
      _ ≤ (n : ℝ) * (α / 4) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by
            exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) (by positivity)
      _ = α * n / 4 := by ring
  have hdiff_norm : ‖D • v - rvEmbed α I k‖ ≤ 2 * Real.sqrt (α * n) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hsplit := Finset.sum_sdiff (s₁ := I) (s₂ := Finset.univ) (Finset.subset_univ I)
      (f := fun i : Fin n ↦ ‖(D • v - rvEmbed α I k) i‖ ^ 2)
    have hsub1 :
        ∑ i ∈ I, ‖(D • v - rvEmbed α I k) i‖ ^ 2 =
          ∑ i ∈ I, (D * v i - (k i : ℝ)) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by simp [rvEmbed, hi, Real.norm_eq_abs, sq_abs]
    have hsub2 : ∑ i ∈ Finset.univ \ I, ‖(D • v - rvEmbed α I k) i‖ ^ 2 =
        ∑ i ∈ Finset.univ \ I, (D * v i - Real.sqrt α * (k i : ℝ)) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [rvEmbed, (Finset.mem_sdiff.mp hi).2, Real.norm_eq_abs, sq_abs]
    have han : 0 ≤ α * (n : ℝ) := by positivity
    rw [← hsplit, hsub1, hsub2]
    calc ∑ i ∈ Finset.univ \ I, (D * v i - Real.sqrt α * (k i : ℝ)) ^ 2 +
          ∑ i ∈ I, (D * v i - (k i : ℝ)) ^ 2 ≤ 4 * (α * n) := by linarith
      _ = (2 * Real.sqrt (α * n)) ^ 2 := by rw [mul_pow, Real.sq_sqrt han]; ring
  have hsqrt_an_pos : 0 < Real.sqrt (α * n) :=
    Real.sqrt_pos.mpr (mul_pos hα (Nat.cast_pos.mpr hn))
  have h2sqrt_le : 2 * Real.sqrt (α * n) ≤ (2 * ε)⁻¹ := by
    have h1 : ε * (4 * Real.sqrt (α * n)) ≤ γ := (le_div_iff₀ (by positivity)).mp hε_bd
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]; linarith
  have hDv : ‖D • v‖ = D := by rw [norm_smul, Real.norm_of_nonneg hD_pos.le, hv, mul_one]
  have hp_norm : ‖rvEmbed α I k‖ ≤ ε⁻¹ := by
    calc ‖rvEmbed α I k‖ = ‖D • v - (D • v - rvEmbed α I k)‖ := by abel_nf
      _ ≤ ‖D • v‖ + ‖D • v - rvEmbed α I k‖ := norm_sub_le _ _
      _ ≤ D + 2 * Real.sqrt (α * n) := add_le_add hDv.le hdiff_norm
      _ ≤ (2 * ε)⁻¹ + (2 * ε)⁻¹ := add_le_add hlcd_hi h2sqrt_le
      _ = ε⁻¹ := by field_simp [hε.ne']; ring
  refine ⟨‖rvEmbed α I k‖⁻¹ • rvEmbed α I k,
    mem_rvNet_of_lattice hα hε hI_card hk_ne hp_norm, ?_⟩
  have hp0 : ‖rvEmbed α I k‖ ≠ 0 := norm_ne_zero_iff.mpr (rvEmbed_ne_zero hα I hk_ne)
  have htri : |D - ‖rvEmbed α I k‖| ≤ ‖D • v - rvEmbed α I k‖ := by
    calc |D - ‖rvEmbed α I k‖| = |‖D • v‖ - ‖rvEmbed α I k‖| := by rw [hDv]
      _ ≤ ‖D • v - rvEmbed α I k‖ := abs_norm_sub_norm_le (D • v) (rvEmbed α I k)
  have hnorm_sub : ‖‖rvEmbed α I k‖⁻¹ • rvEmbed α I k - v‖ ≤
      D⁻¹ * (‖rvEmbed α I k - D • v‖ + |D - ‖rvEmbed α I k‖|) := by
    have hsmul : D • (‖rvEmbed α I k‖⁻¹ • rvEmbed α I k - v) =
        (rvEmbed α I k - D • v) +
          (D - ‖rvEmbed α I k‖) • (‖rvEmbed α I k‖⁻¹ • rvEmbed α I k) := by
      rw [smul_sub, smul_smul, smul_smul]
      have hcoef : (1 : ℝ) + (D - ‖rvEmbed α I k‖) * ‖rvEmbed α I k‖⁻¹ =
          D * ‖rvEmbed α I k‖⁻¹ := by field_simp [hp0]; ring
      calc (D * ‖rvEmbed α I k‖⁻¹) • rvEmbed α I k - D • v
          = ((1 : ℝ) + (D - ‖rvEmbed α I k‖) * ‖rvEmbed α I k‖⁻¹) •
              rvEmbed α I k - D • v := by rw [hcoef]
        _ = (rvEmbed α I k - D • v) +
              ((D - ‖rvEmbed α I k‖) * ‖rvEmbed α I k‖⁻¹) • rvEmbed α I k := by
              rw [add_smul, one_smul]; abel
    have hbd1 : ‖D • (‖rvEmbed α I k‖⁻¹ • rvEmbed α I k - v)‖ ≤
        ‖rvEmbed α I k - D • v‖ + |D - ‖rvEmbed α I k‖| := by
      rw [hsmul]
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_smul, Real.norm_eq_abs, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hp0, mul_one]
    rw [norm_smul, Real.norm_of_nonneg hD_pos.le] at hbd1
    exact (by field_simp [hD_pos.ne'] : ‖‖rvEmbed α I k‖⁻¹ • rvEmbed α I k - v‖ =
        D⁻¹ * (D * ‖‖rvEmbed α I k‖⁻¹ • rvEmbed α I k - v‖)).trans_le
      (mul_le_mul_of_nonneg_left hbd1 (inv_nonneg.mpr hD_pos.le))
  have hD_inv : D⁻¹ ≤ 4 * ε := by
    rw [inv_le_iff_one_le_mul₀ hD_pos]
    have := mul_le_mul_of_nonneg_left hlcd_lo (by positivity : 0 ≤ 4 * ε)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  calc ‖‖rvEmbed α I k‖⁻¹ • rvEmbed α I k - v‖
      ≤ D⁻¹ * (‖rvEmbed α I k - D • v‖ + |D - ‖rvEmbed α I k‖|) := hnorm_sub
    _ ≤ D⁻¹ * (‖D • v - rvEmbed α I k‖ + ‖D • v - rvEmbed α I k‖) := by
        rw [norm_sub_rev (rvEmbed α I k) (D • v)]; gcongr
    _ ≤ D⁻¹ * (4 * Real.sqrt (α * n)) := by gcongr; linarith
    _ ≤ (4 * ε) * (4 * Real.sqrt (α * n)) := by gcongr
    _ = 16 * ε * Real.sqrt (α * n) := by ring

/-- Cardinality bound for `G_ε` (`\label{fact:RVnetsize}`):
for `α ∈ (0, 1)`, `K ≥ 1`, and `ε ≤ K n^{-1/2}`,
`|(rvNet α μ ε n)| ≤ (32 K / (α^{2μ} ε √n))^n`. -/
theorem rvNet_card_le {n : ℕ} {α μ ε K : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hK : 1 ≤ K) (hε0 : 0 < ε) (hn : 0 < n) (hε_bd : ε ≤ K / Real.sqrt n) :
    ((rvNet α μ ε n).card : ℝ) ≤ (32 * K / (α ^ (2 * μ) * ε * Real.sqrt n)) ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_n : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hK_εn : 1 ≤ K / (ε * Real.sqrt n) :=
    (one_le_div (mul_pos hε0 hsqrt_n)).mpr ((le_div_iff₀ hsqrt_n).mp hε_bd)
  let setsI := Finset.univ.filter fun I : Finset (Fin n) ↦ (1 - 2 * μ) * n ≤ I.card
  have hcard_union : ((rvNet α μ ε n).card : ℝ) ≤
      ∑ I ∈ setsI, ((rvLatticePts α ε I).card : ℝ) := by
    rw [rvNet_def]
    exact_mod_cast Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
  let s : ℝ := n * ε ^ 2
  have hs_pos : 0 < s := by positivity
  have hsingle_I : ∀ I ∈ setsI, ((rvLatticePts α ε I).card : ℝ) ≤
      Real.exp n * (1 + Real.sqrt (π / s)) ^ I.card *
        (1 + Real.sqrt (π / (s * α))) ^ (n - I.card) := fun I _ ↦ by
    let M : ℕ := Nat.ceil (ε⁻¹ / min 1 (Real.sqrt α)) + 1
    let box : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
    let w : Fin n → ℝ := fun i ↦ if i ∈ I then s else s * α
    have hterm_ge : ∀ k ∈ rvLatticePts α ε I,
        Real.exp (-n) ≤ ∏ i : Fin n, Real.exp (-w i * (k i : ℝ) ^ 2) := fun k hk ↦ by
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      have heq : ∑ i : Fin n, -w i * (k i : ℝ) ^ 2 =
          -(s * ∑ i : Fin n,
            (if i ∈ I then (k i : ℝ) else Real.sqrt α * (k i : ℝ)) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [w]; split_ifs
        · ring
        · rw [mul_pow, Real.sq_sqrt hα0.le]; ring
      rw [heq, neg_le_neg_iff]
      calc s * ∑ i : Fin n, (if i ∈ I then (k i : ℝ) else Real.sqrt α * (k i : ℝ)) ^ 2
          ≤ s * ε⁻¹ ^ 2 := mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hk).2.2 hs_pos.le
        _ = n := by dsimp [s]; field_simp [hε0.ne']
    have hsum_le : ((rvLatticePts α ε I).card : ℝ) * Real.exp (-n) ≤
        ∑ k ∈ box, ∏ i : Fin n, Real.exp (-w i * (k i : ℝ) ^ 2) :=
      (by simp : ((rvLatticePts α ε I).card : ℝ) * Real.exp (-n) =
          ∑ _k ∈ rvLatticePts α ε I, Real.exp (-n)).trans_le <|
        (Finset.sum_le_sum hterm_ge).trans <| Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hprod_sum : ∑ k ∈ box, ∏ i : Fin n, Real.exp (-w i * (k i : ℝ) ^ 2) =
        ∏ i : Fin n,
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-w i * (m : ℝ) ^ 2) :=
      Finset.sum_prod_piFinset (Finset.Icc (-(M : ℤ)) (M : ℤ))
        (fun i (m : ℤ) ↦ Real.exp (-w i * (m : ℝ) ^ 2))
    have hprod_bd : ∏ i : Fin n, ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          Real.exp (-w i * (m : ℝ) ^ 2) ≤
        (1 + Real.sqrt (π / s)) ^ I.card * (1 + Real.sqrt (π / (s * α))) ^ (n - I.card) := by
      have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
        (fun i : Fin n ↦ i ∈ I)
        (fun i : Fin n ↦
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-w i * (m : ℝ) ^ 2))
      have hI_filter : Finset.univ.filter (fun i : Fin n ↦ i ∈ I) = I := by ext; simp
      have hIc_card : (Finset.univ.filter (fun i : Fin n ↦ ¬i ∈ I)).card = n - I.card := by
        rw [Finset.filter_not, Finset.card_sdiff]; simp [Finset.card_univ]
      rw [← hsplit, hI_filter]
      refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        (Real.exp_pos _).le) (by positivity)
      · calc ∏ i ∈ I,
              ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-w i * (m : ℝ) ^ 2)
            ≤ ∏ _i ∈ I, (1 + Real.sqrt (π / s)) := by
              gcongr with i hi; simpa [w, hi] using sum_Icc_exp_neg_sq_le hs_pos M
          _ = (1 + Real.sqrt (π / s)) ^ I.card := Finset.prod_const _
      · calc ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i ∈ I),
              ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-w i * (m : ℝ) ^ 2)
            ≤ ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i ∈ I),
                (1 + Real.sqrt (π / (s * α))) := by
              gcongr with i hi
              simpa [w, (Finset.mem_filter.mp hi).2] using
                sum_Icc_exp_neg_sq_le (mul_pos hs_pos hα0) M
          _ = (1 + Real.sqrt (π / (s * α))) ^
                (Finset.univ.filter (fun i : Fin n ↦ ¬i ∈ I)).card := Finset.prod_const _
          _ = (1 + Real.sqrt (π / (s * α))) ^ (n - I.card) := by rw [hIc_card]
    calc ((rvLatticePts α ε I).card : ℝ)
        = Real.exp n * (((rvLatticePts α ε I).card : ℝ) * Real.exp (-n)) := by
          rw [mul_left_comm, ← Real.exp_add]; simp
      _ ≤ Real.exp n * ((1 + Real.sqrt (π / s)) ^ I.card *
            (1 + Real.sqrt (π / (s * α))) ^ (n - I.card)) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans (hprod_sum ▸ hprod_bd)) (Real.exp_pos _).le
      _ = Real.exp n * (1 + Real.sqrt (π / s)) ^ I.card *
            (1 + Real.sqrt (π / (s * α))) ^ (n - I.card) := by ring
  have hpi : Real.sqrt π < 2 := by
    have h4 : π < 4 := Real.pi_lt_four
    exact (Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith : π < 2 ^ 2)).trans_eq
      (Real.sqrt_sq zero_le_two)
  have h1_s : 1 + Real.sqrt (π / s) ≤ 4 * K / (ε * Real.sqrt n) := by
    have hsqrt_s : Real.sqrt (π / s) = Real.sqrt π / (ε * Real.sqrt n) := by
      rw [Real.sqrt_div Real.pi_pos.le, show s = (ε * Real.sqrt n) ^ 2 by
        dsimp [s]; rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring, Real.sqrt_sq (by positivity)]
    rw [hsqrt_s]
    calc 1 + Real.sqrt π / (ε * Real.sqrt n)
        ≤ K / (ε * Real.sqrt n) + 2 * K / (ε * Real.sqrt n) := by gcongr; linarith
      _ = 3 * K / (ε * Real.sqrt n) := by ring
      _ ≤ 4 * K / (ε * Real.sqrt n) := by gcongr; norm_num
  have h1_sa : 1 + Real.sqrt (π / (s * α)) ≤ 4 * K / (Real.sqrt α * ε * Real.sqrt n) := by
    have hsqrt_sa :
        Real.sqrt (π / (s * α)) = Real.sqrt π / (Real.sqrt α * ε * Real.sqrt n) := by
      rw [Real.sqrt_div Real.pi_pos.le, show s * α = (Real.sqrt α * ε * Real.sqrt n) ^ 2 by
        dsimp [s]; rw [mul_pow, mul_pow, Real.sq_sqrt hα0.le, Real.sq_sqrt hn_pos.le]; ring,
        Real.sqrt_sq (by positivity)]
    have hsqrt_α_lt : Real.sqrt α ≤ 1 := (Real.sqrt_le_sqrt hα1.le).trans_eq Real.sqrt_one
    have h1_le_K : 1 ≤ K / (Real.sqrt α * ε * Real.sqrt n) :=
      (one_le_div (by positivity)).mpr <|
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_α_lt hε0.le)
          hsqrt_n.le).trans (by rw [one_mul]; exact (le_div_iff₀ hsqrt_n).mp hε_bd)
    rw [hsqrt_sa]
    calc 1 + Real.sqrt π / (Real.sqrt α * ε * Real.sqrt n)
        ≤ K / (Real.sqrt α * ε * Real.sqrt n) + 2 * K / (Real.sqrt α * ε * Real.sqrt n) := by
          gcongr; linarith
      _ = 3 * K / (Real.sqrt α * ε * Real.sqrt n) := by ring
      _ ≤ 4 * K / (Real.sqrt α * ε * Real.sqrt n) := by gcongr; norm_num
  have hsingle_bd : ∀ I ∈ setsI, ((rvLatticePts α ε I).card : ℝ) ≤
      (16 * K / (α ^ (2 * μ) * ε * Real.sqrt n)) ^ n := fun I hI ↦ by
    have hI_card : (1 - 2 * μ) * n ≤ I.card := (Finset.mem_filter.mp hI).2
    have hle_I : I.card ≤ n := (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
    have hIc_real : ((n - I.card : ℕ) : ℝ) ≤ 2 * μ * n := by
      rw [Nat.cast_sub hle_I]; linarith
    have h1 : (1 + Real.sqrt (π / s)) ^ I.card *
          (1 + Real.sqrt (π / (s * α))) ^ (n - I.card) ≤
        (4 * K / (ε * Real.sqrt n)) ^ n * (Real.sqrt α)⁻¹ ^ (n - I.card) :=
      calc (1 + Real.sqrt (π / s)) ^ I.card * (1 + Real.sqrt (π / (s * α))) ^ (n - I.card)
          ≤ (4 * K / (ε * Real.sqrt n)) ^ I.card *
              (4 * K / (Real.sqrt α * ε * Real.sqrt n)) ^ (n - I.card) := by gcongr
        _ = (4 * K / (ε * Real.sqrt n)) ^ I.card * ((4 * K / (ε * Real.sqrt n)) ^ (n - I.card) *
              (Real.sqrt α)⁻¹ ^ (n - I.card)) := by
            congr 1; rw [← mul_pow]; congr 1; field_simp [(Real.sqrt_pos.mpr hα0).ne']
        _ = (4 * K / (ε * Real.sqrt n)) ^ n * (Real.sqrt α)⁻¹ ^ (n - I.card) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle_I]
    have hα_inv_bd : (Real.sqrt α)⁻¹ ^ (n - I.card) ≤ (α ^ (-(2 * μ))) ^ n := by
      have hbase : (Real.sqrt α)⁻¹ = α ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hα0.le]
      rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul hα0.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hα0.le]
      refine Real.rpow_le_rpow_of_exponent_ge hα0 hα1.le (by ring_nf; linarith)
    have hexp_n : Real.exp n ≤ 4 ^ n :=
      (by rw [← Real.exp_nat_mul, mul_one] : Real.exp n = (Real.exp 1) ^ n).le.trans <|
        pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) n
    calc ((rvLatticePts α ε I).card : ℝ)
        ≤ Real.exp n * ((1 + Real.sqrt (π / s)) ^ I.card *
            (1 + Real.sqrt (π / (s * α))) ^ (n - I.card)) := by
          simpa [mul_assoc] using hsingle_I I hI
      _ ≤ 4 ^ n * ((4 * K / (ε * Real.sqrt n)) ^ n * (α ^ (-(2 * μ))) ^ n) :=
          mul_le_mul hexp_n (h1.trans (mul_le_mul_of_nonneg_left hα_inv_bd (by positivity)))
            (by positivity) (by positivity)
      _ = (4 * (4 * K / (ε * Real.sqrt n)) * α ^ (-(2 * μ))) ^ n := by
          rw [← mul_pow, ← mul_pow]; ring
      _ = (16 * K / (α ^ (2 * μ) * ε * Real.sqrt n)) ^ n := by
          congr 1; rw [Real.rpow_neg hα0.le]; ring
  have hsetsI_card : (setsI.card : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp [Finset.card_univ])
  calc ((rvNet α μ ε n).card : ℝ)
      ≤ ∑ _I ∈ setsI, (16 * K / (α ^ (2 * μ) * ε * Real.sqrt n)) ^ n :=
        hcard_union.trans (Finset.sum_le_sum hsingle_bd)
    _ ≤ 2 ^ n * (16 * K / (α ^ (2 * μ) * ε * Real.sqrt n)) ^ n := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          mul_le_mul_of_nonneg_right hsetsI_card (by positivity)
    _ = (32 * K / (α ^ (2 * μ) * ε * Real.sqrt n)) ^ n := by rw [← mul_pow]; ring

/-- Internal `32 ε √(α n)`-net `G'_ε ⊆ S'` (`\label{lem:RVnetapprox}`). -/
theorem rvNet_approx_subset {n : ℕ} {α γ μ ε K : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 ≤ μ) (hK : 1 ≤ K)
    (hε0 : 0 < ε) (hε_K : ε ≤ K / Real.sqrt n) (hε_bd : ε ≤ γ / (4 * Real.sqrt (α * n)))
    (hn : 0 < n) (S' : Set (EuclideanSpace ℝ (Fin n)))
    (hS' : ∀ v ∈ S', ‖v‖ = 1 ∧ (4 * ε)⁻¹ ≤ unnormSubvectorLCD α γ μ v ∧
      unnormSubvectorLCD α γ μ v ≤ (2 * ε)⁻¹) :
    ∃ G' : Finset (EuclideanSpace ℝ (Fin n)), (G' : Set (EuclideanSpace ℝ (Fin n))) ⊆ S' ∧
      (G'.card : ℝ) ≤ (32 * K / (α ^ (2 * μ) * ε * Real.sqrt n)) ^ n ∧
      ∀ v ∈ S', ∃ u ∈ G', ‖v - u‖ ≤ 32 * ε * Real.sqrt (α * n) := by
  classical
  let δ : ℝ := 16 * ε * Real.sqrt (α * n)
  let hit (u : EuclideanSpace ℝ (Fin n)) : Prop := ∃ v ∈ S', ‖u - v‖ ≤ δ
  let pick (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
    if h : hit u then h.choose else u
  let G' : Finset (EuclideanSpace ℝ (Fin n)) := ((rvNet α μ ε n).filter hit).image pick
  refine ⟨G', ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    have hu_hit : hit u := (Finset.mem_filter.mp hu).2
    simpa [pick, hu_hit] using hu_hit.choose_spec.1
  · exact (by exact_mod_cast (Finset.card_image_le.trans (Finset.card_filter_le _ _)) :
      (G'.card : ℝ) ≤ (rvNet α μ ε n).card).trans (rvNet_card_le hα0 hα1 hK hε0 hn hε_K)
  · intro v hv
    obtain ⟨hv_norm, hv_lo, hv_hi⟩ := hS' v hv
    obtain ⟨u, hu_net, huv⟩ :=
      rvNet_approx hα0 hγ0 hγ1 hμ0 hε0 hε_bd hn hv_norm hv_lo hv_hi
    have hu_hit : hit u := ⟨v, hv, huv⟩
    refine ⟨pick u, Finset.mem_image_of_mem pick
      (Finset.mem_filter.mpr ⟨hu_net, hu_hit⟩), ?_⟩
    simp only [pick, hu_hit, ↓reduceDIte]
    calc ‖v - hu_hit.choose‖ = ‖(v - u) + (u - hu_hit.choose)‖ := by abel_nf
      _ ≤ ‖u - v‖ + ‖u - hu_hit.choose‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_sub_rev])
      _ ≤ δ + δ := add_le_add huv hu_hit.choose_spec.2
      _ = 32 * ε * Real.sqrt (α * n) := by dsimp [δ]; ring

/-- Positive and negative `[Nontrivial]` witnesses for `rvNet` on `EuclideanSpace ℝ (Fin 2)`:
`WithLp.toLp 2 ![1, 0] ∈ rvNet (1 / 4) (1 / 4) (1 / 2) 2`, whereas
`0 ∉ rvNet (1 / 4) (1 / 4) (1 / 2) 2`. -/
theorem rvNet_nontrivial_witness :
    WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) ∈ rvNet (1 / 4) (1 / 4) (1 / 2) 2 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ rvNet (1 / 4) (1 / 4) (1 / 2) 2 := by
  have hnorm : ‖rvEmbed (1 / 4) Finset.univ (![1, 0] : Fin 2 → ℤ)‖ = 1 := by
    have hsq : ‖rvEmbed (1 / 4) Finset.univ (![1, 0] : Fin 2 → ℤ)‖ ^ 2 = 1 := by
      rw [rvEmbed_norm_sq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (rvEmbed (1 / 4) Finset.univ (![1, 0] : Fin 2 → ℤ))]
  refine ⟨?_, fun h0 ↦ by
    simpa using mem_rvNet_norm_eq_one (by norm_num : (0 : ℝ) < 1 / 4) h0⟩
  have hmem := mem_rvNet_of_lattice (α := 1 / 4) (μ := 1 / 4) (ε := 1 / 2)
    (I := (Finset.univ : Finset (Fin 2))) (k := ![1, 0]) (by norm_num) (by norm_num) (by norm_num)
    (fun h0 ↦ by have := congrFun h0 0; norm_num at this) (by rw [hnorm]; norm_num)
  have heq : ‖rvEmbed (1 / 4) Finset.univ (![1, 0] : Fin 2 → ℤ)‖⁻¹ •
      rvEmbed (1 / 4) Finset.univ (![1, 0] : Fin 2 → ℤ) =
        WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) := by
    rw [hnorm, inv_one, one_smul]; ext i; fin_cases i <;> simp
  rwa [heq] at hmem

end RVNet

end ProbabilityTheory
