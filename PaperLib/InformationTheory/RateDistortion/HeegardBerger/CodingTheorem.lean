module

public import PaperLib.InformationTheory.RateDistortion.HeegardBerger.Basic

import PaperLib.InformationTheory.RateDistortion.HeegardBerger.Achievability
import PaperLib.InformationTheory.RateDistortion.HeegardBerger.Converse
import PaperLib.InformationTheory.RateDistortion.HeegardBerger.SupportBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.OrderClosed

/-!
# Heegard–Berger Source Coding Theorem

Discrete memoryless Heegard–Berger rate–distortion coding theorem when decoder side information may
be absent, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) by
combining achievability, weak single-letterization converse, Carathéodory support reduction,
compact polytope attainment, and right-continuity, together with its standard corollaries and
base-case, hypothesis-sharpness, and joint non-vacuity theorems.

## Main declarations

- Main coding theorem (`InformationTheory`):
  `isLeast_hbFeasibleRates_hbOperationalRateDistortion`
- Corollaries (`InformationTheory`):
  `hbOperationalRateDistortion_eq_hbInfoRateDistortion`, `exists_hbOptimal_encoder`,
  `hbOperationalRateDistortion_le_hbChannelRateNat`
- Base cases, sharpness, and non-vacuity (`InformationTheory`):
  `isLeast_hbFeasibleRates_bool_hamming_half`,
  `not_isLeast_hbFeasibleRates_of_lt_minExpectedDistortion_pos`,
  `exists_bool_heegardBerger_hypotheses`

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### 1. Discrete Memoryless Heegard–Berger Coding Theorem -/

/-- **Heegard–Berger rate–distortion coding theorem** (C. Heegard and T. Berger, "Rate distortion
when side information may be absent," *IEEE Transactions on Information Theory*, vol. 31, no. 6,
pp. 727–734, Nov. 1985, Theorem 1): for any discrete memoryless correlated source $(X, Y)$ with
joint PMF `pXY` on finite alphabets and real-valued single-letter distortion measures `d₁`, `d₂` on
finite nonempty reproduction alphabets, whenever the distortion thresholds `(D₁, D₂)` are feasible
(`minExpectedDistortion (pXY.map Prod.fst) dᵢ ≤ Dᵢ` for `i = 1, 2`), the operational asymptotic
Heegard–Berger rate–distortion function `hbOperationalRateDistortion pXY d₁ d₂ D₁ D₂` is the
minimum (attained least element) of the single-letter feasible rate set
`hbFeasibleRates pXY d₁ d₂ D₁ D₂`. -/
theorem isLeast_hbFeasibleRates_hbOperationalRateDistortion
    {X Y Xhat₁ Xhat₂ : Type*}
    [Fintype X] [Fintype Y] [Fintype Xhat₁] [Fintype Xhat₂]
    [Nonempty Xhat₁] [Nonempty Xhat₂]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ)
    {D₁ D₂ : ℝ}
    (hD₁ : minExpectedDistortion (pXY.map Prod.fst) d₁ ≤ D₁)
    (hD₂ : minExpectedDistortion (pXY.map Prod.fst) d₂ ≤ D₂) :
    IsLeast (hbFeasibleRates pXY d₁ d₂ D₁ D₂)
      (hbOperationalRateDistortion pXY d₁ d₂ D₁ D₂) := by
  have hne : (hbFeasibleRates pXY d₁ d₂ D₁ D₂).Nonempty :=
    hbFeasibleRates_nonempty_of_minExpectedDistortion_le hD₁ hD₂
  have hinfo_least : IsLeast (hbFeasibleRates pXY d₁ d₂ D₁ D₂)
      (hbInfoRateDistortion pXY d₁ d₂ D₁ D₂) :=
    isLeast_hbFeasibleRates pXY d₁ d₂ D₁ D₂ hne
  have hop_le : hbOperationalRateDistortion pXY d₁ d₂ D₁ D₂ ≤
      hbInfoRateDistortion pXY d₁ d₂ D₁ D₂ :=
    hbOperationalRateDistortion_le_hbInfoRateDistortion pXY d₁ d₂ D₁ D₂ hne
  have hach_ne : {R : ℝ | IsHBAchievableRate pXY d₁ d₂ D₁ D₂ R}.Nonempty := by
    obtain ⟨r, hr⟩ := hne
    rw [mem_hbFeasibleRates_iff] at hr
    rcases hr with ⟨_, _, κ, _, _, hadm, rfl⟩
    exact ⟨hbChannelRateNat pXY κ, isHBAchievableRate_of_isHBAdmissible hadm⟩
  have hinfo_le : hbInfoRateDistortion pXY d₁ d₂ D₁ D₂ ≤
      hbOperationalRateDistortion pXY d₁ d₂ D₁ D₂ := by
    rw [hbOperationalRateDistortion_def]
    refine le_csInf hach_ne ?_
    intro R hR
    have htend := tendsto_hbInfoRateDistortion_add pXY d₁ d₂ D₁ D₂ hne
    have hle_k : ∀ k : ℕ, hbInfoRateDistortion pXY d₁ d₂
        (D₁ + 1 / ((k : ℝ) + 1)) (D₂ + 1 / ((k : ℝ) + 1)) ≤ R + 1 / ((k : ℝ) + 1) :=
      fun k ↦ hbInfoRateDistortion_add_le_of_isHBAchievableRate hR (by positivity)
    have hlim_rhs : Filter.Tendsto (fun k : ℕ ↦ R + 1 / ((k : ℝ) + 1))
        Filter.atTop (nhds R) := by
      simpa using (tendsto_const_nhds (x := R)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact le_of_tendsto_of_tendsto' htend hlim_rhs hle_k
  have heq : hbOperationalRateDistortion pXY d₁ d₂ D₁ D₂ =
      hbInfoRateDistortion pXY d₁ d₂ D₁ D₂ := le_antisymm hop_le hinfo_le
  rw [heq]
  exact hinfo_least

/-! ### 2. Standard Corollaries of the Heegard–Berger Coding Theorem -/

/-- Single-letter characterization: under the hypotheses of the Heegard–Berger coding theorem,
the operational rate–distortion function equals the single-letter information rate–distortion
function $R_{\mathrm{op}}(D_1, D_2) = R_{\mathrm{info}}(D_1, D_2)$. -/
theorem hbOperationalRateDistortion_eq_hbInfoRateDistortion
    {X Y Xhat₁ Xhat₂ : Type*}
    [Fintype X] [Fintype Y] [Fintype Xhat₁] [Fintype Xhat₂]
    [Nonempty Xhat₁] [Nonempty Xhat₂]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ)
    {D₁ D₂ : ℝ}
    (hD₁ : minExpectedDistortion (pXY.map Prod.fst) d₁ ≤ D₁)
    (hD₂ : minExpectedDistortion (pXY.map Prod.fst) d₂ ≤ D₂) :
    hbOperationalRateDistortion pXY d₁ d₂ D₁ D₂ =
      hbInfoRateDistortion pXY d₁ d₂ D₁ D₂ := by
  rw [hbInfoRateDistortion_def]
  exact (isLeast_hbFeasibleRates_hbOperationalRateDistortion
    pXY d₁ d₂ hD₁ hD₂).csInf_eq.symm

/-- Attainment of the Heegard–Berger rate–distortion function by a finite auxiliary alphabet pair
and admissible conditional encoder with decoders. -/
theorem exists_hbOptimal_encoder
    {X Y Xhat₁ Xhat₂ : Type*}
    [Fintype X] [Fintype Y] [Fintype Xhat₁] [Fintype Xhat₂]
    [Nonempty Xhat₁] [Nonempty Xhat₂]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ)
    {D₁ D₂ : ℝ}
    (hD₁ : minExpectedDistortion (pXY.map Prod.fst) d₁ ≤ D₁)
    (hD₂ : minExpectedDistortion (pXY.map Prod.fst) d₂ ≤ D₂) :
    ∃ (kW kU : ℕ) (κ : X → PMF (Fin (kW + 1) × Fin (kU + 1)))
      (g₁ : Fin (kW + 1) → Xhat₁) (g₂ : Fin (kW + 1) → Fin (kU + 1) → Y → Xhat₂),
      IsHBAdmissible pXY d₁ d₂ D₁ D₂ κ g₁ g₂ ∧
        hbChannelRateNat pXY κ = hbOperationalRateDistortion pXY d₁ d₂ D₁ D₂ := by
  have hmem := (isLeast_hbFeasibleRates_hbOperationalRateDistortion pXY d₁ d₂ hD₁ hD₂).1
  rw [mem_hbFeasibleRates_iff] at hmem
  rcases hmem with ⟨kW, kU, κ, g₁, g₂, hadm, hr⟩
  exact ⟨kW, kU, κ, g₁, g₂, hadm, hr.symm⟩

/-- Achievability upper bound: any single-letter admissible encoder–decoder tuple on finite
nonempty auxiliary alphabets `(W, U)` upper-bounds `hbOperationalRateDistortion`. -/
theorem hbOperationalRateDistortion_le_hbChannelRateNat
    {X Y W U Xhat₁ Xhat₂ : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Nonempty W] [Fintype U] [Nonempty U]
    [Finite Xhat₁] [Finite Xhat₂] [Nonempty Xhat₁] [Nonempty Xhat₂]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ}
    {D₁ D₂ : ℝ} {κ : X → PMF (W × U)} {g₁ : W → Xhat₁} {g₂ : W → U → Y → Xhat₂}
    (hadm : IsHBAdmissible pXY d₁ d₂ D₁ D₂ κ g₁ g₂) :
    hbOperationalRateDistortion pXY d₁ d₂ D₁ D₂ ≤ hbChannelRateNat pXY κ := by
  have _ : Fintype Xhat₁ := Fintype.ofFinite Xhat₁
  have _ : Fintype Xhat₂ := Fintype.ofFinite Xhat₂
  have ⟨h1, h2⟩ := isHBAdmissible_iff.1 hadm
  have hD₁ : minExpectedDistortion (pXY.map Prod.fst) d₁ ≤ D₁ :=
    (minExpectedDistortion_le_hbExpectedDistortion1 pXY κ d₁ g₁).trans h1
  have hD₂ : minExpectedDistortion (pXY.map Prod.fst) d₂ ≤ D₂ :=
    (minExpectedDistortion_le_hbExpectedDistortion2 pXY κ d₂ g₂).trans h2
  rw [hbOperationalRateDistortion_eq_hbInfoRateDistortion pXY d₁ d₂ hD₁ hD₂]
  exact hbInfoRateDistortion_le_of_isHBAdmissible hadm

/-! ### 3. Unmarked Base Case, Hypothesis Sharpness, and Non-Vacuity Under Standard Lean Axioms -/

private def boolCopyPMF : PMF (Bool × Bool) :=
  (PMF.uniformFintype Bool).map fun x ↦ (x, x)

private lemma boolCopyPMF_map_fst : boolCopyPMF.map Prod.fst = PMF.uniformFintype Bool := by
  rw [boolCopyPMF, PMF.map_comp]
  exact PMF.map_id _

private lemma minExpectedDistortion_bool_hamming :
    minExpectedDistortion (boolCopyPMF.map Prod.fst) (hammingDistortion Bool) = 0 := by
  rw [minExpectedDistortion_def, boolCopyPMF_map_fst]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hinf : Finset.univ.inf' Finset.univ_nonempty (hammingDistortion Bool x) = 0 := by
    apply le_antisymm
    · exact (Finset.inf'_le (hammingDistortion Bool x) (Finset.mem_univ x)).trans_eq
        (hammingDistortion_self Bool x)
    · exact Finset.le_inf' _ _ fun y _ ↦ hammingDistortion_nonneg Bool x y
  rw [hinf, mul_zero]

private lemma constMinDistortion_bool_hamming_le_half :
    constMinDistortion (boolCopyPMF.map Prod.fst) (hammingDistortion Bool) ≤ 1 / 2 := by
  rw [constMinDistortion_def, boolCopyPMF_map_fst]
  refine (Finset.inf'_le
    (fun xh : Bool ↦ ∑ x : Bool, (PMF.uniformFintype Bool x).toReal * hammingDistortion Bool x xh)
    (Finset.mem_univ false)).trans_eq ?_
  simp [PMF.uniformFintype_apply, hammingDistortion_def]

/-- **Unconditional base case under standard Lean axioms**: for a fair binary source with identical
side information (`Y = X`) and Hamming distortions at threshold `D₁ = D₂ = 1 / 2`, the conclusion
of the Heegard–Berger coding theorem holds unconditionally with common rate `0`. -/
theorem isLeast_hbFeasibleRates_bool_hamming_half :
    let pXY : PMF (Bool × Bool) := (PMF.uniformFintype Bool).map fun x ↦ (x, x)
    IsLeast
      (hbFeasibleRates pXY (hammingDistortion Bool) (hammingDistortion Bool) (1 / 2) (1 / 2))
      (hbOperationalRateDistortion pXY (hammingDistortion Bool) (hammingDistortion Bool)
        (1 / 2) (1 / 2)) ∧
      hbOperationalRateDistortion pXY (hammingDistortion Bool) (hammingDistortion Bool)
        (1 / 2) (1 / 2) = 0 ∧
      hbInfoRateDistortion pXY (hammingDistortion Bool) (hammingDistortion Bool)
        (1 / 2) (1 / 2) = 0 := by
  have hle := constMinDistortion_bool_hamming_le_half
  have hop := hbOperationalRateDistortion_eq_zero_of_constMinDistortion_le hle hle
  have hinfo := hbInfoRateDistortion_eq_zero_of_constMinDistortion_le hle hle
  have hleast := isLeast_hbFeasibleRates_zero_of_constMinDistortion_le hle hle
  rw [← hop] at hleast
  exact ⟨hleast, hop, hinfo⟩

/-- **Hypothesis-sharpness counterexample under standard Lean axioms**: dropping the feasibility
hypothesis `minExpectedDistortion (pXY.map Prod.fst) d₁ ≤ D₁` refutes `IsLeast` even when both
distortions are strictly nonnegative (`d₁ ≥ 1`, `d₂ ≥ 0`), both thresholds are strictly positive
(`D₁ = D₂ = 1 / 2`), and the second feasibility bound holds. -/
theorem not_isLeast_hbFeasibleRates_of_lt_minExpectedDistortion_pos :
    let pXY : PMF (Bool × Bool) := (PMF.uniformFintype Bool).map fun x ↦ (x, x)
    let d₁ : Bool → Bool → ℝ := fun x xh ↦ 1 + hammingDistortion Bool x xh
    let d₂ : Bool → Bool → ℝ := hammingDistortion Bool
    (∀ x xh, 0 ≤ d₁ x xh) ∧ (∀ x xh, 0 ≤ d₂ x xh) ∧
      minExpectedDistortion (pXY.map Prod.fst) d₂ ≤ 1 / 2 ∧
      (1 / 2 : ℝ) < minExpectedDistortion (pXY.map Prod.fst) d₁ ∧
      ¬ IsLeast (hbFeasibleRates pXY d₁ d₂ (1 / 2) (1 / 2))
        (hbOperationalRateDistortion pXY d₁ d₂ (1 / 2) (1 / 2)) := by
  intro pXY d₁ d₂
  have hd₁ : ∀ x xh, 0 ≤ d₁ x xh := fun x xh ↦ by
    dsimp [d₁]; linarith [hammingDistortion_nonneg Bool x xh]
  have hd₂ : ∀ x xh, 0 ≤ d₂ x xh := hammingDistortion_nonneg Bool
  have hmin2 : minExpectedDistortion (pXY.map Prod.fst) d₂ ≤ 1 / 2 := by
    change minExpectedDistortion (boolCopyPMF.map Prod.fst) (hammingDistortion Bool) ≤ 1 / 2
    rw [minExpectedDistortion_bool_hamming]; norm_num
  have hmin1 : minExpectedDistortion (pXY.map Prod.fst) d₁ = 1 := by
    change minExpectedDistortion (boolCopyPMF.map Prod.fst) d₁ = 1
    rw [minExpectedDistortion_def, boolCopyPMF_map_fst]
    have hinf : ∀ x : Bool, Finset.univ.inf' Finset.univ_nonempty (d₁ x) = 1 := fun x ↦ by
      apply le_antisymm
      · refine (Finset.inf'_le (d₁ x) (Finset.mem_univ x)).trans_eq ?_
        simp [d₁, hammingDistortion_self]
      · refine Finset.le_inf' _ _ fun y _ ↦ ?_
        dsimp [d₁]; linarith [hammingDistortion_nonneg Bool x y]
    simp_rw [hinf, mul_one, PMF.uniformFintype_apply]
    norm_num
  have hlt : (1 / 2 : ℝ) < minExpectedDistortion (pXY.map Prod.fst) d₁ := by
    rw [hmin1]; norm_num
  have hempty := hbFeasibleRates_eq_empty_of_lt_minExpectedDistortion1
    (d₂ := d₂) (D₂ := 1 / 2) hlt
  refine ⟨hd₁, hd₂, hmin2, hlt, ?_⟩
  intro hleast
  have hmem := hleast.1
  rw [hempty] at hmem
  exact Set.notMem_empty _ hmem

/-- **Joint non-vacuity witness under standard Lean axioms**: on a non-degenerate binary correlated
source with Hamming distortions and interior thresholds `D₁ = D₂ = 1 / 4`, every hypothesis of
`isLeast_hbFeasibleRates_hbOperationalRateDistortion` holds simultaneously. -/
theorem exists_bool_heegardBerger_hypotheses :
    ∃ (pXY : PMF (Bool × Bool)) (d₁ d₂ : Bool → Bool → ℝ) (D₁ D₂ : ℝ),
      (∀ x xh, 0 ≤ d₁ x xh) ∧ (∀ x xh, 0 ≤ d₂ x xh) ∧
      minExpectedDistortion (pXY.map Prod.fst) d₁ ≤ D₁ ∧
      minExpectedDistortion (pXY.map Prod.fst) d₂ ≤ D₂ ∧
      D₁ < constMinDistortion (pXY.map Prod.fst) d₁ ∧
      D₂ < constMinDistortion (pXY.map Prod.fst) d₂ := by
  have hconst : constMinDistortion (boolCopyPMF.map Prod.fst) (hammingDistortion Bool) = 1 / 2 := by
    rw [constMinDistortion_def, boolCopyPMF_map_fst]
    have hval : ∀ xh : Bool,
        ∑ x : Bool, (PMF.uniformFintype Bool x).toReal * hammingDistortion Bool x xh = 1 / 2 := by
      intro xh; cases xh <;> simp [PMF.uniformFintype_apply, hammingDistortion_def]
    simp_rw [hval]
    exact Finset.inf'_const Finset.univ_nonempty (1 / 2 : ℝ)
  refine ⟨boolCopyPMF, hammingDistortion Bool, hammingDistortion Bool, 1 / 4, 1 / 4,
    hammingDistortion_nonneg Bool, hammingDistortion_nonneg Bool, ?_, ?_, ?_, ?_⟩
  · rw [minExpectedDistortion_bool_hamming]; norm_num
  · rw [minExpectedDistortion_bool_hamming]; norm_num
  · rw [hconst]; norm_num
  · rw [hconst]; norm_num

end InformationTheory

end
