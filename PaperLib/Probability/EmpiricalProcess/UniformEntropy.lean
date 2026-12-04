module

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Metric Covering Numbers and Uniform Entropy Integrals

$L^q(Q)$ covering numbers for general measures, finitely supported discrete $L^q$ distances and
covering numbers with their bridge to empirical $L^2$ distances, uniform $L^2$-entropy integrals,
supremum and essential-supremum entropy integrals, comparison and monotonicity inequalities, and a
non-degenerate finite-class witness.

## Main declarations

- `ProbabilityTheory.IsLpNet`, `ProbabilityTheory.lpCoveringNumber`,
  `ProbabilityTheory.lpCoveringNumber_le_supCoveringNumber`:
  $L^q(Q)$ nets, covering numbers, basic order/union API, and comparison with `supCoveringNumber`.
- `ProbabilityTheory.discreteLqDist`, `ProbabilityTheory.IsDiscreteLqNet`,
  `ProbabilityTheory.discreteLqCoveringNumber`,
  `ProbabilityTheory.discreteLqCoveringNumber_le_supCoveringNumber`:
  finitely supported weighted $L^q$ distances and covering numbers without measurability hypotheses.
- `ProbabilityTheory.empiricalSupport`, `ProbabilityTheory.empiricalWeight`,
  `ProbabilityTheory.empiricalL2Dist_eq_discreteLqDist_two`,
  `ProbabilityTheory.externalCoveringNumber_toEmpiricalL2_le_discreteLqCoveringNumber`:
  exact identification of `empiricalL2Dist` with discrete weighted $L^2$ distance and comparison
  of empirical $L^2$ external covering numbers.
- `ProbabilityTheory.discreteL2EntropyIntegral`, `ProbabilityTheory.uniformL2EntropyIntegral`,
  `ProbabilityTheory.supEntropyIntegral`, `ProbabilityTheory.essSupEntropyIntegral`:
  discrete $L^2$, uniform $L^2$, uniform $L^\infty$, and essential-supremum entropy integrals.
- `ProbabilityTheory.uniformL2EntropyIntegral_le_supEntropyIntegral`,
  `ProbabilityTheory.supEntropyIntegral_mono_radius`,
  `ProbabilityTheory.discreteL2EntropyIntegral_mono_radius`,
  `ProbabilityTheory.uniformL2EntropyIntegral_mono_radius`,
  `ProbabilityTheory.integral_div_anti_of_antitoneOn`,
  `ProbabilityTheory.supEntropyIntegral_div_anti`,
  `ProbabilityTheory.discreteL2EntropyIntegral_div_anti`,
  `ProbabilityTheory.uniformL2EntropyIntegral_div_anti`:
  comparison between uniform $L^2$-entropy and $L^\infty$-entropy integrals, monotonicity in the
  radius, and antitonicity of radius-normalized entropy integrals.
- `ProbabilityTheory.exists_nontrivial_uniformL2EntropyIntegral_witness`:
  non-degenerate witness on `Bool` with strictly positive uniform $L^2$-entropy integral.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. $L^q(Q)$ Covering Numbers -/
section LpCovering

/-- A finite set `𝒩 : Finset (α → ℝ)` is an $L^q(Q)$ `ε`-net for `ℱ` if every `f ∈ ℱ` lies within
`ENNReal.ofReal ε` in $L^q(Q)$-seminorm of some `g ∈ 𝒩`. -/
def IsLpNet {α : Type*} [MeasurableSpace α] (Q : Measure α) (q : ℝ≥0∞) (ε : ℝ)
    (ℱ : Set (α → ℝ)) (𝒩 : Finset (α → ℝ)) : Prop :=
  ∀ f ∈ ℱ, ∃ g ∈ 𝒩, eLpNorm (f - g) q Q ≤ ENNReal.ofReal ε

/-- Definitional expansion of `IsLpNet`. -/
lemma isLpNet_def {α : Type*} [MeasurableSpace α] (Q : Measure α) (q : ℝ≥0∞) (ε : ℝ)
    (ℱ : Set (α → ℝ)) (𝒩 : Finset (α → ℝ)) :
    IsLpNet Q q ε ℱ 𝒩 = (∀ f ∈ ℱ, ∃ g ∈ 𝒩, eLpNorm (f - g) q Q ≤ ENNReal.ofReal ε) := by
  rfl

/-- Characterization of `IsLpNet`. -/
@[simp, grind =]
theorem isLpNet_iff {α : Type*} [MeasurableSpace α] {Q : Measure α} {q : ℝ≥0∞} {ε : ℝ}
    {ℱ : Set (α → ℝ)} {𝒩 : Finset (α → ℝ)} :
    IsLpNet Q q ε ℱ 𝒩 ↔ ∀ f ∈ ℱ, ∃ g ∈ 𝒩, eLpNorm (f - g) q Q ≤ ENNReal.ofReal ε := Iff.rfl

/-- An $L^q(Q)$ `ε₁`-net is also an `ε₂`-net for `ε₁ ≤ ε₂`. -/
theorem IsLpNet.mono_eps {α : Type*} [MeasurableSpace α] {Q : Measure α} {q : ℝ≥0∞}
    {ε₁ ε₂ : ℝ} {ℱ : Set (α → ℝ)} {𝒩 : Finset (α → ℝ)}
    (h : IsLpNet Q q ε₁ ℱ 𝒩) (hle : ε₁ ≤ ε₂) : IsLpNet Q q ε₂ ℱ 𝒩 :=
  fun f hf ↦ let ⟨g, hg, hd⟩ := h f hf; ⟨g, hg, hd.trans (ENNReal.ofReal_le_ofReal hle)⟩

/-- An $L^q(Q)$ `ε`-net for `𝒢` covers every subset `ℱ ⊆ 𝒢`. -/
theorem IsLpNet.mono_set {α : Type*} [MeasurableSpace α] {Q : Measure α} {q : ℝ≥0∞} {ε : ℝ}
    {ℱ 𝒢 : Set (α → ℝ)} {𝒩 : Finset (α → ℝ)}
    (h : IsLpNet Q q ε 𝒢 𝒩) (hsub : ℱ ⊆ 𝒢) : IsLpNet Q q ε ℱ 𝒩 :=
  fun f hf ↦ h f (hsub hf)

/-- The $L^q(Q)$ `ε`-covering number of `ℱ`, valued in `ℕ∞`. -/
def lpCoveringNumber {α : Type*} [MeasurableSpace α] (Q : Measure α) (q : ℝ≥0∞) (ε : ℝ)
    (ℱ : Set (α → ℝ)) : ℕ∞ :=
  ⨅ (𝒩 : Finset (α → ℝ)) (_ : IsLpNet Q q ε ℱ 𝒩), (𝒩.card : ℕ∞)

/-- Definitional expansion of `lpCoveringNumber`. -/
lemma lpCoveringNumber_def {α : Type*} [MeasurableSpace α] (Q : Measure α) (q : ℝ≥0∞) (ε : ℝ)
    (ℱ : Set (α → ℝ)) :
    lpCoveringNumber Q q ε ℱ =
      ⨅ (𝒩 : Finset (α → ℝ)) (_ : IsLpNet Q q ε ℱ 𝒩), (𝒩.card : ℕ∞) := by
  rfl

/-- The $L^q(Q)$ covering number of the empty class is `0`. -/
@[simp]
theorem lpCoveringNumber_empty {α : Type*} [MeasurableSpace α] (Q : Measure α) (q : ℝ≥0∞)
    (ε : ℝ) : lpCoveringNumber Q q ε (∅ : Set (α → ℝ)) = 0 :=
  le_antisymm ((iInf₂_le (∅ : Finset (α → ℝ)) fun _ hf ↦ False.elim hf).trans (by simp))
    (OrderBot.bot_le _)

/-- Every $L^q(Q)$ `ε`-net bounds `lpCoveringNumber Q q ε ℱ` above by its cardinality. -/
theorem IsLpNet.lpCoveringNumber_le_card {α : Type*} [MeasurableSpace α] {Q : Measure α}
    {q : ℝ≥0∞} {ε : ℝ} {ℱ : Set (α → ℝ)} {𝒩 : Finset (α → ℝ)}
    (h : IsLpNet Q q ε ℱ 𝒩) : lpCoveringNumber Q q ε ℱ ≤ (𝒩.card : ℕ∞) :=
  iInf₂_le 𝒩 h

/-- `lpCoveringNumber Q q ε ℱ = 0` if and only if `ℱ = ∅`. -/
@[simp]
theorem lpCoveringNumber_eq_zero {α : Type*} [MeasurableSpace α] {Q : Measure α} {q : ℝ≥0∞}
    {ε : ℝ} {ℱ : Set (α → ℝ)} : lpCoveringNumber Q q ε ℱ = 0 ↔ ℱ = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ lpCoveringNumber_empty Q q ε⟩
  by_contra hne
  obtain ⟨f, hf⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have h1 : (1 : ℕ∞) ≤ lpCoveringNumber Q q ε ℱ := le_iInf₂ fun 𝒩 h𝒩 ↦ by
    obtain ⟨g, hg, _⟩ := h𝒩 f hf
    exact_mod_cast Finset.card_pos.mpr ⟨g, hg⟩
  rw [h] at h1
  exact not_lt_of_ge h1 (by decide)

/-- `0 < lpCoveringNumber Q q ε ℱ` if and only if `ℱ.Nonempty`. -/
@[simp]
theorem lpCoveringNumber_pos_iff {α : Type*} [MeasurableSpace α] {Q : Measure α} {q : ℝ≥0∞}
    {ε : ℝ} {ℱ : Set (α → ℝ)} : 0 < lpCoveringNumber Q q ε ℱ ↔ ℱ.Nonempty := by
  rw [pos_iff_ne_zero, ne_eq, lpCoveringNumber_eq_zero, Set.nonempty_iff_ne_empty]

/-- The $L^q(Q)$ covering number of a singleton class is `1`. -/
@[simp]
theorem lpCoveringNumber_singleton {α : Type*} [MeasurableSpace α] (Q : Measure α) (q : ℝ≥0∞)
    (ε : ℝ) (f : α → ℝ) : lpCoveringNumber Q q ε ({f} : Set (α → ℝ)) = 1 := by
  refine le_antisymm ?_ (le_iInf₂ fun 𝒩 h𝒩 ↦ ?_)
  · refine (IsLpNet.lpCoveringNumber_le_card (𝒩 := {f}) fun g hg ↦ ?_).trans (by simp)
    rw [mem_singleton_iff.mp hg]
    exact ⟨f, Finset.mem_singleton_self _, by simp⟩
  · obtain ⟨g, hg, _⟩ := h𝒩 f (mem_singleton f)
    exact_mod_cast Finset.card_pos.mpr ⟨g, hg⟩

/-- Antitonicity of `lpCoveringNumber` in the radius `ε`. -/
theorem lpCoveringNumber_anti {α : Type*} [MeasurableSpace α] (Q : Measure α) (q : ℝ≥0∞)
    {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂) (ℱ : Set (α → ℝ)) :
    lpCoveringNumber Q q ε₂ ℱ ≤ lpCoveringNumber Q q ε₁ ℱ :=
  le_iInf₂ fun _ h𝒩 ↦ (h𝒩.mono_eps hle).lpCoveringNumber_le_card

/-- Monotonicity of `lpCoveringNumber` in the function class `ℱ`. -/
theorem lpCoveringNumber_mono_set {α : Type*} [MeasurableSpace α] (Q : Measure α) (q : ℝ≥0∞)
    (ε : ℝ) {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) :
    lpCoveringNumber Q q ε ℱ ≤ lpCoveringNumber Q q ε 𝒢 :=
  le_iInf₂ fun _ h𝒩 ↦ (h𝒩.mono_set hsub).lpCoveringNumber_le_card

/-- Subadditivity of `lpCoveringNumber` under binary unions. -/
theorem lpCoveringNumber_union_le {α : Type*} [MeasurableSpace α] (Q : Measure α) (q : ℝ≥0∞)
    (ε : ℝ) (ℱ 𝒢 : Set (α → ℝ)) :
    lpCoveringNumber Q q ε (ℱ ∪ 𝒢) ≤ lpCoveringNumber Q q ε ℱ + lpCoveringNumber Q q ε 𝒢 := by
  classical
  rw [lpCoveringNumber_def Q q ε ℱ, ENat.iInf₂_add]
  refine le_iInf₂ fun 𝒩₁ h𝒩₁ ↦ ?_
  rw [lpCoveringNumber_def Q q ε 𝒢, ENat.add_iInf₂]
  refine le_iInf₂ fun 𝒩₂ h𝒩₂ ↦ ?_
  have hnet : IsLpNet Q q ε (ℱ ∪ 𝒢) (𝒩₁ ∪ 𝒩₂) := by
    rintro f (hf | hg)
    · obtain ⟨g, hg, hd⟩ := h𝒩₁ f hf
      exact ⟨g, Finset.mem_union_left _ hg, hd⟩
    · obtain ⟨g, hg, hd⟩ := h𝒩₂ f hg
      exact ⟨g, Finset.mem_union_right _ hg, hd⟩
  exact hnet.lpCoveringNumber_le_card.trans (mod_cast Finset.card_union_le 𝒩₁ 𝒩₂)

private lemma exists_ae_essSup_of_bdd {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] {Ω : Set α} {B : Set (α → ℝ)} (hBne : B.Nonempty)
    {M : ℝ} (hBmeas : ∀ h ∈ B, AEStronglyMeasurable h Q)
    (hBbdd : ∀ h ∈ B, ∀ x, |h x| ≤ M) {ψ : α → ℝ} (hψ : ∀ h ∈ B, ∀ x ∈ Ω, h x ≤ ψ x) :
    ∃ u : α → ℝ, AEStronglyMeasurable u Q ∧
      (∀ h ∈ B, ∀ᵐ x ∂Q, h x ≤ u x) ∧ (∀ x ∈ Ω, u x ≤ ψ x) := by
  classical
  let C : Set (α → ℝ) := {k | ∃ (S : Finset (α → ℝ)) (hS : S.Nonempty),
    (∀ h ∈ S, h ∈ B) ∧ k = fun x ↦ S.sup' hS (fun h ↦ h x)}
  have hB_sub_C : ∀ h ∈ B, h ∈ C := fun h hh ↦
    ⟨{h}, Finset.singleton_nonempty h, by simpa using hh, by ext x; simp⟩
  have hC_max : ∀ {k₁ k₂}, k₁ ∈ C → k₂ ∈ C → (fun x ↦ max (k₁ x) (k₂ x)) ∈ C := by
    rintro k₁ k₂ ⟨S₁, hS₁, hSB₁, rfl⟩ ⟨S₂, hS₂, hSB₂, rfl⟩
    refine ⟨S₁ ∪ S₂, hS₁.mono Finset.subset_union_left, ?_, ?_⟩
    · rintro h hh
      rcases Finset.mem_union.mp hh with h1 | h2
      · exact hSB₁ h h1
      · exact hSB₂ h h2
    · ext x
      exact (Finset.sup'_union hS₁ hS₂ (fun h : α → ℝ ↦ h x)).symm
  have hC_meas : ∀ {k}, k ∈ C → AEStronglyMeasurable k Q := by
    have hsup_meas : ∀ (S : Finset (α → ℝ)) (hS : S.Nonempty), (∀ h ∈ S, h ∈ B) →
        AEStronglyMeasurable (fun x ↦ S.sup' hS (fun h ↦ h x)) Q := by
      intro S hS
      induction hS using Finset.Nonempty.cons_induction with
      | singleton a =>
        intro hSB; simpa using hBmeas a (hSB a (Finset.mem_singleton_self a))
      | cons a s ha hs ih =>
        intro hSB
        have hsup : (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun h ↦ h x)) =
            fun x ↦ max (a x) (s.sup' hs (fun h ↦ h x)) := by
          ext x; exact Finset.sup'_cons hs (fun h : α → ℝ ↦ h x)
        rw [hsup]
        exact (hBmeas a (hSB a (Finset.mem_cons_self a s))).sup
          (ih fun h hh ↦ hSB h (Finset.mem_cons_of_mem hh))
    rintro k ⟨S, hS, hSB, rfl⟩
    exact hsup_meas S hS hSB
  have hC_bdd : ∀ {k}, k ∈ C → ∀ x, |k x| ≤ M := by
    rintro k ⟨S, hS, hSB, rfl⟩ x
    obtain ⟨h₀, hh₀⟩ := id hS
    refine abs_le.mpr ⟨?_, Finset.sup'_le hS _ fun h hh ↦ (abs_le.mp (hBbdd h (hSB h hh) x)).2⟩
    exact (abs_le.mp (hBbdd h₀ (hSB h₀ hh₀) x)).1.trans (Finset.le_sup' (fun h : α → ℝ ↦ h x) hh₀)
  have hC_int : ∀ {k}, k ∈ C → Integrable k Q := fun hk ↦
    Integrable.of_bound (hC_meas hk) M (ae_of_all Q fun x ↦ by
      rw [Real.norm_eq_abs]; exact hC_bdd hk x)
  have hC_le_ψ : ∀ {k}, k ∈ C → ∀ x ∈ Ω, k x ≤ ψ x := by
    rintro k ⟨S, hS, hSB, rfl⟩ x hx
    exact Finset.sup'_le hS _ fun h hh ↦ hψ h (hSB h hh) x hx
  have hC_int_le_M : ∀ {k}, k ∈ C → ∫ x, k x ∂Q ≤ M := fun hk ↦
    (integral_mono (hC_int hk) (integrable_const M) fun x ↦ (abs_le.mp (hC_bdd hk x)).2).trans_eq
      (by simp)
  let I : Set ℝ := (fun k ↦ ∫ x, k x ∂Q) '' C
  obtain ⟨h₀, hh₀⟩ := hBne
  have hIne : I.Nonempty := ⟨∫ x, h₀ x ∂Q, h₀, hB_sub_C h₀ hh₀, rfl⟩
  have hIbdd : BddAbove I := ⟨M, by rintro _ ⟨k, hk, rfl⟩; exact hC_int_le_M hk⟩
  let m : ℝ := sSup I
  have hex_k : ∀ n : ℕ, ∃ k ∈ C, m - 1 / ((n : ℝ) + 1) < ∫ x, k x ∂Q := fun n ↦ by
    have hlt : m - 1 / ((n : ℝ) + 1) < m := sub_lt_self m (by positivity)
    obtain ⟨y, ⟨k, hk, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hIne hlt
    exact ⟨k, hk, hy⟩
  choose k hk_mem hk_gt using hex_k
  let uSeq : ℕ → (α → ℝ) := Nat.rec (k 0) fun n prev x ↦ max (prev x) (k (n + 1) x)
  have hu_mem : ∀ n, uSeq n ∈ C := fun n ↦ by
    induction n with
    | zero => exact hk_mem 0
    | succ n ih => exact hC_max ih (hk_mem (n + 1))
  have hk_le_u : ∀ n x, k n x ≤ uSeq n x := fun n x ↦ by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hu_mono : ∀ x, Monotone (fun n ↦ uSeq n x) := fun x ↦
    monotone_nat_of_le_succ fun n ↦ le_max_left _ _
  let u : α → ℝ := fun x ↦ ⨆ n, uSeq n x
  have hu_tendsto : ∀ x, Tendsto (fun n ↦ uSeq n x) atTop (nhds (u x)) := fun x ↦
    tendsto_atTop_ciSup (hu_mono x) ⟨M, by
      rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hC_bdd (hu_mem n) x)).2⟩
  have hu_meas : AEStronglyMeasurable u Q :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hC_meas (hu_mem n)) (ae_of_all Q hu_tendsto)
  have hu_bdd : ∀ x, |u x| ≤ M := fun x ↦ by
    have hmem : u x ∈ Icc (-M) M := isClosed_Icc.mem_of_tendsto (hu_tendsto x)
      (Eventually.of_forall fun n ↦ abs_le.mp (hC_bdd (hu_mem n) x))
    exact abs_le.mpr hmem
  have hu_int : Integrable u Q := Integrable.of_bound hu_meas M
    (ae_of_all Q fun x ↦ by rw [Real.norm_eq_abs]; exact hu_bdd x)
  have hint_tendsto : Tendsto (fun n ↦ ∫ x, uSeq n x ∂Q) atTop (nhds (∫ x, u x ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M) (fun n ↦ hC_meas (hu_mem n))
      (integrable_const M)
      (fun n ↦ ae_of_all Q fun x ↦ by rw [Real.norm_eq_abs]; exact hC_bdd (hu_mem n) x)
      (ae_of_all Q hu_tendsto)
  have hint_eq_m : ∫ x, u x ∂Q = m := by
    have hlow : ∀ n : ℕ, m - 1 / ((n : ℝ) + 1) ≤ ∫ x, uSeq n x ∂Q := fun n ↦
      (hk_gt n).le.trans (integral_mono (hC_int (hk_mem n)) (hC_int (hu_mem n)) (hk_le_u n))
    have hhigh : ∀ n : ℕ, ∫ x, uSeq n x ∂Q ≤ m := fun n ↦
      le_csSup hIbdd ⟨uSeq n, hu_mem n, rfl⟩
    have hlow_lim : Tendsto (fun n : ℕ ↦ m - 1 / ((n : ℝ) + 1)) atTop (nhds m) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 := (tendsto_const_nhds (x := m)).sub h1
      rwa [sub_zero] at h2
    exact tendsto_nhds_unique hint_tendsto
      (tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds hlow hhigh)
  refine ⟨u, hu_meas, fun h hh ↦ ?_, fun x hx ↦ ciSup_le fun n ↦ hC_le_ψ (hu_mem n) x hx⟩
  have hmax_mem : ∀ n, (fun x ↦ max (uSeq n x) (h x)) ∈ C := fun n ↦
    hC_max (hu_mem n) (hB_sub_C h hh)
  have hmax_tendsto : ∀ x, Tendsto (fun n ↦ max (uSeq n x) (h x)) atTop (nhds (max (u x) (h x))) :=
    fun x ↦ (hu_tendsto x).max tendsto_const_nhds
  have hmax_int_tendsto :
      Tendsto (fun n ↦ ∫ x, max (uSeq n x) (h x) ∂Q) atTop (nhds (∫ x, max (u x) (h x) ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M) (fun n ↦ hC_meas (hmax_mem n))
      (integrable_const M)
      (fun n ↦ ae_of_all Q fun x ↦ by rw [Real.norm_eq_abs]; exact hC_bdd (hmax_mem n) x)
      (ae_of_all Q hmax_tendsto)
  have hmax_le_m : ∫ x, max (u x) (h x) ∂Q ≤ m :=
    le_of_tendsto hmax_int_tendsto
      (Eventually.of_forall fun n ↦ le_csSup hIbdd ⟨_, hmax_mem n, rfl⟩)
  have hmax_int : Integrable (fun x ↦ max (u x) (h x)) Q :=
    Integrable.of_bound (hu_meas.sup (hBmeas h hh)) M (ae_of_all Q fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(abs_le.mp (hu_bdd x)).1.trans (le_max_left _ _),
        max_le (abs_le.mp (hu_bdd x)).2 (abs_le.mp (hBbdd h hh x)).2⟩)
  have hdiff_zero : ∫ x, (max (u x) (h x) - u x) ∂Q = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun x ↦ sub_nonneg.mpr (le_max_left _ _))
    rw [integral_sub hmax_int hu_int, hint_eq_m]
    linarith
  have hae_zero : (fun x ↦ max (u x) (h x) - u x) =ᵐ[Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all Q fun x ↦ sub_nonneg.mpr (le_max_left _ _))
      (hmax_int.sub hu_int)).mp hdiff_zero
  filter_upwards [hae_zero] with x hx
  have hmax_eq : max (u x) (h x) = u x := sub_eq_zero.mp hx
  exact (le_max_right (u x) (h x)).trans_eq hmax_eq

/-- For any probability measure `Q` supported on `Ω` (`Q Ωᶜ = 0`), any `q : ℝ≥0∞`, and any class
`ℱ` of `Q`-a.e. strongly measurable functions, the $L^q(Q)$ covering number is bounded above by
the `Ω`-uniform covering number. -/
theorem lpCoveringNumber_le_supCoveringNumber {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] {Ω : Set α} (hΩ : Q Ωᶜ = 0) (q : ℝ≥0∞) {ε : ℝ} (hε : 0 ≤ ε)
    {ℱ : Set (α → ℝ)} (hmeas : ∀ f ∈ ℱ, AEStronglyMeasurable f Q) :
    lpCoveringNumber Q q ε ℱ ≤ supCoveringNumber Ω ε ℱ := by
  classical
  refine le_iInf₂ fun 𝒩 h𝒩 ↦ ?_
  have hex_rep : ∀ g : α → ℝ, ∃ g' : α → ℝ, AEStronglyMeasurable g' Q ∧
      ∀ f ∈ ℱ, (∀ x ∈ Ω, |f x - g x| ≤ ε) → ∀ᵐ x ∂Q, |f x - g' x| ≤ ε := by
    intro g
    let A : Set (α → ℝ) := {f ∈ ℱ | ∀ x ∈ Ω, |f x - g x| ≤ ε}
    by_cases hAne : A.Nonempty
    · obtain ⟨f₀, hf₀⟩ := hAne
      let clamp : (α → ℝ) → (α → ℝ) := fun h x ↦ max (-(2 * ε)) (min (2 * ε) (h x))
      let B : Set (α → ℝ) := (fun f ↦ clamp (f - f₀)) '' A
      have hBne : B.Nonempty := ⟨clamp (f₀ - f₀), f₀, hf₀, rfl⟩
      have hBmeas : ∀ h ∈ B, AEStronglyMeasurable h Q := by
        rintro _ ⟨f, hf, rfl⟩
        exact aestronglyMeasurable_const.sup
          (aestronglyMeasurable_const.inf ((hmeas f hf.1).sub (hmeas f₀ hf₀.1)))
      have hBbdd : ∀ h ∈ B, ∀ x, |h x| ≤ 2 * ε := by
        rintro _ ⟨f, _, rfl⟩ x
        refine abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      have hclamp_eq : ∀ f ∈ A, ∀ x ∈ Ω, clamp (f - f₀) x = f x - f₀ x := fun f hf x hx ↦ by
        have htri : |f x - f₀ x| ≤ 2 * ε := by
          have h1 := hf.2 x hx
          have h2 := hf₀.2 x hx
          have := abs_sub_le (f x) (g x) (f₀ x)
          rw [abs_sub_comm (g x) (f₀ x)] at this
          linarith
        have hle := abs_le.mp htri
        simp only [clamp, Pi.sub_apply, min_eq_right hle.2, max_eq_right hle.1]
      have hψu : ∀ h ∈ B, ∀ x ∈ Ω, h x ≤ g x + ε - f₀ x := by
        rintro _ ⟨f, hf, rfl⟩ x hx
        dsimp only
        rw [hclamp_eq f hf x hx]
        linarith [(abs_le.mp (hf.2 x hx)).2]
      obtain ⟨u, hu_meas, hu_ge, hu_le⟩ :=
        exists_ae_essSup_of_bdd Q hBne hBmeas hBbdd hψu
      let Bneg : Set (α → ℝ) := (fun h ↦ -h) '' B
      have hBneg_ne : Bneg.Nonempty := hBne.image _
      have hBneg_meas : ∀ h ∈ Bneg, AEStronglyMeasurable h Q := by
        rintro _ ⟨h, hh, rfl⟩; exact (hBmeas h hh).neg
      have hBneg_bdd : ∀ h ∈ Bneg, ∀ x, |h x| ≤ 2 * ε := by
        rintro _ ⟨h, hh, rfl⟩ x; simpa using hBbdd h hh x
      have hψv : ∀ h ∈ Bneg, ∀ x ∈ Ω, h x ≤ f₀ x - g x + ε := by
        rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩ x hx
        simp only [Pi.neg_apply, hclamp_eq f hf x hx]
        linarith [(abs_le.mp (hf.2 x hx)).1]
      obtain ⟨v, hv_meas, hv_ge, hv_le⟩ :=
        exists_ae_essSup_of_bdd Q hBneg_ne hBneg_meas hBneg_bdd hψv
      let g' : α → ℝ := fun x ↦ f₀ x + (u x - v x) / 2
      have hg'_meas : AEStronglyMeasurable g' Q := by
        have hdiv : (fun x ↦ (u x - v x) / 2) = fun x ↦ (u x - v x) * 2⁻¹ := by
          ext x; exact div_eq_mul_inv _ _
        exact (hmeas f₀ hf₀.1).add (hdiv ▸ (hu_meas.sub hv_meas).mul_const (2 : ℝ)⁻¹)
      refine ⟨g', hg'_meas, fun f hf hfg ↦ ?_⟩
      have hfA : f ∈ A := ⟨hf, hfg⟩
      have h1 := hu_ge (clamp (f - f₀)) ⟨f, hfA, rfl⟩
      have h2 := hv_ge (-clamp (f - f₀)) ⟨clamp (f - f₀), ⟨f, hfA, rfl⟩, rfl⟩
      filter_upwards [ae_iff.mpr hΩ, h1, h2] with x hx hu_x hv_x
      have heq := hclamp_eq f hfA x hx
      rw [heq] at hu_x
      simp only [Pi.neg_apply, heq] at hv_x
      have huv : u x + v x ≤ 2 * ε := by linarith [hu_le x hx, hv_le x hx]
      exact abs_le.mpr ⟨by dsimp [g']; linarith, by dsimp [g']; linarith⟩
    · refine ⟨0, aestronglyMeasurable_const, fun f hf hfg ↦ False.elim (hAne ⟨f, hf, hfg⟩)⟩
  choose rep hrep_meas hrep_bd using hex_rep
  have hnet : IsLpNet Q q ε ℱ (𝒩.image rep) := by
    intro f hf
    obtain ⟨g, hg, hfg⟩ := h𝒩 f hf
    refine ⟨rep g, Finset.mem_image_of_mem rep hg, ?_⟩
    have hae : ∀ᵐ x ∂Q, ‖(f - rep g) x‖ ≤ ε := by
      filter_upwards [hrep_bd g f hf hfg] with x hx
      simpa [Real.norm_eq_abs] using hx
    have hle := eLpNorm_le_of_ae_bound ((hmeas f hf).sub (hrep_meas g)) hae (p := q)
    simpa [measure_univ] using hle
  exact hnet.lpCoveringNumber_le_card.trans (mod_cast Finset.card_image_le)

end LpCovering

/-! ### 2. Discrete Weighted $L^q$ Distances and Covering Numbers -/
section DiscreteLq

/-- Weighted $L^q$ distance between `f` and `g` on a finite support `s : Finset α` with
nonnegative weights `w : α → ℝ≥0`. -/
def discreteLqDist {α : Type*} (s : Finset α) (w : α → ℝ≥0) (q : ℝ) (f g : α → ℝ) : ℝ :=
  (∑ a ∈ s, (w a : ℝ) * |f a - g a| ^ q) ^ (1 / q)

/-- Definitional expansion of `discreteLqDist`. -/
lemma discreteLqDist_def {α : Type*} (s : Finset α) (w : α → ℝ≥0) (q : ℝ) (f g : α → ℝ) :
    discreteLqDist s w q f g = (∑ a ∈ s, (w a : ℝ) * |f a - g a| ^ q) ^ (1 / q) := by
  rfl

/-- `discreteLqDist` is always nonnegative. -/
theorem discreteLqDist_nonneg {α : Type*} (s : Finset α) (w : α → ℝ≥0) (q : ℝ) (f g : α → ℝ) :
    0 ≤ discreteLqDist s w q f g := by
  rw [discreteLqDist_def]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ ↦
    mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)) _

/-- The weighted $L^q$ distance from `f` to itself vanishes for `0 < q`. -/
@[simp]
theorem discreteLqDist_self {α : Type*} (s : Finset α) (w : α → ℝ≥0) {q : ℝ} (hq : 0 < q)
    (f : α → ℝ) : discreteLqDist s w q f f = 0 := by
  rw [discreteLqDist_def]
  simp [hq.ne', Real.zero_rpow]

/-- Symmetry of `discreteLqDist`. -/
theorem discreteLqDist_comm {α : Type*} (s : Finset α) (w : α → ℝ≥0) (q : ℝ) (f g : α → ℝ) :
    discreteLqDist s w q f g = discreteLqDist s w q g f := by
  simp_rw [discreteLqDist_def, abs_sub_comm]

/-- A uniform pointwise bound `ε` on `s` bounds `discreteLqDist s w q f g` whenever `0 < q` and
the weights `w` sum to `1` on `s`. -/
theorem discreteLqDist_le_sup {α : Type*} {s : Finset α} {w : α → ℝ≥0} {q : ℝ} (hq : 0 < q)
    (hw : ∑ a ∈ s, w a = 1) {f g : α → ℝ} {ε : ℝ} (hbd : ∀ a ∈ s, |f a - g a| ≤ ε) :
    discreteLqDist s w q f g ≤ ε := by
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hw
    simp at hw
  obtain ⟨a₀, ha₀⟩ := hs_ne
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hbd a₀ ha₀)
  have hw_real : ∑ a ∈ s, (w a : ℝ) = 1 := by exact_mod_cast hw
  rw [discreteLqDist_def]
  have hsum : ∑ a ∈ s, (w a : ℝ) * |f a - g a| ^ q ≤ ε ^ q := by
    calc ∑ a ∈ s, (w a : ℝ) * |f a - g a| ^ q
        ≤ ∑ a ∈ s, (w a : ℝ) * ε ^ q := Finset.sum_le_sum fun a ha ↦
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) (hbd a ha) hq.le) (NNReal.coe_nonneg _)
      _ = (∑ a ∈ s, (w a : ℝ)) * ε ^ q := (Finset.sum_mul _ _ _).symm
      _ = ε ^ q := by rw [hw_real, one_mul]
  have hsum_nn : 0 ≤ ∑ a ∈ s, (w a : ℝ) * |f a - g a| ^ q :=
    Finset.sum_nonneg fun a _ ↦
      mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  calc (∑ a ∈ s, (w a : ℝ) * |f a - g a| ^ q) ^ (1 / q)
      ≤ (ε ^ q) ^ (1 / q) := Real.rpow_le_rpow hsum_nn hsum (by positivity)
    _ = ε := by rw [← Real.rpow_mul hε, mul_one_div_cancel hq.ne', Real.rpow_one]

/-- A finite set `𝒩 : Finset (α → ℝ)` is a discrete weighted $L^q$ `ε`-net for `ℱ` if every
`f ∈ ℱ` lies within `discreteLqDist s w q` distance `ε` of some `g ∈ 𝒩`. -/
def IsDiscreteLqNet {α : Type*} (s : Finset α) (w : α → ℝ≥0) (q ε : ℝ)
    (ℱ : Set (α → ℝ)) (𝒩 : Finset (α → ℝ)) : Prop :=
  ∀ f ∈ ℱ, ∃ g ∈ 𝒩, discreteLqDist s w q f g ≤ ε

/-- Definitional expansion of `IsDiscreteLqNet`. -/
lemma isDiscreteLqNet_def {α : Type*} (s : Finset α) (w : α → ℝ≥0) (q ε : ℝ)
    (ℱ : Set (α → ℝ)) (𝒩 : Finset (α → ℝ)) :
    IsDiscreteLqNet s w q ε ℱ 𝒩 = (∀ f ∈ ℱ, ∃ g ∈ 𝒩, discreteLqDist s w q f g ≤ ε) := by
  rfl

/-- Characterization of `IsDiscreteLqNet`. -/
@[simp, grind =]
theorem isDiscreteLqNet_iff {α : Type*} {s : Finset α} {w : α → ℝ≥0} {q ε : ℝ}
    {ℱ : Set (α → ℝ)} {𝒩 : Finset (α → ℝ)} :
    IsDiscreteLqNet s w q ε ℱ 𝒩 ↔ ∀ f ∈ ℱ, ∃ g ∈ 𝒩, discreteLqDist s w q f g ≤ ε := Iff.rfl

/-- A discrete $L^q$ `ε₁`-net is also an `ε₂`-net for `ε₁ ≤ ε₂`. -/
theorem IsDiscreteLqNet.mono_eps {α : Type*} {s : Finset α} {w : α → ℝ≥0} {q ε₁ ε₂ : ℝ}
    {ℱ : Set (α → ℝ)} {𝒩 : Finset (α → ℝ)}
    (h : IsDiscreteLqNet s w q ε₁ ℱ 𝒩) (hle : ε₁ ≤ ε₂) : IsDiscreteLqNet s w q ε₂ ℱ 𝒩 :=
  fun f hf ↦ let ⟨g, hg, hd⟩ := h f hf; ⟨g, hg, hd.trans hle⟩

/-- A discrete $L^q$ `ε`-net for `𝒢` covers every subset `ℱ ⊆ 𝒢`. -/
theorem IsDiscreteLqNet.mono_set {α : Type*} {s : Finset α} {w : α → ℝ≥0} {q ε : ℝ}
    {ℱ 𝒢 : Set (α → ℝ)} {𝒩 : Finset (α → ℝ)}
    (h : IsDiscreteLqNet s w q ε 𝒢 𝒩) (hsub : ℱ ⊆ 𝒢) : IsDiscreteLqNet s w q ε ℱ 𝒩 :=
  fun f hf ↦ h f (hsub hf)

/-- The discrete weighted $L^q$ `ε`-covering number of `ℱ`, valued in `ℕ∞`. -/
def discreteLqCoveringNumber {α : Type*} (s : Finset α) (w : α → ℝ≥0) (q ε : ℝ)
    (ℱ : Set (α → ℝ)) : ℕ∞ :=
  ⨅ (𝒩 : Finset (α → ℝ)) (_ : IsDiscreteLqNet s w q ε ℱ 𝒩), (𝒩.card : ℕ∞)

/-- Definitional expansion of `discreteLqCoveringNumber`. -/
lemma discreteLqCoveringNumber_def {α : Type*} (s : Finset α) (w : α → ℝ≥0) (q ε : ℝ)
    (ℱ : Set (α → ℝ)) :
    discreteLqCoveringNumber s w q ε ℱ =
      ⨅ (𝒩 : Finset (α → ℝ)) (_ : IsDiscreteLqNet s w q ε ℱ 𝒩), (𝒩.card : ℕ∞) := by
  rfl

/-- The discrete $L^q$ covering number of the empty class is `0`. -/
@[simp]
theorem discreteLqCoveringNumber_empty {α : Type*} (s : Finset α) (w : α → ℝ≥0) (q ε : ℝ) :
    discreteLqCoveringNumber s w q ε (∅ : Set (α → ℝ)) = 0 :=
  le_antisymm ((iInf₂_le (∅ : Finset (α → ℝ)) fun _ hf ↦ False.elim hf).trans (by simp))
    (OrderBot.bot_le _)

/-- Every discrete $L^q$ `ε`-net bounds `discreteLqCoveringNumber` above by its cardinality. -/
theorem IsDiscreteLqNet.discreteLqCoveringNumber_le_card {α : Type*} {s : Finset α} {w : α → ℝ≥0}
    {q ε : ℝ} {ℱ : Set (α → ℝ)} {𝒩 : Finset (α → ℝ)}
    (h : IsDiscreteLqNet s w q ε ℱ 𝒩) : discreteLqCoveringNumber s w q ε ℱ ≤ (𝒩.card : ℕ∞) :=
  iInf₂_le 𝒩 h

/-- `discreteLqCoveringNumber s w q ε ℱ = 0` if and only if `ℱ = ∅`. -/
@[simp]
theorem discreteLqCoveringNumber_eq_zero {α : Type*} {s : Finset α} {w : α → ℝ≥0} {q ε : ℝ}
    {ℱ : Set (α → ℝ)} : discreteLqCoveringNumber s w q ε ℱ = 0 ↔ ℱ = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ discreteLqCoveringNumber_empty s w q ε⟩
  by_contra hne
  obtain ⟨f, hf⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have h1 : (1 : ℕ∞) ≤ discreteLqCoveringNumber s w q ε ℱ := le_iInf₂ fun 𝒩 h𝒩 ↦ by
    obtain ⟨g, hg, _⟩ := h𝒩 f hf
    exact_mod_cast Finset.card_pos.mpr ⟨g, hg⟩
  rw [h] at h1
  exact not_lt_of_ge h1 (by decide)

/-- `0 < discreteLqCoveringNumber s w q ε ℱ` if and only if `ℱ.Nonempty`. -/
@[simp]
theorem discreteLqCoveringNumber_pos_iff {α : Type*} {s : Finset α} {w : α → ℝ≥0} {q ε : ℝ}
    {ℱ : Set (α → ℝ)} : 0 < discreteLqCoveringNumber s w q ε ℱ ↔ ℱ.Nonempty := by
  rw [pos_iff_ne_zero, ne_eq, discreteLqCoveringNumber_eq_zero, Set.nonempty_iff_ne_empty]

/-- The discrete $L^q$ covering number of a singleton class for `0 < q` and `0 ≤ ε` is `1`. -/
@[simp]
theorem discreteLqCoveringNumber_singleton {α : Type*} (s : Finset α) (w : α → ℝ≥0)
    {q ε : ℝ} (hq : 0 < q) (hε : 0 ≤ ε) (f : α → ℝ) :
    discreteLqCoveringNumber s w q ε ({f} : Set (α → ℝ)) = 1 := by
  refine le_antisymm ?_ (le_iInf₂ fun 𝒩 h𝒩 ↦ ?_)
  · refine (IsDiscreteLqNet.discreteLqCoveringNumber_le_card (𝒩 := {f}) fun g hg ↦ ?_).trans
      (by simp)
    rw [mem_singleton_iff.mp hg]
    exact ⟨f, Finset.mem_singleton_self _, by simpa [discreteLqDist_self s w hq f] using hε⟩
  · obtain ⟨g, hg, _⟩ := h𝒩 f (mem_singleton f)
    exact_mod_cast Finset.card_pos.mpr ⟨g, hg⟩

/-- Antitonicity of `discreteLqCoveringNumber` in the radius `ε`. -/
theorem discreteLqCoveringNumber_anti {α : Type*} (s : Finset α) (w : α → ℝ≥0) (q : ℝ)
    {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂) (ℱ : Set (α → ℝ)) :
    discreteLqCoveringNumber s w q ε₂ ℱ ≤ discreteLqCoveringNumber s w q ε₁ ℱ :=
  le_iInf₂ fun _ h𝒩 ↦ (h𝒩.mono_eps hle).discreteLqCoveringNumber_le_card

/-- Monotonicity of `discreteLqCoveringNumber` in the function class `ℱ`. -/
theorem discreteLqCoveringNumber_mono_set {α : Type*} (s : Finset α) (w : α → ℝ≥0) (q ε : ℝ)
    {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) :
    discreteLqCoveringNumber s w q ε ℱ ≤ discreteLqCoveringNumber s w q ε 𝒢 :=
  le_iInf₂ fun _ h𝒩 ↦ (h𝒩.mono_set hsub).discreteLqCoveringNumber_le_card

/-- Subadditivity of `discreteLqCoveringNumber` under binary unions. -/
theorem discreteLqCoveringNumber_union_le {α : Type*} (s : Finset α) (w : α → ℝ≥0) (q ε : ℝ)
    (ℱ 𝒢 : Set (α → ℝ)) :
    discreteLqCoveringNumber s w q ε (ℱ ∪ 𝒢) ≤
      discreteLqCoveringNumber s w q ε ℱ + discreteLqCoveringNumber s w q ε 𝒢 := by
  classical
  rw [discreteLqCoveringNumber_def s w q ε ℱ, ENat.iInf₂_add]
  refine le_iInf₂ fun 𝒩₁ h𝒩₁ ↦ ?_
  rw [discreteLqCoveringNumber_def s w q ε 𝒢, ENat.add_iInf₂]
  refine le_iInf₂ fun 𝒩₂ h𝒩₂ ↦ ?_
  have hnet : IsDiscreteLqNet s w q ε (ℱ ∪ 𝒢) (𝒩₁ ∪ 𝒩₂) := by
    rintro f (hf | hg)
    · obtain ⟨g, hg, hd⟩ := h𝒩₁ f hf
      exact ⟨g, Finset.mem_union_left _ hg, hd⟩
    · obtain ⟨g, hg, hd⟩ := h𝒩₂ f hg
      exact ⟨g, Finset.mem_union_right _ hg, hd⟩
  exact hnet.discreteLqCoveringNumber_le_card.trans (mod_cast Finset.card_union_le 𝒩₁ 𝒩₂)

/-- Every discrete probability-weighted $L^q$ covering number supported in `Ω` is bounded above by
the `Ω`-uniform covering number. -/
theorem discreteLqCoveringNumber_le_supCoveringNumber {α : Type*} {Ω : Set α} {s : Finset α}
    (hs : ∀ a ∈ s, a ∈ Ω) {w : α → ℝ≥0} (hw : ∑ a ∈ s, w a = 1) {q ε : ℝ} (hq : 0 < q)
    (ℱ : Set (α → ℝ)) :
    discreteLqCoveringNumber s w q ε ℱ ≤ supCoveringNumber Ω ε ℱ := by
  refine le_iInf₂ fun 𝒩 h𝒩 ↦ ?_
  refine IsDiscreteLqNet.discreteLqCoveringNumber_le_card (𝒩 := 𝒩) fun f hf ↦ ?_
  obtain ⟨g, hg, hbd⟩ := h𝒩 f hf
  exact ⟨g, hg, discreteLqDist_le_sup hq hw fun a ha ↦ hbd a (hs a ha)⟩

/-- The finite support of a finite sample `x : κ → α`. -/
def empiricalSupport {α κ : Type*} [Fintype κ] (x : κ → α) : Finset α :=
  let _ := Classical.decEq α
  Finset.univ.image x

/-- Definitional expansion of `empiricalSupport`. -/
lemma empiricalSupport_def {α κ : Type*} [Fintype κ] (x : κ → α) :
    empiricalSupport x = (let _ := Classical.decEq α; Finset.univ.image x) := by
  rfl

/-- Membership characterization of `empiricalSupport`. -/
@[simp, grind =]
theorem mem_empiricalSupport {α κ : Type*} [Fintype κ] (x : κ → α) (a : α) :
    a ∈ empiricalSupport x ↔ ∃ i : κ, x i = a := by
  rw [empiricalSupport_def]
  let _ := Classical.decEq α
  simp

/-- The empirical probability weight of `a : α` under a finite sample `x : κ → α`. -/
def empiricalWeight {α κ : Type*} [Fintype κ] (x : κ → α) (a : α) : ℝ≥0 :=
  let _ := Classical.decEq α
  ((Finset.univ.filter fun i : κ ↦ x i = a).card : ℝ≥0) / (Fintype.card κ : ℝ≥0)

/-- Definitional expansion of `empiricalWeight`. -/
lemma empiricalWeight_def {α κ : Type*} [Fintype κ] (x : κ → α) (a : α) :
    empiricalWeight x a =
      (let _ := Classical.decEq α;
        ((Finset.univ.filter fun i : κ ↦ x i = a).card : ℝ≥0) / (Fintype.card κ : ℝ≥0)) := by
  rfl

/-- The empirical weights of a nonempty finite sample sum to `1` over `empiricalSupport x`. -/
theorem sum_empiricalWeight {α κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → α) :
    ∑ a ∈ empiricalSupport x, empiricalWeight x a = 1 := by
  rw [empiricalSupport_def]
  simp_rw [empiricalWeight_def]
  let _ := Classical.decEq α
  rw [← Finset.sum_div]
  have hcard : ∑ a ∈ Finset.univ.image x, (Finset.univ.filter fun i : κ ↦ x i = a).card =
      Fintype.card κ := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset κ))
      (t := Finset.univ.image x) (f := x) (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))
    simpa using h.symm
  have hcast : ∑ a ∈ Finset.univ.image x, ((Finset.univ.filter fun i : κ ↦ x i = a).card : ℝ≥0) =
      (Fintype.card κ : ℝ≥0) := by exact_mod_cast hcard
  rw [hcast, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- The empirical $L^2$ distance `empiricalL2Dist x` coincides with the discrete weighted $L^2$
distance on `empiricalSupport x` with weights `empiricalWeight x`. -/
theorem empiricalL2Dist_eq_discreteLqDist_two {α κ : Type*} [Fintype κ] (x : κ → α)
    (f g : α → ℝ) :
    empiricalL2Dist x f g = discreteLqDist (empiricalSupport x) (empiricalWeight x) 2 f g := by
  rw [empiricalL2Dist_def, empiricalExpectation_def, discreteLqDist_def, Real.sqrt_eq_rpow]
  congr 1
  rw [empiricalSupport_def]
  simp_rw [empiricalWeight_def]
  let _ := Classical.decEq α
  have hfib : ∑ i : κ, (f (x i) - g (x i)) ^ 2 =
      ∑ a ∈ Finset.univ.image x,
        ((Finset.univ.filter fun i : κ ↦ x i = a).card : ℝ) * (f a - g a) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset κ))
      (t := Finset.univ.image x) (g := x)
      (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hconst : ∑ i ∈ Finset.univ.filter (fun i : κ ↦ x i = a), (f (x i) - g (x i)) ^ 2 =
        ∑ _i ∈ Finset.univ.filter (fun i : κ ↦ x i = a), (f a - g a) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsq : |f a - g a| ^ (2 : ℝ) = (f a - g a) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hsq]
  push_cast
  ring

/-- The external covering number in `EmpiricalL2 x` is bounded above by the corresponding discrete
$L^2$ covering number. -/
theorem externalCoveringNumber_toEmpiricalL2_le_discreteLqCoveringNumber {α κ : Type*}
    [Fintype κ] (x : κ → α) {ε : ℝ} (hε : 0 ≤ ε) (ℱ : Set (α → ℝ)) :
    Metric.externalCoveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ) ≤
      discreteLqCoveringNumber (empiricalSupport x) (empiricalWeight x) 2 ε ℱ := by
  classical
  refine le_iInf₂ fun 𝒩 h𝒩 ↦ ?_
  have hC : Metric.IsCover (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ)
      ((𝒩.image (toEmpiricalL2 x) : Finset (EmpiricalL2 x)) : Set (EmpiricalL2 x)) := by
    refine Metric.isCover_iff_subset_iUnion_closedBall.mpr fun _ ⟨f, hf, hEq⟩ ↦ ?_
    subst hEq
    obtain ⟨g, hg, hbd⟩ := h𝒩 f hf
    refine Set.mem_iUnion₂.mpr
      ⟨toEmpiricalL2 x g, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg), ?_⟩
    rw [Metric.mem_closedBall, dist_toEmpiricalL2, empiricalL2Dist_eq_discreteLqDist_two,
      Real.coe_toNNReal ε hε]
    exact hbd
  refine (Metric.IsCover.externalCoveringNumber_le_encard hC).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_image_le

end DiscreteLq

/-! ### 3. Uniform $L^2$-Entropy and $L^\infty$-Entropy Integrals -/
section EntropyIntegrals

/-- Discrete weighted $L^2$-entropy integral of `ℱ` over `(0, δ]`. -/
def discreteL2EntropyIntegral {α : Type*} (s : Finset α) (w : α → ℝ≥0) (δ : ℝ)
    (ℱ : Set (α → ℝ)) : ℝ :=
  ∫ ε in Set.Ioc 0 δ, √(Real.log ((discreteLqCoveringNumber s w 2 ε ℱ).toNat : ℝ))

/-- Definitional expansion of `discreteL2EntropyIntegral`. -/
lemma discreteL2EntropyIntegral_def {α : Type*} (s : Finset α) (w : α → ℝ≥0) (δ : ℝ)
    (ℱ : Set (α → ℝ)) :
    discreteL2EntropyIntegral s w δ ℱ =
      ∫ ε in Set.Ioc 0 δ, √(Real.log ((discreteLqCoveringNumber s w 2 ε ℱ).toNat : ℝ)) := by
  rfl

/-- The discrete $L^2$-entropy integral of the empty class is `0`. -/
@[simp]
theorem discreteL2EntropyIntegral_empty {α : Type*} (s : Finset α) (w : α → ℝ≥0) (δ : ℝ) :
    discreteL2EntropyIntegral s w δ (∅ : Set (α → ℝ)) = 0 := by
  simp [discreteL2EntropyIntegral_def]

/-- The discrete $L^2$-entropy integral vanishes for `δ ≤ 0`. -/
theorem discreteL2EntropyIntegral_of_nonpos {α : Type*} (s : Finset α) (w : α → ℝ≥0)
    {δ : ℝ} (hδ : δ ≤ 0) (ℱ : Set (α → ℝ)) :
    discreteL2EntropyIntegral s w δ ℱ = 0 := by
  rw [discreteL2EntropyIntegral_def, Set.Ioc_eq_empty_of_le hδ, setIntegral_empty]

/-- The discrete $L^2$-entropy integral is always nonnegative. -/
theorem discreteL2EntropyIntegral_nonneg {α : Type*} (s : Finset α) (w : α → ℝ≥0) (δ : ℝ)
    (ℱ : Set (α → ℝ)) : 0 ≤ discreteL2EntropyIntegral s w δ ℱ :=
  setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.sqrt_nonneg _

/-- Uniform $L^2$-entropy integral $\mathcal{J}_2(\delta, \mathcal{F})$ on `Ω`: supremum of
`discreteL2EntropyIntegral s w δ ℱ` over all finitely supported probability measures on `Ω`. -/
def uniformL2EntropyIntegral {α : Type*} (Ω : Set α) (δ : ℝ) (ℱ : Set (α → ℝ)) : ℝ :=
  sSup {I : ℝ | ∃ (s : Finset α) (w : α → ℝ≥0),
    (∀ a ∈ s, a ∈ Ω) ∧ ∑ a ∈ s, w a = 1 ∧ I = discreteL2EntropyIntegral s w δ ℱ}

/-- Definitional expansion of `uniformL2EntropyIntegral`. -/
lemma uniformL2EntropyIntegral_def {α : Type*} (Ω : Set α) (δ : ℝ) (ℱ : Set (α → ℝ)) :
    uniformL2EntropyIntegral Ω δ ℱ =
      sSup {I : ℝ | ∃ (s : Finset α) (w : α → ℝ≥0),
        (∀ a ∈ s, a ∈ Ω) ∧ ∑ a ∈ s, w a = 1 ∧ I = discreteL2EntropyIntegral s w δ ℱ} := by
  rfl

/-- The uniform $L^2$-entropy integral is always nonnegative. -/
theorem uniformL2EntropyIntegral_nonneg {α : Type*} (Ω : Set α) (δ : ℝ) (ℱ : Set (α → ℝ)) :
    0 ≤ uniformL2EntropyIntegral Ω δ ℱ := by
  rw [uniformL2EntropyIntegral_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨s, w, _, _, rfl⟩
  exact discreteL2EntropyIntegral_nonneg s w δ ℱ

/-- The uniform $L^2$-entropy integral of the empty class is `0`. -/
@[simp]
theorem uniformL2EntropyIntegral_empty {α : Type*} (Ω : Set α) (δ : ℝ) :
    uniformL2EntropyIntegral Ω δ (∅ : Set (α → ℝ)) = 0 := by
  refine le_antisymm ?_ (uniformL2EntropyIntegral_nonneg Ω δ ∅)
  rw [uniformL2EntropyIntegral_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨s, w, _, _, rfl⟩
  simp

/-- The uniform $L^2$-entropy integral vanishes for `δ ≤ 0`. -/
theorem uniformL2EntropyIntegral_of_nonpos {α : Type*} (Ω : Set α) {δ : ℝ} (hδ : δ ≤ 0)
    (ℱ : Set (α → ℝ)) : uniformL2EntropyIntegral Ω δ ℱ = 0 := by
  refine le_antisymm ?_ (uniformL2EntropyIntegral_nonneg Ω δ ℱ)
  rw [uniformL2EntropyIntegral_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨s, w, _, _, rfl⟩
  simp [discreteL2EntropyIntegral_of_nonpos s w hδ]

/-- Supremum-norm ($L^\infty$) entropy integral $\mathcal{J}_\infty(\delta, \mathcal{F})$ on `Ω`
over `(0, δ]`. -/
def supEntropyIntegral {α : Type*} (Ω : Set α) (δ : ℝ) (ℱ : Set (α → ℝ)) : ℝ :=
  ∫ ε in Set.Ioc 0 δ, √(Real.log ((supCoveringNumber Ω ε ℱ).toNat : ℝ))

/-- Definitional expansion of `supEntropyIntegral`. -/
lemma supEntropyIntegral_def {α : Type*} (Ω : Set α) (δ : ℝ) (ℱ : Set (α → ℝ)) :
    supEntropyIntegral Ω δ ℱ =
      ∫ ε in Set.Ioc 0 δ, √(Real.log ((supCoveringNumber Ω ε ℱ).toNat : ℝ)) := by
  rfl

/-- The supremum-norm entropy integral of the empty class is `0`. -/
@[simp]
theorem supEntropyIntegral_empty {α : Type*} (Ω : Set α) (δ : ℝ) :
    supEntropyIntegral Ω δ (∅ : Set (α → ℝ)) = 0 := by
  simp [supEntropyIntegral_def]

/-- The supremum-norm entropy integral vanishes for `δ ≤ 0`. -/
theorem supEntropyIntegral_of_nonpos {α : Type*} (Ω : Set α) {δ : ℝ} (hδ : δ ≤ 0)
    (ℱ : Set (α → ℝ)) : supEntropyIntegral Ω δ ℱ = 0 := by
  rw [supEntropyIntegral_def, Set.Ioc_eq_empty_of_le hδ, setIntegral_empty]

/-- The supremum-norm entropy integral is always nonnegative. -/
theorem supEntropyIntegral_nonneg {α : Type*} (Ω : Set α) (δ : ℝ) (ℱ : Set (α → ℝ)) :
    0 ≤ supEntropyIntegral Ω δ ℱ :=
  setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.sqrt_nonneg _

/-- Essential-supremum ($L^\infty(P)$) entropy integral of `ℱ` over `(0, δ]`. -/
def essSupEntropyIntegral {α : Type*} [MeasurableSpace α] (P : Measure α) (δ : ℝ)
    (ℱ : Set (α → ℝ)) : ℝ :=
  ∫ ε in Set.Ioc 0 δ, √(Real.log ((lpCoveringNumber P ∞ ε ℱ).toNat : ℝ))

/-- Definitional expansion of `essSupEntropyIntegral`. -/
lemma essSupEntropyIntegral_def {α : Type*} [MeasurableSpace α] (P : Measure α) (δ : ℝ)
    (ℱ : Set (α → ℝ)) :
    essSupEntropyIntegral P δ ℱ =
      ∫ ε in Set.Ioc 0 δ, √(Real.log ((lpCoveringNumber P ∞ ε ℱ).toNat : ℝ)) := by
  rfl

/-- The essential-supremum entropy integral of the empty class is `0`. -/
@[simp]
theorem essSupEntropyIntegral_empty {α : Type*} [MeasurableSpace α] (P : Measure α) (δ : ℝ) :
    essSupEntropyIntegral P δ (∅ : Set (α → ℝ)) = 0 := by
  simp [essSupEntropyIntegral_def]

/-- The essential-supremum entropy integral vanishes for `δ ≤ 0`. -/
theorem essSupEntropyIntegral_of_nonpos {α : Type*} [MeasurableSpace α] (P : Measure α)
    {δ : ℝ} (hδ : δ ≤ 0) (ℱ : Set (α → ℝ)) : essSupEntropyIntegral P δ ℱ = 0 := by
  rw [essSupEntropyIntegral_def, Set.Ioc_eq_empty_of_le hδ, setIntegral_empty]

/-- The essential-supremum entropy integral is always nonnegative. -/
theorem essSupEntropyIntegral_nonneg {α : Type*} [MeasurableSpace α] (P : Measure α) (δ : ℝ)
    (ℱ : Set (α → ℝ)) : 0 ≤ essSupEntropyIntegral P δ ℱ :=
  setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.sqrt_nonneg _

end EntropyIntegrals

/-! ### 4. Comparison, Monotonicity, and Radius-Normalized Antitonicity -/
section EntropyInequalities

private lemma sqrt_log_natCast_mono {m n : ℕ} (h : m ≤ n) :
    √(Real.log (m : ℝ)) ≤ √(Real.log (n : ℝ)) := by
  refine Real.sqrt_le_sqrt ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hn)
  · exact Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr h)

private lemma sqrt_log_enat_toNat_mono {a b : ℕ∞} (hab : a ≤ b) (hb : b ≠ ⊤) :
    √(Real.log (a.toNat : ℝ)) ≤ √(Real.log (b.toNat : ℝ)) :=
  sqrt_log_natCast_mono (ENat.toNat_le_toNat hab hb)

private lemma antitoneOn_sqrt_log_toNat {f : ℝ → ℕ∞} {δ : ℝ} (hanti : Antitone f)
    (hfin : ∀ ε ∈ Ioc 0 δ, f ε ≠ ⊤) :
    AntitoneOn (fun ε ↦ √(Real.log ((f ε).toNat : ℝ))) (Ioc 0 δ) :=
  fun _ hε₁ _ _ hle ↦ sqrt_log_enat_toNat_mono (hanti hle) (hfin _ hε₁)

private lemma aestronglyMeasurable_of_antitoneOn_Ioc {h : ℝ → ℝ} {δ : ℝ}
    (hh : AntitoneOn h (Ioc 0 δ)) :
    AEStronglyMeasurable h (volume.restrict (Ioc 0 δ)) := by
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [Set.Ioc_eq_empty_of_le hδ, Measure.restrict_empty]
    exact aestronglyMeasurable_zero_measure h
  · let a : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
    have ha_pos : ∀ n, 0 < a n := fun n ↦ div_pos hδ (by positivity)
    have ha_lt : ∀ n, a n < δ := fun n ↦
      (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by nlinarith)
    let g : ℕ → ℝ → ℝ := fun n x ↦ h (max (a n) (min x δ))
    have hg_mem : ∀ n x, max (a n) (min x δ) ∈ Ioc 0 δ := fun n x ↦
      ⟨(ha_pos n).trans_le (le_max_left _ _), max_le (ha_lt n).le (min_le_right _ _)⟩
    have hg_anti : ∀ n, Antitone (g n) := fun n _ _ hxy ↦
      hh (hg_mem n _) (hg_mem n _) (max_le_max_left _ (min_le_min_right _ hxy))
    have ha_tendsto : Tendsto a atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : ∀ᵐ x ∂(volume.restrict (Ioc 0 δ)), Tendsto (fun n ↦ g n x) atTop (nhds (h x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.mp ha_tendsto).2 x hx.1] with n hn
      dsimp only [g]
      rw [min_eq_left hx.2, max_eq_right hn.le]
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hg_anti n).measurable.aestronglyMeasurable) hlim

private lemma integrableOn_discreteL2_of_sup {α : Type*} {Ω : Set α} {s : Finset α}
    (hs : ∀ a ∈ s, a ∈ Ω) {w : α → ℝ≥0} (hw : ∑ a ∈ s, w a = 1) {δ : ℝ} {ℱ : Set (α → ℝ)}
    (hfin : ∀ ε ∈ Ioc 0 δ, supCoveringNumber Ω ε ℱ ≠ ⊤)
    (hint : IntegrableOn (fun ε ↦ √(Real.log ((supCoveringNumber Ω ε ℱ).toNat : ℝ))) (Ioc 0 δ)) :
    IntegrableOn
      (fun ε ↦ √(Real.log ((discreteLqCoveringNumber s w 2 ε ℱ).toNat : ℝ))) (Ioc 0 δ) := by
  have hfin_d : ∀ ε ∈ Ioc 0 δ, discreteLqCoveringNumber s w 2 ε ℱ ≠ ⊤ := fun ε hε ↦
    ne_top_of_le_ne_top (hfin ε hε)
      (discreteLqCoveringNumber_le_supCoveringNumber hs hw zero_lt_two ℱ)
  have hmeas : AEStronglyMeasurable
      (fun ε ↦ √(Real.log ((discreteLqCoveringNumber s w 2 ε ℱ).toNat : ℝ)))
      (volume.restrict (Ioc 0 δ)) :=
    aestronglyMeasurable_of_antitoneOn_Ioc <|
      antitoneOn_sqrt_log_toNat (fun _ _ h ↦ discreteLqCoveringNumber_anti s w 2 h ℱ) hfin_d
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_log_enat_toNat_mono
    (discreteLqCoveringNumber_le_supCoveringNumber hs hw zero_lt_two ℱ) (hfin ε hε)

/-- Each discrete probability-weighted $L^2$-entropy integral on `Ω` is bounded above by the
supremum-norm entropy integral whenever `supCoveringNumber` is finite on `(0, δ]` and its
entropy integrand is integrable. -/
theorem discreteL2EntropyIntegral_le_supEntropyIntegral {α : Type*} {Ω : Set α} {s : Finset α}
    (hs : ∀ a ∈ s, a ∈ Ω) {w : α → ℝ≥0} (hw : ∑ a ∈ s, w a = 1) {δ : ℝ} {ℱ : Set (α → ℝ)}
    (hfin : ∀ ε ∈ Ioc 0 δ, supCoveringNumber Ω ε ℱ ≠ ⊤)
    (hint : IntegrableOn (fun ε ↦ √(Real.log ((supCoveringNumber Ω ε ℱ).toNat : ℝ))) (Ioc 0 δ)) :
    discreteL2EntropyIntegral s w δ ℱ ≤ supEntropyIntegral Ω δ ℱ := by
  rw [discreteL2EntropyIntegral_def, supEntropyIntegral_def]
  refine setIntegral_mono_on (integrableOn_discreteL2_of_sup hs hw hfin hint) hint
    measurableSet_Ioc fun ε hε ↦ ?_
  exact sqrt_log_enat_toNat_mono
    (discreteLqCoveringNumber_le_supCoveringNumber hs hw zero_lt_two ℱ) (hfin ε hε)

/-- Each discrete probability-weighted $L^2$-entropy integral on `Ω` is bounded above by the
uniform $L^2$-entropy integral whenever the supremum-norm entropy integral is finite. -/
theorem discreteL2EntropyIntegral_le_uniformL2EntropyIntegral {α : Type*} {Ω : Set α}
    {s : Finset α} (hs : ∀ a ∈ s, a ∈ Ω) {w : α → ℝ≥0} (hw : ∑ a ∈ s, w a = 1) {δ : ℝ}
    {ℱ : Set (α → ℝ)} (hfin : ∀ ε ∈ Ioc 0 δ, supCoveringNumber Ω ε ℱ ≠ ⊤)
    (hint : IntegrableOn (fun ε ↦ √(Real.log ((supCoveringNumber Ω ε ℱ).toNat : ℝ))) (Ioc 0 δ)) :
    discreteL2EntropyIntegral s w δ ℱ ≤ uniformL2EntropyIntegral Ω δ ℱ := by
  rw [uniformL2EntropyIntegral_def]
  refine le_csSup ⟨supEntropyIntegral Ω δ ℱ, ?_⟩ ⟨s, w, hs, hw, rfl⟩
  rintro _ ⟨s', w', hs', hw', rfl⟩
  exact discreteL2EntropyIntegral_le_supEntropyIntegral hs' hw' hfin hint

/-- The uniform $L^2$-entropy integral is bounded above by the supremum-norm entropy integral
($\mathcal{J}_2(\delta, \mathcal{F}) \le \mathcal{J}_\infty(\delta, \mathcal{F})$). -/
theorem uniformL2EntropyIntegral_le_supEntropyIntegral {α : Type*} {Ω : Set α} {δ : ℝ}
    {ℱ : Set (α → ℝ)} (hfin : ∀ ε ∈ Ioc 0 δ, supCoveringNumber Ω ε ℱ ≠ ⊤)
    (hint : IntegrableOn (fun ε ↦ √(Real.log ((supCoveringNumber Ω ε ℱ).toNat : ℝ))) (Ioc 0 δ)) :
    uniformL2EntropyIntegral Ω δ ℱ ≤ supEntropyIntegral Ω δ ℱ := by
  rw [uniformL2EntropyIntegral_def]
  refine Real.sSup_le ?_ (supEntropyIntegral_nonneg Ω δ ℱ)
  rintro _ ⟨s, w, hs, hw, rfl⟩
  exact discreteL2EntropyIntegral_le_supEntropyIntegral hs hw hfin hint

/-- The essential-supremum entropy integral for a probability measure supported on `Ω` is bounded
above by the supremum-norm entropy integral whenever every `f ∈ ℱ` is `P`-a.e. strongly
measurable. -/
theorem essSupEntropyIntegral_le_supEntropyIntegral {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {Ω : Set α} (hΩ : P Ωᶜ = 0) {δ : ℝ}
    {ℱ : Set (α → ℝ)} (hmeas : ∀ f ∈ ℱ, AEStronglyMeasurable f P)
    (hfin : ∀ ε ∈ Ioc 0 δ, supCoveringNumber Ω ε ℱ ≠ ⊤)
    (hint : IntegrableOn (fun ε ↦ √(Real.log ((supCoveringNumber Ω ε ℱ).toNat : ℝ))) (Ioc 0 δ)) :
    essSupEntropyIntegral P δ ℱ ≤ supEntropyIntegral Ω δ ℱ := by
  have hfin_p : ∀ ε ∈ Ioc 0 δ, lpCoveringNumber P ∞ ε ℱ ≠ ⊤ := fun ε hε ↦
    ne_top_of_le_ne_top (hfin ε hε)
      (lpCoveringNumber_le_supCoveringNumber P hΩ ∞ hε.1.le hmeas)
  have hmeas_int : AEStronglyMeasurable
      (fun ε ↦ √(Real.log ((lpCoveringNumber P ∞ ε ℱ).toNat : ℝ)))
      (volume.restrict (Ioc 0 δ)) :=
    aestronglyMeasurable_of_antitoneOn_Ioc <|
      antitoneOn_sqrt_log_toNat (fun _ _ h ↦ lpCoveringNumber_anti P ∞ h ℱ) hfin_p
  have hint_p : IntegrableOn
      (fun ε ↦ √(Real.log ((lpCoveringNumber P ∞ ε ℱ).toNat : ℝ))) (Ioc 0 δ) := by
    refine hint.mono' hmeas_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_log_enat_toNat_mono
      (lpCoveringNumber_le_supCoveringNumber P hΩ ∞ hε.1.le hmeas) (hfin ε hε)
  rw [essSupEntropyIntegral_def, supEntropyIntegral_def]
  refine setIntegral_mono_on hint_p hint measurableSet_Ioc fun ε hε ↦ ?_
  exact sqrt_log_enat_toNat_mono
    (lpCoveringNumber_le_supCoveringNumber P hΩ ∞ hε.1.le hmeas) (hfin ε hε)

/-- Monotonicity of `supEntropyIntegral` in the radius `δ`. -/
theorem supEntropyIntegral_mono_radius {α : Type*} {Ω : Set α} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    {ℱ : Set (α → ℝ)}
    (hint : IntegrableOn (fun ε ↦ √(Real.log ((supCoveringNumber Ω ε ℱ).toNat : ℝ))) (Ioc 0 δ₂)) :
    supEntropyIntegral Ω δ₁ ℱ ≤ supEntropyIntegral Ω δ₂ ℱ := by
  rw [supEntropyIntegral_def, supEntropyIntegral_def]
  exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (Eventually.of_forall (Set.Ioc_subset_Ioc_right hδ))

/-- Monotonicity of `discreteL2EntropyIntegral` in the radius `δ`. -/
theorem discreteL2EntropyIntegral_mono_radius {α : Type*} {s : Finset α} {w : α → ℝ≥0}
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) {ℱ : Set (α → ℝ)}
    (hint : IntegrableOn
      (fun ε ↦ √(Real.log ((discreteLqCoveringNumber s w 2 ε ℱ).toNat : ℝ))) (Ioc 0 δ₂)) :
    discreteL2EntropyIntegral s w δ₁ ℱ ≤ discreteL2EntropyIntegral s w δ₂ ℱ := by
  rw [discreteL2EntropyIntegral_def, discreteL2EntropyIntegral_def]
  exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (Eventually.of_forall (Set.Ioc_subset_Ioc_right hδ))

/-- Monotonicity of `uniformL2EntropyIntegral` in the radius `δ`. -/
theorem uniformL2EntropyIntegral_mono_radius {α : Type*} {Ω : Set α} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    {ℱ : Set (α → ℝ)} (hfin : ∀ ε ∈ Ioc 0 δ₂, supCoveringNumber Ω ε ℱ ≠ ⊤)
    (hint : IntegrableOn (fun ε ↦ √(Real.log ((supCoveringNumber Ω ε ℱ).toNat : ℝ))) (Ioc 0 δ₂)) :
    uniformL2EntropyIntegral Ω δ₁ ℱ ≤ uniformL2EntropyIntegral Ω δ₂ ℱ := by
  rw [uniformL2EntropyIntegral_def Ω δ₁ ℱ]
  refine Real.sSup_le ?_ (uniformL2EntropyIntegral_nonneg Ω δ₂ ℱ)
  rintro _ ⟨s, w, hs, hw, rfl⟩
  exact (discreteL2EntropyIntegral_mono_radius hδ
      (integrableOn_discreteL2_of_sup hs hw hfin hint)).trans
    (discreteL2EntropyIntegral_le_uniformL2EntropyIntegral hs hw hfin hint)

/-- If `h` is antitone and integrable on `(0, δ₂]`, then its average `(∫ ε in Ioc 0 δ, h ε) / δ`
is antitone in `δ ∈ (0, δ₂]`. -/
theorem integral_div_anti_of_antitoneOn {h : ℝ → ℝ} {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂)
    (hanti : AntitoneOn h (Ioc 0 δ₂)) (hint : IntegrableOn h (Ioc 0 δ₂)) :
    (∫ ε in Ioc 0 δ₂, h ε) / δ₂ ≤ (∫ ε in Ioc 0 δ₁, h ε) / δ₁ := by
  have hδ₂ : 0 < δ₂ := hδ₁.trans_le hδ
  have hsub₁ : Ioc 0 δ₁ ⊆ Ioc 0 δ₂ := Set.Ioc_subset_Ioc_right hδ
  have hsub₂ : Ioc δ₁ δ₂ ⊆ Ioc 0 δ₂ := Set.Ioc_subset_Ioc_left hδ₁.le
  have hint₁ : IntegrableOn h (Ioc 0 δ₁) := hint.mono_set hsub₁
  have hint₂ : IntegrableOn h (Ioc δ₁ δ₂) := hint.mono_set hsub₂
  have hunion : Ioc 0 δ₂ = Ioc 0 δ₁ ∪ Ioc δ₁ δ₂ := (Set.Ioc_union_Ioc_eq_Ioc hδ₁.le hδ).symm
  have hdisj : Disjoint (Ioc 0 δ₁) (Ioc δ₁ δ₂) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  have hsplit : (∫ ε in Ioc 0 δ₂, h ε) = (∫ ε in Ioc 0 δ₁, h ε) + (∫ ε in Ioc δ₁ δ₂, h ε) := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint₁ hint₂]
  have hlow : δ₁ * h δ₁ ≤ ∫ ε in Ioc 0 δ₁, h ε := by
    have hconst : (∫ _ in Ioc 0 δ₁, h δ₁) = δ₁ * h δ₁ := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hδ₁.le, smul_eq_mul]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (by simp)) hint₁ measurableSet_Ioc
      fun ε hε ↦ hanti (hsub₁ hε) ⟨hδ₁, hδ⟩ hε.2
  have hhigh : (∫ ε in Ioc δ₁ δ₂, h ε) ≤ (δ₂ - δ₁) * h δ₁ := by
    have hconst : (∫ _ in Ioc δ₁ δ₂, h δ₁) = (δ₂ - δ₁) * h δ₁ := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hδ), smul_eq_mul]
    rw [← hconst]
    exact setIntegral_mono_on hint₂ (integrableOn_const (by simp)) measurableSet_Ioc
      fun ε hε ↦ hanti ⟨hδ₁, hδ⟩ (hsub₂ hε) hε.1.le
  rw [div_le_div_iff₀ hδ₂ hδ₁, hsplit]
  nlinarith

/-- Radius-normalized antitonicity of `supEntropyIntegral`:
$\delta \mapsto \mathcal{J}_\infty(\delta, \mathcal{F}) / \delta$ is nonincreasing. -/
theorem supEntropyIntegral_div_anti {α : Type*} {Ω : Set α} {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hδ : δ₁ ≤ δ₂) {ℱ : Set (α → ℝ)} (hfin : ∀ ε ∈ Ioc 0 δ₂, supCoveringNumber Ω ε ℱ ≠ ⊤)
    (hint : IntegrableOn (fun ε ↦ √(Real.log ((supCoveringNumber Ω ε ℱ).toNat : ℝ))) (Ioc 0 δ₂)) :
    supEntropyIntegral Ω δ₂ ℱ / δ₂ ≤ supEntropyIntegral Ω δ₁ ℱ / δ₁ :=
  integral_div_anti_of_antitoneOn hδ₁ hδ
    (antitoneOn_sqrt_log_toNat (fun _ _ h ↦ supCoveringNumber_anti Ω h ℱ) hfin) hint

/-- Radius-normalized antitonicity of `discreteL2EntropyIntegral`. -/
theorem discreteL2EntropyIntegral_div_anti {α : Type*} {s : Finset α} {w : α → ℝ≥0}
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) {ℱ : Set (α → ℝ)}
    (hfin : ∀ ε ∈ Ioc 0 δ₂, discreteLqCoveringNumber s w 2 ε ℱ ≠ ⊤)
    (hint : IntegrableOn
      (fun ε ↦ √(Real.log ((discreteLqCoveringNumber s w 2 ε ℱ).toNat : ℝ))) (Ioc 0 δ₂)) :
    discreteL2EntropyIntegral s w δ₂ ℱ / δ₂ ≤ discreteL2EntropyIntegral s w δ₁ ℱ / δ₁ :=
  integral_div_anti_of_antitoneOn hδ₁ hδ
    (antitoneOn_sqrt_log_toNat (fun _ _ h ↦ discreteLqCoveringNumber_anti s w 2 h ℱ) hfin) hint

/-- Radius-normalized antitonicity of `uniformL2EntropyIntegral`:
$\delta \mapsto \mathcal{J}_2(\delta, \mathcal{F}) / \delta$ is nonincreasing. -/
theorem uniformL2EntropyIntegral_div_anti {α : Type*} {Ω : Set α} {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hδ : δ₁ ≤ δ₂) {ℱ : Set (α → ℝ)} (hfin : ∀ ε ∈ Ioc 0 δ₂, supCoveringNumber Ω ε ℱ ≠ ⊤)
    (hint : IntegrableOn (fun ε ↦ √(Real.log ((supCoveringNumber Ω ε ℱ).toNat : ℝ))) (Ioc 0 δ₂)) :
    uniformL2EntropyIntegral Ω δ₂ ℱ / δ₂ ≤ uniformL2EntropyIntegral Ω δ₁ ℱ / δ₁ := by
  have hδ₂ : 0 < δ₂ := hδ₁.trans_le hδ
  have hsub : Ioc 0 δ₁ ⊆ Ioc 0 δ₂ := Set.Ioc_subset_Ioc_right hδ
  have hfin₁ : ∀ ε ∈ Ioc 0 δ₁, supCoveringNumber Ω ε ℱ ≠ ⊤ := fun ε hε ↦ hfin ε (hsub hε)
  have hint₁ : IntegrableOn
      (fun ε ↦ √(Real.log ((supCoveringNumber Ω ε ℱ).toNat : ℝ))) (Ioc 0 δ₁) :=
    hint.mono_set hsub
  rw [div_le_iff₀ hδ₂, uniformL2EntropyIntegral_def Ω δ₂ ℱ]
  refine Real.sSup_le ?_ (mul_nonneg
    (div_nonneg (uniformL2EntropyIntegral_nonneg Ω δ₁ ℱ) hδ₁.le) hδ₂.le)
  rintro _ ⟨s, w, hs, hw, rfl⟩
  have hfin_d : ∀ ε ∈ Ioc 0 δ₂, discreteLqCoveringNumber s w 2 ε ℱ ≠ ⊤ := fun ε hε ↦
    ne_top_of_le_ne_top (hfin ε hε)
      (discreteLqCoveringNumber_le_supCoveringNumber hs hw zero_lt_two ℱ)
  have hdiv := discreteL2EntropyIntegral_div_anti hδ₁ hδ hfin_d
    (integrableOn_discreteL2_of_sup hs hw hfin hint)
  have hle₁ : discreteL2EntropyIntegral s w δ₁ ℱ ≤ uniformL2EntropyIntegral Ω δ₁ ℱ :=
    discreteL2EntropyIntegral_le_uniformL2EntropyIntegral hs hw hfin₁ hint₁
  have hstep : discreteL2EntropyIntegral s w δ₂ ℱ / δ₂ ≤
      uniformL2EntropyIntegral Ω δ₁ ℱ / δ₁ :=
    hdiv.trans (div_le_div_of_nonneg_right hle₁ hδ₁.le)
  exact (div_le_iff₀ hδ₂).mp hstep

end EntropyInequalities

/-! ### 5. Non-Degenerate Witness -/
section Witness

/-- Non-degenerate witness on `Bool` showing strictly positive uniform $L^2$-entropy integral
and its upper bound by the supremum-norm entropy integral. -/
theorem exists_nontrivial_uniformL2EntropyIntegral_witness :
    let ℱ : Set (Bool → ℝ) := {fun _ ↦ (0 : ℝ), fun _ ↦ (1 : ℝ)}
    0 < uniformL2EntropyIntegral (Set.univ : Set Bool) 1 ℱ ∧
      uniformL2EntropyIntegral (Set.univ : Set Bool) 1 ℱ ≤
        supEntropyIntegral (Set.univ : Set Bool) 1 ℱ := by
  intro ℱ
  let f₀ : Bool → ℝ := fun _ ↦ (0 : ℝ)
  let f₁ : Bool → ℝ := fun _ ↦ (1 : ℝ)
  have hℱ_eq : ℱ = {f₀, f₁} := rfl
  have hsup_le_two : ∀ ε : ℝ, 0 ≤ ε → supCoveringNumber (Set.univ : Set Bool) ε ℱ ≤ 2 := by
    intro ε hε
    let _ := Classical.decEq (Bool → ℝ)
    have hnet : IsSupNet (Set.univ : Set Bool) ε ℱ {f₀, f₁} := by
      rintro f (rfl | rfl)
      · exact ⟨f₀, by simp, fun _ _ ↦ by simp [f₀, hε]⟩
      · exact ⟨f₁, by simp, fun _ _ ↦ by simp [f₁, hε]⟩
    exact hnet.supCoveringNumber_le_card.trans (by exact_mod_cast Finset.card_le_two)
  have hfin : ∀ ε ∈ Ioc (0 : ℝ) 1, supCoveringNumber (Set.univ : Set Bool) ε ℱ ≠ ⊤ := fun ε hε ↦
    ne_top_of_le_ne_top (by decide : (2 : ℕ∞) ≠ ⊤) (hsup_le_two ε hε.1.le)
  have hmeas_sup : AEStronglyMeasurable
      (fun ε ↦ √(Real.log ((supCoveringNumber (Set.univ : Set Bool) ε ℱ).toNat : ℝ)))
      (volume.restrict (Ioc 0 1)) :=
    aestronglyMeasurable_of_antitoneOn_Ioc <|
      antitoneOn_sqrt_log_toNat (fun _ _ h ↦ supCoveringNumber_anti Set.univ h ℱ) hfin
  have hint : IntegrableOn
      (fun ε ↦ √(Real.log ((supCoveringNumber (Set.univ : Set Bool) ε ℱ).toNat : ℝ)))
      (Ioc 0 1) := by
    refine (integrableOn_const (C := √(Real.log (2 : ℝ))) (by simp)).mono' hmeas_sup ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hle2 : (supCoveringNumber (Set.univ : Set Bool) ε ℱ).toNat ≤ 2 :=
      ENat.toNat_le_of_le_natCast (hsup_le_two ε hε.1.le)
    exact sqrt_log_natCast_mono hle2
  refine ⟨?_, uniformL2EntropyIntegral_le_supEntropyIntegral hfin hint⟩
  let s : Finset Bool := {true}
  let w : Bool → ℝ≥0 := fun _ ↦ 1
  have hs : ∀ a ∈ s, a ∈ (Set.univ : Set Bool) := fun _ _ ↦ Set.mem_univ _
  have hw : ∑ a ∈ s, w a = 1 := by simp [s, w]
  have hdist_pt : ∀ f g : Bool → ℝ, discreteLqDist s w 2 f g = |f true - g true| := fun f g ↦ by
    rw [discreteLqDist_def]
    simp only [s, w, Finset.sum_singleton, NNReal.coe_one, one_mul]
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
      Real.rpow_one]
  have hcov_ge_two : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      (2 : ℕ∞) ≤ discreteLqCoveringNumber s w 2 ε ℱ := by
    intro ε hε
    refine le_iInf₂ fun 𝒩 h𝒩 ↦ ?_
    obtain ⟨g₀, hg₀, hd₀⟩ := h𝒩 f₀ (by simp [hℱ_eq])
    obtain ⟨g₁, hg₁, hd₁⟩ := h𝒩 f₁ (by simp [hℱ_eq])
    have hne : g₀ ≠ g₁ := by
      rintro rfl
      rw [hdist_pt] at hd₀ hd₁
      have htri : |(1 : ℝ) - 0| ≤ |1 - g₀ true| + |g₀ true - 0| := by
        simpa using abs_sub_le (1 : ℝ) (g₀ true) 0
      have hd₀' : |g₀ true - 0| ≤ ε := by simpa [f₀, abs_sub_comm] using hd₀
      have hd₁' : |1 - g₀ true| ≤ ε := by simpa [f₁] using hd₁
      have h1 : (1 : ℝ) ≤ 2 * ε := by
        have : (1 : ℝ) = |(1 : ℝ) - 0| := by norm_num
        linarith
      linarith [hε.2]
    have h2 : 2 ≤ 𝒩.card := Finset.one_lt_card.mpr ⟨g₀, hg₀, g₁, hg₁, hne⟩
    exact_mod_cast h2
  have hint_d := integrableOn_discreteL2_of_sup hs hw hfin hint
  have hsub_oo : Ioo (0 : ℝ) (1 / 2) ⊆ Ioc (0 : ℝ) 1 := fun ε hε ↦ ⟨hε.1, by linarith [hε.2]⟩
  have hlow_int : (1 / 2 : ℝ) * √(Real.log 2) ≤ discreteL2EntropyIntegral s w 1 ℱ := by
    have hconst : (∫ _ in Ioo (0 : ℝ) (1 / 2), √(Real.log (2 : ℝ))) =
        (1 / 2 : ℝ) * √(Real.log 2) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    calc (1 / 2 : ℝ) * √(Real.log 2)
        = ∫ _ in Ioo (0 : ℝ) (1 / 2), √(Real.log (2 : ℝ)) := hconst.symm
      _ ≤ ∫ ε in Ioo (0 : ℝ) (1 / 2),
            √(Real.log ((discreteLqCoveringNumber s w 2 ε ℱ).toNat : ℝ)) := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) (hint_d.mono_set hsub_oo)
            measurableSet_Ioo fun ε hε ↦ ?_
          have hfin_ε : discreteLqCoveringNumber s w 2 ε ℱ ≠ ⊤ :=
            ne_top_of_le_ne_top (hfin ε (hsub_oo hε))
              (discreteLqCoveringNumber_le_supCoveringNumber hs hw zero_lt_two ℱ)
          have h2_le : 2 ≤ (discreteLqCoveringNumber s w 2 ε ℱ).toNat := by
            have := ENat.toNat_le_toNat (hcov_ge_two ε hε) hfin_ε
            simpa using this
          exact sqrt_log_natCast_mono h2_le
      _ ≤ discreteL2EntropyIntegral s w 1 ℱ := by
          rw [discreteL2EntropyIntegral_def]
          exact setIntegral_mono_set hint_d (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
            (Eventually.of_forall hsub_oo)
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) * √(Real.log 2) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (Real.log_pos (by norm_num)))
  exact hpos.trans_le (hlow_int.trans
    (discreteL2EntropyIntegral_le_uniformL2EntropyIntegral hs hw hfin hint))

end Witness

end ProbabilityTheory
