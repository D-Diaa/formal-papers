module

public import PaperLib.Probability.MarkovProcess.ImpreciseMarkov.Operators
public import PaperLib.Probability.MarkovProcess.RateEvolution
public import PaperLib.Probability.SkorokhodSpace.HalfLine

import PaperLib.Probability.MarkovProcess.ImpreciseMarkov.Semigroup
import Mathlib.Analysis.Convex.Integral

/-!
# Discrete-State Càdlàg Hitting Times and Matrix Evolution Approximation

Measurable first-hitting functionals and finite step-grid approximations on càdlàg paths
`{ ω : ℝ≥0 → X // IsCadlag ω }`, together with quantitative `L∞` operator-norm error bounds
comparing matrix exponentials, inhomogeneous forward-Euler products, and Carathéodory Markov
evolutions under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Discrete-state càdlàg hitting times and step-grid approximation -/

section CadlagSpaceAndHitting
/-- Canonical bijection between `SkorokhodSpace E` and `{ ω : ℝ≥0 → E // IsCadlag ω }`. -/
def skorokhodSpaceEquivSubtype {E : Type*} [TopologicalSpace E] :
    SkorokhodSpace E ≃ { ω : ℝ≥0 → E // IsCadlag ω } where
  toFun f := ⟨f, f.isCadlag⟩; invFun ω := ⟨ω.1, ω.2⟩; left_inv _ := rfl; right_inv _ := rfl

theorem skorokhodSpaceEquivSubtype_def {E : Type*} [TopologicalSpace E] :
    skorokhodSpaceEquivSubtype (E := E) =
      { toFun := fun f ↦ ⟨f, f.isCadlag⟩, invFun := fun ω ↦ ⟨ω.1, ω.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := by rfl

@[simp, grind =] theorem skorokhodSpaceEquivSubtype_apply {E : Type*} [TopologicalSpace E]
    (f : SkorokhodSpace E) (t : ℝ≥0) : (skorokhodSpaceEquivSubtype f).1 t = f t := by rfl

@[simp, grind =] theorem skorokhodSpaceEquivSubtype_symm_apply {E : Type*} [TopologicalSpace E]
    (ω : { ω : ℝ≥0 → E // IsCadlag ω }) (t : ℝ≥0) :
    skorokhodSpaceEquivSubtype.symm ω t = ω.1 t := by rfl

/-- Coordinate evaluation `ω ↦ ω.1 s` on `{ ω : ℝ≥0 → X // IsCadlag ω }` is cylindrically
measurable for every `s : ℝ≥0`. -/
theorem measurable_cadlagEval {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (s : ℝ≥0) :
    Measurable (fun ω : { ω : ℝ≥0 → X // IsCadlag ω } ↦ ω.1 s) :=
  (measurable_pi_apply s).comp measurable_subtype_coe

section ExactHittingTime
variable {X : Type*} [TopologicalSpace X]
/-- **First hitting time** `inf { s : ℝ≥0 | ω s ∈ A }` in `ℝ≥0∞` of `A : Set X` along `ω`. -/
noncomputable def cadlagHittingTime (A : Set X) (ω : { ω : ℝ≥0 → X // IsCadlag ω }) : ℝ≥0∞ :=
  sInf ((fun s : ℝ≥0 ↦ (s : ℝ≥0∞)) '' {s : ℝ≥0 | ω.1 s ∈ A})

theorem cadlagHittingTime_def (A : Set X) (ω : { ω : ℝ≥0 → X // IsCadlag ω }) :
    cadlagHittingTime A ω = sInf ((fun s : ℝ≥0 ↦ (s : ℝ≥0∞)) '' {s : ℝ≥0 | ω.1 s ∈ A}) := by rfl

/-- Lower-bound characterization of `cadlagHittingTime`. -/
theorem le_cadlagHittingTime_iff {A : Set X} {ω : { ω : ℝ≥0 → X // IsCadlag ω }} {c : ℝ≥0∞} :
    c ≤ cadlagHittingTime A ω ↔ ∀ s : ℝ≥0, ω.1 s ∈ A → c ≤ (s : ℝ≥0∞) := by
  rw [cadlagHittingTime_def, le_sInf_iff]
  exact ⟨fun h s hs ↦ h (s : ℝ≥0∞) ⟨s, hs, rfl⟩, by rintro h _ ⟨s, hs, rfl⟩; exact h s hs⟩

/-- Membership `ω.1 s ∈ A` bounds `cadlagHittingTime A ω` above by `(s : ℝ≥0∞)`. -/
theorem cadlagHittingTime_le_of_mem {A : Set X} {ω : { ω : ℝ≥0 → X // IsCadlag ω }} {s : ℝ≥0}
    (hs : ω.1 s ∈ A) : cadlagHittingTime A ω ≤ (s : ℝ≥0∞) :=
  sInf_le ⟨s, hs, rfl⟩

/-- If `ω.1 0 ∈ A`, then `cadlagHittingTime A ω = 0`. -/
@[simp, grind =] theorem cadlagHittingTime_of_mem_zero {A : Set X}
    {ω : { ω : ℝ≥0 → X // IsCadlag ω }} (h0 : ω.1 0 ∈ A) : cadlagHittingTime A ω = 0 :=
  nonpos_iff_eq_zero.mp (by simpa using cadlagHittingTime_le_of_mem h0)

/-- `cadlagHittingTime A ω = ⊤` holds if and only if `ω` never enters `A`. -/
theorem cadlagHittingTime_eq_top_iff {A : Set X} {ω : { ω : ℝ≥0 → X // IsCadlag ω }} :
    cadlagHittingTime A ω = ⊤ ↔ ∀ s : ℝ≥0, ω.1 s ∉ A := by
  rw [← top_le_iff, le_cadlagHittingTime_iff]
  exact ⟨fun h s hs ↦ ENNReal.coe_ne_top (top_le_iff.mp (h s hs)), fun h s hs ↦ (h s hs).elim⟩

/-- `cadlagHittingTime A ω < ⊤` holds if and only if `ω` visits `A`. -/
theorem cadlagHittingTime_lt_top_iff {A : Set X} {ω : { ω : ℝ≥0 → X // IsCadlag ω }} :
    cadlagHittingTime A ω < ⊤ ↔ ∃ s : ℝ≥0, ω.1 s ∈ A := by
  rw [lt_top_iff_ne_top, Ne, cadlagHittingTime_eq_top_iff]; push Not; rfl

/-- Right-continuity attainment: if `A` is closed and `cadlagHittingTime A ω < ⊤`, then `ω` lies
in `A` at `(cadlagHittingTime A ω).toNNReal`. -/
theorem mem_of_isClosed_of_cadlagHittingTime_lt_top {A : Set X} (hA : IsClosed A)
    {ω : { ω : ℝ≥0 → X // IsCadlag ω }} (hτ : cadlagHittingTime A ω < ⊤) :
    ω.1 (cadlagHittingTime A ω).toNNReal ∈ A := by
  let τ : ℝ≥0 := (cadlagHittingTime A ω).toNNReal
  have hτ_coe : (τ : ℝ≥0∞) = cadlagHittingTime A ω := ENNReal.coe_toNNReal hτ.ne; by_contra hnot
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((ω.2.isRightContinuous τ).tendsto (hA.isOpen_compl.mem_nhds hnot))
  let δnn : ℝ≥0 := Real.toNNReal (δ / 2)
  have hle : ((τ + δnn : ℝ≥0) : ℝ≥0∞) ≤ cadlagHittingTime A ω := by
    refine le_cadlagHittingTime_iff.mpr fun s hs ↦ ?_; by_contra! hlt
    rcases lt_trichotomy s τ with hsτ | rfl | hτs
    · exact (ENNReal.coe_lt_coe.mpr hsτ).not_ge (hτ_coe ▸ cadlagHittingTime_le_of_mem hs)
    · exact hnot hs
    · have hdist : dist s τ < δ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hτs.le))]
        have h1 : (s : ℝ) < (τ : ℝ) + (δnn : ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hlt)
        rw [Real.coe_toNNReal _ (half_pos hδ).le] at h1; linarith
      exact hball ⟨Metric.mem_ball.mpr hdist, hτs⟩ hs
  rw [← hτ_coe, ENNReal.coe_le_coe] at hle
  exact (lt_add_of_pos_right τ (Real.toNNReal_pos.mpr (half_pos hδ))).not_ge hle

/-- On a discrete topological space, `cadlagHittingTime A ω < ⊤` implies
`ω.1 (cadlagHittingTime A ω).toNNReal ∈ A`. -/
theorem mem_of_cadlagHittingTime_lt_top [DiscreteTopology X] {A : Set X}
    {ω : { ω : ℝ≥0 → X // IsCadlag ω }} (hτ : cadlagHittingTime A ω < ⊤) :
    ω.1 (cadlagHittingTime A ω).toNNReal ∈ A :=
  mem_of_isClosed_of_cadlagHittingTime_lt_top (isClosed_discrete A) hτ
end ExactHittingTime

section DiscreteAndGridHitting
/-- **Discrete `n`-truncated hitting time** `inf ({k ≤ n | π k ∈ A} ∪ {n})` in `ℝ`. -/
noncomputable def discreteTruncatedHittingTime {X : Type*} (A : Set X) (n : ℕ) (π : ℕ → X) : ℝ :=
  ((sInf (insert n {k : ℕ | k ≤ n ∧ π k ∈ A}) : ℕ) : ℝ)

theorem discreteTruncatedHittingTime_def {X : Type*} (A : Set X) (n : ℕ) (π : ℕ → X) :
    discreteTruncatedHittingTime A n π =
      ((sInf (insert n {k : ℕ | k ≤ n ∧ π k ∈ A}) : ℕ) : ℝ) := by rfl

@[simp, grind =] theorem discreteTruncatedHittingTime_zero {X : Type*} (A : Set X) (π : ℕ → X) :
    discreteTruncatedHittingTime A 0 π = 0 := by
  rw [discreteTruncatedHittingTime_def];
    exact_mod_cast Nat.le_zero.mp (Nat.sInf_le (mem_insert 0 _))

theorem discreteTruncatedHittingTime_nonneg {X : Type*} (A : Set X) (n : ℕ) (π : ℕ → X) :
    0 ≤ discreteTruncatedHittingTime A n π := by rw [discreteTruncatedHittingTime_def]; positivity

theorem discreteTruncatedHittingTime_le {X : Type*} (A : Set X) (n : ℕ) (π : ℕ → X) :
    discreteTruncatedHittingTime A n π ≤ (n : ℝ) := by
  rw [discreteTruncatedHittingTime_def]; exact_mod_cast Nat.sInf_le (mem_insert n _)

/-- **One-step shift recursion** for `discreteTruncatedHittingTime`. -/
theorem discreteTruncatedHittingTime_succ {X : Type*} (A : Set X) (n : ℕ) (π : ℕ → X)
    [Decidable (π 0 ∈ A)] :
    discreteTruncatedHittingTime A (n + 1) π =
      if π 0 ∈ A then 0 else 1 + discreteTruncatedHittingTime A n (fun k ↦ π (k + 1)) := by
  split_ifs with h0
  · rw [discreteTruncatedHittingTime_def]
    exact_mod_cast Nat.le_zero.mp
      (Nat.sInf_le (Or.inr ⟨Nat.zero_le _, h0⟩ : 0 ∈ insert (n + 1) {k : ℕ | k ≤ n + 1 ∧ π k ∈ A}))
  · rw [discreteTruncatedHittingTime_def, discreteTruncatedHittingTime_def]
    let S₁ : Set ℕ := insert (n + 1) {k : ℕ | k ≤ n + 1 ∧ π k ∈ A}
    let S₀ : Set ℕ := insert n {k : ℕ | k ≤ n ∧ π (k + 1) ∈ A}; suffices sInf S₁ = 1 + sInf S₀ by
      change ((sInf S₁ : ℕ) : ℝ) = 1 + ((sInf S₀ : ℕ) : ℝ); exact_mod_cast this
    apply le_antisymm
    · have hm₁ : sInf S₀ + 1 ∈ S₁ := by
        rcases Nat.sInf_mem (insert_nonempty n {k : ℕ | k ≤ n ∧ π (k + 1) ∈ A}) with
          h_eq | ⟨hk_le, hk_A⟩
        · exact h_eq ▸ mem_insert (n + 1) _
        · exact Or.inr ⟨Nat.add_le_add_right hk_le 1, hk_A⟩
      have hle := Nat.sInf_le hm₁; omega
    · refine le_csInf (insert_nonempty (n + 1) _) fun m hm ↦ ?_
      rcases m with _ | k
      · rcases hm with _ | ⟨_, hm_A⟩
        · omega
        · exact (h0 hm_A).elim
      · have hk_mem : k ∈ S₀ := by
          rcases hm with _ | ⟨_, hm_A⟩
          · exact (by omega : k = n) ▸ mem_insert n _
          · exact Or.inr ⟨by omega, hm_A⟩
        have hle := Nat.sInf_le hk_mem; omega

/-- Measurability of `discreteTruncatedHittingTime A n` on `ℕ → X` when `A` is measurable. -/
theorem measurable_discreteTruncatedHittingTime {X : Type*} [MeasurableSpace X] {A : Set X}
    (hA : MeasurableSet A) (n : ℕ) : Measurable (discreteTruncatedHittingTime A n) := by
  classical
  induction n with
  | zero => rw [funext (discreteTruncatedHittingTime_zero A)]; exact measurable_const
  | succ n ih =>
    have heq : discreteTruncatedHittingTime A (n + 1) = Set.piecewise {π : ℕ → X | π 0 ∈ A}
        (fun _ ↦ (0 : ℝ)) (fun π ↦ 1 + discreteTruncatedHittingTime A n (fun k ↦ π (k + 1))) := by
      ext π; exact discreteTruncatedHittingTime_succ A n π
    rw [heq]; exact Measurable.piecewise (hA.preimage (measurable_pi_apply 0)) measurable_const
      (measurable_const.add (ih.comp (Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1))))

/-- Finite step grid `{Real.toNNReal (i * Δ) | i ≤ ⌊t / Δ⌋₊}` in `ℝ≥0`. -/
noncomputable def cadlagGridFinset (Δ t : ℝ) : Finset ℝ≥0 := by
  classical exact (Finset.range (⌊t / Δ⌋₊ + 1)).image (fun i : ℕ ↦ Real.toNNReal ((i : ℝ) * Δ))

theorem mem_cadlagGridFinset_iff_range {Δ t : ℝ} {s : ℝ≥0} :
    s ∈ cadlagGridFinset Δ t ↔ ∃ i < ⌊t / Δ⌋₊ + 1, Real.toNNReal ((i : ℝ) * Δ) = s := by
  classical simp [cadlagGridFinset]

@[simp] theorem zero_mem_cadlagGridFinset (Δ t : ℝ) : (0 : ℝ≥0) ∈ cadlagGridFinset Δ t :=
  mem_cadlagGridFinset_iff_range.mpr ⟨0, Nat.zero_lt_succ _, by simp⟩

/-- Characterization of membership in `cadlagGridFinset Δ t` for `0 < Δ` and `0 ≤ t`. -/
theorem mem_cadlagGridFinset_iff {Δ t : ℝ} (hΔ : 0 < Δ) (ht : 0 ≤ t) {s : ℝ≥0} :
    s ∈ cadlagGridFinset Δ t ↔ ∃ i : ℕ, (i : ℝ) * Δ ≤ t ∧ s = Real.toNNReal ((i : ℝ) * Δ) := by
  rw [mem_cadlagGridFinset_iff_range]
  refine ⟨fun ⟨i, hi, hs⟩ ↦ ⟨i, (le_div_iff₀ hΔ).mp
    ((Nat.le_floor_iff (div_nonneg ht hΔ.le)).mp (Nat.lt_succ_iff.mp hi)), hs.symm⟩,
    fun ⟨i, hi, hs⟩ ↦ ⟨i, Nat.lt_succ_of_le
      ((Nat.le_floor_iff (div_nonneg ht hΔ.le)).mpr ((le_div_iff₀ hΔ).mpr hi)), hs.symm⟩⟩

section GridHittingProps
variable {X : Type*} [TopologicalSpace X]
/-- **Grid-truncated hitting time** `sInf ({(s : ℝ) | s ∈ cadlagGridFinset Δ t, ω s ∈ A} ∪
{(toNNReal t : ℝ)})` valued in `ℝ`. -/
noncomputable def cadlagGridHittingTime (A : Set X) (Δ t : ℝ)
    (ω : { ω : ℝ≥0 → X // IsCadlag ω }) : ℝ :=
  sInf (insert (Real.toNNReal t : ℝ)
    ((fun s : ℝ≥0 ↦ (s : ℝ)) '' {s : ℝ≥0 | s ∈ cadlagGridFinset Δ t ∧ ω.1 s ∈ A}))

theorem cadlagGridHittingTime_def (A : Set X) (Δ t : ℝ) (ω : { ω : ℝ≥0 → X // IsCadlag ω }) :
    cadlagGridHittingTime A Δ t ω = sInf (insert (Real.toNNReal t : ℝ)
      ((fun s : ℝ≥0 ↦ (s : ℝ)) '' {s : ℝ≥0 | s ∈ cadlagGridFinset Δ t ∧ ω.1 s ∈ A})) := by rfl

private lemma bddBelow_cadlagGridCandidateSet (A : Set X) (Δ t : ℝ)
    (ω : { ω : ℝ≥0 → X // IsCadlag ω }) :
    BddBelow (insert (Real.toNNReal t : ℝ)
      ((fun s : ℝ≥0 ↦ (s : ℝ)) '' {s : ℝ≥0 | s ∈ cadlagGridFinset Δ t ∧ ω.1 s ∈ A})) := by
  refine ⟨0, ?_⟩; rintro _ (rfl | ⟨s, -, rfl⟩) <;> positivity

private lemma le_cadlagGridHittingTime_iff {A : Set X} {Δ t c : ℝ}
    {ω : { ω : ℝ≥0 → X // IsCadlag ω }} :
    c ≤ cadlagGridHittingTime A Δ t ω ↔
      c ≤ (Real.toNNReal t : ℝ) ∧ ∀ s ∈ cadlagGridFinset Δ t, ω.1 s ∈ A → c ≤ (s : ℝ) := by
  rw [cadlagGridHittingTime_def,
    le_csInf_iff (bddBelow_cadlagGridCandidateSet A Δ t ω) (insert_nonempty _ _)]
  refine ⟨fun h ↦ ⟨h _ (mem_insert _ _), fun s hs hA ↦ h (s : ℝ) (Or.inr ⟨s, ⟨hs, hA⟩, rfl⟩)⟩, ?_⟩
  rintro ⟨ht, hs⟩ _ (rfl | ⟨s, ⟨hsg, hsA⟩, rfl⟩)
  · exact ht
  · exact hs s hsg hsA

private lemma cadlagGridHittingTime_le_toNNReal (A : Set X) (Δ t : ℝ)
    (ω : { ω : ℝ≥0 → X // IsCadlag ω }) : cadlagGridHittingTime A Δ t ω ≤ (Real.toNNReal t : ℝ) :=
  csInf_le (bddBelow_cadlagGridCandidateSet A Δ t ω) (mem_insert _ _)

private lemma cadlagGridHittingTime_le_of_mem {A : Set X} {Δ t : ℝ}
    {ω : { ω : ℝ≥0 → X // IsCadlag ω }} {s : ℝ≥0}
    (hs : s ∈ cadlagGridFinset Δ t) (hA : ω.1 s ∈ A) : cadlagGridHittingTime A Δ t ω ≤ (s : ℝ) :=
  csInf_le (bddBelow_cadlagGridCandidateSet A Δ t ω) (Or.inr ⟨s, ⟨hs, hA⟩, rfl⟩)

theorem cadlagGridHittingTime_nonneg (A : Set X) (Δ t : ℝ) (ω : { ω : ℝ≥0 → X // IsCadlag ω }) :
    0 ≤ cadlagGridHittingTime A Δ t ω :=
  le_cadlagGridHittingTime_iff.mpr ⟨NNReal.coe_nonneg _, fun s _ _ ↦ NNReal.coe_nonneg s⟩

theorem cadlagGridHittingTime_le (A : Set X) (Δ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ω : { ω : ℝ≥0 → X // IsCadlag ω }) : cadlagGridHittingTime A Δ t ω ≤ t :=
  (cadlagGridHittingTime_le_toNNReal A Δ t ω).trans_eq (Real.coe_toNNReal t ht)

@[simp, grind =] theorem cadlagGridHittingTime_zero (A : Set X) (Δ : ℝ)
    (ω : { ω : ℝ≥0 → X // IsCadlag ω }) : cadlagGridHittingTime A Δ 0 ω = 0 :=
  le_antisymm (cadlagGridHittingTime_le A Δ le_rfl ω) (cadlagGridHittingTime_nonneg A Δ 0 ω)

@[simp, grind =] theorem cadlagGridHittingTime_of_mem_zero {A : Set X} (Δ t : ℝ)
    {ω : { ω : ℝ≥0 → X // IsCadlag ω }} (h0 : ω.1 0 ∈ A) : cadlagGridHittingTime A Δ t ω = 0 :=
  le_antisymm (by simpa using cadlagGridHittingTime_le_of_mem (zero_mem_cadlagGridFinset Δ t) h0)
    (cadlagGridHittingTime_nonneg A Δ t ω)

private lemma two_pow_sub_mul_inv_pow {a b : ℕ} (hab : a ≤ b) :
    (2 : ℝ) ^ (b - a) * (2⁻¹ : ℝ) ^ b = (2⁻¹ : ℝ) ^ a := by
  let d : ℕ := b - a; have hb : b = d + a := (Nat.sub_add_cancel hab).symm
  change (2 : ℝ) ^ d * (2⁻¹ : ℝ) ^ b = (2⁻¹ : ℝ) ^ a
  rw [hb, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]

/-- Refining a dyadic step `(2⁻¹ : ℝ) ^ n` to `(2⁻¹ : ℝ) ^ m` (`n ≤ m`) decreases
`cadlagGridHittingTime`. -/
theorem cadlagGridHittingTime_dyadic_antitone (A : Set X) (t : ℝ)
    (ω : { ω : ℝ≥0 → X // IsCadlag ω }) {n m : ℕ} (hnm : n ≤ m) :
    cadlagGridHittingTime A ((2⁻¹ : ℝ) ^ m) t ω ≤ cadlagGridHittingTime A ((2⁻¹ : ℝ) ^ n) t ω := by
  have hsub : cadlagGridFinset ((2⁻¹ : ℝ) ^ n) t ⊆ cadlagGridFinset ((2⁻¹ : ℝ) ^ m) t := by
    rcases lt_or_ge t 0 with ht_neg | ht
    · intro s hs; obtain ⟨i, hi, rfl⟩ := mem_cadlagGridFinset_iff_range.mp hs
      have hfl : ⌊t / (2⁻¹ : ℝ) ^ n⌋₊ = 0 :=
        Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht_neg.le (by positivity))
      obtain rfl : i = 0 := by omega
      simp
    · intro s hs; obtain ⟨i, hi, rfl⟩ := (mem_cadlagGridFinset_iff (by positivity) ht).mp hs
      have hmul : ((i * 2 ^ (m - n) : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ m = (i : ℝ) * (2⁻¹ : ℝ) ^ n := by
        calc ((i * 2 ^ (m - n) : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ m
            = (i : ℝ) * ((2 : ℝ) ^ (m - n) * (2⁻¹ : ℝ) ^ m) := by push_cast; ring
          _ = (i : ℝ) * (2⁻¹ : ℝ) ^ n := by rw [two_pow_sub_mul_inv_pow hnm]
      exact (mem_cadlagGridFinset_iff (by positivity) ht).mpr
        ⟨i * 2 ^ (m - n), hmul.trans_le hi, congrArg Real.toNNReal hmul.symm⟩
  exact le_cadlagGridHittingTime_iff.mpr ⟨cadlagGridHittingTime_le_toNNReal A _ t ω,
    fun s hs hA ↦ cadlagGridHittingTime_le_of_mem (hsub hs) hA⟩

/-- Monotonicity of `cadlagGridHittingTime A Δ t ω` in `t` on `[0, ∞)`. -/
theorem cadlagGridHittingTime_mono_horizon (A : Set X) (Δ : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (ht : t₁ ≤ t₂) (ω : { ω : ℝ≥0 → X // IsCadlag ω }) :
    cadlagGridHittingTime A Δ t₁ ω ≤ cadlagGridHittingTime A Δ t₂ ω := by
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht; refine le_cadlagGridHittingTime_iff.mpr
    ⟨by rw [Real.coe_toNNReal t₂ ht₂]; exact (cadlagGridHittingTime_le A Δ ht₁ ω).trans ht, ?_⟩
  intro s hs_grid hs_A
  rcases le_or_gt Δ 0 with hΔ_np | hΔ_pos
  · obtain ⟨i, -, rfl⟩ := mem_cadlagGridFinset_iff_range.mp hs_grid
    have h0 : Real.toNNReal ((i : ℝ) * Δ) = 0 :=
      Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg i) hΔ_np)
    rw [h0] at hs_A ⊢; simp [cadlagGridHittingTime_of_mem_zero Δ t₁ hs_A]
  · obtain ⟨i, -, rfl⟩ := (mem_cadlagGridFinset_iff hΔ_pos ht₂).mp hs_grid
    rcases le_or_gt ((i : ℝ) * Δ) t₁ with hi_le | hi_gt
    · exact cadlagGridHittingTime_le_of_mem
        ((mem_cadlagGridFinset_iff hΔ_pos ht₁).mpr ⟨i, hi_le, rfl⟩) hs_A
    · rw [Real.coe_toNNReal _ (by positivity)];
      exact (cadlagGridHittingTime_le A Δ ht₁ ω).trans hi_gt.le

theorem cadlagGridHittingTime_nat_mono (A : Set X) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (ω : { ω : ℝ≥0 → X // IsCadlag ω }) :
    cadlagGridHittingTime A 1 (t₁ : ℝ) ω ≤ cadlagGridHittingTime A 1 (t₂ : ℝ) ω :=
  cadlagGridHittingTime_mono_horizon A 1 (Nat.cast_nonneg t₁) (Nat.cast_le.mpr ht) ω

/-- Scaling identity between `cadlagGridHittingTime` and `discreteTruncatedHittingTime`. -/
theorem cadlagGridHittingTime_nat_mul (A : Set X) {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ)
    (ω : { ω : ℝ≥0 → X // IsCadlag ω }) :
    cadlagGridHittingTime A Δ ((n : ℝ) * Δ) ω =
      Δ * discreteTruncatedHittingTime A n (fun k ↦ ω.1 (Real.toNNReal ((k : ℝ) * Δ))) := by
  let g : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal ((k : ℝ) * Δ)
  have hg_coe (k : ℕ) : (g k : ℝ) = Δ * (k : ℝ) := by
    dsimp only [g]; rw [Real.coe_toNNReal _ (by positivity), mul_comm]
  have hfl : ⌊((n : ℝ) * Δ) / Δ⌋₊ = n := by
    rw [mul_div_cancel_right₀ (n : ℝ) hΔ.ne', Nat.floor_natCast]
  let S_nat : Set ℕ := insert n {k : ℕ | k ≤ n ∧ ω.1 (g k) ∈ A}; apply le_antisymm
  · rw [discreteTruncatedHittingTime_def]
    change cadlagGridHittingTime A Δ ((n : ℝ) * Δ) ω ≤ Δ * ((sInf S_nat : ℕ) : ℝ)
    rw [← hg_coe (sInf S_nat)]
    have hmem_sInf : sInf S_nat ∈ S_nat := Nat.sInf_mem (insert_nonempty n _)
    rcases hmem_sInf with h_eq | ⟨hk_le, hk_A⟩
    · exact h_eq ▸ cadlagGridHittingTime_le_toNNReal A Δ ((n : ℝ) * Δ) ω
    · exact cadlagGridHittingTime_le_of_mem
        (mem_cadlagGridFinset_iff_range.mpr ⟨sInf S_nat, by omega, rfl⟩) hk_A
  · refine le_cadlagGridHittingTime_iff.mpr ⟨?_, fun s hs hA ↦ ?_⟩
    · change Δ * discreteTruncatedHittingTime A n (fun k ↦ ω.1 (g k)) ≤ (g n : ℝ)
      rw [hg_coe n]; exact mul_le_mul_of_nonneg_left (discreteTruncatedHittingTime_le _ n _) hΔ.le
    · obtain ⟨k, hk_lt, rfl⟩ := mem_cadlagGridFinset_iff_range.mp hs
      rw [discreteTruncatedHittingTime_def]; change Δ * ((sInf S_nat : ℕ) : ℝ) ≤ (g k : ℝ)
      rw [hg_coe k]; exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.sInf_le (Or.inr ⟨by omega, hA⟩ : k ∈ S_nat)) hΔ.le

/-- Cylindrical measurability of `cadlagGridHittingTime A Δ t` whenever `A` is measurable. -/
theorem measurable_cadlagGridHittingTime [MeasurableSpace X] {A : Set X} (hA : MeasurableSet A)
    (Δ t : ℝ) : Measurable (cadlagGridHittingTime A Δ t) := by
  classical
  let f (G : Finset ℝ≥0) (ω : { ω : ℝ≥0 → X // IsCadlag ω }) : ℝ :=
    sInf (insert (Real.toNNReal t : ℝ) ((fun s : ℝ≥0 ↦ (s : ℝ)) '' {s : ℝ≥0 | s ∈ G ∧ ω.1 s ∈ A}))
  suffices ∀ G : Finset ℝ≥0, Measurable (f G) from this (cadlagGridFinset Δ t)
  intro G; induction G using Finset.cons_induction with
  | empty =>
    have heq : f ∅ = fun _ ↦ (Real.toNNReal t : ℝ) := by ext ω; simp [f]
    rw [heq]; exact measurable_const
  | cons a G ha ih =>
    have heq : f (G.cons a ha) =
        Set.piecewise {ω | ω.1 a ∈ A} (fun ω ↦ min (a : ℝ) (f G ω)) (f G) := by
      ext ω; let SG : Set ℝ := insert (Real.toNNReal t : ℝ)
        ((fun s : ℝ≥0 ↦ (s : ℝ)) '' {s : ℝ≥0 | s ∈ G ∧ ω.1 s ∈ A})
      have hSG_bdd : BddBelow SG := by refine ⟨0, ?_⟩; rintro _ (rfl | ⟨s, -, rfl⟩) <;> positivity
      simp only [f, Set.piecewise, Set.mem_ofPred_eq]; split_ifs with hωa
      · have hset : insert (Real.toNNReal t : ℝ)
            ((fun s : ℝ≥0 ↦ (s : ℝ)) '' {s : ℝ≥0 | s ∈ G.cons a ha ∧ ω.1 s ∈ A}) =
            insert (a : ℝ) SG := by
          ext r; simp only [SG, Finset.mem_cons, Set.mem_insert_iff, Set.mem_image,
            Set.mem_ofPred_eq]; aesop
        rw [hset, csInf_insert hSG_bdd (insert_nonempty _ _)]
      · have hset : insert (Real.toNNReal t : ℝ)
            ((fun s : ℝ≥0 ↦ (s : ℝ)) '' {s : ℝ≥0 | s ∈ G.cons a ha ∧ ω.1 s ∈ A}) = SG := by
          ext r; simp only [SG, Finset.mem_cons, Set.mem_insert_iff, Set.mem_image,
            Set.mem_ofPred_eq]; aesop
        rw [hset]
    rw [heq]; exact Measurable.piecewise (hA.preimage (measurable_cadlagEval a))
      (measurable_const.min ih) ih

/-- **Convergence of step-grid hitting times on discrete state spaces**: as `Δ k > 0` tends to `0`
and `t k` tends to `+∞`, `ENNReal.ofReal (cadlagGridHittingTime A (Δ k) (t k) ω)` converges to
`cadlagHittingTime A ω`. -/
theorem tendsto_cadlagGridHittingTime [DiscreteTopology X] (A : Set X)
    (ω : { ω : ℝ≥0 → X // IsCadlag ω }) {Δ t : ℕ → ℝ} (hΔ_pos : ∀ k, 0 < Δ k)
    (hΔ_lim : Tendsto Δ atTop (𝓝 0)) (ht_lim : Tendsto t atTop atTop) :
    Tendsto (fun k ↦ ENNReal.ofReal (cadlagGridHittingTime A (Δ k) (t k) ω))
      atTop (𝓝 (cadlagHittingTime A ω)) := by
  rcases eq_or_lt_of_le (le_top : cadlagHittingTime A ω ≤ ⊤) with htop | hlt_top
  · rw [htop]; have hnone : ∀ s : ℝ≥0, ω.1 s ∉ A := cadlagHittingTime_eq_top_iff.mp htop
    have heq : (fun k ↦ ENNReal.ofReal (t k)) =ᶠ[atTop]
        (fun k ↦ ENNReal.ofReal (cadlagGridHittingTime A (Δ k) (t k) ω)) := by
      filter_upwards [ht_lim.eventually_ge_atTop 0] with k htk
      have hempty : {s : ℝ≥0 | s ∈ cadlagGridFinset (Δ k) (t k) ∧ ω.1 s ∈ A} = ∅ := by
        ext s; simp [hnone s]
      simp [cadlagGridHittingTime_def, hempty, Real.coe_toNNReal (t k) htk]
    refine (ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun r ↦ ?_).congr' heq
    filter_upwards [ht_lim.eventually_gt_atTop (r : ℝ)] with k htk
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt r.coe_nonneg htk)).mpr htk
  · let τ₀ : ℝ≥0 := (cadlagHittingTime A ω).toNNReal
    have hτ₀_coe : (τ₀ : ℝ≥0∞) = cadlagHittingTime A ω := ENNReal.coe_toNNReal hlt_top.ne
    have hmem_τ₀ : ω.1 τ₀ ∈ A := mem_of_cadlagHittingTime_lt_top hlt_top
    obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((ω.2.isRightContinuous τ₀).tendsto ((isOpen_discrete ({ω.1 τ₀} : Set X)).mem_nhds rfl))
    suffices hreal : Tendsto (fun k ↦ cadlagGridHittingTime A (Δ k) (t k) ω) atTop (𝓝 (τ₀ : ℝ)) by
      have hc := (ENNReal.continuous_ofReal.tendsto (τ₀ : ℝ)).comp hreal
      rwa [ENNReal.ofReal_coe_nnreal, hτ₀_coe] at hc
    rw [Metric.tendsto_atTop]; intro ε hε; let η : ℝ := min ε δ₀
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (((tendsto_order.mp hΔ_lim).2 η (lt_min hε hδ₀_pos)).and
        (ht_lim.eventually_ge_atTop ((τ₀ : ℝ) + η)))
    refine ⟨K, fun k hk ↦ ?_⟩; obtain ⟨hΔk_lt, htk_ge⟩ := hK k hk
    have htk_nn : 0 ≤ t k := by linarith [NNReal.coe_nonneg τ₀, lt_min hε hδ₀_pos]
    have hlow : (τ₀ : ℝ) ≤ cadlagGridHittingTime A (Δ k) (t k) ω :=
      le_cadlagGridHittingTime_iff.mpr
        ⟨by rw [Real.coe_toNNReal (t k) htk_nn]; linarith [lt_min hε hδ₀_pos],
          fun s _ hs_A ↦ NNReal.coe_le_coe.mpr
            (ENNReal.coe_le_coe.mp (hτ₀_coe ▸ cadlagHittingTime_le_of_mem hs_A))⟩
    let i : ℕ := ⌊(τ₀ : ℝ) / Δ k⌋₊ + 1; have hi_gt : (τ₀ : ℝ) < (i : ℝ) * Δ k :=
      (div_lt_iff₀ (hΔ_pos k)).mp (by exact_mod_cast Nat.lt_floor_add_one ((τ₀ : ℝ) / Δ k))
    have hi_le : (i : ℝ) * Δ k ≤ (τ₀ : ℝ) + Δ k := by
      have hfl := Nat.floor_le (div_nonneg (NNReal.coe_nonneg τ₀) (hΔ_pos k).le)
      have hmul := mul_le_mul_of_nonneg_right
        (by push_cast [i]; linarith : (i : ℝ) ≤ (τ₀ : ℝ) / Δ k + 1) (hΔ_pos k).le
      rwa [add_mul, div_mul_cancel₀ _ (hΔ_pos k).ne', one_mul] at hmul
    let s₀ : ℝ≥0 := Real.toNNReal ((i : ℝ) * Δ k); have hs₀_coe : (s₀ : ℝ) = (i : ℝ) * Δ k :=
      Real.coe_toNNReal _ (by linarith [NNReal.coe_nonneg τ₀])
    have hs₀_dist : dist s₀ τ₀ < δ₀ := by
      rw [NNReal.dist_eq, hs₀_coe, abs_of_pos (sub_pos.mpr hi_gt)]; linarith [min_le_right ε δ₀]
    have hs₀_A : ω.1 s₀ ∈ A :=
      (hball ⟨Metric.mem_ball.mpr hs₀_dist, NNReal.coe_lt_coe.mp (hs₀_coe ▸ hi_gt)⟩).symm ▸ hmem_τ₀
    have hhigh : cadlagGridHittingTime A (Δ k) (t k) ω ≤ (s₀ : ℝ) :=
      cadlagGridHittingTime_le_of_mem
        ((mem_cadlagGridFinset_iff (hΔ_pos k) htk_nn).mpr ⟨i, by linarith, rfl⟩) hs₀_A
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith [hs₀_coe, min_le_left ε δ₀]

/-- **Cylindrical measurability of `cadlagHittingTime`** on a discrete state space whenever `A`
is measurable. -/
theorem measurable_cadlagHittingTime [DiscreteTopology X] [MeasurableSpace X] {A : Set X}
    (hA : MeasurableSet A) : Measurable (cadlagHittingTime (X := X) A) :=
  measurable_of_tendsto_metrizable
    (f := fun (k : ℕ) ω ↦ ENNReal.ofReal (cadlagGridHittingTime A ((2⁻¹ : ℝ) ^ k) (k : ℝ) ω))
    (fun k ↦ ENNReal.measurable_ofReal.comp (measurable_cadlagGridHittingTime hA _ _))
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_cadlagGridHittingTime A ω (fun _ ↦ by positivity)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
      tendsto_natCast_atTop_atTop)
end GridHittingProps
end DiscreteAndGridHitting
end CadlagSpaceAndHitting
end PaperLib.ProbabilityTheory

/-! ### 2. Contraction products, exponential Euler error, and evolution approximation -/

namespace PaperLib.Matrix
open _root_.Matrix
section EvolutionBounds
open scoped Matrix.Norms.Operator
variable {X : Type*} [Fintype X]

private lemma linfty_opNorm_le_of_row_sum_le {M : Matrix X X ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ x : X, ∑ y : X, |M x y| ≤ C) : ‖M‖ ≤ C := by
  rw [Matrix.linfty_opNorm_def]
  have hnn : (Finset.univ.sup fun x : X ↦ ∑ y : X, ‖M x y‖₊) ≤ Real.toNNReal C :=
    Finset.sup_le fun x _ ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal C hC]; push_cast
      simpa [Real.norm_eq_abs] using hrow x
  exact (show ((Finset.univ.sup fun x : X ↦ ∑ y : X, ‖M x y‖₊ : ℝ≥0) : ℝ) ≤
      (Real.toNNReal C : ℝ) by exact_mod_cast hnn).trans_eq (Real.coe_toNNReal C hC)

private lemma row_sum_abs_le_linfty_opNorm (M : Matrix X X ℝ) (x : X) : ∑ y : X, |M x y| ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]; have hle : (∑ y : X, ‖M x y‖₊ : ℝ) ≤
      ((Finset.univ.sup fun i : X ↦ ∑ y : X, ‖M i y‖₊ : ℝ≥0) : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun i : X ↦ ∑ y : X, ‖M i y‖₊) (Finset.mem_univ x)
  simpa [Real.norm_eq_abs] using hle

private lemma linfty_opNorm_one_le_one [DecidableEq X] : ‖(1 : Matrix X X ℝ)‖ ≤ 1 := by
  refine linfty_opNorm_le_of_row_sum_le zero_le_one fun x ↦ ?_
  rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [Matrix.one_apply_ne hyx.symm]) (by simp)]; simp

private lemma neg_two_mul_diag_le_opNorm [DecidableEq X] {Q : Matrix X X ℝ}
    (hQ : Q.IsMarkovGenerator) (x : X) : -2 * Q x x ≤ ‖Q‖ := by
  have hsum : Q x x + ∑ y ∈ Finset.univ.erase x, Q x y = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ x)]; exact hQ.row_sum x
  have hrow : ∑ y : X, |Q x y| = -2 * Q x x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), abs_of_nonpos (hQ.diag_nonpos x),
      Finset.sum_congr rfl fun y hy ↦ abs_of_nonneg (hQ.offDiag (Finset.ne_of_mem_erase hy).symm)]
    linarith
  exact hrow ▸ row_sum_abs_le_linfty_opNorm Q x

/-- Forward-Euler stochasticity: for a Markov generator `Q`, `0 ≤ δ`, and `δ * ‖Q‖ ≤ 2`,
`1 + δ • Q` is row-stochastic. -/
theorem isStochasticMatrix_one_add_smul_of_isMarkovGenerator [DecidableEq X] {Q : Matrix X X ℝ}
    (hQ : Q.IsMarkovGenerator) {δ : ℝ} (hδ : 0 ≤ δ) (hδQ : δ * ‖Q‖ ≤ 2) :
    IsStochasticMatrix ((1 : Matrix X X ℝ) + δ • Q) := by
  rw [isStochasticMatrix_iff]; refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy; simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (neg_two_mul_diag_le_opNorm hQ x) hδ]
    · simp only [Matrix.add_apply, Matrix.one_apply_ne hxy, zero_add, Matrix.smul_apply,
        smul_eq_mul]; exact mul_nonneg hδ (hQ.offDiag hxy)
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hQ.row_sum x, mul_zero, add_zero]
    rw [Finset.sum_eq_single x (fun y _ hyx ↦ Matrix.one_apply_ne hyx.symm) (by simp),
      Matrix.one_apply_eq]

private lemma norm_list_prod_le_one [DecidableEq X] {As : List (Matrix X X ℝ)}
    (hAs : ∀ A ∈ As, ‖A‖ ≤ 1) : ‖As.prod‖ ≤ 1 := by
  induction As with
  | nil => simpa using linfty_opNorm_one_le_one
  | cons A rest ih =>
    rw [List.prod_cons]; exact (Matrix.linfty_opNorm_mul A rest.prod).trans
      ((mul_le_mul (hAs A List.mem_cons_self) (ih fun M hM ↦ hAs M (List.mem_cons_of_mem A hM))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- **Contraction `Fin n`-product telescoping bound**: if `‖A i‖ ≤ 1` and `‖B i‖ ≤ 1` for all `i`,
then `‖(List.ofFn A).prod - (List.ofFn B).prod‖ ≤ ∑ i, ‖A i - B i‖`. -/
theorem norm_listProd_sub_listProd_le [DecidableEq X] {n : ℕ} {A B : Fin n → Matrix X X ℝ}
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1) :
    ‖(List.ofFn A).prod - (List.ofFn B).prod‖ ≤ ∑ i : Fin n, ‖A i - B i‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.sum_univ_succ,
      show A 0 * (List.ofFn fun i : Fin n ↦ A i.succ).prod -
          B 0 * (List.ofFn fun i : Fin n ↦ B i.succ).prod =
        (A 0 - B 0) * (List.ofFn fun i : Fin n ↦ A i.succ).prod +
          B 0 * ((List.ofFn fun i : Fin n ↦ A i.succ).prod -
            (List.ofFn fun i : Fin n ↦ B i.succ).prod) by noncomm_ring]
    have hP : ‖(List.ofFn fun i : Fin n ↦ A i.succ).prod‖ ≤ 1 := norm_list_prod_le_one
      fun M hM ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM; exact hA i.succ
    have h1 := (Matrix.linfty_opNorm_mul (A 0 - B 0) _).trans
      ((mul_le_mul_of_nonneg_left hP (norm_nonneg (A 0 - B 0))).trans_eq (mul_one _))
    have h2 := (Matrix.linfty_opNorm_mul (B 0) ((List.ofFn fun i : Fin n ↦ A i.succ).prod -
      (List.ofFn fun i : Fin n ↦ B i.succ).prod)).trans (((mul_le_mul_of_nonneg_right (hB 0)
      (norm_nonneg _)).trans_eq (one_mul _)).trans (ih (fun i ↦ hA i.succ) (fun i ↦ hB i.succ)))
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma continuous_linfty_opNorm : Continuous (fun M : Matrix X X ℝ ↦ ‖M‖) :=
  @continuous_norm (Matrix X X ℝ) _

private lemma integral_sub_mul_eq (r s C : ℝ) :
    ∫ u in r..s, (u - r) * C = (1 / 2) * (s - r) ^ 2 * C := by
  have hd : ∀ u ∈ uIcc r s,
      HasDerivAt (fun v : ℝ ↦ (1 / 2) * (v - r) ^ 2 * C) ((u - r) * C) u := fun u _ ↦ by
    simpa using ((((hasDerivAt_pow 2 (u - r)).comp u ((hasDerivAt_id u).sub_const r)).const_mul
      (1 / 2 : ℝ)).mul_const C).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable r s)]; ring

private lemma norm_exp_smul_sub_one_le [DecidableEq X] {Q : Matrix X X ℝ}
    (hQ : Q.IsMarkovGenerator) {s : ℝ} (hs : 0 ≤ s) : ‖NormedSpace.exp (s • Q) - 1‖ ≤ s * ‖Q‖ := by
  have heq := Matrix.exp_smul_sub_eq_matrixIntervalIntegral Q 0 s
  rw [zero_smul, NormedSpace.exp_zero] at heq; rw [heq]
  have hcont : Continuous (fun u : ℝ ↦ NormedSpace.exp (u • Q) * Q) :=
    (Matrix.continuous_exp_smul Q).matrix_mul continuous_const
  refine (Matrix.linfty_opNorm_matrixIntervalIntegral_le hs
    (fun i j ↦ Matrix.intervalIntegrable_apply_of_continuous hcont 0 s i j)
    ((continuous_linfty_opNorm.comp hcont).intervalIntegrable 0 s)).trans ?_
  refine (intervalIntegral.integral_mono_on (g := fun _ ↦ ‖Q‖) hs
    ((continuous_linfty_opNorm.comp hcont).intervalIntegrable 0 s)
    intervalIntegrable_const fun u hu ↦ ?_).trans_eq (by simp)
  exact (Matrix.linfty_opNorm_mul _ _).trans
    ((mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_exp_smul_le hQ hu.1)
      (norm_nonneg Q)).trans_eq (one_mul _))

/-- **First-order Taylor remainder for a Markov generator exponential**: for any Markov generator
`Q` and `0 ≤ Δ`, `‖NormedSpace.exp (Δ • Q) - (1 + Δ • Q)‖ ≤ (1 / 2) * Δ ^ 2 * ‖Q‖ ^ 2`. -/
theorem norm_exp_smul_sub_one_add_smul_le [DecidableEq X] {Q : Matrix X X ℝ}
    (hQ : Q.IsMarkovGenerator) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ‖NormedSpace.exp (Δ • Q) - (1 + Δ • Q)‖ ≤ (1 / 2) * Δ ^ 2 * ‖Q‖ ^ 2 := by
  have hcont₁ : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • Q) * Q) :=
    (Matrix.continuous_exp_smul Q).matrix_mul continuous_const
  have h1 := Matrix.exp_smul_sub_eq_matrixIntervalIntegral Q 0 Δ
  rw [zero_smul, NormedSpace.exp_zero] at h1; have hsub := Matrix.matrixIntervalIntegral_sub
    (fun i j ↦ Matrix.intervalIntegrable_apply_of_continuous hcont₁ 0 Δ i j)
    (fun i j ↦ Matrix.intervalIntegrable_apply_of_continuous (A := fun _ ↦ Q)
      continuous_const 0 Δ i j)
  have hint_eq : NormedSpace.exp (Δ • Q) - (1 + Δ • Q) =
      matrixIntervalIntegral (fun s ↦ (NormedSpace.exp (s • Q) - 1) * Q) 0 Δ := by
    have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • Q) * Q - Q) =
        (fun s : ℝ ↦ (NormedSpace.exp (s • Q) - 1) * Q) := by ext s; noncomm_ring
    rw [show NormedSpace.exp (Δ • Q) - (1 + Δ • Q) = (NormedSpace.exp (Δ • Q) - 1) - Δ • Q by abel,
      h1, show Δ • Q = matrixIntervalIntegral (fun _ ↦ Q) 0 Δ by
        simpa using (Matrix.matrixIntervalIntegral_const Q 0 Δ).symm, ← hsub, hfun]
  rw [hint_eq]; have hcont : Continuous (fun s : ℝ ↦ (NormedSpace.exp (s • Q) - 1) * Q) :=
    ((Matrix.continuous_exp_smul Q).sub continuous_const).matrix_mul continuous_const
  refine (Matrix.linfty_opNorm_matrixIntervalIntegral_le hΔ
    (fun i j ↦ Matrix.intervalIntegrable_apply_of_continuous hcont 0 Δ i j)
    ((continuous_linfty_opNorm.comp hcont).intervalIntegrable 0 Δ)).trans ?_
  refine (intervalIntegral.integral_mono_on (g := fun s ↦ (s - 0) * ‖Q‖ ^ 2) hΔ
    ((continuous_linfty_opNorm.comp hcont).intervalIntegrable 0 Δ)
    (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable 0 Δ)
    fun s hs ↦ ?_).trans_eq ((integral_sub_mul_eq 0 Δ (‖Q‖ ^ 2)).trans (by ring))
  simpa [sub_zero, sq, mul_assoc] using (Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (norm_exp_smul_sub_one_le hQ hs.1) (norm_nonneg Q))

theorem norm_exp_smul_sub_one_add_smul_le_sq [DecidableEq X] {Q : Matrix X X ℝ}
    (hQ : Q.IsMarkovGenerator) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ‖NormedSpace.exp (Δ • Q) - (1 + Δ • Q)‖ ≤ Δ ^ 2 * ‖Q‖ ^ 2 :=
  (norm_exp_smul_sub_one_add_smul_le hQ hΔ).trans (by nlinarith [sq_nonneg (Δ * ‖Q‖)])

private lemma euler_list_prod_bounds [DecidableEq X] {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    {L : List (Matrix X X ℝ)} (h1 : ∀ R ∈ L, ‖(1 : Matrix X X ℝ) + δ • R‖ ≤ 1)
    (hR : ∀ R ∈ L, ‖R‖ ≤ B) :
    ‖(L.map (fun R ↦ (1 : Matrix X X ℝ) + δ • R)).prod - 1‖ ≤ (L.length : ℝ) * (δ * B) ∧
      ‖(L.map (fun R ↦ (1 : Matrix X X ℝ) + δ • R)).prod - (1 + δ • L.sum)‖ ≤
        ((L.length : ℝ) * ((L.length : ℝ) - 1) / 2) * (δ * B) ^ 2 := by
  induction L with
  | nil => simp
  | cons R rest ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun M hM ↦ h1 M (List.mem_cons_of_mem R hM))
      (fun M hM ↦ hR M (List.mem_cons_of_mem R hM))
    let P := (rest.map (fun M ↦ (1 : Matrix X X ℝ) + δ • M)).prod
    have hP : ‖P‖ ≤ 1 := norm_list_prod_le_one fun E hE ↦ by
      obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hE; exact h1 M (List.mem_cons_of_mem R hM)
    have hδR : ‖δ • R‖ ≤ δ * B := by
      rw [norm_smul, Real.norm_of_nonneg hδ];
        exact mul_le_mul_of_nonneg_left (hR R List.mem_cons_self) hδ
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_one]
    change ‖((1 : Matrix X X ℝ) + δ • R) * P - 1‖ ≤ _ ∧
      ‖((1 : Matrix X X ℝ) + δ • R) * P - (1 + δ • (R + rest.sum))‖ ≤ _
    refine ⟨?_, ?_⟩
    · rw [show ((1 : Matrix X X ℝ) + δ • R) * P - 1 = (P - 1) + (δ • R) * P by noncomm_ring]
      have hm : ‖(δ • R) * P‖ ≤ δ * B := (Matrix.linfty_opNorm_mul _ _).trans
        ((mul_le_mul hδR hP (norm_nonneg _) (mul_nonneg hδ hB)).trans_eq (mul_one _))
      exact ((norm_add_le _ _).trans (add_le_add ih1 hm)).trans_eq (by ring)
    · rw [show ((1 : Matrix X X ℝ) + δ • R) * P - (1 + δ • (R + rest.sum)) =
          (P - (1 + δ • rest.sum)) + (δ • R) * (P - 1) by rw [smul_add]; noncomm_ring]
      have hm : ‖(δ • R) * (P - 1)‖ ≤ (rest.length : ℝ) * (δ * B) ^ 2 :=
        ((Matrix.linfty_opNorm_mul _ _).trans
          (mul_le_mul hδR ih1 (norm_nonneg _) (mul_nonneg hδ hB))).trans_eq (by ring)
      exact ((norm_add_le _ _).trans (add_le_add ih2 hm)).trans_eq (by ring)

/-- **Inhomogeneous forward-Euler product vs. mean first-order step**: for `1 ≤ m`, Markov
generators `Qs i` with `‖Qs i‖ ≤ B`, and `0 ≤ Δ` with `Δ * B ≤ 2`, the product of
`1 + (Δ / m) • Qs i` differs from `1 + Δ • ((m : ℝ)⁻¹ • ∑ i, Qs i)` by at most
`(1 / 2) * Δ ^ 2 * B ^ 2`. -/
theorem norm_listProd_euler_sub_one_add_smul_mean_le [DecidableEq X] {m : ℕ} (hm : 1 ≤ m)
    {Qs : Fin m → Matrix X X ℝ} (hQ : ∀ i, (Qs i).IsMarkovGenerator) {B : ℝ}
    (hB : ∀ i, ‖Qs i‖ ≤ B) {Δ : ℝ} (hΔ : 0 ≤ Δ) (hΔB : Δ * B ≤ 2) :
    ‖(List.ofFn fun i : Fin m ↦ (1 : Matrix X X ℝ) + (Δ / (m : ℝ)) • Qs i).prod -
        (1 + Δ • ((m : ℝ)⁻¹ • ∑ i : Fin m, Qs i))‖ ≤ (1 / 2) * Δ ^ 2 * B ^ 2 := by
  have hB_nn : 0 ≤ B := (norm_nonneg (Qs ⟨0, hm⟩)).trans (hB ⟨0, hm⟩)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let δ : ℝ := Δ / (m : ℝ)
  have hL1 : ∀ R ∈ List.ofFn Qs, ‖(1 : Matrix X X ℝ) + δ • R‖ ≤ 1 := fun R hR ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hR; have hδQ : δ * ‖Qs i‖ ≤ 2 :=
      ((mul_le_mul_of_nonneg_right (div_le_self hΔ (by exact_mod_cast hm)) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hB i) hΔ)).trans hΔB
    exact Matrix.linfty_opNorm_le_one_of_isStochasticMatrix
      (isStochasticMatrix_one_add_smul_of_isMarkovGenerator (hQ i) (div_nonneg hΔ hm_pos.le) hδQ)
  have hmain := (euler_list_prod_bounds (div_nonneg hΔ hm_pos.le) hB_nn hL1
    (fun R hR ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hR; exact hB i)).2
  rw [List.map_ofFn, show ((fun R ↦ (1 : Matrix X X ℝ) + δ • R) ∘ Qs) =
      fun i : Fin m ↦ (1 : Matrix X X ℝ) + (Δ / (m : ℝ)) • Qs i from rfl,
    show δ • (List.ofFn Qs).sum = Δ • ((m : ℝ)⁻¹ • ∑ i : Fin m, Qs i) by
      dsimp only [δ]; rw [List.sum_ofFn, smul_smul, div_eq_mul_inv], List.length_ofFn] at hmain
  have hm_le : (m : ℝ) * ((m : ℝ) - 1) ≤ (m : ℝ) ^ 2 := by nlinarith
  exact hmain.trans ((by gcongr : ((m : ℝ) * ((m : ℝ) - 1) / 2) * (δ * B) ^ 2 ≤
    ((m : ℝ) ^ 2 / 2) * ((Δ / (m : ℝ)) * B) ^ 2).trans_eq (by field_simp [hm_pos.ne']))

/-- **Inhomogeneous forward-Euler product vs. matrix exponential of the mean generator**: for
`1 ≤ m`, Markov generators `Qs i` with `‖Qs i‖ ≤ B`, and `0 ≤ Δ` with `Δ * B ≤ 2`, the product of
`1 + (Δ / m) • Qs i` differs from `NormedSpace.exp (Δ • ((m : ℝ)⁻¹ • ∑ i, Qs i))` by at most
`Δ ^ 2 * B ^ 2`. -/
theorem norm_listProd_euler_sub_exp_mean_le [DecidableEq X] {m : ℕ} (hm : 1 ≤ m)
    {Qs : Fin m → Matrix X X ℝ} (hQ : ∀ i, (Qs i).IsMarkovGenerator) {B : ℝ}
    (hB : ∀ i, ‖Qs i‖ ≤ B) {Δ : ℝ} (hΔ : 0 ≤ Δ) (hΔB : Δ * B ≤ 2) :
    ‖(List.ofFn fun i : Fin m ↦ (1 : Matrix X X ℝ) + (Δ / (m : ℝ)) • Qs i).prod -
        NormedSpace.exp (Δ • ((m : ℝ)⁻¹ • ∑ i : Fin m, Qs i))‖ ≤ Δ ^ 2 * B ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let Qbar : Matrix X X ℝ := (m : ℝ)⁻¹ • ∑ i : Fin m, Qs i
  have hsum_gen : ∀ s : Finset (Fin m), (∑ i ∈ s, Qs i).IsMarkovGenerator := fun s ↦
    Finset.cons_induction Matrix.isMarkovGenerator_zero
      (fun i s' hi ih ↦ by rw [Finset.sum_cons hi]; exact (hQ i).add ih) s
  have hQbar_gen : Qbar.IsMarkovGenerator := (hsum_gen Finset.univ).smul (inv_nonneg.mpr hm_pos.le)
  have hQbar_norm : ‖Qbar‖ ≤ B := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    exact ((mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hB i))
      (inv_nonneg.mpr hm_pos.le))).trans_eq (by simp [hm_pos.ne'])
  have h1 := norm_listProd_euler_sub_one_add_smul_mean_le hm hQ hB hΔ hΔB
  have h2 : ‖(1 + Δ • Qbar) - NormedSpace.exp (Δ • Qbar)‖ ≤ (1 / 2) * Δ ^ 2 * B ^ 2 := by
    rw [norm_sub_rev]; exact (norm_exp_smul_sub_one_add_smul_le hQbar_gen hΔ).trans (by gcongr)
  let P_m := (List.ofFn fun i : Fin m ↦ (1 : Matrix X X ℝ) + (Δ / (m : ℝ)) • Qs i).prod
  exact ((by simpa [sub_add_sub_cancel] using
    norm_add_le (P_m - (1 + Δ • Qbar)) ((1 + Δ • Qbar) - NormedSpace.exp (Δ • Qbar)) :
    ‖P_m - NormedSpace.exp (Δ • Qbar)‖ ≤ _).trans (add_le_add h1 h2)).trans_eq (by ring)

theorem norm_listProd_euler_sub_exp_mean_le_two [DecidableEq X] {m : ℕ} (hm : 1 ≤ m)
    {Qs : Fin m → Matrix X X ℝ} (hQ : ∀ i, (Qs i).IsMarkovGenerator) {B : ℝ}
    (hB : ∀ i, ‖Qs i‖ ≤ B) {Δ : ℝ} (hΔ : 0 ≤ Δ) (hΔB : Δ * B ≤ 2) :
    ‖(List.ofFn fun i : Fin m ↦ (1 : Matrix X X ℝ) + (Δ / (m : ℝ)) • Qs i).prod -
        NormedSpace.exp (Δ • ((m : ℝ)⁻¹ • ∑ i : Fin m, Qs i))‖ ≤ 2 * Δ ^ 2 * B ^ 2 :=
  (norm_listProd_euler_sub_exp_mean_le hm hQ hB hΔ hΔB).trans (by nlinarith [sq_nonneg (Δ * B)])

/-- **Convexity of matrix interval averages**: if `𝓠` is a closed convex bounded set of matrices
and `a` is measurable into `𝓠` on `(r, s]` (`r < s`), `(s - r)⁻¹ • matrixIntervalIntegral a r s`
belongs to `𝓠`. -/
theorem averageGenerator_mem_of_convex_isClosed {𝓠 : Set (Matrix X X ℝ)} (hcl : IsClosed 𝓠)
    (hconv : Convex ℝ 𝓠) {B : ℝ} (hB : ∀ Q ∈ 𝓠, ‖Q‖ ≤ B) {a : ℝ → Matrix X X ℝ}
    (hmeas : Measurable a) {r s : ℝ} (hrs : r < s) (ha_mem : ∀ u ∈ Ioc r s, a u ∈ 𝓠) :
    (s - r)⁻¹ • matrixIntervalIntegral a r s ∈ 𝓠 := by
  let L : (X → X → ℝ) →L[ℝ] Matrix X X ℝ :=
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i) }
  let f : ℝ → X → X → ℝ := fun u i j ↦ a u i j; have hf_meas : Measurable f :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hmeas.eval_matrix
  have hB_nn : 0 ≤ B := (norm_nonneg (a s)).trans (hB (a s) (ha_mem s ⟨hrs, le_rfl⟩))
  have hf_int : IntegrableOn f (Ioc r s) volume := by
    refine ⟨hf_meas.aestronglyMeasurable.restrict,
      .restrict_of_bounded (C := B) measure_Ioc_lt_top ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (pi_norm_le_iff_of_nonneg hB_nn).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hB_nn).mpr
      fun j ↦ (Matrix.norm_apply_le_linfty_opNorm (a u) i j).trans (hB (a u) (ha_mem u hu))
  have h0 : volume (Ioc r s) ≠ 0 := by
    rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hrs)).ne'
  have havg_mem : (⨍ u in Ioc r s, f u) ∈ L ⁻¹' 𝓠 :=
    (hconv.linear_preimage L.toLinearMap).set_average_mem (hcl.preimage L.continuous) h0
      measure_Ioc_lt_top.ne ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ha_mem u hu) hf_int
  have havg_eq : L (⨍ u in Ioc r s, f u) = (s - r)⁻¹ • matrixIntervalIntegral a r s := by
    ext i j; let proj : (X → X → ℝ) →L[ℝ] ℝ :=
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := (continuous_apply j).comp (continuous_apply i) }
    change proj (⨍ u in Ioc r s, f u) = ((s - r)⁻¹ • matrixIntervalIntegral a r s) i j
    rw [MeasureTheory.setAverage_eq, map_smul, ← proj.integral_comp_comm hf_int,
      Real.volume_real_Ioc_of_le hrs.le]
    change (s - r)⁻¹ * ∫ u in Ioc r s, a u i j = (s - r)⁻¹ * ∫ u in r..s, a u i j
    rw [intervalIntegral.integral_of_le hrs.le]
  exact havg_eq ▸ havg_mem

private lemma intervalIntegrable_continuousOn_mul_gen {M a : ℝ → Matrix X X ℝ} {r s B_M B_a : ℝ}
    (hrs : r ≤ s) (hBM : 0 ≤ B_M) (hcont : ContinuousOn M (Icc r s)) (hmeas : Measurable a)
    (hM_le : ∀ u ∈ Icc r s, ‖M u‖ ≤ B_M) (ha_le : ∀ u ∈ Icc r s, ‖a u‖ ≤ B_a) (i j : X) :
    IntervalIntegrable (fun u ↦ (M u * a u) i j) volume r s := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hrs]
  have haesm : AEStronglyMeasurable (fun u ↦ (M u * a u) i j) (volume.restrict (Icc r s)) := by
    rw [show (fun u ↦ (M u * a u) i j) = ∑ k : X, fun u ↦ M u i k * a u k j by
      ext u; simp [Matrix.mul_apply]]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦
      (((continuous_apply_apply i k).comp_continuousOn hcont).aestronglyMeasurable
        measurableSet_Icc).mul (hmeas.eval_matrix.aestronglyMeasurable.restrict)
  refine ⟨haesm, .restrict_of_bounded (C := B_M * B_a) measure_Icc_lt_top ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact (Matrix.norm_apply_le_linfty_opNorm (M u * a u) i j).trans
    ((Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul (hM_le u hu) (ha_le u hu) (norm_nonneg _) hBM))

private lemma linfty_opNorm_matrixIntervalIntegral_le_of_bound {F : ℝ → Matrix X X ℝ}
    {g : ℝ → ℝ} {r s C : ℝ} (hrs : r ≤ s) (hC : 0 ≤ C)
    (hint : ∀ i j : X, IntervalIntegrable (fun u ↦ F u i j) volume r s)
    (hg_int : IntervalIntegrable g volume r s) (hg_eq : ∫ u in r..s, g u = C)
    (hbound : ∀ u ∈ Icc r s, ‖F u‖ ≤ g u) : ‖matrixIntervalIntegral F r s‖ ≤ C := by
  refine linfty_opNorm_le_of_row_sum_le hC fun i ↦ ?_
  refine (Matrix.sum_abs_matrixIntervalIntegral_row_le hrs i (hint i)).trans ?_
  have hrow_int : IntervalIntegrable (fun u ↦ ∑ j : X, |F u i j|) volume r s := by
    rw [show (fun u ↦ ∑ j : X, |F u i j|) = ∑ j : X, fun u ↦ |F u i j| by ext u; simp]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ (hint i j).abs
  exact (intervalIntegral.integral_mono_on hrs hrow_int hg_int fun u hu ↦
    (row_sum_abs_le_linfty_opNorm (F u) i).trans (hbound u hu)).trans_eq hg_eq

private lemma markovEvolution_sub_one_eq [DecidableEq X] {a : ℝ → Matrix X X ℝ}
    (ha : IsLocallyIntegrableGenerator a) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    markovEvolution a r s - 1 =
      matrixIntervalIntegral (fun u ↦ markovEvolution a r u * a u) r s := by
  ext i j; have h := markovEvolution_apply_eq_one_add_integral ha hr hrs i j
  simp only [Matrix.sub_apply, Matrix.matrixIntervalIntegral_apply]; linarith

/-- First-order Lipschitz drift bound `‖markovEvolution a r s - 1‖ ≤ (s - r) * B` for `0 ≤ r ≤ s`
when `‖a u‖ ≤ B` on `[r, s]`. -/
theorem norm_markovEvolution_sub_one_le [DecidableEq X] {a : ℝ → Matrix X X ℝ}
    (ha : IsLocallyIntegrableGenerator a) {B : ℝ} (hB_nn : 0 ≤ B) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) (hB : ∀ u ∈ Icc r s, ‖a u‖ ≤ B) : ‖markovEvolution a r s - 1‖ ≤ (s - r) * B := by
  rw [markovEvolution_sub_one_eq ha hr hrs]
  refine linfty_opNorm_matrixIntervalIntegral_le_of_bound (g := fun _ ↦ B) hrs
    (mul_nonneg (sub_nonneg.mpr hrs) hB_nn)
    (intervalIntegrable_continuousOn_mul_gen hrs zero_le_one
      (continuousOn_markovEvolution ha hr hrs) ha.measurable
      (fun u hu ↦ Matrix.linfty_opNorm_le_one_of_isStochasticMatrix
        (isStochasticMatrix_markovEvolution ha hr hu.1)) hB)
    intervalIntegrable_const (by simp) fun u hu ↦ ?_
  exact (Matrix.linfty_opNorm_mul _ _).trans (((mul_le_mul_of_nonneg_right
    (Matrix.linfty_opNorm_le_one_of_isStochasticMatrix
      (isStochasticMatrix_markovEvolution ha hr hu.1)) (norm_nonneg _)).trans_eq
    (one_mul _)).trans (hB u hu))

/-- **Local quadratic remainder for Carathéodory Markov evolutions**: for `0 ≤ r ≤ s` and
`‖a u‖ ≤ B` on `[r, s]`, `‖markovEvolution a r s - (1 + matrixIntervalIntegral a r s)‖ ≤
(1 / 2) * (s - r) ^ 2 * B ^ 2`. -/
theorem norm_markovEvolution_sub_one_add_integral_le [DecidableEq X] {a : ℝ → Matrix X X ℝ}
    (ha : IsLocallyIntegrableGenerator a) {B : ℝ} (hB_nn : 0 ≤ B) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) (hB : ∀ u ∈ Icc r s, ‖a u‖ ≤ B) :
    ‖markovEvolution a r s - (1 + matrixIntervalIntegral a r s)‖ ≤
      (1 / 2) * (s - r) ^ 2 * B ^ 2 := by
  have hint_P := intervalIntegrable_continuousOn_mul_gen hrs zero_le_one
    (continuousOn_markovEvolution ha hr hrs) ha.measurable
    (fun u hu ↦ Matrix.linfty_opNorm_le_one_of_isStochasticMatrix
      (isStochasticMatrix_markovEvolution ha hr hu.1)) hB
  have hint_a : ∀ i j : X, IntervalIntegrable (fun u ↦ a u i j) volume r s := fun i j ↦ by
    simpa using intervalIntegrable_continuousOn_mul_gen hrs zero_le_one
      (continuousOn_const (c := (1 : Matrix X X ℝ))) ha.measurable
      (fun _ _ ↦ linfty_opNorm_one_le_one) hB i j
  have hint_diff := intervalIntegrable_continuousOn_mul_gen hrs
    (mul_nonneg (sub_nonneg.mpr hrs) hB_nn)
    ((continuousOn_markovEvolution ha hr hrs).sub continuousOn_const) ha.measurable
    (fun u hu ↦ (norm_markovEvolution_sub_one_le ha hB_nn hr hu.1
      fun v hv ↦ hB v ⟨hv.1, hv.2.trans hu.2⟩).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.2]) hB_nn)) hB
  have heq : markovEvolution a r s - (1 + matrixIntervalIntegral a r s) =
      matrixIntervalIntegral (fun u ↦ (markovEvolution a r u - 1) * a u) r s := by
    have hfun : (fun u ↦ markovEvolution a r u * a u - a u) =
        (fun u ↦ (markovEvolution a r u - 1) * a u) := by ext u; noncomm_ring
    rw [show markovEvolution a r s - (1 + matrixIntervalIntegral a r s) =
        (markovEvolution a r s - 1) - matrixIntervalIntegral a r s by abel,
      markovEvolution_sub_one_eq ha hr hrs, ← Matrix.matrixIntervalIntegral_sub hint_P hint_a, hfun]
  rw [heq]
  refine linfty_opNorm_matrixIntervalIntegral_le_of_bound (g := fun u ↦ (u - r) * B ^ 2) hrs
    (by positivity) hint_diff
    (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable r s)
    (integral_sub_mul_eq r s (B ^ 2)) fun u hu ↦ ?_
  exact ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul
    (norm_markovEvolution_sub_one_le ha hB_nn hr hu.1 fun v hv ↦ hB v ⟨hv.1, hv.2.trans hu.2⟩)
    (hB u hu) (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr hu.1) hB_nn))).trans_eq (by ring)

theorem norm_markovEvolution_sub_one_add_average_le [DecidableEq X] {a : ℝ → Matrix X X ℝ}
    (ha : IsLocallyIntegrableGenerator a) {B : ℝ} (hB_nn : 0 ≤ B) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r < s) (hB : ∀ u ∈ Icc r s, ‖a u‖ ≤ B) :
    ‖markovEvolution a r s - (1 + (s - r) • ((s - r)⁻¹ • matrixIntervalIntegral a r s))‖ ≤
      (1 / 2) * (s - r) ^ 2 * B ^ 2 := by
  rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr hrs).ne', one_smul]
  exact norm_markovEvolution_sub_one_add_integral_le ha hB_nn hr hrs.le hB

private lemma markovEvolution_eq_ofFn_prod [DecidableEq X] {a : ℝ → Matrix X X ℝ}
    (ha : IsLocallyIntegrableGenerator a) :
    ∀ (n : ℕ) {s Δ : ℝ}, 0 ≤ s → 0 ≤ Δ → markovEvolution a s (s + (n : ℝ) * Δ) =
        (List.ofFn fun i : Fin n ↦
          markovEvolution a (s + (i.1 : ℝ) * Δ) (s + ((i.1 : ℝ) + 1) * Δ)).prod
  | 0, s, Δ, _, _ => by simp
  | n + 1, s, Δ, hs, hΔ => by
    rw [List.ofFn_succ, List.prod_cons]; have hle₂ : s + Δ ≤ s + ((n + 1 : ℕ) : ℝ) * Δ := by
      have : 0 ≤ (n : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg n) hΔ; push_cast; linarith
    have hcomp := markovEvolution_comp ha hs (by linarith : s ≤ s + Δ) hle₂
    have hih := markovEvolution_eq_ofFn_prod ha n (s := s + Δ) (Δ := Δ) (by linarith) hΔ
    rw [show s + Δ + (n : ℝ) * Δ = s + ((n + 1 : ℕ) : ℝ) * Δ by push_cast; ring] at hih
    rw [← hcomp, hih];
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
    refine congrArg _ (congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_)))
    have hi : ((i.succ : Fin (n + 1)) : ℕ) = i.1 + 1 := rfl
    exact congrArg₂ (markovEvolution a) (by rw [hi]; push_cast; ring) (by rw [hi]; push_cast; ring)

/-- **Quantitative Euler product approximation of `markovEvolution`** on `[s, t]` (`0 ≤ s ≤ t`). -/
theorem exists_euler_product_markovEvolution_le [DecidableEq X] {𝓠 : Set (Matrix X X ℝ)}
    (hcomp : IsCompact 𝓠) (hconv : Convex ℝ 𝓠) (hgen : ∀ Q ∈ 𝓠, Q.IsMarkovGenerator)
    {B : ℝ} (hB : ∀ Q ∈ 𝓠, ‖Q‖ ≤ B) {a : ℝ → Matrix X X ℝ} (hmeas : Measurable a)
    (ha_mem : ∀ u, a u ∈ 𝓠) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {n : ℕ} (hn : 1 ≤ n)
    (hstep : (t - s) * B ≤ 2 * (n : ℝ)) :
    ∃ Qs : Fin n → Matrix X X ℝ, (∀ i, Qs i ∈ 𝓠) ∧ ‖markovEvolution a s t -
          (List.ofFn fun i : Fin n ↦ (1 : Matrix X X ℝ) + ((t - s) / (n : ℝ)) • Qs i).prod‖ ≤
        (1 / 2) * (t - s) ^ 2 * B ^ 2 / (n : ℝ) := by
  have ha := ProbabilityTheory.isLocallyIntegrableGenerator_of_mem_isCompact hcomp hgen hmeas ha_mem
  have hB_nn : 0 ≤ B := (norm_nonneg (a 0)).trans (hB (a 0) (ha_mem 0))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · refine ⟨fun _ ↦ a 0, fun _ ↦ ha_mem 0, ?_⟩
    have hprod : (List.ofFn fun _i : Fin n ↦ (1 : Matrix X X ℝ)).prod = 1 := by
      clear * -; induction n with | zero => simp | succ k ih => rw [List.ofFn_succ,
        List.prod_cons, one_mul, ih]
    simp only [sub_self, zero_div, zero_smul, add_zero, hprod, markovEvolution_self, norm_zero]
    positivity
  · let Δ : ℝ := (t - s) / (n : ℝ)
    have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr hst_lt) hn_pos
    let r : ℕ → ℝ := fun k ↦ s + (k : ℝ) * Δ
    let Qs : Fin n → Matrix X X ℝ := fun i ↦ Δ⁻¹ • matrixIntervalIntegral a (r i.1) (r (i.1 + 1))
    have hr_sub (k : ℕ) : r (k + 1) - r k = Δ := by dsimp only [r]; push_cast; ring
    have hr_lt (k : ℕ) : r k < r (k + 1) := by linarith [hr_sub k]
    have hQs_mem (i : Fin n) : Qs i ∈ 𝓠 := by
      dsimp only [Qs]; rw [← hr_sub i.1]
      exact averageGenerator_mem_of_convex_isClosed hcomp.isClosed hconv hB hmeas (hr_lt i.1)
        fun u _ ↦ ha_mem u
    refine ⟨Qs, hQs_mem, ?_⟩
    rw [show markovEvolution a s t = markovEvolution a s (s + (n : ℝ) * Δ) by
      congr 1; dsimp only [Δ]; field_simp [hn_pos.ne']; ring,
      markovEvolution_eq_ofFn_prod ha n hs hΔ_pos.le]
    have hA_le (i : Fin n) : ‖markovEvolution a (s + (i.1 : ℝ) * Δ)
        (s + ((i.1 : ℝ) + 1) * Δ)‖ ≤ 1 :=
      Matrix.linfty_opNorm_le_one_of_isStochasticMatrix
        (isStochasticMatrix_markovEvolution ha (by positivity) (by linarith))
    have hE_le (i : Fin n) : ‖(1 : Matrix X X ℝ) + Δ • Qs i‖ ≤ 1 := by
      have hΔQ : Δ * ‖Qs i‖ ≤ 2 :=
        ((mul_le_mul_of_nonneg_left (hB (Qs i) (hQs_mem i)) hΔ_pos.le).trans_eq
          (by dsimp only [Δ]; ring)).trans ((div_le_iff₀ hn_pos).mpr hstep)
      exact Matrix.linfty_opNorm_le_one_of_isStochasticMatrix
        (isStochasticMatrix_one_add_smul_of_isMarkovGenerator (hgen (Qs i) (hQs_mem i))
          hΔ_pos.le hΔQ)
    have hloc (i : Fin n) : ‖markovEvolution a (s + (i.1 : ℝ) * Δ) (s + ((i.1 : ℝ) + 1) * Δ) -
            ((1 : Matrix X X ℝ) + Δ • Qs i)‖ ≤ (1 / 2) * Δ ^ 2 * B ^ 2 := by
      rw [show s + ((i.1 : ℝ) + 1) * Δ = r (i.1 + 1) by dsimp only [r]; push_cast; rfl]
      change ‖markovEvolution a (r i.1) (r (i.1 + 1)) -
        (1 + Δ • (Δ⁻¹ • matrixIntervalIntegral a (r i.1) (r (i.1 + 1))))‖ ≤ _
      rw [← hr_sub i.1]
      exact norm_markovEvolution_sub_one_add_average_le ha hB_nn (by dsimp only [r]; positivity)
        (hr_lt i.1) fun u _ ↦ hB (a u) (ha_mem u)
    exact ((norm_listProd_sub_listProd_le hA_le hE_le).trans
      (Finset.sum_le_sum fun i _ ↦ hloc i)).trans_eq (by simp [Δ]; field_simp [hn_pos.ne'])

/-- **Forward-Euler product approximation of `markovEvolution a s t`** on `[s, t]` (`0 ≤ s ≤ t`)
for a compact convex family `𝓠` of Markov generators. -/
theorem exists_euler_product_approx_markovEvolution_on [DecidableEq X] {𝓠 : Set (Matrix X X ℝ)}
    (hcomp : IsCompact 𝓠) (hconv : Convex ℝ 𝓠) (hgen : ∀ Q ∈ 𝓠, Q.IsMarkovGenerator)
    {a : ℝ → Matrix X X ℝ} (hmeas : Measurable a) (ha_mem : ∀ u, a u ∈ 𝓠) {s t ε : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ n ≥ m₀, ∃ Qs : Fin n → Matrix X X ℝ, (∀ i, Qs i ∈ 𝓠) ∧
      ‖markovEvolution a s t -
          (List.ofFn fun i : Fin n ↦ (1 : Matrix X X ℝ) + ((t - s) / (n : ℝ)) • Qs i).prod‖ <
        ε := by
  obtain ⟨Q_max, _, hQ_max⟩ :=
    hcomp.exists_isMaxOn ⟨a 0, ha_mem 0⟩ continuous_linfty_opNorm.continuousOn
  let B₀ : ℝ := ‖Q_max‖
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt ((t - s) * B₀ / 2)
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt ((1 / 2) * (t - s) ^ 2 * B₀ ^ 2 / ε)
  refine ⟨max 1 (max m₁ m₂), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnm₁ : (m₁ : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr (((le_max_left m₁ m₂).trans (le_max_right 1 _)).trans hn)
  have hnm₂ : (m₂ : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr (((le_max_right m₁ m₂).trans (le_max_right 1 _)).trans hn)
  obtain ⟨Qs, hQs, hbound⟩ := exists_euler_product_markovEvolution_le hcomp hconv hgen
    (fun Q hQ ↦ hQ_max hQ) hmeas ha_mem hs hst hn1 (by linarith)
  refine ⟨Qs, hQs, hbound.trans_lt ?_⟩
  rw [div_lt_iff₀ hn_pos]; nlinarith [(div_lt_iff₀ hε).mp hm₂]

/-- **Forward-Euler product approximation of `markovEvolution a 0 t`** (`0 ≤ t`) for a compact
convex family `𝓠` of Markov generators. -/
theorem exists_euler_product_approx_markovEvolution [DecidableEq X] {𝓠 : Set (Matrix X X ℝ)}
    (hcomp : IsCompact 𝓠) (hconv : Convex ℝ 𝓠) (hgen : ∀ Q ∈ 𝓠, Q.IsMarkovGenerator)
    {a : ℝ → Matrix X X ℝ} (hmeas : Measurable a) (ha_mem : ∀ u, a u ∈ 𝓠) {t ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ n ≥ m₀, ∃ Qs : Fin n → Matrix X X ℝ, (∀ i, Qs i ∈ 𝓠) ∧
      ‖markovEvolution a 0 t -
          (List.ofFn fun i : Fin n ↦ (1 : Matrix X X ℝ) + (t / (n : ℝ)) • Qs i).prod‖ <
        ε := by
  simpa [sub_zero] using
    exists_euler_product_approx_markovEvolution_on hcomp hconv hgen hmeas ha_mem le_rfl ht hε
end EvolutionBounds
end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory

open scoped Matrix.Norms.Operator in
/-- Contraction product telescoping bound in `PaperLib.ProbabilityTheory.inducedOpNorm`. -/
theorem inducedOpNorm_listProd_sub_listProd_le {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    {A B : Fin n → Matrix X X ℝ}
    (hA : ∀ i, inducedOpNorm (fun f ↦ A i *ᵥ f) ≤ 1)
    (hB : ∀ i, inducedOpNorm (fun f ↦ B i *ᵥ f) ≤ 1) :
    inducedOpNorm (fun f ↦ ((List.ofFn A).prod - (List.ofFn B).prod) *ᵥ f) ≤
      ∑ i : Fin n, inducedOpNorm (fun f ↦ (A i - B i) *ᵥ f) := by
  simp only [inducedOpNorm_mulVec_eq_linfty_opNorm] at hA hB ⊢
  exact Matrix.norm_listProd_sub_listProd_le hA hB


/-! ### 3. Hitting-time witnesses and sharpness of closedness -/

section HittingWitnesses
/-- Unit-step trajectory `t ↦ if 1 ≤ t then 1 else 0` on `Fin 2`. -/
noncomputable def stepFinTwo (t : ℝ≥0) : Fin 2 := if (1 : ℝ≥0) ≤ t then 1 else 0

/-- `stepFinTwo` is càdlàg on `ℝ≥0`. -/
theorem isCadlag_stepFinTwo : IsCadlag stepFinTwo := by
  have heq : stepFinTwo =
      fun t : ℝ≥0 ↦ (fun k : ℕ ↦ if 1 ≤ k then (1 : Fin 2) else 0) ⌊(1 : ℝ) * (t : ℝ)⌋₊ := by
    ext t; simp [stepFinTwo, Nat.one_le_floor_iff]
  rw [heq]; exact isCadlag_floor_mul (fun k : ℕ ↦ if 1 ≤ k then (1 : Fin 2) else 0) zero_le_one

/-- Exact hitting time of `{1}` along `stepFinTwo` equals `1`. -/
theorem cadlagHittingTime_stepFinTwo :
    cadlagHittingTime ({1} : Set (Fin 2)) ⟨stepFinTwo, isCadlag_stepFinTwo⟩ = 1 := by
  apply le_antisymm
  · exact cadlagHittingTime_le_of_mem (s := 1) (by simp [stepFinTwo])
  · refine le_cadlagHittingTime_iff.mpr fun s hs ↦ ?_
    simp only [Set.mem_singleton_iff, stepFinTwo] at hs
    split_ifs at hs with h1
    · exact_mod_cast h1
    · simp at hs

/-- Step-grid hitting time of `{1}` along `stepFinTwo` at `Δ = 1 / 2`, `t = 2` equals `1`. -/
theorem cadlagGridHittingTime_stepFinTwo :
    cadlagGridHittingTime ({1} : Set (Fin 2)) (1 / 2) 2 ⟨stepFinTwo, isCadlag_stepFinTwo⟩ = 1 := by
  apply le_antisymm
  · have hmem : (1 : ℝ≥0) ∈ cadlagGridFinset (1 / 2) 2 :=
      (mem_cadlagGridFinset_iff (by norm_num) (by norm_num)).mpr
        ⟨2, by norm_num, by apply NNReal.eq; norm_num⟩
    exact (cadlagGridHittingTime_le_of_mem hmem (by simp [stepFinTwo])).trans_eq (by norm_num)
  · refine le_cadlagGridHittingTime_iff.mpr ⟨by norm_num, fun s _ hs ↦ ?_⟩
    simp only [Set.mem_singleton_iff, stepFinTwo] at hs
    split_ifs at hs with h1
    · exact_mod_cast h1
    · simp at hs

/-- Sharpness of closedness in `mem_of_isClosed_of_cadlagHittingTime_lt_top`: on `ℝ` with the
Euclidean topology, the ramp path `t ↦ (t : ℝ)` hits the open ray `Ioi 1` at infimal time `1`,
yet its value at time `1` does not belong to `Ioi 1`. -/
theorem cadlagHittingTime_ramp_Ioi_not_mem :
    let ω : { ω : ℝ≥0 → ℝ // IsCadlag ω } :=
      ⟨fun t : ℝ≥0 ↦ (t : ℝ),
        (SkorokhodSpace.ofContinuous ⟨fun t : ℝ≥0 ↦ (t : ℝ), NNReal.continuous_coe⟩).isCadlag⟩
    cadlagHittingTime (Ioi (1 : ℝ)) ω = 1 ∧
      ω.1 (cadlagHittingTime (Ioi (1 : ℝ)) ω).toNNReal ∉ Ioi (1 : ℝ) := by
  intro ω
  have hτ : cadlagHittingTime (Ioi (1 : ℝ)) ω = 1 := by
    apply le_antisymm
    · refine le_of_forall_gt fun c hc ↦ ?_
      rcases eq_or_ne c ⊤ with rfl | hc_top
      · exact (cadlagHittingTime_le_of_mem (s := 2) (by change (1 : ℝ) < 2; norm_num)).trans_lt
          ENNReal.coe_lt_top
      · let r : ℝ≥0 := Real.toNNReal ((1 + (c.toNNReal : ℝ)) / 2)
        have hc1 : (1 : ℝ) < (c.toNNReal : ℝ) := by
          exact_mod_cast (ENNReal.coe_toNNReal hc_top).symm ▸ hc
        have hr_coe : (r : ℝ) = (1 + (c.toNNReal : ℝ)) / 2 := Real.coe_toNNReal _ (by linarith)
        have hr_lt : (r : ℝ≥0∞) < c := by
          rw [← ENNReal.coe_toNNReal hc_top, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, hr_coe]
          linarith
        exact (cadlagHittingTime_le_of_mem (by change (1 : ℝ) < (r : ℝ); linarith)).trans_lt hr_lt
    · exact le_cadlagHittingTime_iff.mpr fun s (hs : (1 : ℝ) < (s : ℝ)) ↦ by exact_mod_cast hs.le
  exact ⟨hτ, by rw [hτ]; simp [ω]⟩
end HittingWitnesses

end PaperLib.ProbabilityTheory
