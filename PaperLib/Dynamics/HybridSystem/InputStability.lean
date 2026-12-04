module

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Dynamics.HybridSystem.Caratheodory
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hybrid Inclusions with Inputs and Exponential Input-to-State Lyapunov Bounds

Carathéodory solution theory and exponential input-to-state Lyapunov bounds for hybrid dynamical
inclusions driven by hybrid inputs on Banach spaces, following Cai and Teel (*Systems & Control
Letters* 58 (2009), 47–53; *SIAM J. Control Optim.* 51 (2013), 1651–1678) and Goebel, Sanfelice,
and Teel (*Hybrid Dynamical Systems*, Princeton University Press, 2012) under standard Lean axioms:

1. **Hybrid time ordering, prefix truncations, and first valid jump**:
   `Dynamics.hybridTimeLe` defines the lexicographic hybrid-time preorder on `ℝ × ℕ`, paired with
   prefix truncations `Dynamics.truncateHybridDomain`, componentwise order equivalence along
   directed hybrid time domains (`Dynamics.hybridTimeLe_of_mem_hybridTimeDomain`,
   `Dynamics.add_le_add_of_hybridTimeLe_of_mem`), and the initial valid jump epoch
   `Dynamics.firstValidJump`.
2. **Hybrid inputs and causal supremum norm**:
   `Dynamics.IsHybridInput` formalizes slice-wise strongly measurable, locally essentially bounded
   hybrid input signals `u : ℝ × ℕ → U`, with continuous-time and slice-continuous constructors
   (`Dynamics.IsHybridInput.of_continuousOn`, `Dynamics.IsHybridInput.of_bounded_discrete`) and the
   causal prefix supremum norm `Dynamics.hybridInputSupNorm`.
3. **Hybrid dynamic inclusions with inputs**:
   `Dynamics.HybridInputInclusion` bundles `(flowSet, inputSet, flowMap, jumpSet, jumpMap)` with
   Carathéodory input-driven solutions `Dynamics.HybridInputInclusion.IsSolution`, complete
   solutions `Dynamics.HybridInputInclusion.IsCompleteSolution`, and maximal solutions under
   continuous inputs `Dynamics.HybridInputInclusion.IsMaximalSolutionForContinuousInput`.
4. **Exponential input-to-state Lyapunov theorem**:
   `Dynamics.exp_decay_of_isAbsolutelyContinuousOn_ae_deriv_le` proves the affine-dissipation
   variation-of-constants comparison estimate for absolutely continuous scalar functions, and
   `Dynamics.hybrid_exp_iss_bound_of_lyapunov` together with its causal-prefix specializations
   (`Dynamics.hybrid_exp_iss_bound_of_causal_lyapunov`,
   `Dynamics.hybrid_exp_iss_bound_of_input_lyapunov`) establish uniform exponential input-to-state
   bounds with explicit universal constants independent of the hybrid time domain, state arc, and
   input bounds.
5. **Concrete scalar benchmark witnesses**:
   `Dynamics.scalarContractiveInputInclusion_complete_and_iss`,
   `Dynamics.exists_expansive_jump_not_iss_decay`, and
   `Dynamics.exists_zero_flow_rate_unbounded_input` provide non-vacuity and sharpness witnesses on
   `ℝ`.

## Main declarations

- `Dynamics.hybridTimeLe`, `Dynamics.hybridTimeLe_of_mem_hybridTimeDomain`,
  `Dynamics.add_le_add_of_hybridTimeLe_of_mem`, `Dynamics.truncateHybridDomain`,
  `Dynamics.IsHybridTimeDomain.truncateHybridDomain`, `Dynamics.firstValidJump`.
- `Dynamics.IsHybridInput`, `Dynamics.IsHybridInput.of_continuousOn`,
  `Dynamics.IsHybridInput.of_bounded_discrete`, `Dynamics.hybridInputSupNorm`,
  `Dynamics.hybridInputSupNorm_nonneg`, `Dynamics.hybridInputSupNorm_le_of_forall_le`,
  `Dynamics.norm_le_hybridInputSupNorm`.
- `Dynamics.HybridInputInclusion`, `Dynamics.HybridInputInclusion.IsSolution`,
  `Dynamics.HybridInputInclusion.IsCompleteSolution`,
  `Dynamics.HybridInputInclusion.IsMaximalSolutionForContinuousInput`.
- `Dynamics.exp_decay_of_isAbsolutelyContinuousOn_ae_deriv_le`,
  `Dynamics.hybrid_exp_iss_bound_of_lyapunov`,
  `Dynamics.hybrid_exp_iss_bound_of_causal_lyapunov`,
  `Dynamics.hybrid_exp_iss_bound_of_input_lyapunov`.
- `Dynamics.scalarContractiveInputInclusion`,
  `Dynamics.scalarContractiveInputInclusion_complete_and_iss`,
  `Dynamics.exists_expansive_jump_not_iss_decay`,
  `Dynamics.exists_zero_flow_rate_unbounded_input`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace Dynamics

open PaperLib.Dynamics

/-! ### Hybrid time ordering, prefix truncations, and first valid jump -/

section TimeOrdering

/-- Lexicographic hybrid-time ordering on `ℝ × ℕ`: `p` precedes `q` if `p.1 < q.1` or
`p.1 = q.1 ∧ p.2 ≤ q.2`. -/
def hybridTimeLe (p q : ℝ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

theorem hybridTimeLe_def (p q : ℝ × ℕ) :
    hybridTimeLe p q = (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)) := by rfl

@[simp, grind =] theorem hybridTimeLe_iff {p q : ℝ × ℕ} :
    hybridTimeLe p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) := by rfl

theorem hybridTimeLe_refl (p : ℝ × ℕ) : hybridTimeLe p p :=
  Or.inr ⟨rfl, le_rfl⟩

theorem hybridTimeLe_trans {p q r : ℝ × ℕ} (hpq : hybridTimeLe p q) (hqr : hybridTimeLe q r) :
    hybridTimeLe p r := by
  rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with h3 | ⟨h3, h4⟩
  · exact Or.inl (h1.trans h3)
  · exact Or.inl (h1.trans_eq h3)
  · exact Or.inl (h1.trans_lt h3)
  · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩

theorem hybridTimeLe_antisymm {p q : ℝ × ℕ} (hpq : hybridTimeLe p q) (hqp : hybridTimeLe q p) :
    p = q := by
  ext
  · rcases hpq with h1 | ⟨h1, _⟩ <;> rcases hqp with h3 | ⟨h3, _⟩
    · exact absurd (h1.trans h3) (lt_irrefl _)
    · exact absurd (h1.trans_eq h3) (lt_irrefl _)
    · exact h1
    · exact h1
  · rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqp with h3 | ⟨h3, h4⟩
    · exact absurd (h1.trans h3) (lt_irrefl _)
    · exact absurd (h1.trans_eq h3) (lt_irrefl _)
    · exact absurd (h1.trans_lt h3) (lt_irrefl _)
    · exact le_antisymm h2 h4

theorem fst_le_of_hybridTimeLe {p q : ℝ × ℕ} (h : hybridTimeLe p q) : p.1 ≤ q.1 := by
  rcases h with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

theorem hybridTimeLe_of_le {p q : ℝ × ℕ} (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2) : hybridTimeLe p q := by
  rcases lt_or_eq_of_le h1 with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, h2⟩

theorem hybridTimeLe_zero_of_mem {E_dom : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E_dom)
    {p : ℝ × ℕ} (hp : p ∈ E_dom) : hybridTimeLe (0, 0) p :=
  hybridTimeLe_of_le (hE.nonneg_of_mem hp) (Nat.zero_le _)

/-- Prefix truncation of `E_dom` up to continuous horizon `T` and jump count `J`. -/
def truncateHybridDomain (E_dom : Set (ℝ × ℕ)) (T : ℝ) (J : ℕ) : Set (ℝ × ℕ) :=
  E_dom ∩ (Set.Icc 0 T ×ˢ Set.Iic J)

theorem truncateHybridDomain_def (E_dom : Set (ℝ × ℕ)) (T : ℝ) (J : ℕ) :
    truncateHybridDomain E_dom T J = E_dom ∩ (Set.Icc 0 T ×ˢ Set.Iic J) := by rfl

@[simp, grind =] theorem mem_truncateHybridDomain_iff {E_dom : Set (ℝ × ℕ)} {T : ℝ} {J : ℕ}
    {p : ℝ × ℕ} :
    p ∈ truncateHybridDomain E_dom T J ↔ p ∈ E_dom ∧ 0 ≤ p.1 ∧ p.1 ≤ T ∧ p.2 ≤ J := by
  simp [truncateHybridDomain, and_assoc]

theorem hybridTimeSlice_truncateHybridDomain_subset (E_dom : Set (ℝ × ℕ)) (T : ℝ) (J j : ℕ) :
    hybridTimeSlice (truncateHybridDomain E_dom T J) j ⊆ hybridTimeSlice E_dom j :=
  fun _ ht ↦ ht.1

theorem hybridTimeLe_of_mem_truncateHybridDomain {E_dom : Set (ℝ × ℕ)} {T : ℝ} {J : ℕ}
    {q : ℝ × ℕ} (hq : q ∈ truncateHybridDomain E_dom T J) :
    hybridTimeLe (0, 0) q ∧ hybridTimeLe q (T, J) := by
  rw [mem_truncateHybridDomain_iff] at hq
  exact ⟨hybridTimeLe_of_le hq.2.1 (Nat.zero_le _), hybridTimeLe_of_le hq.2.2.1 hq.2.2.2⟩

/-- Truncating a hybrid time domain `E_dom` at any `(T, J) ∈ E_dom` yields a hybrid time
domain. -/
theorem IsHybridTimeDomain.truncateHybridDomain {E_dom : Set (ℝ × ℕ)}
    (hE : IsHybridTimeDomain E_dom) {T : ℝ} {J : ℕ} (hTJ : (T, J) ∈ E_dom) :
    IsHybridTimeDomain (Dynamics.truncateHybridDomain E_dom T J) := by
  obtain ⟨τ, hτ0, hτend, hstep, htrunc⟩ := hE.exists_truncation_of_mem hTJ
  have hmono_le : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ J + 1 → τ a ≤ τ b := fun a b hab hb ↦ by
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      exact (ih (Nat.le_of_succ_le hb)).trans (hstep m (Nat.le_of_succ_le_succ hb))
  let τ' : ℕ → ℝ := fun k ↦ τ (min k (J + 1))
  have hτ'_sched : IsEventSchedule τ' :=
    ⟨by simp [τ', hτ0], fun a b hab ↦ hmono_le (min_le_min_right _ hab) (min_le_right _ _)⟩
  have hτ'J : τ' J ≤ T := by
    simpa [τ', Nat.min_eq_left (Nat.le_succ J), hτend] using hstep J le_rfl
  have heq : Dynamics.truncateHybridDomain E_dom T J = compactHybridTimeDomain τ' J T := by
    rw [truncateHybridDomain_def, htrunc]
    ext ⟨t, j⟩
    rw [mem_compactHybridTimeDomain_iff]
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, ⟨ht1, ht2⟩, hji⟩
      rw [← hji] at hi ht1 ht2
      rcases lt_or_eq_of_le hi with hlt | hjeq
      · exact Or.inl ⟨hlt,
          by simpa [τ', Nat.min_eq_left (hlt.le.trans (Nat.le_succ J))] using ht1,
          by
            simpa [τ', Nat.min_eq_left ((Nat.succ_le_of_lt hlt).trans (Nat.le_succ J))]
              using ht2⟩
      · exact Or.inr ⟨hjeq,
          by simpa [τ', hjeq, Nat.min_eq_left (Nat.le_succ J)] using ht1,
          by simpa [hjeq, hτend] using ht2⟩
    · rintro (⟨hlt, ht1, ht2⟩ | ⟨hjeq, ht1, ht2⟩)
      · exact ⟨j, hlt.le,
          ⟨by simpa [τ', Nat.min_eq_left (hlt.le.trans (Nat.le_succ J))] using ht1,
           by
             simpa [τ', Nat.min_eq_left ((Nat.succ_le_of_lt hlt).trans (Nat.le_succ J))]
               using ht2⟩,
          rfl⟩
      · exact ⟨J, le_rfl,
          ⟨by simpa [τ', Nat.min_eq_left (Nat.le_succ J)] using ht1,
           by simpa [hτend] using ht2⟩,
          hjeq⟩
  rw [heq]
  exact hτ'_sched.isHybridTimeDomain_compactHybridTimeDomain hτ'J

/-- On any hybrid time domain `E_dom`, whenever `p, q ∈ E_dom` lie in a common prefix truncation
anchored at some `r ∈ E_dom`, `hybridTimeLe p q` coincides with the componentwise order
`p.1 ≤ q.1 ∧ p.2 ≤ q.2`. -/
theorem hybridTimeLe_of_mem_hybridTimeDomain {E_dom : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E_dom)
    {p q r : ℝ × ℕ} (hp : p ∈ E_dom) (hq : q ∈ E_dom) (hr : r ∈ E_dom)
    (hpr1 : p.1 ≤ r.1) (hpr2 : p.2 ≤ r.2) (hqr1 : q.1 ≤ r.1) (hqr2 : q.2 ≤ r.2) :
    hybridTimeLe p q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  refine ⟨fun hpq ↦ ⟨fst_le_of_hybridTimeLe hpq, ?_⟩, fun ⟨h1, h2⟩ ↦ hybridTimeLe_of_le h1 h2⟩
  rcases hpq with hlt | ⟨_, hle⟩
  · obtain ⟨τ, _, _, hstep, htrunc⟩ := hE.exists_truncation_of_mem hr
    have hmono : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ r.2 + 1 → τ a ≤ τ b := fun a b hab hb ↦ by
      induction hab with
      | refl => exact le_rfl
      | @step m _ ih =>
        exact (ih (Nat.le_of_succ_le hb)).trans (hstep m (Nat.le_of_succ_le_succ hb))
    have hp_tr : p ∈ E_dom ∩ (Set.Icc 0 r.1 ×ˢ Set.Iic r.2) :=
      ⟨hp, ⟨hE.nonneg_of_mem hp, hpr1⟩, hpr2⟩
    have hq_tr : q ∈ E_dom ∩ (Set.Icc 0 r.1 ×ˢ Set.Iic r.2) :=
      ⟨hq, ⟨hE.nonneg_of_mem hq, hqr1⟩, hqr2⟩
    rw [htrunc, Set.mem_iUnion₂] at hp_tr hq_tr
    rcases hp_tr with ⟨i, _, hp_Icc, hpi⟩
    rcases hq_tr with ⟨k, _, hq_Icc, hqk⟩
    have hi : p.2 = i := Set.mem_singleton_iff.mp hpi
    have hk : q.2 = k := Set.mem_singleton_iff.mp hqk
    rw [← hi] at hp_Icc
    rw [← hk] at hq_Icc
    by_contra hnot
    have hlt_j : q.2 + 1 ≤ p.2 := Nat.succ_le_of_lt (lt_of_not_ge hnot)
    have hle_t : q.1 ≤ p.1 :=
      hq_Icc.2.trans ((hmono hlt_j (hpr2.trans (Nat.le_succ _))).trans hp_Icc.1)
    exact not_lt_of_ge hle_t hlt
  · exact hle

theorem add_le_add_of_hybridTimeLe_of_mem {E_dom : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E_dom)
    {p q r : ℝ × ℕ} (hp : p ∈ E_dom) (hq : q ∈ E_dom) (hr : r ∈ E_dom)
    (hpr1 : p.1 ≤ r.1) (hpr2 : p.2 ≤ r.2) (hqr1 : q.1 ≤ r.1) (hqr2 : q.2 ≤ r.2)
    (hpq : hybridTimeLe p q) : p.1 + (p.2 : ℝ) ≤ q.1 + (q.2 : ℝ) := by
  obtain ⟨h1, h2⟩ :=
    (hybridTimeLe_of_mem_hybridTimeDomain hE hp hq hr hpr1 hpr2 hqr1 hqr2).mp hpq
  exact add_le_add h1 (Nat.cast_le.mpr h2)

/-- The initial valid jump epoch at physical time `T` in `E_dom`, defined as
`sInf {j : ℕ | (T, j) ∈ E_dom}`. -/
noncomputable def firstValidJump (E_dom : Set (ℝ × ℕ)) (T : ℝ) : ℕ :=
  sInf {j : ℕ | (T, j) ∈ E_dom}

theorem firstValidJump_def (E_dom : Set (ℝ × ℕ)) (T : ℝ) :
    firstValidJump E_dom T = sInf {j : ℕ | (T, j) ∈ E_dom} := by rfl

theorem mem_firstValidJump_of_exists {E_dom : Set (ℝ × ℕ)} {T : ℝ}
    (h : ∃ j : ℕ, (T, j) ∈ E_dom) : (T, firstValidJump E_dom T) ∈ E_dom := by
  rw [firstValidJump_def]
  exact Nat.sInf_mem (s := {j : ℕ | (T, j) ∈ E_dom}) h

theorem firstValidJump_le_of_mem {E_dom : Set (ℝ × ℕ)} {T : ℝ} {j : ℕ} (h : (T, j) ∈ E_dom) :
    firstValidJump E_dom T ≤ j := by
  rw [firstValidJump_def]
  exact Nat.sInf_le h

end TimeOrdering

/-! ### Hybrid inputs and causal supremum norm -/

section HybridInputs

/-- A hybrid signal `u : ℝ × ℕ → U` on `E_dom` is a *hybrid input* if `E_dom` is a hybrid time
domain and, on each jump slice `E_j`, `t ↦ u (t, j)` is a.e. strongly measurable and locally
essentially bounded on compact subintervals. -/
def IsHybridInput {U : Type*} [NormedAddCommGroup U] (E_dom : Set (ℝ × ℕ))
    (u : ℝ × ℕ → U) : Prop :=
  IsHybridTimeDomain E_dom ∧
    ∀ j : ℕ, AEStronglyMeasurable (fun t ↦ u (t, j)) (volume.restrict (hybridTimeSlice E_dom j)) ∧
      ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ hybridTimeSlice E_dom j →
        ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Set.Icc a b), ‖u (t, j)‖ ≤ C

theorem isHybridInput_def {U : Type*} [NormedAddCommGroup U] (E_dom : Set (ℝ × ℕ))
    (u : ℝ × ℕ → U) :
    IsHybridInput E_dom u =
      (IsHybridTimeDomain E_dom ∧
        ∀ j : ℕ,
          AEStronglyMeasurable (fun t ↦ u (t, j)) (volume.restrict (hybridTimeSlice E_dom j)) ∧
            ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ hybridTimeSlice E_dom j →
              ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Set.Icc a b), ‖u (t, j)‖ ≤ C) := by rfl

@[simp, grind =] theorem isHybridInput_iff {U : Type*} [NormedAddCommGroup U]
    {E_dom : Set (ℝ × ℕ)} {u : ℝ × ℕ → U} :
    IsHybridInput E_dom u ↔
      IsHybridTimeDomain E_dom ∧
        ∀ j : ℕ,
          AEStronglyMeasurable (fun t ↦ u (t, j)) (volume.restrict (hybridTimeSlice E_dom j)) ∧
            ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ hybridTimeSlice E_dom j →
              ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Set.Icc a b), ‖u (t, j)‖ ≤ C := by rfl

theorem IsHybridInput.isHybridTimeDomain {U : Type*} [NormedAddCommGroup U]
    {E_dom : Set (ℝ × ℕ)} {u : ℝ × ℕ → U} (h : IsHybridInput E_dom u) :
    IsHybridTimeDomain E_dom := h.1

theorem IsHybridInput.aeStronglyMeasurable {U : Type*} [NormedAddCommGroup U]
    {E_dom : Set (ℝ × ℕ)} {u : ℝ × ℕ → U} (h : IsHybridInput E_dom u) (j : ℕ) :
    AEStronglyMeasurable (fun t ↦ u (t, j)) (volume.restrict (hybridTimeSlice E_dom j)) :=
  (h.2 j).1

theorem IsHybridInput.exists_ae_norm_le {U : Type*} [NormedAddCommGroup U]
    {E_dom : Set (ℝ × ℕ)} {u : ℝ × ℕ → U} (h : IsHybridInput E_dom u) {j : ℕ} {a b : ℝ}
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ hybridTimeSlice E_dom j) :
    ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Set.Icc a b), ‖u (t, j)‖ ≤ C :=
  (h.2 j).2 a b hab hsub

/-- Any hybrid signal `u` that is continuous on each hybrid time slice `hybridTimeSlice E_dom j`
(for example, constant on each discrete jump epoch) is a hybrid input. -/
theorem IsHybridInput.of_bounded_discrete {U : Type*} [NormedAddCommGroup U]
    {E_dom : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E_dom) {u : ℝ × ℕ → U}
    (hcont : ∀ j : ℕ, ContinuousOn (fun t ↦ u (t, j)) (hybridTimeSlice E_dom j)) :
    IsHybridInput E_dom u := by
  refine ⟨hE, fun j ↦ ⟨?_, fun a b _ hsub ↦ ?_⟩⟩
  · exact (hcont j).aestronglyMeasurable (hE.ordConnected_hybridTimeSlice j).measurableSet
  · obtain ⟨C, hC⟩ :=
      (isCompact_Icc.image_of_continuousOn ((hcont j).mono hsub)).isBounded.exists_norm_le
    refine ⟨C, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hC (u (t, j)) ⟨t, ht, rfl⟩

/-- Lifting a continuous-time input `u_c : ℝ → U` that is continuous on `[0, ∞)` to `p ↦ u_c p.1`
yields a hybrid input on any hybrid time domain `E_dom`. -/
theorem IsHybridInput.of_continuousOn {U : Type*} [NormedAddCommGroup U]
    {E_dom : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E_dom) {u_c : ℝ → U}
    (hu : ContinuousOn u_c (Set.Ici 0)) : IsHybridInput E_dom (fun p ↦ u_c p.1) :=
  IsHybridInput.of_bounded_discrete hE fun _ ↦
    hu.mono fun _ ht ↦ hE.nonneg_of_mem ht

theorem IsHybridInput.prod {U₁ U₂ : Type*} [NormedAddCommGroup U₁] [NormedAddCommGroup U₂]
    {E_dom : Set (ℝ × ℕ)} {u₁ : ℝ × ℕ → U₁} {u₂ : ℝ × ℕ → U₂}
    (h₁ : IsHybridInput E_dom u₁) (h₂ : IsHybridInput E_dom u₂) :
    IsHybridInput E_dom (fun p ↦ (u₁ p, u₂ p)) := by
  refine ⟨h₁.isHybridTimeDomain, fun j ↦ ⟨(h₁.aeStronglyMeasurable j).prodMk
    (h₂.aeStronglyMeasurable j), fun a b hab hsub ↦ ?_⟩⟩
  obtain ⟨C₁, hC₁⟩ := h₁.exists_ae_norm_le hab hsub
  obtain ⟨C₂, hC₂⟩ := h₂.exists_ae_norm_le hab hsub
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [hC₁, hC₂] with t ht₁ ht₂
  exact max_le_max ht₁ ht₂

/-- Causal prefix supremum norm of a hybrid signal `u` on `E_dom` up to `p : ℝ × ℕ`. -/
noncomputable def hybridInputSupNorm {U : Type*} [NormedAddCommGroup U]
    (E_dom : Set (ℝ × ℕ)) (u : ℝ × ℕ → U) (p : ℝ × ℕ) : ℝ :=
  sSup ((fun q ↦ ‖u q‖) '' {q ∈ E_dom | hybridTimeLe (0, 0) q ∧ hybridTimeLe q p})

theorem hybridInputSupNorm_def {U : Type*} [NormedAddCommGroup U]
    (E_dom : Set (ℝ × ℕ)) (u : ℝ × ℕ → U) (p : ℝ × ℕ) :
    hybridInputSupNorm E_dom u p =
      sSup ((fun q ↦ ‖u q‖) '' {q ∈ E_dom | hybridTimeLe (0, 0) q ∧ hybridTimeLe q p}) := by rfl

theorem hybridInputSupNorm_nonneg {U : Type*} [NormedAddCommGroup U]
    (E_dom : Set (ℝ × ℕ)) (u : ℝ × ℕ → U) (p : ℝ × ℕ) :
    0 ≤ hybridInputSupNorm E_dom u p := by
  apply Real.sSup_nonneg
  rintro _ ⟨q, _, rfl⟩
  exact norm_nonneg (u q)

theorem hybridInputSupNorm_le_of_forall_le {U : Type*} [NormedAddCommGroup U]
    {E_dom : Set (ℝ × ℕ)} {u : ℝ × ℕ → U} {p : ℝ × ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hub : ∀ q ∈ E_dom, hybridTimeLe (0, 0) q → hybridTimeLe q p → ‖u q‖ ≤ M) :
    hybridInputSupNorm E_dom u p ≤ M := by
  apply Real.sSup_le _ hM
  rintro _ ⟨q, ⟨hq, h0q, hqp⟩, rfl⟩
  exact hub q hq h0q hqp

theorem norm_le_hybridInputSupNorm {U : Type*} [NormedAddCommGroup U]
    {E_dom : Set (ℝ × ℕ)} {u : ℝ × ℕ → U} {p q : ℝ × ℕ}
    (hq : q ∈ E_dom) (h0q : hybridTimeLe (0, 0) q) (hqp : hybridTimeLe q p)
    (hbdd : ∃ M : ℝ, ∀ r ∈ E_dom, hybridTimeLe (0, 0) r → hybridTimeLe r p → ‖u r‖ ≤ M) :
    ‖u q‖ ≤ hybridInputSupNorm E_dom u p := by
  rcases hbdd with ⟨M, hM⟩
  exact le_csSup ⟨M, by rintro _ ⟨r, ⟨hr, h0r, hrp⟩, rfl⟩; exact hM r hr h0r hrp⟩
    ⟨q, ⟨hq, h0q, hqp⟩, rfl⟩

end HybridInputs

/-! ### Hybrid dynamic inclusions with inputs -/

/-- A *hybrid dynamic inclusion with inputs* `(flowSet, inputSet, flowMap, jumpSet, jumpMap)` on
state space `E` and input space `U`. -/
@[ext]
structure HybridInputInclusion (E U : Type*) where
  /-- The flow set `C ⊆ E` on which continuous evolution is permitted. -/
  flowSet : Set E
  /-- The admissible input set `U_adm ⊆ U`. -/
  inputSet : Set U
  /-- The set-valued flow map `F : E → U → Set E`. -/
  flowMap : E → U → Set E
  /-- The jump set `D ⊆ E` from which discrete transitions are permitted. -/
  jumpSet : Set E
  /-- The set-valued jump map `G : E → U → Set E`. -/
  jumpMap : E → U → Set E

namespace HybridInputInclusion

@[simp] theorem mk_flowSet {E U : Type*} (C : Set E) (U_adm : Set U) (F : E → U → Set E)
    (D : Set E) (G : E → U → Set E) :
    (HybridInputInclusion.mk C U_adm F D G).flowSet = C := by rfl

@[simp] theorem mk_inputSet {E U : Type*} (C : Set E) (U_adm : Set U) (F : E → U → Set E)
    (D : Set E) (G : E → U → Set E) :
    (HybridInputInclusion.mk C U_adm F D G).inputSet = U_adm := by rfl

@[simp] theorem mk_flowMap {E U : Type*} (C : Set E) (U_adm : Set U) (F : E → U → Set E)
    (D : Set E) (G : E → U → Set E) (x : E) (u : U) :
    (HybridInputInclusion.mk C U_adm F D G).flowMap x u = F x u := by rfl

@[simp] theorem mk_jumpSet {E U : Type*} (C : Set E) (U_adm : Set U) (F : E → U → Set E)
    (D : Set E) (G : E → U → Set E) :
    (HybridInputInclusion.mk C U_adm F D G).jumpSet = D := by rfl

@[simp] theorem mk_jumpMap {E U : Type*} (C : Set E) (U_adm : Set U) (F : E → U → Set E)
    (D : Set E) (G : E → U → Set E) (x : E) (u : U) :
    (HybridInputInclusion.mk C U_adm F D G).jumpMap x u = G x u := by rfl

section Solutions

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]

/-- A pair `(φ, u)` on `E_dom` is a Carathéodory *solution* to `H : HybridInputInclusion E U` if
`(0, 0) ∈ E_dom`, `φ (0, 0) ∈ closure H.flowSet ∪ H.jumpSet`, `φ` is a hybrid arc, `u` is a hybrid
input taking values in `H.inputSet` on `E_dom`, `φ (·, j)` is locally absolutely continuous with
`φ (t, j) ∈ H.flowSet` everywhere and `deriv (φ (·, j)) t ∈ H.flowMap (φ (t, j)) (u (t, j))`
almost everywhere on nontrivial slice interiors, and jumps satisfy `φ (t, j) ∈ H.jumpSet` and
`φ (t, j + 1) ∈ H.jumpMap (φ (t, j)) (u (t, j))`. -/
def IsSolution (H : HybridInputInclusion E U) (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E)
    (u : ℝ × ℕ → U) : Prop :=
  (0, 0) ∈ E_dom ∧
    φ (0, 0) ∈ closure H.flowSet ∪ H.jumpSet ∧
    IsHybridArc E_dom φ ∧
    IsHybridInput E_dom u ∧
    (∀ p ∈ E_dom, u p ∈ H.inputSet) ∧
    (∀ j : ℕ, (hybridTimeSlice E_dom j).Nontrivial →
      (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ hybridTimeSlice E_dom j →
        ODE.IsAbsolutelyContinuousOn (fun s ↦ φ (s, j)) a b) ∧
      (∀ t ∈ interior (hybridTimeSlice E_dom j), φ (t, j) ∈ H.flowSet) ∧
      (∀ᵐ t ∂volume.restrict (interior (hybridTimeSlice E_dom j)),
        deriv (fun s ↦ φ (s, j)) t ∈ H.flowMap (φ (t, j)) (u (t, j)))) ∧
    (∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
      φ (t, j) ∈ H.jumpSet ∧ φ (t, j + 1) ∈ H.jumpMap (φ (t, j)) (u (t, j)))

theorem isSolution_def (H : HybridInputInclusion E U) (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E)
    (u : ℝ × ℕ → U) :
    H.IsSolution E_dom φ u =
      ((0, 0) ∈ E_dom ∧
        φ (0, 0) ∈ closure H.flowSet ∪ H.jumpSet ∧
        IsHybridArc E_dom φ ∧
        IsHybridInput E_dom u ∧
        (∀ p ∈ E_dom, u p ∈ H.inputSet) ∧
        (∀ j : ℕ, (hybridTimeSlice E_dom j).Nontrivial →
          (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ hybridTimeSlice E_dom j →
            ODE.IsAbsolutelyContinuousOn (fun s ↦ φ (s, j)) a b) ∧
          (∀ t ∈ interior (hybridTimeSlice E_dom j), φ (t, j) ∈ H.flowSet) ∧
          (∀ᵐ t ∂volume.restrict (interior (hybridTimeSlice E_dom j)),
            deriv (fun s ↦ φ (s, j)) t ∈ H.flowMap (φ (t, j)) (u (t, j)))) ∧
        (∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
          φ (t, j) ∈ H.jumpSet ∧ φ (t, j + 1) ∈ H.jumpMap (φ (t, j)) (u (t, j)))) := by rfl

@[simp, grind =] theorem isSolution_iff {H : HybridInputInclusion E U} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} {u : ℝ × ℕ → U} :
    H.IsSolution E_dom φ u ↔
      (0, 0) ∈ E_dom ∧
        φ (0, 0) ∈ closure H.flowSet ∪ H.jumpSet ∧
        IsHybridArc E_dom φ ∧
        IsHybridInput E_dom u ∧
        (∀ p ∈ E_dom, u p ∈ H.inputSet) ∧
        (∀ j : ℕ, (hybridTimeSlice E_dom j).Nontrivial →
          (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ hybridTimeSlice E_dom j →
            ODE.IsAbsolutelyContinuousOn (fun s ↦ φ (s, j)) a b) ∧
          (∀ t ∈ interior (hybridTimeSlice E_dom j), φ (t, j) ∈ H.flowSet) ∧
          (∀ᵐ t ∂volume.restrict (interior (hybridTimeSlice E_dom j)),
            deriv (fun s ↦ φ (s, j)) t ∈ H.flowMap (φ (t, j)) (u (t, j)))) ∧
        (∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
          φ (t, j) ∈ H.jumpSet ∧ φ (t, j + 1) ∈ H.jumpMap (φ (t, j)) (u (t, j))) := by rfl

theorem IsSolution.zero_mem {H : HybridInputInclusion E U} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} {u : ℝ × ℕ → U} (h : H.IsSolution E_dom φ u) : (0, 0) ∈ E_dom := h.1

theorem IsSolution.init_mem {H : HybridInputInclusion E U} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} {u : ℝ × ℕ → U} (h : H.IsSolution E_dom φ u) :
    φ (0, 0) ∈ closure H.flowSet ∪ H.jumpSet := h.2.1

theorem IsSolution.isHybridArc {H : HybridInputInclusion E U} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} {u : ℝ × ℕ → U} (h : H.IsSolution E_dom φ u) : IsHybridArc E_dom φ := h.2.2.1

theorem IsSolution.isHybridTimeDomain {H : HybridInputInclusion E U} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} {u : ℝ × ℕ → U} (h : H.IsSolution E_dom φ u) : IsHybridTimeDomain E_dom :=
  h.isHybridArc.isHybridTimeDomain

theorem IsSolution.isHybridInput {H : HybridInputInclusion E U} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} {u : ℝ × ℕ → U} (h : H.IsSolution E_dom φ u) : IsHybridInput E_dom u :=
  h.2.2.2.1

theorem IsSolution.input_mem {H : HybridInputInclusion E U} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} {u : ℝ × ℕ → U} (h : H.IsSolution E_dom φ u) {p : ℝ × ℕ} (hp : p ∈ E_dom) :
    u p ∈ H.inputSet := h.2.2.2.2.1 p hp

private lemma nontrivial_slice_of_mem_interior {s : Set ℝ} {t : ℝ} (ht : t ∈ interior s) :
    s.Nontrivial := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  refine ⟨t, interior_subset ht, t + ε / 2, hball ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem IsSolution.isAbsolutelyContinuousOn {H : HybridInputInclusion E U} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} {u : ℝ × ℕ → U} (h : H.IsSolution E_dom φ u) {j : ℕ} {a b : ℝ}
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ hybridTimeSlice E_dom j) :
    ODE.IsAbsolutelyContinuousOn (fun s ↦ φ (s, j)) a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨fun _ ↦ 0, intervalIntegrable_const, fun t ht ↦ ?_⟩
    rcases Set.mem_Icc.mp ht with ⟨h1, h2⟩
    obtain rfl := le_antisymm h2 h1
    simp
  · exact (h.2.2.2.2.2.1 j ⟨a, hsub ⟨le_rfl, hlt.le⟩, b, hsub ⟨hlt.le, le_rfl⟩, hlt.ne⟩).1
      a b hab hsub

theorem IsSolution.mem_flowSet {H : HybridInputInclusion E U} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} {u : ℝ × ℕ → U} (h : H.IsSolution E_dom φ u) {j : ℕ} {t : ℝ}
    (ht : t ∈ interior (hybridTimeSlice E_dom j)) : φ (t, j) ∈ H.flowSet :=
  (h.2.2.2.2.2.1 j (nontrivial_slice_of_mem_interior ht)).2.1 t ht

theorem IsSolution.ae_deriv_mem_flowMap {H : HybridInputInclusion E U} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} {u : ℝ × ℕ → U} (h : H.IsSolution E_dom φ u) {j : ℕ}
    (hne : (hybridTimeSlice E_dom j).Nontrivial) :
    ∀ᵐ t ∂volume.restrict (interior (hybridTimeSlice E_dom j)),
      deriv (fun s ↦ φ (s, j)) t ∈ H.flowMap (φ (t, j)) (u (t, j)) :=
  (h.2.2.2.2.2.1 j hne).2.2

theorem IsSolution.mem_jumpSet {H : HybridInputInclusion E U} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} {u : ℝ × ℕ → U} (h : H.IsSolution E_dom φ u) {t : ℝ} {j : ℕ}
    (htj : (t, j) ∈ E_dom) (htj1 : (t, j + 1) ∈ E_dom) : φ (t, j) ∈ H.jumpSet :=
  (h.2.2.2.2.2.2 htj htj1).1

theorem IsSolution.mem_jumpMap {H : HybridInputInclusion E U} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} {u : ℝ × ℕ → U} (h : H.IsSolution E_dom φ u) {t : ℝ} {j : ℕ}
    (htj : (t, j) ∈ E_dom) (htj1 : (t, j + 1) ∈ E_dom) :
    φ (t, j + 1) ∈ H.jumpMap (φ (t, j)) (u (t, j)) :=
  (h.2.2.2.2.2.2 htj htj1).2

/-- A solution of `H` is *complete* if its hybrid time domain is complete. -/
def IsCompleteSolution (H : HybridInputInclusion E U) (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E)
    (u : ℝ × ℕ → U) : Prop :=
  H.IsSolution E_dom φ u ∧ IsCompleteHybridTimeDomain E_dom

theorem isCompleteSolution_def (H : HybridInputInclusion E U) (E_dom : Set (ℝ × ℕ))
    (φ : ℝ × ℕ → E) (u : ℝ × ℕ → U) :
    H.IsCompleteSolution E_dom φ u =
      (H.IsSolution E_dom φ u ∧ IsCompleteHybridTimeDomain E_dom) := by rfl

@[simp, grind =] theorem isCompleteSolution_iff {H : HybridInputInclusion E U}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} {u : ℝ × ℕ → U} :
    H.IsCompleteSolution E_dom φ u ↔
      H.IsSolution E_dom φ u ∧ IsCompleteHybridTimeDomain E_dom := by rfl

theorem IsCompleteSolution.isSolution {H : HybridInputInclusion E U} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} {u : ℝ × ℕ → U} (h : H.IsCompleteSolution E_dom φ u) :
    H.IsSolution E_dom φ u := h.1

theorem IsCompleteSolution.isCompleteHybridTimeDomain {H : HybridInputInclusion E U}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} {u : ℝ × ℕ → U}
    (h : H.IsCompleteSolution E_dom φ u) : IsCompleteHybridTimeDomain E_dom := h.2

/-- A solution `(E_dom, φ)` of `H` under continuous-time input `p ↦ u_c p.1` is *maximal* if no
solution under the same continuous-time input strictly extends `φ` beyond `E_dom`. -/
def IsMaximalSolutionForContinuousInput (H : HybridInputInclusion E U) (u_c : ℝ → U)
    (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E) : Prop :=
  H.IsSolution E_dom φ (fun p ↦ u_c p.1) ∧
    ∀ ⦃E' : Set (ℝ × ℕ)⦄ ⦃ψ : ℝ × ℕ → E⦄,
      H.IsSolution E' ψ (fun p ↦ u_c p.1) → E_dom ⊆ E' → (∀ p ∈ E_dom, ψ p = φ p) → E' = E_dom

theorem isMaximalSolutionForContinuousInput_def (H : HybridInputInclusion E U) (u_c : ℝ → U)
    (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E) :
    H.IsMaximalSolutionForContinuousInput u_c E_dom φ =
      (H.IsSolution E_dom φ (fun p ↦ u_c p.1) ∧
        ∀ ⦃E' : Set (ℝ × ℕ)⦄ ⦃ψ : ℝ × ℕ → E⦄,
          H.IsSolution E' ψ (fun p ↦ u_c p.1) → E_dom ⊆ E' →
            (∀ p ∈ E_dom, ψ p = φ p) → E' = E_dom) := by rfl

@[simp, grind =] theorem isMaximalSolutionForContinuousInput_iff {H : HybridInputInclusion E U}
    {u_c : ℝ → U} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} :
    H.IsMaximalSolutionForContinuousInput u_c E_dom φ ↔
      H.IsSolution E_dom φ (fun p ↦ u_c p.1) ∧
        ∀ ⦃E' : Set (ℝ × ℕ)⦄ ⦃ψ : ℝ × ℕ → E⦄,
          H.IsSolution E' ψ (fun p ↦ u_c p.1) → E_dom ⊆ E' →
            (∀ p ∈ E_dom, ψ p = φ p) → E' = E_dom := by rfl

end Solutions

end HybridInputInclusion

/-! ### Exponential input-to-state Lyapunov theorem along hybrid time domains -/

section LyapunovISS

/-- Affine-dissipation comparison inequality for absolutely continuous scalar functions: if `v` is
absolutely continuous on `[a, b]` (`a ≤ b`) and `deriv v t ≤ -lam * v t + C` almost everywhere on
`(a, b)` for `lam > 0`, then
`v b ≤ exp (-lam * (b - a)) * v a + (1 - exp (-lam * (b - a))) * (C / lam)`. -/
theorem exp_decay_of_isAbsolutelyContinuousOn_ae_deriv_le {v : ℝ → ℝ} {a b lam C : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hv_ac : ODE.IsAbsolutelyContinuousOn v a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Set.Ioo a b), deriv v t ≤ -lam * v t + C) :
    v b ≤ Real.exp (-lam * (b - a)) * v a + (1 - Real.exp (-lam * (b - a))) * (C / lam) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  obtain ⟨g, hg_int, hg_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hv_ac
  have hv_aci : AbsolutelyContinuousOnInterval v a b := by
    have hprim :=
      hg_int.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
    have hconst_va : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ v a) a b :=
      (LipschitzWith.const (v a)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact (hconst_va.fun_add hprim).congr fun t ht ↦ by
      rw [uIcc_of_le hab] at ht
      exact (hg_rep t ht).symm
  let f : ℝ → ℝ := fun t ↦ Real.exp (lam * (t - a))
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (lam * f t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ lam * (s - a)) (lam * 1) t :=
      ((hasDerivAt_id t).sub_const a).const_mul lam
    simpa [f, mul_comm] using hlin.exp
  have hf_aci : AbsolutelyContinuousOnInterval f a b := by
    have hint : IntervalIntegrable (fun t ↦ lam * f t) volume a b :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable a b
    have hprim := hint.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
    have hconst_fa : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ f a) a b :=
      (LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval
    refine (hconst_fa.fun_add hprim).congr fun t ht ↦ ?_
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hf_deriv s)
      (hint.mono_set (uIcc_subset_uIcc_left ht))
    linarith
  have hv_sub_aci : AbsolutelyContinuousOnInterval (fun t ↦ v t - C / lam) a b :=
    hv_aci.fun_sub (LipschitzWith.const (C / lam)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hibp := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hf_aci hv_sub_aci
  have hae_le : ∀ᵐ t ∂volume.restrict (Set.Ioc a b),
      deriv f t * (v t - C / lam) + f t * deriv (fun s ↦ v s - C / lam) t ≤ 0 := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [hderiv] with t ht
    rw [(hf_deriv t).deriv, deriv_sub_const]
    have hpos : 0 < f t := Real.exp_pos _
    have halg : lam * f t * (v t - C / lam) + f t * deriv v t =
        f t * (deriv v t + lam * v t - C) := by
      field_simp [hlam.ne']
      ring
    rw [halg]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
  have hint_nonpos : ∫ t in a..b,
      deriv f t * (v t - C / lam) + f t * deriv (fun s ↦ v s - C / lam) t ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab]
    exact integral_nonpos_of_ae hae_le
  have hsub_le : f b * (v b - C / lam) ≤ f a * (v a - C / lam) := by linarith [hibp, hint_nonpos]
  have hfa : f a = 1 := by simp [f]
  rw [hfa, one_mul] at hsub_le
  have hmul := mul_le_mul_of_nonneg_left hsub_le (Real.exp_pos (-lam * (b - a))).le
  have hexp_inv : Real.exp (-lam * (b - a)) * f b = 1 := by
    dsimp [f]
    rw [← Real.exp_add]
    have : -lam * (b - a) + lam * (b - a) = 0 := by ring
    rw [this, Real.exp_zero]
  have h_rearrange : Real.exp (-lam * (b - a)) * (f b * (v b - C / lam)) = v b - C / lam := by
    rw [← mul_assoc, hexp_inv, one_mul]
  linarith

/-- **Hybrid Exponential Input-to-State Lyapunov Theorem**: if a nonnegative state measure `ω` is
sandwiched quadratically by `V` along a hybrid time domain `E_dom` (`(0, 0) ∈ E_dom`), with flow
dissipation `deriv (V ∘ φ(·, j)) ≤ -lam_c V + ρ_c M_c²` (`lam_c > 0`) and jump contraction
`V(φ(t, j + 1)) ≤ γ_d V(φ(t, j)) + ρ_d M_d²` (`0 < γ_d < 1`), then `ω(φ(t, j))` decays
exponentially in `t + j` up to a linear gain in `max M_c M_d` (and hence in `M_c + M_d`), with
explicit positive constants `(κ₁, κ₂, κ₃)` independent of `E_dom`, `φ`, `M_c`, and `M_d`. -/
theorem hybrid_exp_iss_bound_of_lyapunov {E : Type*} {E_dom : Set (ℝ × ℕ)}
    (hE : IsHybridTimeDomain E_dom) (h0 : (0, 0) ∈ E_dom) {ω V : E → ℝ}
    (hω_nn : ∀ x : E, 0 ≤ ω x) {φ : ℝ × ℕ → E}
    {α₁ α₂ lam_c γ_d ρ_c ρ_d M_c M_d : ℝ}
    (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂) (hlam_c : 0 < lam_c)
    (hγ_pos : 0 < γ_d) (hγ_lt : γ_d < 1) (hρ_c : 0 ≤ ρ_c) (hρ_d : 0 ≤ ρ_d)
    (hM_c : 0 ≤ M_c) (hM_d : 0 ≤ M_d)
    (hsand : ∀ p ∈ E_dom, α₁ * (ω (φ p)) ^ 2 ≤ V (φ p) ∧ V (φ p) ≤ α₂ * (ω (φ p)) ^ 2)
    (hflow : ∀ (j : ℕ) ⦃a b : ℝ⦄, a < b → Set.Icc a b ⊆ hybridTimeSlice E_dom j →
      ODE.IsAbsolutelyContinuousOn (fun t ↦ V (φ (t, j))) a b ∧
        ∀ᵐ t ∂volume.restrict (Set.Ioo a b),
          deriv (fun s ↦ V (φ (s, j))) t ≤ -lam_c * V (φ (t, j)) + ρ_c * M_c ^ 2)
    (hjump : ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
      V (φ (t, j + 1)) ≤ γ_d * V (φ (t, j)) + ρ_d * M_d ^ 2) :
    let κ₁ := Real.sqrt (α₂ / α₁)
    let κ₂ := min lam_c (-Real.log γ_d) / 2
    let κ₃ := Real.sqrt (max (ρ_c / lam_c) (ρ_d / (1 - γ_d)) / α₁) + 1
    0 < κ₁ ∧ 0 < κ₂ ∧ 0 < κ₃ ∧
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
        ω (φ (t, j)) ≤ κ₁ * Real.exp (-κ₂ * (t + (j : ℝ))) * ω (φ (0, 0)) +
          κ₃ * max M_c M_d ∧
        ω (φ (t, j)) ≤ κ₁ * Real.exp (-κ₂ * (t + (j : ℝ))) * ω (φ (0, 0)) +
          κ₃ * (M_c + M_d) := by
  intro κ₁ κ₂ κ₃
  have hα₂_pos : 0 < α₂ := hα₁.trans_le hα₁₂
  have hκ₁_pos : 0 < κ₁ := Real.sqrt_pos.mpr (div_pos hα₂_pos hα₁)
  have hlog_pos : 0 < -Real.log γ_d := neg_pos.mpr (Real.log_neg hγ_pos hγ_lt)
  have hκ₂_pos : 0 < κ₂ := half_pos (lt_min hlam_c hlog_pos)
  have hκ₃_pos : 0 < κ₃ := by
    dsimp [κ₃]; linarith [Real.sqrt_nonneg (max (ρ_c / lam_c) (ρ_d / (1 - γ_d)) / α₁)]
  refine ⟨hκ₁_pos, hκ₂_pos, hκ₃_pos, fun {t j} htj ↦ ?_⟩
  let M_noise : ℝ := max ((ρ_c / lam_c) * M_c ^ 2) ((ρ_d / (1 - γ_d)) * M_d ^ 2)
  have hMn_nn : 0 ≤ M_noise := le_max_of_le_left (by positivity)
  let W : ℝ × ℕ → ℝ := fun p ↦ max (V (φ p) - M_noise) 0
  have h2κ₂_le_lam : 2 * κ₂ ≤ lam_c := by
    have : 2 * κ₂ = min lam_c (-Real.log γ_d) := by dsimp [κ₂]; ring
    exact this ▸ min_le_left _ _
  have hγ_le_exp : γ_d ≤ Real.exp (-2 * κ₂) := by
    have h2 : -2 * κ₂ ≥ Real.log γ_d := by
      have : 2 * κ₂ ≤ -Real.log γ_d := by
        have h' : 2 * κ₂ = min lam_c (-Real.log γ_d) := by dsimp [κ₂]; ring
        exact h' ▸ min_le_right _ _
      linarith
    calc γ_d = Real.exp (Real.log γ_d) := (Real.exp_log hγ_pos).symm
      _ ≤ Real.exp (-2 * κ₂) := Real.exp_le_exp.mpr h2
  have hW_ind : ∀ p ∈ E_dom, W p ≤ Real.exp (-2 * κ₂ * (p.1 + (p.2 : ℝ))) * W (0, 0) := by
    intro p hp
    refine hE.prop_of_mem (P := fun q ↦ W q ≤ Real.exp (-2 * κ₂ * (q.1 + (q.2 : ℝ))) * W (0, 0))
      (fun _ ↦ by simp) (fun k a b hab ha hb hWa ↦ ?_) (fun s k hsk hsk1 hWs ↦ ?_) hp
    · rcases eq_or_lt_of_le hab with rfl | hlt
      · exact hWa
      · have hsub := hE.Icc_subset_hybridTimeSlice ha hb
        obtain ⟨hac, hder⟩ := hflow k hlt hsub
        have hdec := exp_decay_of_isAbsolutelyContinuousOn_ae_deriv_le hab hlam_c hac hder
        have h1m : 0 ≤ 1 - Real.exp (-lam_c * (b - a)) := by
          have : -lam_c * (b - a) ≤ 0 := by nlinarith
          linarith [Real.exp_le_one_iff.mpr this]
        have hnoise_c : ρ_c * M_c ^ 2 / lam_c ≤ M_noise := by
          rw [show ρ_c * M_c ^ 2 / lam_c = (ρ_c / lam_c) * M_c ^ 2 by ring]
          exact le_max_left _ _
        have hVb : V (φ (b, k)) - M_noise ≤ Real.exp (-lam_c * (b - a)) * W (a, k) := by
          have h1 := mul_le_mul_of_nonneg_left hnoise_c h1m
          have h2 : V (φ (a, k)) - M_noise ≤ W (a, k) := le_max_left _ _
          have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-lam_c * (b - a))).le
          linarith
        have hexp_le : Real.exp (-lam_c * (b - a)) ≤ Real.exp (-2 * κ₂ * (b - a)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hW_step : W (b, k) ≤ Real.exp (-2 * κ₂ * (b - a)) * W (a, k) := by
          refine max_le ?_ (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
          exact hVb.trans (mul_le_mul_of_nonneg_right hexp_le (le_max_right _ _))
        calc W (b, k) ≤ Real.exp (-2 * κ₂ * (b - a)) * W (a, k) := hW_step
          _ ≤ Real.exp (-2 * κ₂ * (b - a)) *
              (Real.exp (-2 * κ₂ * (a + (k : ℝ))) * W (0, 0)) :=
            mul_le_mul_of_nonneg_left hWa (Real.exp_pos _).le
          _ = Real.exp (-2 * κ₂ * (b + (k : ℝ))) * W (0, 0) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    · have hj_step := hjump hsk hsk1
      have h1g : 0 < 1 - γ_d := sub_pos.mpr hγ_lt
      have hnoise_d : ρ_d * M_d ^ 2 ≤ (1 - γ_d) * M_noise := by
        have hle : (ρ_d / (1 - γ_d)) * M_d ^ 2 ≤ M_noise := le_max_right _ _
        have hm := mul_le_mul_of_nonneg_left hle h1g.le
        rwa [show (1 - γ_d) * (ρ_d / (1 - γ_d) * M_d ^ 2) = ρ_d * M_d ^ 2 by
          field_simp [h1g.ne']] at hm
      have hVj : V (φ (s, k + 1)) - M_noise ≤ γ_d * W (s, k) := by
        have h2 : V (φ (s, k)) - M_noise ≤ W (s, k) := le_max_left _ _
        have h3 := mul_le_mul_of_nonneg_left h2 hγ_pos.le
        linarith
      have hW_step : W (s, k + 1) ≤ Real.exp (-2 * κ₂) * W (s, k) := by
        refine max_le ?_ (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))
        exact hVj.trans (mul_le_mul_of_nonneg_right hγ_le_exp (le_max_right _ _))
      calc W (s, k + 1) ≤ Real.exp (-2 * κ₂) * W (s, k) := hW_step
        _ ≤ Real.exp (-2 * κ₂) * (Real.exp (-2 * κ₂ * (s + (k : ℝ))) * W (0, 0)) :=
          mul_le_mul_of_nonneg_left hWs (Real.exp_pos _).le
        _ = Real.exp (-2 * κ₂ * (s + ((k + 1 : ℕ) : ℝ))) * W (0, 0) := by
          push_cast; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hW0 : W (0, 0) ≤ α₂ * (ω (φ (0, 0))) ^ 2 := by
    refine max_le ?_ (by positivity)
    linarith [(hsand (0, 0) h0).2]
  have hV_tj : α₁ * (ω (φ (t, j))) ^ 2 ≤
      Real.exp (-2 * κ₂ * (t + (j : ℝ))) * (α₂ * (ω (φ (0, 0))) ^ 2) + M_noise := by
    have h1 : V (φ (t, j)) - M_noise ≤ W (t, j) := le_max_left _ _
    have h2 := (hW_ind (t, j) htj).trans
      (mul_le_mul_of_nonneg_left hW0 (Real.exp_pos _).le)
    linarith [(hsand (t, j) htj).1]
  let K_g : ℝ := max (ρ_c / lam_c) (ρ_d / (1 - γ_d))
  have hKg_nn : 0 ≤ K_g := le_max_of_le_left (by positivity)
  let M_max : ℝ := max M_c M_d
  have hMmax_nn : 0 ≤ M_max := le_max_of_le_left hM_c
  have hMn_le : M_noise ≤ K_g * M_max ^ 2 := by
    refine max_le ?_ ?_
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM_c (le_max_left _ _) 2)
        (div_nonneg hρ_c hlam_c.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM_d (le_max_right _ _) 2)
        (div_nonneg hρ_d (sub_pos.mpr hγ_lt).le)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  let A : ℝ := κ₁ * Real.exp (-κ₂ * (t + (j : ℝ))) * ω (φ (0, 0))
  let B : ℝ := Real.sqrt (K_g / α₁) * M_max
  have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg hκ₁_pos.le (Real.exp_pos _).le) (hω_nn _)
  have hB_nn : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) hMmax_nn
  have hA_sq : α₁ * A ^ 2 = Real.exp (-2 * κ₂ * (t + (j : ℝ))) * (α₂ * (ω (φ (0, 0))) ^ 2) := by
    dsimp [A, κ₁]
    have hsq1 : (Real.sqrt (α₂ / α₁)) ^ 2 = α₂ / α₁ := Real.sq_sqrt (div_pos hα₂_pos hα₁).le
    have hsq2 : (Real.exp (-κ₂ * (t + (j : ℝ)))) ^ 2 = Real.exp (-2 * κ₂ * (t + (j : ℝ))) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc α₁ * (Real.sqrt (α₂ / α₁) * Real.exp (-κ₂ * (t + (j : ℝ))) * ω (φ (0, 0))) ^ 2
        = α₁ * ((Real.sqrt (α₂ / α₁)) ^ 2 * (Real.exp (-κ₂ * (t + (j : ℝ)))) ^ 2 *
            (ω (φ (0, 0))) ^ 2) := by ring
      _ = α₁ * ((α₂ / α₁) * Real.exp (-2 * κ₂ * (t + (j : ℝ))) * (ω (φ (0, 0))) ^ 2) := by
          rw [hsq1, hsq2]
      _ = Real.exp (-2 * κ₂ * (t + (j : ℝ))) * (α₂ * (ω (φ (0, 0))) ^ 2) := by
          field_simp [hα₁.ne']
  have hB_sq : α₁ * B ^ 2 = K_g * M_max ^ 2 := by
    dsimp [B]
    have hsq : (Real.sqrt (K_g / α₁)) ^ 2 = K_g / α₁ :=
      Real.sq_sqrt (div_nonneg hKg_nn hα₁.le)
    calc α₁ * (Real.sqrt (K_g / α₁) * M_max) ^ 2
        = α₁ * ((Real.sqrt (K_g / α₁)) ^ 2 * M_max ^ 2) := by ring
      _ = α₁ * ((K_g / α₁) * M_max ^ 2) := by rw [hsq]
      _ = K_g * M_max ^ 2 := by field_simp [hα₁.ne']
  have hsq_le : α₁ * (ω (φ (t, j))) ^ 2 ≤ α₁ * (A + B) ^ 2 := by
    have hAB : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by nlinarith [mul_nonneg hA_nn hB_nn]
    calc α₁ * (ω (φ (t, j))) ^ 2
        ≤ α₁ * A ^ 2 + α₁ * B ^ 2 := by linarith [hV_tj, hMn_le, hA_sq, hB_sq]
      _ = α₁ * (A ^ 2 + B ^ 2) := by ring
      _ ≤ α₁ * (A + B) ^ 2 := mul_le_mul_of_nonneg_left hAB hα₁.le
  have hω_le_AB : ω (φ (t, j)) ≤ A + B := by
    have h1 : (ω (φ (t, j))) ^ 2 ≤ (A + B) ^ 2 := le_of_mul_le_mul_left hsq_le hα₁
    nlinarith [hω_nn (φ (t, j)), hA_nn, hB_nn]
  have hB_le : B ≤ κ₃ * M_max := by
    dsimp [B, κ₃, K_g]
    linarith [hMmax_nn]
  have hmax_bound : ω (φ (t, j)) ≤ A + κ₃ * M_max := hω_le_AB.trans (by linarith)
  refine ⟨hmax_bound, hmax_bound.trans ?_⟩
  have hmax_le_add : M_max ≤ M_c + M_d := max_le (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hmax_le_add hκ₃_pos.le]

/-- **Causal-Prefix Hybrid Exponential ISS Bound**: restricting `E_dom` to the causal prefix
`truncateHybridDomain E_dom t j` yields the exponential ISS bound at `(t, j) ∈ E_dom` from input
bounds `(M_c, M_d)` holding only on `{q ∈ E_dom | hybridTimeLe (0, 0) q ∧ hybridTimeLe q (t, j)}`.
-/
theorem hybrid_exp_iss_bound_of_causal_lyapunov {E : Type*} {E_dom : Set (ℝ × ℕ)}
    (hE : IsHybridTimeDomain E_dom) {ω V : E → ℝ} (hω_nn : ∀ x : E, 0 ≤ ω x)
    {φ : ℝ × ℕ → E} {α₁ α₂ lam_c γ_d ρ_c ρ_d M_c M_d t : ℝ} {j : ℕ}
    (htj : (t, j) ∈ E_dom) (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂) (hlam_c : 0 < lam_c)
    (hγ_pos : 0 < γ_d) (hγ_lt : γ_d < 1) (hρ_c : 0 ≤ ρ_c) (hρ_d : 0 ≤ ρ_d)
    (hM_c : 0 ≤ M_c) (hM_d : 0 ≤ M_d)
    (hsand : ∀ p ∈ E_dom, hybridTimeLe (0, 0) p → hybridTimeLe p (t, j) →
      α₁ * (ω (φ p)) ^ 2 ≤ V (φ p) ∧ V (φ p) ≤ α₂ * (ω (φ p)) ^ 2)
    (hflow : ∀ (k : ℕ) ⦃a b : ℝ⦄, a < b →
      Set.Icc a b ⊆ hybridTimeSlice (truncateHybridDomain E_dom t j) k →
      ODE.IsAbsolutelyContinuousOn (fun s ↦ V (φ (s, k))) a b ∧
        ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
          deriv (fun τ ↦ V (φ (τ, k))) s ≤ -lam_c * V (φ (s, k)) + ρ_c * M_c ^ 2)
    (hjump : ∀ ⦃s : ℝ⦄ ⦃k : ℕ⦄,
      (s, k) ∈ truncateHybridDomain E_dom t j →
      (s, k + 1) ∈ truncateHybridDomain E_dom t j →
      V (φ (s, k + 1)) ≤ γ_d * V (φ (s, k)) + ρ_d * M_d ^ 2) :
    let κ₁ := Real.sqrt (α₂ / α₁)
    let κ₂ := min lam_c (-Real.log γ_d) / 2
    let κ₃ := Real.sqrt (max (ρ_c / lam_c) (ρ_d / (1 - γ_d)) / α₁) + 1
    ω (φ (t, j)) ≤ κ₁ * Real.exp (-κ₂ * (t + (j : ℝ))) * ω (φ (0, 0)) + κ₃ * max M_c M_d ∧
      ω (φ (t, j)) ≤ κ₁ * Real.exp (-κ₂ * (t + (j : ℝ))) * ω (φ (0, 0)) + κ₃ * (M_c + M_d) := by
  have h0_dom : (0, 0) ∈ E_dom := hE.zero_mem_of_nonempty ⟨(t, j), htj⟩
  have ht_nn : 0 ≤ t := hE.nonneg_of_mem htj
  have hE_tr : IsHybridTimeDomain (truncateHybridDomain E_dom t j) :=
    Dynamics.IsHybridTimeDomain.truncateHybridDomain hE htj
  have h0_tr : (0, 0) ∈ truncateHybridDomain E_dom t j :=
    mem_truncateHybridDomain_iff.mpr ⟨h0_dom, le_rfl, ht_nn, Nat.zero_le _⟩
  have htj_tr : (t, j) ∈ truncateHybridDomain E_dom t j :=
    mem_truncateHybridDomain_iff.mpr ⟨htj, ht_nn, le_rfl, le_rfl⟩
  have hres := hybrid_exp_iss_bound_of_lyapunov hE_tr h0_tr hω_nn hα₁ hα₁₂ hlam_c hγ_pos hγ_lt
    hρ_c hρ_d hM_c hM_d
    (fun p hp ↦ by
      obtain ⟨h1, h2⟩ := hybridTimeLe_of_mem_truncateHybridDomain hp
      exact hsand p hp.1 h1 h2)
    hflow hjump
  exact hres.2.2.2 htj_tr

/-- **Causal Supremum-Norm Hybrid Exponential ISS Theorem**: if `V ∘ φ` satisfies pointwise
input-driven Lyapunov dissipation with `‖u p‖²` along `E_dom`, then at every `(t, j) ∈ E_dom` on
whose causal prefix `u` is bounded, `ω (φ (t, j))` is bounded in terms of
`hybridInputSupNorm E_dom u (t, j)`. -/
theorem hybrid_exp_iss_bound_of_input_lyapunov {E U : Type*} [NormedAddCommGroup U]
    {E_dom : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E_dom) {ω V : E → ℝ}
    (hω_nn : ∀ x : E, 0 ≤ ω x) {φ : ℝ × ℕ → E} {u : ℝ × ℕ → U}
    {α₁ α₂ lam_c γ_d ρ_c ρ_d t : ℝ} {j : ℕ}
    (htj : (t, j) ∈ E_dom) (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂) (hlam_c : 0 < lam_c)
    (hγ_pos : 0 < γ_d) (hγ_lt : γ_d < 1) (hρ_c : 0 ≤ ρ_c) (hρ_d : 0 ≤ ρ_d)
    (hbdd : ∃ M : ℝ, ∀ q ∈ E_dom, hybridTimeLe (0, 0) q → hybridTimeLe q (t, j) → ‖u q‖ ≤ M)
    (hsand : ∀ p ∈ E_dom, α₁ * (ω (φ p)) ^ 2 ≤ V (φ p) ∧ V (φ p) ≤ α₂ * (ω (φ p)) ^ 2)
    (hflow : ∀ (k : ℕ) ⦃a b : ℝ⦄, a < b → Set.Icc a b ⊆ hybridTimeSlice E_dom k →
      ODE.IsAbsolutelyContinuousOn (fun s ↦ V (φ (s, k))) a b ∧
        ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
          deriv (fun τ ↦ V (φ (τ, k))) s ≤ -lam_c * V (φ (s, k)) + ρ_c * ‖u (s, k)‖ ^ 2)
    (hjump : ∀ ⦃s : ℝ⦄ ⦃k : ℕ⦄, (s, k) ∈ E_dom → (s, k + 1) ∈ E_dom →
      V (φ (s, k + 1)) ≤ γ_d * V (φ (s, k)) + ρ_d * ‖u (s, k)‖ ^ 2) :
    let κ₁ := Real.sqrt (α₂ / α₁)
    let κ₂ := min lam_c (-Real.log γ_d) / 2
    let κ₃ := Real.sqrt (max (ρ_c / lam_c) (ρ_d / (1 - γ_d)) / α₁) + 1
    ω (φ (t, j)) ≤ κ₁ * Real.exp (-κ₂ * (t + (j : ℝ))) * ω (φ (0, 0)) +
      κ₃ * hybridInputSupNorm E_dom u (t, j) := by
  let M_u := hybridInputSupNorm E_dom u (t, j)
  have hMu_nn : 0 ≤ M_u := hybridInputSupNorm_nonneg E_dom u (t, j)
  have hres := hybrid_exp_iss_bound_of_causal_lyapunov hE hω_nn htj hα₁ hα₁₂ hlam_c hγ_pos hγ_lt
    hρ_c hρ_d hMu_nn hMu_nn (fun p hp _ _ ↦ hsand p hp)
    (fun k a b hab hsub ↦ by
      have hsub_dom : Set.Icc a b ⊆ hybridTimeSlice E_dom k :=
        hsub.trans (hybridTimeSlice_truncateHybridDomain_subset E_dom t j k)
      obtain ⟨hac, hder⟩ := hflow k hab hsub_dom
      refine ⟨hac, ?_⟩
      filter_upwards [hder, ae_restrict_mem measurableSet_Ioo] with s hs hs_mem
      have hsk_tr : (s, k) ∈ truncateHybridDomain E_dom t j := hsub (Set.Ioo_subset_Icc_self hs_mem)
      obtain ⟨h0s, hstj⟩ := hybridTimeLe_of_mem_truncateHybridDomain hsk_tr
      have hnorm : ‖u (s, k)‖ ≤ M_u := norm_le_hybridInputSupNorm hsk_tr.1 h0s hstj hbdd
      have hsq : ‖u (s, k)‖ ^ 2 ≤ M_u ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      linarith [mul_le_mul_of_nonneg_left hsq hρ_c])
    (fun s k hsk hsk1 ↦ by
      obtain ⟨h0s, hstj⟩ := hybridTimeLe_of_mem_truncateHybridDomain hsk
      have hnorm : ‖u (s, k)‖ ≤ M_u := norm_le_hybridInputSupNorm hsk.1 h0s hstj hbdd
      have hsq : ‖u (s, k)‖ ^ 2 ≤ M_u ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      linarith [hjump hsk.1 hsk1.1, mul_le_mul_of_nonneg_left hsq hρ_d])
  simpa [M_u, max_self] using hres.1

end LyapunovISS

/-! ### Concrete scalar benchmark witnesses -/

section Benchmarks

/-- Scalar contractive hybrid inclusion with input: `\dot{x} = -x + u` on `ℝ` and
`x⁺ = (1 / 2) x + u` on `ℝ`. -/
noncomputable def scalarContractiveInputInclusion : HybridInputInclusion ℝ ℝ where
  flowSet := Set.univ
  inputSet := Set.univ
  flowMap x u := {-x + u}
  jumpSet := Set.univ
  jumpMap x u := {(1 / 2 : ℝ) * x + u}

theorem scalarContractiveInputInclusion_def :
    scalarContractiveInputInclusion =
      HybridInputInclusion.mk Set.univ Set.univ (fun x u ↦ {-x + u}) Set.univ
        (fun x u ↦ {(1 / 2 : ℝ) * x + u}) := by rfl

/-- Concrete benchmark: for any initial state `x₀ : ℝ` and constant disturbance `c : ℝ`, the
explicit trajectory `φ (t, j) = (x₀ - c) * exp (-t) + c` on `pureFlowTimeDomain` is a complete
solution of `scalarContractiveInputInclusion` under input `c` and satisfies the exponential ISS
bound from `hybrid_exp_iss_bound_of_input_lyapunov`. -/
theorem scalarContractiveInputInclusion_complete_and_iss (x₀ c : ℝ) :
    let φ : ℝ × ℕ → ℝ := fun p ↦ (x₀ - c) * Real.exp (-p.1) + c
    let u : ℝ × ℕ → ℝ := fun _ ↦ c
    scalarContractiveInputInclusion.IsCompleteSolution pureFlowTimeDomain φ u ∧
      ∀ t ≥ (0 : ℝ), |φ (t, 0)| ≤
        Real.exp (-min 1 (-Real.log (1 / 2)) / 2 * t) * |x₀| + (Real.sqrt 4 + 1) * |c| := by
  intro φ u
  have hderiv_φ : ∀ t : ℝ, HasDerivAt (fun s ↦ φ (s, 0)) (-φ (t, 0) + c) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt (fun s : ℝ ↦ (x₀ - c) * Real.exp (-s) + c)
        ((x₀ - c) * (Real.exp (-t) * (-1))) t :=
      ((h1.exp).const_mul (x₀ - c)).add_const c
    convert h2 using 1
    dsimp [φ]
    ring
  have hcont_φ : Continuous fun s : ℝ ↦ φ (s, 0) :=
    ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).add continuous_const)
  have hsol : scalarContractiveInputInclusion.IsCompleteSolution pureFlowTimeDomain φ u := by
    refine ⟨⟨by simp [mem_pureFlowTimeDomain_iff], by simp [scalarContractiveInputInclusion],
      ⟨isHybridTimeDomain_pureFlowTimeDomain, fun j ↦ ?_⟩,
      IsHybridInput.of_continuousOn isHybridTimeDomain_pureFlowTimeDomain continuousOn_const,
      fun _ _ ↦ trivial, fun j hne ↦ ?_, fun t j _ htj1 ↦ ?_⟩,
      isCompleteHybridTimeDomain_pureFlowTimeDomain⟩
    · by_cases hj : j = 0
      · subst hj; exact hcont_φ.continuousOn
      · simp [hybridTimeSlice_pureFlowTimeDomain, hj]
    · by_cases hj : j = 0
      · subst hj
        refine ⟨fun a b hab _ ↦ ?_, fun _ _ ↦ trivial, ?_⟩
        · refine ⟨fun s ↦ -φ (s, 0) + c,
            (continuous_neg.comp hcont_φ |>.add continuous_const).intervalIntegrable a b,
            fun s _ ↦ ?_⟩
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun τ _ ↦ hderiv_φ τ)
            ((continuous_neg.comp hcont_φ |>.add continuous_const).intervalIntegrable a s)
          linarith
        · filter_upwards with t
          simp [(hderiv_φ t).deriv, scalarContractiveInputInclusion, u]
      · exfalso
        simp [hybridTimeSlice_pureFlowTimeDomain, hj] at hne
    · exfalso; exact absurd (mem_pureFlowTimeDomain_iff.mp htj1).2 (Nat.succ_ne_zero j)
  refine ⟨hsol, fun t ht ↦ ?_⟩
  have htj : (t, 0) ∈ pureFlowTimeDomain := mem_pureFlowTimeDomain_iff.mpr ⟨ht, rfl⟩
  have hV_deriv : ∀ s : ℝ,
      HasDerivAt (fun τ ↦ (φ (τ, 0)) ^ 2) (2 * φ (s, 0) * (-φ (s, 0) + c)) s := fun s ↦ by
    convert (hderiv_φ s).pow 2 using 1
    ring
  have hiss := hybrid_exp_iss_bound_of_input_lyapunov
    (E_dom := pureFlowTimeDomain) isHybridTimeDomain_pureFlowTimeDomain
    (ω := fun x : ℝ ↦ |x|) (V := fun x : ℝ ↦ x ^ 2) abs_nonneg (φ := φ) (u := u)
    (α₁ := 1) (α₂ := 1) (lam_c := 1) (γ_d := 1 / 2) (ρ_c := 1) (ρ_d := 2)
    htj zero_lt_one le_rfl zero_lt_one (by norm_num) (by norm_num) zero_le_one (by norm_num)
    ⟨|c|, fun _ _ _ _ ↦ by simp [u]⟩
    (fun p _ ↦ by simp [sq_abs])
    (fun k a b hab hsub ↦ by
      by_cases hk : k = 0
      · subst hk
        refine ⟨⟨fun s ↦ 2 * φ (s, 0) * (-φ (s, 0) + c),
          ((continuous_const.mul hcont_φ).mul
            (continuous_neg.comp hcont_φ |>.add continuous_const)).intervalIntegrable a b,
          fun s _ ↦ ?_⟩, ?_⟩
        · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun τ _ ↦ hV_deriv τ)
            (((continuous_const.mul hcont_φ).mul
              (continuous_neg.comp hcont_φ |>.add continuous_const)).intervalIntegrable a s)
          linarith
        · filter_upwards with s
          rw [(hV_deriv s).deriv]
          dsimp [u]
          rw [sq_abs]
          nlinarith [sq_nonneg (φ (s, 0) - c)]
      · exfalso
        have ha : a ∈ hybridTimeSlice pureFlowTimeDomain k := hsub ⟨le_rfl, hab.le⟩
        simp [hybridTimeSlice_pureFlowTimeDomain, hk] at ha)
    (fun _ k _ hsk1 ↦ absurd (mem_pureFlowTimeDomain_iff.mp hsk1).2 (Nat.succ_ne_zero k))
  have hsup : hybridInputSupNorm pureFlowTimeDomain u (t, 0) ≤ |c| :=
    hybridInputSupNorm_le_of_forall_le (abs_nonneg c) fun _ _ _ _ ↦ by simp [u]
  have hmax_eq : max (1 : ℝ) (2 / (1 - 1 / 2)) / 1 = 4 := by norm_num
  have hφ0 : |φ (0, 0)| = |x₀| := by simp [φ]
  have hexp_eq :
      Real.exp (-(min 1 (-Real.log (1 / 2)) / 2) * t) =
        Real.exp (-min 1 (-Real.log (1 / 2)) / 2 * t) := by
    congr 1; ring
  have hκ3_pos : 0 < Real.sqrt 4 + 1 := by positivity
  dsimp only at hiss
  rw [div_self one_ne_zero, Real.sqrt_one, one_mul, Nat.cast_zero, add_zero, hmax_eq, hφ0,
    hexp_eq] at hiss
  exact hiss.trans (by linarith [mul_le_mul_of_nonneg_left hsup hκ3_pos.le])

/-- Sharpness of `γ_d < 1`: an expansive jump map `x⁺ = 2 x` (`γ_d = 4 > 1`) with contractive
flow `-x` admits a zero-input complete solution on `pureJumpTimeDomain` that diverges exponentially,
ruling out any exponential ISS bound. -/
theorem exists_expansive_jump_not_iss_decay :
    ∃ (H : HybridInputInclusion ℝ ℝ) (φ : ℝ × ℕ → ℝ),
      H.IsCompleteSolution pureJumpTimeDomain φ (fun _ ↦ 0) ∧
        ∀ κ₁ κ₂ : ℝ, 0 < κ₂ →
          ¬ ∀ j : ℕ, |φ (0, j)| ≤ κ₁ * Real.exp (-κ₂ * (j : ℝ)) * |φ (0, 0)| := by
  let H : HybridInputInclusion ℝ ℝ :=
    ⟨Set.univ, Set.univ, fun x _ ↦ {-x}, Set.univ, fun x _ ↦ {2 * x}⟩
  let φ : ℝ × ℕ → ℝ := fun p ↦ (2 : ℝ) ^ p.2
  refine ⟨H, φ, ⟨⟨by simp [mem_pureJumpTimeDomain_iff], by simp [H],
    ⟨isHybridTimeDomain_pureJumpTimeDomain, fun j ↦ ?_⟩,
    IsHybridInput.of_continuousOn isHybridTimeDomain_pureJumpTimeDomain continuousOn_const,
    fun _ _ ↦ trivial, fun j hne ↦ ?_, fun t j _ _ ↦ ?_⟩,
    isCompleteHybridTimeDomain_pureJumpTimeDomain⟩, fun κ₁ κ₂ hκ₂ hall ↦ ?_⟩
  · rw [hybridTimeSlice_pureJumpTimeDomain]
    exact continuousOn_singleton _ _
  · exfalso
    rw [hybridTimeSlice_pureJumpTimeDomain] at hne
    exact Set.not_nontrivial_singleton hne
  · simp [H, φ, pow_succ, mul_comm]
  · have hlim : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    obtain ⟨j, hj⟩ := (hlim.eventually_gt_atTop (max κ₁ 0 + 1)).exists
    have hbd := hall j
    have hexp : Real.exp (-κ₂ * (j : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ₂.le) (Nat.cast_nonneg j))
    have hφ0 : |φ (0, 0)| = 1 := by simp [φ]
    have hφj : |φ (0, j)| = (2 : ℝ) ^ j := abs_of_pos (by positivity)
    rw [hφ0, mul_one, hφj] at hbd
    have hκ : κ₁ * Real.exp (-κ₂ * (j : ℝ)) ≤ max κ₁ 0 := by
      rcases le_or_gt κ₁ 0 with hle | hgt
      · exact (mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le).trans (le_max_right _ _)
      · exact (mul_le_of_le_one_right hgt.le hexp).trans (le_max_left _ _)
    linarith

/-- Sharpness of `0 < lam_c`: the neutral scalar integrator `\dot{x} = u` (`lam_c = 0`) on
`pureFlowTimeDomain` under bounded constant input `u = 1` has unbounded state `φ (t, 0) = t` from
`φ (0, 0) = 0`, ruling out any bounded-input bounded-state ISS estimate. -/
theorem exists_zero_flow_rate_unbounded_input :
    ∃ (H : HybridInputInclusion ℝ ℝ) (φ u : ℝ × ℕ → ℝ),
      H.IsCompleteSolution pureFlowTimeDomain φ u ∧
        φ (0, 0) = 0 ∧
        (∀ t ≥ (0 : ℝ), hybridInputSupNorm pureFlowTimeDomain u (t, 0) ≤ 1) ∧
        ∀ M : ℝ, ∃ t ≥ (0 : ℝ), M < |φ (t, 0)| := by
  let H : HybridInputInclusion ℝ ℝ :=
    ⟨Set.univ, Set.univ, fun _ u ↦ {u}, Set.univ, fun _ _ ↦ {0}⟩
  let φ : ℝ × ℕ → ℝ := fun p ↦ p.1
  let u : ℝ × ℕ → ℝ := fun _ ↦ 1
  refine ⟨H, φ, u, ⟨⟨by simp [mem_pureFlowTimeDomain_iff], by simp [H],
    ⟨isHybridTimeDomain_pureFlowTimeDomain, fun j ↦ ?_⟩,
    IsHybridInput.of_continuousOn isHybridTimeDomain_pureFlowTimeDomain continuousOn_const,
    fun _ _ ↦ trivial, fun j hne ↦ ?_, fun _ j _ htj1 ↦ ?_⟩,
    isCompleteHybridTimeDomain_pureFlowTimeDomain⟩, rfl, fun t _ ↦ ?_, fun M ↦ ?_⟩
  · by_cases hj : j = 0
    · subst hj; exact continuous_id.continuousOn
    · simp [hybridTimeSlice_pureFlowTimeDomain, hj]
  · by_cases hj : j = 0
    · subst hj
      refine ⟨fun a b _ _ ↦ ⟨fun _ ↦ 1, intervalIntegrable_const, fun s _ ↦ by simp [φ]⟩,
        fun _ _ ↦ trivial, ?_⟩
      filter_upwards with s
      simp [H, φ, u]
    · exfalso
      simp [hybridTimeSlice_pureFlowTimeDomain, hj] at hne
  · exfalso; exact absurd (mem_pureFlowTimeDomain_iff.mp htj1).2 (Nat.succ_ne_zero j)
  · exact hybridInputSupNorm_le_of_forall_le zero_le_one fun _ _ _ _ ↦ by simp [u]
  · refine ⟨max M 0 + 1, by positivity, ?_⟩
    have hpos : 0 < max M 0 + 1 := by positivity
    simp only [φ, abs_of_pos hpos]
    linarith [le_max_left M 0]

end Benchmarks

end Dynamics
