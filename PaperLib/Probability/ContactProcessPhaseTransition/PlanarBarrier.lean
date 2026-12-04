module

public import PaperLib.Probability.ContactProcessPhaseTransition.PoissonShift
public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree
public import PaperLib.Probability.ContactProcessPhaseTransition.InfectionRay

/-!
# One-Dimensional Planarity and Geometric Linear-Speed Barriers

This module establishes the two deterministic/probabilistic one-dimensional tools on
`SimpleGraph.intLineGraph` used throughout the supercritical Kuczek–Liggett proof:

1. **Graph symmetries** (`intLineReflectIso`, `intLineShiftIso`) and measure-preserving pullback
   identities under reflection `z ↦ -z` and translation `z ↦ z + a`.
2. **1D path-crossing planarity** (`exists_cross_of_hasOpenPath_intLine`,
   `hasOpenPath_cross_left_right`, `hasOpenPath_of_le_rightmost`): any two open Harris paths on
   `intLineGraph` whose endpoints reverse order must meet at an intermediate space-time point.
3. **Exact geometric right-arrow barrier & iterated linear-speed tail** (`dryRightDistIn`,
   `iterBarrierRight`, `lintegral_exp_mul_iterBarrierRight_le`, `exists_linear_speed_right_bound`,
   `exists_linear_speed_left_bound`): gives an explicit exponential moment bound on single-step and
   iterated rightmost/leftmost penetration bounds on `[0, m]`.
-/

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

@[expose] public section

/-! ### Symmetries of `intLineGraph` -/

section IntLineSymmetries

/-- Spatial reflection isomorphism `z ↦ -z` on `SimpleGraph.intLineGraph`. -/
def intLineReflectIso : intLineGraph ≃g intLineGraph where
  toEquiv := Equiv.neg ℤ
  map_rel_iff' := by
    intro x y
    change intLineGraph.Adj (-x) (-y) ↔ intLineGraph.Adj x y
    rw [intLineGraph_adj_iff_eq_add_or_sub, intLineGraph_adj_iff_eq_add_or_sub]
    omega

@[simp] theorem intLineReflectIso_apply (z : ℤ) : intLineReflectIso z = -z := rfl

@[simp] theorem intLineReflectIso_symm_apply (z : ℤ) : intLineReflectIso.symm z = -z := rfl

/-- Spatial translation isomorphism `z ↦ z + a` on `SimpleGraph.intLineGraph`. -/
def intLineShiftIso (a : ℤ) : intLineGraph ≃g intLineGraph where
  toEquiv := Equiv.addRight a
  map_rel_iff' := by
    intro x y
    change intLineGraph.Adj (x + a) (y + a) ↔ intLineGraph.Adj x y
    rw [intLineGraph_adj_iff_eq_add_or_sub, intLineGraph_adj_iff_eq_add_or_sub]
    omega

@[simp] theorem intLineShiftIso_apply (a z : ℤ) : intLineShiftIso a z = z + a := rfl

@[simp] theorem intLineShiftIso_symm_apply (a z : ℤ) : (intLineShiftIso a).symm z = z - a := rfl

theorem measurePreserving_comap_neg :
    MeasurePreserving (comapGraphicalSample (Neg.neg : ℤ → ℤ))
      (contactGraphicalMeasure ℤ) (contactGraphicalMeasure ℤ) :=
  measurePreserving_comapGraphicalSample (Equiv.neg ℤ).injective

theorem measurePreserving_comap_add (a : ℤ) :
    MeasurePreserving (comapGraphicalSample (· + a))
      (contactGraphicalMeasure ℤ) (contactGraphicalMeasure ℤ) :=
  measurePreserving_comapGraphicalSample (Equiv.addRight a).injective

theorem hasOpenPath_comap_neg_iff (rate s t : ℝ) (u v : ℤ) (ω : ContactGraphicalSample ℤ) :
    (canonicalHarrisEnv rate (comapGraphicalSample Neg.neg ω)).HasOpenPath
        intLineGraph rate s u t v ↔
      (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate s (-u) t (-v) := by
  rw [canonicalHarrisEnv_comapGraphicalSample]
  exact HarrisEnv.hasOpenPath_comap_iso_iff intLineReflectIso

theorem hasOpenPath_comap_add_iff (a : ℤ) (rate s t : ℝ) (u v : ℤ)
    (ω : ContactGraphicalSample ℤ) :
    (canonicalHarrisEnv rate (comapGraphicalSample (· + a) ω)).HasOpenPath
        intLineGraph rate s u t v ↔
      (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate s (u + a) t (v + a) := by
  rw [canonicalHarrisEnv_comapGraphicalSample]
  exact HarrisEnv.hasOpenPath_comap_iso_iff (intLineShiftIso a)

end IntLineSymmetries

/-! ### One-dimensional path crossing (planarity) -/

section OneDimPlanarity

private inductive HasOpenPathN {V : Type*} (ω : HarrisEnv V) (G : SimpleGraph V) (rate : ℝ) :
    ℕ → ℝ → V → ℝ → V → Prop where
  | residence {s t : ℝ} {u : V} (hst : s ≤ t) (hfree : ω.IsRecoveryFree u s t) :
      HasOpenPathN ω G rate 0 s u t u
  | arrowStep {n : ℕ} {s m t : ℝ} {u w v : V} (hsm : s ≤ m) (hmt : m ≤ t)
      (hfree : ω.IsRecoveryFree u s m) (harrow : ω.HasActiveArrow G rate u w m)
      (hrest : HasOpenPathN ω G rate n m w t v) :
      HasOpenPathN ω G rate (n + 1) s u t v

private theorem HasOpenPathN.toHasOpenPath {V : Type*} {ω : HarrisEnv V} {G : SimpleGraph V}
    {rate : ℝ} {n : ℕ} {s t : ℝ} {u v : V} (h : HasOpenPathN ω G rate n s u t v) :
    ω.HasOpenPath G rate s u t v := by
  induction h with
  | residence hst hfree => exact .residence hst hfree
  | arrowStep hsm hmt hfree harrow _ ih => exact .arrowStep hsm hmt hfree harrow ih

private theorem hasOpenPath_iff_exists_hasOpenPathN {V : Type*} {ω : HarrisEnv V}
    {G : SimpleGraph V} {rate s t : ℝ} {u v : V} :
    ω.HasOpenPath G rate s u t v ↔ ∃ n : ℕ, HasOpenPathN ω G rate n s u t v := by
  constructor
  · intro h
    induction h with
    | residence hst hfree => exact ⟨0, .residence hst hfree⟩
    | arrowStep hsm hmt hfree harrow _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .arrowStep hsm hmt hfree harrow hn⟩
  · rintro ⟨_, hn⟩
    exact hn.toHasOpenPath

private theorem isRecoveryFree_self_of_hasOpenPath_left {V : Type*} {ω : HarrisEnv V}
    {G : SimpleGraph V} {rate s t : ℝ} {u v : V} (h : ω.HasOpenPath G rate s u t v) :
    ω.IsRecoveryFree u s s := by
  rw [HarrisEnv.isRecoveryFree_iff]
  intro τ hτ
  have hts : τ = s := le_antisymm hτ.2 hτ.1
  subst hts
  exact h.not_mem_recoveries_left

private theorem isRecoveryFree_self_of_hasOpenPath_right {V : Type*} {ω : HarrisEnv V}
    {G : SimpleGraph V} {rate s t : ℝ} {u v : V} (h : ω.HasOpenPath G rate s u t v) :
    ω.IsRecoveryFree v t t := by
  rw [HarrisEnv.isRecoveryFree_iff]
  intro τ hτ
  have htt : τ = t := le_antisymm hτ.2 hτ.1
  subst htt
  exact h.not_mem_recoveries_right

private theorem isRecoveryFree_subinterval {V : Type*} {ω : HarrisEnv V} {u : V}
    {a b c d : ℝ} (h : ω.IsRecoveryFree u a d) (hab : a ≤ b) (hcd : c ≤ d) :
    ω.IsRecoveryFree u b c := by
  rw [HarrisEnv.isRecoveryFree_iff] at h ⊢
  intro τ hτ
  exact h τ ⟨hab.trans hτ.1, hτ.2.trans hcd⟩

private theorem exists_cross_of_hasOpenPathN_intLine {ω : HarrisEnv ℤ} {rate : ℝ} :
    ∀ N : ℕ, ∀ {n₁ n₂ : ℕ} {s t : ℝ} {u₁ u₂ v₁ v₂ : ℤ}, n₁ + n₂ ≤ N →
      HasOpenPathN ω intLineGraph rate n₁ s u₁ t v₁ →
      HasOpenPathN ω intLineGraph rate n₂ s u₂ t v₂ →
      u₁ ≤ u₂ → v₂ ≤ v₁ →
      ∃ m w, s ≤ m ∧ m ≤ t ∧
        ω.HasOpenPath intLineGraph rate s u₁ m w ∧
        ω.HasOpenPath intLineGraph rate s u₂ m w ∧
        ω.HasOpenPath intLineGraph rate m w t v₁ ∧
        ω.HasOpenPath intLineGraph rate m w t v₂ := by
  intro N
  induction N with
  | zero =>
    intro n₁ n₂ s t u₁ u₂ v₁ v₂ hsum h₁ h₂ hu hv
    have hn₁ : n₁ = 0 := by omega
    have hn₂ : n₂ = 0 := by omega
    subst hn₁; subst hn₂
    cases h₁ with
    | residence hst₁ hfree₁ =>
      cases h₂ with
      | residence _ hfree₂ =>
        have heq : u₁ = u₂ := le_antisymm hu hv
        subst heq
        exact ⟨s, u₁, le_rfl, hst₁,
          .residence le_rfl (isRecoveryFree_subinterval hfree₁ le_rfl hst₁),
          .residence le_rfl (isRecoveryFree_subinterval hfree₂ le_rfl hst₁),
          .residence hst₁ hfree₁, .residence hst₁ hfree₂⟩
  | succ N ih =>
    intro n₁ n₂ s t u₁ u₂ v₁ v₂ hsum h₁ h₂ hu hv
    have hp₁ := h₁.toHasOpenPath
    have hp₂ := h₂.toHasOpenPath
    rcases lt_or_eq_of_le hu with hu_lt | rfl
    · rcases lt_or_eq_of_le hv with hv_lt | rfl
      · cases h₁ with
        | residence hst₁ hfree₁ =>
          cases h₂ with
          | residence _ _ => omega
          | @arrowStep n₂' _ m₂ _ _ w₂ _ hsm₂ hmt₂ hfree₂ harr₂ hrest₂ =>
            have hadj : w₂ = u₂ + 1 ∨ w₂ = u₂ - 1 :=
              (intLineGraph_adj_iff_eq_add_or_sub u₂ w₂).mp harr₂.1
            have huw : u₁ ≤ w₂ := by omega
            have h1_sub : HasOpenPathN ω intLineGraph rate 0 m₂ u₁ t u₁ :=
              .residence hmt₂ (isRecoveryFree_subinterval hfree₁ hsm₂ le_rfl)
            obtain ⟨m, w, hm₂m, hmt, h1m, h2m, hm1, hm2⟩ :=
              ih (by omega) h1_sub hrest₂ huw hv
            exact ⟨m, w, hsm₂.trans hm₂m, hmt,
              (HarrisEnv.HasOpenPath.residence hsm₂
                (isRecoveryFree_subinterval hfree₁ le_rfl hmt₂)).trans h1m,
              .arrowStep hsm₂ hm₂m hfree₂ harr₂ h2m, hm1, hm2⟩
        | @arrowStep n₁' _ m₁ _ _ w₁ _ hsm₁ hmt₁ hfree₁ harr₁ hrest₁ =>
          cases h₂ with
          | residence hst₂ hfree₂ =>
            have hadj : w₁ = u₁ + 1 ∨ w₁ = u₁ - 1 :=
              (intLineGraph_adj_iff_eq_add_or_sub u₁ w₁).mp harr₁.1
            have hwu : w₁ ≤ u₂ := by omega
            have h2_sub : HasOpenPathN ω intLineGraph rate 0 m₁ u₂ t u₂ :=
              .residence hmt₁ (isRecoveryFree_subinterval hfree₂ hsm₁ le_rfl)
            obtain ⟨m, w, hm₁m, hmt, h1m, h2m, hm1, hm2⟩ :=
              ih (by omega) hrest₁ h2_sub hwu hv
            exact ⟨m, w, hsm₁.trans hm₁m, hmt,
              .arrowStep hsm₁ hm₁m hfree₁ harr₁ h1m,
              (HarrisEnv.HasOpenPath.residence hsm₁
                (isRecoveryFree_subinterval hfree₂ le_rfl hmt₁)).trans h2m,
              hm1, hm2⟩
          | @arrowStep n₂' _ m₂ _ _ w₂ _ hsm₂ hmt₂ hfree₂ harr₂ hrest₂ =>
            rcases le_total m₁ m₂ with hm12 | hm21
            · have hadj : w₁ = u₁ + 1 ∨ w₁ = u₁ - 1 :=
                (intLineGraph_adj_iff_eq_add_or_sub u₁ w₁).mp harr₁.1
              have hwu : w₁ ≤ u₂ := by omega
              have h2_sub : HasOpenPathN ω intLineGraph rate (n₂' + 1) m₁ u₂ t v₂ :=
                .arrowStep hm12 hmt₂ (isRecoveryFree_subinterval hfree₂ hsm₁ le_rfl) harr₂ hrest₂
              obtain ⟨m, w, hm₁m, hmt, h1m, h2m, hm1, hm2⟩ :=
                ih (by omega) hrest₁ h2_sub hwu hv
              exact ⟨m, w, hsm₁.trans hm₁m, hmt,
                .arrowStep hsm₁ hm₁m hfree₁ harr₁ h1m,
                (HarrisEnv.HasOpenPath.residence hsm₁
                  (isRecoveryFree_subinterval hfree₂ le_rfl hm12)).trans h2m,
                hm1, hm2⟩
            · have hadj : w₂ = u₂ + 1 ∨ w₂ = u₂ - 1 :=
                (intLineGraph_adj_iff_eq_add_or_sub u₂ w₂).mp harr₂.1
              have huw : u₁ ≤ w₂ := by omega
              have h1_sub : HasOpenPathN ω intLineGraph rate (n₁' + 1) m₂ u₁ t v₁ :=
                .arrowStep hm21 hmt₁ (isRecoveryFree_subinterval hfree₁ hsm₂ le_rfl) harr₁ hrest₁
              obtain ⟨m, w, hm₂m, hmt, h1m, h2m, hm1, hm2⟩ :=
                ih (by omega) h1_sub hrest₂ huw hv
              exact ⟨m, w, hsm₂.trans hm₂m, hmt,
                (HarrisEnv.HasOpenPath.residence hsm₂
                  (isRecoveryFree_subinterval hfree₁ le_rfl hm21)).trans h1m,
                .arrowStep hsm₂ hm₂m hfree₂ harr₂ h2m, hm1, hm2⟩
      · exact ⟨t, v₂, hp₁.le, le_rfl, hp₁, hp₂,
          .residence le_rfl (isRecoveryFree_self_of_hasOpenPath_right hp₁),
          .residence le_rfl (isRecoveryFree_self_of_hasOpenPath_right hp₂)⟩
    · exact ⟨s, u₁, le_rfl, hp₁.le,
        .residence le_rfl (isRecoveryFree_self_of_hasOpenPath_left hp₁),
        .residence le_rfl (isRecoveryFree_self_of_hasOpenPath_left hp₂), hp₁, hp₂⟩

/-- One-dimensional crossing lemma: if `(s, u₁) ⇝ (t, v₁)` and `(s, u₂) ⇝ (t, v₂)` with
`u₁ ≤ u₂` and `v₂ ≤ v₁`, then the two open paths meet at some `(m, w)` with `m ∈ [s, t]`. -/
theorem exists_cross_of_hasOpenPath_intLine {ω : HarrisEnv ℤ} {rate s t : ℝ} {u₁ u₂ v₁ v₂ : ℤ}
    (h₁ : ω.HasOpenPath intLineGraph rate s u₁ t v₁)
    (h₂ : ω.HasOpenPath intLineGraph rate s u₂ t v₂) (hu : u₁ ≤ u₂) (hv : v₂ ≤ v₁) :
    ∃ m w, s ≤ m ∧ m ≤ t ∧
      ω.HasOpenPath intLineGraph rate s u₁ m w ∧
      ω.HasOpenPath intLineGraph rate s u₂ m w ∧
      ω.HasOpenPath intLineGraph rate m w t v₁ ∧
      ω.HasOpenPath intLineGraph rate m w t v₂ := by
  obtain ⟨n₁, hn₁⟩ := hasOpenPath_iff_exists_hasOpenPathN.mp h₁
  obtain ⟨n₂, hn₂⟩ := hasOpenPath_iff_exists_hasOpenPathN.mp h₂
  exact exists_cross_of_hasOpenPathN_intLine (n₁ + n₂) le_rfl hn₁ hn₂ hu hv

/-- Crossing paths exchange endpoints: `(s, u₁) ⇝ (t, v₂)` and `(s, u₂) ⇝ (t, v₁)`. -/
theorem hasOpenPath_cross_left_right {ω : HarrisEnv ℤ} {rate s t : ℝ} {u₁ u₂ v₁ v₂ : ℤ}
    (h₁ : ω.HasOpenPath intLineGraph rate s u₁ t v₁)
    (h₂ : ω.HasOpenPath intLineGraph rate s u₂ t v₂) (hu : u₁ ≤ u₂) (hv : v₂ ≤ v₁) :
    ω.HasOpenPath intLineGraph rate s u₁ t v₂ ∧ ω.HasOpenPath intLineGraph rate s u₂ t v₁ := by
  obtain ⟨_, _, _, _, h1m, h2m, hm1, hm2⟩ := exists_cross_of_hasOpenPath_intLine h₁ h₂ hu hv
  exact ⟨h1m.trans hm2, h2m.trans hm1⟩

/-- If `(s, u) ⇝ (t, v)` and `(s, x) ⇝ (t, y)` with `u ≤ x` and `y ≤ v`, then `(s, x) ⇝ (t, v)`. -/
theorem hasOpenPath_of_le_rightmost {ω : HarrisEnv ℤ} {rate s t : ℝ} {u v x y : ℤ}
    (h₁ : ω.HasOpenPath intLineGraph rate s u t v)
    (h₂ : ω.HasOpenPath intLineGraph rate s x t y) (hux : u ≤ x) (hyv : y ≤ v) :
    ω.HasOpenPath intLineGraph rate s x t v :=
  (hasOpenPath_cross_left_right h₁ h₂ hux hyv).2

/-- Absence of active right-pointing arrows `(y, y + 1)` on `[s, t]` blocks all open paths from
crossing strictly past `y`. -/
theorem hasOpenPath_le_of_no_right_arrow {ω : HarrisEnv ℤ} {rate s t : ℝ} {y u v : ℤ}
    (hno : ∀ τ ∈ Set.Icc s t, ¬ ω.HasActiveArrow intLineGraph rate y (y + 1) τ)
    (hpath : ω.HasOpenPath intLineGraph rate s u t v) (hu : u ≤ y) : v ≤ y := by
  induction hpath with
  | residence _ _ => exact hu
  | @arrowStep a m b x w z ham hmb _ harr _ ih =>
    have hadj : w = x + 1 ∨ w = x - 1 := (intLineGraph_adj_iff_eq_add_or_sub x w).mp harr.1
    have hwy : w ≤ y := by
      by_cases hxy : x = y
      · subst hxy
        rcases hadj with rfl | rfl
        · exact False.elim (hno m ⟨ham, hmb⟩ harr)
        · omega
      · omega
    exact ih (fun τ hτ ↦ hno τ ⟨ham.trans hτ.1, hτ.2⟩) hwy

/-- Absence of active left-pointing arrows `(y, y - 1)` on `[s, t]` blocks all open paths from
crossing strictly below `y`. -/
theorem hasOpenPath_ge_of_no_left_arrow {ω : HarrisEnv ℤ} {rate s t : ℝ} {y u v : ℤ}
    (hno : ∀ τ ∈ Set.Icc s t, ¬ ω.HasActiveArrow intLineGraph rate y (y - 1) τ)
    (hpath : ω.HasOpenPath intLineGraph rate s u t v) (hu : y ≤ u) : y ≤ v := by
  induction hpath with
  | residence _ _ => exact hu
  | @arrowStep a m b x w z ham hmb _ harr _ ih =>
    have hadj : w = x + 1 ∨ w = x - 1 := (intLineGraph_adj_iff_eq_add_or_sub x w).mp harr.1
    have hyw : y ≤ w := by
      by_cases hxy : x = y
      · subst hxy
        rcases hadj with rfl | rfl
        · omega
        · exact False.elim (hno m ⟨ham, hmb⟩ harr)
      · omega
    exact ih (fun τ hτ ↦ hno τ ⟨ham.trans hτ.1, hτ.2⟩) hyw

end OneDimPlanarity

/-! ### Exact geometric right-arrow barrier and iterated exponential bound -/

noncomputable section GeometricBarrier

/-- Indicator predicate that the directed edge `(y, y + 1)` carries at least one rate-`rate`
transmission arrow in `(s, t]`. -/
def hasRightArrowIn (rate s t : ℝ) (y : ℤ) (ω : ContactGraphicalSample ℤ) : Prop :=
  ∃ n : ℕ, streamArrival rate n (ω (.inr (y, y + 1))) ∈ Set.Ioc s t

theorem hasRightArrowIn_iff (rate s t : ℝ) (y : ℤ) (ω : ContactGraphicalSample ℤ) :
    hasRightArrowIn rate s t y ω ↔
      ∃ n : ℕ, streamArrival rate n (ω (.inr (y, y + 1))) ∈ Set.Ioc s t := Iff.rfl

theorem measurableSet_hasRightArrowIn (rate s t : ℝ) (y : ℤ) :
    MeasurableSet {ω | hasRightArrowIn rate s t y ω} := by
  have heq : {ω | hasRightArrowIn rate s t y ω} =
      ⋃ n : ℕ, (fun ω : ContactGraphicalSample ℤ ↦
        streamArrival rate n (ω (.inr (y, y + 1)))) ⁻¹' Set.Ioc s t := by
    ext ω; simp [hasRightArrowIn_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦
    ((measurable_streamArrival rate n).comp (measurable_pi_apply (Sum.inr (y, y + 1))))
      measurableSet_Ioc

/-- Distance from `x` to the first site `x + k` (`k : ℕ`) lacking a right-pointing arrow in
`(s, t]`. -/
def dryRightDistIn (rate s t : ℝ) (x : ℤ) (ω : ContactGraphicalSample ℤ) : ℕ :=
  sInf {k : ℕ | ¬ hasRightArrowIn rate s t (x + (k : ℤ)) ω}

theorem dryRightDistIn_eq_of_mem {rate s t : ℝ} {x : ℤ} {ω : ContactGraphicalSample ℤ} {k : ℕ}
    (hprev : ∀ j < k, hasRightArrowIn rate s t (x + (j : ℤ)) ω)
    (hcur : ¬ hasRightArrowIn rate s t (x + (k : ℤ)) ω) :
    dryRightDistIn rate s t x ω = k := by
  apply le_antisymm
  · exact Nat.sInf_le hcur
  · by_contra hlt
    exact Nat.sInf_mem (s := {m : ℕ | ¬ hasRightArrowIn rate s t (x + (m : ℤ)) ω}) ⟨k, hcur⟩
      (hprev _ (not_le.mp hlt))

theorem dryRightDistIn_eq_iff_of_exists {rate s t : ℝ} {x : ℤ} {ω : ContactGraphicalSample ℤ}
    (hex : ∃ k : ℕ, ¬ hasRightArrowIn rate s t (x + (k : ℤ)) ω) (k : ℕ) :
    dryRightDistIn rate s t x ω = k ↔
      (∀ j < k, hasRightArrowIn rate s t (x + (j : ℤ)) ω) ∧
        ¬ hasRightArrowIn rate s t (x + (k : ℤ)) ω := by
  constructor
  · intro hk
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · by_contra hnot
      exact (Nat.sInf_le hnot).not_gt (hk ▸ hj)
    · rw [← hk]
      exact Nat.sInf_mem (s := {m : ℕ | ¬ hasRightArrowIn rate s t (x + (m : ℤ)) ω}) hex
  · rintro ⟨hprev, hcur⟩
    exact dryRightDistIn_eq_of_mem hprev hcur

theorem measurable_dryRightDistIn (rate s t : ℝ) (x : ℤ) :
    Measurable (dryRightDistIn rate s t x) := by
  refine measurable_to_countable' fun k ↦ ?_
  cases k with
  | zero =>
    have hset : dryRightDistIn rate s t x ⁻¹' {0} =
        {ω | ¬ hasRightArrowIn rate s t x ω} ∪
          ⋂ j : ℕ, {ω | hasRightArrowIn rate s t (x + (j : ℤ)) ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iInter,
        Set.mem_ofPred_eq, dryRightDistIn, Nat.sInf_eq_zero, Set.eq_empty_iff_forall_notMem]
      simp [not_not]
    rw [hset]
    exact (measurableSet_hasRightArrowIn rate s t x).compl.union
      (MeasurableSet.iInter fun j ↦ measurableSet_hasRightArrowIn rate s t (x + (j : ℤ)))
  | succ k =>
    have hset : dryRightDistIn rate s t x ⁻¹' {k + 1} =
        (⋂ j ∈ (Finset.range (k + 1) : Set ℕ), {ω | hasRightArrowIn rate s t (x + (j : ℤ)) ω}) ∩
          {ω | ¬ hasRightArrowIn rate s t (x + ((k + 1 : ℕ) : ℤ)) ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_coe, Finset.mem_range, Set.mem_ofPred_eq]
      constructor
      · intro hk
        have hex : ∃ m : ℕ, ¬ hasRightArrowIn rate s t (x + (m : ℤ)) ω := by
          by_contra hall
          push Not at hall
          have hemp : {m : ℕ | ¬ hasRightArrowIn rate s t (x + (m : ℤ)) ω} = ∅ := by
            ext m; simp [hall m]
          have h0 : dryRightDistIn rate s t x ω = 0 := by simp [dryRightDistIn, hemp]
          omega
        exact (dryRightDistIn_eq_iff_of_exists hex (k + 1)).mp hk
      · rintro ⟨hprev, hcur⟩
        exact dryRightDistIn_eq_of_mem hprev hcur
    rw [hset]
    exact (MeasurableSet.biInter (Finset.range (k + 1)).countable_toSet fun j _ ↦
        measurableSet_hasRightArrowIn rate s t (x + (j : ℤ))).inter
      (measurableSet_hasRightArrowIn rate s t (x + ((k + 1 : ℕ) : ℤ))).compl

theorem measurable_dryRightDistIn_uncurry (rate s t : ℝ) :
    Measurable fun p : ℤ × ContactGraphicalSample ℤ ↦ dryRightDistIn rate s t p.1 p.2 := by
  intro A hA
  have hpre : (fun p : ℤ × ContactGraphicalSample ℤ ↦ dryRightDistIn rate s t p.1 p.2) ⁻¹' A =
      ⋃ z : ℤ, ({z} : Set ℤ) ×ˢ (dryRightDistIn rate s t z ⁻¹' A) := by
    ext ⟨z, ω⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun z ↦
    (measurableSet_singleton z).prod (measurable_dryRightDistIn rate s t z hA)

theorem measurable_dryRightDistIn_comp {α : Type*} [MeasurableSpace α]
    (rate s t : ℝ) {f : α → ℤ} {g : α → ContactGraphicalSample ℤ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ dryRightDistIn rate s t (f a) (g a) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : (fun a ↦ dryRightDistIn rate s t (f a) (g a)) ⁻¹' {k} =
      ⋃ z : ℤ, (f ⁻¹' {z}) ∩ (g ⁻¹' (dryRightDistIn rate s t z ⁻¹' {k})) := by
    ext a; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun z ↦
    (hf (measurableSet_singleton z)).inter
      (hg (measurable_dryRightDistIn rate s t z (measurableSet_singleton k)))

private def streamHasArrowIn (rate T : ℝ) : Set (ℕ → ℝ) :=
  {w | ∃ n : ℕ, streamArrival rate n w ∈ Set.Ioc 0 T}

private theorem measurableSet_streamHasArrowIn (rate T : ℝ) :
    MeasurableSet (streamHasArrowIn rate T) := by
  have heq : streamHasArrowIn rate T =
      ⋃ n : ℕ, (streamArrival rate n) ⁻¹' Set.Ioc 0 T := by
    ext w; simp [streamHasArrowIn]
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (measurable_streamArrival rate n) measurableSet_Ioc

private theorem poissonStreamMeasure_compl_streamHasArrowIn {rate T : ℝ}
    (hrate : 0 < rate) (hT : 0 ≤ T) :
    poissonStreamMeasure (streamHasArrowIn rate T)ᶜ = ENNReal.ofReal (Real.exp (-rate * T)) := by
  have hae : (streamHasArrowIn rate T)ᶜ =ᵐ[poissonStreamMeasure]
      {w : ℕ → ℝ | rate * T < max (w 0) 0} := by
    filter_upwards [ae_pos_poissonStreamMeasure] with w hw
    change (¬ ∃ n : ℕ, streamArrival rate n w ∈ Set.Ioc 0 T) ↔ rate * T < max (w 0) 0
    have hpos : ∀ n : ℕ, 0 < streamArrival rate n w := fun n ↦ by
      rw [streamArrival_def, ite_eq_left hrate]
      have h0 : 0 < streamPartialSum 1 w := by
        rw [streamPartialSum_succ, streamPartialSum_zero, zero_add, max_eq_left (hw 0).le]
        exact hw 0
      exact div_pos (h0.trans_le (monotone_streamPartialSum w (Nat.succ_le_succ (Nat.zero_le n))))
        hrate
    have h0_eq : streamArrival rate 0 w = max (w 0) 0 / rate := by
      rw [streamArrival_def, ite_eq_left hrate, streamPartialSum_succ, streamPartialSum_zero,
        zero_add]
    constructor
    · intro hno
      have hnot : ¬ streamArrival rate 0 w ≤ T := fun hle ↦ hno ⟨0, hpos 0, hle⟩
      have hlt : T < max (w 0) 0 / rate := by rwa [← h0_eq, ← not_le]
      have := (lt_div_iff₀ hrate).mp hlt
      linarith
    · rintro hgt ⟨n, _, hle⟩
      have h0_le : streamArrival rate 0 w ≤ streamArrival rate n w :=
        monotone_streamArrival rate w (Nat.zero_le n)
      have hlt : T < max (w 0) 0 / rate := (lt_div_iff₀ hrate).mpr (by linarith)
      linarith [h0_eq ▸ h0_le]
  rw [measure_congr hae]
  have hreal := poissonStreamMeasure_real_noMark hrate hT
  rw [measureReal_def] at hreal
  rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem poissonStreamMeasure_streamHasArrowIn {rate T : ℝ}
    (hrate : 0 < rate) (hT : 0 ≤ T) :
    poissonStreamMeasure (streamHasArrowIn rate T) =
      ENNReal.ofReal (1 - Real.exp (-rate * T)) := by
  have hcompl := poissonStreamMeasure_compl_streamHasArrowIn hrate hT
  have hmeas := measurableSet_streamHasArrowIn rate T
  rw [prob_compl_eq_one_sub hmeas] at hcompl
  have h1 : poissonStreamMeasure (streamHasArrowIn rate T) =
      1 - ENNReal.ofReal (Real.exp (-rate * T)) := by
    rw [← hcompl, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  rw [h1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]

private def rightEdgeEmb (x : ℤ) : ℕ ↪ ContactStreamIndex ℤ where
  toFun j := .inr (x + (j : ℤ), x + (j : ℤ) + 1)
  inj' j₁ j₂ h := by
    have h' : x + (j₁ : ℤ) = x + (j₂ : ℤ) := by
      injection h with hpair
      exact congrArg Prod.fst hpair
    omega

private theorem measure_forall_lt_hasRightArrowIn {rate T : ℝ} (hrate : 0 < rate) (hT : 0 ≤ T)
    (x : ℤ) (k : ℕ) :
    contactGraphicalMeasure ℤ {ω | ∀ j < k, hasRightArrowIn rate 0 T (x + (j : ℤ)) ω} =
      ENNReal.ofReal ((1 - Real.exp (-rate * T)) ^ k) := by
  let s : Finset (ContactStreamIndex ℤ) := (Finset.range k).map (rightEdgeEmb x)
  have hset : {ω : ContactGraphicalSample ℤ | ∀ j < k, hasRightArrowIn rate 0 T (x + (j : ℤ)) ω} =
      (s : Set (ContactStreamIndex ℤ)).pi fun _ ↦ streamHasArrowIn rate T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_map, Finset.mem_range,
      s, rightEdgeEmb]
    constructor
    · rintro h _ ⟨j, hj, rfl⟩
      exact h j hj
    · intro h j hj
      exact h _ ⟨j, hj, rfl⟩
  rw [hset, contactGraphicalMeasure_def,
    Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_streamHasArrowIn rate T,
    Finset.prod_const, Finset.card_map, Finset.card_range,
    poissonStreamMeasure_streamHasArrowIn hrate hT,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]

theorem ae_exists_not_hasRightArrowIn {rate T : ℝ} (hrate : 0 < rate) (hT : 0 ≤ T) (x : ℤ) :
    ∀ᵐ ω ∂contactGraphicalMeasure ℤ, ∃ k : ℕ, ¬ hasRightArrowIn rate 0 T (x + (k : ℤ)) ω := by
  rw [ae_iff]
  have hsub : ∀ k : ℕ,
      {ω : ContactGraphicalSample ℤ | ¬ ∃ m : ℕ, ¬ hasRightArrowIn rate 0 T (x + (m : ℤ)) ω} ⊆
        {ω | ∀ j < k, hasRightArrowIn rate 0 T (x + (j : ℤ)) ω} := by
    intro k ω hω j _
    by_contra hnot
    exact hω ⟨j, hnot⟩
  have hle : ∀ k : ℕ,
      contactGraphicalMeasure ℤ
        {ω | ¬ ∃ m : ℕ, ¬ hasRightArrowIn rate 0 T (x + (m : ℤ)) ω} ≤
        ENNReal.ofReal ((1 - Real.exp (-rate * T)) ^ k) := fun k ↦
    (measure_mono (hsub k)).trans_eq (measure_forall_lt_hasRightArrowIn hrate hT x k)
  have hq0 : 0 ≤ 1 - Real.exp (-rate * T) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hq1 : 1 - Real.exp (-rate * T) < 1 := sub_lt_self 1 (Real.exp_pos _)
  have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 - Real.exp (-rate * T)) ^ k))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  exact le_antisymm (ge_of_tendsto' htend hle) bot_le

theorem measure_dryRightDistIn_eq {rate T : ℝ} (hrate : 0 < rate) (hT : 0 ≤ T) (x : ℤ) (k : ℕ) :
    contactGraphicalMeasure ℤ {ω | dryRightDistIn rate 0 T x ω = k} =
      ENNReal.ofReal ((1 - Real.exp (-rate * T)) ^ k * Real.exp (-rate * T)) := by
  have hae : {ω : ContactGraphicalSample ℤ | dryRightDistIn rate 0 T x ω = k}
      =ᵐ[contactGraphicalMeasure ℤ]
      {ω | (∀ j < k, hasRightArrowIn rate 0 T (x + (j : ℤ)) ω) ∧
        ¬ hasRightArrowIn rate 0 T (x + (k : ℤ)) ω} := by
    filter_upwards [ae_exists_not_hasRightArrowIn hrate hT x] with ω hex
    exact dryRightDistIn_eq_iff_of_exists hex k
  rw [measure_congr hae]
  let s : Finset (ContactStreamIndex ℤ) := (Finset.range (k + 1)).map (rightEdgeEmb x)
  let t : ContactStreamIndex ℤ → Set (ℕ → ℝ) := fun i ↦
    if i = rightEdgeEmb x k then (streamHasArrowIn rate T)ᶜ else streamHasArrowIn rate T
  have hmem_emb : ∀ (ω : ContactGraphicalSample ℤ) (j : ℕ),
      ω (rightEdgeEmb x j) ∈ streamHasArrowIn rate T ↔
        hasRightArrowIn rate 0 T (x + (j : ℤ)) ω := fun _ _ ↦ Iff.rfl
  have hset : {ω : ContactGraphicalSample ℤ |
        (∀ j < k, hasRightArrowIn rate 0 T (x + (j : ℤ)) ω) ∧
          ¬ hasRightArrowIn rate 0 T (x + (k : ℤ)) ω} =
      (s : Set (ContactStreamIndex ℤ)).pi t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_map, Finset.mem_range,
      s, t]
    constructor
    · rintro ⟨hprev, hcur⟩ _ ⟨j, hj, rfl⟩
      by_cases hjk : j = k
      · subst hjk
        rw [ite_eq_left rfl, Set.mem_compl_iff, hmem_emb]
        exact hcur
      · have hne : rightEdgeEmb x j ≠ rightEdgeEmb x k := fun h ↦ hjk ((rightEdgeEmb x).injective h)
        rw [ite_eq_right hne, hmem_emb]
        exact hprev j (by omega)
    · intro h
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · have h1 := h (rightEdgeEmb x j) ⟨j, by omega, rfl⟩
        have hne : rightEdgeEmb x j ≠ rightEdgeEmb x k :=
          fun heq ↦ (ne_of_lt hj) ((rightEdgeEmb x).injective heq)
        rw [ite_eq_right hne, hmem_emb] at h1
        exact h1
      · have h1 := h (rightEdgeEmb x k) ⟨k, Nat.lt_succ_self k, rfl⟩
        rw [ite_eq_left rfl, Set.mem_compl_iff, hmem_emb] at h1
        exact h1
  have ht_meas : ∀ i ∈ s, MeasurableSet (t i) := fun i _ ↦ by
    dsimp [t]
    split_ifs
    · exact (measurableSet_streamHasArrowIn rate T).compl
    · exact measurableSet_streamHasArrowIn rate T
  rw [hset, contactGraphicalMeasure_def, Measure.infinitePi_pi _ ht_meas,
    Finset.prod_map, Finset.prod_range_succ]
  have hprod_lt : ∏ j ∈ Finset.range k, poissonStreamMeasure (t (rightEdgeEmb x j)) =
      (ENNReal.ofReal (1 - Real.exp (-rate * T))) ^ k := by
    calc ∏ j ∈ Finset.range k, poissonStreamMeasure (t (rightEdgeEmb x j))
        = ∏ _j ∈ Finset.range k, ENNReal.ofReal (1 - Real.exp (-rate * T)) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : rightEdgeEmb x j ≠ rightEdgeEmb x k :=
            fun heq ↦ (ne_of_lt (Finset.mem_range.mp hj)) ((rightEdgeEmb x).injective heq)
          simp [t, hne, poissonStreamMeasure_streamHasArrowIn hrate hT]
      _ = (ENNReal.ofReal (1 - Real.exp (-rate * T))) ^ k := by
          rw [Finset.prod_const, Finset.card_range]
  have hlast : poissonStreamMeasure (t (rightEdgeEmb x k)) =
      ENNReal.ofReal (Real.exp (-rate * T)) := by
    simp [t, poissonStreamMeasure_compl_streamHasArrowIn hrate hT]
  rw [hprod_lt, hlast,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))),
    ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) k)]

/-- Explicit positive exponential tilt parameter `log (1 + exp (-rate * T) / 2)` for the geometric
barrier `dryRightDistIn`. -/
def barrierExpRate (rate T : ℝ) : ℝ := Real.log (1 + Real.exp (-rate * T) / 2)

theorem barrierExpRate_pos (rate T : ℝ) : 0 < barrierExpRate rate T :=
  Real.log_pos (by linarith [Real.exp_pos (-rate * T)])

theorem lintegral_exp_mul_dryRightDistIn_le {rate T : ℝ} (hrate : 0 < rate) (hT : 0 ≤ T) (x : ℤ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (barrierExpRate rate T * (dryRightDistIn rate 0 T x ω : ℝ)))
      ∂(contactGraphicalMeasure ℤ) ≤ 2 := by
  let θ := barrierExpRate rate T
  let p := Real.exp (-rate * T)
  let q := 1 - p
  have hp0 : 0 < p := Real.exp_pos _
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp1
  have hpart : ∀ ω : ContactGraphicalSample ℤ,
      ENNReal.ofReal (Real.exp (θ * (dryRightDistIn rate 0 T x ω : ℝ))) =
        ∑' k : ℕ, (dryRightDistIn rate 0 T x ⁻¹' {k}).indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp (θ * (k : ℝ)))) ω := fun ω ↦ by
    rw [tsum_eq_single (dryRightDistIn rate 0 T x ω)]
    · rw [Set.indicator_of_mem rfl]
    · intro k hk
      exact Set.indicator_of_notMem (by simpa [eq_comm] using hk) _
  rw [lintegral_congr hpart, lintegral_tsum fun k ↦ (measurable_const.indicator
    (measurable_dryRightDistIn rate 0 T x (measurableSet_singleton k))).aemeasurable]
  have hterm : ∀ k : ℕ,
      ∫⁻ ω, (dryRightDistIn rate 0 T x ⁻¹' {k}).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (θ * (k : ℝ)))) ω ∂(contactGraphicalMeasure ℤ) =
        ENNReal.ofReal p * (ENNReal.ofReal (Real.exp θ * q)) ^ k := fun k ↦ by
    rw [lintegral_indicator_const
        (measurable_dryRightDistIn rate 0 T x (measurableSet_singleton k)),
      show dryRightDistIn rate 0 T x ⁻¹' {k} = {ω' | dryRightDistIn rate 0 T x ω' = k} from rfl,
      measure_dryRightDistIn_eq hrate hT x k,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_pow (mul_nonneg (Real.exp_nonneg _) hq0),
      ← ENNReal.ofReal_mul hp0.le]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) θ]
    simp only [p, q, neg_mul]
    ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hexpθ : Real.exp θ = 1 + p / 2 := Real.exp_log (by linarith)
  have hr_le : Real.exp θ * q ≤ 1 - p / 2 := by
    rw [hexpθ]
    dsimp [q]
    nlinarith
  have hsub_le : ENNReal.ofReal (p / 2) ≤ 1 - ENNReal.ofReal (Real.exp θ * q) := by
    have h1 : 1 - ENNReal.ofReal (1 - p / 2) = ENNReal.ofReal (p / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
      congr 1; ring
    rw [← h1]
    exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal hr_le) 1
  have hinv_le : (1 - ENNReal.ofReal (Real.exp θ * q))⁻¹ ≤ (ENNReal.ofReal (p / 2))⁻¹ :=
    ENNReal.inv_le_inv.mpr hsub_le
  calc ENNReal.ofReal p * (1 - ENNReal.ofReal (Real.exp θ * q))⁻¹
      ≤ ENNReal.ofReal p * (ENNReal.ofReal (p / 2))⁻¹ := by gcongr
    _ = ENNReal.ofReal (p / (p / 2)) := by
        rw [div_eq_mul_inv p (p / 2), ENNReal.ofReal_mul hp0.le,
          ENNReal.ofReal_inv_of_pos (half_pos hp0)]
    _ = 2 := by
        have h2 : p / (p / 2) = 2 := by field_simp [hp0.ne']
        rw [h2, ENNReal.ofReal_ofNat]

theorem ae_hasOpenPath_le_add_dryRightDistIn {rate T : ℝ} (hrate : 0 < rate) (hT : 0 ≤ T) (x : ℤ) :
    ∀ᵐ ω ∂contactGraphicalMeasure ℤ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ u ≤ x, ∀ v : ℤ,
      (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 u t v →
        v ≤ x + (dryRightDistIn rate 0 T x ω : ℤ) := by
  filter_upwards [ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate le_rfl,
    ae_exists_not_hasRightArrowIn hrate hT x] with ω hno0 hex
  intro t ht u hu v hp
  have hcur : ¬ hasRightArrowIn rate 0 T (x + (dryRightDistIn rate 0 T x ω : ℤ)) ω :=
    Nat.sInf_mem (s := {k : ℕ | ¬ hasRightArrowIn rate 0 T (x + (k : ℤ)) ω}) hex
  refine hasOpenPath_le_of_no_right_arrow (y := x + (dryRightDistIn rate 0 T x ω : ℤ)) ?_ hp
    (by omega)
  intro τ hτ harr
  rw [hasActiveArrow_canonicalHarrisEnv_iff] at harr
  rcases harr with ⟨_, _, n, hn⟩
  rcases hτ.1.eq_or_lt with rfl | hpos
  · exact hno0.2 (x + (dryRightDistIn rate 0 T x ω : ℤ))
      (x + (dryRightDistIn rate 0 T x ω : ℤ) + 1)
      ⟨n, by dsimp only; rw [arrowArrival_def]; exact Prod.ext hn rfl⟩
  · exact hcur ⟨n, hn.symm ▸ hpos, hn.symm ▸ hτ.2.trans ht.2⟩

/-- Iterated integer-step rightmost barrier starting from `0` at time `0`. -/
def iterBarrierRight (rate : ℝ) : ℕ → ContactGraphicalSample ℤ → ℕ
  | 0, _ => 0
  | m + 1, ω =>
    iterBarrierRight rate m ω +
      dryRightDistIn rate (m : ℝ) ((m : ℝ) + 1) (iterBarrierRight rate m ω : ℤ) ω

@[simp] theorem iterBarrierRight_zero (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    iterBarrierRight rate 0 ω = 0 := rfl

@[simp] theorem iterBarrierRight_succ (rate : ℝ) (m : ℕ) (ω : ContactGraphicalSample ℤ) :
    iterBarrierRight rate (m + 1) ω =
      iterBarrierRight rate m ω +
        dryRightDistIn rate (m : ℝ) ((m : ℝ) + 1) (iterBarrierRight rate m ω : ℤ) ω := rfl

theorem monotone_iterBarrierRight (rate : ℝ) (ω : ContactGraphicalSample ℤ) :
    Monotone fun m ↦ iterBarrierRight rate m ω :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

theorem measurable_iterBarrierRight (rate : ℝ) (m : ℕ) :
    Measurable (iterBarrierRight rate m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hcast : Measurable (fun n : ℕ ↦ (n : ℤ)) := measurable_of_countable _
    have hstep : Measurable fun ω : ContactGraphicalSample ℤ ↦
        dryRightDistIn rate (m : ℝ) ((m : ℝ) + 1) (iterBarrierRight rate m ω : ℤ) ω :=
      measurable_dryRightDistIn_comp rate (m : ℝ) ((m : ℝ) + 1) (hcast.comp ih) measurable_id
    exact ih.add hstep

theorem iterBarrierRight_truncateSample_eq {rate : ℝ} (hrate : 0 < rate)
    {ω : ContactGraphicalSample ℤ} (hω : ω ∈ goodGraphicalSet ℤ) {j m : ℕ} (hjm : j ≤ m) :
    iterBarrierRight rate j (truncateSample rate (m : ℝ≥0) ω) = iterBarrierRight rate j ω := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjm' : j ≤ m := Nat.le_of_succ_le hjm
    simp only [iterBarrierRight_succ, ih hjm']
    congr 1
    have harr_iff : ∀ y : ℤ,
        hasRightArrowIn rate (j : ℝ) ((j : ℝ) + 1) y (truncateSample rate (m : ℝ≥0) ω) ↔
          hasRightArrowIn rate (j : ℝ) ((j : ℝ) + 1) y ω := fun y ↦ by
      simp only [hasRightArrowIn_iff, truncateSample_inr]
      constructor
      · rintro ⟨n, h1, h2⟩
        have hle : streamArrival rate n
            (truncateStream (Real.toNNReal rate * (m : ℝ≥0)) (ω (.inr (y, y + 1)))) ≤
            ((m : ℝ≥0) : ℝ) := by
          have hjm_real : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm
          exact h2.trans (by simpa using hjm_real)
        obtain ⟨k, hk⟩ := (mem_range_streamArrival_truncateStream_iff
          (hω (.inr (y, y + 1))).2 hrate (m : ℝ≥0) hle).mp ⟨n, rfl⟩
        exact ⟨k, hk.symm ▸ h1, hk.symm ▸ h2⟩
      · rintro ⟨n, h1, h2⟩
        have hle : streamArrival rate n (ω (.inr (y, y + 1))) ≤ ((m : ℝ≥0) : ℝ) := by
          have hjm_real : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm
          exact h2.trans (by simpa using hjm_real)
        obtain ⟨k, hk⟩ := (mem_range_streamArrival_truncateStream_iff
          (hω (.inr (y, y + 1))).2 hrate (m : ℝ≥0) hle).mpr ⟨n, rfl⟩
        exact ⟨k, hk.symm ▸ h1, hk.symm ▸ h2⟩
    simp only [dryRightDistIn, harr_iff]

theorem dryRightDistIn_step_eq_timeShiftSample {rate : ℝ} (hrate : 0 < rate)
    {ω : ContactGraphicalSample ℤ} (hω : ω ∈ goodGraphicalSet ℤ) (m : ℕ)
    (hno : ∀ u v : ℤ, ((m : ℝ), 0) ∉ (canonicalHarrisEnv rate ω).arrows u v) (z : ℤ) :
    dryRightDistIn rate (m : ℝ) ((m : ℝ) + 1) z ω =
      dryRightDistIn rate 0 1 z (timeShiftSample rate (m : ℝ≥0) ω) := by
  have harr_iff : ∀ y : ℤ,
      hasRightArrowIn rate (m : ℝ) ((m : ℝ) + 1) y ω ↔
        hasRightArrowIn rate 0 1 y (timeShiftSample rate (m : ℝ≥0) ω) := fun y ↦ by
    have hno_y : ∀ n : ℕ, streamArrival rate n (ω (.inr (y, y + 1))) ≠ ((m : ℝ≥0) : ℝ) :=
      fun n hn ↦ hno y (y + 1)
        ⟨n, by dsimp only; rw [arrowArrival_def]; exact Prod.ext (by simpa using hn) rfl⟩
    simp only [hasRightArrowIn_iff, timeShiftSample_inr]
    constructor
    · rintro ⟨n, h1, h2⟩
      have hτ : 0 ≤ streamArrival rate n (ω (.inr (y, y + 1))) - (m : ℝ) := by linarith
      obtain ⟨k, hk⟩ := (mem_range_streamArrival_shiftStream_iff (hω (.inr (y, y + 1))).2
        hrate (m : ℝ≥0) hno_y (τ := streamArrival rate n (ω (.inr (y, y + 1))) - (m : ℝ))
        hτ).mpr ⟨n, by simp⟩
      exact ⟨k, by linarith, by linarith⟩
    · rintro ⟨n, h1, h2⟩
      obtain ⟨k, hk⟩ := (mem_range_streamArrival_shiftStream_iff (hω (.inr (y, y + 1))).2
        hrate (m : ℝ≥0) hno_y (le_of_lt h1)).mp ⟨n, rfl⟩
      exact ⟨k, by simp at hk; linarith, by simp at hk; linarith⟩
  simp only [dryRightDistIn, harr_iff]

theorem lintegral_exp_mul_iterBarrierRight_le {rate : ℝ} (hrate : 0 < rate) (m : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (barrierExpRate rate 1 * (iterBarrierRight rate m ω : ℝ)))
      ∂(contactGraphicalMeasure ℤ) ≤ (2 : ℝ≥0∞) ^ m := by
  let P := contactGraphicalMeasure ℤ
  let θ := barrierExpRate rate 1
  have hnatR : Measurable (fun n : ℕ ↦ (n : ℝ)) := measurable_of_countable _
  have hnatZ : Measurable (fun n : ℕ ↦ (n : ℤ)) := measurable_of_countable _
  induction m with
  | zero =>
    simp
  | succ m ih =>
    let X := truncateSample (V := ℤ) rate (m : ℝ≥0)
    let Y := timeShiftSample (V := ℤ) rate (m : ℝ≥0)
    have hX : Measurable X := measurable_truncateSample rate (m : ℝ≥0)
    have hY : Measurable Y := measurable_timeShiftSample rate (m : ℝ≥0)
    have hind : IndepFun X Y P := indepFun_truncateSample_timeShiftSample rate (m : ℝ≥0)
    have hmpY : MeasurePreserving Y P P := measurePreserving_timeShiftSample rate (m : ℝ≥0)
    have hae_eq : (fun ω ↦ ENNReal.ofReal (Real.exp (θ * (iterBarrierRight rate (m + 1) ω : ℝ))))
        =ᵐ[P] fun ω ↦
          ENNReal.ofReal (Real.exp (θ * (iterBarrierRight rate m (X ω) : ℝ))) *
          ENNReal.ofReal (Real.exp (θ * (dryRightDistIn rate 0 1
            (iterBarrierRight rate m (X ω) : ℤ) (Y ω) : ℝ))) := by
      filter_upwards [ae_mem_goodGraphicalSet (V := ℤ),
        ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate (Nat.cast_nonneg m)] with ω hω hno
      have h1 : iterBarrierRight rate m (X ω) = iterBarrierRight rate m ω :=
        iterBarrierRight_truncateSample_eq hrate hω le_rfl
      have h2 : dryRightDistIn rate (m : ℝ) ((m : ℝ) + 1) (iterBarrierRight rate m ω : ℤ) ω =
          dryRightDistIn rate 0 1 (iterBarrierRight rate m (X ω) : ℤ) (Y ω) := by
        rw [h1]
        exact dryRightDistIn_step_eq_timeShiftSample hrate hω m hno.2 _
      rw [iterBarrierRight_succ, Nat.cast_add, h2, h1, mul_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
    let F : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (Real.exp (θ * (iterBarrierRight rate m p.1 : ℝ))) *
      ENNReal.ofReal (Real.exp (θ * (dryRightDistIn rate 0 1
        (iterBarrierRight rate m p.1 : ℤ) p.2 : ℝ)))
    have hF1 : Measurable fun ω₁ : ContactGraphicalSample ℤ ↦
        ENNReal.ofReal (Real.exp (θ * (iterBarrierRight rate m ω₁ : ℝ))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hnatR.comp (measurable_iterBarrierRight rate m))))
    have hF2 : Measurable fun p : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ ↦
        ENNReal.ofReal (Real.exp (θ * (dryRightDistIn rate 0 1
          (iterBarrierRight rate m p.1 : ℤ) p.2 : ℝ))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hnatR.comp
          (measurable_dryRightDistIn_comp rate 0 1
            (hnatZ.comp ((measurable_iterBarrierRight rate m).comp measurable_fst))
            measurable_snd))))
    have hF : Measurable F := (hF1.comp measurable_fst).mul hF2
    have hstep : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (iterBarrierRight rate (m + 1) ω : ℝ))) ∂P =
        ∫⁻ ω₁, ENNReal.ofReal (Real.exp (θ * (iterBarrierRight rate m ω₁ : ℝ))) *
          (∫⁻ ω₂, ENNReal.ofReal (Real.exp (θ * (dryRightDistIn rate 0 1
            (iterBarrierRight rate m ω₁ : ℤ) ω₂ : ℝ))) ∂P) ∂(P.map X) := by
      rw [lintegral_congr_ae hae_eq]
      change ∫⁻ ω, F (X ω, Y ω) ∂P = _
      rw [← lintegral_map hF (hX.prodMk hY),
        hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hmpY.map_eq,
        lintegral_prod _ hF.aemeasurable]
      refine lintegral_congr fun ω₁ ↦ ?_
      dsimp only [F]
      exact lintegral_const_mul _
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (hnatR.comp (measurable_dryRightDistIn rate 0 1 _)))))
    have hle1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (iterBarrierRight rate (m + 1) ω : ℝ))) ∂P ≤
        ∫⁻ ω₁, ENNReal.ofReal (Real.exp (θ * (iterBarrierRight rate m ω₁ : ℝ))) * 2 ∂(P.map X) := by
      rw [hstep]
      refine lintegral_mono fun ω₁ ↦ ?_
      have h2 := lintegral_exp_mul_dryRightDistIn_le hrate zero_le_one
        (iterBarrierRight rate m ω₁ : ℤ)
      gcongr
    have hae_X : (fun ω ↦ ENNReal.ofReal (Real.exp (θ * (iterBarrierRight rate m (X ω) : ℝ))))
        =ᵐ[P] fun ω ↦ ENNReal.ofReal (Real.exp (θ * (iterBarrierRight rate m ω : ℝ))) := by
      filter_upwards [ae_mem_goodGraphicalSet (V := ℤ)] with ω hω
      rw [iterBarrierRight_truncateSample_eq hrate hω le_rfl]
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (iterBarrierRight rate (m + 1) ω : ℝ))) ∂P
        ≤ ∫⁻ ω₁, ENNReal.ofReal (Real.exp (θ * (iterBarrierRight rate m ω₁ : ℝ))) * 2 ∂(P.map X) :=
          hle1
      _ = (∫⁻ ω₁, ENNReal.ofReal (Real.exp (θ * (iterBarrierRight rate m ω₁ : ℝ))) ∂(P.map X)) *
            2 := lintegral_mul_const _ hF1
      _ = (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (iterBarrierRight rate m (X ω) : ℝ))) ∂P) * 2 := by
          rw [lintegral_map hF1 hX]
      _ = (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (iterBarrierRight rate m ω : ℝ))) ∂P) * 2 := by
          rw [lintegral_congr_ae hae_X]
      _ ≤ (2 : ℝ≥0∞) ^ m * 2 := by gcongr
      _ = (2 : ℝ≥0∞) ^ (m + 1) := by rw [pow_succ]

theorem measureReal_iterBarrierRight_ge_le {rate : ℝ} (hrate : 0 < rate) (m k : ℕ) :
    (contactGraphicalMeasure ℤ).real {ω | k ≤ iterBarrierRight rate m ω} ≤
      (2 : ℝ) ^ m * Real.exp (-barrierExpRate rate 1 * (k : ℝ)) := by
  let P := contactGraphicalMeasure ℤ
  let θ := barrierExpRate rate 1
  have hθ : 0 < θ := barrierExpRate_pos rate 1
  have hnatR : Measurable (fun n : ℕ ↦ (n : ℝ)) := measurable_of_countable _
  let f : ContactGraphicalSample ℤ → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (Real.exp (θ * (iterBarrierRight rate m ω : ℝ)))
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hnatR.comp (measurable_iterBarrierRight rate m))))
  have hsub : {ω | k ≤ iterBarrierRight rate m ω} ⊆
      {ω | ENNReal.ofReal (Real.exp (θ * (k : ℝ))) ≤ f ω} := fun ω hω ↦ by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hω) hθ.le
  have hmarkov : ENNReal.ofReal (Real.exp (θ * (k : ℝ))) *
      P {ω | k ≤ iterBarrierRight rate m ω} ≤ (2 : ℝ≥0∞) ^ m := by
    calc ENNReal.ofReal (Real.exp (θ * (k : ℝ))) * P {ω | k ≤ iterBarrierRight rate m ω}
        ≤ ENNReal.ofReal (Real.exp (θ * (k : ℝ))) *
            P {ω | ENNReal.ofReal (Real.exp (θ * (k : ℝ))) ≤ f ω} := by
          have hm := measure_mono (μ := P) hsub
          gcongr
      _ ≤ ∫⁻ ω, f ω ∂P := mul_meas_ge_le_lintegral₀ hf.aemeasurable _
      _ ≤ (2 : ℝ≥0∞) ^ m := lintegral_exp_mul_iterBarrierRight_le hrate m
  have hreal := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_pow,
    ENNReal.toReal_ofNat] at hreal
  change P.real {ω | k ≤ iterBarrierRight rate m ω} ≤ (2 : ℝ) ^ m * Real.exp (-θ * (k : ℝ))
  rw [measureReal_def, neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith

theorem ae_hasOpenPath_le_iterBarrierRight {rate : ℝ} (hrate : 0 < rate) (m : ℕ) :
    ∀ᵐ ω ∂contactGraphicalMeasure ℤ, ∀ t ∈ Set.Icc (0 : ℝ) (m : ℝ), ∀ u ≤ (0 : ℤ), ∀ v : ℤ,
      (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 u t v →
        v ≤ (iterBarrierRight rate m ω : ℤ) := by
  have hno_all : ∀ᵐ ω ∂contactGraphicalMeasure ℤ,
      ∀ j ≤ m, (∀ x : ℤ, (j : ℝ) ∉ (canonicalHarrisEnv rate ω).recoveries x) ∧
        (∀ x y : ℤ, ((j : ℝ), 0) ∉ (canonicalHarrisEnv rate ω).arrows x y) := by
    rw [ae_all_iff]
    intro j
    by_cases hjm : j ≤ m
    · filter_upwards [ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate (Nat.cast_nonneg j)] with ω hω
      exact fun _ ↦ hω
    · exact ae_of_all _ fun _ hj ↦ False.elim (hjm hj)
  have hex_all : ∀ᵐ ω ∂contactGraphicalMeasure ℤ,
      ∀ j < m, ∃ k : ℕ, ¬ hasRightArrowIn rate (j : ℝ) ((j : ℝ) + 1)
        ((iterBarrierRight rate j ω : ℤ) + (k : ℤ)) ω := by
    rw [ae_all_iff]
    intro j
    by_cases hjm : j < m
    · have hae_shift : ∀ᵐ ω ∂contactGraphicalMeasure ℤ,
          ∀ z : ℤ, ∃ k : ℕ, ¬ hasRightArrowIn rate 0 1 (z + (k : ℤ))
            (timeShiftSample rate (j : ℝ≥0) ω) := by
        have hall_z : ∀ᵐ ω ∂contactGraphicalMeasure ℤ,
            ∀ z : ℤ, ∃ k : ℕ, ¬ hasRightArrowIn rate 0 1 (z + (k : ℤ)) ω :=
          ae_all_iff.mpr fun z ↦ ae_exists_not_hasRightArrowIn hrate zero_le_one z
        exact (measurePreserving_timeShiftSample (V := ℤ) rate (j : ℝ≥0)).quasiMeasurePreserving.ae
          hall_z
      filter_upwards [ae_mem_goodGraphicalSet (V := ℤ),
        ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate (Nat.cast_nonneg j),
        hae_shift] with ω hω hno hsh _
      obtain ⟨k, hk⟩ := hsh (iterBarrierRight rate j ω : ℤ)
      let y : ℤ := (iterBarrierRight rate j ω : ℤ) + (k : ℤ)
      refine ⟨k, fun h ↦ hk ?_⟩
      have hno_y : ∀ n : ℕ, streamArrival rate n (ω (.inr (y, y + 1))) ≠ ((j : ℝ≥0) : ℝ) :=
        fun n hn ↦ hno.2 y (y + 1)
          ⟨n, by dsimp only; rw [arrowArrival_def]; exact Prod.ext (by simpa using hn) rfl⟩
      rcases h with ⟨n, h1, h2⟩
      have hτ : 0 ≤ streamArrival rate n (ω (.inr (y, y + 1))) - (j : ℝ) := by linarith
      obtain ⟨n', hn'⟩ := (mem_range_streamArrival_shiftStream_iff
        (hω (.inr (y, y + 1))).2 hrate (j : ℝ≥0) hno_y
        (τ := streamArrival rate n (ω (.inr (y, y + 1))) - (j : ℝ)) hτ).mpr ⟨n, by simp⟩
      exact ⟨n', by rw [timeShiftSample_inr, hn']; linarith,
        by rw [timeShiftSample_inr, hn']; linarith⟩
    · exact ae_of_all _ fun _ hj ↦ False.elim (hjm hj)
  filter_upwards [hno_all, hex_all] with ω hno hex
  have hind : ∀ j ≤ m, ∀ t ∈ Set.Icc (0 : ℝ) (j : ℝ), ∀ u ≤ (0 : ℤ), ∀ v : ℤ,
      (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 u t v →
        v ≤ (iterBarrierRight rate j ω : ℤ) := by
    intro j
    induction j with
    | zero =>
      intro _ t ht u hu v hp
      have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      subst ht0
      refine hasOpenPath_le_of_no_right_arrow (y := 0) ?_ hp hu
      intro τ hτ harr
      have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      subst hτ0
      rw [hasActiveArrow_canonicalHarrisEnv_iff] at harr
      rcases harr with ⟨_, _, n, hn⟩
      exact (hno 0 (Nat.zero_le m)).2 0 1
        ⟨n, by dsimp only; rw [arrowArrival_def]; exact Prod.ext (by simpa using hn) rfl⟩
    | succ j ih =>
      intro hjm t ht u hu v hp
      rcases le_or_gt t (j : ℝ) with htle | hgt
      · exact (ih (Nat.le_of_succ_le hjm) t ⟨ht.1, htle⟩ u hu v hp).trans
          (Nat.cast_le.mpr (Nat.le_add_right _ _))
      · obtain ⟨w, h0w, hwt⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid
          (Nat.cast_nonneg j) hgt.le).mp hp
        have hw : w ≤ (iterBarrierRight rate j ω : ℤ) :=
          ih (Nat.le_of_succ_le hjm) (j : ℝ) ⟨Nat.cast_nonneg j, le_rfl⟩ u hu w h0w
        have hcur : ¬ hasRightArrowIn rate (j : ℝ) ((j : ℝ) + 1)
            (iterBarrierRight rate (j + 1) ω : ℤ) ω := by
          rw [iterBarrierRight_succ, Nat.cast_add]
          exact Nat.sInf_mem (s := {k : ℕ | ¬ hasRightArrowIn rate (j : ℝ) ((j : ℝ) + 1)
            ((iterBarrierRight rate j ω : ℤ) + (k : ℤ)) ω}) (hex j hjm)
        refine hasOpenPath_le_of_no_right_arrow
          (y := (iterBarrierRight rate (j + 1) ω : ℤ)) ?_ hwt
          (hw.trans (Nat.cast_le.mpr (Nat.le_add_right _ _)))
        intro τ hτ harr
        rw [hasActiveArrow_canonicalHarrisEnv_iff] at harr
        rcases harr with ⟨_, _, n, hn⟩
        rcases hτ.1.eq_or_lt with hτj | hpos
        · exact (hno j (Nat.le_of_succ_le hjm)).2 _ _
            ⟨n, by dsimp only; rw [arrowArrival_def]; exact Prod.ext (hn.trans hτj.symm) rfl⟩
        · have ht_le : t ≤ (j : ℝ) + 1 := by simpa [Nat.cast_succ] using ht.2
          exact hcur ⟨n, hn.symm ▸ hpos, hn.symm ▸ hτ.2.trans ht_le⟩
  exact hind m le_rfl

/-- Iterated integer-step leftmost barrier obtained by reflecting `iterBarrierRight`. -/
def iterBarrierLeft (rate : ℝ) (m : ℕ) (ω : ContactGraphicalSample ℤ) : ℕ :=
  iterBarrierRight rate m (comapGraphicalSample Neg.neg ω)

theorem measurable_iterBarrierLeft (rate : ℝ) (m : ℕ) :
    Measurable (iterBarrierLeft rate m) :=
  (measurable_iterBarrierRight rate m).comp (measurable_comapGraphicalSample Neg.neg)

theorem measureReal_iterBarrierLeft_ge_le {rate : ℝ} (hrate : 0 < rate) (m k : ℕ) :
    (contactGraphicalMeasure ℤ).real {ω | k ≤ iterBarrierLeft rate m ω} ≤
      (2 : ℝ) ^ m * Real.exp (-barrierExpRate rate 1 * (k : ℝ)) := by
  have hpre : {ω | k ≤ iterBarrierLeft rate m ω} =
      comapGraphicalSample (Neg.neg : ℤ → ℤ) ⁻¹' (iterBarrierRight rate m ⁻¹' Set.Ici k) := rfl
  rw [hpre, measurePreserving_comap_neg.measureReal_preimage
    (measurable_iterBarrierRight rate m (measurableSet_Ici (a := k))).nullMeasurableSet]
  exact measureReal_iterBarrierRight_ge_le hrate m k

theorem ae_neg_iterBarrierLeft_le_hasOpenPath {rate : ℝ} (hrate : 0 < rate) (m : ℕ) :
    ∀ᵐ ω ∂contactGraphicalMeasure ℤ, ∀ t ∈ Set.Icc (0 : ℝ) (m : ℝ), ∀ u ≥ (0 : ℤ), ∀ v : ℤ,
      (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 u t v →
        -(iterBarrierLeft rate m ω : ℤ) ≤ v := by
  have hae := measurePreserving_comap_neg.quasiMeasurePreserving.ae
    (ae_hasOpenPath_le_iterBarrierRight hrate m)
  filter_upwards [hae] with ω hω t ht u hu v hp
  have hp' : (canonicalHarrisEnv rate (comapGraphicalSample Neg.neg ω)).HasOpenPath
      intLineGraph rate 0 (-u) t (-v) := by
    rw [hasOpenPath_comap_neg_iff, neg_neg, neg_neg]
    exact hp
  have hle := hω t ht (-u) (by omega) (-v) hp'
  dsimp [iterBarrierLeft]
  omega

/-- Linear-speed exponential tail bound for rightward infection penetration on `[0, m]`. -/
theorem exists_linear_speed_right_bound {rate : ℝ} (hrate : 0 < rate) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ,
      (contactGraphicalMeasure ℤ).real {ω | C * m ≤ iterBarrierRight rate m ω} ≤
        Real.exp (-(m : ℝ)) ∧
      (contactGraphicalMeasure ℤ).real
        {ω | ∃ t ∈ Set.Icc (0 : ℝ) (m : ℝ), ∃ u ≤ (0 : ℤ), ∃ v ≥ ((C * m : ℕ) : ℤ),
          (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 u t v} ≤
        Real.exp (-(m : ℝ)) := by
  let θ := barrierExpRate rate 1
  have hθ : 0 < θ := barrierExpRate_pos rate 1
  let C : ℕ := Nat.ceil ((1 + Real.log 2) / θ) + 1
  refine ⟨C, Nat.le_add_left 1 _, fun m ↦ ?_⟩
  have hC : 1 + Real.log 2 ≤ θ * (C : ℝ) := by
    have h1 : (1 + Real.log 2) / θ ≤ (C : ℝ) := by
      exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have := (div_le_iff₀ hθ).mp h1
    linarith
  have hbar : (contactGraphicalMeasure ℤ).real {ω | C * m ≤ iterBarrierRight rate m ω} ≤
      Real.exp (-(m : ℝ)) := by
    refine (measureReal_iterBarrierRight_ge_le hrate m (C * m)).trans ?_
    have h2 : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    rw [h2, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨hbar, ?_⟩
  have hle_meas : contactGraphicalMeasure ℤ
      {ω | ∃ t ∈ Set.Icc (0 : ℝ) (m : ℝ), ∃ u ≤ (0 : ℤ), ∃ v ≥ ((C * m : ℕ) : ℤ),
        (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 u t v} ≤
      contactGraphicalMeasure ℤ {ω | C * m ≤ iterBarrierRight rate m ω} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_hasOpenPath_le_iterBarrierRight hrate m] with ω hω
    rintro ⟨t, ht, u, hu, v, hv, hp⟩
    have hv' := hω t ht u hu v hp
    exact Nat.cast_le.mp (hv.trans hv')
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hle_meas).trans hbar

/-- Linear-speed exponential tail bound for leftward infection penetration on `[0, m]`. -/
theorem exists_linear_speed_left_bound {rate : ℝ} (hrate : 0 < rate) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ,
      (contactGraphicalMeasure ℤ).real {ω | C * m ≤ iterBarrierLeft rate m ω} ≤
        Real.exp (-(m : ℝ)) ∧
      (contactGraphicalMeasure ℤ).real
        {ω | ∃ t ∈ Set.Icc (0 : ℝ) (m : ℝ), ∃ u ≥ (0 : ℤ), ∃ v ≤ -((C * m : ℕ) : ℤ),
          (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 u t v} ≤
        Real.exp (-(m : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_linear_speed_right_bound hrate
  refine ⟨C, hC, fun m ↦ ?_⟩
  have h1 : {ω | C * m ≤ iterBarrierLeft rate m ω} =
      comapGraphicalSample (Neg.neg : ℤ → ℤ) ⁻¹'
        (iterBarrierRight rate m ⁻¹' Set.Ici (C * m)) := rfl
  have hbar : (contactGraphicalMeasure ℤ).real {ω | C * m ≤ iterBarrierLeft rate m ω} ≤
      Real.exp (-(m : ℝ)) := by
    rw [h1, measurePreserving_comap_neg.measureReal_preimage
      (measurable_iterBarrierRight rate m (measurableSet_Ici (a := C * m))).nullMeasurableSet]
    exact (hbound m).1
  refine ⟨hbar, ?_⟩
  have hle_meas : contactGraphicalMeasure ℤ
      {ω | ∃ t ∈ Set.Icc (0 : ℝ) (m : ℝ), ∃ u ≥ (0 : ℤ), ∃ v ≤ -((C * m : ℕ) : ℤ),
        (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate 0 u t v} ≤
      contactGraphicalMeasure ℤ {ω | C * m ≤ iterBarrierLeft rate m ω} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_neg_iterBarrierLeft_le_hasOpenPath hrate m] with ω hω
    rintro ⟨t, ht, u, hu, v, hv, hp⟩
    have hv' := hω t ht u hu v hp
    omega
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hle_meas).trans hbar

end GeometricBarrier

end

end ProbabilityTheory
