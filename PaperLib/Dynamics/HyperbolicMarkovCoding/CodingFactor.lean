module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovRectangle
public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovShift
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

import Mathlib.Dynamics.TopologicalEntropy.Semiconj

/-!
# Bowen–Sinai Symbolic Coding, Residual Uniqueness, and Uniform Fiber Bounds

Single-symbol cylinder Markov partitions on two-sided topological Markov shifts and Bowen's
symbolic coding theorem for compact metric two-sided expansive homeomorphisms with a Smale bracket
scale pair `(ε, δ)` (`4 * ε ≤ c`) and a finite Markov partition `R : ι → Set M` of diameter `< δ`.

## Main declarations
- `Dynamics.markovZeroCylinder`, `Dynamics.isSmaleBracketScale_twoSidedMarkovShift_half`,
  `Dynamics.isMarkovPartition_markovZeroCylinder`,
  `Dynamics.markovTransitionRel_markovZeroCylinder`.
- `Dynamics.IsMarkovPartition.iterate_mem_interior_and_rectStableSlice`,
  `Dynamics.nonempty_iInter_iterate_interior_of_isMarkovWord`,
  `Dynamics.nonempty_iInter_interior_of_isMarkovWord`.
- `Dynamics.markovCodingCylinder`, `Dynamics.markovCodingMap`,
  `Dynamics.existsUnique_mem_markovCodingCylinder`, `Dynamics.semiconj_markovCodingMap`,
  `Dynamics.continuous_markovCodingMap`,
  `Dynamics.existsUnique_markovCodingMap_eq_of_mem_markovResidualCore`,
  `Dynamics.bijOn_markovCodingMap_markovResidualCore`, `Dynamics.surjective_markovCodingMap`.
- `Dynamics.eq_on_Icc_of_markovCodingMap_eq`, `Dynamics.finite_fiber_markovCodingMap`,
  `Dynamics.card_fiber_markovCodingMap_le_sq`,
  `Dynamics.exists_isPeriodicPt_twoSidedMarkovShift_of_isPeriodicPt`,
  `Dynamics.coverEntropy_le_twoSidedMarkovShift`, `Dynamics.shiftWindowTwoCylinder`,
  `Dynamics.exists_nontrivial_bowen_markov_coding`.
-/

@[expose] public section

namespace Dynamics
open Filter Function Metric Set Topology
section HomeomorphHelpers
variable {X : Type*} [TopologicalSpace X]
private lemma symm_iterate_zpow_sub {f : X ≃ₜ X} {K j : ℕ} (hj : j ≤ K) (p : X) :
    (⇑f.symm)^[j] ((⇑f)^[K] p) = (⇑f)^[K - j] p := by
  rw [← homeomorph_zpow_natCast_eq_iterate, homeomorph_symm_zpow_apply,
    ← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_add_apply,
    ← homeomorph_zpow_natCast_eq_iterate]
  exact DFunLike.congr_fun (congrArg (f ^ ·) (by omega)) p
end HomeomorphHelpers
section MarkovZeroCylinderDefs
variable {A : Type*}
/-- The active time-zero single-symbol cylinder `{ω ∈ Σ_T | ω 0 = a}` in `TwoSidedMarkovSpace T`. -/
def markovZeroCylinder (T : A → A → Prop) (a : A) : Set (TwoSidedMarkovSpace T) := {ω | ω.1 0 = a}

lemma markovZeroCylinder_def (T : A → A → Prop) (a : A) :
    markovZeroCylinder T a = {ω | ω.1 0 = a} := rfl

@[simp, grind =] lemma mem_markovZeroCylinder_iff {T : A → A → Prop} {a : A}
    {ω : TwoSidedMarkovSpace T} : ω ∈ markovZeroCylinder T a ↔ ω.1 0 = a := Iff.rfl

/-- `markovZeroCylinder T a` coincides with the length-`1` word cylinder anchored at `0`. -/
theorem markovZeroCylinder_eq_markovWordCylinder (T : A → A → Prop) (a : A) :
    markovZeroCylinder T a = markovWordCylinder T 0 (fun _ : Fin 1 ↦ a) := by
  ext ω; simp [markovZeroCylinder_def, mem_markovWordCylinder_iff]

private def spliceMarkovZero {T : A → A → Prop} {ω ω' : TwoSidedMarkovSpace T}
    (h0 : ω.1 0 = ω'.1 0) : TwoSidedMarkovSpace T :=
  ⟨fun k : ℤ ↦ if 0 ≤ k then ω.1 k else ω'.1 k, by
    rw [mem_twoSidedMarkovSet_iff, isTwoSidedMarkovAdmissible_iff]; intro k
    by_cases hk0 : 0 ≤ k
    · rw [ite_eq_left hk0, ite_eq_left (by omega : 0 ≤ k + 1)]; exact twoSidedMarkovSpace_step ω k
    · by_cases hk1 : 0 ≤ k + 1
      · obtain rfl : k = -1 := by omega
        rw [ite_eq_right hk0, ite_eq_left hk1, show (-1 : ℤ) + 1 = 0 by omega, h0]
        exact twoSidedMarkovSpace_step ω' (-1)
      · rw [ite_eq_right hk0, ite_eq_right hk1]; exact twoSidedMarkovSpace_step ω' k⟩

private lemma coe_spliceMarkovZero_apply {T : A → A → Prop} {ω ω' : TwoSidedMarkovSpace T}
    (h0 : ω.1 0 = ω'.1 0) (k : ℤ) :
    (spliceMarkovZero h0 : ℤ → A) k = if 0 ≤ k then ω.1 k else ω'.1 k := rfl

/-- Under irreducibility over finite `A`, every `markovZeroCylinder T a` is nonempty. -/
theorem nonempty_markovZeroCylinder_of_isIrreducible [Finite A] {T : A → A → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (a : A) :
    (markovZeroCylinder T a).Nonempty := by
  let _ : TopologicalSpace A := ⊥
  rw [markovZeroCylinder_eq_markovWordCylinder,
    nonempty_markovWordCylinder_iff_of_isIrreducible hirr 0, isMarkovWord_iff]
  exact fun j ↦ Fin.elim0 j
end MarkovZeroCylinderDefs
section MarkovZeroCylinderPartition
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
/-- Over discrete `A`, every `markovZeroCylinder T a` is clopen in `TwoSidedMarkovSpace T`. -/
theorem isClopen_markovZeroCylinder (T : A → A → Prop) (a : A) :
    IsClopen (markovZeroCylinder T a) := by
  rw [markovZeroCylinder_eq_markovWordCylinder]; exact isClopen_markovWordCylinder T 0 _

/-- Over discrete `A`, `interior (markovZeroCylinder T a) = markovZeroCylinder T a`. -/
@[simp] theorem interior_markovZeroCylinder (T : A → A → Prop) (a : A) :
    interior (markovZeroCylinder T a) = markovZeroCylinder T a :=
  (isClopen_markovZeroCylinder T a).isOpen.interior_eq
attribute [local instance] twoSidedMarkovMetricSpace
private lemma dist_twoSidedMarkovSpace_le_half_iff {T : A → A → Prop}
    {ω ω' : TwoSidedMarkovSpace T} : dist ω ω' ≤ (1 / 2 : ℝ) ↔ ω.1 0 = ω'.1 0 := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  let φ : TwoSidedMarkovSpace T → (ℕ → A) := fun z m ↦ z.1 (intNatEquiv.symm m)
  rw [show dist ω ω' = dist (φ ω) (φ ω') from rfl, show (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ 1 by norm_num,
    ← PiNat.mem_cylinder_iff_dist_le, PiNat.mem_cylinder_iff]
  refine ⟨fun h ↦ by simpa only [φ, intNatEquiv_symm_zero] using h 0 zero_lt_one, fun h m hm ↦ ?_⟩
  obtain rfl : m = 0 := Nat.lt_one_iff.mp hm; simpa only [φ, intNatEquiv_symm_zero] using h

private lemma mem_inter_plaques_twoSidedMarkovShift_half_iff {T : A → A → Prop}
    {ω ω' η : TwoSidedMarkovSpace T} (h0 : ω.1 0 = ω'.1 0) :
    η ∈ localStableSet (twoSidedMarkovShift T) (1 / 2) ω ∩
        localUnstableSet (twoSidedMarkovShift T) (1 / 2) ω' ↔ η = spliceMarkovZero h0 := by
  simp only [mem_inter_iff, mem_localStableSet_iff, mem_localUnstableSet_iff,
    dist_twoSidedMarkovSpace_le_half_iff, twoSidedMarkovShift_zpow_coe_apply, zero_add]
  refine ⟨fun hη ↦ Subtype.ext (funext fun k ↦ ?_), fun hη ↦ ?_⟩
  · rw [coe_spliceMarkovZero_apply]
    cases k with
    | ofNat n => rw [Int.ofNat_eq_natCast, ite_eq_left (Nat.cast_nonneg n)]; exact (hη.1 n).symm
    | negSucc m =>
      rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ Int.negSucc m)]; exact (hη.2 (m + 1)).symm
  · subst hη; refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [coe_spliceMarkovZero_apply, ite_eq_left (Nat.cast_nonneg n)]
    · rw [coe_spliceMarkovZero_apply]
      cases n with
      | zero => simpa only [Nat.cast_zero, neg_zero, le_refl, ite_true] using h0.symm
      | succ m => rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ))]

private lemma localBracket_twoSidedMarkovShift_half_of_apply_zero_eq {T : A → A → Prop}
    {ω ω' : TwoSidedMarkovSpace T} (h0 : ω.1 0 = ω'.1 0) :
    localBracket (twoSidedMarkovShift T) (1 / 2) ω ω' = spliceMarkovZero h0 :=
  (eq_localBracket_of_inter_eq_singleton
    (Set.ext fun _ ↦ (mem_inter_plaques_twoSidedMarkovShift_half_iff h0).trans
      mem_singleton_iff.symm)).symm

/-- `(1 / 2, 1 / 2)` is a Smale bracket scale pair for `twoSidedMarkovShift T` over discrete `A`. -/
theorem isSmaleBracketScale_twoSidedMarkovShift_half (T : A → A → Prop) :
    IsSmaleBracketScale (twoSidedMarkovShift T) (1 / 2) (1 / 2) := by
  rw [isSmaleBracketScale_iff]
  refine ⟨by norm_num, le_rfl, fun ω ω' hωω' ↦ ?_, ?_⟩
  · have h0 := dist_twoSidedMarkovSpace_le_half_iff.mp hωω'.le
    exact ⟨spliceMarkovZero h0, (mem_inter_plaques_twoSidedMarkovShift_half_iff h0).mpr rfl,
      fun η hη ↦ (mem_inter_plaques_twoSidedMarkovShift_half_iff h0).mp hη⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hval : Continuous (fun p : ↥{p : TwoSidedMarkovSpace T × TwoSidedMarkovSpace T |
        dist p.1 p.2 < 1 / 2} ↦ (localBracket (twoSidedMarkovShift T) (1 / 2) p.1.1 p.1.2).1) := by
      have heq : (fun p : ↥{p : TwoSidedMarkovSpace T × TwoSidedMarkovSpace T |
          dist p.1 p.2 < 1 / 2} ↦
            (localBracket (twoSidedMarkovShift T) (1 / 2) p.1.1 p.1.2).1) =
          fun p k ↦ if 0 ≤ k then p.1.1.1 k else p.1.2.1 k := by
        funext p k
        rw [localBracket_twoSidedMarkovShift_half_of_apply_zero_eq
          (dist_twoSidedMarkovSpace_le_half_iff.mp p.2.le), coe_spliceMarkovZero_apply]
      rw [heq]; refine continuous_pi fun k ↦ ?_
      by_cases hk : 0 ≤ k <;> simp only [hk, ite_true, ite_false]
      · exact (continuous_apply k).comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_subtype_val))
      · exact (continuous_apply k).comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val))
    exact Continuous.subtype_mk hval _

/-- Whenever every `markovZeroCylinder T a` is nonempty, `markovZeroCylinder T` is a clopen Markov
partition for `twoSidedMarkovShift T` at scale `1 / 2`. -/
theorem isMarkovPartition_markovZeroCylinder {T : A → A → Prop}
    (hne : ∀ a : A, (markovZeroCylinder T a).Nonempty) :
    IsMarkovPartition (twoSidedMarkovShift T) (1 / 2) (markovZeroCylinder T) := by
  rw [isMarkovPartition_iff]
  refine ⟨by norm_num, fun a ↦ ⟨hne a, ?_⟩, ?_, ?_, fun a b ω hω ↦ ?_⟩
  · rw [isProperMarkovRectangle_iff, isMarkovRectangle_iff]
    refine ⟨(isClopen_markovZeroCylinder T a).isClosed, ?_, fun u v hu hv ↦ ?_⟩
    · rw [interior_markovZeroCylinder, (isClopen_markovZeroCylinder T a).isClosed.closure_eq]
    · have h0 : u.1 0 = v.1 0 := hu.trans hv.symm
      refine ⟨⟨spliceMarkovZero h0,
        (mem_inter_plaques_twoSidedMarkovShift_half_iff h0).mpr rfl⟩, ?_⟩
      rw [mem_markovZeroCylinder_iff, localBracket_twoSidedMarkovShift_half_of_apply_zero_eq h0,
        coe_spliceMarkovZero_apply, ite_eq_left (le_refl (0 : ℤ))]; exact hu
  · ext ω; exact ⟨fun _ ↦ mem_univ ω, fun _ ↦ mem_iUnion.mpr ⟨ω.1 0, rfl⟩⟩
  · intro a b hab; rw [Function.onFun, interior_markovZeroCylinder, interior_markovZeroCylinder]
    exact disjoint_left.mpr fun ω hωa hωb ↦ hab (hωa.symm.trans hωb)
  · rw [interior_markovZeroCylinder, mem_inter_iff, mem_preimage, interior_markovZeroCylinder,
      mem_markovZeroCylinder_iff, mem_markovZeroCylinder_iff, twoSidedMarkovShift_coe_apply,
      zero_add] at hω
    refine ⟨?_, ?_⟩
    · rintro _ ⟨η, hη, rfl⟩; rw [mem_rectStableSlice_iff] at hη ⊢; refine ⟨?_, ?_⟩
      · simp only [mem_localStableSet_iff, dist_twoSidedMarkovSpace_le_half_iff,
          twoSidedMarkovShift_zpow_coe_apply, twoSidedMarkovShift_coe_apply, zero_add] at hη ⊢
        exact fun n ↦ by
          simpa only [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega] using hη.1 (n + 1)
      · rw [mem_markovZeroCylinder_iff, twoSidedMarkovShift_coe_apply, zero_add]
        have h1 := hη.1 1
        simp only [dist_twoSidedMarkovSpace_le_half_iff, twoSidedMarkovShift_zpow_coe_apply,
          Nat.cast_one, zero_add] at h1
        exact h1.symm.trans hω.2
    · rintro _ ⟨η, hη, rfl⟩; rw [mem_rectUnstableSlice_iff] at hη ⊢; refine ⟨?_, ?_⟩
      · simp only [mem_localUnstableSet_iff, dist_twoSidedMarkovSpace_le_half_iff,
          twoSidedMarkovShift_zpow_coe_apply, twoSidedMarkovShift_coe_apply,
          twoSidedMarkovShift_symm_coe_apply, zero_add] at hη ⊢
        exact fun n ↦ by simpa only [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega,
          show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega] using hη.1 (n + 1)
      · rw [mem_markovZeroCylinder_iff, twoSidedMarkovShift_symm_coe_apply, zero_sub]
        have h1 := hη.1 1
        simp only [dist_twoSidedMarkovSpace_le_half_iff, twoSidedMarkovShift_zpow_coe_apply,
          twoSidedMarkovShift_coe_apply, Nat.cast_one, zero_add, neg_add_cancel] at h1
        exact h1.symm.trans hω.1

/-- Nonempty `markovZeroCylinder T a` cylinders recover transition relation `T`. -/
theorem markovTransitionRel_markovZeroCylinder {T : A → A → Prop}
    (hne : ∀ a, (markovZeroCylinder T a).Nonempty) :
    markovTransitionRel (twoSidedMarkovShift T) (markovZeroCylinder T) = T := by
  ext a b; rw [markovTransitionRel_iff, interior_markovZeroCylinder, interior_markovZeroCylinder]
  refine ⟨fun ⟨ω, hω0, hω1⟩ ↦ ?_, fun hab ↦ ?_⟩
  · rw [mem_markovZeroCylinder_iff] at hω0
    rw [mem_preimage, mem_markovZeroCylinder_iff, twoSidedMarkovShift_coe_apply, zero_add] at hω1
    have hstep := twoSidedMarkovSpace_step ω 0; rwa [zero_add, hω0, hω1] at hstep
  · obtain ⟨α, hα⟩ := hne a; obtain ⟨β, hβ⟩ := hne b
    rw [mem_markovZeroCylinder_iff] at hα hβ
    refine ⟨⟨fun k ↦ if k ≤ 0 then α.1 k else β.1 (k - 1), by
      rw [mem_twoSidedMarkovSet_iff, isTwoSidedMarkovAdmissible_iff]; intro k
      by_cases hk0 : k + 1 ≤ 0
      · rw [ite_eq_left (by omega), ite_eq_left hk0]; exact twoSidedMarkovSpace_step α k
      · by_cases hk1 : k ≤ 0
        · obtain rfl : k = 0 := by omega
          rw [ite_eq_left le_rfl, ite_eq_right hk0, zero_add, sub_self, hα, hβ]; exact hab
        · rw [ite_eq_right hk1, ite_eq_right hk0, show k + 1 - 1 = (k - 1) + 1 by omega]
          exact twoSidedMarkovSpace_step β (k - 1)⟩, by simp [hα], ?_⟩
    rw [mem_preimage, mem_markovZeroCylinder_iff, twoSidedMarkovShift_coe_apply]
    change (if (0 + 1 : ℤ) ≤ 0 then α.1 (0 + 1) else β.1 (0 + 1 - 1)) = b
    simpa only [zero_add, show ¬ (1 : ℤ) ≤ 0 by omega, ite_false, sub_self] using hβ
end MarkovZeroCylinderPartition
section WordRealization
variable {M ι : Type*} [MetricSpace M]
/-- **Multi-step forward interior plaque propagation** along any trajectory `y` visiting
`interior (R (w j))` for all `j : Fin (n + 1)`. -/
theorem IsMarkovPartition.iterate_mem_interior_and_rectStableSlice {ε δ : ℝ} {f : M ≃ₜ M}
    {R : ι → Set M} (hpart : IsMarkovPartition f ε R) (hscale : IsSmaleBracketScale f ε δ)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ) {n : ℕ}
    {w : Fin (n + 1) → ι} {y u : M} (hy : ∀ j : Fin (n + 1), (⇑f)^[j.1] y ∈ interior (R (w j)))
    (hu : u ∈ interior (R (w 0)) ∩ rectStableSlice f ε y (R (w 0))) :
    ∀ j : Fin (n + 1), (⇑f)^[j.1] u ∈ interior (R (w j)) ∩
      rectStableSlice f ε ((⇑f)^[j.1] y) (R (w j)) := by
  induction n with
  | zero =>
    intro j; obtain rfl : j = 0 := Fin.eq_zero j
    simpa only [Fin.val_zero, Function.iterate_zero, id_eq] using hu
  | succ n ih =>
    have hprev := ih (w := fun j : Fin (n + 1) ↦ w j.castSucc) (fun j ↦ hy j.castSucc) hu
    refine fun j ↦ Fin.lastCases ?_ (fun i ↦ hprev i) j
    have hy_step : (⇑f)^[n] y ∈ interior (R (w (Fin.last n).castSucc)) ∩
        ⇑f ⁻¹' interior (R (w (Fin.last (n + 1)))) :=
      ⟨by simpa using hy (Fin.last n).castSucc, by
        rw [mem_preimage, ← Function.iterate_succ_apply' (⇑f) n y]
        simpa using hy (Fin.last (n + 1))⟩
    simpa only [Fin.val_last, Function.iterate_succ_apply'] using
      hpart.apply_mem_interior_and_rectStableSlice hscale hdiam hy_step (hprev (Fin.last n))

/-- **Finite-word open interior cylinder realization (`iterate` form)**: every `T`-admissible word
`w : Fin (n + 1) → ι` has nonempty `⋂ j, (⇑f)^[j] ⁻¹' interior (R (w j))`. -/
theorem nonempty_iInter_iterate_interior_of_isMarkovWord {c ε δ : ℝ} {f : M ≃ₜ M}
    {R : ι → Set M} (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ)
    (h4ε : 4 * ε ≤ c) (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ) {n : ℕ}
    {w : Fin (n + 1) → ι} (hw : IsMarkovWord (markovTransitionRel f R) w) :
    (⋂ j : Fin (n + 1), (⇑f)^[j.1] ⁻¹' interior (R (w j))).Nonempty := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := (hpart.isProperMarkovRectangle (w 0)).interior_nonempty (hpart.nonempty (w 0))
    exact ⟨x, mem_iInter.mpr fun j ↦ by obtain rfl : j = 0 := Fin.eq_zero j; simpa using hx⟩
  | succ n ih =>
    have hw_tail : IsMarkovWord (markovTransitionRel f R) (fun j : Fin (n + 1) ↦ w j.succ) := by
      rw [isMarkovWord_iff] at hw ⊢; exact fun j ↦ by simpa only [Fin.succ_castSucc] using hw j.succ
    obtain ⟨y, hy_mem⟩ := ih hw_tail
    have hy : ∀ j : Fin (n + 1), (⇑f)^[j.1] y ∈ interior (R (w j.succ)) :=
      fun j ↦ mem_iInter.mp hy_mem j
    obtain ⟨z₀, hz₀_0, hz₁_1⟩ :=
      markovTransitionRel_iff.mp (by simpa using (isMarkovWord_iff.mp hw) 0)
    let z₁ : M := f z₀
    have hy_0 : y ∈ interior (R (w 1)) := by simpa using hy 0
    let u' : M := localBracket f ε y z₁
    have hu'_int : u' ∈ interior (R (w 1)) :=
      ((hpart.isProperMarkovRectangle (w 1)).2.2).localBracket_mem_interior hf hscale h4ε
        (hdiam (w 1)) hy_0 hz₁_1
    have hdist_yz₁ : dist y z₁ < δ := hdiam (w 1) (interior_subset hy_0) (interior_subset hz₁_1)
    have hu'_unstable : u' ∈ rectStableSlice f.symm ε z₁ (R (w 1)) := by
      rw [← rectUnstableSlice_eq_rectStableSlice_symm]
      exact ⟨hscale.mem_localUnstableSet hdist_yz₁, interior_subset hu'_int⟩
    have hx_0 : f.symm u' ∈ interior (R (w 0)) :=
      (hpart.symm.apply_mem_interior_and_rectStableSlice hscale.symm hdiam
        ⟨hz₁_1, by simpa only [z₁, mem_preimage, f.symm_apply_apply] using hz₀_0⟩
        ⟨hu'_int, hu'_unstable⟩).1
    have hprop := hpart.iterate_mem_interior_and_rectStableSlice hscale hdiam hy
      ⟨hu'_int, ⟨hscale.mem_localStableSet hdist_yz₁, interior_subset hu'_int⟩⟩
    refine ⟨f.symm u', mem_iInter.mpr fun j ↦ Fin.cases (by simpa using hx_0) (fun i ↦ ?_) j⟩
    rw [mem_preimage, Fin.val_succ, Function.iterate_succ_apply, f.apply_symm_apply]
    exact (hprop i).1

/-- **Finite-word open interior cylinder realization (`zpow` form)**: every `T`-admissible word
`w : Fin (n + 1) → ι` has nonempty `⋂ j, (f ^ (j : ℤ)) ⁻¹' interior (R (w j))`. -/
theorem nonempty_iInter_interior_of_isMarkovWord {c ε δ : ℝ} {f : M ≃ₜ M}
    {R : ι → Set M} (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ)
    (h4ε : 4 * ε ≤ c) (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ) {n : ℕ}
    {w : Fin (n + 1) → ι} (hw : IsMarkovWord (markovTransitionRel f R) w) :
    (⋂ j : Fin (n + 1), ⇑(f ^ (j.1 : ℤ)) ⁻¹' interior (R (w j))).Nonempty := by
  obtain ⟨x, hx⟩ := nonempty_iInter_iterate_interior_of_isMarkovWord hf hscale h4ε hpart hdiam hw
  exact ⟨x, mem_iInter.mpr fun j ↦ by
    rw [mem_preimage, homeomorph_zpow_natCast_eq_iterate]; exact mem_iInter.mp hx j⟩
end WordRealization
section CodingCylinderDefs
variable {X ι : Type*} [TopologicalSpace X]
/-- The bilateral itinerary cylinder `⋂ k : ℤ, (f ^ k)⁻¹(R (ω k))` of a sequence `ω : ℤ → ι`. -/
def markovCodingCylinder (f : X ≃ₜ X) (R : ι → Set X) (ω : ℤ → ι) : Set X :=
  ⋂ k : ℤ, ⇑(f ^ k) ⁻¹' R (ω k)

lemma markovCodingCylinder_def (f : X ≃ₜ X) (R : ι → Set X) (ω : ℤ → ι) :
    markovCodingCylinder f R ω = ⋂ k : ℤ, ⇑(f ^ k) ⁻¹' R (ω k) := rfl

@[simp, grind =] lemma mem_markovCodingCylinder_iff {f : X ≃ₜ X} {R : ι → Set X} {ω : ℤ → ι}
    {x : X} : x ∈ markovCodingCylinder f R ω ↔ ∀ k : ℤ, (f ^ k) x ∈ R (ω k) := by
  simp only [markovCodingCylinder_def, mem_iInter, mem_preimage]

/-- When every set `R i` is closed, `markovCodingCylinder f R ω` is closed in `X`. -/
theorem isClosed_markovCodingCylinder (f : X ≃ₜ X) {R : ι → Set X}
    (hR : ∀ i, IsClosed (R i)) (ω : ℤ → ι) : IsClosed (markovCodingCylinder f R ω) :=
  isClosed_iInter fun k ↦ (hR (ω k)).preimage (f ^ k).continuous
end CodingCylinderDefs
section CodingMapDefs
variable {X ι : Type*} [MetricSpace X]
/-- Under two-sided `c`-expansivity and rectangle diameter `≤ c`, every bilateral itinerary
cylinder `markovCodingCylinder f R ω` contains at most one point. -/
theorem subsingleton_markovCodingCylinder {c : ℝ} {f : X ≃ₜ X} {R : ι → Set X}
    (hf : IsTwoSidedExpansiveWith c f)
    (hdiam : ∀ i, ∀ ⦃x y : X⦄, x ∈ R i → y ∈ R i → dist x y ≤ c) (ω : ℤ → ι) :
    (markovCodingCylinder f R ω).Subsingleton := fun _ hx _ hy ↦
  hf.2 fun k ↦ hdiam (ω k) (mem_markovCodingCylinder_iff.mp hx k)
    (mem_markovCodingCylinder_iff.mp hy k)

/-- The **Bowen–Sinai Markov coding map** `π_R : Σ_T → X` associated with `f : X ≃ₜ X` and
`R : ι → Set X`, choosing the point of `markovCodingCylinder f R ω.1` when nonempty. -/
noncomputable def markovCodingMap (f : X ≃ₜ X) (R : ι → Set X)
    (ω : TwoSidedMarkovSpace (markovTransitionRel f R)) : X := by
  classical exact
    if h : (markovCodingCylinder f R ω.1).Nonempty then h.some
    else (markovTransitionRel_iff.mp (twoSidedMarkovSpace_step ω 0)).some

lemma markovCodingMap_def (f : X ≃ₜ X) (R : ι → Set X)
    (ω : TwoSidedMarkovSpace (markovTransitionRel f R)) : markovCodingMap f R ω = by
      classical exact if h : (markovCodingCylinder f R ω.1).Nonempty then h.some
        else (markovTransitionRel_iff.mp (twoSidedMarkovSpace_step ω 0)).some := rfl
end CodingMapDefs
section CompactCoding
variable {M ι : Type*} [MetricSpace M] [CompactSpace M]
/-- **Existence and uniqueness of coded points**: every `ω : TwoSidedMarkovSpace` has a unique
point in `markovCodingCylinder f R ω.1`. -/
theorem existsUnique_mem_markovCodingCylinder {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ)
    (ω : TwoSidedMarkovSpace (markovTransitionRel f R)) :
    ∃! x : M, x ∈ markovCodingCylinder f R ω.1 := by
  let K : ℕ → Set M := fun N ↦ ⋂ k ∈ Set.Icc (-(N : ℤ)) (N : ℤ), ⇑(f ^ k) ⁻¹' R (ω.1 k)
  have hK_anti : Antitone K := fun N₁ N₂ hle x hx ↦ by
    simp only [K, mem_iInter, mem_Icc] at hx ⊢; exact fun k hk ↦ hx k ⟨by omega, by omega⟩
  have hK_closed : ∀ N, IsClosed (K N) := fun N ↦ isClosed_biInter fun k _ ↦
    ((hpart.isProperMarkovRectangle (ω.1 k)).1).preimage (f ^ k).continuous
  have hK_nonempty : ∀ N, (K N).Nonempty := fun N ↦ by
    obtain ⟨z, hz⟩ := nonempty_iInter_interior_of_isMarkovWord hf hscale h4ε hpart hdiam
      (isMarkovWord_of_twoSidedMarkovSpace ω (-(N : ℤ)) (2 * N))
    refine ⟨(f ^ (N : ℤ)) z, ?_⟩; simp only [K, mem_iInter, mem_Icc, mem_preimage]; intro k hk
    let j : Fin (2 * N + 1) := ⟨(k + (N : ℤ)).toNat, by omega⟩
    have hj_mem := mem_preimage.mp (mem_iInter.mp hz j)
    have hshift : (f ^ k) ((f ^ (N : ℤ)) z) = (f ^ (j.1 : ℤ)) z := by
      rw [← homeomorph_zpow_add_apply]
      exact DFunLike.congr_fun (congrArg (f ^ ·) (by dsimp [j]; omega)) z
    rw [hshift, show ω.1 k = ω.1 (-(N : ℤ) + (j.1 : ℤ)) from congrArg ω.1 (by dsimp [j]; omega)]
    exact interior_subset hj_mem
  obtain ⟨x, hx_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun N ↦ hK_anti (Nat.le_succ N)) hK_nonempty (hK_closed 0).isCompact hK_closed
  have hx_cyl : x ∈ markovCodingCylinder f R ω.1 := mem_markovCodingCylinder_iff.mpr fun k ↦ by
    have hk_mem := mem_iInter.mp hx_inter k.natAbs
    simp only [K, mem_iInter, mem_Icc, mem_preimage] at hk_mem; exact hk_mem k ⟨by omega, by omega⟩
  have hδc : δ ≤ c := hscale.delta_le.trans (by linarith [hscale.eps_pos])
  exact ⟨x, hx_cyl, fun y hy ↦ subsingleton_markovCodingCylinder hf
    (fun i _ _ hu hv ↦ (hdiam i hu hv).le.trans hδc) ω.1 hy hx_cyl⟩

/-- `markovCodingMap f R ω` belongs to `markovCodingCylinder f R ω.1`. -/
theorem markovCodingMap_mem_markovCodingCylinder {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ)
    (ω : TwoSidedMarkovSpace (markovTransitionRel f R)) :
    markovCodingMap f R ω ∈ markovCodingCylinder f R ω.1 := by
  classical
  obtain ⟨x, hx, -⟩ := existsUnique_mem_markovCodingCylinder hf hscale h4ε hpart hdiam ω
  have hne : (markovCodingCylinder f R ω.1).Nonempty := ⟨x, hx⟩
  rw [markovCodingMap_def, dite_eq_left hne]; exact hne.some_mem

/-- At every integer time `k : ℤ`, `(f ^ k) (markovCodingMap f R ω) ∈ R (ω.1 k)`. -/
theorem zpow_markovCodingMap_mem {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ)
    (ω : TwoSidedMarkovSpace (markovTransitionRel f R)) (k : ℤ) :
    (f ^ k) (markovCodingMap f R ω) ∈ R (ω.1 k) :=
  mem_markovCodingCylinder_iff.mp
    (markovCodingMap_mem_markovCodingCylinder hf hscale h4ε hpart hdiam ω) k

/-- `x = markovCodingMap f R ω` holds if and only if `x ∈ markovCodingCylinder f R ω.1`. -/
theorem eq_markovCodingMap_iff {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ)
    {ω : TwoSidedMarkovSpace (markovTransitionRel f R)} {x : M} :
    x = markovCodingMap f R ω ↔ x ∈ markovCodingCylinder f R ω.1 := by
  obtain ⟨_, _, huniq⟩ := existsUnique_mem_markovCodingCylinder hf hscale h4ε hpart hdiam ω
  have hmem := markovCodingMap_mem_markovCodingCylinder hf hscale h4ε hpart hdiam ω
  exact ⟨fun h ↦ h ▸ hmem, fun hx ↦ (huniq x hx).trans (huniq _ hmem).symm⟩

/-- Every admissible itinerary cylinder equals the singleton `{markovCodingMap f R ω}`. -/
theorem markovCodingCylinder_eq_singleton {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ)
    (ω : TwoSidedMarkovSpace (markovTransitionRel f R)) :
    markovCodingCylinder f R ω.1 = {markovCodingMap f R ω} :=
  Set.ext fun _ ↦
    (eq_markovCodingMap_iff hf hscale h4ε hpart hdiam).symm.trans mem_singleton_iff.symm

/-- **Unique symbolic coding over the residual interior core**: every `x ∈ markovResidualCore f R`
has a unique preimage `ω` under `markovCodingMap f R`. -/
theorem existsUnique_markovCodingMap_eq_of_mem_markovResidualCore {c ε δ : ℝ} {f : M ≃ₜ M}
    {R : ι → Set M} (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ)
    (h4ε : 4 * ε ≤ c) (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ)
    {x : M} (hx : x ∈ markovResidualCore f R) :
    ∃! ω : TwoSidedMarkovSpace (markovTransitionRel f R), markovCodingMap f R ω = x := by
  choose seq hseq using fun k : ℤ ↦
    (existsUnique_mem_interior_of_mem_markovResidualCore hpart hx k).exists
  have hadm : seq ∈ twoSidedMarkovSet (markovTransitionRel f R) := by
    rw [mem_twoSidedMarkovSet_iff, isTwoSidedMarkovAdmissible_iff]; intro k
    refine markovTransitionRel_iff.mpr ⟨(f ^ k) x, hseq k, ?_⟩
    rw [mem_preimage, show f ((f ^ k) x) = (f ^ (k + 1)) x by
      rw [add_comm k 1, homeomorph_zpow_add_apply, zpow_one]]
    exact hseq (k + 1)
  let ω₀ : TwoSidedMarkovSpace (markovTransitionRel f R) := ⟨seq, hadm⟩
  have hmap₀ : markovCodingMap f R ω₀ = x := ((eq_markovCodingMap_iff hf hscale h4ε hpart hdiam).mpr
    (mem_markovCodingCylinder_iff.mpr fun k ↦ interior_subset (hseq k))).symm
  refine ⟨ω₀, hmap₀, fun ω' hmap' ↦ Subtype.ext (funext fun k ↦ ?_)⟩
  have hxk_cl : (f ^ k) x ∈ closure (interior (R (ω'.1 k))) := by
    rw [(hpart.isProperMarkovRectangle (ω'.1 k)).2.1, ← hmap']
    exact zpow_markovCodingMap_mem hf hscale h4ε hpart hdiam ω' k
  obtain ⟨z, hz0, hz'⟩ :=
    mem_closure_iff.mp hxk_cl (interior (R (ω₀.1 k))) isOpen_interior (hseq k)
  by_contra hne; exact Set.disjoint_left.mp (hpart.pairwise_disjoint_interior hne) hz' hz0

/-- If `x ∈ markovResidualCore f R` and `markovCodingMap f R ω = x`, then `(f ^ k) x` lies in
`interior (R (ω.1 k))` for every `k : ℤ`. -/
theorem zpow_mem_interior_of_mem_markovResidualCore {c ε δ : ℝ} {f : M ≃ₜ M}
    {R : ι → Set M} (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ)
    (h4ε : 4 * ε ≤ c) (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ)
    {ω : TwoSidedMarkovSpace (markovTransitionRel f R)} {x : M}
    (hx : x ∈ markovResidualCore f R) (hmap : markovCodingMap f R ω = x) (k : ℤ) :
    (f ^ k) x ∈ interior (R (ω.1 k)) := by
  obtain ⟨i, hi, -⟩ := existsUnique_mem_interior_of_mem_markovResidualCore hpart hx k
  have hxk_cl : (f ^ k) x ∈ closure (interior (R (ω.1 k))) := by
    rw [(hpart.isProperMarkovRectangle (ω.1 k)).2.1, ← hmap]
    exact zpow_markovCodingMap_mem hf hscale h4ε hpart hdiam ω k
  obtain ⟨z, hzi, hzω⟩ := mem_closure_iff.mp hxk_cl (interior (R i)) isOpen_interior hi
  have heq : ω.1 k = i := by
    by_contra hne; exact Set.disjoint_left.mp (hpart.pairwise_disjoint_interior hne) hzω hzi
  rwa [heq]

/-- `markovCodingMap f R` restricts to a bijection between `markovCodingMap f R ⁻¹'
markovResidualCore f R` and `markovResidualCore f R`. -/
theorem bijOn_markovCodingMap_markovResidualCore {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ) :
    Set.BijOn (markovCodingMap f R) (markovCodingMap f R ⁻¹' markovResidualCore f R)
      (markovResidualCore f R) := by
  refine ⟨mapsTo_preimage _ _, fun ω₁ hω₁ ω₂ _ heq ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨_, -, huniq⟩ :=
      existsUnique_markovCodingMap_eq_of_mem_markovResidualCore hf hscale h4ε hpart hdiam hω₁
    exact (huniq ω₁ rfl).trans (huniq ω₂ heq.symm).symm
  · obtain ⟨ω, hω, -⟩ :=
      existsUnique_markovCodingMap_eq_of_mem_markovResidualCore hf hscale h4ε hpart hdiam hx
    exact ⟨ω, by simpa only [mem_preimage, hω] using hx, hω⟩
end CompactCoding
section EquivarianceAndContinuity
variable {M ι : Type*} [MetricSpace M] [CompactSpace M] [TopologicalSpace ι]
/-- **Equivariance (semiconjugacy) of the coding map**: `markovCodingMap f R` semiconjugates
`twoSidedMarkovShift (markovTransitionRel f R)` to `f`. -/
theorem semiconj_markovCodingMap {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ) :
    Function.Semiconj (markovCodingMap f R)
      ⇑(twoSidedMarkovShift (markovTransitionRel f R)) ⇑f := fun ω ↦ by
  symm; rw [eq_markovCodingMap_iff hf hscale h4ε hpart hdiam, mem_markovCodingCylinder_iff]
  intro k; rw [twoSidedMarkovShift_coe_apply,
    show (f ^ k) (f (markovCodingMap f R ω)) = (f ^ (k + 1)) (markovCodingMap f R ω) by
      rw [homeomorph_zpow_add_apply, zpow_one]]
  exact zpow_markovCodingMap_mem hf hscale h4ε hpart hdiam ω (k + 1)

/-- Pointwise forward shift equivariance `π_R (σ_T ω) = f (π_R ω)`. -/
theorem markovCodingMap_twoSidedMarkovShift {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ)
    (ω : TwoSidedMarkovSpace (markovTransitionRel f R)) :
    markovCodingMap f R (twoSidedMarkovShift (markovTransitionRel f R) ω) =
      f (markovCodingMap f R ω) := semiconj_markovCodingMap hf hscale h4ε hpart hdiam ω

/-- Pointwise backward shift equivariance `π_R (σ_T⁻¹ ω) = f⁻¹ (π_R ω)`. -/
theorem markovCodingMap_twoSidedMarkovShift_symm {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ)
    (ω : TwoSidedMarkovSpace (markovTransitionRel f R)) :
    markovCodingMap f R ((twoSidedMarkovShift (markovTransitionRel f R)).symm ω) =
      f.symm (markovCodingMap f R ω) :=
  f.injective (by
    rw [f.apply_symm_apply, ← markovCodingMap_twoSidedMarkovShift hf hscale h4ε hpart hdiam,
      (twoSidedMarkovShift (markovTransitionRel f R)).apply_symm_apply])

/-- Natural-iterate equivariance `π_R (σ_T^[n] ω) = f^[n] (π_R ω)`. -/
theorem markovCodingMap_twoSidedMarkovShift_iterate {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ) (n : ℕ)
    (ω : TwoSidedMarkovSpace (markovTransitionRel f R)) :
    markovCodingMap f R ((⇑(twoSidedMarkovShift (markovTransitionRel f R)))^[n] ω) =
      (⇑f)^[n] (markovCodingMap f R ω) :=
  (semiconj_markovCodingMap hf hscale h4ε hpart hdiam).iterate_right n ω

/-- Integer-iterate equivariance `π_R ((σ_T ^ n) ω) = (f ^ n) (π_R ω)` for all `n : ℤ`. -/
theorem markovCodingMap_twoSidedMarkovShift_zpow {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ) (n : ℤ)
    (ω : TwoSidedMarkovSpace (markovTransitionRel f R)) :
    markovCodingMap f R ((twoSidedMarkovShift (markovTransitionRel f R) ^ n) ω) =
      (f ^ n) (markovCodingMap f R ω) := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate,
      homeomorph_zpow_natCast_eq_iterate]
    exact markovCodingMap_twoSidedMarkovShift_iterate hf hscale h4ε hpart hdiam m ω
  | negSucc m =>
    rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl, ← homeomorph_symm_zpow_apply,
      ← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate,
      homeomorph_zpow_natCast_eq_iterate]
    exact (show Function.Semiconj (markovCodingMap f R)
      ⇑(twoSidedMarkovShift (markovTransitionRel f R)).symm ⇑f.symm from
      markovCodingMap_twoSidedMarkovShift_symm hf hscale h4ε hpart hdiam).iterate_right (m + 1) ω

/-- **Continuity of the Bowen–Sinai coding map** over discrete `ι`. -/
theorem continuous_markovCodingMap [DiscreteTopology ι] {c ε δ : ℝ} {f : M ≃ₜ M}
    {R : ι → Set M} (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ)
    (h4ε : 4 * ε ≤ c) (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ) :
    Continuous (markovCodingMap f R) := by
  rw [continuous_iff_continuousAt]; intro ω; rw [ContinuousAt, Metric.tendsto_nhds]; intro η hη
  have hδc : δ ≤ c := hscale.delta_le.trans (by linarith [hscale.eps_pos])
  obtain ⟨N, hN⟩ := hf.exists_dist_lt_of_forall_abs_le hδc hη
  let U : Set (TwoSidedMarkovSpace (markovTransitionRel f R)) :=
    markovWordCylinder (markovTransitionRel f R) (-(N : ℤ))
      (fun j : Fin (2 * N + 1) ↦ ω.1 (-(N : ℤ) + (j.1 : ℤ)))
  exact Filter.eventually_of_mem ((isOpen_markovWordCylinder _ _ _).mem_nhds
    (show ω ∈ U from fun _ ↦ rfl)) fun ω' hω' ↦ hN _ _ fun k hk ↦ by
    have habs := abs_le.mp hk
    let j : Fin (2 * N + 1) := ⟨(k + (N : ℤ)).toNat, by omega⟩
    have hcoord : ω'.1 k = ω.1 k := by
      simpa only [show -(N : ℤ) + (j.1 : ℤ) = k by dsimp [j]; omega] using hω' j
    have h1 := zpow_markovCodingMap_mem hf hscale h4ε hpart hdiam ω' k; rw [hcoord] at h1
    exact (hdiam (ω.1 k) h1 (zpow_markovCodingMap_mem hf hscale h4ε hpart hdiam ω k)).le
end EquivarianceAndContinuity
section Surjectivity
variable {M ι : Type*} [MetricSpace M] [CompactSpace M] [Finite ι]
/-- **Surjectivity of the Bowen–Sinai coding map** for any finite-index Markov partition `R`. -/
theorem surjective_markovCodingMap {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ) :
    Function.Surjective (markovCodingMap f R) := by
  let _ : TopologicalSpace ι := ⊥
  have _ : DiscreteTopology ι := ⟨rfl⟩
  have hclosed := (isCompact_range (continuous_markovCodingMap hf hscale h4ε hpart hdiam)).isClosed
  have hsub : markovResidualCore f R ⊆ Set.range (markovCodingMap f R) := fun x hx ↦
    (existsUnique_markovCodingMap_eq_of_mem_markovResidualCore hf hscale h4ε hpart hdiam hx).exists
  exact Set.range_eq_univ.mp <| Subset.antisymm (subset_univ _)
    ((dense_markovResidualCore hpart).closure_eq ▸ closure_minimal hsub hclosed)
end Surjectivity
section FiberBoundAndEntropy
variable {M ι : Type*} [MetricSpace M] [CompactSpace M]
/-- **Bowen's endpoint determination on `[-N, N]`**: under rectangle diameters `< δ` and `< ε / 3`,
two codes `ω, ω'` of the same point agreeing at `-N` and `N` agree on all of `[-N, N]`. -/
theorem eq_on_Icc_of_markovCodingMap_eq {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ)
    (hdiam3 : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < ε / 3)
    {ω ω' : TwoSidedMarkovSpace (markovTransitionRel f R)}
    (heq : markovCodingMap f R ω = markovCodingMap f R ω') {N : ℕ}
    (hneg : ω.1 (-(N : ℤ)) = ω'.1 (-(N : ℤ))) (hpos : ω.1 (N : ℤ) = ω'.1 (N : ℤ))
    {k : ℤ} (hlo : -(N : ℤ) ≤ k) (hhi : k ≤ (N : ℤ)) : ω.1 k = ω'.1 k := by
  let y : M := (f ^ (-(N : ℤ))) (markovCodingMap f R ω)
  let u : Fin (2 * N + 1) → ι := fun j ↦ ω.1 (-(N : ℤ) + (j.1 : ℤ))
  let v : Fin (2 * N + 1) → ι := fun j ↦ ω'.1 (-(N : ℤ) + (j.1 : ℤ))
  obtain ⟨z, hz_mem⟩ := nonempty_iInter_iterate_interior_of_isMarkovWord hf hscale h4ε hpart hdiam
    (isMarkovWord_of_twoSidedMarkovSpace ω (-(N : ℤ)) (2 * N))
  obtain ⟨z', hz'_mem⟩ := nonempty_iInter_iterate_interior_of_isMarkovWord hf hscale h4ε hpart hdiam
    (isMarkovWord_of_twoSidedMarkovSpace ω' (-(N : ℤ)) (2 * N))
  have hz : ∀ j : Fin (2 * N + 1), (⇑f)^[j.1] z ∈ interior (R (u j)) :=
    fun j ↦ mem_iInter.mp hz_mem j
  have hz' : ∀ j : Fin (2 * N + 1), (⇑f)^[j.1] z' ∈ interior (R (v j)) :=
    fun j ↦ mem_iInter.mp hz'_mem j
  have hu0_eq : u 0 = v 0 := by simpa only [u, v, Fin.val_zero, Nat.cast_zero, add_zero] using hneg
  have hz0 : z ∈ interior (R (u 0)) := by simpa using hz 0
  have hz'0 : z' ∈ interior (R (u 0)) := by simpa [hu0_eq] using hz' 0
  let w : M := localBracket f ε z z'
  have hw_int0 : w ∈ interior (R (u 0)) :=
    ((hpart.isProperMarkovRectangle (u 0)).2.2).localBracket_mem_interior hf hscale h4ε
      (hdiam (u 0)) hz0 hz'0
  have hdist_zz' : dist z z' < δ := hdiam (u 0) (interior_subset hz0) (interior_subset hz'0)
  have hw_fwd := hpart.iterate_mem_interior_and_rectStableSlice hscale hdiam hz
    ⟨hw_int0, ⟨hscale.mem_localStableSet hdist_zz', interior_subset hw_int0⟩⟩
  have hy_u : ∀ j : Fin (2 * N + 1), (⇑f)^[j.1] y ∈ R (u j) := fun j ↦ by
    rw [← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_add_apply, add_comm]
    exact zpow_markovCodingMap_mem hf hscale h4ε hpart hdiam ω _
  have hy_v : ∀ j : Fin (2 * N + 1), (⇑f)^[j.1] y ∈ R (v j) := fun j ↦ by
    dsimp only [y]
    rw [heq, ← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_add_apply, add_comm]
    exact zpow_markovCodingMap_mem hf hscale h4ε hpart hdiam ω' _
  have hw_unst_2N : (⇑f)^[2 * N] w ∈ localUnstableSet f ε ((⇑f)^[2 * N] z') :=
    mem_localUnstableSet_iff.mpr fun m ↦ by
      by_cases hm : m ≤ 2 * N
      · let j : Fin (2 * N + 1) := ⟨2 * N - m, by omega⟩
        have hsh : ∀ p : M, (f ^ (-(m : ℤ))) ((⇑f)^[2 * N] p) = (⇑f)^[j.1] p := fun p ↦ by
          rw [← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate,
            symm_iterate_zpow_sub hm p]
        rw [hsh z', hsh w]
        linarith [dist_triangle4 ((⇑f)^[j.1] z') ((⇑f)^[j.1] y) ((⇑f)^[j.1] z) ((⇑f)^[j.1] w),
          hdiam3 (v j) (interior_subset (hz' j)) (hy_v j),
          hdiam3 (u j) (hy_u j) (interior_subset (hz j)),
          hdiam3 (u j) (interior_subset (hz j)) (interior_subset (hw_fwd j).1)]
      · let r : ℕ := m - 2 * N
        have hsh : ∀ p : M, (f ^ (-(m : ℤ))) ((⇑f)^[2 * N] p) = (f ^ (-(r : ℤ))) p := fun p ↦ by
          rw [← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_add_apply]
          exact DFunLike.congr_fun (congrArg (f ^ ·) (by dsimp [r]; omega)) p
        rw [hsh z', hsh w]; exact hscale.mem_localUnstableSet hdist_zz' r
  have huv_last : u (Fin.last (2 * N)) = v (Fin.last (2 * N)) := by
    simpa only [u, v, Fin.val_last, show -(N : ℤ) + ((2 * N : ℕ) : ℤ) = (N : ℤ) by omega] using hpos
  let vRev : Fin (2 * N + 1) → ι := fun j ↦ v ⟨2 * N - j.1, by omega⟩
  have hz'_rev : ∀ j : Fin (2 * N + 1),
      (⇑f.symm)^[j.1] ((⇑f)^[2 * N] z') ∈ interior (R (vRev j)) := fun j ↦ by
    rw [symm_iterate_zpow_sub (by omega) z']; exact hz' ⟨2 * N - j.1, by omega⟩
  have hw_2N_int : (⇑f)^[2 * N] w ∈ interior (R (vRev 0)) := by
    have hlast := (hw_fwd (Fin.last (2 * N))).1
    have hv0 : vRev 0 = v (Fin.last (2 * N)) := rfl
    rwa [Fin.val_last, huv_last, ← hv0] at hlast
  have hw_bwd := hpart.symm.iterate_mem_interior_and_rectStableSlice hscale.symm hdiam hz'_rev
    ⟨hw_2N_int, by
      rw [← rectUnstableSlice_eq_rectStableSlice_symm]
      exact ⟨hw_unst_2N, interior_subset hw_2N_int⟩⟩
  let j_f : Fin (2 * N + 1) := ⟨(k + (N : ℤ)).toNat, by omega⟩
  let j_b : Fin (2 * N + 1) := ⟨2 * N - j_f.1, by omega⟩
  have hw_v : (⇑f)^[j_f.1] w ∈ interior (R (v j_f)) := by
    have hb := (hw_bwd j_b).1
    rw [symm_iterate_zpow_sub (by omega) w, show 2 * N - j_b.1 = j_f.1 by dsimp [j_b]; omega,
      show vRev j_b = v j_f from congrArg v (Fin.ext (by dsimp [j_b]; omega))] at hb
    exact hb
  have h_eq_uv : u j_f = v j_f := by
    by_contra hne
    exact Set.disjoint_left.mp (hpart.pairwise_disjoint_interior hne) (hw_fwd j_f).1 hw_v
  simpa only [u, v, show -(N : ℤ) + (j_f.1 : ℤ) = k by dsimp [j_f]; omega] using h_eq_uv

private lemma card_finset_fiber_le_sq [Fintype ι] {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ)
    (hdiam3 : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < ε / 3) (x : M)
    (s : Finset ↥(markovCodingMap f R ⁻¹' {x})) : s.card ≤ Fintype.card ι ^ 2 := by
  classical
  have hex_diff : ∀ p : ↥(markovCodingMap f R ⁻¹' {x}) × ↥(markovCodingMap f R ⁻¹' {x}),
      p ∈ s.offDiag → ∃ k : ℤ, p.1.1.1 k ≠ p.2.1.1 k := fun p hp ↦ by
    by_contra! hall
    exact (Finset.mem_offDiag.mp hp).2.2 (Subtype.ext (Subtype.ext (funext hall)))
  choose kDiff hkDiff using hex_diff
  let N : ℕ := s.offDiag.attach.sup fun q ↦ (kDiff q.1 q.2).natAbs
  let φ : ↥s → ι × ι := fun a ↦ (a.1.1.1 (-(N : ℤ)), a.1.1.1 (N : ℤ))
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    by_contra hne
    have hp : (a.1, b.1) ∈ s.offDiag :=
      Finset.mem_offDiag.mpr ⟨a.2, b.2, fun h ↦ hne (Subtype.ext h)⟩
    let k : ℤ := kDiff (a.1, b.1) hp
    have hk_abs : k.natAbs ≤ N :=
      Finset.le_sup (f := fun q : {p // p ∈ s.offDiag} ↦ (kDiff q.1 q.2).natAbs)
        (Finset.mem_attach _ ⟨(a.1, b.1), hp⟩)
    have heq_map : markovCodingMap f R a.1.1 = markovCodingMap f R b.1.1 :=
      (mem_singleton_iff.mp a.1.2).trans (mem_singleton_iff.mp b.1.2).symm
    exact hkDiff (a.1, b.1) hp (eq_on_Icc_of_markovCodingMap_eq hf hscale h4ε hpart hdiam hdiam3
      heq_map (Prod.ext_iff.mp hab).1 (Prod.ext_iff.mp hab).2 (k := k) (by omega) (by omega))
  calc s.card = Fintype.card ↥s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (ι × ι) := Fintype.card_le_of_injective φ hφ_inj
    _ = Fintype.card ι ^ 2 := by rw [Fintype.card_prod, sq]

/-- **Finiteness of coding fibers** under finite `ι` and rectangle diameters `< δ`, `< ε / 3`. -/
theorem finite_fiber_markovCodingMap [Finite ι] {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ)
    (hdiam3 : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < ε / 3) (x : M) :
    (markovCodingMap f R ⁻¹' {x}).Finite := by
  cases nonempty_fintype ι; by_contra hinf
  have _ : Infinite ↥(markovCodingMap f R ⁻¹' {x}) := Set.infinite_coe_iff.mpr hinf
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ↥(markovCodingMap f R ⁻¹' {x})
    (Fintype.card ι ^ 2 + 1)
  have hle := card_finset_fiber_le_sq hf hscale h4ε hpart hdiam hdiam3 x s; omega

/-- **Bowen's uniform `|ι| ^ 2` fiber bound**: under rectangle diameters `< δ` and `< ε / 3`,
`Nat.card ↥(markovCodingMap f R ⁻¹' {x}) ≤ Fintype.card ι ^ 2`. -/
theorem card_fiber_markovCodingMap_le_sq [Fintype ι] {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ)
    (hdiam3 : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < ε / 3) (x : M) :
    Nat.card ↥(markovCodingMap f R ⁻¹' {x}) ≤ Fintype.card ι ^ 2 := by
  have hfin := finite_fiber_markovCodingMap hf hscale h4ε hpart hdiam hdiam3 x
  let _ : Fintype ↥(markovCodingMap f R ⁻¹' {x}) := hfin.fintype
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact card_finset_fiber_le_sq hf hscale h4ε hpart hdiam hdiam3 x Finset.univ

/-- **Periodic-point lifting**: every period-`p` point `x` (`p > 0`) lifts to a period-`(q * p)`
point `ω` (`q > 0`) of `twoSidedMarkovShift` with `markovCodingMap f R ω = x`. -/
theorem exists_isPeriodicPt_twoSidedMarkovShift_of_isPeriodicPt [Finite ι] [TopologicalSpace ι]
    {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ)
    (hdiam3 : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < ε / 3)
    {p : ℕ} (hp : 0 < p) {x : M} (hx : Function.IsPeriodicPt ⇑f p x) :
    ∃ (q : ℕ) (ω : TwoSidedMarkovSpace (markovTransitionRel f R)), 0 < q ∧ 0 < q * p ∧
      Function.IsPeriodicPt ⇑(twoSidedMarkovShift (markovTransitionRel f R)) (q * p) ω ∧
      markovCodingMap f R ω = x := by
  obtain ⟨ω₀, hω₀⟩ := surjective_markovCodingMap hf hscale h4ε hpart hdiam x
  let S : Set (TwoSidedMarkovSpace (markovTransitionRel f R)) := markovCodingMap f R ⁻¹' {x}
  let _ : Finite ↥S := finite_fiber_markovCodingMap hf hscale h4ε hpart hdiam hdiam3 x
  let σ := twoSidedMarkovShift (markovTransitionRel f R)
  have hmaps : ∀ m : ℕ, (⇑σ)^[m * p] ω₀ ∈ S := fun m ↦ by
    rw [mem_preimage, mem_singleton_iff,
      (semiconj_markovCodingMap hf hscale h4ε hpart hdiam).iterate_right (m * p) ω₀, hω₀, mul_comm]
    exact (hx.mul_const m).eq
  obtain ⟨m₁, m₂, hne, heq_sub⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun m : ℕ ↦ (⟨(⇑σ)^[m * p] ω₀, hmaps m⟩ : ↥S))
  have heq_val : (⇑σ)^[m₁ * p] ω₀ = (⇑σ)^[m₂ * p] ω₀ := congrArg Subtype.val heq_sub
  have helper : ∀ a b : ℕ, a < b → (⇑σ)^[a * p] ω₀ = (⇑σ)^[b * p] ω₀ →
      ∃ q : ℕ, 0 < q ∧ 0 < q * p ∧ Function.IsPeriodicPt ⇑σ (q * p) ω₀ := fun a b hab heq_ab ↦ by
    refine ⟨b - a, Nat.sub_pos_of_lt hab, Nat.mul_pos (Nat.sub_pos_of_lt hab) hp, ?_⟩
    change (⇑σ)^[(b - a) * p] ω₀ = ω₀
    rw [show b * p = a * p + (b - a) * p by rw [← Nat.add_mul, Nat.add_sub_of_le hab.le],
      Function.iterate_add_apply] at heq_ab
    exact (σ.injective.iterate (a * p)) heq_ab.symm
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · obtain ⟨q, hq, hqp, hper⟩ := helper m₁ m₂ hlt heq_val; exact ⟨q, ω₀, hq, hqp, hper, hω₀⟩
  · exact absurd rfl hne
  · obtain ⟨q, hq, hqp, hper⟩ := helper m₂ m₁ hgt heq_val.symm; exact ⟨q, ω₀, hq, hqp, hper, hω₀⟩

/-- **Bowen–Dinaburg topological entropy bound**: `coverEntropy ⇑f Set.univ` is bounded above by
`coverEntropy ⇑(twoSidedMarkovShift (markovTransitionRel f R)) Set.univ`. -/
theorem coverEntropy_le_twoSidedMarkovShift [Finite ι] [UniformSpace ι] [DiscreteTopology ι]
    {c ε δ : ℝ} {f : M ≃ₜ M} {R : ι → Set M}
    (hf : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ) :
    coverEntropy ⇑f Set.univ ≤
      coverEntropy ⇑(twoSidedMarkovShift (markovTransitionRel f R)) Set.univ := by
  have hu : UniformContinuous (markovCodingMap f R) :=
    CompactSpace.uniformContinuous_of_continuous
      (continuous_markovCodingMap hf hscale h4ε hpart hdiam)
  have himg : markovCodingMap f R '' Set.univ = Set.univ := by
    rw [Set.image_univ, (surjective_markovCodingMap hf hscale h4ε hpart hdiam).range_eq]
  rw [← himg]
  exact coverEntropy_image_le_of_uniformContinuous
    (semiconj_markovCodingMap hf hscale h4ε hpart hdiam) hu Set.univ
end FiberBoundAndEntropy
section WindowTwoShiftWitness
/-- The centered `5`-symbol cylinder `{ω : ℤ → A | ∀ j : Fin 5, ω (-2 + j) = w j}` in `ℤ → A`. -/
def shiftWindowTwoCylinder (A : Type*) (w : Fin 5 → A) : Set (ℤ → A) :=
  {ω : ℤ → A | ∀ j : Fin 5, ω (-2 + (j.1 : ℤ)) = w j}

lemma shiftWindowTwoCylinder_def (A : Type*) (w : Fin 5 → A) :
    shiftWindowTwoCylinder A w = {ω : ℤ → A | ∀ j : Fin 5, ω (-2 + (j.1 : ℤ)) = w j} := rfl

@[simp, grind =] lemma mem_shiftWindowTwoCylinder_iff {A : Type*} {w : Fin 5 → A} {ω : ℤ → A} :
    ω ∈ shiftWindowTwoCylinder A w ↔ ∀ j : Fin 5, ω (-2 + (j.1 : ℤ)) = w j := Iff.rfl
section DiscreteWindow
variable (A : Type*) [TopologicalSpace A] [DiscreteTopology A]
attribute [local instance] twoSidedShiftMetricSpace
/-- Over discrete `A`, every `shiftWindowTwoCylinder A w` is clopen in `ℤ → A`. -/
theorem isClopen_shiftWindowTwoCylinder (w : Fin 5 → A) :
    IsClopen (shiftWindowTwoCylinder A w) := by
  rw [show shiftWindowTwoCylinder A w =
      ⋂ j : Fin 5, (fun ω : ℤ → A ↦ ω (-2 + (j.1 : ℤ))) ⁻¹' {w j} by ext ω; simp]
  exact ⟨isClosed_iInter fun _ ↦ isClosed_singleton.preimage (continuous_apply _),
    isOpen_iInter_of_finite fun _ ↦ (isOpen_discrete _).preimage (continuous_apply _)⟩

/-- Over discrete `A`, `interior (shiftWindowTwoCylinder A w) = shiftWindowTwoCylinder A w`. -/
@[simp] theorem interior_shiftWindowTwoCylinder (w : Fin 5 → A) :
    interior (shiftWindowTwoCylinder A w) = shiftWindowTwoCylinder A w :=
  (isClopen_shiftWindowTwoCylinder A w).isOpen.interior_eq

private lemma dist_twoSidedShift_le_eighth_iff {x y : ℤ → A} :
    dist x y ≤ (1 / 8 : ℝ) ↔ x (-1) = y (-1) ∧ x 0 = y 0 ∧ x 1 = y 1 := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  let φ : (ℤ → A) → (ℕ → A) := fun z m ↦ z (intNatEquiv.symm m)
  rw [show dist x y = dist (φ x) (φ y) from rfl, show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 by norm_num,
    ← PiNat.mem_cylinder_iff_dist_le, PiNat.mem_cylinder_iff]
  have hm0 : intNatEquiv.symm 0 = 0 := rfl
  have hm1 : intNatEquiv.symm 1 = 1 := rfl
  have hm2 : intNatEquiv.symm 2 = -1 := rfl
  refine ⟨fun h ↦ ⟨by simpa only [φ, hm2] using h 2 (by omega),
      by simpa only [φ, hm0] using h 0 (by omega),
      by simpa only [φ, hm1] using h 1 (by omega)⟩, fun ⟨h_neg1, h0, h1⟩ m hm ↦ ?_⟩
  match m with | 0 => exact h0 | 1 => exact h1 | 2 => exact h_neg1 | m + 3 => omega

private lemma dist_shiftWindowTwoCylinder_le {w : Fin 5 → A} {x y : ℤ → A}
    (hx : x ∈ shiftWindowTwoCylinder A w) (hy : y ∈ shiftWindowTwoCylinder A w) :
    dist x y ≤ (1 / 32 : ℝ) := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  let φ : (ℤ → A) → (ℕ → A) := fun z m ↦ z (intNatEquiv.symm m)
  rw [show dist x y = dist (φ x) (φ y) from rfl, show (1 / 32 : ℝ) = (1 / 2 : ℝ) ^ 5 by norm_num,
    ← PiNat.mem_cylinder_iff_dist_le, PiNat.mem_cylinder_iff]
  intro m hm
  have heq : ∀ j : Fin 5, x (-2 + (j.1 : ℤ)) = y (-2 + (j.1 : ℤ)) :=
    fun j ↦ (hx j).trans (hy j).symm
  match m with
  | 0 => exact heq 2 | 1 => exact heq 3 | 2 => exact heq 1 | 3 => exact heq 4 | 4 => exact heq 0
  | m + 5 => omega

private lemma mem_localStableSet_twoSidedShift_eighth_iff {x z : ℤ → A} :
    z ∈ localStableSet (twoSidedShift A) (1 / 8) x ↔ ∀ k : ℤ, -1 ≤ k → z k = x k := by
  simp only [mem_localStableSet_iff, dist_twoSidedShift_le_eighth_iff, twoSidedShift_zpow_apply]
  refine ⟨fun h k hk ↦ ?_, fun h n ↦ ⟨(h _ (by omega)).symm, (h _ (by omega)).symm,
    (h _ (by omega)).symm⟩⟩
  by_cases hk0 : k = -1
  · subst hk0; simpa using (h 0).1.symm
  · have heq := (h k.toNat).2.1.symm; rwa [zero_add, Int.toNat_of_nonneg (by omega)] at heq

private lemma mem_localUnstableSet_twoSidedShift_eighth_iff {y z : ℤ → A} :
    z ∈ localUnstableSet (twoSidedShift A) (1 / 8) y ↔ ∀ k : ℤ, k ≤ 1 → z k = y k := by
  simp only [mem_localUnstableSet_iff, dist_twoSidedShift_le_eighth_iff, twoSidedShift_zpow_apply]
  refine ⟨fun h k hk ↦ ?_, fun h n ↦ ⟨(h _ (by omega)).symm, (h _ (by omega)).symm,
    (h _ (by omega)).symm⟩⟩
  by_cases hk1 : k = 1
  · subst hk1; simpa using (h 0).2.2.symm
  · have heq := (h (-k).toNat).2.1.symm
    rwa [zero_add, Int.toNat_of_nonneg (by omega), neg_neg] at heq

private lemma mem_inter_plaques_twoSidedShift_eighth_iff {x y z : ℤ → A}
    (h_neg1 : x (-1) = y (-1)) (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    z ∈ localStableSet (twoSidedShift A) (1 / 8) x ∩
        localUnstableSet (twoSidedShift A) (1 / 8) y ↔
      z = fun k : ℤ ↦ if 0 ≤ k then x k else y k := by
  rw [mem_inter_iff, mem_localStableSet_twoSidedShift_eighth_iff,
    mem_localUnstableSet_twoSidedShift_eighth_iff]
  refine ⟨fun ⟨hs, hu⟩ ↦ funext fun k ↦ ?_, fun hz ↦ ?_⟩
  · by_cases hk : 0 ≤ k <;> [exact (ite_eq_left hk).symm ▸ hs k (by omega);
      exact (ite_eq_right hk).symm ▸ hu k (by omega)]
  · subst hz; refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · dsimp only; by_cases hk0 : 0 ≤ k
      · exact ite_eq_left hk0
      · obtain rfl : k = -1 := by omega
        rw [ite_eq_right hk0]; exact h_neg1.symm
    · dsimp only; by_cases hk0 : 0 ≤ k
      · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rw [ite_eq_left hk0] <;> assumption
      · exact ite_eq_right hk0

private lemma localBracket_twoSidedShift_eighth_of_agree {x y : ℤ → A}
    (h_neg1 : x (-1) = y (-1)) (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    localBracket (twoSidedShift A) (1 / 8) x y = fun k : ℤ ↦ if 0 ≤ k then x k else y k :=
  (eq_localBracket_of_inter_eq_singleton
    (Set.ext fun _ ↦ (mem_inter_plaques_twoSidedShift_eighth_iff A h_neg1 h0 h1).trans
      mem_singleton_iff.symm)).symm

/-- Over discrete `A`, `(1 / 8, 1 / 8)` is a Smale bracket scale pair for `twoSidedShift A`. -/
theorem isSmaleBracketScale_twoSidedShift_eighth :
    IsSmaleBracketScale (twoSidedShift A) (1 / 8) (1 / 8) := by
  rw [isSmaleBracketScale_iff]
  refine ⟨by norm_num, le_rfl, fun x y hxy ↦ ?_, ?_⟩
  · obtain ⟨h_neg1, h0, h1⟩ := (dist_twoSidedShift_le_eighth_iff A).mp hxy.le
    exact ⟨fun k : ℤ ↦ if 0 ≤ k then x k else y k,
      (mem_inter_plaques_twoSidedShift_eighth_iff A h_neg1 h0 h1).mpr rfl,
      fun z hz ↦ (mem_inter_plaques_twoSidedShift_eighth_iff A h_neg1 h0 h1).mp hz⟩
  · have hcont : Continuous (fun p : (ℤ → A) × (ℤ → A) ↦
        fun k : ℤ ↦ if 0 ≤ k then p.1 k else p.2 k) :=
      continuous_pi fun k ↦ by
        by_cases hk : 0 ≤ k <;> simp only [hk, ite_true, ite_false]
        · exact (continuous_apply k).comp continuous_fst
        · exact (continuous_apply k).comp continuous_snd
    exact hcont.continuousOn.congr fun p hp ↦ by
      obtain ⟨h_neg1, h0, h1⟩ := (dist_twoSidedShift_le_eighth_iff A).mp hp.le
      exact localBracket_twoSidedShift_eighth_of_agree A h_neg1 h0 h1

/-- Over discrete `A`, `shiftWindowTwoCylinder A` is a clopen Markov partition at scale `1 / 8`. -/
theorem isMarkovPartition_shiftWindowTwoCylinder :
    IsMarkovPartition (twoSidedShift A) (1 / 8) (shiftWindowTwoCylinder A) := by
  rw [isMarkovPartition_iff]
  refine ⟨by norm_num, fun w ↦ ⟨?_, ?_⟩, ?_, ?_, fun w₁ w₂ x hx ↦ ?_⟩
  · refine ⟨fun k ↦ if h : -2 ≤ k ∧ k ≤ 2 then w ⟨(k + 2).toNat, by omega⟩ else w 0, fun j ↦ ?_⟩
    dsimp only; rw [dite_eq_left (by omega : -2 ≤ -2 + (j.1 : ℤ) ∧ -2 + (j.1 : ℤ) ≤ 2)]
    exact congrArg w (Fin.ext (by dsimp; omega))
  · rw [isProperMarkovRectangle_iff, isMarkovRectangle_iff]
    refine ⟨(isClopen_shiftWindowTwoCylinder A w).isClosed, ?_, fun u v hu hv ↦ ?_⟩
    · rw [interior_shiftWindowTwoCylinder,
        (isClopen_shiftWindowTwoCylinder A w).isClosed.closure_eq]
    · have h_neg1 : u (-1) = v (-1) := (hu 1).trans (hv 1).symm
      have h0 : u 0 = v 0 := (hu 2).trans (hv 2).symm
      have h1 : u 1 = v 1 := (hu 3).trans (hv 3).symm
      refine ⟨⟨fun k : ℤ ↦ if 0 ≤ k then u k else v k,
          (mem_inter_plaques_twoSidedShift_eighth_iff A h_neg1 h0 h1).mpr rfl⟩, ?_⟩
      rw [localBracket_twoSidedShift_eighth_of_agree A h_neg1 h0 h1, mem_shiftWindowTwoCylinder_iff]
      intro j; by_cases hj : 0 ≤ -2 + (j.1 : ℤ) <;>
        [exact (ite_eq_left hj).trans (hu j); exact (ite_eq_right hj).trans (hv j)]
  · ext ω; exact ⟨fun _ ↦ mem_univ ω, fun _ ↦
      mem_iUnion.mpr ⟨fun j : Fin 5 ↦ ω (-2 + (j.1 : ℤ)), fun _ ↦ rfl⟩⟩
  · intro w₁ w₂ hne
    rw [Function.onFun, interior_shiftWindowTwoCylinder, interior_shiftWindowTwoCylinder]
    exact disjoint_left.mpr fun ω h₁ h₂ ↦ hne (funext fun j ↦ (h₁ j).symm.trans (h₂ j))
  · rw [interior_shiftWindowTwoCylinder, mem_inter_iff, mem_preimage,
      interior_shiftWindowTwoCylinder] at hx
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, ⟨hys, hyR⟩, rfl⟩
      rw [mem_localStableSet_twoSidedShift_eighth_iff] at hys
      refine ⟨(mem_localStableSet_twoSidedShift_eighth_iff A).mpr fun k hk ↦ ?_, fun j ↦ ?_⟩
      · rw [twoSidedShift_apply, twoSidedShift_apply]; exact hys (k + 1) (by omega)
      · rw [twoSidedShift_apply]
        by_cases hj : j.1 = 0
        · obtain rfl : j = 0 := Fin.ext hj; simpa using (hyR 1).trans ((hx.1 1).symm.trans (hx.2 0))
        · rw [hys (-2 + (j.1 : ℤ) + 1) (by omega)]; exact hx.2 j
    · rintro _ ⟨y, ⟨hyu, hyR⟩, rfl⟩
      rw [mem_localUnstableSet_twoSidedShift_eighth_iff] at hyu
      refine ⟨(mem_localUnstableSet_twoSidedShift_eighth_iff A).mpr fun k hk ↦ ?_, fun j ↦ ?_⟩
      · rw [twoSidedShift_symm_apply]
        simpa only [twoSidedShift_apply, sub_add_cancel] using hyu (k - 1) (by omega)
      · rw [twoSidedShift_symm_apply]
        by_cases hj : j.1 = 4
        · obtain rfl : j = 4 := Fin.ext hj
          simpa using (hyR 3).trans ((hx.2 3).symm.trans (hx.1 4))
        · have hy_eq := hyu (-2 + (j.1 : ℤ) - 1) (by omega)
          rw [twoSidedShift_apply, sub_add_cancel] at hy_eq; exact hy_eq.trans (hx.1 j)

/-- Every centered `5`-symbol cylinder `shiftWindowTwoCylinder A w` has diameter `< (1 / 8) / 3`. -/
theorem dist_lt_twenty_fourth_of_mem_shiftWindowTwoCylinder (w : Fin 5 → A) {x y : ℤ → A}
    (hx : x ∈ shiftWindowTwoCylinder A w) (hy : y ∈ shiftWindowTwoCylinder A w) :
    dist x y < (1 / 8 : ℝ) / 3 :=
  lt_of_le_of_lt (dist_shiftWindowTwoCylinder_le A hx hy) (by norm_num)
end DiscreteWindow
/-- **Active non-vacuity witness**: `twoSidedShift Bool` with `shiftWindowTwoCylinder Bool`
(`c = 1 / 2`, `ε = δ = 1 / 8`) satisfies all Bowen coding and `|ι| ^ 2` fiber hypotheses. -/
theorem exists_nontrivial_bowen_markov_coding :
    ∃ (M : Type) (ms : MetricSpace M) (ι : Type) (ft : Fintype ι) (ts : TopologicalSpace ι),
      @CompactSpace M ms.toUniformSpace.toTopologicalSpace ∧ Nontrivial M ∧ Nontrivial ι ∧
      @DiscreteTopology ι ts ∧
      ∃ (c ε δ : ℝ) (f : @Homeomorph M M ms.toUniformSpace.toTopologicalSpace
        ms.toUniformSpace.toTopologicalSpace) (R : ι → Set M),
        @IsTwoSidedExpansiveWith M ms.toPseudoMetricSpace c f ∧
        @IsSmaleBracketScale M ms f ε δ ∧ 4 * ε ≤ c ∧ @IsMarkovPartition M ms ι f ε R ∧
        (∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → @dist M ms.toDist x y < δ) ∧
        (∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → @dist M ms.toDist x y < ε / 3) ∧
        Function.Surjective (@markovCodingMap M ι ms f R) ∧
        (∀ x : M, Nat.card ↥(@markovCodingMap M ι ms f R ⁻¹' {x}) ≤ @Fintype.card ι ft ^ 2) := by
  let ms : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
  have hexp : @IsTwoSidedExpansiveWith (ℤ → Bool) ms.toPseudoMetricSpace (1 / 2)
      (twoSidedShift Bool) := @isTwoSidedExpansiveWith_twoSidedShift Bool _ _
  have hscale : @IsSmaleBracketScale (ℤ → Bool) ms (twoSidedShift Bool) (1 / 8) (1 / 8) :=
    @isSmaleBracketScale_twoSidedShift_eighth Bool _ _
  have h4ε : (4 : ℝ) * (1 / 8) ≤ 1 / 2 := by norm_num
  have hpart : @IsMarkovPartition (ℤ → Bool) ms (Fin 5 → Bool) (twoSidedShift Bool) (1 / 8)
      (shiftWindowTwoCylinder Bool) := @isMarkovPartition_shiftWindowTwoCylinder Bool _ _
  have hdiam3 : ∀ w : Fin 5 → Bool, ∀ ⦃x y : ℤ → Bool⦄,
      x ∈ shiftWindowTwoCylinder Bool w → y ∈ shiftWindowTwoCylinder Bool w →
      @dist (ℤ → Bool) ms.toDist x y < (1 / 8 : ℝ) / 3 :=
    fun w _ _ hx hy ↦ @dist_lt_twenty_fourth_of_mem_shiftWindowTwoCylinder Bool _ _ w _ _ hx hy
  have hdiam : ∀ w : Fin 5 → Bool, ∀ ⦃x y : ℤ → Bool⦄,
      x ∈ shiftWindowTwoCylinder Bool w → y ∈ shiftWindowTwoCylinder Bool w →
      @dist (ℤ → Bool) ms.toDist x y < 1 / 8 :=
    fun w _ _ hx hy ↦ lt_trans (hdiam3 w hx hy) (by norm_num)
  exact ⟨ℤ → Bool, ms, Fin 5 → Bool, inferInstance, inferInstance, inferInstance,
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩,
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩,
    inferInstance, 1 / 2, 1 / 8, 1 / 8, twoSidedShift Bool, shiftWindowTwoCylinder Bool,
    hexp, hscale, h4ε, hpart, hdiam, hdiam3,
    @surjective_markovCodingMap (ℤ → Bool) (Fin 5 → Bool) ms inferInstance inferInstance
      (1 / 2) (1 / 8) (1 / 8) (twoSidedShift Bool) (shiftWindowTwoCylinder Bool)
      hexp hscale h4ε hpart hdiam,
    @card_fiber_markovCodingMap_le_sq (ℤ → Bool) (Fin 5 → Bool) ms inferInstance inferInstance
      (1 / 2) (1 / 8) (1 / 8) (twoSidedShift Bool) (shiftWindowTwoCylinder Bool)
      hexp hscale h4ε hpart hdiam hdiam3⟩

/-- Golden-mean zero-cylinder specialization recovering `GoldenMeanRel` at scale `1 / 2`. -/
theorem isMarkovPartition_and_transitionRel_goldenMeanRel :
    let _ : MetricSpace _ := twoSidedMarkovMetricSpace GoldenMeanRel
    IsSmaleBracketScale (twoSidedMarkovShift GoldenMeanRel) (1 / 2) (1 / 2) ∧
      IsMarkovPartition (twoSidedMarkovShift GoldenMeanRel) (1 / 2)
        (markovZeroCylinder GoldenMeanRel) ∧
      markovTransitionRel (twoSidedMarkovShift GoldenMeanRel)
        (markovZeroCylinder GoldenMeanRel) = GoldenMeanRel :=
  have hne := nonempty_markovZeroCylinder_of_isIrreducible
    isIrreducible_transitionMatrix_goldenMeanRel
  ⟨isSmaleBracketScale_twoSidedMarkovShift_half _, isMarkovPartition_markovZeroCylinder hne,
    markovTransitionRel_markovZeroCylinder hne⟩
end WindowTwoShiftWitness
end Dynamics
