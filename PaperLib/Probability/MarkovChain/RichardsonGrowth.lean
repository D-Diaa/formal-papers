module

public import PaperLib.Combinatorics.Young.LatticeChain
public import PaperLib.Combinatorics.Young.MultidimDiagram
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Process.MarkovChain

/-!
# Multidimensional Richardson Corner-Growth Markov Chains

Discrete-time uniform corner-growth (Richardson) Markov chains on $d$-dimensional Young diagrams
(`MultidimYoungDiagram d`) and their $2$-dimensional specialization (`YoungDiagram`), together
with the genuine Ionescu–Tulcea Markov trajectory law on `ℕ → MultidimYoungDiagram d`,
ensemble-averaged geometric observables, and concrete 2D/3D witnesses.

## Main declarations

- `MultidimYoungDiagram.richardsonTransition`, `MultidimYoungDiagram.richardsonProb`,
  `MultidimYoungDiagram.sum_addables_richardsonTransition_eq_one`,
  `MultidimYoungDiagram.sum_volume_succ_richardsonTransition_eq_one`,
  `MultidimYoungDiagram.sum_volume_eq_richardsonProb_eq_one`,
  `MultidimYoungDiagram.richardsonProb_one_unitBox`,
  `MultidimYoungDiagram.richardsonProb_two_three_ydTwoOne`.
- `YoungDiagram.richardsonTransition`, `YoungDiagram.richardsonTransition_orderIsoYoungDiagram`,
  `YoungDiagram.sum_sized_richardsonTransition_eq_one`, `YoungDiagram.richardsonProb`,
  `YoungDiagram.richardsonProb_succ`, `YoungDiagram.sum_sized_richardsonProb_eq_one`,
  `YoungDiagram.richardsonProb_three_singletonSecondRow_one`.
- `MultidimYoungDiagram.richardsonStepPMF`, `MultidimYoungDiagram.richardsonKernel`,
  `MultidimYoungDiagram.richardsonKernel_apply_singleton`,
  `MultidimYoungDiagram.richardsonPathLaw`,
  `MultidimYoungDiagram.ae_growing_chain_richardsonPathLaw`,
  `MultidimYoungDiagram.richardsonPathLaw_eval_singleton`.
- `MultidimYoungDiagram.richardsonExpectedHyperplaneProfile`,
  `MultidimYoungDiagram.richardsonExpectedDiagRayLength`,
  `MultidimYoungDiagram.richardsonExpectedHyperplaneProfile_mono_step`,
  `MultidimYoungDiagram.richardsonExpectedDiagRayLength_mono_step`,
  `MultidimYoungDiagram.richardsonExpectedDiagRayLength_anti_base`.
- `MultidimYoungDiagram.addables_unitBox_three`, `MultidimYoungDiagram.card_addables_unitBox_three`,
  `MultidimYoungDiagram.richardsonTransition_unitBox_three`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal BigOperators

/-! ### 1. Richardson uniform corner-growth transition weights on `MultidimYoungDiagram` -/

namespace MultidimYoungDiagram

section TransitionWeights

variable {d : ℕ}

/-- One-step **Richardson corner-growth transition weight** from `D` to `E`: equal to
`|D.addables|⁻¹` when `E` covers `D` by one box (`D ≤ E ∧ E.volume = D.volume + 1`),
and `0` otherwise. -/
noncomputable def richardsonTransition (D E : MultidimYoungDiagram d) : ℝ :=
  if D ≤ E ∧ E.volume = D.volume + 1 then (D.addables.card : ℝ)⁻¹ else 0

/-- Defining formula for `MultidimYoungDiagram.richardsonTransition`. -/
theorem richardsonTransition_def (D E : MultidimYoungDiagram d) :
    richardsonTransition D E =
      if D ≤ E ∧ E.volume = D.volume + 1 then (D.addables.card : ℝ)⁻¹ else 0 := rfl

/-- Every Richardson transition weight is nonnegative. -/
theorem richardsonTransition_nonneg (D E : MultidimYoungDiagram d) :
    0 ≤ richardsonTransition D E := by
  rw [richardsonTransition_def]; split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- Adding an addable cell `c` to `D` has Richardson transition weight `|D.addables|⁻¹`. -/
@[simp, grind =]
theorem richardsonTransition_addCell {D : MultidimYoungDiagram d} {c : Fin d → ℕ}
    (hc : D.IsAddable c) :
    richardsonTransition D (D.addCell c) = (D.addables.card : ℝ)⁻¹ := by
  rw [richardsonTransition_def, ite_eq_left_iff]
  exact fun h ↦ absurd ⟨D.le_addCell c, hc.volume_addCell⟩ h

/-- If `D ≤ E` and `E.volume = D.volume + 1`, then `richardsonTransition D E > 0`. -/
theorem richardsonTransition_pos_of_le_of_volume_eq {D E : MultidimYoungDiagram d}
    (hle : D ≤ E) (hvol : E.volume = D.volume + 1) : 0 < richardsonTransition D E := by
  obtain ⟨c, ⟨hcAdd, _⟩, _⟩ := (le_iff_existsUnique_addable_addCell hvol).mp hle
  rw [richardsonTransition_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hle, hvol⟩ h]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c, mem_addables.mpr hcAdd⟩))

/-- The Richardson transition weight vanishes unless `D ≤ E ∧ E.volume = D.volume + 1`. -/
theorem richardsonTransition_eq_zero_of_not_cover {D E : MultidimYoungDiagram d}
    (h : ¬ (D ≤ E ∧ E.volume = D.volume + 1)) : richardsonTransition D E = 0 := by
  rw [richardsonTransition_def, ite_eq_right_iff]; exact fun hc ↦ absurd hc h

/-- Summing `richardsonTransition D (D.addCell c)` over `c ∈ D.addables` equals `1` (`d > 0`). -/
theorem sum_addables_richardsonTransition_eq_one (hd : 0 < d) (D : MultidimYoungDiagram d) :
    ∑ c ∈ D.addables, richardsonTransition D (D.addCell c) = 1 := by
  have hpos : (D.addables.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (addables_nonempty hd D)).ne'
  rw [Finset.sum_congr rfl fun c hc ↦ richardsonTransition_addCell (mem_addables.mp hc),
    Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos]

/-- For `d > 0` and `D.volume = n`, transition weights out of `D` sum to `1` over volume `n + 1`. -/
theorem sum_volume_succ_richardsonTransition_eq_one (hd : 0 < d) {n : ℕ}
    {D : MultidimYoungDiagram d} (hD : D.volume = n) :
    ∑ E : { X : MultidimYoungDiagram d // X.volume = n + 1 }, richardsonTransition D E.1 = 1 := by
  have hrewrite :
      (∑ E : { X : MultidimYoungDiagram d // X.volume = n + 1 }, richardsonTransition D E.1) =
        ∑ E : { X : MultidimYoungDiagram d // X.volume = n + 1 },
          if D ≤ E.1 then richardsonTransition D E.1 else 0 :=
    Finset.sum_congr rfl fun E _ ↦ by
      by_cases hle : D ≤ E.1
      · simp [hle]
      · simp [hle, richardsonTransition_eq_zero_of_not_cover fun h ↦ hle h.1]
  rw [hrewrite, sum_volume_succ_ite_le_eq_sum_addables hD (richardsonTransition D),
    sum_addables_richardsonTransition_eq_one hd D]

/-- The **time-`n` Richardson marginal probability** `richardsonProb d n D` of occupying `D` after
`n` uniform corner-growth steps starting from `⊥`. -/
noncomputable def richardsonProb (d : ℕ) : ℕ → MultidimYoungDiagram d → ℝ
  | 0, E => if E = ⊥ then 1 else 0
  | n + 1, E =>
      ∑ D : { X : MultidimYoungDiagram d // X.volume = n },
        richardsonProb d n D.1 * richardsonTransition D.1 E

/-- Unfolding formula for `MultidimYoungDiagram.richardsonProb` at time `0`. -/
@[simp, grind =]
theorem richardsonProb_zero (d : ℕ) (E : MultidimYoungDiagram d) :
    richardsonProb d 0 E = if E = ⊥ then 1 else 0 := rfl

/-- Unfolding formula for `MultidimYoungDiagram.richardsonProb` at time `n + 1`. -/
theorem richardsonProb_succ (d n : ℕ) (E : MultidimYoungDiagram d) :
    richardsonProb d (n + 1) E =
      ∑ D : { X : MultidimYoungDiagram d // X.volume = n },
        richardsonProb d n D.1 * richardsonTransition D.1 E := rfl

/-- At time `0`, the Richardson distribution puts probability `1` on `⊥`. -/
theorem richardsonProb_zero_bot (d : ℕ) : richardsonProb d 0 (⊥ : MultidimYoungDiagram d) = 1 := by
  simp

/-- Every Richardson marginal probability is nonnegative. -/
theorem richardsonProb_nonneg (d n : ℕ) (E : MultidimYoungDiagram d) :
    0 ≤ richardsonProb d n E := by
  induction n generalizing E with
  | zero => rw [richardsonProb_zero]; split_ifs <;> norm_num
  | succ n ih =>
    exact Finset.sum_nonneg fun D _ ↦ mul_nonneg (ih D.1) (richardsonTransition_nonneg D.1 E)

/-- The time-`n` Richardson marginal vanishes on every diagram whose volume differs from `n`. -/
theorem richardsonProb_eq_zero_of_volume_ne {d n : ℕ} {E : MultidimYoungDiagram d}
    (hE : E.volume ≠ n) : richardsonProb d n E = 0 := by
  cases n with
  | zero => rw [richardsonProb_zero, ite_eq_right_iff]; exact fun h ↦ absurd (h ▸ volume_bot) hE
  | succ n =>
    refine Finset.sum_eq_zero fun D _ ↦ ?_
    have hnot : ¬ (D.1 ≤ E ∧ E.volume = D.1.volume + 1) :=
      fun h ↦ hE (h.2.trans (congrArg (· + 1) D.2))
    rw [richardsonTransition_eq_zero_of_not_cover hnot, mul_zero]

private theorem univ_volume_zero (d : ℕ) :
    (Finset.univ : Finset { X : MultidimYoungDiagram d // X.volume = 0 }) = {⟨⊥, volume_bot⟩} := by
  ext ⟨D, hD⟩
  simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
  refine MultidimYoungDiagram.ext (by
    rw [cells_bot, Finset.eq_empty_iff_forall_notMem]
    intro x hx; have hpos : 0 < D.volume := by rw [volume_def]; exact Finset.card_pos.mpr ⟨x, hx⟩
    omega)

/-- For `d > 0` and every `n : ℕ`, the time-`n` Richardson probabilities sum to `1`. -/
theorem sum_volume_eq_richardsonProb_eq_one {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∑ D : { X : MultidimYoungDiagram d // X.volume = n }, richardsonProb d n D.1 = 1 := by
  induction n with
  | zero => rw [univ_volume_zero, Finset.sum_singleton, richardsonProb_zero_bot]
  | succ n ih =>
    simp_rw [richardsonProb_succ]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun D _ ↦ ?_).trans ih
    rw [← Finset.mul_sum, sum_volume_succ_richardsonTransition_eq_one hd D.2, mul_one]

/-- The only addable cell of the empty $d$-dimensional Young diagram `⊥` is `0`. -/
@[simp]
theorem addables_bot (d : ℕ) : (⊥ : MultidimYoungDiagram d).addables = {0} := by
  ext c; rw [mem_addables, isAddable_def, Finset.mem_singleton]
  refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun h ↦ h ▸ ⟨notMem_bot 0,
      fun x hx ↦ absurd hx (not_lt_of_ge fun _ ↦ Nat.zero_le _)⟩⟩
  by_contra hc; exact notMem_bot 0 (hlt 0 (lt_of_le_of_ne (fun _ ↦ Nat.zero_le _) (Ne.symm hc)))

/-- At time `1`, the Richardson chain occupies `unitBox d` with probability `1`. -/
@[simp]
theorem richardsonProb_one_unitBox (d : ℕ) : richardsonProb d 1 (unitBox d) = 1 := by
  rw [richardsonProb_succ, univ_volume_zero, Finset.sum_singleton, richardsonProb_zero_bot,
    one_mul, richardsonTransition_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨bot_le, by simp⟩ h,
    addables_bot, Finset.card_singleton]; norm_num

end TransitionWeights

/-! ### 2. Explicit `unitBox` addables and 3D witness -/

section ConcreteWitnesses

private def basisCell {d : ℕ} (i : Fin d) : Fin d → ℕ := Function.update 0 i 1

private theorem isAddable_unitBox_iff {d : ℕ} {c : Fin d → ℕ} :
    (unitBox d).IsAddable c ↔ ∃ i : Fin d, c = basisCell i := by
  rw [isAddable_def]; refine ⟨fun ⟨hc0, hlt⟩ ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i : Fin d, 0 < c i := by
      by_contra h; push Not at h
      exact hc0 (mem_unitBox.mpr (funext fun i ↦ Nat.eq_zero_of_le_zero (h i)))
    have hyle : basisCell i ≤ c := fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp only [basisCell, Function.update_self]; omega
      · simp [basisCell, hk]
    refine ⟨i, ?_⟩; by_contra hne
    have hy0 := congrFun (mem_unitBox.mp (hlt (basisCell i) (lt_of_le_of_ne hyle (Ne.symm hne)))) i
    simp [basisCell] at hy0
  · rintro ⟨i, rfl⟩
    refine ⟨fun h ↦ by have := congrFun (mem_unitBox.mp h) i; simp [basisCell] at this,
      fun x hx ↦ mem_unitBox.mpr (funext fun j ↦ ?_)⟩
    by_cases hji : j = i
    · subst hji; have hle := hx.le j
      simp only [basisCell, Function.update_self, Pi.zero_apply] at hle ⊢
      by_contra hne; apply hx.ne; funext k
      by_cases hkj : k = j
      · subst hkj; simp only [basisCell, Function.update_self]; omega
      · have hk := hx.le k; simp only [basisCell, Function.update_of_ne hkj, Pi.zero_apply] at hk ⊢
        exact Nat.eq_zero_of_le_zero hk
    · have hk := hx.le j; simp only [basisCell, Function.update_of_ne hji, Pi.zero_apply] at hk ⊢
      exact Nat.eq_zero_of_le_zero hk

/-- For any dimension `d`, the addable cells of `unitBox d` are the `d` standard basis cells. -/
theorem addables_unitBox (d : ℕ) :
    (unitBox d).addables =
      Finset.univ.image (fun i : Fin d ↦ Function.update (0 : Fin d → ℕ) i 1) := by
  ext c; simp only [mem_addables, isAddable_unitBox_iff, Finset.mem_image, Finset.mem_univ,
    true_and, basisCell, eq_comm]

/-- For any dimension `d`, `unitBox d` has exactly `d` addable cells. -/
@[simp]
theorem card_addables_unitBox (d : ℕ) : (unitBox d).addables.card = d := by
  rw [addables_unitBox, Finset.card_image_of_injective _ fun i j h ↦ by
    by_contra hne; have := congrFun h i; simp [Function.update_of_ne hne] at this]
  exact Finset.card_fin d

/-- In dimension `3`, the addable cells of `unitBox 3` are `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)`. -/
theorem addables_unitBox_three :
    (unitBox 3).addables = {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} := by
  rw [addables_unitBox]; ext c
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> [left; (right; left); (right; right)] <;>
      · rw [← hi]; funext k; fin_cases k <;> rfl
  · rcases h with rfl | rfl | rfl <;>
      [exact ⟨0, by funext k; fin_cases k <;> rfl⟩;
       exact ⟨1, by funext k; fin_cases k <;> rfl⟩;
       exact ⟨2, by funext k; fin_cases k <;> rfl⟩]

/-- In dimension `3`, `unitBox 3` has exactly `3` addable cells. -/
theorem card_addables_unitBox_three : (unitBox 3).addables.card = 3 := card_addables_unitBox 3

/-- Every one-box extension of `unitBox 3` by `(1, 0, 0)`, `(0, 1, 0)`, or `(0, 0, 1)` has
Richardson transition probability `1 / 3`. -/
theorem richardsonTransition_unitBox_three {c : Fin 3 → ℕ}
    (hc : c ∈ ({![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} : Finset (Fin 3 → ℕ))) :
    richardsonTransition (unitBox 3) ((unitBox 3).addCell c) = 1 / 3 := by
  have hadd : (unitBox 3).IsAddable c := mem_addables.mp (addables_unitBox_three.symm ▸ hc)
  rw [richardsonTransition_addCell hadd, card_addables_unitBox_three]; norm_num

end ConcreteWitnesses

end MultidimYoungDiagram

/-! ### 3. 2D Richardson transition kernel and marginals on `YoungDiagram` -/

namespace YoungDiagram

/-- One-step **2D Richardson corner-growth transition weight** on `YoungDiagram`: equal to
`|μ.addables|⁻¹` when `μ ≤ ν` and `ν.card = μ.card + 1`, and `0` otherwise. -/
noncomputable def richardsonTransition (μ ν : YoungDiagram) : ℝ :=
  by classical exact if μ ≤ ν ∧ ν.card = μ.card + 1 then (μ.addables.card : ℝ)⁻¹ else 0

/-- Defining formula for `YoungDiagram.richardsonTransition`. -/
theorem richardsonTransition_def (μ ν : YoungDiagram) [Decidable (μ ≤ ν ∧ ν.card = μ.card + 1)] :
    richardsonTransition μ ν =
      if μ ≤ ν ∧ ν.card = μ.card + 1 then (μ.addables.card : ℝ)⁻¹ else 0 := by
  unfold richardsonTransition; split_ifs <;> rfl

/-- Every 2D Richardson transition weight is nonnegative. -/
theorem richardsonTransition_nonneg (μ ν : YoungDiagram) : 0 ≤ richardsonTransition μ ν := by
  classical rw [richardsonTransition_def]; split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- Adding an addable cell `c` to `μ` has Richardson transition weight `|μ.addables|⁻¹`. -/
@[simp, grind =]
theorem richardsonTransition_addCell {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsAddable c) :
    richardsonTransition μ (μ.addCell c) = (μ.addables.card : ℝ)⁻¹ := by
  classical rw [richardsonTransition_def, ite_eq_left_iff]
  exact fun h ↦ absurd ⟨μ.le_addCell c, hc.card_addCell⟩ h

/-- Compatibility of `YoungDiagram.richardsonTransition` with
`MultidimYoungDiagram.richardsonTransition` along `orderIsoYoungDiagram`. -/
theorem richardsonTransition_orderIsoYoungDiagram (D E : MultidimYoungDiagram 2) :
    richardsonTransition (MultidimYoungDiagram.orderIsoYoungDiagram D)
        (MultidimYoungDiagram.orderIsoYoungDiagram E) =
      MultidimYoungDiagram.richardsonTransition D E := by
  classical rw [richardsonTransition_def, MultidimYoungDiagram.richardsonTransition_def]
  simp only [OrderIso.le_iff_le, MultidimYoungDiagram.card_orderIsoYoungDiagram,
    MultidimYoungDiagram.addables_orderIsoYoungDiagram, Finset.card_map]

/-- Compatibility of `YoungDiagram.richardsonTransition` with
`MultidimYoungDiagram.richardsonTransition` via `orderIsoYoungDiagram.symm`. -/
theorem richardsonTransition_eq_multidim (μ ν : YoungDiagram) :
    richardsonTransition μ ν =
      MultidimYoungDiagram.richardsonTransition
        (MultidimYoungDiagram.orderIsoYoungDiagram.symm μ)
        (MultidimYoungDiagram.orderIsoYoungDiagram.symm ν) := by
  simpa using richardsonTransition_orderIsoYoungDiagram
    (MultidimYoungDiagram.orderIsoYoungDiagram.symm μ)
    (MultidimYoungDiagram.orderIsoYoungDiagram.symm ν)

/-- Every 2D Young diagram has at least one addable cell. -/
theorem addables_nonempty (μ : YoungDiagram) : μ.addables.Nonempty := by
  have h := MultidimYoungDiagram.addables_nonempty (by decide : 0 < 2)
    (MultidimYoungDiagram.orderIsoYoungDiagram.symm μ)
  have hmap := MultidimYoungDiagram.addables_orderIsoYoungDiagram
    (MultidimYoungDiagram.orderIsoYoungDiagram.symm μ)
  rw [OrderIso.apply_symm_apply] at hmap; rw [hmap]; exact h.map

/-- Summing `YoungDiagram.richardsonTransition μ (μ.addCell c)` over `c ∈ μ.addables` equals `1`. -/
theorem sum_addables_richardsonTransition_eq_one (μ : YoungDiagram) :
    ∑ c ∈ μ.addables, richardsonTransition μ (μ.addCell c) = 1 := by
  have hpos : (μ.addables.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (addables_nonempty μ)).ne'
  rw [Finset.sum_congr rfl fun c hc ↦ richardsonTransition_addCell (mem_addables.mp hc),
    Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos]

/-- For `μ : SizedYoungDiagram n`, 2D Richardson transition weights sum to `1` over size `n + 1`. -/
theorem sum_sized_richardsonTransition_eq_one {n : ℕ} (μ : SizedYoungDiagram n) :
    ∑ ν : SizedYoungDiagram (n + 1), richardsonTransition μ.1 ν.1 = 1 := by
  classical
  have hrewrite :
      (∑ ν : SizedYoungDiagram (n + 1), richardsonTransition μ.1 ν.1) =
        ∑ ν : SizedYoungDiagram (n + 1),
          if μ.1 ≤ ν.1 then richardsonTransition μ.1 ν.1 else 0 :=
    Finset.sum_congr rfl fun ν _ ↦ by
      by_cases hle : μ.1 ≤ ν.1 <;> simp [hle, richardsonTransition_def]
  rw [hrewrite, sum_card_succ_ite_le_eq_sum_addables μ (richardsonTransition μ.1),
    sum_addables_richardsonTransition_eq_one μ.1]

private def sizedEquivVolumeTwo (n : ℕ) :
    SizedYoungDiagram n ≃ { X : MultidimYoungDiagram 2 // X.volume = n } where
  toFun μ := ⟨MultidimYoungDiagram.orderIsoYoungDiagram.symm μ.1, by simp [μ.2]⟩
  invFun D := ⟨MultidimYoungDiagram.orderIsoYoungDiagram D.1, by simp [D.2]⟩
  left_inv μ := Subtype.ext (MultidimYoungDiagram.orderIsoYoungDiagram.apply_symm_apply μ.1)
  right_inv D := Subtype.ext (MultidimYoungDiagram.orderIsoYoungDiagram.symm_apply_apply D.1)

/-- The **time-`n` 2D Richardson marginal probability** on `YoungDiagram`. -/
noncomputable def richardsonProb (n : ℕ) (μ : YoungDiagram) : ℝ :=
  MultidimYoungDiagram.richardsonProb 2 n (MultidimYoungDiagram.orderIsoYoungDiagram.symm μ)

/-- Defining formula for `YoungDiagram.richardsonProb`. -/
theorem richardsonProb_def (n : ℕ) (μ : YoungDiagram) :
    richardsonProb n μ =
      MultidimYoungDiagram.richardsonProb 2 n (MultidimYoungDiagram.orderIsoYoungDiagram.symm μ) :=
  rfl

/-- At time `0`, `YoungDiagram.richardsonProb` equals `1` at `⊥` and `0` elsewhere. -/
@[simp, grind =]
theorem richardsonProb_zero (μ : YoungDiagram) :
    richardsonProb 0 μ = if μ = ⊥ then 1 else 0 := by
  rw [richardsonProb_def, MultidimYoungDiagram.richardsonProb_zero]
  have hiff : MultidimYoungDiagram.orderIsoYoungDiagram.symm μ = ⊥ ↔ μ = ⊥ := by
    rw [← OrderIso.map_bot MultidimYoungDiagram.orderIsoYoungDiagram.symm]
    exact MultidimYoungDiagram.orderIsoYoungDiagram.symm.injective.eq_iff
  simp [hiff]

/-- Forward recursion for `YoungDiagram.richardsonProb` over `SizedYoungDiagram n`. -/
theorem richardsonProb_succ (n : ℕ) (ν : YoungDiagram) :
    richardsonProb (n + 1) ν =
      ∑ μ : SizedYoungDiagram n, richardsonProb n μ.1 * richardsonTransition μ.1 ν := by
  rw [richardsonProb_def, MultidimYoungDiagram.richardsonProb_succ]
  refine (Fintype.sum_equiv (sizedEquivVolumeTwo n) _ _ fun μ ↦ ?_).symm
  rw [richardsonProb_def, richardsonTransition_eq_multidim]; rfl

/-- Every 2D Richardson marginal probability is nonnegative. -/
theorem richardsonProb_nonneg (n : ℕ) (μ : YoungDiagram) : 0 ≤ richardsonProb n μ :=
  MultidimYoungDiagram.richardsonProb_nonneg 2 n _

/-- The time-`n` 2D Richardson marginal probabilities sum to `1` over `SizedYoungDiagram n`. -/
theorem sum_sized_richardsonProb_eq_one (n : ℕ) :
    ∑ μ : SizedYoungDiagram n, richardsonProb n μ.1 = 1 := by
  rw [← MultidimYoungDiagram.sum_volume_eq_richardsonProb_eq_one (d := 2) (by decide) n]
  exact Fintype.sum_equiv (sizedEquivVolumeTwo n) _ _ fun _ ↦ rfl

private theorem sort_parts_ones_two :
    (TauCeti.Nat.Partition.ones 2).parts.sort (· ≥ ·) = [1, 1] := by
  rw [TauCeti.Nat.Partition.ones_parts, show Multiset.replicate 2 1 = 1 ::ₘ {1} by rfl,
    Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]

private theorem singletonSecondRow_one_eq_ofRowLens :
    ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1) = ofRowLens [2, 1] (by decide) := by
  refine rowLen_injective (funext fun i ↦ ?_)
  match i with
  | 0 => rw [rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; exact
      (rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨0, by decide⟩).symm
  | 1 => rw [rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; exact
      (rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨1, by decide⟩).symm
  | i + 2 =>
    rw [rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
    symm; by_contra hne
    have hmem := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
    rw [mem_ofRowLens] at hmem; simp at hmem

private theorem addables_indiscrete_two :
    (ofPartition (Nat.Partition.indiscrete 2)).addables = {(0, 2), (1, 0)} := by
  ext ⟨i, j⟩; rw [mem_addables, isAddable_iff_rowLen]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, rowLen_ofPartition,
    Nat.Partition.indiscrete_parts (by decide : 2 ≠ 0), Multiset.sort_singleton]
  match i with | 0 => simp | 1 => simp; omega | i + 2 => simp

private theorem addables_ones_two :
    (ofPartition (TauCeti.Nat.Partition.ones 2)).addables = {(0, 1), (2, 0)} := by
  ext ⟨i, j⟩; rw [mem_addables, isAddable_iff_rowLen]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    rowLen_ofPartition, sort_parts_ones_two]
  match i with | 0 => simp | 1 => simp; omega | 2 => simp | i + 3 => simp

private theorem sizedYoungDiagram_two_eq (μ : SizedYoungDiagram 2) :
    μ = ⟨ofPartition (Nat.Partition.indiscrete 2), card_ofPartition _⟩ ∨
      μ = ⟨ofPartition (TauCeti.Nat.Partition.ones 2), card_ofPartition _⟩ := by
  have hcol : μ.1.colLen 0 ≤ 2 := by
    have hle := μ.1.rowLen_zero_add_colLen_zero_le
    have hpos : 0 < μ.1.rowLen 0 := by
      by_contra h0
      have hbot : μ.1 = ⊥ := rowLen_injective (funext fun i ↦ by
        have := μ.1.rowLen_anti 0 i (Nat.zero_le i); simp; omega)
      have hcard := μ.2; rw [hbot] at hcard; simp [YoungDiagram.card] at hcard
    omega
  have hsum := μ.1.card_eq_sum_range_rowLen hcol
  rw [μ.2, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hanti := μ.1.rowLen_anti 0 1 (by decide)
  have hge : ∀ k ≥ 2, μ.1.rowLen k = 0 := fun k hk ↦ rowLen_eq_zero_of_colLen_le (hcol.trans hk)
  rcases (show (μ.1.rowLen 0 = 2 ∧ μ.1.rowLen 1 = 0) ∨
      (μ.1.rowLen 0 = 1 ∧ μ.1.rowLen 1 = 1) by omega) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; refine Subtype.ext (rowLen_injective (funext fun i ↦ ?_))
    rw [rowLen_ofPartition, Nat.Partition.indiscrete_parts (by decide : 2 ≠ 0)]
    match i with | 0 => simp [h0] | 1 => simp [h1] | i + 2 => simp [hge (i + 2) (by omega)]
  · right; refine Subtype.ext (rowLen_injective (funext fun i ↦ ?_))
    rw [rowLen_ofPartition, sort_parts_ones_two]
    match i with | 0 => exact h0 | 1 => exact h1 | i + 2 => simp [hge (i + 2) (by omega)]

private theorem sizedYoungDiagram_one_eq (μ : SizedYoungDiagram 1) :
    μ = ⟨MultidimYoungDiagram.orderIsoYoungDiagram (MultidimYoungDiagram.unitBox 2), by simp⟩ := by
  refine Subtype.ext (YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_))
  rw [mem_cells, mem_cells, MultidimYoungDiagram.mem_orderIsoYoungDiagram,
    MultidimYoungDiagram.mem_unitBox]
  refine ⟨fun hij ↦ ?_, fun h0 ↦ ?_⟩
  · have h00 : (0, 0) ∈ μ.1 := μ.1.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij
    have hcard : μ.1.cells = {(0, 0)} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h00) (by simp [μ.2])).symm
    have hmem : (i, j) ∈ μ.1.cells := hij
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp (hcard ▸ hmem))
    funext k; fin_cases k <;> rfl
  · have hi : i = 0 := congrFun h0 0; have hj : j = 0 := congrFun h0 1; subst hi; subst hj
    have hpos : 0 < μ.1.cells.card := by rw [← YoungDiagram.card, μ.2]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    exact μ.1.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) hc

private theorem richardsonProb_two_of_card_two {ν : YoungDiagram} (hcard : ν.card = 2)
    (h00 : (0, 0) ∈ ν) : richardsonProb 2 ν = 1 / 2 := by
  classical
  rw [richardsonProb_succ]
  have hfin : (Finset.univ : Finset (SizedYoungDiagram 1)) =
      {⟨MultidimYoungDiagram.orderIsoYoungDiagram (MultidimYoungDiagram.unitBox 2), by simp⟩} := by
    ext μ; simp [sizedYoungDiagram_one_eq μ]
  have hle : MultidimYoungDiagram.orderIsoYoungDiagram (MultidimYoungDiagram.unitBox 2) ≤ ν :=
    fun ⟨i, j⟩ hij ↦ by
      rw [MultidimYoungDiagram.mem_orderIsoYoungDiagram, MultidimYoungDiagram.mem_unitBox] at hij
      have hi : i = 0 := congrFun hij 0; have hj : j = 0 := congrFun hij 1
      subst hi; subst hj; exact h00
  rw [hfin, Finset.sum_singleton, richardsonProb_def, OrderIso.symm_apply_apply,
    MultidimYoungDiagram.richardsonProb_one_unitBox, one_mul, richardsonTransition_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hle, by simp [hcard]⟩ h,
    MultidimYoungDiagram.addables_orderIsoYoungDiagram, Finset.card_map,
    MultidimYoungDiagram.card_addables_unitBox]; norm_num

/-- At time `n = 3`, the 2D Richardson growth chain occupies the hook shape `(2, 1)`
(`TauCeti.Nat.Partition.singletonSecondRow 1`) with probability `1 / 2`. -/
theorem richardsonProb_three_singletonSecondRow_one :
    richardsonProb 3 (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) = 1 / 2 := by
  classical
  set Λ := ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
  let d20 : SizedYoungDiagram 2 := ⟨ofPartition (Nat.Partition.indiscrete 2), card_ofPartition _⟩
  let d11 : SizedYoungDiagram 2 := ⟨ofPartition (TauCeti.Nat.Partition.ones 2), card_ofPartition _⟩
  have hne : d20 ≠ d11 := fun h ↦ by
    have hc := congrArg (fun x : SizedYoungDiagram 2 ↦ x.1.colLen 0) h
    simp only [d20, d11, colLen_zero_ofPartition,
      Nat.Partition.indiscrete_parts (by decide : 2 ≠ 0), TauCeti.Nat.Partition.ones_parts] at hc
    simp at hc
  have hfin : (Finset.univ : Finset (SizedYoungDiagram 2)) = {d20, d11} := by
    ext μ; simpa using sizedYoungDiagram_two_eq μ
  have hle20 : d20.1 ≤ Λ := le_iff_forall_rowLen_le.mpr fun i ↦ by
    rw [rowLen_ofPartition, rowLen_ofPartition, Nat.Partition.indiscrete_parts (by decide : 2 ≠ 0),
      Multiset.sort_singleton, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
    match i with | 0 => decide | i + 1 => simp
  have hle11 : d11.1 ≤ Λ := le_iff_forall_rowLen_le.mpr fun i ↦ by
    rw [rowLen_ofPartition, rowLen_ofPartition, sort_parts_ones_two,
      TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
    match i with | 0 => decide | 1 => decide | i + 2 => simp
  have h00_20 : (0, 0) ∈ d20.1 := mem_iff_lt_rowLen.mpr (by
    rw [rowLen_ofPartition, Nat.Partition.indiscrete_parts (by decide : 2 ≠ 0),
      Multiset.sort_singleton]; decide)
  have h00_11 : (0, 0) ∈ d11.1 := mem_iff_lt_rowLen.mpr (by
    rw [rowLen_ofPartition, sort_parts_ones_two]; decide)
  rw [richardsonProb_succ, hfin, Finset.sum_pair hne,
    richardsonProb_two_of_card_two d20.2 h00_20, richardsonProb_two_of_card_two d11.2 h00_11,
    richardsonTransition_def, richardsonTransition_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hle20, by rw [d20.2, card_ofPartition]⟩ h,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hle11, by rw [d11.2, card_ofPartition]⟩ h,
    addables_indiscrete_two, addables_ones_two]; norm_num

end YoungDiagram

namespace MultidimYoungDiagram

/-- At dimension `d = 2` and time `n = 3`, the multidimensional Richardson growth chain occupies
`ydTwoOne` with probability `1 / 2`. -/
theorem richardsonProb_two_three_ydTwoOne : richardsonProb 2 3 ydTwoOne = 1 / 2 := by
  have h := YoungDiagram.richardsonProb_three_singletonSecondRow_one
  rw [YoungDiagram.richardsonProb_def, YoungDiagram.singletonSecondRow_one_eq_ofRowLens,
    ← orderIsoYoungDiagram_ydTwoOne, OrderIso.symm_apply_apply] at h
  exact h

/-! ### 4. Genuine Ionescu–Tulcea Richardson Markov path law on `ℕ → MultidimYoungDiagram d` -/

section MarkovPathLaw

/-- Discrete measurable space structure on `MultidimYoungDiagram d` (all subsets measurable). -/
instance instMeasurableSpace (d : ℕ) : MeasurableSpace (MultidimYoungDiagram d) := ⊤

/-- Every subset of `MultidimYoungDiagram d` is measurable under the discrete σ-algebra. -/
instance instDiscreteMeasurableSpace (d : ℕ) : DiscreteMeasurableSpace (MultidimYoungDiagram d) :=
  ⟨fun _ ↦ trivial⟩

/-- Every $d$-dimensional Young diagram is determined by its finite set of cells in `Fin d → ℕ`,
so `MultidimYoungDiagram d` is countable. -/
instance instCountable (d : ℕ) : Countable (MultidimYoungDiagram d) :=
  Function.Injective.countable (f := MultidimYoungDiagram.cells) fun _ _ h ↦
    MultidimYoungDiagram.ext h

/-- The **Richardson one-step transition PMF** out of `D : MultidimYoungDiagram d` (`0 < d`),
supported uniformly on `{D.addCell c | c ∈ D.addables}`. -/
noncomputable def richardsonStepPMF (d : ℕ) (hd : 0 < d) (D : MultidimYoungDiagram d) :
    PMF (MultidimYoungDiagram d) :=
  PMF.ofFinset (fun E ↦ ENNReal.ofReal (richardsonTransition D E))
    (D.addables.image D.addCell)
    (by
      have hinj : Set.InjOn D.addCell (D.addables : Set (Fin d → ℕ)) := fun c₁ hc₁ c₂ hc₂ h ↦ by
        obtain ⟨_, _, huniq⟩ :=
          (le_iff_existsUnique_addable_addCell (mem_addables.mp hc₁).volume_addCell).mp
            (D.le_addCell c₁)
        exact (huniq c₁ ⟨mem_addables.mp hc₁, rfl⟩).trans (huniq c₂ ⟨mem_addables.mp hc₂, h⟩).symm
      rw [Finset.sum_image hinj,
        ← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ richardsonTransition_nonneg D (D.addCell c),
        sum_addables_richardsonTransition_eq_one hd D, ENNReal.ofReal_one])
    (fun E hE ↦ by
      have hnot : ¬ (D ≤ E ∧ E.volume = D.volume + 1) := fun ⟨hle, hvol⟩ ↦ by
        obtain ⟨c, ⟨hcAdd, hcEq⟩, _⟩ := (le_iff_existsUnique_addable_addCell hvol).mp hle
        exact hE (Finset.mem_image.mpr ⟨c, mem_addables.mpr hcAdd, hcEq.symm⟩)
      rw [richardsonTransition_eq_zero_of_not_cover hnot, ENNReal.ofReal_zero])

/-- The **Richardson one-step Markov transition kernel** on `MultidimYoungDiagram d` (`0 < d`),
assigning equal probability `|D.addables|⁻¹` to each one-box extension `D.addCell c`. -/
noncomputable def richardsonKernel (d : ℕ) (hd : 0 < d) :
    Kernel (MultidimYoungDiagram d) (MultidimYoungDiagram d) where
  toFun D := (richardsonStepPMF d hd D).toMeasure
  measurable' := measurable_of_countable _

/-- Evaluation of `richardsonKernel d hd` on any set `s`. -/
theorem richardsonKernel_apply_set (d : ℕ) (hd : 0 < d) (D : MultidimYoungDiagram d)
    (s : Set (MultidimYoungDiagram d)) :
    richardsonKernel d hd D s =
      ∑' E, s.indicator (fun E ↦ ENNReal.ofReal (richardsonTransition D E)) E :=
  PMF.toMeasure_ofFinset_apply _ _ s MeasurableSet.of_discrete

/-- The Richardson transition kernel evaluates at any singleton `{E}` to
`ENNReal.ofReal (richardsonTransition D E)`. -/
@[simp, grind =]
theorem richardsonKernel_apply_singleton (d : ℕ) (hd : 0 < d) (D E : MultidimYoungDiagram d) :
    richardsonKernel d hd D {E} = ENNReal.ofReal (richardsonTransition D E) :=
  PMF.toMeasure_apply_singleton (richardsonStepPMF d hd D) E (measurableSet_singleton E)

/-- For every `d > 0`, `richardsonKernel d hd` is a Markov kernel. -/
instance instIsMarkovKernelRichardsonKernel (d : ℕ) (hd : 0 < d) :
    IsMarkovKernel (richardsonKernel d hd) :=
  ⟨fun D ↦ PMF.toMeasure.isProbabilityMeasure (richardsonStepPMF d hd D)⟩

/-- The **Ionescu–Tulcea Richardson Markov path law** on `ℕ → MultidimYoungDiagram d`, started
deterministically from `⊥`. -/
noncomputable def richardsonPathLaw (d : ℕ) (hd : 0 < d) : Measure (ℕ → MultidimYoungDiagram d) :=
  markovChainLaw (Measure.dirac (⊥ : MultidimYoungDiagram d)) (richardsonKernel d hd)

/-- Unfolding formula for `MultidimYoungDiagram.richardsonPathLaw`. -/
theorem richardsonPathLaw_def (d : ℕ) (hd : 0 < d) :
    richardsonPathLaw d hd =
      markovChainLaw (Measure.dirac (⊥ : MultidimYoungDiagram d)) (richardsonKernel d hd) := rfl

/-- The Richardson Markov path law is a probability measure on `ℕ → MultidimYoungDiagram d`. -/
instance instIsProbabilityMeasureRichardsonPathLaw (d : ℕ) (hd : 0 < d) :
    IsProbabilityMeasure (richardsonPathLaw d hd) := by
  rw [richardsonPathLaw_def]; infer_instance

/-- Under `richardsonKernel d hd D`, the next diagram almost surely covers `D` by one box. -/
theorem ae_cover_richardsonKernel (d : ℕ) (hd : 0 < d) (D : MultidimYoungDiagram d) :
    ∀ᵐ E ∂(richardsonKernel d hd D), D ≤ E ∧ E.volume = D.volume + 1 := by
  rw [ae_iff, richardsonKernel_apply_set, tsum_eq_zero_iff]
  intro E; by_cases hcov : D ≤ E ∧ E.volume = D.volume + 1 <;>
    simp [hcov, richardsonTransition_eq_zero_of_not_cover]

/-- Almost every trajectory under `richardsonPathLaw d hd` starts at `⊥` and grows by adding one
box at every step (`ω n ≤ ω (n + 1)` and `(ω (n + 1)).volume = (ω n).volume + 1`). -/
theorem ae_growing_chain_richardsonPathLaw (d : ℕ) (hd : 0 < d) :
    ∀ᵐ ω ∂(richardsonPathLaw d hd),
      ω 0 = ⊥ ∧ ∀ n : ℕ, ω n ≤ ω (n + 1) ∧ (ω (n + 1)).volume = (ω n).volume + 1 := by
  have h0 : ∀ᵐ ω ∂(richardsonPathLaw d hd), ω 0 = ⊥ :=
    markovChainLaw_dirac_ae_apply_zero (richardsonKernel d hd) ⊥
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂(richardsonPathLaw d hd),
      ω n ≤ ω (n + 1) ∧ (ω (n + 1)).volume = (ω n).volume + 1 := fun n ↦ by
    have hcomp : ∀ᵐ q ∂((richardsonPathLaw d hd).map fun ω ↦ (ω n, ω (n + 1))),
        q.1 ≤ q.2 ∧ q.2.volume = q.1.volume + 1 := by
      rw [richardsonPathLaw_def, markovChainLaw_map_pair_succ,
        Measure.ae_compProd_iff MeasurableSet.of_discrete]
      exact Filter.Eventually.of_forall fun D ↦ ae_cover_richardsonKernel d hd D
    exact ae_of_ae_map
      ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))).aemeasurable hcomp
  filter_upwards [h0, ae_all_iff.mpr hstep] with ω hω0 hωstep
  exact ⟨hω0, hωstep⟩

/-- Under `richardsonPathLaw d hd`, at every time `n` the occupied diagram almost surely has
volume `n`. -/
theorem ae_volume_eq_richardsonPathLaw (d : ℕ) (hd : 0 < d) :
    ∀ᵐ ω ∂(richardsonPathLaw d hd), ∀ n : ℕ, (ω n).volume = n := by
  filter_upwards [ae_growing_chain_richardsonPathLaw d hd] with ω ⟨h0, hstep⟩ n
  induction n with | zero => simp [h0] | succ n ih => rw [(hstep n).2, ih]

/-- **Marginal law identification**: the time-`n` singleton probability under `richardsonPathLaw`
equals `ENNReal.ofReal (richardsonProb d n E)`. -/
theorem richardsonPathLaw_eval_singleton (d : ℕ) (hd : 0 < d) (n : ℕ)
    (E : MultidimYoungDiagram d) :
    richardsonPathLaw d hd {ω | ω n = E} = ENNReal.ofReal (richardsonProb d n E) := by
  induction n generalizing E with
  | zero =>
    have hpre : (fun ω : ℕ → MultidimYoungDiagram d ↦ ω 0) ⁻¹' {E} = {ω | ω 0 = E} := rfl
    rw [richardsonPathLaw_def, ← hpre,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton E),
      markovChainLaw_map_eval_zero, Measure.dirac_apply' _ (measurableSet_singleton E),
      richardsonProb_zero]
    by_cases hE : E = ⊥ <;> simp [hE, Ne.symm]
  | succ n ih =>
    have hpre : (fun ω : ℕ → MultidimYoungDiagram d ↦ ω (n + 1)) ⁻¹' {E} =
        {ω | ω (n + 1) = E} := rfl
    rw [richardsonPathLaw_def, ← hpre,
      ← Measure.map_apply (measurable_pi_apply (n + 1)) (measurableSet_singleton E),
      markovChainLaw_map_eval_succ,
      Measure.bind_apply (measurableSet_singleton E) (richardsonKernel d hd).aemeasurable,
      lintegral_countable']
    have hterm : ∀ D : MultidimYoungDiagram d,
        richardsonKernel d hd D {E} * ((richardsonPathLaw d hd).map fun x ↦ x n) {D} =
          ENNReal.ofReal (richardsonProb d n D * richardsonTransition D E) := fun D ↦ by
      rw [richardsonKernel_apply_singleton,
        Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton D)]
      change ENNReal.ofReal (richardsonTransition D E) * richardsonPathLaw d hd {ω | ω n = D} = _
      rw [ih D, mul_comm, ← ENNReal.ofReal_mul (richardsonProb_nonneg d n D)]
    simp_rw [← richardsonPathLaw_def, hterm]
    rw [tsum_eq_sum (s :=
        (Finset.univ : Finset { X : MultidimYoungDiagram d // X.volume = n }).image Subtype.val)]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h), richardsonProb_succ,
        ENNReal.ofReal_sum_of_nonneg fun D _ ↦
          mul_nonneg (richardsonProb_nonneg d n D.1) (richardsonTransition_nonneg D.1 E)]
    · intro D hD
      have hne : D.volume ≠ n := fun hvol ↦
        hD (Finset.mem_image.mpr ⟨⟨D, hvol⟩, Finset.mem_univ _, rfl⟩)
      rw [richardsonProb_eq_zero_of_volume_ne hne, zero_mul, ENNReal.ofReal_zero]

/-! ### 5. Ensemble expectations of hyperplane profiles and diagonal-ray lengths -/

private theorem richardsonExpected_mono_step_of_mono {d : ℕ} (hd : 0 < d) (n : ℕ)
    (f : MultidimYoungDiagram d → ℝ) (hf : ∀ ⦃D E : MultidimYoungDiagram d⦄, D ≤ E → f D ≤ f E) :
    (∑ D : { X : MultidimYoungDiagram d // X.volume = n }, richardsonProb d n D.1 * f D.1) ≤
      ∑ E : { X : MultidimYoungDiagram d // X.volume = n + 1 },
        richardsonProb d (n + 1) E.1 * f E.1 := by
  simp_rw [richardsonProb_succ, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun D _ ↦ ?_
  calc
    richardsonProb d n D.1 * f D.1
      = ∑ E : { X : MultidimYoungDiagram d // X.volume = n + 1 },
          richardsonProb d n D.1 * richardsonTransition D.1 E.1 * f D.1 := by
        rw [← mul_one (richardsonProb d n D.1 * f D.1),
          ← sum_volume_succ_richardsonTransition_eq_one hd D.2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun E _ ↦ by ring
    _ ≤ ∑ E : { X : MultidimYoungDiagram d // X.volume = n + 1 },
          richardsonProb d n D.1 * richardsonTransition D.1 E.1 * f E.1 :=
        Finset.sum_le_sum fun E _ ↦ by
          by_cases hle : D.1 ≤ E.1
          · exact mul_le_mul_of_nonneg_left (hf hle)
              (mul_nonneg (richardsonProb_nonneg d n D.1) (richardsonTransition_nonneg D.1 E.1))
          · simp [richardsonTransition_eq_zero_of_not_cover fun h ↦ hle h.1]

/-- The **time-`n` expected hyperplane profile** of the $d$-dimensional Richardson ensemble. -/
noncomputable def richardsonExpectedHyperplaneProfile (d n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ D : { X : MultidimYoungDiagram d // X.volume = n },
    richardsonProb d n D.1 * D.1.hyperplaneProfile u

/-- Defining formula for `MultidimYoungDiagram.richardsonExpectedHyperplaneProfile`. -/
theorem richardsonExpectedHyperplaneProfile_def (d n : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    richardsonExpectedHyperplaneProfile d n u =
      ∑ D : { X : MultidimYoungDiagram d // X.volume = n },
        richardsonProb d n D.1 * D.1.hyperplaneProfile u := rfl

@[simp] theorem richardsonExpectedHyperplaneProfile_zero (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    richardsonExpectedHyperplaneProfile d 0 u = 0 := by
  rw [richardsonExpectedHyperplaneProfile_def, univ_volume_zero, Finset.sum_singleton,
    hyperplaneProfile_bot, mul_zero]

/-- For `d > 0`, the expected Richardson hyperplane profile is everywhere nonnegative. -/
theorem richardsonExpectedHyperplaneProfile_nonneg {d : ℕ} (hd : 0 < d) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) : 0 ≤ richardsonExpectedHyperplaneProfile d n u :=
  Finset.sum_nonneg fun D _ ↦
    mul_nonneg (richardsonProb_nonneg d n D.1) (hyperplaneProfile_nonneg hd D.1 u)

/-- **One-step growth monotonicity** of the expected Richardson hyperplane profile. -/
theorem richardsonExpectedHyperplaneProfile_mono_step {d : ℕ} (hd : 0 < d) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    richardsonExpectedHyperplaneProfile d n u ≤
      richardsonExpectedHyperplaneProfile d (n + 1) u :=
  richardsonExpected_mono_step_of_mono hd n (fun D ↦ D.hyperplaneProfile u)
    fun _ _ h ↦ hyperplaneProfile_mono hd h u

/-- The expected Richardson hyperplane profile is monotone in the step count `n`. -/
theorem richardsonExpectedHyperplaneProfile_mono {d : ℕ} (hd : 0 < d)
    (u : EuclideanSpace ℝ (Fin d)) :
    Monotone (fun n ↦ richardsonExpectedHyperplaneProfile d n u) :=
  monotone_nat_of_le_succ fun n ↦ richardsonExpectedHyperplaneProfile_mono_step hd n u

/-- The **time-`n` expected discrete diagonal-ray length** of the $d$-dimensional Richardson
growth ensemble starting at `b : Fin d → ℕ`. -/
noncomputable def richardsonExpectedDiagRayLength (d n : ℕ) (b : Fin d → ℕ) : ℝ :=
  averageDiagRayLength (Finset.univ : Finset { X : MultidimYoungDiagram d // X.volume = n })
    (fun D ↦ richardsonProb d n D.1) Subtype.val b

/-- Defining formula for `MultidimYoungDiagram.richardsonExpectedDiagRayLength`. -/
theorem richardsonExpectedDiagRayLength_def (d n : ℕ) (b : Fin d → ℕ) :
    richardsonExpectedDiagRayLength d n b =
      ∑ D : { X : MultidimYoungDiagram d // X.volume = n },
        richardsonProb d n D.1 * (D.1.diagRayLength b : ℝ) :=
  averageDiagRayLength_def _ _ _ _

@[simp] theorem richardsonExpectedDiagRayLength_zero (d : ℕ) (b : Fin d → ℕ) :
    richardsonExpectedDiagRayLength d 0 b = 0 := by
  rw [richardsonExpectedDiagRayLength_def, univ_volume_zero, Finset.sum_singleton,
    diagRayLength_bot, Nat.cast_zero, mul_zero]

/-- The expected Richardson discrete diagonal-ray length is everywhere nonnegative. -/
theorem richardsonExpectedDiagRayLength_nonneg (d n : ℕ) (b : Fin d → ℕ) :
    0 ≤ richardsonExpectedDiagRayLength d n b := by
  rw [richardsonExpectedDiagRayLength_def]
  exact Finset.sum_nonneg fun D _ ↦ mul_nonneg (richardsonProb_nonneg d n D.1) (Nat.cast_nonneg _)

/-- **One-step growth monotonicity** of the expected Richardson diagonal-ray length. -/
theorem richardsonExpectedDiagRayLength_mono_step {d : ℕ} (hd : 0 < d) (n : ℕ)
    (b : Fin d → ℕ) :
    richardsonExpectedDiagRayLength d n b ≤ richardsonExpectedDiagRayLength d (n + 1) b := by
  rw [richardsonExpectedDiagRayLength_def, richardsonExpectedDiagRayLength_def]
  exact richardsonExpected_mono_step_of_mono hd n (fun D ↦ (D.diagRayLength b : ℝ))
    fun _ _ h ↦ Nat.cast_le.mpr (diagRayLength_mono hd h b)

/-- The expected Richardson discrete diagonal-ray length is monotone in the step count `n`. -/
theorem richardsonExpectedDiagRayLength_mono {d : ℕ} (hd : 0 < d) (b : Fin d → ℕ) :
    Monotone (fun n ↦ richardsonExpectedDiagRayLength d n b) :=
  monotone_nat_of_le_succ fun n ↦ richardsonExpectedDiagRayLength_mono_step hd n b

/-- **Antitonicity in the basepoint** for the expected Richardson discrete diagonal-ray length. -/
theorem richardsonExpectedDiagRayLength_anti_base {d : ℕ} (hd : 0 < d) (n : ℕ)
    {b₁ b₂ : Fin d → ℕ} (hb : b₁ ≤ b₂) :
    richardsonExpectedDiagRayLength d n b₂ ≤ richardsonExpectedDiagRayLength d n b₁ := by
  rw [richardsonExpectedDiagRayLength_def, richardsonExpectedDiagRayLength_def]
  refine Finset.sum_le_sum fun D _ ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (richardsonProb_nonneg d n D.1)
  rw [diagRayLength_def, diagRayLength_def]
  refine Finset.card_le_card fun k hk ↦ ?_
  rw [mem_diagRaySlice hd] at hk ⊢
  exact D.1.mem_of_le (fun i ↦ Nat.add_le_add_right (hb i) k) hk

end MarkovPathLaw

end MultidimYoungDiagram
