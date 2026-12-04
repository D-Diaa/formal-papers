module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Unit-Processing-Time No-Wait Job-Shop Scheduling

This module develops foundational theory for unit-processing-time no-wait job-shop scheduling
($J_m \mid p_{i, j} = 1, \mathrm{nwt} \mid C_{\max}$) over an arbitrary job index type `ι` and
`m : ℕ` machines: discrete and continuous-time schedule predicates, pairwise offset compatibility,
floor rounding from real-valued to integer schedules, time-reversal duality, machine-load and
identical-route makespan bounds, closed-form optimal makespan for simple identical-route flow
shops, and an injective finite-alphabet encoding of the canonical decision language compatible
with `PaperLib.Computability.Complexity.KarpReduction`.

## Main declarations

- **Schedule and makespan predicates**: `Scheduling.IsNoWaitNatSchedule`,
  `Scheduling.IsNoWaitRealSchedule`, `Scheduling.MeetsNatMakespan`,
  `Scheduling.MeetsRealMakespan`, `Scheduling.IsNoWaitOffset`, together with `_def`/`_iff` APIs,
  unit-interval disjointness equivalences `Scheduling.disjoint_Ico_unit_iff` and
  `Scheduling.disjoint_Ico_unit_iff_abs`, equivalence/shift invariances, and time-reversal duality
  (`Scheduling.exists_isNoWaitNatSchedule_reverse_iff`).
- **Real-to-integer floor rounding**: `Scheduling.IsNoWaitRealSchedule.floor`,
  `Scheduling.MeetsRealMakespan.floor`, `Scheduling.MeetsRealMakespan.floor_real`,
  `Scheduling.IsNoWaitNatSchedule.ofNatCast`, `Scheduling.MeetsNatMakespan.ofNatCast`,
  `Scheduling.exists_isNoWaitRealSchedule_iff_nat`, and
  `Scheduling.exists_isNoWaitRealSchedule_iff_nat_floor`.
- **Makespan bounds and identical-route flow shops**: `Scheduling.MeetsNatMakespan.sum_count_le`,
  `Scheduling.exists_isNoWaitNatSchedule_sum_length`,
  `Scheduling.IsNoWaitNatSchedule.identical_lower_bound`,
  `Scheduling.exists_isNoWaitNatSchedule_identical_nodup_iff`,
  `Scheduling.exists_isNoWaitRealSchedule_identical_nodup_iff`,
  `Scheduling.exists_isNoWaitNatSchedule_identical_mul`, and the non-nodup sharpness
  counterexample `Scheduling.not_exists_isNoWaitNatSchedule_revisit_three` /
  `Scheduling.exists_isNoWaitNatSchedule_revisit_iff`.
- **Canonical decision language and encoding**: `Scheduling.NoWaitDecision`,
  `Scheduling.noWaitLanguage`, `Scheduling.encodeNoWaitDecision`,
  `Scheduling.encodeNoWaitDecision_length`, `Scheduling.encodeNoWaitDecision_injective`,
  general non-degeneracy (`Scheduling.noWaitLanguage_ne_empty`,
  `Scheduling.noWaitLanguage_ne_univ`), and concrete three-machine (`J_3`) positive and negative
  witnesses (`Scheduling.noWaitLanguage_three_ne_empty`, `Scheduling.noWaitLanguage_three_ne_univ`).
-/

@[expose] public section

namespace Scheduling

/-! ### Unit-interval disjointness and no-wait schedule predicates -/

/-- Two unit half-open real intervals `[x, x + 1)` and `[y, y + 1)` are disjoint if and only if
one lies completely to the left of the other. -/
theorem disjoint_Ico_unit_iff (x y : ℝ) :
    Disjoint (Set.Ico x (x + 1)) (Set.Ico y (y + 1)) ↔ x + 1 ≤ y ∨ y + 1 ≤ x := by
  constructor
  · intro hdisj
    by_contra h
    push Not at h
    rcases h with ⟨hxy, hyx⟩
    have hmem : max x y ∈ Set.Ico x (x + 1) ∩ Set.Ico y (y + 1) :=
      ⟨⟨le_max_left x y, max_lt (by linarith) hxy⟩, ⟨le_max_right x y, max_lt hyx (by linarith)⟩⟩
    exact Set.disjoint_left.mp hdisj hmem.1 hmem.2
  · intro h
    rw [Set.disjoint_left]
    intro z hzx hzy
    rcases h with hle | hle <;> linarith [hzx.1, hzx.2, hzy.1, hzy.2]

/-- Two unit half-open real intervals `[x, x + 1)` and `[y, y + 1)` are disjoint if and only if
their left endpoints are separated by at least `1`. -/
theorem disjoint_Ico_unit_iff_abs (x y : ℝ) :
    Disjoint (Set.Ico x (x + 1)) (Set.Ico y (y + 1)) ↔ 1 ≤ |x - y| := by
  rw [disjoint_Ico_unit_iff, le_abs]
  constructor <;> rintro (h | h) <;> [exact Or.inr (by linarith); exact Or.inl (by linarith);
    exact Or.inr (by linarith); exact Or.inl (by linarith)]

section SchedulePredicates

variable {ι κ : Type*} {m : ℕ}

/-- A discrete start-time assignment `s : ι → ℕ` is a unit-processing-time no-wait job-shop
schedule for `routes` if no two distinct jobs occupy the same machine at the same integer unit
time slot. -/
def IsNoWaitNatSchedule (routes : ι → List (Fin m)) (s : ι → ℕ) : Prop :=
  ∀ (i j : ι) (p : Fin (routes i).length) (q : Fin (routes j).length),
    i ≠ j → (routes i)[p] = (routes j)[q] → s i + p.1 ≠ s j + q.1

/-- Definitional unfolding of `Scheduling.IsNoWaitNatSchedule`. -/
lemma isNoWaitNatSchedule_def (routes : ι → List (Fin m)) (s : ι → ℕ) :
    IsNoWaitNatSchedule routes s =
      (∀ (i j : ι) (p : Fin (routes i).length) (q : Fin (routes j).length),
        i ≠ j → (routes i)[p] = (routes j)[q] → s i + p.1 ≠ s j + q.1) := rfl

/-- Equivalence characterization of `Scheduling.IsNoWaitNatSchedule`. -/
@[simp, grind =]
lemma isNoWaitNatSchedule_iff {routes : ι → List (Fin m)} {s : ι → ℕ} :
    IsNoWaitNatSchedule routes s ↔
      ∀ (i j : ι) (p : Fin (routes i).length) (q : Fin (routes j).length),
        i ≠ j → (routes i)[p] = (routes j)[q] → s i + p.1 ≠ s j + q.1 := Iff.rfl

/-- A continuous start-time assignment `s : ι → ℝ` is a unit-processing-time no-wait job-shop
schedule for `routes` if all start times are nonnegative and any two operations of distinct jobs
requiring the same machine have disjoint half-open unit execution intervals. -/
def IsNoWaitRealSchedule (routes : ι → List (Fin m)) (s : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ s i) ∧
    ∀ (i j : ι) (p : Fin (routes i).length) (q : Fin (routes j).length),
      i ≠ j → (routes i)[p] = (routes j)[q] →
        Disjoint (Set.Ico (s i + p.1) (s i + p.1 + 1)) (Set.Ico (s j + q.1) (s j + q.1 + 1))

/-- Definitional unfolding of `Scheduling.IsNoWaitRealSchedule`. -/
lemma isNoWaitRealSchedule_def (routes : ι → List (Fin m)) (s : ι → ℝ) :
    IsNoWaitRealSchedule routes s =
      ((∀ i, 0 ≤ s i) ∧
        ∀ (i j : ι) (p : Fin (routes i).length) (q : Fin (routes j).length),
          i ≠ j → (routes i)[p] = (routes j)[q] →
            Disjoint (Set.Ico (s i + p.1) (s i + p.1 + 1))
              (Set.Ico (s j + q.1) (s j + q.1 + 1))) := rfl

/-- Equivalence characterization of `Scheduling.IsNoWaitRealSchedule`. -/
@[simp, grind =]
lemma isNoWaitRealSchedule_iff {routes : ι → List (Fin m)} {s : ι → ℝ} :
    IsNoWaitRealSchedule routes s ↔
      (∀ i, 0 ≤ s i) ∧
        ∀ (i j : ι) (p : Fin (routes i).length) (q : Fin (routes j).length),
          i ≠ j → (routes i)[p] = (routes j)[q] →
            Disjoint (Set.Ico (s i + p.1) (s i + p.1 + 1))
              (Set.Ico (s j + q.1) (s j + q.1 + 1)) := Iff.rfl

/-- Separation characterization of `IsNoWaitRealSchedule` via `1 ≤ |(s i + p) - (s j + q)|`. -/
theorem isNoWaitRealSchedule_iff_abs {routes : ι → List (Fin m)} {s : ι → ℝ} :
    IsNoWaitRealSchedule routes s ↔
      (∀ i, 0 ≤ s i) ∧
        ∀ (i j : ι) (p : Fin (routes i).length) (q : Fin (routes j).length),
          i ≠ j → (routes i)[p] = (routes j)[q] → 1 ≤ |(s i + p.1) - (s j + q.1)| := by
  simp only [isNoWaitRealSchedule_iff, disjoint_Ico_unit_iff_abs]

/-- A discrete schedule `s : ι → ℕ` meets makespan `D : ℕ` if every job finishes by time `D`. -/
def MeetsNatMakespan (routes : ι → List (Fin m)) (s : ι → ℕ) (D : ℕ) : Prop :=
  ∀ i, s i + (routes i).length ≤ D

/-- Definitional unfolding of `Scheduling.MeetsNatMakespan`. -/
lemma meetsNatMakespan_def (routes : ι → List (Fin m)) (s : ι → ℕ) (D : ℕ) :
    MeetsNatMakespan routes s D = (∀ i, s i + (routes i).length ≤ D) := rfl

/-- Equivalence characterization of `Scheduling.MeetsNatMakespan`. -/
@[simp, grind =]
lemma meetsNatMakespan_iff {routes : ι → List (Fin m)} {s : ι → ℕ} {D : ℕ} :
    MeetsNatMakespan routes s D ↔ ∀ i, s i + (routes i).length ≤ D := Iff.rfl

/-- A real schedule `s : ι → ℝ` meets makespan `D : ℝ` if every job finishes by time `D`. -/
def MeetsRealMakespan (routes : ι → List (Fin m)) (s : ι → ℝ) (D : ℝ) : Prop :=
  ∀ i, s i + (routes i).length ≤ D

/-- Definitional unfolding of `Scheduling.MeetsRealMakespan`. -/
lemma meetsRealMakespan_def (routes : ι → List (Fin m)) (s : ι → ℝ) (D : ℝ) :
    MeetsRealMakespan routes s D = (∀ i, s i + (routes i).length ≤ D) := rfl

/-- Equivalence characterization of `Scheduling.MeetsRealMakespan`. -/
@[simp, grind =]
lemma meetsRealMakespan_iff {routes : ι → List (Fin m)} {s : ι → ℝ} {D : ℝ} :
    MeetsRealMakespan routes s D ↔ ∀ i, s i + (routes i).length ≤ D := Iff.rfl

/-- Pairwise integer offset compatibility between machine routes `r₁` and `r₂`: starting route `r₂`
at relative offset `δ : ℤ` after route `r₁` produces no machine collision. -/
def IsNoWaitOffset (r₁ r₂ : List (Fin m)) (δ : ℤ) : Prop :=
  ∀ (p : Fin r₁.length) (q : Fin r₂.length), r₁[p] = r₂[q] → (p.1 : ℤ) ≠ δ + q.1

/-- Definitional unfolding of `Scheduling.IsNoWaitOffset`. -/
lemma isNoWaitOffset_def (r₁ r₂ : List (Fin m)) (δ : ℤ) :
    IsNoWaitOffset r₁ r₂ δ =
      (∀ (p : Fin r₁.length) (q : Fin r₂.length), r₁[p] = r₂[q] → (p.1 : ℤ) ≠ δ + q.1) := rfl

/-- Equivalence characterization of `Scheduling.IsNoWaitOffset`. -/
@[simp, grind =]
lemma isNoWaitOffset_iff {r₁ r₂ : List (Fin m)} {δ : ℤ} :
    IsNoWaitOffset r₁ r₂ δ ↔
      ∀ (p : Fin r₁.length) (q : Fin r₂.length), r₁[p] = r₂[q] → (p.1 : ℤ) ≠ δ + q.1 := Iff.rfl

/-- Symmetry of pairwise no-wait offset compatibility under sign reversal. -/
theorem isNoWaitOffset_neg_iff {r₁ r₂ : List (Fin m)} {δ : ℤ} :
    IsNoWaitOffset r₁ r₂ (-δ) ↔ IsNoWaitOffset r₂ r₁ δ :=
  ⟨fun h q p heq hEq ↦ h p q heq.symm (by omega),
   fun h p q heq hEq ↦ h q p heq.symm (by omega)⟩

/-- Any integer offset at least `r₁.length` avoids all conflicts between `r₁` and `r₂`. -/
theorem isNoWaitOffset_of_length_le {r₁ r₂ : List (Fin m)} {δ : ℤ} (hδ : (r₁.length : ℤ) ≤ δ) :
    IsNoWaitOffset r₁ r₂ δ :=
  fun p q _ hEq ↦ by omega

/-- A discrete schedule is no-wait feasible if and only if every pair of distinct jobs has a
compatible start-time offset. -/
theorem isNoWaitNatSchedule_iff_offset {routes : ι → List (Fin m)} {s : ι → ℕ} :
    IsNoWaitNatSchedule routes s ↔
      ∀ i j, i ≠ j → IsNoWaitOffset (routes i) (routes j) ((s j : ℤ) - s i) :=
  ⟨fun h i j hij p q heq hEq ↦ h i j p q hij heq (by omega),
   fun h i j p q hij heq hEq ↦ h i j hij p q heq (by omega)⟩

/-- Every schedule on a subsingleton job index type is vacuously no-wait feasible. -/
theorem isNoWaitNatSchedule_of_subsingleton [Subsingleton ι] (routes : ι → List (Fin m))
    (s : ι → ℕ) : IsNoWaitNatSchedule routes s :=
  fun i j _ _ hij _ ↦ (hij (Subsingleton.elim i j)).elim

/-- Uniform additive time shift preserves discrete no-wait feasibility. -/
theorem isNoWaitNatSchedule_add_const_iff {routes : ι → List (Fin m)} {s : ι → ℕ} {c : ℕ} :
    IsNoWaitNatSchedule routes (fun i ↦ s i + c) ↔ IsNoWaitNatSchedule routes s := by
  simp only [isNoWaitNatSchedule_iff]
  refine forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ by omega

/-- Transporting a discrete no-wait schedule along an injective reindexing of jobs. -/
theorem IsNoWaitNatSchedule.comp_injective {routes : ι → List (Fin m)} {s : ι → ℕ}
    (h : IsNoWaitNatSchedule routes s) {f : κ → ι} (hf : Function.Injective f) :
    IsNoWaitNatSchedule (routes ∘ f) (s ∘ f) :=
  fun i j p q hij heq ↦ h (f i) (f j) p q (fun hEq ↦ hij (hf hEq)) heq

/-- Discrete no-wait feasibility is invariant under job-index equivalences. -/
theorem isNoWaitNatSchedule_comp_equiv_iff {routes : ι → List (Fin m)} {s : ι → ℕ} (e : κ ≃ ι) :
    IsNoWaitNatSchedule (routes ∘ e) (s ∘ e) ↔ IsNoWaitNatSchedule routes s := by
  refine ⟨fun h i j p q hij heq ↦ ?_, fun h ↦ h.comp_injective e.injective⟩
  have hne : e.symm i ≠ e.symm j := fun hEq ↦ hij (e.symm.injective hEq)
  have hi : e (e.symm i) = i := e.apply_symm_apply i
  have hj : e (e.symm j) = j := e.apply_symm_apply j
  have hp : p.1 < ((routes ∘ e) (e.symm i)).length := by simp [Function.comp_apply, hi]
  have hq : q.1 < ((routes ∘ e) (e.symm j)).length := by simp [Function.comp_apply, hj]
  have hget : ((routes ∘ e) (e.symm i))[(⟨p.1, hp⟩ : Fin _)] =
      ((routes ∘ e) (e.symm j))[(⟨q.1, hq⟩ : Fin _)] := by
    simpa [Function.comp_apply, hi, hj] using heq
  have hres := h (e.symm i) (e.symm j) ⟨p.1, hp⟩ ⟨q.1, hq⟩ hne hget
  simpa [Function.comp_apply, hi, hj] using hres

/-- Transporting a discrete no-wait schedule along pointwise route equality. -/
theorem IsNoWaitNatSchedule.congr_routes {routes₁ routes₂ : ι → List (Fin m)} {s : ι → ℕ}
    (h : IsNoWaitNatSchedule routes₁ s) (hr : ∀ i, routes₁ i = routes₂ i) :
    IsNoWaitNatSchedule routes₂ s := by
  have heq : routes₁ = routes₂ := funext hr
  rwa [← heq]

/-- Monotonicity of discrete makespan feasibility in the deadline `D`. -/
theorem MeetsNatMakespan.mono {routes : ι → List (Fin m)} {s : ι → ℕ} {D₁ D₂ : ℕ}
    (h : MeetsNatMakespan routes s D₁) (hD : D₁ ≤ D₂) : MeetsNatMakespan routes s D₂ :=
  fun i ↦ (h i).trans hD

/-- Every job's route length is bounded by any feasible discrete makespan `D`. -/
theorem MeetsNatMakespan.length_le {routes : ι → List (Fin m)} {s : ι → ℕ} {D : ℕ}
    (h : MeetsNatMakespan routes s D) (i : ι) : (routes i).length ≤ D :=
  (Nat.le_add_left _ _).trans (h i)

/-- Monotonicity of continuous makespan feasibility in the deadline `D`. -/
theorem MeetsRealMakespan.mono {routes : ι → List (Fin m)} {s : ι → ℝ} {D₁ D₂ : ℝ}
    (h : MeetsRealMakespan routes s D₁) (hD : D₁ ≤ D₂) : MeetsRealMakespan routes s D₂ :=
  fun i ↦ (h i).trans hD

/-- Discrete makespan feasibility is invariant under job-index equivalences. -/
theorem meetsNatMakespan_comp_equiv_iff {routes : ι → List (Fin m)} {s : ι → ℕ} {D : ℕ}
    (e : κ ≃ ι) :
    MeetsNatMakespan (routes ∘ e) (s ∘ e) D ↔ MeetsNatMakespan routes s D :=
  ⟨fun h i ↦ by simpa using h (e.symm i), fun h k ↦ h (e k)⟩

/-- Time-reversal duality for discrete no-wait schedules: reversing every job route and reflecting
start times inside `[0, D]` preserves both no-wait feasibility and the makespan bound `D`. -/
theorem IsNoWaitNatSchedule.reverse {routes : ι → List (Fin m)} {s : ι → ℕ} {D : ℕ}
    (hsched : IsNoWaitNatSchedule routes s) (hmake : MeetsNatMakespan routes s D) :
    IsNoWaitNatSchedule (fun i ↦ (routes i).reverse) (fun i ↦ D - (s i + (routes i).length)) ∧
      MeetsNatMakespan (fun i ↦ (routes i).reverse) (fun i ↦ D - (s i + (routes i).length)) D := by
  refine ⟨fun i j p q hij heq hEq ↦ ?_, fun i ↦ ?_⟩
  · have hp2 : p.1 < (routes i).length := by simpa [List.length_reverse] using p.2
    have hq2 : q.1 < (routes j).length := by simpa [List.length_reverse] using q.2
    have hp : (routes i).length - 1 - p.1 < (routes i).length := by omega
    have hq : (routes j).length - 1 - q.1 < (routes j).length := by omega
    have heq' : (routes i)[(⟨(routes i).length - 1 - p.1, hp⟩ : Fin (routes i).length)] =
        (routes j)[(⟨(routes j).length - 1 - q.1, hq⟩ : Fin (routes j).length)] := by
      simpa [List.getElem_reverse] using heq
    have hi := hmake i
    have hj := hmake j
    dsimp only at hEq
    exact hsched i j ⟨(routes i).length - 1 - p.1, hp⟩ ⟨(routes j).length - 1 - q.1, hq⟩
      hij heq' (by dsimp only; omega)
  · have hi := hmake i
    simp only [List.length_reverse]
    omega

/-- Existence of a discrete no-wait schedule within makespan `D` is invariant under reversing all
job routes. -/
theorem exists_isNoWaitNatSchedule_reverse_iff {routes : ι → List (Fin m)} {D : ℕ} :
    (∃ s : ι → ℕ, IsNoWaitNatSchedule (fun i ↦ (routes i).reverse) s ∧
        MeetsNatMakespan (fun i ↦ (routes i).reverse) s D) ↔
      (∃ s : ι → ℕ, IsNoWaitNatSchedule routes s ∧ MeetsNatMakespan routes s D) := by
  constructor
  · rintro ⟨s, hsched, hmake⟩
    have ⟨hsched', hmake'⟩ := hsched.reverse hmake
    exact ⟨fun i ↦ D - (s i + (routes i).reverse.length),
      hsched'.congr_routes (fun i ↦ List.reverse_reverse (routes i)),
      fun i ↦ by simpa [List.reverse_reverse] using hmake' i⟩
  · rintro ⟨s, hsched, hmake⟩
    exact ⟨fun i ↦ D - (s i + (routes i).length), hsched.reverse hmake⟩

end SchedulePredicates

/-! ### Real-to-integer schedule equivalence (floor-rounding theorem) -/

section FloorRounding

variable {ι : Type*} {m : ℕ}

/-- Floor rounding preserves no-wait feasibility: taking the integer floor of every start time in
a real-valued no-wait schedule yields a valid discrete no-wait schedule. -/
theorem IsNoWaitRealSchedule.floor {routes : ι → List (Fin m)} {s : ι → ℝ}
    (h : IsNoWaitRealSchedule routes s) :
    IsNoWaitNatSchedule routes (fun i ↦ ⌊s i⌋₊) := by
  rw [isNoWaitRealSchedule_iff_abs] at h
  rcases h with ⟨hnonneg, hsep⟩
  intro i j p q hij heq hEq
  have habs := hsep i j p q hij heq
  have hi_lo : (⌊s i⌋₊ : ℝ) ≤ s i := Nat.floor_le (hnonneg i)
  have hi_hi : s i < (⌊s i⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (s i)
  have hj_lo : (⌊s j⌋₊ : ℝ) ≤ s j := Nat.floor_le (hnonneg j)
  have hj_hi : s j < (⌊s j⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (s j)
  have hcast : (⌊s i⌋₊ : ℝ) + (p.1 : ℝ) = (⌊s j⌋₊ : ℝ) + (q.1 : ℝ) := by exact_mod_cast hEq
  rw [le_abs] at habs
  rcases habs with h1 | h2 <;> linarith

/-- Floor rounding preserves a real makespan bound `D : ℝ` down to `⌊D⌋₊` whenever all start times
are nonnegative. -/
theorem MeetsRealMakespan.floor_real {routes : ι → List (Fin m)} {s : ι → ℝ} {D : ℝ}
    (h : MeetsRealMakespan routes s D) (hs : ∀ i, 0 ≤ s i) :
    MeetsNatMakespan routes (fun i ↦ ⌊s i⌋₊) ⌊D⌋₊ := fun i ↦ by
  apply Nat.le_floor
  push_cast
  linarith [Nat.floor_le (hs i), h i]

/-- Floor rounding preserves an integer makespan bound `(D : ℝ)` whenever all start times are
nonnegative. -/
theorem MeetsRealMakespan.floor {routes : ι → List (Fin m)} {s : ι → ℝ} {D : ℕ}
    (h : MeetsRealMakespan routes s (D : ℝ)) (hs : ∀ i, 0 ≤ s i) :
    MeetsNatMakespan routes (fun i ↦ ⌊s i⌋₊) D := by
  simpa [Nat.floor_natCast] using h.floor_real hs

/-- Casting a discrete no-wait schedule into `ℝ` yields a real-valued no-wait schedule. -/
theorem IsNoWaitNatSchedule.ofNatCast {routes : ι → List (Fin m)} {s : ι → ℕ}
    (h : IsNoWaitNatSchedule routes s) :
    IsNoWaitRealSchedule routes (fun i ↦ (s i : ℝ)) := by
  rw [isNoWaitRealSchedule_iff_abs]
  refine ⟨fun i ↦ Nat.cast_nonneg (s i), fun i j p q hij heq ↦ ?_⟩
  rw [le_abs]
  rcases Nat.lt_or_gt_of_ne (h i j p q hij heq) with hlt | hgt
  · right
    have hcast : ((s i + p.1 + 1 : ℕ) : ℝ) ≤ ((s j + q.1 : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at hcast; linarith
  · left
    have hcast : ((s j + q.1 + 1 : ℕ) : ℝ) ≤ ((s i + p.1 : ℕ) : ℝ) := by exact_mod_cast hgt
    push_cast at hcast; linarith

/-- Casting a discrete makespan bound into `ℝ` preserves makespan feasibility. -/
theorem MeetsNatMakespan.ofNatCast {routes : ι → List (Fin m)} {s : ι → ℕ} {D : ℕ}
    (h : MeetsNatMakespan routes s D) :
    MeetsRealMakespan routes (fun i ↦ (s i : ℝ)) (D : ℝ) := fun i ↦ by
  dsimp only
  exact_mod_cast h i

/-- A natural-number start-time vector is a real no-wait schedule if and only if it is a discrete
no-wait schedule. -/
theorem isNoWaitRealSchedule_natCast_iff {routes : ι → List (Fin m)} {s : ι → ℕ} :
    IsNoWaitRealSchedule routes (fun i ↦ (s i : ℝ)) ↔ IsNoWaitNatSchedule routes s :=
  ⟨fun h ↦ by simpa [Nat.floor_natCast] using h.floor, IsNoWaitNatSchedule.ofNatCast⟩

/-- A natural-number start-time vector meets real makespan `(D : ℝ)` if and only if it meets
discrete makespan `D`. -/
theorem meetsRealMakespan_natCast_iff {routes : ι → List (Fin m)} {s : ι → ℕ} {D : ℕ} :
    MeetsRealMakespan routes (fun i ↦ (s i : ℝ)) (D : ℝ) ↔ MeetsNatMakespan routes s D :=
  ⟨fun h ↦ by simpa [Nat.floor_natCast] using h.floor (fun i ↦ Nat.cast_nonneg (s i)),
   MeetsNatMakespan.ofNatCast⟩

/-- Real-to-integer equivalence for arbitrary nonnegative real deadlines `D : ℝ`: a real no-wait
schedule with makespan `≤ D` exists if and only if an integer no-wait schedule with makespan
`≤ ⌊D⌋₊` exists. -/
theorem exists_isNoWaitRealSchedule_iff_nat_floor {routes : ι → List (Fin m)} {D : ℝ}
    (hD : 0 ≤ D) :
    (∃ s : ι → ℝ, IsNoWaitRealSchedule routes s ∧ MeetsRealMakespan routes s D) ↔
      (∃ s : ι → ℕ, IsNoWaitNatSchedule routes s ∧ MeetsNatMakespan routes s ⌊D⌋₊) :=
  ⟨fun ⟨s, hsched, hmake⟩ ↦ ⟨fun i ↦ ⌊s i⌋₊, hsched.floor, hmake.floor_real hsched.1⟩,
   fun ⟨s, hsched, hmake⟩ ↦ ⟨fun i ↦ (s i : ℝ), hsched.ofNatCast,
     hmake.ofNatCast.mono (Nat.floor_le hD)⟩⟩

/-- Real-to-integer equivalence theorem (floor rounding): for any integer deadline `D : ℕ`, a
real-valued unit-time no-wait job-shop schedule with makespan at most `D` exists if and only if
an integer-valued no-wait schedule with makespan at most `D` exists. -/
theorem exists_isNoWaitRealSchedule_iff_nat {routes : ι → List (Fin m)} {D : ℕ} :
    (∃ s : ι → ℝ, IsNoWaitRealSchedule routes s ∧ MeetsRealMakespan routes s (D : ℝ)) ↔
      (∃ s : ι → ℕ, IsNoWaitNatSchedule routes s ∧ MeetsNatMakespan routes s D) := by
  simpa [Nat.floor_natCast] using
    exists_isNoWaitRealSchedule_iff_nat_floor (routes := routes) (D := (D : ℝ)) (Nat.cast_nonneg D)

end FloorRounding

/-! ### Machine-load bounds, sequential schedules, and identical-route flow shops -/

section BoundsAndFlowShop

variable {ι : Type*} {m : ℕ}

private lemma card_filter_fin_eq_count {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    (Finset.univ.filter (fun p : Fin l.length ↦ l[p] = a)).card = l.count a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, ← ih]
    let S := Finset.univ.filter (fun p : Fin (x :: xs).length ↦ (x :: xs)[p] = a)
    let T := Finset.univ.filter (fun p : Fin xs.length ↦ xs[p] = a)
    have hsub : T.map ⟨Fin.succ, Fin.succ_injective _⟩ = S.erase 0 := by
      ext p
      refine Fin.cases ?_ (fun q ↦ ?_) p
      · simp [S, T]
      · simp [S, T, Fin.succ_ne_zero]
    have hT : (S.erase 0).card = T.card := by rw [← hsub, Finset.card_map]
    change S.card = T.card + if (x == a) = true then 1 else 0
    by_cases hxa : x = a
    · have h0 : (0 : Fin (x :: xs).length) ∈ S := by simp [S, hxa]
      have hcard := Finset.card_erase_add_one h0
      simp only [hxa, beq_self_eq_true, ↓reduceIte]
      omega
    · have h0 : (0 : Fin (x :: xs).length) ∉ S := by simp [S, hxa]
      rw [Finset.erase_eq_of_notMem h0] at hT
      simp only [beq_eq_false_iff_ne.mpr hxa, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Machine-load lower bound: for any discrete no-wait schedule meeting makespan `D`, the total
number of operations across all jobs assigned to any fixed machine `a` is at most `D`. -/
theorem MeetsNatMakespan.sum_count_le [Fintype ι] {routes : ι → List (Fin m)} {s : ι → ℕ} {D : ℕ}
    (hsched : IsNoWaitNatSchedule routes s) (hmake : MeetsNatMakespan routes s D) (a : Fin m) :
    ∑ i : ι, (routes i).count a ≤ D := by
  classical
  let fiber : Finset (Σ i : ι, Fin (routes i).length) :=
    Finset.univ.sigma
      (fun i ↦ Finset.univ.filter (fun p : Fin (routes i).length ↦ (routes i)[p] = a))
  have hcard_fiber : fiber.card = ∑ i : ι, (routes i).count a := by
    simp only [fiber, Finset.card_sigma, card_filter_fin_eq_count]
  rw [← hcard_fiber]
  have hmaps : Set.MapsTo (fun x : Σ i : ι, Fin (routes i).length ↦ s x.1 + x.2.1)
      (fiber : Set (Σ i : ι, Fin (routes i).length)) (Finset.range D : Set ℕ) := by
    intro x _
    simp only [Finset.mem_coe, Finset.mem_range]
    have hlt := x.2.2
    have hle := hmake x.1
    omega
  have hinj : Set.InjOn (fun x : Σ i : ι, Fin (routes i).length ↦ s x.1 + x.2.1)
      (fiber : Set (Σ i : ι, Fin (routes i).length)) := by
    rintro ⟨i, p⟩ hx ⟨j, q⟩ hy hEq
    simp only [Finset.mem_coe, fiber, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
      true_and] at hx hy
    change s i + p.1 = s j + q.1 at hEq
    by_cases hij : i = j
    · subst hij
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hEq)))
    · exact (hsched i j p q hij (hx.trans hy.symm) hEq).elim
  simpa using Finset.card_le_card_of_injOn _ hmaps hinj

/-- General sequential-execution upper bound: any finite family of job routes admits a discrete
no-wait schedule whose makespan equals the sum of all route lengths. -/
theorem exists_isNoWaitNatSchedule_sum_length [Fintype ι] (routes : ι → List (Fin m)) :
    ∃ s : ι → ℕ, IsNoWaitNatSchedule routes s ∧
      MeetsNatMakespan routes s (∑ i : ι, (routes i).length) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let s : ι → ℕ := fun i ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ e k < e i), (routes k).length
  have hstep : ∀ i j, e i < e j → s i + (routes i).length ≤ s j := fun i j hij ↦ by
    have hsub : insert i (Finset.univ.filter (fun k ↦ e k < e i)) ⊆
        Finset.univ.filter (fun k ↦ e k < e j) := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rcases hk with rfl | hki
      · exact hij
      · exact hki.trans hij
    have hle := Finset.sum_le_sum_of_subset (f := fun k ↦ (routes k).length) hsub
    rwa [Finset.sum_insert (by simp), Nat.add_comm] at hle
  refine ⟨s, fun i j p q hij _ hEq ↦ ?_, fun i ↦ ?_⟩
  · rcases lt_or_gt_of_ne (fun h ↦ hij (e.injective h)) with hlt | hgt
    · have := hstep i j hlt; have := p.2; omega
    · have := hstep j i hgt; have := q.2; omega
  · have hle := Finset.sum_le_sum_of_subset (f := fun k ↦ (routes k).length)
      (Finset.subset_univ (insert i (Finset.univ.filter (fun k ↦ e k < e i))))
    rwa [Finset.sum_insert (by simp), Nat.add_comm] at hle

/-- If all jobs share the same machine at a common operation index `k`, then the start times of
any discrete no-wait schedule must be pairwise distinct. -/
theorem IsNoWaitNatSchedule.injective_of_common_pos {routes : ι → List (Fin m)} {s : ι → ℕ}
    (h : IsNoWaitNatSchedule routes s) (k : ℕ) (a : Fin m)
    (hk : ∀ i, k < (routes i).length) (ha : ∀ i, (routes i)[k]'(hk i) = a) :
    Function.Injective s := fun i j hEq ↦ by
  by_contra hij
  exact h i j ⟨k, hk i⟩ ⟨k, hk j⟩ hij ((ha i).trans (ha j).symm) (by simp [hEq])

/-- Identical-route flow-shop lower bound: if `n = Fintype.card ι > 0` jobs all follow the same
nonempty route `r`, then every discrete no-wait schedule has makespan at least `r.length + n - 1`.
-/
theorem IsNoWaitNatSchedule.identical_lower_bound [Fintype ι] {routes : ι → List (Fin m)}
    {s : ι → ℕ} {D : ℕ} (r : List (Fin m)) (hr_ne : r ≠ []) (hroutes : ∀ i, routes i = r)
    (hn : 0 < Fintype.card ι) (hsched : IsNoWaitNatSchedule routes s)
    (hmake : MeetsNatMakespan routes s D) :
    r.length + Fintype.card ι - 1 ≤ D := by
  have hpos : 0 < r.length := List.length_pos_of_ne_nil hr_ne
  have hk : ∀ i, 0 < (routes i).length := fun i ↦ by rw [hroutes i]; exact hpos
  have hinj : Function.Injective s :=
    hsched.injective_of_common_pos 0 (r[0]'hpos) hk (fun i ↦ by simp only [hroutes i])
  have : Nonempty ι := Fintype.card_pos_iff.mp hn
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι)) s
  let M : ℕ := Finset.univ.sup' Finset.univ_nonempty s
  have hmaps : Set.MapsTo s ((Finset.univ : Finset ι) : Set ι) (Finset.range (M + 1) : Set ℕ) :=
    fun i _ ↦ by
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_sup' s (Finset.mem_univ i))
  have hcard : Fintype.card ι ≤ M + 1 := by
    simpa [Finset.card_range] using
      Finset.card_le_card_of_injOn s hmaps (fun _ _ _ _ h ↦ hinj h)
  have hM : s i₀ = M := hi₀.symm
  have hle : s i₀ + r.length ≤ D := by simpa [hroutes i₀] using hmake i₀
  omega

/-- Exact closed-form optimal makespan for simple (machine-revisit-free) identical-route no-wait
flow shops: when `n = Fintype.card ι > 0` jobs share a nonempty `Nodup` route `r`, a discrete
no-wait schedule with makespan `≤ D` exists if and only if `r.length + n - 1 ≤ D`. -/
theorem exists_isNoWaitNatSchedule_identical_nodup_iff [Fintype ι] {routes : ι → List (Fin m)}
    {D : ℕ} (r : List (Fin m)) (hr_ne : r ≠ []) (hr_nodup : r.Nodup)
    (hroutes : ∀ i, routes i = r) (hn : 0 < Fintype.card ι) :
    (∃ s : ι → ℕ, IsNoWaitNatSchedule routes s ∧ MeetsNatMakespan routes s D) ↔
      r.length + Fintype.card ι - 1 ≤ D := by
  refine ⟨fun ⟨_, hsched, hmake⟩ ↦ hsched.identical_lower_bound r hr_ne hroutes hn hmake,
    fun hD ↦ ?_⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨fun i ↦ (e i).1, fun i j p q hij heq hEq ↦ ?_, fun i ↦ ?_⟩
  · have hp' : p.1 < r.length := by simpa [hroutes i] using p.2
    have hq' : q.1 < r.length := by simpa [hroutes j] using q.2
    have hrEq : r[p.1]'hp' = r[q.1]'hq' := by
      have h1 : (routes i)[p] = r[p.1]'hp' := by simp [hroutes i]
      have h2 : (routes j)[q] = r[q.1]'hq' := by simp [hroutes j]
      exact h1.symm.trans (heq.trans h2)
    have hpq : p.1 = q.1 := (List.Nodup.getElem_inj_iff hr_nodup).mp hrEq
    dsimp only at hEq
    exact hij (e.injective (Fin.ext (by omega)))
  · have hi := (e i).2
    dsimp only
    rw [hroutes i]
    omega

/-- Real-valued exact closed-form optimal makespan for simple identical-route no-wait flow shops,
combining floor rounding with the discrete characterization. -/
theorem exists_isNoWaitRealSchedule_identical_nodup_iff [Fintype ι] {routes : ι → List (Fin m)}
    {D : ℕ} (r : List (Fin m)) (hr_ne : r ≠ []) (hr_nodup : r.Nodup)
    (hroutes : ∀ i, routes i = r) (hn : 0 < Fintype.card ι) :
    (∃ s : ι → ℝ, IsNoWaitRealSchedule routes s ∧ MeetsRealMakespan routes s (D : ℝ)) ↔
      r.length + Fintype.card ι - 1 ≤ D := by
  rw [exists_isNoWaitRealSchedule_iff_nat]
  exact exists_isNoWaitNatSchedule_identical_nodup_iff r hr_ne hr_nodup hroutes hn

/-- General upper bound for arbitrary identical routes (allowing machine revisits): `n` jobs
sharing any route `r` admit a discrete no-wait schedule of makespan `n * r.length`. -/
theorem exists_isNoWaitNatSchedule_identical_mul [Fintype ι] {routes : ι → List (Fin m)}
    (r : List (Fin m)) (hroutes : ∀ i, routes i = r) :
    ∃ s : ι → ℕ, IsNoWaitNatSchedule routes s ∧
      MeetsNatMakespan routes s (Fintype.card ι * r.length) := by
  have hsum : ∑ i : ι, (routes i).length = Fintype.card ι * r.length := by simp [hroutes]
  simpa [hsum] using exists_isNoWaitNatSchedule_sum_length routes

/-- Sharpness of the `Nodup` hypothesis in `exists_isNoWaitNatSchedule_identical_nodup_iff`: on
`m = 1` machine with two identical jobs following the revisit route `[0, 0]`, the nodup formula
gives `r.length + 2 - 1 = 3`, which is not achievable. -/
theorem not_exists_isNoWaitNatSchedule_revisit_three :
    ¬ ∃ s : Fin 2 → ℕ,
      IsNoWaitNatSchedule (fun _ : Fin 2 ↦ [(0 : Fin 1), 0]) s ∧
      MeetsNatMakespan (fun _ : Fin 2 ↦ [(0 : Fin 1), 0]) s 3 := by
  rintro ⟨s, hsched, hmake⟩
  have hload := hmake.sum_count_le hsched (0 : Fin 1)
  simp at hload

/-- Exact feasibility threshold for the two-job revisit counterexample on `m = 1` machine with
route `[0, 0]`: the minimum achievable makespan is `4`, strictly exceeding `2 + 2 - 1 = 3`. -/
theorem exists_isNoWaitNatSchedule_revisit_iff (D : ℕ) :
    (∃ s : Fin 2 → ℕ,
      IsNoWaitNatSchedule (fun _ : Fin 2 ↦ [(0 : Fin 1), 0]) s ∧
      MeetsNatMakespan (fun _ : Fin 2 ↦ [(0 : Fin 1), 0]) s D) ↔ 4 ≤ D := by
  constructor
  · rintro ⟨s, hsched, hmake⟩
    simpa using hmake.sum_count_le hsched (0 : Fin 1)
  · intro hD
    obtain ⟨s, hsched, hmake⟩ :=
      exists_isNoWaitNatSchedule_identical_mul (ι := Fin 2)
        (routes := fun _ : Fin 2 ↦ [(0 : Fin 1), 0]) [(0 : Fin 1), 0] (fun _ ↦ rfl)
    exact ⟨s, hsched, hmake.mono (by simpa using hD)⟩

end BoundsAndFlowShop

/-! ### Canonical decision instances, finite-alphabet encoding, and decision language -/

/-- A decision instance of the `m`-machine unit-processing-time no-wait job-shop scheduling
problem ($J_m \mid p_{i, j} = 1, \mathrm{nwt} \mid C_{\max} \le D$), consisting of a finite list
of job machine routes and an integer makespan deadline. -/
@[ext]
structure NoWaitDecision (m : ℕ) where
  /-- The list of machine routes, one per job. -/
  routes : List (List (Fin m))
  /-- The target makespan upper bound (deadline). -/
  deadline : ℕ
deriving DecidableEq

/-- The decision language for `m`-machine unit-processing-time no-wait job-shop scheduling:
instances admitting a discrete no-wait schedule within `inst.deadline`. -/
def noWaitLanguage (m : ℕ) : Set (NoWaitDecision m) :=
  {inst | ∃ s : Fin inst.routes.length → ℕ,
    IsNoWaitNatSchedule (fun i ↦ inst.routes[i]) s ∧
    MeetsNatMakespan (fun i ↦ inst.routes[i]) s inst.deadline}

/-- Definitional unfolding of `Scheduling.noWaitLanguage`. -/
lemma noWaitLanguage_def (m : ℕ) :
    noWaitLanguage m =
      {inst : NoWaitDecision m | ∃ s : Fin inst.routes.length → ℕ,
        IsNoWaitNatSchedule (fun i ↦ inst.routes[i]) s ∧
        MeetsNatMakespan (fun i ↦ inst.routes[i]) s inst.deadline} := rfl

/-- Membership characterization of `Scheduling.noWaitLanguage`. -/
@[simp, grind =]
lemma mem_noWaitLanguage_iff {m : ℕ} {inst : NoWaitDecision m} :
    inst ∈ noWaitLanguage m ↔
      ∃ s : Fin inst.routes.length → ℕ,
        IsNoWaitNatSchedule (fun i ↦ inst.routes[i]) s ∧
        MeetsNatMakespan (fun i ↦ inst.routes[i]) s inst.deadline := Iff.rfl

/-- Real-schedule membership characterization of `Scheduling.noWaitLanguage` via floor rounding. -/
theorem mem_noWaitLanguage_iff_real {m : ℕ} {inst : NoWaitDecision m} :
    inst ∈ noWaitLanguage m ↔
      ∃ s : Fin inst.routes.length → ℝ,
        IsNoWaitRealSchedule (fun i ↦ inst.routes[i]) s ∧
        MeetsRealMakespan (fun i ↦ inst.routes[i]) s (inst.deadline : ℝ) :=
  exists_isNoWaitRealSchedule_iff_nat.symm

/-- Monotonicity of `noWaitLanguage m` in the deadline. -/
theorem mem_noWaitLanguage_mono_deadline {m : ℕ} {inst : NoWaitDecision m} {D : ℕ}
    (h : inst ∈ noWaitLanguage m) (hD : inst.deadline ≤ D) :
    (⟨inst.routes, D⟩ : NoWaitDecision m) ∈ noWaitLanguage m :=
  let ⟨s, hsched, hmake⟩ := h; ⟨s, hsched, hmake.mono hD⟩

/-- Canonical finite-alphabet encoding of `NoWaitDecision m` over `Fin (m + 2)`:
machine indices `0, ..., m - 1` are embedded via `Fin.castAdd 2`, each route is terminated by
the separator symbol `m`, and the deadline is appended in unary using symbol `m + 1`. -/
def encodeNoWaitDecision (m : ℕ) (inst : NoWaitDecision m) : List (Fin (m + 2)) :=
  inst.routes.flatMap (fun r ↦ r.map (Fin.castAdd 2) ++ [⟨m, by omega⟩]) ++
    List.replicate inst.deadline ⟨m + 1, by omega⟩

/-- Definitional unfolding of `Scheduling.encodeNoWaitDecision`. -/
lemma encodeNoWaitDecision_def (m : ℕ) (inst : NoWaitDecision m) :
    encodeNoWaitDecision m inst =
      inst.routes.flatMap (fun r ↦ r.map (Fin.castAdd 2) ++ [⟨m, by omega⟩]) ++
        List.replicate inst.deadline ⟨m + 1, by omega⟩ := rfl

/-- Exact encoded word length of `encodeNoWaitDecision m inst`. -/
theorem encodeNoWaitDecision_length (m : ℕ) (inst : NoWaitDecision m) :
    (encodeNoWaitDecision m inst).length =
      (inst.routes.map List.length).sum + inst.routes.length + inst.deadline := by
  rw [encodeNoWaitDecision_def, List.length_append, List.length_replicate]
  suffices h : ∀ rs : List (List (Fin m)),
      (rs.flatMap (fun r ↦ r.map (Fin.castAdd 2) ++ [(⟨m, by omega⟩ : Fin (m + 2))])).length =
        (rs.map List.length).sum + rs.length by rw [h]
  intro rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      List.length_nil, List.map_cons, List.sum_cons, ih]
    omega

private lemma append_cons_eq_iff_of_notMem {α : Type*} {sep : α} {a₁ a₂ b₁ b₂ : List α}
    (h₁ : sep ∉ a₁) (h₂ : sep ∉ a₂) (heq : a₁ ++ sep :: b₁ = a₂ ++ sep :: b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => simpa using heq
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact (h₂ (by simp [heq.1])).elim
  | cons x xs ih =>
    cases a₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact (h₁ (by simp [heq.1])).elim
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨hxy, hbb⟩ := ih (fun hm ↦ h₁ (List.mem_cons_of_mem x hm))
        (fun hm ↦ h₂ (List.mem_cons_of_mem y hm)) heq.2
      exact ⟨by rw [heq.1, hxy], hbb⟩

private lemma encodeRoutes_notMem_tick (m : ℕ) (rs : List (List (Fin m))) :
    (⟨m + 1, by omega⟩ : Fin (m + 2)) ∉
      rs.flatMap (fun r ↦ r.map (Fin.castAdd 2) ++ [⟨m, by omega⟩]) := by
  intro hmem
  rcases List.mem_flatMap.mp hmem with ⟨r, _, hr⟩
  rw [List.mem_append, List.mem_map, List.mem_singleton] at hr
  rcases hr with ⟨a, _, ha⟩ | heq
  · have := congrArg Fin.val ha; simp only [Fin.val_castAdd] at this; omega
  · have := congrArg Fin.val heq; dsimp only at this; omega

private lemma encodeRoutes_injective (m : ℕ) :
    Function.Injective (fun rs : List (List (Fin m)) ↦
      rs.flatMap (fun r ↦ r.map (Fin.castAdd 2) ++ [(⟨m, by omega⟩ : Fin (m + 2))])) := by
  have hnot_sep : ∀ r : List (Fin m), (⟨m, by omega⟩ : Fin (m + 2)) ∉ r.map (Fin.castAdd 2) := by
    intro r hm
    rcases List.mem_map.mp hm with ⟨a, _, ha⟩
    have := congrArg Fin.val ha; simp only [Fin.val_castAdd] at this; omega
  have hcast_inj : Function.Injective (Fin.castAdd 2 : Fin m → Fin (m + 2)) :=
    fun a b hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab)
  intro rs₁ rs₂ heq
  induction rs₁ generalizing rs₂ with
  | nil =>
    cases rs₂ with
    | nil => rfl
    | cons r₂ rs₂' => have hlen := congrArg List.length heq; simp at hlen
  | cons r₁ rs₁' ih =>
    cases rs₂ with
    | nil => have hlen := congrArg List.length heq; simp at hlen
    | cons r₂ rs₂' =>
      simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at heq
      obtain ⟨hmap, htail⟩ := append_cons_eq_iff_of_notMem (hnot_sep r₁) (hnot_sep r₂) heq
      rw [List.map_injective_iff.mpr hcast_inj hmap, ih htail]

/-- The finite-alphabet encoding `encodeNoWaitDecision m` is injective on `NoWaitDecision m`. -/
theorem encodeNoWaitDecision_injective (m : ℕ) :
    Function.Injective (encodeNoWaitDecision m) := by
  intro inst₁ inst₂ heq
  rw [encodeNoWaitDecision_def, encodeNoWaitDecision_def] at heq
  have hc₁ := List.count_eq_zero.mpr (encodeRoutes_notMem_tick m inst₁.routes)
  have hc₂ := List.count_eq_zero.mpr (encodeRoutes_notMem_tick m inst₂.routes)
  have hcount := congrArg (List.count (⟨m + 1, by omega⟩ : Fin (m + 2))) heq
  simp only [List.count_append, List.count_replicate_self, hc₁, hc₂, zero_add] at hcount
  rw [hcount] at heq
  exact NoWaitDecision.ext (encodeRoutes_injective m (List.append_cancel_right heq)) hcount

/-! ### Non-degeneracy and concrete three-machine (`J_3`) witnesses -/

/-- For every `m : ℕ`, `noWaitLanguage m` is nonempty. -/
theorem noWaitLanguage_ne_empty (m : ℕ) : noWaitLanguage m ≠ ∅ := fun h ↦ by
  have hmem : (⟨[], 0⟩ : NoWaitDecision m) ∈ noWaitLanguage m :=
    ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  rw [h] at hmem; exact hmem

/-- For every positive number of machines `m > 0`, `noWaitLanguage m` is a proper subset of
`Set.univ`. -/
theorem noWaitLanguage_ne_univ {m : ℕ} (hm : 0 < m) : noWaitLanguage m ≠ Set.univ := fun h ↦ by
  have hmem : (⟨[[⟨0, hm⟩]], 0⟩ : NoWaitDecision m) ∈ noWaitLanguage m := by rw [h]; trivial
  rcases hmem with ⟨_, _, hmake⟩
  have h0 := hmake ⟨0, by simp⟩; simp at h0

/-- Concrete positive three-machine (`J_3`) witness: the two-job reversed-route instance
`routes = [[0, 1, 2], [2, 1, 0]]` is feasible with makespan `4` via start times `(0, 1)`. -/
theorem mem_noWaitLanguage_three_rev_four :
    (⟨[[(0 : Fin 3), 1, 2], [2, 1, 0]], 4⟩ : NoWaitDecision 3) ∈ noWaitLanguage 3 := by
  rw [mem_noWaitLanguage_iff]
  refine ⟨fun i ↦ i.1, fun i j p q hij heq ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · fin_cases p <;> fin_cases q <;> simp_all
    · fin_cases p <;> fin_cases q <;> simp_all
    · exact (hij rfl).elim
  · fin_cases i <;> simp

/-- Concrete negative three-machine (`J_3`) witness: the reversed-route instance
`routes = [[0, 1, 2], [2, 1, 0]]` cannot achieve makespan `3` because both jobs require machine `1`
at time `1`. -/
theorem not_mem_noWaitLanguage_three_rev_three :
    (⟨[[(0 : Fin 3), 1, 2], [2, 1, 0]], 3⟩ : NoWaitDecision 3) ∉ noWaitLanguage 3 := by
  rw [mem_noWaitLanguage_iff]
  rintro ⟨s, hsched, hmake⟩
  have h0 : s 0 + 3 ≤ 3 := by simpa using hmake 0
  have h1 : s 1 + 3 ≤ 3 := by simpa using hmake 1
  have hcol := hsched 0 1 ⟨1, by simp⟩ ⟨1, by simp⟩ (by decide) (by simp)
  dsimp only at hcol; omega

/-- Concrete positive three-machine (`J_3`) witness for the adjacent-swap instance
`routes = [[0, 1, 2], [1, 0, 2]]`: makespan `5` is achieved by start times `(0, 2)`. -/
theorem mem_noWaitLanguage_three_swap_five :
    (⟨[[(0 : Fin 3), 1, 2], [1, 0, 2]], 5⟩ : NoWaitDecision 3) ∈ noWaitLanguage 3 := by
  rw [mem_noWaitLanguage_iff]
  refine ⟨fun i ↦ 2 * i.1, fun i j p q hij heq ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · fin_cases p <;> fin_cases q <;> simp_all
    · fin_cases p <;> fin_cases q <;> simp_all
    · exact (hij rfl).elim
  · fin_cases i <;> simp

/-- Concrete negative three-machine (`J_3`) witness for the adjacent-swap instance
`routes = [[0, 1, 2], [1, 0, 2]]`: makespan `4` is infeasible because the forbidden offsets
`{-1, 0, 1}` force `|s 0 - s 1| ≥ 2`. -/
theorem not_mem_noWaitLanguage_three_swap_four :
    (⟨[[(0 : Fin 3), 1, 2], [1, 0, 2]], 4⟩ : NoWaitDecision 3) ∉ noWaitLanguage 3 := by
  rw [mem_noWaitLanguage_iff]
  rintro ⟨s, hsched, hmake⟩
  have h0 : s 0 + 3 ≤ 4 := by simpa using hmake 0
  have h1 : s 1 + 3 ≤ 4 := by simpa using hmake 1
  have hc0 := hsched 0 1 ⟨0, by simp⟩ ⟨1, by simp⟩ (by decide) (by simp)
  have hc1 := hsched 0 1 ⟨1, by simp⟩ ⟨0, by simp⟩ (by decide) (by simp)
  have hc2 := hsched 0 1 ⟨2, by simp⟩ ⟨2, by simp⟩ (by decide) (by simp)
  dsimp only at hc0 hc1 hc2; omega

/-- The three-machine decision language `noWaitLanguage 3` is nonempty. -/
theorem noWaitLanguage_three_ne_empty : noWaitLanguage 3 ≠ ∅ := fun h ↦ by
  have hmem := mem_noWaitLanguage_three_rev_four
  rw [h] at hmem; exact hmem

/-- The three-machine decision language `noWaitLanguage 3` is not universal. -/
theorem noWaitLanguage_three_ne_univ : noWaitLanguage 3 ≠ Set.univ := fun h ↦
  not_mem_noWaitLanguage_three_rev_three (by rw [h]; trivial)

end Scheduling
