module

public import PaperLib.Combinatorics.Words.Christoffel
public import PaperLib.Dynamics.Interval.ContractiveGapMap

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.Compact

/-!
# Christoffel Gap Map Foundations, Trapping Interval, and Rotation Number

This module develops the foundations under standard Lean axioms of the threshold-switched scalar
Riccati–Möbius gap
map $T_z(x) = \varphi_1(x)$ ($x > z$) and $\varphi_0(x) = x + 1$ ($x \le z$) for $\theta > 0$ on
$[0, \infty)$, following Dance–Silander (2019):

1. **Christoffel central words, threshold intervals, and Sturmian points**:
   `Dynamics.IsChristoffelCentralWord`, `Dynamics.christoffelInterval`,
   `Dynamics.IsRiccatiSturmianPoint`, strict endpoint ordering
   `Dynamics.riccatiFixedPt_zero_one_lt_one_zero`, separation $y_1 < y_{01p}$
   `Dynamics.riccatiFixedPt_active_lt_zero_one_cons`, and interval nonemptiness
   `Dynamics.christoffelInterval_nonempty`.
2. **Trapping interval, degree-1 lexicographic lift, and Poincaré rotation number**:
   forward invariance and finite-time entry into $[\varphi_1(z), z + 1]$, active-step counting
   function `Dynamics.riccatiActCount`, Fekete Poincaré rotation number `Dynamics.riccatiRotNum`,
   exact floor/ceiling discrepancy bounds (`riccatiRotNum_lower_bounds`,
   `riccatiRotNum_upper_bounds`), strict range $(0, 1)$, antitone monotonicity, continuity on
   $(y_1, \infty)$, and surjectivity onto $(0, 1)$.

The symbolic dynamics on Christoffel intervals, exceptional right-endpoint tail coalescence,
complete half-line partition of $[0, \infty)$, and concrete witnesses are established in the
companion module `PaperLib.Dynamics.Interval.ChristoffelPartition`.

## Main declarations

- `Dynamics.IsChristoffelCentralWord`, `Dynamics.christoffelInterval`,
  `Dynamics.IsRiccatiSturmianPoint`, `Dynamics.riccatiFixedPt_zero_one_lt_one_zero`,
  `Dynamics.riccatiFixedPt_active_lt_zero_one_cons`, `Dynamics.christoffelInterval_nonempty`.
- `Dynamics.riccatiActCount`, `Dynamics.riccatiRotNum`, `Dynamics.thresholdStep_mem_trap`,
  `Dynamics.thresholdOrbit_mem_trap`, `Dynamics.exists_thresholdOrbit_mem_trap`,
  `Dynamics.riccatiRotNum_lower_bounds`, `Dynamics.riccatiRotNum_upper_bounds`,
  `Dynamics.riccatiRotNum_mem_Ioo`, `Dynamics.riccatiRotNum_antitone`,
  `Dynamics.continuousOn_riccatiRotNum`, `Dynamics.exists_riccatiRotNum_eq`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Set
open scoped Topology

/-! ### 1. Christoffel Central Words, Intervals, Sturmian Points, and Order Lemmas -/

section BasicDefs

/-- Predicate characterizing binary central palindromic words $p = \mathrm{centralWord}\,a\,b$
of coprime positive parameters $(a, b)$, so that $0p1 = \mathrm{lowerChristoffel}\,a\,b$. -/
def IsChristoffelCentralWord (p : List Bool) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧ p = List.centralWord a b

lemma isChristoffelCentralWord_def (p : List Bool) :
    IsChristoffelCentralWord p =
      (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧ p = List.centralWord a b) := rfl

@[simp, grind =]
lemma isChristoffelCentralWord_iff {p : List Bool} :
    IsChristoffelCentralWord p ↔
      ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧ p = List.centralWord a b := Iff.rfl

/-- Half-open Christoffel threshold interval $I_p = [y_{01p}, y_{10p})$ for the scalar
Riccati–Möbius gap map with parameter $\theta$. -/
noncomputable def christoffelInterval (θ : ℝ) (p : List Bool) : Set ℝ :=
  Ico (riccatiFixedPt θ (false :: true :: p)) (riccatiFixedPt θ (true :: false :: p))

lemma christoffelInterval_def (θ : ℝ) (p : List Bool) :
    christoffelInterval θ p =
      Ico (riccatiFixedPt θ (false :: true :: p)) (riccatiFixedPt θ (true :: false :: p)) := rfl

@[simp, grind =]
lemma mem_christoffelInterval_iff {θ : ℝ} {p : List Bool} {x : ℝ} :
    x ∈ christoffelInterval θ p ↔
      riccatiFixedPt θ (false :: true :: p) ≤ x ∧ x < riccatiFixedPt θ (true :: false :: p) :=
  Iff.rfl

/-- Sturmian threshold point $x \ge 0$ for the scalar Riccati–Möbius gap map: there exists an
irrational slope $\alpha \in (0, 1)$ such that the threshold itineraries from $\varphi_1(x)$ and
$\varphi_0(x)$ at threshold $z = x$ start with `false` and `true` respectively and coincide with
`List.characteristicSturmian α` at every positive step. -/
def IsRiccatiSturmianPoint (θ x : ℝ) : Prop :=
  0 ≤ x ∧ ∃ α : ℝ, Irrational α ∧ 0 < α ∧ α < 1 ∧
    thresholdAction riccatiPassive (riccatiActive θ) x (riccatiActive θ x) 0 = false ∧
    thresholdAction riccatiPassive (riccatiActive θ) x (riccatiPassive x) 0 = true ∧
    (∀ k : ℕ, thresholdAction riccatiPassive (riccatiActive θ) x (riccatiActive θ x) (k + 1) =
      List.characteristicSturmian α k) ∧
    (∀ k : ℕ, thresholdAction riccatiPassive (riccatiActive θ) x (riccatiPassive x) (k + 1) =
      List.characteristicSturmian α k)

lemma isRiccatiSturmianPoint_def (θ x : ℝ) :
    IsRiccatiSturmianPoint θ x =
      (0 ≤ x ∧ ∃ α : ℝ, Irrational α ∧ 0 < α ∧ α < 1 ∧
        thresholdAction riccatiPassive (riccatiActive θ) x (riccatiActive θ x) 0 = false ∧
        thresholdAction riccatiPassive (riccatiActive θ) x (riccatiPassive x) 0 = true ∧
        (∀ k : ℕ, thresholdAction riccatiPassive (riccatiActive θ) x (riccatiActive θ x) (k + 1) =
          List.characteristicSturmian α k) ∧
        (∀ k : ℕ, thresholdAction riccatiPassive (riccatiActive θ) x (riccatiPassive x) (k + 1) =
          List.characteristicSturmian α k)) := rfl

@[simp, grind =]
lemma isRiccatiSturmianPoint_iff {θ x : ℝ} :
    IsRiccatiSturmianPoint θ x ↔
      0 ≤ x ∧ ∃ α : ℝ, Irrational α ∧ 0 < α ∧ α < 1 ∧
        thresholdAction riccatiPassive (riccatiActive θ) x (riccatiActive θ x) 0 = false ∧
        thresholdAction riccatiPassive (riccatiActive θ) x (riccatiPassive x) 0 = true ∧
        (∀ k : ℕ, thresholdAction riccatiPassive (riccatiActive θ) x (riccatiActive θ x) (k + 1) =
          List.characteristicSturmian α k) ∧
        (∀ k : ℕ, thresholdAction riccatiPassive (riccatiActive θ) x (riccatiPassive x) (k + 1) =
          List.characteristicSturmian α k) := Iff.rfl

private lemma riccatiWord_gt_self_of_lt_fixedPt {θ x : ℝ} {w : List Bool} (hθ : 0 < θ)
    (hw : 1 ≤ w.count true) (hx : 0 ≤ x) (hlt : x < riccatiFixedPt θ w) :
    x < riccatiWord θ w x := by
  have hK_lt : (riccatiContractionConst θ w : ℝ) < 1 := (contractingWith_riccatiWord hθ hw).1
  have hlip := abs_riccatiWord_sub_le hθ w hx (riccatiFixedPt_nonneg θ w)
  rw [riccatiWord_riccatiFixedPt hθ hw, ← coe_riccatiContractionConst] at hlip
  have h1 := (neg_le_abs _).trans hlip
  rw [neg_sub, abs_of_neg (sub_neg.mpr hlt), neg_sub] at h1
  nlinarith

private lemma riccatiWord_lt_self_of_fixedPt_lt {θ x : ℝ} {w : List Bool} (hθ : 0 < θ)
    (hw : 1 ≤ w.count true) (hx : 0 ≤ x) (hgt : riccatiFixedPt θ w < x) :
    riccatiWord θ w x < x := by
  have hK_lt : (riccatiContractionConst θ w : ℝ) < 1 := (contractingWith_riccatiWord hθ hw).1
  have hlip := abs_riccatiWord_sub_le hθ w hx (riccatiFixedPt_nonneg θ w)
  rw [riccatiWord_riccatiFixedPt hθ hw, ← coe_riccatiContractionConst] at hlip
  have h1 := (le_abs_self _).trans hlip
  rw [abs_of_pos (sub_pos.mpr hgt)] at h1
  nlinarith

lemma riccatiWord_lt_self_iff_fixedPt_lt {θ x : ℝ} {w : List Bool} (hθ : 0 < θ)
    (hw : 1 ≤ w.count true) (hx : 0 ≤ x) :
    riccatiWord θ w x < x ↔ riccatiFixedPt θ w < x := by
  refine ⟨fun h ↦ ?_, riccatiWord_lt_self_of_fixedPt_lt hθ hw hx⟩
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [riccatiWord_riccatiFixedPt hθ hw] at h; exact lt_irrefl _ h
  · linarith [riccatiWord_gt_self_of_lt_fixedPt hθ hw hx hlt]

lemma riccatiWord_gt_self_iff_lt_fixedPt {θ x : ℝ} {w : List Bool} (hθ : 0 < θ)
    (hw : 1 ≤ w.count true) (hx : 0 ≤ x) :
    x < riccatiWord θ w x ↔ x < riccatiFixedPt θ w := by
  refine ⟨fun h ↦ ?_, riccatiWord_gt_self_of_lt_fixedPt hθ hw hx⟩
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with rfl | hgt
  · rw [riccatiWord_riccatiFixedPt hθ hw] at h; exact lt_irrefl _ h
  · linarith [riccatiWord_lt_self_of_fixedPt_lt hθ hw hx hgt]

lemma riccatiActive_add_one_lt {θ u : ℝ} (hθ : 0 < θ) (hu : 0 ≤ u) :
    riccatiActive θ (u + 1) < riccatiActive θ u + 1 := by
  have hsub := riccatiActive_sub hθ (show 0 ≤ u + 1 by linarith) hu
  have hden : 1 < (θ * (u + 1 + 1) + 1) * (θ * (u + 1) + 1) := by
    have h1 : 1 < θ * (u + 1 + 1) + 1 := by nlinarith
    have h2 : 1 < θ * (u + 1) + 1 := by nlinarith
    nlinarith
  have hlt : riccatiActive θ (u + 1) - riccatiActive θ u < 1 := by
    rw [hsub, show u + 1 - u = 1 by ring, div_lt_one (by linarith)]
    exact hden
  linarith

/-- Strict endpoint inequality $y_{01p} < y_{10p}$ for every binary word $p$ and $\theta > 0$. -/
theorem riccatiFixedPt_zero_one_lt_one_zero {θ : ℝ} (hθ : 0 < θ) (p : List Bool) :
    riccatiFixedPt θ (false :: true :: p) < riccatiFixedPt θ (true :: false :: p) := by
  have hc01 : 1 ≤ (false :: true :: p).count true := by simp
  have hc10 : 1 ≤ (true :: false :: p).count true := by simp
  have hy01_nn : 0 ≤ riccatiFixedPt θ (false :: true :: p) := riccatiFixedPt_nonneg θ _
  rw [← riccatiWord_gt_self_iff_lt_fixedPt hθ hc10 hy01_nn]
  calc riccatiFixedPt θ (false :: true :: p)
      = riccatiWord θ (false :: true :: p) (riccatiFixedPt θ (false :: true :: p)) :=
        (riccatiWord_riccatiFixedPt hθ hc01).symm
    _ = riccatiWord θ p (riccatiActive θ (riccatiFixedPt θ (false :: true :: p) + 1)) := by simp
    _ < riccatiWord θ p (riccatiActive θ (riccatiFixedPt θ (false :: true :: p)) + 1) :=
        riccatiWord_strictMonoOn hθ p
          (riccatiActive_nonneg hθ (show 0 ≤ riccatiFixedPt θ (false :: true :: p) + 1 by linarith))
          (show 0 ≤ riccatiActive θ (riccatiFixedPt θ (false :: true :: p)) + 1 by
            linarith [riccatiActive_nonneg hθ hy01_nn])
          (riccatiActive_add_one_lt hθ hy01_nn)
    _ = riccatiWord θ (true :: false :: p) (riccatiFixedPt θ (false :: true :: p)) := by simp

/-- Strict separation $y_1 < y_{01p}$ for every binary word $p$ and $\theta > 0$. -/
theorem riccatiFixedPt_active_lt_zero_one_cons {θ : ℝ} (hθ : 0 < θ) (p : List Bool) :
    riccatiFixedPt θ [true] < riccatiFixedPt θ (false :: true :: p) := by
  have hc01 : 1 ≤ (false :: true :: p).count true := by simp
  have hy1_nn : 0 ≤ riccatiFixedPt θ [true] := riccatiFixedPt_nonneg θ [true]
  have hy1_fix : riccatiActive θ (riccatiFixedPt θ [true]) = riccatiFixedPt θ [true] := by
    simpa using riccatiWord_riccatiFixedPt hθ (w := [true]) (by simp)
  have hgt_word : ∀ q : List Bool, ∀ u : ℝ, riccatiFixedPt θ [true] < u →
      riccatiFixedPt θ [true] < riccatiWord θ q u := by
    intro q
    induction q with
    | nil => intro u hu; simpa using hu
    | cons a q ih =>
      intro u hu
      rw [riccatiWord_cons]
      refine ih _ ?_
      cases a
      · simp only [riccatiBranch_false, riccatiPassive_apply]; linarith
      · simp only [riccatiBranch_true]
        rw [← hy1_fix]
        exact riccatiActive_strictMonoOn hθ hy1_nn (hy1_nn.trans hu.le) hu
  rw [← riccatiWord_gt_self_iff_lt_fixedPt hθ hc01 hy1_nn]
  simp only [riccatiWord_cons, riccatiBranch_false, riccatiBranch_true, riccatiPassive_apply]
  refine hgt_word p _ ?_
  have hmono := riccatiActive_strictMonoOn hθ hy1_nn
    (show 0 ≤ riccatiFixedPt θ [true] + 1 by linarith) (by linarith)
  rwa [hy1_fix] at hmono

/-- Nonemptiness of `christoffelInterval θ p` for every $\theta > 0$ and binary word $p$. -/
theorem christoffelInterval_nonempty {θ : ℝ} (hθ : 0 < θ) (p : List Bool) :
    (christoffelInterval θ p).Nonempty :=
  nonempty_Ico.mpr (riccatiFixedPt_zero_one_lt_one_zero hθ p)

end BasicDefs

/-! ### 2. Trapping Interval, Lexicographic Lift, and Rotation Number -/

section GapMapLift

lemma riccatiActive_lt_self_of_fixedPt_lt {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) : riccatiActive θ z < z := by
  simpa using riccatiWord_lt_self_of_fixedPt_lt hθ (w := [true]) (by simp)
    ((riccatiFixedPt_nonneg θ [true]).trans hz.le) hz

lemma thresholdStep_mem_trap {θ z u : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) (hu : u ∈ Icc (riccatiActive θ z) (z + 1)) :
    thresholdStep riccatiPassive (riccatiActive θ) z u ∈ Icc (riccatiActive θ z) (z + 1) := by
  have hz_nn : 0 ≤ z := (riccatiFixedPt_nonneg θ [true]).trans hz.le
  have hφ1_lt : riccatiActive θ z < z := riccatiActive_lt_self_of_fixedPt_lt hθ hz
  have hu_nn : 0 ≤ u := (riccatiActive_nonneg hθ hz_nn).trans hu.1
  by_cases h : z < u
  · rw [thresholdStep_of_gt h]
    have hle1 : riccatiActive θ u ≤ riccatiActive θ (z + 1) :=
      (riccatiActive_strictMonoOn hθ).monotoneOn hu_nn (show 0 ≤ z + 1 by linarith) hu.2
    exact ⟨(riccatiActive_strictMonoOn hθ hz_nn hu_nn h).le,
      hle1.trans ((riccatiActive_add_one_lt hθ hz_nn).le.trans (by linarith))⟩
  · rw [thresholdStep_of_le (not_lt.mp h), riccatiPassive_apply]
    exact ⟨by linarith [hu.1], by linarith [not_lt.mp h]⟩

lemma thresholdOrbit_mem_trap {θ z u : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) (hu : u ∈ Icc (riccatiActive θ z) (z + 1)) (t : ℕ) :
    thresholdOrbit riccatiPassive (riccatiActive θ) z u t ∈ Icc (riccatiActive θ z) (z + 1) := by
  induction t with
  | zero => simpa using hu
  | succ t ih => rw [thresholdOrbit_succ]; exact thresholdStep_mem_trap hθ hz ih

lemma exists_thresholdOrbit_mem_trap {θ z x : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) (hx : 0 ≤ x) :
    ∃ T : ℕ, thresholdOrbit riccatiPassive (riccatiActive θ) z x T ∈
      Icc (riccatiActive θ z) (z + 1) := by
  have hz_nn : 0 ≤ z := (riccatiFixedPt_nonneg θ [true]).trans hz.le
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℕ, z < thresholdOrbit riccatiPassive (riccatiActive θ) z x t₁ := by
    by_contra hno; push Not at hno
    have hpass : ∀ t : ℕ,
        thresholdOrbit riccatiPassive (riccatiActive θ) z x t = x + t := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [thresholdOrbit_succ, thresholdStep_of_le (hno t), riccatiPassive_apply, ih]
        push_cast; ring
    obtain ⟨N, hN⟩ := exists_nat_gt (z - x); linarith [hno N, hpass N]
  obtain ⟨m, hm⟩ : ∃ m : ℕ,
      thresholdOrbit riccatiPassive (riccatiActive θ) z x (t₁ + (m + 1)) ≤ z := by
    by_contra hstay; push Not at hstay
    have hgt : ∀ k : ℕ, z < thresholdOrbit riccatiPassive (riccatiActive θ) z x (t₁ + k) :=
      fun k ↦ by cases k with | zero => simpa using ht₁ | succ k => exact hstay k
    have hdec := abs_sub_riccatiFixedPt_rotate_le hθ (w := [true]) (by simp)
      (X := thresholdOrbit riccatiPassive (riccatiActive θ) z x)
      (riccati_thresholdOrbit_nonneg hθ z hx t₁) fun s ↦ by
        rw [thresholdOrbit_succ, thresholdStep_of_gt (hgt s)]
        simp only [List.length_singleton, Nat.mod_one, List.getElem_cons_zero, riccatiBranch_true]
    have hq1 : 1 / (θ + 1) ^ 2 < 1 := by rw [div_lt_one (by nlinarith)]; nlinarith
    have hlim : Tendsto (fun s : ℕ ↦
        |thresholdOrbit riccatiPassive (riccatiActive θ) z x t₁ - riccatiFixedPt θ [true]| *
          (1 / (θ + 1) ^ 2) ^ s) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq1).const_mul _
    obtain ⟨s, hs⟩ := (hlim.eventually (gt_mem_nhds (sub_pos.mpr hz))).exists
    have hds := hdec s
    simp only [List.length_singleton, Nat.div_one, List.rotate_singleton] at hds
    linarith [(le_abs_self _).trans hds, hgt s]
  classical
  let m₀ := Nat.find (⟨m, hm⟩ : ∃ k, thresholdOrbit riccatiPassive (riccatiActive θ) z x
    (t₁ + (k + 1)) ≤ z)
  have hm₀_le : thresholdOrbit riccatiPassive (riccatiActive θ) z x (t₁ + (m₀ + 1)) ≤ z :=
    Nat.find_spec (⟨m, hm⟩ : ∃ k, thresholdOrbit riccatiPassive (riccatiActive θ) z x
      (t₁ + (k + 1)) ≤ z)
  have hm₀_gt : z < thresholdOrbit riccatiPassive (riccatiActive θ) z x (t₁ + m₀) := by
    rcases eq_or_ne m₀ 0 with h0 | hpos
    · simpa [h0] using ht₁
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      exact not_le.mp (hk ▸ Nat.find_min (⟨m, hm⟩ : ∃ j,
        thresholdOrbit riccatiPassive (riccatiActive θ) z x (t₁ + (j + 1)) ≤ z) (by omega))
  refine ⟨t₁ + (m₀ + 1), ?_, hm₀_le.trans (by linarith)⟩
  rw [show t₁ + (m₀ + 1) = (t₁ + m₀) + 1 by omega, thresholdOrbit_succ, thresholdStep_of_gt hm₀_gt]
  exact (riccatiActive_strictMonoOn hθ hz_nn (riccati_thresholdOrbit_nonneg hθ z hx _) hm₀_gt).le

/-- Degree-1 lexicographic lift of the Riccati–Möbius threshold map on `ℤ ×ₗ ℝ`. -/
noncomputable def liftStep (θ z : ℝ) (p : ℤ ×ₗ ℝ) : ℤ ×ₗ ℝ :=
  if (ofLex p).2 > z then toLex ((ofLex p).1 + 1, riccatiActive θ (ofLex p).2)
  else toLex ((ofLex p).1, (ofLex p).2 + 1)

lemma liftStep_def (θ z : ℝ) (p : ℤ ×ₗ ℝ) :
    liftStep θ z p =
      if (ofLex p).2 > z then toLex ((ofLex p).1 + 1, riccatiActive θ (ofLex p).2)
      else toLex ((ofLex p).1, (ofLex p).2 + 1) := rfl

lemma liftStep_iterate_eq (θ z : ℝ) (m : ℤ) (u : ℝ) (t : ℕ) :
    (liftStep θ z)^[t] (toLex (m, u)) =
      toLex (m + (List.prefixCount (thresholdAction riccatiPassive (riccatiActive θ) z u) t : ℤ),
        thresholdOrbit riccatiPassive (riccatiActive θ) z u t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, List.prefixCount_succ, Nat.cast_add, thresholdOrbit_succ]
    simp only [liftStep, ofLex_toLex]
    by_cases h : z < thresholdOrbit riccatiPassive (riccatiActive θ) z u t
    · have ha : thresholdAction riccatiPassive (riccatiActive θ) z u t = true :=
        (thresholdAction_eq_true_iff _ _ _ _ _).mpr h
      rw [thresholdStep_of_gt h]
      simp only [gt_iff_lt, h, ↓reduceIte, ha, Nat.cast_one]
      congr 1; exact Prod.ext (by ring) rfl
    · have ha : thresholdAction riccatiPassive (riccatiActive θ) z u t = false :=
        (thresholdAction_eq_false_iff _ _ _ _ _).mpr (not_lt.mp h)
      rw [thresholdStep_of_le (not_lt.mp h)]
      simp only [gt_iff_lt, h, ↓reduceIte, ha, Bool.false_eq_true, Nat.cast_zero, add_zero,
        riccatiPassive_apply]

lemma liftStep_strictMono_trap {θ z : ℝ} (hθ : 0 < θ) (hz : riccatiFixedPt θ [true] < z)
    {p q : ℤ ×ₗ ℝ} (hp : (ofLex p).2 ∈ Icc (riccatiActive θ z) (z + 1))
    (hq : (ofLex q).2 ∈ Icc (riccatiActive θ z) (z + 1)) (hlt : p < q) :
    liftStep θ z p < liftStep θ z q := by
  have hz_nn : 0 ≤ z := (riccatiFixedPt_nonneg θ [true]).trans hz.le
  have hp_nn : 0 ≤ (ofLex p).2 := (riccatiActive_nonneg hθ hz_nn).trans hp.1
  have hq_nn : 0 ≤ (ofLex q).2 := (riccatiActive_nonneg hθ hz_nn).trans hq.1
  rw [Prod.Lex.lt_iff] at hlt
  simp only [liftStep]
  rcases hlt with hm | ⟨hm, hu⟩
  · split_ifs with h1 h2
    · exact Prod.Lex.lt_iff.mpr (Or.inl (by simp only [ofLex_toLex]; omega))
    · rcases eq_or_lt_of_le (Int.add_one_le_of_lt hm) with heq | hlt'
      · refine Prod.Lex.lt_iff.mpr (Or.inr ⟨by simp only [ofLex_toLex]; exact heq, ?_⟩)
        simp only [ofLex_toLex]
        have h1' : riccatiActive θ (ofLex p).2 ≤ riccatiActive θ (z + 1) :=
          (riccatiActive_strictMonoOn hθ).monotoneOn hp_nn (show 0 ≤ z + 1 by linarith) hp.2
        linarith [riccatiActive_add_one_lt hθ hz_nn, hq.1]
      · exact Prod.Lex.lt_iff.mpr (Or.inl (by simp only [ofLex_toLex]; exact hlt'))
    · exact Prod.Lex.lt_iff.mpr (Or.inl (by simp only [ofLex_toLex]; omega))
    · exact Prod.Lex.lt_iff.mpr (Or.inl (by simp only [ofLex_toLex]; exact hm))
  · split_ifs with h1 h2
    · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨by simp only [ofLex_toLex]; omega,
        by simp only [ofLex_toLex]; exact riccatiActive_strictMonoOn hθ hp_nn hq_nn hu⟩)
    · exfalso; linarith
    · exact Prod.Lex.lt_iff.mpr (Or.inl (by simp only [ofLex_toLex]; omega))
    · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨by simp only [ofLex_toLex]; exact hm,
        by simp only [ofLex_toLex]; linarith⟩)

lemma liftStep_iterate_strictMono_trap {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) {p q : ℤ ×ₗ ℝ}
    (hp : (ofLex p).2 ∈ Icc (riccatiActive θ z) (z + 1))
    (hq : (ofLex q).2 ∈ Icc (riccatiActive θ z) (z + 1))
    (hlt : p < q) (t : ℕ) : (liftStep θ z)^[t] p < (liftStep θ z)^[t] q := by
  induction t with
  | zero => simpa using hlt
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hmem : ∀ r : ℤ ×ₗ ℝ, (ofLex r).2 ∈ Icc (riccatiActive θ z) (z + 1) →
        (ofLex ((liftStep θ z)^[t] r)).2 ∈ Icc (riccatiActive θ z) (z + 1) := fun r hr ↦ by
      rw [show r = toLex ((ofLex r).1, (ofLex r).2) from rfl, liftStep_iterate_eq, ofLex_toLex]
      exact thresholdOrbit_mem_trap hθ hz hr t
    exact liftStep_strictMono_trap hθ hz (hmem p hp) (hmem q hq) ih

/-- Prefix count of active steps (`true`) along the threshold orbit from `u` at threshold `z`. -/
noncomputable def riccatiActCount (θ z u : ℝ) (k : ℕ) : ℕ :=
  List.prefixCount (thresholdAction riccatiPassive (riccatiActive θ) z u) k

lemma riccatiActCount_def (θ z u : ℝ) (k : ℕ) :
    riccatiActCount θ z u k =
      List.prefixCount (thresholdAction riccatiPassive (riccatiActive θ) z u) k := rfl

lemma riccatiActCount_add (θ z u : ℝ) (m n : ℕ) :
    riccatiActCount θ z u (m + n) =
      riccatiActCount θ z u m +
        riccatiActCount θ z (thresholdOrbit riccatiPassive (riccatiActive θ) z u m) n := by
  simp only [riccatiActCount, List.prefixCount_eq_sum, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have horb : thresholdOrbit riccatiPassive (riccatiActive θ) z u (m + i) =
      thresholdOrbit riccatiPassive (riccatiActive θ) z
        (thresholdOrbit riccatiPassive (riccatiActive θ) z u m) i := by
    simp only [thresholdOrbit_def, add_comm m i, Function.iterate_add_apply]
  have hact : thresholdAction riccatiPassive (riccatiActive θ) z u (m + i) =
      thresholdAction riccatiPassive (riccatiActive θ) z
        (thresholdOrbit riccatiPassive (riccatiActive θ) z u m) i := by
    simp only [thresholdAction_def, horb]
  rw [hact]

lemma riccatiActCount_mono_and_bound {θ z u v : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z)
    (hu : u ∈ Icc (riccatiActive θ z) (z + 1)) (hv : v ∈ Icc (riccatiActive θ z) (z + 1))
    (huv : u ≤ v) (k : ℕ) :
    riccatiActCount θ z u k ≤ riccatiActCount θ z v k ∧
    riccatiActCount θ z v k ≤ riccatiActCount θ z u k + 1 := by
  have h1 : (liftStep θ z)^[k] (toLex ((0 : ℤ), u)) ≤ (liftStep θ z)^[k] (toLex ((0 : ℤ), v)) := by
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · have hlt_lex : toLex ((0 : ℤ), u) < toLex ((0 : ℤ), v) :=
        Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hlt⟩)
      exact (liftStep_iterate_strictMono_trap hθ hz
        (p := toLex ((0 : ℤ), u)) (q := toLex ((0 : ℤ), v)) hu hv hlt_lex k).le
  have h2 : (liftStep θ z)^[k] (toLex ((0 : ℤ), v)) < (liftStep θ z)^[k] (toLex ((1 : ℤ), u)) := by
    have hlt_lex : toLex ((0 : ℤ), v) < toLex ((1 : ℤ), u) :=
      Prod.Lex.lt_iff.mpr (Or.inl zero_lt_one)
    exact liftStep_iterate_strictMono_trap hθ hz
      (p := toLex ((0 : ℤ), v)) (q := toLex ((1 : ℤ), u)) hv hu hlt_lex k
  rw [liftStep_iterate_eq, liftStep_iterate_eq] at h1 h2
  have h1' : (riccatiActCount θ z u k : ℤ) ≤ riccatiActCount θ z v k := by
    simpa [riccatiActCount] using (Prod.Lex.le_iff.mp h1).elim le_of_lt (fun h ↦ h.1.le)
  have h2' : (riccatiActCount θ z v k : ℤ) ≤ 1 + riccatiActCount θ z u k := by
    simpa [riccatiActCount] using (Prod.Lex.lt_iff.mp h2).elim le_of_lt (fun h ↦ h.1.le)
  omega

private lemma riccatiActCount_lower_add_bounds {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) (m n : ℕ) :
    riccatiActCount θ z (riccatiActive θ z) m + riccatiActCount θ z (riccatiActive θ z) n ≤
      riccatiActCount θ z (riccatiActive θ z) (m + n) ∧
    riccatiActCount θ z (riccatiActive θ z) (m + n) ≤
      riccatiActCount θ z (riccatiActive θ z) m +
        riccatiActCount θ z (riccatiActive θ z) n + 1 := by
  have hφ1_lt : riccatiActive θ z < z := riccatiActive_lt_self_of_fixedPt_lt hθ hz
  have hmem0 : riccatiActive θ z ∈ Icc (riccatiActive θ z) (z + 1) := ⟨le_rfl, by linarith⟩
  have hmemm := thresholdOrbit_mem_trap hθ hz hmem0 m
  have hb := riccatiActCount_mono_and_bound hθ hz hmem0 hmemm hmemm.1 n
  rw [riccatiActCount_add]; omega

private lemma riccatiActCount_upper_add_bounds {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) (m n : ℕ) :
    riccatiActCount θ z (z + 1) m + riccatiActCount θ z (z + 1) n ≤
      riccatiActCount θ z (z + 1) (m + n) + 1 ∧
    riccatiActCount θ z (z + 1) (m + n) ≤
      riccatiActCount θ z (z + 1) m + riccatiActCount θ z (z + 1) n := by
  have hφ1_lt : riccatiActive θ z < z := riccatiActive_lt_self_of_fixedPt_lt hθ hz
  have hmem1 : z + 1 ∈ Icc (riccatiActive θ z) (z + 1) := ⟨by linarith, le_rfl⟩
  have hmemm := thresholdOrbit_mem_trap hθ hz hmem1 m
  have hb := riccatiActCount_mono_and_bound hθ hz hmemm hmem1 hmemm.2 n
  rw [riccatiActCount_add]; omega

lemma riccatiActCount_lower_mul_bounds {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) (k n : ℕ) :
    k * riccatiActCount θ z (riccatiActive θ z) n ≤
      riccatiActCount θ z (riccatiActive θ z) (k * n) ∧
    riccatiActCount θ z (riccatiActive θ z) (k * n) ≤
      k * (riccatiActCount θ z (riccatiActive θ z) n + 1) := by
  induction k with
  | zero => simp [riccatiActCount]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
    have h := riccatiActCount_lower_add_bounds hθ hz (k * n) n
    omega

lemma riccatiActCount_upper_mul_bounds {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) (k n : ℕ) (hk : 1 ≤ k) :
    k * riccatiActCount θ z (z + 1) n ≤
      riccatiActCount θ z (z + 1) (k * n) + (k - 1) ∧
    riccatiActCount θ z (z + 1) (k * n) ≤ k * riccatiActCount θ z (z + 1) n := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hpos
    · simp
    · rw [Nat.succ_mul, Nat.succ_mul]
      have h := riccatiActCount_upper_add_bounds hθ hz (k * n) n
      have ih' := ih (by omega)
      omega

/-- Poincaré rotation number $\rho(T_z)$ of the Riccati–Möbius threshold gap map at threshold $z$,
defined via Fekete superadditivity of the active-step count from $\varphi_1(z)$. -/
noncomputable def riccatiRotNum (θ z : ℝ) : ℝ :=
  ⨆ n : ℕ, (riccatiActCount θ z (riccatiActive θ z) (n + 1) : ℝ) / (n + 1 : ℝ)

lemma riccatiRotNum_def (θ z : ℝ) :
    riccatiRotNum θ z =
      ⨆ n : ℕ, (riccatiActCount θ z (riccatiActive θ z) (n + 1) : ℝ) / (n + 1 : ℝ) := rfl

private lemma riccatiRotNum_bddAbove (θ z : ℝ) :
    BddAbove (range fun n : ℕ ↦
      (riccatiActCount θ z (riccatiActive θ z) (n + 1) : ℝ) / (n + 1 : ℝ)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast List.prefixCount_le _ _

lemma riccatiRotNum_lower_bounds {θ z : ℝ} (hθ : 0 < θ) (hz : riccatiFixedPt θ [true] < z)
    {n : ℕ} (hn : 1 ≤ n) :
    (riccatiActCount θ z (riccatiActive θ z) n : ℝ) ≤ (n : ℝ) * riccatiRotNum θ z ∧
    (n : ℝ) * riccatiRotNum θ z ≤ (riccatiActCount θ z (riccatiActive θ z) n : ℝ) + 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · rw [← div_le_iff₀' hn_pos]
    have hle := le_ciSup (riccatiRotNum_bddAbove θ z) (n - 1)
    rwa [show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast Nat.sub_add_cancel hn,
      show n - 1 + 1 = n by omega] at hle
  · rw [← le_div_iff₀' hn_pos]
    refine ciSup_le fun m ↦ ?_
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    have h1 := (riccatiActCount_lower_mul_bounds hθ hz n (m + 1)).1
    have h2 := (riccatiActCount_lower_mul_bounds hθ hz (m + 1) n).2
    rw [Nat.mul_comm n (m + 1)] at h1
    have h12 : n * riccatiActCount θ z (riccatiActive θ z) (m + 1) ≤
        (m + 1) * (riccatiActCount θ z (riccatiActive θ z) n + 1) := h1.trans h2
    have hcast : ((n * riccatiActCount θ z (riccatiActive θ z) (m + 1) : ℕ) : ℝ) ≤
        (((m + 1) * (riccatiActCount θ z (riccatiActive θ z) n + 1) : ℕ) : ℝ) := by
      exact_mod_cast h12
    push_cast at hcast; linarith

lemma riccatiRotNum_upper_bounds {θ z : ℝ} (hθ : 0 < θ) (hz : riccatiFixedPt θ [true] < z)
    {n : ℕ} (hn : 1 ≤ n) :
    (riccatiActCount θ z (z + 1) n : ℝ) - 1 ≤ (n : ℝ) * riccatiRotNum θ z ∧
    (n : ℝ) * riccatiRotNum θ z ≤ (riccatiActCount θ z (z + 1) n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hφ1_lt : riccatiActive θ z < z := riccatiActive_lt_self_of_fixedPt_lt hθ hz
  have hmem0 : riccatiActive θ z ∈ Icc (riccatiActive θ z) (z + 1) := ⟨le_rfl, by linarith⟩
  have hmem1 : z + 1 ∈ Icc (riccatiActive θ z) (z + 1) := ⟨by linarith, le_rfl⟩
  constructor
  · have hcmp := (riccatiActCount_mono_and_bound hθ hz hmem0 hmem1 (by linarith) n).2
    have hlo := (riccatiRotNum_lower_bounds hθ hz hn).1
    have hcast : (riccatiActCount θ z (z + 1) n : ℝ) ≤
        (riccatiActCount θ z (riccatiActive θ z) n : ℝ) + 1 := by exact_mod_cast hcmp
    linarith
  · rw [← le_div_iff₀' hn_pos]
    refine ciSup_le fun m ↦ ?_
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    have h1 := (riccatiActCount_lower_mul_bounds hθ hz n (m + 1)).1
    have hcmp := (riccatiActCount_mono_and_bound hθ hz hmem0 hmem1 (by linarith) ((m + 1) * n)).1
    have h2 := (riccatiActCount_upper_mul_bounds hθ hz (m + 1) n (by omega)).2
    rw [Nat.mul_comm n (m + 1)] at h1
    have h12 : n * riccatiActCount θ z (riccatiActive θ z) (m + 1) ≤
        (m + 1) * riccatiActCount θ z (z + 1) n := (h1.trans hcmp).trans h2
    have hcast : ((n * riccatiActCount θ z (riccatiActive θ z) (m + 1) : ℕ) : ℝ) ≤
        (((m + 1) * riccatiActCount θ z (z + 1) n : ℕ) : ℝ) := by exact_mod_cast h12
    push_cast at hcast; linarith

lemma riccatiRotNum_mem_Ioo {θ z : ℝ} (hθ : 0 < θ) (hz : riccatiFixedPt θ [true] < z) :
    riccatiRotNum θ z ∈ Ioo (0 : ℝ) 1 := by
  have hz_nn : 0 ≤ z := (riccatiFixedPt_nonneg θ [true]).trans hz.le
  constructor
  · obtain ⟨N, hN⟩ := exists_nat_gt (z - riccatiActive θ z)
    have hpos : 1 ≤ riccatiActCount θ z (riccatiActive θ z) (N + 1) := by
      by_contra h0
      have hzero : riccatiActCount θ z (riccatiActive θ z) (N + 1) = 0 := by omega
      have hall0 : ∀ j < N + 1,
          thresholdOrbit riccatiPassive (riccatiActive θ) z (riccatiActive θ z) j ≤ z := by
        intro j hj
        rw [← thresholdAction_eq_false_iff]
        by_contra hne
        have htrue : thresholdAction riccatiPassive (riccatiActive θ) z (riccatiActive θ z) j =
            true := Bool.eq_true_of_not_eq_false hne
        have hsum : 1 ≤ riccatiActCount θ z (riccatiActive θ z) (N + 1) := by
          rw [riccatiActCount, List.prefixCount_eq_sum]
          calc 1 = (if thresholdAction riccatiPassive (riccatiActive θ) z (riccatiActive θ z) j
                    then 1 else 0) := by rw [htrue]; rfl
            _ ≤ _ := Finset.single_le_sum (f := fun i ↦ if thresholdAction riccatiPassive
                  (riccatiActive θ) z (riccatiActive θ z) i then 1 else 0)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hj)
        omega
      have hpass : ∀ j ≤ N,
          thresholdOrbit riccatiPassive (riccatiActive θ) z (riccatiActive θ z) j =
            riccatiActive θ z + j := fun j hj ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [thresholdOrbit_succ, thresholdStep_of_le (hall0 j (by omega)), riccatiPassive_apply,
            ih (by omega)]
          push_cast; ring
      linarith [hall0 N (by omega), hpass N le_rfl]
    have hlo := (riccatiRotNum_lower_bounds hθ hz (n := N + 1) (by omega)).1
    have h1 : (1 : ℝ) ≤ riccatiActCount θ z (riccatiActive θ z) (N + 1) := by exact_mod_cast hpos
    nlinarith [show (0 : ℝ) < (N + 1 : ℕ) by positivity]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ,
        thresholdOrbit riccatiPassive (riccatiActive θ) z (z + 1) m ≤ z := by
      by_contra hstay; push Not at hstay
      have hdec := abs_sub_riccatiFixedPt_rotate_le hθ (w := [true]) (by simp)
        (X := thresholdOrbit riccatiPassive (riccatiActive θ) z (z + 1)) (T := 0)
        (by rw [thresholdOrbit_zero]; linarith) fun s ↦ by
          rw [zero_add, thresholdOrbit_succ, thresholdStep_of_gt (hstay s)]
          simp only [List.length_singleton, Nat.mod_one, List.getElem_cons_zero, riccatiBranch_true]
      have hq1 : 1 / (θ + 1) ^ 2 < 1 := by rw [div_lt_one (by nlinarith)]; nlinarith
      have hlim : Tendsto (fun s : ℕ ↦
          |z + 1 - riccatiFixedPt θ [true]| * (1 / (θ + 1) ^ 2) ^ s) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq1).const_mul _
      obtain ⟨s, hs⟩ := (hlim.eventually (gt_mem_nhds (sub_pos.mpr hz))).exists
      have hds := hdec s
      simp only [zero_add, thresholdOrbit_zero, List.length_singleton, Nat.div_one,
        List.rotate_singleton] at hds
      linarith [(le_abs_self _).trans hds, hstay s]
    have hlt : riccatiActCount θ z (z + 1) (m + 1) ≤ m := by
      rw [riccatiActCount, List.prefixCount_eq_sum, Finset.sum_range_succ,
        (thresholdAction_eq_false_iff _ _ _ _ _).mpr hm]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [← List.prefixCount_eq_sum]
      exact List.prefixCount_le _ _
    have hhi := (riccatiRotNum_upper_bounds hθ hz (n := m + 1) (by omega)).2
    have hcast : (riccatiActCount θ z (z + 1) (m + 1) : ℝ) ≤ m := by exact_mod_cast hlt
    have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    push_cast at hhi; nlinarith

private lemma liftStep_le_of_le_threshold {θ z₁ z₂ : ℝ} (hθ : 0 < θ)
    (hz₁ : riccatiFixedPt θ [true] < z₁) (hle : z₁ ≤ z₂) (hdiff : z₂ - z₁ ≤ θ)
    {p q : ℤ ×ₗ ℝ} (hp : (ofLex p).2 ∈ Icc (riccatiActive θ z₂) (z₂ + 1))
    (hq : (ofLex q).2 ∈ Icc (riccatiActive θ z₁) (z₁ + 1)) (hpq : p ≤ q) :
    liftStep θ z₂ p ≤ liftStep θ z₁ q := by
  have hz₁_nn : 0 ≤ z₁ := (riccatiFixedPt_nonneg θ [true]).trans hz₁.le
  have hz₂_nn : 0 ≤ z₂ := hz₁_nn.trans hle
  have hp_nn : 0 ≤ (ofLex p).2 := (riccatiActive_nonneg hθ hz₂_nn).trans hp.1
  have hq_nn : 0 ≤ (ofLex q).2 := (riccatiActive_nonneg hθ hz₁_nn).trans hq.1
  have hgap : riccatiActive θ (z₂ + 1) < riccatiActive θ z₁ + 1 := by
    have hlip := abs_riccatiActive_sub_le hθ (show 0 ≤ z₂ + 1 by linarith) hz₁_nn
    have h1 : riccatiActive θ (z₂ + 1) - riccatiActive θ z₁ ≤
        (1 / (θ + 1) ^ 2) * (z₂ + 1 - z₁) := by
      have := (le_abs_self _).trans hlip
      rwa [abs_of_nonneg (by linarith : 0 ≤ z₂ + 1 - z₁)] at this
    have h2 : (1 / (θ + 1) ^ 2) * (z₂ + 1 - z₁) ≤ 1 / (θ + 1) := by
      calc (1 / (θ + 1) ^ 2) * (z₂ + 1 - z₁)
          ≤ (1 / (θ + 1) ^ 2) * (θ + 1) := by gcongr; linarith
        _ = 1 / (θ + 1) := by field_simp [show θ + 1 ≠ 0 by linarith]
    have h3 : 1 / (θ + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h21 : liftStep θ z₂ p ≤ liftStep θ z₁ p := by
    simp only [liftStep]
    by_cases h2 : z₂ < (ofLex p).2
    · have h1 : z₁ < (ofLex p).2 := hle.trans_lt h2; simp [h1, h2]
    · by_cases h1 : z₁ < (ofLex p).2
      · simp only [gt_iff_lt, h1, h2, ↓reduceIte]
        exact (Prod.Lex.lt_iff.mpr (Or.inl (by simp only [ofLex_toLex]; omega))).le
      · simp [h1, h2]
  refine h21.trans ?_
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · rw [Prod.Lex.lt_iff] at hlt
    simp only [liftStep]
    rcases hlt with hm | ⟨hm, hu⟩
    · split_ifs with h1 h2
      · exact (Prod.Lex.lt_iff.mpr (Or.inl (by simp only [ofLex_toLex]; omega))).le
      · rcases eq_or_lt_of_le (Int.add_one_le_of_lt hm) with heq | hlt'
        · refine (Prod.Lex.lt_iff.mpr (Or.inr ⟨by simp only [ofLex_toLex]; exact heq, ?_⟩)).le
          simp only [ofLex_toLex]
          have h1' := (riccatiActive_strictMonoOn hθ).monotoneOn hp_nn
            (show 0 ≤ z₂ + 1 by linarith) hp.2
          linarith [hq.1]
        · exact (Prod.Lex.lt_iff.mpr (Or.inl (by simp only [ofLex_toLex]; exact hlt'))).le
      · exact (Prod.Lex.lt_iff.mpr (Or.inl (by simp only [ofLex_toLex]; omega))).le
      · exact (Prod.Lex.lt_iff.mpr (Or.inl (by simp only [ofLex_toLex]; exact hm))).le
    · split_ifs with h1 h2
      · exact (Prod.Lex.lt_iff.mpr (Or.inr ⟨by simp only [ofLex_toLex]; omega,
          by simp only [ofLex_toLex]; exact riccatiActive_strictMonoOn hθ hp_nn hq_nn hu⟩)).le
      · exfalso; linarith
      · exact (Prod.Lex.lt_iff.mpr (Or.inl (by simp only [ofLex_toLex]; omega))).le
      · exact (Prod.Lex.lt_iff.mpr (Or.inr ⟨by simp only [ofLex_toLex]; exact hm,
          by simp only [ofLex_toLex]; linarith⟩)).le

lemma riccatiRotNum_antitone {θ : ℝ} (hθ : 0 < θ) :
    AntitoneOn (riccatiRotNum θ) (Ioi (riccatiFixedPt θ [true])) := by
  have hstep : ∀ z₁ z₂ : ℝ, riccatiFixedPt θ [true] < z₁ → z₁ ≤ z₂ → z₂ - z₁ ≤ θ →
      riccatiRotNum θ z₂ ≤ riccatiRotNum θ z₁ := fun z₁ z₂ hz₁ hle hdiff ↦ by
    have hz₁_nn : 0 ≤ z₁ := (riccatiFixedPt_nonneg θ [true]).trans hz₁.le
    have hz₂_nn : 0 ≤ z₂ := hz₁_nn.trans hle
    have hz₂ : riccatiFixedPt θ [true] < z₂ := hz₁.trans_le hle
    have hgap : riccatiActive θ (z₂ + 1) < riccatiActive θ z₁ + 1 := by
      have hlip := abs_riccatiActive_sub_le hθ (show 0 ≤ z₂ + 1 by linarith) hz₁_nn
      have h1 : riccatiActive θ (z₂ + 1) - riccatiActive θ z₁ ≤
          (1 / (θ + 1) ^ 2) * (z₂ + 1 - z₁) := by
        have := (le_abs_self _).trans hlip
        rwa [abs_of_nonneg (by linarith : 0 ≤ z₂ + 1 - z₁)] at this
      have h2 : (1 / (θ + 1) ^ 2) * (z₂ + 1 - z₁) ≤ 1 / (θ + 1) := by
        calc (1 / (θ + 1) ^ 2) * (z₂ + 1 - z₁)
            ≤ (1 / (θ + 1) ^ 2) * (θ + 1) := by gcongr; linarith
          _ = 1 / (θ + 1) := by field_simp [show θ + 1 ≠ 0 by linarith]
      have h3 : 1 / (θ + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hiter : ∀ k : ℕ, (liftStep θ z₂)^[k] (toLex ((0 : ℤ), riccatiActive θ z₂)) ≤
        (liftStep θ z₁)^[k] (toLex ((0 : ℤ), z₁ + 1)) := fun k ↦ by
      induction k with
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        have hlt1 := riccatiActive_strictMonoOn hθ hz₂_nn (show 0 ≤ z₂ + 1 by linarith)
          (show z₂ < z₂ + 1 by linarith)
        have hlt2 := riccatiActive_lt_self_of_fixedPt_lt hθ hz₁
        have hlt_real : riccatiActive θ z₂ < z₁ + 1 := by linarith
        exact (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hlt_real⟩) :
          toLex ((0 : ℤ), riccatiActive θ z₂) < toLex ((0 : ℤ), z₁ + 1)).le
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hmem2 : (ofLex ((liftStep θ z₂)^[k] (toLex ((0 : ℤ), riccatiActive θ z₂)))).2 ∈
            Icc (riccatiActive θ z₂) (z₂ + 1) := by
          rw [liftStep_iterate_eq, ofLex_toLex]
          exact thresholdOrbit_mem_trap hθ hz₂
            ⟨le_rfl, by linarith [riccatiActive_lt_self_of_fixedPt_lt hθ hz₂]⟩ k
        have hmem1 : (ofLex ((liftStep θ z₁)^[k] (toLex ((0 : ℤ), z₁ + 1)))).2 ∈
            Icc (riccatiActive θ z₁) (z₁ + 1) := by
          rw [liftStep_iterate_eq, ofLex_toLex]
          exact thresholdOrbit_mem_trap hθ hz₁
            ⟨by linarith [riccatiActive_lt_self_of_fixedPt_lt hθ hz₁], le_rfl⟩ k
        exact liftStep_le_of_le_threshold hθ hz₁ hle hdiff hmem2 hmem1 ih
    refine ciSup_le fun n ↦ ?_
    have hlim : ∀ m : ℕ, 1 ≤ m →
        (riccatiActCount θ z₂ (riccatiActive θ z₂) (n + 1) : ℝ) / (n + 1 : ℝ) ≤
          riccatiRotNum θ z₁ + 1 / ((m * (n + 1) : ℕ) : ℝ) := fun m hm ↦ by
      have hkm := hiter (m * (n + 1))
      rw [liftStep_iterate_eq, liftStep_iterate_eq] at hkm
      have hcntm : (riccatiActCount θ z₂ (riccatiActive θ z₂) (m * (n + 1)) : ℤ) ≤
          riccatiActCount θ z₁ (z₁ + 1) (m * (n + 1)) := by
        simpa [riccatiActCount] using (Prod.Lex.le_iff.mp hkm).elim le_of_lt (fun h ↦ h.1.le)
      have hmul := (riccatiActCount_lower_mul_bounds hθ hz₂ m (n + 1)).1
      have hup := (riccatiRotNum_upper_bounds hθ hz₁ (n := m * (n + 1)) (by nlinarith)).1
      have hcast1 : (m : ℝ) * riccatiActCount θ z₂ (riccatiActive θ z₂) (n + 1) ≤
          riccatiActCount θ z₁ (z₁ + 1) (m * (n + 1)) := by
        exact_mod_cast (hmul.trans (Int.ofNat_le.mp hcntm))
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      rw [div_le_iff₀ (by positivity)]
      have h1 : (m : ℝ) * riccatiActCount θ z₂ (riccatiActive θ z₂) (n + 1) ≤
          (m * (n + 1) : ℕ) * riccatiRotNum θ z₁ + 1 := by linarith
      have hmn_eq : ((m * (n + 1) : ℕ) : ℝ) = (m : ℝ) * (n + 1 : ℝ) := by push_cast; ring
      rw [hmn_eq] at h1 ⊢
      have hdiv := div_le_div_of_nonneg_right h1 hm_pos.le
      field_simp [hm_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)] at hdiv ⊢
      linarith
    by_contra hgt; push Not at hgt
    obtain ⟨m, hm⟩ := exists_nat_gt (1 /
      ((riccatiActCount θ z₂ (riccatiActive θ z₂) (n + 1) : ℝ) / (n + 1 : ℝ) -
        riccatiRotNum θ z₁))
    have hstep_m := hlim (m + 1) (by omega)
    have hdiff_pos : 0 < (riccatiActCount θ z₂ (riccatiActive θ z₂) (n + 1) : ℝ) / (n + 1 : ℝ) -
        riccatiRotNum θ z₁ := by linarith
    have hbound : 1 / (((m + 1) * (n + 1) : ℕ) : ℝ) <
        (riccatiActCount θ z₂ (riccatiActive θ z₂) (n + 1) : ℝ) / (n + 1 : ℝ) -
          riccatiRotNum θ z₁ := by
      rw [div_lt_iff₀ (by positivity)]
      have hm' : 1 < (m : ℝ) * ((riccatiActCount θ z₂ (riccatiActive θ z₂) (n + 1) : ℝ) /
          (n + 1 : ℝ) - riccatiRotNum θ z₁) := (div_lt_iff₀ hdiff_pos).mp hm
      have hge : (m : ℝ) ≤ (((m + 1) * (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : m ≤ (m + 1) * (n + 1))
      nlinarith
    linarith
  intro z₁ hz₁ z₂ hz₂ hle
  obtain ⟨N, hN⟩ := exists_nat_gt ((z₂ - z₁) / θ)
  have hchain : ∀ k : ℕ, k ≤ N + 1 →
      riccatiRotNum θ (z₁ + (k : ℝ) * ((z₂ - z₁) / (N + 1 : ℝ))) ≤ riccatiRotNum θ z₁ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hz_k : riccatiFixedPt θ [true] < z₁ + (k : ℝ) * ((z₂ - z₁) / (N + 1 : ℝ)) := by
        have : 0 ≤ (k : ℝ) * ((z₂ - z₁) / (N + 1 : ℝ)) :=
          mul_nonneg (Nat.cast_nonneg k) (div_nonneg (by linarith) (by positivity))
        linarith [show riccatiFixedPt θ [true] < z₁ from hz₁]
      have hstep_le : z₁ + (k : ℝ) * ((z₂ - z₁) / (N + 1 : ℝ)) ≤
          z₁ + ((k + 1 : ℕ) : ℝ) * ((z₂ - z₁) / (N + 1 : ℝ)) := by
        push_cast
        nlinarith [div_nonneg (show 0 ≤ z₂ - z₁ by linarith) (show (0 : ℝ) ≤ N + 1 by positivity)]
      have hstep_diff :
          (z₁ + ((k + 1 : ℕ) : ℝ) * ((z₂ - z₁) / (N + 1 : ℝ))) -
            (z₁ + (k : ℝ) * ((z₂ - z₁) / (N + 1 : ℝ))) ≤ θ := by
        push_cast
        have heq : (z₁ + ((k : ℝ) + 1) * ((z₂ - z₁) / (N + 1 : ℝ))) -
            (z₁ + (k : ℝ) * ((z₂ - z₁) / (N + 1 : ℝ))) = (z₂ - z₁) / (N + 1 : ℝ) := by ring
        rw [heq, div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ hθ).mp hN
        nlinarith
      exact (hstep _ _ hz_k hstep_le hstep_diff).trans (ih (by omega))
  have hfinal := hchain (N + 1) le_rfl
  rw [show z₁ + ((N + 1 : ℕ) : ℝ) * ((z₂ - z₁) / (N + 1 : ℝ)) = z₂ by
    push_cast; field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]; ring] at hfinal
  exact hfinal

private lemma exists_good_trap_point {θ z₀ : ℝ} (hθ : 0 < θ) (hz₀ : riccatiFixedPt θ [true] < z₀)
    (K : ℕ) :
    ∃ x₀ ∈ Ioo (riccatiActive θ z₀) (z₀ + 1),
      ∀ j < K, thresholdOrbit riccatiPassive (riccatiActive θ) z₀ x₀ j ≠ z₀ := by
  have hz₀_nn : 0 ≤ z₀ := (riccatiFixedPt_nonneg θ [true]).trans hz₀.le
  have hφ1_lt : riccatiActive θ z₀ < z₀ := riccatiActive_lt_self_of_fixedPt_lt hθ hz₀
  have hstep_inj : InjOn (thresholdStep riccatiPassive (riccatiActive θ) z₀)
      (Icc (riccatiActive θ z₀) (z₀ + 1)) := by
    intro a ha b hb hab
    have ha_nn : 0 ≤ a := (riccatiActive_nonneg hθ hz₀_nn).trans ha.1
    have hb_nn : 0 ≤ b := (riccatiActive_nonneg hθ hz₀_nn).trans hb.1
    by_cases h1 : z₀ < a <;> by_cases h2 : z₀ < b
    · rw [thresholdStep_of_gt h1, thresholdStep_of_gt h2] at hab
      exact (riccatiActive_strictMonoOn hθ).injOn ha_nn hb_nn hab
    · rw [thresholdStep_of_gt h1, thresholdStep_of_le (not_lt.mp h2), riccatiPassive_apply] at hab
      have hle := (riccatiActive_strictMonoOn hθ).monotoneOn ha_nn
        (show 0 ≤ z₀ + 1 by linarith) ha.2
      linarith [riccatiActive_add_one_lt hθ hz₀_nn, hb.1]
    · rw [thresholdStep_of_le (not_lt.mp h1), thresholdStep_of_gt h2, riccatiPassive_apply] at hab
      have hle := (riccatiActive_strictMonoOn hθ).monotoneOn hb_nn
        (show 0 ≤ z₀ + 1 by linarith) hb.2
      linarith [riccatiActive_add_one_lt hθ hz₀_nn, ha.1]
    · rw [thresholdStep_of_le (not_lt.mp h1), thresholdStep_of_le (not_lt.mp h2),
        riccatiPassive_apply, riccatiPassive_apply] at hab; linarith
  have horb_inj : ∀ j : ℕ, InjOn (fun u ↦ thresholdOrbit riccatiPassive (riccatiActive θ) z₀ u j)
      (Icc (riccatiActive θ z₀) (z₀ + 1)) := fun j ↦ by
    induction j with
    | zero => intro a _ b _ h; simpa using h
    | succ j ih =>
      intro a ha b hb h
      simp only [thresholdOrbit_succ] at h
      exact ih ha hb (hstep_inj (thresholdOrbit_mem_trap hθ hz₀ ha j)
        (thresholdOrbit_mem_trap hθ hz₀ hb j) h)
  have hbad_fin : (⋃ j ∈ Finset.range K,
      {u ∈ Icc (riccatiActive θ z₀) (z₀ + 1) |
        thresholdOrbit riccatiPassive (riccatiActive θ) z₀ u j = z₀}).Finite := by
    refine (Finset.finite_toSet _).biUnion fun j _ ↦ ?_
    have hsub : {u ∈ Icc (riccatiActive θ z₀) (z₀ + 1) |
        thresholdOrbit riccatiPassive (riccatiActive θ) z₀ u j = z₀}.Subsingleton := fun a ha b hb ↦
      horb_inj j ha.1 hb.1 (ha.2.trans hb.2.symm)
    exact hsub.finite
  have hIoo_inf : (Ioo (riccatiActive θ z₀) (z₀ + 1)).Infinite := by
    have hinj : Function.Injective (fun n : ℕ ↦
        riccatiActive θ z₀ + (z₀ + 1 - riccatiActive θ z₀) / ((n + 2 : ℕ) : ℝ)) := by
      intro m n h
      have hpos : 0 < z₀ + 1 - riccatiActive θ z₀ := by linarith
      have hdiv : ((m + 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by
        have h1 : (z₀ + 1 - riccatiActive θ z₀) / ((m + 2 : ℕ) : ℝ) =
            (z₀ + 1 - riccatiActive θ z₀) / ((n + 2 : ℕ) : ℝ) := by linarith
        rw [div_eq_div_iff (by positivity) (by positivity)] at h1
        exact mul_left_cancel₀ hpos.ne' h1.symm
      exact_mod_cast Nat.add_right_cancel (by exact_mod_cast hdiv : m + 2 = n + 2)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    have hpos : 0 < z₀ + 1 - riccatiActive θ z₀ := by linarith
    have hgt1 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    refine ⟨by linarith [div_pos hpos (by positivity : (0 : ℝ) < (n + 2 : ℕ))], ?_⟩
    have hlt : (z₀ + 1 - riccatiActive θ z₀) / ((n + 2 : ℕ) : ℝ) < z₀ + 1 - riccatiActive θ z₀ :=
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  obtain ⟨x₀, hx₀_in, hx₀_good⟩ := (hIoo_inf.sdiff hbad_fin).nonempty
  refine ⟨x₀, hx₀_in, fun j hj heq ↦ hx₀_good ?_⟩
  exact mem_biUnion (Finset.mem_range.mpr hj) ⟨⟨hx₀_in.1.le, hx₀_in.2.le⟩, heq⟩

private lemma locally_const_thresholdAction_of_avoid {θ z₀ x₀ : ℝ} (hθ : 0 < θ)
    (hz₀ : riccatiFixedPt θ [true] < z₀) (hx₀_in : x₀ ∈ Ioo (riccatiActive θ z₀) (z₀ + 1))
    {K : ℕ} (hx₀_ne : ∀ j < K, thresholdOrbit riccatiPassive (riccatiActive θ) z₀ x₀ j ≠ z₀) :
    ∀ j ≤ K, ∃ δ > 0, ∀ z, |z - z₀| < δ →
      (∀ i < j, thresholdAction riccatiPassive (riccatiActive θ) z x₀ i =
        thresholdAction riccatiPassive (riccatiActive θ) z₀ x₀ i) ∧
      Tendsto (fun w ↦ thresholdOrbit riccatiPassive (riccatiActive θ) w x₀ j)
        (𝓝 z₀) (𝓝 (thresholdOrbit riccatiPassive (riccatiActive θ) z₀ x₀ j)) := by
  have hz₀_nn : 0 ≤ z₀ := (riccatiFixedPt_nonneg θ [true]).trans hz₀.le
  intro j hj
  induction j with
  | zero =>
    exact ⟨1, zero_lt_one, fun _ _ ↦ ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), by simp⟩⟩
  | succ j ih =>
    obtain ⟨δ₁, hδ₁_pos, hih⟩ := ih (by omega)
    have hlim_j : Tendsto (fun w ↦ thresholdOrbit riccatiPassive (riccatiActive θ) w x₀ j)
        (𝓝 z₀) (𝓝 (thresholdOrbit riccatiPassive (riccatiActive θ) z₀ x₀ j)) :=
      (hih z₀ (by simpa)).2
    have hne_j := hx₀_ne j (by omega)
    have hlim_sub : Tendsto (fun w ↦ thresholdOrbit riccatiPassive (riccatiActive θ) w x₀ j - w)
        (𝓝 z₀) (𝓝 (thresholdOrbit riccatiPassive (riccatiActive θ) z₀ x₀ j - z₀)) :=
      hlim_j.sub tendsto_id
    rcases lt_or_gt_of_ne hne_j with hlt | hgt
    · obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhds_nhds.mp hlim_sub
        (z₀ - thresholdOrbit riccatiPassive (riccatiActive θ) z₀ x₀ j) (by linarith)
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun z hz ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · exact (hih z (hz.trans_le (min_le_left _ _))).1 i hi'
        · have hdist := hδ₂ (by simpa [Real.dist_eq] using hz.trans_le (min_le_right _ _))
          rw [Real.dist_eq] at hdist
          have hle_z : thresholdOrbit riccatiPassive (riccatiActive θ) z x₀ i ≤ z := by
            linarith [(le_abs_self _).trans hdist.le]
          rw [(thresholdAction_eq_false_iff _ _ _ _ _).mpr hle_z,
            (thresholdAction_eq_false_iff _ _ _ _ _).mpr hlt.le]
      · have hev : (fun w ↦ thresholdOrbit riccatiPassive (riccatiActive θ) w x₀ (j + 1)) =ᶠ[𝓝 z₀]
            (fun w ↦ thresholdOrbit riccatiPassive (riccatiActive θ) w x₀ j + 1) := by
          filter_upwards [Metric.ball_mem_nhds z₀ hδ₂_pos] with w hw
          have hdist := hδ₂ hw
          rw [Real.dist_eq] at hdist
          have hle_w : thresholdOrbit riccatiPassive (riccatiActive θ) w x₀ j ≤ w := by
            linarith [(le_abs_self _).trans hdist.le]
          rw [thresholdOrbit_succ, thresholdStep_of_le hle_w, riccatiPassive_apply]
        rw [thresholdOrbit_succ, thresholdStep_of_le hlt.le, riccatiPassive_apply]
        exact (hlim_j.add tendsto_const_nhds).congr' hev.symm
    · obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhds_nhds.mp hlim_sub
        (thresholdOrbit riccatiPassive (riccatiActive θ) z₀ x₀ j - z₀) (by linarith)
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun z hz ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · exact (hih z (hz.trans_le (min_le_left _ _))).1 i hi'
        · have hdist := hδ₂ (by simpa [Real.dist_eq] using hz.trans_le (min_le_right _ _))
          rw [Real.dist_eq, abs_lt] at hdist
          have hgt_z : z < thresholdOrbit riccatiPassive (riccatiActive θ) z x₀ i := by
            linarith [hdist.1]
          rw [(thresholdAction_eq_true_iff _ _ _ _ _).mpr hgt_z,
            (thresholdAction_eq_true_iff _ _ _ _ _).mpr hgt]
      · have hev : (fun w ↦ thresholdOrbit riccatiPassive (riccatiActive θ) w x₀ (j + 1)) =ᶠ[𝓝 z₀]
            (fun w ↦ riccatiActive θ (thresholdOrbit riccatiPassive (riccatiActive θ) w x₀ j)) := by
          filter_upwards [Metric.ball_mem_nhds z₀ hδ₂_pos] with w hw
          have hdist := hδ₂ hw
          rw [Real.dist_eq, abs_lt] at hdist
          have hgt_w : w < thresholdOrbit riccatiPassive (riccatiActive θ) w x₀ j := by
            linarith [hdist.1]
          rw [thresholdOrbit_succ, thresholdStep_of_gt hgt_w]
        rw [thresholdOrbit_succ, thresholdStep_of_gt hgt]
        have hcont_act_pt : ContinuousAt (riccatiActive θ)
            (thresholdOrbit riccatiPassive (riccatiActive θ) z₀ x₀ j) := by
          have hnn := riccati_thresholdOrbit_nonneg hθ z₀
            ((riccatiActive_nonneg hθ hz₀_nn).trans hx₀_in.1.le) j
          have hden : θ * (thresholdOrbit riccatiPassive (riccatiActive θ) z₀ x₀ j + 1) + 1 ≠ 0 :=
            by nlinarith
          change ContinuousAt (fun y ↦ (y + 1) / (θ * (y + 1) + 1)) _
          fun_prop (disch := assumption)
        exact (hcont_act_pt.tendsto.comp hlim_j).congr' hev.symm

lemma continuousOn_riccatiRotNum {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (riccatiRotNum θ) (Ioi (riccatiFixedPt θ [true])) := by
  rw [Metric.continuousOn_iff]
  intro z₀ hz₀ ε hε
  have hz₀_lt : riccatiFixedPt θ [true] < z₀ := hz₀
  have hz₀_nn : 0 ≤ z₀ := (riccatiFixedPt_nonneg θ [true]).trans hz₀_lt.le
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  set K := k + 1
  have hK_pos : 1 ≤ K := by omega
  have hK_eps : (2 : ℝ) / (K : ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hk
    have : (k : ℝ) < K := by exact_mod_cast (by omega : k < K)
    nlinarith
  obtain ⟨x₀, hx₀_in, hx₀_ne⟩ := exists_good_trap_point hθ hz₀_lt K
  obtain ⟨δ₁, hδ₁_pos, hact_eq⟩ :=
    locally_const_thresholdAction_of_avoid hθ hz₀_lt hx₀_in hx₀_ne K le_rfl
  have hδ₂_pos : 0 < min (z₀ + 1 - x₀) (x₀ - riccatiActive θ z₀) :=
    lt_min (by linarith [hx₀_in.2]) (by linarith [hx₀_in.1])
  refine ⟨min δ₁ (min (z₀ + 1 - x₀) (x₀ - riccatiActive θ z₀)),
    lt_min hδ₁_pos hδ₂_pos, fun z hz hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hz_lt : riccatiFixedPt θ [true] < z := hz
  have hz_nn : 0 ≤ z := (riccatiFixedPt_nonneg θ [true]).trans hz_lt.le
  have h1 : |z - z₀| < δ₁ := hdist.trans_le (min_le_left _ _)
  have h2 : |z - z₀| < z₀ + 1 - x₀ :=
    hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : |z - z₀| < x₀ - riccatiActive θ z₀ :=
    hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hx₀_z : x₀ ∈ Icc (riccatiActive θ z) (z + 1) := by
    refine ⟨?_, by linarith [(neg_le_abs _).trans h2.le]⟩
    have hlip := abs_riccatiActive_sub_le hθ hz_nn hz₀_nn
    have hbase : 1 / (θ + 1) ^ 2 ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
    have hle1 : |riccatiActive θ z - riccatiActive θ z₀| ≤ |z - z₀| :=
      hlip.trans (mul_le_of_le_one_left (abs_nonneg _) hbase)
    linarith [(le_abs_self _).trans hle1]
  have hcnt_eq : riccatiActCount θ z x₀ K = riccatiActCount θ z₀ x₀ K := by
    simp only [riccatiActCount, List.prefixCount_eq_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(hact_eq z h1).1 i (Finset.mem_range.mp hi)]
  have hdiff_bound : ∀ w : ℝ, riccatiFixedPt θ [true] < w →
      x₀ ∈ Icc (riccatiActive θ w) (w + 1) →
      |riccatiRotNum θ w - (riccatiActCount θ w x₀ K : ℝ) / (K : ℝ)| ≤ 1 / (K : ℝ) :=
    fun w hw hx_w ↦ by
      have hφ1_w := riccatiActive_lt_self_of_fixedPt_lt hθ hw
      have hb1 := riccatiActCount_mono_and_bound hθ hw ⟨le_rfl, by linarith⟩ hx_w hx_w.1 K
      have hb2 := riccatiActCount_mono_and_bound hθ hw hx_w ⟨by linarith, le_rfl⟩ hx_w.2 K
      have hlo := (riccatiRotNum_lower_bounds hθ hw hK_pos).1
      have hhi := (riccatiRotNum_upper_bounds hθ hw hK_pos).2
      have hK_r : (0 : ℝ) < K := by positivity
      have hc2 : (riccatiActCount θ w x₀ K : ℝ) ≤
          riccatiActCount θ w (riccatiActive θ w) K + 1 := by exact_mod_cast hb1.2
      have hc4 : (riccatiActCount θ w (w + 1) K : ℝ) ≤ riccatiActCount θ w x₀ K + 1 := by
        exact_mod_cast hb2.2
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le, show -(1 / (K : ℝ)) + (riccatiActCount θ w x₀ K : ℝ) / (K : ℝ) =
            ((riccatiActCount θ w x₀ K : ℝ) - 1) / (K : ℝ) by ring, div_le_iff₀ hK_r]
        linarith
      · rw [sub_le_iff_le_add, show 1 / (K : ℝ) + (riccatiActCount θ w x₀ K : ℝ) / (K : ℝ) =
            ((riccatiActCount θ w x₀ K : ℝ) + 1) / (K : ℝ) by ring, le_div_iff₀ hK_r]
        linarith
  have hd1 := hdiff_bound z hz_lt hx₀_z
  have hd2 := hdiff_bound z₀ hz₀_lt ⟨hx₀_in.1.le, hx₀_in.2.le⟩
  rw [hcnt_eq] at hd1
  calc |riccatiRotNum θ z - riccatiRotNum θ z₀|
      = |(riccatiRotNum θ z - (riccatiActCount θ z₀ x₀ K : ℝ) / (K : ℝ)) -
          (riccatiRotNum θ z₀ - (riccatiActCount θ z₀ x₀ K : ℝ) / (K : ℝ))| := by ring_nf
    _ ≤ |riccatiRotNum θ z - (riccatiActCount θ z₀ x₀ K : ℝ) / (K : ℝ)| +
          |riccatiRotNum θ z₀ - (riccatiActCount θ z₀ x₀ K : ℝ) / (K : ℝ)| := abs_sub _ _
    _ ≤ 1 / (K : ℝ) + 1 / (K : ℝ) := add_le_add hd1 hd2
    _ = 2 / (K : ℝ) := by ring
    _ < ε := hK_eps

lemma exists_riccatiRotNum_eq {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ z > riccatiFixedPt θ [true], riccatiRotNum θ z = α := by
  set y₁ := riccatiFixedPt θ [true]
  have hy₁_nn : 0 ≤ y₁ := riccatiFixedPt_nonneg θ [true]
  have hy₁_fix : riccatiActive θ y₁ = y₁ := by
    simpa using riccatiWord_riccatiFixedPt hθ (w := [true]) (by simp)
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (1 / (1 - α))
  set K₁ := k₁ + 1
  have hgt_y₁ : ∀ j : ℕ, y₁ < (riccatiActive θ)^[j] (y₁ + 1) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hmono := riccatiActive_strictMonoOn hθ hy₁_nn (hy₁_nn.trans ih.le) ih
      rwa [hy₁_fix] at hmono
  set z_lo := (y₁ + (riccatiActive θ)^[K₁] (y₁ + 1)) / 2 with hz_lo_def
  have hz_lo_gt : y₁ < z_lo := by rw [hz_lo_def]; linarith [hgt_y₁ K₁]
  have hz_lo_lt : ∀ j ≤ K₁, z_lo < (riccatiActive θ)^[j] (y₁ + 1) := fun j hj ↦ by
    have hdec : ∀ m : ℕ, (riccatiActive θ)^[m + 1] (y₁ + 1) < (riccatiActive θ)^[m] (y₁ + 1) :=
      fun m ↦ by
        rw [Function.iterate_succ_apply']
        exact riccatiActive_lt_self_of_fixedPt_lt hθ (hgt_y₁ m)
    have hanti : Antitone (fun m ↦ (riccatiActive θ)^[m] (y₁ + 1)) :=
      antitone_nat_of_succ_le fun m ↦ (hdec m).le
    have hle := hanti hj
    rw [hz_lo_def]; linarith [hgt_y₁ K₁]
  have hrot_lo : α ≤ riccatiRotNum θ z_lo := by
    have horb_eq : ∀ j ≤ K₁, thresholdOrbit riccatiPassive (riccatiActive θ) z_lo (y₁ + 1) j =
        (riccatiActive θ)^[j] (y₁ + 1) := fun j hj ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [thresholdOrbit_succ, ih (by omega), thresholdStep_of_gt (hz_lo_lt j (by omega)),
          Function.iterate_succ_apply']
    have hcnt : riccatiActCount θ z_lo (y₁ + 1) K₁ = K₁ := by
      rw [riccatiActCount, List.prefixCount_eq_sum]
      trans ∑ _ ∈ Finset.range K₁, 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hgt : z_lo < thresholdOrbit riccatiPassive (riccatiActive θ) z_lo (y₁ + 1) j := by
          rw [horb_eq j (Finset.mem_range.mp hj).le]
          exact hz_lo_lt j (Finset.mem_range.mp hj).le
        simp [(thresholdAction_eq_true_iff _ _ _ _ _).mpr hgt]
      · simp
    have hz_lo_lt_y1 : z_lo < y₁ + 1 := by simpa using hz_lo_lt 0 (Nat.zero_le _)
    have hy1_mem : y₁ + 1 ∈ Icc (riccatiActive θ z_lo) (z_lo + 1) :=
      ⟨by linarith [riccatiActive_lt_self_of_fixedPt_lt hθ hz_lo_gt], by linarith⟩
    have hlo_cnt := (riccatiActCount_mono_and_bound hθ hz_lo_gt ⟨le_rfl,
      by linarith [riccatiActive_lt_self_of_fixedPt_lt hθ hz_lo_gt]⟩ hy1_mem hy1_mem.1 K₁).2
    have hlo := (riccatiRotNum_lower_bounds hθ hz_lo_gt (n := K₁) (by omega)).1
    have hcast : (K₁ : ℝ) - 1 ≤ riccatiActCount θ z_lo (riccatiActive θ z_lo) K₁ := by
      have : K₁ ≤ riccatiActCount θ z_lo (riccatiActive θ z_lo) K₁ + 1 := by rwa [hcnt] at hlo_cnt
      have : (K₁ : ℝ) ≤ (riccatiActCount θ z_lo (riccatiActive θ z_lo) K₁ : ℝ) + 1 := by
        exact_mod_cast this
      linarith
    have h1 : 1 < (K₁ : ℝ) * (1 - α) := by
      have := (div_lt_iff₀ (show 0 < 1 - α by linarith)).mp hk₁
      have : (k₁ : ℝ) < K₁ := by exact_mod_cast (by omega : k₁ < K₁)
      nlinarith
    nlinarith [show (0 : ℝ) < K₁ by positivity]
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt (1 / α)
  set K₂ := k₂ + 1
  set z_hi := max z_lo (1 / θ + K₂)
  have hz_hi_gt : y₁ < z_hi := hz_lo_gt.trans_le (le_max_left _ _)
  have hz_hi_nn : 0 ≤ z_hi := hy₁_nn.trans hz_hi_gt.le
  have hrot_hi : riccatiRotNum θ z_hi ≤ α := by
    have hpass : ∀ j ≤ K₂,
        thresholdOrbit riccatiPassive (riccatiActive θ) z_hi (riccatiActive θ z_hi) j =
          riccatiActive θ z_hi + j := fun j hj ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        have hle_j : thresholdOrbit riccatiPassive (riccatiActive θ) z_hi
            (riccatiActive θ z_hi) j ≤ z_hi := by
          rw [ih (by omega)]
          have hinv := (riccatiActive_mem_Ioo hθ hz_hi_nn).2
          have hjk : (j : ℝ) ≤ K₂ := by exact_mod_cast (by omega : j ≤ K₂)
          linarith [le_max_right z_lo (1 / θ + K₂)]
        rw [thresholdOrbit_succ, thresholdStep_of_le hle_j, riccatiPassive_apply, ih (by omega)]
        push_cast; ring
    have hcnt0 : riccatiActCount θ z_hi (riccatiActive θ z_hi) K₂ = 0 := by
      rw [riccatiActCount, List.prefixCount_eq_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hle_j : thresholdOrbit riccatiPassive (riccatiActive θ) z_hi
          (riccatiActive θ z_hi) j ≤ z_hi := by
        rw [hpass j (Finset.mem_range.mp hj).le]
        have hinv := (riccatiActive_mem_Ioo hθ hz_hi_nn).2
        have hjk : (j : ℝ) ≤ K₂ := by exact_mod_cast (Finset.mem_range.mp hj).le
        linarith [le_max_right z_lo (1 / θ + K₂)]
      rw [(thresholdAction_eq_false_iff _ _ _ _ _).mpr hle_j]; rfl
    have hhi := (riccatiRotNum_lower_bounds hθ hz_hi_gt (n := K₂) (by omega)).2
    rw [hcnt0, Nat.cast_zero, zero_add] at hhi
    have h1 : 1 < (K₂ : ℝ) * α := by
      have := (div_lt_iff₀ hα0).mp hk₂
      have : (k₂ : ℝ) < K₂ := by exact_mod_cast (by omega : k₂ < K₂)
      nlinarith
    nlinarith [show (0 : ℝ) < K₂ by positivity]
  have hcont : ContinuousOn (riccatiRotNum θ) (Icc z_lo z_hi) :=
    (continuousOn_riccatiRotNum hθ).mono fun z hz ↦ hz_lo_gt.trans_le hz.1
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' (le_max_left z_lo _) hcont ⟨hrot_hi, hrot_lo⟩
  exact ⟨z, hz_lo_gt.trans_le hz_mem.1, hz_eq⟩

end GapMapLift

/-! ### 3. Prefix-Count & Orbit-Word Bridge Lemmas -/

section PrefixOrbitBridge

lemma thresholdOrbit_eq_riccatiWord_of_actions {θ z u : ℝ} {w : List Bool}
    (hact : ∀ i (hi : i < w.length),
      thresholdAction riccatiPassive (riccatiActive θ) z u i = w[i]'hi) :
    thresholdOrbit riccatiPassive (riccatiActive θ) z u w.length = riccatiWord θ w u := by
  have hgen : ∀ k ≤ w.length,
      thresholdOrbit riccatiPassive (riccatiActive θ) z u k = riccatiWord θ (w.take k) u := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hklt : k < w.length := by omega
      rw [thresholdOrbit_succ, ih (by omega), List.take_succ_eq_append_getElem hklt,
        riccatiWord_append, riccatiWord_singleton]
      have ha := hact k hklt
      cases hval : w[k]'hklt
      · rw [hval, thresholdAction_eq_false_iff] at ha
        rw [ih (by omega)] at ha
        rw [thresholdStep_of_le ha, riccatiBranch_false]
      · rw [hval, thresholdAction_eq_true_iff] at ha
        rw [ih (by omega)] at ha
        rw [thresholdStep_of_gt ha, riccatiBranch_true]
  simpa using hgen w.length le_rfl

lemma thresholdAction_eq_decide_actCount_gt (θ z u : ℝ) (i : ℕ) :
    thresholdAction riccatiPassive (riccatiActive θ) z u i =
      decide (riccatiActCount θ z u (i + 1) > riccatiActCount θ z u i) := by
  rw [riccatiActCount, riccatiActCount, List.prefixCount_succ]
  cases thresholdAction riccatiPassive (riccatiActive θ) z u i <;> simp

lemma not_dvd_mul_of_coprime_nat {a b k : ℕ} (hcop : Nat.Coprime a b)
    (hk : ¬ (a + b) ∣ k) : ¬ (a + b) ∣ k * b := by
  intro hdvd
  have hcop' : Nat.Coprime (a + b) b := by simpa [Nat.coprime_add_self_left] using hcop
  exact hk (hcop'.dvd_of_dvd_mul_right hdvd)

lemma pred_mul_div_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((a + b - 1) * b) / (a + b) = b - 1 := by
  have hpos : 0 < a + b := by omega
  have hlt : ((a + b - 1) * b) / (a + b) < b := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    have : (a + b - 1) * b + b = (a + b) * b := by
      rw [← Nat.add_one_mul, show a + b - 1 + 1 = a + b by omega]
    linarith
  have hge : b - 1 ≤ ((a + b - 1) * b) / (a + b) := by
    rw [Nat.le_div_iff_mul_le hpos]; zify [show 1 ≤ a + b by omega, hb]; nlinarith
  omega

lemma actCount_lower_eq_div_of_rotNum_eq {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (hrot : riccatiRotNum θ z = (b : ℝ) / (a + b : ℝ))
    {k : ℕ} (hk : ¬ (a + b) ∣ k) :
    riccatiActCount θ z (riccatiActive θ z) k = (k * b) / (a + b) := by
  have hpos : 0 < a + b := by omega
  have hk_pos : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by omega
    exact hk (hk0 ▸ dvd_zero _)
  have hndvd : ¬ (a + b) ∣ k * b := not_dvd_mul_of_coprime_nat hcop hk
  have hmod_pos : 0 < (k * b) % (a + b) :=
    Nat.pos_of_ne_zero fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
  have hmod_lt : (k * b) % (a + b) < a + b := Nat.mod_lt _ hpos
  have hdiv : (a + b) * ((k * b) / (a + b)) + (k * b) % (a + b) = k * b := Nat.div_add_mod _ _
  have hbnd := riccatiRotNum_lower_bounds hθ hz hk_pos
  rw [hrot] at hbnd
  have hab_pos : (0 : ℝ) < (a + b : ℝ) := by positivity
  have h1 : (riccatiActCount θ z (riccatiActive θ z) k : ℝ) * (a + b : ℝ) ≤ (k : ℝ) * (b : ℝ) := by
    have := mul_le_mul_of_nonneg_right hbnd.1 hab_pos.le
    rw [mul_div_assoc', div_mul_cancel₀ _ hab_pos.ne'] at this; linarith
  have h2 : (k : ℝ) * (b : ℝ) ≤
      ((riccatiActCount θ z (riccatiActive θ z) k : ℝ) + 1) * (a + b : ℝ) := by
    have := mul_le_mul_of_nonneg_right hbnd.2 hab_pos.le
    rw [mul_div_assoc', div_mul_cancel₀ _ hab_pos.ne'] at this; linarith
  have h1n : riccatiActCount θ z (riccatiActive θ z) k * (a + b) ≤ k * b := by exact_mod_cast h1
  have h2n : k * b ≤ (riccatiActCount θ z (riccatiActive θ z) k + 1) * (a + b) := by
    exact_mod_cast h2
  nlinarith

lemma actCount_upper_eq_div_add_one_of_rotNum_eq {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (hrot : riccatiRotNum θ z = (b : ℝ) / (a + b : ℝ))
    {k : ℕ} (hk : ¬ (a + b) ∣ k) :
    riccatiActCount θ z (z + 1) k = (k * b) / (a + b) + 1 := by
  have hpos : 0 < a + b := by omega
  have hk_pos : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by omega
    exact hk (hk0 ▸ dvd_zero _)
  have hndvd : ¬ (a + b) ∣ k * b := not_dvd_mul_of_coprime_nat hcop hk
  have hmod_pos : 0 < (k * b) % (a + b) :=
    Nat.pos_of_ne_zero fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
  have hmod_lt : (k * b) % (a + b) < a + b := Nat.mod_lt _ hpos
  have hdiv : (a + b) * ((k * b) / (a + b)) + (k * b) % (a + b) = k * b := Nat.div_add_mod _ _
  have hbnd := riccatiRotNum_upper_bounds hθ hz hk_pos
  rw [hrot] at hbnd
  have hab_pos : (0 : ℝ) < (a + b : ℝ) := by positivity
  have h1 : ((riccatiActCount θ z (z + 1) k : ℝ) - 1) * (a + b : ℝ) ≤ (k : ℝ) * (b : ℝ) := by
    have := mul_le_mul_of_nonneg_right hbnd.1 hab_pos.le
    rw [mul_div_assoc', div_mul_cancel₀ _ hab_pos.ne'] at this; linarith
  have h2 : (k : ℝ) * (b : ℝ) ≤ (riccatiActCount θ z (z + 1) k : ℝ) * (a + b : ℝ) := by
    have := mul_le_mul_of_nonneg_right hbnd.2 hab_pos.le
    rw [mul_div_assoc', div_mul_cancel₀ _ hab_pos.ne'] at this; linarith
  have hpos_cnt : 1 ≤ riccatiActCount θ z (z + 1) k := by
    by_contra h0
    have hz0 : riccatiActCount θ z (z + 1) k = 0 := by omega
    rw [hz0, Nat.cast_zero, zero_mul] at h2
    have : (0 : ℝ) < (k : ℝ) * (b : ℝ) := by positivity
    linarith
  have h1n : (riccatiActCount θ z (z + 1) k - 1) * (a + b) ≤ k * b := by
    have : (((riccatiActCount θ z (z + 1) k - 1) * (a + b) : ℕ) : ℝ) ≤ ((k * b : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hpos_cnt]; exact h1
    exact_mod_cast this
  have h2n : k * b ≤ riccatiActCount θ z (z + 1) k * (a + b) := by exact_mod_cast h2
  have hsub1 : (riccatiActCount θ z (z + 1) k - 1) + 1 = riccatiActCount θ z (z + 1) k := by omega
  nlinarith

lemma first_actions_lower_of_rotNum_eq {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (hrot : riccatiRotNum θ z = (b : ℝ) / (a + b : ℝ))
    {i : ℕ} (hi : i < a + b - 1) :
    thresholdAction riccatiPassive (riccatiActive θ) z (riccatiActive θ z) i =
      (false :: List.centralWord a b)[i]'(by simp [List.length_centralWord]; omega) := by
  have hi1 : ¬ (a + b) ∣ (i + 1) := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
  rw [thresholdAction_eq_decide_actCount_gt,
    actCount_lower_eq_div_of_rotNum_eq hθ hz ha hb hcop hrot hi1]
  cases i with
  | zero =>
    simp only [riccatiActCount, List.prefixCount_zero, Nat.zero_add, Nat.one_mul, gt_iff_lt,
      List.getElem_cons_zero, decide_eq_false_iff_not, not_lt, Nat.le_zero]
    exact Nat.div_eq_of_lt (by omega)
  | succ r =>
    have hr : ¬ (a + b) ∣ (r + 1) := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
    rw [actCount_lower_eq_div_of_rotNum_eq hθ hz ha hb hcop hrot hr,
      List.getElem_cons_succ, List.getElem_centralWord a b (by omega)]

lemma first_actions_upper_of_rotNum_eq {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (hrot : riccatiRotNum θ z = (b : ℝ) / (a + b : ℝ))
    {i : ℕ} (hi : i < a + b - 1) :
    thresholdAction riccatiPassive (riccatiActive θ) z (z + 1) i =
      (true :: List.centralWord a b)[i]'(by simp [List.length_centralWord]; omega) := by
  have hi1 : ¬ (a + b) ∣ (i + 1) := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
  rw [thresholdAction_eq_decide_actCount_gt,
    actCount_upper_eq_div_add_one_of_rotNum_eq hθ hz ha hb hcop hrot hi1]
  cases i with
  | zero =>
    simp only [riccatiActCount, List.prefixCount_zero, Nat.zero_add, Nat.one_mul, gt_iff_lt,
      List.getElem_cons_zero, decide_eq_true_eq]
    exact Nat.succ_pos _
  | succ r =>
    have hr : ¬ (a + b) ∣ (r + 1) := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
    rw [actCount_upper_eq_div_add_one_of_rotNum_eq hθ hz ha hb hcop hrot hr,
      List.getElem_cons_succ, List.getElem_centralWord a b (by omega),
      show r + 1 + 1 = r + 2 by omega]
    congr 1; exact propext (by omega)

lemma thresholdOrbit_lower_pred_eq {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (hrot : riccatiRotNum θ z = (b : ℝ) / (a + b : ℝ)) :
    thresholdOrbit riccatiPassive (riccatiActive θ) z (riccatiActive θ z) (a + b - 1) =
      riccatiWord θ (true :: false :: List.centralWord a b) z := by
  have hlen : (false :: List.centralWord a b).length = a + b - 1 := by
    simp [List.length_centralWord]; omega
  rw [riccatiWord_cons, riccatiBranch_true, ← hlen]
  exact thresholdOrbit_eq_riccatiWord_of_actions fun i hi ↦
    first_actions_lower_of_rotNum_eq hθ hz ha hb hcop hrot (by omega)

lemma thresholdOrbit_upper_pred_eq {θ z : ℝ} (hθ : 0 < θ)
    (hz : riccatiFixedPt θ [true] < z) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (hrot : riccatiRotNum θ z = (b : ℝ) / (a + b : ℝ)) :
    thresholdOrbit riccatiPassive (riccatiActive θ) z (z + 1) (a + b - 1) =
      riccatiWord θ (false :: true :: List.centralWord a b) z := by
  have hlen : (true :: List.centralWord a b).length = a + b - 1 := by
    simp [List.length_centralWord]; omega
  rw [riccatiWord_cons, riccatiBranch_false, riccatiPassive_apply, ← hlen]
  exact thresholdOrbit_eq_riccatiWord_of_actions fun i hi ↦
    first_actions_upper_of_rotNum_eq hθ hz ha hb hcop hrot (by omega)

lemma locally_const_actCount_of_avoid_init {θ z₀ : ℝ} (hθ : 0 < θ)
    {u : ℝ → ℝ} (hu_cont : ContinuousAt u z₀) (hu_nn : 0 ≤ u z₀) {n : ℕ}
    (havoid : ∀ j < n, thresholdOrbit riccatiPassive (riccatiActive θ) z₀ (u z₀) j ≠ z₀) :
    ∃ δ > 0, ∀ z, |z - z₀| < δ →
      riccatiActCount θ z (u z) n = riccatiActCount θ z₀ (u z₀) n := by
  have hstep : ∀ k ≤ n, ∃ δ > 0, ∀ z, |z - z₀| < δ →
      (∀ i < k, thresholdAction riccatiPassive (riccatiActive θ) z (u z) i =
        thresholdAction riccatiPassive (riccatiActive θ) z₀ (u z₀) i) ∧
      Tendsto (fun w ↦ thresholdOrbit riccatiPassive (riccatiActive θ) w (u w) k)
        (𝓝 z₀) (𝓝 (thresholdOrbit riccatiPassive (riccatiActive θ) z₀ (u z₀) k)) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨1, zero_lt_one, fun _ _ ↦ ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _),
        by simpa using hu_cont.tendsto⟩⟩
    | succ k ih =>
      obtain ⟨δ₁, hδ₁_pos, hih⟩ := ih (by omega)
      have hlim_k : Tendsto (fun w ↦ thresholdOrbit riccatiPassive (riccatiActive θ) w (u w) k)
          (𝓝 z₀) (𝓝 (thresholdOrbit riccatiPassive (riccatiActive θ) z₀ (u z₀) k)) :=
        (hih z₀ (by simpa)).2
      have hne_k := havoid k (by omega)
      have hlim_sub :
          Tendsto (fun w ↦ thresholdOrbit riccatiPassive (riccatiActive θ) w (u w) k - w)
            (𝓝 z₀) (𝓝 (thresholdOrbit riccatiPassive (riccatiActive θ) z₀ (u z₀) k - z₀)) :=
        hlim_k.sub tendsto_id
      rcases lt_or_gt_of_ne hne_k with hlt | hgt
      · obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhds_nhds.mp hlim_sub
          (z₀ - thresholdOrbit riccatiPassive (riccatiActive θ) z₀ (u z₀) k) (by linarith)
        refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun z hz ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · exact (hih z (hz.trans_le (min_le_left _ _))).1 i hi'
          · have hdist := hδ₂ (by simpa [Real.dist_eq] using hz.trans_le (min_le_right _ _))
            rw [Real.dist_eq] at hdist
            have hle_z : thresholdOrbit riccatiPassive (riccatiActive θ) z (u z) i ≤ z := by
              linarith [(le_abs_self _).trans hdist.le]
            rw [(thresholdAction_eq_false_iff _ _ _ _ _).mpr hle_z,
              (thresholdAction_eq_false_iff _ _ _ _ _).mpr hlt.le]
        · have hev :
              (fun w ↦ thresholdOrbit riccatiPassive (riccatiActive θ) w (u w) (k + 1)) =ᶠ[𝓝 z₀]
              (fun w ↦ thresholdOrbit riccatiPassive (riccatiActive θ) w (u w) k + 1) := by
            filter_upwards [Metric.ball_mem_nhds z₀ hδ₂_pos] with w hw
            have hdist := hδ₂ hw
            rw [Real.dist_eq] at hdist
            have hle_w : thresholdOrbit riccatiPassive (riccatiActive θ) w (u w) k ≤ w := by
              linarith [(le_abs_self _).trans hdist.le]
            rw [thresholdOrbit_succ, thresholdStep_of_le hle_w, riccatiPassive_apply]
          rw [thresholdOrbit_succ, thresholdStep_of_le hlt.le, riccatiPassive_apply]
          exact (hlim_k.add tendsto_const_nhds).congr' hev.symm
      · obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhds_nhds.mp hlim_sub
          (thresholdOrbit riccatiPassive (riccatiActive θ) z₀ (u z₀) k - z₀) (by linarith)
        refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun z hz ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · exact (hih z (hz.trans_le (min_le_left _ _))).1 i hi'
          · have hdist := hδ₂ (by simpa [Real.dist_eq] using hz.trans_le (min_le_right _ _))
            rw [Real.dist_eq, abs_lt] at hdist
            have hgt_z : z < thresholdOrbit riccatiPassive (riccatiActive θ) z (u z) i := by
              linarith [hdist.1]
            rw [(thresholdAction_eq_true_iff _ _ _ _ _).mpr hgt_z,
              (thresholdAction_eq_true_iff _ _ _ _ _).mpr hgt]
        · have hev :
              (fun w ↦ thresholdOrbit riccatiPassive (riccatiActive θ) w (u w) (k + 1)) =ᶠ[𝓝 z₀]
              (fun w ↦
                riccatiActive θ (thresholdOrbit riccatiPassive (riccatiActive θ) w (u w) k)) := by
            filter_upwards [Metric.ball_mem_nhds z₀ hδ₂_pos] with w hw
            have hdist := hδ₂ hw
            rw [Real.dist_eq, abs_lt] at hdist
            have hgt_w : w < thresholdOrbit riccatiPassive (riccatiActive θ) w (u w) k := by
              linarith [hdist.1]
            rw [thresholdOrbit_succ, thresholdStep_of_gt hgt_w]
          rw [thresholdOrbit_succ, thresholdStep_of_gt hgt]
          have hcont_act_pt : ContinuousAt (riccatiActive θ)
              (thresholdOrbit riccatiPassive (riccatiActive θ) z₀ (u z₀) k) := by
            have hnn := riccati_thresholdOrbit_nonneg hθ z₀ hu_nn k
            have hden :
                θ * (thresholdOrbit riccatiPassive (riccatiActive θ) z₀ (u z₀) k + 1) + 1 ≠ 0 :=
              by nlinarith
            change ContinuousAt (fun y ↦ (y + 1) / (θ * (y + 1) + 1)) _
            fun_prop (disch := assumption)
          exact (hcont_act_pt.tendsto.comp hlim_k).congr' hev.symm
  obtain ⟨δ, hδ_pos, hact⟩ := hstep n le_rfl
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  simp only [riccatiActCount, List.prefixCount_eq_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(hact z hz).1 i (Finset.mem_range.mp hi)]

end PrefixOrbitBridge

end Dynamics
