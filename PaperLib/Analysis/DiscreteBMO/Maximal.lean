module

public import PaperLib.Analysis.DiscreteBMO.CalderonZygmund
public import PaperLib.Analysis.DiscreteHarmonic.Maximal

/-!
# Centered, Uncentered, and Dyadic Discrete Maximal Operators on `ℤ`

Definitions, supremum interfaces, algebraic properties, pointwise equivalences
(`M' ≤ M_c ≤ M ≤ 3 M'`, `M_d^{(1)} ≤ M_d^{(0)} ≤ M`), and `ℓ^p` recovery lemmas for the
positive-radius centered (`M'`), uncentered (`M`), and dyadic (`M_d^{(1)}`, `M_d^{(0)}`) discrete
Hardy–Littlewood maximal operators on `ℤ`.

## Main declarations

* `MeasureTheory.discreteCenteredPosMaximalENorm`, `MeasureTheory.discreteCenteredPosMaximal`,
  `MeasureTheory.discreteUncenteredMaximalENorm`, `MeasureTheory.discreteUncenteredMaximal`,
  `MeasureTheory.discreteDyadicMaximalPosENorm`, `MeasureTheory.discreteDyadicMaximalPos`,
  `MeasureTheory.discreteDyadicMaximalENorm`, `MeasureTheory.discreteDyadicMaximal` with full APIs.
* Pointwise comparisons (`discreteCenteredPosMaximalENorm_le_discreteUncenteredMaximalENorm`,
  `discreteUncenteredMaximalENorm_le_three_mul_discreteCenteredPosMaximalENorm`,
  `discreteDyadicMaximalPosENorm_le_discreteDyadicMaximalENorm`,
  `discreteDyadicMaximalENorm_le_discreteUncenteredMaximalENorm`,
  `discreteCenteredPosMaximalENorm_le_discreteMaximalENorm`,
  `discreteMaximalENorm_le_three_mul_discreteCenteredPosMaximalENorm`) and `ℓ^p` recovery
  (`MeasureTheory.memℓp_of_tsum_rpow_discreteDyadicMaximalPosENorm`,
  `MeasureTheory.memℓp_of_memℓp_discreteDyadicMaximalPos`,
  `MeasureTheory.memℓp_of_tsum_rpow_discreteDyadicMaximalENorm`,
  `MeasureTheory.memℓp_of_memℓp_discreteDyadicMaximal`).
-/

@[expose] public section

open Finset Filter Set
open scoped BigOperators ENNReal

namespace MeasureTheory

/-! ### 1. Operator Definitions and Shared Family Infrastructure -/

/-- Positive-radius centered discrete maximal operator `M' a(m) = sup_{r ≥ 1} (|a|)_{S_{m,r}}`. -/
noncomputable def discreteCenteredPosMaximalENorm (a : ℤ → ℝ) (m : ℤ) : ℝ≥0∞ :=
  ⨆ r : ℕ, ENNReal.ofReal
    ((∑ k ∈ discreteSymmInterval m (r + 1), |a k|) /
      ((discreteSymmInterval m (r + 1)).card : ℝ))

/-- Real-valued positive-radius centered discrete maximal operator `(M' a(m)).toReal`. -/
noncomputable def discreteCenteredPosMaximal (a : ℤ → ℝ) (m : ℤ) : ℝ :=
  (discreteCenteredPosMaximalENorm a m).toReal

/-- Uncentered discrete maximal operator `M a(m) = sup_{J discrete interval, m ∈ J} (|a|)_J`. -/
noncomputable def discreteUncenteredMaximalENorm (a : ℤ → ℝ) (m : ℤ) : ℝ≥0∞ :=
  ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J) (_ : m ∈ J),
    ENNReal.ofReal ((∑ k ∈ J, |a k|) / (J.card : ℝ))

/-- Real-valued uncentered discrete maximal operator `(M a(m)).toReal`. -/
noncomputable def discreteUncenteredMaximal (a : ℤ → ℝ) (m : ℤ) : ℝ :=
  (discreteUncenteredMaximalENorm a m).toReal

/-- Dyadic discrete maximal operator at scales `N ≥ 1`, `M_d^{(1)} a(m)`. -/
noncomputable def discreteDyadicMaximalPosENorm (a : ℤ → ℝ) (m : ℤ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal
    ((∑ k ∈ discreteDyadicInterval (N + 1) (discreteDyadicIndex (N + 1) m), |a k|) /
      ((discreteDyadicInterval (N + 1) (discreteDyadicIndex (N + 1) m)).card : ℝ))

/-- Real-valued dyadic discrete maximal operator at scales `N ≥ 1`. -/
noncomputable def discreteDyadicMaximalPos (a : ℤ → ℝ) (m : ℤ) : ℝ :=
  (discreteDyadicMaximalPosENorm a m).toReal

/-- Dyadic discrete maximal operator at scales `N ≥ 0`, `M_d^{(0)} a(m)`. -/
noncomputable def discreteDyadicMaximalENorm (a : ℤ → ℝ) (m : ℤ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal
    ((∑ k ∈ discreteDyadicInterval N (discreteDyadicIndex N m), |a k|) /
      ((discreteDyadicInterval N (discreteDyadicIndex N m)).card : ℝ))

/-- Real-valued dyadic discrete maximal operator at scales `N ≥ 0`. -/
noncomputable def discreteDyadicMaximal (a : ℤ → ℝ) (m : ℤ) : ℝ :=
  (discreteDyadicMaximalENorm a m).toReal

private noncomputable def familyMaximalENorm {ι : Type*} (I : ι → Finset ℤ) (a : ℤ → ℝ) :
    ℝ≥0∞ := ⨆ i : ι, ENNReal.ofReal ((∑ k ∈ I i, |a k|) / ((I i).card : ℝ))

private lemma familyMaximalENorm_eq_iSup_fracAvg {ι : Type*} (I : ι → Finset ℤ)
    (hI : ∀ i, (I i).Nonempty) (a : ℤ → ℝ) :
    familyMaximalENorm I a = ⨆ i : ι, ENNReal.ofReal (discreteFracAvg 0 a (I i)) :=
  iSup_congr fun i ↦ by rw [discreteFracAvg_zero_alpha a (hI i)]

private lemma ofReal_fracAvg_le_familyMaximalENorm {ι : Type*} (I : ι → Finset ℤ)
    (hI : ∀ i, (I i).Nonempty) (a : ℤ → ℝ) (i : ι) :
    ENNReal.ofReal (discreteFracAvg 0 a (I i)) ≤ familyMaximalENorm I a := by
  rw [familyMaximalENorm_eq_iSup_fracAvg I hI]
  exact le_iSup (fun j : ι ↦ ENNReal.ofReal (discreteFracAvg 0 a (I j))) i

private lemma familyMaximalENorm_le_fracAvg {ι : Type*} (I : ι → Finset ℤ)
    (hI : ∀ i, (I i).Nonempty) {a : ℤ → ℝ} {C : ℝ≥0∞}
    (h : ∀ i, ENNReal.ofReal (discreteFracAvg 0 a (I i)) ≤ C) : familyMaximalENorm I a ≤ C := by
  rw [familyMaximalENorm_eq_iSup_fracAvg I hI]; exact iSup_le h

private lemma lt_familyMaximalENorm_iff {ι : Type*} (I : ι → Finset ℤ)
    (hI : ∀ i, (I i).Nonempty) {a : ℤ → ℝ} {C : ℝ≥0∞} :
    C < familyMaximalENorm I a ↔ ∃ i : ι, C < ENNReal.ofReal (discreteFracAvg 0 a (I i)) := by
  rw [familyMaximalENorm_eq_iSup_fracAvg I hI, lt_iSup_iff]

private lemma ofReal_lt_familyMaximalENorm_iff {ι : Type*} (I : ι → Finset ℤ)
    (hI : ∀ i, (I i).Nonempty) {a : ℤ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t < familyMaximalENorm I a ↔ ∃ i : ι, t < discreteFracAvg 0 a (I i) := by
  simp only [lt_familyMaximalENorm_iff I hI, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]

private lemma familyMaximalENorm_zero {ι : Type*} (I : ι → Finset ℤ) :
    familyMaximalENorm I 0 = 0 := le_antisymm (iSup_le fun _ ↦ by simp) bot_le

private lemma familyMaximalENorm_const {ι : Type*} [Nonempty ι] (I : ι → Finset ℤ)
    (hI : ∀ i, (I i).Nonempty) (c : ℝ) :
    familyMaximalENorm I (fun _ ↦ c) = ENNReal.ofReal |c| := by
  refine le_antisymm (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _
      (Nat.cast_pos.mpr (hI i).card_pos).ne']
  · obtain ⟨i₀⟩ := ‹Nonempty ι›; refine le_iSup_of_le i₀ (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _
      (Nat.cast_pos.mpr (hI i₀).card_pos).ne']

private lemma familyMaximalENorm_smul {ι : Type*} (I : ι → Finset ℤ) (c : ℝ) (a : ℤ → ℝ) :
    familyMaximalENorm I (c • a) = ENNReal.ofReal |c| * familyMaximalENorm I a := by
  rw [familyMaximalENorm, familyMaximalENorm, ENNReal.mul_iSup]; refine iSup_congr fun i ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg c)]; congr 1
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, mul_div_assoc]

private lemma familyMaximalENorm_add_le {ι : Type*} (I : ι → Finset ℤ) (a b : ℤ → ℝ) :
    familyMaximalENorm I (a + b) ≤ familyMaximalENorm I a + familyMaximalENorm I b := by
  refine iSup_le fun i ↦ (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun k _ ↦ abs_add_le (a k) (b k)) (Nat.cast_nonneg _))).trans ?_
  rw [Finset.sum_add_distrib, add_div, ENNReal.ofReal_add (div_nonneg (Finset.sum_nonneg
    fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)) (div_nonneg (Finset.sum_nonneg
    fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _))]
  exact add_le_add (le_iSup (fun j : ι ↦ ENNReal.ofReal ((∑ k ∈ I j, |a k|) / ((I j).card : ℝ)))
    i) (le_iSup (fun j : ι ↦ ENNReal.ofReal ((∑ k ∈ I j, |b k|) / ((I j).card : ℝ))) i)

private lemma familyMaximalENorm_mono_abs {ι : Type*} (I : ι → Finset ℤ)
    {a b : ℤ → ℝ} (hab : ∀ k, |a k| ≤ |b k|) : familyMaximalENorm I a ≤ familyMaximalENorm I b := by
  rw [familyMaximalENorm, familyMaximalENorm]; refine iSup_le fun i ↦ ?_
  exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun k _ ↦ hab k) (Nat.cast_nonneg _))).trans
    (le_iSup (fun j : ι ↦ ENNReal.ofReal ((∑ k ∈ I j, |b k|) / ((I j).card : ℝ))) i)

private lemma familyMaximalENorm_le_of_bdd {ι : Type*} (I : ι → Finset ℤ) (hI : ∀ i, (I i).Nonempty)
    {a : ℤ → ℝ} {C : ℝ} (ha : ∀ k, |a k| ≤ C) : familyMaximalENorm I a ≤ ENNReal.ofReal C :=
  iSup_le fun i ↦ ENNReal.ofReal_le_ofReal <| (div_le_iff₀ (Nat.cast_pos.mpr
    (hI i).card_pos)).mpr <| (Finset.sum_le_sum fun k _ ↦ ha k).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm])

private lemma discreteUncenteredMaximalENorm_eq_family (a : ℤ → ℝ) (m : ℤ) :
    discreteUncenteredMaximalENorm a m =
      familyMaximalENorm (fun J : {J : Finset ℤ // IsDiscreteInterval J ∧ m ∈ J} ↦ J.1) a := by
  rw [discreteUncenteredMaximalENorm, familyMaximalENorm]; refine le_antisymm ?_ ?_
  · refine iSup_le fun J ↦ iSup_le fun hJ ↦ iSup_le fun hm ↦ ?_
    exact le_iSup (fun K : {K : Finset ℤ // IsDiscreteInterval K ∧ m ∈ K} ↦
      ENNReal.ofReal ((∑ k ∈ K.1, |a k|) / (K.1.card : ℝ))) ⟨J, hJ, hm⟩
  · exact iSup_le fun K ↦ le_iSup_of_le K.1 (le_iSup_of_le K.2.1 (le_iSup_of_le K.2.2 le_rfl))

private instance instNonemptyDiscreteIntervalAt (m : ℤ) :
    Nonempty {J : Finset ℤ // IsDiscreteInterval J ∧ m ∈ J} :=
  ⟨⟨{m}, isDiscreteInterval_singleton m, Finset.mem_singleton_self m⟩⟩

/-! ### 2. Complete APIs for All Four Maximal Operators -/

theorem discreteCenteredPosMaximalENorm_def (a : ℤ → ℝ) (m : ℤ) :
    discreteCenteredPosMaximalENorm a m = ⨆ r : ℕ, ENNReal.ofReal
      ((∑ k ∈ discreteSymmInterval m (r + 1), |a k|) /
        ((discreteSymmInterval m (r + 1)).card : ℝ)) := rfl

theorem discreteCenteredPosMaximal_def (a : ℤ → ℝ) (m : ℤ) :
    discreteCenteredPosMaximal a m = (discreteCenteredPosMaximalENorm a m).toReal := rfl

theorem discreteCenteredPosMaximal_nonneg (a : ℤ → ℝ) (m : ℤ) :
    0 ≤ discreteCenteredPosMaximal a m := ENNReal.toReal_nonneg

theorem ofReal_discreteFracAvg_le_discreteCenteredPosMaximalENorm (a : ℤ → ℝ) (m : ℤ) (r : ℕ) :
    ENNReal.ofReal (discreteFracAvg 0 a (discreteSymmInterval m (r + 1))) ≤
      discreteCenteredPosMaximalENorm a m :=
  ofReal_fracAvg_le_familyMaximalENorm _ (fun n ↦ discreteSymmInterval_nonempty m (n + 1)) a r

theorem discreteCenteredPosMaximalENorm_le {a : ℤ → ℝ} {m : ℤ} {C : ℝ≥0∞}
    (h : ∀ r : ℕ, ENNReal.ofReal (discreteFracAvg 0 a (discreteSymmInterval m (r + 1))) ≤ C) :
    discreteCenteredPosMaximalENorm a m ≤ C :=
  familyMaximalENorm_le_fracAvg _ (fun r ↦ discreteSymmInterval_nonempty m (r + 1)) h

theorem lt_discreteCenteredPosMaximalENorm_iff {a : ℤ → ℝ} {m : ℤ} {C : ℝ≥0∞} :
    C < discreteCenteredPosMaximalENorm a m ↔
      ∃ r : ℕ, C < ENNReal.ofReal (discreteFracAvg 0 a (discreteSymmInterval m (r + 1))) :=
  lt_familyMaximalENorm_iff _ (fun r ↦ discreteSymmInterval_nonempty m (r + 1))

theorem ofReal_lt_discreteCenteredPosMaximalENorm_iff {a : ℤ → ℝ} {m : ℤ} {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t < discreteCenteredPosMaximalENorm a m ↔
      ∃ r : ℕ, t < discreteFracAvg 0 a (discreteSymmInterval m (r + 1)) :=
  ofReal_lt_familyMaximalENorm_iff _ (fun r ↦ discreteSymmInterval_nonempty m (r + 1)) ht

@[simp] theorem discreteCenteredPosMaximalENorm_zero (m : ℤ) :
    discreteCenteredPosMaximalENorm 0 m = 0 := familyMaximalENorm_zero _

@[simp] theorem discreteCenteredPosMaximal_zero (m : ℤ) :
    discreteCenteredPosMaximal 0 m = 0 := by simp [discreteCenteredPosMaximal_def]

@[simp] theorem discreteCenteredPosMaximalENorm_const (c : ℝ) (m : ℤ) :
    discreteCenteredPosMaximalENorm (fun _ ↦ c) m = ENNReal.ofReal |c| :=
  familyMaximalENorm_const _ (fun r ↦ discreteSymmInterval_nonempty m (r + 1)) c

theorem discreteCenteredPosMaximalENorm_smul (c : ℝ) (a : ℤ → ℝ) (m : ℤ) :
    discreteCenteredPosMaximalENorm (c • a) m =
      ENNReal.ofReal |c| * discreteCenteredPosMaximalENorm a m := familyMaximalENorm_smul _ c a

theorem discreteCenteredPosMaximalENorm_add_le (a b : ℤ → ℝ) (m : ℤ) :
    discreteCenteredPosMaximalENorm (a + b) m ≤
      discreteCenteredPosMaximalENorm a m + discreteCenteredPosMaximalENorm b m :=
  familyMaximalENorm_add_le _ a b

theorem discreteCenteredPosMaximalENorm_mono_abs {a b : ℤ → ℝ} (hab : ∀ k, |a k| ≤ |b k|)
    (m : ℤ) : discreteCenteredPosMaximalENorm a m ≤ discreteCenteredPosMaximalENorm b m :=
  familyMaximalENorm_mono_abs _ hab

theorem discreteCenteredPosMaximalENorm_le_of_bdd {a : ℤ → ℝ} {C : ℝ} (ha : ∀ k, |a k| ≤ C)
    (m : ℤ) : discreteCenteredPosMaximalENorm a m ≤ ENNReal.ofReal C :=
  familyMaximalENorm_le_of_bdd _ (fun r ↦ discreteSymmInterval_nonempty m (r + 1)) ha

theorem discreteUncenteredMaximalENorm_def (a : ℤ → ℝ) (m : ℤ) :
    discreteUncenteredMaximalENorm a m = ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J) (_ : m ∈ J),
      ENNReal.ofReal ((∑ k ∈ J, |a k|) / (J.card : ℝ)) := rfl

theorem discreteUncenteredMaximal_def (a : ℤ → ℝ) (m : ℤ) :
    discreteUncenteredMaximal a m = (discreteUncenteredMaximalENorm a m).toReal := rfl

theorem discreteUncenteredMaximal_nonneg (a : ℤ → ℝ) (m : ℤ) :
    0 ≤ discreteUncenteredMaximal a m := ENNReal.toReal_nonneg

theorem ofReal_discreteFracAvg_le_discreteUncenteredMaximalENorm {a : ℤ → ℝ} {J : Finset ℤ}
    (hJ : IsDiscreteInterval J) {m : ℤ} (hm : m ∈ J) :
    ENNReal.ofReal (discreteFracAvg 0 a J) ≤ discreteUncenteredMaximalENorm a m := by
  rw [discreteUncenteredMaximalENorm_eq_family]
  exact ofReal_fracAvg_le_familyMaximalENorm
    (fun K : {K : Finset ℤ // IsDiscreteInterval K ∧ m ∈ K} ↦ K.1)
    (fun K ↦ K.2.1.nonempty) a ⟨J, hJ, hm⟩

theorem discreteUncenteredMaximalENorm_le {a : ℤ → ℝ} {m : ℤ} {C : ℝ≥0∞}
    (h : ∀ J : Finset ℤ, IsDiscreteInterval J → m ∈ J →
      ENNReal.ofReal (discreteFracAvg 0 a J) ≤ C) :
    discreteUncenteredMaximalENorm a m ≤ C := by
  rw [discreteUncenteredMaximalENorm_eq_family]
  exact familyMaximalENorm_le_fracAvg _ (fun K ↦ K.2.1.nonempty) fun K ↦ h K.1 K.2.1 K.2.2

theorem lt_discreteUncenteredMaximalENorm_iff {a : ℤ → ℝ} {m : ℤ} {C : ℝ≥0∞} :
    C < discreteUncenteredMaximalENorm a m ↔
      ∃ J : Finset ℤ, IsDiscreteInterval J ∧ m ∈ J ∧
        C < ENNReal.ofReal (discreteFracAvg 0 a J) := by
  rw [discreteUncenteredMaximalENorm_eq_family,
    lt_familyMaximalENorm_iff _ (fun K ↦ K.2.1.nonempty)]
  exact ⟨fun ⟨K, hK⟩ ↦ ⟨K.1, K.2.1, K.2.2, hK⟩, fun ⟨J, hJ, hm, h⟩ ↦ ⟨⟨J, hJ, hm⟩, h⟩⟩

theorem ofReal_lt_discreteUncenteredMaximalENorm_iff {a : ℤ → ℝ} {m : ℤ} {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t < discreteUncenteredMaximalENorm a m ↔
      ∃ J : Finset ℤ, IsDiscreteInterval J ∧ m ∈ J ∧ t < discreteFracAvg 0 a J := by
  simp only [lt_discreteUncenteredMaximalENorm_iff, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]

@[simp] theorem discreteUncenteredMaximalENorm_zero (m : ℤ) :
    discreteUncenteredMaximalENorm 0 m = 0 := by
  rw [discreteUncenteredMaximalENorm_eq_family]; exact familyMaximalENorm_zero _

@[simp] theorem discreteUncenteredMaximal_zero (m : ℤ) :
    discreteUncenteredMaximal 0 m = 0 := by simp [discreteUncenteredMaximal_def]

@[simp] theorem discreteUncenteredMaximalENorm_const (c : ℝ) (m : ℤ) :
    discreteUncenteredMaximalENorm (fun _ ↦ c) m = ENNReal.ofReal |c| := by
  rw [discreteUncenteredMaximalENorm_eq_family]
  exact familyMaximalENorm_const _ (fun J ↦ J.2.1.nonempty) c

theorem discreteUncenteredMaximalENorm_smul (c : ℝ) (a : ℤ → ℝ) (m : ℤ) :
    discreteUncenteredMaximalENorm (c • a) m =
      ENNReal.ofReal |c| * discreteUncenteredMaximalENorm a m := by
  simp only [discreteUncenteredMaximalENorm_eq_family, familyMaximalENorm_smul]

theorem discreteUncenteredMaximalENorm_add_le (a b : ℤ → ℝ) (m : ℤ) :
    discreteUncenteredMaximalENorm (a + b) m ≤
      discreteUncenteredMaximalENorm a m + discreteUncenteredMaximalENorm b m := by
  simp only [discreteUncenteredMaximalENorm_eq_family]; exact familyMaximalENorm_add_le _ a b

theorem discreteUncenteredMaximalENorm_mono_abs {a b : ℤ → ℝ} (hab : ∀ k, |a k| ≤ |b k|)
    (m : ℤ) : discreteUncenteredMaximalENorm a m ≤ discreteUncenteredMaximalENorm b m := by
  simp only [discreteUncenteredMaximalENorm_eq_family]; exact familyMaximalENorm_mono_abs _ hab

theorem discreteUncenteredMaximalENorm_le_of_bdd {a : ℤ → ℝ} {C : ℝ} (ha : ∀ k, |a k| ≤ C)
    (m : ℤ) : discreteUncenteredMaximalENorm a m ≤ ENNReal.ofReal C := by
  rw [discreteUncenteredMaximalENorm_eq_family]
  exact familyMaximalENorm_le_of_bdd _ (fun J ↦ J.2.1.nonempty) ha

theorem discreteDyadicMaximalPosENorm_def (a : ℤ → ℝ) (m : ℤ) :
    discreteDyadicMaximalPosENorm a m = ⨆ N : ℕ, ENNReal.ofReal
      ((∑ k ∈ discreteDyadicInterval (N + 1) (discreteDyadicIndex (N + 1) m), |a k|) /
        ((discreteDyadicInterval (N + 1) (discreteDyadicIndex (N + 1) m)).card : ℝ)) := rfl

theorem discreteDyadicMaximalPos_def (a : ℤ → ℝ) (m : ℤ) :
    discreteDyadicMaximalPos a m = (discreteDyadicMaximalPosENorm a m).toReal := rfl

theorem discreteDyadicMaximalPos_nonneg (a : ℤ → ℝ) (m : ℤ) :
    0 ≤ discreteDyadicMaximalPos a m := ENNReal.toReal_nonneg

theorem ofReal_discreteFracAvg_le_discreteDyadicMaximalPosENorm (a : ℤ → ℝ) {N : ℕ}
    (hN : 1 ≤ N) {j m : ℤ} (hm : m ∈ discreteDyadicInterval N j) :
    ENNReal.ofReal (discreteFracAvg 0 a (discreteDyadicInterval N j)) ≤
      discreteDyadicMaximalPosENorm a m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [← mem_discreteDyadicInterval_iff_index_eq.mp hm]
  exact ofReal_fracAvg_le_familyMaximalENorm
    (fun n : ℕ ↦ discreteDyadicInterval (n + 1) (discreteDyadicIndex (n + 1) m))
    (fun n ↦ discreteDyadicInterval_nonempty (n + 1) _) a k

theorem discreteDyadicMaximalPosENorm_le {a : ℤ → ℝ} {m : ℤ} {C : ℝ≥0∞}
    (h : ∀ N : ℕ, ENNReal.ofReal (discreteFracAvg 0 a
      (discreteDyadicInterval (N + 1) (discreteDyadicIndex (N + 1) m))) ≤ C) :
    discreteDyadicMaximalPosENorm a m ≤ C :=
  familyMaximalENorm_le_fracAvg _ (fun N ↦ discreteDyadicInterval_nonempty (N + 1) _) h

theorem lt_discreteDyadicMaximalPosENorm_iff {a : ℤ → ℝ} {m : ℤ} {C : ℝ≥0∞} :
    C < discreteDyadicMaximalPosENorm a m ↔ ∃ N : ℕ, C < ENNReal.ofReal
      (discreteFracAvg 0 a (discreteDyadicInterval (N + 1) (discreteDyadicIndex (N + 1) m))) :=
  lt_familyMaximalENorm_iff _ (fun N ↦ discreteDyadicInterval_nonempty (N + 1) _)

theorem ofReal_lt_discreteDyadicMaximalPosENorm_iff {a : ℤ → ℝ} {m : ℤ} {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t < discreteDyadicMaximalPosENorm a m ↔ ∃ N : ℕ,
      t < discreteFracAvg 0 a (discreteDyadicInterval (N + 1) (discreteDyadicIndex (N + 1) m)) :=
  ofReal_lt_familyMaximalENorm_iff _ (fun N ↦ discreteDyadicInterval_nonempty (N + 1) _) ht

private lemma ofReal_lt_discreteDyadicMaximalPosENorm_iff_exists {a : ℤ → ℝ} {m : ℤ} {t : ℝ}
    (ht : 0 ≤ t) :
    ENNReal.ofReal t < discreteDyadicMaximalPosENorm a m ↔ ∃ N : ℕ, 1 ≤ N ∧ ∃ j : ℤ,
      m ∈ discreteDyadicInterval N j ∧ t < discreteFracAvg 0 a (discreteDyadicInterval N j) := by
  rw [ofReal_lt_discreteDyadicMaximalPosENorm_iff ht]
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨N + 1, Nat.succ_pos N, discreteDyadicIndex (N + 1) m,
    mem_discreteDyadicInterval_self (N + 1) m, hN⟩, ?_⟩
  rintro ⟨N, hN, j, hm, hlt⟩; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [← mem_discreteDyadicInterval_iff_index_eq.mp hm] at hlt; exact ⟨k, hlt⟩

@[simp] theorem discreteDyadicMaximalPosENorm_zero (m : ℤ) :
    discreteDyadicMaximalPosENorm 0 m = 0 := familyMaximalENorm_zero _

@[simp] theorem discreteDyadicMaximalPos_zero (m : ℤ) :
    discreteDyadicMaximalPos 0 m = 0 := by simp [discreteDyadicMaximalPos_def]

@[simp] theorem discreteDyadicMaximalPosENorm_const (c : ℝ) (m : ℤ) :
    discreteDyadicMaximalPosENorm (fun _ ↦ c) m = ENNReal.ofReal |c| :=
  familyMaximalENorm_const _ (fun N ↦ discreteDyadicInterval_nonempty (N + 1) _) c

theorem discreteDyadicMaximalPosENorm_smul (c : ℝ) (a : ℤ → ℝ) (m : ℤ) :
    discreteDyadicMaximalPosENorm (c • a) m =
      ENNReal.ofReal |c| * discreteDyadicMaximalPosENorm a m := familyMaximalENorm_smul _ c a

theorem discreteDyadicMaximalPosENorm_add_le (a b : ℤ → ℝ) (m : ℤ) :
    discreteDyadicMaximalPosENorm (a + b) m ≤
      discreteDyadicMaximalPosENorm a m + discreteDyadicMaximalPosENorm b m :=
  familyMaximalENorm_add_le _ a b

theorem discreteDyadicMaximalPosENorm_mono_abs {a b : ℤ → ℝ} (hab : ∀ k, |a k| ≤ |b k|)
    (m : ℤ) : discreteDyadicMaximalPosENorm a m ≤ discreteDyadicMaximalPosENorm b m :=
  familyMaximalENorm_mono_abs _ hab

theorem discreteDyadicMaximalPosENorm_le_of_bdd {a : ℤ → ℝ} {C : ℝ} (ha : ∀ k, |a k| ≤ C)
    (m : ℤ) : discreteDyadicMaximalPosENorm a m ≤ ENNReal.ofReal C :=
  familyMaximalENorm_le_of_bdd _ (fun N ↦ discreteDyadicInterval_nonempty (N + 1) _) ha

theorem discreteDyadicMaximalENorm_def (a : ℤ → ℝ) (m : ℤ) :
    discreteDyadicMaximalENorm a m = ⨆ N : ℕ, ENNReal.ofReal
      ((∑ k ∈ discreteDyadicInterval N (discreteDyadicIndex N m), |a k|) /
        ((discreteDyadicInterval N (discreteDyadicIndex N m)).card : ℝ)) := rfl

theorem discreteDyadicMaximal_def (a : ℤ → ℝ) (m : ℤ) :
    discreteDyadicMaximal a m = (discreteDyadicMaximalENorm a m).toReal := rfl

theorem discreteDyadicMaximal_nonneg (a : ℤ → ℝ) (m : ℤ) :
    0 ≤ discreteDyadicMaximal a m := ENNReal.toReal_nonneg

theorem ofReal_discreteFracAvg_le_discreteDyadicMaximalENorm (a : ℤ → ℝ) (N : ℕ)
    {j m : ℤ} (hm : m ∈ discreteDyadicInterval N j) :
    ENNReal.ofReal (discreteFracAvg 0 a (discreteDyadicInterval N j)) ≤
      discreteDyadicMaximalENorm a m := by
  rw [← mem_discreteDyadicInterval_iff_index_eq.mp hm]
  exact ofReal_fracAvg_le_familyMaximalENorm
    (fun n : ℕ ↦ discreteDyadicInterval n (discreteDyadicIndex n m))
    (fun n ↦ discreteDyadicInterval_nonempty n _) a N

theorem discreteDyadicMaximalENorm_le {a : ℤ → ℝ} {m : ℤ} {C : ℝ≥0∞}
    (h : ∀ N : ℕ, ENNReal.ofReal
      (discreteFracAvg 0 a (discreteDyadicInterval N (discreteDyadicIndex N m))) ≤ C) :
    discreteDyadicMaximalENorm a m ≤ C :=
  familyMaximalENorm_le_fracAvg _ (fun N ↦ discreteDyadicInterval_nonempty N _) h

theorem lt_discreteDyadicMaximalENorm_iff {a : ℤ → ℝ} {m : ℤ} {C : ℝ≥0∞} :
    C < discreteDyadicMaximalENorm a m ↔ ∃ N : ℕ, C < ENNReal.ofReal
      (discreteFracAvg 0 a (discreteDyadicInterval N (discreteDyadicIndex N m))) :=
  lt_familyMaximalENorm_iff _ (fun N ↦ discreteDyadicInterval_nonempty N _)

theorem ofReal_lt_discreteDyadicMaximalENorm_iff {a : ℤ → ℝ} {m : ℤ} {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t < discreteDyadicMaximalENorm a m ↔ ∃ N : ℕ,
      t < discreteFracAvg 0 a (discreteDyadicInterval N (discreteDyadicIndex N m)) :=
  ofReal_lt_familyMaximalENorm_iff _ (fun N ↦ discreteDyadicInterval_nonempty N _) ht

private lemma ofReal_lt_discreteDyadicMaximalENorm_iff_exists {a : ℤ → ℝ} {m : ℤ} {t : ℝ}
    (ht : 0 ≤ t) :
    ENNReal.ofReal t < discreteDyadicMaximalENorm a m ↔ ∃ N : ℕ, ∃ j : ℤ,
      m ∈ discreteDyadicInterval N j ∧ t < discreteFracAvg 0 a (discreteDyadicInterval N j) := by
  rw [ofReal_lt_discreteDyadicMaximalENorm_iff ht]
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨N, discreteDyadicIndex N m, mem_discreteDyadicInterval_self N m, hN⟩, ?_⟩
  rintro ⟨N, j, hm, hlt⟩
  rw [← mem_discreteDyadicInterval_iff_index_eq.mp hm] at hlt; exact ⟨N, hlt⟩

@[simp] theorem discreteDyadicMaximalENorm_zero (m : ℤ) :
    discreteDyadicMaximalENorm 0 m = 0 := familyMaximalENorm_zero _

@[simp] theorem discreteDyadicMaximal_zero (m : ℤ) :
    discreteDyadicMaximal 0 m = 0 := by simp [discreteDyadicMaximal_def]

@[simp] theorem discreteDyadicMaximalENorm_const (c : ℝ) (m : ℤ) :
    discreteDyadicMaximalENorm (fun _ ↦ c) m = ENNReal.ofReal |c| :=
  familyMaximalENorm_const _ (fun N ↦ discreteDyadicInterval_nonempty N _) c

theorem discreteDyadicMaximalENorm_smul (c : ℝ) (a : ℤ → ℝ) (m : ℤ) :
    discreteDyadicMaximalENorm (c • a) m = ENNReal.ofReal |c| * discreteDyadicMaximalENorm a m :=
  familyMaximalENorm_smul _ c a

theorem discreteDyadicMaximalENorm_add_le (a b : ℤ → ℝ) (m : ℤ) :
    discreteDyadicMaximalENorm (a + b) m ≤
      discreteDyadicMaximalENorm a m + discreteDyadicMaximalENorm b m :=
  familyMaximalENorm_add_le _ a b

theorem discreteDyadicMaximalENorm_mono_abs {a b : ℤ → ℝ} (hab : ∀ k, |a k| ≤ |b k|) (m : ℤ) :
    discreteDyadicMaximalENorm a m ≤ discreteDyadicMaximalENorm b m :=
  familyMaximalENorm_mono_abs _ hab

theorem discreteDyadicMaximalENorm_le_of_bdd {a : ℤ → ℝ} {C : ℝ} (ha : ∀ k, |a k| ≤ C) (m : ℤ) :
    discreteDyadicMaximalENorm a m ≤ ENNReal.ofReal C :=
  familyMaximalENorm_le_of_bdd _ (fun N ↦ discreteDyadicInterval_nonempty N _) ha

/-! ### 3. Pointwise Operator Comparisons, Lower Bounds, and `ℓ^p` Recovery -/

/-- Pointwise comparison `M' ≤ M` in `ℝ≥0∞`. -/
theorem discreteCenteredPosMaximalENorm_le_discreteUncenteredMaximalENorm (a : ℤ → ℝ) (m : ℤ) :
    discreteCenteredPosMaximalENorm a m ≤ discreteUncenteredMaximalENorm a m :=
  discreteCenteredPosMaximalENorm_le fun r ↦
    ofReal_discreteFracAvg_le_discreteUncenteredMaximalENorm
      (isDiscreteInterval_discreteSymmInterval m (r + 1)) (self_mem_discreteSymmInterval m (r + 1))

/-- Pointwise comparison `M ≤ 3 M'` in `ℝ≥0∞`. -/
theorem discreteUncenteredMaximalENorm_le_three_mul_discreteCenteredPosMaximalENorm
    (a : ℤ → ℝ) (m : ℤ) :
    discreteUncenteredMaximalENorm a m ≤ 3 * discreteCenteredPosMaximalENorm a m := by
  refine discreteUncenteredMaximalENorm_le fun J hJ hm ↦ ?_
  rcases isDiscreteInterval_iff.mp hJ with ⟨u, v, huv, rfl⟩; rw [Finset.mem_Icc] at hm
  set r₁ := (m - u).toNat; set r₂ := (v - m).toNat; set R := max (max r₁ r₂) 1
  have hJ_sub : Finset.Icc u v ⊆ discreteSymmInterval m R := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; rw [mem_discreteSymmInterval]
    have h1 : (r₁ : ℤ) ≤ R := by exact_mod_cast (le_max_left r₁ r₂).trans (le_max_left _ 1)
    have h2 : (r₂ : ℤ) ≤ R := by exact_mod_cast (le_max_right r₁ r₂).trans (le_max_left _ 1)
    omega
  have hS_card : ((discreteSymmInterval m R).card : ℝ) ≤ 3 * ((Finset.Icc u v).card : ℝ) := by
    exact_mod_cast (show (discreteSymmInterval m R).card ≤ 3 * (Finset.Icc u v).card by
      rw [card_discreteSymmInterval, Int.card_Icc, show (v + 1 - u).toNat = r₁ + r₂ + 1 by omega]
      rcases eq_or_ne (max r₁ r₂) 0 with hmax | hmax
      · rw [show R = 1 by dsimp only [R]; omega]; omega
      · rw [show R = max r₁ r₂ by dsimp only [R]; omega]; omega)
  have havg : discreteFracAvg 0 a (Finset.Icc u v) ≤
      3 * discreteFracAvg 0 a (discreteSymmInterval m ((R - 1) + 1)) := by
    rw [discreteFracAvg_zero_alpha a hJ.nonempty, discreteFracAvg_zero_alpha a
      (discreteSymmInterval_nonempty m _), ← (Nat.sub_add_cancel (le_max_right _ 1)).symm,
      div_le_iff₀ (Nat.cast_pos.mpr hJ.card_pos), mul_div_assoc', div_mul_eq_mul_div,
      le_div_iff₀ (Nat.cast_pos.mpr (discreteSymmInterval_nonempty m R).card_pos)]
    calc (∑ k ∈ Finset.Icc u v, |a k|) * ((discreteSymmInterval m R).card : ℝ)
        ≤ (∑ k ∈ discreteSymmInterval m R, |a k|) * (3 * ((Finset.Icc u v).card : ℝ)) :=
          mul_le_mul (Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun _ _ _ ↦ abs_nonneg _)
            hS_card (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ = 3 * (∑ k ∈ discreteSymmInterval m R, |a k|) * ((Finset.Icc u v).card : ℝ) := by ring
  calc ENNReal.ofReal (discreteFracAvg 0 a (Finset.Icc u v))
      ≤ 3 * ENNReal.ofReal (discreteFracAvg 0 a (discreteSymmInterval m ((R - 1) + 1))) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_three]
        exact ENNReal.ofReal_le_ofReal havg
    _ ≤ 3 * discreteCenteredPosMaximalENorm a m :=
        mul_le_mul' le_rfl (ofReal_discreteFracAvg_le_discreteCenteredPosMaximalENorm a m (R - 1))

private lemma toReal_le_of_le_of_le_mul {x y : ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h1 : x ≤ y) (h2 : y ≤ c * x) : x.toReal ≤ y.toReal := by
  by_cases hx : x = ⊤
  · simp [hx, top_unique (hx ▸ h1)]
  · exact ENNReal.toReal_mono (h2.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc)
      (lt_top_iff_ne_top.mpr hx))).ne h1

private lemma toReal_le_const_mul_of_le_of_le_mul {x y : ℝ≥0∞} {c : ℝ} (hc0 : 0 ≤ c)
    (h1 : x ≤ y) (h2 : y ≤ ENNReal.ofReal c * x) : y.toReal ≤ c * x.toReal := by
  by_cases hx : x = ⊤
  · simp [hx, top_unique (hx ▸ h1)]
  · have htr := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr hx)).ne h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at htr

theorem discreteCenteredPosMaximal_le_discreteUncenteredMaximal (a : ℤ → ℝ) (m : ℤ) :
    discreteCenteredPosMaximal a m ≤ discreteUncenteredMaximal a m :=
  toReal_le_of_le_of_le_mul (by norm_num)
    (discreteCenteredPosMaximalENorm_le_discreteUncenteredMaximalENorm a m)
    (discreteUncenteredMaximalENorm_le_three_mul_discreteCenteredPosMaximalENorm a m)

theorem discreteUncenteredMaximal_le_three_mul_discreteCenteredPosMaximal (a : ℤ → ℝ) (m : ℤ) :
    discreteUncenteredMaximal a m ≤ 3 * discreteCenteredPosMaximal a m :=
  toReal_le_const_mul_of_le_of_le_mul (by norm_num)
    (discreteCenteredPosMaximalENorm_le_discreteUncenteredMaximalENorm a m)
    (by simpa only [ENNReal.ofReal_ofNat] using
      discreteUncenteredMaximalENorm_le_three_mul_discreteCenteredPosMaximalENorm a m)

/-- Pointwise comparison `M' ≤ M_c` in `ℝ≥0∞`. -/
theorem discreteCenteredPosMaximalENorm_le_discreteMaximalENorm (a : ℤ → ℝ) (m : ℤ) :
    discreteCenteredPosMaximalENorm a m ≤ discreteMaximalENorm a m := by
  rw [discreteMaximalENorm_def]; exact discreteCenteredPosMaximalENorm_le fun r ↦ by
    rw [discreteFracAvg_zero_alpha a (discreteSymmInterval_nonempty m (r + 1))]
    exact le_iSup_of_le (r + 1) le_rfl

/-- Pointwise comparison `M_c ≤ M` in `ℝ≥0∞`. -/
theorem discreteMaximalENorm_le_discreteUncenteredMaximalENorm (a : ℤ → ℝ) (m : ℤ) :
    discreteMaximalENorm a m ≤ discreteUncenteredMaximalENorm a m := by
  rw [discreteMaximalENorm_def]; exact iSup_le fun N ↦ by
    have h := ofReal_discreteFracAvg_le_discreteUncenteredMaximalENorm
      (a := a) (isDiscreteInterval_discreteSymmInterval m N) (self_mem_discreteSymmInterval m N)
    rwa [discreteFracAvg_zero_alpha a (discreteSymmInterval_nonempty m N)] at h

/-- Pointwise comparison `M_c ≤ 3 M'` in `ℝ≥0∞`. -/
theorem discreteMaximalENorm_le_three_mul_discreteCenteredPosMaximalENorm (a : ℤ → ℝ) (m : ℤ) :
    discreteMaximalENorm a m ≤ 3 * discreteCenteredPosMaximalENorm a m :=
  (discreteMaximalENorm_le_discreteUncenteredMaximalENorm a m).trans
    (discreteUncenteredMaximalENorm_le_three_mul_discreteCenteredPosMaximalENorm a m)

theorem discreteMaximalENorm_eq_max_ofReal_abs_discreteCenteredPosMaximalENorm
    (a : ℤ → ℝ) (m : ℤ) : discreteMaximalENorm a m =
      max (ENNReal.ofReal |a m|) (discreteCenteredPosMaximalENorm a m) := by
  refine le_antisymm ?_ (max_le (ofReal_abs_le_discreteMaximalENorm a m)
    (discreteCenteredPosMaximalENorm_le_discreteMaximalENorm a m))
  rw [discreteMaximalENorm_def]; refine iSup_le fun N ↦ ?_
  cases N with
  | zero => simp only [discreteSymmInterval_zero, Finset.sum_singleton, Finset.card_singleton,
      Nat.cast_one, div_one]; exact le_max_left _ _
  | succ r =>
    rw [← discreteFracAvg_zero_alpha a (discreteSymmInterval_nonempty m (r + 1))]
    exact (ofReal_discreteFracAvg_le_discreteCenteredPosMaximalENorm a m r).trans (le_max_right _ _)

theorem discreteCenteredPosMaximal_le_discreteMaximal (a : ℤ → ℝ) (m : ℤ) :
    discreteCenteredPosMaximal a m ≤ discreteMaximal a m :=
  toReal_le_of_le_of_le_mul (by norm_num)
    (discreteCenteredPosMaximalENorm_le_discreteMaximalENorm a m)
    (discreteMaximalENorm_le_three_mul_discreteCenteredPosMaximalENorm a m)

theorem discreteMaximal_le_discreteUncenteredMaximal (a : ℤ → ℝ) (m : ℤ) :
    discreteMaximal a m ≤ discreteUncenteredMaximal a m :=
  toReal_le_of_le_of_le_mul (by norm_num)
    (discreteMaximalENorm_le_discreteUncenteredMaximalENorm a m)
    ((discreteUncenteredMaximalENorm_le_three_mul_discreteCenteredPosMaximalENorm a m).trans
      (mul_le_mul' le_rfl (discreteCenteredPosMaximalENorm_le_discreteMaximalENorm a m)))

theorem discreteMaximal_le_three_mul_discreteCenteredPosMaximal (a : ℤ → ℝ) (m : ℤ) :
    discreteMaximal a m ≤ 3 * discreteCenteredPosMaximal a m :=
  toReal_le_const_mul_of_le_of_le_mul (by norm_num)
    (discreteCenteredPosMaximalENorm_le_discreteMaximalENorm a m)
    (by simpa only [ENNReal.ofReal_ofNat] using
      discreteMaximalENorm_le_three_mul_discreteCenteredPosMaximalENorm a m)

/-- Pointwise comparison `M_d^{(1)} ≤ M_d^{(0)}` in `ℝ≥0∞`. -/
theorem discreteDyadicMaximalPosENorm_le_discreteDyadicMaximalENorm (a : ℤ → ℝ) (m : ℤ) :
    discreteDyadicMaximalPosENorm a m ≤ discreteDyadicMaximalENorm a m :=
  discreteDyadicMaximalPosENorm_le fun N ↦ ofReal_discreteFracAvg_le_discreteDyadicMaximalENorm a
    (N + 1) (mem_discreteDyadicInterval_self (N + 1) m)

theorem discreteDyadicMaximalENorm_eq_max_ofReal_abs_discreteDyadicMaximalPosENorm
    (a : ℤ → ℝ) (m : ℤ) : discreteDyadicMaximalENorm a m =
      max (ENNReal.ofReal |a m|) (discreteDyadicMaximalPosENorm a m) := by
  refine le_antisymm (discreteDyadicMaximalENorm_le fun N ↦ ?_) (max_le ?_
    (discreteDyadicMaximalPosENorm_le_discreteDyadicMaximalENorm a m))
  · cases N with
    | zero =>
      rw [mem_discreteDyadicInterval_iff_index_eq.mp (by
        rw [discreteDyadicInterval_zero]; exact Finset.mem_singleton_self m),
        discreteDyadicInterval_zero, discreteFracAvg_singleton]; exact le_max_left _ _
    | succ k =>
      exact (ofReal_discreteFracAvg_le_discreteDyadicMaximalPosENorm a (Nat.succ_pos k)
        (mem_discreteDyadicInterval_self (k + 1) m)).trans (le_max_right _ _)
  · have h0 := ofReal_discreteFracAvg_le_discreteDyadicMaximalENorm a 0
      (by rw [discreteDyadicInterval_zero]; exact Finset.mem_singleton_self m)
    rwa [discreteDyadicInterval_zero, discreteFracAvg_singleton] at h0

theorem discreteDyadicMaximalPos_le_discreteDyadicMaximal (a : ℤ → ℝ) (m : ℤ) :
    discreteDyadicMaximalPos a m ≤ discreteDyadicMaximal a m := by
  by_cases htop : discreteDyadicMaximalPosENorm a m = ⊤
  · simp [discreteDyadicMaximalPos_def, discreteDyadicMaximal_def, htop,
      top_unique (htop ▸ discreteDyadicMaximalPosENorm_le_discreteDyadicMaximalENorm a m)]
  · have htop0 : discreteDyadicMaximalENorm a m < ⊤ := by
      rw [discreteDyadicMaximalENorm_eq_max_ofReal_abs_discreteDyadicMaximalPosENorm]
      exact max_lt ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr htop)
    exact ENNReal.toReal_mono htop0.ne
      (discreteDyadicMaximalPosENorm_le_discreteDyadicMaximalENorm a m)

/-- Pointwise comparison `M_d^{(0)} ≤ M` in `ℝ≥0∞`. -/
theorem discreteDyadicMaximalENorm_le_discreteUncenteredMaximalENorm (a : ℤ → ℝ) (m : ℤ) :
    discreteDyadicMaximalENorm a m ≤ discreteUncenteredMaximalENorm a m :=
  discreteDyadicMaximalENorm_le fun N ↦ ofReal_discreteFracAvg_le_discreteUncenteredMaximalENorm
    (isDiscreteInterval_discreteDyadicInterval N (discreteDyadicIndex N m))
    (mem_discreteDyadicInterval_self N m)

theorem discreteDyadicMaximalPosENorm_le_discreteUncenteredMaximalENorm (a : ℤ → ℝ) (m : ℤ) :
    discreteDyadicMaximalPosENorm a m ≤ discreteUncenteredMaximalENorm a m :=
  (discreteDyadicMaximalPosENorm_le_discreteDyadicMaximalENorm a m).trans
    (discreteDyadicMaximalENorm_le_discreteUncenteredMaximalENorm a m)

theorem discreteDyadicMaximal_le_discreteUncenteredMaximal {a : ℤ → ℝ} {m : ℤ}
    (ha : discreteUncenteredMaximalENorm a m < ⊤) :
    discreteDyadicMaximal a m ≤ discreteUncenteredMaximal a m :=
  ENNReal.toReal_mono ha.ne (discreteDyadicMaximalENorm_le_discreteUncenteredMaximalENorm a m)

theorem ofReal_abs_le_discreteDyadicMaximalENorm (a : ℤ → ℝ) (m : ℤ) :
    ENNReal.ofReal |a m| ≤ discreteDyadicMaximalENorm a m := by
  rw [discreteDyadicMaximalENorm_eq_max_ofReal_abs_discreteDyadicMaximalPosENorm]
  exact le_max_left _ _

theorem abs_le_discreteDyadicMaximal {a : ℤ → ℝ} {m : ℤ}
    (ha : discreteDyadicMaximalENorm a m < ⊤) : |a m| ≤ discreteDyadicMaximal a m := by
  have h := ENNReal.toReal_mono ha.ne (ofReal_abs_le_discreteDyadicMaximalENorm a m)
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h

theorem ofReal_abs_le_discreteUncenteredMaximalENorm (a : ℤ → ℝ) (m : ℤ) :
    ENNReal.ofReal |a m| ≤ discreteUncenteredMaximalENorm a m :=
  (ofReal_abs_le_discreteDyadicMaximalENorm a m).trans
    (discreteDyadicMaximalENorm_le_discreteUncenteredMaximalENorm a m)

theorem ofReal_abs_le_two_mul_discreteDyadicMaximalPosENorm (a : ℤ → ℝ) (m : ℤ) :
    ENNReal.ofReal |a m| ≤ 2 * discreteDyadicMaximalPosENorm a m := by
  set I := discreteDyadicInterval 1 (discreteDyadicIndex 1 m)
  have hm : m ∈ I := mem_discreteDyadicInterval_self 1 m
  have hle : |a m| ≤ 2 * discreteFracAvg 0 a I := by
    rw [discreteFracAvg_zero_alpha a (discreteDyadicInterval_nonempty 1 _),
      show (I.card : ℝ) = 2 by simp [I], mul_div_cancel₀ _ (by norm_num)]
    exact Finset.single_le_sum (f := fun k ↦ |a k|) (fun _ _ ↦ abs_nonneg _) hm
  calc ENNReal.ofReal |a m| ≤ 2 * ENNReal.ofReal (discreteFracAvg 0 a I) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
        exact ENNReal.ofReal_le_ofReal hle
    _ ≤ 2 * discreteDyadicMaximalPosENorm a m :=
        mul_le_mul' le_rfl (ofReal_discreteFracAvg_le_discreteDyadicMaximalPosENorm a le_rfl hm)

theorem abs_le_two_mul_discreteDyadicMaximalPos {a : ℤ → ℝ} {m : ℤ}
    (ha : discreteDyadicMaximalPosENorm a m < ⊤) : |a m| ≤ 2 * discreteDyadicMaximalPos a m := by
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top (by norm_num) ha).ne
    (ofReal_abs_le_two_mul_discreteDyadicMaximalPosENorm a m)
  simpa [discreteDyadicMaximalPos_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul]
    using h

theorem ofReal_abs_le_three_mul_discreteCenteredPosMaximalENorm (a : ℤ → ℝ) (m : ℤ) :
    ENNReal.ofReal |a m| ≤ 3 * discreteCenteredPosMaximalENorm a m :=
  (ofReal_abs_le_discreteUncenteredMaximalENorm a m).trans
    (discreteUncenteredMaximalENorm_le_three_mul_discreteCenteredPosMaximalENorm a m)

/-- Sharpness of constants `3` and `2` in pointwise comparisons on `Pi.single 0 (1 : ℝ)` at `0`. -/
theorem discreteMaximal_sharpness_single_zero :
    discreteUncenteredMaximalENorm (Pi.single 0 (1 : ℝ)) 0 = 1 ∧
      discreteDyadicMaximalENorm (Pi.single 0 (1 : ℝ)) 0 = 1 ∧
      discreteDyadicMaximalPosENorm (Pi.single 0 (1 : ℝ)) 0 = ENNReal.ofReal (1 / 2) ∧
      discreteCenteredPosMaximalENorm (Pi.single 0 (1 : ℝ)) 0 = ENNReal.ofReal (1 / 3) := by
  let a : ℤ → ℝ := Pi.single 0 1
  have hsum_le : ∀ J : Finset ℤ, ∑ k ∈ J, |a k| ≤ 1 := fun J ↦ calc
    ∑ k ∈ J, |a k| ≤ ∑ k ∈ J, (if k = 0 then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun k _ ↦ by by_cases hk : k = 0 <;> simp [a, hk]
    _ = if (0 : ℤ) ∈ J then 1 else 0 := Finset.sum_ite_eq' J 0 (fun _ ↦ (1 : ℝ))
    _ ≤ 1 := by split_ifs <;> norm_num
  have hsum_one : ∀ {J : Finset ℤ}, (0 : ℤ) ∈ J → ∑ k ∈ J, |a k| = 1 := fun {J} h0 ↦ by
    rw [← Finset.add_sum_erase _ _ h0, Finset.sum_eq_zero fun k hk ↦ by
      simp [a, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]]; simp [a]
  have hM : discreteUncenteredMaximalENorm a 0 = 1 := le_antisymm
    ((discreteUncenteredMaximalENorm_le_of_bdd (C := 1)
      (fun k ↦ by by_cases hk : k = 0 <;> simp [a, hk]) 0).trans_eq ENNReal.ofReal_one)
    (by simpa [a] using ofReal_abs_le_discreteUncenteredMaximalENorm a 0)
  refine ⟨hM, le_antisymm
    ((discreteDyadicMaximalENorm_le_discreteUncenteredMaximalENorm a 0).trans_eq hM)
    (by simpa [a] using ofReal_abs_le_discreteDyadicMaximalENorm a 0), ?_, ?_⟩
  · refine le_antisymm (discreteDyadicMaximalPosENorm_le fun N ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · rw [discreteFracAvg_zero_alpha a (discreteDyadicInterval_nonempty (N + 1) _),
        card_discreteDyadicInterval]
      exact (div_le_div_of_nonneg_right (hsum_le _) (by positivity)).trans
        (div_le_div_of_nonneg_left zero_le_one (by norm_num)
          (by exact_mod_cast Nat.pow_le_pow_right zero_lt_two (Nat.le_add_left 1 N)))
    · have h1 := ofReal_discreteFracAvg_le_discreteDyadicMaximalPosENorm a (N := 1) le_rfl
        (mem_discreteDyadicInterval_self 1 0)
      rw [discreteFracAvg_zero_alpha a (discreteDyadicInterval_nonempty 1 _),
        card_discreteDyadicInterval, hsum_one (mem_discreteDyadicInterval_self 1 0)] at h1
      simpa using h1
  · refine le_antisymm (discreteCenteredPosMaximalENorm_le fun r ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · rw [discreteFracAvg_zero_alpha a (discreteSymmInterval_nonempty 0 (r + 1)),
        card_discreteSymmInterval]
      exact (div_le_div_of_nonneg_right (hsum_le _) (by positivity)).trans
        (div_le_div_of_nonneg_left zero_le_one (by norm_num)
          (by exact_mod_cast (by omega : 3 ≤ 2 * (r + 1) + 1)))
    · have h1 := ofReal_discreteFracAvg_le_discreteCenteredPosMaximalENorm a 0 0
      rw [discreteFracAvg_zero_alpha a (discreteSymmInterval_nonempty 0 1),
        card_discreteSymmInterval, hsum_one (self_mem_discreteSymmInterval 0 1)] at h1
      simpa using h1

private lemma lt_top_of_tsum_rpow_lt_top {F : ℤ → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (hF : ∑' m : ℤ, F m ^ p < ⊤) (m : ℤ) : F m < ⊤ := by
  by_contra htop; rw [not_lt, top_le_iff] at htop
  exact (not_le_of_gt hF) (calc (⊤ : ℝ≥0∞) = F m ^ p := by rw [htop, ENNReal.top_rpow_of_pos hp]
    _ ≤ ∑' k : ℤ, F k ^ p := le_tsum (f := fun k ↦ F k ^ p) m)

private lemma memℓp_toReal_of_tsum_rpow_lt_top {F : ℤ → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (hF : ∑' m : ℤ, F m ^ p < ⊤) : Memℓp (fun m ↦ (F m).toReal) (ENNReal.ofReal p) := by
  have hfin := lt_top_of_tsum_rpow_lt_top hp hF
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  refine memℓp_gen' (C := (∑' m : ℤ, F m ^ p).toReal) fun s ↦ ?_
  have hsum : ENNReal.ofReal (∑ m ∈ s, ‖(F m).toReal‖ ^ (ENNReal.ofReal p).toReal) =
      ∑ m ∈ s, F m ^ p := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, htoReal,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal (hfin m).ne]
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (by rw [hsum, ENNReal.ofReal_toReal hF.ne]; exact sum_le_tsum s)

private lemma ofReal_tsum_toReal_rpow_eq {F : ℤ → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (hfin : ∀ m, F m < ⊤) (hmem : Memℓp (fun m ↦ (F m).toReal) (ENNReal.ofReal p)) :
    ENNReal.ofReal (∑' m : ℤ, |(F m).toReal| ^ p) = ∑' m : ℤ, F m ^ p := by
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hs : Summable fun m : ℤ ↦ |(F m).toReal| ^ p := by
    simpa only [Real.norm_eq_abs, htoReal] using hmem.summable (by rw [htoReal]; exact hp)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
  refine tsum_congr fun m ↦ ?_
  rw [abs_of_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal (hfin m).ne]

theorem memℓp_discreteDyadicMaximalPos_of_tsum_rpow {p : ℝ} (hp : 0 < p) {a : ℤ → ℝ}
    (ha : ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p < ⊤) :
    Memℓp (discreteDyadicMaximalPos a) (ENNReal.ofReal p) := memℓp_toReal_of_tsum_rpow_lt_top hp ha

theorem memℓp_of_tsum_rpow_discreteDyadicMaximalPosENorm {p : ℝ} (hp : 0 < p) {a : ℤ → ℝ}
    (ha : ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p < ⊤) : Memℓp a (ENNReal.ofReal p) :=
  ((memℓp_toReal_of_tsum_rpow_lt_top hp ha).const_mul 2).mono fun m ↦ by
    rw [Real.norm_eq_abs]
    exact abs_le_two_mul_discreteDyadicMaximalPos (lt_top_of_tsum_rpow_lt_top hp ha m)

theorem memℓp_of_memℓp_discreteDyadicMaximalPos {p : ℝ} {a : ℤ → ℝ}
    (hfin : ∀ m, discreteDyadicMaximalPosENorm a m < ⊤)
    (ha : Memℓp (discreteDyadicMaximalPos a) (ENNReal.ofReal p)) : Memℓp a (ENNReal.ofReal p) :=
  (ha.const_mul 2).mono fun m ↦ by
    rw [Real.norm_eq_abs]; exact abs_le_two_mul_discreteDyadicMaximalPos (hfin m)

theorem memℓp_of_tsum_rpow_discreteDyadicMaximalENorm {p : ℝ} (hp : 0 < p) {a : ℤ → ℝ}
    (ha : ∑' m : ℤ, discreteDyadicMaximalENorm a m ^ p < ⊤) : Memℓp a (ENNReal.ofReal p) :=
  (memℓp_toReal_of_tsum_rpow_lt_top hp ha).mono fun m ↦ by
    rw [Real.norm_eq_abs]; exact abs_le_discreteDyadicMaximal (lt_top_of_tsum_rpow_lt_top hp ha m)

theorem memℓp_of_memℓp_discreteDyadicMaximal {p : ℝ} {a : ℤ → ℝ}
    (hfin : ∀ m, discreteDyadicMaximalENorm a m < ⊤)
    (ha : Memℓp (discreteDyadicMaximal a) (ENNReal.ofReal p)) : Memℓp a (ENNReal.ofReal p) :=
  ha.mono fun m ↦ by rw [Real.norm_eq_abs]; exact abs_le_discreteDyadicMaximal (hfin m)


end MeasureTheory
