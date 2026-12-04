module

public import PaperLib.Dynamics.YoungTower.TransferOperator

import PaperLib.Dynamics.YoungTower.HyperbolicTower
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Int.GCD
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Normalized Tower Transfer Operator, Exponential Moments, and Koopman Duality

Establishes the arithmetic Frobenius threshold for aperiodic piece-constant roofs (`gcd {R_j} = 1`),
exponential return-time and tower-level moment bounds, weighted exponential level-Lipschitz bounds
(`HasWeightedBounds`), and the normalized Perron–Frobenius transfer operator `towerTransferOp` on
`YoungTower Rbar` together with its linearity, positivity, monotonicity, one-step weighted
Lipschitz stability, one-step Lyapunov drift (`towerTransferOp_exp_le`), level-slice decomposition
of `YoungTower.rawMeasure` (`lintegral_rawMeasure_eq`), signed Bochner Koopman duality
(`integral_towerTransferOp_mul`), and one-step `L¹`-contractivity
(`integral_abs_towerTransferOp_le`). Iterated renewal equations and word-branch positivity lower
bounds are developed in `PaperLib.Dynamics.YoungTower.RenewalMixing`.

## Main declarations

- `PaperLib.Dynamics.exists_finset_threshold_of_gcd_one`
- `PaperLib.Dynamics.IsFullBranchGibbsMarkov.summable_piece_mul_exp`
- `PaperLib.Dynamics.IsFullBranchGibbsMarkov.exists_good_theta`
- `PaperLib.Dynamics.HasWeightedBounds`
- `PaperLib.Dynamics.lintegral_rawMeasure_eq`
- `PaperLib.Dynamics.IsFullBranchGibbsMarkov.towerBranchTop`,
  `PaperLib.Dynamics.IsFullBranchGibbsMarkov.towerTransferOp`
- `PaperLib.Dynamics.IsFullBranchGibbsMarkov.towerTransferOp_exp_le`
- `PaperLib.Dynamics.IsFullBranchGibbsMarkov.hasWeightedBounds_step`
- `PaperLib.Dynamics.IsFullBranchGibbsMarkov.integral_towerTransferOp_mul`
- `PaperLib.Dynamics.IsFullBranchGibbsMarkov.integral_abs_towerTransferOp_le`
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

open _root_.Dynamics (IsFullBranchGibbsMarkov base_tail_le_of_tower_tail wordPiece wordPiece_cons
  wordPiece_nil)

namespace PaperLib.Dynamics

/-! ### Section 1: Arithmetic Frobenius Threshold from `gcd = 1` -/

section FrobeniusThreshold

private def listGcd {J : Type*} (Rj : J → ℕ) : List J → ℕ
  | [] => 0
  | j :: l => Nat.gcd (Rj j) (listGcd Rj l)

private lemma exists_list_listGcd_eq_one {J : Type*} [Nonempty J] {Rj : J → ℕ}
    (h1 : ∀ j, 1 ≤ Rj j) (hgcd : ∀ d : ℕ, (∀ j, d ∣ Rj j) → d = 1) :
    ∃ l : List J, l ≠ [] ∧ listGcd Rj l = 1 := by
  classical
  have hrec : ∀ g : ℕ, 1 ≤ g → (∃ l : List J, l ≠ [] ∧ listGcd Rj l = g) →
      ∃ l' : List J, l' ≠ [] ∧ listGcd Rj l' = 1 := fun g ↦ by
    induction g using Nat.strongRecOn with
    | ind g ih =>
      intro hg1 ⟨l, hlne, hlg⟩
      rcases eq_or_lt_of_le hg1 with rfl | hgt1
      · exact ⟨l, hlne, hlg⟩
      · have hnot : ¬ ∀ j : J, g ∣ Rj j := fun hall ↦ hgt1.ne' (hgcd g hall)
        rcases Classical.not_forall.mp hnot with ⟨j₁, hj₁⟩
        set g' : ℕ := listGcd Rj (j₁ :: l)
        have hg'_eq : g' = Nat.gcd (Rj j₁) g := by simp [g', listGcd, hlg]
        have hg'_pos : 1 ≤ g' := hg'_eq ▸ Nat.gcd_pos_of_pos_right _ (by omega)
        have hg'_dvd : g' ∣ g := hg'_eq ▸ Nat.gcd_dvd_right _ _
        have hg'_le : g' ≤ g := Nat.le_of_dvd (by omega) hg'_dvd
        have hg'_ne : g' ≠ g := fun heq ↦ hj₁ (heq ▸ hg'_eq ▸ Nat.gcd_dvd_left _ _)
        exact ih g' (lt_of_le_of_ne hg'_le hg'_ne) hg'_pos ⟨j₁ :: l, List.cons_ne_nil _ _, rfl⟩
  rcases ‹Nonempty J› with ⟨j₀⟩
  exact hrec (Rj j₀) (h1 j₀) ⟨[j₀], List.cons_ne_nil _ _, by simp [listGcd]⟩

private def inWordSubmonoid {J : Type*} (Rj : J → ℕ) (F : Finset J) (n : ℕ) : Prop :=
  ∃ w : List J, (∀ j ∈ w, j ∈ F) ∧ (w.map Rj).sum = n

private lemma inWordSubmonoid_zero {J : Type*} (Rj : J → ℕ) (F : Finset J) :
    inWordSubmonoid Rj F 0 := ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩

private lemma inWordSubmonoid_single {J : Type*} (Rj : J → ℕ) {F : Finset J} {j : J} (hj : j ∈ F) :
    inWordSubmonoid Rj F (Rj j) :=
  ⟨[j], fun _ h ↦ (List.mem_singleton.mp h) ▸ hj, by simp⟩

private lemma inWordSubmonoid_add {J : Type*} {Rj : J → ℕ} {F : Finset J} {a b : ℕ}
    (ha : inWordSubmonoid Rj F a) (hb : inWordSubmonoid Rj F b) :
    inWordSubmonoid Rj F (a + b) := by
  rcases ha with ⟨w₁, hw₁, hs₁⟩
  rcases hb with ⟨w₂, hw₂, hs₂⟩
  exact ⟨w₁ ++ w₂, fun j hj ↦ (List.mem_append.mp hj).elim (hw₁ j) (hw₂ j),
    by simp [List.map_append, List.sum_append, hs₁, hs₂]⟩

private lemma inWordSubmonoid_nsmul {J : Type*} {Rj : J → ℕ} {F : Finset J} {a : ℕ}
    (ha : inWordSubmonoid Rj F a) : ∀ k : ℕ, inWordSubmonoid Rj F (k * a)
  | 0 => by simpa using inWordSubmonoid_zero Rj F
  | k + 1 => by
    rw [Nat.succ_mul]
    exact inWordSubmonoid_add (inWordSubmonoid_nsmul ha k) ha

private lemma exists_sub_eq_int_mul {J : Type*} {Rj : J → ℕ} {F : Finset J} {u v : ℕ}
    (hu : inWordSubmonoid Rj F u) (hv : inWordSubmonoid Rj F v) (z : ℤ) :
    ∃ a b : ℕ, inWordSubmonoid Rj F a ∧ inWordSubmonoid Rj F b ∧
      (a : ℤ) - (b : ℤ) = ((u : ℤ) - (v : ℤ)) * z := by
  rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
  · refine ⟨k * u, k * v, inWordSubmonoid_nsmul hu k, inWordSubmonoid_nsmul hv k, ?_⟩
    push_cast; ring
  · refine ⟨k * v, k * u, inWordSubmonoid_nsmul hv k, inWordSubmonoid_nsmul hu k, ?_⟩
    push_cast; ring

private lemma exists_sub_eq_listGcd {J : Type*} (Rj : J → ℕ) (F : Finset J) :
    ∀ (l : List J), (∀ j ∈ l, j ∈ F) →
      ∃ u v : ℕ, inWordSubmonoid Rj F u ∧ inWordSubmonoid Rj F v ∧
        (u : ℤ) - (v : ℤ) = (listGcd Rj l : ℤ)
  | [], _ => ⟨0, 0, inWordSubmonoid_zero Rj F, inWordSubmonoid_zero Rj F, by simp [listGcd]⟩
  | j :: l, hl => by
    have hj : j ∈ F := hl j List.mem_cons_self
    obtain ⟨u, v, hu, hv, huv⟩ :=
      exists_sub_eq_listGcd Rj F l fun x hx ↦ hl x (List.mem_cons_of_mem j hx)
    set d : ℕ := listGcd Rj l
    obtain ⟨a₁, b₁, ha₁, hb₁, h1⟩ :=
      exists_sub_eq_int_mul (inWordSubmonoid_single Rj hj) (inWordSubmonoid_zero Rj F)
        (Nat.gcdA (Rj j) d)
    obtain ⟨a₂, b₂, ha₂, hb₂, h2⟩ := exists_sub_eq_int_mul hu hv (Nat.gcdB (Rj j) d)
    refine ⟨a₁ + a₂, b₁ + b₂, inWordSubmonoid_add ha₁ ha₂, inWordSubmonoid_add hb₁ hb₂, ?_⟩
    have hbez := Nat.gcd_eq_gcd_ab (Rj j) d
    simp only [listGcd]
    dsimp only [d] at hbez h1 h2
    push_cast at h1 h2 hbez ⊢
    rw [← huv] at hbez
    linarith

/-- **Arithmetic Frobenius threshold from `gcd {Rj j} = 1`**:
Given `Rj : J → ℕ` on a nonempty type `J` with `1 ≤ Rj j` for all `j` and `gcd {Rj j} = 1`, there
exist a nonempty finite subset `F_gcd : Finset J` and `N₀ : ℕ` such that every `n ≥ N₀` is the sum
of `Rj` along a word `w : List J` whose symbols all belong to `F_gcd`. -/
theorem exists_finset_threshold_of_gcd_one {J : Type*} [Nonempty J] {Rj : J → ℕ}
    (h1 : ∀ j, 1 ≤ Rj j) (hgcd : ∀ d : ℕ, (∀ j, d ∣ Rj j) → d = 1) :
    ∃ (F_gcd : Finset J) (N₀ : ℕ), F_gcd.Nonempty ∧
      ∀ n ≥ N₀, ∃ w : List J, (∀ j ∈ w, j ∈ F_gcd) ∧ (w.map Rj).sum = n := by
  classical
  obtain ⟨l, hlne, hlg⟩ := exists_list_listGcd_eq_one h1 hgcd
  let F_gcd : Finset J := l.toFinset
  have hFne : F_gcd.Nonempty := by
    rcases List.exists_mem_of_ne_nil l hlne with ⟨j, hj⟩
    exact ⟨j, List.mem_toFinset.mpr hj⟩
  obtain ⟨u, v, hu, hv, huv⟩ :=
    exists_sub_eq_listGcd Rj F_gcd l fun j hj ↦ List.mem_toFinset.mpr hj
  rw [hlg, Nat.cast_one] at huv
  have huv_nat : u = v + 1 := by omega
  subst huv_nat
  rcases eq_or_lt_of_le (Nat.zero_le v) with rfl | hv_pos
  · refine ⟨F_gcd, 0, hFne, fun n _ ↦ ?_⟩
    simpa [inWordSubmonoid] using inWordSubmonoid_nsmul hu n
  · refine ⟨F_gcd, v * v, hFne, fun n hn ↦ ?_⟩
    let q : ℕ := n / v
    let r : ℕ := n % v
    have hr_lt : r < v := Nat.mod_lt n hv_pos
    have hdiv : v * q + r = n := Nat.div_add_mod n v
    have hqv : v ≤ q := by
      by_contra hlt
      have hq_le : q + 1 ≤ v := by omega
      have hmul : v * (q + 1) ≤ v * v := Nat.mul_le_mul_left v hq_le
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    have hcomb : (q - r) * v + r * (v + 1) = n := by
      have hr_le : r ≤ q := hr_lt.le.trans hqv
      calc (q - r) * v + r * (v + 1)
          = ((q - r) + r) * v + r := by ring
        _ = q * v + r := by rw [Nat.sub_add_cancel hr_le]
        _ = n := by rw [mul_comm]; exact hdiv
    rw [← hcomb]
    exact inWordSubmonoid_add (inWordSubmonoid_nsmul hv (q - r)) (inWordSubmonoid_nsmul hu r)

end FrobeniusThreshold

/-! ### Section 2: Exponential Return-Time and Tower-Level Moment Estimates -/

section ExponentialMoments

namespace IsFullBranchGibbsMarkov

variable {Q J : Type*} [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β₁ : ℝ}

private lemma exists_sigma_fib_equiv {J : Type*} (Rj : J → ℕ) :
    ∃ e : (Σ n : ℕ, { j : J // Rj j - 1 = n }) ≃ J,
      ∀ (n : ℕ) (j : { j : J // Rj j - 1 = n }), e ⟨n, j⟩ = j.1 :=
  ⟨{ toFun := fun p ↦ p.2.1
     invFun := fun j ↦ ⟨Rj j - 1, ⟨j, rfl⟩⟩
     left_inv := fun ⟨n, ⟨j, hj⟩⟩ ↦ by subst hj; rfl
     right_inv := fun _ ↦ rfl }, fun _ _ ↦ rfl⟩

/-- Summability of `νbar(P j) * exp(α * (Rj j - 1))` when `exp α * β₂ < 1` and the tower
return-time tail decays geometrically with rate `β₂`. -/
lemma summable_piece_mul_exp (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR : ∀ y, 1 ≤ Rbar y)
    (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {C₂ β₂ : ℝ} (hβ₂_pos : 0 < β₂)
    (htail : ∀ j : ℕ,
      (YoungTower.measure νbar Rbar).real { p | j < Rbar p.baseProj } ≤ C₂ * β₂ ^ j)
    {α : ℝ} (hα : Real.exp α * β₂ < 1) :
    Summable (fun j : J ↦ νbar.real (P j) * Real.exp (α * ((Rj j - 1 : ℕ) : ℝ))) := by
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  set ZR : ℝ := ∫ y, (Rbar y : ℝ) ∂νbar
  have hZR_pos : 0 < ZR :=
    lt_of_lt_of_le zero_lt_one <| (by simp : (1 : ℝ) = ∫ _y, (1 : ℝ) ∂νbar).trans_le
      (integral_mono (integrable_const 1) hInt fun y ↦ by exact_mod_cast hR y)
  have hbase_tail : ∀ n : ℕ, νbar.real { y : Q | n < Rbar y } ≤ ZR * C₂ * β₂ ^ n := fun n ↦ by
    have h1 := (base_tail_le_of_tower_tail hRm hR hInt n).trans (htail n)
    have h2 : (1 / ZR) * νbar.real { y : Q | n < Rbar y } ≤ C₂ * β₂ ^ n :=
      le_trans (by gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]) h1
    rw [one_div, inv_mul_le_iff₀ hZR_pos] at h2; linarith
  let fib : ℕ → Set J := fun n ↦ { j : J | Rj j - 1 = n }
  have hfib_sum : ∀ n : ℕ,
      Summable (fun j : fib n ↦ νbar.real (P j.1)) ∧
        (∑' j : fib n, νbar.real (P j.1)) ≤ ZR * C₂ * β₂ ^ n := fun n ↦ by
    have hsub : (⋃ j : fib n, P j.1) ⊆ { y : Q | n < Rbar y } := by
      rintro y ⟨_, ⟨j, rfl⟩, hy⟩; simp only [Set.mem_ofPred_eq]
      have hEq := hRj_eq j.1 y hy; have hj2 : Rj j.1 - 1 = n := j.2; have hj1 := hRj1 j.1; omega
    have hdisj : Pairwise (Disjoint on fun j : fib n ↦ P j.1) := fun a b hab ↦
      h.pairwise_disjoint (Subtype.coe_ne_coe.mpr hab)
    have hlin : (∑' j : fib n, νbar (P j.1)) ≤ νbar { y : Q | n < Rbar y } := by
      rw [← measure_iUnion hdisj fun j ↦ h.measurableSet_piece j.1]; exact measure_mono hsub
    have hsum_real : Summable (fun j : fib n ↦ νbar.real (P j.1)) :=
      ENNReal.summable_toReal (ne_of_lt (hlin.trans_lt (measure_lt_top νbar _)))
    refine ⟨hsum_real, ?_⟩
    have hto := ENNReal.toReal_mono (measure_ne_top νbar _) hlin
    rw [ENNReal.tsum_toReal_eq fun j ↦ measure_ne_top νbar _, ← measureReal_def] at hto
    exact hto.trans (hbase_tail n)
  obtain ⟨e, he⟩ := exists_sigma_fib_equiv Rj
  rw [← e.summable_iff]
  have hrow : ∀ n : ℕ,
      Summable (fun j : fib n ↦
        νbar.real (P (e ⟨n, j⟩)) * Real.exp (α * ((Rj (e ⟨n, j⟩) - 1 : ℕ) : ℝ))) :=
    fun n ↦ by
      have hcongr : (fun j : fib n ↦
          νbar.real (P (e ⟨n, j⟩)) * Real.exp (α * ((Rj (e ⟨n, j⟩) - 1 : ℕ) : ℝ))) =
          fun j : fib n ↦ νbar.real (P j.1) * Real.exp (α * (n : ℝ)) :=
        funext fun j ↦ by rw [he n j, j.2]
      rw [hcongr]; exact (hfib_sum n).1.mul_right _
  have houter : Summable (fun n : ℕ ↦
      ∑' j : fib n,
        νbar.real (P (e ⟨n, j⟩)) * Real.exp (α * ((Rj (e ⟨n, j⟩) - 1 : ℕ) : ℝ))) := by
    have hC₂_nonneg : 0 ≤ C₂ := by
      have ht0 := htail 0
      have hle1 : (1 : ℝ) ≤ (YoungTower.measure νbar Rbar).real
          { p : YoungTower Rbar | 0 < Rbar p.baseProj } := by
        have : IsProbabilityMeasure (YoungTower.measure νbar Rbar) :=
          YoungTower.isProbabilityMeasure_measure hRm hR hInt
        have hU : { p : YoungTower Rbar | 0 < Rbar p.baseProj } = Set.univ :=
          Set.ext fun p ↦ by simp [Nat.lt_of_lt_of_le zero_lt_one (hR p.baseProj)]
        rw [hU, probReal_univ]
      simpa using (zero_le_one.trans hle1).trans ht0
    refine Summable.of_nonneg_of_le
      (fun n ↦ tsum_nonneg fun j ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
      (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hα).mul_left (ZR * C₂))
    have hcongr : (fun j : fib n ↦
        νbar.real (P (e ⟨n, j⟩)) * Real.exp (α * ((Rj (e ⟨n, j⟩) - 1 : ℕ) : ℝ))) =
        fun j : fib n ↦ νbar.real (P j.1) * (Real.exp α) ^ n :=
      funext fun j ↦ by rw [he n j, j.2, mul_comm α (n : ℝ), Real.exp_nat_mul]
    rw [hcongr, tsum_mul_right]
    calc (∑' j : fib n, νbar.real (P j.1)) * (Real.exp α) ^ n
        ≤ (ZR * C₂ * β₂ ^ n) * (Real.exp α) ^ n :=
          mul_le_mul_of_nonneg_right (hfib_sum n).2 (by positivity)
      _ = ZR * C₂ * (Real.exp α * β₂) ^ n := by rw [mul_pow]; ring
  exact (summable_sigma_of_nonneg (fun _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le)).mpr
    ⟨hrow, houter⟩

omit [MetricSpace Q] [CompleteSpace Q] [BorelSpace Q] in
private lemma integrable_exp_level_aux [IsProbabilityMeasure νbar]
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR : ∀ y, 1 ≤ Rbar y)
    (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {C₂ β₂ : ℝ} (hβ₂_pos : 0 < β₂)
    (htail : ∀ j : ℕ,
      (YoungTower.measure νbar Rbar).real { p | j < Rbar p.baseProj } ≤ C₂ * β₂ ^ j)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : Real.exp α * β₂ < 1) :
    Integrable (fun p : YoungTower Rbar ↦ Real.exp (α * (p.level : ℝ)))
      (YoungTower.measure νbar Rbar) := by
  let μΔ := YoungTower.measure νbar Rbar
  have : IsProbabilityMeasure μΔ := YoungTower.isProbabilityMeasure_measure hRm hR hInt
  have h0 : 1 ≤ C₂ := by
    have ht0 := htail 0
    have hle1 : (1 : ℝ) ≤ μΔ.real { p : YoungTower Rbar | 0 < Rbar p.baseProj } := by
      have hU : { p : YoungTower Rbar | 0 < Rbar p.baseProj } = Set.univ :=
        Set.ext fun p ↦ by simp [Nat.lt_of_lt_of_le zero_lt_one (hR p.baseProj)]
      rw [hU, probReal_univ]
    simpa using hle1.trans ht0
  have hC₂ : 0 < C₂ := lt_of_lt_of_le zero_lt_one h0
  have hmeas : Measurable (fun p : YoungTower Rbar ↦ Real.exp (α * (p.level : ℝ))) :=
    Real.measurable_exp.comp ((measurable_from_top.comp YoungTower.measurable_level).const_mul α)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hind : (fun p : YoungTower Rbar ↦ ENNReal.ofReal (Real.exp (α * (p.level : ℝ)))) =
      fun p ↦ ∑' k : ℕ,
        ({ q : YoungTower Rbar | q.level = k }).indicator
          (fun _ ↦ ENNReal.ofReal ((Real.exp α) ^ k)) p := by
    ext p
    rw [tsum_eq_single p.level]
    · simp [← Real.exp_nat_mul, mul_comm]
    · intro k hk; simp [Ne.symm hk]
  rw [hind, lintegral_tsum (f := fun k p ↦
      ({ q : YoungTower Rbar | q.level = k }).indicator
        (fun _ ↦ ENNReal.ofReal ((Real.exp α) ^ k)) p)
    fun k ↦ (measurable_const.indicator
      (YoungTower.measurable_level (measurableSet_singleton k))).aemeasurable]
  have hterm : ∀ k : ℕ,
      ∫⁻ p, ({ q : YoungTower Rbar | q.level = k }).indicator
        (fun _ ↦ ENNReal.ofReal ((Real.exp α) ^ k)) p ∂μΔ ≤
        ENNReal.ofReal ((C₂ / β₂) * (Real.exp α * β₂) ^ k) := fun k ↦ by
    have hkm : MeasurableSet { q : YoungTower Rbar | q.level = k } :=
      YoungTower.measurable_level (measurableSet_singleton k)
    rw [lintegral_indicator hkm, setLIntegral_const]
    rcases k with _ | k
    · simp only [pow_zero, ENNReal.ofReal_one, one_mul, mul_one]
      calc μΔ { q : YoungTower Rbar | q.level = 0 }
          ≤ μΔ Set.univ := measure_mono (Set.subset_univ _)
        _ = ENNReal.ofReal 1 := by simp
        _ ≤ ENNReal.ofReal (C₂ / β₂) := ENNReal.ofReal_le_ofReal (by
          have hβ_le : β₂ ≤ 1 := by
            have := mul_nonneg (Real.exp_pos α).le hβ₂_pos.le
            have hexp1 : 1 ≤ Real.exp α := Real.one_le_exp hα0
            nlinarith
          exact (le_div_iff₀ hβ₂_pos).mpr (by linarith [hβ_le.trans h0]))
    · have hsub : { q : YoungTower Rbar | q.level = k + 1 } ⊆
          { q : YoungTower Rbar | k < Rbar q.baseProj } := fun q hq ↦ by
        simp only [Set.mem_ofPred_eq] at hq ⊢; have := q.level_lt; omega
      calc ENNReal.ofReal ((Real.exp α) ^ (k + 1)) * μΔ { q : YoungTower Rbar | q.level = k + 1 }
          ≤ ENNReal.ofReal ((Real.exp α) ^ (k + 1)) *
              μΔ { q : YoungTower Rbar | k < Rbar q.baseProj } :=
            mul_le_mul_right (measure_mono hsub) _
        _ = ENNReal.ofReal ((Real.exp α) ^ (k + 1) *
              μΔ.real { q : YoungTower Rbar | k < Rbar q.baseProj }) := by
            rw [← ofReal_measureReal, ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal ((C₂ / β₂) * (Real.exp α * β₂) ^ (k + 1)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc (Real.exp α) ^ (k + 1) * μΔ.real { q : YoungTower Rbar | k < Rbar q.baseProj }
                ≤ (Real.exp α) ^ (k + 1) * (C₂ * β₂ ^ k) :=
                  mul_le_mul_of_nonneg_left (htail k) (by positivity)
              _ = (C₂ / β₂) * (Real.exp α * β₂) ^ (k + 1) := by
                  rw [mul_pow, pow_succ β₂ k]; field_simp [hβ₂_pos.ne']
  have hsum_geom : Summable (fun k : ℕ ↦ (C₂ / β₂) * (Real.exp α * β₂) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hα).mul_left _
  refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_geom]
  exact ENNReal.ofReal_lt_top

/-- Existence of an exponential level-weight exponent `θ₀ > 0` and uniform branch-moment bounds
`M₁, M₂` with `β₁ * M₁ ≤ r`, `exp(2 * θ₀) * β₂ < 1`, and `exp(2 * θ₀ * level) ∈ L¹(μ_Δ)`. -/
theorem exists_good_theta (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR : ∀ y, 1 ≤ Rbar y)
    (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {C₂ β₂ : ℝ} (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 1)
    (htail : ∀ j : ℕ,
      (YoungTower.measure νbar Rbar).real { p | j < Rbar p.baseProj } ≤ C₂ * β₂ ^ j)
    {r : ℝ} (hr : β₁ < r) :
    ∃ (θ₀ M₁ M₂ : ℝ), 0 < θ₀ ∧ 1 ≤ M₁ ∧ M₁ ≤ M₂ ∧
      β₁ * M₁ ≤ r ∧
      Real.exp (2 * θ₀) * β₂ < 1 ∧
      Summable (fun j : J ↦ νbar.real (P j) * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
      Integrable (fun p : YoungTower Rbar ↦ Real.exp (2 * θ₀ * (p.level : ℝ)))
        (YoungTower.measure νbar Rbar) ∧
      (∀ y : Q, Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₁) ∧
      (∀ y : Q, Summable
          (fun j : J ↦ h.normWeight j y * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₂) := by
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  obtain ⟨cW, hcW_pos, hcW_bounds⟩ := h.normWordWeight_bounds
  have hnorm_le : ∀ (j : J) (y : Q), h.normWeight j y ≤ cW⁻¹ * νbar.real (P j) := fun j y ↦ by
    have hb := (hcW_bounds [j] y).2
    rw [h.normWordWeight_cons, h.wordBranch_nil, h.normWordWeight_nil, mul_one, wordPiece_cons,
      wordPiece_nil, Set.preimage_univ, Set.inter_univ] at hb
    exact hb
  set θ_max : ℝ := (-Real.log β₂) / 4
  have hθ_max_pos : 0 < θ_max := div_pos (neg_pos.mpr (Real.log_neg hβ₂_pos hβ₂_lt)) (by norm_num)
  have hexp_2max : Real.exp (2 * θ_max) * β₂ < 1 := by
    have h1 : 2 * θ_max + Real.log β₂ = (Real.log β₂) / 2 := by dsimp only [θ_max]; ring
    have hlt : 2 * θ_max + Real.log β₂ < 0 := by
      rw [h1]; exact div_neg_of_neg_of_pos (Real.log_neg hβ₂_pos hβ₂_lt) zero_lt_two
    calc Real.exp (2 * θ_max) * β₂
        = Real.exp (2 * θ_max) * Real.exp (Real.log β₂) := by rw [Real.exp_log hβ₂_pos]
      _ = Real.exp (2 * θ_max + Real.log β₂) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hlt
      _ = 1 := Real.exp_zero
  have hsum_max := summable_piece_mul_exp h hRm hR hInt hRj1 hRj_eq hβ₂_pos htail hexp_2max
  set S_max : ℝ := ∑' j : J, νbar.real (P j) * Real.exp (2 * θ_max * ((Rj j - 1 : ℕ) : ℝ))
  have hS_max_nonneg : 0 ≤ S_max :=
    tsum_nonneg fun j ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le
  set ε_tar : ℝ := (r - β₁) / β₁
  have hε_pos : 0 < ε_tar := div_pos (sub_pos.mpr hr) h.beta_pos
  set θ₀ : ℝ := min θ_max (θ_max * ε_tar / (cW⁻¹ * S_max + 1))
  have hθ₀_pos : 0 < θ₀ := lt_min hθ_max_pos (div_pos (mul_pos hθ_max_pos hε_pos) (by positivity))
  have hθ₀_le : θ₀ ≤ θ_max := min_le_left _ _
  have hexp_2θ₀ : Real.exp (2 * θ₀) * β₂ < 1 :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hβ₂_pos.le).trans_lt hexp_2max
  have hsum_2θ₀ := summable_piece_mul_exp h hRm hR hInt hRj1 hRj_eq hβ₂_pos htail hexp_2θ₀
  have hint_2θ₀ := integrable_exp_level_aux hRm hR hInt hβ₂_pos htail (by positivity) hexp_2θ₀
  have hconv_sub : ∀ n : ℕ,
      Real.exp (θ₀ * (n : ℝ)) - 1 ≤ (θ₀ / θ_max) * Real.exp (2 * θ_max * (n : ℝ)) := fun n ↦ by
    have h1 : Real.exp (θ₀ * (n : ℝ)) - 1 ≤ (θ₀ * (n : ℝ)) * Real.exp (θ₀ * (n : ℝ)) := by
      have hexp_neg := Real.add_one_le_exp (-(θ₀ * (n : ℝ)))
      have hmul := mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos (θ₀ * (n : ℝ))).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, add_mul, one_mul, neg_mul] at hmul
      linarith
    have h2 : (n : ℝ) ≤ Real.exp (θ_max * (n : ℝ)) / θ_max := by
      rw [le_div_iff₀ hθ_max_pos, mul_comm]
      linarith [Real.add_one_le_exp (θ_max * (n : ℝ))]
    have h3 : Real.exp (θ₀ * (n : ℝ)) ≤ Real.exp (θ_max * (n : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθ₀_le (Nat.cast_nonneg n))
    calc Real.exp (θ₀ * (n : ℝ)) - 1
        ≤ θ₀ * (n : ℝ) * Real.exp (θ₀ * (n : ℝ)) := h1
      _ ≤ θ₀ * (Real.exp (θ_max * (n : ℝ)) / θ_max) * Real.exp (θ_max * (n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hθ₀_pos.le) h3 (Real.exp_pos _).le
            (mul_nonneg hθ₀_pos.le (div_nonneg (Real.exp_pos _).le hθ_max_pos.le))
      _ = (θ₀ / θ_max) * Real.exp (2 * θ_max * (n : ℝ)) := by
          rw [show 2 * θ_max * (n : ℝ) = θ_max * (n : ℝ) + θ_max * (n : ℝ) by ring, Real.exp_add]
          ring
  set M₁ : ℝ := 1 + ε_tar
  set M₂ : ℝ := max M₁ (cW⁻¹ * S_max + 1)
  have hM₁_ge1 : 1 ≤ M₁ := by linarith
  have hβM₁ : β₁ * M₁ ≤ r := by
    dsimp only [M₁, ε_tar]; field_simp [h.beta_pos.ne']; linarith
  refine ⟨θ₀, M₁, M₂, hθ₀_pos, hM₁_ge1, le_max_left _ _, hβM₁, hexp_2θ₀, hsum_2θ₀, hint_2θ₀,
    fun y ↦ ?_, fun y ↦ ?_⟩
  · have hsum_y : Summable
        (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) :=
      Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (h.normWeight_pos j y).le (Real.exp_pos _).le)
        (fun j ↦ mul_le_mul (hnorm_le j y)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (by linarith : θ₀ ≤ 2 * θ_max) (Nat.cast_nonneg _)))
          (Real.exp_pos _).le (by positivity))
        ((hsum_max.mul_left cW⁻¹).congr fun j ↦ (mul_assoc _ _ _).symm)
    refine ⟨hsum_y, ?_⟩
    have hsub_sum : Summable
        (fun j : J ↦ h.normWeight j y * (Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ)) - 1)) := by
      have heq : (fun j : J ↦ h.normWeight j y * (Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ)) - 1)) =
          fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ)) -
            h.normWeight j y := funext fun j ↦ by ring
      rw [heq]; exact hsum_y.sub (h.summable_normWeight y)
    have hsplit : (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) =
        1 + ∑' j : J, h.normWeight j y * (Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ)) - 1) := by
      calc ∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))
          = ∑' j : J, (h.normWeight j y +
              h.normWeight j y * (Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ)) - 1)) :=
            tsum_congr fun j ↦ by ring
        _ = (∑' j : J, h.normWeight j y) +
              ∑' j : J, h.normWeight j y * (Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ)) - 1) :=
            (h.summable_normWeight y).tsum_add hsub_sum
        _ = 1 + ∑' j : J, h.normWeight j y * (Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ)) - 1) := by
            rw [h.tsum_normWeight y]
    rw [hsplit]
    have hbound_sub : (∑' j : J,
        h.normWeight j y * (Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ)) - 1)) ≤ ε_tar := by
      calc ∑' j : J, h.normWeight j y * (Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ)) - 1)
          ≤ ∑' j : J, (cW⁻¹ * νbar.real (P j)) *
              ((θ₀ / θ_max) * Real.exp (2 * θ_max * ((Rj j - 1 : ℕ) : ℝ))) :=
            hsub_sum.tsum_le_tsum
              (fun j ↦ mul_le_mul (hnorm_le j y) (hconv_sub (Rj j - 1))
                (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity))
              ((hsum_max.mul_left ((θ₀ / θ_max) * cW⁻¹)).congr fun j ↦ by ring)
        _ = (θ₀ / θ_max) * (cW⁻¹ * S_max) := by
            have hcongr : (fun j : J ↦ (cW⁻¹ * νbar.real (P j)) *
                ((θ₀ / θ_max) * Real.exp (2 * θ_max * ((Rj j - 1 : ℕ) : ℝ)))) =
                fun j : J ↦ ((θ₀ / θ_max) * cW⁻¹) *
                  (νbar.real (P j) * Real.exp (2 * θ_max * ((Rj j - 1 : ℕ) : ℝ))) :=
              funext fun j ↦ by ring
            rw [hcongr, tsum_mul_left]; ring
        _ ≤ ε_tar := by
            have hθ_div : θ₀ / θ_max ≤ ε_tar / (cW⁻¹ * S_max + 1) := by
              rw [div_le_iff₀ hθ_max_pos, mul_comm]
              exact (min_le_right _ _).trans_eq (by ring)
            calc (θ₀ / θ_max) * (cW⁻¹ * S_max)
                ≤ (ε_tar / (cW⁻¹ * S_max + 1)) * (cW⁻¹ * S_max + 1) :=
                  mul_le_mul hθ_div (by linarith) (by positivity) (by positivity)
              _ = ε_tar := div_mul_cancel₀ ε_tar (by positivity)
    linarith
  · have hsum_y2 : Summable
        (fun j : J ↦ h.normWeight j y * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))) :=
      Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (h.normWeight_pos j y).le (Real.exp_pos _).le)
        (fun j ↦ mul_le_mul (hnorm_le j y)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (by linarith : 2 * θ₀ ≤ 2 * θ_max) (Nat.cast_nonneg _)))
          (Real.exp_pos _).le (by positivity))
        ((hsum_max.mul_left cW⁻¹).congr fun j ↦ (mul_assoc _ _ _).symm)
    refine ⟨hsum_y2, ?_⟩
    calc ∑' j : J, h.normWeight j y * Real.exp (2 * θ₀ * ((Rj j - 1 : ℕ) : ℝ))
        ≤ ∑' j : J, cW⁻¹ * (νbar.real (P j) * Real.exp (2 * θ_max * ((Rj j - 1 : ℕ) : ℝ))) :=
          hsum_y2.tsum_le_tsum
            (fun j ↦ by
              rw [← mul_assoc]
              exact mul_le_mul (hnorm_le j y)
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith)
                  (Nat.cast_nonneg _))) (Real.exp_pos _).le (by positivity))
            (hsum_max.mul_left cW⁻¹)
      _ = cW⁻¹ * S_max := tsum_mul_left
      _ ≤ M₂ := (by linarith : cW⁻¹ * S_max ≤ cW⁻¹ * S_max + 1).trans (le_max_right _ _)

end IsFullBranchGibbsMarkov

end ExponentialMoments

/-! ### Section 3: Normalized Tower Transfer Operator, Regularity, and Duality -/

section TowerTransferOperator

/-- Explicit weighted supremum and level-wise Lipschitz bounds `(A, B)` on `YoungTower Rbar`. -/
@[expose] def HasWeightedBounds {Q : Type*} [MetricSpace Q] {Rbar : Q → ℕ} (θ₀ : ℝ)
    (φ : YoungTower Rbar → ℝ) (A B : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧
    (∀ p : YoungTower Rbar, |φ p| ≤ A * Real.exp (θ₀ * (p.level : ℝ))) ∧
    (∀ p q : YoungTower Rbar, p.level = q.level →
      |φ p - φ q| ≤ B * Real.exp (θ₀ * (p.level : ℝ)) * dist p.baseProj q.baseProj)

/-- Stability of `HasWeightedBounds` under taking the positive part `max φ 0`. -/
lemma HasWeightedBounds.max_zero {Q : Type*} [MetricSpace Q] {Rbar : Q → ℕ} {θ₀ : ℝ}
    {φ : YoungTower Rbar → ℝ} {A B : ℝ} (hφ : HasWeightedBounds θ₀ φ A B) :
    HasWeightedBounds θ₀ (fun p ↦ max (φ p) 0) A B :=
  ⟨hφ.1, hφ.2.1, fun p ↦ by
      dsimp only
      rcases le_total 0 (φ p) with hp | hp
      · rw [max_eq_left hp, abs_of_nonneg hp]; exact le_trans (le_abs_self _) (hφ.2.2.1 p)
      · rw [max_eq_right hp, abs_zero]; exact mul_nonneg hφ.1 (Real.exp_pos _).le,
    fun p q hpq ↦ (abs_max_sub_max_le_abs (φ p) (φ q) 0).trans (hφ.2.2.2 p q hpq)⟩

/-- Stability of `HasWeightedBounds` under negation `-φ`. -/
lemma HasWeightedBounds.neg {Q : Type*} [MetricSpace Q] {Rbar : Q → ℕ} {θ₀ : ℝ}
    {φ : YoungTower Rbar → ℝ} {A B : ℝ} (hφ : HasWeightedBounds θ₀ φ A B) :
    HasWeightedBounds θ₀ (fun p ↦ -φ p) A B :=
  ⟨hφ.1, hφ.2.1, fun p ↦ by simpa using hφ.2.2.1 p,
    fun p q hpq ↦ by
      rw [show -φ p - -φ q = -(φ p - φ q) by ring, abs_neg]
      exact hφ.2.2.2 p q hpq⟩

/-- Stability of `HasWeightedBounds` under taking absolute value `|φ|`. -/
lemma HasWeightedBounds.abs {Q : Type*} [MetricSpace Q] {Rbar : Q → ℕ} {θ₀ : ℝ}
    {φ : YoungTower Rbar → ℝ} {A B : ℝ} (hφ : HasWeightedBounds θ₀ φ A B) :
    HasWeightedBounds θ₀ (fun p ↦ |φ p|) A B :=
  ⟨hφ.1, hφ.2.1, fun p ↦ by simpa using hφ.2.2.1 p,
    fun p q hpq ↦ (abs_abs_sub_abs_le_abs_sub (φ p) (φ q)).trans (hφ.2.2.2 p q hpq)⟩

/-- Borel measurability of any observable `φ` satisfying `HasWeightedBounds`. -/
lemma HasWeightedBounds.measurable {Q : Type*} [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) {θ₀ : ℝ} {φ : YoungTower Rbar → ℝ} {A B : ℝ}
    (hφ : HasWeightedBounds θ₀ φ A B) : Measurable φ := by
  classical
  let g : ℕ → Q → ℝ := fun k x ↦ if hx : k < Rbar x then φ ⟨x, k, hx⟩ else 0
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦ by
    let S : Set Q := { x : Q | k < Rbar x }
    have hSm : MeasurableSet S := measurableSet_lt measurable_const hRm
    set L : ℝ := B * Real.exp (θ₀ * (k : ℝ)) + 1
    have hL_pos : 0 < L := by have := hφ.2.1; positivity
    have hcont : Continuous fun x : S ↦ φ ⟨x.1, k, x.2⟩ :=
      Metric.continuous_iff.mpr fun a ε hε ↦ ⟨ε / L, div_pos hε hL_pos, fun b hb ↦ by
        rw [Real.dist_eq]
        calc |φ ⟨b.1, k, b.2⟩ - φ ⟨a.1, k, a.2⟩|
            ≤ B * Real.exp (θ₀ * (k : ℝ)) * dist b.1 a.1 :=
              hφ.2.2.2 ⟨b.1, k, b.2⟩ ⟨a.1, k, a.2⟩ rfl
          _ ≤ L * dist b a := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) dist_nonneg
          _ < L * (ε / L) := mul_lt_mul_of_pos_left hb hL_pos
          _ = ε := mul_div_cancel₀ ε hL_pos.ne'⟩
    intro U hU
    have hpre : g k ⁻¹' U =
        ((Subtype.val : S → Q) '' ((fun x : S ↦ φ ⟨x.1, k, x.2⟩) ⁻¹' U)) ∪
          (Sᶜ ∩ { _x : Q | (0 : ℝ) ∈ U }) := by
      ext x
      by_cases hx : k < Rbar x
      · simp only [Set.mem_preimage, g, hx, ↓reduceDIte, Set.mem_union, Set.mem_image,
          Subtype.exists, Set.mem_inter_iff, Set.mem_compl_iff, S, Set.mem_ofPred_eq,
          not_true_eq_false, false_and, or_false]
        exact ⟨fun h ↦ ⟨x, hx, h, rfl⟩, fun ⟨_, _, hyU, hyx⟩ ↦ hyx ▸ hyU⟩
      · simp only [Set.mem_preimage, g, hx, ↓reduceDIte, Set.mem_union, Set.mem_image,
          Subtype.exists, Set.mem_inter_iff, Set.mem_compl_iff, S, Set.mem_ofPred_eq,
          not_false_eq_true, true_and]
        exact ⟨fun h0 ↦ Or.inr h0,
          fun h ↦ h.elim (fun ⟨_, hy, _, hyx⟩ ↦ False.elim (hx (hyx ▸ hy))) id⟩
    rw [hpre]
    exact ((MeasurableEmbedding.subtype_coe hSm).measurableSet_image.mpr
      (hcont.measurable hU)).union (hSm.compl.inter (MeasurableSet.const _))
  have hEq : φ = fun p : YoungTower Rbar ↦ g p.level p.baseProj :=
    funext fun p ↦ by simp only [g, p.level_lt, ↓reduceDIte]
  rw [hEq]
  intro U hU
  have hpre : (fun p : YoungTower Rbar ↦ g p.level p.baseProj) ⁻¹' U =
      ⋃ k : ℕ, { p : YoungTower Rbar | p.level = k } ∩ YoungTower.baseProj ⁻¹' (g k ⁻¹' U) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hp ↦ ⟨p.level, rfl, hp⟩, fun ⟨k, hk, hp⟩ ↦ hk ▸ hp⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    (YoungTower.measurable_level (measurableSet_singleton k)).inter
      (YoungTower.measurable_baseProj (hg_meas k hU))

/-- Integrability of any observable `φ` with `HasWeightedBounds θ₀ φ A B` when `θ₀ ≥ 0` and
`exp(2 * θ₀ * level) ∈ L¹(YoungTower.measure νbar Rbar)`. -/
lemma HasWeightedBounds.integrable {Q : Type*} [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {νbar : Measure Q} {Rbar : Q → ℕ} (hRm : Measurable Rbar) {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hint_2θ₀ : Integrable (fun p : YoungTower Rbar ↦ Real.exp (2 * θ₀ * (p.level : ℝ)))
      (YoungTower.measure νbar Rbar))
    {φ : YoungTower Rbar → ℝ} {A B : ℝ} (hφ : HasWeightedBounds θ₀ φ A B) :
    Integrable φ (YoungTower.measure νbar Rbar) := by
  refine Integrable.mono' (hint_2θ₀.const_mul A) (hφ.measurable hRm).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hφ.2.2.1 p).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) hφ.1)

private lemma abs_tsum_le_tsum_abs {J : Type*} {f : J → ℝ} (hf : Summable f) :
    |∑' j : J, f j| ≤ ∑' j : J, |f j| :=
  abs_le.mpr
    ⟨by rw [← tsum_neg]; exact hf.abs.neg.tsum_le_tsum (fun j ↦ neg_abs_le (f j)) hf,
      hf.tsum_le_tsum (fun j ↦ le_abs_self (f j)) hf.abs⟩

/-- Level-slice decomposition of `∫⁻ p, g p ∂(YoungTower.rawMeasure νbar Rbar)` over `k : ℕ`. -/
lemma lintegral_rawMeasure_eq {Q : Type*} [MeasurableSpace Q] (νbar : Measure Q)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) {g : YoungTower Rbar → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂(YoungTower.rawMeasure νbar Rbar) =
      ∑' k : ℕ, ∫⁻ x in { x : Q | k < Rbar x },
        (if hk : k < Rbar x then g ⟨x, k, hk⟩ else 0) ∂νbar := by
  let μ_sum : Measure (YoungTower Rbar) :=
    Measure.sum fun k : ℕ ↦ (νbar.comap ((↑) : { x : Q // k < Rbar x } → Q)).map
      fun x : { x : Q // k < Rbar x } ↦ (⟨x.1, k, x.2⟩ : YoungTower Rbar)
  have hμ_eq : YoungTower.rawMeasure νbar Rbar = μ_sum := Measure.ext fun S hS ↦ by
    rw [YoungTower.rawMeasure_apply hRm hS, Measure.sum_apply _ hS]
    refine tsum_congr fun k ↦ ?_
    have hkm : MeasurableSet { x : Q | k < Rbar x } := measurableSet_lt measurable_const hRm
    have hmi : Measurable (fun x : { x : Q // k < Rbar x } ↦ (⟨x.1, k, x.2⟩ : YoungTower Rbar)) :=
      YoungTower.measurable_mk measurable_subtype_coe measurable_const (fun x ↦ x.2)
    rw [Measure.map_apply hmi hS, Measure.comap_apply ((↑) : { x : Q // k < Rbar x } → Q)
      Subtype.coe_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hkm).measurableSet_image' hs) νbar (hmi hS)]
    refine congrArg νbar (Set.ext fun x ↦ ?_)
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨hx, hxS⟩ ↦ ⟨x, hx, hxS, rfl⟩,
      fun ⟨y, hy, hyS, hyx⟩ ↦ ⟨hyx ▸ hy, by simpa [hyx] using hyS⟩⟩
  rw [hμ_eq, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  let f : Q → ℝ≥0∞ := fun x ↦ if hk : k < Rbar x then g ⟨x, k, hk⟩ else 0
  have hmi : Measurable
      (fun x : { x : Q // k < Rbar x } ↦ (⟨x.1, k, x.2⟩ : YoungTower Rbar)) :=
    YoungTower.measurable_mk measurable_subtype_coe measurable_const (fun x ↦ x.2)
  have hEq : (fun y : { x : Q // k < Rbar x } ↦ g ⟨y.1, k, y.2⟩) = fun y ↦ f y.1 := by
    ext y; simp [f, y.2]
  rw [lintegral_map hg hmi, hEq]
  exact lintegral_subtype_comap (measurableSet_lt measurable_const hRm) f

namespace IsFullBranchGibbsMarkov

variable {Q J : Type*} [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β₁ : ℝ}

/-- Top-of-column preimage `(g_j y, Rj j - 1)` of `(y, 0)` along branch `j : J`. -/
noncomputable def towerBranchTop (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) (j : J) (y : Q) : YoungTower Rbar :=
  ⟨h.inverseBranch j y, Rj j - 1, by
    rw [hRj_eq j _ (h.inverseBranch_mem j y)]
    exact Nat.sub_lt (hRj1 j) zero_lt_one⟩

/-- Base coordinate of `towerBranchTop h hRj1 hRj_eq j y`. -/
@[simp]
lemma towerBranchTop_baseProj (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) (j : J) (y : Q) :
    (towerBranchTop h hRj1 hRj_eq j y).baseProj = h.inverseBranch j y := by rfl

/-- Tower level of `towerBranchTop h hRj1 hRj_eq j y`. -/
@[simp]
lemma towerBranchTop_level (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) (j : J) (y : Q) :
    (towerBranchTop h hRj1 hRj_eq j y).level = Rj j - 1 := by rfl

/-- Normalized Perron–Frobenius transfer operator `P_*` on `YoungTower Rbar`. -/
noncomputable def towerTransferOp (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    (φ : YoungTower Rbar → ℝ) (p : YoungTower Rbar) : ℝ :=
  if p.level = 0 then
    ∑' j : J, h.normWeight j p.baseProj * φ (towerBranchTop h hRj1 hRj_eq j p.baseProj)
  else
    φ ⟨p.baseProj, p.level - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.level_lt⟩

/-- Evaluation of `towerTransferOp` on the base slice `p.level = 0`. -/
lemma towerTransferOp_of_level_zero (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    (φ : YoungTower Rbar → ℝ) {p : YoungTower Rbar} (hp : p.level = 0) :
    towerTransferOp h hRj1 hRj_eq φ p =
      ∑' j : J, h.normWeight j p.baseProj * φ (towerBranchTop h hRj1 hRj_eq j p.baseProj) :=
  ite_eq_left_iff.mpr fun hne ↦ False.elim (hne hp)

/-- Evaluation of `towerTransferOp` at positive tower levels `p.level ≠ 0`. -/
lemma towerTransferOp_of_level_pos (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    (φ : YoungTower Rbar → ℝ) {p : YoungTower Rbar} (hp : p.level ≠ 0) :
    towerTransferOp h hRj1 hRj_eq φ p =
      φ ⟨p.baseProj, p.level - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.level_lt⟩ :=
  ite_eq_right_iff.mpr fun h0 ↦ False.elim (hp h0)

/-- Normalization identity `towerTransferOp h hRj1 hRj_eq 1 = 1`. -/
@[simp] lemma towerTransferOp_const_one
    (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) :
    towerTransferOp h hRj1 hRj_eq (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext p
  by_cases hp : p.level = 0
  · simp [towerTransferOp_of_level_zero h hRj1 hRj_eq _ hp, h.tsum_normWeight]
  · simp [towerTransferOp_of_level_pos h hRj1 hRj_eq _ hp]

/-- Positivity preservation for `towerTransferOp`. -/
lemma towerTransferOp_nonneg (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {φ : YoungTower Rbar → ℝ} (hφ : ∀ p, 0 ≤ φ p) (p : YoungTower Rbar) :
    0 ≤ towerTransferOp h hRj1 hRj_eq φ p := by
  by_cases hp : p.level = 0
  · rw [towerTransferOp_of_level_zero h hRj1 hRj_eq _ hp]
    exact tsum_nonneg fun j ↦ mul_nonneg (h.normWeight_pos j _).le (hφ _)
  · rw [towerTransferOp_of_level_pos h hRj1 hRj_eq _ hp]; exact hφ _

/-- Iterated positivity preservation for `(towerTransferOp h hRj1 hRj_eq)^[n]`. -/
lemma towerTransferOp_iterate_nonneg (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) :
    ∀ (n : ℕ) {φ : YoungTower Rbar → ℝ}, (∀ p, 0 ≤ φ p) →
      ∀ p, 0 ≤ (towerTransferOp h hRj1 hRj_eq)^[n] φ p
  | 0, _, hφ, p => hφ p
  | n + 1, _, hφ, p => by
    rw [Function.iterate_succ_apply']
    exact towerTransferOp_nonneg h hRj1 hRj_eq
      (towerTransferOp_iterate_nonneg h hRj1 hRj_eq n hφ) p

/-- Absolute summability of the branch series in `towerTransferOp` under an exponential level
bound. -/
lemma summable_branch_of_weightedBound
    (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) {θ₀ : ℝ}
    (hsum_θ₀ : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))))
    {φ : YoungTower Rbar → ℝ} {A : ℝ}
    (hA : ∀ p : YoungTower Rbar, |φ p| ≤ A * Real.exp (θ₀ * (p.level : ℝ))) (y : Q) :
    Summable (fun j : J ↦ h.normWeight j y * φ (towerBranchTop h hRj1 hRj_eq j y)) := by
  refine Summable.of_norm_bounded ((hsum_θ₀ y).mul_left |A|) fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (h.normWeight_pos j y)]
  calc h.normWeight j y * |φ (towerBranchTop h hRj1 hRj_eq j y)|
      ≤ h.normWeight j y * (A * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hA _) (h.normWeight_pos j y).le
    _ ≤ |A| * (h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) := by
        have hle : A ≤ |A| := le_abs_self A
        have hw : 0 ≤ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ)) :=
          mul_nonneg (h.normWeight_pos j y).le (Real.exp_pos _).le
        nlinarith

/-- Additivity of `towerTransferOp` on exponentially level-bounded observables. -/
lemma towerTransferOp_add (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) {θ₀ : ℝ}
    (hsum_θ₀ : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))))
    {φ₁ φ₂ : YoungTower Rbar → ℝ} {A₁ A₂ : ℝ}
    (hA₁ : ∀ p, |φ₁ p| ≤ A₁ * Real.exp (θ₀ * (p.level : ℝ)))
    (hA₂ : ∀ p, |φ₂ p| ≤ A₂ * Real.exp (θ₀ * (p.level : ℝ))) (p : YoungTower Rbar) :
    towerTransferOp h hRj1 hRj_eq (fun q ↦ φ₁ q + φ₂ q) p =
      towerTransferOp h hRj1 hRj_eq φ₁ p + towerTransferOp h hRj1 hRj_eq φ₂ p := by
  by_cases hp : p.level = 0
  · rw [towerTransferOp_of_level_zero h hRj1 hRj_eq _ hp,
      towerTransferOp_of_level_zero h hRj1 hRj_eq _ hp,
      towerTransferOp_of_level_zero h hRj1 hRj_eq _ hp,
      ← (summable_branch_of_weightedBound h hRj1 hRj_eq hsum_θ₀ hA₁ p.baseProj).tsum_add
        (summable_branch_of_weightedBound h hRj1 hRj_eq hsum_θ₀ hA₂ p.baseProj)]
    exact tsum_congr fun j ↦ mul_add _ _ _
  · simp [towerTransferOp_of_level_pos h hRj1 hRj_eq _ hp]

/-- Linearity with respect to subtraction for `towerTransferOp` on exponentially level-bounded
observables. -/
lemma towerTransferOp_sub (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) {θ₀ : ℝ}
    (hsum_θ₀ : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))))
    {φ₁ φ₂ : YoungTower Rbar → ℝ} {A₁ A₂ : ℝ}
    (hA₁ : ∀ p, |φ₁ p| ≤ A₁ * Real.exp (θ₀ * (p.level : ℝ)))
    (hA₂ : ∀ p, |φ₂ p| ≤ A₂ * Real.exp (θ₀ * (p.level : ℝ))) (p : YoungTower Rbar) :
    towerTransferOp h hRj1 hRj_eq (fun q ↦ φ₁ q - φ₂ q) p =
      towerTransferOp h hRj1 hRj_eq φ₁ p - towerTransferOp h hRj1 hRj_eq φ₂ p := by
  by_cases hp : p.level = 0
  · rw [towerTransferOp_of_level_zero h hRj1 hRj_eq _ hp,
      towerTransferOp_of_level_zero h hRj1 hRj_eq _ hp,
      towerTransferOp_of_level_zero h hRj1 hRj_eq _ hp,
      ← (summable_branch_of_weightedBound h hRj1 hRj_eq hsum_θ₀ hA₁ p.baseProj).tsum_sub
        (summable_branch_of_weightedBound h hRj1 hRj_eq hsum_θ₀ hA₂ p.baseProj)]
    exact tsum_congr fun j ↦ mul_sub _ _ _
  · simp [towerTransferOp_of_level_pos h hRj1 hRj_eq _ hp]

/-- Homogeneity of `towerTransferOp` under scalar multiplication. -/
lemma towerTransferOp_const_mul (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    (c : ℝ) (φ : YoungTower Rbar → ℝ) (p : YoungTower Rbar) :
    towerTransferOp h hRj1 hRj_eq (fun q ↦ c * φ q) p =
      c * towerTransferOp h hRj1 hRj_eq φ p := by
  by_cases hp : p.level = 0
  · rw [towerTransferOp_of_level_zero h hRj1 hRj_eq _ hp,
      towerTransferOp_of_level_zero h hRj1 hRj_eq _ hp, ← tsum_mul_left]
    exact tsum_congr fun j ↦ by ring
  · simp [towerTransferOp_of_level_pos h hRj1 hRj_eq _ hp]

/-- Monotonicity of `towerTransferOp` on exponentially level-bounded observables. -/
lemma towerTransferOp_mono (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) {θ₀ : ℝ}
    (hsum_θ₀ : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))))
    {φ₁ φ₂ : YoungTower Rbar → ℝ} {A₁ A₂ : ℝ}
    (hA₁ : ∀ p, |φ₁ p| ≤ A₁ * Real.exp (θ₀ * (p.level : ℝ)))
    (hA₂ : ∀ p, |φ₂ p| ≤ A₂ * Real.exp (θ₀ * (p.level : ℝ)))
    (hle : ∀ p, φ₁ p ≤ φ₂ p) (p : YoungTower Rbar) :
    towerTransferOp h hRj1 hRj_eq φ₁ p ≤ towerTransferOp h hRj1 hRj_eq φ₂ p := by
  have hnn := towerTransferOp_nonneg h hRj1 hRj_eq
    (φ := fun q ↦ φ₂ q - φ₁ q) (fun q ↦ sub_nonneg.mpr (hle q)) p
  rw [towerTransferOp_sub h hRj1 hRj_eq hsum_θ₀ hA₂ hA₁ p] at hnn
  linarith

/-- Level-wise weighted `L^∞` estimate for `towerTransferOp` distinguishing `p.level = 0` and
`p.level ≥ 1`. -/
lemma abs_towerTransferOp_le (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) {θ₀ M₁ : ℝ}
    (hM₁_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₁)
    {φ : YoungTower Rbar → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ p, |φ p| ≤ A * Real.exp (θ₀ * (p.level : ℝ))) (p : YoungTower Rbar) :
    |towerTransferOp h hRj1 hRj_eq φ p| ≤
      (if p.level = 0 then A * M₁ else A * Real.exp (-θ₀)) * Real.exp (θ₀ * (p.level : ℝ)) := by
  by_cases hp : p.level = 0
  · rw [towerTransferOp_of_level_zero h hRj1 hRj_eq _ hp,
      ite_eq_left_iff.mpr fun hne ↦ False.elim (hne hp), hp, Nat.cast_zero,
      mul_zero, Real.exp_zero, mul_one]
    have hs := summable_branch_of_weightedBound h hRj1 hRj_eq (fun y ↦ (hM₁_bound y).1) hA
      p.baseProj
    calc |∑' j : J, h.normWeight j p.baseProj * φ (towerBranchTop h hRj1 hRj_eq j p.baseProj)|
        ≤ ∑' j : J, |h.normWeight j p.baseProj * φ (towerBranchTop h hRj1 hRj_eq j p.baseProj)| :=
          abs_tsum_le_tsum_abs hs
      _ ≤ ∑' j : J, A * (h.normWeight j p.baseProj * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) :=
          hs.abs.tsum_le_tsum (fun j ↦ by
            rw [abs_mul, abs_of_pos (h.normWeight_pos j _)]
            have hj_le : |φ (towerBranchTop h hRj1 hRj_eq j p.baseProj)| ≤
                A * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ)) :=
              hA (towerBranchTop h hRj1 hRj_eq j p.baseProj)
            have := mul_le_mul_of_nonneg_left hj_le (h.normWeight_pos j p.baseProj).le
            linarith) ((hM₁_bound p.baseProj).1.mul_left A)
      _ = A * ∑' j : J, h.normWeight j p.baseProj * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ)) :=
          tsum_mul_left
      _ ≤ A * M₁ := mul_le_mul_of_nonneg_left (hM₁_bound p.baseProj).2 hA0
  · rw [towerTransferOp_of_level_pos h hRj1 hRj_eq _ hp,
      ite_eq_right_iff.mpr fun h0 ↦ False.elim (hp h0)]
    have hp1 : 1 ≤ p.level := Nat.pos_of_ne_zero hp
    calc |φ ⟨p.baseProj, p.level - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.level_lt⟩|
        ≤ A * Real.exp (θ₀ * ((p.level - 1 : ℕ) : ℝ)) := hA _
      _ = (A * Real.exp (-θ₀)) * Real.exp (θ₀ * (p.level : ℝ)) := by
          rw [Nat.cast_sub hp1, Nat.cast_one, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- One-step Lyapunov drift inequality for `V(p) = exp(θ₀ * p.level)` under `towerTransferOp`. -/
theorem towerTransferOp_exp_le (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) {θ₀ M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₁_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₁)
    (p : YoungTower Rbar) :
    towerTransferOp h hRj1 hRj_eq (fun q ↦ Real.exp (θ₀ * (q.level : ℝ))) p ≤
      Real.exp (-θ₀) * Real.exp (θ₀ * (p.level : ℝ)) + M₁ := by
  have hle := abs_towerTransferOp_le h hRj1 hRj_eq hM₁_bound zero_le_one
    (fun q ↦ by rw [abs_of_pos (Real.exp_pos _), one_mul]) p
  have h1 := (le_abs_self _).trans hle
  split_ifs at h1 with hp
  · rw [hp, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul, mul_one] at h1
    have hpos : 0 ≤ Real.exp (-θ₀) * Real.exp (θ₀ * (p.level : ℝ)) := by positivity
    linarith
  · rw [one_mul] at h1
    linarith

/-- One-step weighted level-wise Lipschitz stability estimate for `towerTransferOp`. -/
lemma abs_towerTransferOp_sub_le (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) {θ₀ M₁ : ℝ} (hM₁ : 1 ≤ M₁)
    (hM₁_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₁)
    {φ : YoungTower Rbar → ℝ} {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ p, |φ p| ≤ A * Real.exp (θ₀ * (p.level : ℝ)))
    (hB : ∀ p q, p.level = q.level →
      |φ p - φ q| ≤ B * Real.exp (θ₀ * (p.level : ℝ)) * dist p.baseProj q.baseProj)
    {p q : YoungTower Rbar} (hpq : p.level = q.level) :
    |towerTransferOp h hRj1 hRj_eq φ p - towerTransferOp h hRj1 hRj_eq φ q| ≤
      (max (Real.exp (-θ₀)) (β₁ * M₁) * B + h.normWeightLip * M₁ * A) *
        Real.exp (θ₀ * (p.level : ℝ)) * dist p.baseProj q.baseProj := by
  by_cases hp : p.level = 0
  · have hq : q.level = 0 := hpq.symm.trans hp
    rw [towerTransferOp_of_level_zero h hRj1 hRj_eq _ hp,
      towerTransferOp_of_level_zero h hRj1 hRj_eq _ hq, hp, Nat.cast_zero, mul_zero,
      Real.exp_zero, mul_one]
    set x := p.baseProj; set y := q.baseProj
    have hsx := summable_branch_of_weightedBound h hRj1 hRj_eq (fun u ↦ (hM₁_bound u).1) hA x
    have hsy := summable_branch_of_weightedBound h hRj1 hRj_eq (fun u ↦ (hM₁_bound u).1) hA y
    rw [← hsx.tsum_sub hsy]
    have hterm : ∀ j : J,
        |h.normWeight j x * φ (towerBranchTop h hRj1 hRj_eq j x) -
          h.normWeight j y * φ (towerBranchTop h hRj1 hRj_eq j y)| ≤
        ((β₁ * B + h.normWeightLip * A) * dist x y) *
          (h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) := fun j ↦ by
      have hsplit : h.normWeight j x * φ (towerBranchTop h hRj1 hRj_eq j x) -
          h.normWeight j y * φ (towerBranchTop h hRj1 hRj_eq j y) =
          (h.normWeight j x - h.normWeight j y) * φ (towerBranchTop h hRj1 hRj_eq j x) +
            h.normWeight j y * (φ (towerBranchTop h hRj1 hRj_eq j x) -
              φ (towerBranchTop h hRj1 hRj_eq j y)) := by ring
      rw [hsplit]
      have h1 : |(h.normWeight j x - h.normWeight j y) *
          φ (towerBranchTop h hRj1 hRj_eq j x)| ≤
          (h.normWeightLip * A * dist x y) *
            (h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) := by
        rw [abs_mul]
        calc |h.normWeight j x - h.normWeight j y| * |φ (towerBranchTop h hRj1 hRj_eq j x)|
            ≤ (h.normWeightLip * h.normWeight j y * dist x y) *
                (A * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) :=
              mul_le_mul (h.abs_normWeight_sub_le j x y) (hA _) (abs_nonneg _)
                (mul_nonneg (mul_nonneg h.normWeightLip_nonneg (h.normWeight_pos j y).le)
                  dist_nonneg)
          _ = (h.normWeightLip * A * dist x y) *
                (h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) := by ring
      have h2 : |h.normWeight j y * (φ (towerBranchTop h hRj1 hRj_eq j x) -
          φ (towerBranchTop h hRj1 hRj_eq j y))| ≤
          (β₁ * B * dist x y) *
            (h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) := by
        rw [abs_mul, abs_of_pos (h.normWeight_pos j y)]
        have hlip_j :=
          hB (towerBranchTop h hRj1 hRj_eq j x) (towerBranchTop h hRj1 hRj_eq j y) rfl
        dsimp only [towerBranchTop, YoungTower.level_mk, YoungTower.baseProj_mk] at hlip_j
        rw [h.dist_inverseBranch j x y] at hlip_j
        calc h.normWeight j y * |φ (towerBranchTop h hRj1 hRj_eq j x) -
                φ (towerBranchTop h hRj1 hRj_eq j y)|
            ≤ h.normWeight j y *
                (B * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ)) * (β₁ * dist x y)) :=
              mul_le_mul_of_nonneg_left hlip_j (h.normWeight_pos j y).le
          _ = (β₁ * B * dist x y) *
                (h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) := by ring
      refine (abs_add_le _ _).trans ?_; linarith
    have hsdiff := (hsx.sub hsy).abs
    calc |∑' j : J, (h.normWeight j x * φ (towerBranchTop h hRj1 hRj_eq j x) -
            h.normWeight j y * φ (towerBranchTop h hRj1 hRj_eq j y))|
        ≤ ∑' j : J, |h.normWeight j x * φ (towerBranchTop h hRj1 hRj_eq j x) -
            h.normWeight j y * φ (towerBranchTop h hRj1 hRj_eq j y)| :=
          abs_tsum_le_tsum_abs (hsx.sub hsy)
      _ ≤ ∑' j : J, ((β₁ * B + h.normWeightLip * A) * dist x y) *
            (h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) :=
          hsdiff.tsum_le_tsum hterm ((hM₁_bound y).1.mul_left _)
      _ = ((β₁ * B + h.normWeightLip * A) * dist x y) *
            ∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ)) := tsum_mul_left
      _ ≤ ((β₁ * B + h.normWeightLip * A) * dist x y) * M₁ :=
          mul_le_mul_of_nonneg_left (hM₁_bound y).2
            (mul_nonneg (by have := h.beta_pos.le; have := h.normWeightLip_nonneg; positivity)
              dist_nonneg)
      _ ≤ (max (Real.exp (-θ₀)) (β₁ * M₁) * B + h.normWeightLip * M₁ * A) * dist x y := by
          have hmax : (β₁ * M₁) * B ≤ max (Real.exp (-θ₀)) (β₁ * M₁) * B :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hB0
          have hd0 : 0 ≤ dist x y := dist_nonneg
          nlinarith
  · have hq : q.level ≠ 0 := hpq ▸ hp
    rw [towerTransferOp_of_level_pos h hRj1 hRj_eq _ hp,
      towerTransferOp_of_level_pos h hRj1 hRj_eq _ hq]
    have hp1 : 1 ≤ p.level := Nat.pos_of_ne_zero hp
    calc |φ ⟨p.baseProj, p.level - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.level_lt⟩ -
            φ ⟨q.baseProj, q.level - 1, lt_of_le_of_lt (Nat.sub_le _ _) q.level_lt⟩|
        ≤ B * Real.exp (θ₀ * ((p.level - 1 : ℕ) : ℝ)) * dist p.baseProj q.baseProj :=
          hB _ _ (by simp [hpq])
      _ = (Real.exp (-θ₀) * B) * Real.exp (θ₀ * (p.level : ℝ)) * dist p.baseProj q.baseProj := by
          rw [Nat.cast_sub hp1, Nat.cast_one]
          have hexp : Real.exp (θ₀ * ((p.level : ℝ) - 1)) =
              Real.exp (-θ₀) * Real.exp (θ₀ * (p.level : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
      _ ≤ (max (Real.exp (-θ₀)) (β₁ * M₁) * B + h.normWeightLip * M₁ * A) *
            Real.exp (θ₀ * (p.level : ℝ)) * dist p.baseProj q.baseProj := by
          have hmax : Real.exp (-θ₀) ≤ max (Real.exp (-θ₀)) (β₁ * M₁) := le_max_left _ _
          have hnn : 0 ≤ h.normWeightLip * M₁ * A :=
            mul_nonneg (mul_nonneg h.normWeightLip_nonneg (by positivity)) hA0
          have hexp_pos : 0 ≤ Real.exp (θ₀ * (p.level : ℝ)) * dist p.baseProj q.baseProj :=
            mul_nonneg (Real.exp_pos _).le dist_nonneg
          have hcoef : Real.exp (-θ₀) * B ≤
              max (Real.exp (-θ₀)) (β₁ * M₁) * B + h.normWeightLip * M₁ * A := by nlinarith
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcoef hexp_pos

/-- Preservation of `HasWeightedBounds` under a single application of `towerTransferOp`. -/
lemma hasWeightedBounds_step (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) {θ₀ M₁ : ℝ} (hθ₀ : 0 ≤ θ₀) (hM₁ : 1 ≤ M₁)
    (hM₁_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₁)
    {φ : YoungTower Rbar → ℝ} {A B : ℝ} (hφ : HasWeightedBounds θ₀ φ A B) :
    HasWeightedBounds θ₀ (towerTransferOp h hRj1 hRj_eq φ) (A * M₁)
      (max (Real.exp (-θ₀)) (β₁ * M₁) * B + h.normWeightLip * M₁ * A) := by
  refine ⟨mul_nonneg hφ.1 (by positivity),
    add_nonneg (mul_nonneg (le_trans (Real.exp_pos _).le (le_max_left _ _)) hφ.2.1)
      (mul_nonneg (mul_nonneg h.normWeightLip_nonneg (by positivity)) hφ.1),
    fun p ↦ (abs_towerTransferOp_le h hRj1 hRj_eq hM₁_bound hφ.1 hφ.2.2.1 p).trans ?_,
    fun p q hpq ↦ abs_towerTransferOp_sub_le h hRj1 hRj_eq hM₁ hM₁_bound hφ.1 hφ.2.1
      hφ.2.2.1 hφ.2.2.2 hpq⟩
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left ((Real.exp_le_one_iff.mpr (by linarith)).trans hM₁) hφ.1

private lemma lintegral_towerTransferOp_level_zero
    (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR : ∀ y, 1 ≤ Rbar y)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) {θ₀ : ℝ}
    (hsum_θ₀ : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))))
    {φ ψ : YoungTower Rbar → ℝ} (hφm : Measurable φ) (hψm : Measurable ψ)
    (hφ0 : ∀ p, 0 ≤ φ p) {A : ℝ} (hA : ∀ p, |φ p| ≤ A * Real.exp (θ₀ * (p.level : ℝ))) :
    ∫⁻ y in { y : Q | 0 < Rbar y },
      (if h0 : 0 < Rbar y then
        ENNReal.ofReal (towerTransferOp h hRj1 hRj_eq φ ⟨y, 0, h0⟩ * ψ ⟨y, 0, h0⟩)
      else 0) ∂νbar =
      ∑' k : ℕ, ∫⁻ x in { x : Q | Rbar x = k + 1 },
        (if hk : k < Rbar x then
          ENNReal.ofReal (φ ⟨x, k, hk⟩ * ψ (YoungTower.map fbar hR ⟨x, k, hk⟩))
        else 0) ∂νbar := by
  let Fbar := YoungTower.map fbar hR
  have hFm : Measurable Fbar := YoungTower.measurable_map h.measurable_f hRm hR
  have huniv : { y : Q | 0 < Rbar y } = Set.univ :=
    Set.ext fun y ↦ by simp [Nat.lt_of_lt_of_le zero_lt_one (hR y)]
  rw [huniv, Measure.restrict_univ]
  have hpt : ∀ y : Q,
      (if h0 : 0 < Rbar y then
        ENNReal.ofReal (towerTransferOp h hRj1 hRj_eq φ ⟨y, 0, h0⟩ * ψ ⟨y, 0, h0⟩)
      else 0) =
      ∑' j : J, ENNReal.ofReal (h.normWeight j y) *
        (ENNReal.ofReal (φ (towerBranchTop h hRj1 hRj_eq j y)) *
          ENNReal.ofReal (ψ (YoungTower.baseIncl hR y))) := fun y ↦ by
    have hy0 : 0 < Rbar y := hR y
    simp only [hy0, ↓reduceDIte]
    rw [towerTransferOp_of_level_zero h hRj1 hRj_eq _ rfl]
    dsimp only [YoungTower.baseProj_mk]
    have hs := summable_branch_of_weightedBound h hRj1 hRj_eq hsum_θ₀ hA y
    rw [ENNReal.ofReal_mul (tsum_nonneg fun j ↦ mul_nonneg (h.normWeight_pos j y).le (hφ0 _)),
      ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (h.normWeight_pos j y).le (hφ0 _)) hs,
      ← ENNReal.tsum_mul_right]
    exact tsum_congr fun j ↦ by
      rw [ENNReal.ofReal_mul (h.normWeight_pos j y).le, mul_assoc]; rfl
  simp_rw [hpt]
  have hbr_meas : ∀ j : J, Measurable (fun y : Q ↦
      ENNReal.ofReal (φ (towerBranchTop h hRj1 hRj_eq j y)) *
        ENNReal.ofReal (ψ (YoungTower.baseIncl hR y))) := fun j ↦ by
    have htop_m : Measurable (towerBranchTop h hRj1 hRj_eq j) :=
      YoungTower.measurable_mk (h.measurable_inverseBranch j) measurable_const _
    exact (ENNReal.measurable_ofReal.comp (hφm.comp htop_m)).mul
      (ENNReal.measurable_ofReal.comp (hψm.comp (YoungTower.measurable_baseIncl hR)))
  rw [lintegral_tsum (f := fun j y ↦ ENNReal.ofReal (h.normWeight j y) *
      (ENNReal.ofReal (φ (towerBranchTop h hRj1 hRj_eq j y)) *
        ENNReal.ofReal (ψ (YoungTower.baseIncl hR y))))
    fun j ↦ ((ENNReal.measurable_ofReal.comp (h.measurable_normWeight j)).mul
      (hbr_meas j)).aemeasurable]
  let H : Q → ℝ≥0∞ := fun x ↦ if hk : Rbar x - 1 < Rbar x then
    ENNReal.ofReal (φ ⟨x, Rbar x - 1, hk⟩ * ψ (Fbar ⟨x, Rbar x - 1, hk⟩)) else 0
  have hHm : Measurable H := by
    have htop_x : Measurable (fun x : Q ↦
        (⟨x, Rbar x - 1, Nat.sub_lt (hR x) zero_lt_one⟩ : YoungTower Rbar)) :=
      YoungTower.measurable_mk measurable_id (hRm.sub measurable_const) _
    have hH_eq : H = fun x ↦ ENNReal.ofReal
        (φ ⟨x, Rbar x - 1, Nat.sub_lt (hR x) zero_lt_one⟩ *
          ψ (Fbar ⟨x, Rbar x - 1, Nat.sub_lt (hR x) zero_lt_one⟩)) :=
      funext fun x ↦ by simp only [H, Nat.sub_lt (hR x) zero_lt_one, ↓reduceDIte]
    rw [hH_eq]
    exact ENNReal.measurable_ofReal.comp ((hφm.comp htop_x).mul ((hψm.comp hFm).comp htop_x))
  have hj_eq : ∀ j : J,
      ∫⁻ y, ENNReal.ofReal (h.normWeight j y) *
        (ENNReal.ofReal (φ (towerBranchTop h hRj1 hRj_eq j y)) *
          ENNReal.ofReal (ψ (YoungTower.baseIncl hR y))) ∂νbar =
      ∫⁻ x in P j, H x ∂νbar := fun j ↦ by
    have hcov := h.setLIntegral_comp_inverseBranch_inv j MeasurableSet.univ hHm
    simp only [Set.preimage_univ, Set.inter_univ, Measure.restrict_univ] at hcov
    rw [hcov]
    refine lintegral_congr fun y ↦ ?_
    congr 1
    have hR_br : Rbar (h.inverseBranch j y) = Rj j := hRj_eq j _ (h.inverseBranch_mem j y)
    have hk_lt : Rbar (h.inverseBranch j y) - 1 < Rbar (h.inverseBranch j y) :=
      Nat.sub_lt (hR _) zero_lt_one
    dsimp only [H]
    simp only [hk_lt, ↓reduceDIte]
    have hpt_eq : (⟨h.inverseBranch j y, Rbar (h.inverseBranch j y) - 1, hk_lt⟩ :
        YoungTower Rbar) = towerBranchTop h hRj1 hRj_eq j y := by
      ext <;> simp [hR_br]
    have hF_eq : Fbar (towerBranchTop h hRj1 hRj_eq j y) = YoungTower.baseIncl hR y := by
      dsimp only [Fbar]
      rw [YoungTower.map_of_not_lt fbar hR
        (p := towerBranchTop h hRj1 hRj_eq j y) (by simp; have := hRj1 j; omega)]
      simp [h.apply_inverseBranch]
    rw [hpt_eq, hF_eq, ENNReal.ofReal_mul (hφ0 _)]
  simp_rw [hj_eq]
  rw [← lintegral_iUnion h.measurableSet_piece h.pairwise_disjoint, h.iUnion_piece,
    Measure.restrict_univ]
  have hcov_k : (⋃ k : ℕ, { x : Q | Rbar x = k + 1 }) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨Rbar x - 1, (Nat.sub_add_cancel (hR x)).symm⟩
  have hdisj_k : Pairwise (Disjoint on fun k : ℕ ↦ { x : Q | Rbar x = k + 1 }) :=
    fun a b hab ↦ Set.disjoint_left.mpr fun x ha hb ↦ hab (by
      change Rbar x = a + 1 at ha; change Rbar x = b + 1 at hb; omega)
  have hmk : ∀ k : ℕ, MeasurableSet { x : Q | Rbar x = k + 1 } :=
    fun k ↦ measurableSet_eq_fun hRm measurable_const
  have hu_H : ∫⁻ a, H a ∂νbar = ∑' k : ℕ, ∫⁻ x in { x : Q | Rbar x = k + 1 }, H x ∂νbar := by
    calc ∫⁻ a, H a ∂νbar
        = ∫⁻ a in (⋃ k : ℕ, { x : Q | Rbar x = k + 1 }), H a ∂νbar := by
          rw [hcov_k, Measure.restrict_univ]
      _ = ∑' k : ℕ, ∫⁻ x in { x : Q | Rbar x = k + 1 }, H x ∂νbar :=
          lintegral_iUnion hmk hdisj_k H
  rw [hu_H]
  refine tsum_congr fun k ↦ setLIntegral_congr_fun (hmk k) fun x hx ↦ ?_
  change Rbar x = k + 1 at hx
  have hsub : Rbar x - 1 = k := by omega
  have hk : k < Rbar x := by omega
  have hk' : Rbar x - 1 < Rbar x := Nat.sub_lt (hR x) zero_lt_one
  have hpt_x : (⟨x, Rbar x - 1, hk'⟩ : YoungTower Rbar) = ⟨x, k, hk⟩ :=
    YoungTower.ext rfl hsub
  dsimp only [H, Fbar]
  simp only [hk', hk, ↓reduceDIte, hpt_x]

private lemma lintegral_towerTransferOp_mul_nonneg
    (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR : ∀ y, 1 ≤ Rbar y)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j) {θ₀ : ℝ}
    (hsum_θ₀ : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))))
    {φ ψ : YoungTower Rbar → ℝ} (hφm : Measurable φ) (hψm : Measurable ψ)
    (hφ0 : ∀ p, 0 ≤ φ p)
    {A : ℝ} (hA : ∀ p, |φ p| ≤ A * Real.exp (θ₀ * (p.level : ℝ)))
    (hPφm : Measurable (towerTransferOp h hRj1 hRj_eq φ)) :
    ∫⁻ p, ENNReal.ofReal (towerTransferOp h hRj1 hRj_eq φ p * ψ p)
        ∂(YoungTower.measure νbar Rbar) =
      ∫⁻ p, ENNReal.ofReal (φ p * ψ (YoungTower.map fbar hR p))
        ∂(YoungTower.measure νbar Rbar) := by
  let Fbar := YoungTower.map fbar hR
  have hFm : Measurable Fbar := YoungTower.measurable_map h.measurable_f hRm hR
  rw [YoungTower.measure_def, lintegral_smul_measure, lintegral_smul_measure]
  congr 1
  rw [lintegral_rawMeasure_eq νbar hRm
      (g := fun p ↦ ENNReal.ofReal (towerTransferOp h hRj1 hRj_eq φ p * ψ p))
      (ENNReal.measurable_ofReal.comp (hPφm.mul hψm)),
    lintegral_rawMeasure_eq νbar hRm
      (g := fun p ↦ ENNReal.ofReal (φ p * ψ (Fbar p)))
      (ENNReal.measurable_ofReal.comp (hφm.mul (hψm.comp hFm)))]
  rw [← Summable.sum_add_tsum_nat_add' (k := 1) CompleteLattice.summable]
  simp only [Finset.sum_range_one, Nat.add_comm _ 1]
  rw [lintegral_towerTransferOp_level_zero h hRm hR hRj1 hRj_eq hsum_θ₀ hφm hψm hφ0 hA,
    ← tsum_add]
  refine tsum_congr fun k ↦ ?_
  have h1 : ∫⁻ x in { x : Q | 1 + k < Rbar x },
      (if hk1 : 1 + k < Rbar x then
        ENNReal.ofReal (towerTransferOp h hRj1 hRj_eq φ ⟨x, 1 + k, hk1⟩ * ψ ⟨x, 1 + k, hk1⟩)
      else 0) ∂νbar =
      ∫⁻ x in { x : Q | k + 1 < Rbar x },
        (if hk : k < Rbar x then ENNReal.ofReal (φ ⟨x, k, hk⟩ * ψ (Fbar ⟨x, k, hk⟩))
        else 0) ∂νbar := by
    rw [Nat.add_comm 1 k]
    refine setLIntegral_congr_fun (measurableSet_lt measurable_const hRm) fun x hx ↦ ?_
    change k + 1 < Rbar x at hx
    have hk : k < Rbar x := by omega
    simp only [hx, hk, ↓reduceDIte]
    rw [towerTransferOp_of_level_pos h hRj1 hRj_eq _ (by simp),
      show Fbar ⟨x, k, hk⟩ = ⟨x, k + 1, hx⟩ from
        YoungTower.map_of_lt fbar hR (p := ⟨x, k, hk⟩) hx]
    rfl
  rw [h1]
  have hdisj : Disjoint { x : Q | Rbar x = k + 1 } { x : Q | k + 1 < Rbar x } :=
    Set.disjoint_left.mpr fun x ha hb ↦ by
      change Rbar x = k + 1 at ha; change k + 1 < Rbar x at hb; omega
  have hunion : { x : Q | Rbar x = k + 1 } ∪ { x : Q | k + 1 < Rbar x } =
      { x : Q | k < Rbar x } := Set.ext fun x ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq]; omega
  rw [← lintegral_union (measurableSet_lt measurable_const hRm) hdisj, hunion]

private lemma integrable_mul_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hgm : Measurable g) {Bg : ℝ}
    (hg : ∀ x, |g x| ≤ Bg) : Integrable (fun x ↦ f x * g x) μ :=
  Integrable.mono' (hf.norm.mul_const |Bg|)
    (hf.aestronglyMeasurable.mul hgm.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hg x).trans (le_abs_self Bg)) (abs_nonneg _))

/-- Signed Bochner duality of `towerTransferOp` on `YoungTower Rbar`. -/
theorem integral_towerTransferOp_mul
    (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR : ∀ y, 1 ≤ Rbar y)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {θ₀ M₁ : ℝ} (hθ₀ : 0 ≤ θ₀) (hM₁ : 1 ≤ M₁)
    (hM₁_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₁)
    (hint_2θ₀ : Integrable (fun p : YoungTower Rbar ↦ Real.exp (2 * θ₀ * (p.level : ℝ)))
      (YoungTower.measure νbar Rbar))
    {φ ψ : YoungTower Rbar → ℝ} {A B Bψ : ℝ}
    (hφ : HasWeightedBounds θ₀ φ A B) (hψm : Measurable ψ) (hψb : ∀ p, |ψ p| ≤ Bψ) :
    ∫ p, towerTransferOp h hRj1 hRj_eq φ p * ψ p ∂(YoungTower.measure νbar Rbar) =
      ∫ p, φ p * ψ (YoungTower.map fbar hR p) ∂(YoungTower.measure νbar Rbar) := by
  let μΔ := YoungTower.measure νbar Rbar
  let Fbar := YoungTower.map fbar hR
  have hFm : Measurable Fbar := YoungTower.measurable_map h.measurable_f hRm hR
  have hsum_θ₀ : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) :=
    fun y ↦ (hM₁_bound y).1
  have hnonneg : ∀ {g u : YoungTower Rbar → ℝ},
      HasWeightedBounds θ₀ g A B → (∀ p, 0 ≤ g p) → Measurable u →
        (∀ p, 0 ≤ u p) → (∀ p, |u p| ≤ |Bψ|) →
        ∫ p, towerTransferOp h hRj1 hRj_eq g p * u p ∂μΔ = ∫ p, g p * u (Fbar p) ∂μΔ :=
      fun {g u} hg hg0 hum hu0 hub ↦ by
    have hPg := hasWeightedBounds_step h hRj1 hRj_eq hθ₀ hM₁ hM₁_bound hg
    have hint_lhs : Integrable (fun p ↦ towerTransferOp h hRj1 hRj_eq g p * u p) μΔ :=
      integrable_mul_bounded (hPg.integrable hRm hθ₀ hint_2θ₀) hum hub
    have hint_rhs : Integrable (fun p ↦ g p * u (Fbar p)) μΔ :=
      integrable_mul_bounded (hg.integrable hRm hθ₀ hint_2θ₀) (hum.comp hFm) fun p ↦ hub (Fbar p)
    have hnn_lhs : ∀ p, 0 ≤ towerTransferOp h hRj1 hRj_eq g p * u p :=
      fun p ↦ mul_nonneg (towerTransferOp_nonneg h hRj1 hRj_eq hg0 p) (hu0 p)
    have hnn_rhs : ∀ p, 0 ≤ g p * u (Fbar p) := fun p ↦ mul_nonneg (hg0 p) (hu0 (Fbar p))
    have hlin := lintegral_towerTransferOp_mul_nonneg h hRm hR hRj1 hRj_eq hsum_θ₀
      (hg.measurable hRm) hum hg0 hg.2.2.1 (hPg.measurable hRm)
    have hofr_lhs := ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ hnn_lhs)
    have hofr_rhs := ofReal_integral_eq_lintegral_ofReal hint_rhs (ae_of_all _ hnn_rhs)
    have heq_ofr : ENNReal.ofReal (∫ p, towerTransferOp h hRj1 hRj_eq g p * u p ∂μΔ) =
        ENNReal.ofReal (∫ p, g p * u (Fbar p) ∂μΔ) := hofr_lhs.trans (hlin.trans hofr_rhs.symm)
    have hto := congrArg ENNReal.toReal heq_ofr
    rwa [ENNReal.toReal_ofReal (integral_nonneg hnn_lhs),
      ENNReal.toReal_ofReal (integral_nonneg hnn_rhs)] at hto
  let ψp : YoungTower Rbar → ℝ := fun p ↦ max (ψ p) 0
  let ψm : YoungTower Rbar → ℝ := fun p ↦ max (-ψ p) 0
  have hψp_m : Measurable ψp := hψm.max measurable_const
  have hψm_m : Measurable ψm := hψm.neg.max measurable_const
  have hψp_b : ∀ p, |ψp p| ≤ |Bψ| := fun p ↦ by
    rcases le_total 0 (ψ p) with hp | hp
    · rw [ show ψp p = ψ p from max_eq_left hp]; exact (hψb p).trans (le_abs_self _)
    · rw [ show ψp p = 0 from max_eq_right hp, abs_zero]; exact abs_nonneg _
  have hψm_b : ∀ p, |ψm p| ≤ |Bψ| := fun p ↦ by
    rcases le_total 0 (-ψ p) with hp | hp
    · rw [show ψm p = -ψ p from max_eq_left hp, abs_neg]; exact (hψb p).trans (le_abs_self _)
    · rw [show ψm p = 0 from max_eq_right hp, abs_zero]; exact abs_nonneg _
  have hψ_split : ∀ p, ψ p = ψp p - ψm p := fun p ↦ by
    dsimp only [ψp, ψm]; rcases le_total 0 (ψ p) with hp | hp
    · rw [max_eq_left hp, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hp, max_eq_left (by linarith), zero_sub, neg_neg]
  have hg_signed : ∀ {g : YoungTower Rbar → ℝ},
      HasWeightedBounds θ₀ g A B → (∀ p, 0 ≤ g p) →
        ∫ p, towerTransferOp h hRj1 hRj_eq g p * ψ p ∂μΔ = ∫ p, g p * ψ (Fbar p) ∂μΔ :=
      fun {g} hg hg0 ↦ by
    have hPg := hasWeightedBounds_step h hRj1 hRj_eq hθ₀ hM₁ hM₁_bound hg
    have hlhs_eq : (fun p ↦ towerTransferOp h hRj1 hRj_eq g p * ψ p) =
        fun p ↦ towerTransferOp h hRj1 hRj_eq g p * ψp p -
          towerTransferOp h hRj1 hRj_eq g p * ψm p :=
      funext fun p ↦ by rw [hψ_split p, mul_sub]
    have hrhs_eq : (fun p ↦ g p * ψ (Fbar p)) =
        fun p ↦ g p * ψp (Fbar p) - g p * ψm (Fbar p) :=
      funext fun p ↦ by rw [hψ_split (Fbar p), mul_sub]
    rw [hlhs_eq, hrhs_eq,
      integral_sub (integrable_mul_bounded (hPg.integrable hRm hθ₀ hint_2θ₀) hψp_m hψp_b)
        (integrable_mul_bounded (hPg.integrable hRm hθ₀ hint_2θ₀) hψm_m hψm_b),
      integral_sub
        (integrable_mul_bounded (hg.integrable hRm hθ₀ hint_2θ₀)
          (show Measurable (fun p ↦ ψp (Fbar p)) from hψp_m.comp hFm) fun p ↦ hψp_b (Fbar p))
        (integrable_mul_bounded (hg.integrable hRm hθ₀ hint_2θ₀)
          (show Measurable (fun p ↦ ψm (Fbar p)) from hψm_m.comp hFm) fun p ↦ hψm_b (Fbar p)),
      hnonneg hg hg0 hψp_m (fun _ ↦ le_max_right _ _) hψp_b,
      hnonneg hg hg0 hψm_m (fun _ ↦ le_max_right _ _) hψm_b]
  let φp : YoungTower Rbar → ℝ := fun p ↦ max (φ p) 0
  let φm : YoungTower Rbar → ℝ := fun p ↦ max (-φ p) 0
  have hφp : HasWeightedBounds θ₀ φp A B := hφ.max_zero
  have hφm : HasWeightedBounds θ₀ φm A B := hφ.neg.max_zero
  have hφ_eq : φ = fun p ↦ φp p - φm p := funext fun p ↦ by
    dsimp only [φp, φm]; rcases le_total 0 (φ p) with hp | hp
    · rw [max_eq_left hp, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hp, max_eq_left (by linarith), zero_sub, neg_neg]
  have hP_sub : (fun p ↦ towerTransferOp h hRj1 hRj_eq φ p * ψ p) =
      fun p ↦ towerTransferOp h hRj1 hRj_eq φp p * ψ p -
        towerTransferOp h hRj1 hRj_eq φm p * ψ p :=
    funext fun p ↦ by
      rw [hφ_eq, towerTransferOp_sub h hRj1 hRj_eq hsum_θ₀ hφp.2.2.1 hφm.2.2.1 p, sub_mul]
  have hrhs_sub : (fun p ↦ φ p * ψ (Fbar p)) =
      fun p ↦ φp p * ψ (Fbar p) - φm p * ψ (Fbar p) :=
    funext fun p ↦ by rw [hφ_eq]; dsimp only; ring
  have hPφp := hasWeightedBounds_step h hRj1 hRj_eq hθ₀ hM₁ hM₁_bound hφp
  have hPφm := hasWeightedBounds_step h hRj1 hRj_eq hθ₀ hM₁ hM₁_bound hφm
  rw [hP_sub, hrhs_sub,
    integral_sub (integrable_mul_bounded (hPφp.integrable hRm hθ₀ hint_2θ₀) hψm hψb)
      (integrable_mul_bounded (hPφm.integrable hRm hθ₀ hint_2θ₀) hψm hψb),
    integral_sub
      (integrable_mul_bounded (hφp.integrable hRm hθ₀ hint_2θ₀)
        (show Measurable (fun p ↦ ψ (Fbar p)) from hψm.comp hFm) fun p ↦ hψb (Fbar p))
      (integrable_mul_bounded (hφm.integrable hRm hθ₀ hint_2θ₀)
        (show Measurable (fun p ↦ ψ (Fbar p)) from hψm.comp hFm) fun p ↦ hψb (Fbar p)),
    hg_signed hφp (fun _ ↦ le_max_right _ _),
    hg_signed hφm (fun _ ↦ le_max_right _ _)]

/-- One-step `L¹`-contractivity of `towerTransferOp` with respect to `YoungTower.measure`. -/
theorem integral_abs_towerTransferOp_le
    (h : _root_.Dynamics.IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR : ∀ y, 1 ≤ Rbar y)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {θ₀ M₁ : ℝ} (hθ₀ : 0 ≤ θ₀) (hM₁ : 1 ≤ M₁)
    (hM₁_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₁)
    (hint_2θ₀ : Integrable (fun p : YoungTower Rbar ↦ Real.exp (2 * θ₀ * (p.level : ℝ)))
      (YoungTower.measure νbar Rbar))
    {φ : YoungTower Rbar → ℝ} {A B : ℝ} (hφ : HasWeightedBounds θ₀ φ A B) :
    ∫ p, |towerTransferOp h hRj1 hRj_eq φ p| ∂(YoungTower.measure νbar Rbar) ≤
      ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar) := by
  have hsum_θ₀ : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) :=
    fun y ↦ (hM₁_bound y).1
  have hpt : ∀ p : YoungTower Rbar,
      |towerTransferOp h hRj1 hRj_eq φ p| ≤
        towerTransferOp h hRj1 hRj_eq (fun q ↦ |φ q|) p := fun p ↦ by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hmono := towerTransferOp_mono h hRj1 hRj_eq hsum_θ₀
        hφ.neg.2.2.1 hφ.abs.2.2.1 (fun q ↦ neg_le_abs (φ q)) p
      have hcm := towerTransferOp_const_mul h hRj1 hRj_eq (-1) φ p
      simp only [neg_one_mul] at hcm
      linarith
    · exact towerTransferOp_mono h hRj1 hRj_eq hsum_θ₀
        hφ.2.2.1 hφ.abs.2.2.1 (fun q ↦ le_abs_self (φ q)) p
  have hPφ := hasWeightedBounds_step h hRj1 hRj_eq hθ₀ hM₁ hM₁_bound hφ
  have hPabs := hasWeightedBounds_step h hRj1 hRj_eq hθ₀ hM₁ hM₁_bound hφ.abs
  calc ∫ p, |towerTransferOp h hRj1 hRj_eq φ p| ∂(YoungTower.measure νbar Rbar)
      ≤ ∫ p, towerTransferOp h hRj1 hRj_eq (fun q ↦ |φ q|) p ∂(YoungTower.measure νbar Rbar) :=
        integral_mono (hPφ.abs.integrable hRm hθ₀ hint_2θ₀)
          (hPabs.integrable hRm hθ₀ hint_2θ₀) hpt
    _ = ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar) := by
        simpa using integral_towerTransferOp_mul h hRm hR hRj1 hRj_eq hθ₀ hM₁ hM₁_bound
          hint_2θ₀ hφ.abs (ψ := fun _ ↦ (1 : ℝ)) measurable_const
          (Bψ := 1) (fun _ ↦ by norm_num)

end IsFullBranchGibbsMarkov

end TowerTransferOperator

end PaperLib.Dynamics

end

