module

public import PaperLib.NumberTheory.ContinuedFractions.BoundedPartialQuotients.TwoStepCifs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Subadditive

/-!
# Bowen Pressure Equation and Prefix-Free Cutset Bounds for Bounded Continuants

This module establishes the thermodynamic pressure `bpqPressure A t` (`P_A(t)`) of the bounded
partial quotient continuant partition function `bpqPartitionSum A n t` (`Z_n(t)`), identifies
`boundedCFDim A` (`δ_A = dimH F_A^∞`) as the unique root of Bowen's pressure equation
`P_A(δ_A) = 0`, and derives uniform two-sided bounds for arbitrary prefix-free and finite complete
cutsets of admissible words:

- `admissibleWordsOfLength A n`, `bpqPartitionSum A n t`, `bpqPressure A t`, Fekete convergence
  `tendsto_bpqPressure`, and uniform bounds `e^{n P_A(t)} ≤ Z_n(t) ≤ 2^{2t} e^{n P_A(t)}`.
- Lipschitz continuity and strict monotonicity (`bpqPressure_lipschitz_bounds`), boundary signs
  `P_A(0) = log A > 0` and `P_A(1) ≤ log (A / (A + 1)) < 0`.
- Bowen's dimension equation `P_A(δ_A) = 0` (`bpqPressure_boundedCFDim`) with `0 < δ_A < 1` and
  critical partition bounds `1 ≤ Z_n(δ_A) ≤ 2^{2 δ_A}`.
- Uniform cutset bounds `sum_wordDen_rpow_le_of_prefixFree` and `le_sum_wordDen_rpow_of_complete`.

## Main declarations

- `PaperLib.GenContFract.admissibleWordsOfLength`, `PaperLib.GenContFract.bpqPartitionSum`,
  `PaperLib.GenContFract.bpqPressure`, `PaperLib.GenContFract.tendsto_bpqPressure`,
  `PaperLib.GenContFract.bpqPartitionSum_fekete_bounds`,
  `PaperLib.GenContFract.bpqPressure_lipschitz_bounds`, `PaperLib.GenContFract.bpqPressure_zero`,
  `PaperLib.GenContFract.bpqPressure_one_le`, `PaperLib.GenContFract.boundedCFDim_pos`,
  `PaperLib.GenContFract.boundedCFDim_lt_one`, `PaperLib.GenContFract.bpqPressure_boundedCFDim`,
  `PaperLib.GenContFract.one_le_bpqPartitionSum_dim`,
  `PaperLib.GenContFract.bpqPartitionSum_dim_le`, `PaperLib.GenContFract.IsPrefixFreeWords`,
  `PaperLib.GenContFract.IsCompleteWords`,
  `PaperLib.GenContFract.sum_wordDen_rpow_le_of_prefixFree`,
  `PaperLib.GenContFract.le_sum_wordDen_rpow_of_complete`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.GenContFract

open _root_.GenContFract

private lemma twoStep_finite (A : ℕ) : Finite (TwoStepDigit A) := by
  let f : TwoStepDigit A → Fin (A + 1) × Fin (A + 1) :=
    fun i ↦ (⟨i.fst, Nat.lt_succ_of_le i.fst_le⟩, ⟨i.snd, Nat.lt_succ_of_le i.snd_le⟩)
  exact Finite.of_injective f fun i j h ↦ by
    apply TwoStepDigit.ext
    · exact congrArg (fun p ↦ p.1.val) h
    · exact congrArg (fun p ↦ p.2.val) h

/-! ### Bowen Pressure Equation and Prefix-Free Cutset Bounds -/

section PressureAndCutsets

/-- The finite set `𝒲_A^n` of all `A`-admissible digit words of length `n`. -/
def admissibleWordsOfLength (A : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 =>
    (Finset.Icc 1 A).biUnion fun a ↦ (admissibleWordsOfLength A n).image (a :: ·)

/-- Definitional unfolding of `admissibleWordsOfLength`. -/
theorem admissibleWordsOfLength_def (A n : ℕ) :
    admissibleWordsOfLength A n =
      match n with
      | 0 => {[]}
      | k + 1 => (Finset.Icc 1 A).biUnion fun a ↦ (admissibleWordsOfLength A k).image (a :: ·) := by
  cases n with
  | zero => rfl
  | succ k => rfl

@[simp, grind =]
theorem mem_admissibleWordsOfLength_iff {A n : ℕ} {w : List ℕ} :
    w ∈ admissibleWordsOfLength A n ↔ IsAdmissibleWord A w ∧ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp only [admissibleWordsOfLength, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h ▸ isAdmissibleWord_nil A, h⟩, fun h ↦ h.2⟩
  | succ n ih =>
    simp only [admissibleWordsOfLength, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, ih]
    constructor
    · rintro ⟨a, ha, u, ⟨hu, hlen⟩, rfl⟩
      exact ⟨isAdmissibleWord_cons.mpr ⟨ha, hu⟩, by simp [hlen]⟩
    · rintro ⟨hw, hlen⟩
      cases w with
      | nil => simp at hlen
      | cons a u =>
        rw [isAdmissibleWord_cons] at hw
        exact ⟨a, hw.1, u, ⟨hw.2, by simpa using hlen⟩, rfl⟩

@[simp, grind =]
theorem card_admissibleWordsOfLength (A n : ℕ) :
    (admissibleWordsOfLength A n).card = A ^ n := by
  induction n with
  | zero => simp [admissibleWordsOfLength]
  | succ n ih =>
    rw [admissibleWordsOfLength, Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (List.cons_injective), ih, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, pow_succ']
    · intro a _ b _ hab
      change Disjoint ((admissibleWordsOfLength A n).image (a :: ·))
        ((admissibleWordsOfLength A n).image (b :: ·))
      rw [Finset.disjoint_left]
      rintro _ hu hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v, _, hv'⟩ := Finset.mem_image.mp hv
      exact hab (List.cons.inj hv').1.symm

/-- The `n`-step continuant partition function `Z_n(t) = ∑_{w ∈ 𝒲_A^n} q(w)^{-2t}`. -/
noncomputable def bpqPartitionSum (A n : ℕ) (t : ℝ) : ℝ :=
  ∑ w ∈ admissibleWordsOfLength A n, (wordDen w : ℝ) ^ (-2 * t)

/-- Definitional unfolding of `bpqPartitionSum`. -/
theorem bpqPartitionSum_def (A n : ℕ) (t : ℝ) :
    bpqPartitionSum A n t = ∑ w ∈ admissibleWordsOfLength A n, (wordDen w : ℝ) ^ (-2 * t) := by rfl

@[simp, grind =]
theorem bpqPartitionSum_zero_len (A : ℕ) (t : ℝ) : bpqPartitionSum A 0 t = 1 := by
  simp [bpqPartitionSum_def, admissibleWordsOfLength]

@[simp, grind =]
theorem bpqPartitionSum_at_zero (A n : ℕ) : bpqPartitionSum A n 0 = (A : ℝ) ^ n := by
  simp [bpqPartitionSum_def, card_admissibleWordsOfLength]

theorem bpqPartitionSum_pos {A : ℕ} (hA : 1 ≤ A) (n : ℕ) (t : ℝ) : 0 < bpqPartitionSum A n t := by
  rw [bpqPartitionSum_def]
  have hmem : List.replicate n 1 ∈ admissibleWordsOfLength A n := by
    rw [mem_admissibleWordsOfLength_iff, isAdmissibleWord_iff]
    exact ⟨fun a ha ↦ by
      rw [List.eq_of_mem_replicate ha]
      exact ⟨le_rfl, hA⟩,
      List.length_replicate⟩
  refine Finset.sum_pos' (fun w _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    ⟨List.replicate n 1, hmem, Real.rpow_pos_of_pos (Nat.cast_pos.mpr
      (wordDen_pos (mem_admissibleWordsOfLength_iff.mp hmem).1.one_le)) _⟩

private lemma admissibleWordsOfLength_add_sum {α : Type*} [AddCommMonoid α]
    (A m n : ℕ) (f : List ℕ → α) :
    ∑ w ∈ admissibleWordsOfLength A (m + n), f w =
      ∑ u ∈ admissibleWordsOfLength A m, ∑ v ∈ admissibleWordsOfLength A n, f (u ++ v) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun w _ ↦ (w.take m, w.drop m)) ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_admissibleWordsOfLength_iff] at hw
    rw [Finset.mem_product, mem_admissibleWordsOfLength_iff, mem_admissibleWordsOfLength_iff]
    exact ⟨⟨hw.1.take m, by simp [hw.2]⟩,
      ⟨isAdmissibleWord_iff.mpr fun a ha ↦
        (isAdmissibleWord_iff.mp hw.1) a (List.mem_of_mem_drop ha), by simp [hw.2]⟩⟩
  · intro w₁ _ w₂ _ h
    simp only [Prod.mk.injEq] at h
    rw [← List.take_append_drop m w₁, h.1, h.2, List.take_append_drop]
  · rintro ⟨u, v⟩ huv
    rw [Finset.mem_product, mem_admissibleWordsOfLength_iff, mem_admissibleWordsOfLength_iff] at huv
    refine ⟨u ++ v, mem_admissibleWordsOfLength_iff.mpr
      ⟨isAdmissibleWord_append.mpr ⟨huv.1.1, huv.2.1⟩, by simp [huv.1.2, huv.2.2]⟩, ?_⟩
    simp [huv.1.2]
  · intro w _
    simp

/-- Submultiplicativity and quasi-supermultiplicativity of `bpqPartitionSum` (`t ≥ 0`):
`2^{-2t} Z_m(t) Z_n(t) ≤ Z_{m+n}(t) ≤ Z_m(t) Z_n(t)`. -/
theorem bpqPartitionSum_add_bounds (A m n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (2 : ℝ) ^ (-2 * t) * (bpqPartitionSum A m t * bpqPartitionSum A n t) ≤
      bpqPartitionSum A (m + n) t ∧
    bpqPartitionSum A (m + n) t ≤ bpqPartitionSum A m t * bpqPartitionSum A n t := by
  simp only [bpqPartitionSum_def]
  rw [admissibleWordsOfLength_add_sum, Finset.sum_mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun u hu ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hu1 := (mem_admissibleWordsOfLength_iff.mp hu).1.one_le
    have hv1 := (mem_admissibleWordsOfLength_iff.mp hv).1.one_le
    have hqu : (0 : ℝ) < wordDen u := Nat.cast_pos.mpr (wordDen_pos hu1)
    have hqv : (0 : ℝ) < wordDen v := Nat.cast_pos.mpr (wordDen_pos hv1)
    have hle : (wordDen (u ++ v) : ℝ) ≤ 2 * ((wordDen u : ℝ) * (wordDen v : ℝ)) := by
      exact_mod_cast wordDen_append_le_two_mul hu1 hv1
    have hpow := Real.rpow_le_rpow_of_nonpos
      (Nat.cast_pos.mpr (wordDen_pos (isAdmissibleWord_append.mpr
        ⟨(mem_admissibleWordsOfLength_iff.mp hu).1,
         (mem_admissibleWordsOfLength_iff.mp hv).1⟩).one_le)) hle (by linarith : -2 * t ≤ 0)
    rwa [Real.mul_rpow (by norm_num) (mul_pos hqu hqv).le, Real.mul_rpow hqu.le hqv.le] at hpow
  · refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ ?_
    have hu1 := (mem_admissibleWordsOfLength_iff.mp hu).1.one_le
    have hv1 := (mem_admissibleWordsOfLength_iff.mp hv).1.one_le
    have hqu : (0 : ℝ) < wordDen u := Nat.cast_pos.mpr (wordDen_pos hu1)
    have hqv : (0 : ℝ) < wordDen v := Nat.cast_pos.mpr (wordDen_pos hv1)
    have hge : (wordDen u : ℝ) * (wordDen v : ℝ) ≤ wordDen (u ++ v) := by
      exact_mod_cast wordDen_mul_wordDen_le_append u v
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hqu hqv) hge (by linarith : -2 * t ≤ 0)
    rwa [Real.mul_rpow hqu.le hqv.le] at hpow

/-- Topological pressure `P_A(t) = ⨅ n : ℕ+, (log Z_n(t)) / n` for the continuant partition
function. -/
noncomputable def bpqPressure (A : ℕ) (t : ℝ) : ℝ :=
  ⨅ n : {n : ℕ // n ≠ 0}, Real.log (bpqPartitionSum A n.1 t) / (n.1 : ℝ)

/-- Definitional unfolding of `bpqPressure`. -/
theorem bpqPressure_def (A : ℕ) (t : ℝ) :
    bpqPressure A t =
      ⨅ n : {n : ℕ // n ≠ 0}, Real.log (bpqPartitionSum A n.1 t) / (n.1 : ℝ) := by rfl

private lemma subadditive_log_bpqPartitionSum {A : ℕ} (hA : 1 ≤ A) {t : ℝ} (ht : 0 ≤ t) :
    Subadditive (fun n : ℕ ↦ Real.log (bpqPartitionSum A n t)) := fun m n ↦ by
  rw [← Real.log_mul (bpqPartitionSum_pos hA m t).ne' (bpqPartitionSum_pos hA n t).ne']
  exact Real.log_le_log (bpqPartitionSum_pos hA (m + n) t) (bpqPartitionSum_add_bounds A m n ht).2

private lemma superadditive_log_bpqPartitionSum_sub {A : ℕ} (hA : 1 ≤ A) {t : ℝ} (ht : 0 ≤ t) :
    Subadditive (fun n : ℕ ↦ -(Real.log (bpqPartitionSum A n t) - 2 * t * Real.log 2)) :=
  fun m n ↦ by
    have hlow := (bpqPartitionSum_add_bounds A m n ht).1
    have hlog := Real.log_le_log
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (mul_pos (bpqPartitionSum_pos hA m t) (bpqPartitionSum_pos hA n t))) hlow
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
      (mul_pos (bpqPartitionSum_pos hA m t) (bpqPartitionSum_pos hA n t)).ne',
      Real.log_mul (bpqPartitionSum_pos hA m t).ne' (bpqPartitionSum_pos hA n t).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    linarith

private lemma bddBelow_log_bpqPartitionSum_div {A : ℕ} (hA : 1 ≤ A) {t : ℝ} (ht : 0 ≤ t) :
    BddBelow (range fun n : ℕ ↦ Real.log (bpqPartitionSum A n t) / (n : ℝ)) := by
  have hsuper := superadditive_log_bpqPartitionSum_sub hA ht
  let a : ℕ → ℝ := fun n ↦ Real.log (bpqPartitionSum A n t) - 2 * t * Real.log 2
  have ha_ge : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * a 1 ≤ a n := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : -a (k + 1 + 1) ≤ -a (k + 1) + -a 1 := hsuper (k + 1) 1
      have hih := ih (by omega)
      rw [show ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by
        push_cast
        ring]
      linarith
  refine ⟨min 0 (a 1), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have h1 := ha_ge n hn1
    have h2 : 0 ≤ 2 * t * Real.log 2 := mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
    exact (min_le_right _ _).trans ((le_div_iff₀ hnpos).mpr (by
      dsimp [a] at h1
      linarith))

private lemma bpqPressure_eq_subadditive_lim {A : ℕ} (hA : 1 ≤ A) {t : ℝ} (ht : 0 ≤ t) :
    bpqPressure A t = (subadditive_log_bpqPartitionSum hA ht).lim := by
  let f : ℕ → ℝ := fun n ↦ Real.log (bpqPartitionSum A n t) / (n : ℝ)
  have hbdd : BddBelow (range fun n : {n : ℕ // n ≠ 0} ↦ f n.1) :=
    (bddBelow_log_bpqPartitionSum_div hA ht).mono (Set.range_comp_subset_range Subtype.val f)
  have hbdd_lim : BddBelow (f '' Ici 1) :=
    (bddBelow_log_bpqPartitionSum_div hA ht).mono (Set.image_subset_range f _)
  have hne : (f '' Ici 1).Nonempty := ⟨f 1, 1, Set.mem_Ici.mpr le_rfl, rfl⟩
  have : Nonempty {n : ℕ // n ≠ 0} := ⟨⟨1, Nat.one_ne_zero⟩⟩
  rw [bpqPressure_def, Subadditive.lim]
  refine le_antisymm (le_csInf hne ?_) (le_ciInf fun n ↦ ?_)
  · rintro _ ⟨n, hn, rfl⟩
    exact ciInf_le hbdd ⟨n, Nat.pos_iff_ne_zero.mp hn⟩
  · exact csInf_le hbdd_lim ⟨n.1, Nat.one_le_iff_ne_zero.mpr n.2, rfl⟩

/-- Fekete convergence of `(log Z_n(t)) / n` to `bpqPressure A t` for `1 ≤ A` and `0 ≤ t`. -/
theorem tendsto_bpqPressure {A : ℕ} (hA : 1 ≤ A) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ Real.log (bpqPartitionSum A n t) / (n : ℝ))
      atTop (𝓝 (bpqPressure A t)) := by
  rw [bpqPressure_eq_subadditive_lim hA ht]
  exact (subadditive_log_bpqPartitionSum hA ht).tendsto_lim (bddBelow_log_bpqPartitionSum_div hA ht)

/-- Uniform Fekete bounds: `e^{n P_A(t)} ≤ Z_n(t) ≤ 2^{2t} e^{n P_A(t)}` for all `n : ℕ`. -/
theorem bpqPartitionSum_fekete_bounds {A : ℕ} (hA : 1 ≤ A) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Real.exp ((n : ℝ) * bpqPressure A t) ≤ bpqPartitionSum A n t ∧
      bpqPartitionSum A n t ≤ (2 : ℝ) ^ (2 * t) * Real.exp ((n : ℝ) * bpqPressure A t) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 0 ≤ 2 * t)]
  · have hsub := subadditive_log_bpqPartitionSum hA ht
    have hbdd := bddBelow_log_bpqPartitionSum_div hA ht
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hlow_log : (n : ℝ) * bpqPressure A t ≤ Real.log (bpqPartitionSum A n t) := by
      rw [bpqPressure_eq_subadditive_lim hA ht, mul_comm]
      exact (le_div_iff₀ hnpos).mp (hsub.lim_le_div hbdd hn)
    have hlow : Real.exp ((n : ℝ) * bpqPressure A t) ≤ bpqPartitionSum A n t := by
      simpa [Real.exp_log (bpqPartitionSum_pos hA n t)] using Real.exp_le_exp.mpr hlow_log
    have hsup := superadditive_log_bpqPartitionSum_sub hA ht
    have hsup_bdd : BddBelow (range fun k : ℕ ↦
        -(Real.log (bpqPartitionSum A k t) - 2 * t * Real.log 2) / (k : ℝ)) := by
      refine ⟨min 0 (-Real.log (bpqPartitionSum A 1 t)), ?_⟩
      rintro _ ⟨k, rfl⟩
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hle_k : Real.log (bpqPartitionSum A k t) ≤
            (k : ℝ) * Real.log (bpqPartitionSum A 1 t) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
          induction m with
          | zero => simp
          | succ m ih =>
            have hstep := hsub (m + 1) 1
            have hih := ih (by omega) (by omega) (Nat.cast_pos.mpr (by omega))
            rw [show ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by
              push_cast
              ring]
            linarith
        have h2 : 0 ≤ 2 * t * Real.log 2 := mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
        exact (min_le_right _ _).trans ((le_div_iff₀ hkpos).mpr (by linarith))
    have hlim_neg : hsup.lim = -bpqPressure A t := by
      have ht1 := hsup.tendsto_lim hsup_bdd
      have ht2 : Tendsto (fun k : ℕ ↦ -(Real.log (bpqPartitionSum A k t) / (k : ℝ)) +
          (2 * t * Real.log 2) / (k : ℝ)) atTop (𝓝 (-bpqPressure A t)) := by
        simpa using (tendsto_bpqPressure hA ht).neg.add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      exact tendsto_nhds_unique ht1 (ht2.congr fun k ↦ by ring)
    have hup_log : Real.log (bpqPartitionSum A n t) - 2 * t * Real.log 2 ≤
        (n : ℝ) * bpqPressure A t := by
      have h1 := hsup.lim_le_div hsup_bdd hn
      rw [hlim_neg, le_div_iff₀ hnpos] at h1
      linarith
    have hup : bpqPartitionSum A n t ≤
        (2 : ℝ) ^ (2 * t) * Real.exp ((n : ℝ) * bpqPressure A t) := by
      have h2eq : (2 : ℝ) ^ (2 * t) * Real.exp ((n : ℝ) * bpqPressure A t) =
          Real.exp (2 * t * Real.log 2 + (n : ℝ) * bpqPressure A t) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
        congr 1
        ring
      rw [h2eq, ← Real.exp_log (bpqPartitionSum_pos hA n t)]
      exact Real.exp_le_exp.mpr (by linarith)
    exact ⟨hlow, hup⟩

private lemma wordDen_bounds_admissible {A : ℕ} {w : List ℕ} (hw : IsAdmissibleWord A w) :
    (2 : ℝ) ^ (w.length / 2) ≤ (wordDen w : ℝ) ∧
      (wordDen w : ℝ) ≤ ((A : ℝ) + 1) ^ w.length := by
  constructor
  · rw [wordDen_def]
    exact_mod_cast two_pow_half_le_continuant hw.one_le
  · have hprod : wordDen w ≤ (w.map (· + 1)).prod := by
      rw [wordDen_def]
      exact continuant_le_prod_add_one (fun _ _ ↦ Nat.zero_le _)
    have hle_pow : ∀ {u : List ℕ}, IsAdmissibleWord A u →
        (u.map (· + 1)).prod ≤ (A + 1) ^ u.length := by
      intro u hu
      induction u with
      | nil => simp
      | cons a r ih =>
        rw [isAdmissibleWord_cons] at hu
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        exact Nat.mul_le_mul (Nat.add_le_add_right hu.1.2 1) (ih hu.2)
    exact_mod_cast hprod.trans (hle_pow hw)

/-- Two-sided Lipschitz / strict-monotonicity bounds on `bpqPressure A` for `0 ≤ t₁ ≤ t₂`. -/
theorem bpqPressure_lipschitz_bounds {A : ℕ} (hA : 1 ≤ A) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    -2 * (t₂ - t₁) * Real.log ((A : ℝ) + 1) ≤ bpqPressure A t₂ - bpqPressure A t₁ ∧
      bpqPressure A t₂ - bpqPressure A t₁ ≤ -(t₂ - t₁) * Real.log 2 := by
  have hA1 : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have htdiff : Tendsto (fun n : ℕ ↦
      Real.log (bpqPartitionSum A n t₂) / (n : ℝ) - Real.log (bpqPartitionSum A n t₁) / (n : ℝ))
      atTop (𝓝 (bpqPressure A t₂ - bpqPressure A t₁)) :=
    (tendsto_bpqPressure hA (ht₁.trans ht)).sub (tendsto_bpqPressure hA ht₁)
  constructor
  · refine ge_of_tendsto htdiff ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : ((A : ℝ) + 1) ^ (-2 * (n : ℝ) * (t₂ - t₁)) * bpqPartitionSum A n t₁ ≤
        bpqPartitionSum A n t₂ := by
      rw [bpqPartitionSum_def, bpqPartitionSum_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      obtain ⟨hw_adm, hw_len⟩ := mem_admissibleWordsOfLength_iff.mp hw
      have hq : (0 : ℝ) < wordDen w := Nat.cast_pos.mpr (wordDen_pos hw_adm.one_le)
      have hqup := (wordDen_bounds_admissible hw_adm).2
      rw [hw_len] at hqup
      have h1 : ((A : ℝ) + 1) ^ (-2 * (n : ℝ) * (t₂ - t₁)) ≤
          (wordDen w : ℝ) ^ (-2 * (t₂ - t₁)) := by
        have := Real.rpow_le_rpow_of_nonpos hq hqup (show -2 * (t₂ - t₁) ≤ 0 by linarith)
        rwa [← Real.rpow_natCast ((A : ℝ) + 1) n, ← Real.rpow_mul hA1.le,
          show (n : ℝ) * (-2 * (t₂ - t₁)) = -2 * (n : ℝ) * (t₂ - t₁) by ring] at this
      calc ((A : ℝ) + 1) ^ (-2 * (n : ℝ) * (t₂ - t₁)) * (wordDen w : ℝ) ^ (-2 * t₁)
          ≤ (wordDen w : ℝ) ^ (-2 * (t₂ - t₁)) * (wordDen w : ℝ) ^ (-2 * t₁) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hq.le _)
        _ = (wordDen w : ℝ) ^ (-2 * t₂) := by
            rw [← Real.rpow_add hq]
            congr 1
            ring
    have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hA1 _)
      (bpqPartitionSum_pos hA n t₁)) hsum
    rw [Real.log_mul (Real.rpow_pos_of_pos hA1 _).ne' (bpqPartitionSum_pos hA n t₁).ne',
      Real.log_rpow hA1] at hlog
    rw [← sub_div, le_div_iff₀ hnpos]
    linarith
  · have hfloor_lo : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hfloor : Tendsto (fun n : ℕ ↦ 2 * ((n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hfloor_lo tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [le_div_iff₀ hnpos]
        have hmod : n ≤ 2 * (n / 2) + 1 := by omega
        have hmodR : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hmod
        have hsub : (1 - 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) - 1 := by field_simp [hnpos.ne']
        linarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [div_le_one hnpos]
        exact_mod_cast Nat.mul_div_le n 2
    have hratio : Tendsto (fun n : ℕ ↦
        -2 * ((n / 2 : ℕ) : ℝ) / (n : ℝ) * (t₂ - t₁) * Real.log 2)
        atTop (𝓝 (-(t₂ - t₁) * Real.log 2)) := by
      have h := ((hfloor.neg.mul_const (t₂ - t₁)).mul_const (Real.log 2))
      rw [neg_one_mul] at h
      exact h.congr fun n ↦ by ring
    refine le_of_tendsto_of_tendsto htdiff hratio ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : bpqPartitionSum A n t₂ ≤
        (2 : ℝ) ^ (-2 * ((n / 2 : ℕ) : ℝ) * (t₂ - t₁)) * bpqPartitionSum A n t₁ := by
      rw [bpqPartitionSum_def, bpqPartitionSum_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      obtain ⟨hw_adm, hw_len⟩ := mem_admissibleWordsOfLength_iff.mp hw
      have hq : (0 : ℝ) < wordDen w := Nat.cast_pos.mpr (wordDen_pos hw_adm.one_le)
      have hqlo := (wordDen_bounds_admissible hw_adm).1
      rw [hw_len] at hqlo
      have h1 : (wordDen w : ℝ) ^ (-2 * (t₂ - t₁)) ≤
          (2 : ℝ) ^ (-2 * ((n / 2 : ℕ) : ℝ) * (t₂ - t₁)) := by
        have := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n / 2)) hqlo
          (show -2 * (t₂ - t₁) ≤ 0 by linarith)
        rwa [← Real.rpow_natCast (2 : ℝ) (n / 2), ← Real.rpow_mul (by norm_num),
          show ((n / 2 : ℕ) : ℝ) * (-2 * (t₂ - t₁)) =
            -2 * ((n / 2 : ℕ) : ℝ) * (t₂ - t₁) by ring] at this
      calc (wordDen w : ℝ) ^ (-2 * t₂)
          = (wordDen w : ℝ) ^ (-2 * (t₂ - t₁)) * (wordDen w : ℝ) ^ (-2 * t₁) := by
            rw [← Real.rpow_add hq]
            congr 1
            ring
        _ ≤ (2 : ℝ) ^ (-2 * ((n / 2 : ℕ) : ℝ) * (t₂ - t₁)) * (wordDen w : ℝ) ^ (-2 * t₁) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hq.le _)
    have hlog := Real.log_le_log (bpqPartitionSum_pos hA n t₂) hsum
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (bpqPartitionSum_pos hA n t₁).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    rw [← sub_div, div_le_iff₀ hnpos]
    have hmul : -2 * ((n / 2 : ℕ) : ℝ) / (n : ℝ) * (t₂ - t₁) * Real.log 2 * (n : ℝ) =
        -2 * ((n / 2 : ℕ) : ℝ) * (t₂ - t₁) * Real.log 2 := by field_simp [hnpos.ne']
    linarith

/-- Pressure at `t = 0`: `bpqPressure A 0 = log A`. -/
theorem bpqPressure_zero {A : ℕ} (hA : 1 ≤ A) : bpqPressure A 0 = Real.log A := by
  have ht := tendsto_bpqPressure hA le_rfl
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [bpqPartitionSum_at_zero, Real.log_pow,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma sum_diam_cfBranch_step {A : ℕ} (w : List ℕ) (hw : IsAdmissibleWord A w) :
    ∑ a ∈ Finset.Icc 1 A, Metric.diam (cfBranch (w ++ [a]) '' Icc (0 : ℝ) 1) ≤
      ((A : ℝ) / ((A : ℝ) + 1)) * Metric.diam (cfBranch w '' Icc (0 : ℝ) 1) := by
  have hq : (0 : ℝ) < wordDen w := Nat.cast_pos.mpr (wordDen_pos hw.one_le)
  have : (0 : ℝ) ≤ wordDenPrev w := Nat.cast_nonneg _
  have hterm : ∀ a ∈ Finset.Icc 1 A, Metric.diam (cfBranch (w ++ [a]) '' Icc (0 : ℝ) 1) =
      (1 / (wordDen w : ℝ)) *
        (1 / ((a : ℝ) * (wordDen w : ℝ) + (wordDenPrev w : ℝ)) -
          1 / (((a : ℝ) + 1) * (wordDen w : ℝ) + (wordDenPrev w : ℝ))) := fun a ha ↦ by
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hwa : ∀ b ∈ w ++ [a], 1 ≤ b := fun b hb ↦ by
      rcases List.mem_append.mp hb with h | h
      · exact hw.one_le b h
      · rw [List.mem_singleton.mp h]
        exact ha1
    rw [diam_cfBranch_Icc_eq hwa, wordDen_append_singleton, wordDenPrev_append_singleton]
    push_cast
    have hd1 : (0 : ℝ) < (a : ℝ) * (wordDen w : ℝ) + (wordDenPrev w : ℝ) := by positivity
    have hd2 : (0 : ℝ) < ((a : ℝ) + 1) * (wordDen w : ℝ) + (wordDenPrev w : ℝ) := by positivity
    field_simp [hq.ne', hd1.ne', hd2.ne']
    ring
  have htele : ∀ N : ℕ,
      ∑ a ∈ Finset.Icc 1 N,
        (1 / ((a : ℝ) * (wordDen w : ℝ) + (wordDenPrev w : ℝ)) -
          1 / (((a : ℝ) + 1) * (wordDen w : ℝ) + (wordDenPrev w : ℝ))) =
        1 / ((wordDen w : ℝ) + (wordDenPrev w : ℝ)) -
          1 / (((N : ℝ) + 1) * (wordDen w : ℝ) + (wordDenPrev w : ℝ)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega,
        Finset.sum_insert (by simp), ih]
      push_cast
      ring
  have hsum_eq : ∑ a ∈ Finset.Icc 1 A, Metric.diam (cfBranch (w ++ [a]) '' Icc (0 : ℝ) 1) =
      (1 / (wordDen w : ℝ)) *
        (1 / ((wordDen w : ℝ) + (wordDenPrev w : ℝ)) -
          1 / (((A : ℝ) + 1) * (wordDen w : ℝ) + (wordDenPrev w : ℝ))) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, htele]
  rw [hsum_eq, diam_cfBranch_Icc_eq hw.one_le]
  have hd1 : (0 : ℝ) < (wordDen w : ℝ) + (wordDenPrev w : ℝ) := by linarith
  have hd2 : (0 : ℝ) < ((A : ℝ) + 1) * (wordDen w : ℝ) + (wordDenPrev w : ℝ) := by positivity
  have : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  rw [show (1 / (wordDen w : ℝ)) *
        (1 / ((wordDen w : ℝ) + (wordDenPrev w : ℝ)) -
          1 / (((A : ℝ) + 1) * (wordDen w : ℝ) + (wordDenPrev w : ℝ))) =
      (A : ℝ) /
        (((wordDen w : ℝ) + (wordDenPrev w : ℝ)) *
          (((A : ℝ) + 1) * (wordDen w : ℝ) + (wordDenPrev w : ℝ))) by
    field_simp [hq.ne', hd1.ne', hd2.ne']
    ring]
  rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  have hbase : ((A : ℝ) + 1) * (wordDen w : ℝ) ≤
      ((A : ℝ) + 1) * (wordDen w : ℝ) + (wordDenPrev w : ℝ) := by linarith
  have hfac : 0 ≤ (A : ℝ) * ((wordDen w : ℝ) + (wordDenPrev w : ℝ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hbase hfac]

private lemma sum_diam_admissible_le (A n : ℕ) :
    ∑ w ∈ admissibleWordsOfLength A n, Metric.diam (cfBranch w '' Icc (0 : ℝ) 1) ≤
      ((A : ℝ) / ((A : ℝ) + 1)) ^ n := by
  induction n with
  | zero =>
    rw [admissibleWordsOfLength, Finset.sum_singleton, pow_zero,
      diam_cfBranch_Icc_eq (w := []) (by simp)]
    simp
  | succ n ih =>
    rw [admissibleWordsOfLength_add_sum A n 1]
    have h1 : ∀ u ∈ admissibleWordsOfLength A n,
        ∑ v ∈ admissibleWordsOfLength A 1, Metric.diam (cfBranch (u ++ v) '' Icc (0 : ℝ) 1) ≤
          ((A : ℝ) / ((A : ℝ) + 1)) * Metric.diam (cfBranch u '' Icc (0 : ℝ) 1) := fun u hu ↦ by
      have hbij : ∑ v ∈ admissibleWordsOfLength A 1,
          Metric.diam (cfBranch (u ++ v) '' Icc (0 : ℝ) 1) =
          ∑ a ∈ Finset.Icc 1 A, Metric.diam (cfBranch (u ++ [a]) '' Icc (0 : ℝ) 1) := by
        refine Finset.sum_bij (fun v _ ↦ v.head!) ?_ ?_ ?_ ?_
        · intro v hv
          obtain ⟨hv_adm, hv_len⟩ := mem_admissibleWordsOfLength_iff.mp hv
          cases v with
          | nil => simp at hv_len
          | cons a t =>
            simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hv_len
            subst hv_len
            simpa using (isAdmissibleWord_singleton.mp hv_adm)
        · intro v₁ hv₁ v₂ hv₂ h
          obtain ⟨_, hl₁⟩ := mem_admissibleWordsOfLength_iff.mp hv₁
          obtain ⟨_, hl₂⟩ := mem_admissibleWordsOfLength_iff.mp hv₂
          rcases List.length_eq_one_iff.mp hl₁ with ⟨a₁, rfl⟩
          rcases List.length_eq_one_iff.mp hl₂ with ⟨a₂, rfl⟩
          simpa using h
        · intro a ha
          refine ⟨[a], mem_admissibleWordsOfLength_iff.mpr
            ⟨isAdmissibleWord_singleton.mpr (Finset.mem_Icc.mp ha), rfl⟩, rfl⟩
        · intro v hv
          rcases List.length_eq_one_iff.mp (mem_admissibleWordsOfLength_iff.mp hv).2 with ⟨a, rfl⟩
          rfl
      rw [hbij]
      exact sum_diam_cfBranch_step u (mem_admissibleWordsOfLength_iff.mp hu).1
    calc ∑ u ∈ admissibleWordsOfLength A n, ∑ v ∈ admissibleWordsOfLength A 1,
            Metric.diam (cfBranch (u ++ v) '' Icc (0 : ℝ) 1)
        ≤ ∑ u ∈ admissibleWordsOfLength A n,
            ((A : ℝ) / ((A : ℝ) + 1)) * Metric.diam (cfBranch u '' Icc (0 : ℝ) 1) :=
          Finset.sum_le_sum h1
      _ = ((A : ℝ) / ((A : ℝ) + 1)) *
            ∑ u ∈ admissibleWordsOfLength A n, Metric.diam (cfBranch u '' Icc (0 : ℝ) 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((A : ℝ) / ((A : ℝ) + 1)) * ((A : ℝ) / ((A : ℝ) + 1)) ^ n :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((A : ℝ) / ((A : ℝ) + 1)) ^ (n + 1) := by rw [pow_succ']

/-- Pressure at `t = 1` is strictly negative: `bpqPressure A 1 ≤ log (A / (A + 1)) < 0`. -/
theorem bpqPressure_one_le {A : ℕ} (hA : 1 ≤ A) :
    bpqPressure A 1 ≤ Real.log ((A : ℝ) / ((A : ℝ) + 1)) := by
  have : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hrpos : (0 : ℝ) < (A : ℝ) / ((A : ℝ) + 1) := by positivity
  have hZ1 : ∀ n : ℕ, bpqPartitionSum A n 1 ≤ 2 * ((A : ℝ) / ((A : ℝ) + 1)) ^ n := fun n ↦ by
    rw [bpqPartitionSum_def]
    calc ∑ w ∈ admissibleWordsOfLength A n, (wordDen w : ℝ) ^ (-2 * (1 : ℝ))
        ≤ ∑ w ∈ admissibleWordsOfLength A n, 2 * Metric.diam (cfBranch w '' Icc (0 : ℝ) 1) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hw1 := (mem_admissibleWordsOfLength_iff.mp hw).1.one_le
          have hq : (0 : ℝ) < wordDen w := Nat.cast_pos.mpr (wordDen_pos hw1)
          have hqple : (wordDenPrev w : ℝ) ≤ wordDen w :=
            Nat.cast_le.mpr (wordDenPrev_le_wordDen hw1)
          rw [diam_cfBranch_Icc_eq hw1, show (-2 * (1 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg hq.le, Real.rpow_natCast, mul_one_div, inv_eq_one_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = 2 * ∑ w ∈ admissibleWordsOfLength A n, Metric.diam (cfBranch w '' Icc (0 : ℝ) 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ((A : ℝ) / ((A : ℝ) + 1)) ^ n :=
          mul_le_mul_of_nonneg_left (sum_diam_admissible_le A n) (by norm_num)
  have hrhs : Tendsto (fun n : ℕ ↦ Real.log 2 / (n : ℝ) + Real.log ((A : ℝ) / ((A : ℝ) + 1)))
      atTop (𝓝 (Real.log ((A : ℝ) / ((A : ℝ) + 1)))) := by
    simpa using ((tendsto_const_nhds (x := Real.log 2)).div_atTop
      tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  refine le_of_tendsto_of_tendsto (tendsto_bpqPressure hA zero_le_one) hrhs ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog := Real.log_le_log (bpqPartitionSum_pos hA n 1) (hZ1 n)
  rw [Real.log_mul (by norm_num) (pow_pos hrpos n).ne', Real.log_pow] at hlog
  rw [div_le_iff₀ hnpos]
  have hmul : (Real.log 2 / (n : ℝ) + Real.log ((A : ℝ) / ((A : ℝ) + 1))) * (n : ℝ) =
      Real.log 2 + (n : ℝ) * Real.log ((A : ℝ) / ((A : ℝ) + 1)) := by
    field_simp [hnpos.ne']
  linarith

private lemma exists_twoStepWord_of_even_admissible {A m : ℕ} {w : List ℕ}
    (hw : IsAdmissibleWord A w) (hlen : w.length = 2 * m) :
    ∃ W : Dynamics.Word (TwoStepDigit A), W.length = m ∧ flattenTwoStepWord W = w := by
  induction m generalizing w with
  | zero =>
    have hnil : w = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    exact ⟨[], rfl, by simp [hnil]⟩
  | succ m ih =>
    rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hlen
    · exfalso
      simp at hlen
      omega
    · rw [isAdmissibleWord_cons, isAdmissibleWord_cons] at hw
      have htlen : t.length = 2 * m := by
        simp at hlen
        omega
      obtain ⟨U, hUlen, hUflat⟩ := ih hw.2.2 htlen
      let d : TwoStepDigit A := ⟨a, b, hw.1.1, hw.1.2, hw.2.1.1, hw.2.1.2⟩
      exact ⟨d :: U, by simp [hUlen], by simp [d, hUflat]⟩

private lemma cifsPressure_twoStepGauss_eq {A : ℕ} (hA : 2 ≤ A) {t : ℝ} (ht : 0 ≤ t) :
    Dynamics.cifsPressure (twoStepGaussBranch A) (Ioo (-1 / 8 : ℝ) (9 / 8)) t =
      ((2 * bpqPressure A t : ℝ) : EReal) := by
  have : Finite (TwoStepDigit A) := twoStep_finite A
  have hcifs := isConformalIFS_twoStepGauss hA
  have hA1 : 1 ≤ A := by omega
  have hsum_bounds : ∀ m : ℕ,
      ENNReal.ofReal (bpqPartitionSum A (2 * m) t) ≤
        Dynamics.cifsPressureSum (twoStepGaussBranch A) (Ioo (-1 / 8 : ℝ) (9 / 8)) m t ∧
      Dynamics.cifsPressureSum (twoStepGaussBranch A) (Ioo (-1 / 8 : ℝ) (9 / 8)) m t ≤
        ENNReal.ofReal ((64 / 49 : ℝ) ^ t * bpqPartitionSum A (2 * m) t) := fun m ↦ by
    have : Fintype (TwoStepDigit A) := Fintype.ofFinite (TwoStepDigit A)
    have : Fintype {W : Dynamics.Word (TwoStepDigit A) // W.length = m} :=
      Fintype.ofEquiv (Fin m → TwoStepDigit A)
        { toFun := fun f ↦ ⟨List.ofFn f, List.length_ofFn⟩
          invFun := fun W k ↦ W.1[k.1]'(by
            rw [W.2]
            exact k.2)
          left_inv := fun f ↦ by
            funext k
            simp
          right_inv := fun W ↦ by
            apply Subtype.ext
            exact List.ext_getElem (by simp [W.2]) fun i _ _ ↦ by simp }
    rw [Dynamics.cifsPressureSum_def, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ Real.rpow_nonneg (Dynamics.derivSupNorm_nonneg _ _ _) t)]
    have hbij : ∀ f : List ℕ → ℝ,
        ∑ W : {W : Dynamics.Word (TwoStepDigit A) // W.length = m}, f (flattenTwoStepWord W.1) =
          ∑ w ∈ admissibleWordsOfLength A (2 * m), f w := fun f ↦ by
      refine Finset.sum_bij (fun W _ ↦ flattenTwoStepWord W.1) ?_ ?_ ?_ ?_
      · intro W _
        exact mem_admissibleWordsOfLength_iff.mpr
          ⟨isAdmissibleWord_flattenTwoStepWord W.1, by rw [length_flattenTwoStepWord, W.2]⟩
      · intro W₁ _ W₂ _ h
        exact Subtype.ext (flattenTwoStepWord_injective h)
      · intro w hw
        obtain ⟨hw_adm, hw_len⟩ := mem_admissibleWordsOfLength_iff.mp hw
        obtain ⟨W, hWlen, hWflat⟩ := exists_twoStepWord_of_even_admissible hw_adm hw_len
        exact ⟨⟨W, hWlen⟩, Finset.mem_univ _, hWflat⟩
      · intro _ _
        rfl
    have hlo : bpqPartitionSum A (2 * m) t ≤
        ∑ W : {W : Dynamics.Word (TwoStepDigit A) // W.length = m},
          Dynamics.derivSupNorm (twoStepGaussBranch A) (Ioo (-1 / 8 : ℝ) (9 / 8)) W.1 ^ t := by
      rw [bpqPartitionSum_def, ← hbij]
      refine Finset.sum_le_sum fun W _ ↦ ?_
      have hq : (0 : ℝ) < wordDen (flattenTwoStepWord W.1) :=
        Nat.cast_pos.mpr (wordDen_pos (isAdmissibleWord_flattenTwoStepWord W.1).one_le)
      have hb := (derivSupNorm_twoStepGauss_bounds hA W.1).1
      calc (wordDen (flattenTwoStepWord W.1) : ℝ) ^ (-2 * t)
          = ((wordDen (flattenTwoStepWord W.1) : ℝ) ^ (-2 : ℝ)) ^ t := by
            rw [← Real.rpow_mul hq.le]
        _ ≤ Dynamics.derivSupNorm (twoStepGaussBranch A) (Ioo (-1 / 8 : ℝ) (9 / 8)) W.1 ^ t :=
            Real.rpow_le_rpow (Real.rpow_nonneg hq.le _) hb ht
    have hhi : ∑ W : {W : Dynamics.Word (TwoStepDigit A) // W.length = m},
          Dynamics.derivSupNorm (twoStepGaussBranch A) (Ioo (-1 / 8 : ℝ) (9 / 8)) W.1 ^ t ≤
        (64 / 49 : ℝ) ^ t * bpqPartitionSum A (2 * m) t := by
      rw [bpqPartitionSum_def, Finset.mul_sum, ← hbij]
      refine Finset.sum_le_sum fun W _ ↦ ?_
      have hq : (0 : ℝ) < wordDen (flattenTwoStepWord W.1) :=
        Nat.cast_pos.mpr (wordDen_pos (isAdmissibleWord_flattenTwoStepWord W.1).one_le)
      have hb := (derivSupNorm_twoStepGauss_bounds hA W.1).2
      calc Dynamics.derivSupNorm (twoStepGaussBranch A) (Ioo (-1 / 8 : ℝ) (9 / 8)) W.1 ^ t
          ≤ ((64 / 49 : ℝ) * (wordDen (flattenTwoStepWord W.1) : ℝ) ^ (-2 : ℝ)) ^ t :=
            Real.rpow_le_rpow (Dynamics.derivSupNorm_nonneg _ _ _) hb ht
        _ = (64 / 49 : ℝ) ^ t * (wordDen (flattenTwoStepWord W.1) : ℝ) ^ (-2 * t) := by
            rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le]
    exact ⟨ENNReal.ofReal_le_ofReal hlo, ENNReal.ofReal_le_ofReal hhi⟩
  have ht2 : Tendsto (fun m : ℕ ↦ Real.log (bpqPartitionSum A (2 * m) t) / (m : ℝ))
      atTop (𝓝 (2 * bpqPressure A t)) := by
    have hsub := (tendsto_bpqPressure hA1 ht).comp
      (tendsto_atTop_atTop_of_monotone (fun _ _ hij ↦ Nat.mul_le_mul_left 2 hij)
        fun b ↦ ⟨b, by omega⟩)
    have h2 := hsub.const_mul (2 : ℝ)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hmpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hmpos]
  have ht_psi : Tendsto (fun m : ℕ ↦
      Real.log (Dynamics.cifsPressureSum (twoStepGaussBranch A)
        (Ioo (-1 / 8 : ℝ) (9 / 8)) m t).toReal / (m : ℝ))
      atTop (𝓝 (2 * bpqPressure A t)) := by
    have ht_hi : Tendsto (fun m : ℕ ↦
        Real.log ((64 / 49 : ℝ) ^ t) / (m : ℝ) +
          Real.log (bpqPartitionSum A (2 * m) t) / (m : ℝ))
        atTop (𝓝 (2 * bpqPressure A t)) := by
      simpa using ((tendsto_const_nhds (x := Real.log ((64 / 49 : ℝ) ^ t))).div_atTop
        tendsto_natCast_atTop_atTop).add ht2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht2 ht_hi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m _
      have hfin : Dynamics.cifsPressureSum (twoStepGaussBranch A)
          (Ioo (-1 / 8 : ℝ) (9 / 8)) m t ≠ ⊤ :=
        ((hsum_bounds m).2.trans_lt ENNReal.ofReal_lt_top).ne
      have htr : bpqPartitionSum A (2 * m) t ≤ (Dynamics.cifsPressureSum (twoStepGaussBranch A)
          (Ioo (-1 / 8 : ℝ) (9 / 8)) m t).toReal := by
        have := ENNReal.toReal_mono hfin (hsum_bounds m).1
        rwa [ENNReal.toReal_ofReal (bpqPartitionSum_pos hA1 (2 * m) t).le] at this
      exact div_le_div_of_nonneg_right (Real.log_le_log (bpqPartitionSum_pos hA1 (2 * m) t) htr)
        (Nat.cast_nonneg m)
    · filter_upwards [eventually_ge_atTop 1] with m _
      have hfin : Dynamics.cifsPressureSum (twoStepGaussBranch A)
          (Ioo (-1 / 8 : ℝ) (9 / 8)) m t ≠ ⊤ :=
        ((hsum_bounds m).2.trans_lt ENNReal.ofReal_lt_top).ne
      have hpos : 0 < (Dynamics.cifsPressureSum (twoStepGaussBranch A)
          (Ioo (-1 / 8 : ℝ) (9 / 8)) m t).toReal :=
        ENNReal.toReal_pos (hcifs.cifsPressureSum_pos m t).ne' hfin
      have htr : (Dynamics.cifsPressureSum (twoStepGaussBranch A)
          (Ioo (-1 / 8 : ℝ) (9 / 8)) m t).toReal ≤
          (64 / 49 : ℝ) ^ t * bpqPartitionSum A (2 * m) t := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsum_bounds m).2
        have hrnn : 0 ≤ (64 / 49 : ℝ) ^ t * bpqPartitionSum A (2 * m) t :=
          mul_nonneg (Real.rpow_nonneg (by norm_num) t) (bpqPartitionSum_pos hA1 (2 * m) t).le
        rwa [ENNReal.toReal_ofReal hrnn] at this
      have hlog := Real.log_le_log hpos htr
      rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num) t).ne'
        (bpqPartitionSum_pos hA1 (2 * m) t).ne'] at hlog
      rw [← add_div]
      exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg m)
  refine tendsto_nhds_unique (hcifs.tendsto_cifsPressure t)
    ((EReal.continuous_coe_iff.mpr continuous_id |>.continuousAt.tendsto.comp ht_psi).congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with m _
  have hfin : Dynamics.cifsPressureSum (twoStepGaussBranch A)
      (Ioo (-1 / 8 : ℝ) (9 / 8)) m t ≠ ⊤ :=
    ((hsum_bounds m).2.trans_lt ENNReal.ofReal_lt_top).ne
  simp [hfin, (hcifs.cifsPressureSum_pos m t).ne']

private lemma exists_unique_bpqPressure_root {A : ℕ} (hA : 2 ≤ A) :
    ∃ t₀ ∈ Ioo (0 : ℝ) 1, bpqPressure A t₀ = 0 := by
  have hA1 : 1 ≤ A := by omega
  have hcont : ContinuousOn (bpqPressure A) (Icc (0 : ℝ) 1) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let L : ℝ := 2 * Real.log ((A : ℝ) + 1) + 1
    have hLpos : 0 < L := by
      have : 0 ≤ Real.log ((A : ℝ) + 1) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ A + 1))
      linarith
    refine ⟨ε / L, div_pos hε hLpos, fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    rcases le_total x y with hle | hle
    · have hb := bpqPressure_lipschitz_bounds hA1 hx.1 hle
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [abs_of_nonpos (by nlinarith [hb.2])]
      have h1 : bpqPressure A x - bpqPressure A y ≤ 2 * (y - x) * Real.log ((A : ℝ) + 1) := by
        linarith [hb.1]
      have h2 : |y - x| < ε / L := hxy
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h2
      nlinarith [h1, (lt_div_iff₀ hLpos).mp h2]
    · have hb := bpqPressure_lipschitz_bounds hA1 hy.1 hle
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [abs_of_nonneg (by nlinarith [hb.2])]
      have h1 : bpqPressure A y - bpqPressure A x ≤ 2 * (x - y) * Real.log ((A : ℝ) + 1) := by
        linarith [hb.1]
      have h2 : |y - x| < ε / L := hxy
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at h2
      nlinarith [h1, (lt_div_iff₀ hLpos).mp h2]
  have h0 : 0 < bpqPressure A 0 := by
    rw [bpqPressure_zero hA1]
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have h1 : bpqPressure A 1 < 0 := by
    refine (bpqPressure_one_le hA1).trans_lt ?_
    exact Real.log_neg (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' zero_le_one hcont ⟨h1.le, h0.le⟩
  refine ⟨t₀, ⟨lt_of_le_of_ne ht₀_mem.1 fun h ↦ h0.ne (by
    rw [← h] at ht₀_eq
    exact ht₀_eq.symm),
    lt_of_le_of_ne ht₀_mem.2 fun h ↦ h1.ne (by rwa [h] at ht₀_eq)⟩, ht₀_eq⟩

/-- **Bowen pressure equation** (`\label{thm:bpq-pressure-cutset}`(c)): for `2 ≤ A`,
`boundedCFDim A ∈ (0, 1)` and `bpqPressure A (boundedCFDim A) = 0`. -/
theorem bpqPressure_boundedCFDim_and_bounds {A : ℕ} (hA : 2 ≤ A) :
    0 < boundedCFDim A ∧ boundedCFDim A < 1 ∧ bpqPressure A (boundedCFDim A) = 0 := by
  have hA1 : 1 ≤ A := by omega
  obtain ⟨t₀, ht₀I, ht₀_eq⟩ := exists_unique_bpqPressure_root hA
  have hcifs := isConformalIFS_twoStepGauss hA
  have hdim_eq : dimH (boundedCFSetInf A) = ENNReal.ofReal t₀ := by
    rw [← limitSet_twoStepGauss_eq hA, hcifs.dimH_limitSet_eq_sInf_cifsPressure_le_zero]
    let t₀_nn : ℝ≥0 := Real.toNNReal t₀
    have ht₀_coe : (t₀_nn : ℝ) = t₀ := Real.coe_toNNReal t₀ ht₀I.1.le
    rw [← ht₀_coe, ENNReal.ofReal_coe_nnreal]
    refine le_antisymm ?_ ?_
    · exact iInf₂_le t₀_nn (by
        rw [ht₀_coe, cifsPressure_twoStepGauss_eq hA ht₀I.1.le, ht₀_eq, mul_zero, EReal.coe_zero])
    · refine le_iInf₂ fun r hr ↦ ?_
      rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, ht₀_coe]
      by_contra hlt
      push Not at hlt
      rw [cifsPressure_twoStepGauss_eq hA r.coe_nonneg] at hr
      have hr_le : 2 * bpqPressure A (r : ℝ) ≤ 0 := by
        rwa [← EReal.coe_zero, EReal.coe_le_coe_iff] at hr
      have hlip := (bpqPressure_lipschitz_bounds hA1 r.coe_nonneg hlt.le).2
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
  have hδ : boundedCFDim A = t₀ := by
    rw [boundedCFDim_def, hdim_eq, ENNReal.toReal_ofReal ht₀I.1.le]
  rw [hδ]
  exact ⟨ht₀I.1, ht₀I.2, ht₀_eq⟩

/-- Strict positivity `0 < boundedCFDim A` for `2 ≤ A`. -/
theorem boundedCFDim_pos {A : ℕ} (hA : 2 ≤ A) : 0 < boundedCFDim A :=
  (bpqPressure_boundedCFDim_and_bounds hA).1

/-- Strict upper bound `boundedCFDim A < 1` for `2 ≤ A`. -/
theorem boundedCFDim_lt_one {A : ℕ} (hA : 2 ≤ A) : boundedCFDim A < 1 :=
  (bpqPressure_boundedCFDim_and_bounds hA).2.1

/-- Bowen's pressure equation `bpqPressure A (boundedCFDim A) = 0` for `2 ≤ A`. -/
theorem bpqPressure_boundedCFDim {A : ℕ} (hA : 2 ≤ A) : bpqPressure A (boundedCFDim A) = 0 :=
  (bpqPressure_boundedCFDim_and_bounds hA).2.2

/-- Critical lower partition bound `1 ≤ bpqPartitionSum A n (boundedCFDim A)` for `2 ≤ A`. -/
theorem one_le_bpqPartitionSum_dim {A : ℕ} (hA : 2 ≤ A) (n : ℕ) :
    1 ≤ bpqPartitionSum A n (boundedCFDim A) := by
  have hb := (bpqPartitionSum_fekete_bounds (by omega : 1 ≤ A) (boundedCFDim_pos hA).le n).1
  simpa [bpqPressure_boundedCFDim hA] using hb

/-- Critical upper partition bound `bpqPartitionSum A n (boundedCFDim A) ≤ 2 ^ (2 * boundedCFDim A)`
for `2 ≤ A`. -/
theorem bpqPartitionSum_dim_le {A : ℕ} (hA : 2 ≤ A) (n : ℕ) :
    bpqPartitionSum A n (boundedCFDim A) ≤ (2 : ℝ) ^ (2 * boundedCFDim A) := by
  have hb := (bpqPartitionSum_fekete_bounds (by omega : 1 ≤ A) (boundedCFDim_pos hA).le n).2
  simpa [bpqPressure_boundedCFDim hA] using hb

/-- A finite set of digit words is **prefix-free** if no distinct elements are prefixes of one
another. -/
@[expose] def IsPrefixFreeWords (C : Finset (List ℕ)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u <+: v → u = v

/-- Definitional unfolding of `IsPrefixFreeWords`. -/
theorem isPrefixFreeWords_def (C : Finset (List ℕ)) :
    IsPrefixFreeWords C = ∀ u ∈ C, ∀ v ∈ C, u <+: v → u = v := by rfl

@[grind =]
theorem isPrefixFreeWords_iff {C : Finset (List ℕ)} :
    IsPrefixFreeWords C ↔ ∀ u ∈ C, ∀ v ∈ C, u <+: v → u = v := by rfl

/-- A finite set of digit words is **`A`-complete** if every infinite sequence in `{1, …, A}` has a
finite prefix in `C`. -/
@[expose] def IsCompleteWords (A : ℕ) (C : Finset (List ℕ)) : Prop :=
  ∀ a : ℕ → ℕ, (∀ j, 1 ≤ a j ∧ a j ≤ A) →
    ∃ n : ℕ, ((List.range n).map a) ∈ C

/-- Definitional unfolding of `IsCompleteWords`. -/
theorem isCompleteWords_def (A : ℕ) (C : Finset (List ℕ)) :
    IsCompleteWords A C =
      ∀ a : ℕ → ℕ, (∀ j, 1 ≤ a j ∧ a j ≤ A) → ∃ n : ℕ, ((List.range n).map a) ∈ C := by rfl

@[grind =]
theorem isCompleteWords_iff {A : ℕ} {C : Finset (List ℕ)} :
    IsCompleteWords A C ↔
      ∀ a : ℕ → ℕ, (∀ j, 1 ≤ a j ∧ a j ≤ A) → ∃ n : ℕ, ((List.range n).map a) ∈ C := by rfl

private lemma prefix_or_prefix_of_append_eq {u₁ v₁ u₂ v₂ : List ℕ} (h : u₁ ++ v₁ = u₂ ++ v₂) :
    u₁ <+: u₂ ∨ u₂ <+: u₁ := by
  rcases le_total u₁.length u₂.length with hle | hle
  · left
    have ht := congrArg (List.take u₁.length) h
    rw [List.take_left, List.take_append_of_le_length hle] at ht
    exact ⟨u₂.drop u₁.length, by
      have htd := List.take_append_drop u₁.length u₂
      rwa [← ht] at htd⟩
  · right
    have ht := congrArg (List.take u₂.length) h.symm
    rw [List.take_left, List.take_append_of_le_length hle] at ht
    exact ⟨u₁.drop u₂.length, by
      have htd := List.take_append_drop u₂.length u₁
      rwa [← ht] at htd⟩

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have hunion : ∑ a ∈ t i ∪ s.biUnion t, f a ≤ ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg (s := t i ∩ s.biUnion t) fun a _ ↦ hf a]
    linarith

/-- **Prefix-free cutset upper bound** (`\label{thm:bpq-pressure-cutset}`(d)(i)): for every finite
prefix-free set `C` of `A`-admissible words (`2 ≤ A`),
`∑ u ∈ C, q(u)^{-2 δ_A} ≤ 2 ^ (4 * δ_A)`. -/
theorem sum_wordDen_rpow_le_of_prefixFree {A : ℕ} (hA : 2 ≤ A) {C : Finset (List ℕ)}
    (hC_adm : ∀ u ∈ C, IsAdmissibleWord A u) (hC_pf : IsPrefixFreeWords C) :
    ∑ u ∈ C, (wordDen u : ℝ) ^ (-2 * boundedCFDim A) ≤ (2 : ℝ) ^ (4 * boundedCFDim A) := by
  let δ := boundedCFDim A
  have hδ : 0 < δ := boundedCFDim_pos hA
  let N : ℕ := C.sup List.length
  let E : List ℕ → Finset (List ℕ) :=
    fun u ↦ (admissibleWordsOfLength A (N - u.length)).image (u ++ ·)
  have hdisj : PairwiseDisjoint (C : Set (List ℕ)) E := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint (E u₁) (E u₂)
    rw [Finset.disjoint_left]
    rintro w hw₁ hw₂
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨v₂, _, heq⟩ := Finset.mem_image.mp hw₂
    rcases prefix_or_prefix_of_append_eq heq.symm with hp | hp
    · exact hne (hC_pf u₁ hu₁ u₂ hu₂ hp)
    · exact hne (hC_pf u₂ hu₂ u₁ hu₁ hp).symm
  have hsub : C.biUnion E ⊆ admissibleWordsOfLength A N := by
    intro w hw
    obtain ⟨u, hu, hwE⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hwE
    obtain ⟨hv_adm, hv_len⟩ := mem_admissibleWordsOfLength_iff.mp hv
    have hu_le : u.length ≤ N := Finset.le_sup (f := List.length) hu
    exact mem_admissibleWordsOfLength_iff.mpr
      ⟨isAdmissibleWord_append.mpr ⟨hC_adm u hu, hv_adm⟩, by
        simp [hv_len]
        omega⟩
  have hstep1 : (2 : ℝ) ^ (-2 * δ) * ∑ u ∈ C, (wordDen u : ℝ) ^ (-2 * δ) ≤
      bpqPartitionSum A N δ := by
    rw [Finset.mul_sum]
    calc ∑ u ∈ C, (2 : ℝ) ^ (-2 * δ) * (wordDen u : ℝ) ^ (-2 * δ)
        ≤ ∑ u ∈ C, (2 : ℝ) ^ (-2 * δ) * (wordDen u : ℝ) ^ (-2 * δ) *
            bpqPartitionSum A (N - u.length) δ := by
          refine Finset.sum_le_sum fun u _ ↦ le_mul_of_one_le_right (by positivity) ?_
          exact one_le_bpqPartitionSum_dim hA (N - u.length)
      _ ≤ ∑ u ∈ C, ∑ w ∈ E u, (wordDen w : ℝ) ^ (-2 * δ) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          rw [Finset.sum_image (fun v₁ _ v₂ _ h ↦ List.append_cancel_left h), bpqPartitionSum_def,
            Finset.mul_sum]
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hu1 := (hC_adm u hu).one_le
          have hv1 := (mem_admissibleWordsOfLength_iff.mp hv).1.one_le
          have hqu : (0 : ℝ) < wordDen u := Nat.cast_pos.mpr (wordDen_pos hu1)
          have hqv : (0 : ℝ) < wordDen v := Nat.cast_pos.mpr (wordDen_pos hv1)
          have hle : (wordDen (u ++ v) : ℝ) ≤ 2 * ((wordDen u : ℝ) * (wordDen v : ℝ)) := by
            exact_mod_cast wordDen_append_le_two_mul hu1 hv1
          have hpow := Real.rpow_le_rpow_of_nonpos
            (Nat.cast_pos.mpr (wordDen_pos (isAdmissibleWord_append.mpr
              ⟨hC_adm u hu, (mem_admissibleWordsOfLength_iff.mp hv).1⟩).one_le))
            hle (by linarith : -2 * δ ≤ 0)
          rw [Real.mul_rpow (by norm_num) (mul_pos hqu hqv).le, Real.mul_rpow hqu.le hqv.le,
            ← mul_assoc] at hpow
          exact hpow
      _ = ∑ w ∈ C.biUnion E, (wordDen w : ℝ) ^ (-2 * δ) := (Finset.sum_biUnion hdisj).symm
      _ ≤ bpqPartitionSum A N δ := by
          rw [bpqPartitionSum_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hstep2 := hstep1.trans (bpqPartitionSum_dim_le hA N)
  have hmul := mul_le_mul_of_nonneg_left hstep2
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * δ))
  have hleft : (2 : ℝ) ^ (2 * δ) * ((2 : ℝ) ^ (-2 * δ) * ∑ u ∈ C, (wordDen u : ℝ) ^ (-2 * δ)) =
      ∑ u ∈ C, (wordDen u : ℝ) ^ (-2 * δ) := by
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hright : (2 : ℝ) ^ (2 * δ) * (2 : ℝ) ^ (2 * δ) = (2 : ℝ) ^ (4 * δ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rwa [hleft, hright] at hmul

/-- **Complete finite cutset lower bound** (`\label{thm:bpq-pressure-cutset}`(d)(ii)): for every
finite `A`-complete set `C` (`2 ≤ A`), `2 ^ (-2 * δ_A) ≤ ∑ u ∈ C, q(u)^{-2 δ_A}`. -/
theorem le_sum_wordDen_rpow_of_complete {A : ℕ} (hA : 2 ≤ A) {C : Finset (List ℕ)}
    (hC_comp : IsCompleteWords A C) :
    (2 : ℝ) ^ (-2 * boundedCFDim A) ≤ ∑ u ∈ C, (wordDen u : ℝ) ^ (-2 * boundedCFDim A) := by
  classical
  let δ := boundedCFDim A
  have hδ : 0 < δ := boundedCFDim_pos hA
  let C_adm : Finset (List ℕ) := C.filter fun u ↦ IsAdmissibleWord A u
  let N : ℕ := C_adm.sup List.length
  let E : List ℕ → Finset (List ℕ) :=
    fun u ↦ (admissibleWordsOfLength A (N - u.length)).image (u ++ ·)
  have hcov : admissibleWordsOfLength A N ⊆ C_adm.biUnion E := by
    intro w hw
    obtain ⟨hw_adm, hw_len⟩ := mem_admissibleWordsOfLength_iff.mp hw
    let a : ℕ → ℕ := fun j ↦ if h : j < w.length then w[j] else 1
    have ha : ∀ j, 1 ≤ a j ∧ a j ≤ A := fun j ↦ by
      dsimp [a]
      split_ifs with h
      · exact isAdmissibleWord_iff.mp hw_adm w[j] (List.getElem_mem h)
      · exact ⟨le_rfl, by omega⟩
    obtain ⟨n, hnC⟩ := hC_comp a ha
    let u := (List.range n).map a
    have hu_adm : IsAdmissibleWord A u := by
      rw [isAdmissibleWord_iff]
      intro b hb
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      exact ha j
    have huC_adm : u ∈ C_adm := Finset.mem_filter.mpr ⟨hnC, hu_adm⟩
    have hn_le : n ≤ N := by
      have := Finset.le_sup (f := List.length) huC_adm
      simpa [u] using this
    have hu_len : u.length = n := by simp [u]
    have hu_eq : u = w.take n := by
      refine List.ext_getElem (by simp [u, hw_len, hn_le]) fun i h1 h2 ↦ ?_
      have : i < n := by simpa [u] using h1
      simp only [u, List.getElem_map, List.getElem_range, List.getElem_take, a,
        show i < w.length by omega, ↓reduceDIte]
    have hv_mem : w.drop n ∈ admissibleWordsOfLength A (N - u.length) := by
      rw [mem_admissibleWordsOfLength_iff, isAdmissibleWord_iff]
      exact ⟨fun b hb ↦ isAdmissibleWord_iff.mp hw_adm b (List.mem_of_mem_drop hb),
        by simp [hw_len, hu_len]⟩
    refine Finset.mem_biUnion.mpr ⟨u, huC_adm, Finset.mem_image.mpr ⟨w.drop n, hv_mem, ?_⟩⟩
    rw [hu_eq, List.take_append_drop]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * δ) * ∑ u ∈ C_adm, (wordDen u : ℝ) ^ (-2 * δ) := by
    calc (1 : ℝ)
        ≤ bpqPartitionSum A N δ := one_le_bpqPartitionSum_dim hA N
      _ ≤ ∑ w ∈ C_adm.biUnion E, (wordDen w : ℝ) ^ (-2 * δ) := by
          rw [bpqPartitionSum_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦
            Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ ≤ ∑ u ∈ C_adm, ∑ w ∈ E u, (wordDen w : ℝ) ^ (-2 * δ) :=
          sum_biUnion_le_of_nonneg C_adm E _ fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ ≤ ∑ u ∈ C_adm, (wordDen u : ℝ) ^ (-2 * δ) * bpqPartitionSum A (N - u.length) δ := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          rw [Finset.sum_image (fun v₁ _ v₂ _ h ↦ List.append_cancel_left h), bpqPartitionSum_def,
            Finset.mul_sum]
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hu1 := (Finset.mem_filter.mp hu).2.one_le
          have hv1 := (mem_admissibleWordsOfLength_iff.mp hv).1.one_le
          have hqu : (0 : ℝ) < wordDen u := Nat.cast_pos.mpr (wordDen_pos hu1)
          have hqv : (0 : ℝ) < wordDen v := Nat.cast_pos.mpr (wordDen_pos hv1)
          have hge : (wordDen u : ℝ) * (wordDen v : ℝ) ≤ wordDen (u ++ v) := by
            exact_mod_cast wordDen_mul_wordDen_le_append u v
          have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hqu hqv) hge (by linarith : -2 * δ ≤ 0)
          rwa [Real.mul_rpow hqu.le hqv.le] at hpow
      _ ≤ ∑ u ∈ C_adm, (wordDen u : ℝ) ^ (-2 * δ) * (2 : ℝ) ^ (2 * δ) := by
          refine Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_left (bpqPartitionSum_dim_le hA (N - u.length))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (2 : ℝ) ^ (2 * δ) * ∑ u ∈ C_adm, (wordDen u : ℝ) ^ (-2 * δ) := by
          rw [← Finset.sum_mul, mul_comm]
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-2 * δ))
  have hright : (2 : ℝ) ^ (-2 * δ) * ((2 : ℝ) ^ (2 * δ) * ∑ u ∈ C_adm, (wordDen u : ℝ) ^ (-2 * δ)) =
      ∑ u ∈ C_adm, (wordDen u : ℝ) ^ (-2 * δ) := by
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hsub : ∑ u ∈ C_adm, (wordDen u : ℝ) ^ (-2 * δ) ≤ ∑ u ∈ C, (wordDen u : ℝ) ^ (-2 * δ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      Real.rpow_nonneg (Nat.cast_nonneg _) _
  change (2 : ℝ) ^ (-2 * δ) * 1 ≤ _ at hmul
  rw [mul_one, hright] at hmul
  exact hmul.trans hsub

end PressureAndCutsets

end PaperLib.GenContFract
