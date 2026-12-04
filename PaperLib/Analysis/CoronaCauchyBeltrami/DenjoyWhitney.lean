module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Whitney Grid, Poisson Harmonic Measure, and Smooth Partition of Unity

This module provides the dyadic Whitney decomposition of the upper half-plane
$\mathbb{C}_+ = \{z \in \mathbb{C} : \mathrm{Im}\, z > 0\}$, Poisson kernel and harmonic
measure estimates (Harnack inequality, outer tail decay, and top-scale cutoff), and a
telescoping smooth partition of unity adapted to the Whitney grid.

## Main declarations

- `Complex.Denjoy.dyadicI`, `Complex.Denjoy.whitneyT`, `Complex.Denjoy.descFinset`: dyadic
  intervals, Whitney top halves, and finite descendant trees.
- `Complex.Denjoy.harmonicMeasure_harnack`, `Complex.Denjoy.harmonicMeasure_tail_le`,
  `Complex.Denjoy.exists_top_scale`: Poisson harmonic measure estimates on $\mathbb{C}_+$.
- `Complex.Denjoy.phi`, `Complex.Denjoy.sum_phi_active`, `Complex.Denjoy.norm_fderiv_phi_le`:
  smooth telescoping Whitney partition of unity and its $C^\infty$ / gradient bounds.
-/

open Set Metric Filter MeasureTheory Real
open scoped ENNReal NNReal Topology ContDiff

namespace Complex.Denjoy

/-! ### Section 1: Dyadic Intervals, Ancestors, and Whitney Squares -/

@[expose] public section

/-- The dyadic interval $[k \cdot 2^n, (k + 1) \cdot 2^n) \subset \mathbb{R}$. -/
noncomputable def dyadicI (n k : ℤ) : Set ℝ :=
  Set.Ico ((k : ℝ) * (2 : ℝ) ^ n) (((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ n)

/-- The tripled dyadic interval $[(k - 1) \cdot 2^n, (k + 2) \cdot 2^n) \subset \mathbb{R}$. -/
noncomputable def tripleI (n k : ℤ) : Set ℝ :=
  Set.Ico (((k - 1 : ℤ) : ℝ) * (2 : ℝ) ^ n) (((k + 2 : ℤ) : ℝ) * (2 : ℝ) ^ n)

/-- The canonical Whitney center $((k + 1/2) \cdot 2^n, (3/4) \cdot 2^n) \in \mathbb{C}_+$. -/
noncomputable def whitneyPt (n k : ℤ) : ℂ :=
  ⟨((k : ℝ) + 1 / 2) * (2 : ℝ) ^ n, (3 / 4 : ℝ) * (2 : ℝ) ^ n⟩

/-- The half-open Whitney top half $I_{n,k} \times [2^{n-1}, 2^n) \subset \mathbb{C}_+$. -/
noncomputable def whitneyT (n k : ℤ) : Set ℂ :=
  {z : ℂ | z.re ∈ dyadicI n k ∧ (2 : ℝ) ^ (n - 1) ≤ z.im ∧ z.im < (2 : ℝ) ^ n}

/-- The open interior of the Whitney top half `whitneyT n k`. -/
noncomputable def intWhitneyT (n k : ℤ) : Set ℂ :=
  {z : ℂ | (k : ℝ) * (2 : ℝ) ^ n < z.re ∧ z.re < ((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ n ∧
    (2 : ℝ) ^ (n - 1) < z.im ∧ z.im < (2 : ℝ) ^ n}

/-- The `d`-th dyadic ancestor index obtained by iterating integer division by `2`. -/
def anc : ℕ → ℤ → ℤ
  | 0, k => k
  | d + 1, k => anc d k / 2

/-- The finite tree of dyadic descendants of `(n₀, k₀)` down to depth `d`. -/
def descFinset (n₀ k₀ : ℤ) : ℕ → Finset (ℤ × ℤ)
  | 0 => {(n₀, k₀)}
  | d + 1 =>
    insert (n₀, k₀) (descFinset (n₀ - 1) (2 * k₀) d ∪ descFinset (n₀ - 1) (2 * k₀ + 1) d)

/-- The Poisson kernel $P_z(t) = \frac{1}{\pi} \frac{\mathrm{Im}\, z}{(\mathrm{Re}\, z - t)^2
+ (\mathrm{Im}\, z)^2}$ on the upper half-plane. -/
noncomputable def poissonKernel (z : ℂ) (t : ℝ) : ℝ :=
  (1 / Real.pi) * (z.im / ((z.re - t) ^ 2 + z.im ^ 2))

/-- The Poisson harmonic measure $\omega(z, E) = \int_E P_z(t)\,dt$ of $E \subseteq \mathbb{R}$
at $z \in \mathbb{C}_+$. -/
noncomputable def harmonicMeasure (E : Set ℝ) (z : ℂ) : ℝ :=
  ∫ t in E, poissonKernel z t

/-- The four active Whitney indices `(n, k)` whose partition functions can be nonzero at `z`. -/
noncomputable def activeFinset (z : ℂ) : Finset (ℤ × ℤ) :=
  let m := ⌊Real.log z.im / Real.log 2⌋
  ({m + 1, m + 2} : Finset ℤ).biUnion fun n ↦
    ({(n, ⌊z.re / (2 : ℝ) ^ n⌋), (n, ⌊z.re / (2 : ℝ) ^ n⌋ + 1)} : Finset (ℤ × ℤ))

@[simp] lemma whitneyPt_re (n k : ℤ) :
    (whitneyPt n k).re = ((k : ℝ) + 1 / 2) * (2 : ℝ) ^ n := rfl

@[simp] lemma whitneyPt_im (n k : ℤ) :
    (whitneyPt n k).im = (3 / 4 : ℝ) * (2 : ℝ) ^ n := rfl

@[simp] lemma anc_zero (k : ℤ) : anc 0 k = k := rfl

@[simp] lemma anc_succ (d : ℕ) (k : ℤ) : anc (d + 1) k = anc d k / 2 := rfl

@[simp] lemma anc_one (k : ℤ) : anc 1 k = k / 2 := rfl

@[simp] lemma descFinset_zero (n₀ k₀ : ℤ) : descFinset n₀ k₀ 0 = {(n₀, k₀)} := rfl

lemma poissonKernel_def (z : ℂ) (t : ℝ) :
    poissonKernel z t = (1 / Real.pi) * (z.im / ((z.re - t) ^ 2 + z.im ^ 2)) := rfl

lemma activeFinset_def (z : ℂ) :
    activeFinset z =
      let m := ⌊Real.log z.im / Real.log 2⌋
      ({m + 1, m + 2} : Finset ℤ).biUnion fun n ↦
        ({(n, ⌊z.re / (2 : ℝ) ^ n⌋), (n, ⌊z.re / (2 : ℝ) ^ n⌋ + 1)} : Finset (ℤ × ℤ)) := rfl

end

private lemma zpow_two_pos (n : ℤ) : (0 : ℝ) < (2 : ℝ) ^ n := by positivity

private lemma zpow_two_succ (n : ℤ) : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]

private lemma zpow_two_eq_exp (n : ℤ) : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

public section

lemma zpow_two_pred (n : ℤ) : (2 : ℝ) ^ (n - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ n := by
  have h := zpow_two_succ (n - 1); rw [sub_add_cancel] at h; linarith

lemma zpow_two_floor_log_bounds {y : ℝ} (hy : 0 < y) :
    (2 : ℝ) ^ ⌊Real.log y / Real.log 2⌋ ≤ y ∧ y < (2 : ℝ) ^ (⌊Real.log y / Real.log 2⌋ + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · exact (zpow_two_eq_exp _).trans_le
      ((Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp (Int.floor_le _))).trans_eq (Real.exp_log hy))
  · exact (Real.exp_log hy).symm.trans_lt
      ((Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp (by push_cast; exact Int.lt_floor_add_one _)))
        |>.trans_eq (zpow_two_eq_exp _).symm)

lemma zpow_two_eq_mul_of_le {n m : ℤ} (h : n ≤ m) :
    (2 : ℝ) ^ m = (2 : ℝ) ^ (m - n).toNat * (2 : ℝ) ^ n :=
  calc (2 : ℝ) ^ m = (2 : ℝ) ^ (n + ((m - n).toNat : ℤ)) := by congr 1; omega
    _ = (2 : ℝ) ^ (m - n).toNat * (2 : ℝ) ^ n := by
      rw [zpow_add₀ (by norm_num), zpow_natCast, mul_comm]

lemma int_mul_zpow_eq_iff {a b n m : ℤ} (h : n ≤ m) :
    (a : ℝ) * (2 : ℝ) ^ n = (b : ℝ) * (2 : ℝ) ^ m ↔ a = b * (2 : ℤ) ^ (m - n).toNat := by
  rw [zpow_two_eq_mul_of_le h, ← mul_assoc, mul_eq_mul_right_iff,
    or_iff_left (zpow_two_pos n).ne']
  norm_cast

lemma sum_insert_le_of_nonneg {α : Type*} [DecidableEq α] {a : α} {s : Finset α}
    {f : α → ℝ} (hf : 0 ≤ f a) : ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]; linarith
  · rw [Finset.sum_insert h]

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  linarith [Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f),
    Finset.sum_nonneg (s := s ∩ t) fun x _ ↦ hf x]

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {g : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion g, f x ≤ ∑ a ∈ s, ∑ x ∈ g a, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

lemma dyadicI_disjoint_of_ne {n k₁ k₂ : ℤ} (hne : k₁ ≠ k₂) :
    Disjoint (dyadicI n k₁) (dyadicI n k₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂; have hpos := zpow_two_pos n
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ((k₁ + 1 : ℤ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
    nlinarith [hx₁.2, hx₂.1]
  · have : ((k₂ + 1 : ℤ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
    nlinarith [hx₂.2, hx₁.1]

lemma dyadicI_subset_parent (n k : ℤ) : dyadicI n k ⊆ dyadicI (n + 1) (k / 2) := by
  intro x hx; have hpos := zpow_two_pos n
  have h1 : (2 : ℝ) * ((k / 2 : ℤ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
  have h2 : ((k + 1 : ℤ) : ℝ) ≤ (2 : ℝ) * (((k / 2 + 1 : ℤ) : ℝ)) := by
    exact_mod_cast (by omega : k + 1 ≤ 2 * (k / 2 + 1))
  exact ⟨by rw [zpow_two_succ]; nlinarith [hx.1], by rw [zpow_two_succ]; nlinarith [hx.2]⟩

lemma anc_add (d₁ d₂ : ℕ) (k : ℤ) : anc (d₁ + d₂) k = anc d₂ (anc d₁ k) := by
  induction d₂ with | zero => rfl | succ d ih => simp [anc, ih]

lemma anc_succ_eq_or_add_one (d : ℕ) (n k : ℤ) :
    anc d (k + 1) = anc d k ∨ (anc d (k + 1) = anc d k + 1 ∧
        ((anc d k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (n + d) = ((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ n) := by
  induction d with
  | zero => right; simp [anc]
  | succ d ih =>
    rcases ih with heq | ⟨hadd, hpt⟩
    · left; simp [anc, heq]
    · set a := anc d k
      rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with h0 | h1
      · left; simp only [anc, hadd]; omega
      · right; refine ⟨by simp only [anc, hadd]; omega, ?_⟩; simp only [anc]
        have hpow : (2 : ℝ) ^ (n + ((d + 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (n + d) := by
          rw [show n + ((d + 1 : ℕ) : ℤ) = (n + d) + 1 by omega, zpow_two_succ]
        have htwo : ((a / 2 + 1 : ℤ) : ℝ) * 2 = ((a + 1 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : (a / 2 + 1) * 2 = a + 1)
        rw [hpow, ← mul_assoc, htwo, hpt]

lemma dyadicI_subset_anc (d : ℕ) (n k : ℤ) : dyadicI n k ⊆ dyadicI (n + d) (anc d k) := by
  induction d with
  | zero => simp [anc]
  | succ d ih =>
    exact (ih.trans (dyadicI_subset_parent _ _)).trans_eq (by simp [anc, add_assoc])

lemma dyadicI_subset_iff_anc {n m k j : ℤ} (hnm : n ≤ m) :
    dyadicI n k ⊆ dyadicI m j ↔ anc (m - n).toNat k = j := by
  have hbase : dyadicI n k ⊆ dyadicI m (anc (m - n).toNat k) := by
    have h := dyadicI_subset_anc (m - n).toNat n k
    rwa [show n + ((m - n).toNat : ℤ) = m by omega] at h
  refine ⟨fun hsub ↦ ?_, fun h ↦ h ▸ hbase⟩
  have hmem : (k : ℝ) * (2 : ℝ) ^ n ∈ dyadicI n k :=
    ⟨le_rfl, by push_cast; nlinarith [zpow_two_pos n]⟩
  by_contra hne
  exact Set.disjoint_left.mp (dyadicI_disjoint_of_ne hne) (hbase hmem) (hsub hmem)

lemma dyadicI_subset_or_disjoint {n m k j : ℤ} (hnm : n ≤ m) :
    dyadicI n k ⊆ dyadicI m j ∨ Disjoint (dyadicI n k) (dyadicI m j) := by
  by_cases h : anc (m - n).toNat k = j
  · exact Or.inl ((dyadicI_subset_iff_anc hnm).2 h)
  · have hbase : dyadicI n k ⊆ dyadicI m (anc (m - n).toNat k) := by
      have hsub := dyadicI_subset_anc (m - n).toNat n k
      rwa [show n + ((m - n).toNat : ℤ) = m by omega] at hsub
    exact Or.inr ((dyadicI_disjoint_of_ne h).mono_left hbase)

lemma mem_descFinset_iff (n₀ k₀ : ℤ) (d : ℕ) (p : ℤ × ℤ) :
    p ∈ descFinset n₀ k₀ d ↔ n₀ - d ≤ p.1 ∧ p.1 ≤ n₀ ∧ dyadicI p.1 p.2 ⊆ dyadicI n₀ k₀ := by
  induction d generalizing n₀ k₀ with
  | zero =>
    simp only [descFinset, Finset.mem_singleton, Nat.cast_zero, sub_zero]
    refine ⟨by rintro rfl; exact ⟨le_rfl, le_rfl, Subset.rfl⟩, fun ⟨h1, h2, hsub⟩ ↦ ?_⟩
    have hp1 : p.1 = n₀ := le_antisymm h2 h1
    exact Prod.ext hp1 (by simpa [hp1, anc] using (dyadicI_subset_iff_anc h2).1 hsub)
  | succ d ih =>
    simp only [descFinset, Finset.mem_insert, Finset.mem_union, ih]
    constructor
    · rintro (rfl | ⟨h1, h2, hsub⟩ | ⟨h1, h2, hsub⟩)
      · exact ⟨by omega, le_rfl, Subset.rfl⟩
      · exact ⟨by omega, by omega, hsub.trans (by
          simpa [sub_add_cancel, show (2 * k₀) / 2 = k₀ by omega] using
            dyadicI_subset_parent (n₀ - 1) (2 * k₀))⟩
      · exact ⟨by omega, by omega, hsub.trans (by
          simpa [sub_add_cancel, show (2 * k₀ + 1) / 2 = k₀ by omega] using
            dyadicI_subset_parent (n₀ - 1) (2 * k₀ + 1))⟩
    · rintro ⟨h1, h2, hsub⟩
      rcases eq_or_lt_of_le h2 with hp1 | hlt
      · exact Or.inl
          (Prod.ext hp1 (by simpa [hp1, anc] using (dyadicI_subset_iff_anc h2).1 hsub))
      · right; have hp1_le : p.1 ≤ n₀ - 1 := by omega
        have hanc := (dyadicI_subset_iff_anc h2).1 hsub
        rw [show (n₀ - p.1).toNat = (n₀ - 1 - p.1).toNat + 1 by omega, anc] at hanc
        rcases (by omega : anc (n₀ - 1 - p.1).toNat p.2 = 2 * k₀ ∨
            anc (n₀ - 1 - p.1).toNat p.2 = 2 * k₀ + 1) with hj | hj
        · exact Or.inl ⟨by omega, hp1_le, (dyadicI_subset_iff_anc hp1_le).2 hj⟩
        · exact Or.inr ⟨by omega, hp1_le, (dyadicI_subset_iff_anc hp1_le).2 hj⟩

lemma volume_dyadicI (n k : ℤ) : volume (dyadicI n k) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
  rw [dyadicI, Real.volume_Ico]; congr 1; push_cast; ring

end

private lemma intWhitneyT_eq_preimage (n k : ℤ) :
    intWhitneyT n k = Complex.measurableEquivRealProd ⁻¹'
      (Set.Ioo ((k : ℝ) * (2 : ℝ) ^ n) (((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ n) ×ˢ
        Set.Ioo ((2 : ℝ) ^ (n - 1)) ((2 : ℝ) ^ n)) := by
  ext z; simp [intWhitneyT, Set.mem_prod, Set.mem_Ioo, and_assoc]

public section

lemma isOpen_intWhitneyT (n k : ℤ) : IsOpen (intWhitneyT n k) := by
  rw [intWhitneyT_eq_preimage]
  exact (isOpen_Ioo.prod isOpen_Ioo).preimage Complex.equivRealProdCLM.continuous

lemma volume_whitneyT (n k : ℤ) :
    volume (whitneyT n k) = ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
  have heq : whitneyT n k = Complex.measurableEquivRealProd ⁻¹'
      (dyadicI n k ×ˢ Set.Ico ((2 : ℝ) ^ (n - 1)) ((2 : ℝ) ^ n)) := by
    ext z; simp [whitneyT, Set.mem_prod, Set.mem_Ico]
  have hmeas : MeasurableSet (dyadicI n k) := measurableSet_Ico
  rw [heq, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (hmeas.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, volume_dyadicI, Real.volume_Ico,
    ← ENNReal.ofReal_mul (zpow_two_pos n).le]
  congr 1; rw [zpow_two_pred]; ring

lemma volume_whitneyT_diff_int (n k : ℤ) : volume (whitneyT n k \ intWhitneyT n k) = 0 := by
  have hint :
      volume (intWhitneyT n k) = ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
    rw [intWhitneyT_eq_preimage, Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      show (((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ n - (k : ℝ) * (2 : ℝ) ^ n) = (2 : ℝ) ^ n by
        push_cast; ring,
      ← ENNReal.ofReal_mul (zpow_two_pos n).le]
    congr 1; rw [zpow_two_pred]; ring
  rw [measure_sdiff
      (show intWhitneyT n k ⊆ whitneyT n k from
        fun _ hz ↦ ⟨⟨hz.1.le, hz.2.1⟩, hz.2.2.1.le, hz.2.2.2⟩)
      (isOpen_intWhitneyT n k).nullMeasurableSet (by rw [hint]; exact ENNReal.ofReal_ne_top),
    volume_whitneyT, hint, tsub_self]

lemma mem_whitneyT_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    z ∈ whitneyT (⌊Real.log z.im / Real.log 2⌋ + 1)
      ⌊z.re / (2 : ℝ) ^ (⌊Real.log z.im / Real.log 2⌋ + 1)⌋ := by
  set n : ℤ := ⌊Real.log z.im / Real.log 2⌋ + 1
  obtain ⟨hlo, hhi⟩ := zpow_two_floor_log_bounds hz
  exact ⟨⟨(le_div_iff₀ (zpow_two_pos n)).mp (Int.floor_le _),
    by push_cast; exact (div_lt_iff₀ (zpow_two_pos n)).mp (Int.lt_floor_add_one _)⟩,
    by simpa [n] using hlo, hhi⟩

lemma measurableSet_tent (a b h : ℝ) :
    MeasurableSet {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 < z.im ∧ z.im ≤ h} := by
  have heq : {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 < z.im ∧ z.im ≤ h} =
      Complex.measurableEquivRealProd ⁻¹' (Set.Icc a b ×ˢ Set.Ioc 0 h) := by
    ext z; simp [Set.mem_prod, Set.mem_Icc, Set.mem_Ioc, and_assoc]
  rw [heq]
  exact (measurableSet_Icc.prod measurableSet_Ioc).preimage
    Complex.measurableEquivRealProd.measurable

/-! ### Section 2: Poisson Kernel, Harmonic Measure, Harnack, and Tail Bound -/

lemma poissonKernel_nonneg {z : ℂ} (hz : 0 < z.im) (t : ℝ) : 0 ≤ poissonKernel z t := by
  unfold poissonKernel; positivity

lemma poissonKernel_le {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    poissonKernel z t ≤ 1 / (Real.pi * z.im) := by
  unfold poissonKernel
  have hdiv : z.im / ((z.re - t) ^ 2 + z.im ^ 2) ≤ 1 / z.im := by
    rw [div_le_div_iff₀ (by positivity) hz]; nlinarith
  exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by ring)

lemma continuous_poissonKernel {z : ℂ} (hz : 0 < z.im) : Continuous (poissonKernel z) := by
  unfold poissonKernel
  exact continuous_const.mul (continuous_const.div
    (((continuous_const.sub continuous_id).pow 2).add continuous_const) (fun _ ↦ by positivity))

lemma integrableOn_poissonKernel {E : Set ℝ} (hE : IsCompact E) {z : ℂ} (hz : 0 < z.im) :
    IntegrableOn (poissonKernel z) E volume :=
  (continuous_poissonKernel hz).continuousOn.integrableOn_compact hE

lemma harmonicMeasure_harnack {E : Set ℝ} (hE : IsCompact E) {w₁ w₂ : ℂ}
    (h1 : 0 < w₁.im) (h2 : 0 < w₂.im) (hy1 : w₁.im ≤ 4 * w₂.im) (hy2 : w₂.im ≤ 4 * w₁.im)
    (hx : |w₁.re - w₂.re| ≤ 4 * max w₁.im w₂.im) :
    harmonicMeasure E w₂ ≤ 3000 * harmonicMeasure E w₁ := by
  unfold harmonicMeasure; rw [← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_poissonKernel hE h2)
    ((integrableOn_poissonKernel hE h1).const_mul 3000) hE.measurableSet fun t _ ↦ ?_
  unfold poissonKernel
  rw [show 3000 * ((1 / Real.pi) * (w₁.im / ((w₁.re - t) ^ 2 + w₁.im ^ 2))) =
      (1 / Real.pi) * (3000 * (w₁.im / ((w₁.re - t) ^ 2 + w₁.im ^ 2))) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have hxd : |w₁.re - w₂.re| ≤ 16 * w₂.im :=
    hx.trans (by linarith [max_le hy1 (by linarith : w₂.im ≤ 4 * w₂.im)])
  have hxsq : (w₁.re - w₂.re) ^ 2 ≤ (16 * w₂.im) ^ 2 := by
    nlinarith [sq_abs (w₁.re - w₂.re), abs_nonneg (w₁.re - w₂.re)]
  have htri : (w₁.re - t) ^ 2 ≤ 2 * (w₁.re - w₂.re) ^ 2 + 2 * (w₂.re - t) ^ 2 := by
    nlinarith [sq_nonneg ((w₁.re - w₂.re) - (w₂.re - t))]
  have hden : (w₁.re - t) ^ 2 + w₁.im ^ 2 ≤ 528 * ((w₂.re - t) ^ 2 + w₂.im ^ 2) := by nlinarith
  nlinarith [sq_nonneg (w₂.re - t), sq_nonneg w₂.im]

lemma harmonicMeasure_tail_le {E : Set ℝ} (hE : IsCompact E)
    {z : ℂ} (hz : 0 < z.im) {r : ℝ} (hr : 0 < r) :
    ∫ t in E \ Metric.closedBall z.re r, poissonKernel z t ≤ 2 * z.im / (Real.pi * r) := by
  obtain ⟨R₀, hR₀⟩ := hE.isBounded.subset_closedBall 0
  set M := max (r + 1) (|R₀| + |z.re| + 1)
  have hrM : r ≤ M := le_trans (by linarith) (le_max_left _ _)
  have hsub : E \ Metric.closedBall z.re r ⊆
      Set.Icc (z.re - M) (z.re - r) ∪ Set.Icc (z.re + r) (z.re + M) := by
    intro t ⟨htE, htB⟩
    have htR : |t| ≤ |R₀| :=
      (by simpa [Real.dist_eq] using hR₀ htE : |t| ≤ R₀).trans (le_abs_self _)
    have hgt : r < |t - z.re| := by
      rw [Metric.mem_closedBall, Real.dist_eq, not_le] at htB; exact htB
    have htri : |t - z.re| ≤ |t| + |z.re| := by
      simpa [sub_eq_add_neg] using abs_add_le t (-z.re)
    have hleM : |t - z.re| ≤ M := le_trans (by linarith) (le_max_right _ _)
    rcases lt_or_ge t z.re with hlt | hge
    · left; rw [abs_of_neg (sub_neg.mpr hlt)] at hgt hleM; exact ⟨by linarith, by linarith⟩
    · right; rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hgt hleM; exact ⟨by linarith, by linarith⟩
  have hI1 : IntegrableOn (poissonKernel z) (Set.Icc (z.re - M) (z.re - r)) volume :=
    (continuous_poissonKernel hz).continuousOn.integrableOn_compact isCompact_Icc
  have hI2 : IntegrableOn (poissonKernel z) (Set.Icc (z.re + r) (z.re + M)) volume :=
    (continuous_poissonKernel hz).continuousOn.integrableOn_compact isCompact_Icc
  have hmono : ∫ t in E \ Metric.closedBall z.re r, poissonKernel z t ≤
      (∫ t in Set.Icc (z.re - M) (z.re - r), poissonKernel z t) +
        ∫ t in Set.Icc (z.re + r) (z.re + M), poissonKernel z t := by
    rw [← setIntegral_union (Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
      measurableSet_Icc hI1 hI2]
    exact setIntegral_mono_set (hI1.union hI2)
      (ae_of_all _ (poissonKernel_nonneg hz)) hsub.eventuallySubset
  have hpiece : ∀ a b : ℝ, a ≤ b →
      ((∀ t ∈ Set.Icc a b, r ≤ t - z.re) ∨ (∀ t ∈ Set.Icc a b, r ≤ z.re - t)) →
      ∫ t in Set.Icc a b, poissonKernel z t ≤ z.im / (Real.pi * r) := fun a b hab hsep ↦ by
    have hne : ∀ t ∈ Set.Icc a b, t - z.re ≠ 0 := fun t ht ↦ by
      rcases hsep with hR | hL <;> [linarith [hR t ht]; linarith [hL t ht]]
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) / (t - z.re) ^ 2) (Set.Icc a b) :=
      continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
        (fun t ht ↦ pow_ne_zero 2 (hne t ht))
    have hinv_le : ∫ t in Set.Icc a b, (1 : ℝ) / (t - z.re) ^ 2 ≤ 1 / r := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      have hderiv : ∀ t ∈ Set.uIcc a b,
          HasDerivAt (fun u : ℝ ↦ -(u - z.re)⁻¹) (1 / (t - z.re) ^ 2) t := fun t ht ↦ by
        rw [Set.uIcc_of_le hab] at ht
        have h1 : HasDerivAt (fun u : ℝ ↦ u - z.re) 1 t := (hasDerivAt_id t).sub_const z.re
        convert (h1.inv (hne t ht)).neg using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Set.uIcc_of_le hab ▸ hcont).intervalIntegrable), one_div]
      rcases hsep with hR | hL
      · linarith [(inv_le_inv₀ (by linarith [hR a ⟨le_rfl, hab⟩]) hr).mpr (hR a ⟨le_rfl, hab⟩),
          inv_pos.mpr (by linarith [hR b ⟨hab, le_rfl⟩] : 0 < b - z.re)]
      · rw [show -(b - z.re)⁻¹ - -(a - z.re)⁻¹ = (z.re - b)⁻¹ - (z.re - a)⁻¹ by
          rw [show b - z.re = -(z.re - b) by ring, show a - z.re = -(z.re - a) by ring,
            inv_neg, inv_neg]; ring]
        linarith [(inv_le_inv₀ (by linarith [hL b ⟨hab, le_rfl⟩]) hr).mpr (hL b ⟨hab, le_rfl⟩),
          inv_pos.mpr (by linarith [hL a ⟨le_rfl, hab⟩] : 0 < z.re - a)]
    have hle := setIntegral_mono_on
      ((continuous_poissonKernel hz).continuousOn.integrableOn_compact (μ := volume) isCompact_Icc)
      ((hcont.integrableOn_compact (μ := volume) isCompact_Icc).const_mul (z.im / Real.pi))
      measurableSet_Icc fun t ht ↦ by
        unfold poissonKernel; rw [show (z.re - t) ^ 2 = (t - z.re) ^ 2 by ring]
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hz.le
          (sq_pos_of_ne_zero (hne t ht)) (by nlinarith)) (by positivity)).trans_eq (by ring)
    rw [integral_const_mul] at hle
    exact (hle.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity))).trans_eq (by ring)
  have hL := hpiece (z.re - M) (z.re - r) (by linarith) (Or.inr fun _ ht ↦ by linarith [ht.2])
  have hR := hpiece (z.re + r) (z.re + M) (by linarith) (Or.inl fun _ ht ↦ by linarith [ht.1])
  linarith [show z.im / (Real.pi * r) + z.im / (Real.pi * r) = 2 * z.im / (Real.pi * r) by ring]

lemma exists_top_scale {E : Set ℝ} (hE : IsCompact E) {α₁ : ℝ} (hα₁ : 0 < α₁) :
    ∃ Nmax : ℤ, ∀ n k : ℤ,
      (Nmax ≤ n ∨ (2 : ℝ) ^ Nmax ≤ |(k : ℝ) * (2 : ℝ) ^ n|) →
        harmonicMeasure E (whitneyPt n k) < α₁ := by
  obtain ⟨R, hR⟩ := hE.isBounded.subset_closedBall 0
  set R₀ := max (|R|) 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hE_sub : E ⊆ Set.Icc (-R₀) R₀ := fun t ht ↦
    abs_le.mp (le_trans ((by simpa [Real.dist_eq] using hR ht : |t| ≤ R).trans (le_abs_self _))
      (le_max_left _ _))
  set H := 4 * R₀ / (Real.pi * α₁)
  have hH_pos : 0 < H := by positivity
  set M := max (2 * R₀) (4 * H)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hbound : ∀ z : ℂ, 0 < z.im → (M ≤ z.im ∨ M ≤ |z.re|) →
      harmonicMeasure E z < α₁ := fun z hz hfar ↦ by
    have hconst : ∀ C : ℝ, (∀ t ∈ Set.Icc (-R₀) R₀, poissonKernel z t ≤ C) →
        harmonicMeasure E z ≤ 2 * R₀ * C := fun C hC ↦ by
      have hle := (setIntegral_mono_set
        ((continuous_poissonKernel hz).continuousOn.integrableOn_compact isCompact_Icc)
        (ae_of_all _ (poissonKernel_nonneg hz)) hE_sub.eventuallySubset).trans
        (setIntegral_mono_on
          ((continuous_poissonKernel hz).continuousOn.integrableOn_compact isCompact_Icc)
          (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
          measurableSet_Icc hC)
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)] at hle
      change harmonicMeasure E z ≤ _ at hle; linarith
    have h_large_im : H ≤ z.im → harmonicMeasure E z < α₁ := fun hzim ↦ by
      have h1 := hconst (1 / (Real.pi * z.im)) (fun t _ ↦ poissonKernel_le hz t)
      have h2 : 2 * R₀ / (Real.pi * z.im) ≤ 2 * R₀ / (Real.pi * H) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hzim Real.pi_pos.le)
      have h3 : 2 * R₀ / (Real.pi * H) = α₁ / 2 := by simp only [H]; field_simp; ring
      have h4 : 2 * R₀ * (1 / (Real.pi * z.im)) = 2 * R₀ / (Real.pi * z.im) := by ring
      linarith
    rcases le_or_gt H z.im with hzim | hzim
    · exact h_large_im hzim
    · rcases hfar with hM_im | hM_re
      · exact h_large_im (le_trans (le_trans (by linarith) (le_max_right _ _)) hM_im)
      · have hre_2R : 2 * R₀ ≤ |z.re| := le_trans (le_max_left _ _) hM_re
        have hre_4H : 4 * H ≤ |z.re| := le_trans (le_max_right _ _) hM_re
        have h1 : harmonicMeasure E z ≤ 2 * R₀ * (4 * z.im / (Real.pi * z.re ^ 2)) :=
          hconst _ fun t ht ↦ by
            have htR : |t| ≤ R₀ := abs_le.mpr ht
            have htri : |z.re| ≤ |z.re - t| + |t| := by
              simpa [sub_add_cancel] using abs_add_le (z.re - t) t
            have hsq : z.re ^ 2 / 4 ≤ (z.re - t) ^ 2 := by
              nlinarith [sq_abs z.re, sq_abs (z.re - t), abs_nonneg z.re, abs_nonneg (z.re - t)]
            unfold poissonKernel
            exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (c := z.re ^ 2 / 4) hz.le
              (by nlinarith [sq_abs z.re]) (by nlinarith)) (by positivity)).trans_eq (by ring)
        have hzsq : (4 * H) ^ 2 ≤ z.re ^ 2 := by nlinarith [sq_abs z.re, abs_nonneg z.re]
        have hstep1 :
            8 * R₀ * z.im / (Real.pi * z.re ^ 2) ≤ 8 * R₀ * H / (Real.pi * (4 * H) ^ 2) :=
          div_le_div₀ (by positivity) (by nlinarith) (by positivity)
            (mul_le_mul_of_nonneg_left hzsq Real.pi_pos.le)
        have hstep2 : 8 * R₀ * H / (Real.pi * (4 * H) ^ 2) = α₁ / 8 := by
          simp only [H]; field_simp; ring
        have hrew :
            2 * R₀ * (4 * z.im / (Real.pi * z.re ^ 2)) = 8 * R₀ * z.im / (Real.pi * z.re ^ 2) := by
          ring
        linarith
  set Nmax : ℤ := ⌊Real.log (4 * M) / Real.log 2⌋ + 1
  have h2N : 4 * M < (2 : ℝ) ^ Nmax := (zpow_two_floor_log_bounds (by positivity : 0 < 4 * M)).2
  refine ⟨Nmax, fun n k hnk ↦ hbound (whitneyPt n k) (by simp only [whitneyPt]; positivity) ?_⟩
  rcases le_or_gt Nmax n with hge | hlt
  · left; simp only [whitneyPt]; linarith [zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge]
  · right
    have hkfar := hnk.resolve_left (not_le.mpr hlt)
    have hpow : (2 : ℝ) ^ n ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ Nmax :=
      (zpow_le_zpow_right₀ (by norm_num) (by omega : n ≤ Nmax - 1)).trans (zpow_two_pred Nmax).le
    have htri := abs_add_le (((k : ℝ) + 1 / 2) * (2 : ℝ) ^ n) (-((1 / 2 : ℝ) * (2 : ℝ) ^ n))
    rw [show ((k : ℝ) + 1 / 2) * (2 : ℝ) ^ n + -((1 / 2 : ℝ) * (2 : ℝ) ^ n) =
        (k : ℝ) * (2 : ℝ) ^ n by ring,
      abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ n)] at htri
    simp only [whitneyPt]; linarith

/-! ### Section 3: Telescoping Smooth Partition of Unity -/

/-- A $C^\infty$ 1D bump supported in $(-1/4, 1)$ forming a telescoping partition of unity
$\sum_{j \in \mathbb{Z}} \mathrm{bump}(t - j) = 1$. -/
noncomputable def bump (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t + 1) - Real.smoothTransition (4 * t - 3)

/-- The smooth Whitney partition-of-unity function $\phi_{n,k}(z)$ supported near `whitneyT n k`. -/
noncomputable def phi (n k : ℤ) (z : ℂ) : ℝ :=
  bump (Real.log z.im / Real.log 2 - ((n - 1 : ℤ) : ℝ)) * bump (z.re / (2 : ℝ) ^ n - (k : ℝ))

end

private lemma contDiff_bump : ContDiff ℝ ∞ bump :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

private lemma bump_nonneg (t : ℝ) : 0 ≤ bump t :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

private lemma bump_le_one (t : ℝ) : bump t ≤ 1 := by
  unfold bump
  linarith [Real.smoothTransition.le_one (4 * t + 1), Real.smoothTransition.nonneg (4 * t - 3)]

private lemma bump_eq_zero_of_le {t : ℝ} (ht : t ≤ -1 / 4) : bump t = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

private lemma bump_eq_zero_of_ge {t : ℝ} (ht : 1 ≤ t) : bump t = 0 := by
  rw [bump, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private lemma bump_sum_pair (t : ℝ) :
    bump (t - (⌊t⌋ : ℝ)) + bump (t - ((⌊t⌋ + 1 : ℤ) : ℝ)) = 1 := by
  have h1 := Int.floor_le t; have h2 := Int.lt_floor_add_one t
  have hA : Real.smoothTransition (4 * (t - (⌊t⌋ : ℝ)) + 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hB : Real.smoothTransition (4 * (t - ((⌊t⌋ : ℝ) + 1)) - 3) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hC : 4 * (t - ((⌊t⌋ : ℝ) + 1)) + 1 = 4 * (t - (⌊t⌋ : ℝ)) - 3 := by ring
  unfold bump; push_cast; rw [hA, hB, hC]; ring

private lemma bump_eq_zero_of_ne_pair {t : ℝ} {j : ℤ} (h1 : j ≠ ⌊t⌋) (h2 : j ≠ ⌊t⌋ + 1) :
    bump (t - (j : ℝ)) = 0 := by
  rcases (by omega : j ≤ ⌊t⌋ - 1 ∨ ⌊t⌋ + 2 ≤ j) with hle | hge
  · have : (j : ℝ) ≤ (⌊t⌋ : ℝ) - 1 := by exact_mod_cast hle
    exact bump_eq_zero_of_ge (by linarith [Int.floor_le t])
  · have : (⌊t⌋ : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hge
    exact bump_eq_zero_of_le (by linarith [Int.lt_floor_add_one t])

public section

lemma exists_deriv_bump_bound : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv bump t| ≤ M := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_bump.continuous_deriv (by simp)).continuousOn (s := Set.Icc (-1 : ℝ) 2))
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc (-1 : ℝ) 2
  · exact (by simpa [Real.norm_eq_abs] using hC₀ t ht : |deriv bump t| ≤ C₀).trans (le_max_left _ _)
  · have hev : bump =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · exact Filter.mem_of_superset (Iio_mem_nhds (by linarith : t < -1 / 4))
          (fun _ hu ↦ bump_eq_zero_of_le (le_of_lt hu))
      · exact Filter.mem_of_superset (Ioi_mem_nhds (by linarith : 1 < t))
          (fun _ hu ↦ bump_eq_zero_of_ge (le_of_lt hu))
    have hzero : deriv bump t = 0 := by simpa using hev.deriv_eq
    rw [hzero, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)

lemma phi_nonneg (n k : ℤ) (z : ℂ) : 0 ≤ phi n k z :=
  mul_nonneg (bump_nonneg _) (bump_nonneg _)

lemma phi_support_bounds {n k : ℤ} {z : ℂ} (hz : 0 < z.im) (hphi : phi n k z ≠ 0) :
    (1 / 4 : ℝ) * (2 : ℝ) ^ n < z.im ∧ z.im < (2 : ℝ) ^ n ∧
    ((k : ℝ) - 1 / 4) * (2 : ℝ) ^ n < z.re ∧ z.re < ((k : ℝ) + 1) * (2 : ℝ) ^ n := by
  have hsupp : ∀ t : ℝ, bump t ≠ 0 → -1 / 4 < t ∧ t < 1 := fun t ht ↦
    ⟨by by_contra h; exact ht (bump_eq_zero_of_le (not_lt.mp h)),
     by by_contra h; exact ht (bump_eq_zero_of_ge (not_lt.mp h))⟩
  obtain ⟨h1l, h1u⟩ := hsupp (Real.log z.im / Real.log 2 - ((n - 1 : ℤ) : ℝ))
    (fun h ↦ hphi (by rw [phi, h, zero_mul]))
  obtain ⟨h2l, h2u⟩ := hsupp (z.re / (2 : ℝ) ^ n - (k : ℝ))
    (fun h ↦ hphi (by rw [phi, h, mul_zero]))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); have hpos := zpow_two_pos n
  push_cast at h1l h1u
  refine ⟨?_, ?_, (lt_div_iff₀ hpos).mp (by linarith), (div_lt_iff₀ hpos).mp (by linarith)⟩
  · have hexp : (2 : ℝ) ^ (n - 2) < z.im := by
      rw [zpow_two_eq_exp, ← Real.exp_log hz]
      exact Real.exp_lt_exp.mpr ((lt_div_iff₀ hlog2).mp (by push_cast; linarith))
    have h4 : (2 : ℝ) ^ (n - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ n := by
      rw [show n - 2 = (n - 1) - 1 by omega, zpow_two_pred, zpow_two_pred]; ring
    linarith
  · rw [zpow_two_eq_exp, ← Real.exp_log hz]
    exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp (by linarith))

lemma phi_support_harnack {E : Set ℝ} (hE : IsCompact E) {n k : ℤ} {z : ℂ}
    (hz : 0 < z.im) (hphi : phi n k z ≠ 0) :
    harmonicMeasure E z ≤ 3000 * harmonicMeasure E (whitneyPt n k) ∧
      harmonicMeasure E (whitneyPt n k) ≤ 3000 * harmonicMeasure E z := by
  obtain ⟨hy1, hy2, hx1, hx2⟩ := phi_support_bounds hz hphi; set w := whitneyPt n k
  have hw_im : 0 < w.im := by simp only [w, whitneyPt]; positivity
  have h1 : z.im ≤ 4 * w.im := by simp only [w, whitneyPt]; linarith
  have h2 : w.im ≤ 4 * z.im := by simp only [w, whitneyPt]; linarith
  have hdx : |z.re - w.re| ≤ 4 * max z.im w.im :=
    (show |z.re - w.re| ≤ w.im by
      simp only [w, whitneyPt]; rw [abs_le]; exact ⟨by linarith, by linarith⟩).trans
      (by linarith [le_max_right z.im w.im])
  exact ⟨harmonicMeasure_harnack hE hw_im hz h2 h1 (by rw [abs_sub_comm, max_comm]; exact hdx),
    harmonicMeasure_harnack hE hz hw_im h1 h2 hdx⟩

lemma contDiffAt_phi (n k : ℤ) {z : ℂ} (hz : 0 < z.im) : ContDiffAt ℝ ∞ (phi n k) z :=
  (contDiff_bump.contDiffAt.comp z ((((Real.contDiffAt_log.2 hz.ne').comp z
    Complex.imCLM.contDiff.contDiffAt).div_const _).sub contDiffAt_const)).mul
    (contDiff_bump.contDiffAt.comp z
      ((Complex.reCLM.contDiff.contDiffAt.div_const _).sub contDiffAt_const))

lemma norm_fderiv_phi_le {M : ℝ} (hM : ∀ t, |deriv bump t| ≤ M) (hM_nn : 0 ≤ M)
    {n₀ n k : ℤ} (hn : n₀ ≤ n) {z : ℂ} (hz : (2 : ℝ) ^ (n₀ - 1) < z.im) :
    ‖fderiv ℝ (phi n k) z‖ ≤ M * (1 + 2 / Real.log 2) * (2 : ℝ) ^ (-n₀) := by
  have hz_pos : 0 < z.im := lt_trans (zpow_two_pos _) hz
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f1 : ℝ → ℝ := fun y ↦ bump (Real.log y / Real.log 2 - ((n - 1 : ℤ) : ℝ))
  let f2 : ℝ → ℝ := fun x ↦ bump (x / (2 : ℝ) ^ n - (k : ℝ))
  have hf1_d : HasDerivAt f1 (deriv bump (Real.log z.im / Real.log 2 - ((n - 1 : ℤ) : ℝ)) *
      (z.im⁻¹ / Real.log 2)) z.im :=
    (contDiff_bump.differentiable (by simp) _).hasDerivAt.comp z.im
      (((Real.hasDerivAt_log hz_pos.ne').div_const _).sub_const _)
  have hf2_d :
      HasDerivAt f2 (deriv bump (z.re / (2 : ℝ) ^ n - (k : ℝ)) * ((2 : ℝ) ^ n)⁻¹) z.re :=
    (contDiff_bump.differentiable (by simp) _).hasDerivAt.comp z.re
      (by simpa [one_div] using ((hasDerivAt_id z.re).div_const ((2 : ℝ) ^ n)).sub_const ((k : ℝ)))
  have hprod : HasFDerivAt (phi n k) _ z :=
    (hf1_d.comp_hasFDerivAt z Complex.imCLM.hasFDerivAt).mul
      (hf2_d.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt)
  rw [hprod.fderiv]
  have him_norm : ‖Complex.imCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun w ↦ by simpa using Complex.abs_im_le_norm w)
  have hre_norm : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun w ↦ by simpa using Complex.abs_re_le_norm w)
  have hinv_im : z.im⁻¹ ≤ 2 * (2 : ℝ) ^ (-n₀) := by
    rw [zpow_two_pred] at hz; rw [zpow_neg, inv_le_iff_one_le_mul₀ hz_pos]
    have := inv_mul_cancel₀ (zpow_two_pos n₀).ne'; nlinarith [inv_pos.mpr (zpow_two_pos n₀)]
  have hinv_n : ((2 : ℝ) ^ n)⁻¹ ≤ (2 : ℝ) ^ (-n₀) := by
    rw [← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  set L₁ := (deriv bump (Real.log z.im / Real.log 2 - ((n - 1 : ℤ) : ℝ)) *
    (z.im⁻¹ / Real.log 2)) • Complex.imCLM
  set L₂ := (deriv bump (z.re / (2 : ℝ) ^ n - (k : ℝ)) * ((2 : ℝ) ^ n)⁻¹) • Complex.reCLM
  have hL1 : ‖L₁‖ ≤ M * (2 / Real.log 2) * (2 : ℝ) ^ (-n₀) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < z.im⁻¹ / Real.log 2)]
    exact (show |deriv bump _| * (z.im⁻¹ / Real.log 2) * ‖Complex.imCLM‖ ≤
      M * (2 * (2 : ℝ) ^ (-n₀) / Real.log 2) * 1 by gcongr; exact hM _).trans_eq (by ring)
  have hL2 : ‖L₂‖ ≤ M * (2 : ℝ) ^ (-n₀) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (zpow_two_pos n))]
    exact (show |deriv bump _| * ((2 : ℝ) ^ n)⁻¹ * ‖Complex.reCLM‖ ≤
      M * (2 : ℝ) ^ (-n₀) * 1 by gcongr; exact hM _).trans_eq (by ring)
  calc ‖f1 z.im • L₂ + f2 z.re • L₁‖
      ≤ ‖f1 z.im • L₂‖ + ‖f2 z.re • L₁‖ := norm_add_le _ _
    _ = f1 z.im * ‖L₂‖ + f2 z.re * ‖L₁‖ := by
        rw [norm_smul (f1 z.im), norm_smul (f2 z.re), Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (bump_nonneg _), abs_of_nonneg (bump_nonneg _)]
    _ ≤ 1 * (M * (2 : ℝ) ^ (-n₀)) + 1 * (M * (2 / Real.log 2) * (2 : ℝ) ^ (-n₀)) :=
        add_le_add (mul_le_mul (bump_le_one _) hL2 (norm_nonneg _) zero_le_one)
          (mul_le_mul (bump_le_one _) hL1 (norm_nonneg _) zero_le_one)
    _ = M * (1 + 2 / Real.log 2) * (2 : ℝ) ^ (-n₀) := by ring

lemma phi_eq_zero_of_not_mem_active {z : ℂ} {p : ℤ × ℤ} (hp : p ∉ activeFinset z) :
    phi p.1 p.2 z = 0 := by
  by_cases hn :
      p.1 = ⌊Real.log z.im / Real.log 2⌋ + 1 ∨ p.1 = ⌊Real.log z.im / Real.log 2⌋ + 2
  · have hk : p.2 ≠ ⌊z.re / (2 : ℝ) ^ p.1⌋ ∧ p.2 ≠ ⌊z.re / (2 : ℝ) ^ p.1⌋ + 1 := by
      constructor <;> intro heq <;> apply hp <;> simp only [activeFinset, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton]
      · exact ⟨p.1, hn, Or.inl (Prod.ext rfl heq)⟩
      · exact ⟨p.1, hn, Or.inr (Prod.ext rfl heq)⟩
    rw [phi, bump_eq_zero_of_ne_pair hk.1 hk.2, mul_zero]
  · push Not at hn
    rw [phi, bump_eq_zero_of_ne_pair (by omega : p.1 - 1 ≠ ⌊Real.log z.im / Real.log 2⌋)
      (by omega : p.1 - 1 ≠ ⌊Real.log z.im / Real.log 2⌋ + 1), zero_mul]

lemma sum_phi_active (z : ℂ) : ∑ p ∈ activeFinset z, phi p.1 p.2 z = 1 := by
  set m := ⌊Real.log z.im / Real.log 2⌋
  have hdisj : Disjoint
      ({(m + 1, ⌊z.re / (2 : ℝ) ^ (m + 1)⌋),
        (m + 1, ⌊z.re / (2 : ℝ) ^ (m + 1)⌋ + 1)} : Finset (ℤ × ℤ))
      ({(m + 2, ⌊z.re / (2 : ℝ) ^ (m + 2)⌋),
        (m + 2, ⌊z.re / (2 : ℝ) ^ (m + 2)⌋ + 1)} : Finset (ℤ × ℤ)) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;> have := congrArg Prod.fst h <;> omega
  have hpair : ∀ n : ℤ, ∑ p ∈ ({(n, ⌊z.re / (2 : ℝ) ^ n⌋),
      (n, ⌊z.re / (2 : ℝ) ^ n⌋ + 1)} : Finset (ℤ × ℤ)), phi p.1 p.2 z =
      bump (Real.log z.im / Real.log 2 - ((n - 1 : ℤ) : ℝ)) := fun n ↦ by
    rw [Finset.sum_pair (fun h ↦ by have := congrArg Prod.snd h; omega)]
    simp only [phi, ← mul_add, bump_sum_pair, mul_one]
  dsimp only [activeFinset]
  rw [Finset.biUnion_insert, Finset.singleton_biUnion, Finset.sum_union hdisj,
    hpair (m + 1), hpair (m + 2), show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega]
  exact bump_sum_pair _

lemma activeFinset_eq_on_intWhitneyT {n₀ k₀ : ℤ} {z : ℂ} (hz : z ∈ intWhitneyT n₀ k₀) :
    activeFinset z = {(n₀, k₀), (n₀, k₀ + 1), (n₀ + 1, k₀ / 2), (n₀ + 1, k₀ / 2 + 1)} := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hzim : 0 < z.im := lt_trans (zpow_two_pos _) hz.2.2.1
  have hm : ⌊Real.log z.im / Real.log 2⌋ = n₀ - 1 := by
    rw [Int.floor_eq_iff]; refine ⟨(le_div_iff₀ hlog2).2 ?_, (div_lt_iff₀ hlog2).2 ?_⟩
    · have h1 := Real.log_lt_log (zpow_two_pos _) hz.2.2.1
      rw [zpow_two_eq_exp, Real.log_exp] at h1; exact h1.le
    · have h2 := Real.log_lt_log hzim hz.2.2.2
      rw [zpow_two_eq_exp, Real.log_exp] at h2
      rwa [show (((n₀ - 1 : ℤ) : ℝ) + 1) = (n₀ : ℝ) by push_cast; ring]
  have hk0 : ⌊z.re / (2 : ℝ) ^ n₀⌋ = k₀ := by
    rw [Int.floor_eq_iff]
    have h2 : z.re < ((k₀ : ℝ) + 1) * (2 : ℝ) ^ n₀ := by
      have := hz.2.1; push_cast at this; exact this
    exact ⟨(le_div_iff₀ (zpow_two_pos n₀)).2 hz.1.le, (div_lt_iff₀ (zpow_two_pos n₀)).2 h2⟩
  have hk1 : ⌊z.re / (2 : ℝ) ^ (n₀ + 1)⌋ = k₀ / 2 := by
    rw [Int.floor_eq_iff]
    have h1 : (2 : ℝ) * ((k₀ / 2 : ℤ) : ℝ) ≤ (k₀ : ℝ) := by
      exact_mod_cast (by omega : 2 * (k₀ / 2) ≤ k₀)
    have h2 : ((k₀ + 1 : ℤ) : ℝ) ≤ (2 : ℝ) * (((k₀ / 2 : ℤ) : ℝ) + 1) := by
      exact_mod_cast (by omega : k₀ + 1 ≤ 2 * (k₀ / 2 + 1))
    exact ⟨(le_div_iff₀ (zpow_two_pos (n₀ + 1))).2
        (by rw [zpow_two_succ]; nlinarith [hz.1, zpow_two_pos n₀]),
      (div_lt_iff₀ (zpow_two_pos (n₀ + 1))).2
        (by rw [zpow_two_succ]; nlinarith [hz.2.1, zpow_two_pos n₀])⟩
  dsimp only [activeFinset]
  rw [hm, show n₀ - 1 + 1 = n₀ by omega, show n₀ - 1 + 2 = n₀ + 1 by omega,
    Finset.biUnion_insert, Finset.singleton_biUnion, hk0, hk1]
  ext p; simp [or_left_comm]

end

end Complex.Denjoy
