module

public import PaperLib.NumberTheory.Discrepancy.FourierRKHS
public import PaperLib.NumberTheory.Discrepancy.Sequence
public import PaperLib.Optimization.Convex.ParametricStability.Basic

import Mathlib.MeasureTheory.Integral.Pi

/-!
# $L_2$ Equidistribution Criteria, Centred Regular Grids, and Radical-Inverse Shifts

Unconditional $L_2$ and diaphony characterizations of uniform distribution in $[0, 1]^d$,
Niederreiter's one-dimensional monotone $L_2$ star discrepancy identity and optimal centred regular
grid, and self-similar block-shift, digit-expansion, and symmetrized van der Corput identities for
base-$b$ radical inversion.

## Main declarations

* `Optimization.argminOn_congr_add_const`, `Optimization.argminOn_comp_strictMonoOn`: invariance of
  the global minimizer set `Optimization.argminOn` under additive shifts and strictly monotone
  post-compositions.
* `NumberTheory.Discrepancy.seqL2StarDiscrepancy`,
  `NumberTheory.Discrepancy.seqL2ExtremeDiscrepancy`,
  `NumberTheory.Discrepancy.seqL2PeriodicDiscrepancy`,
  `NumberTheory.Discrepancy.l2PeriodicDiscrepancy_le_two_pow_mul_linfExtremeDiscrepancy`,
  `NumberTheory.Discrepancy.seqL2PeriodicDiscrepancy_le_two_pow_mul_seqExtremeDiscrepancy`:
  normalized sequence $L_2$ discrepancies and the $2^d$ periodic-to-extreme domination bound.
* `NumberTheory.Discrepancy.isUniformlyDistributedCube_l2_tfae`,
  `NumberTheory.Discrepancy.isUniformlyDistributedCube_iff_tendsto_seqL2StarDiscrepancy`,
  `NumberTheory.Discrepancy.isUniformlyDistributedCube_iff_tendsto_seqL2ExtremeDiscrepancy`,
  `NumberTheory.Discrepancy.isUniformlyDistributedCube_iff_tendsto_seqL2PeriodicDiscrepancy`,
  `NumberTheory.Discrepancy.isUniformlyDistributedCube_iff_tendsto_diaphony`:
  six-way unconditional equivalence between uniform distribution in $[0, 1]^d$ and vanishing
  normalized $L_\infty$ and $L_2$ discrepancies, plus equivalence with vanishing diaphony on
  $[0, 1)^d$.
* `NumberTheory.Discrepancy.centeredRegularGrid`,
  `NumberTheory.Discrepancy.centeredRegularGridSet`,
  `NumberTheory.Discrepancy.l2StarDiscrepancySq_one_of_monotone`,
  `NumberTheory.Discrepancy.twelfth_le_l2StarDiscrepancySq_one`,
  `NumberTheory.Discrepancy.l2StarDiscrepancySq_centeredRegularGrid`,
  `NumberTheory.Discrepancy.l2StarDiscrepancySq_one_eq_twelfth_iff_of_monotone`,
  `NumberTheory.Discrepancy.l2StarDiscrepancySq_one_eq_twelfth_iff`,
  `NumberTheory.Discrepancy.argminOn_l2StarDiscrepancy_one_monotone`:
  centred regular grid $\Gamma_N$, Niederreiter's one-dimensional monotone $L_2$ formula, universal
  $1/12$ lower bound, and global minimizer characterization.
* `NumberTheory.Discrepancy.radicalInverse_mul_pow_add`,
  `NumberTheory.Discrepancy.radicalInverse_mul_pow`,
  `NumberTheory.Discrepancy.radicalInverse_pow`,
  `NumberTheory.Discrepancy.image_range_radicalInverse_pow`,
  `NumberTheory.Discrepancy.sum_range_radicalInverse_pow`,
  `NumberTheory.Discrepancy.radicalInverse_eq_sum_digits`,
  `NumberTheory.Discrepancy.vanDerCorput`,
  `NumberTheory.Discrepancy.symmVanDerCorput`:
  block-shift, scaling, block-bijection, and finite digit-sum identities for $\phi_b$, together
  with the base-$2$ van der Corput and symmetrized van der Corput sequences.
-/

@[expose] public section

open MeasureTheory Set Filter
open PaperLib.MeasureTheory PaperLib.Optimization
open scoped BigOperators ENNReal

namespace Optimization

/-- Adding a real constant to an objective leaves `Optimization.argminOn` unchanged. -/
theorem argminOn_congr_add_const {α : Type*} (M : Set α) (f : α → ℝ) (c : ℝ) :
    argminOn M (fun x ↦ f x + c) = argminOn M f := by
  ext x; simp [mem_argminOn_iff]

/-- Post-composing an objective into a linear order with a function strictly monotone on a superset
of `f '' M` leaves `Optimization.argminOn` unchanged. -/
theorem argminOn_comp_strictMonoOn {α β γ : Type*} [LinearOrder β] [Preorder γ]
    {M : Set α} {f : α → β} {g : β → γ} {s : Set β}
    (hfs : ∀ x ∈ M, f x ∈ s) (hg : StrictMonoOn g s) :
    argminOn M (g ∘ f) = argminOn M f := by
  ext x
  simp only [mem_argminOn_iff, Function.comp_apply]
  exact and_congr_right fun hx ↦ forall₂_congr fun y hy ↦ hg.le_iff_le (hfs x hx) (hfs y hy)

end Optimization

open Optimization

namespace NumberTheory.Discrepancy

/-! ### 1. Normalized Sequence $L_2$ Discrepancies -/

/-- Normalized sequence $L_2$ star discrepancy $N^{-1} L_{2, N}(\omega_1, \dots, \omega_N)$. -/
noncomputable def seqL2StarDiscrepancy {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) : ℝ :=
  l2StarDiscrepancy (seqPrefix ω N) / (N : ℝ)

theorem seqL2StarDiscrepancy_def {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqL2StarDiscrepancy ω N = l2StarDiscrepancy (seqPrefix ω N) / (N : ℝ) := rfl

/-- Normalized sequence $L_2$ extreme discrepancy
$N^{-1} L_{2, N}^{\mathrm{extr}}(\omega_1, \dots, \omega_N)$. -/
noncomputable def seqL2ExtremeDiscrepancy {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) : ℝ :=
  l2ExtremeDiscrepancy (seqPrefix ω N) / (N : ℝ)

theorem seqL2ExtremeDiscrepancy_def {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqL2ExtremeDiscrepancy ω N = l2ExtremeDiscrepancy (seqPrefix ω N) / (N : ℝ) := rfl

/-- Normalized sequence $L_2$ periodic discrepancy
$N^{-1} L_{2, N}^{\mathrm{per}}(\omega_1, \dots, \omega_N)$. -/
noncomputable def seqL2PeriodicDiscrepancy {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) : ℝ :=
  l2PeriodicDiscrepancy (seqPrefix ω N) / (N : ℝ)

theorem seqL2PeriodicDiscrepancy_def {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqL2PeriodicDiscrepancy ω N = l2PeriodicDiscrepancy (seqPrefix ω N) / (N : ℝ) := rfl

@[simp, grind =] theorem seqL2StarDiscrepancy_zero {d : ℕ} (ω : ℕ → Fin d → ℝ) :
    seqL2StarDiscrepancy ω 0 = 0 := by simp [seqL2StarDiscrepancy_def]

@[simp, grind =] theorem seqL2ExtremeDiscrepancy_zero {d : ℕ} (ω : ℕ → Fin d → ℝ) :
    seqL2ExtremeDiscrepancy ω 0 = 0 := by simp [seqL2ExtremeDiscrepancy_def]

@[simp, grind =] theorem seqL2PeriodicDiscrepancy_zero {d : ℕ} (ω : ℕ → Fin d → ℝ) :
    seqL2PeriodicDiscrepancy ω 0 = 0 := by simp [seqL2PeriodicDiscrepancy_def]

/-- Nonnegativity of `seqL2StarDiscrepancy`. -/
theorem seqL2StarDiscrepancy_nonneg {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    0 ≤ seqL2StarDiscrepancy ω N :=
  div_nonneg (l2StarDiscrepancy_nonneg _) (Nat.cast_nonneg N)

/-- Nonnegativity of `seqL2ExtremeDiscrepancy`. -/
theorem seqL2ExtremeDiscrepancy_nonneg {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    0 ≤ seqL2ExtremeDiscrepancy ω N :=
  div_nonneg (l2ExtremeDiscrepancy_nonneg _) (Nat.cast_nonneg N)

/-- Nonnegativity of `seqL2PeriodicDiscrepancy`. -/
theorem seqL2PeriodicDiscrepancy_nonneg {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    0 ≤ seqL2PeriodicDiscrepancy ω N :=
  div_nonneg (l2PeriodicDiscrepancy_nonneg _) (Nat.cast_nonneg N)

/-- Normalized $L_2$ star discrepancy never exceeds normalized $L_\infty$ star discrepancy. -/
theorem seqL2StarDiscrepancy_le_seqStarDiscrepancy {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqL2StarDiscrepancy ω N ≤ seqStarDiscrepancy ω N :=
  div_le_div_of_nonneg_right (l2StarDiscrepancy_le_linfStarDiscrepancy _) (Nat.cast_nonneg N)

/-- Normalized $L_2$ extreme discrepancy never exceeds normalized $L_\infty$ extreme discrepancy. -/
theorem seqL2ExtremeDiscrepancy_le_seqExtremeDiscrepancy {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqL2ExtremeDiscrepancy ω N ≤ seqExtremeDiscrepancy ω N :=
  div_le_div_of_nonneg_right (l2ExtremeDiscrepancy_le_linfExtremeDiscrepancy _) (Nat.cast_nonneg N)

/-- Normalized $L_2$ extreme discrepancy never exceeds normalized $L_2$ periodic discrepancy. -/
theorem seqL2ExtremeDiscrepancy_le_periodic {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqL2ExtremeDiscrepancy ω N ≤ seqL2PeriodicDiscrepancy ω N :=
  div_le_div_of_nonneg_right (l2ExtremeDiscrepancy_le_periodic _) (Nat.cast_nonneg N)

/-! ### 2. Periodic Box Decomposition and $L_2^{\mathrm{per}} \le 2^d D_N$ -/

/-- Decomposing each coordinate of `periodicBox x y` ($x, y \in [0, 1)^d$) into at most two
disjoint half-open intervals bounds $|\Delta(\mathcal{P}, B(x, y))|$ by
$2^d D_N(\mathcal{P})$. -/
theorem abs_localDiscrepancy_periodicBox_le {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {x y : Fin d → ℝ} (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    |localDiscrepancy P (periodicBox x y)| ≤ (2 : ℝ) ^ d * linfExtremeDiscrepancy P := by
  let lo (b : Bool) (i : Fin d) : ℝ := if b then 0 else x i
  let hi (b : Bool) (i : Fin d) : ℝ :=
    if x i < y i then (if b then 0 else y i) else (if b then y i else 1)
  let pieceBox (b : Fin d → Bool) : Set (Fin d → ℝ) :=
    axisBox (fun i ↦ lo (b i) i) (fun i ↦ hi (b i) i)
  have hlo_mem (b : Bool) (i : Fin d) : 0 ≤ lo b i ∧ lo b i ≤ 1 := by
    have hxi := mem_unitCube.mp hx i
    cases b <;> simp [lo, hxi.1, hxi.2.le]
  have hhi_mem (b : Bool) (i : Fin d) : 0 ≤ hi b i ∧ hi b i ≤ 1 := by
    have hyi := mem_unitCube.mp hy i
    dsimp only [hi]; split_ifs <;> simp [hyi.1, hyi.2.le]
  have hlohi (b : Bool) (i : Fin d) : lo b i ≤ hi b i := by
    have hxi := mem_unitCube.mp hx i; have hyi := mem_unitCube.mp hy i
    cases b <;> dsimp only [lo, hi] <;> split_ifs with hlt <;> linarith [hxi.2, hyi.1]
  have h1d_disj (i : Fin d) :
      Disjoint (Set.Ico (lo false i) (hi false i)) (Set.Ico (lo true i) (hi true i)) := by
    by_cases hlt : x i < y i
    · simp [lo, hi, hlt]
    · simp only [lo, hi, hlt, Bool.false_eq_true, ↓reduceIte]
      exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ hlt (hz1.1.trans_lt hz2.2)
  have h1d_union (i : Fin d) :
      Set.Ico (lo false i) (hi false i) ∪ Set.Ico (lo true i) (hi true i) =
        periodicIco (x i) (y i) := by
    rw [periodicIco_def]; by_cases hlt : x i < y i <;> simp [lo, hi, hlt]
  have hdisj : ((Finset.univ : Finset (Fin d → Bool)) : Set (Fin d → Bool)).PairwiseDisjoint
      pieceBox := by
    intro b₁ _ b₂ _ hne
    obtain ⟨i, hi_ne⟩ : ∃ i, b₁ i ≠ b₂ i := by
      by_contra h; push Not at h; exact hne (funext h)
    refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    have h1 := mem_axisBox.mp hz1 i; have h2 := mem_axisBox.mp hz2 i
    cases hb₁ : b₁ i <;> cases hb₂ : b₂ i
    · exact hi_ne (hb₁.trans hb₂.symm)
    · rw [hb₁] at h1; rw [hb₂] at h2
      exact Set.disjoint_left.mp (h1d_disj i) h1 h2
    · rw [hb₁] at h1; rw [hb₂] at h2
      exact Set.disjoint_left.mp (h1d_disj i).symm h1 h2
    · exact hi_ne (hb₁.trans hb₂.symm)
  have hunion : (⋃ b ∈ (Finset.univ : Finset (Fin d → Bool)), pieceBox b) = periodicBox x y := by
    ext z; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, pieceBox, mem_axisBox,
      mem_periodicBox, ← h1d_union, Set.mem_union]
    refine ⟨fun ⟨b, hb⟩ i ↦ ?_, fun hz ↦ ?_⟩
    · cases hbi : b i
      · exact Or.inl (hbi ▸ hb i)
      · exact Or.inr (hbi ▸ hb i)
    · refine ⟨fun i ↦ if z i ∈ Set.Ico (lo false i) (hi false i) then false else true, fun i ↦ ?_⟩
      by_cases hzf : z i ∈ Set.Ico (lo false i) (hi false i)
      · simp [hzf]
      · simpa [hzf] using (hz i).resolve_left hzf
  have hcnt : (pointCount P (periodicBox x y) : ℝ) =
      ∑ b : Fin d → Bool, (pointCount P (pieceBox b) : ℝ) := by
    simp_rw [cast_pointCount_eq_sum_indicator]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← hunion]
    by_cases hk : P k ∈ ⋃ b ∈ (Finset.univ : Finset (Fin d → Bool)), pieceBox b
    · obtain ⟨b₀, _, hkb₀⟩ := Set.mem_iUnion₂.mp hk
      rw [Set.indicator_of_mem hk, Finset.sum_eq_single b₀
        (fun b hb hne ↦ Set.indicator_of_notMem
          (fun hkb ↦ Set.disjoint_left.mp
            (hdisj (Finset.mem_coe.mpr hb) (Finset.mem_coe.mpr (Finset.mem_univ b₀)) hne)
            hkb hkb₀) _)
        (fun h ↦ (h (Finset.mem_univ b₀)).elim)]
      exact (Set.indicator_of_mem hkb₀ _).symm
    · rw [Set.indicator_of_notMem hk, Finset.sum_eq_zero]
      exact fun b hb ↦ Set.indicator_of_notMem (fun hkb ↦ hk (Set.mem_biUnion hb hkb)) _
  have hvol : volume.real (periodicBox x y) = ∑ b : Fin d → Bool, volume.real (pieceBox b) := by
    have hp_sub : periodicBox x y ⊆ unitCube d := fun z hz ↦ mem_unitCube.mpr fun i ↦ by
      have hzi := mem_periodicBox.mp hz i; rw [← h1d_union i] at hzi
      rcases hzi with hzi | hzi
      · exact ⟨(hlo_mem false i).1.trans hzi.1,
          hzi.2.trans_le (by dsimp only [hi]; split_ifs <;> linarith [(mem_unitCube.mp hy i).2])⟩
      · exact ⟨(hlo_mem true i).1.trans hzi.1,
          hzi.2.trans_le (by dsimp only [hi]; split_ifs <;> linarith [(mem_unitCube.mp hy i).2])⟩
    have hp_lt : volume (periodicBox x y) < ⊤ :=
      (measure_mono hp_sub).trans_lt (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
    rw [← hunion, measureReal_def, measure_biUnion_finset hdisj
      (fun _ _ ↦ measurableSet_axisBox _ _), ENNReal.toReal_sum]
    · rfl
    · exact fun b hb ↦
        ((measure_mono (fun _ hz ↦ hunion ▸ Set.mem_biUnion hb hz)).trans_lt hp_lt).ne
  have hloc : localDiscrepancy P (periodicBox x y) =
      ∑ b : Fin d → Bool, localDiscrepancy P (pieceBox b) := by
    rw [localDiscrepancy_def, hcnt, hvol, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rfl
  rw [hloc]
  calc |∑ b : Fin d → Bool, localDiscrepancy P (pieceBox b)|
      ≤ ∑ b : Fin d → Bool, |localDiscrepancy P (pieceBox b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin d → Bool, linfExtremeDiscrepancy P :=
        Finset.sum_le_sum fun b _ ↦ abs_localDiscrepancy_le_linfExtremeDiscrepancy P
          ⟨fun i ↦ (hlo_mem (b i) i).1, fun i ↦ (hlo_mem (b i) i).2⟩
          ⟨fun i ↦ (hhi_mem (b i) i).1, fun i ↦ (hhi_mem (b i) i).2⟩
          (fun i ↦ hlohi (b i) i)
    _ = (2 : ℝ) ^ d * linfExtremeDiscrepancy P := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private lemma setIntegral_le_const_unitCube {d : ℕ} {f : (Fin d → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x ∈ unitCube d, f x ≤ C) :
    ∫ x in unitCube d, f x ≤ C := by
  by_cases hint : IntegrableOn f (unitCube d) volume
  · have hfin : volume (unitCube d) ≠ ⊤ := by rw [volume_unitCube]; exact ENNReal.one_ne_top
    exact (setIntegral_mono_on hint (integrableOn_const hfin) (measurableSet_unitCube d)
      hf).trans_eq (by rw [setIntegral_const, measureReal_def, volume_unitCube]; simp)
  · rw [integral_undef hint]; exact hC

/-- Unnormalized $L_2$ periodic discrepancy is bounded above by $2^d$ times unnormalized $L_\infty$
extreme discrepancy. -/
theorem l2PeriodicDiscrepancy_le_two_pow_mul_linfExtremeDiscrepancy {d N : ℕ}
    (P : Fin N → Fin d → ℝ) :
    l2PeriodicDiscrepancy P ≤ (2 : ℝ) ^ d * linfExtremeDiscrepancy P := by
  have hnn : 0 ≤ (2 : ℝ) ^ d * linfExtremeDiscrepancy P :=
    mul_nonneg (by positivity) (linfExtremeDiscrepancy_nonneg P)
  rw [l2PeriodicDiscrepancy_def]
  refine Real.sqrt_le_iff.mpr ⟨hnn, ?_⟩
  rw [l2PeriodicDiscrepancySq_def]
  refine setIntegral_le_const_unitCube (sq_nonneg _) fun x hx ↦ ?_
  refine setIntegral_le_const_unitCube (sq_nonneg _) fun y hy ↦ ?_
  exact sq_le_sq.mpr ((abs_localDiscrepancy_periodicBox_le P hx hy).trans (le_abs_self _))

/-- Normalized sequence $L_2$ periodic discrepancy is bounded above by $2^d$ times normalized
sequence $L_\infty$ extreme discrepancy. -/
theorem seqL2PeriodicDiscrepancy_le_two_pow_mul_seqExtremeDiscrepancy {d : ℕ}
    (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqL2PeriodicDiscrepancy ω N ≤ (2 : ℝ) ^ d * seqExtremeDiscrepancy ω N := by
  rw [seqL2PeriodicDiscrepancy_def, seqExtremeDiscrepancy_def, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (l2PeriodicDiscrepancy_le_two_pow_mul_linfExtremeDiscrepancy _) (Nat.cast_nonneg N)

/-! ### 3. Unconditional Six-Way $L_2$ Equidistribution Equivalence and Diaphony -/

private lemma prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) (hb : ∀ i ∈ s, b i ≤ 1) :
    ∏ i ∈ s, b i - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (b i - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have ha_s := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hab_s := fun j hj ↦ hab j (Finset.mem_insert_of_mem hj)
    have hb_s := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    nlinarith [Finset.prod_le_one₀ (fun j hj ↦ (ha_s j hj).trans (hab_s j hj)) hb_s,
      Finset.prod_le_prod₀ ha_s hab_s, ha i (Finset.mem_insert_self i s),
      hab i (Finset.mem_insert_self i s), hb i (Finset.mem_insert_self i s), ih ha_s hab_s hb_s]

private lemma pointCount_mono {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {A B : Set (Fin d → ℝ)} (hAB : A ⊆ B) : pointCount P A ≤ pointCount P B := by
  classical
  rw [pointCount_eq_card_filter, pointCount_eq_card_filter]
  exact Finset.card_le_card fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hAB (Finset.mem_filter.mp hk).2⟩

private lemma indicator_pi_prod {d : ℕ} (s : Fin d → Set ℝ) (p : Fin d → ℝ) :
    (Set.pi Set.univ s).indicator (1 : (Fin d → ℝ) → ℝ) p =
      ∏ i : Fin d, (s i).indicator (1 : ℝ → ℝ) (p i) := by
  by_cases h : p ∈ Set.pi Set.univ s
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ by
      rw [Set.indicator_of_mem (h i (Set.mem_univ i)), Pi.one_apply]).symm
  · rw [Set.indicator_of_notMem h]
    obtain ⟨i, hi⟩ : ∃ i, p i ∉ s i := by simpa [Set.mem_pi] using h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (1 : ℝ → ℝ))).symm

private lemma measurable_indicator_Ico_pair (p : ℝ) :
    Measurable fun q : ℝ × ℝ ↦ (Set.Ico q.1 q.2).indicator (1 : ℝ → ℝ) p := by
  have hfun : (fun q : ℝ × ℝ ↦ (Set.Ico q.1 q.2).indicator (1 : ℝ → ℝ) p) =
      Set.indicator {q : ℝ × ℝ | p ∈ Set.Ico q.1 q.2} (fun _ ↦ (1 : ℝ)) := by
    ext q; by_cases h : p ∈ Set.Ico q.1 q.2
    · rw [Set.indicator_of_mem h,
        Set.indicator_of_mem (s := {q : ℝ × ℝ | p ∈ Set.Ico q.1 q.2}) h]; rfl
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (s := {q : ℝ × ℝ | p ∈ Set.Ico q.1 q.2}) h]
  rw [hfun]
  exact measurable_const.indicator ((measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const measurable_snd))

private lemma integrableOn_axisBox_sq_right {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {x : Fin d → ℝ} (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) {S : Set (Fin d → ℝ)}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ unitCube d)
    (hS_ge : ∀ y ∈ S, ∀ i : Fin d, x i ≤ y i) :
    IntegrableOn (fun y ↦ (localDiscrepancy P (axisBox x y)) ^ 2) S volume := by
  let g (y : Fin d → ℝ) : ℝ :=
    ((∑ k : Fin N, ∏ i : Fin d, (Set.Ico (x i) (y i)).indicator (1 : ℝ → ℝ) (P k i)) -
      (N : ℝ) * ∏ i : Fin d, (y i - x i)) ^ 2
  have hg_meas : Measurable g :=
    (((Finset.measurable_sum _ fun k _ ↦ Finset.measurable_prod _ fun i _ ↦
      (measurable_indicator_Ico_pair (P k i)).comp
        (measurable_const.prodMk (measurable_pi_apply i))).sub
      (measurable_const.mul
        (Finset.measurable_prod _ fun i _ ↦
          (measurable_pi_apply i).sub measurable_const)))).pow_const 2
  have hS_fin : volume S < ⊤ :=
    (measure_mono hS_sub).trans_lt (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
  refine (IntegrableOn.of_bound hS_fin hg_meas.aestronglyMeasurable ((N : ℝ) ^ 2) ?_).congr_fun
    (fun y hy ↦ ?_) hS_meas
  · filter_upwards [ae_restrict_mem hS_meas] with y hy
    have hvol : volume.real (axisBox x y) ≤ 1 := by
      rw [volume_real_axisBox (hS_ge y hy)]
      refine Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hS_ge y hy i)) fun i _ ↦ ?_
      have hx0 : 0 ≤ x i := hx.1 i
      linarith [hx0, (mem_unitCube.mp (hS_sub hy) i).2]
    have hge : g y = (localDiscrepancy P (axisBox x y)) ^ 2 := by
      dsimp only [g]
      rw [localDiscrepancy_def, volume_real_axisBox (hS_ge y hy), cast_pointCount_eq_sum_indicator,
        axisBox_def]; simp_rw [indicator_pi_prod]
    rw [hge, Real.norm_eq_abs, abs_sq]
    exact sq_le_sq.mpr ((abs_localDiscrepancy_le P hvol).trans (le_abs_self _))
  · dsimp only [g]
    rw [localDiscrepancy_def, volume_real_axisBox (hS_ge y hy), cast_pointCount_eq_sum_indicator,
      axisBox_def]; simp_rw [indicator_pi_prod]

private lemma l2StarDiscrepancySq_ge_mul_volume {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {U : Set (Fin d → ℝ)} (hU_meas : MeasurableSet U) (hU_sub : U ⊆ unitCube d)
    {c : ℝ} (hbound : ∀ t ∈ U, c ≤ (localDiscrepancy P (axisBox 0 t)) ^ 2) :
    c * volume.real U ≤ l2StarDiscrepancySq P := by
  have hint : IntegrableOn (fun t ↦ (localDiscrepancy P (axisBox 0 t)) ^ 2) (unitCube d) volume :=
    integrableOn_axisBox_sq_right P ⟨le_rfl, fun _ ↦ zero_le_one⟩ (measurableSet_unitCube d)
      Subset.rfl (fun t ht i ↦ (mem_unitCube.mp ht i).1)
  have hU_fin : volume U ≠ ⊤ :=
    ((measure_mono hU_sub).trans_lt (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
  rw [l2StarDiscrepancySq_def]
  calc c * volume.real U
      = ∫ _t in U, c := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ t in U, (localDiscrepancy P (axisBox 0 t)) ^ 2 :=
        setIntegral_mono_on (integrableOn_const hU_fin) (hint.mono_set hU_sub) hU_meas hbound
    _ ≤ ∫ t in unitCube d, (localDiscrepancy P (axisBox 0 t)) ^ 2 :=
        setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hU_sub)

private lemma integrableOn_extreme_outer {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    IntegrableOn (fun x : Fin d → ℝ ↦
      ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
        (localDiscrepancy P (axisBox x y)) ^ 2) (unitCube d) volume := by
  let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩
  let ltSet : Set ((Fin d → ℝ) × (Fin d → ℝ)) := {q | ∀ i : Fin d, q.1 i < q.2 i}
  have hlt_meas : MeasurableSet ltSet := by
    rw [show ltSet = ⋂ i : Fin d, {q : (Fin d → ℝ) × (Fin d → ℝ) | q.1 i < q.2 i} by
      ext; simp [ltSet]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
  let F : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := ltSet.indicator fun q ↦
    ((∑ k : Fin N, ∏ i : Fin d, (Set.Ico (q.1 i) (q.2 i)).indicator (1 : ℝ → ℝ) (P k i)) -
      (N : ℝ) * ∏ i : Fin d, (q.2 i - q.1 i)) ^ 2
  have hF_meas : Measurable F :=
    (((Finset.measurable_sum _ fun k _ ↦ Finset.measurable_prod _ fun i _ ↦
      (measurable_indicator_Ico_pair (P k i)).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd))).sub
      (measurable_const.mul (Finset.measurable_prod _ fun i _ ↦
        ((measurable_pi_apply i).comp measurable_snd).sub
          ((measurable_pi_apply i).comp measurable_fst)))).pow_const 2).indicator hlt_meas
  have hmem : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ unitCube d ∧ q.2 ∈ unitCube d :=
    (Measure.ae_prod_iff_ae_ae
      (((measurableSet_unitCube d).preimage measurable_fst).inter
        ((measurableSet_unitCube d).preimage measurable_snd))).mpr
      ((ae_restrict_mem (measurableSet_unitCube d)).mono fun _ hx ↦
        (ae_restrict_mem (measurableSet_unitCube d)).mono fun _ hy ↦ ⟨hx, hy⟩)
  have hF_int : Integrable F (μ.prod μ) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable ((N : ℝ) ^ 2)
      (hmem.mono fun q ⟨hx, hy⟩ ↦ ?_)
    rw [Real.norm_eq_abs]; by_cases hq : q ∈ ltSet
    · have hle : ∀ i, q.1 i ≤ q.2 i := fun i ↦ (hq i).le
      have hF_eq : F q = (localDiscrepancy P (axisBox q.1 q.2)) ^ 2 := by
        dsimp only [F]
        rw [Set.indicator_of_mem hq, localDiscrepancy_def, volume_real_axisBox hle,
          cast_pointCount_eq_sum_indicator, axisBox_def]; simp_rw [indicator_pi_prod]
      have hvol : volume.real (axisBox q.1 q.2) ≤ 1 := by
        rw [volume_real_axisBox hle]
        refine Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hle i)) fun i _ ↦ ?_
        linarith [(mem_unitCube.mp hx i).1, (mem_unitCube.mp hy i).2]
      rw [hF_eq, abs_sq]
      exact sq_le_sq.mpr ((abs_localDiscrepancy_le P hvol).trans (le_abs_self _))
    · simp only [F, Set.indicator_of_notMem hq, abs_zero]; positivity
  refine hF_int.integral_prod_left.congr
    ((ae_restrict_mem (measurableSet_unitCube d)).mono fun x hx ↦ ?_)
  have hsub : Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1) ⊆ unitCube d := fun y hy ↦
    mem_unitCube.mpr fun i ↦
      ⟨(mem_unitCube.mp hx i).1.trans (hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
  dsimp only; change ∫ y in unitCube d, F (x, y) = _
  rw [← Set.inter_eq_right.mpr hsub,
    ← setIntegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
  refine setIntegral_congr_fun (measurableSet_unitCube d) fun y hy ↦ ?_
  by_cases hxy : ∀ i, x i < y i
  · have hyS : y ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1) :=
      fun i _ ↦ ⟨hxy i, (mem_unitCube.mp hy i).2⟩
    dsimp only [F]
    rw [Set.indicator_of_mem hyS, Set.indicator_of_mem (show (x, y) ∈ ltSet from hxy),
      localDiscrepancy_def, volume_real_axisBox (fun i ↦ (hxy i).le),
      cast_pointCount_eq_sum_indicator, axisBox_def]; simp_rw [indicator_pi_prod]
  · have hyS : y ∉ Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1) :=
      fun h ↦ hxy fun i ↦ (h i (Set.mem_univ i)).1
    simp only [F, Set.indicator_of_notMem hyS,
      Set.indicator_of_notMem (show (x, y) ∉ ltSet from hxy)]

private lemma l2ExtremeDiscrepancySq_ge_mul_volume {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {U V : Set (Fin d → ℝ)} (hU_meas : MeasurableSet U) (hV_meas : MeasurableSet V)
    (hU_sub : U ⊆ unitCube d) (hV_sub : V ⊆ unitCube d)
    (hUV_lt : ∀ x ∈ U, ∀ y ∈ V, ∀ i, x i < y i)
    {c : ℝ} (hbound : ∀ x ∈ U, ∀ y ∈ V, c ≤ (localDiscrepancy P (axisBox x y)) ^ 2) :
    c * volume.real U * volume.real V ≤ l2ExtremeDiscrepancySq P := by
  have hout_int := integrableOn_extreme_outer P
  have hU_fin : volume U ≠ ⊤ :=
    ((measure_mono hU_sub).trans_lt (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
  have hV_fin : volume V ≠ ⊤ :=
    ((measure_mono hV_sub).trans_lt (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
  have hslice (x : Fin d → ℝ) (hxU : x ∈ U) :
      c * volume.real V ≤ ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
        (localDiscrepancy P (axisBox x y)) ^ 2 := by
    let Sx : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (x i) 1
    have hV_Sx : V ⊆ Sx := fun y hy i _ ↦ ⟨hUV_lt x hxU y hy i, (mem_unitCube.mp (hV_sub hy) i).2⟩
    have hx_uc := hU_sub hxU
    have hSx_sub : Sx ⊆ unitCube d := fun y hy ↦ mem_unitCube.mpr fun i ↦
      ⟨(mem_unitCube.mp hx_uc i).1.trans (hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
    have hin_int := integrableOn_axisBox_sq_right P
      ⟨fun i ↦ (mem_unitCube.mp hx_uc i).1, fun i ↦ (mem_unitCube.mp hx_uc i).2.le⟩
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) hSx_sub
      (fun y hy i ↦ (hy i (Set.mem_univ i)).1.le)
    calc c * volume.real V
        = ∫ _y in V, c := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in V, (localDiscrepancy P (axisBox x y)) ^ 2 :=
          setIntegral_mono_on (integrableOn_const hV_fin) (hin_int.mono_set hV_Sx) hV_meas
            (hbound x hxU)
      _ ≤ ∫ y in Sx, (localDiscrepancy P (axisBox x y)) ^ 2 :=
          setIntegral_mono_set hin_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall hV_Sx)
  rw [l2ExtremeDiscrepancySq_def]
  calc c * volume.real U * volume.real V
      = (c * volume.real V) * volume.real U := by ring
    _ = ∫ _x in U, (c * volume.real V) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in U, ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
          (localDiscrepancy P (axisBox x y)) ^ 2 :=
        setIntegral_mono_on (integrableOn_const hU_fin) (hout_int.mono_set hU_sub) hU_meas hslice
    _ ≤ ∫ x in unitCube d, ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
          (localDiscrepancy P (axisBox x y)) ^ 2 :=
        setIntegral_mono_set hout_int
          (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hU_sub)

private lemma volume_real_openBox_const {d : ℕ} (a : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (a i + δ)) = δ ^ d := by
  rw [measureReal_def, Real.volume_pi_Ioo, ENNReal.toReal_prod]
  simp [ENNReal.toReal_ofReal hδ]

private lemma eventually_openBox_ge_of_tendsto_seqL2Extreme {d : ℕ} {ω : ℕ → Fin d → ℝ}
    (hω : Tendsto (seqL2ExtremeDiscrepancy ω) atTop (nhds 0))
    {a b : Fin d → ℝ} (ha : a ∈ Set.Icc (0 : Fin d → ℝ) 1) (hb : b ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hab : ∀ i, a i ≤ b i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, volume.real (axisBox a b) - ε ≤
      (pointCount (seqPrefix ω N) (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) : ℝ) / (N : ℝ) := by
  by_cases hstrict : ∀ i, a i < b i
  · let S : Finset ℝ := insert (ε / (4 * ((d : ℝ) + 1)))
      (Finset.univ.image fun i : Fin d ↦ (b i - a i) / 4)
    let δ : ℝ := S.min' (Finset.insert_nonempty _ _)
    have hδ_pos : 0 < δ := (Finset.lt_min'_iff S _).mpr fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · positivity
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr; linarith [hstrict i]
    have hδ_gap (i : Fin d) : 3 * δ < b i - a i := by
      have hle := Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      linarith [hstrict i]
    have hdδ : 2 * (d : ℝ) * δ < ε / 2 := by
      have hden : (0 : ℝ) < 4 * ((d : ℝ) + 1) := by positivity
      have hle := Finset.min'_le S _ (Finset.mem_insert_self _ _)
      have h1 : 2 * (d : ℝ) * δ ≤ 2 * (d : ℝ) * (ε / (4 * ((d : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have h2 : 2 * (d : ℝ) * (ε / (4 * ((d : ℝ) + 1))) <
          2 * ((d : ℝ) + 1) * (ε / (4 * ((d : ℝ) + 1))) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      exact (h1.trans_lt h2).trans_eq (by field_simp [hden.ne']; ring)
    have ha0 (i : Fin d) : 0 ≤ a i := ha.1 i
    have hb1 (i : Fin d) : b i ≤ 1 := hb.2 i
    let U : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a i) (a i + δ)
    let V : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (b i - δ) (b i)
    have hU_sub : U ⊆ unitCube d := fun x hx ↦ mem_unitCube.mpr fun i ↦
      ⟨(ha0 i).trans (hx i (Set.mem_univ i)).1.le,
        (hx i (Set.mem_univ i)).2.trans_le (by linarith [hδ_gap i, hb1 i])⟩
    have hV_sub : V ⊆ unitCube d := fun y hy ↦ mem_unitCube.mpr fun i ↦
      ⟨by linarith [ha0 i, hδ_gap i, (hy i (Set.mem_univ i)).1],
        (hy i (Set.mem_univ i)).2.trans_le (hb1 i)⟩
    have hUV_lt : ∀ x ∈ U, ∀ y ∈ V, ∀ i, x i < y i := fun x hx y hy i ↦ by
      linarith [(hx i (Set.mem_univ i)).2, (hy i (Set.mem_univ i)).1, hδ_gap i]
    have hvol_inner : volume.real (axisBox a b) - ε / 2 ≤
        volume.real (axisBox (fun i ↦ a i + δ) (fun i ↦ b i - δ)) := by
      have hle_in (i : Fin d) : a i + δ ≤ b i - δ := by linarith [hδ_gap i]
      rw [volume_real_axisBox hab, volume_real_axisBox hle_in]
      have hdiff := prod_sub_prod_le_sum Finset.univ
        (fun i ↦ (b i - δ) - (a i + δ)) (fun i ↦ b i - a i)
        (fun i _ ↦ sub_nonneg.mpr (hle_in i))
        (fun i _ ↦ by linarith)
        (fun i _ ↦ by linarith [ha0 i, hb1 i])
      have hsum : ∑ i : Fin d, ((b i - a i) - ((b i - δ) - (a i + δ))) = 2 * (d : ℝ) * δ := by
        simp_rw [show ∀ i : Fin d, (b i - a i) - ((b i - δ) - (a i + δ)) = 2 * δ by intros; ring]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      linarith
    have hthresh : 0 < (ε / 2) * δ ^ d := by positivity
    filter_upwards [eventually_ge_atTop 1,
      (Metric.tendsto_nhds.mp hω ((ε / 2) * δ ^ d) hthresh)] with N hN1 hlt_disc
    by_contra hbad; push Not at hbad
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hsq_ge : ∀ x ∈ U, ∀ y ∈ V,
        ((N : ℝ) * (ε / 2)) ^ 2 ≤ (localDiscrepancy (seqPrefix ω N) (axisBox x y)) ^ 2 := by
      intro x hx y hy
      have hsub_open : axisBox x y ⊆ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i) := fun z hz i _ ↦
        ⟨(hx i (Set.mem_univ i)).1.trans_le (mem_axisBox.mp hz i).1,
          (mem_axisBox.mp hz i).2.trans (hy i (Set.mem_univ i)).2⟩
      have hcnt_le : (pointCount (seqPrefix ω N) (axisBox x y) : ℝ) / (N : ℝ) ≤
          (pointCount (seqPrefix ω N) (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) : ℝ) /
            (N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (pointCount_mono _ hsub_open)) hNpos.le
      have hvol_xy : volume.real (axisBox (fun i ↦ a i + δ) (fun i ↦ b i - δ)) ≤
          volume.real (axisBox x y) := by
        rw [volume_real_axisBox (fun i ↦ by linarith [hδ_gap i]),
          volume_real_axisBox (fun i ↦ (hUV_lt x hx y hy i).le)]
        exact Finset.prod_le_prod₀ (fun i _ ↦ by linarith [hδ_gap i]) fun i _ ↦ by
          linarith [(hx i (Set.mem_univ i)).2, (hy i (Set.mem_univ i)).1]
      have hneg : localDiscrepancy (seqPrefix ω N) (axisBox x y) ≤ -(N : ℝ) * (ε / 2) := by
        have hdiv : localDiscrepancy (seqPrefix ω N) (axisBox x y) / (N : ℝ) ≤ -ε / 2 := by
          rw [localDiscrepancy_def, sub_div, mul_div_cancel_left₀ _ hNpos.ne']
          linarith
        have hmul := mul_le_mul_of_nonneg_left hdiv hNpos.le
        rwa [mul_div_cancel₀ _ hNpos.ne', show (N : ℝ) * (-ε / 2) = -(N : ℝ) * (ε / 2) by ring]
          at hmul
      have hprod_nn : 0 ≤ (N : ℝ) * (ε / 2) := by positivity
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hprod_nn, abs_of_nonpos (by linarith)]; linarith)
    have hint_ge := l2ExtremeDiscrepancySq_ge_mul_volume (seqPrefix ω N)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
      hU_sub hV_sub hUV_lt hsq_ge
    have hvolU : volume.real U = δ ^ d := volume_real_openBox_const a hδ_pos.le
    have hvolV : volume.real V = δ ^ d := by
      simpa [V, sub_add_cancel] using volume_real_openBox_const (fun i ↦ b i - δ) hδ_pos.le
    rw [hvolU, hvolV] at hint_ge
    have hseq_ge : (ε / 2) * δ ^ d ≤ seqL2ExtremeDiscrepancy ω N := by
      rw [seqL2ExtremeDiscrepancy_def, le_div_iff₀ hNpos, l2ExtremeDiscrepancy_def]
      refine Real.le_sqrt_of_sq_le ?_
      calc ((ε / 2) * δ ^ d * (N : ℝ)) ^ 2
          = ((N : ℝ) * (ε / 2)) ^ 2 * δ ^ d * δ ^ d := by ring
        _ ≤ l2ExtremeDiscrepancySq (seqPrefix ω N) := hint_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqL2ExtremeDiscrepancy_nonneg ω N)] at hlt_disc
    linarith
  · push Not at hstrict; obtain ⟨i₀, hi₀⟩ := hstrict
    have hvol0 : volume.real (axisBox a b) = 0 := by
      rw [volume_real_axisBox hab]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by linarith [hab i₀])
    exact Eventually.of_forall fun N ↦ by
      have hnn : 0 ≤ (pointCount (seqPrefix ω N)
        (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) : ℝ) / (N : ℝ) := by positivity
      rw [hvol0]; linarith

private lemma ud_of_tendsto_seqL2ExtremeDiscrepancy {d : ℕ} {ω : ℕ → Fin d → ℝ}
    (hω : Tendsto (seqL2ExtremeDiscrepancy ω) atTop (nhds 0)) :
    IsUniformlyDistributedCube ω := by
  rw [isUniformlyDistributedCube_iff_openBox]
  intro a ha b hb hab
  simp_rw [← @pointCount_seqPrefix_eq_card_Icc _ ω _ _ (fun _ ↦ Classical.propDecidable _)]
  rw [Metric.tendsto_nhds]; intro ε hε
  let lo3 (k : Fin 3) (i : Fin d) : ℝ :=
    if k.val = 0 then 0 else if k.val = 1 then a i else b i
  let hi3 (k : Fin 3) (i : Fin d) : ℝ :=
    if k.val = 0 then a i else if k.val = 1 then b i else 1
  let B (s : Fin d → Fin 3) : Set (Fin d → ℝ) :=
    Set.pi Set.univ fun i ↦ Set.Ioo (lo3 (s i) i) (hi3 (s i) i)
  have hlo3_mem (s : Fin d → Fin 3) : (fun i ↦ lo3 (s i) i) ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun i ↦ by dsimp only [lo3]; split_ifs <;> [exact le_rfl; exact ha.1 i; exact hb.1 i],
     fun i ↦ by dsimp only [lo3]; split_ifs <;> [exact zero_le_one; exact ha.2 i; exact hb.2 i]⟩
  have hhi3_mem (s : Fin d → Fin 3) : (fun i ↦ hi3 (s i) i) ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun i ↦ by dsimp only [hi3]; split_ifs <;> [exact ha.1 i; exact hb.1 i; exact zero_le_one],
     fun i ↦ by dsimp only [hi3]; split_ifs <;> [exact ha.2 i; exact hb.2 i; exact le_rfl]⟩
  have hlohi3 (s : Fin d → Fin 3) (i : Fin d) : lo3 (s i) i ≤ hi3 (s i) i := by
    dsimp only [lo3, hi3]; split_ifs <;> [exact ha.1 i; exact hab i; exact hb.2 i]
  let s₁ : Fin d → Fin 3 := fun _ ↦ 1
  have hBs₁ : B s₁ = Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i) := rfl
  have hbox_s₁ : axisBox (fun i ↦ lo3 (s₁ i) i) (fun i ↦ hi3 (s₁ i) i) = axisBox a b := rfl
  have hdisj (s t : Fin d → Fin 3) (hst : s ≠ t) : Disjoint (B s) (B t) := by
    obtain ⟨i, hi_ne⟩ : ∃ i, s i ≠ t i := by by_contra h; push Not at h; exact hst (funext h)
    refine Set.disjoint_left.mpr fun z hzs hzt ↦ ?_
    have h1 := hzs i (Set.mem_univ i); have h2 := hzt i (Set.mem_univ i)
    have hsi := (s i).isLt; have hti := (t i).isLt
    rcases (show (s i).val = 0 ∨ (s i).val = 1 ∨ (s i).val = 2 by omega) with hs | hs | hs <;>
      rcases (show (t i).val = 0 ∨ (t i).val = 1 ∨ (t i).val = 2 by omega) with ht | ht | ht <;>
      try exact hi_ne (Fin.ext (by omega))
    all_goals
      dsimp only [lo3, hi3] at h1 h2
      rw [hs] at h1; rw [ht] at h2
      norm_num at h1 h2
      linarith [h1.1, h1.2, h2.1, h2.2, hab i]
  have hsum_vol : ∑ s : Fin d → Fin 3,
      volume.real (axisBox (fun i ↦ lo3 (s i) i) (fun i ↦ hi3 (s i) i)) = 1 := by
    simp_rw [show ∀ s : Fin d → Fin 3,
        volume.real (axisBox (fun i ↦ lo3 (s i) i) (fun i ↦ hi3 (s i) i)) =
          ∏ i : Fin d, (hi3 (s i) i - lo3 (s i) i) from
      fun s ↦ volume_real_axisBox (hlohi3 s)]
    rw [← Fintype.prod_sum (fun (i : Fin d) (k : Fin 3) ↦ hi3 k i - lo3 k i)]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Fin.sum_univ_three]
    dsimp [lo3, hi3]; ring
  have hε3 : 0 < ε / (2 * (3 : ℝ) ^ d) := by positivity
  have hev_all : ∀ᶠ N in atTop, ∀ s : Fin d → Fin 3,
      volume.real (axisBox (fun i ↦ lo3 (s i) i) (fun i ↦ hi3 (s i) i)) -
        ε / (2 * (3 : ℝ) ^ d) ≤ (pointCount (seqPrefix ω N) (B s) : ℝ) / (N : ℝ) :=
    eventually_all.mpr fun s ↦ eventually_openBox_ge_of_tendsto_seqL2Extreme hω
      (hlo3_mem s) (hhi3_mem s) (hlohi3 s) hε3
  have hev_lo := eventually_openBox_ge_of_tendsto_seqL2Extreme hω ha hb hab (half_pos hε)
  filter_upwards [eventually_ge_atTop 1, hev_lo, hev_all] with N hN1 hlo hall
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hsum_cnt : ∑ s : Fin d → Fin 3, (pointCount (seqPrefix ω N) (B s) : ℝ) / (N : ℝ) ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hNpos]
    simp_rw [cast_pointCount_eq_sum_indicator]; rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])
    by_cases hk : ∃ s : Fin d → Fin 3, seqPrefix ω N k ∈ B s
    · obtain ⟨s₀, hks₀⟩ := hk
      rw [Finset.sum_eq_single s₀
        (fun s _ hne ↦ Set.indicator_of_notMem
          (fun hks ↦ Set.disjoint_left.mp (hdisj s s₀ hne) hks hks₀) _)
        (fun h ↦ (h (Finset.mem_univ s₀)).elim), Set.indicator_of_mem hks₀, Pi.one_apply]
    · push Not at hk
      rw [Finset.sum_eq_zero fun s _ ↦ Set.indicator_of_notMem (hk s) _]; exact zero_le_one
  have herase_cnt :
      (pointCount (seqPrefix ω N) (B s₁) : ℝ) / (N : ℝ) +
        ∑ s ∈ Finset.univ.erase s₁, (pointCount (seqPrefix ω N) (B s) : ℝ) / (N : ℝ) ≤ 1 := by
    rwa [Finset.add_sum_erase Finset.univ
      (fun s ↦ (pointCount (seqPrefix ω N) (B s) : ℝ) / (N : ℝ)) (Finset.mem_univ s₁)]
  have herase_vol :
      volume.real (axisBox a b) +
        ∑ s ∈ Finset.univ.erase s₁,
          volume.real (axisBox (fun i ↦ lo3 (s i) i) (fun i ↦ hi3 (s i) i)) = 1 := by
    rw [← hbox_s₁, Finset.add_sum_erase Finset.univ
      (fun s ↦ volume.real (axisBox (fun i ↦ lo3 (s i) i) (fun i ↦ hi3 (s i) i)))
      (Finset.mem_univ s₁)]
    exact hsum_vol
  have herase_ge :
      (∑ s ∈ Finset.univ.erase s₁,
          volume.real (axisBox (fun i ↦ lo3 (s i) i) (fun i ↦ hi3 (s i) i))) -
        ((Finset.univ.erase s₁).card : ℝ) * (ε / (2 * (3 : ℝ) ^ d)) ≤
        ∑ s ∈ Finset.univ.erase s₁, (pointCount (seqPrefix ω N) (B s) : ℝ) / (N : ℝ) := by
    have hle := Finset.sum_le_sum fun s (hs : s ∈ Finset.univ.erase s₁) ↦ hall s
    simpa [Finset.sum_sub_distrib, nsmul_eq_mul] using hle
  have hcard_le : ((Finset.univ.erase s₁).card : ℝ) ≤ (3 : ℝ) ^ d := by
    have hc : (Finset.univ.erase s₁).card ≤ 3 ^ d :=
      (Finset.card_erase_le).trans_eq (by simp)
    exact_mod_cast hc
  have herr_le : ((Finset.univ.erase s₁).card : ℝ) * (ε / (2 * (3 : ℝ) ^ d)) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right hcard_le hε3.le).trans_eq
      (by have : (3 : ℝ) ^ d ≠ 0 := by positivity
          field_simp [this])
  rw [hBs₁] at herase_cnt
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma eventually_anchored_ge_of_tendsto_seqL2Star {d : ℕ} {ω : ℕ → Fin d → ℝ}
    (hω : Tendsto (seqL2StarDiscrepancy ω) atTop (nhds 0))
    {u : Fin d → ℝ} (hu : u ∈ Set.Icc (0 : Fin d → ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, volume.real (axisBox 0 u) - ε ≤
      (pointCount (seqPrefix ω N) (axisBox 0 u) : ℝ) / (N : ℝ) := by
  by_cases hpos : ∀ i, 0 < u i
  · let S : Finset ℝ := insert (ε / (2 * ((d : ℝ) + 1)))
      (Finset.univ.image fun i : Fin d ↦ u i / 2)
    let δ : ℝ := S.min' (Finset.insert_nonempty _ _)
    have hδ_pos : 0 < δ := (Finset.lt_min'_iff S _).mpr fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · positivity
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr; linarith [hpos i]
    have hδ_lt (i : Fin d) : δ < u i := by
      have hle := Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      linarith [hpos i]
    have hdδ : (d : ℝ) * δ < ε / 2 := by
      have hden : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
      have hle := Finset.min'_le S _ (Finset.mem_insert_self _ _)
      exact ((mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg d)).trans_lt
        (mul_lt_mul_of_pos_right (lt_add_one _) (by positivity))).trans_eq
        (by field_simp [hden.ne'])
    have hu0 (i : Fin d) : 0 ≤ u i := hu.1 i
    have hu1 (i : Fin d) : u i ≤ 1 := hu.2 i
    let U : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (u i - δ) (u i)
    have hU_sub : U ⊆ unitCube d := fun t ht ↦ mem_unitCube.mpr fun i ↦
      ⟨by linarith [hδ_lt i, (ht i (Set.mem_univ i)).1],
        (ht i (Set.mem_univ i)).2.trans_le (hu1 i)⟩
    have hvol_lo : volume.real (axisBox 0 u) - ε / 2 ≤
        volume.real (axisBox 0 fun i ↦ u i - δ) := by
      rw [volume_real_axisBox_zero hu0,
        volume_real_axisBox_zero (fun i ↦ by linarith [hδ_lt i])]
      have hdiff := prod_sub_prod_le_sum Finset.univ
        (fun i ↦ u i - δ) u
        (fun i _ ↦ by linarith [hδ_lt i])
        (fun i _ ↦ by linarith)
        (fun i _ ↦ hu1 i)
      have hsum : ∑ i : Fin d, (u i - (u i - δ)) = (d : ℝ) * δ := by
        simp_rw [sub_sub_cancel]; simp
      linarith
    have hthresh : 0 < (ε / 2) * Real.sqrt (δ ^ d) :=
      mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
    filter_upwards [eventually_ge_atTop 1,
      (Metric.tendsto_nhds.mp hω ((ε / 2) * Real.sqrt (δ ^ d)) hthresh)] with N hN1 hlt_disc
    by_contra hbad; push Not at hbad
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hsq_ge : ∀ t ∈ U,
        ((N : ℝ) * (ε / 2)) ^ 2 ≤ (localDiscrepancy (seqPrefix ω N) (axisBox 0 t)) ^ 2 := by
      intro t ht
      have hsub_u : axisBox 0 t ⊆ axisBox 0 u := fun z hz ↦ mem_axisBox.mpr fun i ↦
        ⟨(mem_axisBox.mp hz i).1, (mem_axisBox.mp hz i).2.trans (ht i (Set.mem_univ i)).2⟩
      have hcnt_le : (pointCount (seqPrefix ω N) (axisBox 0 t) : ℝ) / (N : ℝ) ≤
          (pointCount (seqPrefix ω N) (axisBox 0 u) : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (pointCount_mono _ hsub_u)) hNpos.le
      have hvol_t : volume.real (axisBox 0 fun i ↦ u i - δ) ≤ volume.real (axisBox 0 t) := by
        rw [volume_real_axisBox_zero (fun i ↦ by linarith [hδ_lt i]),
          volume_real_axisBox_zero (fun i ↦ (mem_unitCube.mp (hU_sub ht) i).1)]
        exact Finset.prod_le_prod₀ (fun i _ ↦ by linarith [hδ_lt i])
          fun i _ ↦ (ht i (Set.mem_univ i)).1.le
      have hneg : localDiscrepancy (seqPrefix ω N) (axisBox 0 t) ≤ -(N : ℝ) * (ε / 2) := by
        have hdiv : localDiscrepancy (seqPrefix ω N) (axisBox 0 t) / (N : ℝ) ≤ -ε / 2 := by
          rw [localDiscrepancy_def, sub_div, mul_div_cancel_left₀ _ hNpos.ne']
          linarith
        have hmul := mul_le_mul_of_nonneg_left hdiv hNpos.le
        rwa [mul_div_cancel₀ _ hNpos.ne', show (N : ℝ) * (-ε / 2) = -(N : ℝ) * (ε / 2) by ring]
          at hmul
      have hprod_nn : 0 ≤ (N : ℝ) * (ε / 2) := by positivity
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hprod_nn, abs_of_nonpos (by linarith)]; linarith)
    have hint_ge := l2StarDiscrepancySq_ge_mul_volume (seqPrefix ω N)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) hU_sub hsq_ge
    have hvolU : volume.real U = δ ^ d := by
      simpa [U, sub_add_cancel] using volume_real_openBox_const (fun i ↦ u i - δ) hδ_pos.le
    rw [hvolU] at hint_ge
    have hseq_ge : (ε / 2) * Real.sqrt (δ ^ d) ≤ seqL2StarDiscrepancy ω N := by
      rw [seqL2StarDiscrepancy_def, le_div_iff₀ hNpos, l2StarDiscrepancy_def]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ δ ^ d)]
      linarith [show ((ε / 2) ^ 2 * δ ^ d) * (N : ℝ) ^ 2 = ((N : ℝ) * (ε / 2)) ^ 2 * δ ^ d by ring]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqL2StarDiscrepancy_nonneg ω N)] at hlt_disc
    linarith
  · push Not at hpos; obtain ⟨i₀, hi₀⟩ := hpos
    have hvol0 : volume.real (axisBox 0 u) = 0 := by
      rw [volume_real_axisBox_zero (fun i ↦ hu.1 i)]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (le_antisymm hi₀ (hu.1 i₀))
    exact Eventually.of_forall fun N ↦ by
      have hnn : 0 ≤ (pointCount (seqPrefix ω N) (axisBox 0 u) : ℝ) / (N : ℝ) := by positivity
      rw [hvol0]; linarith

private lemma eventually_anchored_le_of_lt_one_of_tendsto_seqL2Star {d : ℕ} {ω : ℕ → Fin d → ℝ}
    (hω : Tendsto (seqL2StarDiscrepancy ω) atTop (nhds 0))
    {u : Fin d → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, (pointCount (seqPrefix ω N) (axisBox 0 u) : ℝ) / (N : ℝ) ≤
      volume.real (axisBox 0 u) + ε := by
  let S : Finset ℝ := insert (ε / (2 * ((d : ℝ) + 1)))
    (Finset.univ.image fun i : Fin d ↦ (1 - u i) / 2)
  let δ : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := (Finset.lt_min'_iff S _).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · positivity
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr; linarith [hu1 i]
  have hδ_lt (i : Fin d) : u i + δ < 1 := by
    have hle := Finset.min'_le S _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    linarith [hu1 i]
  have hdδ : (d : ℝ) * δ < ε / 2 := by
    have hden : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
    have hle := Finset.min'_le S _ (Finset.mem_insert_self _ _)
    exact ((mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg d)).trans_lt
      (mul_lt_mul_of_pos_right (lt_add_one _) (by positivity))).trans_eq
      (by field_simp [hden.ne'])
  let U : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (u i) (u i + δ)
  have hU_sub : U ⊆ unitCube d := fun t ht ↦ mem_unitCube.mpr fun i ↦
    ⟨(hu0 i).trans (ht i (Set.mem_univ i)).1.le, (ht i (Set.mem_univ i)).2.trans (hδ_lt i)⟩
  have hvol_hi : volume.real (axisBox 0 fun i ↦ u i + δ) ≤ volume.real (axisBox 0 u) + ε / 2 := by
    rw [volume_real_axisBox_zero hu0,
      volume_real_axisBox_zero (fun i ↦ by linarith [hu0 i])]
    have hdiff := prod_sub_prod_le_sum Finset.univ
      u (fun i ↦ u i + δ)
      (fun i _ ↦ hu0 i)
      (fun i _ ↦ by linarith)
      (fun i _ ↦ (hδ_lt i).le)
    have hsum : ∑ i : Fin d, (u i + δ - u i) = (d : ℝ) * δ := by simp
    linarith
  have hthresh : 0 < (ε / 2) * Real.sqrt (δ ^ d) :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  filter_upwards [eventually_ge_atTop 1,
    (Metric.tendsto_nhds.mp hω ((ε / 2) * Real.sqrt (δ ^ d)) hthresh)] with N hN1 hlt_disc
  by_contra hbad; push Not at hbad
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hsq_ge : ∀ t ∈ U,
      ((N : ℝ) * (ε / 2)) ^ 2 ≤ (localDiscrepancy (seqPrefix ω N) (axisBox 0 t)) ^ 2 := by
    intro t ht
    have hsub_t : axisBox 0 u ⊆ axisBox 0 t := fun z hz ↦ mem_axisBox.mpr fun i ↦
      ⟨(mem_axisBox.mp hz i).1, (mem_axisBox.mp hz i).2.trans (ht i (Set.mem_univ i)).1⟩
    have hcnt_ge : (pointCount (seqPrefix ω N) (axisBox 0 u) : ℝ) / (N : ℝ) ≤
        (pointCount (seqPrefix ω N) (axisBox 0 t) : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (pointCount_mono _ hsub_t)) hNpos.le
    have hvol_t : volume.real (axisBox 0 t) ≤ volume.real (axisBox 0 fun i ↦ u i + δ) := by
      rw [volume_real_axisBox_zero (fun i ↦ (mem_unitCube.mp (hU_sub ht) i).1),
        volume_real_axisBox_zero (fun i ↦ by linarith [hu0 i])]
      exact Finset.prod_le_prod₀ (fun i _ ↦ (mem_unitCube.mp (hU_sub ht) i).1)
        fun i _ ↦ (ht i (Set.mem_univ i)).2.le
    have hpos_loc : (N : ℝ) * (ε / 2) ≤ localDiscrepancy (seqPrefix ω N) (axisBox 0 t) := by
      have hdiv : ε / 2 ≤ localDiscrepancy (seqPrefix ω N) (axisBox 0 t) / (N : ℝ) := by
        rw [localDiscrepancy_def, sub_div, mul_div_cancel_left₀ _ hNpos.ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv hNpos.le
      rwa [mul_div_cancel₀ _ hNpos.ne'] at hmul
    exact pow_le_pow_left₀ (by positivity) hpos_loc 2
  have hint_ge := l2StarDiscrepancySq_ge_mul_volume (seqPrefix ω N)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) hU_sub hsq_ge
  rw [volume_real_openBox_const u hδ_pos.le] at hint_ge
  have hseq_ge : (ε / 2) * Real.sqrt (δ ^ d) ≤ seqL2StarDiscrepancy ω N := by
    rw [seqL2StarDiscrepancy_def, le_div_iff₀ hNpos, l2StarDiscrepancy_def]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ δ ^ d)]
    linarith [show ((ε / 2) ^ 2 * δ ^ d) * (N : ℝ) ^ 2 = ((N : ℝ) * (ε / 2)) ^ 2 * δ ^ d by ring]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqL2StarDiscrepancy_nonneg ω N)] at hlt_disc
  linarith

private lemma ud_of_tendsto_seqL2StarDiscrepancy {d : ℕ} {ω : ℕ → Fin d → ℝ}
    (hω : Tendsto (seqL2StarDiscrepancy ω) atTop (nhds 0)) :
    IsUniformlyDistributedCube ω := by
  have hanch : ∀ u ∈ Set.Icc (0 : Fin d → ℝ) 1,
      Tendsto (fun N : ℕ ↦ (pointCount (seqPrefix ω N) (axisBox 0 u) : ℝ) / (N : ℝ))
        atTop (nhds (volume.real (axisBox 0 u))) := by
    intro u hu
    rw [Metric.tendsto_nhds]; intro ε hε
    let η : ℝ := min (1 / 2) (ε / (4 * ((d : ℝ) + 1)))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_le : η ≤ 1 / 2 := min_le_left _ _
    have hdη : (d : ℝ) * η < ε / 4 := by
      have hden : (0 : ℝ) < 4 * ((d : ℝ) + 1) := by positivity
      have hle : η ≤ ε / (4 * ((d : ℝ) + 1)) := min_le_right _ _
      exact ((mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg d)).trans_lt
        (mul_lt_mul_of_pos_right (lt_add_one _) (by positivity))).trans_eq
        (by field_simp [hden.ne'])
    let u' : Fin d → ℝ := fun i ↦ min (u i) (1 - η)
    let w : Fin d → ℝ := fun _ ↦ 1 - η
    have hu'_0 (i : Fin d) : 0 ≤ u' i := le_min (hu.1 i) (by linarith)
    have hu'_lt1 (i : Fin d) : u' i < 1 := (min_le_right _ _).trans_lt (by linarith)
    have hw_mem : w ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
      ⟨fun _ ↦ by dsimp [w]; linarith, fun _ ↦ by dsimp [w]; linarith⟩
    have hvol_u' : volume.real (axisBox 0 u') ≤ volume.real (axisBox 0 u) := by
      rw [volume_real_axisBox_zero hu'_0, volume_real_axisBox_zero (fun i ↦ hu.1 i)]
      exact Finset.prod_le_prod₀ (fun i _ ↦ hu'_0 i) fun _ _ ↦ min_le_left _ _
    have hvol_w : 1 - volume.real (axisBox 0 w) < ε / 4 := by
      rw [volume_real_axisBox_zero (fun i ↦ hw_mem.1 i),
        show (1 : ℝ) = ∏ _i : Fin d, (1 : ℝ) by simp]
      exact (prod_sub_prod_le_sum Finset.univ w (fun _ ↦ 1) (fun i _ ↦ hw_mem.1 i)
        (fun i _ ↦ hw_mem.2 i) (fun _ _ ↦ le_rfl)).trans_lt
        (by simpa [w, sub_sub_cancel] using hdη)
    filter_upwards [eventually_ge_atTop 1,
      eventually_anchored_ge_of_tendsto_seqL2Star hω hu (half_pos hε),
      eventually_anchored_le_of_lt_one_of_tendsto_seqL2Star hω hu'_0 hu'_lt1
        (by positivity : 0 < ε / 4),
      eventually_anchored_ge_of_tendsto_seqL2Star hω hw_mem
        (by positivity : 0 < ε / 4)] with N hN1 hlo hu'_hi hw_lo
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hcnt_cover : (pointCount (seqPrefix ω N) (axisBox 0 u) : ℝ) +
        (pointCount (seqPrefix ω N) (axisBox 0 w) : ℝ) ≤
        (pointCount (seqPrefix ω N) (axisBox 0 u') : ℝ) +
          (pointCount (seqPrefix ω N) (axisBox 0 1) : ℝ) := by
      simp_rw [cast_pointCount_eq_sum_indicator, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      set z := seqPrefix ω N k
      by_cases hzu : z ∈ axisBox 0 u
      · have hz1 : z ∈ axisBox 0 1 := mem_axisBox.mpr fun i ↦
          ⟨(mem_axisBox.mp hzu i).1, (mem_axisBox.mp hzu i).2.trans_le (hu.2 i)⟩
        by_cases hzw : z ∈ axisBox 0 w
        · have hzu' : z ∈ axisBox 0 u' := mem_axisBox.mpr fun i ↦
            ⟨(mem_axisBox.mp hzu i).1,
              lt_min (mem_axisBox.mp hzu i).2 (mem_axisBox.mp hzw i).2⟩
          simp [hzu, hzw, hzu', hz1]
        · by_cases hzu' : z ∈ axisBox 0 u' <;> simp [hzu, hzw, hzu', hz1]
      · by_cases hzw : z ∈ axisBox 0 w
        · have hz1 : z ∈ axisBox 0 1 := mem_axisBox.mpr fun i ↦
            ⟨(mem_axisBox.mp hzw i).1, (mem_axisBox.mp hzw i).2.trans_le (hw_mem.2 i)⟩
          by_cases hzu' : z ∈ axisBox 0 u' <;> simp [hzu, hzw, hzu', hz1]
        · by_cases hzu' : z ∈ axisBox 0 u' <;> by_cases hz1 : z ∈ axisBox 0 1 <;>
            simp [hzu, hzw, hzu', hz1]
    have hcnt_div : (pointCount (seqPrefix ω N) (axisBox 0 u) : ℝ) / (N : ℝ) ≤
        (pointCount (seqPrefix ω N) (axisBox 0 u') : ℝ) / (N : ℝ) +
          ((pointCount (seqPrefix ω N) (axisBox 0 1) : ℝ) / (N : ℝ) -
            (pointCount (seqPrefix ω N) (axisBox 0 w) : ℝ) / (N : ℝ)) := by
      have hdiv := div_le_div_of_nonneg_right hcnt_cover hNpos.le
      rw [add_div, add_div] at hdiv; linarith
    have hcnt_1_le : (pointCount (seqPrefix ω N) (axisBox 0 1) : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hNpos).mpr (Nat.cast_le.mpr (pointCount_le _ _))
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  rw [isUniformlyDistributedCube_iff]
  intro x hx y hy hxy
  let corner (s : Finset (Fin d)) : Fin d → ℝ := fun i ↦ if i ∈ s then y i else x i
  have hcorner_mem (s : Finset (Fin d)) : corner s ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun i ↦ by dsimp only [corner]; split_ifs <;> [exact hy.1 i; exact hx.1 i],
     fun i ↦ by dsimp only [corner]; split_ifs <;> [exact hy.2 i; exact hx.2 i]⟩
  have hsum_ie (a b : Fin d → ℝ) :
      ∏ i : Fin d, (b i - a i) =
        ∑ s : Finset (Fin d), (-1 : ℝ) ^ (Finset.univ \ s).card *
          ∏ i : Fin d, if i ∈ s then b i else a i := by
    rw [show ∏ i : Fin d, (b i - a i) =
          ∏ i ∈ (Finset.univ : Finset (Fin d)), (b i + (-a i)) from
        Finset.prod_congr rfl fun _ _ ↦ sub_eq_add_neg _ _, Finset.prod_add,
      show (Finset.univ : Finset (Fin d)).powerset = Finset.univ by ext; simp]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_neg, ← mul_assoc, mul_comm (∏ i ∈ s, b i), mul_assoc]
    congr 1; symm; rw [Finset.prod_ite]; congr 1 <;>
      exact Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl
  have hvol_ie : volume.real (axisBox x y) =
      ∑ s : Finset (Fin d), (-1 : ℝ) ^ (Finset.univ \ s).card *
        volume.real (axisBox 0 (corner s)) := by
    rw [volume_real_axisBox hxy, hsum_ie x y]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [volume_real_axisBox_zero fun i ↦ (hcorner_mem s).1 i]
  have hcnt_ie (N : ℕ) : (pointCount (seqPrefix ω N) (axisBox x y) : ℝ) / (N : ℝ) =
      ∑ s : Finset (Fin d), (-1 : ℝ) ^ (Finset.univ \ s).card *
        ((pointCount (seqPrefix ω N) (axisBox 0 (corner s)) : ℝ) / (N : ℝ)) := by
    simp_rw [← mul_div_assoc, ← Finset.sum_div]; congr 1
    simp_rw [cast_pointCount_eq_sum_indicator, axisBox_def, indicator_pi_prod]
    have hterm (k : Fin N) :
        ∏ i : Fin d, (Set.Ico (x i) (y i)).indicator (1 : ℝ → ℝ) (seqPrefix ω N k i) =
        ∑ s : Finset (Fin d), (-1 : ℝ) ^ (Finset.univ \ s).card *
          ∏ i : Fin d, (Set.Ico 0 (corner s i)).indicator (1 : ℝ → ℝ) (seqPrefix ω N k i) := by
      have h1d (i : Fin d) :
          (Set.Ico (x i) (y i)).indicator (1 : ℝ → ℝ) (seqPrefix ω N k i) =
            (Set.Ico 0 (y i)).indicator (1 : ℝ → ℝ) (seqPrefix ω N k i) -
              (Set.Ico 0 (x i)).indicator (1 : ℝ → ℝ) (seqPrefix ω N k i) := by
        set p := seqPrefix ω N k i
        by_cases h0 : 0 ≤ p
        · by_cases h1 : p < x i
          · simp [Set.mem_Ico, h0, h1, h1.trans_le (hxy i), not_le.mpr h1]
          · push Not at h1
            by_cases h2 : p < y i <;> simp [Set.mem_Ico, h0, h1, h2, not_lt.mpr h1]
        · simp [Set.mem_Ico, h0, show ¬ x i ≤ p from fun h ↦ h0 ((hx.1 i).trans h)]
      rw [Finset.prod_congr rfl fun i _ ↦ h1d i, hsum_ie]
      refine Finset.sum_congr rfl fun s _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
      dsimp only [corner]; split_ifs <;> rfl
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.mul_sum]; simp only [Pi.zero_apply]
  rw [hvol_ie]; simp_rw [hcnt_ie]
  have htend_sum : ∀ S : Finset (Finset (Fin d)),
      Tendsto (fun N : ℕ ↦ ∑ s ∈ S, (-1 : ℝ) ^ (Finset.univ \ s).card *
        ((pointCount (seqPrefix ω N) (axisBox 0 (corner s)) : ℝ) / (N : ℝ)))
        atTop (nhds (∑ s ∈ S, (-1 : ℝ) ^ (Finset.univ \ s).card *
          volume.real (axisBox 0 (corner s)))) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert s S hs ih =>
      simpa only [Finset.sum_insert hs] using
        ((hanch (corner s) (hcorner_mem s)).const_mul _).add ih
  exact htend_sum Finset.univ

/-- Unconditional six-way equivalence between uniform distribution in $[0, 1]^d$ and vanishing
normalized $L_\infty$ (extreme and star) and $L_2$ (star, extreme, and periodic) sequence
discrepancies. -/
theorem isUniformlyDistributedCube_l2_tfae {d : ℕ} (ω : ℕ → Fin d → ℝ) :
    List.TFAE
      [IsUniformlyDistributedCube ω,
       Filter.Tendsto (seqExtremeDiscrepancy ω) Filter.atTop (nhds 0),
       Filter.Tendsto (seqStarDiscrepancy ω) Filter.atTop (nhds 0),
       Filter.Tendsto (seqL2StarDiscrepancy ω) Filter.atTop (nhds 0),
       Filter.Tendsto (seqL2ExtremeDiscrepancy ω) Filter.atTop (nhds 0),
       Filter.Tendsto (seqL2PeriodicDiscrepancy ω) Filter.atTop (nhds 0)] := by
  tfae_have 1 → 2 := (isUniformlyDistributedCube_iff_tendsto_seqExtremeDiscrepancy ω).mp
  tfae_have 2 → 3 := (tendsto_seqExtremeDiscrepancy_iff_tendsto_seqStarDiscrepancy ω).mp
  tfae_have 3 → 4 := fun h ↦
    squeeze_zero (seqL2StarDiscrepancy_nonneg ω) (seqL2StarDiscrepancy_le_seqStarDiscrepancy ω) h
  tfae_have 4 → 1 := ud_of_tendsto_seqL2StarDiscrepancy
  tfae_have 2 → 6 := fun h ↦
    squeeze_zero (seqL2PeriodicDiscrepancy_nonneg ω)
      (seqL2PeriodicDiscrepancy_le_two_pow_mul_seqExtremeDiscrepancy ω)
      (by simpa using h.const_mul ((2 : ℝ) ^ d))
  tfae_have 6 → 5 := fun h ↦
    squeeze_zero (seqL2ExtremeDiscrepancy_nonneg ω) (seqL2ExtremeDiscrepancy_le_periodic ω) h
  tfae_have 5 → 1 := ud_of_tendsto_seqL2ExtremeDiscrepancy
  tfae_finish

/-- Uniform distribution in $[0, 1]^d$ is unconditionally equivalent to
$N^{-1} L_{2, N}(\omega) \to 0$. -/
theorem isUniformlyDistributedCube_iff_tendsto_seqL2StarDiscrepancy {d : ℕ}
    (ω : ℕ → Fin d → ℝ) :
    IsUniformlyDistributedCube ω ↔
      Filter.Tendsto (seqL2StarDiscrepancy ω) Filter.atTop (nhds 0) :=
  (isUniformlyDistributedCube_l2_tfae ω).out 1 4

/-- Uniform distribution in $[0, 1]^d$ is unconditionally equivalent to
$N^{-1} L_{2, N}^{\mathrm{extr}}(\omega) \to 0$. -/
theorem isUniformlyDistributedCube_iff_tendsto_seqL2ExtremeDiscrepancy {d : ℕ}
    (ω : ℕ → Fin d → ℝ) :
    IsUniformlyDistributedCube ω ↔
      Filter.Tendsto (seqL2ExtremeDiscrepancy ω) Filter.atTop (nhds 0) :=
  (isUniformlyDistributedCube_l2_tfae ω).out 1 5

/-- Uniform distribution in $[0, 1]^d$ is unconditionally equivalent to
$N^{-1} L_{2, N}^{\mathrm{per}}(\omega) \to 0$. -/
theorem isUniformlyDistributedCube_iff_tendsto_seqL2PeriodicDiscrepancy {d : ℕ}
    (ω : ℕ → Fin d → ℝ) :
    IsUniformlyDistributedCube ω ↔
      Filter.Tendsto (seqL2PeriodicDiscrepancy ω) Filter.atTop (nhds 0) :=
  (isUniformlyDistributedCube_l2_tfae ω).out 1 6

/-- For any sequence $\omega$ with $\omega_n \in [0, 1)^d$ for all $n \ge 1$, uniform distribution
in $[0, 1]^d$ is equivalent to vanishing Zinterhof diaphony $F_N(\mathcal{P}_N(\omega)) \to 0$. -/
theorem isUniformlyDistributedCube_iff_tendsto_diaphony {d : ℕ} {ω : ℕ → Fin d → ℝ}
    (hω : ∀ n, 1 ≤ n → ω n ∈ unitCube d) :
    IsUniformlyDistributedCube ω ↔
      Filter.Tendsto (fun N ↦ diaphony (seqPrefix ω N)) Filter.atTop (nhds 0) := by
  rw [isUniformlyDistributedCube_iff_tendsto_seqL2PeriodicDiscrepancy]
  have hspos : (0 : ℝ) < Real.sqrt ((3 : ℝ) ^ d) := Real.sqrt_pos.mpr (by positivity)
  have hev : (fun N : ℕ ↦ diaphony (seqPrefix ω N)) =ᶠ[atTop]
      fun N ↦ Real.sqrt ((3 : ℝ) ^ d) * seqL2PeriodicDiscrepancy ω N := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hpre : ∀ k : Fin N, seqPrefix ω N k ∈ unitCube d := fun k ↦ by
      rw [seqPrefix_apply]; exact hω (k.val + 1) (by omega)
    rw [seqL2PeriodicDiscrepancy_def, l2PeriodicDiscrepancy_eq_diaphony hN1 hpre]
    field_simp [hNpos.ne', hspos.ne']
  constructor
  · intro h
    exact (by simpa using h.const_mul (Real.sqrt ((3 : ℝ) ^ d)) :
      Tendsto (fun N ↦ Real.sqrt ((3 : ℝ) ^ d) * seqL2PeriodicDiscrepancy ω N) atTop
        (nhds 0)).congr' hev.symm
  · intro h
    have hm := (h.congr' hev).const_mul (Real.sqrt ((3 : ℝ) ^ d))⁻¹
    simpa [inv_mul_cancel_left₀ hspos.ne'] using hm

/-! ### 4. Centred Regular Grid and Niederreiter's 1D Monotone Identity -/

/-- The $N$-point centred regular grid $k \mapsto (2k + 1) / (2N)$ in $[0, 1)$. -/
noncomputable def centeredRegularGrid (N : ℕ) (k : Fin N) : ℝ :=
  (2 * (k.val : ℝ) + 1) / (2 * (N : ℝ))

theorem centeredRegularGrid_def (N : ℕ) :
    centeredRegularGrid N = fun k : Fin N ↦ (2 * (k.val : ℝ) + 1) / (2 * (N : ℝ)) := rfl

@[simp, grind =] theorem centeredRegularGrid_apply (N : ℕ) (k : Fin N) :
    centeredRegularGrid N k = (2 * (k.val : ℝ) + 1) / (2 * (N : ℝ)) := rfl

/-- Every point of `centeredRegularGrid N` lies in $[0, 1)$. -/
theorem centeredRegularGrid_mem_Ico {N : ℕ} (k : Fin N) :
    centeredRegularGrid N k ∈ Set.Ico (0 : ℝ) 1 := by
  have hk := k.isLt
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    positivity
  have hnum : 2 * (k.val : ℝ) + 1 < 2 * (N : ℝ) := by
    exact_mod_cast (show 2 * k.val + 1 < 2 * N by omega)
  rw [centeredRegularGrid_apply, Set.mem_Ico, div_lt_one h2N]
  exact ⟨div_nonneg (by positivity) h2N.le, hnum⟩

/-- `centeredRegularGrid N` is strictly increasing on `Fin N`. -/
theorem strictMono_centeredRegularGrid (N : ℕ) : StrictMono (centeredRegularGrid N) := by
  intro j k hjk
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by
    have hk := k.isLt
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    positivity
  rw [centeredRegularGrid_apply, centeredRegularGrid_apply, div_lt_div_iff_of_pos_right h2N]
  have hlt : (j.val : ℝ) < (k.val : ℝ) := by exact_mod_cast hjk
  linarith

/-- Underlying finite point set $\Gamma_N = \{(2k + 1) / (2N) : k \in \mathrm{Fin}\,N\}$ of the
centred regular grid. -/
noncomputable def centeredRegularGridSet (N : ℕ) : Set ℝ :=
  Set.range (centeredRegularGrid N)

theorem centeredRegularGridSet_def (N : ℕ) :
    centeredRegularGridSet N = Set.range (centeredRegularGrid N) := rfl

@[simp, grind =] theorem mem_centeredRegularGridSet {N : ℕ} {x : ℝ} :
    x ∈ centeredRegularGridSet N ↔ ∃ k : Fin N, centeredRegularGrid N k = x := Iff.rfl

/-- `centeredRegularGridSet N` is finite for every $N \in \mathbb{N}$. -/
theorem centeredRegularGridSet_finite (N : ℕ) : (centeredRegularGridSet N).Finite :=
  Set.finite_range (centeredRegularGrid N)

private lemma sum_max_of_monotone {N : ℕ} {y : Fin N → ℝ} (hmono : Monotone y) :
    ∑ k : Fin N, ∑ l : Fin N, max (y k) (y l) =
      ∑ k : Fin N, (2 * (k.val : ℝ) + 1) * y k := by
  have hsplit (k l : Fin N) :
      max (y k) (y l) =
        (if l ≤ k then y k else 0) + (if k < l then y l else 0) := by
    rcases le_or_gt l k with hle | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim,
        ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hle h).elim, add_zero, max_eq_left (hmono hle)]
    · rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hgt).elim, zero_add, max_eq_right (hmono hgt.le)]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l ↦ if k < l then y l else 0)]
  have h1 : ∑ k : Fin N, ∑ l : Fin N, (if l ≤ k then y k else 0) =
      ∑ k : Fin N, ((k.val : ℝ) + 1) * y k := Finset.sum_congr rfl fun k _ ↦ by
    rw [← Finset.sum_filter, show (Finset.univ.filter fun l : Fin N ↦ l ≤ k) = Finset.Iic k by
      ext; simp, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have h2 : ∑ l : Fin N, ∑ k : Fin N, (if k < l then y l else 0) =
      ∑ l : Fin N, (l.val : ℝ) * y l := Finset.sum_congr rfl fun l _ ↦ by
    rw [← Finset.sum_filter, show (Finset.univ.filter fun k : Fin N ↦ k < l) = Finset.Iio l by
      ext; simp, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_odd_sq_fin (N : ℕ) :
    3 * ∑ k : Fin N, (2 * (k.val : ℝ) + 1) ^ 2 = (N : ℝ) * (4 * (N : ℝ) ^ 2 - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (2 * (k : ℝ) + 1) ^ 2) N]
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- Niederreiter's one-dimensional monotone $L_2$ star discrepancy identity: for $N \ge 1$ and
$0 \le y_0 \le \dots \le y_{N-1} < 1$,
$(L_{2, N}(\mathcal{P}))^2 = N \sum_{k=0}^{N-1} (y_k - \frac{2k + 1}{2N})^2 + \frac{1}{12}$. -/
theorem l2StarDiscrepancySq_one_of_monotone {N : ℕ} (hN : 1 ≤ N) {P : Fin N → Fin 1 → ℝ}
    (hP : ∀ k, P k ∈ unitCube 1) (hmono : Monotone fun k ↦ P k 0) :
    l2StarDiscrepancySq P =
      (N : ℝ) * ∑ k : Fin N, (P k 0 - centeredRegularGrid N k) ^ 2 + 1 / 12 := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [l2StarDiscrepancySq_eq_warnock hP]; simp only [pow_one, Fin.prod_univ_one]
  have h1 : ∑ k : Fin N, (1 - (P k 0) ^ 2) = (N : ℝ) - ∑ k : Fin N, (P k 0) ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have h2 : ∑ k : Fin N, ∑ l : Fin N, (1 - max (P k 0) (P l 0)) =
      (N : ℝ) ^ 2 - ∑ k : Fin N, (2 * (k.val : ℝ) + 1) * P k 0 := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← sq]
    rw [sum_max_of_monotone hmono]
  have h3 : (N : ℝ) * ∑ k : Fin N, (P k 0 - centeredRegularGrid N k) ^ 2 =
      (N : ℝ) * (∑ k : Fin N, (P k 0) ^ 2) - (∑ k : Fin N, (2 * (k.val : ℝ) + 1) * P k 0) +
        (1 / (4 * (N : ℝ))) * ∑ k : Fin N, (2 * (k.val : ℝ) + 1) ^ 2 := by
    simp_rw [centeredRegularGrid_apply, show ∀ k : Fin N,
        (P k 0 - (2 * (k.val : ℝ) + 1) / (2 * (N : ℝ))) ^ 2 =
          (P k 0) ^ 2 - ((2 * (k.val : ℝ) + 1) * P k 0) / (N : ℝ) +
            (2 * (k.val : ℝ) + 1) ^ 2 / (4 * (N : ℝ) ^ 2) by
      intro k; field_simp [hNne]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
    field_simp [hNne]
  have hodd : ∑ k : Fin N, (2 * (k.val : ℝ) + 1) ^ 2 =
      (N : ℝ) * (4 * (N : ℝ) ^ 2 - 1) / 3 := by linarith [sum_odd_sq_fin N]
  rw [h1, h2, h3, hodd]; field_simp [hNne]; ring

/-- Universal one-dimensional lower bound: $(L_{2, N}(\mathcal{P}))^2 \ge 1 / 12$ for every
$N \ge 1$ and every $N$-point configuration in $[0, 1)^1$. -/
theorem twelfth_le_l2StarDiscrepancySq_one {N : ℕ} (hN : 1 ≤ N) {P : Fin N → Fin 1 → ℝ}
    (hP : ∀ k, P k ∈ unitCube 1) :
    1 / 12 ≤ l2StarDiscrepancySq P := by
  let σ : Equiv.Perm (Fin N) := Tuple.sort fun k ↦ P k 0
  rw [← l2StarDiscrepancySq_comp_equiv P σ,
    l2StarDiscrepancySq_one_of_monotone (P := P ∘ σ) hN (fun k ↦ hP (σ k))
      (Tuple.monotone_sort fun k ↦ P k 0)]
  have hnn : 0 ≤ (N : ℝ) * ∑ k : Fin N, ((P ∘ σ) k 0 - centeredRegularGrid N k) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- The $N$-point centred regular grid attains $(L_{2, N}(\Gamma_N))^2 = 1 / 12$ for every
$N \ge 1$. -/
theorem l2StarDiscrepancySq_centeredRegularGrid {N : ℕ} (hN : 1 ≤ N) :
    l2StarDiscrepancySq (fun k (_ : Fin 1) ↦ centeredRegularGrid N k) = 1 / 12 := by
  rw [l2StarDiscrepancySq_one_of_monotone hN
    (fun k ↦ mem_unitCube.mpr fun _ ↦ centeredRegularGrid_mem_Ico k)
    (strictMono_centeredRegularGrid N).monotone]
  simp

/-- Uniqueness for monotone one-dimensional configurations: for $N \ge 1$,
$(L_{2, N}(\mathcal{P}))^2 = 1 / 12$ if and only if $\mathcal{P}$ coincides with
`centeredRegularGrid N`. -/
theorem l2StarDiscrepancySq_one_eq_twelfth_iff_of_monotone {N : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Fin 1 → ℝ} (hP : ∀ k, P k ∈ unitCube 1) (hmono : Monotone fun k ↦ P k 0) :
    l2StarDiscrepancySq P = 1 / 12 ↔ (fun k ↦ P k 0) = centeredRegularGrid N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [l2StarDiscrepancySq_one_of_monotone hN hP hmono, add_eq_right,
    mul_eq_zero, or_iff_right hNpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero, funext_iff]

/-- Equality characterization for arbitrary one-dimensional configurations in $[0, 1)^1$: for
$N \ge 1$, $(L_{2, N}(\mathcal{P}))^2 = 1 / 12$ if and only if sorting $\mathcal{P}$ yields
`centeredRegularGrid N`. -/
theorem l2StarDiscrepancySq_one_eq_twelfth_iff {N : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Fin 1 → ℝ} (hP : ∀ k, P k ∈ unitCube 1) :
    l2StarDiscrepancySq P = 1 / 12 ↔
      (fun k ↦ P (Tuple.sort (fun j ↦ P j 0) k) 0) = centeredRegularGrid N := by
  let σ : Equiv.Perm (Fin N) := Tuple.sort fun j ↦ P j 0
  rw [← l2StarDiscrepancySq_comp_equiv P σ]
  exact l2StarDiscrepancySq_one_eq_twelfth_iff_of_monotone (P := P ∘ σ) hN (fun k ↦ hP (σ k))
    (Tuple.monotone_sort fun j ↦ P j 0)

/-- Among nondecreasing $N$-point configurations in $[0, 1)^1$ ($N \ge 1$), `centeredRegularGrid N`
is the unique global minimizer of `l2StarDiscrepancy`. -/
theorem argminOn_l2StarDiscrepancy_one_monotone {N : ℕ} (hN : 1 ≤ N) :
    argminOn {P : Fin N → Fin 1 → ℝ | (∀ k, P k ∈ unitCube 1) ∧ Monotone fun k ↦ P k 0}
      l2StarDiscrepancy =
      {fun k _ ↦ centeredRegularGrid N k} := by
  let M : Set (Fin N → Fin 1 → ℝ) :=
    {P | (∀ k, P k ∈ unitCube 1) ∧ Monotone fun k ↦ P k 0}
  let G : Fin N → Fin 1 → ℝ := fun k _ ↦ centeredRegularGrid N k
  have hG_mem : G ∈ M := ⟨fun k ↦ mem_unitCube.mpr fun _ ↦ centeredRegularGrid_mem_Ico k,
    (strictMono_centeredRegularGrid N).monotone⟩
  have hcomp : argminOn M l2StarDiscrepancy = argminOn M l2StarDiscrepancySq :=
    argminOn_comp_strictMonoOn (f := l2StarDiscrepancySq) (g := Real.sqrt) (s := Set.Ici 0)
      (fun P _ ↦ l2StarDiscrepancySq_nonneg P) Real.strictMonoOn_sqrt
  change argminOn M l2StarDiscrepancy = {G}
  rw [hcomp, ← argminOn_congr_add_const M l2StarDiscrepancySq (-(1 / 12 : ℝ))]
  ext P; simp only [mem_argminOn_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hPM, hmin⟩
    have hle := hmin G hG_mem
    rw [l2StarDiscrepancySq_centeredRegularGrid hN] at hle
    have hge := twelfth_le_l2StarDiscrepancySq_one hN hPM.1
    have heq : l2StarDiscrepancySq P = 1 / 12 := by linarith
    have hfun := (l2StarDiscrepancySq_one_eq_twelfth_iff_of_monotone hN hPM.1 hPM.2).mp heq
    ext k i; fin_cases i; exact congr_fun hfun k
  · rintro rfl
    refine ⟨hG_mem, fun Q hQM ↦ ?_⟩
    rw [l2StarDiscrepancySq_centeredRegularGrid hN]
    linarith [twelfth_le_l2StarDiscrepancySq_one hN hQM.1]

/-! ### 5. Base-$b$ Radical-Inverse Shifts and Van der Corput Sequences -/

/-- Block-shift identity for `radicalInverse` in base $b > 1$:
$\phi_b(b^r t + s) = \phi_b(s) + \phi_b(t) / b^r$ whenever $s < b^r$. -/
theorem radicalInverse_mul_pow_add {b : ℕ} (hb : 1 < b) (r t : ℕ) {s : ℕ} (hs : s < b ^ r) :
    radicalInverse b (b ^ r * t + s) =
      radicalInverse b s + radicalInverse b t / (b : ℝ) ^ r := by
  induction r generalizing s with
  | zero =>
    obtain rfl : s = 0 := by simpa using hs
    simp
  | succ r ih =>
    have hbpos : 0 < b := by omega
    have hbpos_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbpos
    have hbr_ne : (b : ℝ) ^ r ≠ 0 := by positivity
    have hmul : b ^ (r + 1) * t + s = s + b * (b ^ r * t) := by rw [pow_succ']; ring
    have hmod : (b ^ (r + 1) * t + s) % b = s % b := by rw [hmul, Nat.add_mul_mod_self_left]
    have hdiv : (b ^ (r + 1) * t + s) / b = b ^ r * t + s / b := by
      rw [hmul, Nat.add_mul_div_left _ _ hbpos, add_comm]
    have hs_div : s / b < b ^ r := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    rw [radicalInverse_rec hb (b ^ (r + 1) * t + s), hmod, hdiv, ih hs_div,
      radicalInverse_rec hb s, pow_succ]
    field_simp [hbpos_r.ne', hbr_ne]; ring

/-- Scaling identity $\phi_b(b^r t) = \phi_b(t) / b^r$ for $b > 1$. -/
theorem radicalInverse_mul_pow {b : ℕ} (hb : 1 < b) (r t : ℕ) :
    radicalInverse b (b ^ r * t) = radicalInverse b t / (b : ℝ) ^ r := by
  simpa using radicalInverse_mul_pow_add hb r t (s := 0) (pow_pos (by omega) r)

/-- Evaluation $\phi_b(b^r) = 1 / b^{r + 1}$ at powers of the base $b > 1$. -/
theorem radicalInverse_pow {b : ℕ} (hb : 1 < b) (r : ℕ) :
    radicalInverse b (b ^ r) = 1 / (b : ℝ) ^ (r + 1) := by
  have h1 : radicalInverse b 1 = 1 / (b : ℝ) := by
    rw [radicalInverse_rec hb 1, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb, radicalInverse_zero]
    simp
  rw [show b ^ r = b ^ r * 1 by simp, radicalInverse_mul_pow hb r 1, h1, div_div, ← pow_succ']

private def revDigitsBlock (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, s => (s % b) * b ^ r + revDigitsBlock b r (s / b)

private lemma revDigitsBlock_lt {b : ℕ} (hb : 1 < b) : ∀ r s, revDigitsBlock b r s < b ^ r
  | 0, _ => by simp [revDigitsBlock]
  | r + 1, s => by
    simp only [revDigitsBlock]
    have h1 := revDigitsBlock_lt hb r (s / b)
    have h2 : s % b + 1 ≤ b := Nat.mod_lt s (by omega)
    calc (s % b) * b ^ r + revDigitsBlock b r (s / b) < (s % b + 1) * b ^ r := by nlinarith
      _ ≤ b * b ^ r := Nat.mul_le_mul_right _ h2
      _ = b ^ (r + 1) := by rw [pow_succ']

private lemma revDigitsBlock_injOn {b : ℕ} (hb : 1 < b) :
    ∀ r {m n : ℕ}, m < b ^ r → n < b ^ r →
      revDigitsBlock b r m = revDigitsBlock b r n → m = n
  | 0, m, n, hm, hn, _ => by simp at hm hn; omega
  | r + 1, m, n, hm, hn, h => by
    simp only [revDigitsBlock] at h
    have hbr : 0 < b ^ r := pow_pos (by omega) r
    have hrm := revDigitsBlock_lt hb r (m / b); have hrn := revDigitsBlock_lt hb r (n / b)
    have hmod : m % b = n % b := by
      have hdiv := congrArg (· / b ^ r) h
      rwa [Nat.mul_comm (m % b), Nat.mul_comm (n % b), Nat.mul_add_div hbr, Nat.mul_add_div hbr,
        Nat.div_eq_of_lt hrm, Nat.div_eq_of_lt hrn, add_zero, add_zero] at hdiv
    have hrem : revDigitsBlock b r (m / b) = revDigitsBlock b r (n / b) := by
      have hmod' := congrArg (· % b ^ r) h
      rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hrm, Nat.mod_eq_of_lt hrn] at hmod'
    have hdiv_eq := revDigitsBlock_injOn hb r (Nat.div_lt_of_lt_mul (by rwa [← pow_succ']))
      (Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])) hrem
    have h1 := Nat.div_add_mod m b; have h2 := Nat.div_add_mod n b
    rw [hdiv_eq, hmod] at h1; omega

private lemma radicalInverse_eq_revDigitsBlock_div {b : ℕ} (hb : 1 < b) :
    ∀ r {s : ℕ}, s < b ^ r → radicalInverse b s = (revDigitsBlock b r s : ℝ) / (b : ℝ) ^ r
  | 0, s, hs => by
    obtain rfl : s = 0 := Nat.lt_one_iff.mp hs
    simp [revDigitsBlock]
  | r + 1, s, hs => by
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hbr : (0 : ℝ) < (b : ℝ) ^ r := pow_pos hbpos r
    have hs_div : s / b < b ^ r := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    rw [radicalInverse_rec hb s, radicalInverse_eq_revDigitsBlock_div hb r hs_div]
    simp only [revDigitsBlock]; push_cast
    field_simp [hbpos.ne', hbr.ne']; rw [pow_succ']; ring

private noncomputable def revDigitsPerm {b : ℕ} (hb : 1 < b) (r : ℕ) : Equiv.Perm (Fin (b ^ r)) :=
  Equiv.ofBijective (fun k : Fin (b ^ r) ↦ ⟨revDigitsBlock b r k.val, revDigitsBlock_lt hb r k.val⟩)
    (Finite.injective_iff_bijective.mp fun j k hjk ↦
      Fin.ext (revDigitsBlock_injOn hb r j.isLt k.isLt (congrArg Fin.val hjk)))

/-- On `{0, ..., b^r - 1}` ($b > 1$), `radicalInverse b` has image equal to the uniform grid
`{w / b^r : 0 ≤ w < b^r}`. -/
theorem image_range_radicalInverse_pow {b : ℕ} (hb : 1 < b) (r : ℕ) :
    (Finset.range (b ^ r)).image (radicalInverse b) =
      (Finset.range (b ^ r)).image (fun w : ℕ ↦ (w : ℝ) / (b : ℝ) ^ r) := by
  let e := revDigitsPerm hb r
  ext x; simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(e ⟨s, hs⟩).val, (e ⟨s, hs⟩).isLt,
      (radicalInverse_eq_revDigitsBlock_div hb r hs).symm⟩
  · rintro ⟨w, hw, rfl⟩
    let k := e.symm ⟨w, hw⟩
    have hek : (e k).val = w := congrArg Fin.val (e.apply_symm_apply ⟨w, hw⟩)
    exact ⟨k.val, k.isLt, (radicalInverse_eq_revDigitsBlock_div hb r k.isLt).trans
      (by rw [show revDigitsBlock b r k.val = (e k).val from rfl, hek])⟩

/-- Reindexing any sum over `{0, ..., b^r - 1}` along `radicalInverse b` ($b > 1$) yields the sum
over the uniform grid `w / b^r`. -/
theorem sum_range_radicalInverse_pow {α : Type*} [AddCommMonoid α] {b : ℕ} (hb : 1 < b)
    (r : ℕ) (f : ℝ → α) :
    ∑ s ∈ Finset.range (b ^ r), f (radicalInverse b s) =
      ∑ w ∈ Finset.range (b ^ r), f ((w : ℝ) / (b : ℝ) ^ r) := by
  let e := revDigitsPerm hb r
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have hcongr (k : Fin (b ^ r)) :
      f (radicalInverse b k.val) = f (((e k).val : ℝ) / (b : ℝ) ^ r) := by
    rw [radicalInverse_eq_revDigitsBlock_div hb r k.isLt]; rfl
  simp_rw [hcongr]
  exact Equiv.sum_comp e fun w : Fin (b ^ r) ↦ f ((w.val : ℝ) / (b : ℝ) ^ r)

/-- Finite base-$b$ digit-sum formula ($b > 1$): for $n < b^m$,
$\phi_b(n) = \sum_{j=0}^{m-1} (\lfloor n / b^j \rfloor \bmod b) b^{-j - 1}$. -/
theorem radicalInverse_eq_sum_digits {b : ℕ} (hb : 1 < b) (m n : ℕ) (hn : n < b ^ m) :
    radicalInverse b n =
      ∑ j ∈ Finset.range m, (((n / b ^ j) % b : ℕ) : ℝ) / (b : ℝ) ^ (j + 1) := by
  induction m generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using hn
    simp
  | succ m ih =>
    have hdiv_lt : n / b < b ^ m := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    rw [radicalInverse_rec hb n, ih (n / b) hdiv_lt, Finset.sum_range_succ',
      pow_zero, Nat.div_one, pow_one, add_div, Finset.sum_div, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.div_div_eq_div_mul, ← pow_succ', div_div, ← pow_succ]

/-- The base-$2$ van der Corput sequence $n \mapsto \phi_2(n)$. -/
noncomputable def vanDerCorput (n : ℕ) : ℝ :=
  radicalInverse 2 n

theorem vanDerCorput_def (n : ℕ) : vanDerCorput n = radicalInverse 2 n := rfl

@[simp, grind =] theorem vanDerCorput_zero : vanDerCorput 0 = 0 := by
  simp [vanDerCorput_def]

/-- Every element of `vanDerCorput` lies in $[0, 1)$. -/
theorem vanDerCorput_mem_Ico (n : ℕ) : vanDerCorput n ∈ Set.Ico (0 : ℝ) 1 :=
  radicalInverse_mem_Ico 2 n

/-- At powers of $2$, `vanDerCorput (2 ^ r) = 1 / 2 ^ (r + 1)`. -/
theorem vanDerCorput_pow_two (r : ℕ) : vanDerCorput (2 ^ r) = 1 / (2 : ℝ) ^ (r + 1) :=
  radicalInverse_pow one_lt_two r

/-- The symmetrized van der Corput sequence: $v(n / 2)$ for even $n$ and $1 - v(\lfloor n / 2
\rfloor)$ for odd $n$. -/
noncomputable def symmVanDerCorput (n : ℕ) : ℝ :=
  if Even n then vanDerCorput (n / 2) else 1 - vanDerCorput (n / 2)

theorem symmVanDerCorput_def (n : ℕ) :
    symmVanDerCorput n = if Even n then vanDerCorput (n / 2) else 1 - vanDerCorput (n / 2) := rfl

@[simp, grind =] theorem symmVanDerCorput_two_mul (n : ℕ) :
    symmVanDerCorput (2 * n) = vanDerCorput n := by
  simp [symmVanDerCorput_def]

@[simp, grind =] theorem symmVanDerCorput_two_mul_add_one (n : ℕ) :
    symmVanDerCorput (2 * n + 1) = 1 - vanDerCorput n := by
  have hodd : ¬ Even (2 * n + 1) := by simp
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [symmVanDerCorput_def, hodd, hdiv]

/-- Every element of `symmVanDerCorput` lies in $[0, 1]$. -/
theorem symmVanDerCorput_mem_Icc (n : ℕ) : symmVanDerCorput n ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := vanDerCorput_mem_Ico (n / 2)
  rw [symmVanDerCorput_def]; split_ifs <;> exact ⟨by linarith, by linarith⟩

end NumberTheory.Discrepancy
