module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Unconditional
public import TauCeti.MeasureTheory.Function.Lp.Dual

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.ConjExponents

/-!
# Dyadic Block Haar Systems and Diagonal-Dominant Invertibility in $L^p([0,1])$

Finite-level unions of dyadic cells (`DyadicBlockSet`), dyadic block Haar trees (`BlockHaarTree`),
their isometric embeddings (`BlockHaarTree.embed`), norm-one adjoint retractions
(`BlockHaarTree.retract`), and diagonal-dominant left invertibility on $\ker(\mathrm{coord}_0)$
(`BlockHaarTree.exists_retract_comp_of_matrix_bounds`) in $L^p([0,1]; \mathbb{K})$ for any
`RCLike` scalar field `𝕜` under standard Lean axioms.
-/

public section

noncomputable section

open scoped ENNReal unitInterval
open MeasureTheory Filter Topology

namespace PaperLib.MeasureTheory.unitInterval

open TauCeti.unitInterval

/-! ### Auxiliary helpers -/

private lemma coeFn_finset_sum_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    {ι : Type*} (s : Finset ι) (f : ι → Lp 𝕜 p (volume : Measure unitInterval)) :
    (⇑(∑ i ∈ s, f i) : unitInterval → 𝕜) =ᵐ[volume] fun x ↦ ∑ i ∈ s, (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero 𝕜 p (volume : Measure unitInterval)] with _ _; simp
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [Finset.sum_insert ha, hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma clm_ext_haarBasis {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {L₁ L₂ : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] E}
    (h : ∀ n, L₁ (haarBasis 𝕜 p hp_top n) = L₂ (haarBasis 𝕜 p hp_top n)) : L₁ = L₂ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hproj := (haarBasis 𝕜 p hp_top).tendsto_proj f
  exact tendsto_nhds_unique (((L₁.continuous.tendsto f).comp hproj).congr fun N ↦ by
    dsimp only [Function.comp_def]; rw [SchauderBasis.proj_apply, map_sum, map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, map_smul, h n])
    ((L₂.continuous.tendsto f).comp hproj)

private lemma nat_log_eq_of_Ico {M m : ℕ} (h1 : 2 ^ M ≤ m) (h2 : m < 2 ^ (M + 1)) :
    Nat.log 2 m = M :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, (lt_of_lt_of_le (by positivity) h1).ne'⟩)).2 ⟨h1, h2⟩

private lemma child_mem_Ico {L m e : ℕ} (h1 : 2 ^ L ≤ m) (h2 : m < 2 ^ (L + 1)) (he : e < 2) :
    2 ^ (L + 1) ≤ 2 * m + e ∧ 2 * m + e < 2 ^ (L + 2) := by
  have : 2 ^ (L + 1) = 2 * 2 ^ L := pow_succ' 2 L
  have : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := pow_succ' 2 (L + 1); omega

private lemma sum_indicator_of_mem {ι α M : Type*} [AddCommMonoid M] {s : Finset ι}
    {S : ι → Set α} (hdisj : (s : Set ι).PairwiseDisjoint S) (a : ι → M)
    {i₀ : ι} (hi₀ : i₀ ∈ s) {x : α} (hx : x ∈ S i₀) :
    ∑ i ∈ s, (S i).indicator (fun _ ↦ a i) x = a i₀ :=
  (Finset.sum_eq_single i₀ (fun _ hi hne ↦
    Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hi₀ hi hne.symm) hx) _)
    (fun h ↦ (h hi₀).elim)).trans (Set.indicator_of_mem hx _)

private lemma haarFun_sq_eq_indicator {n : ℕ} (hn : 0 < n) (x : unitInterval) :
    haarFun n x * haarFun n x = (dyadicCell n).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ dyadicCell n
  · rcases (dyadicCell_eq_union hn).subset hx with h | h <;>
      simp [Set.indicator_of_mem hx, haarFun_eq_one, haarFun_eq_neg_one, hn, h]
  · simp [Set.indicator_of_notMem hx, haarFun_eq_zero hn hx]

private lemma norm_haarFun_eq_indicator {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 0 < n)
    (x : unitInterval) :
    ‖(haarFun n x : 𝕜)‖ = ‖(dyadicCell n).indicator (fun _ ↦ (1 : 𝕜)) x‖ := by
  by_cases hx : x ∈ dyadicCell n
  · rcases (dyadicCell_eq_union hn).subset hx with h | h <;>
      simp [Set.indicator_of_mem hx, haarFun_eq_one, haarFun_eq_neg_one, hn, h]
  · simp [Set.indicator_of_notMem hx, haarFun_eq_zero hn hx]

private lemma volume_dyadicCell_toReal_pos {n : ℕ} (hn : 0 < n) :
    0 < (volume (dyadicCell n)).toReal := by
  rw [volume_dyadicCell hn]
  exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_top.mpr (by positivity))

private lemma inv_add_inv_toReal_eq_one {p q : ℝ≥0∞} (hc : p.HolderConjugate q) :
    1 / p.toReal + 1 / q.toReal = 1 := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hc.one_le)
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hc.symm.one_le)
  have h := congrArg ENNReal.toReal hc.inv_add_inv_eq_one
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h
  simpa only [one_div] using h

/-! ### Haar basis norms and coordinate integral formula -/

/-- The $L^p$ norm of the zeroth Haar basis vector is `1`. -/
theorem norm_haarBasis_zero (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) : ‖haarBasis 𝕜 p hp_top 0‖ = 1 := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_haarBasis (𝕜 := 𝕜) (p := p) hp_top 0),
    show (fun x : unitInterval ↦ (haarFun 0 x : 𝕜)) =
      (Set.univ : Set unitInterval).indicator (fun _ ↦ (1 : 𝕜)) by ext x; simp [haarFun_zero],
    eLpNorm_indicator_const MeasurableSet.univ.nullMeasurableSet hp0 hp_top]; simp

/-- The $L^p$ norm of the $n$-th Haar basis vector ($n > 0$) is $|I_n|^{1/p}$. -/
theorem norm_haarBasis_of_pos (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {n : ℕ} (hn : 0 < n) :
    ‖haarBasis 𝕜 p hp_top n‖ = (volume (dyadicCell n)).toReal ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_haarBasis (𝕜 := 𝕜) (p := p) hp_top n),
    eLpNorm_congr_norm_ae (memLp_ofReal_haarFun 𝕜 p n).aestronglyMeasurable
      (aestronglyMeasurable_const.indicator (measurableSet_dyadicCell n))
      (Filter.Eventually.of_forall fun x ↦ norm_haarFun_eq_indicator (𝕜 := 𝕜) hn x),
    eLpNorm_indicator_const (measurableSet_dyadicCell n).nullMeasurableSet hp0 hp_top]
  simp [ENNReal.toReal_rpow]

/-- Exact $L^p$ norm formula for all Haar basis vectors. -/
theorem norm_haarBasis_eq (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (n : ℕ) :
    ‖haarBasis 𝕜 p hp_top n‖ =
      if n = 0 then (1 : ℝ) else (volume (dyadicCell n)).toReal ^ (1 / p.toReal) := by
  split_ifs with h
  · subst h; exact norm_haarBasis_zero 𝕜 hp_top
  · exact norm_haarBasis_of_pos 𝕜 hp_top (Nat.pos_of_ne_zero h)

private lemma haarBasis_coord_eq_toDual (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (n : ℕ) :
    have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent Fact.out
    have : p.conjExponent.HolderConjugate p := inferInstance
    have : Fact (1 ≤ p.conjExponent) := ⟨this.one_le⟩
    (haarBasis 𝕜 p hp_top).coord n =
      ((if n = 0 then (1 : ℝ) else (volume (dyadicCell n)).toReal)⁻¹ : ℝ) •
        Lp.toDual 𝕜 (volume : Measure unitInterval) p.conjExponent p
          ((memLp_ofReal_haarFun 𝕜 p.conjExponent n).toLp (fun x ↦ (haarFun n x : 𝕜))) := by
  let q := p.conjExponent
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have : q.HolderConjugate p := inferInstance; have : Fact (1 ≤ q) := ⟨this.one_le⟩
  refine clm_ext_haarBasis hp_top fun m ↦ ?_
  rw [(haarBasis 𝕜 p hp_top).ortho, smul_apply, Lp.toDual_apply, integral_congr_ae (by
    filter_upwards [(memLp_ofReal_haarFun 𝕜 q n).coeFn_toLp,
      coeFn_haarBasis (𝕜 := 𝕜) (p := p) hp_top m] with x hxn hxm
    rw [hxn, hxm, mul_comm, ← RCLike.ofReal_mul]), integral_ofReal]
  by_cases hmn : m = n
  · subst hmn; simp only [Pi.single_eq_same]
    by_cases hm0 : m = 0
    · subst hm0; simp [haarFun_zero, Measure.real_def]
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      simp_rw [haarFun_sq_eq_indicator hmpos]
      rw [integral_indicator (measurableSet_dyadicCell m), setIntegral_const, smul_eq_mul,
        mul_one, Measure.real_def]
      simp only [hm0, ↓reduceIte, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul]
      rw [inv_mul_cancel₀ (volume_dyadicCell_toReal_pos hmpos).ne', RCLike.ofReal_one]
  · rw [integral_haarFun_mul_of_ne hmn, RCLike.ofReal_zero, smul_zero]; simp [Ne.symm hmn]

/-- Integral formula for the coordinate functionals of the Haar Schauder basis on $L^p([0,1])$. -/
theorem haarBasis_coord_eq_integral (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (n : ℕ) (f : Lp 𝕜 p (volume : Measure unitInterval)) :
    (haarBasis 𝕜 p hp_top).coord n f =
      ((if n = 0 then (1 : ℝ) else (volume (dyadicCell n)).toReal)⁻¹ : ℝ) •
        ∫ x, f x * (haarFun n x : 𝕜) := by
  let q := p.conjExponent
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have : q.HolderConjugate p := inferInstance; have : Fact (1 ≤ q) := ⟨this.one_le⟩
  rw [haarBasis_coord_eq_toDual 𝕜 hp_top n, smul_apply, Lp.toDual_apply]
  congr 1; exact integral_congr_ae (by
    filter_upwards [(memLp_ofReal_haarFun 𝕜 q n).coeFn_toLp] with x hx; rw [hx, mul_comm])

/-- Operator norm bound for the Haar coordinate functionals:
$\|\mathrm{coord}_n\| \le \|h_n\|_{L^p}^{-1}$. -/
theorem norm_haarBasis_coord_le (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (n : ℕ) :
    ‖(haarBasis 𝕜 p hp_top).coord n‖ ≤ ‖haarBasis 𝕜 p hp_top n‖⁻¹ := by
  let q := p.conjExponent
  have hc : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have : q.HolderConjugate p := inferInstance; have : Fact (1 ≤ q) := ⟨this.one_le⟩
  rw [haarBasis_coord_eq_toDual 𝕜 hp_top n, norm_smul, LinearIsometry.norm_map,
    Lp.norm_def, eLpNorm_congr_ae (memLp_ofReal_haarFun 𝕜 q n).coeFn_toLp]
  by_cases hn0 : n = 0
  · subst hn0; rw [norm_haarBasis_zero 𝕜 hp_top]; simp only [↓reduceIte, inv_one, norm_one, one_mul]
    rw [show (fun x : unitInterval ↦ (haarFun 0 x : 𝕜)) =
      (Set.univ : Set unitInterval).indicator (fun _ ↦ (1 : 𝕜)) by ext x; simp [haarFun_zero]]
    simpa using ENNReal.toReal_mono (by simp)
      (eLpNorm_indicator_const_le (μ := (volume : Measure unitInterval))
        (s := Set.univ) (c := (1 : 𝕜)) q MeasurableSet.univ.nullMeasurableSet)
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0; have hvol := volume_dyadicCell_toReal_pos hn
    rw [norm_haarBasis_of_pos 𝕜 hp_top hn, ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim),
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvol),
      eLpNorm_congr_norm_ae (memLp_ofReal_haarFun 𝕜 q n).aestronglyMeasurable
        (aestronglyMeasurable_const.indicator (measurableSet_dyadicCell n))
        (Filter.Eventually.of_forall fun x ↦ norm_haarFun_eq_indicator (𝕜 := 𝕜) hn x)]
    have hq_le : (eLpNorm ((dyadicCell n).indicator (fun _ ↦ (1 : 𝕜))) q volume).toReal ≤
        (volume (dyadicCell n)).toReal ^ (1 - 1 / p.toReal) := by
      by_cases hq_top : q = ∞
      · have hp1 : p = 1 := by
          have h1 := hc.inv_add_inv_eq_one
          rw [hq_top, ENNReal.inv_top, add_zero] at h1; simpa using congrArg (·⁻¹) h1
        rw [hp1, hq_top]; simp only [ENNReal.toReal_one, div_one, sub_self, Real.rpow_zero]
        simpa using ENNReal.toReal_mono (by simp)
          (eLpNorm_indicator_const_le (μ := (volume : Measure unitInterval))
            (s := dyadicCell n) (c := (1 : 𝕜)) ∞ (measurableSet_dyadicCell n).nullMeasurableSet)
      · rw [eLpNorm_indicator_const (measurableSet_dyadicCell n).nullMeasurableSet
          (ne_of_gt (lt_of_lt_of_le zero_lt_one hc.symm.one_le)) hq_top]
        simp only [eNorm_one, one_mul, ENNReal.toReal_rpow]
        rw [show 1 / q.toReal = 1 - 1 / p.toReal by linarith [inv_add_inv_toReal_eq_one hc]]
    calc (volume (dyadicCell n)).toReal⁻¹ * _ ≤
          (volume (dyadicCell n)).toReal⁻¹ * (volume (dyadicCell n)).toReal ^ (1 - 1 / p.toReal) :=
          by gcongr
      _ = ((volume (dyadicCell n)).toReal ^ (1 / p.toReal))⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hvol, ← Real.rpow_neg hvol.le]; congr 1; ring

/-! ### Dyadic block sets -/

/-- A finite union of dyadic cells at a fixed dyadic level `level`. -/
structure DyadicBlockSet where
  /-- Common dyadic level of all cells in the block. -/
  level : ℕ
  /-- Indices of the dyadic cells at level `level`. -/
  cells : Finset ℕ
  /-- Every cell index lies in $[2^{\mathrm{level}}, 2^{\mathrm{level}+1})$. -/
  mem_Ico : ∀ m ∈ cells, 2 ^ level ≤ m ∧ m < 2 ^ (level + 1)

namespace DyadicBlockSet

/-- Underlying measurable subset of $[0, 1]$ formed by the union of the cells in `A`. -/
def toSet (A : DyadicBlockSet) : Set unitInterval := ⋃ m ∈ A.cells, dyadicCell m
theorem toSet_def (A : DyadicBlockSet) : A.toSet = ⋃ m ∈ A.cells, dyadicCell m := by rfl
@[simp] theorem mem_toSet {A : DyadicBlockSet} {x : unitInterval} :
    x ∈ A.toSet ↔ ∃ m ∈ A.cells, x ∈ dyadicCell m := by simp [toSet_def]

/-- A single dyadic cell $I_n$ ($n > 0$) viewed as a `DyadicBlockSet`. -/
def singleton {n : ℕ} (hn : 0 < n) : DyadicBlockSet where
  level := Nat.log 2 n
  cells := {n}
  mem_Ico m hm := by
    rw [Finset.mem_singleton] at hm; subst hm
    exact ⟨Nat.pow_log_le_self 2 hn.ne', Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m⟩

@[simp] theorem singleton_level {n : ℕ} (hn : 0 < n) : (singleton hn).level = Nat.log 2 n := by rfl
@[simp] theorem singleton_cells {n : ℕ} (hn : 0 < n) : (singleton hn).cells = {n} := by rfl
theorem singleton_nonempty {n : ℕ} (hn : 0 < n) : (singleton hn).cells.Nonempty :=
  Finset.singleton_nonempty n
@[simp] theorem singleton_toSet {n : ℕ} (hn : 0 < n) : (singleton hn).toSet = dyadicCell n := by
  ext x; simp [mem_toSet]
theorem pos_of_mem {A : DyadicBlockSet} {m : ℕ} (hm : m ∈ A.cells) : 0 < m :=
  lt_of_lt_of_le (by positivity) (A.mem_Ico m hm).1
theorem log_eq_level {A : DyadicBlockSet} {m : ℕ} (hm : m ∈ A.cells) : Nat.log 2 m = A.level :=
  nat_log_eq_of_Ico (A.mem_Ico m hm).1 (A.mem_Ico m hm).2
theorem pairwiseDisjoint_cells (A : DyadicBlockSet) :
    (A.cells : Set ℕ).PairwiseDisjoint dyadicCell := fun _ hm _ hn hmn ↦
  disjoint_dyadicCell ((A.log_eq_level hm).trans (A.log_eq_level hn).symm) hmn
theorem measurableSet_toSet (A : DyadicBlockSet) : MeasurableSet A.toSet :=
  Finset.measurableSet_biUnion _ fun m _ ↦ measurableSet_dyadicCell m
theorem volume_toSet (A : DyadicBlockSet) :
    volume A.toSet = (A.cells.card : ℝ≥0∞) * ((2 ^ A.level : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [toSet_def, measure_biUnion_finset A.pairwiseDisjoint_cells
    (fun m _ ↦ measurableSet_dyadicCell m),
    Finset.sum_congr rfl fun m hm ↦ by rw [volume_dyadicCell (A.pos_of_mem hm), A.log_eq_level hm],
    Finset.sum_const, nsmul_eq_mul]
theorem volume_toReal_pos {A : DyadicBlockSet} (hA : A.cells.Nonempty) :
    0 < (volume A.toSet).toReal := by
  rw [A.volume_toSet]
  exact ENNReal.toReal_pos (mul_ne_zero (Nat.cast_ne_zero.mpr hA.card_pos.ne')
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (by positivity)))

/-- Subdivide every cell of `A` into its two dyadic children at level `A.level + 1`. -/
def stepRefine (A : DyadicBlockSet) : DyadicBlockSet where
  level := A.level + 1
  cells := A.cells.biUnion fun m ↦ {2 * m, 2 * m + 1}
  mem_Ico k hk := by
    rcases Finset.mem_biUnion.mp hk with ⟨m, hm, hkm⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hkm
    rcases hkm with rfl | rfl
    · exact child_mem_Ico (A.mem_Ico m hm).1 (A.mem_Ico m hm).2 (by norm_num : 0 < 2)
    · exact child_mem_Ico (A.mem_Ico m hm).1 (A.mem_Ico m hm).2 (by norm_num : 1 < 2)

@[simp] theorem stepRefine_level (A : DyadicBlockSet) : A.stepRefine.level = A.level + 1 := by rfl
theorem stepRefine_toSet (A : DyadicBlockSet) : A.stepRefine.toSet = A.toSet := by
  ext x; simp only [mem_toSet, stepRefine, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨_, ⟨m, hm, h⟩, hx⟩ ↦ ?_, fun ⟨m, hm, hx⟩ ↦ ?_⟩
  · rcases h with rfl | rfl <;>
      exact ⟨m, hm, (dyadicCell_eq_union (A.pos_of_mem hm)).symm ▸ by simp [hx]⟩
  · rcases (dyadicCell_eq_union (A.pos_of_mem hm)).subset hx with h | h
    · exact ⟨2 * m, ⟨m, hm, Or.inl rfl⟩, h⟩
    · exact ⟨2 * m + 1, ⟨m, hm, Or.inr rfl⟩, h⟩
theorem stepRefine_nonempty {A : DyadicBlockSet} (hA : A.cells.Nonempty) :
    A.stepRefine.cells.Nonempty := by
  rcases hA with ⟨m, hm⟩; exact ⟨2 * m, Finset.mem_biUnion.mpr ⟨m, hm, by simp⟩⟩
private lemma stepRefine_iterate_spec (A : DyadicBlockSet) (d : ℕ) :
    (stepRefine^[d] A).level = A.level + d ∧ (stepRefine^[d] A).toSet = A.toSet ∧
      (A.cells.Nonempty → (stepRefine^[d] A).cells.Nonempty) := by
  induction d with
  | zero => exact ⟨by simp, by simp, fun h ↦ h⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply', stepRefine_level, stepRefine_toSet]
    exact ⟨by omega, ih.2.1, fun h ↦ stepRefine_nonempty (ih.2.2 h)⟩

/-- Refine `A` to any target level `k ≥ A.level` without changing its underlying set. -/
def refine (A : DyadicBlockSet) (k : ℕ) (_hk : A.level ≤ k) : DyadicBlockSet :=
  stepRefine^[k - A.level] A
@[simp] theorem refine_level (A : DyadicBlockSet) (k : ℕ) (hk : A.level ≤ k) :
    (A.refine k hk).level = k := by
  rw [refine, (stepRefine_iterate_spec A (k - A.level)).1]; omega
@[simp] theorem refine_toSet (A : DyadicBlockSet) (k : ℕ) (hk : A.level ≤ k) :
    (A.refine k hk).toSet = A.toSet := (stepRefine_iterate_spec A (k - A.level)).2.1
theorem refine_nonempty {A : DyadicBlockSet} (hA : A.cells.Nonempty) (k : ℕ) (hk : A.level ≤ k) :
    (A.refine k hk).cells.Nonempty := (stepRefine_iterate_spec A (k - A.level)).2.2 hA

/-- Split each cell of `A` into left and right children according to the sign function `ε`. -/
def split (A : DyadicBlockSet) (ε : ℕ → Bool) : DyadicBlockSet × DyadicBlockSet :=
  (⟨A.level + 1, A.cells.image fun m ↦ if ε m then 2 * m else 2 * m + 1, fun _ hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩; cases ε m
      · exact child_mem_Ico (A.mem_Ico m hm).1 (A.mem_Ico m hm).2 (by norm_num : 1 < 2)
      · simpa using child_mem_Ico (A.mem_Ico m hm).1 (A.mem_Ico m hm).2 (by norm_num : 0 < 2)⟩,
   ⟨A.level + 1, A.cells.image fun m ↦ if ε m then 2 * m + 1 else 2 * m, fun _ hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩; cases ε m
      · simpa using child_mem_Ico (A.mem_Ico m hm).1 (A.mem_Ico m hm).2 (by norm_num : 0 < 2)
      · exact child_mem_Ico (A.mem_Ico m hm).1 (A.mem_Ico m hm).2 (by norm_num : 1 < 2)⟩)

private lemma split_child_inj (ε : ℕ → Bool) :
    Function.Injective (fun m ↦ if ε m then 2 * m else 2 * m + 1) ∧
    Function.Injective (fun m ↦ if ε m then 2 * m + 1 else 2 * m) := by
  constructor <;> intro a b h <;>
    (have hdiv := congrArg (· / 2) h;
     cases ha : ε a <;> cases hb : ε b <;>
       simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hdiv <;> omega)

theorem disjoint_split (A : DyadicBlockSet) (ε : ℕ → Bool) :
    Disjoint (A.split ε).1.toSet (A.split ε).2.toSet := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  rcases mem_toSet.mp hx1 with ⟨a, ha, hxa⟩; rcases mem_toSet.mp hx2 with ⟨b, hb, hxb⟩
  have hab : a = b := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_dyadicCell (((A.split ε).1.log_eq_level ha).trans
      ((A.split ε).2.log_eq_level hb).symm) hne) hxa hxb
  subst hab
  rcases Finset.mem_image.mp ha with ⟨m₁, _, hm₁⟩; rcases Finset.mem_image.mp hb with ⟨m₂, _, hm₂⟩
  have heq := hm₁.trans hm₂.symm
  have hm : m₁ = m₂ := by
    have hdiv := congrArg (· / 2) heq
    cases h1 : ε m₁ <;> cases h2 : ε m₂ <;> simp [h1, h2] at hdiv <;> omega
  subst hm; cases h1 : ε m₁ <;> simp [h1] at heq

theorem union_split (A : DyadicBlockSet) (ε : ℕ → Bool) :
    (A.split ε).1.toSet ∪ (A.split ε).2.toSet = A.toSet := by
  ext x; simp only [Set.mem_union, mem_toSet, split, Finset.mem_image]
  constructor
  · rintro (⟨_, ⟨m, hm, rfl⟩, hx⟩ | ⟨_, ⟨m, hm, rfl⟩, hx⟩) <;>
      refine ⟨m, hm, (dyadicCell_eq_union (A.pos_of_mem hm)).symm ▸ ?_⟩ <;>
      (cases h : ε m <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hx <;> simp [hx])
  · rintro ⟨m, hm, hx⟩
    rcases (dyadicCell_eq_union (A.pos_of_mem hm)).subset hx with h2 | h21 <;> cases h : ε m
    · exact Or.inr ⟨2 * m, ⟨m, hm, by simp [h]⟩, h2⟩
    · exact Or.inl ⟨2 * m, ⟨m, hm, by simp [h]⟩, h2⟩
    · exact Or.inl ⟨2 * m + 1, ⟨m, hm, by simp [h]⟩, h21⟩
    · exact Or.inr ⟨2 * m + 1, ⟨m, hm, by simp [h]⟩, h21⟩

private lemma volume_split_aux (A : DyadicBlockSet) {f : ℕ → ℕ} (hf : Function.Injective f)
    {B : DyadicBlockSet} (hl : B.level = A.level + 1) (hc : B.cells = A.cells.image f) :
    volume B.toSet = volume A.toSet / 2 := by
  rw [B.volume_toSet, A.volume_toSet, hl, hc, Finset.card_image_of_injective _ hf, pow_succ,
    Nat.cast_mul, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
    div_eq_mul_inv, mul_assoc]; simp
theorem volume_split_fst (A : DyadicBlockSet) (ε : ℕ → Bool) :
    volume (A.split ε).1.toSet = volume A.toSet / 2 :=
  A.volume_split_aux (split_child_inj ε).1 rfl rfl
theorem volume_split_snd (A : DyadicBlockSet) (ε : ℕ → Bool) :
    volume (A.split ε).2.toSet = volume A.toSet / 2 :=
  A.volume_split_aux (split_child_inj ε).2 rfl rfl
theorem split_fst_nonempty {A : DyadicBlockSet} (hA : A.cells.Nonempty) (ε : ℕ → Bool) :
    (A.split ε).1.cells.Nonempty := hA.image _
theorem split_snd_nonempty {A : DyadicBlockSet} (hA : A.cells.Nonempty) (ε : ℕ → Bool) :
    (A.split ε).2.cells.Nonempty := hA.image _

/-- Signed linear combination of Haar functions supported on the cells of `A`. -/
def rademacherBlock (A : DyadicBlockSet) (ε : ℕ → Bool) (x : unitInterval) : ℝ :=
  ∑ m ∈ A.cells, (if ε m then (1 : ℝ) else -1) * haarFun m x
theorem rademacherBlock_def (A : DyadicBlockSet) (ε : ℕ → Bool) :
    A.rademacherBlock ε =
      fun x ↦ ∑ m ∈ A.cells, (if ε m then (1 : ℝ) else -1) * haarFun m x := by rfl

theorem rademacherBlock_eq_sub_indicator (A : DyadicBlockSet) (ε : ℕ → Bool)
    (x : unitInterval) :
    A.rademacherBlock ε x =
      (A.split ε).1.toSet.indicator 1 x - (A.split ε).2.toSet.indicator 1 x := by
  have hdisj := A.disjoint_split ε
  rw [rademacherBlock]
  by_cases hx : x ∈ A.toSet
  · rcases mem_toSet.mp hx with ⟨m₀, hm₀, hxm₀⟩
    rw [Finset.sum_eq_single m₀ (fun m hm hne ↦ by
      rw [haarFun_eq_zero (A.pos_of_mem hm)
        (Set.disjoint_left.mp (A.pairwiseDisjoint_cells hm₀ hm hne.symm) hxm₀), mul_zero])
      (fun h ↦ (h hm₀).elim)]
    have hp := A.pos_of_mem hm₀
    have h1 : ∀ {k}, (if ε m₀ then 2 * m₀ else 2 * m₀ + 1) = k → x ∈ dyadicCell k →
        (A.split ε).1.toSet.indicator (1 : unitInterval → ℝ) x -
          (A.split ε).2.toSet.indicator 1 x = 1 := fun hk hxk ↦ by
      have h : x ∈ (A.split ε).1.toSet := mem_toSet.mpr ⟨_, Finset.mem_image.mpr ⟨m₀, hm₀, hk⟩, hxk⟩
      simp [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.disjoint_left.mp hdisj h)]
    have h2 : ∀ {k}, (if ε m₀ then 2 * m₀ + 1 else 2 * m₀) = k → x ∈ dyadicCell k →
        (A.split ε).1.toSet.indicator (1 : unitInterval → ℝ) x -
          (A.split ε).2.toSet.indicator 1 x = -1 := fun hk hxk ↦ by
      have h : x ∈ (A.split ε).2.toSet := mem_toSet.mpr ⟨_, Finset.mem_image.mpr ⟨m₀, hm₀, hk⟩, hxk⟩
      simp [Set.indicator_of_notMem (Set.disjoint_right.mp hdisj h), Set.indicator_of_mem h]
    rcases (dyadicCell_eq_union hp).subset hxm₀ with h | h <;> cases hε : ε m₀
    · rw [haarFun_eq_one hp h, h2 (by simp [hε]) h]; simp
    · rw [haarFun_eq_one hp h, h1 (by simp [hε]) h]; simp
    · rw [haarFun_eq_neg_one hp h, h1 (by simp [hε]) h]; simp
    · rw [haarFun_eq_neg_one hp h, h2 (by simp [hε]) h]; simp
  · rw [Finset.sum_eq_zero fun m hm ↦ by
      rw [haarFun_eq_zero (A.pos_of_mem hm) (fun hxm ↦ hx (mem_toSet.mpr ⟨m, hm, hxm⟩)), mul_zero]]
    simp [Set.indicator_of_notMem (fun h ↦ hx (A.union_split ε ▸ Or.inl h)),
      Set.indicator_of_notMem (fun h ↦ hx (A.union_split ε ▸ Or.inr h))]

/-- The `rademacherBlock` viewed as an element of $L^p([0,1]; \mathbb{K})$. -/
def rademacherBlockLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    (A : DyadicBlockSet) (ε : ℕ → Bool) : Lp 𝕜 p (volume : Measure unitInterval) :=
  indicatorConstLp p (A.split ε).1.measurableSet_toSet (measure_ne_top _ _) (1 : 𝕜) -
    indicatorConstLp p (A.split ε).2.measurableSet_toSet (measure_ne_top _ _) (1 : 𝕜)

theorem coeFn_rademacherBlockLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    (A : DyadicBlockSet) (ε : ℕ → Bool) :
    (A.rademacherBlockLp 𝕜 p ε : unitInterval → 𝕜) =ᵐ[volume]
      fun x ↦ (A.rademacherBlock ε x : 𝕜) := by
  rw [rademacherBlockLp]
  filter_upwards [Lp.coeFn_sub
      (indicatorConstLp p (A.split ε).1.measurableSet_toSet (measure_ne_top _ _) (1 : 𝕜))
      (indicatorConstLp p (A.split ε).2.measurableSet_toSet (measure_ne_top _ _) (1 : 𝕜)),
    indicatorConstLp_coeFn (p := p) (hs := (A.split ε).1.measurableSet_toSet)
      (hμs := measure_ne_top _ _) (c := (1 : 𝕜)),
    indicatorConstLp_coeFn (p := p) (hs := (A.split ε).2.measurableSet_toSet)
      (hμs := measure_ne_top _ _) (c := (1 : 𝕜))] with x hx h1x h2x
  rw [hx, Pi.sub_apply, h1x, h2x, rademacherBlock_eq_sub_indicator, RCLike.ofReal_sub]
  by_cases h1m : x ∈ (A.split ε).1.toSet <;> by_cases h2m : x ∈ (A.split ε).2.toSet <;>
    simp [h1m, h2m]

theorem rademacherBlockLp_eq_sum (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (A : DyadicBlockSet) (ε : ℕ → Bool) :
    A.rademacherBlockLp 𝕜 p ε =
      ∑ m ∈ A.cells, (if ε m then (1 : 𝕜) else -1) • haarBasis 𝕜 p hp_top m := by
  rw [Lp.ext_iff]
  have h2 : ∀ᵐ x ∂volume, ∀ m : ℕ, ((if ε m then (1 : 𝕜) else -1) • haarBasis 𝕜 p hp_top m) x =
      (if ε m then (1 : 𝕜) else -1) * (haarFun m x : 𝕜) :=
    ae_all_iff.mpr fun m ↦ by
      filter_upwards [Lp.coeFn_smul (if ε m then (1 : 𝕜) else -1) (haarBasis 𝕜 p hp_top m),
        coeFn_haarBasis (𝕜 := 𝕜) (p := p) hp_top m] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  filter_upwards [A.coeFn_rademacherBlockLp 𝕜 p ε,
    coeFn_finset_sum_lp A.cells (fun m ↦ (if ε m then (1 : 𝕜) else -1) • haarBasis 𝕜 p hp_top m),
    h2] with x hx1 hxsum hx2
  rw [hx1, hxsum, rademacherBlock, RCLike.ofReal_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hx2 m]; cases ε m <;> simp

theorem norm_rademacherBlockLp (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (A : DyadicBlockSet) (ε : ℕ → Bool) :
    ‖A.rademacherBlockLp 𝕜 p ε‖ = (volume A.toSet).toReal ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  rw [Lp.norm_def, eLpNorm_congr_ae (A.coeFn_rademacherBlockLp 𝕜 p ε),
    eLpNorm_congr_norm_ae ((Lp.aestronglyMeasurable _).congr (A.coeFn_rademacherBlockLp 𝕜 p ε))
      ((aestronglyMeasurable_const (b := (1 : 𝕜))).indicator A.measurableSet_toSet)
      (Filter.Eventually.of_forall fun x ↦ ?_),
    eLpNorm_indicator_const A.measurableSet_toSet.nullMeasurableSet hp0 hp_top]
  · simp [ENNReal.toReal_rpow]
  · rw [rademacherBlock_eq_sub_indicator]
    by_cases hx : x ∈ A.toSet
    · rw [Set.indicator_of_mem hx]
      rcases (A.union_split ε).symm.subset hx with h1 | h2
      · simp [Set.indicator_of_mem h1,
          Set.indicator_of_notMem (Set.disjoint_left.mp (A.disjoint_split ε) h1)]
      · simp [Set.indicator_of_notMem (Set.disjoint_right.mp (A.disjoint_split ε) h2),
          Set.indicator_of_mem h2]
    · simp [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (fun h ↦ hx (A.union_split ε ▸ Or.inl h)),
        Set.indicator_of_notMem (fun h ↦ hx (A.union_split ε ▸ Or.inr h))]

end DyadicBlockSet

/-! ### Dyadic block Haar trees -/

/-- A full binary tree of `DyadicBlockSet`s generated by level refinement and signed splitting. -/
structure BlockHaarTree where
  /-- Nonempty root block set corresponding to node index `1`. -/
  root : DyadicBlockSet
  /-- Witness that the root block has positive measure. -/
  root_nonempty : root.cells.Nonempty
  /-- Target dyadic refinement level chosen before splitting node `n`. -/
  splitLevel : ℕ → ℕ
  /-- Sign assignment used to split the refined cells at node `n`. -/
  splitSign : ℕ → ℕ → Bool

namespace BlockHaarTree

/-- The dyadic block set at node `n` of `T`, with `node 0 = node 1 = T.root` and
`node (2 * n)`, `node (2 * n + 1)` given by refining and splitting `node n`. -/
def node (T : BlockHaarTree) : ℕ → DyadicBlockSet
  | 0 => T.root
  | 1 => T.root
  | n + 2 =>
    let p := (n + 2) / 2
    let refined := (T.node p).refine (max (T.node p).level (T.splitLevel p)) (le_max_left _ _)
    if (n + 2) % 2 = 0 then (refined.split (T.splitSign p)).1
    else (refined.split (T.splitSign p)).2

@[simp] theorem node_zero (T : BlockHaarTree) : T.node 0 = T.root := by rw [node]
@[simp] theorem node_one (T : BlockHaarTree) : T.node 1 = T.root := by rw [node]
theorem node_two_mul (T : BlockHaarTree) {n : ℕ} (hn : 1 ≤ n) :
    T.node (2 * n) =
      (((T.node n).refine (max (T.node n).level (T.splitLevel n)) (le_max_left _ _)).split
        (T.splitSign n)).1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (k + 1) = (2 * k) + 2 by omega, node]
  simp [show (2 * k + 2) / 2 = k + 1 by omega, show (2 * k + 2) % 2 = 0 by omega]
theorem node_two_mul_add_one (T : BlockHaarTree) {n : ℕ} (hn : 1 ≤ n) :
    T.node (2 * n + 1) =
      (((T.node n).refine (max (T.node n).level (T.splitLevel n)) (le_max_left _ _)).split
        (T.splitSign n)).2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, node]
  simp [show (2 * k + 1 + 2) / 2 = k + 1 by omega, show (2 * k + 1 + 2) % 2 = 1 by omega]
theorem node_nonempty (T : BlockHaarTree) (n : ℕ) : (T.node n).cells.Nonempty := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => simpa using T.root_nonempty
    | m + 2 =>
      have hq : 1 ≤ (m + 2) / 2 := by omega
      have href := (T.node ((m + 2) / 2)).refine_nonempty (ih _ (by omega))
        (max (T.node ((m + 2) / 2)).level (T.splitLevel ((m + 2) / 2))) (le_max_left _ _)
      rcases Nat.mod_two_eq_zero_or_one (m + 2) with h | h
      · rw [show m + 2 = 2 * ((m + 2) / 2) by omega, T.node_two_mul hq]
        exact DyadicBlockSet.split_fst_nonempty href _
      · rw [show m + 2 = 2 * ((m + 2) / 2) + 1 by omega, T.node_two_mul_add_one hq]
        exact DyadicBlockSet.split_snd_nonempty href _
theorem disjoint_node_two_mul (T : BlockHaarTree) {n : ℕ} (hn : 1 ≤ n) :
    Disjoint (T.node (2 * n)).toSet (T.node (2 * n + 1)).toSet := by
  rw [T.node_two_mul hn, T.node_two_mul_add_one hn]; exact DyadicBlockSet.disjoint_split _ _
theorem union_node_two_mul (T : BlockHaarTree) {n : ℕ} (hn : 1 ≤ n) :
    (T.node (2 * n)).toSet ∪ (T.node (2 * n + 1)).toSet = (T.node n).toSet := by
  rw [T.node_two_mul hn, T.node_two_mul_add_one hn, DyadicBlockSet.union_split,
    DyadicBlockSet.refine_toSet]
theorem volume_node (T : BlockHaarTree) {n : ℕ} (hn : 1 ≤ n) :
    volume (T.node n).toSet = volume T.root.toSet * volume (dyadicCell n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hlt
    · simp [dyadicCell_one]
    · have hq : 1 ≤ n / 2 := (by omega); have hih := ih (n / 2) (by omega) hq
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · rw [show n = 2 * (n / 2) by omega, T.node_two_mul hq, DyadicBlockSet.volume_split_fst,
          DyadicBlockSet.refine_toSet, hih, mul_div_assoc]
        simpa using congrArg (volume T.root.toSet * ·)
          (volume_dyadicCell_two_mul_add (n := n / 2) (e := 0) hq (by norm_num)).symm
      · rw [show n = 2 * (n / 2) + 1 by omega, T.node_two_mul_add_one hq,
          DyadicBlockSet.volume_split_snd, DyadicBlockSet.refine_toSet, hih, mul_div_assoc]
        exact congrArg (volume T.root.toSet * ·)
          (volume_dyadicCell_two_mul_add (n := n / 2) (e := 1) hq (by norm_num)).symm

private lemma node_subset_div_two (T : BlockHaarTree) {n : ℕ} (hn : 2 ≤ n) :
    (T.node n).toSet ⊆ (T.node (n / 2)).toSet := by
  have hq : 1 ≤ n / 2 := (by omega); rw [← T.union_node_two_mul hq]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · nth_rw 1 [show n = 2 * (n / 2) by omega]; exact Set.subset_union_left
  · nth_rw 1 [show n = 2 * (n / 2) + 1 by omega]; exact Set.subset_union_right
private lemma pairwiseDisjoint_node_level (T : BlockHaarTree) (M : ℕ) :
    ((Finset.Ico (2 ^ M) (2 ^ (M + 1)) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m ↦ (T.node m).toSet) := by
  induction M with
  | zero => intro a ha b hb hab; simp only [Finset.coe_Ico, Set.mem_Ico, pow_zero] at ha hb; omega
  | succ M ih =>
    intro a ha b hb hab; simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    have := pow_succ' 2 M; have := pow_succ' 2 (M + 1); have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    by_cases hq : a / 2 = b / 2
    · have hqp : 1 ≤ a / 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;> try omega
      · rw [show a = 2 * (a / 2) by omega, show b = 2 * (a / 2) + 1 by omega]
        exact T.disjoint_node_two_mul hqp
      · rw [show a = 2 * (a / 2) + 1 by omega, show b = 2 * (a / 2) by omega]
        exact (T.disjoint_node_two_mul hqp).symm
    · exact (ih (by simp only [Finset.coe_Ico, Set.mem_Ico]; omega)
        (by simp only [Finset.coe_Ico, Set.mem_Ico]; omega) hq).mono
        (T.node_subset_div_two (by omega)) (T.node_subset_div_two (by omega))
private lemma iUnion_node_level (T : BlockHaarTree) (M : ℕ) :
    (⋃ m ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)), (T.node m).toSet) = T.root.toSet := by
  induction M with
  | zero => ext x; simp
  | succ M ih =>
    rw [← ih]; ext x; simp only [Set.mem_iUnion, Finset.mem_Ico]
    have := pow_succ' 2 M; have := pow_succ' 2 (M + 1); have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    refine ⟨fun ⟨m, ⟨_, _⟩, hx⟩ ↦
        ⟨m / 2, ⟨by omega, by omega⟩, T.node_subset_div_two (by omega) hx⟩,
      fun ⟨q, ⟨_, _⟩, hx⟩ ↦ ?_⟩
    rcases (T.union_node_two_mul (by omega)).symm.subset hx with h | h
    · exact ⟨2 * q, ⟨by omega, by omega⟩, h⟩
    · exact ⟨2 * q + 1, ⟨by omega, by omega⟩, h⟩
private lemma node_subset_div_two_pow (T : BlockHaarTree) (d : ℕ) :
    ∀ m, 2 ^ d ≤ m → (T.node m).toSet ⊆ (T.node (m / 2 ^ d)).toSet := by
  induction d with
  | zero => intro m _; simp
  | succ d ih =>
    intro m hm
    have hq_ge : 2 ≤ m / 2 ^ d := (Nat.le_div_iff_mul_le (by positivity)).mpr
      (by simpa [pow_succ'] using hm)
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact (ih m (le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d)) hm)).trans
      (T.node_subset_div_two hq_ge)
private lemma node_subset_root (T : BlockHaarTree) {k : ℕ} (hk : 1 ≤ k) :
    (T.node k).toSet ⊆ T.root.toSet := by
  have hk0 : k ≠ 0 := (by omega); rw [← T.iUnion_node_level (Nat.log 2 k)]
  exact fun _ hx ↦ Set.mem_biUnion (Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hk0,
    by simpa using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k⟩) hx

/-- The $n$-th block Haar vector in $L^p([0,1]; \mathbb{K})$ associated to `T`. -/
def haarVec (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) :
    ℕ → Lp 𝕜 p (volume : Measure unitInterval)
  | 0 => indicatorConstLp p T.root.measurableSet_toSet (measure_ne_top _ _) (1 : 𝕜)
  | n + 1 => DyadicBlockSet.rademacherBlockLp 𝕜 p
      ((T.node (n + 1)).refine (max (T.node (n + 1)).level (T.splitLevel (n + 1)))
        (le_max_left _ _)) (T.splitSign (n + 1))
theorem haarVec_zero (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) :
    T.haarVec 𝕜 p 0 = indicatorConstLp p T.root.measurableSet_toSet
      (measure_ne_top (volume : Measure unitInterval) _) (1 : 𝕜) := by rfl
theorem haarVec_of_pos (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    {n : ℕ} (hn : 1 ≤ n) :
    T.haarVec 𝕜 p n = DyadicBlockSet.rademacherBlockLp 𝕜 p
      ((T.node n).refine (max (T.node n).level (T.splitLevel n)) (le_max_left _ _))
      (T.splitSign n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; rfl
private lemma coeFn_haarVec_of_pos (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜]
    (p : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n) :
    (T.haarVec 𝕜 p n : unitInterval → 𝕜) =ᵐ[volume]
      fun x ↦ (T.node (2 * n)).toSet.indicator (fun _ ↦ (1 : 𝕜)) x -
        (T.node (2 * n + 1)).toSet.indicator (fun _ ↦ (1 : 𝕜)) x := by
  rw [T.haarVec_of_pos 𝕜 p hn]
  filter_upwards [DyadicBlockSet.coeFn_rademacherBlockLp 𝕜 p _ _] with x hx
  rw [hx, DyadicBlockSet.rademacherBlock_eq_sub_indicator, ← T.node_two_mul hn,
    ← T.node_two_mul_add_one hn, RCLike.ofReal_sub]
  by_cases h1 : x ∈ (T.node (2 * n)).toSet <;> by_cases h2 : x ∈ (T.node (2 * n + 1)).toSet <;>
    simp [h1, h2]
theorem norm_haarVec_eq (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {n : ℕ} (hn : 1 ≤ n) :
    ‖T.haarVec 𝕜 p n‖ = (volume (T.node n).toSet).toReal ^ (1 / p.toReal) := by
  rw [T.haarVec_of_pos 𝕜 p hn, DyadicBlockSet.norm_rademacherBlockLp 𝕜 hp_top,
    DyadicBlockSet.refine_toSet]

/-! ### Combinatorial sign table and isometric embedding -/

private def haarSign (n m : ℕ) : ℝ :=
  if n = 0 then 1
  else let anc := m / 2 ^ (Nat.log 2 m - Nat.log 2 n - 1)
       if anc = 2 * n then 1 else if anc = 2 * n + 1 then -1 else 0

private lemma indicator_sub_eq_ite {α : Type*} {A B : Set α} {x : α} {a b : ℕ}
    (h1 : x ∈ A ↔ a = b) (h2 : x ∈ B ↔ a = b + 1) :
    A.indicator (fun _ ↦ (1 : ℝ)) x - B.indicator (fun _ ↦ (1 : ℝ)) x =
      if a = b then 1 else if a = b + 1 then -1 else 0 := by
  by_cases hab : a = b
  · simp [hab, Set.indicator_of_mem (h1.mpr hab), Set.indicator_of_notMem (mt h2.mp (by omega))]
  · by_cases hab1 : a = b + 1 <;>
      simp [hab, hab1, Set.indicator_of_notMem (mt h1.mp hab),
        Set.indicator_of_mem, Set.indicator_of_notMem, h2]

private lemma haarFun_eq_haarSign {M n m : ℕ} (hn : n < 2 ^ M)
    (hm_lo : 2 ^ M ≤ m) (hm_hi : m < 2 ^ (M + 1)) {x : unitInterval} (hx : x ∈ dyadicCell m) :
    haarFun n x = haarSign n m := by
  by_cases hn0 : n = 0
  · subst hn0; simp [haarFun_zero, haarSign]
  · have hlog_m := nat_log_eq_of_Ico hm_lo hm_hi
    have hlog_n : Nat.log 2 n < M := (Nat.log_lt_iff_lt_pow (by norm_num) hn0).2 hn
    have h1n := Nat.pow_log_le_self 2 hn0
    have h2n : n < 2 ^ (Nat.log 2 n + 1) := by
      simpa using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have hl2 : Nat.log 2 (2 * n) = Nat.log 2 n + 1 :=
      nat_log_eq_of_Ico (child_mem_Ico h1n h2n (by norm_num : 0 < 2)).1
        (child_mem_Ico h1n h2n (by norm_num : 0 < 2)).2
    have hl21 : Nat.log 2 (2 * n + 1) = Nat.log 2 n + 1 :=
      nat_log_eq_of_Ico (child_mem_Ico h1n h2n (by norm_num : 1 < 2)).1
        (child_mem_Ico h1n h2n (by norm_num : 1 < 2)).2
    have hnum : dyadicNum (Nat.log 2 n + 1) x = m / 2 ^ (M - Nat.log 2 n - 1) := by
      have h := dyadicNum_add_div (Nat.log 2 n + 1) (M - Nat.log 2 n - 1) x
      rw [show Nat.log 2 n + 1 + (M - Nat.log 2 n - 1) = M by omega,
        show dyadicNum M x = m by simpa [hlog_m] using mem_dyadicCell.mp hx] at h; exact h.symm
    rw [haarFun_of_ne_zero hn0, Pi.sub_apply, haarSign]; simp only [hn0, ↓reduceIte, hlog_m]
    exact indicator_sub_eq_ite (by rw [mem_dyadicCell, hl2, hnum])
      (by rw [mem_dyadicCell, hl21, hnum])

private lemma node_indicator_eq_haarSign (T : BlockHaarTree) {M n m : ℕ} (hn : n < 2 ^ M)
    (hm_lo : 2 ^ M ≤ m) (hm_hi : m < 2 ^ (M + 1)) {x : unitInterval} (hx : x ∈ (T.node m).toSet) :
    (if n = 0 then T.root.toSet.indicator (fun _ ↦ (1 : ℝ)) x
      else (T.node (2 * n)).toSet.indicator (fun _ ↦ (1 : ℝ)) x -
        (T.node (2 * n + 1)).toSet.indicator (fun _ ↦ (1 : ℝ)) x) = haarSign n m := by
  by_cases hn0 : n = 0
  · subst hn0; simp [haarSign, Set.indicator_of_mem
      (T.iUnion_node_level M ▸ Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hm_lo, hm_hi⟩) hx)]
  · have hlog_m := nat_log_eq_of_Ico hm_lo hm_hi
    have hlog_n : Nat.log 2 n < M := (Nat.log_lt_iff_lt_pow (by norm_num) hn0).2 hn
    have h1n := Nat.pow_log_le_self 2 hn0
    have h2n : n < 2 ^ (Nat.log 2 n + 1) := by
      simpa using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    let d := M - Nat.log 2 n - 1; let anc := m / 2 ^ d
    have hx_anc : x ∈ (T.node anc).toSet :=
      T.node_subset_div_two_pow d m (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hm_lo)
        hx
    have hanc : anc ∈ (Finset.Ico (2 ^ (Nat.log 2 n + 1)) (2 ^ (Nat.log 2 n + 2)) : Set ℕ) := by
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr
          (by rw [← pow_add, show Nat.log 2 n + 1 + d = M by omega]; exact hm_lo),
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr
          (by rw [← pow_add, show Nat.log 2 n + 2 + d = M + 1 by omega]; exact hm_hi)⟩
    have hdisj := T.pairwiseDisjoint_node_level (Nat.log 2 n + 1)
    have hmem : ∀ e < 2, 2 * n + e ∈
        (Finset.Ico (2 ^ (Nat.log 2 n + 1)) (2 ^ (Nat.log 2 n + 2)) : Set ℕ) := fun e he ↦ by
      simpa only [Finset.coe_Ico, Set.mem_Ico] using child_mem_Ico h1n h2n he
    rw [haarSign]; simp only [hn0, ↓reduceIte, hlog_m]
    exact indicator_sub_eq_ite
      ⟨fun h ↦ Classical.byContradiction fun hne ↦ Set.disjoint_left.mp
        (hdisj hanc (by simpa using hmem 0 (by norm_num)) hne) hx_anc h, fun h ↦ h ▸ hx_anc⟩
      ⟨fun h ↦ Classical.byContradiction fun hne ↦ Set.disjoint_left.mp
        (hdisj hanc (hmem 1 (by norm_num)) hne) hx_anc h, fun h ↦ h ▸ hx_anc⟩

private lemma iUnion_dyadicCell_level (M : ℕ) :
    (⋃ m ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)), dyadicCell m) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_univ, iff_true]
  exact ⟨dyadicNum M x, ⟨two_pow_le_dyadicNum M x, dyadicNum_lt_two_pow_succ M x⟩,
    mem_dyadicCell_iff.mpr ⟨M, rfl⟩⟩

private lemma pairwiseDisjoint_dyadicCell_level (M : ℕ) :
    ((Finset.Ico (2 ^ M) (2 ^ (M + 1)) : Finset ℕ) : Set ℕ).PairwiseDisjoint dyadicCell := by
  intro a ha b hb hab; simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
  exact disjoint_dyadicCell ((nat_log_eq_of_Ico ha.1 ha.2).trans
    (nat_log_eq_of_Ico hb.1 hb.2).symm) hab

private lemma coeFn_haarBasis_eq_sum_indicator {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {M n : ℕ} (hn : n < 2 ^ M) :
    (haarBasis 𝕜 p hp_top n : unitInterval → 𝕜) =ᵐ[volume]
      fun x ↦ ∑ k ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
        (dyadicCell k).indicator (fun _ ↦ (haarSign n k : 𝕜)) x := by
  filter_upwards [coeFn_haarBasis (𝕜 := 𝕜) (p := p) hp_top n] with x hx
  rw [hx]
  rcases Set.mem_iUnion₂.mp (iUnion_dyadicCell_level M ▸ Set.mem_univ x) with ⟨k₀, hk₀, hxk₀⟩
  rw [sum_indicator_of_mem (pairwiseDisjoint_dyadicCell_level M) _ hk₀ hxk₀,
    haarFun_eq_haarSign hn (Finset.mem_Ico.mp hk₀).1 (Finset.mem_Ico.mp hk₀).2 hxk₀]

private lemma coeFn_haarVec_eq_sum_indicator (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜]
    (p : ℝ≥0∞) {M n : ℕ} (hn : n < 2 ^ M) :
    (T.haarVec 𝕜 p n : unitInterval → 𝕜) =ᵐ[volume]
      fun x ↦ ∑ k ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
        (T.node k).toSet.indicator (fun _ ↦ (haarSign n k : 𝕜)) x := by
  have h_ae : ∀ᵐ x ∂volume, (T.haarVec 𝕜 p n) x =
      ((if n = 0 then T.root.toSet.indicator (fun _ ↦ (1 : ℝ)) x
        else (T.node (2 * n)).toSet.indicator (fun _ ↦ (1 : ℝ)) x -
          (T.node (2 * n + 1)).toSet.indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : 𝕜) := by
    by_cases hn0 : n = 0
    · subst hn0; rw [T.haarVec_zero]
      filter_upwards [indicatorConstLp_coeFn (p := p) (hs := T.root.measurableSet_toSet)
        (hμs := measure_ne_top (volume : Measure unitInterval) _) (c := (1 : 𝕜))] with x hx
      rw [hx]; by_cases hxr : x ∈ T.root.toSet <;> simp [hxr]
    · filter_upwards [T.coeFn_haarVec_of_pos 𝕜 p (Nat.one_le_iff_ne_zero.mpr hn0)] with x hx
      rw [hx]; simp only [hn0, ↓reduceIte, RCLike.ofReal_sub]
      by_cases h1 : x ∈ (T.node (2 * n)).toSet <;>
        by_cases h2 : x ∈ (T.node (2 * n + 1)).toSet <;> simp [h1, h2]
  filter_upwards [h_ae] with x hx; rw [hx]
  by_cases hx_root : x ∈ T.root.toSet
  · rcases Set.mem_iUnion₂.mp (T.iUnion_node_level M ▸ hx_root) with ⟨k₀, hk₀, hxk₀⟩
    rw [sum_indicator_of_mem (T.pairwiseDisjoint_node_level M) _ hk₀ hxk₀,
      T.node_indicator_eq_haarSign hn (Finset.mem_Ico.mp hk₀).1 (Finset.mem_Ico.mp hk₀).2 hxk₀]
  · rw [Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem
      (fun hxk ↦ hx_root (T.iUnion_node_level M ▸ Set.mem_biUnion hk hxk)) _]
    by_cases hn0 : n = 0
    · subst hn0; simp [Set.indicator_of_notMem hx_root]
    · have h2n : 1 ≤ 2 * n := by omega
      have h2n1 : 1 ≤ 2 * n + 1 := by omega
      simp [hn0, Set.indicator_of_notMem (fun h ↦ hx_root (T.node_subset_root h2n h)),
        Set.indicator_of_notMem (fun h ↦ hx_root (T.node_subset_root h2n1 h))]

private lemma lintegral_rpow_sum_indicator {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} (s : Finset ι)
    {S : ι → Set unitInterval} (hmeas : ∀ i ∈ s, MeasurableSet (S i))
    (hdisj : (s : Set ι).PairwiseDisjoint S) (a : ι → 𝕜) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ‖∑ i ∈ s, (S i).indicator (fun _ ↦ a i) x‖ₑ ^ r ∂volume =
      ∑ i ∈ s, ‖a i‖ₑ ^ r * volume (S i) := by
  have hpt : ∀ x : unitInterval,
      ‖∑ i ∈ s, (S i).indicator (fun _ ↦ a i) x‖ₑ ^ r =
        ∑ i ∈ s, (S i).indicator (fun _ ↦ ‖a i‖ₑ ^ r) x := fun x ↦ by
    by_cases hx : ∃ i ∈ s, x ∈ S i
    · rcases hx with ⟨i₀, hi₀, hxi₀⟩
      rw [sum_indicator_of_mem hdisj a hi₀ hxi₀, sum_indicator_of_mem hdisj _ hi₀ hxi₀]
    · push Not at hx
      rw [Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (hx i hi) _,
        Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (hx i hi) _,
        eNorm_zero, ENNReal.zero_rpow_of_pos hr]
  simp_rw [hpt]; clear hpt hdisj; classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hmi := hmeas i (Finset.mem_insert_self i s)
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left (measurable_const.indicator hmi), lintegral_indicator hmi,
      setLIntegral_const, ih fun j hj ↦ hmeas j (Finset.mem_insert_of_mem hj)]

private lemma norm_sum_haarVec_eq (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (M : ℕ) (c : ℕ → 𝕜) :
    ‖∑ n ∈ Finset.range (2 ^ M), c n • T.haarVec 𝕜 p n‖ =
      (volume T.root.toSet).toReal ^ (1 / p.toReal) *
        ‖∑ n ∈ Finset.range (2 ^ M), c n • haarBasis 𝕜 p hp_top n‖ := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let a : ℕ → 𝕜 := fun m ↦ ∑ n ∈ Finset.range (2 ^ M), c n * (haarSign n m : 𝕜)
  have h_sum_ae : ∀ (v : ℕ → Lp 𝕜 p (volume : Measure unitInterval)) (S : ℕ → Set unitInterval),
      (∀ n, n < 2 ^ M → (v n : unitInterval → 𝕜) =ᵐ[volume]
        fun x ↦ ∑ k ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
          (S k).indicator (fun _ ↦ (haarSign n k : 𝕜)) x) →
      (⇑(∑ n ∈ Finset.range (2 ^ M), c n • v n) : unitInterval → 𝕜) =ᵐ[volume]
        fun x ↦ ∑ k ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)), (S k).indicator (fun _ ↦ a k) x := by
    intro v S hv
    have h2 : ∀ᵐ x ∂volume, ∀ n : ℕ, n < 2 ^ M →
        (c n • v n) x = c n * ∑ k ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
          (S k).indicator (fun _ ↦ (haarSign n k : 𝕜)) x :=
      ae_all_iff.mpr fun n ↦ by
        by_cases hn : n < 2 ^ M
        · filter_upwards [Lp.coeFn_smul (c n) (v n), hv n hn] with x hx1 hx2 _
          rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
        · exact Filter.Eventually.of_forall fun _ h ↦ (hn h).elim
    filter_upwards [coeFn_finset_sum_lp (Finset.range (2 ^ M)) (fun n ↦ c n • v n), h2]
      with x hx1 hx2
    have hpt : ∑ n ∈ Finset.range (2 ^ M), (c n • v n) x =
        ∑ n ∈ Finset.range (2 ^ M), ∑ k ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
          (S k).indicator (fun _ ↦ c n * (haarSign n k : 𝕜)) x :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [hx2 n (Finset.mem_range.mp hn), Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by by_cases hx : x ∈ S k <;> simp [hx]
    rw [hx1, hpt, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hx : x ∈ S k <;> simp [a, hx]
  have h_std := h_sum_ae (haarBasis 𝕜 p hp_top) dyadicCell
    fun _ hn ↦ coeFn_haarBasis_eq_sum_indicator hp_top hn
  have h_blk := h_sum_ae (T.haarVec 𝕜 p) (fun k ↦ (T.node k).toSet)
    fun _ hn ↦ T.coeFn_haarVec_eq_sum_indicator 𝕜 p hn
  rw [Lp.norm_def, Lp.norm_def, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]; congr 1
  rw [eLpNorm_congr_ae h_blk, eLpNorm_congr_ae h_std,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top ((Lp.aestronglyMeasurable _).congr h_blk),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top ((Lp.aestronglyMeasurable _).congr h_std),
    lintegral_rpow_sum_indicator _ (fun m _ ↦ (T.node m).measurableSet_toSet)
      (T.pairwiseDisjoint_node_level M) a hpr,
    lintegral_rpow_sum_indicator _ (fun m _ ↦ measurableSet_dyadicCell m)
      (pairwiseDisjoint_dyadicCell_level M) a hpr,
    show ∑ m ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)), ‖a m‖ₑ ^ p.toReal * volume (T.node m).toSet =
        volume T.root.toSet * ∑ m ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
          ‖a m‖ₑ ^ p.toReal * volume (dyadicCell m) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [T.volume_node (le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hm).1)]; ring,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

private lemma integral_haarVec_mul_haarVec (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (m n : ℕ) :
    ∫ x, (T.haarVec 𝕜 p m : unitInterval → 𝕜) x * (T.haarVec 𝕜 q n : unitInterval → 𝕜) x =
      (volume T.root.toSet).toReal •
        ∫ x, (haarBasis 𝕜 p hp_top m : unitInterval → 𝕜) x *
          (haarBasis 𝕜 q hq_top n : unitInterval → 𝕜) x := by
  let M := max m n + 1
  have hm_lt : m < 2 ^ M :=
    lt_of_le_of_lt (le_max_left m n) (lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)
  have hn_lt : n < 2 ^ M :=
    lt_of_le_of_lt (le_max_right m n) (lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)
  have heval : ∀ {u v : unitInterval → 𝕜} {S : ℕ → Set unitInterval},
      (∀ k ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)), MeasurableSet (S k)) →
      ((Finset.Ico (2 ^ M) (2 ^ (M + 1)) : Finset ℕ) : Set ℕ).PairwiseDisjoint S →
      (u =ᵐ[volume] fun x ↦ ∑ k ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
        (S k).indicator (fun _ ↦ (haarSign m k : 𝕜)) x) →
      (v =ᵐ[volume] fun x ↦ ∑ k ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
        (S k).indicator (fun _ ↦ (haarSign n k : 𝕜)) x) →
      ∫ x, u x * v x = ∑ k ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
        (volume (S k)).toReal • ((haarSign m k : 𝕜) * (haarSign n k : 𝕜)) := by
    intro u v S hmeas hdisj hu hv
    have hprod : (fun x ↦ u x * v x) =ᵐ[volume] fun x ↦
        ∑ k ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
          (S k).indicator (fun _ ↦ (haarSign m k : 𝕜) * (haarSign n k : 𝕜)) x := by
      filter_upwards [hu, hv] with x hxu hxv; rw [hxu, hxv]
      by_cases hx : ∃ k ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)), x ∈ S k
      · rcases hx with ⟨k₀, hk₀, hxk₀⟩
        simp only [sum_indicator_of_mem hdisj _ hk₀ hxk₀]
      · push Not at hx
        simp only [Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hx k hk) _, mul_zero]
    rw [integral_congr_ae hprod,
      integral_finsetSum _ fun k hk ↦ (integrable_const _).indicator (hmeas k hk)]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [integral_indicator (hmeas k hk), setIntegral_const, Measure.real_def]
  rw [heval (fun k _ ↦ (T.node k).measurableSet_toSet) (T.pairwiseDisjoint_node_level M)
      (T.coeFn_haarVec_eq_sum_indicator 𝕜 p hm_lt) (T.coeFn_haarVec_eq_sum_indicator 𝕜 q hn_lt),
    heval (fun k _ ↦ measurableSet_dyadicCell k) (pairwiseDisjoint_dyadicCell_level M)
      (coeFn_haarBasis_eq_sum_indicator hp_top hm_lt)
      (coeFn_haarBasis_eq_sum_indicator hq_top hn_lt), Finset.smul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [T.volume_node (le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hk).1),
      ENNReal.toReal_mul, mul_smul]

private def embedPartial (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp 𝕜 p (volume : Measure unitInterval)) (N : ℕ) :
    Lp 𝕜 p (volume : Measure unitInterval) :=
  ((volume T.root.toSet).toReal ^ (-(1 / p.toReal)) : ℝ) •
    ∑ n ∈ Finset.range (2 ^ N), (haarBasis 𝕜 p hp_top).coord n f • T.haarVec 𝕜 p n

private lemma norm_embedPartial_sub (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp 𝕜 p (volume : Measure unitInterval)) {M N : ℕ} (hMN : M ≤ N) :
    ‖T.embedPartial 𝕜 p hp_top f N - T.embedPartial 𝕜 p hp_top f M‖ =
      ‖(haarBasis 𝕜 p hp_top).proj (2 ^ N) f - (haarBasis 𝕜 p hp_top).proj (2 ^ M) f‖ := by
  have hpos := T.root.volume_toReal_pos T.root_nonempty
  have hsub : Finset.range (2 ^ M) ⊆ Finset.range (2 ^ N) :=
    Finset.range_mono (Nat.pow_le_pow_right (by norm_num) hMN)
  let c : ℕ → 𝕜 := fun n ↦ if n < 2 ^ M then 0 else (haarBasis 𝕜 p hp_top).coord n f
  have hdiff : ∀ v : ℕ → Lp 𝕜 p (volume : Measure unitInterval),
      ∑ n ∈ Finset.range (2 ^ N), (haarBasis 𝕜 p hp_top).coord n f • v n -
        ∑ n ∈ Finset.range (2 ^ M), (haarBasis 𝕜 p hp_top).coord n f • v n =
      ∑ n ∈ Finset.range (2 ^ N), c n • v n := fun v ↦ by
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]; symm
    rw [← Finset.sum_sdiff hsub, add_comm,
      Finset.sum_eq_zero fun n hn ↦ by simp [c, Finset.mem_range.mp hn], zero_add]
    exact Finset.sum_congr rfl fun n hn ↦ by
      have hnot : ¬ n < 2 ^ M := by simpa [Finset.mem_range] using (Finset.mem_sdiff.mp hn).2
      simp [c, hnot]
  rw [embedPartial, embedPartial, ← smul_sub, hdiff (T.haarVec 𝕜 p),
    SchauderBasis.proj_apply, SchauderBasis.proj_apply, hdiff (haarBasis 𝕜 p hp_top),
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _),
    T.norm_sum_haarVec_eq 𝕜 hp_top N, ← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel,
    Real.rpow_zero, one_mul]

private lemma tendsto_two_pow_atTop : Tendsto (fun N : ℕ ↦ 2 ^ N) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ le_trans hn Nat.lt_two_pow_self.le⟩

private lemma tendsto_embedPartial_lim (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : Lp 𝕜 p (volume : Measure unitInterval)) :
    Tendsto (T.embedPartial 𝕜 p hp_top f) atTop
      (𝓝 (limUnder atTop (T.embedPartial 𝕜 p hp_top f))) := by
  have hcauchy : CauchySeq (T.embedPartial 𝕜 p hp_top f) := by
    have hcp := (((haarBasis 𝕜 p hp_top).tendsto_proj f).comp tendsto_two_pow_atTop).cauchySeq
    rw [Metric.cauchySeq_iff] at hcp ⊢
    intro ε hε; rcases hcp ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    rcases le_total m n with hmn | hnm
    · rw [← norm_neg, neg_sub, T.norm_embedPartial_sub 𝕜 p hp_top f hmn]
      simpa [dist_eq_norm] using hN n hn m hm
    · rw [T.norm_embedPartial_sub 𝕜 p hp_top f hnm]; simpa [dist_eq_norm] using hN m hm n hn
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨y, hy⟩; rwa [hy.limUnder_eq]

/-- The canonical linear isometry of $L^p([0,1]; \mathbb{K})$ sending the Haar basis to the
normalized block Haar system of `T`. -/
def embed (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) :
    Lp 𝕜 p (volume : Measure unitInterval) →ₗᵢ[𝕜] Lp 𝕜 p (volume : Measure unitInterval) where
  toFun f := limUnder atTop (T.embedPartial 𝕜 p hp_top f)
  map_add' f g := tendsto_nhds_unique
    ((T.tendsto_embedPartial_lim 𝕜 p hp_top (f + g)).congr fun N ↦ by
      simp [embedPartial, map_add, add_smul, Finset.sum_add_distrib, smul_add])
    ((T.tendsto_embedPartial_lim 𝕜 p hp_top f).add (T.tendsto_embedPartial_lim 𝕜 p hp_top g))
  map_smul' c f := tendsto_nhds_unique
    ((T.tendsto_embedPartial_lim 𝕜 p hp_top (c • f)).congr fun N ↦ by
      rw [embedPartial, embedPartial, smul_comm c]; congr 1; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, smul_eq_mul, mul_smul])
    ((T.tendsto_embedPartial_lim 𝕜 p hp_top f).const_smul c)
  norm_map' f := tendsto_nhds_unique
    ((T.tendsto_embedPartial_lim 𝕜 p hp_top f).norm.congr fun N ↦ by
      have hpos := T.root.volume_toReal_pos T.root_nonempty
      dsimp only [Function.comp_def]
      rw [embedPartial, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _),
        T.norm_sum_haarVec_eq 𝕜 hp_top N, ← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel,
        Real.rpow_zero, one_mul, SchauderBasis.proj_apply])
    (((haarBasis 𝕜 p hp_top).tendsto_proj f).comp tendsto_two_pow_atTop).norm

theorem embed_haarBasis (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (n : ℕ) :
    T.embed 𝕜 p hp_top (haarBasis 𝕜 p hp_top n) =
      ((volume T.root.toSet).toReal ^ (-(1 / p.toReal)) : ℝ) • T.haarVec 𝕜 p n :=
  tendsto_nhds_unique (T.tendsto_embedPartial_lim 𝕜 p hp_top (haarBasis 𝕜 p hp_top n))
    (tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_ge_atTop (n + 1)] with N hN
      have hn_lt : n < 2 ^ N := lt_of_lt_of_le (Nat.lt_succ_self n)
        (le_trans hN Nat.lt_two_pow_self.le)
      symm; rw [embedPartial]; congr 1
      rw [Finset.sum_eq_single n (fun k _ hkn ↦ by rw [(haarBasis 𝕜 p hp_top).ortho]; simp [hkn])
        (fun h ↦ (h (Finset.mem_range.mpr hn_lt)).elim), (haarBasis 𝕜 p hp_top).ortho]; simp))

/-- Uniqueness of `BlockHaarTree.embed`: any linear isometry sending every Haar basis vector $h_n$
to $|A_1|^{-1/p} u_n$ coincides with `T.embed`. -/
theorem eq_embed_of_haarBasis (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞)
    {J : Lp 𝕜 p (volume : Measure unitInterval) →ₗᵢ[𝕜] Lp 𝕜 p (volume : Measure unitInterval)}
    (hJ : ∀ n, J (haarBasis 𝕜 p hp_top n) =
      ((volume T.root.toSet).toReal ^ (-(1 / p.toReal)) : ℝ) • T.haarVec 𝕜 p n) :
    J = T.embed 𝕜 p hp_top :=
  LinearIsometry.ext fun f ↦
    congrArg (fun L : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] _ ↦ L f)
      (clm_ext_haarBasis hp_top (L₁ := J.toContinuousLinearMap)
        (L₂ := (T.embed 𝕜 p hp_top).toContinuousLinearMap) fun n ↦
        (hJ n).trans (T.embed_haarBasis 𝕜 hp_top n).symm)

/-! ### Adjoint norm-one retraction for $1 < p < \infty$ -/

private lemma one_lt_conjExponent {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    1 < p.conjExponent := by
  have hc := ENNReal.HolderConjugate.conjExponent hp1; by_contra h; push Not at h
  have h1 := inv_add_inv_toReal_eq_one hc
  rw [le_antisymm h hc.symm.one_le, ENNReal.toReal_one, div_one] at h1
  have : 0 < 1 / p.toReal :=
    div_pos zero_lt_one (ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)) hp_top)
  linarith
private lemma conjExponent_ne_top {p : ℝ≥0∞} (hp1 : 1 < p) : p.conjExponent ≠ ∞ := by
  intro htop; have hinv := (ENNReal.HolderConjugate.conjExponent hp1.le).inv_add_inv_eq_one
  rw [htop, ENNReal.inv_top, add_zero] at hinv
  exact hp1.ne' (by simpa using congrArg (·⁻¹) hinv)
private def precompDual {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (A : E →L[𝕜] F) :
    StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E :=
  LinearMap.mkContinuous
    { toFun := fun Λ ↦ Λ.comp A
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
    ‖A‖ (fun Λ ↦ by rw [mul_comm]; exact ContinuousLinearMap.opNorm_comp_le Λ A)

/-- The adjoint norm-one retraction associated to `T` on $L^p([0,1]; \mathbb{K})$ for
$1 < p < \infty$. -/
def retract (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval) :=
  have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq1 : 1 < p.conjExponent := one_lt_conjExponent Fact.out hp_top
  have hq_top : p.conjExponent ≠ ∞ := conjExponent_ne_top hp1
  have : Fact (1 ≤ p.conjExponent) := ⟨hq1.le⟩
  let e := Lp.dualEquiv 𝕜 (volume : Measure unitInterval) p p.conjExponent hq1 hq_top
  e.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((precompDual (T.embed 𝕜 p.conjExponent hq_top).toContinuousLinearMap).comp
      e.toLinearIsometry.toContinuousLinearMap)

theorem norm_retract_le (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) : ‖T.retract 𝕜 hp1 hp_top‖ ≤ 1 := by
  have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq1 : 1 < p.conjExponent := one_lt_conjExponent Fact.out hp_top
  have hq_top : p.conjExponent ≠ ∞ := conjExponent_ne_top hp1
  have : Fact (1 ≤ p.conjExponent) := ⟨hq1.le⟩
  let e := Lp.dualEquiv 𝕜 (volume : Measure unitInterval) p p.conjExponent hq1 hq_top
  let J := (T.embed 𝕜 p.conjExponent hq_top).toContinuousLinearMap
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, retract]; change ‖e.symm ((e f).comp J)‖ ≤ ‖f‖; rw [e.symm.norm_map]
  calc ‖(e f).comp J‖ ≤ ‖e f‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖f‖ * 1 := by
        rw [e.norm_map]; gcongr
        exact (T.embed 𝕜 p.conjExponent hq_top).norm_toContinuousLinearMap_le
    _ = ‖f‖ := mul_one _

private lemma integral_retract_mul (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    [Fact (1 ≤ p.conjExponent)] (hq_top : p.conjExponent ≠ ∞)
    (f : Lp 𝕜 p (volume : Measure unitInterval))
    (g : Lp 𝕜 p.conjExponent (volume : Measure unitInterval)) :
    ∫ x, (T.retract 𝕜 hp1 hp_top f) x * g x =
      ∫ x, f x * (T.embed 𝕜 p.conjExponent hq_top g) x := by
  have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq1 : 1 < p.conjExponent := one_lt_conjExponent Fact.out hp_top
  let e := Lp.dualEquiv 𝕜 (volume : Measure unitInterval) p p.conjExponent hq1 hq_top
  let J := (T.embed 𝕜 p.conjExponent hq_top).toContinuousLinearMap
  change ∫ x, (e.symm ((e f).comp J)) x * g x = _; rw [Lp.integral_dualEquiv_symm_mul]
  exact Lp.dualEquiv_apply hq1 hq_top f (T.embed 𝕜 p.conjExponent hq_top g)

theorem haarBasis_coord_retract (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) {n : ℕ} (hn : 1 ≤ n)
    (f : Lp 𝕜 p (volume : Measure unitInterval)) :
    (haarBasis 𝕜 p hp_top).coord n (T.retract 𝕜 hp1 hp_top f) =
      ((volume T.root.toSet).toReal ^ (1 / p.toReal) * ((volume (T.node n).toSet).toReal)⁻¹ : ℝ) •
        ∫ x, f x * (T.haarVec 𝕜 p n : unitInterval → 𝕜) x := by
  let q := p.conjExponent
  have hc : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq1 : 1 < q := one_lt_conjExponent Fact.out hp_top
  have hq_top : q ≠ ∞ := conjExponent_ne_top hp1; have : Fact (1 ≤ q) := ⟨hq1.le⟩
  rw [haarBasis_coord_eq_integral 𝕜 hp_top n, ite_eq_right_iff.mpr (fun h ↦ by omega),
    integral_congr_ae (by
      filter_upwards [coeFn_haarBasis (𝕜 := 𝕜) (p := q) hq_top n] with x hx; rw [← hx]),
    T.integral_retract_mul 𝕜 hp1 hp_top hq_top f (haarBasis 𝕜 q hq_top n),
    T.embed_haarBasis 𝕜 hq_top n, integral_congr_ae (by
      filter_upwards [Lp.coeFn_smul ((volume T.root.toSet).toReal ^ (-(1 / q.toReal)) : ℝ)
          (T.haarVec 𝕜 q n),
        (T.coeFn_haarVec_of_pos 𝕜 q hn).trans (T.coeFn_haarVec_of_pos 𝕜 p hn).symm] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, mul_smul_comm]), integral_smul, smul_smul]; congr 1
  have hroot := T.root.volume_toReal_pos T.root_nonempty
  have hp_pos : 0 < 1 / p.toReal :=
    div_pos zero_lt_one (ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)) hp_top)
  rw [show ((volume (dyadicCell n)).toReal)⁻¹ =
      (volume T.root.toSet).toReal * ((volume (T.node n).toSet).toReal)⁻¹ by
    rw [T.volume_node hn, ENNReal.toReal_mul, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hroot.ne', one_mul],
    mul_right_comm,
    ← Real.rpow_one_add' hroot.le (by linarith [inv_add_inv_toReal_eq_one hc, hp_pos]),
    show 1 + -(1 / q.toReal) = 1 / p.toReal by linarith [inv_add_inv_toReal_eq_one hc]]

theorem retract_comp_embed (T : BlockHaarTree) (𝕜 : Type*) [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    (T.retract 𝕜 hp1 hp_top).comp (T.embed 𝕜 p hp_top).toContinuousLinearMap =
      ContinuousLinearMap.id 𝕜 (Lp 𝕜 p (volume : Measure unitInterval)) := by
  let q := p.conjExponent
  have hc : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq1 : 1 < q := one_lt_conjExponent Fact.out hp_top
  have hq_top : q ≠ ∞ := conjExponent_ne_top hp1; have : Fact (1 ≤ q) := ⟨hq1.le⟩
  refine clm_ext_haarBasis hp_top fun m ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ContinuousLinearMap.id_apply]
  suffices hcoord : ∀ n, (haarBasis 𝕜 p hp_top).coord n
      (T.retract 𝕜 hp1 hp_top (T.embed 𝕜 p hp_top (haarBasis 𝕜 p hp_top m))) =
      (haarBasis 𝕜 p hp_top).coord n (haarBasis 𝕜 p hp_top m) by
    exact tendsto_nhds_unique (((haarBasis 𝕜 p hp_top).tendsto_proj _).congr fun N ↦ by
      simp only [SchauderBasis.proj_apply, hcoord])
      ((haarBasis 𝕜 p hp_top).tendsto_proj (haarBasis 𝕜 p hp_top m))
  intro n
  rw [haarBasis_coord_eq_integral 𝕜 hp_top n, haarBasis_coord_eq_integral 𝕜 hp_top n]; congr 1
  have h1 : ∀ f : Lp 𝕜 p (volume : Measure unitInterval),
      ∫ x, f x * (haarFun n x : 𝕜) = ∫ x, f x * (haarBasis 𝕜 q hq_top n) x := fun f ↦
    integral_congr_ae (by
      filter_upwards [coeFn_haarBasis (𝕜 := 𝕜) (p := q) hq_top n] with x hx; rw [hx])
  rw [h1, h1, T.integral_retract_mul 𝕜 hp1 hp_top hq_top _ (haarBasis 𝕜 q hq_top n),
    T.embed_haarBasis 𝕜 hp_top m, T.embed_haarBasis 𝕜 hq_top n, integral_congr_ae (by
      filter_upwards [Lp.coeFn_smul ((volume T.root.toSet).toReal ^ (-(1 / p.toReal)) : ℝ)
          (T.haarVec 𝕜 p m),
        Lp.coeFn_smul ((volume T.root.toSet).toReal ^ (-(1 / q.toReal)) : ℝ)
          (T.haarVec 𝕜 q n)] with x hxp hxq
      rw [hxp, hxq, Pi.smul_apply, Pi.smul_apply, smul_mul_smul_comm]),
    integral_smul, T.integral_haarVec_mul_haarVec 𝕜 hp_top hq_top m n, smul_smul]
  have hroot := T.root.volume_toReal_pos T.root_nonempty
  rw [← Real.rpow_add hroot,
    show -(1 / p.toReal) + -(1 / q.toReal) = -1 by linarith [inv_add_inv_toReal_eq_one hc],
    Real.rpow_neg_one, inv_mul_cancel₀ hroot.ne', one_smul]

/-! ### Normalized matrix entries and diagonal-dominant invertibility -/

/-- Normalized $(m, n)$-th matrix entry of a bounded operator `Op` on $L^p([0,1]; \mathbb{K})$
relative to the block Haar system of `T`. -/
def matrixEntry (T : BlockHaarTree) {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (m n : ℕ) : 𝕜 :=
  (((volume (T.node m).toSet).toReal)⁻¹ *
    ((volume (T.node m).toSet).toReal / (volume (T.node n).toSet).toReal) ^ (1 / p.toReal) : ℝ) •
    ∫ x, (Op (T.haarVec 𝕜 p n) : unitInterval → 𝕜) x * (T.haarVec 𝕜 p m : unitInterval → 𝕜) x
theorem matrixEntry_def (T : BlockHaarTree) {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (m n : ℕ) :
    T.matrixEntry Op m n =
      (((volume (T.node m).toSet).toReal)⁻¹ *
        ((volume (T.node m).toSet).toReal /
          (volume (T.node n).toSet).toReal) ^ (1 / p.toReal) : ℝ) •
        ∫ x, (Op (T.haarVec 𝕜 p n) : unitInterval → 𝕜) x *
          (T.haarVec 𝕜 p m : unitInterval → 𝕜) x := by rfl

private lemma coord_retract_op_embed_haarBasis (T : BlockHaarTree) {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (haarBasis 𝕜 p hp_top).coord m
      (T.retract 𝕜 hp1 hp_top (Op (T.embed 𝕜 p hp_top (haarBasis 𝕜 p hp_top n)))) =
      ((‖haarBasis 𝕜 p hp_top n‖ / ‖haarBasis 𝕜 p hp_top m‖ : ℝ) : 𝕜) * T.matrixEntry Op m n := by
  have hroot_pos := T.root.volume_toReal_pos T.root_nonempty
  have hm_cell := volume_dyadicCell_toReal_pos hm; have hn_cell := volume_dyadicCell_toReal_pos hn
  rw [T.embed_haarBasis 𝕜 hp_top n, Op.map_smul_of_tower, T.haarBasis_coord_retract 𝕜 hp1 hp_top hm,
    integral_congr_ae (by
      filter_upwards [Lp.coeFn_smul ((volume T.root.toSet).toReal ^ (-(1 / p.toReal)) : ℝ)
        (Op (T.haarVec 𝕜 p n))] with x hx
      rw [hx, Pi.smul_apply, smul_mul_assoc]),
    integral_smul, smul_smul, matrixEntry, ← RCLike.real_smul_eq_coe_mul, smul_smul]; congr 1
  rw [norm_haarBasis_of_pos 𝕜 hp_top hn, norm_haarBasis_of_pos 𝕜 hp_top hm, mul_right_comm,
    ← Real.rpow_add hroot_pos, add_neg_cancel, Real.rpow_zero, one_mul, T.volume_node hm,
    T.volume_node hn, ENNReal.toReal_mul, ENNReal.toReal_mul, mul_div_mul_left _ _ hroot_pos.ne',
    Real.div_rpow hm_cell.le hn_cell.le]
  have hne1 := (Real.rpow_pos_of_pos hm_cell (1 / p.toReal)).ne'
  have hne2 := (Real.rpow_pos_of_pos hn_cell (1 / p.toReal)).ne'; field_simp
private lemma matrixEntry_diag_eq_coord (T : BlockHaarTree) {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    {n : ℕ} (hn : 1 ≤ n) :
    (haarBasis 𝕜 p hp_top).coord n
      (T.retract 𝕜 hp1 hp_top (Op (T.embed 𝕜 p hp_top (haarBasis 𝕜 p hp_top n)))) =
      T.matrixEntry Op n n := by
  rw [T.coord_retract_op_embed_haarBasis hp1 hp_top Op hn hn, div_self (by
    rw [norm_haarBasis_of_pos 𝕜 hp_top hn]
    exact (Real.rpow_pos_of_pos (volume_dyadicCell_toReal_pos hn) _).ne'),
    RCLike.ofReal_one, one_mul]
private lemma norm_matrixEntry_diag_le (T : BlockHaarTree) {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    {n : ℕ} (hn : 1 ≤ n) : ‖T.matrixEntry Op n n‖ ≤ ‖Op‖ := by
  rw [← T.matrixEntry_diag_eq_coord hp1 hp_top Op hn]
  have hpos : 0 < ‖haarBasis 𝕜 p hp_top n‖ := by
    rw [norm_haarBasis_of_pos 𝕜 hp_top hn]
    exact Real.rpow_pos_of_pos (volume_dyadicCell_toReal_pos hn) _
  calc ‖(haarBasis 𝕜 p hp_top).coord n
          (T.retract 𝕜 hp1 hp_top (Op (T.embed 𝕜 p hp_top (haarBasis 𝕜 p hp_top n))))‖
      ≤ ‖haarBasis 𝕜 p hp_top n‖⁻¹ *
          (1 * (‖Op‖ * ‖T.embed 𝕜 p hp_top (haarBasis 𝕜 p hp_top n)‖)) := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_; gcongr
        · exact norm_haarBasis_coord_le 𝕜 hp_top n
        · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_; gcongr
          · exact T.norm_retract_le 𝕜 hp1 hp_top
          · exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖Op‖ := by
        rw [LinearIsometry.norm_map, one_mul, ← mul_assoc, mul_comm ‖haarBasis 𝕜 p hp_top n‖⁻¹,
          mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
private lemma exists_left_inv_of_decomp {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {S D D_inv R : E →L[𝕜] E}
    (hinv : D_inv.comp D = ContinuousLinearMap.id 𝕜 E) (hsub : S - D = R)
    (hnorm : ‖D_inv.comp R‖ < 1) :
    ∃ S_inv : E →L[𝕜] E, S_inv.comp S = ContinuousLinearMap.id 𝕜 E := by
  have hunit : IsUnit (D_inv.comp S) := by
    have hcomp : D_inv.comp S = 1 - (-(D_inv.comp R)) := by
      rw [eq_add_of_sub_eq' hsub, ContinuousLinearMap.comp_add, hinv, sub_neg_eq_add]; rfl
    rw [hcomp]; exact isUnit_one_sub_of_norm_lt_one (by rwa [norm_neg])
  rcases hunit with ⟨u, hu⟩; refine ⟨(↑u⁻¹ : E →L[𝕜] E).comp D_inv, ?_⟩
  rw [ContinuousLinearMap.comp_assoc]; change (↑u⁻¹ : E →L[𝕜] E) * (D_inv.comp S) = 1
  rw [← hu]; exact Units.inv_mul u
private def meanZeroProj (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] ((haarBasis 𝕜 p hp_top).coord 0).ker :=
  (ContinuousLinearMap.id 𝕜 _ -
    ((haarBasis 𝕜 p hp_top).coord 0).smulRight (haarBasis 𝕜 p hp_top 0)).codRestrict _ fun f ↦ by
      change (haarBasis 𝕜 p hp_top).coord 0
        (f - (haarBasis 𝕜 p hp_top).coord 0 f • haarBasis 𝕜 p hp_top 0) = 0
      rw [map_sub, map_smul, (haarBasis 𝕜 p hp_top).ortho]; simp
private lemma coord_meanZeroProj (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (f : Lp 𝕜 p (volume : Measure unitInterval)) {m : ℕ} (hm : 1 ≤ m) :
    (haarBasis 𝕜 p hp_top).coord m (meanZeroProj 𝕜 hp_top f).1 =
      (haarBasis 𝕜 p hp_top).coord m f := by
  change (haarBasis 𝕜 p hp_top).coord m
      (f - (haarBasis 𝕜 p hp_top).coord 0 f • haarBasis 𝕜 p hp_top 0) = _
  rw [map_sub, map_smul, (haarBasis 𝕜 p hp_top).ortho]; simp [show m ≠ 0 by omega]
private def meanZeroBasisVec (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (n : ℕ) (hn : 1 ≤ n) : ((haarBasis 𝕜 p hp_top).coord 0).ker :=
  ⟨haarBasis 𝕜 p hp_top n, by
    change (haarBasis 𝕜 p hp_top).coord 0 (haarBasis 𝕜 p hp_top n) = 0
    rw [(haarBasis 𝕜 p hp_top).ortho]; simp [show (0 : ℕ) ≠ n by omega]⟩

private lemma exists_diag_multiplier_pair (T : BlockHaarTree) {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (hdiag : ∀ n, 1 ≤ n → (1 / 4 : ℝ) ≤ RCLike.re (T.matrixEntry Op n n)) :
    ∃ D₀ D₀_inv : ((haarBasis 𝕜 p hp_top).coord 0).ker →L[𝕜]
        ((haarBasis 𝕜 p hp_top).coord 0).ker,
      D₀_inv.comp D₀ = ContinuousLinearMap.id 𝕜 _ ∧
      ‖D₀_inv‖ ≤ 16 * max (1 : ℝ) ((haarUnconditionalBasis 𝕜 p hp1 hp_top).nnNormProjBound : ℝ) ∧
      ∀ (n : ℕ) (hn : 1 ≤ n), D₀ (meanZeroBasisVec 𝕜 hp_top n hn) =
        T.matrixEntry Op n n • meanZeroBasisVec 𝕜 hp_top n hn := by
  let b := haarBasis 𝕜 p hp_top; let bu := haarUnconditionalBasis 𝕜 p hp1 hp_top
  let H₀ := (b.coord 0).ker
  let aFun : ℕ → 𝕜 := fun n ↦ if n = 0 then 1 else T.matrixEntry Op n n
  let aLp : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨aFun, memℓp_infty ⟨max 1 ‖Op‖, by
    rintro _ ⟨n, rfl⟩; by_cases hn0 : n = 0
    · simp [aFun, hn0]
    · simp only [aFun, hn0, ↓reduceIte]
      exact (T.norm_matrixEntry_diag_le hp1 hp_top Op (Nat.one_le_iff_ne_zero.mpr hn0)).trans
        (le_max_right _ _)⟩⟩
  have hdn : ∀ n, 1 ≤ n → (1 / 4 : ℝ) ≤ ‖T.matrixEntry Op n n‖ :=
    fun n hn ↦ (hdiag n hn).trans (RCLike.re_le_norm _)
  let bFun : ℕ → 𝕜 := fun n ↦ if n = 0 then 1 else (T.matrixEntry Op n n)⁻¹
  have hb_bd : ∀ n, ‖bFun n‖ ≤ 4 := fun n ↦ by
    by_cases hn0 : n = 0
    · simp [bFun, hn0]
    · simp only [bFun, hn0, ↓reduceIte, norm_inv]
      have hge := hdn n (Nat.one_le_iff_ne_zero.mpr hn0)
      rw [inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by norm_num) hge)]; linarith
  let bLp : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨bFun, memℓp_infty ⟨4, by rintro _ ⟨n, rfl⟩; exact hb_bd n⟩⟩
  have hba : bLp * aLp = 1 := by
    ext n; by_cases hn0 : n = 0
    · simp [aLp, bLp, aFun, bFun, hn0]
    · have hne : T.matrixEntry Op n n ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hdn n (Nat.one_le_iff_ne_zero.mpr hn0)))
      simp [aLp, bLp, aFun, bFun, hn0, inv_mul_cancel₀ hne]
  have hc0 : bu.coord 0 = b.coord 0 :=
    congrFun (haarUnconditionalBasis_coord (𝕜 := 𝕜) (p := p) hp1 hp_top) 0
  have hM : ∀ (u : lp (fun _ : ℕ ↦ 𝕜) ∞) (x : H₀), bu.multiplier u x.1 ∈ H₀ := fun u x ↦ by
    change b.coord 0 (bu.multiplier u x.1) = 0
    rw [← hc0, bu.coord_multiplier, hc0, show b.coord 0 x.1 = 0 from x.2, mul_zero]
  refine ⟨((bu.multiplier aLp).comp H₀.subtypeL).codRestrict H₀ (hM aLp),
    ((bu.multiplier bLp).comp H₀.subtypeL).codRestrict H₀ (hM bLp), ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
    change bu.multiplier bLp (bu.multiplier aLp x.1) = x.1
    rw [← ContinuousLinearMap.comp_apply, ← bu.multiplier_mul, hba, bu.multiplier_one]; rfl
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    change ‖bu.multiplier bLp x.1‖ ≤ _
    have h2 := bu.norm_multiplier_le bLp
    have h3 : ‖bLp‖ ≤ 4 := lp.norm_le_of_forall_le (by norm_num) hb_bd
    have h4 : (bu.nnNormProjBound : ℝ) ≤ max (1 : ℝ) (bu.nnNormProjBound : ℝ) := le_max_right _ _
    calc ‖bu.multiplier bLp x.1‖ ≤ ‖bu.multiplier bLp‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (4 * (bu.nnNormProjBound : ℝ) * 4) * ‖x‖ := by gcongr; exact h2.trans (by gcongr)
      _ = (16 * (bu.nnNormProjBound : ℝ)) * ‖x‖ := by ring
      _ ≤ (16 * max (1 : ℝ) (bu.nnNormProjBound : ℝ)) * ‖x‖ := by gcongr
  · intro n hn; apply Subtype.ext; change bu.multiplier aLp (b n) = T.matrixEntry Op n n • b n
    have hbu : bu n = b n := by
      dsimp only [bu, b]
      rw [← toSchauderBasis_haarUnconditionalBasis (𝕜 := 𝕜) (p := p) hp1 hp_top,
        UnconditionalSchauderBasis.coe_toSchauderBasis]
    rw [← hbu, bu.multiplier_apply_basis]; simp [aLp, aFun, show n ≠ 0 by omega]

private lemma exists_offDiag_rankOne_eq_sub (T : BlockHaarTree) {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (D₀ : ((haarBasis 𝕜 p hp_top).coord 0).ker →L[𝕜] ((haarBasis 𝕜 p hp_top).coord 0).ker)
    (hD₀ : ∀ (n : ℕ) (hn : 1 ≤ n), D₀ (meanZeroBasisVec 𝕜 hp_top n hn) =
      T.matrixEntry Op n n • meanZeroBasisVec 𝕜 hp_top n hn)
    (ε : ℕ → ℕ → ℝ)
    (hoff : ∀ m, 1 ≤ m → ∀ n, 1 ≤ n → m ≠ n → ‖T.matrixEntry Op m n‖ ≤ ε m n)
    (hε_nonneg : ∀ m n, 0 ≤ ε m n) (hε_sum : Summable fun q : ℕ × ℕ ↦ ε q.1 q.2) :
    let S₀ : ((haarBasis 𝕜 p hp_top).coord 0).ker →L[𝕜] ((haarBasis 𝕜 p hp_top).coord 0).ker :=
      (meanZeroProj 𝕜 hp_top).comp ((T.retract 𝕜 hp1 hp_top).comp
        (Op.comp ((T.embed 𝕜 p hp_top).toContinuousLinearMap.comp
          ((haarBasis 𝕜 p hp_top).coord 0).ker.subtypeL)))
    ∃ R_op : ((haarBasis 𝕜 p hp_top).coord 0).ker →L[𝕜] ((haarBasis 𝕜 p hp_top).coord 0).ker,
      S₀ - D₀ = R_op ∧ ‖R_op‖ ≤ ∑' q : ℕ × ℕ, ε q.1 q.2 := by
  let b := haarBasis 𝕜 p hp_top; let H₀ := (b.coord 0).ker; let e₀ := meanZeroBasisVec 𝕜 hp_top
  have : CompleteSpace H₀ := (b.coord 0).isClosed_ker.completeSpace_coe
  let S₀ : H₀ →L[𝕜] H₀ := (meanZeroProj 𝕜 hp_top).comp ((T.retract 𝕜 hp1 hp_top).comp
    (Op.comp ((T.embed 𝕜 p hp_top).toContinuousLinearMap.comp H₀.subtypeL)))
  let rankOne : ℕ × ℕ → (H₀ →L[𝕜] H₀) := fun q ↦
    if h : 1 ≤ q.1 ∧ 1 ≤ q.2 ∧ q.1 ≠ q.2 then
      (((‖b q.2‖ / ‖b q.1‖ : ℝ) : 𝕜) * T.matrixEntry Op q.1 q.2) •
        ((b.coord q.2).comp H₀.subtypeL).smulRight (e₀ q.1 h.1)
    else 0
  have hnorm_r : ∀ q : ℕ × ℕ, ‖rankOne q‖ ≤ ε q.1 q.2 := fun q ↦ by
    dsimp only [rankOne]; split_ifs with h
    · rcases h with ⟨hm, hn, hne⟩
      have hp1' : 0 < ‖b q.1‖ := by
        rw [norm_haarBasis_of_pos 𝕜 hp_top hm]
        exact Real.rpow_pos_of_pos (volume_dyadicCell_toReal_pos hm) _
      have hp2' : 0 < ‖b q.2‖ := by
        rw [norm_haarBasis_of_pos 𝕜 hp_top hn]
        exact Real.rpow_pos_of_pos (volume_dyadicCell_toReal_pos hn) _
      have hsr : ‖((b.coord q.2).comp H₀.subtypeL).smulRight (e₀ q.1 hm)‖ ≤
          ‖b.coord q.2‖ * ‖b q.1‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by
          change ‖b.coord q.2 y.1 • b q.1‖ ≤ _; rw [norm_smul]
          calc ‖b.coord q.2 y.1‖ * ‖b q.1‖ ≤ (‖b.coord q.2‖ * ‖y‖) * ‖b q.1‖ := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ = ‖b.coord q.2‖ * ‖b q.1‖ * ‖y‖ := by ring
      calc ‖(((‖b q.2‖ / ‖b q.1‖ : ℝ) : 𝕜) * T.matrixEntry Op q.1 q.2) •
              ((b.coord q.2).comp H₀.subtypeL).smulRight (e₀ q.1 hm)‖
          = (‖b q.2‖ / ‖b q.1‖) * ‖T.matrixEntry Op q.1 q.2‖ *
              ‖((b.coord q.2).comp H₀.subtypeL).smulRight (e₀ q.1 hm)‖ := by
            rw [norm_smul, norm_mul, RCLike.norm_ofReal, abs_of_pos (div_pos hp2' hp1')]
        _ ≤ (‖b q.2‖ / ‖b q.1‖) * ‖T.matrixEntry Op q.1 q.2‖ * (‖b q.2‖⁻¹ * ‖b q.1‖) := by
            gcongr; exact hsr.trans (by gcongr; exact norm_haarBasis_coord_le 𝕜 hp_top q.2)
        _ = ‖T.matrixEntry Op q.1 q.2‖ := by
            have h1 := hp1'.ne'; have h2 := hp2'.ne'; field_simp
        _ ≤ ε q.1 q.2 := hoff q.1 hm q.2 hn hne
    · rw [norm_zero]; exact hε_nonneg q.1 q.2
  have hsum_n : Summable fun q : ℕ × ℕ ↦ ‖rankOne q‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_r hε_sum
  have hsum_r : Summable rankOne := Summable.of_norm_bounded hε_sum hnorm_r
  let R_op : H₀ →L[𝕜] H₀ := ∑' q : ℕ × ℕ, rankOne q
  refine ⟨R_op, ?_, (norm_tsum_le_tsum_norm hsum_n).trans (hsum_n.tsum_le_tsum hnorm_r hε_sum)⟩
  have hcoord_S₀ : ∀ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n), b.coord m (S₀ (e₀ n hn)).1 =
      b.coord m (T.retract 𝕜 hp1 hp_top (Op (T.embed 𝕜 p hp_top (b n)))) :=
    fun hm _ ↦ coord_meanZeroProj 𝕜 hp_top _ hm
  have hS_sub_D_e₀ : ∀ (n : ℕ) (hn : 1 ≤ n), (S₀ - D₀) (e₀ n hn) = R_op (e₀ n hn) := by
    intro n hn
    have hR_slice : HasSum (fun m : ℕ ↦ rankOne (m, n) (e₀ n hn)) (R_op (e₀ n hn)) := by
      have hinj : Function.Injective (fun m : ℕ ↦ (m, n)) := fun _ _ h ↦ by simpa using h
      refine (hinj.hasSum_iff ?_).mpr (hsum_r.hasSum.map
        (ContinuousLinearMap.apply 𝕜 H₀ (e₀ n hn)).toAddMonoidHom
        (ContinuousLinearMap.apply 𝕜 H₀ (e₀ n hn)).continuous)
      rintro ⟨m, k⟩ hnot; have hkn : k ≠ n := fun h ↦ hnot ⟨m, by simp [h]⟩
      change rankOne (m, k) (e₀ n hn) = 0; dsimp only [rankOne]; split_ifs with h
      · change (((‖b k‖ / ‖b m‖ : ℝ) : 𝕜) * T.matrixEntry Op m k) •
          (b.coord k (b n) • e₀ m h.1) = 0; rw [b.ortho]; simp [hkn]
      · simp
    let g : ℕ → H₀ := fun m ↦
      if hm : 1 ≤ m ∧ m ≠ n then b.coord m (S₀ (e₀ n hn)).1 • e₀ m hm.1 else 0
    have hterm : ∀ m, g m = rankOne (m, n) (e₀ n hn) := fun m ↦ by
      dsimp only [rankOne, g]; split_ifs with h1 h2 h3
      · change b.coord m (S₀ (e₀ n hn)).1 • e₀ m h1.1 =
          (((‖b n‖ / ‖b m‖ : ℝ) : 𝕜) * T.matrixEntry Op m n) • (b.coord n (b n) • e₀ m h1.1)
        rw [show b.coord n (b n) = 1 by simp [b.ortho], one_smul]
        congr 1; rw [hcoord_S₀ h1.1 hn, T.coord_retract_op_embed_haarBasis hp1 hp_top Op h1.1 hn]
      · exact (h2 ⟨h1.1, hn, h1.2⟩).elim
      · exact (h1 ⟨h3.1, h3.2.2⟩).elim
      · rfl
    have hlp : HasSum (fun m ↦ (g m).1) ((S₀ - D₀) (e₀ n hn)).1 := by
      have hdiag_c : b.coord n (S₀ (e₀ n hn)).1 • b n = (D₀ (e₀ n hn)).1 := by
        rw [hD₀ n hn, Submodule.coe_smul]; congr 1
        rw [hcoord_S₀ hn hn, T.matrixEntry_diag_eq_coord hp1 hp_top Op hn]
      refine ((hasSum_haarBasis hp1 hp_top (S₀ (e₀ n hn)).1).sub
        (hasSum_ite_eq n (D₀ (e₀ n hn)).1)).congr_fun fun m ↦ ?_
      dsimp only [g]; split_ifs with h1 h2 h3
      · exact (h1.2 h2).elim
      · rw [sub_zero]; rfl
      · subst h3; rw [Submodule.coe_zero, hdiag_c, sub_self]
      · have hm0 : m = 0 := by omega
        subst hm0
        rw [Submodule.coe_zero, sub_zero,
          show (haarBasis 𝕜 p hp_top).coord 0 (S₀ (e₀ n hn)).1 = 0 from (S₀ (e₀ n hn)).2,
          zero_smul]
    have hsub : HasSum g ((S₀ - D₀) (e₀ n hn)) := by
      rw [HasSum, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
      exact hlp.congr fun s ↦ (Submodule.coe_sum H₀ g s).symm
    exact hsub.unique (hR_slice.congr_fun hterm)
  refine ContinuousLinearMap.ext fun x ↦ ?_
  let seq : ℕ → H₀ := fun N ↦ ∑ n ∈ Finset.Ico 1 N, if h : 1 ≤ n then b.coord n x.1 • e₀ n h else 0
  have hseq : Tendsto seq atTop (𝓝 x) := by
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    refine (b.tendsto_proj x.1).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    dsimp only [Function.comp_def, seq]; rw [SchauderBasis.proj_apply, Submodule.coe_sum]
    have hrange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), show b.coord 0 x.1 = 0 from x.2, zero_smul, zero_add]
    symm; refine Finset.sum_congr rfl fun n hn ↦ ?_
    split_ifs with h1
    · rfl
    · exact (h1 (Finset.mem_Ico.mp hn).1).elim
  exact tendsto_nhds_unique
    ((((S₀ - D₀).continuous.tendsto x).comp hseq).congr fun N ↦ by
      dsimp only [Function.comp_def, seq]; rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs with hn
      · rw [map_smul, map_smul, hS_sub_D_e₀ n hn]
      · simp)
    ((R_op.continuous.tendsto x).comp hseq)

/-- Diagonal-plus-small-off-diagonal left invertibility on $\ker(\mathrm{coord}_0)$:
if the normalized block-Haar matrix of `Op` relative to `T` has diagonal real parts bounded
below by $1/4$ and off-diagonal entries bounded by a summable table $\varepsilon$ with total
sum at most $(64 \max(1, K_p))^{-1}$, then `Op` admits a continuous left inverse on
$\ker(\mathrm{coord}_0)$ after precomposing with `T.embed`. -/
theorem exists_retract_comp_of_matrix_bounds (T : BlockHaarTree) {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (ε : ℕ → ℕ → ℝ)
    (hdiag : ∀ n, 1 ≤ n → (1 / 4 : ℝ) ≤ RCLike.re (T.matrixEntry Op n n))
    (hoff : ∀ m, 1 ≤ m → ∀ n, 1 ≤ n → m ≠ n → ‖T.matrixEntry Op m n‖ ≤ ε m n)
    (hε_nonneg : ∀ m n, 0 ≤ ε m n) (hε_sum : Summable fun q : ℕ × ℕ ↦ ε q.1 q.2)
    (hε_le : ∑' q : ℕ × ℕ, ε q.1 q.2 ≤
      (64 * max (1 : ℝ) ((haarUnconditionalBasis 𝕜 p hp1 hp_top).nnNormProjBound : ℝ))⁻¹) :
    ∃ R : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜]
        ((haarBasis 𝕜 p hp_top).coord 0).ker,
      R.comp (Op.comp ((T.embed 𝕜 p hp_top).toContinuousLinearMap.comp
        ((haarBasis 𝕜 p hp_top).coord 0).ker.subtypeL)) =
        ContinuousLinearMap.id 𝕜 ((haarBasis 𝕜 p hp_top).coord 0).ker := by
  have : CompleteSpace ((haarBasis 𝕜 p hp_top).coord 0).ker :=
    ((haarBasis 𝕜 p hp_top).coord 0).isClosed_ker.completeSpace_coe
  rcases T.exists_diag_multiplier_pair hp1 hp_top Op hdiag with ⟨D₀, D₀_inv, hinv, hnormD, hD₀⟩
  rcases T.exists_offDiag_rankOne_eq_sub hp1 hp_top Op D₀ hD₀ ε hoff hε_nonneg hε_sum with
    ⟨R_op, hsub, hnormR⟩
  have hnorm : ‖D₀_inv.comp R_op‖ < 1 := by
    let K := max (1 : ℝ) ((haarUnconditionalBasis 𝕜 p hp1 hp_top).nnNormProjBound : ℝ)
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc ‖D₀_inv.comp R_op‖ ≤ ‖D₀_inv‖ * ‖R_op‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (16 * K) * (64 * K)⁻¹ := by gcongr; exact hnormR.trans hε_le
      _ = 1 / 4 := by field_simp; norm_num
      _ < 1 := by norm_num
  rcases exists_left_inv_of_decomp hinv hsub hnorm with ⟨S_inv, hS_inv⟩
  refine ⟨(S_inv.comp (meanZeroProj 𝕜 hp_top)).comp (T.retract 𝕜 hp1 hp_top), ?_⟩
  simpa only [ContinuousLinearMap.comp_assoc] using hS_inv

end BlockHaarTree

end PaperLib.MeasureTheory.unitInterval
