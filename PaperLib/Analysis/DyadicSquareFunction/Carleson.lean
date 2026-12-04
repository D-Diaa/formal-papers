module

public import PaperLib.Analysis.DyadicSquareFunction.Orthogonality
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Basic

/-!
# Universal Dyadic Maximal Inequality and Dyadic Carleson Embedding

This module establishes the universal dyadic maximal inequality and finite-tree dyadic Carleson
embedding theorem on $\mathbb{R}^d$ (`Fin d → ℝ`) under standard Lean axioms:

1. **Truncated and full dyadic maximal operators** (`PaperLib.MeasureTheory.eDyadicMaximalTrunc`,
   `PaperLib.MeasureTheory.eDyadicMaximal`) with respect to an arbitrary measure $\mu$ on
   `Fin d → ℝ`, with weak-type $(1, 1)$ constant $1$
   (`PaperLib.MeasureTheory.mul_measure_lt_eDyadicMaximalTrunc_le`) and universal Doob $L^p(\mu)$
   inequality (`PaperLib.MeasureTheory.lintegral_rpow_eDyadicMaximal_le`) for all $1 < p < \infty$.
2. **Finite-tree dyadic Carleson embedding** (`PaperLib.MeasureTheory.sum_dyadicCarleson_rpow_le`)
   proved via the layer-cake formula on a finite discrete measure space, together with the
   Fujii–Wilson $A_\infty$ Carleson packing bound
   (`PaperLib.MeasureTheory.sum_eWeightMeasure_le_mul_eRealFujiiWilsonChar`) for Lebesgue-sparse
   families of dyadic subcubes.

## Main declarations

* `PaperLib.MeasureTheory.eDyadicMaximalTrunc`, `PaperLib.MeasureTheory.eDyadicMaximal`,
  `PaperLib.MeasureTheory.eDyadicMaximalTrunc_def`, `PaperLib.MeasureTheory.eDyadicMaximal_def`,
  `PaperLib.MeasureTheory.eDyadicMaximal_zero`.
* `PaperLib.MeasureTheory.setLAverage_le_eDyadicMaximalTrunc`,
  `PaperLib.MeasureTheory.setLAverage_le_eDyadicMaximal`,
  `PaperLib.MeasureTheory.measurable_eDyadicMaximalTrunc`,
  `PaperLib.MeasureTheory.measurable_eDyadicMaximal`,
  `PaperLib.MeasureTheory.mul_measure_lt_eDyadicMaximalTrunc_le`,
  `PaperLib.MeasureTheory.lintegral_rpow_eDyadicMaximal_le`.
* `PaperLib.MeasureTheory.sum_dyadicCarleson_rpow_le`,
  `PaperLib.MeasureTheory.sum_eWeightMeasure_le_mul_eRealFujiiWilsonChar`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Universal Dyadic Maximal Operator and Doob $L^p(\mu)$ Inequality -/

section UniversalDyadicMaximal

variable {d : ℕ}

/-- Truncated dyadic maximal operator up to level $N \in \mathbb{Z}$ with respect to an arbitrary
measure $\mu$ on $\mathbb{R}^d$. -/
noncomputable def eDyadicMaximalTrunc (μ : Measure (Fin d → ℝ)) (N : ℤ)
    (u : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (_ : k ≤ N), ⨍⁻ y in TauCeti.dyadicCube k (TauCeti.dyadicIndex k x), u y ∂μ

/-- Definitional formula for `eDyadicMaximalTrunc`. -/
theorem eDyadicMaximalTrunc_def (μ : Measure (Fin d → ℝ)) (N : ℤ)
    (u : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    eDyadicMaximalTrunc μ N u x =
      ⨆ (k : ℤ) (_ : k ≤ N), ⨍⁻ y in TauCeti.dyadicCube k (TauCeti.dyadicIndex k x), u y ∂μ := by
  unfold eDyadicMaximalTrunc; rfl

/-- Full dyadic maximal operator over all dyadic scales $k \in \mathbb{Z}$ with respect to an
arbitrary measure $\mu$ on $\mathbb{R}^d$. -/
noncomputable def eDyadicMaximal (μ : Measure (Fin d → ℝ))
    (u : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ k : ℤ, ⨍⁻ y in TauCeti.dyadicCube k (TauCeti.dyadicIndex k x), u y ∂μ

/-- Definitional formula for `eDyadicMaximal`. -/
theorem eDyadicMaximal_def (μ : Measure (Fin d → ℝ))
    (u : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    eDyadicMaximal μ u x =
      ⨆ k : ℤ, ⨍⁻ y in TauCeti.dyadicCube k (TauCeti.dyadicIndex k x), u y ∂μ := by
  unfold eDyadicMaximal; rfl

/-- The dyadic maximal function of the zero function vanishes identically. -/
@[simp]
theorem eDyadicMaximal_zero (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) :
    eDyadicMaximal μ 0 x = 0 := by
  simp [eDyadicMaximal_def]

/-- If $x \in Q(k, m)$ with $k \le N$, then the $\mu$-average of $u$ on $Q(k, m)$ is bounded by
`eDyadicMaximalTrunc μ N u x`. -/
theorem setLAverage_le_eDyadicMaximalTrunc (μ : Measure (Fin d → ℝ)) {N k : ℤ} (hk : k ≤ N)
    {m : Fin d → ℤ} (u : (Fin d → ℝ) → ℝ≥0∞) {x : Fin d → ℝ}
    (hx : x ∈ TauCeti.dyadicCube k m) :
    ⨍⁻ y in TauCeti.dyadicCube k m, u y ∂μ ≤ eDyadicMaximalTrunc μ N u x := by
  rw [← TauCeti.mem_dyadicCube.mp hx, eDyadicMaximalTrunc_def]
  exact le_iSup₂_of_le k hk le_rfl

/-- If $x \in Q(k, m)$, then the $\mu$-average of $u$ on $Q(k, m)$ is bounded by
`eDyadicMaximal μ u x`. -/
theorem setLAverage_le_eDyadicMaximal (μ : Measure (Fin d → ℝ)) {k : ℤ} {m : Fin d → ℤ}
    (u : (Fin d → ℝ) → ℝ≥0∞) {x : Fin d → ℝ} (hx : x ∈ TauCeti.dyadicCube k m) :
    ⨍⁻ y in TauCeti.dyadicCube k m, u y ∂μ ≤ eDyadicMaximal μ u x := by
  rw [← TauCeti.mem_dyadicCube.mp hx, eDyadicMaximal_def]
  exact le_iSup (fun j : ℤ ↦ ⨍⁻ y in TauCeti.dyadicCube j (TauCeti.dyadicIndex j x), u y ∂μ) k

private lemma eDyadicMaximalTrunc_mono_level (μ : Measure (Fin d → ℝ))
    (u : (Fin d → ℝ) → ℝ≥0∞) {N₁ N₂ : ℤ} (hN : N₁ ≤ N₂) (x : Fin d → ℝ) :
    eDyadicMaximalTrunc μ N₁ u x ≤ eDyadicMaximalTrunc μ N₂ u x := by
  rw [eDyadicMaximalTrunc_def, eDyadicMaximalTrunc_def]
  exact iSup₂_le fun k hk ↦ le_iSup₂_of_le k (hk.trans hN) le_rfl

private lemma eDyadicMaximalTrunc_le_eDyadicMaximal (μ : Measure (Fin d → ℝ)) (N : ℤ)
    (u : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    eDyadicMaximalTrunc μ N u x ≤ eDyadicMaximal μ u x := by
  rw [eDyadicMaximalTrunc_def, eDyadicMaximal_def]
  exact iSup₂_le fun k _ ↦ le_iSup
    (fun j : ℤ ↦ ⨍⁻ y in TauCeti.dyadicCube j (TauCeti.dyadicIndex j x), u y ∂μ) k

private lemma iSup_nat_eDyadicMaximalTrunc (μ : Measure (Fin d → ℝ))
    (u : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    (⨆ n : ℕ, eDyadicMaximalTrunc μ (n : ℤ) u x) = eDyadicMaximal μ u x := by
  refine le_antisymm (iSup_le fun n ↦ eDyadicMaximalTrunc_le_eDyadicMaximal μ n u x) ?_
  rw [eDyadicMaximal_def]
  exact iSup_le fun k ↦ le_iSup_of_le k.toNat
    (by rw [eDyadicMaximalTrunc_def]; exact le_iSup₂_of_le k (by omega) le_rfl)

private lemma measurable_dyadicAverage (μ : Measure (Fin d → ℝ)) (k : ℤ)
    (u : (Fin d → ℝ) → ℝ≥0∞) :
    Measurable fun x ↦ ⨍⁻ y in TauCeti.dyadicCube k (TauCeti.dyadicIndex k x), u y ∂μ := by
  have heq : (fun x ↦ ⨍⁻ y in TauCeti.dyadicCube k (TauCeti.dyadicIndex k x), u y ∂μ) =
      fun x ↦ ∑' m : Fin d → ℤ,
        (TauCeti.dyadicCube k m).indicator
          (fun _ ↦ ⨍⁻ y in TauCeti.dyadicCube k m, u y ∂μ) x := by
    ext x
    symm
    refine (tsum_eq_single (TauCeti.dyadicIndex k x) fun m hm ↦
      Set.indicator_of_notMem (fun hx ↦ hm (TauCeti.mem_dyadicCube.mp hx).symm) _).trans ?_
    exact Set.indicator_of_mem (TauCeti.mem_dyadicCube_dyadicIndex k x) _
  rw [heq]
  simp_rw [tsum_eq_iSup_sum]
  exact Measurable.iSup fun s ↦ s.measurable_sum fun m _ ↦
    measurable_const.indicator (TauCeti.measurableSet_dyadicCube k m)

/-- Borel measurability of `eDyadicMaximalTrunc`. -/
@[fun_prop]
theorem measurable_eDyadicMaximalTrunc (μ : Measure (Fin d → ℝ)) (N : ℤ)
    (u : (Fin d → ℝ) → ℝ≥0∞) :
    Measurable (eDyadicMaximalTrunc μ N u) := by
  rw [show eDyadicMaximalTrunc μ N u = _ from funext (eDyadicMaximalTrunc_def μ N u)]
  exact Measurable.iSup fun k ↦ Measurable.iSup fun _ ↦ measurable_dyadicAverage μ k u

/-- Borel measurability of `eDyadicMaximal`. -/
@[fun_prop]
theorem measurable_eDyadicMaximal (μ : Measure (Fin d → ℝ)) (u : (Fin d → ℝ) → ℝ≥0∞) :
    Measurable (eDyadicMaximal μ u) := by
  rw [show eDyadicMaximal μ u = _ from funext (eDyadicMaximal_def μ u)]
  exact Measurable.iSup fun k ↦ measurable_dyadicAverage μ k u

/-- Universal weak-type $(1, 1)$ bound with constant $1$ for `eDyadicMaximalTrunc` with respect to
any measure $\mu$ on $\mathbb{R}^d$. -/
theorem mul_measure_lt_eDyadicMaximalTrunc_le (μ : Measure (Fin d → ℝ)) (N : ℤ)
    (u : (Fin d → ℝ) → ℝ≥0∞) (t : ℝ≥0∞) :
    t * μ {x | t < eDyadicMaximalTrunc μ N u x} ≤
      ∫⁻ x in {x | t < eDyadicMaximalTrunc μ N u x}, u x ∂μ := by
  set E : Set (Fin d → ℝ) := {x | t < eDyadicMaximalTrunc μ N u x}
  set T : Set (ℤ × (Fin d → ℤ)) :=
    {q | q.1 ≤ N ∧ t < ⨍⁻ y in TauCeti.dyadicCube q.1 q.2, u y ∂μ}
  obtain ⟨T', hT'sub, hT'disj, hT'cov⟩ :=
    TauCeti.exists_subset_pairwiseDisjoint_forall_dyadicCube_subset (T := T) (N := N)
      (fun _ hq ↦ hq.1)
  have hE_eq : E = ⋃ q ∈ T', TauCeti.dyadicCube q.1 q.2 := by
    ext x
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      rw [eDyadicMaximalTrunc_def, lt_iSup_iff] at hx
      obtain ⟨k, hk⟩ := hx
      rw [lt_iSup_iff] at hk
      obtain ⟨hkN, hlt⟩ := hk
      have hmemT : (k, TauCeti.dyadicIndex k x) ∈ T := ⟨hkN, hlt⟩
      obtain ⟨q, hqT', hsub⟩ := hT'cov _ hmemT
      exact ⟨q, hqT', hsub (TauCeti.mem_dyadicCube_dyadicIndex k x)⟩
    · rintro ⟨q, hqT', hxq⟩
      obtain ⟨hqN, hlt⟩ := hT'sub hqT'
      exact hlt.trans_le (setLAverage_le_eDyadicMaximalTrunc μ hqN u hxq)
  have hT'_count : T'.Countable := Set.to_countable T'
  rw [hE_eq, MeasureTheory.measure_biUnion hT'_count hT'disj
      (fun q _ ↦ TauCeti.measurableSet_dyadicCube q.1 q.2),
    ← ENNReal.tsum_mul_left,
    MeasureTheory.lintegral_biUnion hT'_count
      (fun q _ ↦ TauCeti.measurableSet_dyadicCube q.1 q.2) hT'disj]
  refine tsum_le_tsum fun q ↦ ?_
  obtain ⟨-, hlt⟩ := hT'sub q.2
  rw [setLAverage_eq] at hlt
  exact ENNReal.mul_le_of_le_div hlt.le

/-- Universal Doob $L^p(\mu)$ maximal inequality ($1 < p < \infty$) for `eDyadicMaximal` with
respect to an arbitrary measure $\mu$ on $\mathbb{R}^d$. -/
theorem lintegral_rpow_eDyadicMaximal_le (μ : Measure (Fin d → ℝ))
    {u : (Fin d → ℝ) → ℝ≥0∞} (hu : AEMeasurable u μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, eDyadicMaximal μ u x ^ p ∂μ ≤
      ENNReal.ofReal (p * 2 ^ p / (p - 1)) * ∫⁻ x, u x ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have htrunc : ∀ N : ℤ,
      ∫⁻ x, eDyadicMaximalTrunc μ N u x ^ p ∂μ ≤
        ENNReal.ofReal (p * 2 ^ p / (p - 1)) * ∫⁻ x, u x ^ p ∂μ := by
    intro N
    have hweak : ∀ t : ℝ, 0 < t →
        ENNReal.ofReal t * μ {x | ENNReal.ofReal t < eDyadicMaximalTrunc μ N u x} ≤
          2 * ∫⁻ x in {x | ENNReal.ofReal (2⁻¹ * t) < u x}, u x ∂μ := by
      intro t ht
      set S : Set (Fin d → ℝ) := {x | ENNReal.ofReal (2⁻¹ * t) < u x}
      set u₁ : (Fin d → ℝ) → ℝ≥0∞ := S.indicator u
      have hsplit : ∀ y, u y ≤ u₁ y + ENNReal.ofReal (2⁻¹ * t) := fun y ↦ by
        by_cases hy : y ∈ S
        · simp only [u₁, Set.indicator_of_mem hy]; exact le_self_add
        · simp only [u₁, Set.indicator_of_notMem hy, zero_add]
          exact le_of_not_gt hy
      have hsub : {x | ENNReal.ofReal t < eDyadicMaximalTrunc μ N u x} ⊆
          {x | ENNReal.ofReal (2⁻¹ * t) < eDyadicMaximalTrunc μ N u₁ x} := by
        intro x hx
        simp only [Set.mem_ofPred_eq, eDyadicMaximalTrunc_def, lt_iSup_iff] at hx ⊢
        obtain ⟨k, hkN, hkt⟩ := hx
        refine ⟨k, hkN, ?_⟩
        set Q := TauCeti.dyadicCube k (TauCeti.dyadicIndex k x)
        have havg : ⨍⁻ y in Q, u y ∂μ ≤
            ⨍⁻ y in Q, u₁ y ∂μ + ENNReal.ofReal (2⁻¹ * t) := by
          have h1 : ⨍⁻ y in Q, u y ∂μ ≤ ⨍⁻ y in Q, (u₁ y + ENNReal.ofReal (2⁻¹ * t)) ∂μ := by
            rw [setLAverage_eq, setLAverage_eq]
            exact ENNReal.div_le_div_right (lintegral_mono hsplit) _
          refine h1.trans ?_
          rw [setLAverage_eq, setLAverage_eq, lintegral_add_right _ measurable_const,
            ENNReal.add_div]
          gcongr
          rw [setLIntegral_const]
          exact ENNReal.div_le_of_le_mul le_rfl
        have hlt_sum : ENNReal.ofReal t < ⨍⁻ y in Q, u₁ y ∂μ + ENNReal.ofReal (2⁻¹ * t) :=
          hkt.trans_le havg
        have ht_split : ENNReal.ofReal t =
            ENNReal.ofReal (2⁻¹ * t) + ENNReal.ofReal (2⁻¹ * t) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
        rw [ht_split] at hlt_sum
        by_contra hle
        push Not at hle
        exact not_lt_of_ge (add_le_add_left hle _) hlt_sum
      have hwk := mul_measure_lt_eDyadicMaximalTrunc_le μ N u₁ (ENNReal.ofReal (2⁻¹ * t))
      have hmu_le : ENNReal.ofReal (2⁻¹ * t) *
            μ {x | ENNReal.ofReal t < eDyadicMaximalTrunc μ N u x} ≤
          ∫⁻ x in S, u x ∂μ := by
        calc ENNReal.ofReal (2⁻¹ * t) *
              μ {x | ENNReal.ofReal t < eDyadicMaximalTrunc μ N u x}
            ≤ ENNReal.ofReal (2⁻¹ * t) *
                μ {x | ENNReal.ofReal (2⁻¹ * t) < eDyadicMaximalTrunc μ N u₁ x} :=
              mul_le_mul_right (measure_mono hsub) _
          _ ≤ ∫⁻ x in {x | ENNReal.ofReal (2⁻¹ * t) < eDyadicMaximalTrunc μ N u₁ x},
                u₁ x ∂μ := hwk
          _ ≤ ∫⁻ x, u₁ x ∂μ := setLIntegral_le_lintegral _ _
          _ = ∫⁻ x in S, u x ∂μ :=
              lintegral_indicator₀ (nullMeasurableSet_lt aemeasurable_const hu) u
      have h2t : ENNReal.ofReal t = 2 * ENNReal.ofReal (2⁻¹ * t) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
        congr 1; ring
      calc ENNReal.ofReal t * μ {x | ENNReal.ofReal t < eDyadicMaximalTrunc μ N u x}
          = 2 * (ENNReal.ofReal (2⁻¹ * t) *
              μ {x | ENNReal.ofReal t < eDyadicMaximalTrunc μ N u x}) := by rw [h2t, mul_assoc]
        _ ≤ 2 * ∫⁻ x in S, u x ∂μ := mul_le_mul_right hmu_le 2
    have hinterp := TauCeti.lintegral_rpow_le_of_mul_meas_ofReal_lt_le hu
      (measurable_eDyadicMaximalTrunc μ N u).aemeasurable hp (by norm_num : (0 : ℝ) < 2⁻¹) hweak
    have hconst : ENNReal.ofReal (p * (2⁻¹ : ℝ) ^ (1 - p) / (p - 1)) * 2 =
        ENNReal.ofReal (p * 2 ^ p / (p - 1)) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub]
      have h2p : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
        conv_rhs => rw [← sub_add_cancel p 1]
        rw [Real.rpow_add two_pos, Real.rpow_one]
      calc p * 2 ^ (p - 1) / (p - 1) * 2 = p * (2 ^ (p - 1) * 2) / (p - 1) := by ring
        _ = p * 2 ^ p / (p - 1) := by rw [h2p]
    rwa [hconst] at hinterp
  have hmono : Monotone fun n : ℕ ↦ fun x ↦ eDyadicMaximalTrunc μ (n : ℤ) u x ^ p :=
    fun _ _ hmn x ↦
      ENNReal.rpow_le_rpow (eDyadicMaximalTrunc_mono_level μ u (Int.ofNat_le.mpr hmn) x) hp0.le
  have hmeas : ∀ n : ℕ, Measurable fun x ↦ eDyadicMaximalTrunc μ (n : ℤ) u x ^ p :=
    fun n ↦ (measurable_eDyadicMaximalTrunc μ (n : ℤ) u).pow_const p
  have hsup : (fun x ↦ eDyadicMaximal μ u x ^ p) =
      fun x ↦ ⨆ n : ℕ, eDyadicMaximalTrunc μ (n : ℤ) u x ^ p := by
    ext x
    rw [← iSup_nat_eDyadicMaximalTrunc μ u x, ENNReal.iSup_rpow_of_nonneg hp0.le]
  rw [hsup, lintegral_iSup hmeas hmono]
  exact iSup_le fun n ↦ htrunc (n : ℤ)

end UniversalDyadicMaximal

/-! ### 2. Finite-Tree Dyadic Carleson Embedding and Fujii–Wilson Packing -/

section CarlesonEmbedding

variable {d : ℕ}

private lemma sum_biUnion_le_ennreal {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ≥0∞) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha, ← Finset.union_sdiff_self_eq_union,
      Finset.sum_union disjoint_sdiff_self_right]
    exact add_le_add le_rfl ((Finset.sum_le_sum_of_subset Finset.sdiff_subset).trans ih)

private lemma exists_maximal_in_finset [NeZero d] {U : Finset (ℤ × (Fin d → ℤ))}
    {q : ℤ × (Fin d → ℤ)} (hq : q ∈ U) :
    ∃ r ∈ U, TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube r.1 r.2 ∧
      ∀ r' ∈ U, TauCeti.dyadicCube r.1 r.2 ⊆ TauCeti.dyadicCube r'.1 r'.2 → r' = r := by
  classical
  let S := U.filter fun r ↦ TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube r.1 r.2
  have hSne : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, Subset.rfl⟩⟩
  obtain ⟨r, hrS, hmax⟩ := S.exists_maximalFor Prod.fst hSne
  obtain ⟨hrU, hqr⟩ := Finset.mem_filter.mp hrS
  refine ⟨r, hrU, hqr, fun r' hr'U hrr' ↦ ?_⟩
  have hr'S : r' ∈ S := Finset.mem_filter.mpr ⟨hr'U, hqr.trans hrr'⟩
  have hle1 : r.1 ≤ r'.1 := by
    have hvol := measure_mono (μ := volume) hrr'
    rw [TauCeti.volume_dyadicCube, TauCeti.volume_dyadicCube, Fintype.card_fin] at hvol
    by_contra hlt
    exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol)
      (pow_lt_pow_left₀ (zpow_lt_zpow_right₀ one_lt_two (by omega)) (by positivity) (NeZero.ne d))
  have hle2 : r'.1 ≤ r.1 := hmax hr'S hle1
  have hk : r.1 = r'.1 := le_antisymm hle1 hle2
  obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty r.1 r.2
  have hx' : x ∈ TauCeti.dyadicCube r.1 r'.2 := hk ▸ hrr' hx
  have hm : r.2 = r'.2 := by
    by_contra hne
    exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne) hx hx'
  exact Prod.ext hk.symm hm.symm

/-- **Finite-tree Dyadic Carleson Embedding Theorem**: if $\mathcal{S}$ is a finite collection of
dyadic cubes in $\mathbb{R}^d$ and $\alpha : \mathbb{Z} \times (\mathrm{Fin}\,d \to \mathbb{Z})
\to \mathbb{R}_{\ge 0\infty}$ satisfies the Carleson packing condition
$\sum_{s \in F} \alpha(s) \le \Lambda \, \mu(Q(r))$ for every $r \in \mathcal{S}$ and every
subfamily $F \subseteq \mathcal{S}$ of subcubes of $Q(r)$, then for every $1 < p < \infty$ and
every $\mu$-a.e. measurable $u : \mathbb{R}^d \to \mathbb{R}_{\ge 0\infty}$,
$$\sum_{s \in \mathcal{S}} \alpha(s) \left(\fint_{Q(s)} u \, d\mu\right)^p
  \le \Lambda \, \frac{p \cdot 2^p}{p - 1} \int_{\mathbb{R}^d} u(x)^p \, d\mu(x).$$ -/
theorem sum_dyadicCarleson_rpow_le (μ : Measure (Fin d → ℝ))
    (𝒮 : Finset (ℤ × (Fin d → ℤ))) {α : (ℤ × (Fin d → ℤ)) → ℝ≥0∞} {Λ : ℝ≥0∞}
    (hpack : ∀ r ∈ 𝒮, ∀ F ⊆ 𝒮,
      (∀ s ∈ F, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube r.1 r.2) →
      ∑ s ∈ F, α s ≤ Λ * μ (TauCeti.dyadicCube r.1 r.2))
    {u : (Fin d → ℝ) → ℝ≥0∞} (hu : AEMeasurable u μ) {p : ℝ} (hp : 1 < p) :
    ∑ s ∈ 𝒮, α s * (⨍⁻ x in TauCeti.dyadicCube s.1 s.2, u x ∂μ) ^ p ≤
      Λ * ENNReal.ofReal (p * 2 ^ p / (p - 1)) * ∫⁻ x, u x ^ p ∂μ := by
  by_cases hd : d = 0
  · subst hd
    have hcube_univ : ∀ k (m : Fin 0 → ℤ), TauCeti.dyadicCube k m = Set.univ := fun k m ↦
      Set.eq_univ_iff_forall.mpr fun x ↦
        Subsingleton.elim m (TauCeti.dyadicIndex k x) ▸ TauCeti.mem_dyadicCube_dyadicIndex k x
    rcases 𝒮.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
    · simp
    set c : ℝ≥0∞ := ⨍⁻ y in (Set.univ : Set (Fin 0 → ℝ)), u y ∂μ
    have hmax_eq : ∀ x : Fin 0 → ℝ, eDyadicMaximal μ u x = c := fun x ↦ by
      rw [eDyadicMaximal_def]
      simp_rw [hcube_univ]
      exact ciSup_const
    have hpack_univ : ∑ s ∈ 𝒮, α s ≤ Λ * μ Set.univ := by
      simpa [hcube_univ] using hpack r hr 𝒮 Subset.rfl fun _ _ ↦ by simp
    calc ∑ s ∈ 𝒮, α s * (⨍⁻ x in TauCeti.dyadicCube s.1 s.2, u x ∂μ) ^ p
        = (∑ s ∈ 𝒮, α s) * c ^ p := by
          simp_rw [hcube_univ]
          rw [← Finset.sum_mul]
      _ ≤ (Λ * μ Set.univ) * c ^ p := mul_le_mul_left hpack_univ _
      _ = Λ * (c ^ p * μ Set.univ) := by rw [mul_assoc, mul_comm (μ Set.univ)]
      _ = Λ * ∫⁻ x, eDyadicMaximal μ u x ^ p ∂μ := by
          simp_rw [hmax_eq]
          rw [lintegral_const]
      _ ≤ Λ * (ENNReal.ofReal (p * 2 ^ p / (p - 1)) * ∫⁻ x, u x ^ p ∂μ) :=
          mul_le_mul_right (lintegral_rpow_eDyadicMaximal_le μ hu hp) Λ
      _ = Λ * ENNReal.ofReal (p * 2 ^ p / (p - 1)) * ∫⁻ x, u x ^ p ∂μ := (mul_assoc _ _ _).symm
  have : NeZero d := ⟨hd⟩
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  let Ω := { s // s ∈ 𝒮 }
  let instMeas : MeasurableSpace Ω := ⊤
  have hdisc : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let ν : Measure Ω := Measure.sum fun s : Ω ↦ α s.1 • Measure.dirac s
  let U : Ω → ℝ≥0∞ := fun s ↦ ⨍⁻ x in TauCeti.dyadicCube s.1.1 s.1.2, u x ∂μ
  have hlin_lhs : ∫⁻ s, U s ^ p ∂ν =
      ∑ s ∈ 𝒮, α s * (⨍⁻ x in TauCeti.dyadicCube s.1 s.2, u x ∂μ) ^ p := by
    rw [lintegral_sum_measure, tsum_fintype]
    simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    exact Finset.sum_attach 𝒮 fun s ↦ α s * (⨍⁻ x in TauCeti.dyadicCube s.1 s.2, u x ∂μ) ^ p
  have hmeas_lt : ∀ t : ℝ, 0 < t →
      ν {s : Ω | ENNReal.ofReal t < U s} ≤
        Λ * μ {x | ENNReal.ofReal t < eDyadicMaximal μ u x} := by
    intro t _
    let Ut := 𝒮.filter fun s ↦ ENNReal.ofReal t < ⨍⁻ x in TauCeti.dyadicCube s.1 s.2, u x ∂μ
    let Mt := Ut.filter fun r ↦
      ∀ r' ∈ Ut, TauCeti.dyadicCube r.1 r.2 ⊆ TauCeti.dyadicCube r'.1 r'.2 → r' = r
    have hν_eq : ν {s : Ω | ENNReal.ofReal t < U s} = ∑ s ∈ Ut, α s := by
      rw [Measure.sum_apply _ MeasurableSet.of_discrete, tsum_fintype]
      simp_rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
      rw [Finset.sum_filter, ← Finset.sum_attach 𝒮]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : ENNReal.ofReal t < U s
      · simp [hs, U]
      · simp [hs, U]
    have hcov : Ut ⊆ Mt.biUnion fun r ↦
        𝒮.filter (fun s ↦ TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube r.1 r.2) := by
      intro s hsUt
      obtain ⟨r, hrUt, hsr, hrmax⟩ := exists_maximal_in_finset hsUt
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hrUt, hrmax⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hsUt).1, hsr⟩⟩
    have hdisj : (Mt : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint
        (fun r ↦ TauCeti.dyadicCube r.1 r.2) := by
      intro r₁ hr₁ r₂ hr₂ hne
      obtain ⟨hr₁Ut, hmax₁⟩ := Finset.mem_filter.mp hr₁
      obtain ⟨hr₂Ut, hmax₂⟩ := Finset.mem_filter.mp hr₂
      by_cases hle : r₁.1 ≤ r₂.1
      · exact (TauCeti.dyadicCube_subset_or_disjoint hle r₁.2 r₂.2).resolve_left fun hsub ↦
          hne (hmax₁ r₂ hr₂Ut hsub).symm
      · exact ((TauCeti.dyadicCube_subset_or_disjoint (by omega) r₂.2 r₁.2).resolve_left
          fun hsub ↦ hne (hmax₂ r₁ hr₁Ut hsub)).symm
    have hsub_sup : (⋃ r ∈ Mt, TauCeti.dyadicCube r.1 r.2) ⊆
        {x | ENNReal.ofReal t < eDyadicMaximal μ u x} := by
      intro x hx
      obtain ⟨r, hrMt, hxr⟩ := Set.mem_iUnion₂.mp hx
      have hrUt := (Finset.mem_filter.mp hrMt).1
      have ht_lt := (Finset.mem_filter.mp hrUt).2
      exact ht_lt.trans_le (setLAverage_le_eDyadicMaximal μ u hxr)
    rw [hν_eq]
    calc ∑ s ∈ Ut, α s
        ≤ ∑ s ∈ Mt.biUnion (fun r ↦
            𝒮.filter (fun s ↦ TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube r.1 r.2)), α s :=
          Finset.sum_le_sum_of_subset hcov
      _ ≤ ∑ r ∈ Mt, ∑ s ∈ 𝒮.filter
            (fun s ↦ TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube r.1 r.2), α s :=
          sum_biUnion_le_ennreal _ _ _
      _ ≤ ∑ r ∈ Mt, Λ * μ (TauCeti.dyadicCube r.1 r.2) :=
          Finset.sum_le_sum fun r hr ↦ hpack r
            (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1 _
            (Finset.filter_subset _ _) fun _ hs ↦ (Finset.mem_filter.mp hs).2
      _ = Λ * ∑ r ∈ Mt, μ (TauCeti.dyadicCube r.1 r.2) := (Finset.mul_sum _ _ _).symm
      _ = Λ * μ (⋃ r ∈ Mt, TauCeti.dyadicCube r.1 r.2) := by
          rw [measure_biUnion_finset hdisj fun r _ ↦ TauCeti.measurableSet_dyadicCube r.1 r.2]
      _ ≤ Λ * μ {x | ENNReal.ofReal t < eDyadicMaximal μ u x} :=
          mul_le_mul_right (measure_mono hsub_sup) Λ
  rw [← hlin_lhs,
    TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν
      Measurable.of_discrete.aemeasurable hp0]
  calc ENNReal.ofReal p *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ν {s : Ω | ENNReal.ofReal t < U s} * ENNReal.ofReal (t ^ (p - 1))
      ≤ ENNReal.ofReal p *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            Λ * (μ {x | ENNReal.ofReal t < eDyadicMaximal μ u x} *
              ENNReal.ofReal (t ^ (p - 1))) := by
        refine mul_le_mul_right (lintegral_mono_ae
          ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)) _
        rw [← mul_assoc]
        exact mul_le_mul_left (hmeas_lt t ht) _
    _ = Λ * (ENNReal.ofReal p *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            μ {x | ENNReal.ofReal t < eDyadicMaximal μ u x} * ENNReal.ofReal (t ^ (p - 1))) := by
        have hmeas_rhs : AEMeasurable
            (fun t : ℝ ↦ μ {x | ENNReal.ofReal t < eDyadicMaximal μ u x} *
              ENNReal.ofReal (t ^ (p - 1))) (volume.restrict (Set.Ioi 0)) := by
          have hanti : Antitone fun t : ℝ ↦ μ {x | ENNReal.ofReal t < eDyadicMaximal μ u x} :=
            fun _ _ hab ↦ measure_mono fun _ hx ↦ (ENNReal.ofReal_le_ofReal hab).trans_lt hx
          exact (hanti.measurable.mul
            ((measurable_id.pow_const (p - 1)).ennreal_ofReal)).aemeasurable
        rw [lintegral_const_mul'' Λ hmeas_rhs, mul_left_comm]
    _ = Λ * ∫⁻ x, eDyadicMaximal μ u x ^ p ∂μ := by
        rw [← TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ
          (measurable_eDyadicMaximal μ u).aemeasurable hp0]
    _ ≤ Λ * (ENNReal.ofReal (p * 2 ^ p / (p - 1)) * ∫⁻ x, u x ^ p ∂μ) :=
        mul_le_mul_right (lintegral_rpow_eDyadicMaximal_le μ hu hp) Λ
    _ = Λ * ENNReal.ofReal (p * 2 ^ p / (p - 1)) * ∫⁻ x, u x ^ p ∂μ := (mul_assoc _ _ _).symm

/-- **Fujii–Wilson Carleson packing bound**: if $\mathcal{S}$ is a finite $c$-Lebesgue-sparse
collection of dyadic subcubes of $Q_0$ (`volume Q(s) ≤ c * volume (E s)` with pairwise disjoint
measurable $E(s) \subseteq Q(s)$), then for every weight $\sigma$ on $Q_0$ relative to
`dyadicSubcubes Q₀`, every $r$ with $Q(r) \subseteq Q_0$, and every $F \subseteq \mathcal{S}$
consisting of subcubes of $Q(r)$,
$$\sum_{s \in F} \sigma_{\mathrm{e}}(Q(s))
  \le c \, [\sigma]_{A_\infty, \mathcal{D}(Q_0)} \, \sigma_{\mathrm{e}}(Q(r)).$$ -/
theorem sum_eWeightMeasure_le_mul_eRealFujiiWilsonChar {Q₀ : Set (Fin d → ℝ)}
    (𝒮 : Finset (ℤ × (Fin d → ℤ))) (h𝒮 : ∀ s ∈ 𝒮, TauCeti.dyadicCube s.1 s.2 ⊆ Q₀)
    {E : (ℤ × (Fin d → ℤ)) → Set (Fin d → ℝ)} {c : ℝ≥0∞}
    (hE_meas : ∀ s ∈ 𝒮, MeasurableSet (E s))
    (hE_sub : ∀ s ∈ 𝒮, E s ⊆ TauCeti.dyadicCube s.1 s.2)
    (hE_disj : (𝒮 : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint E)
    (hE_sparse : ∀ s ∈ 𝒮, volume (TauCeti.dyadicCube s.1 s.2) ≤ c * volume (E s))
    {σ : (Fin d → ℝ) → ℝ} (hσ : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ)
    {r : ℤ × (Fin d → ℤ)} (hr : TauCeti.dyadicCube r.1 r.2 ⊆ Q₀)
    (F : Finset (ℤ × (Fin d → ℤ))) (hF_sub : F ⊆ 𝒮)
    (hF_r : ∀ s ∈ F, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube r.1 r.2) :
    (∑ s ∈ F, eWeightMeasure volume σ (TauCeti.dyadicCube s.1 s.2)) ≤
      c * eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ *
        eWeightMeasure volume σ (TauCeti.dyadicCube r.1 r.2) := by
  set R := TauCeti.dyadicCube r.1 r.2
  have hR_mem : R ∈ dyadicSubcubes Q₀ := ⟨⟨r.1, r.2, rfl⟩, hr⟩
  have hσR_int : IntegrableOn σ R volume := hσ.integrableOn hR_mem hr
  have hσR_pos : ∀ᵐ x ∂volume.restrict R, 0 < σ x :=
    ae_restrict_of_ae_restrict_of_subset hr hσ.ae_pos
  have hσR_fin : eWeightMeasure volume σ R ≠ ⊤ := by
    rw [eWeightMeasure_eq_ofReal_weightMeasure hσR_int (hσR_pos.mono fun _ hx ↦ hx.le)]
    exact ENNReal.ofReal_ne_top
  have hσR_ne0 : eWeightMeasure volume σ R ≠ 0 := by
    have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (σ x)) (volume.restrict R) :=
      hσR_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    intro h0
    rw [eWeightMeasure_apply] at h0
    have : NeZero (volume.restrict R) :=
      ⟨by simpa [Measure.restrict_eq_zero] using (TauCeti.volume_dyadicCube_pos r.1 r.2).ne'⟩
    obtain ⟨_, hx0, hxpos⟩ := (((lintegral_eq_zero_iff' hmeas).mp h0).and hσR_pos).exists
    exact (ENNReal.ofReal_pos.mpr hxpos).ne' hx0
  have hterm : ∀ s ∈ F, eWeightMeasure volume σ (TauCeti.dyadicCube s.1 s.2) ≤
      c * ∫⁻ x in E s, eLocalMaximal volume (dyadicSubcubes Q₀) R
        (fun y ↦ ENNReal.ofReal (σ y)) x ∂volume := by
    intro s hsF
    have hs𝒮 := hF_sub hsF
    have hsR := hF_r s hsF
    set S := TauCeti.dyadicCube s.1 s.2
    have hS_mem : S ∈ dyadicSubcubes Q₀ := ⟨⟨s.1, s.2, rfl⟩, h𝒮 s hs𝒮⟩
    calc eWeightMeasure volume σ S
        = (⨍⁻ y in S, ENNReal.ofReal (σ y) ∂volume) * volume S := by
          rw [eWeightMeasure_apply, mul_comm,
            measure_mul_setLAverage _ (TauCeti.volume_dyadicCube_ne_top s.1 s.2)]
      _ ≤ (⨍⁻ y in S, ENNReal.ofReal (σ y) ∂volume) * (c * volume (E s)) :=
          mul_le_mul_right (hE_sparse s hs𝒮) _
      _ = c * ∫⁻ _ in E s, (⨍⁻ y in S, ENNReal.ofReal (σ y) ∂volume) ∂volume := by
          rw [setLIntegral_const]; ring
      _ ≤ c * ∫⁻ x in E s, eLocalMaximal volume (dyadicSubcubes Q₀) R
            (fun y ↦ ENNReal.ofReal (σ y)) x ∂volume := by
          refine mul_le_mul_right ?_ c
          exact setLIntegral_mono' (f := fun _ ↦ ⨍⁻ y in S, ENNReal.ofReal (σ y) ∂volume)
            (hE_meas s hs𝒮) fun x hx ↦
              setLAverage_le_eLocalMaximal _ hS_mem hsR (hE_sub s hs𝒮 hx)
  have hF_disj : (F : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint E :=
    hE_disj.subset fun _ hs ↦ hF_sub hs
  have hU_sub : (⋃ s ∈ F, E s) ⊆ R :=
    Set.iUnion₂_subset fun s hs ↦ (hE_sub s (hF_sub hs)).trans (hF_r s hs)
  have hfw : ∫⁻ x in R, eLocalMaximal volume (dyadicSubcubes Q₀) R
        (fun y ↦ ENNReal.ofReal (σ y)) x ∂volume ≤
      eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ * eWeightMeasure volume σ R := by
    have hle : eFujiiWilsonTerm volume (dyadicSubcubes Q₀) R (fun y ↦ ENNReal.ofReal (σ y)) ≤
        eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ :=
      le_iSup₂ (f := fun Q (_ : Q ∈ dyadicSubcubes Q₀) ↦
        eFujiiWilsonTerm volume (dyadicSubcubes Q₀) Q (fun y ↦ ENNReal.ofReal (σ y))) R hR_mem
    rw [eFujiiWilsonTerm_apply, ← eWeightMeasure_apply] at hle
    calc ∫⁻ x in R, eLocalMaximal volume (dyadicSubcubes Q₀) R
            (fun y ↦ ENNReal.ofReal (σ y)) x ∂volume
        = eWeightMeasure volume σ R *
            ((eWeightMeasure volume σ R)⁻¹ *
              ∫⁻ x in R, eLocalMaximal volume (dyadicSubcubes Q₀) R
                (fun y ↦ ENNReal.ofReal (σ y)) x ∂volume) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hσR_ne0 hσR_fin, one_mul]
      _ ≤ eWeightMeasure volume σ R * eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ :=
          mul_le_mul_right hle _
      _ = eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ * eWeightMeasure volume σ R :=
          mul_comm _ _
  calc ∑ s ∈ F, eWeightMeasure volume σ (TauCeti.dyadicCube s.1 s.2)
      ≤ ∑ s ∈ F, c * ∫⁻ x in E s, eLocalMaximal volume (dyadicSubcubes Q₀) R
          (fun y ↦ ENNReal.ofReal (σ y)) x ∂volume := Finset.sum_le_sum hterm
    _ = c * ∑ s ∈ F, ∫⁻ x in E s, eLocalMaximal volume (dyadicSubcubes Q₀) R
          (fun y ↦ ENNReal.ofReal (σ y)) x ∂volume := (Finset.mul_sum _ _ _).symm
    _ = c * ∫⁻ x in (⋃ s ∈ F, E s), eLocalMaximal volume (dyadicSubcubes Q₀) R
          (fun y ↦ ENNReal.ofReal (σ y)) x ∂volume := by
        rw [lintegral_biUnion_finset hF_disj fun s hs ↦ hE_meas s (hF_sub hs)]
    _ ≤ c * ∫⁻ x in R, eLocalMaximal volume (dyadicSubcubes Q₀) R
          (fun y ↦ ENNReal.ofReal (σ y)) x ∂volume :=
        mul_le_mul_right (lintegral_mono_set hU_sub) c
    _ ≤ c * (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ * eWeightMeasure volume σ R) :=
        mul_le_mul_right hfw c
    _ = c * eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ * eWeightMeasure volume σ R :=
        (mul_assoc _ _ _).symm

end CarlesonEmbedding

end PaperLib.MeasureTheory
