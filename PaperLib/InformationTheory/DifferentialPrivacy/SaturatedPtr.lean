module

public import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
public import PaperLib.Probability.Coupling.MaximalCoupling
public import Mathlib.Probability.Kernel.Defs
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Saturated Propose-Test-Release and Coupling Group Privacy

This module develops the optimal saturated Propose-Test-Release (PTR) mechanism on arbitrary
measurable spaces and the sharp geometric-sum group privacy inequality paired with Dobrushin
product couplings for multi-hypothesis testing under total-variation closeness:

1. **Stable regions and sub-distance scores**: `stableRegion` and $1$-Lipschitz sub-distance
   scores `IsSubDistance` over `AdjacentDatasets` (without `DecidableEq`), bridges to
   `HammingDistOne` and `hammingDist`, and nonempty finite and bounded-above supremum closure.
2. **Saturated PTR recurrence, optimality, and finite saturation**: `saturatedPtrProb`, forward and
   backward $(\varepsilon, \delta)$-DP slack bounds, pointwise maximality `le_saturatedPtrProb`,
   finite saturation at `saturatedPtrIndex`, and the threshold bound
   `saturatedPtrIndex_le_four_div_mul_log` ($4 \varepsilon^{-1} \log(\varepsilon / \delta)$).
3. **Saturated PTR mechanism**: `saturatedPtr` on `Option Y`, probability-measure and event
   evaluation APIs, and universal $(\varepsilon, \delta)$-differential privacy.
4. **Geometric-sum group privacy and multi-hypothesis coupling bound**: `dpGeomSum`, sharp
   $k$-step and `hammingDist`-step group privacy, and `avg_lintegral_measureReal_le_of_tvDist`.
5. **Positive and negative witnesses**: 3-sample Boolean majority-vote PTR witness, concrete
   saturation at $(\varepsilon, \delta) = (1, 1/16)$, and negative `¬ IsSubDistance` witnesses.

## Main declarations

- `InformationTheory.stableRegion`, `InformationTheory.IsSubDistance`,
  `InformationTheory.IsSubDistance.sup'_finset`, `InformationTheory.IsSubDistance.iSup_bddAbove`.
- `InformationTheory.saturatedPtrProb`, `InformationTheory.le_saturatedPtrProb`,
  `InformationTheory.saturatedPtrIndex`, `InformationTheory.saturatedPtrIndex_le_four_div_mul_log`.
- `InformationTheory.saturatedPtr`, `InformationTheory.isProbabilityMeasure_saturatedPtr`,
  `InformationTheory.isDifferentiallyPrivate_saturatedPtr`.
- `InformationTheory.dpGeomSum`, `InformationTheory.ApproxIndistinguishableReal.adjChain_geom`,
  `InformationTheory.IsDifferentiallyPrivate.isApproxIndistinguishable_of_adjChain_geom`,
  `InformationTheory.IsDifferentiallyPrivate.isApproxIndistinguishable_hammingDist_geom`,
  `InformationTheory.IsDifferentiallyPrivate.avg_lintegral_measureReal_le_of_tvDist`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace InformationTheory

/-! ### Stable regions and sub-distance scores -/

section SubDistance

variable {Z Y : Type*} {n : ℕ}

/-- Datasets where $S : (\mathrm{Fin}\,n \to Z) \to Y$ is constant across adjacent datasets. -/
@[expose] def stableRegion (S : (Fin n → Z) → Y) : Set (Fin n → Z) :=
  {z | ∀ z', AdjacentDatasets z z' → S z' = S z}

/-- Unfolding formula for `InformationTheory.stableRegion`. -/
lemma stableRegion_def (S : (Fin n → Z) → Y) :
    stableRegion S = {z | ∀ z', AdjacentDatasets z z' → S z' = S z} := rfl

/-- Membership characterization for `InformationTheory.stableRegion`. -/
@[simp, grind =] lemma mem_stableRegion_iff {S : (Fin n → Z) → Y} {z : Fin n → Z} :
    z ∈ stableRegion S ↔ ∀ z', AdjacentDatasets z z' → S z' = S z := Iff.rfl

/-- Characterization of `stableRegion` via `HammingDistOne` without `[DecidableEq Z]`. -/
lemma mem_stableRegion_iff_hammingDistOne {S : (Fin n → Z) → Y} {z : Fin n → Z} :
    z ∈ stableRegion S ↔ ∀ z', HammingDistOne z z' → S z' = S z := by
  refine ⟨fun hz z' hHam ↦ hz z' hHam.adjacentDatasets, fun hz z' hAdj ↦ ?_⟩
  rcases hAdj.eq_or_hammingDistOne with rfl | hHam
  · rfl
  · exact hz z' hHam

/-- Characterization of `stableRegion` via `hammingDist z z' ≤ 1` when $n > 0$. -/
lemma mem_stableRegion_iff_hammingDist_le_one [DecidableEq Z] [NeZero n]
    {S : (Fin n → Z) → Y} {z : Fin n → Z} :
    z ∈ stableRegion S ↔ ∀ z', hammingDist z z' ≤ 1 → S z' = S z := by
  simp only [mem_stableRegion_iff, adjacentDatasets_iff_hammingDist_le_one]

/-- A nonnegative score $\gamma : (\mathrm{Fin}\,n \to Z) \to \mathbb{R}$ supported in
`stableRegion S` and $1$-Lipschitz under `AdjacentDatasets`. -/
@[expose] def IsSubDistance (γ : (Fin n → Z) → ℝ) (S : (Fin n → Z) → Y) : Prop :=
  (∀ z, 0 ≤ γ z) ∧ (∀ z, 0 < γ z → z ∈ stableRegion S) ∧
    (∀ z w, AdjacentDatasets z w → |γ z - γ w| ≤ 1)

/-- Unfolding formula for `InformationTheory.IsSubDistance`. -/
lemma isSubDistance_def (γ : (Fin n → Z) → ℝ) (S : (Fin n → Z) → Y) :
    IsSubDistance γ S = ((∀ z, 0 ≤ γ z) ∧ (∀ z, 0 < γ z → z ∈ stableRegion S) ∧
      (∀ z w, AdjacentDatasets z w → |γ z - γ w| ≤ 1)) := rfl

/-- Characterization of `InformationTheory.IsSubDistance`. -/
@[simp, grind =] lemma isSubDistance_iff {γ : (Fin n → Z) → ℝ} {S : (Fin n → Z) → Y} :
    IsSubDistance γ S ↔ (∀ z, 0 ≤ γ z) ∧ (∀ z, 0 < γ z → z ∈ stableRegion S) ∧
      (∀ z w, AdjacentDatasets z w → |γ z - γ w| ≤ 1) := Iff.rfl

/-- Nonnegativity projection from `InformationTheory.IsSubDistance`. -/
lemma IsSubDistance.nonneg {γ : (Fin n → Z) → ℝ} {S : (Fin n → Z) → Y}
    (hγ : IsSubDistance γ S) (z : Fin n → Z) : 0 ≤ γ z := hγ.1 z

/-- Stable-region membership from strict positivity of a sub-distance score. -/
lemma IsSubDistance.mem_stableRegion {γ : (Fin n → Z) → ℝ} {S : (Fin n → Z) → Y}
    (hγ : IsSubDistance γ S) {z : Fin n → Z} (hz : 0 < γ z) : z ∈ stableRegion S := hγ.2.1 z hz

/-- Single-step $1$-Lipschitz projection from `InformationTheory.IsSubDistance`. -/
lemma IsSubDistance.abs_sub_le_one {γ : (Fin n → Z) → ℝ} {S : (Fin n → Z) → Y}
    (hγ : IsSubDistance γ S) {z w : Fin n → Z} (hAdj : AdjacentDatasets z w) :
    |γ z - γ w| ≤ 1 := hγ.2.2 z w hAdj

/-- Positivity of $\gamma(z)$ forces $S(z) = S(w)$ on any adjacent dataset $w$. -/
lemma IsSubDistance.eq_of_pos {γ : (Fin n → Z) → ℝ} {S : (Fin n → Z) → Y}
    (hγ : IsSubDistance γ S) {z w : Fin n → Z} (hAdj : AdjacentDatasets z w) (hz : 0 < γ z) :
    S z = S w := ((hγ.mem_stableRegion hz) w hAdj).symm

/-- Adjacent datasets with distinct query values force $\gamma(z) = 0$ and $\gamma(w) = 0$. -/
lemma IsSubDistance.eq_zero_of_ne {γ : (Fin n → Z) → ℝ} {S : (Fin n → Z) → Y}
    (hγ : IsSubDistance γ S) {z w : Fin n → Z} (hAdj : AdjacentDatasets z w) (hne : S z ≠ S w) :
    γ z = 0 ∧ γ w = 0 := by
  refine ⟨?_, ?_⟩ <;> by_contra hn
  · exact hne (hγ.eq_of_pos hAdj (lt_of_le_of_ne (hγ.nonneg z) (Ne.symm hn)))
  · exact hne.symm (hγ.eq_of_pos hAdj.symm (lt_of_le_of_ne (hγ.nonneg w) (Ne.symm hn)))

private lemma abs_sub_le_of_adjChain {γ : (Fin n → Z) → ℝ}
    (hLip : ∀ z w, AdjacentDatasets z w → |γ z - γ w| ≤ 1)
    {k : ℕ} {z w : Fin n → Z} (hChain : AdjChain AdjacentDatasets k z w) :
    |γ z - γ w| ≤ (k : ℝ) := by
  induction hChain with
  | zero x => simp
  | @succ k x₀ xₖ x' _ hAdj ih =>
    have h1 := abs_sub_le (γ x₀) (γ xₖ) (γ x'); have h2 := hLip xₖ x' hAdj
    push_cast; linarith

/-- Any sub-distance score is $1$-Lipschitz with respect to `hammingDist`. -/
lemma IsSubDistance.abs_sub_le_hammingDist [DecidableEq Z] {γ : (Fin n → Z) → ℝ}
    {S : (Fin n → Z) → Y} (hγ : IsSubDistance γ S) (z w : Fin n → Z) :
    |γ z - γ w| ≤ (hammingDist z w : ℝ) :=
  abs_sub_le_of_adjChain hγ.2.2 (adjChain_adjacentDatasets_hammingDist z w)

/-- Characterization of `IsSubDistance` via `hammingDist`-Lipschitz continuity. -/
lemma isSubDistance_iff_hammingDist [DecidableEq Z] {γ : (Fin n → Z) → ℝ} {S : (Fin n → Z) → Y} :
    IsSubDistance γ S ↔ (∀ z, 0 ≤ γ z) ∧ (∀ z, 0 < γ z → z ∈ stableRegion S) ∧
      (∀ z w, |γ z - γ w| ≤ (hammingDist z w : ℝ)) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun z w ↦ h.abs_sub_le_hammingDist z w⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  exact ⟨h1, h2, fun z w hAdj ↦ (h3 z w).trans (by
    exact_mod_cast hammingDist_le_one_of_adjacentDatasets hAdj)⟩

/-- The identically zero function is a sub-distance for every map $S$. -/
lemma isSubDistance_zero (S : (Fin n → Z) → Y) :
    IsSubDistance (fun _ : Fin n → Z ↦ (0 : ℝ)) S :=
  ⟨fun _ ↦ le_rfl, fun _ h ↦ False.elim (lt_irrefl 0 h), fun _ _ _ ↦ by norm_num⟩

/-- Nonempty finite pointwise suprema preserve `IsSubDistance`. -/
theorem IsSubDistance.sup'_finset {ι : Type*} {T : Finset ι} (hT : T.Nonempty)
    {γ : ι → (Fin n → Z) → ℝ} {S : (Fin n → Z) → Y} (h : ∀ t ∈ T, IsSubDistance (γ t) S) :
    IsSubDistance (fun z ↦ T.sup' hT fun t ↦ γ t z) S := by
  refine ⟨fun z ↦ ?_, fun z hz ↦ ?_, fun z w hAdj ↦ ?_⟩
  · obtain ⟨t₀, ht₀⟩ := hT
    exact ((h t₀ ht₀).nonneg z).trans (Finset.le_sup' (fun t ↦ γ t z) ht₀)
  · obtain ⟨t, ht, hpos⟩ := (Finset.lt_sup'_iff hT).mp hz
    exact (h t ht).mem_stableRegion hpos
  · have hle : ∀ a b, AdjacentDatasets a b →
        T.sup' hT (fun t ↦ γ t a) ≤ T.sup' hT (fun t ↦ γ t b) + 1 := fun a b hab ↦
      Finset.sup'_le hT _ fun t ht ↦ by
        linarith [(abs_le.mp ((h t ht).abs_sub_le_one hab)).2,
          Finset.le_sup' (fun t ↦ γ t b) ht]
    exact abs_le.mpr ⟨by linarith [hle w z hAdj.symm], by linarith [hle z w hAdj]⟩

/-- Arbitrary nonempty pointwise bounded-above suprema preserve `IsSubDistance`. -/
theorem IsSubDistance.iSup_bddAbove {ι : Type*} [Nonempty ι]
    {γ : ι → (Fin n → Z) → ℝ} {S : (Fin n → Z) → Y}
    (h : ∀ t, IsSubDistance (γ t) S) (hbdd : ∀ z, BddAbove (Set.range fun t ↦ γ t z)) :
    IsSubDistance (fun z ↦ ⨆ t, γ t z) S := by
  refine ⟨fun z ↦ ?_, fun z hz ↦ ?_, fun z w hAdj ↦ ?_⟩
  · obtain ⟨t₀⟩ := ‹Nonempty ι›
    exact ((h t₀).nonneg z).trans (le_ciSup (hbdd z) t₀)
  · obtain ⟨t, hpos⟩ := (lt_ciSup_iff (hbdd z)).mp hz
    exact (h t).mem_stableRegion hpos
  · have hle : ∀ a b, AdjacentDatasets a b → (⨆ t, γ t a) ≤ (⨆ t, γ t b) + 1 := fun a b hab ↦
      ciSup_le fun t ↦ by
        linarith [(abs_le.mp ((h t).abs_sub_le_one hab)).2, le_ciSup (hbdd b) t]
    exact abs_le.mpr ⟨by linarith [hle w z hAdj.symm], by linarith [hle z w hAdj]⟩

end SubDistance

/-! ### Saturated PTR recurrence, optimality, and finite saturation -/

section SaturatedPtrSchedule

/-- Optimal release probability $q_k(\varepsilon, \delta)$ of the saturated PTR mechanism. -/
@[expose] noncomputable def saturatedPtrProb (ε δ : ℝ) : ℕ → ℝ
  | 0 => δ
  | k + 1 => min 1 (min (Real.exp ε * saturatedPtrProb ε δ k + δ)
      (1 - Real.exp (-ε) * (1 - saturatedPtrProb ε δ k - δ)))

/-- Base evaluation of `InformationTheory.saturatedPtrProb` at $k = 0$. -/
@[simp, grind =] lemma saturatedPtrProb_zero (ε δ : ℝ) : saturatedPtrProb ε δ 0 = δ := rfl

/-- Step recurrence for `InformationTheory.saturatedPtrProb` at $k + 1$. -/
lemma saturatedPtrProb_succ (ε δ : ℝ) (k : ℕ) :
    saturatedPtrProb ε δ (k + 1) = min 1 (min (Real.exp ε * saturatedPtrProb ε δ k + δ)
      (1 - Real.exp (-ε) * (1 - saturatedPtrProb ε δ k - δ))) := rfl

/-- Nonnegativity of `saturatedPtrProb` for $\varepsilon, \delta \ge 0$. -/
lemma saturatedPtrProb_nonneg {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ∀ k : ℕ, 0 ≤ saturatedPtrProb ε δ k
  | 0 => hδ
  | k + 1 => by
    have ih := saturatedPtrProb_nonneg hε hδ k
    rw [saturatedPtrProb_succ]; refine le_min zero_le_one (le_min (by positivity) ?_)
    have hexp : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε)
    linarith [mul_le_mul_of_nonneg_left (show 1 - saturatedPtrProb ε δ k - δ ≤ 1 by linarith)
      (Real.exp_pos (-ε)).le]

/-- Upper bound `saturatedPtrProb ε δ k ≤ 1` whenever $\delta \le 1$. -/
lemma saturatedPtrProb_le_one {ε δ : ℝ} (hδ : δ ≤ 1) :
    ∀ k : ℕ, saturatedPtrProb ε δ k ≤ 1
  | 0 => hδ
  | _ + 1 => min_le_left _ _

/-- Monotonicity of `k ↦ saturatedPtrProb ε δ k` for $\varepsilon \ge 0$ and
$\delta \in [0, 1]$. -/
lemma saturatedPtrProb_mono {ε δ : ℝ} (hε : 0 ≤ ε) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    Monotone (saturatedPtrProb ε δ) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have h0 := saturatedPtrProb_nonneg hε hδ₀ k
  have h1 : saturatedPtrProb ε δ k ≤ 1 := saturatedPtrProb_le_one hδ₁ k
  rw [saturatedPtrProb_succ]; refine le_min h1 (le_min (by nlinarith [Real.one_le_exp hε]) ?_)
  have hexp : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε)
  have hm1 := mul_le_mul_of_nonneg_left (show 1 - saturatedPtrProb ε δ k - δ ≤
    1 - saturatedPtrProb ε δ k by linarith) (Real.exp_pos (-ε)).le
  linarith [mul_le_mul_of_nonneg_right hexp (sub_nonneg.mpr h1)]

/-- Forward $(\varepsilon, \delta)$-DP bound on consecutive values of `saturatedPtrProb`. -/
lemma saturatedPtrProb_le_exp_mul_add (ε δ : ℝ) (k : ℕ) :
    saturatedPtrProb ε δ (k + 1) ≤ Real.exp ε * saturatedPtrProb ε δ k + δ :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- Backward $(\varepsilon, \delta)$-DP bound on consecutive complement values of
`saturatedPtrProb`. -/
lemma one_sub_saturatedPtrProb_le_exp_mul_add (ε δ : ℝ) (k : ℕ) :
    1 - saturatedPtrProb ε δ k ≤ Real.exp ε * (1 - saturatedPtrProb ε δ (k + 1)) + δ := by
  have hle : saturatedPtrProb ε δ (k + 1) ≤
      1 - Real.exp (-ε) * (1 - saturatedPtrProb ε δ k - δ) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hmul := mul_le_mul_of_nonneg_left (show Real.exp (-ε) * (1 - saturatedPtrProb ε δ k - δ) ≤
    1 - saturatedPtrProb ε δ (k + 1) by linarith) (Real.exp_pos ε).le
  have hid : Real.exp ε * (Real.exp (-ε) * (1 - saturatedPtrProb ε δ k - δ)) =
      1 - saturatedPtrProb ε δ k - δ := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith

/-- Strict positivity of `saturatedPtrProb` for $\varepsilon \ge 0$ and $\delta > 0$. -/
lemma saturatedPtrProb_pos {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    ∀ k : ℕ, 0 < saturatedPtrProb ε δ k
  | 0 => hδ
  | k + 1 => by
    have ih := saturatedPtrProb_pos hε hδ k
    rw [saturatedPtrProb_succ]; refine lt_min zero_lt_one (lt_min (by positivity) ?_)
    have hexp : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε)
    linarith [mul_lt_mul_of_pos_left (show 1 - saturatedPtrProb ε δ k - δ < 1 by linarith)
      (Real.exp_pos (-ε))]

/-- **Pointwise maximality of `saturatedPtrProb`**: every schedule bounded by $1$ with $u(0) \le
\delta$ satisfying the forward/backward $(\varepsilon, \delta)$-DP inequalities satisfies
$u(k) \le q_k(\varepsilon, \delta)$. -/
theorem le_saturatedPtrProb {ε δ : ℝ} {u : ℕ → ℝ} (hu1 : ∀ k, u k ≤ 1) (hu0 : u 0 ≤ δ)
    (hfwd : ∀ k, u (k + 1) ≤ Real.exp ε * u k + δ)
    (hbwd : ∀ k, 1 - u k ≤ Real.exp ε * (1 - u (k + 1)) + δ) :
    ∀ k : ℕ, u k ≤ saturatedPtrProb ε δ k
  | 0 => hu0
  | k + 1 => by
    have ih := le_saturatedPtrProb hu1 hu0 hfwd hbwd k
    rw [saturatedPtrProb_succ]; refine le_min (hu1 (k + 1)) (le_min ?_ ?_)
    · linarith [hfwd k, mul_le_mul_of_nonneg_left ih (Real.exp_pos ε).le]
    · have hmul := mul_le_mul_of_nonneg_left (show 1 - u k - δ ≤
        Real.exp ε * (1 - u (k + 1)) by linarith [hbwd k]) (Real.exp_pos (-ε)).le
      have hid : Real.exp (-ε) * (Real.exp ε * (1 - u (k + 1))) = 1 - u (k + 1) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      linarith [mul_le_mul_of_nonneg_left (show 1 - saturatedPtrProb ε δ k - δ ≤
        1 - u k - δ by linarith) (Real.exp_pos (-ε)).le]

private lemma saturatedPtrProb_succ_eq_one_iff {ε δ : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (hk : 0 ≤ saturatedPtrProb ε δ k) :
    saturatedPtrProb ε δ (k + 1) = 1 ↔ 1 ≤ saturatedPtrProb ε δ k + δ := by
  rw [saturatedPtrProb_succ]
  constructor
  · intro h
    have h2 : min 1 (min (Real.exp ε * saturatedPtrProb ε δ k + δ)
        (1 - Real.exp (-ε) * (1 - saturatedPtrProb ε δ k - δ))) ≤
        1 - Real.exp (-ε) * (1 - saturatedPtrProb ε δ k - δ) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [h] at h2
    have hle : 1 - saturatedPtrProb ε δ k - δ ≤ 0 := by
      by_contra hgt; push Not at hgt; linarith [mul_pos (Real.exp_pos (-ε)) hgt]
    linarith
  · intro h
    have h1 : 1 ≤ Real.exp ε * saturatedPtrProb ε δ k + δ := by nlinarith [Real.one_le_exp hε]
    have h2 : 1 ≤ 1 - Real.exp (-ε) * (1 - saturatedPtrProb ε δ k - δ) := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-ε)).le
        (show 1 - saturatedPtrProb ε δ k - δ ≤ 0 by linarith)]
    exact min_eq_left (le_min h1 h2)

/-- **Finite saturation**: for $\varepsilon > 0$ and $\delta > 0$, `saturatedPtrProb ε δ` hits
$1$ in finitely many steps. -/
theorem exists_saturatedPtrProb_eq_one {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ k : ℕ, saturatedPtrProb ε δ k = 1 := by
  by_contra hno; push Not at hno
  have hδ₁ : δ < 1 := by
    by_contra hge; push Not at hge
    exact hno 1 ((saturatedPtrProb_succ_eq_one_iff hε.le (by simpa using hδ.le)).mpr (by
      rw [saturatedPtrProb_zero]; linarith))
  have hlt1 : ∀ k, saturatedPtrProb ε δ k < 1 := fun k ↦
    lt_of_le_of_ne (saturatedPtrProb_le_one hδ₁.le k) (hno k)
  let step : ℝ := Real.exp (-ε) * δ
  have hstep_pos : 0 < step := mul_pos (Real.exp_pos (-ε)) hδ
  have hstep_le : ∀ k, saturatedPtrProb ε δ k + step ≤ saturatedPtrProb ε δ (k + 1) := fun k ↦ by
    have hq0 := saturatedPtrProb_nonneg hε.le hδ.le k
    have hnot1 : saturatedPtrProb ε δ k + δ < 1 := by
      by_contra hge; push Not at hge
      exact hno (k + 1) ((saturatedPtrProb_succ_eq_one_iff hε.le hq0).mpr hge)
    have hexp2 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε.le)
    have hsd : step ≤ δ := by simpa [step] using mul_le_of_le_one_left hδ.le hexp2
    rw [saturatedPtrProb_succ]
    refine le_min (by linarith) (le_min (by nlinarith [Real.one_le_exp hε.le]) ?_)
    have hmul := mul_le_mul_of_nonneg_right hexp2 (sub_nonneg.mpr (hlt1 k).le)
    have heq : 1 - Real.exp (-ε) * (1 - saturatedPtrProb ε δ k - δ) =
        1 - Real.exp (-ε) * (1 - saturatedPtrProb ε δ k) + step := by dsimp [step]; ring
    linarith
  have hgrow : ∀ k : ℕ, (k : ℝ) * step ≤ saturatedPtrProb ε δ k := fun k ↦ by
    induction k with
    | zero => simp [hδ.le]
    | succ k ih => push_cast; linarith [hstep_le k]
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / step)
  linarith [hgrow k, hlt1 k, (div_lt_iff₀ hstep_pos).mp hk]

/-- First saturation index $k^*(\varepsilon, \delta) \in \mathbb{N}$ when $\varepsilon > 0$ and
$\delta \in (0, 1)$. -/
@[expose] noncomputable def saturatedPtrIndex (ε δ : ℝ) : ℕ := by
  classical
  exact if h : 0 < ε ∧ 0 < δ ∧ δ < 1 then
    Nat.find (exists_saturatedPtrProb_eq_one h.1 h.2.1)
  else 0

/-- At `saturatedPtrIndex ε δ`, `saturatedPtrProb ε δ` equals $1$. -/
lemma saturatedPtrIndex_spec {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    saturatedPtrProb ε δ (saturatedPtrIndex ε δ) = 1 := by
  classical
  simp only [saturatedPtrIndex, hε, hδ₀, hδ₁, and_self, ↓reduceDIte]
  exact Nat.find_spec (exists_saturatedPtrProb_eq_one hε hδ₀)

/-- Minimality of `saturatedPtrIndex ε δ`. -/
lemma saturatedPtrIndex_min {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {k : ℕ} (hk : saturatedPtrProb ε δ k = 1) : saturatedPtrIndex ε δ ≤ k := by
  classical
  simp only [saturatedPtrIndex, hε, hδ₀, hδ₁, and_self, ↓reduceDIte]
  exact Nat.find_min' (exists_saturatedPtrProb_eq_one hε hδ₀) hk

/-- Saturation persistence: `saturatedPtrProb ε δ k = 1` for $k \ge$ `saturatedPtrIndex ε δ`. -/
lemma saturatedPtrProb_eq_one_of_saturatedPtrIndex_le {ε δ : ℝ}
    (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {k : ℕ} (hk : saturatedPtrIndex ε δ ≤ k) :
    saturatedPtrProb ε δ k = 1 :=
  le_antisymm (saturatedPtrProb_le_one hδ₁.le k)
    ((saturatedPtrIndex_spec hε hδ₀ hδ₁).symm.trans_le
      (saturatedPtrProb_mono hε.le hδ₀.le hδ₁.le hk))

/-- Strict sub-saturation below `saturatedPtrIndex ε δ`. -/
lemma saturatedPtrProb_lt_one_of_lt_saturatedPtrIndex {ε δ : ℝ}
    (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {k : ℕ} (hk : k < saturatedPtrIndex ε δ) :
    saturatedPtrProb ε δ k < 1 :=
  lt_of_le_of_ne (saturatedPtrProb_le_one hδ₁.le k)
    fun h1 ↦ Nat.not_lt_of_ge (saturatedPtrIndex_min hε hδ₀ hδ₁ h1) hk

/-- Positivity of `saturatedPtrIndex ε δ` for $\varepsilon > 0$ and $\delta \in (0, 1)$. -/
lemma saturatedPtrIndex_pos {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    0 < saturatedPtrIndex ε δ := by
  by_contra h0; rw [Nat.not_lt, Nat.le_zero] at h0
  have h1 := saturatedPtrIndex_spec hε hδ₀ hδ₁
  rw [h0, saturatedPtrProb_zero] at h1; linarith

private lemma exp_sub_one_le_two_mul {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    0 < Real.exp ε - 1 ∧ Real.exp ε - 1 ≤ 2 * ε := by
  have hb := Real.abs_exp_sub_one_le (show |ε| ≤ 1 by rwa [abs_of_nonneg hε₀.le])
  rw [abs_of_nonneg hε₀.le] at hb
  exact ⟨sub_pos.mpr (Real.one_lt_exp_iff.mpr hε₀), by linarith [le_abs_self (Real.exp ε - 1)]⟩

private lemma saturatedPtrProb_branch_diff (ε δ q : ℝ) :
    (1 - Real.exp (-ε) * (1 - q - δ)) - (Real.exp ε * q + δ) =
      Real.exp (-ε) * (Real.exp ε - 1) * ((1 - δ) - (Real.exp ε + 1) * q) := by
  have h1 : Real.exp (-ε) * Real.exp ε = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc (1 - Real.exp (-ε) * (1 - q - δ)) - (Real.exp ε * q + δ)
      = (Real.exp (-ε) * Real.exp ε) * (1 - δ) - Real.exp (-ε) * (1 - δ) -
          ((Real.exp (-ε) * Real.exp ε) * Real.exp ε - Real.exp (-ε)) * q := by rw [h1]; ring
    _ = Real.exp (-ε) * (Real.exp ε - 1) * ((1 - δ) - (Real.exp ε + 1) * q) := by ring

private lemma saturatedPtrProb_phase1_step {ε δ : ℝ} (hε : 0 ≤ ε) (hδ₁ : δ < 1) {q : ℝ}
    (hq_le : q ≤ (1 - δ) / (Real.exp ε + 1)) :
    min 1 (min (Real.exp ε * q + δ) (1 - Real.exp (-ε) * (1 - q - δ))) =
      Real.exp ε * q + δ := by
  have hden : 0 < Real.exp ε + 1 := by positivity
  have hmul : (Real.exp ε + 1) * q ≤ 1 - δ := (le_div_iff₀' hden).mp hq_le
  have hexp_ge : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hbranch : Real.exp ε * q + δ ≤ 1 - Real.exp (-ε) * (1 - q - δ) := by
    linarith [saturatedPtrProb_branch_diff ε δ q,
      mul_nonneg (mul_nonneg (Real.exp_pos (-ε)).le hexp_ge)
        (show 0 ≤ (1 - δ) - (Real.exp ε + 1) * q by linarith)]
  have hle1 : Real.exp ε * q + δ ≤ 1 := by
    have hfrac : Real.exp ε * ((1 - δ) / (Real.exp ε + 1)) + δ ≤ 1 := by
      rw [← mul_div_assoc, div_add' _ _ _ hden.ne', div_le_one hden]; linarith
    linarith [mul_le_mul_of_nonneg_left hq_le (Real.exp_pos ε).le]
  rw [min_eq_left hbranch, min_eq_right hle1]

private lemma saturatedPtrProb_phase2_step {ε δ : ℝ} (hε : 0 ≤ ε) {q : ℝ}
    (hq_ge : (1 - δ) / (Real.exp ε + 1) ≤ q) :
    min 1 (min (Real.exp ε * q + δ) (1 - Real.exp (-ε) * (1 - q - δ))) =
      min 1 (1 - Real.exp (-ε) * (1 - q - δ)) := by
  have hden : 0 < Real.exp ε + 1 := by positivity
  have hmul : 1 - δ ≤ (Real.exp ε + 1) * q := (div_le_iff₀' hden).mp hq_ge
  have hexp_ge : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hbranch : 1 - Real.exp (-ε) * (1 - q - δ) ≤ Real.exp ε * q + δ := by
    linarith [saturatedPtrProb_branch_diff ε δ q,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos (-ε)).le hexp_ge)
        (show (1 - δ) - (Real.exp ε + 1) * q ≤ 0 by linarith)]
  rw [min_eq_right hbranch]

private lemma exp_geom_sum_eq_div {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∑ i ∈ Finset.range m, Real.exp ((i : ℝ) * ε) =
      (Real.exp ((m : ℝ) * ε) - 1) / (Real.exp ε - 1) := by
  have hpow : ∀ i ∈ Finset.range m, Real.exp ((i : ℝ) * ε) = (Real.exp ε) ^ i :=
    fun i _ ↦ by rw [← Real.exp_nat_mul]
  rw [Finset.sum_congr rfl hpow, geom_sum_eq (Real.one_lt_exp_iff.mpr hε).ne', ← Real.exp_nat_mul]

private lemma exp_floor_div_gt {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    c < Real.exp (((⌊Real.log c / ε⌋₊ + 1 : ℕ) : ℝ) * ε) := by
  have hlog : Real.log c < ((⌊Real.log c / ε⌋₊ + 1 : ℕ) : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (by simpa using Nat.lt_floor_add_one (Real.log c / ε))
  have h2 := Real.exp_lt_exp.mpr hlog
  rwa [Real.exp_log hc] at h2

private lemma saturatedPtrProb_phase1_hit {ε δ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ ε / 16) :
    (1 - δ) / (Real.exp ε + 1) ≤ saturatedPtrProb ε δ ⌊Real.log (2 * ε / δ) / ε⌋₊ := by
  have hδ_lt : δ < 1 := by linarith
  obtain ⟨hexp_pos_sub, hexp_sub⟩ := exp_sub_one_le_two_mul hε₀ hε₁
  let r : ℝ := (1 - δ) / (Real.exp ε + 1)
  let k₁ : ℕ := ⌊Real.log (2 * ε / δ) / ε⌋₊
  by_contra hlt; push Not at hlt
  have hj_lt : ∀ j ≤ k₁, saturatedPtrProb ε δ j < r :=
    fun j hj ↦ lt_of_le_of_lt (saturatedPtrProb_mono hε₀.le hδ₀.le hδ_lt.le hj) hlt
  have hformula : ∀ j ≤ k₁,
      saturatedPtrProb ε δ j = δ * ∑ i ∈ Finset.range (j + 1), Real.exp ((i : ℝ) * ε) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [saturatedPtrProb_succ,
        saturatedPtrProb_phase1_step hε₀.le hδ_lt (hj_lt j (Nat.le_of_succ_le hj)).le,
        ih (Nat.le_of_succ_le hj)]
      have hsum_mul : Real.exp ε * (δ * ∑ i ∈ Finset.range (j + 1), Real.exp ((i : ℝ) * ε)) =
          δ * ∑ i ∈ Finset.range (j + 1), Real.exp (((i + 1 : ℕ) : ℝ) * ε) := by
        rw [mul_left_comm, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        push_cast; rw [← Real.exp_add]; ring_nf
      rw [hsum_mul, show j + 1 + 1 = j + 2 from rfl, Finset.sum_range_succ' (n := j + 1)]
      simp only [Nat.cast_zero, zero_mul, Real.exp_zero]; ring
  have hexp_gt : 2 * ε / δ < Real.exp (((k₁ + 1 : ℕ) : ℝ) * ε) :=
    exp_floor_div_gt hε₀ (by positivity)
  have hnum_gt : 2 * ε - δ < δ * (Real.exp (((k₁ + 1 : ℕ) : ℝ) * ε) - 1) := by
    have hmul := mul_lt_mul_of_pos_left hexp_gt hδ₀
    rw [mul_div_cancel₀ _ hδ₀.ne'] at hmul; linarith
  have hq_gt : 1 - δ / (2 * ε) < saturatedPtrProb ε δ k₁ := by
    rw [hformula k₁ le_rfl, exp_geom_sum_eq_div hε₀, ← mul_div_assoc]
    have h1 := div_lt_div_of_pos_right hnum_gt hexp_pos_sub
    have h2 := div_le_div_of_nonneg_left (show 0 ≤ 2 * ε - δ by linarith) hexp_pos_sub hexp_sub
    have h3 : (2 * ε - δ) / (2 * ε) = 1 - δ / (2 * ε) := by field_simp [hε₀.ne']
    linarith
  have hr_lt : r < 1 / 2 := by
    rw [show r = (1 - δ) / (Real.exp ε + 1) from rfl, div_lt_iff₀ (by positivity)]
    linarith [Real.one_lt_exp_iff.mpr hε₀]
  have hdiv : δ / (2 * ε) ≤ 1 / 32 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith

private lemma saturatedPtrProb_phase2_hit {ε δ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ ε / 16) {k₁ : ℕ}
    (hk₁_hit : (1 - δ) / (Real.exp ε + 1) ≤ saturatedPtrProb ε δ k₁) :
    saturatedPtrProb ε δ (k₁ + (⌊Real.log (3 * ε / δ) / ε⌋₊ + 1)) = 1 := by
  have hδ_lt : δ < 1 := by linarith
  obtain ⟨hexp_pos_sub, hexp_sub⟩ := exp_sub_one_le_two_mul hε₀ hε₁
  let m : ℕ := ⌊Real.log (3 * ε / δ) / ε⌋₊ + 1
  by_contra hne
  have hlt1 : saturatedPtrProb ε δ (k₁ + m) < 1 :=
    lt_of_le_of_ne (saturatedPtrProb_le_one hδ_lt.le _) hne
  have hmono := saturatedPtrProb_mono hε₀.le hδ₀.le hδ_lt.le
  have hrec : ∀ j ≤ m, Real.exp ((j : ℝ) * ε) * (1 - saturatedPtrProb ε δ (k₁ + j)) =
      (1 - saturatedPtrProb ε δ k₁) - δ * ∑ i ∈ Finset.range j, Real.exp ((i : ℝ) * ε) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hprev := ih (Nat.le_of_succ_le hj)
      have hsucc_lt : saturatedPtrProb ε δ (k₁ + j + 1) < 1 :=
        lt_of_le_of_lt (hmono (Nat.add_le_add_left hj k₁)) hlt1
      have hstep := saturatedPtrProb_phase2_step hε₀.le
        (hk₁_hit.trans (hmono (Nat.le_add_right k₁ j)))
      rw [saturatedPtrProb_succ, hstep] at hsucc_lt
      have hmin_eq : min 1 (1 - Real.exp (-ε) * (1 - saturatedPtrProb ε δ (k₁ + j) - δ)) =
          1 - Real.exp (-ε) * (1 - saturatedPtrProb ε δ (k₁ + j) - δ) :=
        min_eq_right (by
          by_contra hgt; push Not at hgt; rw [min_eq_left hgt.le] at hsucc_lt
          exact lt_irrefl 1 hsucc_lt)
      have hq_succ : saturatedPtrProb ε δ (k₁ + (j + 1)) =
          1 - Real.exp (-ε) * (1 - saturatedPtrProb ε δ (k₁ + j) - δ) := by
        rw [← Nat.add_assoc, saturatedPtrProb_succ, hstep, hmin_eq]
      have hcancel : Real.exp (((j + 1 : ℕ) : ℝ) * ε) * Real.exp (-ε) =
          Real.exp ((j : ℝ) * ε) := by rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hq_succ, Finset.sum_range_succ]
      calc Real.exp (((j + 1 : ℕ) : ℝ) * ε) *
            (1 - (1 - Real.exp (-ε) * (1 - saturatedPtrProb ε δ (k₁ + j) - δ)))
          = (Real.exp (((j + 1 : ℕ) : ℝ) * ε) * Real.exp (-ε)) *
              (1 - saturatedPtrProb ε δ (k₁ + j) - δ) := by ring
        _ = Real.exp ((j : ℝ) * ε) * (1 - saturatedPtrProb ε δ (k₁ + j)) -
              δ * Real.exp ((j : ℝ) * ε) := by rw [hcancel]; ring
        _ = (1 - saturatedPtrProb ε δ k₁) -
              δ * (∑ i ∈ Finset.range j, Real.exp ((i : ℝ) * ε) + Real.exp ((j : ℝ) * ε)) := by
            rw [hprev]; ring
  have hexp_gt : 3 * ε / δ < Real.exp ((m : ℝ) * ε) := exp_floor_div_gt hε₀ (by positivity)
  have hnum_gt : 3 * ε - δ < δ * (Real.exp ((m : ℝ) * ε) - 1) := by
    have hmul := mul_lt_mul_of_pos_left hexp_gt hδ₀
    rw [mul_div_cancel₀ _ hδ₀.ne'] at hmul; linarith
  have hsum_gt : 1 < δ * ∑ i ∈ Finset.range m, Real.exp ((i : ℝ) * ε) := by
    rw [exp_geom_sum_eq_div hε₀, ← mul_div_assoc]
    have h1 := div_lt_div_of_pos_right hnum_gt hexp_pos_sub
    have h2 := div_le_div_of_nonneg_left (show 0 ≤ 3 * ε - δ by linarith) hexp_pos_sub hexp_sub
    have h3 : 1 ≤ (3 * ε - δ) / (2 * ε) := (one_le_div (by positivity)).mpr (by linarith)
    linarith
  have hpos_lhs := mul_pos (Real.exp_pos ((m : ℝ) * ε)) (sub_pos.mpr hlt1)
  linarith [hrec m le_rfl, saturatedPtrProb_nonneg hε₀.le hδ₀.le k₁]

/-- **Explicit logarithmic threshold bound for finite saturation**: for $0 < \varepsilon \le 1$
and $0 < \delta \le \varepsilon / 16$, $k^*(\varepsilon, \delta) \le \frac{4}{\varepsilon}
\ln\frac{\varepsilon}{\delta}$. -/
theorem saturatedPtrIndex_le_four_div_mul_log {ε δ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ ε / 16) :
    (saturatedPtrIndex ε δ : ℝ) ≤ (4 / ε) * Real.log (ε / δ) := by
  have hδ_lt : δ < 1 := by linarith
  let k₁ : ℕ := ⌊Real.log (2 * ε / δ) / ε⌋₊
  let m : ℕ := ⌊Real.log (3 * ε / δ) / ε⌋₊ + 1
  have hidx_le : (saturatedPtrIndex ε δ : ℝ) ≤ (k₁ : ℝ) + (m : ℝ) := by
    exact_mod_cast saturatedPtrIndex_min hε₀ hδ₀ hδ_lt
      (saturatedPtrProb_phase2_hit hε₀ hε₁ hδ₀ hδ₁
        (saturatedPtrProb_phase1_hit hε₀ hε₁ hδ₀ hδ₁))
  have hratio_ge : 16 ≤ ε / δ := (le_div_iff₀ hδ₀).mpr (by linarith)
  have hk₁_le : (k₁ : ℝ) ≤ Real.log (2 * ε / δ) / ε :=
    Nat.floor_le (div_nonneg (Real.log_nonneg (by rw [mul_div_assoc]; linarith)) hε₀.le)
  have hm_le : (m : ℝ) ≤ Real.log (3 * ε / δ) / ε + 1 := by
    have hfl : (⌊Real.log (3 * ε / δ) / ε⌋₊ : ℝ) ≤ Real.log (3 * ε / δ) / ε :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by rw [mul_div_assoc]; linarith)) hε₀.le)
    push_cast [m]; linarith
  have hlog2 : Real.log (2 * ε / δ) = Real.log 2 + Real.log (ε / δ) := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (div_pos hε₀ hδ₀).ne']
  have hlog3 : Real.log (3 * ε / δ) = Real.log 3 + Real.log (ε / δ) := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (div_pos hε₀ hδ₀).ne']
  have hlog6 : Real.log 2 + Real.log 3 = Real.log 6 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h6e : Real.log 6 + ε ≤ 2 * Real.log (ε / δ) := by
    have h2 : Real.log 6 + 1 = Real.log (6 * Real.exp 1) := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    have h3 : 6 * Real.exp 1 ≤ (ε / δ) ^ 2 := by
      have hsq : (256 : ℝ) ≤ (ε / δ) ^ 2 := by nlinarith
      linarith [Real.exp_one_lt_d9]
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_pow] at h4; linarith
  calc (saturatedPtrIndex ε δ : ℝ) ≤ (k₁ : ℝ) + (m : ℝ) := hidx_le
    _ ≤ Real.log (2 * ε / δ) / ε + (Real.log (3 * ε / δ) / ε + 1) := add_le_add hk₁_le hm_le
    _ = (2 * Real.log (ε / δ) + Real.log 6 + ε) / ε := by
        rw [hlog2, hlog3]; field_simp [hε₀.ne']; linarith
    _ ≤ (4 * Real.log (ε / δ)) / ε := div_le_div_of_nonneg_right (by linarith) hε₀.le
    _ = (4 / ε) * Real.log (ε / δ) := by ring

end SaturatedPtrSchedule

/-! ### Saturated PTR mechanism and differential privacy guarantee -/

section SaturatedPtrMechanism

variable {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}

/-- **Saturated PTR mechanism**: outputs `some (S z)` with probability
`saturatedPtrProb ε δ ⌈γ z⌉₊` and `none` otherwise. -/
@[expose] noncomputable def saturatedPtr (S : (Fin n → Z) → Y) (γ : (Fin n → Z) → ℝ)
    (ε δ : ℝ) (z : Fin n → Z) : Measure (Option Y) :=
  ENNReal.ofReal (saturatedPtrProb ε δ ⌈γ z⌉₊) • Measure.dirac (some (S z)) +
    ENNReal.ofReal (1 - saturatedPtrProb ε δ ⌈γ z⌉₊) • Measure.dirac none

/-- Unfolding formula for `InformationTheory.saturatedPtr`. -/
lemma saturatedPtr_def (S : (Fin n → Z) → Y) (γ : (Fin n → Z) → ℝ) (ε δ : ℝ) :
    saturatedPtr S γ ε δ = fun z ↦
      ENNReal.ofReal (saturatedPtrProb ε δ ⌈γ z⌉₊) • Measure.dirac (some (S z)) +
        ENNReal.ofReal (1 - saturatedPtrProb ε δ ⌈γ z⌉₊) • Measure.dirac none := rfl

/-- `saturatedPtr S γ ε δ z` is a probability measure whenever $\varepsilon \ge 0$ and
$\delta \in [0, 1]$. -/
lemma isProbabilityMeasure_saturatedPtr (S : (Fin n → Z) → Y) (γ : (Fin n → Z) → ℝ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (z : Fin n → Z) :
    IsProbabilityMeasure (saturatedPtr S γ ε δ z) := by
  refine ⟨?_⟩
  have h0 := saturatedPtrProb_nonneg hε hδ₀ ⌈γ z⌉₊
  have h1 : saturatedPtrProb ε δ ⌈γ z⌉₊ ≤ 1 := saturatedPtrProb_le_one hδ₁ ⌈γ z⌉₊
  simp only [saturatedPtr, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1), add_sub_cancel, ENNReal.ofReal_one]

/-- Real measure evaluation of `saturatedPtr S γ ε δ z` on measurable sets. -/
lemma saturatedPtr_real_apply (S : (Fin n → Z) → Y) (γ : (Fin n → Z) → ℝ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (z : Fin n → Z)
    {E : Set (Option Y)} (hE : MeasurableSet E) :
    (saturatedPtr S γ ε δ z).real E =
      E.indicator (fun _ ↦ saturatedPtrProb ε δ ⌈γ z⌉₊) (some (S z)) +
        E.indicator (fun _ ↦ 1 - saturatedPtrProb ε δ ⌈γ z⌉₊) none := by
  have h0 := saturatedPtrProb_nonneg hε hδ₀ ⌈γ z⌉₊
  have h1 : 0 ≤ 1 - saturatedPtrProb ε δ ⌈γ z⌉₊ := sub_nonneg.mpr (saturatedPtrProb_le_one hδ₁ _)
  have hind : ∀ x : Option Y, (E.indicator (1 : Option Y → ℝ≥0∞) x) ≠ ⊤ := fun x ↦ by
    by_cases hx : x ∈ E <;> simp [hx]
  rw [measureReal_def, saturatedPtr, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hE, Measure.dirac_apply' _ hE,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hind _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hind _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal h1]
  congr 1
  · by_cases hmem : some (S z) ∈ E <;> simp [hmem]
  · by_cases hmem : (none : Option Y) ∈ E <;> simp [hmem]

/-- Real singleton mass of `saturatedPtr S γ ε δ z` at `{some y}`. -/
@[grind =]
lemma saturatedPtr_real_singleton_some [MeasurableSingletonClass Y]
    (S : (Fin n → Z) → Y) (γ : (Fin n → Z) → ℝ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (z : Fin n → Z) (y : Y) :
    (saturatedPtr S γ ε δ z).real {some y} =
      ({y} : Set Y).indicator (fun _ ↦ saturatedPtrProb ε δ ⌈γ z⌉₊) (S z) := by
  have hE : MeasurableSet ({some y} : Set (Option Y)) := by
    rw [← Set.image_singleton]
    exact Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton y)
  rw [saturatedPtr_real_apply S γ hε hδ₀ hδ₁ z hE,
    Set.indicator_of_notMem (show (none : Option Y) ∉ ({some y} : Set (Option Y)) by simp),
    add_zero]
  by_cases hy : S z = y <;> simp [hy]

/-- Real singleton mass of `saturatedPtr S γ ε δ z` at `{some (S z)}`. -/
@[simp, grind =]
lemma saturatedPtr_real_singleton_some_self [MeasurableSingletonClass Y]
    (S : (Fin n → Z) → Y) (γ : (Fin n → Z) → ℝ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (z : Fin n → Z) :
    (saturatedPtr S γ ε δ z).real {some (S z)} = saturatedPtrProb ε δ ⌈γ z⌉₊ := by
  rw [saturatedPtr_real_singleton_some S γ hε hδ₀ hδ₁ z (S z)]; simp

/-- Real singleton mass of `saturatedPtr S γ ε δ z` at `{none}`. -/
@[simp, grind =]
lemma saturatedPtr_real_singleton_none (S : (Fin n → Z) → Y) (γ : (Fin n → Z) → ℝ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (z : Fin n → Z) :
    (saturatedPtr S γ ε δ z).real {none} = 1 - saturatedPtrProb ε δ ⌈γ z⌉₊ := by
  rw [saturatedPtr_real_apply S γ hε hδ₀ hδ₁ z Option.measurableSet_none,
    Set.indicator_of_notMem (by simp), zero_add, Set.indicator_of_mem rfl]

private lemma nat_ceil_le_add_one {a b : ℝ} (hab : a - b ≤ 1) : ⌈a⌉₊ ≤ ⌈b⌉₊ + 1 :=
  Nat.ceil_le.mpr (by have hb := Nat.le_ceil b; push_cast; linarith)

/-- **Differential privacy of saturated PTR**: whenever $\varepsilon \ge 0$, $\delta \in [0, 1]$,
and $\gamma$ is a sub-distance for $S$, `saturatedPtr S γ ε δ` is $(\varepsilon, \delta)$-DP. -/
theorem isDifferentiallyPrivate_saturatedPtr (S : (Fin n → Z) → Y) (γ : (Fin n → Z) → ℝ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hγ : IsSubDistance γ S) :
    IsDifferentiallyPrivate (saturatedPtr S γ ε δ) ε δ := by
  have hside : ∀ z w : Fin n → Z, AdjacentDatasets z w →
      ∀ E : Set (Option Y), MeasurableSet E →
        (saturatedPtr S γ ε δ z).real E ≤ Real.exp ε * (saturatedPtr S γ ε δ w).real E + δ := by
    intro z w hAdj E hE
    rw [saturatedPtr_real_apply S γ hε hδ₀ hδ₁ z hE,
      saturatedPtr_real_apply S γ hε hδ₀ hδ₁ w hE]
    have hq_nonneg := saturatedPtrProb_nonneg hε hδ₀
    have hq_le1 : ∀ k, saturatedPtrProb ε δ k ≤ 1 := saturatedPtrProb_le_one hδ₁
    have hmono := saturatedPtrProb_mono hε hδ₀ hδ₁
    have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
    classical
    by_cases hS : S z = S w
    · have hzw := hγ.abs_sub_le_one hAdj
      have hk_le : ⌈γ z⌉₊ ≤ ⌈γ w⌉₊ + 1 := nat_ceil_le_add_one (abs_le.mp hzw).2
      have hm_le : ⌈γ w⌉₊ ≤ ⌈γ z⌉₊ + 1 := nat_ceil_le_add_one (by linarith [(abs_le.mp hzw).1])
      rw [hS]
      by_cases hs : some (S w) ∈ E <;> by_cases hn : (none : Option Y) ∈ E
      · simp only [hs, hn, Set.indicator_of_mem, add_sub_cancel]; nlinarith
      · simp only [hs, hn, Set.indicator_of_mem, Set.indicator_of_notMem, add_zero,
          not_false_eq_true]
        rcases Nat.le_or_eq_of_le_succ hk_le with hkm | hkm
        · nlinarith [hmono hkm, hq_nonneg ⌈γ w⌉₊]
        · rw [hkm]; exact saturatedPtrProb_le_exp_mul_add ε δ ⌈γ w⌉₊
      · simp only [hs, hn, Set.indicator_of_mem, Set.indicator_of_notMem, zero_add,
          not_false_eq_true]
        rcases Nat.le_or_eq_of_le_succ hm_le with hmk | hmk
        · nlinarith [hmono hmk, hq_le1 ⌈γ w⌉₊]
        · rw [hmk]; exact one_sub_saturatedPtrProb_le_exp_mul_add ε δ ⌈γ z⌉₊
      · simp [hs, hn, hδ₀]
    · obtain ⟨hz0, hw0⟩ := hγ.eq_zero_of_ne hAdj hS
      rw [hz0, hw0, Nat.ceil_zero, saturatedPtrProb_zero]
      by_cases hn : (none : Option Y) ∈ E <;> by_cases hsz : some (S z) ∈ E <;>
        by_cases hsw : some (S w) ∈ E <;> simp [hn, hsz, hsw] <;>
        nlinarith [Real.exp_pos ε]
  rw [isDifferentiallyPrivate_iff]
  intro z w hAdj
  have hzP := isProbabilityMeasure_saturatedPtr S γ hε hδ₀ hδ₁ z
  have hwP := isProbabilityMeasure_saturatedPtr S γ hε hδ₀ hδ₁ w
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE; rw [approxIndistinguishableReal_iff]
  exact ⟨hside z w hAdj E hE, hside w z hAdj.symm E hE⟩

end SaturatedPtrMechanism

/-! ### Tight geometric-sum group privacy and multi-hypothesis coupling bound -/

section GeometricGroupPrivacy

/-- Geometric exponential sum $\sum_{i=0}^{k-1} e^{i\alpha}$ governing additive $\delta$-slack
along a $k$-step chain under $(\alpha, \beta)$-differential privacy. -/
@[expose] noncomputable def dpGeomSum (α : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, Real.exp ((i : ℝ) * α)

/-- Unfolding formula for `InformationTheory.dpGeomSum`. -/
lemma dpGeomSum_def (α : ℝ) (k : ℕ) :
    dpGeomSum α k = ∑ i ∈ Finset.range k, Real.exp ((i : ℝ) * α) := rfl

/-- Base value `dpGeomSum α 0 = 0`. -/
@[simp, grind =] lemma dpGeomSum_zero (α : ℝ) : dpGeomSum α 0 = 0 := by simp [dpGeomSum]

/-- Successor recurrence `dpGeomSum α (k + 1) = dpGeomSum α k + Real.exp (k * α)`. -/
lemma dpGeomSum_succ (α : ℝ) (k : ℕ) :
    dpGeomSum α (k + 1) = dpGeomSum α k + Real.exp ((k : ℝ) * α) := by
  simp [dpGeomSum, Finset.sum_range_succ]

private lemma dpGeomSum_succ' (α : ℝ) (k : ℕ) :
    dpGeomSum α (k + 1) = 1 + Real.exp α * dpGeomSum α k := by
  rw [dpGeomSum, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero]
  rw [dpGeomSum_def, Finset.mul_sum, add_comm]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; rw [← Real.exp_add]; ring_nf

/-- Nonnegativity of `InformationTheory.dpGeomSum`. -/
lemma dpGeomSum_nonneg (α : ℝ) (k : ℕ) : 0 ≤ dpGeomSum α k :=
  Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

private lemma dpGeomSum_mono_nat (α : ℝ) : Monotone (dpGeomSum α) :=
  monotone_nat_of_le_succ fun k ↦ by rw [dpGeomSum_succ]; linarith [Real.exp_pos ((k : ℝ) * α)]

/-- At $\alpha = 0$, `dpGeomSum 0 k = k`. -/
@[simp, grind =] lemma dpGeomSum_zero_left (k : ℕ) : dpGeomSum 0 k = k := by simp [dpGeomSum]

/-- Closed-form ratio for `dpGeomSum α k` when $\alpha > 0$. -/
lemma dpGeomSum_eq_div {α : ℝ} (hα : 0 < α) (k : ℕ) :
    dpGeomSum α k = (Real.exp ((k : ℝ) * α) - 1) / (Real.exp α - 1) := by
  rw [dpGeomSum]; exact exp_geom_sum_eq_div hα k

/-- Linear-denominator upper bound for `dpGeomSum α k` when $\alpha > 0$. -/
lemma dpGeomSum_le_div_self {α : ℝ} (hα : 0 < α) (k : ℕ) :
    dpGeomSum α k ≤ (Real.exp ((k : ℝ) * α) - 1) / α := by
  rw [dpGeomSum_eq_div hα k]
  exact div_le_div_of_nonneg_left
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg k) hα.le))) hα
    (by linarith [Real.add_one_le_exp α])

private lemma approxIndistinguishableReal_geom_step {α β a b c : ℝ} {k : ℕ}
    (hab : ApproxIndistinguishableReal ((k : ℝ) * α) (β * dpGeomSum α k) a b)
    (hbc : ApproxIndistinguishableReal α β b c) :
    ApproxIndistinguishableReal (((k + 1 : ℕ) : ℝ) * α) (β * dpGeomSum α (k + 1)) a c := by
  have h1 := le_exp_add_mul_add_of_le hab.1 hbc.1
  have h2 := le_exp_add_mul_add_of_le hbc.2 hab.2
  rw [show (k : ℝ) * α + α = ((k + 1 : ℕ) : ℝ) * α by push_cast; ring,
    show Real.exp ((k : ℝ) * α) * β + β * dpGeomSum α k =
      β * (dpGeomSum α k + Real.exp ((k : ℝ) * α)) by ring, ← dpGeomSum_succ] at h1
  rw [show α + (k : ℝ) * α = ((k + 1 : ℕ) : ℝ) * α by push_cast; ring,
    show Real.exp α * (β * dpGeomSum α k) + β =
      β * (1 + Real.exp α * dpGeomSum α k) by ring, ← dpGeomSum_succ'] at h2
  exact (approxIndistinguishableReal_iff _ _ _ _).mpr ⟨h1, h2⟩

/-- Tight $k$-step geometric-sum composition along an `AdjChain` of scalar
$(\alpha, \beta)$-indistinguishabilities. -/
theorem ApproxIndistinguishableReal.adjChain_geom {α β : ℝ} {k : ℕ} {a b : ℝ}
    (h : AdjChain (ApproxIndistinguishableReal α β) k a b) :
    ApproxIndistinguishableReal ((k : ℝ) * α) (β * dpGeomSum α k) a b := by
  induction h with
  | zero x =>
    simp only [Nat.cast_zero, zero_mul, dpGeomSum_zero, mul_zero]
    exact approxIndistinguishableReal_zero_zero_refl x
  | succ _ hStep ih => exact approxIndistinguishableReal_geom_step ih hStep

/-- Tight $k$-step geometric-sum group privacy along an `AdjacentDatasets` chain. -/
theorem IsDifferentiallyPrivate.isApproxIndistinguishable_of_adjChain_geom
    {Z Y : Type*} [MeasurableSpace Y] {n : ℕ} {A : (Fin n → Z) → Measure Y} {α β : ℝ}
    (hA : IsDifferentiallyPrivate A α β) {k : ℕ} {S S' : Fin n → Z} [IsFiniteMeasure (A S)]
    (hChain : AdjChain AdjacentDatasets k S S') :
    IsApproxIndistinguishable ((k : ℝ) * α) (β * dpGeomSum α k) (A S) (A S') := by
  have hFin : IsFiniteMeasure (A S) := inferInstance
  revert hFin
  induction hChain with
  | zero x =>
    intro hFin; have : IsFiniteMeasure (A x) := hFin
    simp only [Nat.cast_zero, zero_mul, dpGeomSum_zero, mul_zero]
    exact isApproxIndistinguishable_zero_zero_refl (A x)
  | succ _ hAdj ih =>
    intro hFin; replace ih := ih hFin
    have hStep := (isDifferentiallyPrivate_iff A α β).mp hA _ _ hAdj
    refine (isApproxIndistinguishable_iff _ _ _ _).mpr
      ⟨ih.measure_univ_ne_top_left, hStep.measure_univ_ne_top_right, fun E hE ↦ ?_⟩
    exact approxIndistinguishableReal_geom_step
      (ih.approxIndistinguishableReal hE) (hStep.approxIndistinguishableReal hE)

/-- Tight `hammingDist`-step geometric-sum group privacy. -/
theorem IsDifferentiallyPrivate.isApproxIndistinguishable_hammingDist_geom
    {Z Y : Type*} [DecidableEq Z] [MeasurableSpace Y] {n : ℕ}
    {A : (Fin n → Z) → Measure Y} {α β : ℝ} (hA : IsDifferentiallyPrivate A α β)
    (S S' : Fin n → Z) [IsFiniteMeasure (A S)] :
    IsApproxIndistinguishable ((hammingDist S S' : ℝ) * α)
      (β * dpGeomSum α (hammingDist S S')) (A S) (A S') :=
  hA.isApproxIndistinguishable_of_adjChain_geom (adjChain_adjacentDatasets_hammingDist S S')

private lemma integrable_bound_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]; exact (hb ω).2)

private lemma avg_lintegral_single_term_le
    {Z Y : Type*} [MeasurableSpace Z] [MeasurableEq Z] [MeasurableSpace Y]
    {n : ℕ} (P₀ Pj : Measure Z) [IsProbabilityMeasure P₀] [IsProbabilityMeasure Pj]
    {A : Kernel (Fin n → Z) Y} [IsMarkovKernel A] {ε δ : ℝ}
    (hA : IsDifferentiallyPrivate (fun z ↦ A z) ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {Ej : Set Y} (hEj : MeasurableSet Ej) (k : ℕ) {τ : ℝ}
    (hτ : MeasureTheory.tvDist P₀ Pj ≤ 2 * τ) :
    ∫ z, (A z).real Ej ∂(sampleMeasure Pj n) ≤
      Real.exp ((k : ℝ) * ε) * (∫ z, (A z).real Ej ∂(sampleMeasure P₀ n)) +
        δ * dpGeomSum ε k + (n : ℝ) * τ / ((k : ℝ) + 1) := by
  classical
  let fstMap : (Fin n → Z × Z) → (Fin n → Z) := fun w i ↦ (w i).1
  let sndMap : (Fin n → Z × Z) → (Fin n → Z) := fun w i ↦ (w i).2
  have hfst_m : Measurable fstMap :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hsnd_m : Measurable sndMap :=
    measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  let diagCompl : Set (Z × Z) := (Set.diagonal Z)ᶜ
  have hdiag_m : MeasurableSet diagCompl := measurableSet_diagonal.compl
  let disCount : (Fin n → Z × Z) → ℝ :=
    fun w ↦ ∑ i : Fin n, diagCompl.indicator (fun _ ↦ (1 : ℝ)) (w i)
  have hdisCount_m : Measurable disCount := Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.indicator hdiag_m).comp (measurable_pi_apply i)
  have hdisCount_eq : ∀ w, disCount w = (hammingDist (sndMap w) (fstMap w) : ℝ) := fun w ↦ by
    simp only [disCount, hammingDist, sndMap, fstMap, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hne : (w i).2 ≠ (w i).1
    · simp [hne, show w i ∈ diagCompl by simpa [diagCompl, Set.mem_diagonal_iff] using hne.symm]
    · simp [hne, show w i ∉ diagCompl by
        simpa [diagCompl, Set.mem_diagonal_iff] using (not_not.mp hne).symm]
  let G : Set (Fin n → Z × Z) := {w | disCount w ≤ (k : ℝ)}
  have hG_m : MeasurableSet G := hdisCount_m measurableSet_Iic
  let πj : Measure (Z × Z) := dobrushinCoupling P₀ Pj
  let jointMeas : Measure (Fin n → Z × Z) := Measure.pi (fun _ : Fin n ↦ πj)
  have hCoup : TauCeti.IsCoupling πj P₀ Pj := isCoupling_dobrushinCoupling (by simp)
  have hPi_fst : jointMeas.map fstMap = sampleMeasure P₀ n := by
    rw [sampleMeasure_def, ← hCoup.fst_eq, Measure.fst]
    exact Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable
  have hPi_snd : jointMeas.map sndMap = sampleMeasure Pj n := by
    rw [sampleMeasure_def, ← hCoup.snd_eq, Measure.snd]
    exact Measure.pi_map_pi fun _ ↦ measurable_snd.aemeasurable
  have hAm : Measurable (fun z : Fin n → Z ↦ (A z).real Ej) :=
    ((Measure.measurable_coe hEj).comp A.measurable).ennreal_toReal
  have hint_snd : Integrable (fun w ↦ (A (sndMap w)).real Ej) jointMeas :=
    integrable_bound_one jointMeas (hAm.comp hsnd_m)
      fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  have hint_fst : Integrable (fun w ↦ (A (fstMap w)).real Ej) jointMeas :=
    integrable_bound_one jointMeas (hAm.comp hfst_m)
      fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  have hint_ind : ∀ i : Fin n,
      Integrable (fun w : Fin n → Z × Z ↦ diagCompl.indicator (fun _ ↦ (1 : ℝ)) (w i))
        jointMeas := fun i ↦
    integrable_bound_one jointMeas
      ((measurable_const.indicator hdiag_m).comp (measurable_pi_apply i)) fun w ↦ by
      by_cases hm : w i ∈ diagCompl <;> simp [hm]
  have hint_dc : Integrable disCount jointMeas :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_ind i
  have hsplit : ∫ z, (A z).real Ej ∂(sampleMeasure Pj n) =
      (∫ w in G, (A (sndMap w)).real Ej ∂jointMeas) +
        (∫ w in Gᶜ, (A (sndMap w)).real Ej ∂jointMeas) := by
    rw [← hPi_snd, integral_map hsnd_m.aemeasurable hAm.aestronglyMeasurable]
    exact (integral_add_compl hG_m hint_snd).symm
  have hgood : ∫ w in G, (A (sndMap w)).real Ej ∂jointMeas ≤
      Real.exp ((k : ℝ) * ε) * (∫ z, (A z).real Ej ∂(sampleMeasure P₀ n)) + δ * dpGeomSum ε k := by
    have hpw : ∀ w ∈ G, (A (sndMap w)).real Ej ≤
        Real.exp ((k : ℝ) * ε) * (A (fstMap w)).real Ej + δ * dpGeomSum ε k := fun w hw ↦ by
      have hd_le : hammingDist (sndMap w) (fstMap w) ≤ k := by
        exact_mod_cast show (hammingDist (sndMap w) (fstMap w) : ℝ) ≤ k by
          rw [← hdisCount_eq w]; exact hw
      have hstep := ((hA.isApproxIndistinguishable_hammingDist_geom
        (sndMap w) (fstMap w)).approxIndistinguishableReal hEj).1
      have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd_le) hε)
      exact hstep.trans (add_le_add (mul_le_mul_of_nonneg_right hexp_le measureReal_nonneg)
        (mul_le_mul_of_nonneg_left (dpGeomSum_mono_nat ε hd_le) hδ))
    have hint_rhs : Integrable (fun w ↦ Real.exp ((k : ℝ) * ε) * (A (fstMap w)).real Ej +
        δ * dpGeomSum ε k) jointMeas := (hint_fst.const_mul _).add (integrable_const _)
    have hG_le := (setIntegral_mono_on hint_snd.integrableOn hint_rhs.integrableOn hG_m hpw).trans
      (setIntegral_le_integral hint_rhs (ae_of_all _ fun _ ↦
        add_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
          (mul_nonneg hδ (dpGeomSum_nonneg ε k))))
    have huniv : ∫ w, (Real.exp ((k : ℝ) * ε) * (A (fstMap w)).real Ej +
          δ * dpGeomSum ε k) ∂jointMeas =
        Real.exp ((k : ℝ) * ε) * (∫ z, (A z).real Ej ∂(sampleMeasure P₀ n)) +
          δ * dpGeomSum ε k := by
      rw [integral_add (hint_fst.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul,
        ← hPi_fst, integral_map hfst_m.aemeasurable hAm.aestronglyMeasurable]
    linarith
  have hbad : ∫ w in Gᶜ, (A (sndMap w)).real Ej ∂jointMeas ≤ (n : ℝ) * τ / ((k : ℝ) + 1) := by
    have hle_meas : ∫ w in Gᶜ, (A (sndMap w)).real Ej ∂jointMeas ≤ jointMeas.real Gᶜ :=
      (setIntegral_mono_on hint_snd.integrableOn (integrable_const _).integrableOn hG_m.compl
        fun _ _ ↦ measureReal_le_one).trans_eq (by simp [smul_eq_mul])
    have hmarkov : ((k : ℝ) + 1) * jointMeas.real Gᶜ ≤ ∫ w, disCount w ∂jointMeas := by
      have h1 : ((k : ℝ) + 1) * jointMeas.real Gᶜ = ∫ _ in Gᶜ, ((k : ℝ) + 1) ∂jointMeas := by
        simp [smul_eq_mul, mul_comm]
      have h2 := setIntegral_mono_on (integrable_const _).integrableOn hint_dc.integrableOn
        hG_m.compl fun w hw ↦ by
          have hnat : k + 1 ≤ hammingDist (sndMap w) (fstMap w) := by
            exact_mod_cast show (k : ℝ) < (hammingDist (sndMap w) (fstMap w) : ℝ) by
              rw [← hdisCount_eq w]; exact lt_of_not_ge hw
          have h3 : ((k + 1 : ℕ) : ℝ) ≤ disCount w := by rw [hdisCount_eq w]; exact_mod_cast hnat
          push_cast at h3; exact h3
      exact h1 ▸ h2.trans (setIntegral_le_integral hint_dc
        (ae_of_all _ fun w ↦ by rw [hdisCount_eq w]; exact Nat.cast_nonneg _))
    have hint_eval : ∀ i : Fin n,
        ∫ w, diagCompl.indicator (fun _ ↦ (1 : ℝ)) (w i) ∂jointMeas = πj.real diagCompl :=
      fun i ↦ by
        have hmp : MeasurePreserving (Function.eval i) jointMeas πj :=
          MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ πj) i
        have hsm : StronglyMeasurable (diagCompl.indicator (fun _ ↦ (1 : ℝ))) :=
          ((measurable_const (a := (1 : ℝ))).indicator hdiag_m).stronglyMeasurable
        calc ∫ w, diagCompl.indicator (fun _ ↦ (1 : ℝ)) (w i) ∂jointMeas
            = ∫ p, diagCompl.indicator (fun _ ↦ (1 : ℝ)) p
                ∂(jointMeas.map (Function.eval i)) :=
              (integral_map (measurable_pi_apply i).aemeasurable hsm.aestronglyMeasurable).symm
          _ = ∫ p, diagCompl.indicator (fun _ ↦ (1 : ℝ)) p ∂πj := by rw [hmp.map_eq]
          _ = πj.real diagCompl := by
              rw [integral_indicator hdiag_m, integral_const, smul_eq_mul, mul_one,
                measureReal_def, Measure.restrict_apply_univ, measureReal_def]
    have hdc_int : ∫ w, disCount w ∂jointMeas = (n : ℝ) * πj.real diagCompl := by
      rw [show disCount = fun w ↦ ∑ i : Fin n, diagCompl.indicator (fun _ ↦ (1 : ℝ)) (w i)
        from rfl, integral_finsetSum Finset.univ fun i _ ↦ hint_ind i]
      simp [hint_eval]
    have hπ_le : πj.real diagCompl ≤ τ := by
      have htv := two_mul_dobrushinCoupling_real_compl_diagonal (μ := P₀) (ν := Pj) (by simp)
      change 2 * πj.real diagCompl = MeasureTheory.tvDist P₀ Pj at htv; linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmeas_le : jointMeas.real Gᶜ ≤ (n : ℝ) * τ / ((k : ℝ) + 1) := by
      rw [le_div_iff₀ hk1_pos]
      calc jointMeas.real Gᶜ * ((k : ℝ) + 1) = ((k : ℝ) + 1) * jointMeas.real Gᶜ := mul_comm _ _
        _ ≤ (n : ℝ) * πj.real diagCompl := hmarkov.trans_eq hdc_int
        _ ≤ (n : ℝ) * τ := mul_le_mul_of_nonneg_left hπ_le (Nat.cast_nonneg n)
    exact hle_meas.trans hmeas_le
  linarith

/-- **Multi-hypothesis DP coupling lower-bound inequality**: given $P_0$, a nonempty finite family
$(P_j)_{j \in I}$ with $\mathrm{tvDist}(P_0, P_j) \le 2\tau$, an $(\varepsilon, \delta)$-DP
Markov kernel $A$ ($\varepsilon, \delta \ge 0$), pairwise disjoint measurable $(E_j)_{j \in I}$, and
any $k \in \mathbb{N}$,
$$\frac{1}{|I|} \sum_{j \in I} \int A(z)(E_j)\, dP_j^{\otimes n}(z) \le
\frac{e^{k\varepsilon}}{|I|} + \delta \sum_{i=0}^{k-1} e^{i\varepsilon} +
\frac{n \tau}{k + 1}.$$ -/
theorem IsDifferentiallyPrivate.avg_lintegral_measureReal_le_of_tvDist
    {Z Y ι : Type*} [MeasurableSpace Z] [MeasurableEq Z] [MeasurableSpace Y]
    {n : ℕ} {P₀ : Measure Z} [IsProbabilityMeasure P₀]
    {P : ι → Measure Z} {I : Finset ι} (hI : I.Nonempty)
    (hP : ∀ j ∈ I, IsProbabilityMeasure (P j))
    {A : Kernel (Fin n → Z) Y} [IsMarkovKernel A] {ε δ : ℝ}
    (hA : IsDifferentiallyPrivate (fun z ↦ A z) ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {E : ι → Set Y} (hE_meas : ∀ j ∈ I, MeasurableSet (E j))
    (hE_disj : Set.PairwiseDisjoint (I : Set ι) E)
    (k : ℕ) {τ : ℝ} (hτ : ∀ j ∈ I, MeasureTheory.tvDist P₀ (P j) ≤ 2 * τ) :
    (∑ j ∈ I, ∫ z, (A z).real (E j) ∂(sampleMeasure (P j) n)) / I.card ≤
      Real.exp ((k : ℝ) * ε) / I.card + δ * dpGeomSum ε k + (n : ℝ) * τ / ((k : ℝ) + 1) := by
  have hint_fam : ∀ j ∈ I, Integrable (fun z ↦ (A z).real (E j)) (sampleMeasure P₀ n) :=
    fun j hj ↦ integrable_bound_one (sampleMeasure P₀ n)
      (((Measure.measurable_coe (hE_meas j hj)).comp A.measurable).ennreal_toReal)
      fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  have hsum_P₀ : ∑ j ∈ I, ∫ z, (A z).real (E j) ∂(sampleMeasure P₀ n) ≤ 1 := by
    rw [← integral_finsetSum I hint_fam]
    have hle1 : ∀ z, (∑ j ∈ I, (A z).real (E j)) ≤ 1 := fun z ↦ by
      rw [← measureReal_biUnion_finset hE_disj hE_meas (fun j _ ↦ measure_ne_top (A z) _)]
      exact measureReal_le_one
    exact (integral_mono (integrable_finsetSum I hint_fam) (integrable_const _) hle1).trans_eq
      (by simp [smul_eq_mul])
  have hsum_all : ∑ j ∈ I, ∫ z, (A z).real (E j) ∂(sampleMeasure (P j) n) ≤
      Real.exp ((k : ℝ) * ε) +
        (I.card : ℝ) * (δ * dpGeomSum ε k + (n : ℝ) * τ / ((k : ℝ) + 1)) := by
    calc ∑ j ∈ I, ∫ z, (A z).real (E j) ∂(sampleMeasure (P j) n)
        ≤ ∑ j ∈ I, (Real.exp ((k : ℝ) * ε) * (∫ z, (A z).real (E j) ∂(sampleMeasure P₀ n)) +
            (δ * dpGeomSum ε k + (n : ℝ) * τ / ((k : ℝ) + 1))) :=
          Finset.sum_le_sum fun j hj ↦ by
            have := hP j hj
            linarith [avg_lintegral_single_term_le P₀ (P j) hA hε hδ (hE_meas j hj) k (hτ j hj)]
      _ = Real.exp ((k : ℝ) * ε) * (∑ j ∈ I, ∫ z, (A z).real (E j) ∂(sampleMeasure P₀ n)) +
            (I.card : ℝ) * (δ * dpGeomSum ε k + (n : ℝ) * τ / ((k : ℝ) + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp ((k : ℝ) * ε) * 1 +
            (I.card : ℝ) * (δ * dpGeomSum ε k + (n : ℝ) * τ / ((k : ℝ) + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_P₀ (Real.exp_pos _).le) le_rfl
      _ = Real.exp ((k : ℝ) * ε) +
            (I.card : ℝ) * (δ * dpGeomSum ε k + (n : ℝ) * τ / ((k : ℝ) + 1)) := by ring
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  rw [div_le_iff₀ hcard_pos]
  calc ∑ j ∈ I, ∫ z, (A z).real (E j) ∂(sampleMeasure (P j) n)
      ≤ Real.exp ((k : ℝ) * ε) +
          (I.card : ℝ) * (δ * dpGeomSum ε k + (n : ℝ) * τ / ((k : ℝ) + 1)) := hsum_all
    _ = (Real.exp ((k : ℝ) * ε) / (I.card : ℝ) + δ * dpGeomSum ε k +
          (n : ℝ) * τ / ((k : ℝ) + 1)) * (I.card : ℝ) := by field_simp [hcard_pos.ne']; ring

end GeometricGroupPrivacy

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Three-sample Boolean majority vote query on `Fin 3 → Bool`. -/
@[expose] def boolMajority3 (z : Fin 3 → Bool) : Bool :=
  (z 0 && z 1) || (z 0 && z 2) || (z 1 && z 2)

/-- Non-constant sub-distance score for `boolMajority3`. -/
@[expose] def boolMajority3SubDist (z : Fin 3 → Bool) : ℝ :=
  if z 0 = z 1 ∧ z 1 = z 2 then 1 else 0

/-- Positive witness: `boolMajority3SubDist` is a sub-distance for `boolMajority3`. -/
lemma isSubDistance_boolMajority3SubDist :
    IsSubDistance boolMajority3SubDist boolMajority3 := by
  refine ⟨fun z ↦ ?_, fun z hz ↦ ?_, fun z w _ ↦ ?_⟩
  · dsimp [boolMajority3SubDist]; split_ifs <;> norm_num
  · rw [mem_stableRegion_iff]; intro w hAdj; rw [adjacentDatasets_iff] at hAdj
    obtain ⟨i₀, hEq⟩ := hAdj
    have hconst : z 0 = z 1 ∧ z 1 = z 2 := by
      by_contra hnot; simp only [boolMajority3SubDist, hnot, ↓reduceIte, lt_self_iff_false] at hz
    have h012 : (w 0 = z 0 ∧ w 1 = z 1 ∨ w 0 = z 0 ∧ w 2 = z 2 ∨ w 1 = z 1 ∧ w 2 = z 2) →
        boolMajority3 w = boolMajority3 z := fun hpair ↦ by
      rcases hpair with ⟨hw0, hw1⟩ | ⟨hw0, hw2⟩ | ⟨hw1, hw2⟩
      · cases h0 : z 0 <;> simp [boolMajority3, h0, ← hconst.1, ← hconst.2, hw0, hw1]
      · cases h0 : z 0 <;> simp [boolMajority3, h0, ← hconst.1, ← hconst.2, hw0, hw2]
      · cases h0 : z 0 <;> simp [boolMajority3, h0, ← hconst.1, ← hconst.2, hw1, hw2]
    fin_cases i₀
    · exact h012 (Or.inr (Or.inr ⟨(hEq 1 (by decide)).symm, (hEq 2 (by decide)).symm⟩))
    · exact h012 (Or.inr (Or.inl ⟨(hEq 0 (by decide)).symm, (hEq 2 (by decide)).symm⟩))
    · exact h012 (Or.inl ⟨(hEq 0 (by decide)).symm, (hEq 1 (by decide)).symm⟩)
  · dsimp [boolMajority3SubDist]; split_ifs <;> norm_num

/-- Non-constancy witness for `boolMajority3SubDist`. -/
lemma boolMajority3SubDist_ne :
    boolMajority3SubDist (fun _ ↦ true) ≠ boolMajority3SubDist ![true, true, false] := by
  simp [boolMajority3SubDist]

/-- Positive DP witness: saturated PTR on `boolMajority3` with `boolMajority3SubDist`. -/
theorem isDifferentiallyPrivate_saturatedPtr_boolMajority3 {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    IsDifferentiallyPrivate (saturatedPtr boolMajority3 boolMajority3SubDist ε δ) ε δ :=
  isDifferentiallyPrivate_saturatedPtr boolMajority3 boolMajority3SubDist hε hδ₀ hδ₁
    isSubDistance_boolMajority3SubDist

/-- Concrete threshold bound witness at $(\varepsilon, \delta) = (1, 1 / 16)$. -/
lemma saturatedPtrIndex_one_one_sixteenth_le :
    (saturatedPtrIndex 1 (1 / 16) : ℝ) ≤ 4 * Real.log 16 := by
  simpa using saturatedPtrIndex_le_four_div_mul_log (ε := 1) (δ := 1 / 16)
    zero_lt_one le_rfl (by norm_num) (by norm_num)

/-- Concrete exact saturation witness: `saturatedPtrIndex 1 (1 / 16) = 5`. -/
lemma saturatedPtrIndex_one_one_sixteenth_eq_five :
    saturatedPtrIndex 1 (1 / 16) = 5 := by
  have he_lo : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7183 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hen_lo : (0.3678 : ℝ) < Real.exp (-1) := lt_trans (by norm_num) Real.exp_neg_one_gt_d9
  have hen_hi : Real.exp (-1) < (0.3679 : ℝ) := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
  have hq0 : saturatedPtrProb 1 (1 / 16) 0 = 1 / 16 := rfl
  have hq1_lo : (0.2323 : ℝ) < saturatedPtrProb 1 (1 / 16) 1 := by
    rw [saturatedPtrProb_succ, hq0]; refine lt_min (by norm_num) (lt_min ?_ ?_) <;> nlinarith
  have hq1_hi : saturatedPtrProb 1 (1 / 16) 1 < (0.2325 : ℝ) := by
    rw [saturatedPtrProb_succ, hq0]
    exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by nlinarith))
  have hq2_lo : (0.6939 : ℝ) < saturatedPtrProb 1 (1 / 16) 2 := by
    rw [saturatedPtrProb_succ]; refine lt_min (by norm_num) (lt_min ?_ ?_) <;> nlinarith
  have hq2_hi : saturatedPtrProb 1 (1 / 16) 2 < (0.6946 : ℝ) := by
    rw [saturatedPtrProb_succ]
    exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by nlinarith))
  have hq3_lo : (0.9102 : ℝ) < saturatedPtrProb 1 (1 / 16) 3 := by
    rw [saturatedPtrProb_succ]; refine lt_min (by norm_num) (lt_min ?_ ?_) <;> nlinarith
  have hq3_hi : saturatedPtrProb 1 (1 / 16) 3 < (0.9107 : ℝ) := by
    rw [saturatedPtrProb_succ]
    exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by nlinarith))
  have hq4_lo : (0.9899 : ℝ) < saturatedPtrProb 1 (1 / 16) 4 := by
    rw [saturatedPtrProb_succ]; refine lt_min (by norm_num) (lt_min ?_ ?_) <;> nlinarith
  have hq4_lt : saturatedPtrProb 1 (1 / 16) 4 < 1 := by
    rw [saturatedPtrProb_succ]
    exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by nlinarith))
  have hq5 : saturatedPtrProb 1 (1 / 16) 5 = 1 :=
    (saturatedPtrProb_succ_eq_one_iff zero_le_one
      (saturatedPtrProb_nonneg zero_le_one (by norm_num) 4)).mpr (by linarith)
  have hle5 := saturatedPtrIndex_min zero_lt_one (by norm_num) (by norm_num) hq5
  have hge5 : 5 ≤ saturatedPtrIndex 1 (1 / 16) := by
    by_contra hlt; push Not at hlt
    have h1 := saturatedPtrProb_eq_one_of_saturatedPtrIndex_le zero_lt_one
      (by norm_num) (by norm_num) (Nat.lt_succ_iff.mp hlt)
    linarith
  omega

/-- Negative witness for stability-region failure on `Fin 2 → Bool`. -/
lemma not_isSubDistance_const_one :
    ¬ IsSubDistance (fun _ : Fin 2 → Bool ↦ (1 : ℝ)) (fun z : Fin 2 → Bool ↦ z 0) := by
  intro h
  have heq := h.eq_of_pos (adjacentDatasets_update (fun _ : Fin 2 ↦ true) 0 false) zero_lt_one
  simp at heq

/-- Negative witness for $1$-Lipschitz failure on `Fin 2 → Bool`. -/
lemma not_isSubDistance_jump_two :
    ¬ IsSubDistance (fun z : Fin 2 → Bool ↦ if z 0 then (2 : ℝ) else 0)
      (fun _ : Fin 2 → Bool ↦ true) := by
  intro h
  have hlip := h.abs_sub_le_one (adjacentDatasets_update (fun _ : Fin 2 ↦ true) 0 false)
  simp at hlip

end Witnesses

end InformationTheory
