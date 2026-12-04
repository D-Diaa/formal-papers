module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.AlgebraicTopology.PersistentHomology.EulerCharacteristicTransform.CWCurveParam

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PaperLib.AlgebraicTopology.PersistentHomology.EulerCharacteristicTransform.CurveVariation

/-!
# One-Dimensional Euler Characteristic Transform Stability (Marsh–Beers)

Formalizes the Marsh–Beers sup-$L^1$ ECT norm and distance (`ectNorm`, `ectDist`), the
Marsh–Beers metric (`marshBeersDist`) on $C^r$ constant-speed cellular parametrizations of a
finite one-dimensional CW schema, the curvature-dependent stability modulus
(`marshBeersModulus`), and the deterministic one-dimensional ECT stability theorem
(`marshBeers_ect_dist_le`).

## Main declarations

- `PaperLib.AlgebraicTopology.ectNorm`, `PaperLib.AlgebraicTopology.ectNorm_def`,
  `PaperLib.AlgebraicTopology.ectDist`, `PaperLib.AlgebraicTopology.ectDist_def`,
  `PaperLib.AlgebraicTopology.ectDist_nonneg`, `PaperLib.AlgebraicTopology.ectDist_symm`
- `PaperLib.AlgebraicTopology.marshBeersDist`, `PaperLib.AlgebraicTopology.marshBeersDist_def`
- `PaperLib.AlgebraicTopology.marshBeersSubdivCount`,
  `PaperLib.AlgebraicTopology.marshBeersEdgeTerm`,
  `PaperLib.AlgebraicTopology.marshBeersModulus`,
  `PaperLib.AlgebraicTopology.marshBeersModulus_nonneg`,
  `PaperLib.AlgebraicTopology.marshBeersModulus_pos`
- `PaperLib.AlgebraicTopology.marshBeers_ect_dist_le`,
  `PaperLib.AlgebraicTopology.marshBeers_ect_dist_le_zero_curvature`
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PaperLib.AlgebraicTopology

/-! ### 1. Marsh–Beers ECT Norm and Metric -/

/-- The Marsh–Beers sup-$L^1$ norm on `𝕊^{d-1} × [-a, a]`:
`‖f‖ = sup_{v ∈ 𝕊^{d-1}} ∫_{-a}^{a} |f(v, t)| dt`. -/
@[expose]
noncomputable def ectNorm {d : ℕ} (a : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℤ) : ℝ :=
  ⨆ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    ∫ t in Icc (-a) a, |(f v t : ℝ)|

/-- Definitional unfolding of `ectNorm`. -/
theorem ectNorm_def {d : ℕ} (a : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℤ) :
    ectNorm a f =
      ⨆ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∫ t in Icc (-a) a, |(f v t : ℝ)| :=
  rfl

/-- The `ectNorm` of the zero function vanishes. -/
@[simp]
theorem ectNorm_zero {d : ℕ} (a : ℝ) : ectNorm (d := d) a 0 = 0 := by
  simp [ectNorm_def]

/-- `ectNorm` is invariant under negation. -/
@[simp]
theorem ectNorm_neg {d : ℕ} (a : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℤ) :
    ectNorm a (-f) = ectNorm a f := by
  simp only [ectNorm_def, Pi.neg_apply, Int.cast_neg, abs_neg]

/-- The Marsh–Beers ECT distance `‖ECT_X - ECT_Y‖` on `𝕊^{d-1} × [-a, a]`. -/
@[expose]
noncomputable def ectDist {d : ℕ} (a : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ectNorm a (fun v t ↦ eulerCharacteristicTransform X v t - eulerCharacteristicTransform Y v t)

/-- Definitional unfolding of `ectDist`. -/
theorem ectDist_def {d : ℕ} (a : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    ectDist a X Y =
      ⨆ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∫ t in Icc (-a) a,
          |((eulerCharacteristicTransform X v t - eulerCharacteristicTransform Y v t : ℤ) : ℝ)| :=
  rfl

/-- `ectDist a X X` vanishes. -/
@[simp]
theorem ectDist_self {d : ℕ} (a : ℝ) (X : Set (EuclideanSpace ℝ (Fin d))) :
    ectDist a X X = 0 := by
  simp [ectDist_def]

/-- `ectDist a X Y` is always nonnegative. -/
theorem ectDist_nonneg {d : ℕ} (a : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ ectDist a X Y := by
  rw [ectDist_def]
  rcases (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).eq_empty_or_nonempty with
    hemp | ⟨v₀, hv₀⟩
  · simp [hemp]
  · have hv₀' : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₀
    let F : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
      ⨆ (_ : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        ∫ t in Icc (-a) a,
          |((eulerCharacteristicTransform X v t - eulerCharacteristicTransform Y v t : ℤ) : ℝ)|
    have hmem : F v₀ ∈ Set.range F := ⟨v₀, rfl⟩
    by_cases hbdd : BddAbove (Set.range F)
    · have hv0_eq : F v₀ = ∫ t in Icc (-a) a,
          |((eulerCharacteristicTransform X v₀ t - eulerCharacteristicTransform Y v₀ t : ℤ) : ℝ)| :=
        by simp [F, hv₀']
      exact (integral_nonneg fun _ ↦ abs_nonneg _).trans (hv0_eq ▸ le_csSup hbdd hmem)
    · rw [iSup, Real.sSup_of_not_bddAbove hbdd]

/-- `ectDist a X Y` is symmetric in `X` and `Y`. -/
theorem ectDist_symm {d : ℕ} (a : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    ectDist a X Y = ectDist a Y X := by
  simp only [ectDist_def]
  refine iSup_congr fun v ↦ iSup_congr fun _ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  push_cast
  exact abs_sub_comm _ _

/-- The Marsh–Beers metric `d_{Z^*}(X, Y)` on `C^r` embedded shapes `X, Y ⊆ ℝ^d` of schema `Z`:
the infimum of `CWParam1D.dist ϕX ϕY` over compatible parametrizations `ϕX` of `X` and `ϕY` of
`Y`. -/
@[expose]
noncomputable def marshBeersDist {V Λ : Type*}
    (Z : CWSchema1D V Λ) (d : ℕ) (r : WithTop ℕ∞)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf {δ : ℝ | ∃ (ϕX ϕY : CWParam1D Z d r), ϕX.image = X ∧ ϕY.image = Y ∧ ϕX.dist ϕY = δ}

/-- Definitional unfolding of `marshBeersDist`. -/
theorem marshBeersDist_def {V Λ : Type*}
    (Z : CWSchema1D V Λ) (d : ℕ) (r : WithTop ℕ∞)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    marshBeersDist Z d r X Y =
      sInf {δ : ℝ | ∃ (ϕX ϕY : CWParam1D Z d r), ϕX.image = X ∧ ϕY.image = Y ∧ ϕX.dist ϕY = δ} :=
  rfl

/-! ### 2. Stability Modulus and Deterministic Stability Theorem -/

/-- Number of uniform subdivisions `n_λ ≥ 1` on a one-cell of arc length `L` and curvature bound
`M` at threshold `ε > 0`. -/
@[expose]
noncomputable def marshBeersSubdivCount (M L ε : ℝ) : ℕ :=
  max 1 (max ⌈((M ^ 2 * L ^ 3) / (24 * ε)) ^ ((1 : ℝ) / 3)⌉₊ ⌈L * M / Real.pi⌉₊)

/-- At zero curvature bound `M = 0`, `marshBeersSubdivCount 0 L ε` equals `1`. -/
@[simp]
theorem marshBeersSubdivCount_zero_left (L ε : ℝ) :
    marshBeersSubdivCount 0 L ε = 1 := by
  simp [marshBeersSubdivCount]

/-- Per-edge contribution `G_λ(ε)` in the Marsh–Beers stability modulus. -/
@[expose]
noncomputable def marshBeersEdgeTerm (M L ε : ℝ) : ℝ :=
  let n : ℝ := marshBeersSubdivCount M L ε
  if L / n > 2 * ε then 8 * Real.sqrt (L * n * ε) + n * ε else 11 * n * ε

/-- The Marsh–Beers deterministic stability modulus
`Φ_{MB}(ε) = |Z_0| ε + ∑_{λ ∈ Λ} G_λ(ε)`. -/
@[expose]
noncomputable def marshBeersModulus {V Λ : Type*} [Fintype V] [Fintype Λ]
    (_Z : CWSchema1D V Λ) (M : ℝ) (L : Λ → ℝ) (ε : ℝ) : ℝ :=
  (Fintype.card V : ℝ) * ε + ∑ l : Λ, marshBeersEdgeTerm M (L l) ε

/-- Definitional unfolding of `marshBeersModulus`. -/
theorem marshBeersModulus_def {V Λ : Type*} [Fintype V] [Fintype Λ]
    (Z : CWSchema1D V Λ) (M : ℝ) (L : Λ → ℝ) (ε : ℝ) :
    marshBeersModulus Z M L ε =
      (Fintype.card V : ℝ) * ε + ∑ l : Λ, marshBeersEdgeTerm M (L l) ε :=
  rfl

/-- `marshBeersModulus Z M L ε` is nonnegative whenever `0 ≤ ε`. -/
theorem marshBeersModulus_nonneg {V Λ : Type*} [Fintype V] [Fintype Λ]
    (Z : CWSchema1D V Λ) (M : ℝ) (L : Λ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ marshBeersModulus Z M L ε := by
  refine add_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ ?_)
  dsimp only [marshBeersEdgeTerm]
  split_ifs <;> positivity

section StabilityProof

private lemma integrable_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_Icc_abs_indicator_le_sub_le {a c₁ c₂ : ℝ} :
    ∫ t in Icc (-a) a,
      |(if c₁ ≤ t then (1 : ℝ) else 0) - (if c₂ ≤ t then (1 : ℝ) else 0)| ≤ |c₁ - c₂| := by
  let g (t : ℝ) : ℝ := |(if c₁ ≤ t then (1 : ℝ) else 0) - (if c₂ ≤ t then (1 : ℝ) else 0)|
  have hg_eq : g = (Ico (min c₁ c₂) (max c₁ c₂)).indicator (1 : ℝ → ℝ) := by
    ext t
    simp only [g, Set.indicator_apply, mem_Ico, Pi.one_apply]
    rcases le_total c₁ c₂ with h12 | h21
    · rw [min_eq_left h12, max_eq_right h12]
      by_cases h1 : c₁ ≤ t <;> by_cases h2 : c₂ ≤ t <;> simp [h1, h2]; linarith
    · rw [min_eq_right h21, max_eq_left h21]
      by_cases h1 : c₁ ≤ t <;> by_cases h2 : c₂ ≤ t <;> simp [h1, h2]; linarith
  have hint_g : Integrable g volume := by
    rw [hg_eq]
    exact ((integrableOn_const measure_Ico_lt_top.ne).integrable_indicator
      measurableSet_Ico)
  calc
    ∫ t in Icc (-a) a, g t ≤ ∫ t : ℝ, g t :=
      setIntegral_le_integral hint_g (.of_forall fun _ ↦ abs_nonneg _)
    _ = |c₁ - c₂| := by
      rw [hg_eq, integral_indicator measurableSet_Ico]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max)]
      rcases le_total c₁ c₂ with h12 | h21
      · rw [min_eq_left h12, max_eq_right h12, abs_of_nonpos (sub_nonpos.mpr h12), neg_sub]
      · rw [min_eq_right h21, max_eq_left h21, abs_of_nonneg (sub_nonneg.mpr h21)]

private lemma chord_indicator_sub_endpoints_eq {a b t : ℝ} (hta : t ≠ a) (htb : t ≠ b) :
    (Icc (min a b) (max a b)).indicator (1 : ℝ → ℝ) t -
      (if a ≤ t then (1 : ℝ) else 0) - (if b ≤ t then (1 : ℝ) else 0) =
      -(2 : ℝ) * (if max a b ≤ t then (1 : ℝ) else 0) := by
  simp only [Set.indicator_apply, mem_Icc, Pi.one_apply]
  by_cases ha : a ≤ t <;> by_cases hb : b ≤ t
  · have ha' : a < t := lt_of_le_of_ne ha hta.symm
    have hb' : b < t := lt_of_le_of_ne hb htb.symm
    simp [ha, hb, not_le.mpr (max_lt ha' hb'), max_le ha hb]
    ring
  · have hb' : t < b := lt_of_not_ge hb
    simp [ha, hb, min_le_of_left_le ha, hb'.le.trans (le_max_right a b),
      not_le.mpr (hb'.trans_le (le_max_right a b))]
  · have ha' : t < a := lt_of_not_ge ha
    simp [ha, hb, min_le_of_right_le hb, ha'.le.trans (le_max_left a b),
      not_le.mpr (ha'.trans_le (le_max_left a b))]
  · have ha' : t < a := lt_of_not_ge ha
    have hb' : t < b := lt_of_not_ge hb
    simp [ha, hb, not_le.mpr (lt_min ha' hb'),
      not_le.mpr (ha'.trans_le (le_max_left a b))]

private lemma ncard_levelSet_subdiv {f : ℝ → ℝ} (n : ℕ) (hn : 1 ≤ n) {t : ℝ}
    (hfin : (Icc (0 : ℝ) 1 ∩ f ⁻¹' {t}).Finite)
    (ht : ∀ j : Fin (n + 1), f ((j : ℝ) / (n : ℝ)) ≠ t) :
    ((Icc (0 : ℝ) 1 ∩ f ⁻¹' {t}).ncard : ℝ) =
      ∑ j ∈ Finset.range n,
        ((Icc ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ)) ∩ f ⁻¹' {t}).ncard : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let u (k : ℕ) : ℝ := (k : ℝ) / (n : ℝ)
  have hu0 : u 0 = 0 := by simp [u]
  have hun : u n = 1 := div_self hn_pos.ne'
  have hu_strict : StrictMono u := fun i j hij ↦
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hn_pos
  have h_eq : ∀ m ≤ n,
      ((Icc (0 : ℝ) (u m) ∩ f ⁻¹' {t}).ncard : ℝ) =
        ∑ j ∈ Finset.range m, ((Icc (u j) (u (j + 1)) ∩ f ⁻¹' {t}).ncard : ℝ) := by
    intro m hm
    induction m with
    | zero =>
      have hemp : Icc (0 : ℝ) (u 0) ∩ f ⁻¹' {t} = ∅ := by
        ext x
        simp only [hu0, mem_inter_iff, mem_Icc, mem_preimage, mem_singleton_iff,
          mem_empty_iff_false, iff_false, not_and]
        intro hx0 hfx
        have hx_eq : x = 0 := le_antisymm hx0.2 hx0.1
        exact ht ⟨0, Nat.succ_pos n⟩ (by simpa [hx_eq] using hfx)
      simp [hemp]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
      have hsub_u : u k ≤ u (k + 1) := (hu_strict (Nat.lt_succ_self k)).le
      have hu_k_nonneg : 0 ≤ u k := hu0 ▸ (hu_strict.monotone (Nat.zero_le k))
      have hu_k1_le_one : u (k + 1) ≤ 1 := hun ▸ (hu_strict.monotone hm)
      have hunion : Icc (0 : ℝ) (u (k + 1)) ∩ f ⁻¹' {t} =
          (Icc (0 : ℝ) (u k) ∩ f ⁻¹' {t}) ∪ (Icc (u k) (u (k + 1)) ∩ f ⁻¹' {t}) := by
        rw [← union_inter_distrib_right, Icc_union_Icc_eq_Icc hu_k_nonneg hsub_u]
      have hdisj : Disjoint (Icc (0 : ℝ) (u k) ∩ f ⁻¹' {t})
          (Icc (u k) (u (k + 1)) ∩ f ⁻¹' {t}) := by
        refine disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        have hxeq : x = u k := le_antisymm hx1.1.2 hx2.1.1
        exact ht ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ (by simpa [u, hxeq] using hx1.2)
      have hfin1 : (Icc (0 : ℝ) (u k) ∩ f ⁻¹' {t}).Finite :=
        hfin.subset (inter_subset_inter_left _ (Icc_subset_Icc_right (hsub_u.trans hu_k1_le_one)))
      have hfin2 : (Icc (u k) (u (k + 1)) ∩ f ⁻¹' {t}).Finite :=
        hfin.subset (inter_subset_inter_left _ (Icc_subset_Icc hu_k_nonneg hu_k1_le_one))
      rw [hunion, Set.ncard_union_eq hdisj hfin1 hfin2, Nat.cast_add]
  simpa [u, hun] using h_eq n le_rfl

private lemma abs_max_sub_max_le (a₁ b₁ a₂ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rw [abs_le]
  constructor
  · have h1 : a₂ ≤ a₁ + |a₁ - a₂| := by
      have h := neg_le_abs (a₁ - a₂)
      linarith
    have h2 : b₂ ≤ b₁ + |b₁ - b₂| := by
      have h := neg_le_abs (b₁ - b₂)
      linarith
    have h3 : max a₂ b₂ ≤ max a₁ b₁ + max |a₁ - a₂| |b₁ - b₂| :=
      max_le (by linarith [h1, le_max_left a₁ b₁, le_max_left |a₁ - a₂| |b₁ - b₂|])
        (by linarith [h2, le_max_right a₁ b₁, le_max_right |a₁ - a₂| |b₁ - b₂|])
    linarith
  · have h1 : a₁ ≤ a₂ + |a₁ - a₂| := by
      have h := le_abs_self (a₁ - a₂)
      linarith
    have h2 : b₁ ≤ b₂ + |b₁ - b₂| := by
      have h := le_abs_self (b₁ - b₂)
      linarith
    have h3 : max a₁ b₁ ≤ max a₂ b₂ + max |a₁ - a₂| |b₁ - b₂| :=
      max_le (by linarith [h1, le_max_left a₂ b₂, le_max_left |a₁ - a₂| |b₁ - b₂|])
        (by linarith [h2, le_max_right a₂ b₂, le_max_right |a₁ - a₂| |b₁ - b₂|])
    linarith

private lemma marshBeersSubdivCount_pos (M L ε : ℝ) : 1 ≤ marshBeersSubdivCount M L ε :=
  le_max_left 1 _

private lemma marshBeersSubdivCount_cubic_le {M L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    M ^ 2 * (L / (marshBeersSubdivCount M L ε : ℝ)) ^ 3 / 24 ≤ ε := by
  set n : ℝ := (marshBeersSubdivCount M L ε : ℝ)
  have hn_pos : 0 < n := by
    have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (marshBeersSubdivCount_pos M L ε)
    linarith
  have hceil : ((M ^ 2 * L ^ 3) / (24 * ε)) ^ ((1 : ℝ) / 3) ≤ n := by
    have hle_nat : ⌈((M ^ 2 * L ^ 3) / (24 * ε)) ^ ((1 : ℝ) / 3)⌉₊ ≤ marshBeersSubdivCount M L ε :=
      (le_max_left _ _).trans (le_max_right 1 _)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hle_nat)
  have hbase_nn : 0 ≤ (M ^ 2 * L ^ 3) / (24 * ε) := by positivity
  have hpow : (M ^ 2 * L ^ 3) / (24 * ε) ≤ n ^ 3 := by
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hceil (by norm_num : (0 : ℝ) ≤ 3)
    rw [← Real.rpow_mul hbase_nn, show ((1 : ℝ) / 3) * 3 = 1 by norm_num, Real.rpow_one] at h3
    exact_mod_cast h3
  have h24ε : 0 < 24 * ε := by positivity
  have hn3 : 0 < n ^ 3 := by positivity
  rw [div_le_iff₀ h24ε] at hpow
  have hident : M ^ 2 * (L / n) ^ 3 / 24 = (M ^ 2 * L ^ 3) / (24 * n ^ 3) := by
    field_simp [hn_pos.ne']
  rw [hident, div_le_iff₀ (by positivity)]
  nlinarith

private lemma marshBeersEdgeBound_le {M L_X L_Y ε : ℝ} (hL_X : 0 < L_X)
    (hL_Y : 0 < L_Y) (hε : 0 < ε) (hL_diff : |L_X - L_Y| ≤ ε)
    {c_X c_Y : ℕ → ℝ}
    (hcY_le : ∀ j, c_Y j ≤ L_Y / (marshBeersSubdivCount M L_X ε : ℝ))
    (hcurv_X : ∀ j, L_X / (marshBeersSubdivCount M L_X ε : ℝ) - c_X j ≤
      M ^ 2 * (L_X / (marshBeersSubdivCount M L_X ε : ℝ)) ^ 3 / 24)
    (hchord_diff : ∀ j, c_X j - 2 * ε ≤ c_Y j) :
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range (marshBeersSubdivCount M L_X ε),
        ((L_X / (marshBeersSubdivCount M L_X ε : ℝ) - c_X j) +
          Real.sqrt (2 * (L_X / (marshBeersSubdivCount M L_X ε : ℝ)) *
            (L_X / (marshBeersSubdivCount M L_X ε : ℝ) - c_X j))) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (marshBeersSubdivCount M L_X ε),
        ((L_Y / (marshBeersSubdivCount M L_X ε : ℝ) - c_Y j) +
          Real.sqrt (2 * (L_Y / (marshBeersSubdivCount M L_X ε : ℝ)) *
            (L_Y / (marshBeersSubdivCount M L_X ε : ℝ) - c_Y j))) +
      (2 : ℝ) * (marshBeersSubdivCount M L_X ε : ℝ) * ε ≤
      marshBeersEdgeTerm M L_X ε := by
  set n : ℝ := (marshBeersSubdivCount M L_X ε : ℝ)
  have hn_ge_one : 1 ≤ n := Nat.one_le_cast.mpr (marshBeersSubdivCount_pos M L_X ε)
  have hn_pos : 0 < n := by linarith
  set ℓ_X : ℝ := L_X / n
  set ℓ_Y : ℝ := L_Y / n
  have _hℓX_pos : 0 < ℓ_X := div_pos hL_X hn_pos
  have _hℓY_pos : 0 < ℓ_Y := div_pos hL_Y hn_pos
  have hcub : M ^ 2 * ℓ_X ^ 3 / 24 ≤ ε := marshBeersSubdivCount_cubic_le hL_X hε
  have hLY_le : L_Y ≤ L_X + ε := by linarith [(abs_le.mp hL_diff).1]
  have hℓY_le : ℓ_Y ≤ ℓ_X + ε := by
    calc
      L_Y / n ≤ (L_X + ε) / n := div_le_div_of_nonneg_right hLY_le hn_pos.le
      _ = ℓ_X + ε / n := add_div L_X ε n
      _ ≤ ℓ_X + ε := by linarith [div_le_self hε.le hn_ge_one]
  have hsumX :
      ∑ j ∈ Finset.range (marshBeersSubdivCount M L_X ε),
        ((ℓ_X - c_X j) + Real.sqrt (2 * ℓ_X * (ℓ_X - c_X j))) ≤
      n * ε + Real.sqrt 2 * Real.sqrt (L_X * n * ε) := by
    have hterm : ∀ j ∈ Finset.range (marshBeersSubdivCount M L_X ε),
        (ℓ_X - c_X j) + Real.sqrt (2 * ℓ_X * (ℓ_X - c_X j)) ≤
          ε + Real.sqrt (2 * ℓ_X * ε) := by
      intro j _
      have hex : ℓ_X - c_X j ≤ ε := (hcurv_X j).trans hcub
      gcongr
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
    have hsqrt_id : n * Real.sqrt (2 * ℓ_X * ε) = Real.sqrt 2 * Real.sqrt (L_X * n * ε) := by
      have hsq : (n * Real.sqrt (2 * ℓ_X * ε)) ^ 2 =
          (Real.sqrt 2 * Real.sqrt (L_X * n * ε)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by positivity)]
        dsimp [ℓ_X]
        field_simp [hn_pos.ne']
      nlinarith [mul_nonneg hn_pos.le (Real.sqrt_nonneg (2 * ℓ_X * ε)),
        mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg (L_X * n * ε))]
    linarith
  have hsumY :
      ∑ j ∈ Finset.range (marshBeersSubdivCount M L_X ε),
        ((ℓ_Y - c_Y j) + Real.sqrt (2 * ℓ_Y * (ℓ_Y - c_Y j))) ≤
      4 * n * ε + 2 * n * Real.sqrt (2 * (ℓ_X + ε) * ε) := by
    have hterm : ∀ j ∈ Finset.range (marshBeersSubdivCount M L_X ε),
        (ℓ_Y - c_Y j) + Real.sqrt (2 * ℓ_Y * (ℓ_Y - c_Y j)) ≤
          4 * ε + 2 * Real.sqrt (2 * (ℓ_X + ε) * ε) := by
      intro j _
      have hexX : ℓ_X - c_X j ≤ ε := (hcurv_X j).trans hcub
      have _hℓY_sub : ℓ_Y ≤ ℓ_X + ε := hℓY_le
      have hexY : ℓ_Y - c_Y j ≤ 4 * ε := by linarith [hchord_diff j]
      have hdiff_nn : 0 ≤ ℓ_Y - c_Y j := sub_nonneg.mpr (hcY_le j)
      have hprod : 2 * ℓ_Y * (ℓ_Y - c_Y j) ≤ 4 * (2 * (ℓ_X + ε) * ε) := by
        have h1 : 2 * ℓ_Y * (ℓ_Y - c_Y j) ≤ 2 * (ℓ_X + ε) * (4 * ε) := by gcongr
        linarith
      have hsqrt_le : Real.sqrt (2 * ℓ_Y * (ℓ_Y - c_Y j)) ≤
          2 * Real.sqrt (2 * (ℓ_X + ε) * ε) := by
        refine (Real.sqrt_le_sqrt hprod).trans_eq ?_
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (2 * (ℓ_X + ε) * ε),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith [show n * (4 * ε + 2 * Real.sqrt (2 * (ℓ_X + ε) * ε)) =
      4 * n * ε + 2 * n * Real.sqrt (2 * (ℓ_X + ε) * ε) by ring]
  have hcomb :
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (marshBeersSubdivCount M L_X ε),
          ((ℓ_X - c_X j) + Real.sqrt (2 * ℓ_X * (ℓ_X - c_X j))) +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (marshBeersSubdivCount M L_X ε),
          ((ℓ_Y - c_Y j) + Real.sqrt (2 * ℓ_Y * (ℓ_Y - c_Y j))) +
        2 * n * ε ≤
      (9 / 2 : ℝ) * n * ε + (Real.sqrt 2 / 2) * Real.sqrt (L_X * n * ε) +
        n * Real.sqrt (2 * (ℓ_X + ε) * ε) := by
    linarith [hsumX, hsumY]
  dsimp only [marshBeersEdgeTerm]
  change (1 / 2 : ℝ) * ∑ j ∈ Finset.range (marshBeersSubdivCount M L_X ε),
      ((ℓ_X - c_X j) + Real.sqrt (2 * ℓ_X * (ℓ_X - c_X j))) +
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range (marshBeersSubdivCount M L_X ε),
      ((ℓ_Y - c_Y j) + Real.sqrt (2 * ℓ_Y * (ℓ_Y - c_Y j))) +
    2 * n * ε ≤ if ℓ_X > 2 * ε then 8 * Real.sqrt (L_X * n * ε) + n * ε else 11 * n * ε
  split_ifs with hcase
  · have _hℓ_plus : ℓ_X + ε ≤ (3 / 2 : ℝ) * ℓ_X := by linarith
    have hsqrt_Y_le : n * Real.sqrt (2 * (ℓ_X + ε) * ε) ≤
        Real.sqrt 3 * Real.sqrt (L_X * n * ε) := by
      have hprod : 2 * (ℓ_X + ε) * ε ≤ 3 * (ℓ_X * ε) := by nlinarith
      have hs := Real.sqrt_le_sqrt hprod
      have hsq : (n * Real.sqrt (3 * (ℓ_X * ε))) ^ 2 =
          (Real.sqrt 3 * Real.sqrt (L_X * n * ε)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (by positivity)]
        dsimp [ℓ_X]
        field_simp [hn_pos.ne']
      have hns : n * Real.sqrt (3 * (ℓ_X * ε)) = Real.sqrt 3 * Real.sqrt (L_X * n * ε) := by
        nlinarith [mul_nonneg hn_pos.le (Real.sqrt_nonneg (3 * (ℓ_X * ε))),
          mul_nonneg (Real.sqrt_nonneg 3) (Real.sqrt_nonneg (L_X * n * ε))]
      calc
        n * Real.sqrt (2 * (ℓ_X + ε) * ε) ≤ n * Real.sqrt (3 * (ℓ_X * ε)) :=
          mul_le_mul_of_nonneg_left hs hn_pos.le
        _ = Real.sqrt 3 * Real.sqrt (L_X * n * ε) := hns
    have hne_le_sqrt : n * ε ≤ Real.sqrt (L_X * n * ε) := by
      have hsq : (n * ε) ^ 2 ≤ (Real.sqrt (L_X * n * ε)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have h1 : 2 * ε * n < L_X := by
          calc
            2 * ε * n < ℓ_X * n := mul_lt_mul_of_pos_right hcase hn_pos
            _ = L_X := div_mul_cancel₀ L_X hn_pos.ne'
        have _h2 : (n * ε) ^ 2 ≤ 2 * ε * n * (n * ε) := by nlinarith
        nlinarith [mul_pos hn_pos hε]
      nlinarith [mul_nonneg hn_pos.le hε.le, Real.sqrt_nonneg (L_X * n * ε)]
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hsqrt3_le : Real.sqrt 3 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have h72 : (7 / 2 : ℝ) * n * ε ≤ (7 / 2 : ℝ) * Real.sqrt (L_X * n * ε) := by linarith
    have hcoef : (7 / 2 + Real.sqrt 2 / 2 + Real.sqrt 3) * Real.sqrt (L_X * n * ε) ≤
        8 * Real.sqrt (L_X * n * ε) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    linarith [hcomb, hsqrt_Y_le, h72, hcoef]
  · rw [gt_iff_lt, not_lt] at hcase
    have hsqrt1 : Real.sqrt (L_X * n * ε) ≤ 2 * n * ε := by
      have hsq : (Real.sqrt (L_X * n * ε)) ^ 2 ≤ (2 * n * ε) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have h1 : L_X ≤ 2 * ε * n := (div_le_iff₀ hn_pos).mp hcase
        nlinarith
      nlinarith [mul_nonneg hn_pos.le hε.le, Real.sqrt_nonneg (L_X * n * ε)]
    have hsqrt2 : Real.sqrt (2 * (ℓ_X + ε) * ε) ≤ 3 * ε := by
      have hsq : (Real.sqrt (2 * (ℓ_X + ε) * ε)) ^ 2 ≤ (3 * ε) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        nlinarith
      nlinarith [hε.le, Real.sqrt_nonneg (2 * (ℓ_X + ε) * ε)]
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hn_sqrt2 : n * Real.sqrt (2 * (ℓ_X + ε) * ε) ≤ 3 * n * ε := by
      nlinarith [mul_le_mul_of_nonneg_left hsqrt2 hn_pos.le]
    have hhalf_sqrt1 : (Real.sqrt 2 / 2) * Real.sqrt (L_X * n * ε) ≤ 2 * n * ε := by
      have h1 : (Real.sqrt 2 / 2) * Real.sqrt (L_X * n * ε) ≤ 1 * (2 * n * ε) := by
        gcongr
        linarith
      linarith
    linarith [hcomb, hn_sqrt2, hhalf_sqrt1, mul_nonneg hn_pos.le hε.le]

private lemma cwParam1D_dist_le_bounds {V Λ : Type*} [Finite V] [Finite Λ]
    {Z : CWSchema1D V Λ} {d : ℕ} {r : WithTop ℕ∞} (hr : 2 ≤ r) (ϕX ϕY : CWParam1D Z d r) :
    (∀ w : V, ‖ϕX.vertex w - ϕY.vertex w‖ ≤ ϕX.dist ϕY) ∧
      (∀ l : Λ, ∀ u ∈ Icc (0 : ℝ) 1, ‖ϕX.edge l u - ϕY.edge l u‖ ≤ ϕX.dist ϕY) ∧
      (∀ l : Λ, |ϕX.edgeSpeed l - ϕY.edgeSpeed l| ≤ ϕX.dist ϕY) := by
  have hr_ne : r ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : WithTop ℕ∞) < 2) hr)
  have hvbdd : BddAbove (Set.range fun w : V ↦ ‖ϕX.vertex w - ϕY.vertex w‖) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hebdd : ∀ l : Λ, BddAbove (Set.range fun u : ℝ ↦
      ⨆ (_ : u ∈ Icc (0 : ℝ) 1), ‖ϕX.edge l u - ϕY.edge l u‖) := by
    intro l
    refine ⟨ϕX.edgeSpeed l * 1 + ϕY.edgeSpeed l * 1 +
      ‖ϕX.vertex (Z.src l) - ϕY.vertex (Z.src l)‖, ?_⟩
    rintro _ ⟨u, rfl⟩
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · simp only [ciSup_pos hu]
      have hlipX := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
        ((ϕX.edge_contDiff l).differentiableOn hr_ne)
        (fun x hx ↦ (ϕX.edge_speed_eq l x hx).le)
        (left_mem_Icc.mpr zero_le_one) hu
      have hlipY := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
        ((ϕY.edge_contDiff l).differentiableOn hr_ne)
        (fun x hx ↦ (ϕY.edge_speed_eq l x hx).le)
        (left_mem_Icc.mpr zero_le_one) hu
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.1), sub_zero, ϕX.edge_zero] at hlipX
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.1), sub_zero, ϕY.edge_zero] at hlipY
      have h1 : ‖ϕX.edge l u - ϕY.edge l u‖ ≤
          ‖ϕX.edge l u - ϕX.vertex (Z.src l)‖ +
            ‖ϕX.vertex (Z.src l) - ϕY.vertex (Z.src l)‖ +
            ‖ϕY.edge l u - ϕY.vertex (Z.src l)‖ := by
        calc
          ‖ϕX.edge l u - ϕY.edge l u‖ =
              ‖(ϕX.edge l u - ϕX.vertex (Z.src l)) +
                (ϕX.vertex (Z.src l) - ϕY.vertex (Z.src l)) -
                (ϕY.edge l u - ϕY.vertex (Z.src l))‖ := by abel_nf
          _ ≤ ‖(ϕX.edge l u - ϕX.vertex (Z.src l)) +
                (ϕX.vertex (Z.src l) - ϕY.vertex (Z.src l))‖ +
                ‖ϕY.edge l u - ϕY.vertex (Z.src l)‖ := norm_sub_le _ _
          _ ≤ ‖ϕX.edge l u - ϕX.vertex (Z.src l)‖ +
                ‖ϕX.vertex (Z.src l) - ϕY.vertex (Z.src l)‖ +
                ‖ϕY.edge l u - ϕY.vertex (Z.src l)‖ := by gcongr; exact norm_add_le _ _
      nlinarith [ϕX.edgeSpeed_pos l, ϕY.edgeSpeed_pos l, hu.2]
    · simp only [hu, iSup_of_empty', Real.sSup_empty]
      have hspX : 0 ≤ ϕX.edgeSpeed l := (ϕX.edgeSpeed_pos l).le
      have hspY : 0 ≤ ϕY.edgeSpeed l := (ϕY.edgeSpeed_pos l).le
      have hnv : 0 ≤ ‖ϕX.vertex (Z.src l) - ϕY.vertex (Z.src l)‖ := norm_nonneg _
      linarith
  have hle_bdd : BddAbove (Set.range fun l : Λ ↦
      ⨆ u ∈ Icc (0 : ℝ) 1, ‖ϕX.edge l u - ϕY.edge l u‖) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hsp_bdd : BddAbove (Set.range fun l : Λ ↦ |ϕX.edgeSpeed l - ϕY.edgeSpeed l|) :=
    Set.Finite.bddAbove (Set.finite_range _)
  refine ⟨?_, ?_, ?_⟩
  · intro w
    exact (le_ciSup hvbdd w).trans ((le_max_left _ _).trans (le_max_left _ _))
  · intro l u hu
    have hmem : ‖ϕX.edge l u - ϕY.edge l u‖ ∈
        Set.range (fun u' : ℝ ↦ ⨆ (_ : u' ∈ Icc (0 : ℝ) 1), ‖ϕX.edge l u' - ϕY.edge l u'‖) :=
      ⟨u, ciSup_pos hu⟩
    have h1 : ‖ϕX.edge l u - ϕY.edge l u‖ ≤ ⨆ u' ∈ Icc (0 : ℝ) 1, ‖ϕX.edge l u' - ϕY.edge l u'‖ :=
      le_csSup (hebdd l) hmem
    exact h1.trans ((le_ciSup hle_bdd l).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · intro l
    exact (le_ciSup hsp_bdd l).trans (le_max_right _ _)

end StabilityProof

/-- **Marsh–Beers deterministic stability theorem (2026, Theorem 2).** Let `Z` be a finite
one-dimensional CW schema and `r ≥ 2`. If `ϕX, ϕY : CWParam1D Z d r` are compatible $C^r$
constant-speed cellular parametrizations with `ϕX` having curvature bounded by `M ≥ 0` and
`ϕX.dist ϕY < ε` (`ε > 0`), then
`ectDist a ϕX.image ϕY.image ≤ marshBeersModulus Z M ϕX.edgeSpeed ε`. -/
theorem marshBeers_ect_dist_le {V Λ : Type} [Fintype V] [Fintype Λ]
    {Z : CWSchema1D V Λ} {d : ℕ} {r : WithTop ℕ∞} (hr : 2 ≤ r)
    (a : ℝ) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    (ϕX ϕY : CWParam1D Z d r)
    (hX_curv : ϕX.HasCurvatureBound M)
    (hdist : ϕX.dist ϕY < ε) :
    ectDist a ϕX.image ϕY.image ≤ marshBeersModulus Z M ϕX.edgeSpeed ε := by
  classical
  obtain ⟨hv_dist, he_dist, hsp_dist⟩ := cwParam1D_dist_le_bounds hr ϕX ϕY
  have hv_le_ε : ∀ w : V, ‖ϕX.vertex w - ϕY.vertex w‖ ≤ ε :=
    fun w ↦ (hv_dist w).trans hdist.le
  have he_le_ε : ∀ l : Λ, ∀ u ∈ Icc (0 : ℝ) 1, ‖ϕX.edge l u - ϕY.edge l u‖ ≤ ε :=
    fun l u hu ↦ (he_dist l u hu).trans hdist.le
  have hsp_le_ε : ∀ l : Λ, |ϕX.edgeSpeed l - ϕY.edgeSpeed l| ≤ ε :=
    fun l ↦ (hsp_dist l).trans hdist.le
  rw [ectDist_def]
  refine ciSup_le fun v ↦ ?_
  by_cases hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  · simp only [ciSup_pos hv]
    have hv_norm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
    have hr1 : 1 ≤ r := one_le_two.trans hr
    let fX (l : Λ) (u : ℝ) : ℝ := inner ℝ (ϕX.edge l u) v
    let fY (l : Λ) (u : ℝ) : ℝ := inner ℝ (ϕY.edge l u) v
    have hfX_c1 : ∀ l : Λ, ContDiffOn ℝ 1 (fX l) (Icc 0 1) := by
      intro l
      have h1 : ContDiffOn ℝ 1 (fun u ↦ inner ℝ v (ϕX.edge l u)) (Icc 0 1) :=
        ((innerSL ℝ v).contDiff.of_le le_top).comp_contDiffOn ((ϕX.edge_contDiff l).of_le hr1)
      simpa only [fX, real_inner_comm] using h1
    have hfY_c1 : ∀ l : Λ, ContDiffOn ℝ 1 (fY l) (Icc 0 1) := by
      intro l
      have h1 : ContDiffOn ℝ 1 (fun u ↦ inner ℝ v (ϕY.edge l u)) (Icc 0 1) :=
        ((innerSL ℝ v).contDiff.of_le le_top).comp_contDiffOn ((ϕY.edge_contDiff l).of_le hr1)
      simpa only [fY, real_inner_comm] using h1
    let n (l : Λ) : ℕ := marshBeersSubdivCount M (ϕX.edgeSpeed l) ε
    have hn_pos : ∀ l : Λ, 1 ≤ n l := fun l ↦ marshBeersSubdivCount_pos M (ϕX.edgeSpeed l) ε
    let grid (l : Λ) (j : ℕ) : ℝ := (j : ℝ) / (n l : ℝ)
    have hgrid_mem : ∀ (l : Λ) (j : ℕ), j ≤ n l → grid l j ∈ Icc (0 : ℝ) 1 := by
      intro l j hj
      have hnp : (0 : ℝ) < n l := Nat.cast_pos.mpr (by have := hn_pos l; omega)
      exact ⟨div_nonneg (Nat.cast_nonneg j) hnp.le,
        (div_le_one hnp).mpr (Nat.cast_le.mpr hj)⟩
    have hgrid_strict : ∀ l : Λ, StrictMono (grid l) := by
      intro l i j hij
      have hnp : (0 : ℝ) < n l := Nat.cast_pos.mpr (by have := hn_pos l; omega)
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hnp
    have hae_gridX : ∀ᵐ t : ℝ, ∀ (l : Λ) (j : Fin (n l + 1)), fX l (grid l j) ≠ t := by
      rw [ae_all_iff]
      intro l
      rw [ae_all_iff]
      intro j
      exact (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (fX l (grid l j)))).mono
        fun t ht ↦ Ne.symm (mem_singleton_iff.not.mp ht)
    have hae_gridY : ∀ᵐ t : ℝ, ∀ (l : Λ) (j : Fin (n l + 1)), fY l (grid l j) ≠ t := by
      rw [ae_all_iff]
      intro l
      rw [ae_all_iff]
      intro j
      exact (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (fY l (grid l j)))).mono
        fun t ht ↦ Ne.symm (mem_singleton_iff.not.mp ht)
    have hae_regX : ∀ᵐ t : ℝ, ∀ l : Λ, IsRegularSublevelVal (fX l) 0 1 t :=
      ae_all_iff.mpr fun l ↦ IsRegularSublevelVal.eventually_ae zero_lt_one (hfX_c1 l)
    have hae_regY : ∀ᵐ t : ℝ, ∀ l : Λ, IsRegularSublevelVal (fY l) 0 1 t :=
      ae_all_iff.mpr fun l ↦ IsRegularSublevelVal.eventually_ae zero_lt_one (hfY_c1 l)
    let rhs (t : ℝ) : ℝ :=
      (∑ w : V, |(if inner ℝ (ϕX.vertex w) v ≤ t then (1 : ℝ) else 0) -
        (if inner ℝ (ϕY.vertex w) v ≤ t then (1 : ℝ) else 0)|) +
      ∑ l : Λ, (
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n l),
          |((Icc (grid l j) (grid l (j + 1)) ∩ fX l ⁻¹' {t}).ncard : ℝ) -
            (Icc (min (fX l (grid l j)) (fX l (grid l (j + 1))))
              (max (fX l (grid l j)) (fX l (grid l (j + 1))))).indicator 1 t| +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n l),
          |((Icc (grid l j) (grid l (j + 1)) ∩ fY l ⁻¹' {t}).ncard : ℝ) -
            (Icc (min (fY l (grid l j)) (fY l (grid l (j + 1))))
              (max (fY l (grid l j)) (fY l (grid l (j + 1))))).indicator 1 t| +
        ∑ j ∈ Finset.range (n l),
          |(if max (fX l (grid l j)) (fX l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0) -
            (if max (fY l (grid l j)) (fY l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0)| +
        ∑ j ∈ Finset.Ico 1 (n l),
          |(if fX l (grid l j) ≤ t then (1 : ℝ) else 0) -
            (if fY l (grid l j) ≤ t then (1 : ℝ) else 0)|)
    have hae_pt : ∀ᵐ t : ℝ,
        |((eulerCharacteristicTransform ϕX.image v t -
            eulerCharacteristicTransform ϕY.image v t : ℤ) : ℝ)| ≤ rhs t := by
      filter_upwards [ϕX.eulerCharacteristicTransform_ae_eq hr1 v,
        ϕY.eulerCharacteristicTransform_ae_eq hr1 v,
        hae_gridX, hae_gridY, hae_regX, hae_regY] with t hX_eq hY_eq hgx hgy hrx hry
      have hcard_diff :
          ((Finset.univ.filter fun w : V ↦ inner ℝ (ϕX.vertex w) v ≤ t).card : ℝ) -
            ((Finset.univ.filter fun w : V ↦ inner ℝ (ϕY.vertex w) v ≤ t).card : ℝ) =
          ∑ w : V, ((if inner ℝ (ϕX.vertex w) v ≤ t then (1 : ℝ) else 0) -
            (if inner ℝ (ϕY.vertex w) v ≤ t then (1 : ℝ) else 0)) := by
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
          Finset.sum_sub_distrib]
      have hedge_id : ∀ l : Λ,
          (((Icc (0 : ℝ) 1 ∩ fX l ⁻¹' {t}).ncard : ℝ) -
            (if inner ℝ (ϕX.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
            (if inner ℝ (ϕX.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0)) -
          (((Icc (0 : ℝ) 1 ∩ fY l ⁻¹' {t}).ncard : ℝ) -
            (if inner ℝ (ϕY.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
            (if inner ℝ (ϕY.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0)) =
          (∑ j ∈ Finset.range (n l),
            (((Icc (grid l j) (grid l (j + 1)) ∩ fX l ⁻¹' {t}).ncard : ℝ) -
              (Icc (min (fX l (grid l j)) (fX l (grid l (j + 1))))
                (max (fX l (grid l j)) (fX l (grid l (j + 1))))).indicator 1 t)) -
          (∑ j ∈ Finset.range (n l),
            (((Icc (grid l j) (grid l (j + 1)) ∩ fY l ⁻¹' {t}).ncard : ℝ) -
              (Icc (min (fY l (grid l j)) (fY l (grid l (j + 1))))
                (max (fY l (grid l j)) (fY l (grid l (j + 1))))).indicator 1 t)) -
          (2 : ℝ) * ∑ j ∈ Finset.range (n l),
            ((if max (fX l (grid l j)) (fX l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0) -
              (if max (fY l (grid l j)) (fY l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0)) +
          (2 : ℝ) * ∑ j ∈ Finset.Ico 1 (n l),
            ((if fX l (grid l j) ≤ t then (1 : ℝ) else 0) -
              (if fY l (grid l j) ≤ t then (1 : ℝ) else 0)) := by
        intro l
        have hnp : (0 : ℝ) < n l := Nat.cast_pos.mpr (by have := hn_pos l; omega)
        have hg0 : grid l 0 = 0 := by simp [grid]
        have hgn : grid l (n l) = 1 := div_self hnp.ne'
        have hsubX := ncard_levelSet_subdiv (n l) (hn_pos l) (hrx l).finite_levelSet (hgx l)
        have hsubY := ncard_levelSet_subdiv (n l) (hn_pos l) (hry l).finite_levelSet (hgy l)
        have htel : ∀ g : ℝ → ℝ,
            (∑ j ∈ Finset.range (n l),
              ((if g (grid l j) ≤ t then (1 : ℝ) else 0) +
                (if g (grid l (j + 1)) ≤ t then (1 : ℝ) else 0))) =
            (if g 0 ≤ t then (1 : ℝ) else 0) + (if g 1 ≤ t then (1 : ℝ) else 0) +
              (2 : ℝ) * ∑ j ∈ Finset.Ico 1 (n l), (if g (grid l j) ≤ t then (1 : ℝ) else 0) := by
          intro g
          have h1 : (∑ j ∈ Finset.range (n l), (if g (grid l j) ≤ t then (1 : ℝ) else 0)) =
              (if g 0 ≤ t then (1 : ℝ) else 0) +
                ∑ j ∈ Finset.Ico 1 (n l), (if g (grid l j) ≤ t then (1 : ℝ) else 0) := by
            rw [Finset.range_eq_Ico]
            have hnl : 1 ≤ n l := hn_pos l
            have hrange0 : Finset.Ico 0 (n l) = insert 0 (Finset.Ico 1 (n l)) := by
              ext k
              simp only [Finset.mem_Ico, Finset.mem_insert]
              omega
            rw [hrange0, Finset.sum_insert (by simp), hg0]
          have h2 : (∑ j ∈ Finset.range (n l), (if g (grid l (j + 1)) ≤ t then (1 : ℝ) else 0)) =
              (∑ j ∈ Finset.Ico 1 (n l), (if g (grid l j) ≤ t then (1 : ℝ) else 0)) +
                (if g 1 ≤ t then (1 : ℝ) else 0) := by
            have hshift :
                (∑ j ∈ Finset.range (n l), (if g (grid l (j + 1)) ≤ t then (1 : ℝ) else 0)) =
                ∑ j ∈ Finset.Ico 1 (n l + 1), (if g (grid l j) ≤ t then (1 : ℝ) else 0) := by
              rw [Finset.range_eq_Ico,
                ← Finset.sum_Ico_add' (fun j ↦ if g (grid l j) ≤ t then (1 : ℝ) else 0) 0 (n l) 1]
            rw [hshift, Finset.sum_Ico_succ_top (hn_pos l), hgn]
          rw [Finset.sum_add_distrib, h1, h2]
          ring
        have hchX : ∀ j ∈ Finset.range (n l),
            (Icc (min (fX l (grid l j)) (fX l (grid l (j + 1))))
              (max (fX l (grid l j)) (fX l (grid l (j + 1))))).indicator 1 t -
              (if fX l (grid l j) ≤ t then (1 : ℝ) else 0) -
              (if fX l (grid l (j + 1)) ≤ t then (1 : ℝ) else 0) =
            -(2 : ℝ) *
              (if max (fX l (grid l j)) (fX l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0) := by
          intro j hj
          have hj_lt : j < n l := Finset.mem_range.mp hj
          exact chord_indicator_sub_endpoints_eq
            (Ne.symm (hgx l ⟨j, by omega⟩)) (Ne.symm (hgx l ⟨j + 1, by omega⟩))
        have hchY : ∀ j ∈ Finset.range (n l),
            (Icc (min (fY l (grid l j)) (fY l (grid l (j + 1))))
              (max (fY l (grid l j)) (fY l (grid l (j + 1))))).indicator 1 t -
              (if fY l (grid l j) ≤ t then (1 : ℝ) else 0) -
              (if fY l (grid l (j + 1)) ≤ t then (1 : ℝ) else 0) =
            -(2 : ℝ) *
              (if max (fY l (grid l j)) (fY l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0) := by
          intro j hj
          have hj_lt : j < n l := Finset.mem_range.mp hj
          exact chord_indicator_sub_endpoints_eq
            (Ne.symm (hgy l ⟨j, by omega⟩)) (Ne.symm (hgy l ⟨j + 1, by omega⟩))
        have hsum_chX := Finset.sum_congr rfl hchX
        have hsum_chY := Finset.sum_congr rfl hchY
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_chX hsum_chY
        have htelX := htel (fX l)
        have htelY := htel (fY l)
        have hfx0 : fX l 0 = inner ℝ (ϕX.vertex (Z.src l)) v := by simp [fX, ϕX.edge_zero l]
        have hfx1 : fX l 1 = inner ℝ (ϕX.vertex (Z.dst l)) v := by simp [fX, ϕX.edge_one l]
        have hfy0 : fY l 0 = inner ℝ (ϕY.vertex (Z.src l)) v := by simp [fY, ϕY.edge_zero l]
        have hfy1 : fY l 1 = inner ℝ (ϕY.vertex (Z.dst l)) v := by simp [fY, ϕY.edge_one l]
        rw [hfx0, hfx1] at htelX
        rw [hfy0, hfy1] at htelY
        have hsubX' : ((Icc (0 : ℝ) 1 ∩ fX l ⁻¹' {t}).ncard : ℝ) =
            ∑ j ∈ Finset.range (n l),
              ((Icc (grid l j) (grid l (j + 1)) ∩ fX l ⁻¹' {t}).ncard : ℝ) := hsubX
        have hsubY' : ((Icc (0 : ℝ) 1 ∩ fY l ⁻¹' {t}).ncard : ℝ) =
            ∑ j ∈ Finset.range (n l),
              ((Icc (grid l j) (grid l (j + 1)) ∩ fY l ⁻¹' {t}).ncard : ℝ) := hsubY
        rw [hsubX', hsubY']
        simp only [Finset.sum_sub_distrib]
        simp only [Finset.sum_add_distrib] at htelX htelY
        linarith [hsum_chX, hsum_chY, htelX, htelY]
      have h2diff : (2 : ℝ) * ((eulerCharacteristicTransform ϕX.image v t -
          eulerCharacteristicTransform ϕY.image v t : ℤ) : ℝ) =
          (2 : ℝ) * ∑ w : V, ((if inner ℝ (ϕX.vertex w) v ≤ t then (1 : ℝ) else 0) -
            (if inner ℝ (ϕY.vertex w) v ≤ t then (1 : ℝ) else 0)) +
          ∑ l : Λ, (
            (((Icc (0 : ℝ) 1 ∩ fX l ⁻¹' {t}).ncard : ℝ) -
              (if inner ℝ (ϕX.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
              (if inner ℝ (ϕX.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0)) -
            (((Icc (0 : ℝ) 1 ∩ fY l ⁻¹' {t}).ncard : ℝ) -
              (if inner ℝ (ϕY.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
              (if inner ℝ (ϕY.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0))) := by
        have hX_eq' : (2 : ℝ) * (eulerCharacteristicTransform ϕX.image v t : ℝ) =
            (2 : ℝ) * ((Finset.univ.filter fun w : V ↦ inner ℝ (ϕX.vertex w) v ≤ t).card : ℝ) +
              ∑ l : Λ, (((Icc (0 : ℝ) 1 ∩ fX l ⁻¹' {t}).ncard : ℝ) -
                (if inner ℝ (ϕX.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
                (if inner ℝ (ϕX.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0)) := hX_eq
        have hY_eq' : (2 : ℝ) * (eulerCharacteristicTransform ϕY.image v t : ℝ) =
            (2 : ℝ) * ((Finset.univ.filter fun w : V ↦ inner ℝ (ϕY.vertex w) v ≤ t).card : ℝ) +
              ∑ l : Λ, (((Icc (0 : ℝ) 1 ∩ fY l ⁻¹' {t}).ncard : ℝ) -
                (if inner ℝ (ϕY.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
                (if inner ℝ (ϕY.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0)) := hY_eq
        have hsum_l :
            (∑ l : Λ, (((Icc (0 : ℝ) 1 ∩ fX l ⁻¹' {t}).ncard : ℝ) -
              (if inner ℝ (ϕX.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
              (if inner ℝ (ϕX.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0))) -
            (∑ l : Λ, (((Icc (0 : ℝ) 1 ∩ fY l ⁻¹' {t}).ncard : ℝ) -
              (if inner ℝ (ϕY.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
              (if inner ℝ (ϕY.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0))) =
            ∑ l : Λ, (
              (((Icc (0 : ℝ) 1 ∩ fX l ⁻¹' {t}).ncard : ℝ) -
                (if inner ℝ (ϕX.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
                (if inner ℝ (ϕX.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0)) -
              (((Icc (0 : ℝ) 1 ∩ fY l ⁻¹' {t}).ncard : ℝ) -
                (if inner ℝ (ϕY.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
                (if inner ℝ (ϕY.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0))) := by
          have h := Finset.sum_sub_distrib (s := Finset.univ)
            (f := fun l : Λ ↦ ((Icc (0 : ℝ) 1 ∩ fX l ⁻¹' {t}).ncard : ℝ) -
              (if inner ℝ (ϕX.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
              (if inner ℝ (ϕX.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0))
            (g := fun l : Λ ↦ ((Icc (0 : ℝ) 1 ∩ fY l ⁻¹' {t}).ncard : ℝ) -
              (if inner ℝ (ϕY.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
              (if inner ℝ (ϕY.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0))
          exact h.symm
        push_cast
        rw [mul_sub, hX_eq', hY_eq', ← hcard_diff]
        linarith [hsum_l]
      have habs2 :
          (2 : ℝ) * |((eulerCharacteristicTransform ϕX.image v t -
              eulerCharacteristicTransform ϕY.image v t : ℤ) : ℝ)| ≤ (2 : ℝ) * rhs t := by
        have h2abs : (2 : ℝ) * |((eulerCharacteristicTransform ϕX.image v t -
            eulerCharacteristicTransform ϕY.image v t : ℤ) : ℝ)| =
            |(2 : ℝ) * ((eulerCharacteristicTransform ϕX.image v t -
              eulerCharacteristicTransform ϕY.image v t : ℤ) : ℝ)| := by
          rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        rw [h2abs, h2diff]
        refine (abs_add_le _ _).trans ?_
        have h1 : |(2 : ℝ) * ∑ w : V, ((if inner ℝ (ϕX.vertex w) v ≤ t then (1 : ℝ) else 0) -
            (if inner ℝ (ϕY.vertex w) v ≤ t then (1 : ℝ) else 0))| ≤
            (2 : ℝ) * ∑ w : V, |(if inner ℝ (ϕX.vertex w) v ≤ t then (1 : ℝ) else 0) -
              (if inner ℝ (ϕY.vertex w) v ≤ t then (1 : ℝ) else 0)| := by
          rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) two_pos.le
        have h2 : |∑ l : Λ, (
              (((Icc (0 : ℝ) 1 ∩ fX l ⁻¹' {t}).ncard : ℝ) -
                (if inner ℝ (ϕX.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
                (if inner ℝ (ϕX.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0)) -
              (((Icc (0 : ℝ) 1 ∩ fY l ⁻¹' {t}).ncard : ℝ) -
                (if inner ℝ (ϕY.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
                (if inner ℝ (ϕY.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0)))| ≤
            (2 : ℝ) * ∑ l : Λ, (
              (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n l),
                |((Icc (grid l j) (grid l (j + 1)) ∩ fX l ⁻¹' {t}).ncard : ℝ) -
                  (Icc (min (fX l (grid l j)) (fX l (grid l (j + 1))))
                    (max (fX l (grid l j)) (fX l (grid l (j + 1))))).indicator 1 t| +
              (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n l),
                |((Icc (grid l j) (grid l (j + 1)) ∩ fY l ⁻¹' {t}).ncard : ℝ) -
                  (Icc (min (fY l (grid l j)) (fY l (grid l (j + 1))))
                    (max (fY l (grid l j)) (fY l (grid l (j + 1))))).indicator 1 t| +
              ∑ j ∈ Finset.range (n l),
                |(if max (fX l (grid l j)) (fX l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0) -
                  (if max (fY l (grid l j)) (fY l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0)| +
              ∑ j ∈ Finset.Ico 1 (n l),
                |(if fX l (grid l j) ≤ t then (1 : ℝ) else 0) -
                  (if fY l (grid l j) ≤ t then (1 : ℝ) else 0)|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [hedge_id l]
          set sX : ℝ := ∑ j ∈ Finset.range (n l),
            (((Icc (grid l j) (grid l (j + 1)) ∩ fX l ⁻¹' {t}).ncard : ℝ) -
              (Icc (min (fX l (grid l j)) (fX l (grid l (j + 1))))
                (max (fX l (grid l j)) (fX l (grid l (j + 1))))).indicator 1 t)
          set sY : ℝ := ∑ j ∈ Finset.range (n l),
            (((Icc (grid l j) (grid l (j + 1)) ∩ fY l ⁻¹' {t}).ncard : ℝ) -
              (Icc (min (fY l (grid l j)) (fY l (grid l (j + 1))))
                (max (fY l (grid l j)) (fY l (grid l (j + 1))))).indicator 1 t)
          set sM : ℝ := ∑ j ∈ Finset.range (n l),
            ((if max (fX l (grid l j)) (fX l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0) -
              (if max (fY l (grid l j)) (fY l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0))
          set sI : ℝ := ∑ j ∈ Finset.Ico 1 (n l),
            ((if fX l (grid l j) ≤ t then (1 : ℝ) else 0) -
              (if fY l (grid l j) ≤ t then (1 : ℝ) else 0))
          have hs1 : |sX| ≤ ∑ j ∈ Finset.range (n l),
              |((Icc (grid l j) (grid l (j + 1)) ∩ fX l ⁻¹' {t}).ncard : ℝ) -
                (Icc (min (fX l (grid l j)) (fX l (grid l (j + 1))))
                  (max (fX l (grid l j)) (fX l (grid l (j + 1))))).indicator 1 t| :=
            Finset.abs_sum_le_sum_abs _ _
          have hs2 : |sY| ≤ ∑ j ∈ Finset.range (n l),
              |((Icc (grid l j) (grid l (j + 1)) ∩ fY l ⁻¹' {t}).ncard : ℝ) -
                (Icc (min (fY l (grid l j)) (fY l (grid l (j + 1))))
                  (max (fY l (grid l j)) (fY l (grid l (j + 1))))).indicator 1 t| :=
            Finset.abs_sum_le_sum_abs _ _
          have hs3 : |(2 : ℝ) * sM| ≤ (2 : ℝ) * ∑ j ∈ Finset.range (n l),
              |(if max (fX l (grid l j)) (fX l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0) -
                (if max (fY l (grid l j)) (fY l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0)| := by
            rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) two_pos.le
          have hs4 : |(2 : ℝ) * sI| ≤ (2 : ℝ) * ∑ j ∈ Finset.Ico 1 (n l),
              |(if fX l (grid l j) ≤ t then (1 : ℝ) else 0) -
                (if fY l (grid l j) ≤ t then (1 : ℝ) else 0)| := by
            rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) two_pos.le
          calc
            |sX - sY - (2 : ℝ) * sM + (2 : ℝ) * sI|
              ≤ |sX - sY - (2 : ℝ) * sM| + |(2 : ℝ) * sI| := abs_add_le _ _
            _ ≤ |sX - sY| + |(2 : ℝ) * sM| + |(2 : ℝ) * sI| := by
                gcongr
                simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (sX - sY) 0 ((2 : ℝ) * sM)
            _ ≤ |sX| + |sY| + |(2 : ℝ) * sM| + |(2 : ℝ) * sI| := by
                gcongr
                simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le sX 0 sY
            _ ≤ _ := by linarith [hs1, hs2, hs3, hs4]
        dsimp [rhs]
        linarith
      linarith
    have hint_ind_term : ∀ c₁ c₂ : ℝ,
        IntegrableOn (fun t : ℝ ↦
          |(if c₁ ≤ t then (1 : ℝ) else 0) - (if c₂ ≤ t then (1 : ℝ) else 0)|)
          (Icc (-a) a) volume := by
      intro c₁ c₂
      have heq : (fun t : ℝ ↦
          |(if c₁ ≤ t then (1 : ℝ) else 0) - (if c₂ ≤ t then (1 : ℝ) else 0)|) =
          (Ico (min c₁ c₂) (max c₁ c₂)).indicator (1 : ℝ → ℝ) := by
        ext t
        simp only [Set.indicator_apply, mem_Ico, Pi.one_apply]
        rcases le_total c₁ c₂ with h12 | h21
        · rw [min_eq_left h12, max_eq_right h12]
          by_cases h1 : c₁ ≤ t <;> by_cases h2 : c₂ ≤ t <;> simp [h1, h2]; linarith
        · rw [min_eq_right h21, max_eq_left h21]
          by_cases h1 : c₁ ≤ t <;> by_cases h2 : c₂ ≤ t <;> simp [h1, h2]; linarith
      rw [heq]
      exact ((integrableOn_const measure_Ico_lt_top.ne).integrable_indicator
        measurableSet_Ico).integrableOn
    have hint_ncard_term : ∀ (f : ℝ → ℝ) (u₁ u₂ : ℝ),
        u₁ ≤ u₂ → ContDiffOn ℝ 1 f (Icc 0 1) → Icc u₁ u₂ ⊆ Icc 0 1 →
        IntegrableOn (fun t : ℝ ↦
          |((Icc u₁ u₂ ∩ f ⁻¹' {t}).ncard : ℝ) -
            (Icc (min (f u₁) (f u₂)) (max (f u₁) (f u₂))).indicator 1 t|)
          (Icc (-a) a) volume := by
      intro f u₁ u₂ _ hf hsub
      have hnc : Integrable (fun t : ℝ ↦ ((Icc u₁ u₂ ∩ f ⁻¹' {t}).ncard : ℝ)) volume :=
        integrable_ncard_levelSet_of_contDiffOn (hf.mono hsub)
      have hind : Integrable
          ((Icc (min (f u₁) (f u₂)) (max (f u₁) (f u₂))).indicator (1 : ℝ → ℝ)) volume :=
        (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
      exact (hnc.sub hind).norm.integrableOn
    have hsum_add : ∀ {f g : ℝ → ℝ},
        IntegrableOn f (Icc (-a) a) volume → IntegrableOn g (Icc (-a) a) volume →
        IntegrableOn (fun t ↦ f t + g t) (Icc (-a) a) volume :=
      fun hf hg ↦ hf.add hg
    have h_int_add : ∀ {f g : ℝ → ℝ},
        IntegrableOn f (Icc (-a) a) volume → IntegrableOn g (Icc (-a) a) volume →
        ∫ t in Icc (-a) a, (f t + g t) = (∫ t in Icc (-a) a, f t) + ∫ t in Icc (-a) a, g t :=
      fun hf hg ↦ integral_add hf hg
    have hint_edge_term : ∀ l : Λ,
        IntegrableOn (fun t : ℝ ↦
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n l),
            |((Icc (grid l j) (grid l (j + 1)) ∩ fX l ⁻¹' {t}).ncard : ℝ) -
              (Icc (min (fX l (grid l j)) (fX l (grid l (j + 1))))
                (max (fX l (grid l j)) (fX l (grid l (j + 1))))).indicator 1 t| +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n l),
            |((Icc (grid l j) (grid l (j + 1)) ∩ fY l ⁻¹' {t}).ncard : ℝ) -
              (Icc (min (fY l (grid l j)) (fY l (grid l (j + 1))))
                (max (fY l (grid l j)) (fY l (grid l (j + 1))))).indicator 1 t| +
          ∑ j ∈ Finset.range (n l),
            |(if max (fX l (grid l j)) (fX l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0) -
              (if max (fY l (grid l j)) (fY l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0)| +
          ∑ j ∈ Finset.Ico 1 (n l),
            |(if fX l (grid l j) ≤ t then (1 : ℝ) else 0) -
              (if fY l (grid l j) ≤ t then (1 : ℝ) else 0)|)
          (Icc (-a) a) volume := by
      intro l
      refine hsum_add (hsum_add (hsum_add
        ((integrable_finset_sum (Finset.range (n l)) fun j hj ↦ ?_).const_mul (1 / 2))
        ((integrable_finset_sum (Finset.range (n l)) fun j hj ↦ ?_).const_mul (1 / 2)))
        (integrable_finset_sum (Finset.range (n l)) fun _ _ ↦ hint_ind_term _ _))
        (integrable_finset_sum (Finset.Ico 1 (n l)) fun _ _ ↦ hint_ind_term _ _)
      · have hj_lt : j < n l := Finset.mem_range.mp hj
        exact hint_ncard_term (fX l) (grid l j) (grid l (j + 1))
          (hgrid_strict l (Nat.lt_succ_self j)).le (hfX_c1 l)
          (Icc_subset_Icc (hgrid_mem l j (by omega)).1 (hgrid_mem l (j + 1) (by omega)).2)
      · have hj_lt : j < n l := Finset.mem_range.mp hj
        exact hint_ncard_term (fY l) (grid l j) (grid l (j + 1))
          (hgrid_strict l (Nat.lt_succ_self j)).le (hfY_c1 l)
          (Icc_subset_Icc (hgrid_mem l j (by omega)).1 (hgrid_mem l (j + 1) (by omega)).2)
    have hint_rhs : IntegrableOn rhs (Icc (-a) a) volume :=
      hsum_add (integrable_finset_sum Finset.univ fun w _ ↦ hint_ind_term _ _)
        (integrable_finset_sum Finset.univ fun l _ ↦ hint_edge_term l)
    have hint_lhs : IntegrableOn (fun t : ℝ ↦
        |((eulerCharacteristicTransform ϕX.image v t -
            eulerCharacteristicTransform ϕY.image v t : ℤ) : ℝ)|)
        (Icc (-a) a) volume := by
      refine Integrable.mono' hint_rhs ?_ (ae_restrict_of_ae (hae_pt.mono fun t ht ↦ ?_))
      · have hae_eq : (fun t : ℝ ↦ ((eulerCharacteristicTransform ϕX.image v t -
            eulerCharacteristicTransform ϕY.image v t : ℤ) : ℝ)) =ᵐ[volume]
            fun t : ℝ ↦
              ((Finset.univ.filter fun w : V ↦ inner ℝ (ϕX.vertex w) v ≤ t).card : ℝ) -
              ((Finset.univ.filter fun w : V ↦ inner ℝ (ϕY.vertex w) v ≤ t).card : ℝ) +
              (1 / 2 : ℝ) * ∑ l : Λ, (
                (((Icc (0 : ℝ) 1 ∩ fX l ⁻¹' {t}).ncard : ℝ) -
                  (if inner ℝ (ϕX.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
                  (if inner ℝ (ϕX.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0)) -
                (((Icc (0 : ℝ) 1 ∩ fY l ⁻¹' {t}).ncard : ℝ) -
                  (if inner ℝ (ϕY.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
                  (if inner ℝ (ϕY.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0))) := by
          filter_upwards [ϕX.eulerCharacteristicTransform_ae_eq hr1 v,
            ϕY.eulerCharacteristicTransform_ae_eq hr1 v] with t hX_eq hY_eq
          dsimp only [fX, fY]
          push_cast
          have h2 : (2 : ℝ) * ((eulerCharacteristicTransform ϕX.image v t : ℝ) -
              (eulerCharacteristicTransform ϕY.image v t : ℝ)) =
              (2 : ℝ) * (eulerCharacteristicTransform ϕX.image v t : ℝ) -
                (2 : ℝ) * (eulerCharacteristicTransform ϕY.image v t : ℝ) := by ring
          have hsum_eq :
              (∑ l : Λ, (
                (((Icc (0 : ℝ) 1 ∩ (fun u ↦ inner ℝ (ϕX.edge l u) v) ⁻¹' {t}).ncard : ℝ) -
                  (if inner ℝ (ϕX.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
                  (if inner ℝ (ϕX.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0)) -
                (((Icc (0 : ℝ) 1 ∩ (fun u ↦ inner ℝ (ϕY.edge l u) v) ⁻¹' {t}).ncard : ℝ) -
                  (if inner ℝ (ϕY.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
                  (if inner ℝ (ϕY.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0)))) =
              (∑ l : Λ,
                (((Icc (0 : ℝ) 1 ∩ (fun u ↦ inner ℝ (ϕX.edge l u) v) ⁻¹' {t}).ncard : ℝ) -
                  (if inner ℝ (ϕX.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
                  (if inner ℝ (ϕX.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0))) -
              (∑ l : Λ,
                (((Icc (0 : ℝ) 1 ∩ (fun u ↦ inner ℝ (ϕY.edge l u) v) ⁻¹' {t}).ncard : ℝ) -
                  (if inner ℝ (ϕY.vertex (Z.src l)) v ≤ t then (1 : ℝ) else 0) -
                  (if inner ℝ (ϕY.vertex (Z.dst l)) v ≤ t then (1 : ℝ) else 0))) := by
            rw [Finset.sum_sub_distrib]
          linarith [hX_eq, hY_eq, h2, hsum_eq]
        refine AEStronglyMeasurable.norm
          (AEStronglyMeasurable.congr ?_ (ae_restrict_of_ae hae_eq.symm))
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        have haesm_ind : ∀ c : ℝ,
            AEStronglyMeasurable (fun t : ℝ ↦ if c ≤ t then (1 : ℝ) else 0)
              (volume.restrict (Icc (-a) a)) := fun c ↦
          (Measurable.ite measurableSet_Ici measurable_const measurable_const).aestronglyMeasurable
        refine (((Finset.aestronglyMeasurable_fun_sum Finset.univ fun w _ ↦
            haesm_ind (inner ℝ (ϕX.vertex w) v)).sub
          (Finset.aestronglyMeasurable_fun_sum Finset.univ fun w _ ↦
            haesm_ind (inner ℝ (ϕY.vertex w) v))).add
          ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦
            (((integrable_ncard_levelSet_of_contDiffOn (hfX_c1 l)).aestronglyMeasurable.restrict.sub
              (haesm_ind (inner ℝ (ϕX.vertex (Z.src l)) v))).sub
              (haesm_ind (inner ℝ (ϕX.vertex (Z.dst l)) v))).sub
            (((integrable_ncard_levelSet_of_contDiffOn (hfY_c1 l)).aestronglyMeasurable.restrict.sub
              (haesm_ind (inner ℝ (ϕY.vertex (Z.src l)) v))).sub
              (haesm_ind (inner ℝ (ϕY.vertex (Z.dst l)) v)))).const_mul (1 / 2)))
      · rwa [Real.norm_of_nonneg (abs_nonneg _)]
    have hmono := setIntegral_mono_ae_restrict hint_lhs hint_rhs (ae_restrict_of_ae hae_pt)
    have hv_sum_le :
        ∫ t in Icc (-a) a, ∑ w : V,
          |(if inner ℝ (ϕX.vertex w) v ≤ t then (1 : ℝ) else 0) -
            (if inner ℝ (ϕY.vertex w) v ≤ t then (1 : ℝ) else 0)| ≤
        (Fintype.card V : ℝ) * ε := by
      rw [integral_finset_sum Finset.univ fun w _ ↦ hint_ind_term _ _]
      calc
        ∑ w : V, ∫ t in Icc (-a) a,
            |(if inner ℝ (ϕX.vertex w) v ≤ t then (1 : ℝ) else 0) -
              (if inner ℝ (ϕY.vertex w) v ≤ t then (1 : ℝ) else 0)|
          ≤ ∑ w : V, |inner ℝ (ϕX.vertex w) v - inner ℝ (ϕY.vertex w) v| :=
            Finset.sum_le_sum fun _ _ ↦ integral_Icc_abs_indicator_le_sub_le
        _ ≤ ∑ _w : V, ε := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            rw [← inner_sub_left]
            exact ((abs_real_inner_le_norm _ v).trans (by rw [hv_norm, mul_one])).trans (hv_le_ε w)
        _ = (Fintype.card V : ℝ) * ε := by simp
    have hedge_sum_le :
        ∀ l : Λ,
          ∫ t in Icc (-a) a, (
            (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n l),
              |((Icc (grid l j) (grid l (j + 1)) ∩ fX l ⁻¹' {t}).ncard : ℝ) -
                (Icc (min (fX l (grid l j)) (fX l (grid l (j + 1))))
                  (max (fX l (grid l j)) (fX l (grid l (j + 1))))).indicator 1 t| +
            (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n l),
              |((Icc (grid l j) (grid l (j + 1)) ∩ fY l ⁻¹' {t}).ncard : ℝ) -
                (Icc (min (fY l (grid l j)) (fY l (grid l (j + 1))))
                  (max (fY l (grid l j)) (fY l (grid l (j + 1))))).indicator 1 t| +
            ∑ j ∈ Finset.range (n l),
              |(if max (fX l (grid l j)) (fX l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0) -
                (if max (fY l (grid l j)) (fY l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0)| +
            ∑ j ∈ Finset.Ico 1 (n l),
              |(if fX l (grid l j) ≤ t then (1 : ℝ) else 0) -
                (if fY l (grid l j) ≤ t then (1 : ℝ) else 0)|) ≤
          marshBeersEdgeTerm M (ϕX.edgeSpeed l) ε := by
      intro l
      have hnp : (0 : ℝ) < n l := Nat.cast_pos.mpr (by have := hn_pos l; omega)
      have hint1 : IntegrableOn (fun t : ℝ ↦ ∑ j ∈ Finset.range (n l),
          |((Icc (grid l j) (grid l (j + 1)) ∩ fX l ⁻¹' {t}).ncard : ℝ) -
            (Icc (min (fX l (grid l j)) (fX l (grid l (j + 1))))
              (max (fX l (grid l j)) (fX l (grid l (j + 1))))).indicator 1 t|)
          (Icc (-a) a) volume :=
        integrable_finset_sum (Finset.range (n l)) fun j hj ↦ by
          have hj_lt : j < n l := Finset.mem_range.mp hj
          exact hint_ncard_term (fX l) (grid l j) (grid l (j + 1))
            (hgrid_strict l (Nat.lt_succ_self j)).le (hfX_c1 l)
            (Icc_subset_Icc (hgrid_mem l j (by omega)).1 (hgrid_mem l (j + 1) (by omega)).2)
      have hint2 : IntegrableOn (fun t : ℝ ↦ ∑ j ∈ Finset.range (n l),
          |((Icc (grid l j) (grid l (j + 1)) ∩ fY l ⁻¹' {t}).ncard : ℝ) -
            (Icc (min (fY l (grid l j)) (fY l (grid l (j + 1))))
              (max (fY l (grid l j)) (fY l (grid l (j + 1))))).indicator 1 t|)
          (Icc (-a) a) volume :=
        integrable_finset_sum (Finset.range (n l)) fun j hj ↦ by
          have hj_lt : j < n l := Finset.mem_range.mp hj
          exact hint_ncard_term (fY l) (grid l j) (grid l (j + 1))
            (hgrid_strict l (Nat.lt_succ_self j)).le (hfY_c1 l)
            (Icc_subset_Icc (hgrid_mem l j (by omega)).1 (hgrid_mem l (j + 1) (by omega)).2)
      have hint3 : IntegrableOn (fun t : ℝ ↦ ∑ j ∈ Finset.range (n l),
          |(if max (fX l (grid l j)) (fX l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0) -
            (if max (fY l (grid l j)) (fY l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0)|)
          (Icc (-a) a) volume :=
        integrable_finset_sum (Finset.range (n l)) fun _ _ ↦ hint_ind_term _ _
      have hint4 : IntegrableOn (fun t : ℝ ↦ ∑ j ∈ Finset.Ico 1 (n l),
          |(if fX l (grid l j) ≤ t then (1 : ℝ) else 0) -
            (if fY l (grid l j) ≤ t then (1 : ℝ) else 0)|)
          (Icc (-a) a) volume :=
        integrable_finset_sum (Finset.Ico 1 (n l)) fun _ _ ↦ hint_ind_term _ _
      rw [h_int_add (hsum_add (hsum_add (hint1.const_mul (1 / 2)) (hint2.const_mul (1 / 2))) hint3)
          hint4,
        h_int_add (hsum_add (hint1.const_mul (1 / 2)) (hint2.const_mul (1 / 2))) hint3,
        h_int_add (hint1.const_mul (1 / 2)) (hint2.const_mul (1 / 2)),
        integral_const_mul, integral_const_mul]
      have hstep_len : ∀ j : ℕ, grid l (j + 1) - grid l j = 1 / (n l : ℝ) := by
        intro j
        dsimp [grid]
        push_cast
        ring
      have hderiv_f : ∀ (ϕ : CWParam1D Z d r) (j : ℕ) (hj : j < n l) (u : ℝ),
          u ∈ Icc (grid l j) (grid l (j + 1)) →
          derivWithin (fun x ↦ inner ℝ (ϕ.edge l x) v) (Icc (grid l j) (grid l (j + 1))) u =
            inner ℝ (derivWithin (ϕ.edge l) (Icc (grid l j) (grid l (j + 1))) u) v := by
        intro ϕ j hj u hu_mem
        have hlt : grid l j < grid l (j + 1) := hgrid_strict l (Nat.lt_succ_self j)
        have hsub : Icc (grid l j) (grid l (j + 1)) ⊆ Icc 0 1 :=
          Icc_subset_Icc (hgrid_mem l j (by omega)).1 (hgrid_mem l (j + 1) (by omega)).2
        have hdiff : DifferentiableOn ℝ (ϕ.edge l) (Icc (grid l j) (grid l (j + 1))) :=
          ((ϕ.edge_contDiff l).differentiableOn (by positivity)).mono hsub
        have hd :=
          (innerSL ℝ v).hasFDerivAt.comp_hasDerivWithinAt u (hdiff u hu_mem).hasDerivWithinAt
        have hfun : (fun x ↦ inner ℝ (ϕ.edge l x) v) = (innerSL ℝ v) ∘ ϕ.edge l :=
          funext fun x ↦ (real_inner_comm (ϕ.edge l x) v).symm
        rw [hfun, hd.derivWithin (uniqueDiffOn_Icc hlt u hu_mem), innerSL_apply_apply,
          real_inner_comm]
      have hspeed_sub : ∀ (ϕ : CWParam1D Z d r) (j : ℕ) (hj : j < n l) (u : ℝ),
          u ∈ Icc (grid l j) (grid l (j + 1)) →
          ‖derivWithin (ϕ.edge l) (Icc (grid l j) (grid l (j + 1))) u‖ = ϕ.edgeSpeed l := by
        intro ϕ j hj u hu_mem
        have hlt : grid l j < grid l (j + 1) := hgrid_strict l (Nat.lt_succ_self j)
        have hsub : Icc (grid l j) (grid l (j + 1)) ⊆ Icc 0 1 :=
          Icc_subset_Icc (hgrid_mem l j (by omega)).1 (hgrid_mem l (j + 1) (by omega)).2
        have hdiff : DifferentiableOn ℝ (ϕ.edge l) (Icc 0 1) :=
          (ϕ.edge_contDiff l).differentiableOn (by positivity)
        have heq := (hdiff u (hsub hu_mem)).hasDerivWithinAt.mono hsub |>.derivWithin
          (uniqueDiffOn_Icc hlt u hu_mem)
        have heq0 : derivWithin (ϕ.edge l) (Icc (grid l j) (grid l (j + 1))) u =
            derivWithin (ϕ.edge l) (Icc 0 1) u := by
          rw [heq]
        rw [heq0, ϕ.edge_speed_eq l u (hsub hu_mem)]
      have hcurv_subX : ∀ (j : ℕ) (hj : j < n l) (u : ℝ),
          u ∈ Icc (grid l j) (grid l (j + 1)) →
          ‖derivWithin (derivWithin (ϕX.edge l) (Icc (grid l j) (grid l (j + 1))))
              (Icc (grid l j) (grid l (j + 1))) u‖ ≤ (ϕX.edgeSpeed l) ^ 2 * M := by
        intro j hj u hu_mem
        have hlt : grid l j < grid l (j + 1) := hgrid_strict l (Nat.lt_succ_self j)
        have hsub : Icc (grid l j) (grid l (j + 1)) ⊆ Icc 0 1 :=
          Icc_subset_Icc (hgrid_mem l j (by omega)).1 (hgrid_mem l (j + 1) (by omega)).2
        have hdiff1 : DifferentiableOn ℝ (ϕX.edge l) (Icc 0 1) :=
          (ϕX.edge_contDiff l).differentiableOn (by positivity)
        have heq_on : EqOn (derivWithin (ϕX.edge l) (Icc (grid l j) (grid l (j + 1))))
            (derivWithin (ϕX.edge l) (Icc 0 1)) (Icc (grid l j) (grid l (j + 1))) := by
          intro x hx
          have h1 := ((hdiff1 x (hsub hx)).hasDerivWithinAt.mono hsub).derivWithin
            (uniqueDiffOn_Icc hlt x hx)
          have h2 := (hdiff1 x (hsub hx)).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc zero_lt_one x (hsub hx))
          exact h1.trans h2.symm
        have hc2 : ContDiffOn ℝ 2 (ϕX.edge l) (Icc 0 1) := (ϕX.edge_contDiff l).of_le hr
        have hc1_g : ContDiffOn ℝ 1 (derivWithin (ϕX.edge l) (Icc 0 1)) (Icc 0 1) :=
          hc2.derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
        have hdiff_g : DifferentiableOn ℝ (derivWithin (ϕX.edge l) (Icc 0 1)) (Icc 0 1) :=
          hc1_g.differentiableOn one_ne_zero
        rw [derivWithin_congr heq_on (heq_on hu_mem)]
        have h1 := ((hdiff_g u (hsub hu_mem)).hasDerivWithinAt.mono hsub).derivWithin
          (uniqueDiffOn_Icc hlt u hu_mem)
        have h2 := (hdiff_g u (hsub hu_mem)).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc zero_lt_one u (hsub hu_mem))
        rw [h1, ← h2]
        exact hX_curv.2 l u (hsub hu_mem)
      let c (ϕ : CWParam1D Z d r) (j : ℕ) : ℝ :=
        if j < n l then ‖ϕ.edge l (grid l (j + 1)) - ϕ.edge l (grid l j)‖
        else ϕ.edgeSpeed l / (n l : ℝ)
      have hint_edge_ncard_le : ∀ (ϕ : CWParam1D Z d r),
          (∫ t in Icc (-a) a, ∑ j ∈ Finset.range (n l),
            |((Icc (grid l j) (grid l (j + 1)) ∩
                (fun u ↦ inner ℝ (ϕ.edge l u) v) ⁻¹' {t}).ncard : ℝ) -
              (Icc (min (inner ℝ (ϕ.edge l (grid l j)) v) (inner ℝ (ϕ.edge l (grid l (j + 1))) v))
                (max (inner ℝ (ϕ.edge l (grid l j)) v)
                  (inner ℝ (ϕ.edge l (grid l (j + 1))) v))).indicator 1 t|) ≤
          ∑ j ∈ Finset.range (n l),
            ((ϕ.edgeSpeed l / (n l : ℝ) - c ϕ j) +
              Real.sqrt (2 * (ϕ.edgeSpeed l / (n l : ℝ)) *
                (ϕ.edgeSpeed l / (n l : ℝ) - c ϕ j))) := by
        intro ϕ
        let g : ℝ → ℝ := fun u ↦ inner ℝ (ϕ.edge l u) v
        have hg_c1 : ContDiffOn ℝ 1 g (Icc 0 1) :=
          ((innerSL ℝ v).contDiff.comp_contDiffOn ((ϕ.edge_contDiff l).of_le hr1)).congr
            fun x _ ↦ real_inner_comm v (ϕ.edge l x)
        rw [integral_finset_sum (Finset.range (n l)) fun j hj ↦ by
          have hj_lt : j < n l := Finset.mem_range.mp hj
          exact hint_ncard_term g (grid l j) (grid l (j + 1))
            (hgrid_strict l (Nat.lt_succ_self j)).le hg_c1
            (Icc_subset_Icc (hgrid_mem l j (by omega)).1 (hgrid_mem l (j + 1) (by omega)).2)]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_lt : j < n l := Finset.mem_range.mp hj
        have hlt : grid l j < grid l (j + 1) := hgrid_strict l (Nat.lt_succ_self j)
        have hsub : Icc (grid l j) (grid l (j + 1)) ⊆ Icc 0 1 :=
          Icc_subset_Icc (hgrid_mem l j (by omega)).1 (hgrid_mem l (j + 1) (by omega)).2
        have hnc_int : Integrable (fun t : ℝ ↦
            |((Icc (grid l j) (grid l (j + 1)) ∩ g ⁻¹' {t}).ncard : ℝ) -
              (Icc (min (g (grid l j)) (g (grid l (j + 1))))
                (max (g (grid l j)) (g (grid l (j + 1))))).indicator 1 t|) volume :=
          ((integrable_ncard_levelSet_of_contDiffOn (hg_c1.mono hsub)).sub
            ((integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator
              measurableSet_Icc)).norm
        refine (setIntegral_le_integral hnc_int (.of_forall fun _ ↦ abs_nonneg _)).trans ?_
        refine (integral_abs_ncard_sub_chord_indicator_le hlt.le (hg_c1.mono hsub)).trans ?_
        have hcongr : (∫ u in Icc (grid l j) (grid l (j + 1)),
            |derivWithin g (Icc (grid l j) (grid l (j + 1))) u|) =
            ∫ u in Icc (grid l j) (grid l (j + 1)),
              |inner ℝ (derivWithin (ϕ.edge l) (Icc (grid l j) (grid l (j + 1))) u) v| :=
          setIntegral_congr_fun measurableSet_Icc fun u hu_mem ↦
            by rw [hderiv_f ϕ j hj_lt u hu_mem]
        have hchord_f : |g (grid l (j + 1)) - g (grid l j)| =
            |inner ℝ (ϕ.edge l (grid l (j + 1)) - ϕ.edge l (grid l j)) v| := by
          simp [g, inner_sub_left]
        rw [hcongr, hchord_f]
        have hcs := integral_abs_inner_derivWithin_sub_le hlt.le
          ((ϕ.edge_contDiff l).of_le hr1 |>.mono hsub) (ϕ.edgeSpeed_pos l).le
          (fun _ u hu_mem ↦ hspeed_sub ϕ j hj_lt u hu_mem) hv_norm
        have hlen_eq : ϕ.edgeSpeed l * (grid l (j + 1) - grid l j) =
            ϕ.edgeSpeed l / (n l : ℝ) := by
          rw [hstep_len j]
          ring
        simpa [c, hj_lt, hlen_eq] using hcs
      have hint3_le :
          (∫ t in Icc (-a) a, ∑ j ∈ Finset.range (n l),
            |(if max (fX l (grid l j)) (fX l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0) -
              (if max (fY l (grid l j)) (fY l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0)|) ≤
          (n l : ℝ) * ε := by
        rw [integral_finset_sum (Finset.range (n l)) fun _ _ ↦ hint_ind_term _ _]
        calc
          ∑ j ∈ Finset.range (n l), ∫ t in Icc (-a) a,
              |(if max (fX l (grid l j)) (fX l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0) -
                (if max (fY l (grid l j)) (fY l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0)|
            ≤ ∑ j ∈ Finset.range (n l),
                |max (fX l (grid l j)) (fX l (grid l (j + 1))) -
                  max (fY l (grid l j)) (fY l (grid l (j + 1)))| :=
              Finset.sum_le_sum fun _ _ ↦ integral_Icc_abs_indicator_le_sub_le
          _ ≤ ∑ _j ∈ Finset.range (n l), ε := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_lt : j < n l := Finset.mem_range.mp hj
              refine (abs_max_sub_max_le _ _ _ _).trans (max_le ?_ ?_)
              · rw [← inner_sub_left]
                exact ((abs_real_inner_le_norm _ v).trans (by rw [hv_norm, mul_one])).trans
                  (he_le_ε l _ (hgrid_mem l j (by omega)))
              · rw [← inner_sub_left]
                exact ((abs_real_inner_le_norm _ v).trans (by rw [hv_norm, mul_one])).trans
                  (he_le_ε l _ (hgrid_mem l (j + 1) (by omega)))
          _ = (n l : ℝ) * ε := by simp
      have hint4_le :
          (∫ t in Icc (-a) a, ∑ j ∈ Finset.Ico 1 (n l),
            |(if fX l (grid l j) ≤ t then (1 : ℝ) else 0) -
              (if fY l (grid l j) ≤ t then (1 : ℝ) else 0)|) ≤
          (n l : ℝ) * ε := by
        rw [integral_finset_sum (Finset.Ico 1 (n l)) fun _ _ ↦ hint_ind_term _ _]
        calc
          ∑ j ∈ Finset.Ico 1 (n l), ∫ t in Icc (-a) a,
              |(if fX l (grid l j) ≤ t then (1 : ℝ) else 0) -
                (if fY l (grid l j) ≤ t then (1 : ℝ) else 0)|
            ≤ ∑ j ∈ Finset.Ico 1 (n l), |fX l (grid l j) - fY l (grid l j)| :=
              Finset.sum_le_sum fun _ _ ↦ integral_Icc_abs_indicator_le_sub_le
          _ ≤ ∑ _j ∈ Finset.Ico 1 (n l), ε := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_lt : j < n l := (Finset.mem_Ico.mp hj).2
              rw [← inner_sub_left]
              exact ((abs_real_inner_le_norm _ v).trans (by rw [hv_norm, mul_one])).trans
                (he_le_ε l _ (hgrid_mem l j (by omega)))
          _ = ((Finset.Ico 1 (n l)).card : ℝ) * ε := by simp
          _ ≤ (n l : ℝ) * ε := by
              have hcard : (Finset.Ico 1 (n l)).card ≤ n l := by
                rw [Nat.card_Ico]
                omega
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hε.le
      have hc_le : ∀ (ϕ : CWParam1D Z d r) (j : ℕ), c ϕ j ≤ ϕ.edgeSpeed l / (n l : ℝ) := by
        intro ϕ j
        dsimp only [c]
        split_ifs with hj
        · have hsub : Icc (grid l j) (grid l (j + 1)) ⊆ Icc 0 1 :=
            Icc_subset_Icc (hgrid_mem l j (by omega)).1 (hgrid_mem l (j + 1) (by omega)).2
          have hlip :=
            (convex_Icc (grid l j) (grid l (j + 1))).norm_image_sub_le_of_norm_derivWithin_le
              (((ϕ.edge_contDiff l).differentiableOn (by positivity)).mono hsub)
              (fun x hx ↦ (hspeed_sub ϕ j hj x hx).le)
              (left_mem_Icc.mpr (hgrid_strict l (Nat.lt_succ_self j)).le)
              (right_mem_Icc.mpr (hgrid_strict l (Nat.lt_succ_self j)).le)
          rw [Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (hgrid_strict l (Nat.lt_succ_self j)).le),
            hstep_len j, mul_one_div] at hlip
          exact hlip
        · exact le_rfl
      have hcurv_X_j : ∀ j,
          ϕX.edgeSpeed l / (n l : ℝ) - c ϕX j ≤
            M ^ 2 * (ϕX.edgeSpeed l / (n l : ℝ)) ^ 3 / 24 := by
        intro j
        dsimp only [c]
        split_ifs with hj
        · have hlt : grid l j < grid l (j + 1) := hgrid_strict l (Nat.lt_succ_self j)
          have hsub : Icc (grid l j) (grid l (j + 1)) ⊆ Icc 0 1 :=
            Icc_subset_Icc (hgrid_mem l j (by omega)).1 (hgrid_mem l (j + 1) (by omega)).2
          have hmid := arclength_sub_chord_le_of_second_derivWithin_le hlt
            ((ϕX.edge_contDiff l).of_le hr |>.mono hsub) (ϕX.edgeSpeed_pos l)
            (fun u hu_mem ↦ hspeed_sub ϕX j hj u hu_mem) hM
            (fun u hu_mem ↦ hcurv_subX j hj u hu_mem)
          have hlen_eq : ϕX.edgeSpeed l * (grid l (j + 1) - grid l j) =
              ϕX.edgeSpeed l / (n l : ℝ) := by
            rw [hstep_len j]
            ring
          simpa [hlen_eq] using hmid
        · rw [sub_self]
          have hsp_nn : 0 ≤ ϕX.edgeSpeed l := (ϕX.edgeSpeed_pos l).le
          positivity
      have hchord_diff_j : ∀ j, c ϕX j - 2 * ε ≤ c ϕY j := by
        intro j
        dsimp only [c]
        split_ifs with hj
        · have h1 : ‖ϕX.edge l (grid l (j + 1)) - ϕX.edge l (grid l j)‖ ≤
              ‖ϕX.edge l (grid l (j + 1)) - ϕY.edge l (grid l (j + 1))‖ +
                ‖ϕY.edge l (grid l (j + 1)) - ϕY.edge l (grid l j)‖ +
                ‖ϕY.edge l (grid l j) - ϕX.edge l (grid l j)‖ := by
            calc
              ‖ϕX.edge l (grid l (j + 1)) - ϕX.edge l (grid l j)‖ =
                  ‖(ϕX.edge l (grid l (j + 1)) - ϕY.edge l (grid l (j + 1))) +
                    (ϕY.edge l (grid l (j + 1)) - ϕY.edge l (grid l j)) +
                    (ϕY.edge l (grid l j) - ϕX.edge l (grid l j))‖ := by abel_nf
              _ ≤ ‖(ϕX.edge l (grid l (j + 1)) - ϕY.edge l (grid l (j + 1))) +
                    (ϕY.edge l (grid l (j + 1)) - ϕY.edge l (grid l j))‖ +
                    ‖ϕY.edge l (grid l j) - ϕX.edge l (grid l j)‖ := norm_add_le _ _
              _ ≤ ‖ϕX.edge l (grid l (j + 1)) - ϕY.edge l (grid l (j + 1))‖ +
                    ‖ϕY.edge l (grid l (j + 1)) - ϕY.edge l (grid l j)‖ +
                    ‖ϕY.edge l (grid l j) - ϕX.edge l (grid l j)‖ := by
                  gcongr; exact norm_add_le _ _
          have he1 := he_le_ε l _ (hgrid_mem l (j + 1) (by omega))
          have he0 : ‖ϕY.edge l (grid l j) - ϕX.edge l (grid l j)‖ ≤ ε := by
            rw [norm_sub_rev]
            exact he_le_ε l _ (hgrid_mem l j (by omega))
          linarith
        · have hLX_le : ϕX.edgeSpeed l ≤ ϕY.edgeSpeed l + ε := by
            linarith [(abs_le.mp (hsp_le_ε l)).2]
          have hn_ge_one : (1 : ℝ) ≤ n l := by exact_mod_cast hn_pos l
          have hdiv_le : ϕX.edgeSpeed l / (n l : ℝ) ≤ ϕY.edgeSpeed l / (n l : ℝ) + ε := by
            calc
              ϕX.edgeSpeed l / (n l : ℝ) ≤ (ϕY.edgeSpeed l + ε) / (n l : ℝ) :=
                div_le_div_of_nonneg_right hLX_le hnp.le
              _ = ϕY.edgeSpeed l / (n l : ℝ) + ε / (n l : ℝ) := add_div _ _ _
              _ ≤ ϕY.edgeSpeed l / (n l : ℝ) + ε := by linarith [div_le_self hε.le hn_ge_one]
          linarith
      have hmul1 :=
        mul_le_mul_of_nonneg_left (hint_edge_ncard_le ϕX) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hmul2 :=
        mul_le_mul_of_nonneg_left (hint_edge_ncard_le ϕY) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have heb := marshBeersEdgeBound_le (ϕX.edgeSpeed_pos l) (ϕY.edgeSpeed_pos l) hε
        (hsp_le_ε l) (hc_le ϕY) hcurv_X_j hchord_diff_j
      dsimp only [n] at hmul1 hmul2 hint3_le hint4_le
      linarith
    have hrhs_int_eq : ∫ t in Icc (-a) a, rhs t =
        (∫ t in Icc (-a) a, ∑ w : V,
          |(if inner ℝ (ϕX.vertex w) v ≤ t then (1 : ℝ) else 0) -
            (if inner ℝ (ϕY.vertex w) v ≤ t then (1 : ℝ) else 0)|) +
        ∑ l : Λ, ∫ t in Icc (-a) a, (
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n l),
            |((Icc (grid l j) (grid l (j + 1)) ∩ fX l ⁻¹' {t}).ncard : ℝ) -
              (Icc (min (fX l (grid l j)) (fX l (grid l (j + 1))))
                (max (fX l (grid l j)) (fX l (grid l (j + 1))))).indicator 1 t| +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n l),
            |((Icc (grid l j) (grid l (j + 1)) ∩ fY l ⁻¹' {t}).ncard : ℝ) -
              (Icc (min (fY l (grid l j)) (fY l (grid l (j + 1))))
                (max (fY l (grid l j)) (fY l (grid l (j + 1))))).indicator 1 t| +
          ∑ j ∈ Finset.range (n l),
            |(if max (fX l (grid l j)) (fX l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0) -
              (if max (fY l (grid l j)) (fY l (grid l (j + 1))) ≤ t then (1 : ℝ) else 0)| +
          ∑ j ∈ Finset.Ico 1 (n l),
            |(if fX l (grid l j) ≤ t then (1 : ℝ) else 0) -
              (if fY l (grid l j) ≤ t then (1 : ℝ) else 0)|) := by
      dsimp only [rhs]
      rw [integral_add
          (integrable_finset_sum Finset.univ fun w _ ↦ hint_ind_term _ _)
          (integrable_finset_sum Finset.univ fun l _ ↦ hint_edge_term l),
        integral_finset_sum Finset.univ fun l _ ↦ hint_edge_term l]
    have hsum_edges := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hedge_sum_le l
    dsimp only [marshBeersModulus]
    linarith [hmono, hrhs_int_eq, hv_sum_le, hsum_edges]
  · simp only [ciSup_neg hv, Real.sSup_empty]
    exact marshBeersModulus_nonneg Z M ϕX.edgeSpeed hε.le

/-- Zero-curvature base case of `marshBeers_ect_dist_le` (piecewise-linear one-dimensional CW
complexes, where `M = 0` and each one-cell uses `marshBeersSubdivCount 0 L ε = 1` subdivision). -/
theorem marshBeers_ect_dist_le_zero_curvature {V Λ : Type} [Fintype V] [Fintype Λ]
    {Z : CWSchema1D V Λ} {d : ℕ} {r : WithTop ℕ∞} (hr : 2 ≤ r)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ϕX ϕY : CWParam1D Z d r)
    (hX_flat : ∀ l, ∀ u ∈ Icc (0 : ℝ) 1,
      derivWithin (derivWithin (ϕX.edge l) (Icc 0 1)) (Icc 0 1) u = 0)
    (hdist : ϕX.dist ϕY < ε) :
    ectDist a ϕX.image ϕY.image ≤ marshBeersModulus Z 0 ϕX.edgeSpeed ε := by
  refine marshBeers_ect_dist_le hr a le_rfl hε ϕX ϕY ⟨le_rfl, fun l u hu ↦ ?_⟩ hdist
  simp [hX_flat l u hu]

/-- Positivity of `marshBeersModulus` on any schema with at least one vertex when `0 < ε`. -/
theorem marshBeersModulus_pos {V Λ : Type*} [Fintype V] [Fintype Λ] [Nonempty V]
    (Z : CWSchema1D V Λ) (M : ℝ) (L : Λ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < marshBeersModulus Z M L ε := by
  dsimp only [marshBeersModulus]
  have hv_pos : 0 < (Fintype.card V : ℝ) * ε :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hε
  have he_nn : 0 ≤ ∑ l : Λ, marshBeersEdgeTerm M (L l) ε := by
    refine Finset.sum_nonneg fun l _ ↦ ?_
    dsimp only [marshBeersEdgeTerm]
    split_ifs <;> positivity
  linarith

end PaperLib.AlgebraicTopology
