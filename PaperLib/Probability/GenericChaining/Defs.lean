/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MetricMeasure.QuasiMetric
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Generic Chaining Foundations: Pseudo-Quasimetrics, $\gamma_2$, and Dudley's Bound

Foundational theory of Talagrand's generic chaining functional $\gamma_2(T, d)$ on
pseudo-$K$-quasimetric spaces, nested admissible partition sequences ($N_0 = 1$,
$N_{h+1} = 2^{2^{h+1}}$), entropy numbers $e_n(T, d)$, canonical Voronoi-refinement partitions,
Dudley's entropy-series upper bounds, symmetric seminorm bounds, and sharpness witnesses.

## Main declarations

* **Pseudo-quasimetrics & diameters**: `IsPseudoQuasiMetric`,
  `MeasureTheory.QuasiMetric.IsQuasiMetric.toPseudoQuasiMetric`, `isPseudoQuasiMetric_dist`,
  `isPseudoQuasiMetric_seminorm`, `isPseudoQuasiMetric_{zero,comp,const_mul,max,add,finset_sup'}`,
  `quasiClosedBall`, `quasiOpenBall`, `quasiClosedBallOn`, `quasiOpenBallOn`, `quasiEDiam`,
  `quasiDiam`.
* **Admissible partitions & $\gamma_2$**: `admissibleCard`, `IsAdmissiblePartitionSeq`, `cellOf`,
  `IsAdmissiblePartitionSeq.exists_pullback`,
  `exists_isAdmissiblePartitionSeq_singleton_tail_of_le`, `ennrealCellCost`, `ennrealGamma2`,
  `gamma2`, `quasiEDiam_le_ennrealGamma2`, `ennrealGamma2_mono`, `ennrealGamma2_const_mul`,
  `ennrealGamma2_le_of_lipschitz`, `ennrealGamma2_lt_top_of_finite`.
* **Entropy numbers & Dudley bounds**: `HasQuasiCover`, `HasExternalQuasiCover`,
  `HasExternalQuasiCover.toInternal`, `ennrealEntropyNumber`, `entropyNumber`,
  `IsPseudoQuasiMetric.exists_isAdmissiblePartitionSeq_of_externalCovers`,
  `IsPseudoQuasiMetric.ennrealGamma2_le_quasiEDiam_add_dyadicEntropy`,
  `IsPseudoQuasiMetric.ennrealGamma2_le_dudley`,
  `IsPseudoQuasiMetric.ennrealGamma2_le_five_mul_dudley`,
  `IsPseudoQuasiMetric.gamma2_le_five_mul_dudley`,
  `ennrealGamma2_seminorm_le_seven_mul_dyadicEntropy`,
  `ennrealGamma2_closedBall_seminorm_le_seven_mul_dyadicEntropy`.
* **Witnesses**: `isPseudoQuasiMetric_sq_sub_two`, `not_isPseudoQuasiMetric_sq_sub_one`,
  `not_isQuasiMetric_zero_real`, `not_isPseudoQuasiMetric_asymm_fin2`,
  `ennrealGamma2_univ_fin2_discrete`, `gamma2_univ_fin2_discrete`,
  `not_isAdmissiblePartitionSeq_fin2_const_singletons`.
-/

@[expose] public section

open Set
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Pseudo-$K$-Quasimetrics, Quasi-Balls, and Quasi-Diameters -/

section PseudoQuasiMetric
variable {X Y : Type*} {d d₁ d₂ : X → X → ℝ} {K K₁ K₂ : ℝ}

/-- A symmetric nonnegative function `d : X → X → ℝ` vanishing on the diagonal is a
*pseudo-`K`-quasimetric* (`1 ≤ K`) if `d x z ≤ K * (d x y + d y z)`. Unlike
`MeasureTheory.QuasiMetric.IsQuasiMetric`, distinct points may have distance `0`. -/
structure IsPseudoQuasiMetric (d : X → X → ℝ) (K : ℝ) : Prop where
  /-- The quasimetric triangle constant satisfies `1 ≤ K`. -/
  one_le : 1 ≤ K
  /-- Distances are nonnegative. -/
  nonneg : ∀ x y, 0 ≤ d x y
  /-- Self-distances vanish. -/
  self : ∀ x, d x x = 0
  /-- Symmetry of distances. -/
  symm : ∀ x y, d x y = d y x
  /-- Relaxed triangle inequality with constant `K`. -/
  triangle : ∀ x y z, d x z ≤ K * (d x y + d y z)

@[simp, grind =] theorem isPseudoQuasiMetric_iff :
    IsPseudoQuasiMetric d K ↔
      1 ≤ K ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧
        (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ K * (d x y + d y z)) :=
  ⟨fun h ↦ ⟨h.one_le, h.nonneg, h.self, h.symm, h.triangle⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Monotonicity of `IsPseudoQuasiMetric` in the constant (`K ≤ K'`). -/
theorem IsPseudoQuasiMetric.mono_const (h : IsPseudoQuasiMetric d K) {K' : ℝ} (hK : K ≤ K') :
    IsPseudoQuasiMetric d K' :=
  ⟨h.one_le.trans hK, h.nonneg, h.self, h.symm, fun x y z ↦ (h.triangle x y z).trans
    (mul_le_mul_of_nonneg_right hK (add_nonneg (h.nonneg x y) (h.nonneg y z)))⟩

theorem IsPseudoQuasiMetric.pos_const (h : IsPseudoQuasiMetric d K) : 0 < K :=
  lt_of_lt_of_le zero_lt_one h.one_le

theorem IsPseudoQuasiMetric.nonneg_const (h : IsPseudoQuasiMetric d K) : 0 ≤ K := h.pos_const.le

/-- Every point-separating `MeasureTheory.QuasiMetric.IsQuasiMetric` is a pseudo-quasimetric. -/
theorem _root_.MeasureTheory.QuasiMetric.IsQuasiMetric.toPseudoQuasiMetric
    (h : MeasureTheory.QuasiMetric.IsQuasiMetric d K) : IsPseudoQuasiMetric d K :=
  ⟨h.one_le, h.nonneg, h.self, h.symm, h.triangle⟩

/-- The identically zero distance is a pseudo-`1`-quasimetric. -/
theorem isPseudoQuasiMetric_zero : IsPseudoQuasiMetric (fun _ _ : X ↦ (0 : ℝ)) 1 :=
  ⟨le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ by norm_num⟩

/-- Every pseudometric space distance `dist` is a pseudo-`1`-quasimetric. -/
theorem isPseudoQuasiMetric_dist [PseudoMetricSpace X] :
    IsPseudoQuasiMetric (dist : X → X → ℝ) 1 :=
  ⟨le_rfl, fun _ _ ↦ dist_nonneg, dist_self, dist_comm,
    fun x y z ↦ by rw [one_mul]; exact dist_triangle x y z⟩

/-- Every real seminorm `p` induces a pseudo-`1`-quasimetric `fun x y ↦ p (x - y)`. -/
theorem isPseudoQuasiMetric_seminorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) : IsPseudoQuasiMetric (fun x y : E ↦ p (x - y)) 1 :=
  ⟨le_rfl, fun _ _ ↦ apply_nonneg p _, fun _ ↦ by simp, fun _ _ ↦ by rw [← map_neg_eq_map, neg_sub],
    fun x y z ↦ by rw [one_mul, show x - z = (x - y) + (y - z) by abel]; exact map_add_le_add p _ _⟩

/-- Pullback of a pseudo-`K`-quasimetric along `f : Y → X`. -/
theorem isPseudoQuasiMetric_comp (h : IsPseudoQuasiMetric d K) (f : Y → X) :
    IsPseudoQuasiMetric (fun x y ↦ d (f x) (f y)) K :=
  ⟨h.one_le, fun x y ↦ h.nonneg (f x) (f y), fun x ↦ h.self (f x),
    fun x y ↦ h.symm (f x) (f y), fun x y z ↦ h.triangle (f x) (f y) (f z)⟩

/-- Nonnegative scalar multiples preserve pseudo-`K`-quasimetrics. -/
theorem isPseudoQuasiMetric_const_mul (h : IsPseudoQuasiMetric d K) {c : ℝ} (hc : 0 ≤ c) :
    IsPseudoQuasiMetric (fun x y ↦ c * d x y) K :=
  ⟨h.one_le, fun x y ↦ mul_nonneg hc (h.nonneg x y), fun x ↦ by rw [h.self, mul_zero],
    fun x y ↦ by rw [h.symm], fun x y z ↦
      (mul_le_mul_of_nonneg_left (h.triangle x y z) hc).trans_eq (by ring)⟩

/-- Pointwise maximum of two pseudo-quasimetrics has constant `max K₁ K₂`. -/
theorem isPseudoQuasiMetric_max (h₁ : IsPseudoQuasiMetric d₁ K₁)
    (h₂ : IsPseudoQuasiMetric d₂ K₂) :
    IsPseudoQuasiMetric (fun x y ↦ max (d₁ x y) (d₂ x y)) (max K₁ K₂) :=
  let hK : 0 ≤ max K₁ K₂ := h₁.nonneg_const.trans (le_max_left _ _)
  ⟨h₁.one_le.trans (le_max_left _ _), fun x y ↦ (h₁.nonneg x y).trans (le_max_left _ _),
    fun x ↦ by simp [h₁.self, h₂.self], fun x y ↦ by rw [h₁.symm, h₂.symm], fun x y z ↦
      max_le (((h₁.mono_const (le_max_left _ _)).triangle x y z).trans <|
          mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_left _ _)) hK)
        (((h₂.mono_const (le_max_right _ _)).triangle x y z).trans <|
          mul_le_mul_of_nonneg_left (add_le_add (le_max_right _ _) (le_max_right _ _)) hK)⟩

/-- Pointwise sum of two pseudo-quasimetrics has constant `max K₁ K₂`. -/
theorem isPseudoQuasiMetric_add (h₁ : IsPseudoQuasiMetric d₁ K₁)
    (h₂ : IsPseudoQuasiMetric d₂ K₂) :
    IsPseudoQuasiMetric (fun x y ↦ d₁ x y + d₂ x y) (max K₁ K₂) :=
  ⟨h₁.one_le.trans (le_max_left _ _), fun x y ↦ add_nonneg (h₁.nonneg x y) (h₂.nonneg x y),
    fun x ↦ by simp [h₁.self, h₂.self], fun x y ↦ by rw [h₁.symm, h₂.symm], fun x y z ↦ by
      linarith [(h₁.mono_const (le_max_left K₁ K₂)).triangle x y z,
        (h₂.mono_const (le_max_right K₁ K₂)).triangle x y z]⟩

/-- Finite nonempty supremum of pseudo-`K`-quasimetrics is a pseudo-`K`-quasimetric. -/
theorem isPseudoQuasiMetric_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → X → X → ℝ} (hf : ∀ i ∈ s, IsPseudoQuasiMetric (f i) K) :
    IsPseudoQuasiMetric (fun x y ↦ s.sup' hs (fun i ↦ f i x y)) K := by
  have ⟨i₀, hi₀⟩ := hs; have hK1 : 1 ≤ K := (hf i₀ hi₀).one_le
  exact ⟨hK1, fun x y ↦ ((hf i₀ hi₀).nonneg x y).trans (Finset.le_sup' (f · x y) hi₀),
    fun x ↦ le_antisymm (Finset.sup'_le hs _ fun i hi ↦ ((hf i hi).self x).le)
      (((hf i₀ hi₀).self x).ge.trans (Finset.le_sup' (f · x x) hi₀)),
    fun x y ↦ Finset.sup'_congr hs rfl fun i hi ↦ (hf i hi).symm x y, fun x y z ↦
      Finset.sup'_le hs _ fun i hi ↦ (hf i hi).triangle x y z |>.trans <|
        mul_le_mul_of_nonneg_left (add_le_add (Finset.le_sup' (f · x y) hi)
          (Finset.le_sup' (f · y z) hi)) (zero_le_one.trans hK1)⟩

/-- The closed quasi-ball `{y | d x y ≤ r}` centered at `x` of radius `r`. -/
def quasiClosedBall (d : X → X → ℝ) (x : X) (r : ℝ) : Set X := {y | d x y ≤ r}

lemma quasiClosedBall_def (d : X → X → ℝ) (x : X) (r : ℝ) :
    quasiClosedBall d x r = {y | d x y ≤ r} := rfl

@[simp, grind =] theorem mem_quasiClosedBall {x y : X} {r : ℝ} :
    y ∈ quasiClosedBall d x r ↔ d x y ≤ r := Iff.rfl

/-- The open quasi-ball `{y | d x y < r}` centered at `x` of radius `r`. -/
def quasiOpenBall (d : X → X → ℝ) (x : X) (r : ℝ) : Set X := {y | d x y < r}

lemma quasiOpenBall_def (d : X → X → ℝ) (x : X) (r : ℝ) :
    quasiOpenBall d x r = {y | d x y < r} := rfl

@[simp, grind =] theorem mem_quasiOpenBall {x y : X} {r : ℝ} :
    y ∈ quasiOpenBall d x r ↔ d x y < r := Iff.rfl

/-- `quasiOpenBall` coincides with `MeasureTheory.QuasiMetric.qball`. -/
theorem quasiOpenBall_eq_qball (d : X → X → ℝ) (x : X) (r : ℝ) :
    quasiOpenBall d x r = MeasureTheory.QuasiMetric.qball d x r := rfl

/-- The closed quasi-ball restricted to `T`, `{y ∈ T | d x y ≤ r}`. -/
def quasiClosedBallOn (d : X → X → ℝ) (T : Set X) (x : X) (r : ℝ) : Set X := {y ∈ T | d x y ≤ r}

lemma quasiClosedBallOn_def (d : X → X → ℝ) (T : Set X) (x : X) (r : ℝ) :
    quasiClosedBallOn d T x r = {y ∈ T | d x y ≤ r} := rfl

@[simp, grind =] theorem mem_quasiClosedBallOn {T : Set X} {x y : X} {r : ℝ} :
    y ∈ quasiClosedBallOn d T x r ↔ y ∈ T ∧ d x y ≤ r := Iff.rfl

/-- The open quasi-ball restricted to `T`, `{y ∈ T | d x y < r}`. -/
def quasiOpenBallOn (d : X → X → ℝ) (T : Set X) (x : X) (r : ℝ) : Set X := {y ∈ T | d x y < r}

lemma quasiOpenBallOn_def (d : X → X → ℝ) (T : Set X) (x : X) (r : ℝ) :
    quasiOpenBallOn d T x r = {y ∈ T | d x y < r} := rfl

@[simp, grind =] theorem mem_quasiOpenBallOn {T : Set X} {x y : X} {r : ℝ} :
    y ∈ quasiOpenBallOn d T x r ↔ y ∈ T ∧ d x y < r := Iff.rfl

theorem quasiClosedBallOn_subset (d : X → X → ℝ) (T : Set X) (x : X) (r : ℝ) :
    quasiClosedBallOn d T x r ⊆ T := fun _ h ↦ h.1

theorem quasiClosedBallOn_subset_quasiClosedBall (d : X → X → ℝ) (T : Set X) (x : X) (r : ℝ) :
    quasiClosedBallOn d T x r ⊆ quasiClosedBall d x r := fun _ h ↦ h.2

/-- On a pseudometric space, `quasiClosedBall dist x r` coincides with `Metric.closedBall x r`. -/
theorem quasiClosedBall_dist_eq [PseudoMetricSpace X] (x : X) (r : ℝ) :
    quasiClosedBall (dist : X → X → ℝ) x r = Metric.closedBall x r := by
  ext y; simp [Metric.mem_closedBall, dist_comm]

/-- Extended nonnegative diameter `⨆ x ∈ A, ⨆ y ∈ A, ENNReal.ofReal (d x y)`. -/
noncomputable def quasiEDiam (d : X → X → ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨆ x ∈ A, ⨆ y ∈ A, ENNReal.ofReal (d x y)

lemma quasiEDiam_def (d : X → X → ℝ) (A : Set X) :
    quasiEDiam d A = ⨆ x ∈ A, ⨆ y ∈ A, ENNReal.ofReal (d x y) := rfl

/-- Real-valued diameter `(quasiEDiam d A).toReal` (`0` if `quasiEDiam d A = ⊤`). -/
noncomputable def quasiDiam (d : X → X → ℝ) (A : Set X) : ℝ := (quasiEDiam d A).toReal

lemma quasiDiam_def (d : X → X → ℝ) (A : Set X) : quasiDiam d A = (quasiEDiam d A).toReal := rfl

theorem quasiEDiam_le_iff {A : Set X} {t : ℝ≥0∞} :
    quasiEDiam d A ≤ t ↔ ∀ x ∈ A, ∀ y ∈ A, ENNReal.ofReal (d x y) ≤ t := by
  simp only [quasiEDiam_def, iSup_le_iff]

theorem ofReal_le_quasiEDiam {A : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    ENNReal.ofReal (d x y) ≤ quasiEDiam d A := le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

theorem quasiEDiam_mono {A B : Set X} (h : A ⊆ B) : quasiEDiam d A ≤ quasiEDiam d B :=
  quasiEDiam_le_iff.mpr fun _ hx _ hy ↦ ofReal_le_quasiEDiam (h hx) (h hy)

@[simp, grind =] theorem quasiEDiam_empty (d : X → X → ℝ) :
    quasiEDiam d (∅ : Set X) = 0 := by simp [quasiEDiam_def]

@[simp, grind =] theorem quasiDiam_empty (d : X → X → ℝ) :
    quasiDiam d (∅ : Set X) = 0 := by simp [quasiDiam_def]

theorem quasiEDiam_singleton {x : X} (hx : d x x ≤ 0) : quasiEDiam d {x} = 0 :=
  le_antisymm (quasiEDiam_le_iff.mpr fun _ h1 _ h2 ↦ by
    rw [mem_singleton_iff.mp h1, mem_singleton_iff.mp h2]; exact (ENNReal.ofReal_eq_zero.mpr hx).le)
    bot_le

theorem IsPseudoQuasiMetric.quasiEDiam_singleton (h : IsPseudoQuasiMetric d K) (x : X) :
    quasiEDiam d {x} = 0 := ProbabilityTheory.quasiEDiam_singleton (h.self x).le

theorem quasiEDiam_mono_dist {A : Set X} (h : ∀ x ∈ A, ∀ y ∈ A, d₁ x y ≤ d₂ x y) :
    quasiEDiam d₁ A ≤ quasiEDiam d₂ A :=
  quasiEDiam_le_iff.mpr fun x hx y hy ↦
    (ENNReal.ofReal_le_ofReal (h x hx y hy)).trans (ofReal_le_quasiEDiam hx hy)

theorem quasiEDiam_const_mul (d : X → X → ℝ) (A : Set X) {c : ℝ} (hc : 0 ≤ c) :
    quasiEDiam (fun x y ↦ c * d x y) A = ENNReal.ofReal c * quasiEDiam d A := by
  simp only [quasiEDiam_def, ENNReal.ofReal_mul hc, ENNReal.mul_iSup]

theorem quasiEDiam_image_le {d' : Y → Y → ℝ} {f : X → Y} {A : Set X} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ A, ∀ y ∈ A, d' (f x) (f y) ≤ L * d x y) :
    quasiEDiam d' (f '' A) ≤ ENNReal.ofReal L * quasiEDiam d A :=
  quasiEDiam_le_iff.mpr <| by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (ENNReal.ofReal_le_ofReal (hlip x hx y hy)).trans <|
      (ENNReal.ofReal_mul hL).trans_le (mul_le_mul_right (ofReal_le_quasiEDiam hx hy) _)

theorem quasiEDiam_lt_top_of_finite {A : Set X} (hA : A.Finite) : quasiEDiam d A < ⊤ := by
  classical
  rcases hA.toFinset.eq_empty_or_nonempty with hE | hNE
  · simp [show A = ∅ by simpa using hE]
  · let M : ℝ := (hA.toFinset ×ˢ hA.toFinset).sup' (hNE.product hNE) fun p ↦ d p.1 p.2
    refine lt_of_le_of_lt (b := ENNReal.ofReal M) (quasiEDiam_le_iff.mpr fun x hx y hy ↦
      ENNReal.ofReal_le_ofReal <| Finset.le_sup' (f := fun p : X × X ↦ d p.1 p.2) (b := (x, y))
        (Finset.mem_product.mpr ⟨hA.mem_toFinset.mpr hx, hA.mem_toFinset.mpr hy⟩))
      ENNReal.ofReal_lt_top

/-- On a pseudometric space, `quasiEDiam dist A` coincides with `Metric.ediam A`. -/
theorem quasiEDiam_dist_eq [PseudoMetricSpace X] (A : Set X) :
    quasiEDiam (dist : X → X → ℝ) A = Metric.ediam A := by
  simp only [quasiEDiam_def, Metric.ediam, ← edist_dist]

theorem quasiDiam_nonneg (d : X → X → ℝ) (A : Set X) : 0 ≤ quasiDiam d A := ENNReal.toReal_nonneg

theorem quasiDiam_le_of_forall {A : Set X} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ A, ∀ y ∈ A, d x y ≤ r) : quasiDiam d A ≤ r :=
  ENNReal.toReal_le_of_le_ofReal hr <|
    quasiEDiam_le_iff.mpr fun x hx y hy ↦ ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- Closed quasi-ball diameter bound: `quasiEDiam d (quasiClosedBall d x r) ≤ 2 * K * r`. -/
theorem IsPseudoQuasiMetric.quasiEDiam_closedBall_le (h : IsPseudoQuasiMetric d K) (x : X)
    (r : ℝ) : quasiEDiam d (quasiClosedBall d x r) ≤ ENNReal.ofReal (2 * K * r) :=
  quasiEDiam_le_iff.mpr fun y hy z hz ↦ ENNReal.ofReal_le_ofReal <| by
    have h1 : d x y ≤ r := hy; have h2 : d x z ≤ r := hz
    have htri := h.triangle y x z; rw [h.symm y x] at htri; nlinarith [h.nonneg_const]

/-- Restricted closed quasi-ball diameter bound. -/
theorem IsPseudoQuasiMetric.quasiEDiam_closedBallOn_le (h : IsPseudoQuasiMetric d K) (T : Set X)
    (x : X) (r : ℝ) : quasiEDiam d (quasiClosedBallOn d T x r) ≤ ENNReal.ofReal (2 * K * r) :=
  (quasiEDiam_mono (quasiClosedBallOn_subset_quasiClosedBall d T x r)).trans
    (h.quasiEDiam_closedBall_le x r)
end PseudoQuasiMetric

/-! ### 2. Admissible Partition Sequences and Canonical Cells -/

section AdmissiblePartitions
variable {X : Type*}

/-- Talagrand's admissible cardinality sequence: `N_0 = 1` and `N_{h+1} = 2 ^ (2 ^ (h + 1))`. -/
def admissibleCard : ℕ → ℕ | 0 => 1 | h + 1 => 2 ^ (2 ^ (h + 1))

@[simp, grind =] theorem admissibleCard_zero : admissibleCard 0 = 1 := rfl

@[simp, grind =] theorem admissibleCard_succ (h : ℕ) :
    admissibleCard (h + 1) = 2 ^ (2 ^ (h + 1)) := rfl

theorem one_le_admissibleCard (h : ℕ) : 1 ≤ admissibleCard h := by
  cases h with | zero => exact le_rfl | succ _ => exact Nat.one_le_two_pow

theorem admissibleCard_pos (h : ℕ) : 0 < admissibleCard h :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_admissibleCard h)

theorem admissibleCard_mono : Monotone admissibleCard :=
  monotone_nat_of_le_succ fun h ↦ by
    cases h with
    | zero => decide
    | succ _ =>
      exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))

theorem admissibleCard_le_two_pow_two_pow (h : ℕ) : admissibleCard h ≤ 2 ^ (2 ^ h) := by
  cases h with | zero => decide | succ _ => exact le_rfl

theorem two_pow_two_pow_sub_one_le_admissibleCard (h : ℕ) :
    2 ^ (2 ^ h - 1) ≤ admissibleCard h := by
  cases h with
  | zero => decide
  | succ _ => exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ 1)

theorem le_admissibleCard (h : ℕ) : h ≤ admissibleCard h := by
  cases h with | zero => decide | succ _ => exact (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le

theorem admissibleCard_mul_le (h : ℕ) :
    admissibleCard h * admissibleCard h ≤ admissibleCard (h + 1) := by
  cases h with
  | zero => decide
  | succ k =>
    have heq : 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 2) := by ring
    simp only [admissibleCard_succ, ← pow_add, heq]; exact le_rfl

/-- A sequence `A : ℕ → Finset (Set X)` is an *admissible nested partition sequence* of `T` if at
each scale `h`, `A h` is a pairwise-disjoint finite cover of `T` by subsets of `T` of cardinality
at most `admissibleCard h`, and `A (h + 1)` refines `A h`. -/
structure IsAdmissiblePartitionSeq (T : Set X) (A : ℕ → Finset (Set X)) : Prop where
  /-- Cardinality bound `|A h| ≤ N_h` at every scale `h`. -/
  card_le : ∀ h, (A h).card ≤ admissibleCard h
  /-- Every cell of `A h` is a subset of `T`. -/
  subset_self : ∀ h, ∀ S ∈ A h, S ⊆ T
  /-- The cells of `A h` cover `T`. -/
  biUnion_eq : ∀ h, (⋃ S ∈ A h, S) = T
  /-- Cells at the same scale `h` are pairwise disjoint. -/
  pairwiseDisjoint : ∀ h, (A h : Set (Set X)).PairwiseDisjoint id
  /-- Refinement / nestedness: every cell of `A (h + 1)` lies in some cell of `A h`. -/
  nested : ∀ h, ∀ S ∈ A (h + 1), ∃ P ∈ A h, S ⊆ P

@[simp, grind =] theorem isAdmissiblePartitionSeq_iff {T : Set X} {A : ℕ → Finset (Set X)} :
    IsAdmissiblePartitionSeq T A ↔
      (∀ h, (A h).card ≤ admissibleCard h) ∧ (∀ h, ∀ S ∈ A h, S ⊆ T) ∧
      (∀ h, (⋃ S ∈ A h, S) = T) ∧ (∀ h, (A h : Set (Set X)).PairwiseDisjoint id) ∧
      (∀ h, ∀ S ∈ A (h + 1), ∃ P ∈ A h, S ⊆ P) :=
  ⟨fun h ↦ ⟨h.card_le, h.subset_self, h.biUnion_eq, h.pairwiseDisjoint, h.nested⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Canonical cell of `A h` containing `x`, defined without choice as
`⋃₀ {S | S ∈ A h ∧ x ∈ S}` (equals `∅` when no cell of `A h` contains `x`). -/
def cellOf (A : ℕ → Finset (Set X)) (h : ℕ) (x : X) : Set X := ⋃₀ {S : Set X | S ∈ A h ∧ x ∈ S}

lemma cellOf_def (A : ℕ → Finset (Set X)) (h : ℕ) (x : X) :
    cellOf A h x = ⋃₀ {S : Set X | S ∈ A h ∧ x ∈ S} := rfl

@[simp, grind =] theorem mem_cellOf {A : ℕ → Finset (Set X)} {h : ℕ} {x y : X} :
    y ∈ cellOf A h x ↔ ∃ S ∈ A h, x ∈ S ∧ y ∈ S := by
  simp only [cellOf_def, mem_sUnion, mem_ofPred_eq, and_assoc]

namespace IsAdmissiblePartitionSeq
variable {T : Set X} {A : ℕ → Finset (Set X)}
theorem existsUnique_mem (hA : IsAdmissiblePartitionSeq T A) (h : ℕ) {x : X} (hx : x ∈ T) :
    ∃! S, S ∈ A h ∧ x ∈ S := by
  obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.mp ((hA.biUnion_eq h).symm ▸ hx)
  exact ⟨S, ⟨hS, hxS⟩, fun S' ⟨hS', hxS'⟩ ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hA.pairwiseDisjoint h hS' hS hne) hxS' hxS⟩

theorem cellOf_eq_of_mem (hA : IsAdmissiblePartitionSeq T A) {h : ℕ} {S : Set X}
    (hS : S ∈ A h) {x : X} (hx : x ∈ S) : cellOf A h x = S := by
  ext y; rw [mem_cellOf]
  exact ⟨fun ⟨S', hS', hxS', hyS'⟩ ↦ by
    by_cases heq : S' = S; · exact heq ▸ hyS'
    · exact (Set.disjoint_left.mp (hA.pairwiseDisjoint h hS' hS heq) hxS' hx).elim,
    fun hy ↦ ⟨S, hS, hx, hy⟩⟩

theorem cellOf_mem (hA : IsAdmissiblePartitionSeq T A) (h : ℕ) {x : X} (hx : x ∈ T) :
    cellOf A h x ∈ A h := by
  obtain ⟨S, ⟨hS, hxS⟩, _⟩ := hA.existsUnique_mem h hx; rwa [hA.cellOf_eq_of_mem hS hxS]

theorem mem_cellOf_self (hA : IsAdmissiblePartitionSeq T A) (h : ℕ) {x : X} (hx : x ∈ T) :
    x ∈ cellOf A h x := by
  obtain ⟨S, ⟨hS, hxS⟩, _⟩ := hA.existsUnique_mem h hx; rwa [hA.cellOf_eq_of_mem hS hxS]

theorem cellOf_subset (hA : IsAdmissiblePartitionSeq T A) (h : ℕ) (x : X) :
    cellOf A h x ⊆ T := fun _ hy ↦
  let ⟨S, hS, _, hyS⟩ := mem_cellOf.mp hy; hA.subset_self h S hS hyS

theorem cellOf_eq_empty_of_notMem (hA : IsAdmissiblePartitionSeq T A) (h : ℕ) {x : X}
    (hx : x ∉ T) : cellOf A h x = ∅ := by
  ext y; simp only [mem_cellOf, mem_empty_iff_false, iff_false]
  rintro ⟨S, hS, hxS, _⟩; exact hx (hA.subset_self h S hS hxS)

theorem cellOf_zero (hA : IsAdmissiblePartitionSeq T A) {x : X} (hx : x ∈ T) :
    cellOf A 0 x = T := by
  have hS := hA.cellOf_mem 0 hx
  obtain ⟨S₀, hS₀⟩ :=
    Finset.card_eq_one.mp (le_antisymm (hA.card_le 0) (Finset.card_pos.mpr ⟨_, hS⟩))
  have heq : cellOf A 0 x = S₀ := by rwa [hS₀, Finset.mem_singleton] at hS
  have hu := hA.biUnion_eq 0; rw [hS₀] at hu; simpa [heq] using hu

theorem cellOf_succ_subset (hA : IsAdmissiblePartitionSeq T A) (h : ℕ) {x : X} (hx : x ∈ T) :
    cellOf A (h + 1) x ⊆ cellOf A h x := by
  obtain ⟨P, hP, hsub⟩ := hA.nested h (cellOf A (h + 1) x) (hA.cellOf_mem (h + 1) hx)
  rw [hA.cellOf_eq_of_mem hP (hsub (hA.mem_cellOf_self (h + 1) hx))]; exact hsub

theorem cellOf_anti (hA : IsAdmissiblePartitionSeq T A) {x : X} (hx : x ∈ T) :
    Antitone (fun h ↦ cellOf A h x) := antitone_nat_of_succ_le fun h ↦ hA.cellOf_succ_subset h hx
end IsAdmissiblePartitionSeq

/-- The constant singleton partition sequence `h ↦ {T}` is always admissible. -/
theorem isAdmissiblePartitionSeq_const (T : Set X) :
    IsAdmissiblePartitionSeq T (fun _ ↦ {T}) :=
  ⟨fun h ↦ by simpa using one_le_admissibleCard h, fun _ _ hS ↦ (Finset.mem_singleton.mp hS).le,
    fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ hS ↦ ⟨T, Finset.mem_singleton_self T, (Finset.mem_singleton.mp hS).le⟩⟩

/-- The empty partition sequence `h ↦ ∅` is admissible for `∅`. -/
theorem isAdmissiblePartitionSeq_empty : IsAdmissiblePartitionSeq (∅ : Set X) (fun _ ↦ ∅) :=
  ⟨fun _ ↦ Nat.zero_le _, fun _ _ hS ↦ (Finset.notMem_empty _ hS).elim, fun _ ↦ by simp,
    fun _ ↦ by simp, fun _ _ hS ↦ (Finset.notMem_empty _ hS).elim⟩

/-- Pullback of an admissible partition sequence of `T` along any map `g : Y → X` sending `S` into
`T`. -/
theorem IsAdmissiblePartitionSeq.exists_pullback {Y : Type*} {T : Set X} {S : Set Y}
    {A : ℕ → Finset (Set X)} (hA : IsAdmissiblePartitionSeq T A) {g : Y → X}
    (hg : ∀ y ∈ S, g y ∈ T) :
    ∃ B : ℕ → Finset (Set Y), IsAdmissiblePartitionSeq S B ∧
      ∀ h, ∀ y ∈ S, ∀ z ∈ cellOf B h y, g z ∈ cellOf A h (g y) := by
  classical
  refine ⟨fun h ↦ (A h).image (fun U ↦ {y ∈ S | g y ∈ U}),
    ⟨fun h ↦ Finset.card_image_le.trans (hA.card_le h),
      fun _ _ hV ↦ let ⟨_, _, h⟩ := Finset.mem_image.mp hV; h ▸ fun _ hy ↦ hy.1,
      fun h ↦ by
        ext y; simp only [mem_iUnion, exists_prop]
        exact ⟨fun ⟨_, hV, hyV⟩ ↦ let ⟨_, _, h⟩ := Finset.mem_image.mp hV; (h ▸ hyV).1,
          fun hy ↦ let ⟨U, ⟨hU, hgy⟩, _⟩ := hA.existsUnique_mem h (hg y hy)
            ⟨{y' ∈ S | g y' ∈ U}, Finset.mem_image_of_mem _ hU, hy, hgy⟩⟩,
      fun h _ hV₁ _ hV₂ hne ↦ by
        obtain ⟨U₁, hU₁, rfl⟩ := Finset.mem_image.mp hV₁
        obtain ⟨U₂, hU₂, rfl⟩ := Finset.mem_image.mp hV₂
        exact Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ Set.disjoint_left.mp
          (hA.pairwiseDisjoint h hU₁ hU₂ (fun heq ↦ hne (by rw [heq]))) hy₁.2 hy₂.2,
      fun h _ hV ↦ by
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hV; obtain ⟨P, hP, hUP⟩ := hA.nested h U hU
        exact ⟨{y ∈ S | g y ∈ P}, Finset.mem_image_of_mem _ hP, fun _ hy ↦ ⟨hy.1, hUP hy.2⟩⟩⟩,
    fun _ _ _ _ hz ↦ by
      obtain ⟨_, hV, hyV, hzV⟩ := mem_cellOf.mp hz
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hV; exact mem_cellOf.mpr ⟨U, hU, hyV.2, hzV.2⟩⟩

/-- Restricting an admissible partition sequence of `T` to any subset `S ⊆ T`. -/
theorem IsAdmissiblePartitionSeq.exists_restrict {T S : Set X} {A : ℕ → Finset (Set X)}
    (hA : IsAdmissiblePartitionSeq T A) (hST : S ⊆ T) :
    ∃ B : ℕ → Finset (Set X), IsAdmissiblePartitionSeq S B ∧
      ∀ h, ∀ x ∈ S, cellOf B h x ⊆ cellOf A h x :=
  hA.exists_pullback (g := id) fun _ hx ↦ hST hx

/-- Pulling back an admissible partition sequence of a nonempty set `T` along an arbitrary
(possibly non-injective) map `f : X → Y` via a right-inverse section on `f '' T`. -/
theorem IsAdmissiblePartitionSeq.exists_image_of_nonempty {Y : Type*} {T : Set X}
    {A : ℕ → Finset (Set X)} (hA : IsAdmissiblePartitionSeq T A) (hT : T.Nonempty) (f : X → Y) :
    ∃ (B : ℕ → Finset (Set Y)) (g : Y → X),
      IsAdmissiblePartitionSeq (f '' T) B ∧ (∀ y ∈ f '' T, g y ∈ T ∧ f (g y) = y) ∧
      ∀ h, ∀ y ∈ f '' T, ∀ z ∈ cellOf B h y, g z ∈ cellOf A h (g y) := by
  classical
  obtain ⟨x₀, _⟩ := hT
  choose g hg using (fun y ↦ if hy : y ∈ f '' T then
    let ⟨x, hxT, hfx⟩ := hy; ⟨x, fun _ ↦ ⟨hxT, hfx⟩⟩ else ⟨x₀, fun h ↦ (hy h).elim⟩ :
    ∀ y : Y, ∃ x : X, y ∈ f '' T → x ∈ T ∧ f x = y)
  obtain ⟨B, hB, hcell⟩ := hA.exists_pullback (S := f '' T) (g := g) fun y hy ↦ (hg y hy).1
  exact ⟨B, g, hB, hg, hcell⟩

/-- A finite set `T` with `|T| ≤ admissibleCard h₀` admits an admissible partition sequence that
splits into singletons for all scales `h ≥ h₀`. -/
theorem exists_isAdmissiblePartitionSeq_singleton_tail_of_le {T : Set X} (hT : T.Finite) {h₀ : ℕ}
    (hle : hT.toFinset.card ≤ admissibleCard h₀) :
    ∃ A : ℕ → Finset (Set X), IsAdmissiblePartitionSeq T A ∧
      ∀ h ≥ h₀, ∀ x ∈ T, cellOf A h x = {x} := by
  classical
  let s : Finset X := hT.toFinset; let B : Finset (Set X) := s.image ({·})
  rcases s.eq_empty_or_nonempty with hE | _
  · exact (by simpa [s] using hE : T = ∅) ▸
      ⟨fun _ ↦ ∅, isAdmissiblePartitionSeq_empty, fun _ _ _ hx ↦ hx.elim⟩
  have hBsub : ∀ S ∈ B, S ⊆ T := fun _ hS ↦ by
    obtain ⟨_, hx, rfl⟩ := Finset.mem_image.mp hS
    exact singleton_subset_iff.mpr (hT.mem_toFinset.mp hx)
  have hBu : (⋃ S ∈ B, S) = T := by
    ext x; simp only [B, mem_iUnion, exists_prop, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨_, hy, hye⟩, hxy⟩ ↦ mem_singleton_iff.mp (hye ▸ hxy) ▸ hT.mem_toFinset.mp hy,
      fun hx ↦ ⟨{x}, ⟨x, hT.mem_toFinset.mpr hx, rfl⟩, mem_singleton x⟩⟩
  have hBdisj : (B : Set (Set X)).PairwiseDisjoint id := fun _ h₁ _ h₂ hne ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
    exact Set.disjoint_singleton.mpr fun heq ↦ hne (by rw [heq])
  let A : ℕ → Finset (Set X) := fun h ↦ if h < h₀ then {T} else B
  have hA : IsAdmissiblePartitionSeq T A :=
    ⟨fun h ↦ by
      dsimp only [A]; split_ifs with hh
      · simpa using one_le_admissibleCard h
      · exact Finset.card_image_le.trans (hle.trans (admissibleCard_mono (Nat.le_of_not_lt hh))),
     fun h ↦ by dsimp only [A]; split_ifs; exacts [by simp, hBsub],
     fun h ↦ by dsimp only [A]; split_ifs; exacts [by simp, hBu],
     fun h ↦ by dsimp only [A]; split_ifs; exacts [by simp, hBdisj],
     fun h S hS ↦ by
      by_cases hh : h + 1 < h₀
      · simp only [A, hh, Nat.lt_of_succ_lt hh, ↓reduceIte, Finset.mem_singleton] at hS ⊢
        exact ⟨T, rfl, hS.le⟩
      · by_cases hh' : h < h₀ <;> simp only [A, hh, hh', ↓reduceIte] at hS ⊢
        · exact ⟨T, Finset.mem_singleton_self _, hBsub S hS⟩
        · exact ⟨S, hS, subset_rfl⟩⟩
  exact ⟨A, hA, fun h hh x hx ↦ hA.cellOf_eq_of_mem (by
    simp only [A, B, Nat.not_lt.mpr hh, ↓reduceIte, Finset.mem_image]
    exact ⟨x, hT.mem_toFinset.mpr hx, rfl⟩) (mem_singleton x)⟩

/-- Every finite set `T` admits an admissible partition sequence splitting into singletons for
all scales `h ≥ h₀`. -/
theorem exists_isAdmissiblePartitionSeq_singleton_tail {T : Set X} (hT : T.Finite) :
    ∃ (h₀ : ℕ) (A : ℕ → Finset (Set X)), IsAdmissiblePartitionSeq T A ∧
      ∀ h ≥ h₀, ∀ x ∈ T, cellOf A h x = {x} :=
  let ⟨A, hA, htail⟩ := exists_isAdmissiblePartitionSeq_singleton_tail_of_le hT
    (le_admissibleCard hT.toFinset.card)
  ⟨hT.toFinset.card, A, hA, htail⟩
end AdmissiblePartitions

/-! ### 3. Talagrand's $\gamma_2$ Functional -/

section Gamma2
variable {X Y : Type*} {d d₁ d₂ : X → X → ℝ}

private lemma two_rpow_half_pos (h : ℕ) : (0 : ℝ) < (2 : ℝ) ^ ((h : ℝ) / 2) :=
  Real.rpow_pos_of_pos zero_lt_two _

private lemma two_rpow_half_succ (h : ℕ) :
    (2 : ℝ) ^ (((h + 1 : ℕ) : ℝ) / 2) = Real.sqrt 2 * (2 : ℝ) ^ ((h : ℝ) / 2) := by
  rw [Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add zero_lt_two,
    ← Real.sqrt_eq_rpow, mul_comm]

/-- Chaining cost of `x` with respect to partition sequence `A`:
`∑' h : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * quasiEDiam d (cellOf A h x)`. -/
noncomputable def ennrealCellCost (d : X → X → ℝ) (A : ℕ → Finset (Set X)) (x : X) : ℝ≥0∞ :=
  ∑' h : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * quasiEDiam d (cellOf A h x)

lemma ennrealCellCost_def (d : X → X → ℝ) (A : ℕ → Finset (Set X)) (x : X) :
    ennrealCellCost d A x =
      ∑' h : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * quasiEDiam d (cellOf A h x) := rfl

/-- Extended-real-valued Talagrand generic chaining functional $\gamma_2(T, d)$. -/
noncomputable def ennrealGamma2 (T : Set X) (d : X → X → ℝ) : ℝ≥0∞ :=
  ⨅ (A : ℕ → Finset (Set X)) (_ : IsAdmissiblePartitionSeq T A), ⨆ x ∈ T, ennrealCellCost d A x

lemma ennrealGamma2_def (T : Set X) (d : X → X → ℝ) :
    ennrealGamma2 T d =
      ⨅ (A : ℕ → Finset (Set X)) (_ : IsAdmissiblePartitionSeq T A),
        ⨆ x ∈ T, ennrealCellCost d A x := rfl

/-- Real-valued Talagrand generic chaining functional `(ennrealGamma2 T d).toReal`
(`0` when `ennrealGamma2 T d = ⊤`). -/
noncomputable def gamma2 (T : Set X) (d : X → X → ℝ) : ℝ := (ennrealGamma2 T d).toReal

lemma gamma2_def (T : Set X) (d : X → X → ℝ) : gamma2 T d = (ennrealGamma2 T d).toReal := rfl

theorem gamma2_nonneg (T : Set X) (d : X → X → ℝ) : 0 ≤ gamma2 T d := ENNReal.toReal_nonneg

theorem ennrealGamma2_le_of_isAdmissiblePartitionSeq {T : Set X} {A : ℕ → Finset (Set X)}
    (hA : IsAdmissiblePartitionSeq T A) :
    ennrealGamma2 T d ≤ ⨆ x ∈ T, ennrealCellCost d A x := iInf₂_le A hA

theorem ennrealGamma2_le_of_forall {T : Set X} {A : ℕ → Finset (Set X)}
    (hA : IsAdmissiblePartitionSeq T A) {c : ℝ≥0∞}
    (hc : ∀ x ∈ T, ennrealCellCost d A x ≤ c) : ennrealGamma2 T d ≤ c :=
  (ennrealGamma2_le_of_isAdmissiblePartitionSeq hA).trans (iSup₂_le hc)

@[simp, grind =] theorem ennrealGamma2_empty (d : X → X → ℝ) : ennrealGamma2 (∅ : Set X) d = 0 :=
  le_antisymm (ennrealGamma2_le_of_forall isAdmissiblePartitionSeq_empty fun _ hx ↦ hx.elim) bot_le

@[simp, grind =] theorem gamma2_empty (d : X → X → ℝ) : gamma2 (∅ : Set X) d = 0 := by
  simp [gamma2_def]

theorem ennrealGamma2_singleton {x : X} (hx : d x x ≤ 0) : ennrealGamma2 {x} d = 0 :=
  le_antisymm (ennrealGamma2_le_of_forall (isAdmissiblePartitionSeq_const {x}) fun y hy ↦ by
    rw [mem_singleton_iff.mp hy, ennrealCellCost_def]
    have hc : ∀ h, cellOf (fun _ ↦ {{x}}) h x = {x} := fun _ ↦
      (isAdmissiblePartitionSeq_const {x}).cellOf_eq_of_mem (Finset.mem_singleton_self _)
        (mem_singleton x)
    simp [hc, quasiEDiam_singleton hx]) bot_le

theorem gamma2_singleton {x : X} (hx : d x x ≤ 0) : gamma2 {x} d = 0 := by
  simp [gamma2_def, ennrealGamma2_singleton hx]

theorem IsPseudoQuasiMetric.ennrealGamma2_singleton {K : ℝ} (h : IsPseudoQuasiMetric d K)
    (x : X) : ennrealGamma2 {x} d = 0 := ProbabilityTheory.ennrealGamma2_singleton (h.self x).le

theorem IsPseudoQuasiMetric.gamma2_singleton {K : ℝ} (h : IsPseudoQuasiMetric d K) (x : X) :
    gamma2 {x} d = 0 := ProbabilityTheory.gamma2_singleton (h.self x).le

/-- The `h = 0` term of any admissible partition sequence gives
`quasiEDiam d T ≤ ennrealGamma2 T d`. -/
theorem quasiEDiam_le_ennrealGamma2 (T : Set X) (d : X → X → ℝ) :
    quasiEDiam d T ≤ ennrealGamma2 T d :=
  le_iInf₂ fun A hA ↦ by
    rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · refine le_trans ?_ (le_iSup₂_of_le x₀ hx₀ le_rfl)
      simpa [ennrealCellCost_def, hA.cellOf_zero hx₀] using le_tsum (fun h : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * quasiEDiam d (cellOf A h x₀)) 0

/-- Real-valued diameter lower bound `quasiDiam d T ≤ gamma2 T d`, guarded by finiteness. -/
theorem quasiDiam_le_gamma2 {T : Set X} (hfin : ennrealGamma2 T d ≠ ⊤) :
    quasiDiam d T ≤ gamma2 T d := ENNReal.toReal_mono hfin (quasiEDiam_le_ennrealGamma2 T d)

/-- Subset monotonicity of `ennrealGamma2`. -/
theorem ennrealGamma2_mono {S T : Set X} (hST : S ⊆ T) (d : X → X → ℝ) :
    ennrealGamma2 S d ≤ ennrealGamma2 T d :=
  le_iInf₂ fun _ hA ↦
    let ⟨_, hB, hsub⟩ := hA.exists_restrict hST
    (ennrealGamma2_le_of_isAdmissiblePartitionSeq hB).trans <| iSup₂_le fun x hx ↦
      (tsum_le_tsum fun h ↦ mul_le_mul_right (quasiEDiam_mono (hsub h x hx)) _).trans
        (le_iSup₂_of_le x (hST hx) le_rfl)

/-- Subset monotonicity of `gamma2`, guarded by finiteness on the ambient set. -/
theorem gamma2_mono {S T : Set X} (hST : S ⊆ T) (hfin : ennrealGamma2 T d ≠ ⊤) :
    gamma2 S d ≤ gamma2 T d := ENNReal.toReal_mono hfin (ennrealGamma2_mono hST d)

/-- Pointwise distance monotonicity of `ennrealGamma2` on `T`. -/
theorem ennrealGamma2_mono_dist {T : Set X} (h : ∀ x ∈ T, ∀ y ∈ T, d₁ x y ≤ d₂ x y) :
    ennrealGamma2 T d₁ ≤ ennrealGamma2 T d₂ :=
  le_iInf₂ fun _ hA ↦ (ennrealGamma2_le_of_isAdmissiblePartitionSeq hA).trans <|
    iSup₂_le fun x hx ↦ (tsum_le_tsum fun k ↦ mul_le_mul_right (quasiEDiam_mono_dist fun u hu v hv ↦
      h u (hA.cellOf_subset k x hu) v (hA.cellOf_subset k x hv)) _).trans
        (le_iSup₂_of_le x hx le_rfl)

/-- Lipschitz contraction inequality for `ennrealGamma2` under an arbitrary map `f : X → Y`. -/
theorem ennrealGamma2_le_of_lipschitz {d' : Y → Y → ℝ} {T : Set X} {f : X → Y} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x ∈ T, ∀ y ∈ T, d' (f x) (f y) ≤ L * d x y) :
    ennrealGamma2 (f '' T) d' ≤ ENNReal.ofReal L * ennrealGamma2 T d := by
  rcases T.eq_empty_or_nonempty with rfl | hTne; · simp
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · simp only [ENNReal.ofReal_zero, zero_mul]
    refine ennrealGamma2_le_of_forall (isAdmissiblePartitionSeq_const (f '' T)) fun y _ ↦ ?_
    have hzero : ∀ h, quasiEDiam d' (cellOf (fun _ ↦ {f '' T}) h y) = 0 := fun h ↦
      le_antisymm (quasiEDiam_le_iff.mpr fun u hu v hv ↦ by
        obtain ⟨x₁, hx₁, rfl⟩ := (isAdmissiblePartitionSeq_const (f '' T)).cellOf_subset h y hu
        obtain ⟨x₂, hx₂, rfl⟩ := (isAdmissiblePartitionSeq_const (f '' T)).cellOf_subset h y hv
        exact (ENNReal.ofReal_eq_zero.mpr (by linarith [hlip x₁ hx₁ x₂ hx₂])).le) bot_le
    simp [ennrealCellCost_def, hzero]
  · conv_rhs => rw [ennrealGamma2_def, ENNReal.mul_iInf fun ht ↦ (ENNReal.ofReal_ne_top ht).elim]
    refine le_iInf fun A ↦ ?_
    by_cases hA : IsAdmissiblePartitionSeq T A
    · simp only [hA, iInf_pos]
      obtain ⟨B, g, hB, hg, hcell⟩ := hA.exists_image_of_nonempty hTne f
      refine (ennrealGamma2_le_of_isAdmissiblePartitionSeq hB).trans <| iSup₂_le fun y hy ↦ ?_
      refine le_trans ?_ (mul_le_mul_right (le_iSup₂_of_le (g y) (hg y hy).1 le_rfl) _)
      rw [ennrealCellCost_def, ennrealCellCost_def, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun h ↦ by
        rw [mul_left_comm]
        refine mul_le_mul_right (quasiEDiam_le_iff.mpr fun u hu v hv ↦ ?_) _
        have hu' := hB.cellOf_subset h y hu; have hv' := hB.cellOf_subset h y hv
        rw [← (hg u hu').2, ← (hg v hv').2]
        exact (ENNReal.ofReal_le_ofReal (hlip _ (hg u hu').1 _ (hg v hv').1)).trans <|
          (ENNReal.ofReal_mul hL).trans_le (mul_le_mul_right
            (ofReal_le_quasiEDiam (hcell h y hy u hu) (hcell h y hy v hv)) _)
    · simp only [hA, iInf_false, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hLpos).ne']; exact le_top

/-- Positive homogeneity of `ennrealGamma2` under nonnegative scalar multiplication `c * d`. -/
theorem ennrealGamma2_const_mul (T : Set X) (d : X → X → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ennrealGamma2 T (fun x y ↦ c * d x y) = ENNReal.ofReal c * ennrealGamma2 T d := by
  refine le_antisymm (by
    simpa only [image_id] using ennrealGamma2_le_of_lipschitz (f := id) hc fun _ _ _ _ ↦ le_rfl) ?_
  rcases eq_or_lt_of_le hc with rfl | hcpos; · simp
  have hge : ennrealGamma2 T d ≤ ENNReal.ofReal c⁻¹ * ennrealGamma2 T (fun x y ↦ c * d x y) := by
    simpa only [image_id] using ennrealGamma2_le_of_lipschitz (f := id) (inv_nonneg.mpr hc)
      (d := fun x y ↦ c * d x y) (d' := d) fun _ _ _ _ ↦ by simp [inv_mul_cancel_left₀ hcpos.ne']
  exact (mul_le_mul_right hge _).trans_eq <| by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc, mul_inv_cancel₀ hcpos.ne', ENNReal.ofReal_one,
      one_mul]

/-- Positive homogeneity of `gamma2` under nonnegative scalar multiplication `c * d`. -/
theorem gamma2_const_mul (T : Set X) (d : X → X → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    gamma2 T (fun x y ↦ c * d x y) = c * gamma2 T d := by
  rw [gamma2_def, gamma2_def, ennrealGamma2_const_mul T d hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc]

/-- Real-valued Lipschitz contraction inequality for `gamma2`, guarded by finiteness. -/
theorem gamma2_le_of_lipschitz {d' : Y → Y → ℝ} {T : Set X} {f : X → Y} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x ∈ T, ∀ y ∈ T, d' (f x) (f y) ≤ L * d x y)
    (hfin : ennrealGamma2 T d ≠ ⊤) : gamma2 (f '' T) d' ≤ L * gamma2 T d := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (ennrealGamma2_le_of_lipschitz hL hlip)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL] at h

/-- Every finite set `T` on which `d x x ≤ 0` has finite `ennrealGamma2 T d < ⊤`. -/
theorem ennrealGamma2_lt_top_of_finite {T : Set X} (hT : T.Finite)
    (hdiag : ∀ x ∈ T, d x x ≤ 0) : ennrealGamma2 T d < ⊤ := by
  obtain ⟨h₀, A, hA, htail⟩ := exists_isAdmissiblePartitionSeq_singleton_tail hT
  refine lt_of_le_of_lt (b := (∑ h ∈ Finset.range h₀,
      ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2))) * quasiEDiam d T)
    (ennrealGamma2_le_of_forall hA fun x hx ↦ ?_) <| ENNReal.mul_lt_top
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top) (quasiEDiam_lt_top_of_finite hT)
  rw [ennrealCellCost_def, tsum_eq_sum (s := Finset.range h₀)]
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun h _ ↦ mul_le_mul_right (quasiEDiam_mono (hA.cellOf_subset h x)) _
  · exact fun h hh ↦ by
      rw [htail h (not_lt.mp (Finset.mem_range.not.mp hh)) x hx,
        quasiEDiam_singleton (hdiag x hx), mul_zero]

/-- On a pseudo-`K`-quasimetric space, every finite set has finite `ennrealGamma2 T d < ⊤`. -/
theorem IsPseudoQuasiMetric.ennrealGamma2_lt_top_of_finite {K : ℝ}
    (h : IsPseudoQuasiMetric d K) {T : Set X} (hT : T.Finite) : ennrealGamma2 T d < ⊤ :=
  ProbabilityTheory.ennrealGamma2_lt_top_of_finite hT fun x _ ↦ (h.self x).le
end Gamma2

/-! ### 4. Covering / Entropy Numbers, Voronoi Refinement, and Dudley's Bounds -/

section EntropyAndDudley
variable {X Y : Type*} {d : X → X → ℝ} {K : ℝ}

/-- Internal covering predicate: `T` admits a cover by at most `n` closed `d`-balls of radius `r`
with centers inside `T`. -/
def HasQuasiCover (T : Set X) (d : X → X → ℝ) (n : ℕ) (r : ℝ) : Prop :=
  ∃ F : Finset X, F.card ≤ n ∧ (F : Set X) ⊆ T ∧ ∀ x ∈ T, ∃ y ∈ F, d x y ≤ r

lemma hasQuasiCover_def (T : Set X) (d : X → X → ℝ) (n : ℕ) (r : ℝ) :
    HasQuasiCover T d n r =
      (∃ F : Finset X, F.card ≤ n ∧ (F : Set X) ⊆ T ∧ ∀ x ∈ T, ∃ y ∈ F, d x y ≤ r) := rfl

@[simp, grind =] theorem hasQuasiCover_iff {T : Set X} {n : ℕ} {r : ℝ} :
    HasQuasiCover T d n r ↔
      ∃ F : Finset X, F.card ≤ n ∧ (F : Set X) ⊆ T ∧ ∀ x ∈ T, ∃ y ∈ F, d x y ≤ r := Iff.rfl

/-- External covering predicate: `T` admits a cover by at most `n` closed `d`-balls of radius `r`
with centers in the ambient space `X`. -/
def HasExternalQuasiCover (T : Set X) (d : X → X → ℝ) (n : ℕ) (r : ℝ) : Prop :=
  ∃ F : Finset X, F.card ≤ n ∧ ∀ x ∈ T, ∃ y ∈ F, d x y ≤ r

lemma hasExternalQuasiCover_def (T : Set X) (d : X → X → ℝ) (n : ℕ) (r : ℝ) :
    HasExternalQuasiCover T d n r =
      (∃ F : Finset X, F.card ≤ n ∧ ∀ x ∈ T, ∃ y ∈ F, d x y ≤ r) := rfl

@[simp, grind =] theorem hasExternalQuasiCover_iff {T : Set X} {n : ℕ} {r : ℝ} :
    HasExternalQuasiCover T d n r ↔
      ∃ F : Finset X, F.card ≤ n ∧ ∀ x ∈ T, ∃ y ∈ F, d x y ≤ r := Iff.rfl

theorem HasQuasiCover.toExternal {T : Set X} {n : ℕ} {r : ℝ} (h : HasQuasiCover T d n r) :
    HasExternalQuasiCover T d n r := let ⟨F, hc, _, hcov⟩ := h; ⟨F, hc, hcov⟩

theorem HasQuasiCover.mono_card {T : Set X} {m n : ℕ} {r : ℝ} (h : HasQuasiCover T d m r)
    (hmn : m ≤ n) : HasQuasiCover T d n r :=
  let ⟨F, hc, hs, hcov⟩ := h; ⟨F, hc.trans hmn, hs, hcov⟩

theorem HasQuasiCover.mono_radius {T : Set X} {n : ℕ} {r₁ r₂ : ℝ} (h : HasQuasiCover T d n r₁)
    (hr : r₁ ≤ r₂) : HasQuasiCover T d n r₂ :=
  let ⟨F, hc, hs, hcov⟩ := h
  ⟨F, hc, hs, fun x hx ↦ let ⟨y, hy, hxy⟩ := hcov x hx; ⟨y, hy, hxy.trans hr⟩⟩

theorem HasExternalQuasiCover.mono_card {T : Set X} {m n : ℕ} {r : ℝ}
    (h : HasExternalQuasiCover T d m r) (hmn : m ≤ n) : HasExternalQuasiCover T d n r :=
  let ⟨F, hc, hcov⟩ := h; ⟨F, hc.trans hmn, hcov⟩

theorem HasExternalQuasiCover.mono_radius {T : Set X} {n : ℕ} {r₁ r₂ : ℝ}
    (h : HasExternalQuasiCover T d n r₁) (hr : r₁ ≤ r₂) : HasExternalQuasiCover T d n r₂ :=
  let ⟨F, hc, hcov⟩ := h
  ⟨F, hc, fun x hx ↦ let ⟨y, hy, hxy⟩ := hcov x hx; ⟨y, hy, hxy.trans hr⟩⟩

/-- Converting an external cover of radius `r` into an internal cover of radius `2 * K * r` in a
pseudo-`K`-quasimetric space. -/
theorem HasExternalQuasiCover.toInternal (hd : IsPseudoQuasiMetric d K) {T : Set X} {n : ℕ}
    {r : ℝ} (h : HasExternalQuasiCover T d n r) : HasQuasiCover T d n (2 * K * r) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · exact ⟨∅, Nat.zero_le _, by simp, fun _ hx ↦ hx.elim⟩
  obtain ⟨F, hcard, hcov⟩ := h
  have hex : ∀ c : X, ∃ z : X, (∃ w ∈ T, d w c ≤ r) → z ∈ T ∧ d z c ≤ r := fun c ↦
    if hc : ∃ w ∈ T, d w c ≤ r then let ⟨w, hwT, hwc⟩ := hc; ⟨w, fun _ ↦ ⟨hwT, hwc⟩⟩
    else ⟨x₀, fun h' ↦ (hc h').elim⟩
  choose rep hrep using hex
  refine ⟨(F.filter fun c ↦ ∃ z ∈ T, d z c ≤ r).image rep,
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hcard, fun _ hy ↦ by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact (hrep c (Finset.mem_filter.mp hc).2).1, fun x hx ↦ ?_⟩
  obtain ⟨c, hcF, hxc⟩ := hcov x hx
  refine ⟨rep c, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hcF, x, hx, hxc⟩), ?_⟩
  have htri := hd.triangle x c (rep c); rw [hd.symm c (rep c)] at htri
  nlinarith [(hrep c ⟨x, hx, hxc⟩).2, hd.nonneg_const]

/-- Extended internal `n`-th entropy number `e_n(T, d)`. -/
noncomputable def ennrealEntropyNumber (T : Set X) (d : X → X → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : 0 ≤ r) (_ : HasQuasiCover T d n r), ENNReal.ofReal r

lemma ennrealEntropyNumber_def (T : Set X) (d : X → X → ℝ) (n : ℕ) :
    ennrealEntropyNumber T d n =
      ⨅ (r : ℝ) (_ : 0 ≤ r) (_ : HasQuasiCover T d n r), ENNReal.ofReal r := rfl

/-- Real-valued internal `n`-th entropy number `(ennrealEntropyNumber T d n).toReal`
(`0` when `ennrealEntropyNumber T d n = ⊤`). -/
noncomputable def entropyNumber (T : Set X) (d : X → X → ℝ) (n : ℕ) : ℝ :=
  (ennrealEntropyNumber T d n).toReal

lemma entropyNumber_def (T : Set X) (d : X → X → ℝ) (n : ℕ) :
    entropyNumber T d n = (ennrealEntropyNumber T d n).toReal := rfl

theorem entropyNumber_nonneg (T : Set X) (d : X → X → ℝ) (n : ℕ) : 0 ≤ entropyNumber T d n :=
  ENNReal.toReal_nonneg

@[simp, grind =] theorem ennrealEntropyNumber_empty (d : X → X → ℝ) (n : ℕ) :
    ennrealEntropyNumber (∅ : Set X) d n = 0 :=
  le_antisymm (iInf_le_of_le 0 <| iInf_le_of_le le_rfl <|
    iInf_le_of_le ⟨∅, Nat.zero_le _, by simp, fun _ hx ↦ hx.elim⟩ ENNReal.ofReal_zero.le) bot_le

@[simp, grind =] theorem entropyNumber_empty (d : X → X → ℝ) (n : ℕ) :
    entropyNumber (∅ : Set X) d n = 0 := by simp [entropyNumber_def]

theorem ennrealEntropyNumber_le_of_hasQuasiCover {T : Set X} {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h : HasQuasiCover T d n r) : ennrealEntropyNumber T d n ≤ ENNReal.ofReal r :=
  iInf_le_of_le r (iInf_le_of_le hr (iInf_le_of_le h le_rfl))

theorem ennrealEntropyNumber_anti (T : Set X) (d : X → X → ℝ) :
    Antitone (ennrealEntropyNumber T d) := fun _ _ hmn ↦
  le_iInf fun _ ↦ le_iInf fun hr ↦ le_iInf fun hcov ↦
    ennrealEntropyNumber_le_of_hasQuasiCover hr (hcov.mono_card hmn)

private lemma le_mul_ennrealEntropyNumber {c : ℝ} (hc : 0 < c) {T : Set X} {n : ℕ} {a : ℝ≥0∞}
    (h : ∀ r : ℝ, 0 ≤ r → HasQuasiCover T d n r → a ≤ ENNReal.ofReal (c * r)) :
    a ≤ ENNReal.ofReal c * ennrealEntropyNumber T d n := by
  rw [ennrealEntropyNumber_def, ENNReal.mul_iInf fun ht ↦ (ENNReal.ofReal_ne_top ht).elim]
  refine le_iInf fun r ↦ ?_
  by_cases hr : 0 ≤ r
  · by_cases hcov : HasQuasiCover T d n r
    · simp only [hr, hcov, iInf_pos]; exact (h r hr hcov).trans_eq (ENNReal.ofReal_mul hc.le)
    · simp only [hr, hcov, iInf_pos, iInf_false, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
      exact le_top
  · simp [hr, (ENNReal.ofReal_pos.mpr hc).ne']

theorem ennrealEntropyNumber_one_le_quasiEDiam (T : Set X) (d : X → X → ℝ) :
    ennrealEntropyNumber T d 1 ≤ quasiEDiam d T := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  · by_cases htop : quasiEDiam d T = ⊤
    · simp [htop]
    · exact (ennrealEntropyNumber_le_of_hasQuasiCover ENNReal.toReal_nonneg
        ⟨{y₀}, le_rfl, by simpa using hy₀, fun x hx ↦ ⟨y₀, Finset.mem_singleton_self _,
          (ENNReal.ofReal_le_iff_le_toReal htop).mp (ofReal_le_quasiEDiam hx hy₀)⟩⟩).trans_eq
        (ENNReal.ofReal_toReal htop)

/-- In a pseudo-`K`-quasimetric space, `quasiEDiam d T ≤ 2 * K * e_1(T, d)`. -/
theorem IsPseudoQuasiMetric.quasiEDiam_le_two_mul_entropyNumber_one
    (hd : IsPseudoQuasiMetric d K) (T : Set X) :
    quasiEDiam d T ≤ ENNReal.ofReal (2 * K) * ennrealEntropyNumber T d 1 :=
  le_mul_ennrealEntropyNumber (by linarith [hd.one_le]) fun r _ ⟨F, hcard, _, hF⟩ ↦ by
    rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · obtain ⟨c, hcF, _⟩ := hF x₀ hx₀
      obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr ⟨c, hcF⟩))
      rw [hc₀, Finset.mem_singleton] at hcF; subst hcF
      refine (quasiEDiam_mono fun x hx ↦ ?_).trans (hd.quasiEDiam_closedBall_le c r)
      obtain ⟨y, hy, hxy⟩ := hF x hx; rw [hc₀, Finset.mem_singleton] at hy; subst hy
      rwa [mem_quasiClosedBall, hd.symm]

/-- Extracting an actual internal cover at any radius strictly larger than `e_n(T, d)`. -/
theorem hasQuasiCover_of_ennrealEntropyNumber_lt {T : Set X} {n : ℕ} {R : ℝ}
    (hlt : ennrealEntropyNumber T d n < ENNReal.ofReal R) : HasQuasiCover T d n R := by
  by_contra hncov
  exact not_lt_of_ge (le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ENNReal.ofReal_le_ofReal <|
    by_contra fun hgt ↦ hncov (hcov.mono_radius (le_of_not_ge hgt))) hlt

/-- Subset comparison of internal entropy numbers in a pseudo-`K`-quasimetric space (factor `2 K`).
-/
theorem IsPseudoQuasiMetric.ennrealEntropyNumber_mono_subset (hd : IsPseudoQuasiMetric d K)
    {S T : Set X} (hST : S ⊆ T) (n : ℕ) :
    ennrealEntropyNumber S d n ≤ ENNReal.ofReal (2 * K) * ennrealEntropyNumber T d n :=
  le_mul_ennrealEntropyNumber (by linarith [hd.one_le]) fun r hr ⟨F, hc, _, hF⟩ ↦
    ennrealEntropyNumber_le_of_hasQuasiCover (mul_nonneg (by linarith [hd.one_le]) hr)
      (HasExternalQuasiCover.toInternal hd ⟨F, hc, fun x hx ↦ hF x (hST hx)⟩)

/-- Lipschitz bound for `ennrealEntropyNumber` (`0 < L` avoids the `0 * ⊤` degeneracy at `n = 0`).
-/
theorem ennrealEntropyNumber_image_le {d' : Y → Y → ℝ} {T : Set X} {f : X → Y} {L : ℝ}
    (hL : 0 < L) (hlip : ∀ x ∈ T, ∀ y ∈ T, d' (f x) (f y) ≤ L * d x y) (n : ℕ) :
    ennrealEntropyNumber (f '' T) d' n ≤ ENNReal.ofReal L * ennrealEntropyNumber T d n := by
  classical
  exact le_mul_ennrealEntropyNumber hL fun r hr ⟨F, hcard, hsub, hF⟩ ↦
    ennrealEntropyNumber_le_of_hasQuasiCover (mul_nonneg hL.le hr)
      ⟨F.image f, Finset.card_image_le.trans hcard, fun _ hy ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          exact mem_image_of_mem f (hsub hx),
        by rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, hxy⟩ := hF x hx
           exact ⟨f y, Finset.mem_image_of_mem f hy,
             (hlip x hx y (hsub hy)).trans (mul_le_mul_of_nonneg_left hxy hL.le)⟩⟩

/-- Scaling law for `ennrealEntropyNumber` under strictly positive scalar multiples `c * d`. -/
theorem ennrealEntropyNumber_const_mul (T : Set X) (d : X → X → ℝ) (n : ℕ) {c : ℝ}
    (hc : 0 < c) :
    ennrealEntropyNumber T (fun x y ↦ c * d x y) n =
      ENNReal.ofReal c * ennrealEntropyNumber T d n := by
  have h1 := ennrealEntropyNumber_image_le (T := T) (f := id) (d := d)
    (d' := fun x y ↦ c * d x y) hc (fun _ _ _ _ ↦ le_rfl) n
  have h2 := ennrealEntropyNumber_image_le (T := T) (f := id) (d := fun x y ↦ c * d x y)
    (d' := d) (inv_pos.mpr hc) (fun _ _ _ _ ↦ by simp [inv_mul_cancel_left₀ hc.ne']) n
  rw [image_id] at h1 h2
  refine le_antisymm h1 ((mul_le_mul_right h2 _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

private noncomputable def refineSeq {X : Type*} (T : Set X) (V : ℕ → Finset (Set X)) :
    ℕ → Finset (Set X)
  | 0 => {T}
  | k + 1 => by classical exact (refineSeq T V k ×ˢ V k).image (fun p ↦ p.1 ∩ p.2)

/-- Canonical Voronoi-refinement partition construction: given external covers of `T` of sizes
`≤ 2 ^ (2 ^ k)` and radii `r k`, builds an admissible nested partition sequence `A` of `T` whose
level-`k + 1` cells have extended diameter at most `ENNReal.ofReal (2 * K * r k)`. -/
theorem IsPseudoQuasiMetric.exists_isAdmissiblePartitionSeq_of_externalCovers
    (hd : IsPseudoQuasiMetric d K) {T : Set X} {r : ℕ → ℝ}
    (hcov : ∀ k : ℕ, HasExternalQuasiCover T d (2 ^ (2 ^ k)) (r k)) :
    ∃ A : ℕ → Finset (Set X), IsAdmissiblePartitionSeq T A ∧
      ∀ k : ℕ, ∀ x ∈ T, quasiEDiam d (cellOf A (k + 1) x) ≤ ENNReal.ofReal (2 * K * r k) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · exact ⟨fun _ ↦ ∅, isAdmissiblePartitionSeq_empty, fun _ _ hx ↦ hx.elim⟩
  choose F hFcard hFcov using hcov
  choose φ hφ using (fun k x ↦ if hx : x ∈ T then
    let ⟨c, hc, hxc⟩ := hFcov k x hx; ⟨c, fun _ ↦ ⟨hc, hxc⟩⟩ else ⟨x₀, fun h ↦ (hx h).elim⟩ :
    ∀ k x, ∃ c : X, x ∈ T → c ∈ F k ∧ d x c ≤ r k)
  let V : ℕ → Finset (Set X) := fun k ↦ (F k).image (fun c ↦ {x ∈ T | φ k x = c})
  have hVdisj : ∀ k, (V k : Set (Set X)).PairwiseDisjoint id := fun k _ hQ₁ _ hQ₂ hne ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hQ₁; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hQ₂
    exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (by rw [hx₁.2.symm.trans hx₂.2])
  let A : ℕ → Finset (Set X) := refineSeq T V
  have hAstep : ∀ k, A (k + 1) = (A k ×ˢ V k).image (fun p ↦ p.1 ∩ p.2) := fun k ↦ by
    change refineSeq T V (k + 1) = _; unfold refineSeq; congr 1
  have hinv : ∀ h, (A h).card ≤ 2 ^ (2 ^ h - 1) ∧ (∀ S ∈ A h, S ⊆ T) ∧
      (⋃ S ∈ A h, S) = T ∧ (A h : Set (Set X)).PairwiseDisjoint id := fun h ↦ by
    induction h with
    | zero =>
      exact ⟨by simp [A, refineSeq], fun _ hS ↦ (Finset.mem_singleton.mp hS).le,
        by simp [A, refineSeq], by simp [A, refineSeq]⟩
    | succ k ih =>
      obtain ⟨hcard, hsub, hunion, hdisj⟩ := ih; rw [hAstep k]
      have hsub' : ∀ S ∈ (A k ×ˢ V k).image (fun p ↦ p.1 ∩ p.2), S ⊆ T := fun _ hS ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hS
        exact inter_subset_left.trans (hsub p.1 (Finset.mem_product.mp hp).1)
      refine ⟨(Finset.card_image_le.trans (by rw [Finset.card_product])).trans <|
          (Nat.mul_le_mul hcard (Finset.card_image_le.trans (hFcard k))).trans_eq <| by
            rw [← pow_add]; congr 1; have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega,
        hsub', ?_, ?_⟩
      · ext x; simp only [mem_iUnion, exists_prop]
        refine ⟨fun ⟨S, hS, hxS⟩ ↦ hsub' S hS hxS, fun hx ↦ ?_⟩
        obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.mp (hunion.symm ▸ hx)
        exact ⟨P ∩ _, Finset.mem_image.mpr ⟨(P, _), Finset.mem_product.mpr
          ⟨hP, Finset.mem_image_of_mem _ (hφ k x hx).1⟩, rfl⟩, hxP, hx, rfl⟩
      · intro _ hS₁ _ hS₂ hne
        obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hS₁
        obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hS₂
        obtain ⟨hP₁, hQ₁⟩ := Finset.mem_product.mp hp₁
        obtain ⟨hP₂, hQ₂⟩ := Finset.mem_product.mp hp₂
        by_cases hPeq : p₁.1 = p₂.1
        · exact (hVdisj k hQ₁ hQ₂ fun hQeq ↦ hne (by rw [hPeq, hQeq])).mono
            inter_subset_right inter_subset_right
        · exact (hdisj hP₁ hP₂ hPeq).mono inter_subset_left inter_subset_left
  have hA : IsAdmissiblePartitionSeq T A :=
    ⟨fun h ↦ (hinv h).1.trans (two_pow_two_pow_sub_one_le_admissibleCard h),
      fun h ↦ (hinv h).2.1, fun h ↦ (hinv h).2.2.1, fun h ↦ (hinv h).2.2.2, fun h _ hS ↦ by
        rw [hAstep h] at hS; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hS
        exact ⟨p.1, (Finset.mem_product.mp hp).1, inter_subset_left⟩⟩
  refine ⟨A, hA, fun k x hx ↦ ?_⟩
  have hmem := hA.cellOf_mem (k + 1) hx; rw [hAstep k] at hmem
  obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hmem
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp (Finset.mem_product.mp hp).2
  refine hp_eq ▸ (quasiEDiam_mono <| inter_subset_right.trans fun y hy ↦ ?_).trans
    (hd.quasiEDiam_closedBall_le c (r k))
  rw [← hc] at hy; have hxc := (hφ k y hy.1).2; rw [hy.2] at hxc
  rwa [mem_quasiClosedBall, hd.symm]

/-- Exact cover-sequence upper bound for `ennrealGamma2` from external covers of sizes
`2 ^ (2 ^ k)`. -/
theorem IsPseudoQuasiMetric.ennrealGamma2_le_of_externalCovers
    (hd : IsPseudoQuasiMetric d K) {T : Set X} {r : ℕ → ℝ}
    (hcov : ∀ k : ℕ, HasExternalQuasiCover T d (2 ^ (2 ^ k)) (r k)) :
    ennrealGamma2 T d ≤
      quasiEDiam d T + ENNReal.ofReal (2 * Real.sqrt 2 * K) *
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) * ENNReal.ofReal (r k) := by
  obtain ⟨A, hA, hdiam⟩ := hd.exists_isAdmissiblePartitionSeq_of_externalCovers hcov
  refine ennrealGamma2_le_of_forall hA fun x hx ↦ ?_
  rw [ennrealCellCost_def, tsum_eq_zero_add' CompleteLattice.summable]
  simp only [Nat.cast_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    hA.cellOf_zero hx]
  refine add_le_add_right ?_ _; rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ (mul_le_mul_right (hdiam k x hx) _).trans_eq ?_
  rw [two_rpow_half_succ, ENNReal.ofReal_mul (Real.sqrt_nonneg 2),
    ENNReal.ofReal_mul (by linarith [hd.one_le]),
    show 2 * Real.sqrt 2 * K = Real.sqrt 2 * (2 * K) by ring,
    ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
  ring

private lemma tsum_two_rpow_half_mul_div_four_pow {ε : ℝ} (hε : 0 ≤ ε) :
    (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
      ENNReal.ofReal (ε / (2 * (4 : ℝ) ^ k))) ≤ ENNReal.ofReal ε := by
  have hterm : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
      ENNReal.ofReal (ε / (2 * (4 : ℝ) ^ k)) ≤ ENNReal.ofReal (ε / 2) * (2 : ℝ≥0∞)⁻¹ ^ k := by
    intro k
    have hpow : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast (2 : ℝ) k]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hreal : (2 : ℝ) ^ ((k : ℝ) / 2) * (ε / (2 * (4 : ℝ) ^ k)) ≤ (ε / 2) * (1 / 2 : ℝ) ^ k :=
      (mul_le_mul_of_nonneg_right hpow (div_nonneg hε (by positivity))).trans_eq <| by
        have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        rw [h4, one_div_pow]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ k).ne']
    rw [← ENNReal.ofReal_mul (two_rpow_half_pos k).le]
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_mul (div_nonneg hε zero_le_two), ENNReal.ofReal_pow (by norm_num),
      show ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ by
        rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
    ENNReal.sub_eq_of_eq_add (by simp) (by rw [← one_div, ENNReal.add_halves])
  exact (tsum_le_tsum hterm).trans_eq <| by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub, inv_inv,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (div_nonneg hε zero_le_two), div_mul_cancel₀ _ two_ne_zero]

private lemma ennrealGamma2_le_dyadic_add_of_eps (hd : IsPseudoQuasiMetric d K) (T : Set X)
    {C : ℝ} (hCeq : C = 2 * Real.sqrt 2 * K) (hCpos : 0 < C) {S : ℝ≥0∞}
    (hSeq : S = ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
      ennrealEntropyNumber T d (2 ^ (2 ^ k)))
    (het : ∀ k : ℕ, ennrealEntropyNumber T d (2 ^ (2 ^ k)) ≠ ⊤) {η : ℝ≥0} (hη : 0 < η) :
    ennrealGamma2 T d ≤ (quasiEDiam d T + ENNReal.ofReal C * S) + (η : ℝ≥0∞) := by
  have hεpos : 0 < (η : ℝ) / C := div_pos (by exact_mod_cast hη) hCpos
  let ε : ℝ := (η : ℝ) / C
  let δ : ℕ → ℝ := fun k ↦ ε / (2 * (4 : ℝ) ^ k)
  let r : ℕ → ℝ := fun k ↦ entropyNumber T d (2 ^ (2 ^ k)) + δ k
  have hcov : ∀ k : ℕ, HasExternalQuasiCover T d (2 ^ (2 ^ k)) (r k) := fun k ↦
    (hasQuasiCover_of_ennrealEntropyNumber_lt <| by
      have hδ : 0 < δ k := by positivity
      rw [← ENNReal.ofReal_toReal (het k)]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (add_pos_of_nonneg_of_pos (entropyNumber_nonneg _ _ _) hδ)).mpr
        (lt_add_of_pos_right _ hδ)).toExternal
  have hsum_le : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) * ENNReal.ofReal (r k)) ≤
      S + ENNReal.ofReal ε := by
    simp_rw [show ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) * ENNReal.ofReal (r k) =
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) * ennrealEntropyNumber T d (2 ^ (2 ^ k)) +
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) * ENNReal.ofReal (δ k) from fun k ↦ by
      rw [show r k = entropyNumber T d (2 ^ (2 ^ k)) + δ k from rfl,
        ENNReal.ofReal_add (entropyNumber_nonneg _ _ _) (by positivity),
        entropyNumber_def, ENNReal.ofReal_toReal (het k), mul_add]]
    rw [tsum_add, hSeq]; exact add_le_add_right (tsum_two_rpow_half_mul_div_four_pow hεpos.le) _
  have hbd := hd.ennrealGamma2_le_of_externalCovers hcov; rw [← hCeq] at hbd
  exact (hbd.trans (add_le_add_right (mul_le_mul_right hsum_le _) _)).trans_eq <| by
    rw [mul_add, ← ENNReal.ofReal_mul hCpos.le, mul_div_cancel₀ _ hCpos.ne',
      ENNReal.ofReal_coe_nnreal, add_assoc]

/-- **Diameter-augmented Dudley entropy bound** (`2 ^ (2 ^ h)` scale):
`ennrealGamma2 T d ≤ quasiEDiam d T + 2√2 K * ∑' h, 2^(h/2) * e_{2^(2^h)}(T, d)`. -/
theorem IsPseudoQuasiMetric.ennrealGamma2_le_quasiEDiam_add_dyadicEntropy
    (hd : IsPseudoQuasiMetric d K) (T : Set X) : ennrealGamma2 T d ≤ quasiEDiam d T +
      ENNReal.ofReal (2 * Real.sqrt 2 * K) * ∑' k : ℕ,
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) * ennrealEntropyNumber T d (2 ^ (2 ^ k)) := by
  set C : ℝ := 2 * Real.sqrt 2 * K with hCeq
  have hCpos : 0 < C := mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)) hd.pos_const
  set S : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
    ennrealEntropyNumber T d (2 ^ (2 ^ k)) with hSeq
  by_cases htop : quasiEDiam d T + ENNReal.ofReal C * S = ⊤; · exact htop ▸ le_top
  have hStop : S ≠ ⊤ := fun hS ↦ htop (by
    rw [hS, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCpos).ne']; exact add_top _)
  have het : ∀ k : ℕ, ennrealEntropyNumber T d (2 ^ (2 ^ k)) ≠ ⊤ := fun k hk ↦ hStop <|
    top_unique <| by
      have hle := le_tsum (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) / 2)) *
        ennrealEntropyNumber T d (2 ^ (2 ^ j))) k
      rw [← hSeq, hk, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (two_rpow_half_pos k)).ne'] at hle
      exact hle
  exact ENNReal.le_of_forall_pos_le_add fun _ hη _ ↦
    ennrealGamma2_le_dyadic_add_of_eps hd T hCeq hCpos hSeq het hη

private lemma two_mul_sqrt_two_le_three : 2 * Real.sqrt 2 ≤ 3 := by
  nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]

private lemma ennreal_le_add_mul {a d_val S : ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : a ≤ ENNReal.ofReal x * S) (h2 : d_val ≤ a + ENNReal.ofReal y * S) :
    d_val ≤ ENNReal.ofReal (x + y) * S :=
  h2.trans <| (add_le_add_left h1 _).trans_eq <| by rw [← add_mul, ← ENNReal.ofReal_add hx hy]

/-- Clean integer-constant version of the diameter-augmented Dudley bound (`2√2 ≤ 3`). -/
theorem IsPseudoQuasiMetric.ennrealGamma2_le_quasiEDiam_add_three_mul_dyadicEntropy
    (hd : IsPseudoQuasiMetric d K) (T : Set X) : ennrealGamma2 T d ≤ quasiEDiam d T +
      ENNReal.ofReal (3 * K) * ∑' k : ℕ,
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) * ennrealEntropyNumber T d (2 ^ (2 ^ k)) :=
  (hd.ennrealGamma2_le_quasiEDiam_add_dyadicEntropy T).trans <| add_le_add_right
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (by nlinarith [two_mul_sqrt_two_le_three, hd.nonneg_const])) _) _

/-- **Talagrand's Dudley entropy bound** (`admissibleCard` scale, exact constant `(2 + 2√2) * K`):
`ennrealGamma2 T d ≤ (2 + 2√2) * K * ∑' h, 2^(h/2) * e_{N_h}(T, d)`. -/
theorem IsPseudoQuasiMetric.ennrealGamma2_le_dudley (hd : IsPseudoQuasiMetric d K) (T : Set X) :
    ennrealGamma2 T d ≤ ENNReal.ofReal ((2 + 2 * Real.sqrt 2) * K) * ∑' h : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * ennrealEntropyNumber T d (admissibleCard h) := by
  have hS_mono : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
      ennrealEntropyNumber T d (2 ^ (2 ^ k))) ≤ ∑' h : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * ennrealEntropyNumber T d (admissibleCard h) :=
    tsum_le_tsum fun k ↦
      mul_le_mul_right (ennrealEntropyNumber_anti T d (admissibleCard_le_two_pow_two_pow k)) _
  have h0_le := le_tsum (fun h : ℕ ↦
    ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * ennrealEntropyNumber T d (admissibleCard h)) 0
  simp only [Nat.cast_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    admissibleCard_zero] at h0_le
  rw [show (2 + 2 * Real.sqrt 2) * K = 2 * K + 2 * Real.sqrt 2 * K by ring]
  exact ennreal_le_add_mul (by linarith [hd.nonneg_const])
    (mul_nonneg (by positivity) hd.nonneg_const)
    ((hd.quasiEDiam_le_two_mul_entropyNumber_one T).trans (mul_le_mul_right h0_le _))
    ((hd.ennrealGamma2_le_quasiEDiam_add_dyadicEntropy T).trans
      (add_le_add_right (mul_le_mul_right hS_mono _) _))

/-- Clean integer-constant **Dudley entropy bound** (`2 + 2√2 ≤ 5`):
`ennrealGamma2 T d ≤ ENNReal.ofReal (5 * K) * ∑' h, 2^(h/2) * e_{N_h}(T, d)`. -/
theorem IsPseudoQuasiMetric.ennrealGamma2_le_five_mul_dudley (hd : IsPseudoQuasiMetric d K)
    (T : Set X) : ennrealGamma2 T d ≤ ENNReal.ofReal (5 * K) * ∑' h : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * ennrealEntropyNumber T d (admissibleCard h) :=
  (hd.ennrealGamma2_le_dudley T).trans <| mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (by nlinarith [two_mul_sqrt_two_le_three, hd.nonneg_const])) _

private lemma gamma2_le_of_ennreal_tsum {T : Set X} {c : ℝ} (hc : 0 ≤ c) {N : ℕ → ℕ}
    (hbd : ennrealGamma2 T d ≤ ENNReal.ofReal c *
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) * ennrealEntropyNumber T d (N k))
    (hfin : ∀ k : ℕ, ennrealEntropyNumber T d (N k) ≠ ⊤)
    (hsum : Summable fun k : ℕ ↦ (2 : ℝ) ^ ((k : ℝ) / 2) * entropyNumber T d (N k)) :
    gamma2 T d ≤ c * ∑' k : ℕ, (2 : ℝ) ^ ((k : ℝ) / 2) * entropyNumber T d (N k) := by
  have hnn : ∀ k : ℕ, 0 ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * entropyNumber T d (N k) := fun k ↦
    mul_nonneg (two_rpow_half_pos k).le (entropyNumber_nonneg _ _ _)
  simp_rw [show ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
      ennrealEntropyNumber T d (N k) =
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2) * entropyNumber T d (N k)) from fun k ↦ by
    rw [ENNReal.ofReal_mul (two_rpow_half_pos k).le, entropyNumber_def,
      ENNReal.ofReal_toReal (hfin k)]] at hbd
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ← ENNReal.ofReal_mul hc] at hbd
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc (tsum_nonneg hnn)) hbd

/-- Real-valued Dudley entropy bound with explicit finiteness and summability guards. -/
theorem IsPseudoQuasiMetric.gamma2_le_five_mul_dudley (hd : IsPseudoQuasiMetric d K) (T : Set X)
    (hfin : ∀ h : ℕ, ennrealEntropyNumber T d (admissibleCard h) ≠ ⊤)
    (hsum : Summable fun h : ℕ ↦ (2 : ℝ) ^ ((h : ℝ) / 2) * entropyNumber T d (admissibleCard h)) :
    gamma2 T d ≤
      5 * K * ∑' h : ℕ, (2 : ℝ) ^ ((h : ℝ) / 2) * entropyNumber T d (admissibleCard h) :=
  gamma2_le_of_ennreal_tsum (by linarith [hd.one_le]) (hd.ennrealGamma2_le_five_mul_dudley T)
    hfin hsum

section SymmetricSeminorm
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Pigeonhole diameter bound for a symmetric set `T` containing `0` under any seminorm `p`:
`quasiEDiam (fun x y ↦ p (x - y)) T ≤ 4 * ennrealEntropyNumber T (fun x y ↦ p (x - y)) 2`. -/
theorem quasiEDiam_seminorm_le_four_mul_entropyNumber_two (p : Seminorm ℝ E) {T : Set E}
    (h0 : (0 : E) ∈ T) (hsym : ∀ x ∈ T, -x ∈ T) : quasiEDiam (fun x y ↦ p (x - y)) T ≤
      ENNReal.ofReal 4 * ennrealEntropyNumber T (fun x y ↦ p (x - y)) 2 :=
  le_mul_ennrealEntropyNumber (by norm_num) fun r _ ⟨F, hcard, _, hF⟩ ↦ by
    have hrad : ∀ x ∈ T, p x ≤ 2 * r := fun x hx ↦ by
      classical
      obtain ⟨c₀, hc₀, h0c⟩ := hF 0 h0; obtain ⟨c₁, hc₁, h1c⟩ := hF x hx
      obtain ⟨c₂, hc₂, h2c⟩ := hF (-x) (hsym x hx)
      have hpig : c₀ = c₁ ∨ c₀ = c₂ ∨ c₁ = c₂ := by
        by_contra hne; push Not at hne
        have hsub : ({c₀, c₁, c₂} : Finset E) ⊆ F := fun _ hc ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> assumption
        have h3 : ({c₀, c₁, c₂} : Finset E).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2.1]),
            Finset.card_insert_of_notMem (by simp [hne.2.2]), Finset.card_singleton]
        have := (Finset.card_le_card hsub).trans hcard; omega
      have hsym_sub : ∀ a b : E, p (a - b) = p (b - a) := fun a b ↦ by
        rw [← map_neg_eq_map, neg_sub]
      rcases hpig with rfl | rfl | rfl
      · linarith [show p x ≤ p (x - c₀) + p (c₀ - 0) by
          simpa [sub_zero] using map_add_le_add p (x - c₀) (c₀ - 0), hsym_sub c₀ 0]
      · linarith [show p (-x) ≤ p (-x - c₀) + p (c₀ - 0) by
          simpa [sub_zero] using map_add_le_add p (-x - c₀) (c₀ - 0),
          map_neg_eq_map p x, hsym_sub c₀ 0]
      · have h2x : p (x - -x) = 2 * p x := by
          rw [show x - -x = (2 : ℝ) • x by rw [sub_neg_eq_add, two_smul], map_smul_eq_mul]; norm_num
        have htri : p (x - -x) ≤ p (x - c₁) + p (c₁ - -x) := by
          rw [show x - -x = (x - c₁) + (c₁ - -x) by abel]; exact map_add_le_add p _ _
        linarith [apply_nonneg p x, hsym_sub c₁ (-x)]
    exact quasiEDiam_le_iff.mpr fun x hx y hy ↦ ENNReal.ofReal_le_ofReal <| by
      linarith [show p (x - y) ≤ p x + p y by
        simpa [sub_eq_add_neg, map_neg_eq_map] using map_add_le_add p x (-y),
        hrad x hx, hrad y hy]

/-- **Unaugmented dyadic Dudley bound for symmetric sets under a seminorm** (`4 + 2√2`). -/
theorem ennrealGamma2_seminorm_le_dyadicEntropy (p : Seminorm ℝ E) {T : Set E}
    (h0 : (0 : E) ∈ T) (hsym : ∀ x ∈ T, -x ∈ T) :
    ennrealGamma2 T (fun x y ↦ p (x - y)) ≤ ENNReal.ofReal (4 + 2 * Real.sqrt 2) * ∑' k : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
        ennrealEntropyNumber T (fun x y ↦ p (x - y)) (2 ^ (2 ^ k)) := by
  have h0_le := le_tsum (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
    ennrealEntropyNumber T (fun x y ↦ p (x - y)) (2 ^ (2 ^ k))) 0
  rw [show ENNReal.ofReal ((2 : ℝ) ^ (((0 : ℕ) : ℝ) / 2)) = 1 by simp, one_mul,
    show (2 : ℕ) ^ (2 ^ (0 : ℕ)) = 2 by decide] at h0_le
  have hbd := (isPseudoQuasiMetric_seminorm p).ennrealGamma2_le_quasiEDiam_add_dyadicEntropy T
  rw [mul_one] at hbd
  exact ennreal_le_add_mul (by norm_num) (by positivity)
    ((quasiEDiam_seminorm_le_four_mul_entropyNumber_two p h0 hsym).trans (mul_le_mul_right h0_le _))
    hbd

/-- Clean integer-constant (`4 + 2√2 ≤ 7`) unaugmented dyadic Dudley bound for symmetric sets. -/
theorem ennrealGamma2_seminorm_le_seven_mul_dyadicEntropy (p : Seminorm ℝ E) {T : Set E}
    (h0 : (0 : E) ∈ T) (hsym : ∀ x ∈ T, -x ∈ T) :
    ennrealGamma2 T (fun x y ↦ p (x - y)) ≤ ENNReal.ofReal 7 * ∑' k : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
        ennrealEntropyNumber T (fun x y ↦ p (x - y)) (2 ^ (2 ^ k)) :=
  (ennrealGamma2_seminorm_le_dyadicEntropy p h0 hsym).trans <|
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith [two_mul_sqrt_two_le_three])) _

/-- Specialization to centered closed balls `Metric.closedBall (0 : F) r` (`0 ≤ r`). -/
theorem ennrealGamma2_closedBall_seminorm_le_seven_mul_dyadicEntropy
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] (p : Seminorm ℝ F) {r : ℝ}
    (hr : 0 ≤ r) : ennrealGamma2 (Metric.closedBall (0 : F) r) (fun x y ↦ p (x - y)) ≤
      ENNReal.ofReal 7 * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
        ennrealEntropyNumber (Metric.closedBall (0 : F) r) (fun x y ↦ p (x - y)) (2 ^ (2 ^ k)) :=
  ennrealGamma2_seminorm_le_seven_mul_dyadicEntropy p (Metric.mem_closedBall_self hr) fun _ hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx

/-- Real-valued symmetric-set dyadic Dudley bound with explicit finiteness and summability guards.
-/
theorem gamma2_seminorm_le_seven_mul_dyadicEntropy (p : Seminorm ℝ E) {T : Set E}
    (h0 : (0 : E) ∈ T) (hsym : ∀ x ∈ T, -x ∈ T)
    (hfin : ∀ k : ℕ, ennrealEntropyNumber T (fun x y ↦ p (x - y)) (2 ^ (2 ^ k)) ≠ ⊤)
    (hsum : Summable fun k : ℕ ↦
      (2 : ℝ) ^ ((k : ℝ) / 2) * entropyNumber T (fun x y ↦ p (x - y)) (2 ^ (2 ^ k))) :
    gamma2 T (fun x y ↦ p (x - y)) ≤ 7 * ∑' k : ℕ, (2 : ℝ) ^ ((k : ℝ) / 2) *
      entropyNumber T (fun x y ↦ p (x - y)) (2 ^ (2 ^ k)) :=
  gamma2_le_of_ennreal_tsum (by norm_num)
    (ennrealGamma2_seminorm_le_seven_mul_dyadicEntropy p h0 hsym) hfin hsum
end SymmetricSeminorm
end EntropyAndDudley

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses
/-- Squared Euclidean distance on `ℝ` is a genuine pseudo-`2`-quasimetric. -/
theorem isPseudoQuasiMetric_sq_sub_two :
    IsPseudoQuasiMetric (fun x y : ℝ ↦ (x - y) ^ 2) 2 :=
  ⟨by norm_num, fun _ _ ↦ sq_nonneg _, fun _ ↦ by ring, fun _ _ ↦ by ring, fun x y z ↦ by
    nlinarith [sq_nonneg ((x - y) - (y - z))]⟩

/-- Squared Euclidean distance on `ℝ` fails the `K = 1` triangle inequality (`4 > 2`). -/
theorem not_isPseudoQuasiMetric_sq_sub_one :
    ¬ IsPseudoQuasiMetric (fun x y : ℝ ↦ (x - y) ^ 2) 1 := fun h ↦ by
  have := h.triangle 0 1 2; norm_num at this

/-- The zero distance on `ℝ` is a pseudo-`1`-quasimetric that fails point-separation. -/
theorem not_isQuasiMetric_zero_real :
    ¬ MeasureTheory.QuasiMetric.IsQuasiMetric (fun _ _ : ℝ ↦ (0 : ℝ)) 1 := fun h ↦ by
  have h01 : (0 : ℝ) = 1 := h.eq_zero_iff.mp rfl; norm_num at h01

/-- Asymmetric function on `Fin 2` fails `IsPseudoQuasiMetric` for every `K : ℝ`. -/
theorem not_isPseudoQuasiMetric_asymm_fin2 (K : ℝ) :
    ¬ IsPseudoQuasiMetric (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0) K :=
  fun h ↦ by have := h.symm 0 1; norm_num at this

/-- Exact calculation on `Fin 2` with the discrete `0`/`1` metric: `ennrealGamma2 Set.univ d = 1`.
-/
theorem ennrealGamma2_univ_fin2_discrete :
    ennrealGamma2 (Set.univ : Set (Fin 2)) (fun i j ↦ if i = j then (0 : ℝ) else 1) = 1 := by
  have hdiam : quasiEDiam (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) Set.univ = 1 :=
    le_antisymm (quasiEDiam_le_iff.mpr fun x _ y _ ↦ by by_cases hxy : x = y <;> simp [hxy]) <| by
      simpa using ofReal_le_quasiEDiam (d := fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1)
        (A := Set.univ) (mem_univ (0 : Fin 2)) (mem_univ 1)
  refine le_antisymm ?_
    (hdiam ▸ quasiEDiam_le_ennrealGamma2 Set.univ fun i j ↦ if i = j then (0 : ℝ) else 1)
  obtain ⟨A, hA, htail⟩ := exists_isAdmissiblePartitionSeq_singleton_tail_of_le
    (Set.toFinite (Set.univ : Set (Fin 2))) (h₀ := 1) (by simp [admissibleCard])
  refine ennrealGamma2_le_of_forall hA fun x _ ↦ ?_
  rw [ennrealCellCost_def, tsum_eq_single 0]
  · simp [hA.cellOf_zero (mem_univ x), hdiam]
  · exact fun h hh ↦ by
      rw [htail h (Nat.one_le_iff_ne_zero.mpr hh) x (mem_univ x),
        quasiEDiam_singleton (by simp), mul_zero]

/-- Exact real-valued calculation on `Fin 2` with the discrete `0`/`1` metric: `gamma2 = 1`. -/
theorem gamma2_univ_fin2_discrete :
    gamma2 (Set.univ : Set (Fin 2)) (fun i j ↦ if i = j then (0 : ℝ) else 1) = 1 := by
  simp [gamma2_def, ennrealGamma2_univ_fin2_discrete]

/-- Negative witness for `IsAdmissiblePartitionSeq`: a `2`-cell partition at scale `h = 0` violates
`|A 0| ≤ admissibleCard 0 = 1`. -/
theorem not_isAdmissiblePartitionSeq_fin2_const_singletons :
    ¬ IsAdmissiblePartitionSeq (Set.univ : Set (Fin 2))
      (fun _ ↦ {{(0 : Fin 2)}, {(1 : Fin 2)}}) := fun h ↦ by
  have hle := h.card_le 0
  have hne : ({(0 : Fin 2)} : Set (Fin 2)) ≠ {1} := fun heq ↦
    (by decide : (0 : Fin 2) ≠ 1) (mem_singleton_iff.mp (heq ▸ mem_singleton 0))
  rw [admissibleCard_zero, Finset.card_pair hne] at hle; omega
end Witnesses
end ProbabilityTheory
