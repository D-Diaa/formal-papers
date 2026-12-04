/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.Quasianalytic.Monomialization

import Mathlib.Topology.Order.IntermediateValue

/-!
# Open Cubes, Compactification, and Cube-Face Parametrization

Establishes the geometric building blocks for the Rolin–Speissegger–Wilkie parametrization
theorem:

1. **Open cubes and algebraic compactification**: `openUnitCube`, `openHalfCube`,
   `compactify t = t / (2 * (1 + |t|))` (an order-preserving bijection `ℝ → (-1/2, 1/2)` with
   algebraic inverse `uncompactify u = 2 * u / (1 - 2 * |u|)`).
2. **Cube-face parametrization from global monomialization**: every `IsCompactQF C` subset of
   `Real.unitCube p` is a finite union of `ψ r '' openUnitCube (k r)` with `k r ≤ p` and
   `IsQuasianalyticMap C (ψ r)`; if moreover it is contained in `{z | M z = 0}` for a function
   `M ∈ C p` not identically zero on `Real.unitCube p`, then every `k r < p`.

## Main declarations

* `Real.openUnitCube`, `Real.openHalfCube`, `Real.compactify`, `Real.uncompactify`,
  `Real.compactifyPi`, `Real.uncompactifyPi`: open cubes and algebraic compactification.
* `Real.IsCompactQF`, `Real.IsCompactProj`, `Real.IsQAParametrizable`: compact quantifier-free
  sets, compact projections, and finite open-cube quasianalytic parametrizations.
* `Real.IsQuasianalyticClass.parametrization_of_isCompactQF`,
  `Real.IsQuasianalyticClass.parametrization_of_isCompactQF_zeroLocus`: open-cube parametrization
  from global monomialization.
-/
@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language

/-! ### 1. Open cubes and algebraic compactification -/

/-- The open unit cube `(-1, 1)^n ⊆ ℝ^n`. -/
def openUnitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ioo (-1 : ℝ) 1

/-- The open half-cube `(-1/2, 1/2)^n ⊆ ℝ^n`. -/
noncomputable def openHalfCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)

@[simp] lemma mem_openUnitCube_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ openUnitCube n ↔ ∀ i : Fin n, -1 < x i ∧ x i < 1 := by
  simp [openUnitCube, Set.mem_pi]

@[simp] lemma mem_openHalfCube_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ openHalfCube n ↔ ∀ i : Fin n, -1 / 2 < x i ∧ x i < 1 / 2 := by
  simp [openHalfCube, Set.mem_pi]

lemma openUnitCube_subset_unitCube (n : ℕ) : openUnitCube n ⊆ Real.unitCube n := fun _ hx ↦
  Real.mem_unitCube_iff.mpr fun i ↦
    ⟨(mem_openUnitCube_iff.mp hx i).1.le, (mem_openUnitCube_iff.mp hx i).2.le⟩

lemma openHalfCube_subset_openUnitCube (n : ℕ) : openHalfCube n ⊆ openUnitCube n := fun _ hx ↦
  mem_openUnitCube_iff.mpr fun i ↦ by
    have h := mem_openHalfCube_iff.mp hx i
    constructor <;> linarith

lemma openHalfCube_subset_unitCube (n : ℕ) : openHalfCube n ⊆ Real.unitCube n :=
  (openHalfCube_subset_openUnitCube n).trans (openUnitCube_subset_unitCube n)

lemma isOpen_openUnitCube (n : ℕ) : IsOpen (openUnitCube n) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

lemma isOpen_openHalfCube (n : ℕ) : IsOpen (openHalfCube n) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

lemma isConnected_openUnitCube (n : ℕ) : IsConnected (openUnitCube n) :=
  ⟨⟨0, mem_openUnitCube_iff.mpr fun _ ↦ by norm_num⟩,
    isPreconnected_univ_pi fun _ ↦ isPreconnected_Ioo⟩

lemma isConnected_openHalfCube (n : ℕ) : IsConnected (openHalfCube n) :=
  ⟨⟨0, mem_openHalfCube_iff.mpr fun _ ↦ by norm_num⟩,
    isPreconnected_univ_pi fun _ ↦ isPreconnected_Ioo⟩

lemma closure_openUnitCube (n : ℕ) : closure (openUnitCube n) = Real.unitCube n := by
  rw [openUnitCube, closure_pi_set, Real.unitCube_def]
  congr 1; funext i; exact closure_Ioo (by norm_num)

lemma isConnected_unitCube (n : ℕ) : IsConnected (Real.unitCube n) :=
  ⟨⟨0, IsQuasianalyticClass.zero_mem_unitCube n⟩, by
    rw [Real.unitCube_def]; exact isPreconnected_univ_pi fun _ ↦ isPreconnected_Icc⟩

/-- Semialgebraic order-preserving compactification `ℝ → (-1/2, 1/2)`. -/
noncomputable def compactify (t : ℝ) : ℝ := t / (2 * (1 + |t|))

/-- Inverse of `compactify` on `(-1/2, 1/2)`. -/
noncomputable def uncompactify (u : ℝ) : ℝ := 2 * u / (1 - 2 * |u|)

lemma compactify_def (t : ℝ) : compactify t = t / (2 * (1 + |t|)) := rfl

lemma uncompactify_def (u : ℝ) : uncompactify u = 2 * u / (1 - 2 * |u|) := rfl

/-- Coordinatewise compactification `ℝ^n → (-1/2, 1/2)^n`. -/
noncomputable def compactifyPi {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ compactify (x i)

/-- Coordinatewise inverse compactification `(-1/2, 1/2)^n → ℝ^n`. -/
noncomputable def uncompactifyPi {n : ℕ} (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ uncompactify (u i)

@[simp] lemma compactifyPi_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    compactifyPi x i = compactify (x i) := rfl

@[simp] lemma uncompactifyPi_apply {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    uncompactifyPi u i = uncompactify (u i) := rfl

lemma compactify_zero : compactify 0 = 0 := by simp [compactify]

lemma compactify_mem_Ioo (t : ℝ) : compactify t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
  have hd : 0 < 2 * (1 + |t|) := by linarith [abs_nonneg t]
  rw [Set.mem_Ioo, compactify, lt_div_iff₀ hd, div_lt_iff₀ hd]
  have h1 : -|t| ≤ t := neg_abs_le t
  have h2 : t ≤ |t| := le_abs_self t
  constructor <;> linarith

lemma compactifyPi_mem_openHalfCube {n : ℕ} (x : Fin n → ℝ) :
    compactifyPi x ∈ openHalfCube n :=
  mem_openHalfCube_iff.mpr fun i ↦ compactify_mem_Ioo (x i)

lemma uncompactify_compactify (t : ℝ) : uncompactify (compactify t) = t := by
  have hd : 0 < 2 * (1 + |t|) := by linarith [abs_nonneg t]
  have hd1 : 0 < 1 + |t| := by linarith [abs_nonneg t]
  have habs : |compactify t| = |t| / (2 * (1 + |t|)) := by
    rw [compactify, abs_div, abs_of_pos hd]
  unfold uncompactify
  rw [habs, compactify]
  field_simp [ne_of_gt hd1]
  ring

lemma compactify_uncompactify {u : ℝ} (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    compactify (uncompactify u) = u := by
  have habs_lt : 2 * |u| < 1 := by
    have : |u| < 1 / 2 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
    linarith
  have hd : 0 < 1 - 2 * |u| := sub_pos.mpr habs_lt
  have habs : |uncompactify u| = 2 * |u| / (1 - 2 * |u|) := by
    rw [uncompactify, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hd]
  unfold compactify
  rw [habs, uncompactify]
  field_simp [ne_of_gt hd]
  ring

lemma uncompactifyPi_compactifyPi {n : ℕ} (x : Fin n → ℝ) :
    uncompactifyPi (compactifyPi x) = x :=
  funext fun i ↦ uncompactify_compactify (x i)

lemma compactifyPi_uncompactifyPi {n : ℕ} {u : Fin n → ℝ} (hu : u ∈ openHalfCube n) :
    compactifyPi (uncompactifyPi u) = u :=
  funext fun i ↦ compactify_uncompactify (mem_openHalfCube_iff.mp hu i)

lemma compactify_strictMono : StrictMono compactify := by
  intro a b hab
  have ha : 0 < 2 * (1 + |a|) := by linarith [abs_nonneg a]
  have hb : 0 < 2 * (1 + |b|) := by linarith [abs_nonneg b]
  rw [compactify, compactify, div_lt_div_iff₀ ha hb]
  rcases le_or_gt 0 a with ha0 | ha0 <;> rcases le_or_gt 0 b with hb0 | hb0
  · rw [abs_of_nonneg ha0, abs_of_nonneg hb0]; nlinarith
  · linarith
  · rw [abs_of_neg ha0, abs_of_nonneg hb0]; nlinarith
  · rw [abs_of_neg ha0, abs_of_neg hb0]; nlinarith

lemma compactify_injective : Function.Injective compactify :=
  compactify_strictMono.injective

lemma compactifyPi_injective (n : ℕ) : Function.Injective (@compactifyPi n) := fun _ _ h ↦
  funext fun i ↦ compactify_injective (congrFun h i)

lemma abs_compactify_le_quarter_iff (t : ℝ) : |compactify t| ≤ 1 / 4 ↔ |t| ≤ 1 := by
  have hd : 0 < 2 * (1 + |t|) := by linarith [abs_nonneg t]
  rw [compactify, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  constructor <;> intro h <;> linarith

lemma compactify_eq_iff (t u : ℝ) :
    u = compactify t ↔ (0 ≤ t ∧ 2 * u * (1 + t) = t) ∨ (t < 0 ∧ 2 * u * (1 - t) = t) := by
  rcases le_or_gt 0 t with ht | ht
  · have hd : 0 < 2 * (1 + t) := by linarith
    have habs : |t| = t := abs_of_nonneg ht
    constructor
    · intro h; left; refine ⟨ht, ?_⟩
      rw [h, compactify, habs]; field_simp [ne_of_gt hd]
    · rintro (⟨_, heq⟩ | ⟨hlt, _⟩)
      · rw [compactify, habs, eq_div_iff (ne_of_gt hd)]; linarith
      · linarith
  · have hd : 0 < 2 * (1 - t) := by linarith
    have h1t : (1 : ℝ) - t ≠ 0 := by linarith
    have habs : |t| = -t := abs_of_neg ht
    constructor
    · intro h; right; refine ⟨ht, ?_⟩
      rw [h, compactify, habs, ← sub_eq_add_neg]; field_simp [h1t]
    · rintro (⟨hle, _⟩ | ⟨_, heq⟩)
      · linarith
      · rw [compactify, habs, ← sub_eq_add_neg, eq_div_iff (ne_of_gt hd)]; linarith

lemma uncompactify_eq_iff {u : ℝ} (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) (t : ℝ) :
    t = uncompactify u ↔ (0 ≤ u ∧ t * (1 - 2 * u) = 2 * u) ∨ (u < 0 ∧ t * (1 + 2 * u) = 2 * u) := by
  rcases le_or_gt 0 u with hu0 | hu0
  · have hd : 0 < 1 - 2 * u := by linarith [hu.2]
    have habs : |u| = u := abs_of_nonneg hu0
    constructor
    · intro h; left; refine ⟨hu0, ?_⟩
      rw [h, uncompactify, habs]; field_simp [ne_of_gt hd]
    · rintro (⟨_, heq⟩ | ⟨hlt, _⟩)
      · rw [uncompactify, habs, eq_div_iff (ne_of_gt hd)]; exact heq
      · linarith
  · have hd : 0 < 1 + 2 * u := by linarith [hu.1]
    have habs : |u| = -u := abs_of_neg hu0
    constructor
    · intro h; right; refine ⟨hu0, ?_⟩
      rw [h, uncompactify, habs]; field_simp [ne_of_gt hd]; ring
    · rintro (⟨hle, _⟩ | ⟨_, heq⟩)
      · linarith
      · rw [uncompactify, habs, eq_div_iff (by linarith)]; linarith

lemma compactifyPi_image_compl {n : ℕ} (S : Set (Fin n → ℝ)) :
    compactifyPi '' Sᶜ = openHalfCube n \ (compactifyPi '' S) := by
  ext u
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨compactifyPi_mem_openHalfCube x, ?_⟩
    rintro ⟨y, hy, hxy⟩
    exact hx (compactifyPi_injective n hxy ▸ hy)
  · rintro ⟨hu, hnot⟩
    refine ⟨uncompactifyPi u, fun hmem ↦ hnot ⟨uncompactifyPi u, hmem,
      compactifyPi_uncompactifyPi hu⟩, compactifyPi_uncompactifyPi hu⟩

lemma compactifyPi_image_eq_openHalfCube_inter {n : ℕ} (S : Set (Fin n → ℝ)) :
    compactifyPi '' S = openHalfCube n ∩ uncompactifyPi ⁻¹' S := by
  ext u
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨compactifyPi_mem_openHalfCube x, by rwa [uncompactifyPi_compactifyPi]⟩
  · rintro ⟨hu, hS⟩
    exact ⟨uncompactifyPi u, hS, compactifyPi_uncompactifyPi hu⟩

/-! ### 2. Cube-face partition and parametrization from global monomialization -/

/-- The 5 elementary open-face strata of `[-1, 1]`. -/
def faceInterval (c : Fin 5) : Set ℝ :=
  match c with
  | 0 => {-1}
  | 1 => Set.Ioo (-1) 0
  | 2 => {0}
  | 3 => Set.Ioo 0 1
  | 4 => {1}

/-- The open cube face of `Real.unitCube p` indexed by `σ : Fin p → Fin 5`. -/
def cubeFace {p : ℕ} (σ : Fin p → Fin 5) : Set (Fin p → ℝ) :=
  Set.pi Set.univ fun i ↦ faceInterval (σ i)

/-- The coordinates of `σ : Fin p → Fin 5` that range over an open interval `(-1, 0)` or `(0, 1)`.
-/
def faceOpenCoords {p : ℕ} (σ : Fin p → Fin 5) : Finset (Fin p) :=
  Finset.univ.filter fun i ↦ σ i = 1 ∨ σ i = 3

/-- Affine bijection from `openUnitCube (faceOpenCoords σ).card` onto `cubeFace σ`. -/
noncomputable def faceAffine {p : ℕ} (σ : Fin p → Fin 5) :
    (Fin (faceOpenCoords σ).card → ℝ) → (Fin p → ℝ) :=
  let e : Fin (faceOpenCoords σ).card ≃ {i : Fin p // i ∈ faceOpenCoords σ} :=
    (faceOpenCoords σ).equivFin.symm
  fun w i ↦
    if h1 : σ i = 1 then
      (w (e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl h1⟩⟩) - 1) / 2
    else if h3 : σ i = 3 then
      (w (e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr h3⟩⟩) + 1) / 2
    else if σ i = 0 then -1
    else if σ i = 2 then 0
    else 1

private lemma faceInterval_subset_Icc (c : Fin 5) : faceInterval c ⊆ Set.Icc (-1 : ℝ) 1 := by
  fin_cases c <;> intro x hx <;> simp only [faceInterval, Set.mem_singleton_iff, Set.mem_Ioo,
    Set.mem_Icc] at hx ⊢ <;> constructor <;> linarith

private lemma cubeFace_subset_unitCube {p : ℕ} (σ : Fin p → Fin 5) :
    cubeFace σ ⊆ Real.unitCube p := fun _ hx ↦
  Real.mem_unitCube_iff.mpr fun i ↦ faceInterval_subset_Icc (σ i) (hx i (Set.mem_univ i))

private lemma exists_mem_faceInterval (c : Fin 5) : (faceInterval c).Nonempty := by
  fin_cases c
  · exact ⟨-1, rfl⟩
  · exact ⟨-1 / 2, by simp [faceInterval]; norm_num⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1 / 2, by simp [faceInterval]; norm_num⟩
  · exact ⟨1, rfl⟩

private lemma cubeFace_nonempty {p : ℕ} (σ : Fin p → Fin 5) : (cubeFace σ).Nonempty := by
  choose pt hpt using fun i ↦ exists_mem_faceInterval (σ i)
  exact ⟨pt, fun i _ ↦ hpt i⟩

private lemma mem_iUnion_cubeFace {p : ℕ} {x : Fin p → ℝ} (hx : x ∈ Real.unitCube p) :
    ∃ σ : Fin p → Fin 5, x ∈ cubeFace σ := by
  have hcoord : ∀ i : Fin p, ∃ c : Fin 5, x i ∈ faceInterval c := fun i ↦ by
    have ⟨hlo, hhi⟩ := Real.mem_unitCube_iff.mp hx i
    by_cases hm1 : x i = -1
    · exact ⟨0, hm1⟩
    · by_cases hlt0 : x i < 0
      · exact ⟨1, lt_of_le_of_ne hlo (Ne.symm hm1), hlt0⟩
      · by_cases h0 : x i = 0
        · exact ⟨2, h0⟩
        · by_cases h1 : x i = 1
          · exact ⟨4, h1⟩
          · exact ⟨3, lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm h0), lt_of_le_of_ne hhi h1⟩
  choose σ hσ using hcoord
  exact ⟨σ, fun i _ ↦ hσ i⟩

private lemma isQuasianalyticMap_faceAffine {C : FunctionFamily} (hC : IsQuasianalyticClass C)
    {p : ℕ} (σ : Fin p → Fin 5) :
    IsQuasianalyticMap C (faceAffine σ) := by
  refine ⟨fun i ↦ ?_, fun w hw ↦ Real.mem_unitCube_iff.mpr fun i ↦ ?_⟩
  · dsimp only [faceAffine]
    split_ifs
    · exact hC.smul (1 / 2 : ℝ) (hC.sub (hC.proj _) (hC.const _ 1)) |> fun h ↦ by
        convert h using 1; ext w; ring
    · exact hC.smul (1 / 2 : ℝ) (hC.add (hC.proj _) (hC.const _ 1)) |> fun h ↦ by
        convert h using 1; ext w; ring
    · exact hC.const _ (-1)
    · exact hC.const _ 0
    · exact hC.const _ 1
  · dsimp only [faceAffine]
    split_ifs with h1 h3
    · have hb := Real.mem_unitCube_iff.mp hw
        ((faceOpenCoords σ).equivFin.symm.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          Or.inl h1⟩⟩)
      constructor <;> linarith
    · have hb := Real.mem_unitCube_iff.mp hw
        ((faceOpenCoords σ).equivFin.symm.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          Or.inr h3⟩⟩)
      constructor <;> linarith
    · norm_num
    · norm_num
    · norm_num

private lemma faceAffine_image_openUnitCube {p : ℕ} (σ : Fin p → Fin 5) :
    faceAffine σ '' openUnitCube (faceOpenCoords σ).card = cubeFace σ := by
  let e : Fin (faceOpenCoords σ).card ≃ {i : Fin p // i ∈ faceOpenCoords σ} :=
    (faceOpenCoords σ).equivFin.symm
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩ i _
    dsimp only [faceAffine]
    split_ifs with h1 h3 h0 h2
    · rw [h1]; simp only [faceInterval, Set.mem_Ioo]
      have hb := mem_openUnitCube_iff.mp hw
        (e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl h1⟩⟩)
      constructor <;> linarith
    · rw [h3]; simp only [faceInterval, Set.mem_Ioo]
      have hb := mem_openUnitCube_iff.mp hw
        (e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr h3⟩⟩)
      constructor <;> linarith
    · rw [h0]; rfl
    · rw [h2]; rfl
    · have h4 : σ i = 4 := by
        generalize hc : σ i = c
        fin_cases c <;> simp_all
      rw [h4]; rfl
  · intro hy
    let w : Fin (faceOpenCoords σ).card → ℝ := fun a ↦
      if σ (e a).1 = 1 then 2 * y (e a).1 + 1 else 2 * y (e a).1 - 1
    refine ⟨w, mem_openUnitCube_iff.mpr fun a ↦ ?_, funext fun i ↦ ?_⟩
    · dsimp only [w]
      have hmem := (Finset.mem_filter.mp (e a).2).2
      split_ifs with h1
      · have hyi : y (e a).1 ∈ faceInterval (σ (e a).1) := hy (e a).1 (Set.mem_univ _)
        rw [h1] at hyi
        simp only [faceInterval, Set.mem_Ioo] at hyi; constructor <;> linarith
      · have h3 : σ (e a).1 = 3 := hmem.resolve_left h1
        have hyi : y (e a).1 ∈ faceInterval (σ (e a).1) := hy (e a).1 (Set.mem_univ _)
        rw [h3] at hyi
        simp only [faceInterval, Set.mem_Ioo] at hyi; constructor <;> linarith
    · dsimp only [faceAffine]
      split_ifs with h1 h3 h0 h2
      · let a := e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl h1⟩⟩
        have hea : (e a).1 = i := congrArg Subtype.val (e.apply_symm_apply _)
        dsimp only [w]; change ((if σ (e a).1 = 1 then _ else _) - 1) / 2 = y i
        rw [hea, h1]; simp
      · let a := e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr h3⟩⟩
        have hea : (e a).1 = i := congrArg Subtype.val (e.apply_symm_apply _)
        dsimp only [w]; change ((if σ (e a).1 = 1 then _ else _) + 1) / 2 = y i
        rw [hea, h3]; simp
      · have hyi : y i ∈ faceInterval (σ i) := hy i (Set.mem_univ _)
        rw [h0] at hyi; exact hyi.symm
      · have hyi : y i ∈ faceInterval (σ i) := hy i (Set.mem_univ _)
        rw [h2] at hyi; exact hyi.symm
      · have h4 : σ i = 4 := by
          generalize hc : σ i = c
          fin_cases c <;> simp_all
        have hyi : y i ∈ faceInterval (σ i) := hy i (Set.mem_univ _)
        rw [h4] at hyi; exact hyi.symm

private lemma sign_const_of_ne_zero_unitCube {C : FunctionFamily} (hC : IsQuasianalyticClass C)
    {p : ℕ} {u : (Fin p → ℝ) → ℝ} (hu : u ∈ C p) (hne : ∀ x ∈ Real.unitCube p, u x ≠ 0) :
    (∀ x ∈ Real.unitCube p, 0 < u x) ∨ (∀ x ∈ Real.unitCube p, u x < 0) := by
  have hcont : ContinuousOn u (Real.unitCube p) := hC.continuousOn_unitCube hu
  have hconn := (isConnected_unitCube p).isPreconnected
  rcases lt_or_gt_of_ne (hne 0 (IsQuasianalyticClass.zero_mem_unitCube p)) with hneg | hpos
  · right
    intro x hx
    by_contra hge
    have hge' : 0 ≤ u x := not_lt.mp hge
    have h0mem : (0 : ℝ) ∈ Set.Icc (u 0) (u x) := ⟨hneg.le, hge'⟩
    obtain ⟨c, hc, huc⟩ := hconn.intermediate_value (IsQuasianalyticClass.zero_mem_unitCube p)
      hx hcont h0mem
    exact hne c hc huc
  · left
    intro x hx
    by_contra hle
    have hle' : u x ≤ 0 := not_lt.mp hle
    have h0mem : (0 : ℝ) ∈ Set.Icc (u x) (u 0) := ⟨hle', hpos.le⟩
    obtain ⟨c, hc, huc⟩ := hconn.intermediate_value hx
      (IsQuasianalyticClass.zero_mem_unitCube p) hcont h0mem
    exact hne c hc huc

private lemma sign_const_pow_cubeFace {p : ℕ} (σ : Fin p → Fin 5) (i : Fin p) (d : ℕ) :
    (∀ x ∈ cubeFace σ, (x i) ^ d < 0) ∨ (∀ x ∈ cubeFace σ, (x i) ^ d = 0) ∨
      (∀ x ∈ cubeFace σ, 0 < (x i) ^ d) := by
  have hcoord : (∀ x ∈ cubeFace σ, x i < 0) ∨ (∀ x ∈ cubeFace σ, x i = 0) ∨
      (∀ x ∈ cubeFace σ, 0 < x i) := by
    generalize hσ : σ i = c
    fin_cases c
    · left; intro x hx; have hf : x i ∈ faceInterval (σ i) := hx i (Set.mem_univ i)
      rw [hσ] at hf; rw [show x i = -1 from hf]; norm_num
    · left; intro x hx; have hf : x i ∈ faceInterval (σ i) := hx i (Set.mem_univ i)
      rw [hσ] at hf; exact hf.2
    · right; left; intro x hx; have hf : x i ∈ faceInterval (σ i) := hx i (Set.mem_univ i)
      rw [hσ] at hf; exact hf
    · right; right; intro x hx; have hf : x i ∈ faceInterval (σ i) := hx i (Set.mem_univ i)
      rw [hσ] at hf; exact hf.1
    · right; right; intro x hx; have hf : x i ∈ faceInterval (σ i) := hx i (Set.mem_univ i)
      rw [hσ] at hf; rw [show x i = 1 from hf]; norm_num
  rcases hcoord with hneg | hzero | hpos
  · rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · right; right; intro x hx
      rw [← two_mul, pow_mul]
      exact pow_pos (sq_pos_of_neg (hneg x hx)) k
    · left; intro x hx
      rw [pow_succ, pow_mul]
      exact mul_neg_of_pos_of_neg (pow_pos (sq_pos_of_neg (hneg x hx)) k) (hneg x hx)
  · cases d with
    | zero => right; right; intro _ _; norm_num
    | succ d => right; left; intro x hx; rw [hzero x hx, zero_pow (Nat.succ_ne_zero d)]
  · right; right; intro x hx; exact pow_pos (hpos x hx) d

private lemma sign_const_monomial_cubeFace {p : ℕ} (σ : Fin p → Fin 5) (γ : Fin p →₀ ℕ) :
    (∀ x ∈ cubeFace σ, (∏ i : Fin p, (x i) ^ (γ i)) < 0) ∨
    (∀ x ∈ cubeFace σ, (∏ i : Fin p, (x i) ^ (γ i)) = 0) ∨
    (∀ x ∈ cubeFace σ, 0 < (∏ i : Fin p, (x i) ^ (γ i))) := by
  suffices ∀ s : Finset (Fin p),
      (∀ x ∈ cubeFace σ, (∏ i ∈ s, (x i) ^ (γ i)) < 0) ∨
      (∀ x ∈ cubeFace σ, (∏ i ∈ s, (x i) ^ (γ i)) = 0) ∨
      (∀ x ∈ cubeFace σ, 0 < (∏ i ∈ s, (x i) ^ (γ i))) from this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => right; right; intro _ _; simp
  | cons a s ha ih =>
    rcases sign_const_pow_cubeFace σ a (γ a) with ha_n | ha_z | ha_p <;>
    rcases ih with hs_n | hs_z | hs_p
    · right; right; intro x hx; rw [Finset.prod_cons]
      exact mul_pos_of_neg_of_neg (ha_n x hx) (hs_n x hx)
    · right; left; intro x hx; rw [Finset.prod_cons, hs_z x hx, mul_zero]
    · left; intro x hx; rw [Finset.prod_cons]; exact mul_neg_of_neg_of_pos (ha_n x hx) (hs_p x hx)
    · right; left; intro x hx; rw [Finset.prod_cons, ha_z x hx, zero_mul]
    · right; left; intro x hx; rw [Finset.prod_cons, ha_z x hx, zero_mul]
    · right; left; intro x hx; rw [Finset.prod_cons, ha_z x hx, zero_mul]
    · left; intro x hx; rw [Finset.prod_cons]; exact mul_neg_of_pos_of_neg (ha_p x hx) (hs_n x hx)
    · right; left; intro x hx; rw [Finset.prod_cons, hs_z x hx, mul_zero]
    · right; right; intro x hx; rw [Finset.prod_cons]; exact mul_pos (ha_p x hx) (hs_p x hx)

private lemma sign_const_monomial_mul_unit_cubeFace {C : FunctionFamily}
    (hC : IsQuasianalyticClass C) {p : ℕ} (σ : Fin p → Fin 5) (γ : Fin p →₀ ℕ)
    {u : (Fin p → ℝ) → ℝ} (hu : u ∈ C p)
    (hu_dich : (∀ x ∈ Real.unitCube p, u x = 0) ∨ (∀ x ∈ Real.unitCube p, u x ≠ 0)) :
    (∀ x ∈ cubeFace σ, (∏ i : Fin p, (x i) ^ (γ i)) * u x < 0) ∨
    (∀ x ∈ cubeFace σ, (∏ i : Fin p, (x i) ^ (γ i)) * u x = 0) ∨
    (∀ x ∈ cubeFace σ, 0 < (∏ i : Fin p, (x i) ^ (γ i)) * u x) := by
  rcases hu_dich with hu0 | hune
  · right; left; intro x hx; rw [hu0 x (cubeFace_subset_unitCube σ hx), mul_zero]
  · rcases sign_const_of_ne_zero_unitCube hC hu hune with hup | hun <;>
    rcases sign_const_monomial_cubeFace σ γ with hmn | hmz | hmp
    · left; intro x hx; exact mul_neg_of_neg_of_pos (hmn x hx)
        (hup x (cubeFace_subset_unitCube σ hx))
    · right; left; intro x hx; rw [hmz x hx, zero_mul]
    · right; right; intro x hx; exact mul_pos (hmp x hx) (hup x (cubeFace_subset_unitCube σ hx))
    · right; right; intro x hx; exact mul_pos_of_neg_of_neg (hmn x hx)
        (hun x (cubeFace_subset_unitCube σ hx))
    · right; left; intro x hx; rw [hmz x hx, zero_mul]
    · left; intro x hx; exact mul_neg_of_pos_of_neg (hmp x hx)
        (hun x (cubeFace_subset_unitCube σ hx))

/-! ### 3. Compact quantifier-free sets, compact projections, and open-cube parametrizations -/

/-- Boolean algebra of subsets of `Real.unitCube p` generated by `{z ∈ unitCube p | f z ≤ 0}`
with `f ∈ C p`. -/
inductive IsCompactQF (C : FunctionFamily) {p : ℕ} : Set (Fin p → ℝ) → Prop
  | sublevel {f : (Fin p → ℝ) → ℝ} (hf : f ∈ C p) :
      IsCompactQF C {z ∈ Real.unitCube p | f z ≤ 0}
  | empty : IsCompactQF C ∅
  | unitCube : IsCompactQF C (Real.unitCube p)
  | complCube {A : Set (Fin p → ℝ)} (hA : IsCompactQF C A) :
      IsCompactQF C (Real.unitCube p \ A)
  | union {A B : Set (Fin p → ℝ)} (hA : IsCompactQF C A) (hB : IsCompactQF C B) :
      IsCompactQF C (A ∪ B)
  | inter {A B : Set (Fin p → ℝ)} (hA : IsCompactQF C A) (hB : IsCompactQF C B) :
      IsCompactQF C (A ∩ B)

/-- Compact projections of `IsCompactQF` sets along `Fin.append`. -/
def IsCompactProj (C : FunctionFamily) {n : ℕ} (T : Set (Fin n → ℝ)) : Prop :=
  ∃ (m : ℕ) (B : Set (Fin (n + m) → ℝ)),
    IsCompactQF C B ∧ T = {u : Fin n → ℝ | ∃ v ∈ Real.unitCube m, Fin.append u v ∈ B}

/-- Finite open-cube quasianalytic parametrization of a subset of `Real.unitCube n`. -/
def IsQAParametrizable (C : FunctionFamily) {n : ℕ} (T : Set (Fin n → ℝ)) : Prop :=
  ∃ (R : ℕ) (k : Fin R → ℕ) (ψ : ∀ r : Fin R, (Fin (k r) → ℝ) → (Fin n → ℝ)),
    (∀ r, IsQuasianalyticMap C (ψ r)) ∧ T = ⋃ r : Fin R, ψ r '' openUnitCube (k r)

namespace IsCompactQF

variable {C : FunctionFamily}

lemma subset_unitCube {p : ℕ} {B : Set (Fin p → ℝ)} (hB : IsCompactQF C B) :
    B ⊆ Real.unitCube p := by
  induction hB with
  | sublevel _ => exact fun _ h ↦ h.1
  | empty => exact Set.empty_subset _
  | unitCube => exact Set.Subset.rfl
  | complCube _ _ => exact Set.sdiff_subset
  | union _ _ ih₁ ih₂ => exact Set.union_subset ih₁ ih₂
  | inter _ _ ih₁ _ => exact Set.inter_subset_left.trans ih₁

lemma of_eq {p : ℕ} {A B : Set (Fin p → ℝ)} (hA : IsCompactQF C A) (h : A = B) :
    IsCompactQF C B := h ▸ hA

lemma leLocus (hC : IsQuasianalyticClass C) {p : ℕ} {f g : (Fin p → ℝ) → ℝ}
    (hf : f ∈ C p) (hg : g ∈ C p) :
    IsCompactQF C {z ∈ Real.unitCube p | f z ≤ g z} :=
  (IsCompactQF.sublevel (hC.sub hf hg)).of_eq (by ext z; simp)

lemma eqLocus (hC : IsQuasianalyticClass C) {p : ℕ} {f g : (Fin p → ℝ) → ℝ}
    (hf : f ∈ C p) (hg : g ∈ C p) :
    IsCompactQF C {z ∈ Real.unitCube p | f z = g z} :=
  ((leLocus hC hf hg).inter (leLocus hC hg hf)).of_eq (by
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, le_antisymm_iff]; tauto)

lemma ltLocus (hC : IsQuasianalyticClass C) {p : ℕ} {f g : (Fin p → ℝ) → ℝ}
    (hf : f ∈ C p) (hg : g ∈ C p) :
    IsCompactQF C {z ∈ Real.unitCube p | f z < g z} :=
  (leLocus hC hg hf).complCube.of_eq (by
    ext z; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_le]; tauto)

lemma finset_biInter {p : ℕ} {ι : Type*} (s : Finset ι) {A : ι → Set (Fin p → ℝ)}
    (hA : ∀ i ∈ s, IsCompactQF C (A i)) :
    IsCompactQF C (Real.unitCube p ∩ ⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsCompactQF.unitCube.of_eq (by ext; simp)
  | insert a s ha ih =>
    have h1 := hA a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    refine (h1.inter h2).of_eq ?_
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert]
    exact ⟨fun ⟨hz1, hzu, hzs⟩ ↦ ⟨hzu, fun i hi ↦ hi.elim (fun h ↦ h ▸ hz1) (hzs i)⟩,
      fun ⟨hzu, hall⟩ ↦ ⟨hall a (Or.inl rfl), hzu, fun i hi ↦ hall i (Or.inr hi)⟩⟩

lemma finset_biUnion {p : ℕ} {ι : Type*} (s : Finset ι) {A : ι → Set (Fin p → ℝ)}
    (hA : ∀ i ∈ s, IsCompactQF C (A i)) :
    IsCompactQF C (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsCompactQF.empty.of_eq (by ext; simp)
  | insert a s ha ih =>
    refine ((hA a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))).of_eq ?_
    ext z; simp

lemma openHalfCube (hC : IsQuasianalyticClass C) (p : ℕ) :
    IsCompactQF C (Real.openHalfCube p) := by
  have h1 : ∀ i : Fin p, IsCompactQF C
      {z ∈ Real.unitCube p | (-1 / 2 : ℝ) < z i ∧ z i < 1 / 2} := fun i ↦
    ((ltLocus hC (hC.const p (-1 / 2)) (hC.proj i)).inter
      (ltLocus hC (hC.proj i) (hC.const p (1 / 2)))).of_eq (by
        ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto)
  refine (finset_biInter Finset.univ fun i _ ↦ h1 i).of_eq ?_
  ext z
  simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ, forall_true_left,
    Set.mem_ofPred_eq, mem_openHalfCube_iff]
  refine ⟨fun ⟨_, h⟩ i ↦ (h i).2, fun h ↦ ⟨openHalfCube_subset_unitCube p
    (mem_openHalfCube_iff.mpr h), fun i ↦ ⟨openHalfCube_subset_unitCube p
    (mem_openHalfCube_iff.mpr h), h i⟩⟩⟩

lemma openUnitCube (hC : IsQuasianalyticClass C) (p : ℕ) :
    IsCompactQF C (Real.openUnitCube p) := by
  have h1 : ∀ i : Fin p, IsCompactQF C {z ∈ Real.unitCube p | (-1 : ℝ) < z i ∧ z i < 1} :=
    fun i ↦ ((ltLocus hC (hC.const p (-1)) (hC.proj i)).inter
      (ltLocus hC (hC.proj i) (hC.const p 1))).of_eq (by
        ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto)
  refine (finset_biInter Finset.univ fun i _ ↦ h1 i).of_eq ?_
  ext z
  simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ, forall_true_left,
    Set.mem_ofPred_eq, mem_openUnitCube_iff]
  refine ⟨fun ⟨_, h⟩ i ↦ (h i).2, fun h ↦ ⟨openUnitCube_subset_unitCube p
    (mem_openUnitCube_iff.mpr h), fun i ↦ ⟨openUnitCube_subset_unitCube p
    (mem_openUnitCube_iff.mpr h), h i⟩⟩⟩

lemma preimage_map (hC : IsQuasianalyticClass C) {p q : ℕ} {B : Set (Fin q → ℝ)}
    (hB : IsCompactQF C B) {φ : (Fin p → ℝ) → (Fin q → ℝ)} (hφ : IsQuasianalyticMap C φ) :
    IsCompactQF C {z ∈ Real.unitCube p | φ z ∈ B} := by
  induction hB with
  | sublevel hf =>
    refine (IsCompactQF.sublevel (hφ.pullback hC hf)).of_eq ?_
    ext z; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hz, hle⟩ ↦ ⟨hz, hφ.2 z hz, hle⟩, fun ⟨hz, _, hle⟩ ↦ ⟨hz, hle⟩⟩
  | empty => exact IsCompactQF.empty.of_eq (by ext; simp)
  | unitCube =>
    exact IsCompactQF.unitCube.of_eq (by
      ext z; simp only [Set.mem_ofPred_eq]; exact ⟨fun hz ↦ ⟨hz, hφ.2 z hz⟩, fun h ↦ h.1⟩)
  | complCube _ ih =>
    refine ih.complCube.of_eq ?_
    ext z; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and]
    exact ⟨fun ⟨hz, hn⟩ ↦ ⟨hz, hφ.2 z hz, hn hz⟩, fun ⟨hz, _, hn⟩ ↦ ⟨hz, fun _ ↦ hn⟩⟩
  | union _ _ ih₁ ih₂ =>
    refine (ih₁.union ih₂).of_eq ?_
    ext z; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  | inter _ _ ih₁ ih₂ =>
    refine (ih₁.inter ih₂).of_eq ?_
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto

lemma preimage_coord (hC : IsQuasianalyticClass C) {p q : ℕ} {B : Set (Fin q → ℝ)}
    (hB : IsCompactQF C B) (σ : Fin q → Fin p) :
    IsCompactQF C {z ∈ Real.unitCube p | z ∘ σ ∈ B} :=
  hB.preimage_map hC (IsQuasianalyticMap.coord hC σ)

lemma exists_generating_family {p : ℕ} {B : Set (Fin p → ℝ)} (hB : IsCompactQF C B) :
    ∃ (s : ℕ) (f : Fin s → (Fin p → ℝ) → ℝ),
      (∀ k, f k ∈ C p) ∧
      ∀ x ∈ Real.unitCube p, ∀ y ∈ Real.unitCube p,
        (∀ k, (f k x ≤ 0 ↔ f k y ≤ 0)) → (x ∈ B ↔ y ∈ B) := by
  induction hB with
  | @sublevel f hf =>
    refine ⟨1, fun _ ↦ f, fun _ ↦ hf, fun x hx y hy hsign ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, hx, hy, true_and]
    exact hsign 0
  | empty => exact ⟨0, Fin.elim0, fun k ↦ k.elim0, fun _ _ _ _ _ ↦ Iff.rfl⟩
  | unitCube => exact ⟨0, Fin.elim0, fun k ↦ k.elim0, fun _ hx _ hy _ ↦ iff_of_true hx hy⟩
  | complCube _ ih =>
    rcases ih with ⟨s, f, hf, hdet⟩
    refine ⟨s, f, hf, fun x hx y hy hsign ↦ ?_⟩
    simp only [Set.mem_sdiff, hx, hy, true_and]
    exact not_congr (hdet x hx y hy hsign)
  | union _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, f₁, hf₁, hdet₁⟩
    rcases ih₂ with ⟨s₂, f₂, hf₂, hdet₂⟩
    refine ⟨s₁ + s₂, Fin.append f₁ f₂, fun k ↦ Fin.addCases
      (fun i ↦ by simpa [Fin.append_left] using hf₁ i)
      (fun j ↦ by simpa [Fin.append_right] using hf₂ j) k, fun x hx y hy hsign ↦ ?_⟩
    have h1 : x ∈ _ ↔ y ∈ _ := hdet₁ x hx y hy fun k ↦ by
      simpa [Fin.append_left] using hsign (Fin.castAdd s₂ k)
    have h2 : x ∈ _ ↔ y ∈ _ := hdet₂ x hx y hy fun k ↦ by
      simpa [Fin.append_right] using hsign (Fin.natAdd s₁ k)
    exact or_congr h1 h2
  | inter _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, f₁, hf₁, hdet₁⟩
    rcases ih₂ with ⟨s₂, f₂, hf₂, hdet₂⟩
    refine ⟨s₁ + s₂, Fin.append f₁ f₂, fun k ↦ Fin.addCases
      (fun i ↦ by simpa [Fin.append_left] using hf₁ i)
      (fun j ↦ by simpa [Fin.append_right] using hf₂ j) k, fun x hx y hy hsign ↦ ?_⟩
    have h1 : x ∈ _ ↔ y ∈ _ := hdet₁ x hx y hy fun k ↦ by
      simpa [Fin.append_left] using hsign (Fin.castAdd s₂ k)
    have h2 : x ∈ _ ↔ y ∈ _ := hdet₂ x hx y hy fun k ↦ by
      simpa [Fin.append_right] using hsign (Fin.natAdd s₁ k)
    exact and_congr h1 h2

end IsCompactQF

namespace IsQuasianalyticClass

variable {C : FunctionFamily}

/-- **Open-cube parametrization of `IsCompactQF` sets**: every `IsCompactQF C` subset `B` of
`Real.unitCube p` is a finite union of `ψ r '' openUnitCube (k r)` with `k r ≤ p` and
`IsQuasianalyticMap C (ψ r)`. If an auxiliary function `M ∈ C p` vanishes on `B` and is not
identically zero on `Real.unitCube p`, then every piece has strict dimension drop `k r < p`. -/
theorem parametrization_of_isCompactQF_aux (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) {p : ℕ} {B : Set (Fin p → ℝ)} (hB : IsCompactQF C B)
    (M : (Fin p → ℝ) → ℝ) (hM : M ∈ C p) :
    ∃ (R : ℕ) (k : Fin R → ℕ) (ψ : ∀ r : Fin R, (Fin (k r) → ℝ) → (Fin p → ℝ)),
      (∀ r, k r ≤ p) ∧
      ((∃ x ∈ Real.unitCube p, M x ≠ 0) → (∀ z ∈ B, M z = 0) → ∀ r, k r < p) ∧
      (∀ r, IsQuasianalyticMap C (ψ r)) ∧
      B = ⋃ r : Fin R, ψ r '' openUnitCube (k r) := by
  classical
  obtain ⟨s, f, hf, hdet⟩ := hB.exists_generating_family
  -- Augment f with M and the 2p boundary functions x i - 1 and -1 - x i.
  let bdry : Fin (p + p) → (Fin p → ℝ) → ℝ :=
    Fin.addCases (fun i x ↦ x i - 1) (fun i x ↦ -1 - x i)
  have hbdry : ∀ j, bdry j ∈ C p := fun j ↦ Fin.addCases
    (fun i ↦ by
      dsimp only [bdry]; rw [Fin.addCases_left]; exact hC.sub (hC.proj i) (hC.const p 1))
    (fun i ↦ by
      dsimp only [bdry]; rw [Fin.addCases_right]; exact hC.sub (hC.const p (-1)) (hC.proj i)) j
  let fam : Fin (1 + (s + (p + p))) → (Fin p → ℝ) → ℝ :=
    Fin.addCases (fun _ ↦ M) (Fin.addCases f bdry)
  have hfam : ∀ j, fam j ∈ C p := fun j ↦ Fin.addCases
    (fun _ ↦ by dsimp only [fam]; rw [Fin.addCases_left]; exact hM)
    (fun j' ↦ Fin.addCases
      (fun i ↦ by dsimp only [fam]; rw [Fin.addCases_right, Fin.addCases_left]; exact hf i)
      (fun i ↦ by
        dsimp only [fam]; rw [Fin.addCases_right, Fin.addCases_right]; exact hbdry i) j') j
  have hfam0 : fam 0 = M := by
    change fam (Fin.castAdd (s + (p + p)) 0) = M
    simp [fam]
  have hcomp : IsCompact (Real.unitCube p) := by
    rw [Real.unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨R, Φ, γ, u, hΦ_mem, _, hcov, hu_mem, hu_dich, hu_nz, hmon⟩ :=
    hC.globalMonomialization_compact hdiv hcomp Set.Subset.rfl fam hfam
  -- On each chart t and face σ, every fam j (Φ t ·) has constant sign on cubeFace σ.
  have hsign_const : ∀ (t : Fin R) (σ : Fin p → Fin 5) (j : Fin (1 + (s + (p + p)))),
      (∀ y ∈ cubeFace σ, fam j (Φ t y) < 0) ∨
      (∀ y ∈ cubeFace σ, fam j (Φ t y) = 0) ∨
      (∀ y ∈ cubeFace σ, 0 < fam j (Φ t y)) := fun t σ j ↦ by
    rcases sign_const_monomial_mul_unit_cubeFace hC σ (γ t j) (hu_mem t j) (hu_dich t j)
      with hn | hz | hp
    · left; intro y hy; rw [hmon t j y (cubeFace_subset_unitCube σ hy)]; exact hn y hy
    · right; left; intro y hy; rw [hmon t j y (cubeFace_subset_unitCube σ hy)]; exact hz y hy
    · right; right; intro y hy; rw [hmon t j y (cubeFace_subset_unitCube σ hy)]; exact hp y hy
  have hle_const : ∀ (t : Fin R) (σ : Fin p → Fin 5) (j : Fin (1 + (s + (p + p))))
      {y₁ y₂ : Fin p → ℝ}, y₁ ∈ cubeFace σ → y₂ ∈ cubeFace σ →
      (fam j (Φ t y₁) ≤ 0 ↔ fam j (Φ t y₂) ≤ 0) := by
    intro t σ j y₁ y₂ hy₁ hy₂
    rcases hsign_const t σ j with hn | hz | hp
    · exact iff_of_true (hn _ hy₁).le (hn _ hy₂).le
    · exact iff_of_true (hz _ hy₁).le (hz _ hy₂).le
    · exact iff_of_false (not_le.mpr (hp _ hy₁)) (not_le.mpr (hp _ hy₂))
  have hcube_const : ∀ (t : Fin R) (σ : Fin p → Fin 5) {y₁ y₂ : Fin p → ℝ},
      y₁ ∈ cubeFace σ → y₂ ∈ cubeFace σ →
      (Φ t y₁ ∈ Real.unitCube p ↔ Φ t y₂ ∈ Real.unitCube p) := by
    intro t σ y₁ y₂ hy₁ hy₂
    simp only [Real.mem_unitCube_iff]
    refine forall_congr' fun i ↦ ?_
    have hhi := hle_const t σ (Fin.natAdd 1 (Fin.natAdd s (Fin.castAdd p i))) hy₁ hy₂
    have hlo := hle_const t σ (Fin.natAdd 1 (Fin.natAdd s (Fin.natAdd p i))) hy₁ hy₂
    simp only [fam, bdry, Fin.addCases_right, Fin.addCases_left, sub_nonpos] at hhi hlo
    refine and_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ hhi
    · linarith [hlo.mp (by linarith)]
    · linarith [hlo.mpr (by linarith)]
  have hB_const : ∀ (t : Fin R) (σ : Fin p → Fin 5) {y₁ y₂ : Fin p → ℝ},
      y₁ ∈ cubeFace σ → y₂ ∈ cubeFace σ → (Φ t y₁ ∈ B ↔ Φ t y₂ ∈ B) := by
    intro t σ y₁ y₂ hy₁ hy₂
    by_cases h1 : Φ t y₁ ∈ Real.unitCube p
    · have h2 : Φ t y₂ ∈ Real.unitCube p := (hcube_const t σ hy₁ hy₂).mp h1
      refine hdet (Φ t y₁) h1 (Φ t y₂) h2 fun j ↦ ?_
      simpa [fam, Fin.addCases_right, Fin.addCases_left] using
        hle_const t σ (Fin.natAdd 1 (Fin.castAdd (p + p) j)) hy₁ hy₂
    · have h2 : Φ t y₂ ∉ Real.unitCube p := fun h ↦ h1 ((hcube_const t σ hy₁ hy₂).mpr h)
      exact iff_of_false (fun h ↦ h1 (hB.subset_unitCube h)) (fun h ↦ h2 (hB.subset_unitCube h))
  let Pair := Fin R × (Fin p → Fin 5)
  let active : Finset Pair :=
    Finset.univ.filter fun q ↦ ∃ y ∈ cubeFace q.2, Φ q.1 y ∈ B
  let e : Fin active.card ≃ {q : Pair // q ∈ active} := active.equivFin.symm
  let k : Fin active.card → ℕ := fun r ↦ (faceOpenCoords (e r).1.2).card
  let ψ : ∀ r : Fin active.card, (Fin (k r) → ℝ) → (Fin p → ℝ) :=
    fun r w ↦ Φ (e r).1.1 (faceAffine (e r).1.2 w)
  have hactive_sub : ∀ (r : Fin active.card),
      ∀ y ∈ cubeFace (e r).1.2, Φ (e r).1.1 y ∈ B := fun r y hy ↦ by
    obtain ⟨y₀, hy₀, hBy₀⟩ := (Finset.mem_filter.mp (e r).2).2
    exact (hB_const (e r).1.1 (e r).1.2 hy₀ hy).mp hBy₀
  refine ⟨active.card, k, ψ, ?_, ?_, ?_, ?_⟩
  · intro r
    exact (Finset.card_le_univ (faceOpenCoords (e r).1.2)).trans (by simp)
  · intro hM_ne hM_zero r
    obtain ⟨y, hy⟩ := cubeFace_nonempty (e r).1.2
    have hyB : Φ (e r).1.1 y ∈ B := hactive_sub r y hy
    have hM0 : fam 0 (Φ (e r).1.1 y) = 0 := by
      rw [hfam0]; exact hM_zero _ hyB
    rw [hmon (e r).1.1 0 y (cubeFace_subset_unitCube _ hy)] at hM0
    have hu0 : u (e r).1.1 0 y ≠ 0 :=
      hu_nz 0 (by simpa [hfam0] using hM_ne) (e r).1.1 y
        (cubeFace_subset_unitCube _ hy)
    have hprod0 : (∏ i : Fin p, (y i) ^ (γ (e r).1.1 0 i)) = 0 :=
      (mul_eq_zero.mp hM0).resolve_right hu0
    obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    have hyi0 : y i = 0 := by
      by_contra hne; exact pow_ne_zero _ hne hi0
    have hσi : (e r).1.2 i = 2 := by
      have hyf : y i ∈ faceInterval ((e r).1.2 i) := hy i (Set.mem_univ i)
      generalize hc : (e r).1.2 i = c
      rw [hc] at hyf
      fin_cases c
      · simp only [faceInterval, Set.mem_singleton_iff] at hyf; linarith
      · simp only [faceInterval, Set.mem_Ioo] at hyf; linarith
      · rfl
      · simp only [faceInterval, Set.mem_Ioo] at hyf; linarith
      · simp only [faceInterval, Set.mem_singleton_iff] at hyf; linarith
    have hnot : i ∉ faceOpenCoords (e r).1.2 := by
      simp [faceOpenCoords, hσi]
    calc (faceOpenCoords (e r).1.2).card
        < (Finset.univ : Finset (Fin p)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun h ↦ hnot (h ▸ Finset.mem_univ i)⟩)
      _ = p := by simp
  · intro r
    have haff := isQuasianalyticMap_faceAffine hC (e r).1.2
    refine ⟨fun i ↦ hC.comp (hΦ_mem (e r).1.1 i) haff.1 haff.2, fun w hw ↦ ?_⟩
    -- ψ r maps openUnitCube (k r) into B ⊆ unitCube p, so its closure maps into unitCube p.
    have hcont : ContinuousOn (ψ r) (closure (openUnitCube (k r))) := by
      rw [closure_openUnitCube]
      exact continuousOn_pi.mpr fun i ↦
        hC.continuousOn_unitCube (hC.comp (hΦ_mem (e r).1.1 i) haff.1 haff.2)
    have hclosed : IsClosed (Real.unitCube p) := by
      rw [Real.unitCube_def]; exact isClosed_set_pi fun _ _ ↦ isClosed_Icc
    have himg : ψ r '' openUnitCube (k r) ⊆ Real.unitCube p := by
      rintro _ ⟨v, hv, rfl⟩
      have hfv : faceAffine (e r).1.2 v ∈ cubeFace (e r).1.2 := by
        rw [← faceAffine_image_openUnitCube]; exact ⟨v, hv, rfl⟩
      exact hB.subset_unitCube (hactive_sub r _ hfv)
    have hw_cl : w ∈ closure (openUnitCube (k r)) := by rwa [closure_openUnitCube]
    have hmem_cl : ψ r w ∈ closure (ψ r '' openUnitCube (k r)) :=
      hcont.image_closure ⟨w, hw_cl, rfl⟩
    exact hclosed.closure_subset_iff.mpr himg hmem_cl
  · ext z
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hz
      obtain ⟨t, y, hy, hty⟩ := Set.mem_iUnion.mp (hcov (hB.subset_unitCube hz))
      obtain ⟨σ, hσ⟩ := mem_iUnion_cubeFace hy
      have hact : (t, σ) ∈ active :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hσ, hty.symm ▸ hz⟩
      let r := e.symm ⟨(t, σ), hact⟩
      have her : (e r).1 = (t, σ) := congrArg Subtype.val (e.apply_symm_apply _)
      have hy_img : y ∈ faceAffine σ '' openUnitCube (faceOpenCoords σ).card := by
        rwa [faceAffine_image_openUnitCube]
      rcases hy_img with ⟨w, hw, hwy⟩
      have hk_eq : k r = (faceOpenCoords σ).card := by simp [k, her]
      refine ⟨r, w ∘ Fin.cast hk_eq,
        mem_openUnitCube_iff.mpr fun i ↦ mem_openUnitCube_iff.mp hw (Fin.cast hk_eq i), ?_⟩
      dsimp only [ψ]
      have h1 : ∀ (q : Pair) (hq : (faceOpenCoords q.2).card = (faceOpenCoords σ).card),
          q = (t, σ) → Φ q.1 (faceAffine q.2 (w ∘ Fin.cast hq)) = Φ t (faceAffine σ w) := by
        rintro _ hq rfl; rfl
      rw [h1 (e r).1 hk_eq her, hwy, hty]
    · rintro ⟨r, w, hw, rfl⟩
      have hfv : faceAffine (e r).1.2 w ∈ cubeFace (e r).1.2 := by
        rw [← faceAffine_image_openUnitCube]; exact ⟨w, hw, rfl⟩
      exact hactive_sub r _ hfv

/-- **Open-cube parametrization of any `IsCompactQF` set**. -/
theorem parametrization_of_isCompactQF (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) {p : ℕ} {B : Set (Fin p → ℝ)} (hB : IsCompactQF C B) :
    ∃ (R : ℕ) (k : Fin R → ℕ) (ψ : ∀ r : Fin R, (Fin (k r) → ℝ) → (Fin p → ℝ)),
      (∀ r, k r ≤ p) ∧ (∀ r, IsQuasianalyticMap C (ψ r)) ∧
      B = ⋃ r : Fin R, ψ r '' openUnitCube (k r) := by
  obtain ⟨R, k, ψ, hle, _, hmap, heq⟩ :=
    parametrization_of_isCompactQF_aux hC hdiv hB (fun _ ↦ 0) (hC.const p 0)
  exact ⟨R, k, ψ, hle, hmap, heq⟩

/-- **Dimension-dropping open-cube parametrization** for `IsCompactQF` subsets contained in the
zero locus of a nonzero quasianalytic function `M ∈ C p`. -/
theorem parametrization_of_isCompactQF_zeroLocus (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) {p : ℕ} {B : Set (Fin p → ℝ)} (hB : IsCompactQF C B)
    {M : (Fin p → ℝ) → ℝ} (hM : M ∈ C p) (hM_ne : ∃ x ∈ Real.unitCube p, M x ≠ 0)
    (hB_zero : ∀ z ∈ B, M z = 0) :
    ∃ (R : ℕ) (k : Fin R → ℕ) (ψ : ∀ r : Fin R, (Fin (k r) → ℝ) → (Fin p → ℝ)),
      (∀ r, k r < p) ∧ (∀ r, IsQuasianalyticMap C (ψ r)) ∧
      B = ⋃ r : Fin R, ψ r '' openUnitCube (k r) := by
  obtain ⟨R, k, ψ, _, hlt, hmap, heq⟩ :=
    parametrization_of_isCompactQF_aux hC hdiv hB M hM
  exact ⟨R, k, ψ, hlt hM_ne hB_zero, hmap, heq⟩

end IsQuasianalyticClass

end Real
