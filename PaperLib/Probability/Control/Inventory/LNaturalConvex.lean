module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# L-Natural Convexity, Partial Minimization, Topkis Monotonicity, and Shift Inequalities

Foundations for L-natural convexity on `Fin L → ℝ` and on `{u : Fin L → ℝ | Monotone u}` for
multi-echelon and lost-sales inventory models: constant and tail-shift helpers, lattice/shift
closure of the monotone cone, `PaperLib.ProbabilityTheory.IsLNaturallyConvex` with algebraic and
Bochner integral closure, preservation under partial minimization (`Fin.snoc` and right-hand
constant shifts), Topkis monotonicity and sensitivity of
`PaperLib.ProbabilityTheory.leftmostTailMinimizer`, finite-difference shift inequalities, and
concrete `Fin 2 → ℝ` witnesses.

## Main declarations

- `PaperLib.ProbabilityTheory.constVec`, `PaperLib.ProbabilityTheory.tailShiftMask`,
  `PaperLib.ProbabilityTheory.monotone_inf`, `PaperLib.ProbabilityTheory.monotone_sup`,
  `PaperLib.ProbabilityTheory.monotone_add_smul_single_last`,
  `PaperLib.ProbabilityTheory.convex_monotone`.
- `PaperLib.ProbabilityTheory.IsLNaturallyConvex` and closure under `const`, `add`, `smul`,
  `of_coord_convex`, `of_coord_sub_convex`, `comp_tail`, `integral`, `integral_monotone`,
  `iInf_snoc`, and `iInf_sub_const_right`.
- `PaperLib.ProbabilityTheory.leftmostTailMinimizer`,
  `PaperLib.ProbabilityTheory.leftmostTailMinimizer_mem`,
  `PaperLib.ProbabilityTheory.monotoneOn_leftmostTailMinimizer`,
  `PaperLib.ProbabilityTheory.leftmostTailMinimizer_add_const_le`.
- `PaperLib.ProbabilityTheory.IsLNaturallyConvex.tailShiftMask_sub_le_add_constVec`,
  `PaperLib.ProbabilityTheory.IsLNaturallyConvex.tailShiftMask_sub_le_add_single_last`,
  `PaperLib.ProbabilityTheory.exists_isLNaturallyConvex_fin_two`,
  `PaperLib.ProbabilityTheory.exists_not_isLNaturallyConvex_fin_two`.
-/

public section

noncomputable section

open Filter MeasureTheory Set

namespace PaperLib.ProbabilityTheory

/-! ### 1. Lattice and Shift Helpers on `Fin L → ℝ` -/

section LatticeAndShiftHelpers

/-- Constant vector `c` in `Fin L → ℝ`. -/
def constVec (L : ℕ) (c : ℝ) : Fin L → ℝ := fun _ ↦ c

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.constVec`. -/
lemma constVec_def (L : ℕ) (c : ℝ) : constVec L c = fun _ ↦ c := by rfl

/-- Coordinate evaluation of `PaperLib.ProbabilityTheory.constVec`. -/
@[simp, grind =] lemma constVec_apply (L : ℕ) (c : ℝ) (i : Fin L) : constVec L c i = c := by rfl

/-- `constVec L 0` equals the zero vector. -/
@[simp] lemma constVec_zero (L : ℕ) : constVec L 0 = 0 := by rfl

/-- `Fin.tail` of `constVec (L + 1) c` is `constVec L c`. -/
@[simp] lemma tail_constVec (L : ℕ) (c : ℝ) : Fin.tail (constVec (L + 1) c) = constVec L c := by
  rfl

/-- `Fin.snoc` of `constVec L c` with `c` is `constVec (L + 1) c`. -/
@[simp] lemma snoc_constVec (L : ℕ) (c : ℝ) : Fin.snoc (constVec L c) c = constVec (L + 1) c := by
  ext i; cases i using Fin.lastCases <;> simp

/-- Indicator vector of `{i : Fin L | j ≤ i}` in `Fin L → ℝ`. -/
def tailShiftMask (L : ℕ) (j : Fin L) : Fin L → ℝ := fun i ↦ if j ≤ i then 1 else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.tailShiftMask`. -/
lemma tailShiftMask_def (L : ℕ) (j : Fin L) :
    tailShiftMask L j = fun i ↦ if j ≤ i then 1 else 0 := by rfl

/-- Coordinate evaluation of `PaperLib.ProbabilityTheory.tailShiftMask`. -/
@[simp, grind =] lemma tailShiftMask_apply (L : ℕ) (j i : Fin L) :
    tailShiftMask L j i = if j ≤ i then 1 else 0 := by rfl

/-- The `0`-th tail shift mask equals `constVec (L + 1) 1`. -/
lemma tailShiftMask_zero (L : ℕ) : tailShiftMask (L + 1) 0 = constVec (L + 1) 1 := by ext i; simp

/-- The last tail shift mask equals `Pi.single (Fin.last L) 1`. -/
lemma tailShiftMask_last (L : ℕ) :
    tailShiftMask (L + 1) (Fin.last L) = Pi.single (Fin.last L) 1 := by
  classical
  ext i
  by_cases hi : i = Fin.last L
  · subst hi; simp
  · simp [hi, not_le.mpr (lt_of_le_of_ne (Fin.le_last i) hi)]

/-- `tailShiftMask L j` is monotone in the coordinate index. -/
lemma monotone_tailShiftMask (L : ℕ) (j : Fin L) : Monotone (tailShiftMask L j) := by
  intro i₁ i₂ hle
  by_cases h₁ : j ≤ i₁
  · simp [h₁, h₁.trans hle]
  · by_cases h₂ : j ≤ i₂ <;> simp [h₁, h₂]

/-- Pointwise infimum of two monotone vectors in `Fin L → ℝ` is monotone. -/
lemma monotone_inf {L : ℕ} {u v : Fin L → ℝ} (hu : Monotone u) (hv : Monotone v) :
    Monotone (u ⊓ v) := hu.inf hv

/-- Pointwise supremum of two monotone vectors in `Fin L → ℝ` is monotone. -/
lemma monotone_sup {L : ℕ} {u v : Fin L → ℝ} (hu : Monotone u) (hv : Monotone v) :
    Monotone (u ⊔ v) := hu.sup hv

/-- Subtracting a constant vector preserves monotonicity on `Fin L → ℝ`. -/
lemma monotone_sub_constVec {L : ℕ} {u : Fin L → ℝ} (hu : Monotone u) (c : ℝ) :
    Monotone (u - constVec L c) := fun _ _ hle ↦ sub_le_sub_right (hu hle) c

/-- Adding a constant vector preserves monotonicity on `Fin L → ℝ`. -/
lemma monotone_add_constVec {L : ℕ} {u : Fin L → ℝ} (hu : Monotone u) (c : ℝ) :
    Monotone (u + constVec L c) := fun _ _ hle ↦ add_le_add_left (hu hle) c

/-- Adding a nonnegative multiple of `tailShiftMask L j` preserves monotonicity on `Fin L → ℝ`. -/
lemma monotone_add_smul_tailShiftMask {L : ℕ} {u : Fin L → ℝ} (hu : Monotone u) (j : Fin L)
    {ε : ℝ} (hε : 0 ≤ ε) : Monotone (u + ε • tailShiftMask L j) :=
  hu.add ((monotone_tailShiftMask L j).const_smul hε)

/-- Adding a nonnegative multiple of `Pi.single (Fin.last L) 1` preserves monotonicity. -/
lemma monotone_add_smul_single_last {L : ℕ} {u : Fin (L + 1) → ℝ} (hu : Monotone u) {δ : ℝ}
    (hδ : 0 ≤ δ) : Monotone (u + δ • Pi.single (Fin.last L) 1) := by
  simpa only [← tailShiftMask_last] using monotone_add_smul_tailShiftMask hu (Fin.last L) hδ

/-- The cone `{u : Fin L → ℝ | Monotone u}` of monotone vectors is convex. -/
lemma convex_monotone (L : ℕ) : Convex ℝ {u : Fin L → ℝ | Monotone u} := by
  intro u hu v hv a b ha hb _ i j hij
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; gcongr; exacts [hu hij, hv hij]

/-- `Fin.tail` preserves monotonicity on `Fin (L + 1) → ℝ`. -/
lemma monotone_tail {L : ℕ} {w : Fin (L + 1) → ℝ} (hw : Monotone w) : Monotone (Fin.tail w) :=
  fun _ _ hij ↦ hw (Fin.succ_le_succ_iff.mpr hij)

/-- Characterization of monotonicity for `Fin.snoc u v` on `Fin (L + 2) → ℝ`. -/
lemma monotone_snoc_iff {L : ℕ} {u : Fin (L + 1) → ℝ} {v : ℝ} :
    Monotone (Fin.snoc u v) ↔ Monotone u ∧ u (Fin.last L) ≤ v := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, ?_⟩, fun ⟨hu, hv⟩ i j hij ↦ ?_⟩
  · simpa using h (Fin.castSucc_le_castSucc_iff.mpr hij)
  · simpa using h (Fin.le_last (Fin.castSucc (Fin.last L)))
  · cases i using Fin.lastCases with
    | last => have hj : j = Fin.last (L + 1) := eq_top_iff.mpr hij; subst hj; rfl
    | cast i => cases j using Fin.lastCases with
      | last => simpa using (hu (Fin.le_last i)).trans hv
      | cast j => simpa using hu (Fin.castSucc_le_castSucc_iff.mp hij)

/-- Appending `v ≥ u (Fin.last L)` via `Fin.snoc` preserves monotonicity. -/
lemma monotone_snoc {L : ℕ} {u : Fin (L + 1) → ℝ} (hu : Monotone u) {v : ℝ}
    (hv : u (Fin.last L) ≤ v) : Monotone (Fin.snoc u v) := monotone_snoc_iff.mpr ⟨hu, hv⟩

private lemma snoc_combo {L : ℕ} (a b : ℝ) (u v : Fin L → ℝ) (x y : ℝ) :
    (Fin.snoc (a • u + b • v) (a * x + b * y) : Fin (L + 1) → ℝ) =
      a • Fin.snoc u x + b • Fin.snoc v y := by ext i; cases i using Fin.lastCases <;> simp

private lemma snoc_inf {L : ℕ} (u v : Fin L → ℝ) (x y : ℝ) :
    (Fin.snoc u x : Fin (L + 1) → ℝ) ⊓ Fin.snoc v y = Fin.snoc (u ⊓ v) (x ⊓ y) := by
  ext i; cases i using Fin.lastCases <;> simp

private lemma snoc_sup {L : ℕ} (u v : Fin L → ℝ) (x y : ℝ) :
    (Fin.snoc u x : Fin (L + 1) → ℝ) ⊔ Fin.snoc v y = Fin.snoc (u ⊔ v) (x ⊔ y) := by
  ext i; cases i using Fin.lastCases <;> simp

private lemma snoc_sub_constVec {L : ℕ} (u : Fin L → ℝ) (x c : ℝ) :
    (Fin.snoc u x : Fin (L + 1) → ℝ) - constVec (L + 1) c =
      Fin.snoc (u - constVec L c) (x - c) := by ext i; cases i using Fin.lastCases <;> simp

end LatticeAndShiftHelpers

/-! ### 2. L-Natural Convexity and Closure Properties -/

section LNaturalConvexDef

/-- A function `V : (Fin L → ℝ) → ℝ` is **L-naturally convex** on `S ⊆ Fin L → ℝ` if it is
convex on `S` and satisfies `V (u ⊓ v - constVec L (u₀ ⊓ v₀)) + V (u ⊔ v - constVec L (u₀ ⊔ v₀)) ≤`
`V (u - constVec L u₀) + V (v - constVec L v₀)` for all `u, v ∈ S` and `u₀, v₀ : ℝ`. -/
def IsLNaturallyConvex (L : ℕ) (S : Set (Fin L → ℝ)) (V : (Fin L → ℝ) → ℝ) : Prop :=
  ConvexOn ℝ S V ∧ ∀ (u₀ v₀ : ℝ) (u v : Fin L → ℝ), u ∈ S → v ∈ S →
    V (u ⊓ v - constVec L (u₀ ⊓ v₀)) + V (u ⊔ v - constVec L (u₀ ⊔ v₀)) ≤
      V (u - constVec L u₀) + V (v - constVec L v₀)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsLNaturallyConvex`. -/
lemma isLNaturallyConvex_def (L : ℕ) (S : Set (Fin L → ℝ)) (V : (Fin L → ℝ) → ℝ) :
    IsLNaturallyConvex L S V =
      (ConvexOn ℝ S V ∧ ∀ (u₀ v₀ : ℝ) (u v : Fin L → ℝ), u ∈ S → v ∈ S →
        V (u ⊓ v - constVec L (u₀ ⊓ v₀)) + V (u ⊔ v - constVec L (u₀ ⊔ v₀)) ≤
          V (u - constVec L u₀) + V (v - constVec L v₀)) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsLNaturallyConvex`. -/
@[grind =]
lemma isLNaturallyConvex_iff {L : ℕ} {S : Set (Fin L → ℝ)} {V : (Fin L → ℝ) → ℝ} :
    IsLNaturallyConvex L S V ↔
      ConvexOn ℝ S V ∧ ∀ (u₀ v₀ : ℝ) (u v : Fin L → ℝ), u ∈ S → v ∈ S →
        V (u ⊓ v - constVec L (u₀ ⊓ v₀)) + V (u ⊔ v - constVec L (u₀ ⊔ v₀)) ≤
          V (u - constVec L u₀) + V (v - constVec L v₀) := Iff.rfl

/-- An L-naturally convex function on `S` is convex on `S`. -/
lemma IsLNaturallyConvex.convexOn {L : ℕ} {S : Set (Fin L → ℝ)} {V : (Fin L → ℝ) → ℝ}
    (hV : IsLNaturallyConvex L S V) : ConvexOn ℝ S V := hV.1

/-- Taking `u₀ = v₀ = 0` yields ordinary lattice submodularity on `S`. -/
lemma IsLNaturallyConvex.submodular {L : ℕ} {S : Set (Fin L → ℝ)} {V : (Fin L → ℝ) → ℝ}
    (hV : IsLNaturallyConvex L S V) {u v : Fin L → ℝ} (hu : u ∈ S) (hv : v ∈ S) :
    V (u ⊓ v) + V (u ⊔ v) ≤ V u + V v := by simpa using hV.2 0 0 u v hu hv

/-- Every constant function on a convex set `S` is L-naturally convex. -/
lemma IsLNaturallyConvex.const {L : ℕ} {S : Set (Fin L → ℝ)} (hS : Convex ℝ S) (c : ℝ) :
    IsLNaturallyConvex L S (fun _ ↦ c) := ⟨convexOn_const c hS, fun _ _ _ _ _ _ ↦ le_rfl⟩

/-- The sum of two L-naturally convex functions on `S` is L-naturally convex on `S`. -/
lemma IsLNaturallyConvex.add {L : ℕ} {S : Set (Fin L → ℝ)} {V₁ V₂ : (Fin L → ℝ) → ℝ}
    (h₁ : IsLNaturallyConvex L S V₁) (h₂ : IsLNaturallyConvex L S V₂) :
    IsLNaturallyConvex L S (fun u ↦ V₁ u + V₂ u) :=
  ⟨h₁.1.add h₂.1, fun u₀ v₀ u v hu hv ↦ by
    linarith [h₁.2 u₀ v₀ u v hu hv, h₂.2 u₀ v₀ u v hu hv]⟩

/-- A nonnegative scalar multiple of an L-naturally convex function on `S` is L-naturally convex. -/
lemma IsLNaturallyConvex.smul {L : ℕ} {S : Set (Fin L → ℝ)} {V : (Fin L → ℝ) → ℝ}
    (hV : IsLNaturallyConvex L S V) {c : ℝ} (hc : 0 ≤ c) :
    IsLNaturallyConvex L S (fun u ↦ c * V u) :=
  ⟨hV.1.smul hc, fun u₀ v₀ u v hu hv ↦ by
    linarith [mul_le_mul_of_nonneg_left (hV.2 u₀ v₀ u v hu hv) hc]⟩

private lemma convexOn_add_le_of_Icc {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {a b x₁ x₂ : ℝ} (ha₁ : a ≤ x₁) (hx₁b : x₁ ≤ b) (ha₂ : a ≤ x₂) (hx₂b : x₂ ≤ b)
    (hsum : x₁ + x₂ = a + b) : f x₁ + f x₂ ≤ f a + f b := by
  rcases eq_or_lt_of_le (ha₁.trans hx₁b) with rfl | hab
  · rw [le_antisymm hx₁b ha₁, le_antisymm hx₂b ha₂]
  · have hpos : 0 < b - a := sub_pos.mpr hab
    let t : ℝ := (x₁ - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha₁) hpos.le
    have ht1 : 0 ≤ 1 - t := by linarith [(div_le_one hpos).mpr (sub_le_sub_right hx₁b a)]
    have hx₁_eq : (1 - t) • a + t • b = x₁ := by
      simp only [smul_eq_mul, t]; field_simp; ring
    have hx₂_eq : t • a + (1 - t) • b = x₂ := by
      rw [show x₂ = a + b - x₁ by linarith]; simp only [smul_eq_mul, t]; field_simp; ring
    have h1 := hf.2 (mem_univ a) (mem_univ b) ht1 ht0 (by ring)
    have h2 := hf.2 (mem_univ a) (mem_univ b) ht0 ht1 (by ring)
    rw [hx₁_eq] at h1; rw [hx₂_eq] at h2; simp only [smul_eq_mul] at h1 h2; linarith

private lemma convexOn_min_sub_min_add_max_sub_max_le {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (x y u₀ v₀ : ℝ) :
    f (x ⊓ y - u₀ ⊓ v₀) + f (x ⊔ y - u₀ ⊔ v₀) ≤ f (x - u₀) + f (y - v₀) := by
  rcases le_total x y with hxy | hyx <;> rcases le_total u₀ v₀ with huv | hvu
  · simp [min_eq_left hxy, max_eq_right hxy, min_eq_left huv, max_eq_right huv]
  · simp only [min_eq_left hxy, max_eq_right hxy, min_eq_right hvu, max_eq_left hvu]
    exact convexOn_add_le_of_Icc hf (sub_le_sub_left hvu x) (sub_le_sub_right hxy v₀)
      (sub_le_sub_right hxy u₀) (sub_le_sub_left hvu y) (by ring)
  · simp only [min_eq_right hyx, max_eq_left hyx, min_eq_left huv, max_eq_right huv]
    linarith [convexOn_add_le_of_Icc hf (sub_le_sub_left huv y) (sub_le_sub_right hyx u₀)
      (sub_le_sub_right hyx v₀) (sub_le_sub_left huv x) (by ring)]
  · simp only [min_eq_right hyx, max_eq_left hyx, min_eq_right hvu, max_eq_left hvu]; linarith

/-- Any univariate convex function evaluated at a single coordinate `i : Fin L` is L-naturally
convex on `{u : Fin L → ℝ | Monotone u}`. -/
lemma IsLNaturallyConvex.of_coord_convex {L : ℕ} {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (i : Fin L) : IsLNaturallyConvex L {u : Fin L → ℝ | Monotone u} (fun u ↦ f (u i)) := by
  refine ⟨⟨convex_monotone L, fun u _ v _ a b ha hb hab ↦ ?_⟩, fun u₀ v₀ u v _ _ ↦ ?_⟩
  · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      hf.2 (mem_univ (u i)) (mem_univ (v i)) ha hb hab
  · simpa only [Pi.sub_apply, Pi.inf_apply, Pi.sup_apply, constVec_apply] using
      convexOn_min_sub_min_add_max_sub_max_le hf (u i) (v i) u₀ v₀

/-- Any univariate convex function evaluated at `u j - u i` is L-naturally convex on
`{u : Fin L → ℝ | Monotone u}`. -/
lemma IsLNaturallyConvex.of_coord_sub_convex {L : ℕ} {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (i j : Fin L) :
    IsLNaturallyConvex L {u : Fin L → ℝ | Monotone u} (fun u ↦ f (u j - u i)) := by
  refine ⟨⟨convex_monotone L, fun u _ v _ a b ha hb hab ↦ ?_⟩, fun u₀ v₀ u v _ _ ↦ ?_⟩
  · dsimp only
    rw [show (a • u + b • v) j - (a • u + b • v) i = a • (u j - u i) + b • (v j - v i) by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
    simpa only [smul_eq_mul] using hf.2 (mem_univ (u j - u i)) (mem_univ (v j - v i)) ha hb hab
  · simp only [Pi.sub_apply, Pi.inf_apply, Pi.sup_apply, constVec_apply, sub_sub_sub_cancel_right]
    exact convexOn_min_sub_min_add_max_sub_max_le hf (u j) (v j) (u i) (v i)

/-- Precomposing an L-naturally convex function on `{u | Monotone u}` with `Fin.tail` preserves
L-natural convexity on `{w : Fin (L + 1) → ℝ | Monotone w}`. -/
lemma IsLNaturallyConvex.comp_tail {L : ℕ} {V : (Fin L → ℝ) → ℝ}
    (hV : IsLNaturallyConvex L {u | Monotone u} V) :
    IsLNaturallyConvex (L + 1) {w | Monotone w} (fun w ↦ V (Fin.tail w)) :=
  ⟨⟨convex_monotone (L + 1), fun _ hw₁ _ hw₂ _ _ ha hb hab ↦
      hV.1.2 (monotone_tail hw₁) (monotone_tail hw₂) ha hb hab⟩,
    fun u₀ v₀ _ _ hw₁ hw₂ ↦
      hV.2 u₀ v₀ _ _ (monotone_tail hw₁) (monotone_tail hw₂)⟩

private lemma isLNaturallyConvex_integral_of_closed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ} {S : Set (Fin L → ℝ)} (hS : Convex ℝ S) {F : Ω → (Fin L → ℝ) → ℝ}
    (hF : ∀ᵐ ω ∂μ, IsLNaturallyConvex L S (F ω)) (hInt_S : ∀ u ∈ S, Integrable (fun ω ↦ F ω u) μ)
    (hInt_shift : ∀ u ∈ S, ∀ v ∈ S, ∀ u₀ v₀ : ℝ,
      Integrable (fun ω ↦ F ω (u - constVec L u₀)) μ ∧
      Integrable (fun ω ↦ F ω (v - constVec L v₀)) μ ∧
      Integrable (fun ω ↦ F ω (u ⊓ v - constVec L (u₀ ⊓ v₀))) μ ∧
      Integrable (fun ω ↦ F ω (u ⊔ v - constVec L (u₀ ⊔ v₀))) μ) :
    IsLNaturallyConvex L S (fun u ↦ ∫ ω, F ω u ∂μ) := by
  refine ⟨⟨hS, fun u hu v hv a b ha hb hab ↦ ?_⟩, fun u₀ v₀ u v hu hv ↦ ?_⟩
  · dsimp only
    have hle := integral_mono_ae (hInt_S _ (hS hu hv ha hb hab))
      ((hInt_S u hu).const_mul a |>.add ((hInt_S v hv).const_mul b))
      (hF.mono fun ω hω ↦ hω.1.2 hu hv ha hb hab)
    simpa only [Pi.add_apply,
      integral_add ((hInt_S u hu).const_mul a) ((hInt_S v hv).const_mul b),
      integral_const_mul, smul_eq_mul] using hle
  · dsimp only
    obtain ⟨h1, h2, h3, h4⟩ := hInt_shift u hu v hv u₀ v₀
    have hle := integral_mono_ae (h3.add h4) (h1.add h2)
      (hF.mono fun ω hω ↦ hω.2 u₀ v₀ u v hu hv)
    simpa only [Pi.add_apply, integral_add h3 h4, integral_add h1 h2] using hle

/-- Bochner integration preserves L-natural convexity on any convex set `S`. -/
lemma IsLNaturallyConvex.integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ} {S : Set (Fin L → ℝ)} (hS : Convex ℝ S) {F : Ω → (Fin L → ℝ) → ℝ}
    (hF : ∀ᵐ ω ∂μ, IsLNaturallyConvex L S (F ω))
    (hInt : ∀ u : Fin L → ℝ, Integrable (fun ω ↦ F ω u) μ) :
    IsLNaturallyConvex L S (fun u ↦ ∫ ω, F ω u ∂μ) :=
  isLNaturallyConvex_integral_of_closed hS hF (fun u _ ↦ hInt u)
    fun _ _ _ _ _ _ ↦ ⟨hInt _, hInt _, hInt _, hInt _⟩

/-- Bochner integration preserves L-natural convexity on `{u : Fin L → ℝ | Monotone u}` when
integrability holds on monotone vectors. -/
lemma IsLNaturallyConvex.integral_monotone {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ} {F : Ω → (Fin L → ℝ) → ℝ}
    (hF : ∀ᵐ ω ∂μ, IsLNaturallyConvex L {u | Monotone u} (F ω))
    (hInt : ∀ u : Fin L → ℝ, Monotone u → Integrable (fun ω ↦ F ω u) μ) :
    IsLNaturallyConvex L {u | Monotone u} (fun u ↦ ∫ ω, F ω u ∂μ) :=
  isLNaturallyConvex_integral_of_closed (convex_monotone L) hF hInt
    fun _ hu _ hv u₀ v₀ ↦
      ⟨hInt _ (monotone_sub_constVec hu u₀), hInt _ (monotone_sub_constVec hv v₀),
       hInt _ (monotone_sub_constVec (monotone_inf hu hv) (u₀ ⊓ v₀)),
       hInt _ (monotone_sub_constVec (monotone_sup hu hv) (u₀ ⊔ v₀))⟩

end LNaturalConvexDef

/-! ### 3. Preservation under Partial Minimization -/

section PartialMinimization

private lemma csInf_image_eq_of_isMin {α : Type*} (s : Set α) (f : α → ℝ) {x₀ : α}
    (hx₀ : x₀ ∈ s) (hmin : ∀ x ∈ s, f x₀ ≤ f x) : sInf (f '' s) = f x₀ :=
  le_antisymm (csInf_le ⟨f x₀, forall_mem_image.2 hmin⟩ (mem_image_of_mem f hx₀))
    (le_csInf (Nonempty.image f ⟨x₀, hx₀⟩) (forall_mem_image.2 hmin))

private lemma csInf_image_le_of_exists_min {α : Type*} (s : Set α) (f : α → ℝ)
    (hmin : ∃ x₀ ∈ s, ∀ x ∈ s, f x₀ ≤ f x) {y : α} (hy : y ∈ s) :
    sInf (f '' s) ≤ f y := by
  obtain ⟨x₀, hx₀, hx₀_min⟩ := hmin
  rw [csInf_image_eq_of_isMin s f hx₀ hx₀_min]
  exact hx₀_min y hy

/-- Partial minimization of an `(L + 2)`-dimensional L-naturally convex function `G` over
`v ≥ u (Fin.last L)` preserves L-natural convexity on `{u : Fin (L + 1) → ℝ | Monotone u}`. -/
theorem IsLNaturallyConvex.iInf_snoc {L : ℕ} {G : (Fin (L + 2) → ℝ) → ℝ}
    (hG : IsLNaturallyConvex (L + 2) {w | Monotone w} G)
    (hmin : ∀ u : Fin (L + 1) → ℝ, Monotone u →
      ∃ v ∈ Set.Ici (u (Fin.last L)),
        ∀ w ∈ Set.Ici (u (Fin.last L)), G (Fin.snoc u v) ≤ G (Fin.snoc u w)) :
    IsLNaturallyConvex (L + 1) {u | Monotone u}
      (fun u ↦ sInf ((fun v ↦ G (Fin.snoc u v)) '' Set.Ici (u (Fin.last L)))) := by
  refine ⟨⟨convex_monotone (L + 1), fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩, ?_⟩
  · dsimp only
    obtain ⟨v₁, hv₁_mem, hv₁_min⟩ := hmin u₁ hu₁
    obtain ⟨v₂, hv₂_mem, hv₂_min⟩ := hmin u₂ hu₂
    let u := a • u₁ + b • u₂
    have hv_mem : a * v₁ + b * v₂ ∈ Set.Ici (u (Fin.last L)) := by
      change u (Fin.last L) ≤ a * v₁ + b * v₂
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hv₁_mem ha) (mul_le_mul_of_nonneg_left hv₂_mem hb)
    have hle := csInf_image_le_of_exists_min (Set.Ici (u (Fin.last L)))
      (fun v ↦ G (Fin.snoc u v)) (hmin u (convex_monotone (L + 1) hu₁ hu₂ ha hb hab)) hv_mem
    rw [snoc_combo] at hle
    have hconv := hG.1.2 (monotone_snoc hu₁ hv₁_mem) (monotone_snoc hu₂ hv₂_mem) ha hb hab
    rw [csInf_image_eq_of_isMin _ (fun v ↦ G (Fin.snoc u₁ v)) hv₁_mem hv₁_min,
      csInf_image_eq_of_isMin _ (fun v ↦ G (Fin.snoc u₂ v)) hv₂_mem hv₂_min]
    exact hle.trans (by simpa only [smul_eq_mul] using hconv)
  · intro u₀ v₀ u v hu hv
    dsimp only
    let x := u - constVec (L + 1) u₀; let y := v - constVec (L + 1) v₀
    obtain ⟨a, ha_mem, ha_min⟩ := hmin x (monotone_sub_constVec hu u₀)
    obtain ⟨b, hb_mem, hb_min⟩ := hmin y (monotone_sub_constVec hv v₀)
    have ha' : u (Fin.last L) ≤ a + u₀ := by linarith [show u (Fin.last L) - u₀ ≤ a from ha_mem]
    have hb' : v (Fin.last L) ≤ b + v₀ := by linarith [show v (Fin.last L) - v₀ ≤ b from hb_mem]
    have hinf_le := csInf_image_le_of_exists_min
      (Set.Ici ((u ⊓ v - constVec (L + 1) (u₀ ⊓ v₀)) (Fin.last L)))
      (fun v' ↦ G (Fin.snoc (u ⊓ v - constVec (L + 1) (u₀ ⊓ v₀)) v'))
      (hmin _ (monotone_sub_constVec (monotone_inf hu hv) (u₀ ⊓ v₀)))
      (sub_le_sub_right (inf_le_inf ha' hb') (u₀ ⊓ v₀))
    have hsup_le := csInf_image_le_of_exists_min
      (Set.Ici ((u ⊔ v - constVec (L + 1) (u₀ ⊔ v₀)) (Fin.last L)))
      (fun v' ↦ G (Fin.snoc (u ⊔ v - constVec (L + 1) (u₀ ⊔ v₀)) v'))
      (hmin _ (monotone_sub_constVec (monotone_sup hu hv) (u₀ ⊔ v₀)))
      (sub_le_sub_right (sup_le_sup ha' hb') (u₀ ⊔ v₀))
    have hG_ineq := hG.2 u₀ v₀ (Fin.snoc u (a + u₀)) (Fin.snoc v (b + v₀))
      (monotone_snoc hu ha') (monotone_snoc hv hb')
    rw [snoc_inf, snoc_sub_constVec, snoc_sup, snoc_sub_constVec,
      snoc_sub_constVec, snoc_sub_constVec] at hG_ineq
    simp only [add_sub_cancel_right] at hG_ineq
    rw [csInf_image_eq_of_isMin _ (fun w ↦ G (Fin.snoc x w)) ha_mem ha_min,
      csInf_image_eq_of_isMin _ (fun w ↦ G (Fin.snoc y w)) hb_mem hb_min]
    linarith

/-- Partial minimization over `u₀ ∈ Set.Iic D` of `g (w 0 - u₀) + γ * V (Fin.tail w - constVec
(L + 1) u₀)` preserves L-natural convexity on `{w : Fin (L + 2) → ℝ | Monotone w}` whenever
`g` is convex on `ℝ`, `V` is L-naturally convex on monotone vectors, and `0 ≤ γ`. -/
theorem IsLNaturallyConvex.iInf_sub_const_right {L : ℕ} {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {V : (Fin (L + 1) → ℝ) → ℝ} (hV : IsLNaturallyConvex (L + 1) {u | Monotone u} V)
    {γ : ℝ} (hγ : 0 ≤ γ) (D : ℝ)
    (hmin : ∀ w : Fin (L + 2) → ℝ, Monotone w →
      ∃ u₀ ∈ Set.Iic D, ∀ u₁ ∈ Set.Iic D,
        g (w 0 - u₀) + γ * V (Fin.tail w - constVec (L + 1) u₀) ≤
          g (w 0 - u₁) + γ * V (Fin.tail w - constVec (L + 1) u₁)) :
    IsLNaturallyConvex (L + 2) {w | Monotone w}
      (fun w ↦ sInf ((fun u₀ ↦ g (w 0 - u₀) + γ * V (Fin.tail w - constVec (L + 1) u₀)) ''
        Set.Iic D)) := by
  let obj (w : Fin (L + 2) → ℝ) (u₀ : ℝ) : ℝ :=
    g (w 0 - u₀) + γ * V (Fin.tail w - constVec (L + 1) u₀)
  refine ⟨⟨convex_monotone (L + 2), fun w₁ hw₁ w₂ hw₂ α β hα hβ hαβ ↦ ?_⟩, ?_⟩
  · dsimp only
    obtain ⟨a, ha_mem, ha_min⟩ := hmin w₁ hw₁
    obtain ⟨b, hb_mem, hb_min⟩ := hmin w₂ hw₂
    let w := α • w₁ + β • w₂
    have hle := csInf_image_le_of_exists_min (Set.Iic D) (obj w)
      (hmin w (convex_monotone (L + 2) hw₁ hw₂ hα hβ hαβ))
      (convex_Iic D ha_mem hb_mem hα hβ hαβ)
    have hg_le : g (w 0 - (α * a + β * b)) ≤ α * g (w₁ 0 - a) + β * g (w₂ 0 - b) := by
      rw [show w 0 - (α * a + β * b) = α • (w₁ 0 - a) + β • (w₂ 0 - b) by
        simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
      simpa only [smul_eq_mul] using hg.2 (mem_univ (w₁ 0 - a)) (mem_univ (w₂ 0 - b)) hα hβ hαβ
    have hV_le : V (Fin.tail w - constVec (L + 1) (α * a + β * b)) ≤
        α * V (Fin.tail w₁ - constVec (L + 1) a) + β * V (Fin.tail w₂ - constVec (L + 1) b) := by
      rw [show Fin.tail w - constVec (L + 1) (α * a + β * b) =
          α • (Fin.tail w₁ - constVec (L + 1) a) + β • (Fin.tail w₂ - constVec (L + 1) b) by
        ext i; simp only [w, Fin.tail, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, constVec_apply,
          smul_eq_mul]; ring]
      exact hV.1.2 (monotone_sub_constVec (monotone_tail hw₁) a)
        (monotone_sub_constVec (monotone_tail hw₂) b) hα hβ hαβ
    rw [csInf_image_eq_of_isMin (Set.Iic D) (obj w₁) ha_mem ha_min,
      csInf_image_eq_of_isMin (Set.Iic D) (obj w₂) hb_mem hb_min]
    have hV_scaled := mul_le_mul_of_nonneg_left hV_le hγ
    dsimp only [obj] at hle ⊢; simp only [smul_eq_mul] at hle ⊢; linarith
  · intro c₀ d₀ w₁ w₂ hw₁ hw₂; dsimp only
    let x₁ := w₁ - constVec (L + 2) c₀; let x₂ := w₂ - constVec (L + 2) d₀
    obtain ⟨a, ha_mem, ha_min⟩ := hmin x₁ (monotone_sub_constVec hw₁ c₀)
    obtain ⟨b, hb_mem, hb_min⟩ := hmin x₂ (monotone_sub_constVec hw₂ d₀)
    let a' := a + c₀; let b' := b + d₀
    have hinf_mem : a' ⊓ b' - c₀ ⊓ d₀ ∈ Set.Iic D := by
      change a' ⊓ b' - c₀ ⊓ d₀ ≤ D
      rcases le_total c₀ d₀ with hcd | hdc
      · rw [min_eq_left hcd]; linarith [show a ≤ D from ha_mem, min_le_left a' b']
      · rw [min_eq_right hdc]; linarith [show b ≤ D from hb_mem, min_le_right a' b']
    have hsup_mem : a' ⊔ b' - c₀ ⊔ d₀ ∈ Set.Iic D := by
      change a' ⊔ b' - c₀ ⊔ d₀ ≤ D
      have h1 : a' ≤ D + c₀ ⊔ d₀ := by
        linarith [show a ≤ D from ha_mem, le_sup_left (a := c₀) (b := d₀)]
      have h2 : b' ≤ D + c₀ ⊔ d₀ := by
        linarith [show b ≤ D from hb_mem, le_sup_right (a := c₀) (b := d₀)]
      linarith [sup_le h1 h2]
    have hinf_le := csInf_image_le_of_exists_min (Set.Iic D)
      (obj (w₁ ⊓ w₂ - constVec (L + 2) (c₀ ⊓ d₀)))
      (hmin _ (monotone_sub_constVec (monotone_inf hw₁ hw₂) (c₀ ⊓ d₀))) hinf_mem
    have hsup_le := csInf_image_le_of_exists_min (Set.Iic D)
      (obj (w₁ ⊔ w₂ - constVec (L + 2) (c₀ ⊔ d₀)))
      (hmin _ (monotone_sub_constVec (monotone_sup hw₁ hw₂) (c₀ ⊔ d₀))) hsup_mem
    have hshift (w : Fin (L + 2) → ℝ) (c u₀ : ℝ) :
        obj (w - constVec (L + 2) c) (u₀ - c) = obj w u₀ := by
      have h0 : (w - constVec (L + 2) c) 0 - (u₀ - c) = w 0 - u₀ := by simp
      have ht : Fin.tail (w - constVec (L + 2) c) - constVec (L + 1) (u₀ - c) =
          Fin.tail w - constVec (L + 1) u₀ := by ext i; simp [Fin.tail]
      simp only [obj, h0, ht]
    have h1 := hshift (w₁ ⊓ w₂) (c₀ ⊓ d₀) (a' ⊓ b')
    have h2 := hshift (w₁ ⊔ w₂) (c₀ ⊔ d₀) (a' ⊔ b')
    have ha_shift : obj x₁ a = obj w₁ a' := by
      simpa only [a', add_sub_cancel_right] using hshift w₁ c₀ a'
    have hb_shift : obj x₂ b = obj w₂ b' := by
      simpa only [b', add_sub_cancel_right] using hshift w₂ d₀ b'
    have hg_ineq := convexOn_min_sub_min_add_max_sub_max_le hg (w₁ 0) (w₂ 0) a' b'
    have hV_scaled := mul_le_mul_of_nonneg_left
      (hV.2 a' b' (Fin.tail w₁) (Fin.tail w₂) (monotone_tail hw₁) (monotone_tail hw₂)) hγ
    have htail_inf : Fin.tail (w₁ ⊓ w₂) = Fin.tail w₁ ⊓ Fin.tail w₂ := rfl
    have htail_sup : Fin.tail (w₁ ⊔ w₂) = Fin.tail w₁ ⊔ Fin.tail w₂ := rfl
    rw [csInf_image_eq_of_isMin (Set.Iic D) (obj x₁) ha_mem ha_min,
      csInf_image_eq_of_isMin (Set.Iic D) (obj x₂) hb_mem hb_min]
    have hobj_le : obj (w₁ ⊓ w₂) (a' ⊓ b') + obj (w₁ ⊔ w₂) (a' ⊔ b') ≤ obj w₁ a' + obj w₂ b' := by
      simp only [obj, Pi.inf_apply, Pi.sup_apply, htail_inf, htail_sup]; linarith
    dsimp only [obj] at hinf_le hsup_le h1 h2 ha_shift hb_shift hobj_le ⊢; linarith

end PartialMinimization

/-! ### 4. Topkis Monotonicity of the Leftmost Tail Minimizer -/

section TopkisMonotonicity

/-- Leftmost minimizer of `v ↦ G (Fin.snoc u v)` over `v ∈ Set.Ici (u (Fin.last L))`. -/
def leftmostTailMinimizer {L : ℕ} (G : (Fin (L + 2) → ℝ) → ℝ) (u : Fin (L + 1) → ℝ) : ℝ :=
  sInf {v ∈ Set.Ici (u (Fin.last L)) |
    ∀ w ∈ Set.Ici (u (Fin.last L)), G (Fin.snoc u v) ≤ G (Fin.snoc u w)}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.leftmostTailMinimizer`. -/
lemma leftmostTailMinimizer_def {L : ℕ} (G : (Fin (L + 2) → ℝ) → ℝ) (u : Fin (L + 1) → ℝ) :
    leftmostTailMinimizer G u = sInf {v ∈ Set.Ici (u (Fin.last L)) |
      ∀ w ∈ Set.Ici (u (Fin.last L)), G (Fin.snoc u v) ≤ G (Fin.snoc u w)} := by rfl

/-- Any minimizer on `Set.Ici (u (Fin.last L))` bounds `leftmostTailMinimizer G u` from above. -/
lemma leftmostTailMinimizer_le_of_isMin {L : ℕ} (G : (Fin (L + 2) → ℝ) → ℝ)
    (u : Fin (L + 1) → ℝ) {v : ℝ} (hv : v ∈ Set.Ici (u (Fin.last L)))
    (hmin : ∀ w ∈ Set.Ici (u (Fin.last L)), G (Fin.snoc u v) ≤ G (Fin.snoc u w)) :
    leftmostTailMinimizer G u ≤ v := csInf_le ⟨u (Fin.last L), fun _ hx ↦ hx.1⟩ ⟨hv, hmin⟩

/-- When `v ↦ G (Fin.snoc u v)` attains its minimum and is lower semicontinuous on
`Set.Ici (u (Fin.last L))`, `leftmostTailMinimizer G u` lies in `Set.Ici (u (Fin.last L))` and
attains the minimum. -/
theorem leftmostTailMinimizer_mem {L : ℕ} {G : (Fin (L + 2) → ℝ) → ℝ} {u : Fin (L + 1) → ℝ}
    (hmin : ∃ v ∈ Set.Ici (u (Fin.last L)),
      ∀ w ∈ Set.Ici (u (Fin.last L)), G (Fin.snoc u v) ≤ G (Fin.snoc u w))
    (hlsc : LowerSemicontinuousOn (fun v ↦ G (Fin.snoc u v)) (Set.Ici (u (Fin.last L)))) :
    leftmostTailMinimizer G u ∈ Set.Ici (u (Fin.last L)) ∧
      ∀ w ∈ Set.Ici (u (Fin.last L)),
        G (Fin.snoc u (leftmostTailMinimizer G u)) ≤ G (Fin.snoc u w) := by
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hmin
  let M : Set ℝ := {v ∈ Set.Ici (u (Fin.last L)) |
    ∀ w ∈ Set.Ici (u (Fin.last L)), G (Fin.snoc u v) ≤ G (Fin.snoc u w)}
  have hM_eq : M = Set.Ici (u (Fin.last L)) ∩
      (fun v ↦ G (Fin.snoc u v)) ⁻¹' Set.Iic (G (Fin.snoc u v₀)) := by
    ext v
    exact ⟨fun ⟨hv, h⟩ ↦ ⟨hv, h v₀ hv₀_mem⟩,
      fun ⟨hv, h⟩ ↦ ⟨hv, fun w hw ↦ le_trans h (hv₀_min w hw)⟩⟩
  obtain ⟨K, hK_closed, hK_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hlsc (G (Fin.snoc u v₀))
  have hM_closed : IsClosed M := by rw [hM_eq, hK_eq]; exact isClosed_Ici.inter hK_closed
  exact hM_closed.csInf_mem ⟨v₀, hv₀_mem, hv₀_min⟩ ⟨u (Fin.last L), fun _ hv ↦ hv.1⟩

/-- Under attainment and lower semicontinuity, `G (Fin.snoc u (leftmostTailMinimizer G u))` equals
the infimum of `G (Fin.snoc u ·)` over `Set.Ici (u (Fin.last L))`. -/
lemma snoc_leftmostTailMinimizer_eq_sInf {L : ℕ} {G : (Fin (L + 2) → ℝ) → ℝ}
    {u : Fin (L + 1) → ℝ}
    (hmin : ∃ v ∈ Set.Ici (u (Fin.last L)),
      ∀ w ∈ Set.Ici (u (Fin.last L)), G (Fin.snoc u v) ≤ G (Fin.snoc u w))
    (hlsc : LowerSemicontinuousOn (fun v ↦ G (Fin.snoc u v)) (Set.Ici (u (Fin.last L)))) :
    G (Fin.snoc u (leftmostTailMinimizer G u)) =
      sInf ((fun v ↦ G (Fin.snoc u v)) '' Set.Ici (u (Fin.last L))) := by
  obtain ⟨hmem, hmin_l⟩ := leftmostTailMinimizer_mem hmin hlsc
  exact (csInf_image_eq_of_isMin _ (fun v ↦ G (Fin.snoc u v)) hmem hmin_l).symm

/-- **Topkis monotonicity**: for an L-naturally convex function `G` on `{w | Monotone w}` with
attained lower-semicontinuous tail minima, `leftmostTailMinimizer G` is monotone on
`{u : Fin (L + 1) → ℝ | Monotone u}`. -/
theorem monotoneOn_leftmostTailMinimizer {L : ℕ} {G : (Fin (L + 2) → ℝ) → ℝ}
    (hG : IsLNaturallyConvex (L + 2) {w | Monotone w} G)
    (hmin : ∀ u : Fin (L + 1) → ℝ, Monotone u →
      ∃ v ∈ Set.Ici (u (Fin.last L)),
        ∀ w ∈ Set.Ici (u (Fin.last L)), G (Fin.snoc u v) ≤ G (Fin.snoc u w))
    (hlsc : ∀ u : Fin (L + 1) → ℝ, Monotone u →
      LowerSemicontinuousOn (fun v ↦ G (Fin.snoc u v)) (Set.Ici (u (Fin.last L)))) :
    MonotoneOn (leftmostTailMinimizer G) {u | Monotone u} := by
  intro u hu v hv huv
  obtain ⟨ha_mem, ha_min⟩ := leftmostTailMinimizer_mem (hmin u hu) (hlsc u hu)
  obtain ⟨hb_mem, hb_min⟩ := leftmostTailMinimizer_mem (hmin v hv) (hlsc v hv)
  by_contra hlt; push Not at hlt
  let a := leftmostTailMinimizer G u; let b := leftmostTailMinimizer G v
  have hstrict : G (Fin.snoc u a) < G (Fin.snoc u b) := by
    by_contra hle; push Not at hle
    have hab := leftmostTailMinimizer_le_of_isMin G u ((huv (Fin.last L)).trans hb_mem)
      fun w hw ↦ hle.trans (ha_min w hw)
    linarith
  have hv_le : G (Fin.snoc v b) ≤ G (Fin.snoc v a) := hb_min a (hb_mem.trans hlt.le)
  have hsub := hG.submodular (monotone_snoc hu ha_mem) (monotone_snoc hv hb_mem)
  have hinf_eq : (Fin.snoc u a : Fin (L + 2) → ℝ) ⊓ Fin.snoc v b = Fin.snoc u b := by
    rw [snoc_inf, inf_eq_left.mpr huv, min_eq_right hlt.le]
  have hsup_eq : (Fin.snoc u a : Fin (L + 2) → ℝ) ⊔ Fin.snoc v b = Fin.snoc v a := by
    rw [snoc_sup, sup_eq_right.mpr huv, max_eq_left hlt.le]
  rw [hinf_eq, hsup_eq] at hsub; linarith

/-- **Bounded sensitivity under constant shifts**: shifting `u` up by `z ≥ 0` increases
`leftmostTailMinimizer G` by at most `z`. -/
theorem leftmostTailMinimizer_add_const_le {L : ℕ} {G : (Fin (L + 2) → ℝ) → ℝ}
    (hG : IsLNaturallyConvex (L + 2) {w | Monotone w} G)
    (hmin : ∀ w : Fin (L + 1) → ℝ, Monotone w →
      ∃ v ∈ Set.Ici (w (Fin.last L)),
        ∀ x ∈ Set.Ici (w (Fin.last L)), G (Fin.snoc w v) ≤ G (Fin.snoc w x))
    (hlsc : ∀ w : Fin (L + 1) → ℝ, Monotone w →
      LowerSemicontinuousOn (fun v ↦ G (Fin.snoc w v)) (Set.Ici (w (Fin.last L))))
    {u : Fin (L + 1) → ℝ} (hu : Monotone u) {z : ℝ} (hz : 0 ≤ z) :
    leftmostTailMinimizer G (u + constVec (L + 1) z) ≤ leftmostTailMinimizer G u + z := by
  let uz := u + constVec (L + 1) z
  have huz : Monotone uz := monotone_add_constVec hu z
  obtain ⟨ha_mem, ha_min⟩ := leftmostTailMinimizer_mem (hmin u hu) (hlsc u hu)
  obtain ⟨hb_mem, hb_min⟩ := leftmostTailMinimizer_mem (hmin uz huz) (hlsc uz huz)
  by_contra hlt; push Not at hlt
  let a := leftmostTailMinimizer G u; let b := leftmostTailMinimizer G uz
  have hstrict : G (Fin.snoc uz b) < G (Fin.snoc uz (a + z)) := by
    by_contra hle; push Not at hle
    have hle_b := leftmostTailMinimizer_le_of_isMin G uz (add_le_add_left ha_mem z)
      fun w hw ↦ hle.trans (hb_min w hw)
    linarith
  have hu_le : G (Fin.snoc u a) ≤ G (Fin.snoc u (b - z)) := by
    refine ha_min (b - z) ?_
    change u (Fin.last L) ≤ b - z; linarith [show u (Fin.last L) ≤ a from ha_mem]
  have hineq := hG.2 0 z (Fin.snoc uz b) (Fin.snoc uz (a + z))
    (monotone_snoc huz hb_mem) (monotone_snoc huz (add_le_add_left ha_mem z))
  have hinf_eq : (Fin.snoc uz b : Fin (L + 2) → ℝ) ⊓ Fin.snoc uz (a + z) -
      constVec (L + 2) (0 ⊓ z) = Fin.snoc uz (a + z) := by
    rw [snoc_inf, inf_idem, min_eq_right hlt.le, min_eq_left hz, constVec_zero, sub_zero]
  have hsup_eq : (Fin.snoc uz b : Fin (L + 2) → ℝ) ⊔ Fin.snoc uz (a + z) -
      constVec (L + 2) (0 ⊔ z) = Fin.snoc u (b - z) := by
    rw [snoc_sup, sup_idem, max_eq_left hlt.le, max_eq_right hz, snoc_sub_constVec,
      show uz - constVec (L + 1) z = u by ext i; simp [uz]]
  have hrhs1 : Fin.snoc uz b - constVec (L + 2) 0 = Fin.snoc uz b := by rw [constVec_zero, sub_zero]
  have hrhs2 : Fin.snoc uz (a + z) - constVec (L + 2) z = Fin.snoc u a := by
    rw [snoc_sub_constVec, add_sub_cancel_right, add_sub_cancel_right]
  rw [hinf_eq, hsup_eq, hrhs1, hrhs2] at hineq; linarith

end TopkisMonotonicity

/-! ### 5. Exact Finite-Difference Shift Inequalities -/

section ShiftInequalities

/-- **Inventory shift monotonicity**: for an L-naturally convex function `V` on `{u | Monotone u}`,
the marginal difference along `tailShiftMask (L + 1) j` is nondecreasing under uniform positive
inventory shifts `u ↦ u + constVec (L + 1) I` (`0 ≤ I`). -/
theorem IsLNaturallyConvex.tailShiftMask_sub_le_add_constVec {L : ℕ}
    {V : (Fin (L + 1) → ℝ) → ℝ} (hV : IsLNaturallyConvex (L + 1) {u | Monotone u} V)
    {u : Fin (L + 1) → ℝ} (hu : Monotone u) (j : Fin (L + 1))
    {ε I : ℝ} (hε : 0 ≤ ε) (hI : 0 ≤ I) :
    V (u + ε • tailShiftMask (L + 1) j) - V u ≤
      V ((u + constVec (L + 1) I) + ε • tailShiftMask (L + 1) j) -
        V (u + constVec (L + 1) I) := by
  let w₁ := (u + constVec (L + 1) I) + ε • tailShiftMask (L + 1) j
  let w₂ := u + constVec (L + 1) I
  have hw₂_le : w₂ ≤ w₁ := fun i ↦ by
    simp only [w₁, w₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tailShiftMask_apply]
    have hmask : 0 ≤ if j ≤ i then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    linarith [mul_nonneg hε hmask]
  have hineq := hV.2 0 I w₁ w₂
    (monotone_add_smul_tailShiftMask (monotone_add_constVec hu I) j hε)
    (monotone_add_constVec hu I)
  have hinf_eq : w₁ ⊓ w₂ - constVec (L + 1) (0 ⊓ I) = w₂ := by
    rw [inf_eq_right.mpr hw₂_le, min_eq_left hI, constVec_zero, sub_zero]
  have hsup_eq : w₁ ⊔ w₂ - constVec (L + 1) (0 ⊔ I) = u + ε • tailShiftMask (L + 1) j := by
    rw [sup_eq_left.mpr hw₂_le, max_eq_right hI]
    ext i; simp only [w₁, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, constVec_apply, smul_eq_mul,
      tailShiftMask_apply]; ring
  have hrhs1 : w₁ - constVec (L + 1) 0 = w₁ := by rw [constVec_zero, sub_zero]
  have hrhs2 : w₂ - constVec (L + 1) I = u := by ext i; simp [w₂]
  rw [hinf_eq, hsup_eq, hrhs1, hrhs2] at hineq; linarith

/-- **Final-slot monotonicity**: for an L-naturally convex function `V` on `{u | Monotone u}`,
the marginal difference along `tailShiftMask (L + 1) j` is nondecreasing under nonnegative
increments `δ • Pi.single (Fin.last L) 1` in the final slot (covering in particular `Fin (L + 2)`
with `0 < j.1`). -/
theorem IsLNaturallyConvex.tailShiftMask_sub_le_add_single_last {L : ℕ}
    {V : (Fin (L + 1) → ℝ) → ℝ} (hV : IsLNaturallyConvex (L + 1) {u | Monotone u} V)
    {u : Fin (L + 1) → ℝ} (hu : Monotone u) (j : Fin (L + 1))
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    V (u + ε • tailShiftMask (L + 1) j) - V u ≤
      V ((u + δ • Pi.single (Fin.last L) 1) + ε • tailShiftMask (L + 1) j) -
        V (u + δ • Pi.single (Fin.last L) 1) := by
  have hstep1 := hV.tailShiftMask_sub_le_add_constVec hu (Fin.last L) hδ hε
  rw [tailShiftMask_last, add_right_comm u (constVec (L + 1) ε) (δ • Pi.single (Fin.last L) 1)]
    at hstep1
  let c := u + constVec (L + 1) ε
  let d := (u + δ • Pi.single (Fin.last L) 1) + ε • tailShiftMask (L + 1) j
  have hsub := hV.submodular (monotone_add_constVec hu ε)
    (monotone_add_smul_tailShiftMask (monotone_add_smul_single_last hu hδ) j hε)
  have hinf_eq : c ⊓ d = u + ε • tailShiftMask (L + 1) j := by
    classical
    ext i
    simp only [c, d, Pi.inf_apply, Pi.add_apply, Pi.smul_apply, constVec_apply, smul_eq_mul,
      tailShiftMask_apply]
    by_cases hi : i = Fin.last L
    · subst hi; simp only [Pi.single_eq_same, mul_one, Fin.le_last, ↓reduceIte]
      exact min_eq_left (by linarith)
    · simp only [Pi.single_eq_of_ne hi, mul_zero, add_zero]
      by_cases hji : j ≤ i
      · simp only [hji, ↓reduceIte, mul_one, min_self]
      · simp only [hji, ↓reduceIte, mul_zero, add_zero, min_eq_right (le_add_of_nonneg_right hε)]
  have hsup_eq : c ⊔ d = (u + δ • Pi.single (Fin.last L) 1) + constVec (L + 1) ε := by
    classical
    ext i
    simp only [c, d, Pi.sup_apply, Pi.add_apply, Pi.smul_apply, constVec_apply, smul_eq_mul,
      tailShiftMask_apply]
    by_cases hi : i = Fin.last L
    · subst hi; simp only [Pi.single_eq_same, mul_one, Fin.le_last, ↓reduceIte]
      exact max_eq_right (by linarith)
    · simp only [Pi.single_eq_of_ne hi, mul_zero, add_zero]
      by_cases hji : j ≤ i
      · simp only [hji, ↓reduceIte, mul_one, max_self]
      · simp only [hji, ↓reduceIte, mul_zero, add_zero, max_eq_left (le_add_of_nonneg_right hε)]
  rw [hinf_eq, hsup_eq] at hsub; linarith

end ShiftInequalities

/-! ### 6. Concrete Positive and Negative Witnesses on `Fin 2 → ℝ` -/

section FinTwoWitnesses

private lemma convexOn_sq : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    rw [show b = 1 - a by linarith]; ring
  simp only [smul_eq_mul]; linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- Non-degenerate positive witness on `Fin 2 → ℝ`: `(u 0) ^ 2 + (u 1 - u 0) ^ 2` is
L-naturally convex on `{u | Monotone u}`. -/
theorem exists_isLNaturallyConvex_fin_two :
    ∃ V : (Fin 2 → ℝ) → ℝ, IsLNaturallyConvex 2 {u | Monotone u} V :=
  ⟨fun u ↦ (u 0) ^ 2 + (u 1 - u 0) ^ 2,
    (IsLNaturallyConvex.of_coord_convex convexOn_sq 0).add
      (IsLNaturallyConvex.of_coord_sub_convex convexOn_sq 0 1)⟩

/-- Negative witness on `Fin 2 → ℝ`: `(2 * u 0 - u 1) ^ 2` fails L-natural convexity on
`{u | Monotone u}` despite being convex and submodular. -/
theorem exists_not_isLNaturallyConvex_fin_two :
    ∃ V : (Fin 2 → ℝ) → ℝ, ¬ IsLNaturallyConvex 2 {u | Monotone u} V := by
  let V : (Fin 2 → ℝ) → ℝ := fun u ↦ (2 * u 0 - u 1) ^ 2
  let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
  have hu : Monotone u := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [u]
  have hv : Monotone v := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [v]
  refine ⟨V, fun hV ↦ ?_⟩
  have hineq := hV.2 1 0 u v hu hv
  have hval : V (u ⊓ v - constVec 2 (1 ⊓ 0)) + V (u ⊔ v - constVec 2 (1 ⊔ 0)) = 10 := by
    simp [V, u, v]; norm_num
  have hval_rhs : V (u - constVec 2 1) + V (v - constVec 2 0) = 8 := by
    simp [V, u, v]; norm_num
  linarith

end FinTwoWitnesses

end PaperLib.ProbabilityTheory

end
