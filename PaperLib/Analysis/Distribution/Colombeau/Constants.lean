module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Generalized Constants and Asymptotic Net Classes

This module develops the Colombeau asymptotic growth predicates on real nets indexed by
`(0, 1]` (`Set.Ioc (0 : ℝ) 1`), bridges to `Asymptotics.IsBigO` along the punctured right-hand
neighborhood filter at `0`, the ring of generalized constants `GenConst 𝕜 = ℰ_M(𝕜) / 𝒩(𝕜)` over a
normed commutative ring `𝕜`, the canonical scalar embedding `constToGenConst`, and concrete
non-vacuity and separation witnesses.

## Main declarations

* Asymptotic growth predicates on `Set.Ioc (0 : ℝ) 1 → ℝ`:
  `PaperLib.Colombeau.IsModerateOrder`, `PaperLib.Colombeau.IsModerateGrowth`,
  `PaperLib.Colombeau.IsNegligibleOrder`, `PaperLib.Colombeau.IsNegligibleGrowth`,
  `PaperLib.Colombeau.IsModeratePosNet`, closure under `0`, constants, `max`, `+`, `*`,
  nonnegative scalar multiplication, pointwise comparison, and `_iff_isBigO` bridges to
  `Asymptotics.IsBigO (Filter.comap Subtype.val (𝓝[>] (0 : ℝ)))`.
* Generalized constants algebra:
  `PaperLib.Colombeau.moderateConstSubalgebra`, `PaperLib.Colombeau.ModerateConst`,
  `PaperLib.Colombeau.negligibleConstIdeal`, `PaperLib.Colombeau.GenConst`,
  `PaperLib.Colombeau.GenConst.mk`, `PaperLib.Colombeau.constToGenConst`,
  `PaperLib.Colombeau.constToGenConst_injective`, `PaperLib.Colombeau.instNontrivialGenConst`.
* Non-vacuity and separation witnesses:
  `PaperLib.Colombeau.negligible_exp_neg_inv`, `PaperLib.Colombeau.moderate_inv_not_negligible`,
  `PaperLib.Colombeau.nontrivial_genConst_real`, `PaperLib.Colombeau.nontrivial_genConst_complex`.

## References

* J. F. Colombeau, *Multiplication of Distributions*, Lecture Notes in Mathematics,
  Springer, 1992 (DOI: `10.1007/bfb0088952`, ISBN: `978-3-540-56288-7`).
* M. Grosser, M. Kunzinger, M. Oberguggenberger, R. Steinbauer, *Geometric Theory of
  Generalized Functions with Applications to General Relativity*, Springer, 2001
  (DOI: `10.1007/978-94-015-9845-3`, ISBN: `978-90-481-5880-5`).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Colombeau

/-! ### Auxiliary helpers for `(0, 1]` nets and punctured right neighborhoods -/

private lemma min_mem_Ioc {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Ioc (0 : ℝ) 1) (h₂ : η₂ ∈ Ioc (0 : ℝ) 1) :
    min η₁ η₂ ∈ Ioc (0 : ℝ) 1 :=
  ⟨lt_min h₁.1 h₂.1, (min_le_left _ _).trans h₁.2⟩

private lemma one_le_inv_Ioc (ε : Ioc (0 : ℝ) 1) : 1 ≤ (ε : ℝ)⁻¹ :=
  (one_le_inv₀ ε.2.1).mpr ε.2.2

private lemma eventually_comap_nhdsGT_iff {P : Ioc (0 : ℝ) 1 → Prop} :
    (∀ᶠ ε in Filter.comap Subtype.val (𝓝[>] (0 : ℝ)), P ε) ↔
      ∃ η ∈ Ioc (0 : ℝ) 1, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η → P ε := by
  constructor
  · intro h
    obtain ⟨b, hb, hbs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (Filter.eventually_comap.mp h)
    refine ⟨min b 1, ⟨lt_min hb zero_lt_one, min_le_right _ _⟩, fun ε hε ↦ ?_⟩
    exact hbs ⟨ε.2.1, hε.trans (min_le_left _ _)⟩ ε rfl
  · rintro ⟨η, hη, hP⟩
    refine Filter.eventually_comap.mpr (mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨η, hη.1, ?_⟩)
    intro x hx ε hε
    exact hP ε (hε.symm ▸ hx.2)

private lemma exists_bound_iff_isBigO {g w : Ioc (0 : ℝ) 1 → ℝ}
    (hg : ∀ ε, 0 ≤ g ε) (hw : ∀ ε, 0 ≤ w ε) :
    (∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η → g ε ≤ C * w ε) ↔
      g =O[Filter.comap Subtype.val (𝓝[>] (0 : ℝ))] w := by
  rw [Asymptotics.isBigO_iff]
  constructor
  · rintro ⟨C, _, η, hη, hbd⟩
    refine ⟨C, eventually_comap_nhdsGT_iff.mpr ⟨η, hη, fun ε hε ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (hg ε), Real.norm_of_nonneg (hw ε)]
    exact hbd ε hε
  · rintro ⟨C, hbd⟩
    obtain ⟨η, hη, hbd'⟩ := eventually_comap_nhdsGT_iff.mp hbd
    refine ⟨max C 0, le_max_right _ _, η, hη, fun ε hε ↦ ?_⟩
    have hε' := hbd' ε hε
    rw [Real.norm_of_nonneg (hg ε), Real.norm_of_nonneg (hw ε)] at hε'
    exact hε'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw ε))

private lemma not_isNegligible_const_pos {c : ℝ} (hc : 0 < c) :
    ¬ ∀ p : ℕ, ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1,
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η → c ≤ C * (ε : ℝ) ^ p := by
  intro h
  obtain ⟨C, hC, η, hη, hbd⟩ := h 1
  have hden : 0 < 2 * (C + 1) := by positivity
  set ε₀ : ℝ := min η (c / (2 * (C + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min hη.1 (div_pos hc hden)
  have hε₀_le_η : ε₀ ≤ η := min_le_left _ _
  have hε₀_mem : ε₀ ∈ Ioc (0 : ℝ) 1 := ⟨hε₀_pos, hε₀_le_η.trans hη.2⟩
  have hle := hbd ⟨ε₀, hε₀_mem⟩ hε₀_le_η
  simp only [pow_one] at hle
  have hmul : C * ε₀ ≤ c / 2 := by
    calc C * ε₀ ≤ (C + 1) * (c / (2 * (C + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) hε₀_pos.le (by positivity)
      _ = c / 2 := by field_simp
  linarith

/-! ### 1. Asymptotic growth predicates on `(0, 1]` nets -/

section GrowthPredicates

/-- A net `g : Set.Ioc (0 : ℝ) 1 → ℝ` has moderate growth of order `n : ℕ` if there exist
`C ≥ 0` and `η ∈ Set.Ioc (0 : ℝ) 1` such that `g ε ≤ C * (ε : ℝ)⁻¹ ^ n` for all
`ε : Set.Ioc (0 : ℝ) 1` with `(ε : ℝ) ≤ η`. -/
@[expose]
def IsModerateOrder (g : Ioc (0 : ℝ) 1 → ℝ) (n : ℕ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
    g ε ≤ C * (ε : ℝ)⁻¹ ^ n

lemma isModerateOrder_def (g : Ioc (0 : ℝ) 1 → ℝ) (n : ℕ) :
    IsModerateOrder g n = (∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1,
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η → g ε ≤ C * (ε : ℝ)⁻¹ ^ n) :=
  rfl

@[grind =]
lemma isModerateOrder_iff {g : Ioc (0 : ℝ) 1 → ℝ} {n : ℕ} :
    IsModerateOrder g n ↔ ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1,
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η → g ε ≤ C * (ε : ℝ)⁻¹ ^ n :=
  Iff.rfl

/-- A net `g : Set.Ioc (0 : ℝ) 1 → ℝ` has moderate growth if it satisfies `IsModerateOrder g n`
for some `n : ℕ`. -/
@[expose]
def IsModerateGrowth (g : Ioc (0 : ℝ) 1 → ℝ) : Prop :=
  ∃ n : ℕ, IsModerateOrder g n

lemma isModerateGrowth_def (g : Ioc (0 : ℝ) 1 → ℝ) :
    IsModerateGrowth g = ∃ n : ℕ, IsModerateOrder g n :=
  rfl

@[grind =]
lemma isModerateGrowth_iff {g : Ioc (0 : ℝ) 1 → ℝ} :
    IsModerateGrowth g ↔ ∃ n : ℕ, IsModerateOrder g n :=
  Iff.rfl

/-- A net `g : Set.Ioc (0 : ℝ) 1 → ℝ` is negligible of order `p : ℕ` if there exist `C ≥ 0` and
`η ∈ Set.Ioc (0 : ℝ) 1` such that `g ε ≤ C * (ε : ℝ) ^ p` for all `ε : Set.Ioc (0 : ℝ) 1` with
`(ε : ℝ) ≤ η`. -/
@[expose]
def IsNegligibleOrder (g : Ioc (0 : ℝ) 1 → ℝ) (p : ℕ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
    g ε ≤ C * (ε : ℝ) ^ p

lemma isNegligibleOrder_def (g : Ioc (0 : ℝ) 1 → ℝ) (p : ℕ) :
    IsNegligibleOrder g p = (∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1,
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η → g ε ≤ C * (ε : ℝ) ^ p) :=
  rfl

@[grind =]
lemma isNegligibleOrder_iff {g : Ioc (0 : ℝ) 1 → ℝ} {p : ℕ} :
    IsNegligibleOrder g p ↔ ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1,
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η → g ε ≤ C * (ε : ℝ) ^ p :=
  Iff.rfl

/-- A net `g : Set.Ioc (0 : ℝ) 1 → ℝ` has negligible growth if it satisfies
`IsNegligibleOrder g p` for every `p : ℕ`. -/
@[expose]
def IsNegligibleGrowth (g : Ioc (0 : ℝ) 1 → ℝ) : Prop :=
  ∀ p : ℕ, IsNegligibleOrder g p

lemma isNegligibleGrowth_def (g : Ioc (0 : ℝ) 1 → ℝ) :
    IsNegligibleGrowth g = ∀ p : ℕ, IsNegligibleOrder g p :=
  rfl

@[grind =]
lemma isNegligibleGrowth_iff {g : Ioc (0 : ℝ) 1 → ℝ} :
    IsNegligibleGrowth g ↔ ∀ p : ℕ, IsNegligibleOrder g p :=
  Iff.rfl

/-- A positive real net `c : Set.Ioc (0 : ℝ) 1 → ℝ` has moderate growth (`ℰ_M(ℝ₊)`). -/
@[expose]
def IsModeratePosNet (c : Ioc (0 : ℝ) 1 → ℝ) : Prop :=
  (∀ ε, 0 < c ε) ∧ IsModerateGrowth c

lemma isModeratePosNet_def (c : Ioc (0 : ℝ) 1 → ℝ) :
    IsModeratePosNet c = ((∀ ε, 0 < c ε) ∧ IsModerateGrowth c) :=
  rfl

@[grind =]
lemma isModeratePosNet_iff {c : Ioc (0 : ℝ) 1 → ℝ} :
    IsModeratePosNet c ↔ (∀ ε, 0 < c ε) ∧ IsModerateGrowth c :=
  Iff.rfl

lemma IsModerateOrder.isModerateGrowth {g : Ioc (0 : ℝ) 1 → ℝ} {n : ℕ}
    (hg : IsModerateOrder g n) : IsModerateGrowth g :=
  ⟨n, hg⟩

lemma IsModerateOrder.mono {f g : Ioc (0 : ℝ) 1 → ℝ} {n : ℕ}
    (hg : IsModerateOrder g n) (hfg : ∀ ε, f ε ≤ g ε) : IsModerateOrder f n :=
  let ⟨C, hC, η, hη, hbd⟩ := hg
  ⟨C, hC, η, hη, fun ε hε ↦ (hfg ε).trans (hbd ε hε)⟩

lemma IsModerateOrder.mono_order {g : Ioc (0 : ℝ) 1 → ℝ} {n m : ℕ} (hnm : n ≤ m)
    (hg : IsModerateOrder g n) : IsModerateOrder g m := by
  obtain ⟨C, hC, η, hη, hbd⟩ := hg
  refine ⟨C, hC, η, hη, fun ε hε ↦ (hbd ε hε).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_inv_Ioc ε) hnm) hC

lemma isModerateOrder_zero (n : ℕ) : IsModerateOrder (0 : Ioc (0 : ℝ) 1 → ℝ) n :=
  ⟨0, le_rfl, 1, ⟨zero_lt_one, le_rfl⟩, fun _ _ ↦ by simp⟩

lemma isModerateOrder_const (c : ℝ) (n : ℕ) : IsModerateOrder (fun _ ↦ c) n := by
  refine ⟨max c 0, le_max_right _ _, 1, ⟨zero_lt_one, le_rfl⟩, fun ε _ ↦ ?_⟩
  exact (le_max_left c 0).trans <|
    le_mul_of_one_le_right (le_max_right _ _) (one_le_pow₀ (one_le_inv_Ioc ε))

lemma IsModerateOrder.max {f g : Ioc (0 : ℝ) 1 → ℝ} {n : ℕ}
    (hf : IsModerateOrder f n) (hg : IsModerateOrder g n) :
    IsModerateOrder (fun ε ↦ max (f ε) (g ε)) n := by
  obtain ⟨C₁, hC₁, η₁, hη₁, h₁⟩ := hf
  obtain ⟨C₂, _hC₂, η₂, hη₂, h₂⟩ := hg
  refine ⟨Max.max C₁ C₂, le_trans hC₁ (le_max_left _ _), min η₁ η₂, min_mem_Ioc hη₁ hη₂,
    fun ε hε ↦ max_le ?_ ?_⟩
  · exact (h₁ ε (hε.trans (min_le_left _ _))).trans <|
      mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (inv_nonneg.mpr ε.2.1.le) _)
  · exact (h₂ ε (hε.trans (min_le_right _ _))).trans <|
      mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (inv_nonneg.mpr ε.2.1.le) _)

lemma IsModerateOrder.add {f g : Ioc (0 : ℝ) 1 → ℝ} {n : ℕ}
    (hf : IsModerateOrder f n) (hg : IsModerateOrder g n) : IsModerateOrder (f + g) n := by
  obtain ⟨C₁, hC₁, η₁, hη₁, h₁⟩ := hf
  obtain ⟨C₂, hC₂, η₂, hη₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, min η₁ η₂, min_mem_Ioc hη₁ hη₂, fun ε hε ↦ ?_⟩
  calc f ε + g ε ≤ C₁ * (ε : ℝ)⁻¹ ^ n + C₂ * (ε : ℝ)⁻¹ ^ n :=
        add_le_add (h₁ ε (hε.trans (min_le_left _ _))) (h₂ ε (hε.trans (min_le_right _ _)))
    _ = (C₁ + C₂) * (ε : ℝ)⁻¹ ^ n := (add_mul _ _ _).symm

lemma IsModerateOrder.const_mul {f : Ioc (0 : ℝ) 1 → ℝ} {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hf : IsModerateOrder f n) : IsModerateOrder (fun ε ↦ a * f ε) n := by
  obtain ⟨C, hC, η, hη, hbd⟩ := hf
  refine ⟨a * C, mul_nonneg ha hC, η, hη, fun ε hε ↦ ?_⟩
  calc a * f ε ≤ a * (C * (ε : ℝ)⁻¹ ^ n) := mul_le_mul_of_nonneg_left (hbd ε hε) ha
    _ = a * C * (ε : ℝ)⁻¹ ^ n := (mul_assoc _ _ _).symm

lemma IsModerateOrder.mul {f g : Ioc (0 : ℝ) 1 → ℝ} {n₁ n₂ : ℕ}
    (hg0 : ∀ ε, 0 ≤ g ε) (hf : IsModerateOrder f n₁) (hg : IsModerateOrder g n₂) :
    IsModerateOrder (f * g) (n₁ + n₂) := by
  obtain ⟨C₁, hC₁, η₁, hη₁, h₁⟩ := hf
  obtain ⟨C₂, hC₂, η₂, hη₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, min η₁ η₂, min_mem_Ioc hη₁ hη₂, fun ε hε ↦ ?_⟩
  have hε0 : 0 ≤ (ε : ℝ) := ε.2.1.le
  calc f ε * g ε ≤ (C₁ * (ε : ℝ)⁻¹ ^ n₁) * (C₂ * (ε : ℝ)⁻¹ ^ n₂) :=
        mul_le_mul (h₁ ε (hε.trans (min_le_left _ _))) (h₂ ε (hε.trans (min_le_right _ _)))
          (hg0 ε) (by positivity)
    _ = (C₁ * C₂) * (ε : ℝ)⁻¹ ^ (n₁ + n₂) := by rw [pow_add]; ring

/-- Bridge between order-`n` moderate growth and `Asymptotics.IsBigO` along
`Filter.comap Subtype.val (𝓝[>] (0 : ℝ))` for nonnegative nets. -/
theorem isModerateOrder_iff_isBigO {g : Ioc (0 : ℝ) 1 → ℝ} (hg : ∀ ε, 0 ≤ g ε) (n : ℕ) :
    IsModerateOrder g n ↔
      g =O[Filter.comap Subtype.val (𝓝[>] (0 : ℝ))] (fun ε ↦ (ε : ℝ)⁻¹ ^ n) :=
  exists_bound_iff_isBigO hg (fun ε ↦ pow_nonneg (inv_nonneg.mpr ε.2.1.le) n)

lemma IsModerateGrowth.mono {f g : Ioc (0 : ℝ) 1 → ℝ}
    (hg : IsModerateGrowth g) (hfg : ∀ ε, f ε ≤ g ε) : IsModerateGrowth f :=
  let ⟨n, hn⟩ := hg
  ⟨n, hn.mono hfg⟩

lemma isModerateGrowth_zero : IsModerateGrowth (0 : Ioc (0 : ℝ) 1 → ℝ) :=
  ⟨0, isModerateOrder_zero 0⟩

lemma isModerateGrowth_const (c : ℝ) : IsModerateGrowth (fun _ ↦ c) :=
  ⟨0, isModerateOrder_const c 0⟩

lemma IsModerateGrowth.max {f g : Ioc (0 : ℝ) 1 → ℝ}
    (hf : IsModerateGrowth f) (hg : IsModerateGrowth g) :
    IsModerateGrowth (fun ε ↦ max (f ε) (g ε)) := by
  obtain ⟨n₁, h₁⟩ := hf
  obtain ⟨n₂, h₂⟩ := hg
  exact ⟨Max.max n₁ n₂,
    (h₁.mono_order (le_max_left _ _)).max (h₂.mono_order (le_max_right _ _))⟩

lemma IsModerateGrowth.add {f g : Ioc (0 : ℝ) 1 → ℝ}
    (hf : IsModerateGrowth f) (hg : IsModerateGrowth g) : IsModerateGrowth (f + g) := by
  obtain ⟨n₁, h₁⟩ := hf
  obtain ⟨n₂, h₂⟩ := hg
  exact ⟨Max.max n₁ n₂,
    (h₁.mono_order (le_max_left _ _)).add (h₂.mono_order (le_max_right _ _))⟩

lemma IsModerateGrowth.const_mul {f : Ioc (0 : ℝ) 1 → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : IsModerateGrowth f) : IsModerateGrowth (fun ε ↦ a * f ε) :=
  let ⟨n, hn⟩ := hf
  ⟨n, hn.const_mul ha⟩

lemma IsModerateGrowth.mul {f g : Ioc (0 : ℝ) 1 → ℝ}
    (hg0 : ∀ ε, 0 ≤ g ε) (hf : IsModerateGrowth f) (hg : IsModerateGrowth g) :
    IsModerateGrowth (f * g) :=
  let ⟨n₁, h₁⟩ := hf
  let ⟨n₂, h₂⟩ := hg
  ⟨n₁ + n₂, h₁.mul hg0 h₂⟩

/-- Bridge between moderate growth and `Asymptotics.IsBigO` along
`Filter.comap Subtype.val (𝓝[>] (0 : ℝ))` for nonnegative nets. -/
theorem isModerateGrowth_iff_isBigO {g : Ioc (0 : ℝ) 1 → ℝ} (hg : ∀ ε, 0 ≤ g ε) :
    IsModerateGrowth g ↔
      ∃ n : ℕ, g =O[Filter.comap Subtype.val (𝓝[>] (0 : ℝ))] (fun ε ↦ (ε : ℝ)⁻¹ ^ n) :=
  exists_congr (isModerateOrder_iff_isBigO hg)

lemma IsNegligibleOrder.mono {f g : Ioc (0 : ℝ) 1 → ℝ} {p : ℕ}
    (hg : IsNegligibleOrder g p) (hfg : ∀ ε, f ε ≤ g ε) : IsNegligibleOrder f p :=
  let ⟨C, hC, η, hη, hbd⟩ := hg
  ⟨C, hC, η, hη, fun ε hε ↦ (hfg ε).trans (hbd ε hε)⟩

lemma IsNegligibleOrder.mono_order {g : Ioc (0 : ℝ) 1 → ℝ} {p q : ℕ} (hpq : p ≤ q)
    (hg : IsNegligibleOrder g q) : IsNegligibleOrder g p := by
  obtain ⟨C, hC, η, hη, hbd⟩ := hg
  refine ⟨C, hC, η, hη, fun ε hε ↦ (hbd ε hε).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ε.2.1.le ε.2.2 hpq) hC

lemma IsNegligibleOrder.isModerateOrder {g : Ioc (0 : ℝ) 1 → ℝ} {p : ℕ}
    (hg : IsNegligibleOrder g p) : IsModerateOrder g 0 := by
  obtain ⟨C, hC, η, hη, hbd⟩ := hg.mono_order (Nat.zero_le p)
  exact ⟨C, hC, η, hη, fun ε hε ↦ by simpa using hbd ε hε⟩

lemma isNegligibleOrder_zero (p : ℕ) : IsNegligibleOrder (0 : Ioc (0 : ℝ) 1 → ℝ) p :=
  ⟨0, le_rfl, 1, ⟨zero_lt_one, le_rfl⟩, fun _ _ ↦ by simp⟩

lemma isNegligibleOrder_const_of_nonpos {c : ℝ} (hc : c ≤ 0) (p : ℕ) :
    IsNegligibleOrder (fun _ ↦ c) p :=
  ⟨0, le_rfl, 1, ⟨zero_lt_one, le_rfl⟩, fun _ _ ↦ by simpa using hc⟩

lemma IsNegligibleOrder.max {f g : Ioc (0 : ℝ) 1 → ℝ} {p : ℕ}
    (hf : IsNegligibleOrder f p) (hg : IsNegligibleOrder g p) :
    IsNegligibleOrder (fun ε ↦ max (f ε) (g ε)) p := by
  obtain ⟨C₁, hC₁, η₁, hη₁, h₁⟩ := hf
  obtain ⟨C₂, _hC₂, η₂, hη₂, h₂⟩ := hg
  refine ⟨Max.max C₁ C₂, le_trans hC₁ (le_max_left _ _), min η₁ η₂, min_mem_Ioc hη₁ hη₂,
    fun ε hε ↦ max_le ?_ ?_⟩
  · exact (h₁ ε (hε.trans (min_le_left _ _))).trans <|
      mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ε.2.1.le _)
  · exact (h₂ ε (hε.trans (min_le_right _ _))).trans <|
      mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ε.2.1.le _)

lemma IsNegligibleOrder.add {f g : Ioc (0 : ℝ) 1 → ℝ} {p : ℕ}
    (hf : IsNegligibleOrder f p) (hg : IsNegligibleOrder g p) :
    IsNegligibleOrder (f + g) p := by
  obtain ⟨C₁, hC₁, η₁, hη₁, h₁⟩ := hf
  obtain ⟨C₂, hC₂, η₂, hη₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, min η₁ η₂, min_mem_Ioc hη₁ hη₂, fun ε hε ↦ ?_⟩
  calc f ε + g ε ≤ C₁ * (ε : ℝ) ^ p + C₂ * (ε : ℝ) ^ p :=
        add_le_add (h₁ ε (hε.trans (min_le_left _ _))) (h₂ ε (hε.trans (min_le_right _ _)))
    _ = (C₁ + C₂) * (ε : ℝ) ^ p := (add_mul _ _ _).symm

lemma IsNegligibleOrder.const_mul {f : Ioc (0 : ℝ) 1 → ℝ} {p : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hf : IsNegligibleOrder f p) : IsNegligibleOrder (fun ε ↦ a * f ε) p := by
  obtain ⟨C, hC, η, hη, hbd⟩ := hf
  refine ⟨a * C, mul_nonneg ha hC, η, hη, fun ε hε ↦ ?_⟩
  calc a * f ε ≤ a * (C * (ε : ℝ) ^ p) := mul_le_mul_of_nonneg_left (hbd ε hε) ha
    _ = a * C * (ε : ℝ) ^ p := (mul_assoc _ _ _).symm

lemma IsNegligibleOrder.mul {f g : Ioc (0 : ℝ) 1 → ℝ} {p₁ p₂ : ℕ}
    (hg0 : ∀ ε, 0 ≤ g ε) (hf : IsNegligibleOrder f p₁) (hg : IsNegligibleOrder g p₂) :
    IsNegligibleOrder (f * g) (p₁ + p₂) := by
  obtain ⟨C₁, hC₁, η₁, hη₁, h₁⟩ := hf
  obtain ⟨C₂, hC₂, η₂, hη₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, min η₁ η₂, min_mem_Ioc hη₁ hη₂, fun ε hε ↦ ?_⟩
  have hε0 : 0 ≤ (ε : ℝ) := ε.2.1.le
  calc f ε * g ε ≤ (C₁ * (ε : ℝ) ^ p₁) * (C₂ * (ε : ℝ) ^ p₂) :=
        mul_le_mul (h₁ ε (hε.trans (min_le_left _ _))) (h₂ ε (hε.trans (min_le_right _ _)))
          (hg0 ε) (by positivity)
    _ = (C₁ * C₂) * (ε : ℝ) ^ (p₁ + p₂) := by rw [pow_add]; ring

lemma IsModerateOrder.mul_isNegligibleOrder {f g : Ioc (0 : ℝ) 1 → ℝ} {n p : ℕ}
    (hg0 : ∀ ε, 0 ≤ g ε) (hf : IsModerateOrder f n) (hg : IsNegligibleOrder g (p + n)) :
    IsNegligibleOrder (f * g) p := by
  obtain ⟨C₁, hC₁, η₁, hη₁, h₁⟩ := hf
  obtain ⟨C₂, hC₂, η₂, hη₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, min η₁ η₂, min_mem_Ioc hη₁ hη₂, fun ε hε ↦ ?_⟩
  have hε0 : 0 ≤ (ε : ℝ) := ε.2.1.le
  have hpow : (ε : ℝ)⁻¹ ^ n * (ε : ℝ) ^ (p + n) = (ε : ℝ) ^ p := by
    rw [pow_add, inv_pow]
    field_simp [ε.2.1.ne']
  calc f ε * g ε ≤ (C₁ * (ε : ℝ)⁻¹ ^ n) * (C₂ * (ε : ℝ) ^ (p + n)) :=
        mul_le_mul (h₁ ε (hε.trans (min_le_left _ _))) (h₂ ε (hε.trans (min_le_right _ _)))
          (hg0 ε) (by positivity)
    _ = (C₁ * C₂) * ((ε : ℝ)⁻¹ ^ n * (ε : ℝ) ^ (p + n)) := by ring
    _ = (C₁ * C₂) * (ε : ℝ) ^ p := by rw [hpow]

/-- Bridge between order-`p` negligibility and `Asymptotics.IsBigO` along
`Filter.comap Subtype.val (𝓝[>] (0 : ℝ))` for nonnegative nets. -/
theorem isNegligibleOrder_iff_isBigO {g : Ioc (0 : ℝ) 1 → ℝ} (hg : ∀ ε, 0 ≤ g ε) (p : ℕ) :
    IsNegligibleOrder g p ↔
      g =O[Filter.comap Subtype.val (𝓝[>] (0 : ℝ))] (fun ε ↦ (ε : ℝ) ^ p) :=
  exists_bound_iff_isBigO hg (fun ε ↦ pow_nonneg ε.2.1.le p)

lemma IsNegligibleGrowth.isNegligibleOrder {g : Ioc (0 : ℝ) 1 → ℝ}
    (hg : IsNegligibleGrowth g) (p : ℕ) : IsNegligibleOrder g p :=
  hg p

/-- Every negligible net has moderate growth. -/
theorem IsNegligibleGrowth.isModerateGrowth {g : Ioc (0 : ℝ) 1 → ℝ}
    (hg : IsNegligibleGrowth g) : IsModerateGrowth g :=
  ⟨0, (hg 0).isModerateOrder⟩

lemma IsNegligibleGrowth.mono {f g : Ioc (0 : ℝ) 1 → ℝ}
    (hg : IsNegligibleGrowth g) (hfg : ∀ ε, f ε ≤ g ε) : IsNegligibleGrowth f :=
  fun p ↦ (hg p).mono hfg

lemma isNegligibleGrowth_zero : IsNegligibleGrowth (0 : Ioc (0 : ℝ) 1 → ℝ) :=
  isNegligibleOrder_zero

lemma isNegligibleGrowth_const_of_nonpos {c : ℝ} (hc : c ≤ 0) :
    IsNegligibleGrowth (fun _ ↦ c) :=
  fun p ↦ isNegligibleOrder_const_of_nonpos hc p

lemma IsNegligibleGrowth.max {f g : Ioc (0 : ℝ) 1 → ℝ}
    (hf : IsNegligibleGrowth f) (hg : IsNegligibleGrowth g) :
    IsNegligibleGrowth (fun ε ↦ max (f ε) (g ε)) :=
  fun p ↦ (hf p).max (hg p)

lemma IsNegligibleGrowth.add {f g : Ioc (0 : ℝ) 1 → ℝ}
    (hf : IsNegligibleGrowth f) (hg : IsNegligibleGrowth g) : IsNegligibleGrowth (f + g) :=
  fun p ↦ (hf p).add (hg p)

lemma IsNegligibleGrowth.const_mul {f : Ioc (0 : ℝ) 1 → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : IsNegligibleGrowth f) : IsNegligibleGrowth (fun ε ↦ a * f ε) :=
  fun p ↦ (hf p).const_mul ha

lemma IsNegligibleGrowth.mul {f g : Ioc (0 : ℝ) 1 → ℝ}
    (hg0 : ∀ ε, 0 ≤ g ε) (hf : IsNegligibleGrowth f) (hg : IsNegligibleGrowth g) :
    IsNegligibleGrowth (f * g) :=
  fun p ↦ (hf p).mul hg0 (hg 0) |>.mono_order (by simp)

/-- Product of a moderate net and a negligible nonnegative net is negligible. -/
theorem IsModerateGrowth.mul_isNegligibleGrowth {f g : Ioc (0 : ℝ) 1 → ℝ}
    (hg0 : ∀ ε, 0 ≤ g ε) (hf : IsModerateGrowth f) (hg : IsNegligibleGrowth g) :
    IsNegligibleGrowth (f * g) := by
  obtain ⟨n, hn⟩ := hf
  exact fun p ↦ hn.mul_isNegligibleOrder hg0 (hg (p + n))

/-- Product of a negligible nonnegative net and a moderate net is negligible. -/
theorem IsNegligibleGrowth.mul_isModerateGrowth {f g : Ioc (0 : ℝ) 1 → ℝ}
    (hf0 : ∀ ε, 0 ≤ f ε) (hf : IsNegligibleGrowth f) (hg : IsModerateGrowth g) :
    IsNegligibleGrowth (f * g) := by
  rw [mul_comm]
  exact hg.mul_isNegligibleGrowth hf0 hf

/-- Bridge between negligible growth and `Asymptotics.IsBigO` along
`Filter.comap Subtype.val (𝓝[>] (0 : ℝ))` for nonnegative nets. -/
theorem isNegligibleGrowth_iff_isBigO {g : Ioc (0 : ℝ) 1 → ℝ} (hg : ∀ ε, 0 ≤ g ε) :
    IsNegligibleGrowth g ↔
      ∀ p : ℕ, g =O[Filter.comap Subtype.val (𝓝[>] (0 : ℝ))] (fun ε ↦ (ε : ℝ) ^ p) :=
  forall_congr' (isNegligibleOrder_iff_isBigO hg)

lemma IsModeratePosNet.pos {c : Ioc (0 : ℝ) 1 → ℝ} (hc : IsModeratePosNet c) (ε : Ioc (0 : ℝ) 1) :
    0 < c ε :=
  hc.1 ε

lemma IsModeratePosNet.nonneg {c : Ioc (0 : ℝ) 1 → ℝ} (hc : IsModeratePosNet c)
    (ε : Ioc (0 : ℝ) 1) : 0 ≤ c ε :=
  (hc.1 ε).le

lemma IsModeratePosNet.isModerateGrowth {c : Ioc (0 : ℝ) 1 → ℝ} (hc : IsModeratePosNet c) :
    IsModerateGrowth c :=
  hc.2

lemma isModeratePosNet_const {a : ℝ} (ha : 0 < a) :
    IsModeratePosNet (fun _ : Ioc (0 : ℝ) 1 ↦ a) :=
  ⟨fun _ ↦ ha, isModerateGrowth_const a⟩

lemma isModeratePosNet_one : IsModeratePosNet (1 : Ioc (0 : ℝ) 1 → ℝ) :=
  isModeratePosNet_const zero_lt_one

lemma isModeratePosNet_inv : IsModeratePosNet (fun ε : Ioc (0 : ℝ) 1 ↦ (ε : ℝ)⁻¹) :=
  ⟨fun ε ↦ inv_pos.mpr ε.2.1, ⟨1, 1, zero_le_one, 1, ⟨zero_lt_one, le_rfl⟩,
    fun ε _ ↦ by simp⟩⟩

lemma IsModeratePosNet.add {c₁ c₂ : Ioc (0 : ℝ) 1 → ℝ}
    (hc₁ : IsModeratePosNet c₁) (hc₂ : IsModeratePosNet c₂) : IsModeratePosNet (c₁ + c₂) :=
  ⟨fun ε ↦ add_pos (hc₁.pos ε) (hc₂.pos ε), hc₁.isModerateGrowth.add hc₂.isModerateGrowth⟩

lemma IsModeratePosNet.mul {c₁ c₂ : Ioc (0 : ℝ) 1 → ℝ}
    (hc₁ : IsModeratePosNet c₁) (hc₂ : IsModeratePosNet c₂) : IsModeratePosNet (c₁ * c₂) :=
  ⟨fun ε ↦ mul_pos (hc₁.pos ε) (hc₂.pos ε),
    hc₁.isModerateGrowth.mul hc₂.nonneg hc₂.isModerateGrowth⟩

lemma IsModeratePosNet.max {c₁ c₂ : Ioc (0 : ℝ) 1 → ℝ}
    (hc₁ : IsModeratePosNet c₁) (hc₂ : IsModeratePosNet c₂) :
    IsModeratePosNet (fun ε ↦ max (c₁ ε) (c₂ ε)) :=
  ⟨fun ε ↦ lt_max_iff.mpr (Or.inl (hc₁.pos ε)), hc₁.isModerateGrowth.max hc₂.isModerateGrowth⟩

lemma IsModeratePosNet.const_mul {c : Ioc (0 : ℝ) 1 → ℝ} {a : ℝ} (ha : 0 < a)
    (hc : IsModeratePosNet c) : IsModeratePosNet (fun ε ↦ a * c ε) :=
  ⟨fun ε ↦ mul_pos ha (hc.pos ε), hc.isModerateGrowth.const_mul ha.le⟩

lemma IsModeratePosNet.mono {c₁ c₂ : Ioc (0 : ℝ) 1 → ℝ} (hc₂ : IsModeratePosNet c₂)
    (hpos : ∀ ε, 0 < c₁ ε) (hle : ∀ ε, c₁ ε ≤ c₂ ε) : IsModeratePosNet c₁ :=
  ⟨hpos, hc₂.isModerateGrowth.mono hle⟩

end GrowthPredicates

/-! ### 2. Generalized constants ring `𝕂̄ := ℰ_M(𝕜) / 𝒩(𝕜)` -/

section GenConstRing

/-- The `𝕜`-subalgebra `ℰ_M(𝕜)` of moderate nets `Set.Ioc (0 : ℝ) 1 → 𝕜` over a normed
commutative ring `𝕜`. -/
@[expose]
def moderateConstSubalgebra (𝕜 : Type*) [NormedCommRing 𝕜] :
    Subalgebra 𝕜 (Ioc (0 : ℝ) 1 → 𝕜) where
  carrier := {c | IsModerateGrowth fun ε ↦ ‖c ε‖}
  add_mem' {a b} ha hb := by
    change IsModerateGrowth fun ε ↦ ‖a ε + b ε‖
    exact (ha.add hb).mono fun ε ↦ norm_add_le (a ε) (b ε)
  mul_mem' {a b} ha hb := by
    change IsModerateGrowth fun ε ↦ ‖a ε * b ε‖
    exact (ha.mul (fun _ ↦ norm_nonneg _) hb).mono fun ε ↦ norm_mul_le (a ε) (b ε)
  algebraMap_mem' r := by
    change IsModerateGrowth fun _ ↦ ‖(algebraMap 𝕜 (Ioc (0 : ℝ) 1 → 𝕜) r) _‖
    simpa only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] using
      isModerateGrowth_const ‖r‖

@[simp, grind =]
lemma mem_moderateConstSubalgebra_iff {𝕜 : Type*} [NormedCommRing 𝕜]
    {c : Ioc (0 : ℝ) 1 → 𝕜} :
    c ∈ moderateConstSubalgebra 𝕜 ↔ IsModerateGrowth fun ε ↦ ‖c ε‖ :=
  Iff.rfl

/-- The `𝕜`-algebra `ℰ_M(𝕜)` of moderate nets `Set.Ioc (0 : ℝ) 1 → 𝕜`. -/
@[expose]
def ModerateConst (𝕜 : Type*) [NormedCommRing 𝕜] : Type _ :=
  moderateConstSubalgebra 𝕜

/-- Commutative ring structure on `ModerateConst 𝕜`. -/
instance instCommRingModerateConst (𝕜 : Type*) [NormedCommRing 𝕜] :
    CommRing (ModerateConst 𝕜) :=
  (moderateConstSubalgebra 𝕜).toCommRing

/-- `𝕜`-algebra structure on `ModerateConst 𝕜`. -/
instance instAlgebraModerateConst (𝕜 : Type*) [NormedCommRing 𝕜] :
    Algebra 𝕜 (ModerateConst 𝕜) :=
  (moderateConstSubalgebra 𝕜).algebra

/-- Canonical `Inhabited` witness `0` on `ModerateConst 𝕜`. -/
instance instInhabitedModerateConst (𝕜 : Type*) [NormedCommRing 𝕜] :
    Inhabited (ModerateConst 𝕜) :=
  ⟨0⟩

/-- Coercion from `ModerateConst 𝕜` to underlying nets `Set.Ioc (0 : ℝ) 1 → 𝕜`. -/
instance instCoeOutModerateConst (𝕜 : Type*) [NormedCommRing 𝕜] :
    CoeOut (ModerateConst 𝕜) (Ioc (0 : ℝ) 1 → 𝕜) :=
  ⟨Subtype.val⟩

section ModerateConstAPI

variable {𝕜 : Type*} [NormedCommRing 𝕜]

/-- Construct an element of `ModerateConst 𝕜` from a net in `moderateConstSubalgebra 𝕜`. -/
@[expose]
def ModerateConst.mk (c : Ioc (0 : ℝ) 1 → 𝕜) (hc : c ∈ moderateConstSubalgebra 𝕜) :
    ModerateConst 𝕜 :=
  ⟨c, hc⟩

@[simp]
lemma ModerateConst.coe_mk (c : Ioc (0 : ℝ) 1 → 𝕜) (hc : c ∈ moderateConstSubalgebra 𝕜) :
    ((ModerateConst.mk c hc : ModerateConst 𝕜) : Ioc (0 : ℝ) 1 → 𝕜) = c := rfl

@[ext]
lemma ModerateConst.ext {a b : ModerateConst 𝕜} (h : (a : Ioc (0 : ℝ) 1 → 𝕜) = b) : a = b :=
  Subtype.ext h

@[simp, norm_cast]
lemma ModerateConst.coe_zero : ((0 : ModerateConst 𝕜) : Ioc (0 : ℝ) 1 → 𝕜) = 0 := rfl

@[simp, norm_cast]
lemma ModerateConst.coe_one : ((1 : ModerateConst 𝕜) : Ioc (0 : ℝ) 1 → 𝕜) = 1 := rfl

@[simp, norm_cast]
lemma ModerateConst.coe_add (a b : ModerateConst 𝕜) :
    ((a + b : ModerateConst 𝕜) : Ioc (0 : ℝ) 1 → 𝕜) =
      (a : Ioc (0 : ℝ) 1 → 𝕜) + (b : Ioc (0 : ℝ) 1 → 𝕜) := rfl

@[simp, norm_cast]
lemma ModerateConst.coe_neg (a : ModerateConst 𝕜) :
    ((-a : ModerateConst 𝕜) : Ioc (0 : ℝ) 1 → 𝕜) = -(a : Ioc (0 : ℝ) 1 → 𝕜) := rfl

@[simp, norm_cast]
lemma ModerateConst.coe_sub (a b : ModerateConst 𝕜) :
    ((a - b : ModerateConst 𝕜) : Ioc (0 : ℝ) 1 → 𝕜) =
      (a : Ioc (0 : ℝ) 1 → 𝕜) - (b : Ioc (0 : ℝ) 1 → 𝕜) := rfl

@[simp, norm_cast]
lemma ModerateConst.coe_mul (a b : ModerateConst 𝕜) :
    ((a * b : ModerateConst 𝕜) : Ioc (0 : ℝ) 1 → 𝕜) =
      (a : Ioc (0 : ℝ) 1 → 𝕜) * (b : Ioc (0 : ℝ) 1 → 𝕜) := rfl

@[simp, norm_cast]
lemma ModerateConst.coe_smul (r : 𝕜) (a : ModerateConst 𝕜) :
    ((r • a : ModerateConst 𝕜) : Ioc (0 : ℝ) 1 → 𝕜) = r • (a : Ioc (0 : ℝ) 1 → 𝕜) := rfl

@[simp, norm_cast]
lemma ModerateConst.coe_algebraMap (r : 𝕜) :
    ((algebraMap 𝕜 (ModerateConst 𝕜) r : ModerateConst 𝕜) : Ioc (0 : ℝ) 1 → 𝕜) =
      fun _ ↦ r := rfl

@[simp, norm_cast]
lemma ModerateConst.coe_pow (a : ModerateConst 𝕜) (n : ℕ) :
    ((a ^ n : ModerateConst 𝕜) : Ioc (0 : ℝ) 1 → 𝕜) = (a : Ioc (0 : ℝ) 1 → 𝕜) ^ n :=
  (moderateConstSubalgebra 𝕜).coe_pow a n

end ModerateConstAPI

/-- The ideal `𝒩(𝕜)` of negligible nets in `ModerateConst 𝕜`. -/
@[expose]
def negligibleConstIdeal (𝕜 : Type*) [NormedCommRing 𝕜] : Ideal (ModerateConst 𝕜) where
  carrier := {c | IsNegligibleGrowth fun ε ↦ ‖c.1 ε‖}
  zero_mem' := by
    change IsNegligibleGrowth fun ε ↦ ‖((0 : ModerateConst 𝕜).1 ε)‖
    exact isNegligibleGrowth_zero.mono fun ε ↦ by simp
  add_mem' {a b} ha hb := by
    change IsNegligibleGrowth fun ε ↦ ‖(a + b).1 ε‖
    exact (ha.add hb).mono fun ε ↦ norm_add_le (a.1 ε) (b.1 ε)
  smul_mem' c {x} hx := by
    change IsNegligibleGrowth fun ε ↦ ‖(c • x).1 ε‖
    have hc : IsModerateGrowth fun ε ↦ ‖c.1 ε‖ := c.2
    exact (hc.mul_isNegligibleGrowth (fun _ ↦ norm_nonneg _) hx).mono
      fun ε ↦ norm_mul_le (c.1 ε) (x.1 ε)

@[simp, grind =]
lemma mem_negligibleConstIdeal_iff {𝕜 : Type*} [NormedCommRing 𝕜] {c : ModerateConst 𝕜} :
    c ∈ negligibleConstIdeal 𝕜 ↔ IsNegligibleGrowth fun ε ↦ ‖c.1 ε‖ :=
  Iff.rfl

/-- The `𝕜`-algebra `𝕂̄ := ℰ_M(𝕜) / 𝒩(𝕜)` of generalized constants over a normed commutative
ring `𝕜`. -/
@[expose]
def GenConst (𝕜 : Type*) [NormedCommRing 𝕜] : Type _ :=
  ModerateConst 𝕜 ⧸ negligibleConstIdeal 𝕜

/-- Commutative ring structure on `GenConst 𝕜 = ModerateConst 𝕜 ⧸ negligibleConstIdeal 𝕜`. -/
instance instCommRingGenConst (𝕜 : Type*) [NormedCommRing 𝕜] : CommRing (GenConst 𝕜) :=
  Ideal.Quotient.commRing (negligibleConstIdeal 𝕜)

/-- `𝕜`-algebra structure on `GenConst 𝕜`. -/
instance instAlgebraGenConst (𝕜 : Type*) [NormedCommRing 𝕜] : Algebra 𝕜 (GenConst 𝕜) :=
  Ideal.Quotient.algebra 𝕜 (I := negligibleConstIdeal 𝕜)

/-- Canonical `Inhabited` witness `0` on `GenConst 𝕜`. -/
instance instInhabitedGenConst (𝕜 : Type*) [NormedCommRing 𝕜] : Inhabited (GenConst 𝕜) :=
  ⟨0⟩

/-- Quotient projection `ℰ_M(𝕜) → 𝕂̄` mapping a moderate net to its generalized constant class. -/
@[expose]
def GenConst.mk {𝕜 : Type*} [NormedCommRing 𝕜] (c : ModerateConst 𝕜) : GenConst 𝕜 :=
  Ideal.Quotient.mk (negligibleConstIdeal 𝕜) c

section GenConstAPI

variable {𝕜 : Type*} [NormedCommRing 𝕜]

lemma GenConst.mk_def (c : ModerateConst 𝕜) :
    GenConst.mk c = Ideal.Quotient.mk (negligibleConstIdeal 𝕜) c := rfl

@[simp]
lemma GenConst.mk_zero : GenConst.mk (0 : ModerateConst 𝕜) = 0 := rfl

@[simp]
lemma GenConst.mk_one : GenConst.mk (1 : ModerateConst 𝕜) = 1 := rfl

@[simp]
lemma GenConst.mk_add (a b : ModerateConst 𝕜) :
    GenConst.mk (a + b) = GenConst.mk a + GenConst.mk b := rfl

@[simp]
lemma GenConst.mk_mul (a b : ModerateConst 𝕜) :
    GenConst.mk (a * b) = GenConst.mk a * GenConst.mk b := rfl

@[simp]
lemma GenConst.mk_neg (a : ModerateConst 𝕜) : GenConst.mk (-a) = -GenConst.mk a := rfl

@[simp]
lemma GenConst.mk_sub (a b : ModerateConst 𝕜) :
    GenConst.mk (a - b) = GenConst.mk a - GenConst.mk b := rfl

@[simp]
lemma GenConst.mk_smul (r : 𝕜) (a : ModerateConst 𝕜) :
    GenConst.mk (r • a) = r • GenConst.mk a :=
  map_smul (Ideal.Quotient.mkₐ 𝕜 (negligibleConstIdeal 𝕜)) r a

@[simp]
lemma GenConst.mk_pow (a : ModerateConst 𝕜) (n : ℕ) :
    GenConst.mk (a ^ n) = GenConst.mk a ^ n :=
  (Ideal.Quotient.mk (negligibleConstIdeal 𝕜)).map_pow a n

@[simp, grind =]
lemma GenConst.mk_eq_zero_iff (a : ModerateConst 𝕜) :
    GenConst.mk a = 0 ↔ a ∈ negligibleConstIdeal 𝕜 :=
  Ideal.Quotient.eq_zero_iff_mem

lemma GenConst.mk_eq_iff (a b : ModerateConst 𝕜) :
    GenConst.mk a = GenConst.mk b ↔ a - b ∈ negligibleConstIdeal 𝕜 :=
  Ideal.Quotient.eq

lemma GenConst.mk_surjective : Function.Surjective (GenConst.mk (𝕜 := 𝕜)) :=
  Ideal.Quotient.mk_surjective

@[elab_as_elim]
protected lemma GenConst.induction_on {motive : GenConst 𝕜 → Prop} (x : GenConst 𝕜)
    (h : ∀ c : ModerateConst 𝕜, motive (GenConst.mk c)) : motive x :=
  Quotient.inductionOn' x h

end GenConstAPI

/-- Canonical ring homomorphism embedding `𝕜` into `GenConst 𝕜` via constant nets. -/
@[expose]
def constToGenConst (𝕜 : Type*) [NormedCommRing 𝕜] : 𝕜 →+* GenConst 𝕜 :=
  algebraMap 𝕜 (GenConst 𝕜)

lemma constToGenConst_def (𝕜 : Type*) [NormedCommRing 𝕜] :
    constToGenConst 𝕜 = algebraMap 𝕜 (GenConst 𝕜) :=
  rfl

lemma constToGenConst_apply {𝕜 : Type*} [NormedCommRing 𝕜] (r : 𝕜) :
    constToGenConst 𝕜 r = GenConst.mk (algebraMap 𝕜 (ModerateConst 𝕜) r) :=
  (Ideal.Quotient.mk_algebraMap 𝕜 (negligibleConstIdeal 𝕜) r).symm

@[simp, grind =]
lemma constToGenConst_eq_zero_iff {𝕜 : Type*} [NormedCommRing 𝕜] (r : 𝕜) :
    constToGenConst 𝕜 r = 0 ↔ r = 0 := by
  constructor
  · intro hr
    rw [constToGenConst_apply, GenConst.mk_eq_zero_iff, mem_negligibleConstIdeal_iff] at hr
    by_contra hr0
    have hnorm : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    exact not_isNegligible_const_pos hnorm hr
  · rintro rfl
    exact map_zero _

/-- The canonical scalar embedding `constToGenConst 𝕜 : 𝕜 →+* GenConst 𝕜` is injective for
every normed commutative ring `𝕜` (in particular, every `NormedField 𝕜`). -/
theorem constToGenConst_injective (𝕜 : Type*) [NormedCommRing 𝕜] :
    Function.Injective (constToGenConst 𝕜) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  exact (constToGenConst_eq_zero_iff r).mp hr

@[simp]
lemma constToGenConst_inj {𝕜 : Type*} [NormedCommRing 𝕜] {r s : 𝕜} :
    constToGenConst 𝕜 r = constToGenConst 𝕜 s ↔ r = s :=
  (constToGenConst_injective 𝕜).eq_iff

/-- For every nontrivial normed commutative ring `𝕜`, the unit constant `1` is not negligible. -/
theorem one_not_mem_negligibleConstIdeal (𝕜 : Type*) [NormedCommRing 𝕜] [Nontrivial 𝕜] :
    (1 : ModerateConst 𝕜) ∉ negligibleConstIdeal 𝕜 := by
  rw [mem_negligibleConstIdeal_iff]
  have hnorm : 0 < ‖(1 : 𝕜)‖ := norm_pos_iff.mpr one_ne_zero
  exact not_isNegligible_const_pos hnorm

/-- The generalized constants ring `GenConst 𝕜` is nontrivial whenever `𝕜` is nontrivial. -/
instance instNontrivialGenConst (𝕜 : Type*) [NormedCommRing 𝕜] [Nontrivial 𝕜] :
    Nontrivial (GenConst 𝕜) :=
  Ideal.Quotient.nontrivial_iff.mpr
    ((Ideal.ne_top_iff_one _).mpr (one_not_mem_negligibleConstIdeal 𝕜))

end GenConstRing

/-! ### 3. Non-vacuity and separation witnesses -/

section Witnesses

/-- Exponential decay `ε ↦ Real.exp (-ε⁻¹)` has negligible growth on `Set.Ioc (0 : ℝ) 1`. -/
theorem negligible_exp_neg_inv :
    IsNegligibleGrowth (fun ε : Ioc (0 : ℝ) 1 ↦ Real.exp (-(ε : ℝ)⁻¹)) := by
  intro p
  refine ⟨(p.factorial : ℝ), Nat.cast_nonneg _, 1, ⟨zero_lt_one, le_rfl⟩, fun ε _ ↦ ?_⟩
  have hinv_pos : 0 < (ε : ℝ)⁻¹ := inv_pos.mpr ε.2.1
  have hterm_pos : 0 < (ε : ℝ)⁻¹ ^ p / (p.factorial : ℝ) :=
    div_pos (pow_pos hinv_pos p) (Nat.cast_pos.mpr (Nat.factorial_pos p))
  have hpow := Real.pow_div_factorial_le_exp (ε : ℝ)⁻¹ hinv_pos.le p
  dsimp only
  rw [Real.exp_neg]
  calc (Real.exp (ε : ℝ)⁻¹)⁻¹ ≤ ((ε : ℝ)⁻¹ ^ p / (p.factorial : ℝ))⁻¹ :=
        inv_anti₀ hterm_pos hpow
    _ = (p.factorial : ℝ) * (ε : ℝ) ^ p := by
        rw [inv_div, inv_pow, div_inv_eq_mul]

/-- The net `ε ↦ Real.exp (-ε⁻¹)` belongs to `moderateConstSubalgebra ℝ`. -/
lemma expNegInv_mem_moderateConstSubalgebra :
    (fun ε : Ioc (0 : ℝ) 1 ↦ Real.exp (-(ε : ℝ)⁻¹)) ∈ moderateConstSubalgebra ℝ := by
  rw [mem_moderateConstSubalgebra_iff]
  have hneg : IsNegligibleGrowth fun ε : Ioc (0 : ℝ) 1 ↦ ‖Real.exp (-(ε : ℝ)⁻¹)‖ := by
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using negligible_exp_neg_inv
  exact hneg.isModerateGrowth

/-- The net `ε ↦ Real.exp (-ε⁻¹)` gives a nonzero element of `ModerateConst ℝ` lying in
`negligibleConstIdeal ℝ`. -/
theorem expNegInv_mem_negligibleConstIdeal :
    ModerateConst.mk (fun ε : Ioc (0 : ℝ) 1 ↦ Real.exp (-(ε : ℝ)⁻¹))
      expNegInv_mem_moderateConstSubalgebra ≠ 0 ∧
    ModerateConst.mk (fun ε : Ioc (0 : ℝ) 1 ↦ Real.exp (-(ε : ℝ)⁻¹))
      expNegInv_mem_moderateConstSubalgebra ∈ negligibleConstIdeal ℝ := by
  refine ⟨?_, ?_⟩
  · intro h0
    have h1 := congrArg
      (fun x : ModerateConst ℝ ↦ (x : Ioc (0 : ℝ) 1 → ℝ) ⟨1, ⟨zero_lt_one, le_rfl⟩⟩) h0
    simp only [ModerateConst.coe_zero, Pi.zero_apply] at h1
    change Real.exp (-((⟨1, ⟨zero_lt_one, le_rfl⟩⟩ : Ioc (0 : ℝ) 1) : ℝ)⁻¹) = 0 at h1
    exact (Real.exp_pos _).ne' h1
  · rw [mem_negligibleConstIdeal_iff]
    change IsNegligibleGrowth fun ε : Ioc (0 : ℝ) 1 ↦ ‖Real.exp (-(ε : ℝ)⁻¹)‖
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using negligible_exp_neg_inv

/-- The net `ε ↦ (ε : ℝ)⁻¹` belongs to `moderateConstSubalgebra ℝ`. -/
lemma inv_mem_moderateConstSubalgebra :
    (fun ε : Ioc (0 : ℝ) 1 ↦ (ε : ℝ)⁻¹) ∈ moderateConstSubalgebra ℝ := by
  rw [mem_moderateConstSubalgebra_iff]
  refine ⟨1, 1, zero_le_one, 1, ⟨zero_lt_one, le_rfl⟩, fun ε _ ↦ ?_⟩
  dsimp only
  rw [Real.norm_of_nonneg (inv_nonneg.mpr ε.2.1.le), one_mul, pow_one]

/-- The net `ε ↦ (ε : ℝ)⁻¹` is in `moderateConstSubalgebra ℝ` and not in
`negligibleConstIdeal ℝ`. -/
theorem moderate_inv_not_negligible :
    ∃ h : (fun ε : Ioc (0 : ℝ) 1 ↦ (ε : ℝ)⁻¹) ∈ moderateConstSubalgebra ℝ,
      ModerateConst.mk (fun ε : Ioc (0 : ℝ) 1 ↦ (ε : ℝ)⁻¹) h ∉
        negligibleConstIdeal ℝ := by
  refine ⟨inv_mem_moderateConstSubalgebra, fun hneg ↦ ?_⟩
  rw [mem_negligibleConstIdeal_iff] at hneg
  obtain ⟨C, hC, η, hη, hbd⟩ := hneg 0
  set ε₀ : ℝ := min η (1 / (C + 2))
  have hden : 0 < C + 2 := by positivity
  have hε₀_pos : 0 < ε₀ := lt_min hη.1 (div_pos one_pos hden)
  have hε₀_le_η : ε₀ ≤ η := min_le_left _ _
  have hε₀_mem : ε₀ ∈ Ioc (0 : ℝ) 1 := ⟨hε₀_pos, hε₀_le_η.trans hη.2⟩
  have hle : ε₀⁻¹ ≤ C := by
    have h := hbd ⟨ε₀, hε₀_mem⟩ hε₀_le_η
    simpa [pow_zero, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hε₀_pos.le)] using h
  have hinv_ge : C + 2 ≤ ε₀⁻¹ := by
    calc C + 2 = (1 / (C + 2))⁻¹ := by rw [one_div, inv_inv]
      _ ≤ ε₀⁻¹ := inv_anti₀ hε₀_pos (min_le_right _ _)
  linarith

/-- The generalized constant represented by `ε ↦ (ε : ℝ)⁻¹` does not belong to the range of
`constToGenConst ℝ`. -/
theorem mk_inv_not_mem_range_constToGenConst :
    GenConst.mk (ModerateConst.mk (fun ε : Ioc (0 : ℝ) 1 ↦ (ε : ℝ)⁻¹)
      inv_mem_moderateConstSubalgebra) ∉ Set.range (constToGenConst ℝ) := by
  rintro ⟨r, hr⟩
  rw [constToGenConst_apply, eq_comm, GenConst.mk_eq_iff, mem_negligibleConstIdeal_iff] at hr
  obtain ⟨C, hC, η, hη, hbd⟩ := hr 0
  have hden : 0 < |r| + C + 2 := by positivity
  set ε₀ : ℝ := min η (1 / (|r| + C + 2))
  have hε₀_pos : 0 < ε₀ := lt_min hη.1 (div_pos one_pos hden)
  have hε₀_le_η : ε₀ ≤ η := min_le_left _ _
  have hε₀_mem : ε₀ ∈ Ioc (0 : ℝ) 1 := ⟨hε₀_pos, hε₀_le_η.trans hη.2⟩
  have hle : |ε₀⁻¹ - r| ≤ C := by
    have h := hbd ⟨ε₀, hε₀_mem⟩ hε₀_le_η
    simpa [pow_zero, mul_one, Real.norm_eq_abs] using h
  have hinv_ge : |r| + C + 2 ≤ ε₀⁻¹ := by
    calc |r| + C + 2 = (1 / (|r| + C + 2))⁻¹ := by rw [one_div, inv_inv]
      _ ≤ ε₀⁻¹ := inv_anti₀ hε₀_pos (min_le_right _ _)
  have habs : ε₀⁻¹ - |r| ≤ |ε₀⁻¹ - r| := by
    linarith [abs_sub_abs_le_abs_sub ε₀⁻¹ r, abs_of_pos (inv_pos.mpr hε₀_pos)]
  linarith

/-- The generalized constants ring `GenConst ℝ` is nontrivial. -/
theorem nontrivial_genConst_real : Nontrivial (GenConst ℝ) :=
  inferInstance

/-- The generalized constants ring `GenConst ℂ` is nontrivial. -/
theorem nontrivial_genConst_complex : Nontrivial (GenConst ℂ) :=
  inferInstance

end Witnesses

end PaperLib.Colombeau
