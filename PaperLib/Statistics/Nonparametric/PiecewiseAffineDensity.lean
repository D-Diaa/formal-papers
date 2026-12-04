module

public import PaperLib.InformationTheory.Entropy.Euclidean

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Univariate Piecewise-Affine Functions and Probability Densities

Piecewise-affine functions and Lebesgue probability densities on `ℝ` with at most `t` affine
pieces, automatic Borel measurability, algebraic and general affine-reparametrization closure
properties, disjoint and contiguous open-interval indicator constructors, the sharp minimum piece
threshold `t = 3` for piecewise-affine probability densities, and the merged slope-height partition
`L¹` approximation theorem for monotone log-convex-exponent profiles `M₀ * exp (-ψ y)` under
standard Lean axioms.

## Main declarations

- `PaperLib.MeasureTheory.IsPiecewiseAffineFunction`,
  `PaperLib.MeasureTheory.isPiecewiseAffineFunction_iff`,
  `PaperLib.MeasureTheory.IsPiecewiseAffineFunction.measurable`,
  `PaperLib.MeasureTheory.IsPiecewiseAffineFunction.one_le`,
  `PaperLib.MeasureTheory.IsPiecewiseAffineFunction.mono`,
  `PaperLib.MeasureTheory.IsPiecewiseAffineFunction.const`,
  `PaperLib.MeasureTheory.IsPiecewiseAffineFunction.zero`,
  `PaperLib.MeasureTheory.IsPiecewiseAffineFunction.const_mul`,
  `PaperLib.MeasureTheory.IsPiecewiseAffineFunction.neg`,
  `PaperLib.MeasureTheory.IsPiecewiseAffineFunction.add`,
  `PaperLib.MeasureTheory.IsPiecewiseAffineFunction.sub`,
  `PaperLib.MeasureTheory.IsPiecewiseAffineFunction.comp_affine`,
  `PaperLib.MeasureTheory.IsPiecewiseAffineFunction.comp_neg`,
  `PaperLib.MeasureTheory.IsPiecewiseAffineFunction.comp_sub`,
  `PaperLib.MeasureTheory.isPiecewiseAffineFunction_sum_indicator_Ioo`,
  `PaperLib.MeasureTheory.isPiecewiseAffineFunction_sum_indicator_Ioo_adjacent`: functions on `ℝ`
  with at most `t` affine pieces delimited by at most `t - 1` finite pivots, automatic Borel
  measurability, closure properties, and open-interval indicator constructors.
- `PaperLib.MeasureTheory.IsPiecewiseAffineDensity`,
  `PaperLib.MeasureTheory.isPiecewiseAffineDensity_iff`,
  `PaperLib.MeasureTheory.IsPiecewiseAffineDensity.isProbabilityDensity`,
  `PaperLib.MeasureTheory.IsPiecewiseAffineDensity.isPiecewiseAffineFunction`,
  `PaperLib.MeasureTheory.IsPiecewiseAffineDensity.mono`: Lebesgue probability densities on `ℝ`
  with at most `t` affine pieces.
- `PaperLib.MeasureTheory.not_exists_isPiecewiseAffineDensity_of_le_two`,
  `PaperLib.MeasureTheory.exists_isPiecewiseAffineDensity_three`: impossibility of piecewise-affine
  probability densities for `t ≤ 2` and existence for `t = 3`.
- `PaperLib.MeasureTheory.exists_isPiecewiseAffineFunction_exp_neg_convex_l1_le`: merged
  dyadic-slope and unit-height partition approximation of `y ↦ M₀ * Real.exp (-ψ y)` for convex
  `ψ` on `[0, L]` with `ψ 0 ≤ ψ y`, `ψ L - ψ 0 ≤ R`, and `L * derivWithin ψ (Ioi L) L ≤ 2 ^ K`
  within multiplicative `L¹` error `6 * Real.exp 1 / m ^ 2` using at most `(K + R + 1) * m + 2`
  affine pieces.
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Piecewise-affine functions and probability densities -/

/-- A function `f : ℝ → ℝ` has at most `t` affine pieces (`1 ≤ t`) if there exists a finite pivot
set `s : Finset ℝ` with `s.card + 1 ≤ t` such that on every connected component (open order cell)
of `ℝ \ s`, `f` agrees with an affine function `y ↦ a * y + b`. -/
def IsPiecewiseAffineFunction (t : ℕ) (f : ℝ → ℝ) : Prop :=
  1 ≤ t ∧ ∃ s : Finset ℝ, s.card + 1 ≤ t ∧
    ∀ x ∉ (s : Set ℝ), ∃ a b : ℝ,
      ∀ y, y ∉ (s : Set ℝ) → (∀ z ∈ s, z < x ↔ z < y) → f y = a * y + b

/-- Unfolding characterization of `IsPiecewiseAffineFunction`. -/
theorem isPiecewiseAffineFunction_iff {t : ℕ} {f : ℝ → ℝ} :
    IsPiecewiseAffineFunction t f ↔
      1 ≤ t ∧ ∃ s : Finset ℝ, s.card + 1 ≤ t ∧
        ∀ x ∉ (s : Set ℝ), ∃ a b : ℝ,
          ∀ y, y ∉ (s : Set ℝ) → (∀ z ∈ s, z < x ↔ z < y) → f y = a * y + b :=
  Iff.rfl

namespace IsPiecewiseAffineFunction

/-- Every piecewise-affine function on `ℝ` is Borel measurable: it is locally affine (hence
continuous) on the open complement of its finite pivot set. -/
theorem measurable {t : ℕ} {f : ℝ → ℝ} (hf : IsPiecewiseAffineFunction t f) : Measurable f := by
  classical
  obtain ⟨_, s, _, hcell⟩ := hf
  have hcont : ∀ x ∉ (s : Set ℝ), ContinuousAt f x := by
    intro x hx
    obtain ⟨a, b, hab⟩ := hcell x hx
    let U : Set ℝ := (s : Set ℝ)ᶜ ∩ ⋂ z ∈ s, if z < x then Ioi z else Iio z
    have hU_open : IsOpen U :=
      s.finite_toSet.isClosed.isOpen_compl.inter
        (isOpen_biInter_finset fun z _ ↦ by split_ifs <;> [exact isOpen_Ioi; exact isOpen_Iio])
    have hxU : x ∈ U := by
      refine ⟨hx, mem_iInter₂.mpr fun z hz ↦ ?_⟩
      have hzx : z ≠ x := fun h ↦ hx (h ▸ Finset.mem_coe.mpr hz)
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (not_lt.mp hlt) hzx.symm
    have hEq : f =ᶠ[𝓝 x] fun y ↦ a * y + b := by
      filter_upwards [hU_open.mem_nhds hxU] with y hy
      refine hab y hy.1 fun z hz ↦ ?_
      have hyz := mem_iInter₂.mp hy.2 z hz
      split_ifs at hyz with hlt
      · exact ⟨fun _ ↦ hyz, fun _ ↦ hlt⟩
      · exact ⟨fun h ↦ absurd h hlt, fun h ↦ absurd h (not_lt.mpr (le_of_lt hyz))⟩
    exact (((continuous_const.mul continuous_id).add continuous_const).continuousAt).congr hEq.symm
  refine measurable_of_isOpen fun V hV ↦ ?_
  have hdecomp : f ⁻¹' V = (f ⁻¹' V ∩ (s : Set ℝ)ᶜ) ∪ (f ⁻¹' V ∩ (s : Set ℝ)) := by
    ext x; by_cases hx : x ∈ (s : Set ℝ) <;> simp [hx]
  rw [hdecomp]
  have hopen : IsOpen (f ⁻¹' V ∩ (s : Set ℝ)ᶜ) := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxV, hxs⟩
    exact Filter.inter_mem ((hcont x hxs).preimage_mem_nhds (hV.mem_nhds hxV))
      (s.finite_toSet.isClosed.isOpen_compl.mem_nhds hxs)
  exact hopen.measurableSet.union (s.finite_toSet.subset inter_subset_right).measurableSet

/-- Every piecewise-affine function has piece bound `1 ≤ t`. -/
theorem one_le {t : ℕ} {f : ℝ → ℝ} (hf : IsPiecewiseAffineFunction t f) : 1 ≤ t :=
  hf.1

/-- Monotonicity of `IsPiecewiseAffineFunction` in the piece budget `t`. -/
theorem mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) {f : ℝ → ℝ} (hf : IsPiecewiseAffineFunction t₁ f) :
    IsPiecewiseAffineFunction t₂ f := by
  obtain ⟨ht₁, s, hs, hcell⟩ := hf
  exact ⟨ht₁.trans h, s, hs.trans h, hcell⟩

/-- Every constant function on `ℝ` is `1`-piecewise-affine. -/
theorem const (c : ℝ) : IsPiecewiseAffineFunction 1 (fun _ : ℝ ↦ c) :=
  ⟨le_rfl, ∅, by simp, fun _ _ ↦ ⟨0, c, fun _ _ _ ↦ by ring⟩⟩

/-- The identically zero function on `ℝ` is `1`-piecewise-affine. -/
theorem zero : IsPiecewiseAffineFunction 1 (fun _ : ℝ ↦ (0 : ℝ)) :=
  const 0

/-- Scalar multiplication preserves `IsPiecewiseAffineFunction` with the same piece budget `t`. -/
theorem const_mul (c : ℝ) {t : ℕ} {f : ℝ → ℝ} (hf : IsPiecewiseAffineFunction t f) :
    IsPiecewiseAffineFunction t (fun x ↦ c * f x) := by
  obtain ⟨ht, s, hs, hcell⟩ := hf
  refine ⟨ht, s, hs, fun x hx ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hcell x hx
  exact ⟨c * a, c * b, fun y hy hord ↦ by dsimp only; rw [hab y hy hord]; ring⟩

/-- Pointwise negation preserves `IsPiecewiseAffineFunction` with the same piece budget `t`. -/
theorem neg {t : ℕ} {f : ℝ → ℝ} (hf : IsPiecewiseAffineFunction t f) :
    IsPiecewiseAffineFunction t (fun x ↦ -f x) := by
  simpa using hf.const_mul (-1)

/-- The sum of a `t₁`-piecewise-affine function and a `t₂`-piecewise-affine function is
`(t₁ + t₂ - 1)`-piecewise-affine on the merged pivot set `s₁ ∪ s₂`. -/
theorem add {t₁ t₂ : ℕ} {f g : ℝ → ℝ} (hf : IsPiecewiseAffineFunction t₁ f)
    (hg : IsPiecewiseAffineFunction t₂ g) :
    IsPiecewiseAffineFunction (t₁ + t₂ - 1) (fun x ↦ f x + g x) := by
  classical
  obtain ⟨ht₁, s₁, hs₁, hcf⟩ := hf
  obtain ⟨ht₂, s₂, hs₂, hcg⟩ := hg
  refine ⟨by omega, s₁ ∪ s₂, ?_, fun x hx ↦ ?_⟩
  · have hcu := Finset.card_union_le s₁ s₂
    omega
  · simp only [Finset.coe_union, mem_union, not_or] at hx
    obtain ⟨a₁, b₁, h₁⟩ := hcf x hx.1
    obtain ⟨a₂, b₂, h₂⟩ := hcg x hx.2
    refine ⟨a₁ + a₂, b₁ + b₂, fun y hy hord ↦ ?_⟩
    simp only [Finset.coe_union, mem_union, not_or] at hy
    dsimp only
    rw [h₁ y hy.1 (fun z hz ↦ hord z (Finset.mem_union_left s₂ hz)),
      h₂ y hy.2 (fun z hz ↦ hord z (Finset.mem_union_right s₁ hz))]
    ring

/-- The difference of a `t₁`-piecewise-affine function and a `t₂`-piecewise-affine function is
`(t₁ + t₂ - 1)`-piecewise-affine. -/
theorem sub {t₁ t₂ : ℕ} {f g : ℝ → ℝ} (hf : IsPiecewiseAffineFunction t₁ f)
    (hg : IsPiecewiseAffineFunction t₂ g) :
    IsPiecewiseAffineFunction (t₁ + t₂ - 1) (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Precomposition with an arbitrary affine map `x ↦ a * x + b` preserves
`IsPiecewiseAffineFunction` with the same piece budget `t`. -/
theorem comp_affine {t : ℕ} {f : ℝ → ℝ} (hf : IsPiecewiseAffineFunction t f) (a b : ℝ) :
    IsPiecewiseAffineFunction t (fun x ↦ f (a * x + b)) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using (const (f b)).mono hf.one_le
  obtain ⟨ht, s, hs, hcell⟩ := hf
  let s' : Finset ℝ := s.image (fun z ↦ (z - b) / a)
  have hs' : s'.card + 1 ≤ t := (Nat.add_le_add_right Finset.card_image_le 1).trans hs
  refine ⟨ht, s', hs', fun x hx ↦ ?_⟩
  have hnot : ∀ u : ℝ, u ∉ (s' : Set ℝ) → a * u + b ∉ (s : Set ℝ) := fun u hu hmem ↦
    hu (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨a * u + b, hmem, by field_simp [ha]; ring⟩))
  obtain ⟨α, β, hαβ⟩ := hcell (a * x + b) (hnot x hx)
  refine ⟨α * a, α * b + β, fun y hy hord ↦ ?_⟩
  have hord' : ∀ z ∈ s, z < a * x + b ↔ z < a * y + b := fun z hz ↦ by
    have hzs' : (z - b) / a ∈ s' := Finset.mem_image.mpr ⟨z, hz, rfl⟩
    have heq := hord ((z - b) / a) hzs'
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · have hzx : a * x + b ≠ z := fun h ↦ hnot x hx (h ▸ Finset.mem_coe.mpr hz)
      have hzy : a * y + b ≠ z := fun h ↦ hnot y hy (h ▸ Finset.mem_coe.mpr hz)
      have h1 : (z - b) / a < x ↔ a * x + b < z := by
        rw [div_lt_iff_of_neg ha_neg]; constructor <;> intro h <;> linarith
      have h2 : (z - b) / a < y ↔ a * y + b < z := by
        rw [div_lt_iff_of_neg ha_neg]; constructor <;> intro h <;> linarith
      have hrev : a * x + b < z ↔ a * y + b < z := h1.symm.trans (heq.trans h2)
      constructor <;> intro h
      · by_contra hny
        exact lt_asymm h (hrev.mpr (lt_of_le_of_ne (not_lt.mp hny) hzy))
      · by_contra hnx
        exact lt_asymm h (hrev.mp (lt_of_le_of_ne (not_lt.mp hnx) hzx))
    · have h1 : (z - b) / a < x ↔ z < a * x + b := by
        rw [div_lt_iff₀ ha_pos]; constructor <;> intro h <;> linarith
      have h2 : (z - b) / a < y ↔ z < a * y + b := by
        rw [div_lt_iff₀ ha_pos]; constructor <;> intro h <;> linarith
      exact h1.symm.trans (heq.trans h2)
  dsimp only
  rw [hαβ (a * y + b) (hnot y hy) hord']
  ring

/-- Precomposition with coordinate reflection `x ↦ -x` preserves `IsPiecewiseAffineFunction`
with the same piece budget `t`. -/
theorem comp_neg {t : ℕ} {f : ℝ → ℝ} (hf : IsPiecewiseAffineFunction t f) :
    IsPiecewiseAffineFunction t (fun x ↦ f (-x)) := by
  simpa using hf.comp_affine (-1) 0

/-- Precomposition with translation `x ↦ x - c` preserves `IsPiecewiseAffineFunction` with the
same piece budget `t`. -/
theorem comp_sub {t : ℕ} {f : ℝ → ℝ} (hf : IsPiecewiseAffineFunction t f) (c : ℝ) :
    IsPiecewiseAffineFunction t (fun x ↦ f (x - c)) := by
  simpa [sub_eq_add_neg] using hf.comp_affine 1 (-c)

end IsPiecewiseAffineFunction

private lemma isPiecewiseAffineFunction_sum_indicator_Ioo_of_subset {ι : Type*} [Fintype ι]
    (u v α β : ι → ℝ) {s : Finset ℝ} {t : ℕ}
    (hs : s.card + 1 ≤ t) (hu : ∀ i, u i ∈ s) (hv : ∀ i, v i ∈ s)
    (hdisj : Pairwise fun i j ↦ Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j))) :
    IsPiecewiseAffineFunction t
      (fun x ↦ ∑ i : ι, (Ioo (u i) (v i)).indicator (fun y ↦ α i * y + β i) x) := by
  refine ⟨by omega, s, hs, fun x hx ↦ ?_⟩
  have hmem_iff : ∀ (y : ℝ), y ∉ (s : Set ℝ) → (∀ z ∈ s, z < x ↔ z < y) →
      ∀ i : ι, x ∈ Ioo (u i) (v i) ↔ y ∈ Ioo (u i) (v i) := by
    intro y hy hord i
    have hui : u i ∈ s := hu i
    have hvi : v i ∈ s := hv i
    have hxv : x ≠ v i := fun h ↦ hx (h ▸ Finset.mem_coe.mpr hvi)
    have hyv : y ≠ v i := fun h ↦ hy (h ▸ Finset.mem_coe.mpr hvi)
    refine ⟨fun ⟨hux, hxv'⟩ ↦ ⟨(hord (u i) hui).mp hux, ?_⟩,
      fun ⟨huy, hyv'⟩ ↦ ⟨(hord (u i) hui).mpr huy, ?_⟩⟩
    · exact lt_of_le_of_ne (not_lt.mp ((not_congr (hord (v i) hvi)).mp hxv'.not_gt)) hyv
    · exact lt_of_le_of_ne (not_lt.mp ((not_congr (hord (v i) hvi)).mpr hyv'.not_gt)) hxv
  by_cases hex : ∃ i : ι, x ∈ Ioo (u i) (v i)
  · obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨α i₀, β i₀, fun y hy hord ↦ ?_⟩
    have hyi₀ : y ∈ Ioo (u i₀) (v i₀) := (hmem_iff y hy hord i₀).mp hi₀
    dsimp only
    rw [Finset.sum_eq_single i₀]
    · exact indicator_of_mem hyi₀ _
    · intro j _ hji
      exact indicator_of_notMem (Set.disjoint_left.mp (hdisj hji.symm) hyi₀) _
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · push Not at hex
    refine ⟨0, 0, fun y hy hord ↦ ?_⟩
    dsimp only
    rw [zero_mul, zero_add, Finset.sum_eq_zero]
    intro i _
    exact indicator_of_notMem (fun hyi ↦ hex i ((hmem_iff y hy hord i).mpr hyi)) _

/-- A finite sum of affine functions supported on pairwise disjoint open intervals `(u i, v i)`
indexed by `ι` is `(2 * Fintype.card ι + 1)`-piecewise-affine. -/
theorem isPiecewiseAffineFunction_sum_indicator_Ioo {ι : Type*} [Fintype ι]
    (u v α β : ι → ℝ)
    (hdisj : Pairwise fun i j ↦ Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j))) :
    IsPiecewiseAffineFunction (2 * Fintype.card ι + 1)
      (fun x ↦ ∑ i : ι, (Ioo (u i) (v i)).indicator (fun y ↦ α i * y + β i) x) := by
  classical
  let s : Finset ℝ := Finset.univ.biUnion fun i : ι ↦ ({u i, v i} : Finset ℝ)
  have hcard : s.card ≤ 2 * Fintype.card ι := by
    calc s.card
      _ ≤ ∑ i : ι, ({u i, v i} : Finset ℝ).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : ι, 2 := Finset.sum_le_sum fun i _ ↦ Finset.card_insert_le (u i) {v i}
      _ = 2 * Fintype.card ι := by simp [mul_comm]
  exact isPiecewiseAffineFunction_sum_indicator_Ioo_of_subset u v α β
    (Nat.add_le_add_right hcard 1)
    (fun i ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩)
    (fun i ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩) hdisj

/-- A finite sum of affine functions supported on contiguous open intervals `(a i, a (i + 1))`
along a nondecreasing grid `a : Fin (k + 1) → ℝ` is `(k + 2)`-piecewise-affine. -/
theorem isPiecewiseAffineFunction_sum_indicator_Ioo_adjacent {k : ℕ}
    (a : Fin (k + 1) → ℝ) (ha : Monotone a) (α β : Fin k → ℝ) :
    IsPiecewiseAffineFunction (k + 2)
      (fun x ↦ ∑ i : Fin k,
        (Ioo (a i.castSucc) (a i.succ)).indicator (fun y ↦ α i * y + β i) x) := by
  classical
  let s : Finset ℝ := Finset.univ.image a
  have hcard : s.card + 1 ≤ k + 2 := by
    have h1 : s.card ≤ k + 1 := Finset.card_image_le.trans (by simp)
    omega
  refine isPiecewiseAffineFunction_sum_indicator_Ioo_of_subset
    (fun i : Fin k ↦ a i.castSucc) (fun i : Fin k ↦ a i.succ) α β hcard
    (fun i ↦ Finset.mem_image_of_mem a (Finset.mem_univ _))
    (fun i ↦ Finset.mem_image_of_mem a (Finset.mem_univ _)) ?_
  intro i j hij
  rw [Set.disjoint_left]
  intro y hyi hyj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : a i.succ ≤ a j.castSucc := ha (Fin.succ_le_castSucc_iff.mpr hlt)
    linarith [hyi.2, hyj.1]
  · have hle : a j.succ ≤ a i.castSucc := ha (Fin.succ_le_castSucc_iff.mpr hgt)
    linarith [hyj.2, hyi.1]

/-- A Lebesgue probability density `f : ℝ → ℝ` with at most `t` affine pieces. -/
def IsPiecewiseAffineDensity (t : ℕ) (f : ℝ → ℝ) : Prop :=
  InformationTheory.IsProbabilityDensity f ∧ IsPiecewiseAffineFunction t f

/-- Unfolding characterization of `IsPiecewiseAffineDensity`. -/
theorem isPiecewiseAffineDensity_iff {t : ℕ} {f : ℝ → ℝ} :
    IsPiecewiseAffineDensity t f ↔
      InformationTheory.IsProbabilityDensity f ∧ IsPiecewiseAffineFunction t f :=
  Iff.rfl

namespace IsPiecewiseAffineDensity

/-- Extract `InformationTheory.IsProbabilityDensity` from `IsPiecewiseAffineDensity`. -/
theorem isProbabilityDensity {t : ℕ} {f : ℝ → ℝ} (hf : IsPiecewiseAffineDensity t f) :
    InformationTheory.IsProbabilityDensity f :=
  hf.1

/-- Extract `IsPiecewiseAffineFunction` from `IsPiecewiseAffineDensity`. -/
theorem isPiecewiseAffineFunction {t : ℕ} {f : ℝ → ℝ} (hf : IsPiecewiseAffineDensity t f) :
    IsPiecewiseAffineFunction t f :=
  hf.2

/-- Monotonicity of `IsPiecewiseAffineDensity` in the piece budget `t`. -/
theorem mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) {f : ℝ → ℝ} (hf : IsPiecewiseAffineDensity t₁ f) :
    IsPiecewiseAffineDensity t₂ f :=
  ⟨hf.1, hf.2.mono h⟩

end IsPiecewiseAffineDensity

private lemma affine_eq_zero_of_ray_prob {f : ℝ → ℝ}
    (hprob : InformationTheory.IsProbabilityDensity f)
    {p a b : ℝ} (hray : ∀ y > p, f y = a * y + b) : a = 0 ∧ b = 0 := by
  have h_not_neg : ¬ a < 0 := by
    intro ha
    let y := max (p + 1) ((b + 1) / (-a))
    have hyp : p < y := (lt_add_one p).trans_le (le_max_left _ _)
    have hfy : f y = a * y + b := hray y hyp
    have hneg : a * y + b ≤ -1 := by
      have h1 : (b + 1) / (-a) ≤ y := le_max_right _ _
      have h2 := (div_le_iff₀ (neg_pos.mpr ha)).mp h1
      linarith
    linarith [hprob.nonneg y]
  have ha_nn : 0 ≤ a := not_lt.mp h_not_neg
  have hb_of_zero : a = 0 → b = 0 := by
    intro ha0
    have hfp1 : 0 ≤ b := by
      have h1 := hprob.nonneg (p + 1)
      rw [hray (p + 1) (lt_add_one p), ha0, zero_mul, zero_add] at h1
      exact h1
    rcases hfp1.eq_or_lt with hb0 | hb_pos
    · exact hb0.symm
    · have hle : ∫ y in Ioc (p + 1) (p + 1 + 2 / b), f y ≤ 1 :=
        (setIntegral_le_integral hprob.integrable
          (Filter.Eventually.of_forall hprob.nonneg)).trans_eq hprob.integral_eq_one
      have hge : 2 ≤ ∫ y in Ioc (p + 1) (p + 1 + 2 / b), f y := by
        have hcongr : ∫ y in Ioc (p + 1) (p + 1 + 2 / b), f y =
            ∫ _y in Ioc (p + 1) (p + 1 + 2 / b), b :=
          setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
            simpa [ha0] using hray y ((lt_add_one p).trans hy.1)
        rw [hcongr, setIntegral_const,
          Real.volume_real_Ioc_of_le (by linarith [div_pos zero_lt_two hb_pos])]
        simp only [smul_eq_mul]
        field_simp [hb_pos.ne']
        ring_nf
        exact le_rfl
      linarith
  rcases ha_nn.eq_or_lt with rfl | ha_pos
  · exact ⟨rfl, hb_of_zero rfl⟩
  · exfalso
    let y₀ := max (p + 1) ((1 - b) / a)
    have hle : ∫ y in Ioc y₀ (y₀ + 2), f y ≤ 1 :=
      (setIntegral_le_integral hprob.integrable
        (Filter.Eventually.of_forall hprob.nonneg)).trans_eq hprob.integral_eq_one
    have hge : 2 ≤ ∫ y in Ioc y₀ (y₀ + 2), f y := by
      calc (2 : ℝ)
        _ = ∫ _y in Ioc y₀ (y₀ + 2), (1 : ℝ) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]; norm_num
        _ ≤ ∫ y in Ioc y₀ (y₀ + 2), f y := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) hprob.integrable.integrableOn
            measurableSet_Ioc fun y hy ↦ ?_
          have hyp : p < y := ((lt_add_one p).trans_le (le_max_left _ _)).trans hy.1
          rw [hray y hyp]
          have hy0 : (1 - b) / a ≤ y := (le_max_right _ _).trans hy.1.le
          have hmul := (div_le_iff₀ ha_pos).mp hy0
          linarith
    linarith

/-- No Lebesgue probability density on `ℝ` can be represented with `t ≤ 2` affine pieces. -/
theorem not_exists_isPiecewiseAffineDensity_of_le_two {t : ℕ} (ht : t ≤ 2) :
    ¬ ∃ f : ℝ → ℝ, IsPiecewiseAffineDensity t f := by
  rintro ⟨f, hprob, -, s, hs_card, hcell⟩
  have hsc : s.card ≤ 1 := by omega
  obtain ⟨p, hp⟩ : ∃ p : ℝ, (s : Set ℝ) ⊆ {p} := by
    rcases Finset.card_le_one_iff_subset_singleton.mp hsc with ⟨p, hp⟩
    exact ⟨p, fun x hx ↦ by simpa using hp (Finset.mem_coe.mp hx)⟩
  have hpos_zero : ∀ y > p, f y = 0 := by
    have hp1 : p + 1 ∉ (s : Set ℝ) := fun h ↦ by linarith [mem_singleton_iff.mp (hp h)]
    obtain ⟨a, b, hab⟩ := hcell (p + 1) hp1
    have hray : ∀ y > p, f y = a * y + b := fun y hy ↦ hab y
      (fun h ↦ by linarith [mem_singleton_iff.mp (hp h)])
      (fun z hz ↦ by
        have hzp : z = p := mem_singleton_iff.mp (hp (Finset.mem_coe.mpr hz))
        subst hzp; exact ⟨fun _ ↦ hy, fun _ ↦ lt_add_one z⟩)
    obtain ⟨rfl, rfl⟩ := affine_eq_zero_of_ray_prob hprob hray
    intro y hy; simpa using hray y hy
  have hneg_zero : ∀ y < p, f y = 0 := by
    have hp1 : p - 1 ∉ (s : Set ℝ) := fun h ↦ by linarith [mem_singleton_iff.mp (hp h)]
    obtain ⟨a, b, hab⟩ := hcell (p - 1) hp1
    have hray_neg : ∀ y < p, f y = a * y + b := fun y hy ↦ hab y
      (fun h ↦ by linarith [mem_singleton_iff.mp (hp h)])
      (fun z hz ↦ by
        have hzp : z = p := mem_singleton_iff.mp (hp (Finset.mem_coe.mpr hz))
        subst hzp; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
    have hprob_neg : InformationTheory.IsProbabilityDensity (fun x ↦ f (-x)) :=
      InformationTheory.isProbabilityDensity_iff.mpr
        ⟨fun x ↦ hprob.nonneg (-x), hprob.integrable.comp_neg,
          (integral_neg_eq_self f volume).trans hprob.integral_eq_one⟩
    have hray' : ∀ y > -p, f (-y) = (-a) * y + b := fun y hy ↦ by
      simpa [neg_mul, mul_neg] using hray_neg (-y) (neg_lt.mp hy)
    obtain ⟨ha0, rfl⟩ := affine_eq_zero_of_ray_prob hprob_neg hray'
    have ha : a = 0 := neg_eq_zero.mp ha0
    subst ha
    intro y hy; simpa using hray_neg y hy
  have hp_ae : ∀ᵐ y : ℝ ∂volume, y ≠ p := by
    rw [ae_iff]; simp
  have hae : f =ᵐ[volume] (0 : ℝ → ℝ) := by
    filter_upwards [hp_ae] with y hy
    rcases lt_trichotomy y p with hlt | rfl | hgt
    · exact hneg_zero y hlt
    · exact absurd rfl hy
    · exact hpos_zero y hgt
  have hint0 : ∫ x, f x = 0 := (integral_congr_ae hae).trans (integral_zero ℝ ℝ)
  linarith [hprob.integral_eq_one]

/-- The uniform density `(Ioo 0 1).indicator 1` is a `3`-piecewise-affine probability density. -/
theorem exists_isPiecewiseAffineDensity_three :
    ∃ f : ℝ → ℝ, IsPiecewiseAffineDensity 3 f := by
  have hpwl0 := isPiecewiseAffineFunction_sum_indicator_Ioo (fun _ : Unit ↦ (0 : ℝ))
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ h ↦ absurd (Subsingleton.elim _ _) h)
  let f : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hpwl : IsPiecewiseAffineFunction 3 f := by
    have hcard : 2 * Fintype.card Unit + 1 = 3 := by simp
    have hfun : (fun x ↦ ∑ _i : Unit, (Ioo (0 : ℝ) 1).indicator (fun y ↦ 0 * y + 1) x) = f := by
      ext x; simp [f]
    rwa [hcard, hfun] at hpwl0
  refine ⟨f, InformationTheory.isProbabilityDensity_iff.mpr ⟨?_, ?_, ?_⟩, hpwl⟩
  · intro x; exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp)
  · rw [integral_indicator measurableSet_Ioo, setIntegral_const,
      Real.volume_real_Ioo_of_le zero_le_one]
    norm_num

/-! ### Elementary exponential and convex-slope inequalities -/

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right h (mul_nonneg zero_le_two hpos.le)
  rw [show (-(1 / 2 : ℝ) + 1) * (2 * Real.exp (1 / 2)) = Real.exp (1 / 2) by ring,
    show Real.exp (-(1 / 2 : ℝ)) * (2 * Real.exp (1 / 2)) =
      2 * (Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2)) by ring,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

private lemma exp_neg_sub_linear_bounds {w : ℝ} (hw : |w| ≤ 1 / 2) :
    0 ≤ Real.exp (-w) - (1 - w) ∧ Real.exp (-w) - (1 - w) ≤ w ^ 2 := by
  obtain ⟨hw1, hw2⟩ := abs_le.mp hw
  refine ⟨by linarith [Real.add_one_le_exp (-w)], ?_⟩
  have h1 : 0 ≤ 1 + w / 4 := by linarith
  have h2 : 1 + w / 4 ≤ Real.exp (w / 4) := by linarith [Real.add_one_le_exp (w / 4)]
  have h3 : (1 + w / 4) ^ 4 ≤ Real.exp w := by
    calc (1 + w / 4) ^ 4
      _ ≤ (Real.exp (w / 4)) ^ 4 := pow_le_pow_left₀ h1 h2 4
      _ = Real.exp w := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hpoly : 1 ≤ (1 - w + w ^ 2) * (1 + w / 4) ^ 4 := by
    have hid : (1 - w + w ^ 2) * (1 + w / 4) ^ 4 - 1 =
        (w ^ 2 / 256) * ((96 + 176 * w) + w ^ 2 * (81 + 15 * w) + w ^ 4) := by ring
    have hnn : 0 ≤ (w ^ 2 / 256) * ((96 + 176 * w) + w ^ 2 * (81 + 15 * w) + w ^ 4) :=
      mul_nonneg (by positivity) (add_nonneg (add_nonneg (by linarith)
        (mul_nonneg (sq_nonneg w) (by linarith))) (by positivity))
    linarith
  have hpos : 0 ≤ 1 - w + w ^ 2 := by
    have hsq : 0 ≤ (w - 1 / 2) ^ 2 := sq_nonneg _
    linarith [show 1 - w + w ^ 2 = (w - 1 / 2) ^ 2 + 3 / 4 by ring]
  have h4 : 1 ≤ (1 - w + w ^ 2) * Real.exp w :=
    hpoly.trans (mul_le_mul_of_nonneg_left h3 hpos)
  have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-w)).le
  rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h5
  linarith

private lemma exp_neg_sub_exp_neg_le {a b : ℝ} (hab : a ≤ b) :
    0 ≤ Real.exp (-a) - Real.exp (-b) ∧
      Real.exp (-a) - Real.exp (-b) ≤ Real.exp (-a) * (b - a) := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab)), ?_⟩
  have h1 : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
  have h2 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  rw [h2]; exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

private lemma subgradient_rightDeriv {J : Set ℝ} {ψ : ℝ → ℝ} (hJ : IsOpen J)
    (hψ : ConvexOn ℝ J ψ) {m y : ℝ} (hm : m ∈ J) (hy : y ∈ J) :
    ψ m + derivWithin ψ (Ioi m) m * (y - m) ≤ ψ y := by
  have hmi : m ∈ interior J := by rwa [hJ.interior_eq]
  rcases lt_trichotomy m y with hmy | rfl | hym
  · have hs : derivWithin ψ (Ioi m) m ≤ (ψ y - ψ m) / (y - m) := by
      simpa [slope_def_field] using hψ.rightDeriv_le_slope_of_mem_interior hmi hy hmy
    linarith [(le_div_iff₀ (sub_pos.mpr hmy)).mp hs]
  · simp
  · have hs : (ψ m - ψ y) / (m - y) ≤ derivWithin ψ (Ioi m) m := by
      simpa [slope_def_field] using (hψ.slope_le_leftDeriv_of_mem_interior hy hmi hym).trans
        (hψ.leftDeriv_le_rightDeriv_of_mem_interior hmi)
    linarith [(div_le_iff₀ (sub_pos.mpr hym)).mp hs]

private lemma deviation_subgradient_le {J : Set ℝ} {ψ : ℝ → ℝ} (hJ : IsOpen J)
    (hψ : ConvexOn ℝ J ψ) {u v y : ℝ} (huv : u < v) (hsub : Icc u v ⊆ J) (hy : y ∈ Icc u v) :
    ψ y - ψ ((u + v) / 2) - derivWithin ψ (Ioi ((u + v) / 2)) ((u + v) / 2) * (y - (u + v) / 2) ≤
      (derivWithin ψ (Iio v) v - derivWithin ψ (Ioi u) u) * ((v - u) / 2) := by
  set m := (u + v) / 2
  set s := derivWithin ψ (Ioi m) m
  have hum : u < m := by dsimp [m]; linarith
  have hmv : m < v := by dsimp [m]; linarith
  have huJ : u ∈ J := hsub ⟨le_rfl, huv.le⟩
  have hmJ : m ∈ J := hsub ⟨hum.le, hmv.le⟩
  have hvJ : v ∈ J := hsub ⟨huv.le, le_rfl⟩
  have hyJ : y ∈ J := hsub hy
  have hui : u ∈ interior J := by rwa [hJ.interior_eq]
  have hmi : m ∈ interior J := by rwa [hJ.interior_eq]
  have hvi : v ∈ interior J := by rwa [hJ.interior_eq]
  have hus : derivWithin ψ (Ioi u) u ≤ s := hψ.monotoneOn_rightDeriv hui hmi hum.le
  have hsv : s ≤ derivWithin ψ (Iio v) v :=
    (hψ.rightDeriv_le_slope_of_mem_interior hmi hvJ hmv).trans
      (hψ.slope_le_leftDeriv_of_mem_interior hmJ hvi hmv)
  rcases lt_trichotomy m y with hmy | rfl | hym
  · have hslope : (ψ y - ψ m) / (y - m) ≤ derivWithin ψ (Iio v) v := by
      rcases hy.2.eq_or_lt with rfl | hyv
      · simpa [slope_def_field] using hψ.slope_le_leftDeriv_of_mem_interior hmJ hvi hmv
      · refine (hψ.secant_mono_aux2 hmJ hvJ hmy hyv).trans ?_
        simpa [slope_def_field] using hψ.slope_le_leftDeriv_of_mem_interior hmJ hvi hmv
    have hmul := (div_le_iff₀ (sub_pos.mpr hmy)).mp hslope
    have hdiff : y - m ≤ (v - u) / 2 := by dsimp [m]; linarith [hy.2]
    have hprod := mul_le_mul (sub_le_sub_left hus (derivWithin ψ (Iio v) v)) hdiff
      (sub_pos.mpr hmy).le (by linarith)
    linarith [show (derivWithin ψ (Iio v) v - s) * (y - m) =
      derivWithin ψ (Iio v) v * (y - m) - s * (y - m) by ring]
  · simp only [sub_self, mul_zero]; exact mul_nonneg (by linarith) (by linarith)
  · have hslope : derivWithin ψ (Ioi u) u ≤ (ψ m - ψ y) / (m - y) := by
      rcases hy.1.eq_or_lt with rfl | huy
      · simpa [slope_def_field] using hψ.rightDeriv_le_slope_of_mem_interior hui hmJ hum
      · have h1 : derivWithin ψ (Ioi u) u ≤ (ψ y - ψ u) / (y - u) := by
          simpa [slope_def_field] using hψ.rightDeriv_le_slope_of_mem_interior hui hyJ huy
        exact h1.trans (hψ.slope_mono_adjacent huJ hmJ huy hym)
    have hmul := (le_div_iff₀ (sub_pos.mpr hym)).mp hslope
    have hdiff : m - y ≤ (v - u) / 2 := by dsimp [m]; linarith [hy.1]
    have hprod := mul_le_mul (sub_le_sub_right hsv (derivWithin ψ (Ioi u) u)) hdiff
      (sub_pos.mpr hym).le (by linarith)
    linarith [show (s - derivWithin ψ (Ioi u) u) * (m - y) =
      -derivWithin ψ (Ioi u) u * (m - y) - s * (y - m) by ring,
      show -derivWithin ψ (Ioi u) u * (m - y) = -(derivWithin ψ (Ioi u) u * (m - y)) by ring]

private lemma leftDeriv_le_of_forall_lt {J : Set ℝ} {ψ : ℝ → ℝ} (hJ : IsOpen J)
    (hψ : ConvexOn ℝ J ψ) (hcont : ContinuousOn ψ J) {u₀ V K : ℝ} (huV : u₀ < V) (hV : V ∈ J)
    (hbound : ∀ w ∈ J, u₀ < w → w < V → derivWithin ψ (Ioi w) w ≤ K) :
    derivWithin ψ (Iio V) V ≤ K := by
  have hVi : V ∈ interior J := by rwa [hJ.interior_eq]
  rw [hψ.leftDeriv_eq_sSup_slope_of_mem_interior hVi]
  obtain ⟨a, b, hVab, habJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hV)
  have hmidJ : (a + V) / 2 ∈ J := habJ ⟨by linarith [hVab.1], by linarith [hVab.1, hVab.2]⟩
  refine csSup_le ⟨slope ψ V ((a + V) / 2), (a + V) / 2, ⟨hmidJ, by linarith [hVab.1]⟩, rfl⟩ ?_
  rintro _ ⟨y, ⟨hyJ, hyV⟩, rfl⟩
  let c := max (max y u₀) a
  have hcV : c < V := max_lt (max_lt hyV huV) hVab.1
  let w : ℕ → ℝ := fun k ↦ V - (V - c) / ((k : ℝ) + 2)
  have hw_gt_c : ∀ k : ℕ, c < w k := fun k ↦ by
    dsimp [w]
    have hgt1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [div_lt_self (sub_pos.mpr hcV) hgt1]
  have hw_lt_V : ∀ k : ℕ, w k < V := fun k ↦ by
    dsimp [w]; linarith [div_pos (sub_pos.mpr hcV) (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
  have hw_tend : Tendsto w atTop (𝓝 V) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h0 : Tendsto (fun k : ℕ ↦ (V - c) * ((1 : ℝ) / ((k : ℝ) + 1 + 1))) atTop (𝓝 0) := by
      simpa [Nat.cast_add, add_assoc] using tendsto_const_nhds.mul h1
    rw [show w = fun k : ℕ ↦ V - (V - c) * ((1 : ℝ) / ((k : ℝ) + 1 + 1)) by
      ext k; dsimp [w]; ring]
    simpa using tendsto_const_nhds.sub h0
  have hquot_tend : Tendsto (fun k : ℕ ↦ (ψ (w k) - ψ y) / (w k - y)) atTop
      (𝓝 ((ψ V - ψ y) / (V - y))) :=
    (((hcont V hV).continuousAt (hJ.mem_nhds hV)).tendsto.comp hw_tend |>.sub
      tendsto_const_nhds).div (hw_tend.sub tendsto_const_nhds) (sub_ne_zero.mpr hyV.ne')
  have hle_seq : ∀ k : ℕ, (ψ (w k) - ψ y) / (w k - y) ≤ K := fun k ↦ by
    have hck := hw_gt_c k
    have hvk := hw_lt_V k
    have hyw : y < w k := ((le_max_left y u₀).trans (le_max_left _ a)).trans_lt hck
    have huw : u₀ < w k := ((le_max_right y u₀).trans (le_max_left _ a)).trans_lt hck
    have hwJ : w k ∈ J := habJ ⟨(le_max_right _ a).trans_lt hck, hvk.trans hVab.2⟩
    have hwi : w k ∈ interior J := by rwa [hJ.interior_eq]
    have hs1 : (ψ (w k) - ψ y) / (w k - y) ≤ derivWithin ψ (Iio (w k)) (w k) := by
      simpa [slope_def_field] using hψ.slope_le_leftDeriv_of_mem_interior hyJ hwi hyw
    exact (hs1.trans (hψ.leftDeriv_le_rightDeriv_of_mem_interior hwi)).trans
      (hbound (w k) hwJ huw hvk)
  have hlim := le_of_tendsto hquot_tend (Filter.Eventually.of_forall hle_seq)
  rwa [slope_comm, slope_def_field]

/-! ### Single-cell midpoint affine approximation -/

private lemma sum_leftDeriv_sub_rightDeriv_le {J : Set ℝ} {ψ : ℝ → ℝ} (hJ : IsOpen J)
    (hψ : ConvexOn ℝ J ψ) {node : ℕ → ℝ} :
    ∀ k : ℕ, (∀ j ≤ k, node j ∈ J) →
      ∑ j ∈ Finset.range k,
        (derivWithin ψ (Iio (node (j + 1))) (node (j + 1)) -
          derivWithin ψ (Ioi (node j)) (node j)) ≤
        if k = 0 then 0 else derivWithin ψ (Iio (node k)) (node k) -
          derivWithin ψ (Ioi (node 0)) (node 0)
  | 0, _ => by simp
  | 1, _ => by simp
  | k + 2, hmem => by
    rw [Finset.sum_range_succ, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have ih := sum_leftDeriv_sub_rightDeriv_le hJ hψ (k + 1)
      (fun j hj ↦ hmem j (hj.trans (Nat.le_succ _)))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at ih
    have hki : node (k + 1) ∈ interior J := by
      rw [hJ.interior_eq]; exact hmem (k + 1) (Nat.le_succ _)
    linarith [hψ.leftDeriv_le_rightDeriv_of_mem_interior hki]

private lemma cell_midpoint_approx {J : Set ℝ} {ψ : ℝ → ℝ} (hJ : IsOpen J)
    (hψ : ConvexOn ℝ J ψ) (hcont : ContinuousOn ψ J) {M₀ U V : ℝ} (hM₀ : 0 ≤ M₀)
    (hUV : U < V) (hsub : Icc U V ⊆ J) (hdU : 0 ≤ derivWithin ψ (Ioi U) U)
    (hheight : ψ V - ψ U ≤ 1) (hprod : (V - U) * derivWithin ψ (Iio V) V ≤ 3)
    {m : ℕ} (hm : 3 ≤ m) :
    let h := (V - U) / (m : ℝ)
    let node : ℕ → ℝ := fun j ↦ U + (j : ℝ) * h
    let mid : ℕ → ℝ := fun j ↦ (node j + node (j + 1)) / 2
    let L_fn : ℕ → ℝ → ℝ := fun j y ↦
      M₀ * Real.exp (-ψ (mid j)) * (1 - derivWithin ψ (Ioi (mid j)) (mid j) * (y - mid j))
    (∀ j < m, ∀ y ∈ Ioo (node j) (node (j + 1)), 0 ≤ L_fn j y) ∧
      ∑ j ∈ Finset.range m, ∫ y in Ioo (node j) (node (j + 1)),
        |M₀ * Real.exp (-ψ y) - L_fn j y| ≤
          (6 * Real.exp 1 / (m : ℝ) ^ 2) * ∫ y in Ioo U V, M₀ * Real.exp (-ψ y) := by
  intro h node mid L_fn
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hUV) hm_pos
  have hnode_Zero : node 0 = U := by simp [node]
  have hnode_m : node m = V := by
    dsimp [node, h]; rw [mul_div_cancel₀ _ hm_pos.ne', add_sub_cancel]
  have hnode_step : ∀ j : ℕ, node (j + 1) - node j = h := fun j ↦ by
    dsimp [node]; push_cast; ring
  have hnode_lt : ∀ j : ℕ, node j < node (j + 1) := fun j ↦ by linarith [hnode_step j]
  have hnode_mem : ∀ j ≤ m, node j ∈ Icc U V := fun j hj ↦ by
    refine ⟨by dsimp [node]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hh_pos.le], ?_⟩
    rw [← hnode_m]; dsimp [node]
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hj) hh_pos.le]
  have hψ_mono : ∀ {x y : ℝ}, x ∈ Icc U V → y ∈ Icc U V → x ≤ y → ψ x ≤ ψ y := by
    intro x y hx hy hxy
    have hUi : U ∈ interior J := by rw [hJ.interior_eq]; exact hsub ⟨le_rfl, hUV.le⟩
    have hxi : x ∈ interior J := by rw [hJ.interior_eq]; exact hsub hx
    have hdx : 0 ≤ derivWithin ψ (Ioi x) x := hdU.trans (hψ.monotoneOn_rightDeriv hUi hxi hx.1)
    have hnn : 0 ≤ derivWithin ψ (Ioi x) x * (y - x) := mul_nonneg hdx (sub_nonneg.mpr hxy)
    linarith [subgradient_rightDeriv hJ hψ (hsub hx) (hsub hy)]
  set S := derivWithin ψ (Iio V) V
  have hmid_bounds : ∀ j < m, 0 ≤ derivWithin ψ (Ioi (mid j)) (mid j) ∧
      derivWithin ψ (Ioi (mid j)) (mid j) ≤ S := by
    intro j hj
    have hu_mem := hnode_mem j hj.le
    have hv_mem := hnode_mem (j + 1) hj
    have hm_mem : mid j ∈ Icc U V := ⟨by dsimp [mid]; linarith [hu_mem.1, hv_mem.1],
      by dsimp [mid]; linarith [hu_mem.2, hv_mem.2]⟩
    have hUi : U ∈ interior J := by rw [hJ.interior_eq]; exact hsub ⟨le_rfl, hUV.le⟩
    have hmi : mid j ∈ interior J := by rw [hJ.interior_eq]; exact hsub hm_mem
    have hvi : node (j + 1) ∈ interior J := by rw [hJ.interior_eq]; exact hsub hv_mem
    have hVi : V ∈ interior J := by rw [hJ.interior_eq]; exact hsub ⟨hUV.le, le_rfl⟩
    have hmv : mid j < node (j + 1) := by dsimp [mid]; linarith [hnode_lt j]
    refine ⟨hdU.trans (hψ.monotoneOn_rightDeriv hUi hmi hm_mem.1), ?_⟩
    exact ((hψ.rightDeriv_le_slope_of_mem_interior hmi (hsub hv_mem) hmv).trans
      (hψ.slope_le_leftDeriv_of_mem_interior (hsub hm_mem) hvi hmv)).trans
      (hψ.monotoneOn_leftDeriv hvi hVi hv_mem.2)
  have hS_nn : 0 ≤ S := (hmid_bounds 0 (by omega)).1.trans (hmid_bounds 0 (by omega)).2
  have hw_bound : ∀ j < m, ∀ y ∈ Ioo (node j) (node (j + 1)),
      |derivWithin ψ (Ioi (mid j)) (mid j) * (y - mid j)| ≤ 1 / 2 := by
    intro j hj y hy
    obtain ⟨hs_nn, hs_le⟩ := hmid_bounds j hj
    have hydiff : |y - mid j| ≤ h / 2 :=
      abs_le.mpr ⟨by dsimp [mid]; linarith [hy.1, hy.2, hnode_step j],
        by dsimp [mid]; linarith [hy.1, hy.2, hnode_step j]⟩
    rw [abs_mul, abs_of_nonneg hs_nn]
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    calc derivWithin ψ (Ioi (mid j)) (mid j) * |y - mid j|
      _ ≤ S * (h / 2) := mul_le_mul hs_le hydiff (abs_nonneg _) hS_nn
      _ = ((V - U) * S) / (2 * (m : ℝ)) := by dsimp [h]; ring
      _ ≤ 3 / (2 * (m : ℝ)) := div_le_div_of_nonneg_right hprod (by positivity)
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  refine ⟨fun j hj y hy ↦ mul_nonneg (mul_nonneg hM₀ (Real.exp_pos _).le)
    (by linarith [(abs_le.mp (hw_bound j hj y hy)).2]), ?_⟩
  have hcell_int : ∀ j < m, ∫ y in Ioo (node j) (node (j + 1)),
      |M₀ * Real.exp (-ψ y) - L_fn j y| ≤
        M₀ * Real.exp (-ψ U) * (h ^ 2 *
          (derivWithin ψ (Iio (node (j + 1))) (node (j + 1)) -
            derivWithin ψ (Ioi (node j)) (node j)) + S ^ 2 * h ^ 3 / 4) := by
    intro j hj
    let Cj : ℝ := M₀ * Real.exp (-ψ U) * (h *
      (derivWithin ψ (Iio (node (j + 1))) (node (j + 1)) -
        derivWithin ψ (Ioi (node j)) (node j)) + S ^ 2 * h ^ 2 / 4)
    have hu_mem := hnode_mem j hj.le
    have hv_mem := hnode_mem (j + 1) hj
    have hsub_j : Icc (node j) (node (j + 1)) ⊆ J :=
      (Icc_subset_Icc hu_mem.1 hv_mem.2).trans hsub
    have hint_err : IntegrableOn (fun y ↦ |M₀ * Real.exp (-ψ y) - L_fn j y|)
        (Ioo (node j) (node (j + 1))) volume := by
      have hc1 : ContinuousOn (fun y ↦ M₀ * Real.exp (-ψ y)) (Icc (node j) (node (j + 1))) :=
        continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (hcont.mono hsub_j).neg)
      have hc2 : ContinuousOn (L_fn j) (Icc (node j) (node (j + 1))) :=
        (continuous_const.mul (continuous_const.sub
          (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
      exact (hc1.sub hc2).abs.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hpt : ∀ y ∈ Ioo (node j) (node (j + 1)),
        |M₀ * Real.exp (-ψ y) - L_fn j y| ≤ Cj := by
      intro y hy
      have hm_mem : mid j ∈ Icc U V := ⟨by dsimp [mid]; linarith [hu_mem.1, hv_mem.1],
        by dsimp [mid]; linarith [hu_mem.2, hv_mem.2]⟩
      have hy_UV : y ∈ Icc U V := ⟨hu_mem.1.trans hy.1.le, hy.2.le.trans hv_mem.2⟩
      set w := derivWithin ψ (Ioi (mid j)) (mid j) * (y - mid j)
      have hw_abs : |w| ≤ 1 / 2 := hw_bound j hj y hy
      let Ty := M₀ * Real.exp (-ψ (mid j)) * Real.exp (-w)
      have hexp_mid_le : Real.exp (-ψ (mid j)) ≤ Real.exp (-ψ U) :=
        Real.exp_le_exp.mpr (neg_le_neg (hψ_mono ⟨le_rfl, hUV.le⟩ hm_mem hm_mem.1))
      have hTy_le : Ty ≤ 2 * M₀ * Real.exp (-ψ U) := by
        have hexpw : Real.exp (-w) ≤ 2 :=
          (Real.exp_le_exp.mpr (neg_le.mp (abs_le.mp hw_abs).1)).trans exp_half_le_two
        calc Ty = M₀ * (Real.exp (-ψ (mid j)) * Real.exp (-w)) := by ring
          _ ≤ M₀ * (Real.exp (-ψ U) * 2) := mul_le_mul_of_nonneg_left
              (mul_le_mul hexp_mid_le hexpw (Real.exp_pos _).le (Real.exp_pos _).le) hM₀
          _ = 2 * M₀ * Real.exp (-ψ U) := by ring
      have hsubg := subgradient_rightDeriv hJ hψ (hsub hm_mem) (hsub hy_UV)
      have hdev := deviation_subgradient_le hJ hψ (hnode_lt j) hsub_j ⟨hy.1.le, hy.2.le⟩
      rw [hnode_step j] at hdev
      have hexp_diff := exp_neg_sub_exp_neg_le hsubg
      have hTy_eq : M₀ * Real.exp (-(ψ (mid j) + w)) = Ty := by
        dsimp [Ty]; rw [neg_add, Real.exp_add, ← mul_assoc]
      have hterm1_nn : 0 ≤ Ty - M₀ * Real.exp (-ψ y) := by
        rw [← hTy_eq, ← mul_sub]; exact mul_nonneg hM₀ hexp_diff.1
      have hterm1_le : Ty - M₀ * Real.exp (-ψ y) ≤ M₀ * Real.exp (-ψ U) *
          (h * (derivWithin ψ (Iio (node (j + 1))) (node (j + 1)) -
            derivWithin ψ (Ioi (node j)) (node j))) := by
        have h1 : Ty - M₀ * Real.exp (-ψ y) ≤ Ty * (ψ y - ψ (mid j) - w) :=
          calc Ty - M₀ * Real.exp (-ψ y)
            _ = M₀ * (Real.exp (-(ψ (mid j) + w)) - Real.exp (-ψ y)) := by
              rw [← hTy_eq, ← mul_sub]
            _ ≤ M₀ * (Real.exp (-(ψ (mid j) + w)) * (ψ y - (ψ (mid j) + w))) :=
              mul_le_mul_of_nonneg_left hexp_diff.2 hM₀
            _ = M₀ * Real.exp (-(ψ (mid j) + w)) * (ψ y - ψ (mid j) - w) := by ring
            _ = Ty * (ψ y - ψ (mid j) - w) := by rw [hTy_eq]
        calc Ty - M₀ * Real.exp (-ψ y)
          _ ≤ Ty * (ψ y - ψ (mid j) - w) := h1
          _ ≤ (2 * M₀ * Real.exp (-ψ U)) *
              ((derivWithin ψ (Iio (node (j + 1))) (node (j + 1)) -
                derivWithin ψ (Ioi (node j)) (node j)) * (h / 2)) :=
            mul_le_mul hTy_le hdev (by linarith) (by positivity)
          _ = M₀ * Real.exp (-ψ U) * (h *
              (derivWithin ψ (Iio (node (j + 1))) (node (j + 1)) -
                derivWithin ψ (Ioi (node j)) (node j))) := by ring
      obtain ⟨ht2_nn, ht2_le⟩ := exp_neg_sub_linear_bounds hw_abs
      obtain ⟨hs_nn, hs_le⟩ := hmid_bounds j hj
      have hydiff : |y - mid j| ≤ h / 2 :=
        abs_le.mpr ⟨by dsimp [mid]; linarith [hy.1, hy.2, hnode_step j],
          by dsimp [mid]; linarith [hy.1, hy.2, hnode_step j]⟩
      have hw_sq : w ^ 2 ≤ S ^ 2 * h ^ 2 / 4 := by
        have hw_le : |w| ≤ S * (h / 2) := by
          dsimp [w]; rw [abs_mul, abs_of_nonneg hs_nn]
          exact mul_le_mul hs_le hydiff (abs_nonneg _) hS_nn
        calc w ^ 2 = |w| ^ 2 := (sq_abs w).symm
          _ ≤ (S * (h / 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw_le 2
          _ = S ^ 2 * h ^ 2 / 4 := by ring
      have hterm2_nn : 0 ≤ Ty - L_fn j y := by
        dsimp [Ty, L_fn]; rw [← mul_sub]; exact mul_nonneg (by positivity) ht2_nn
      have hterm2_le : Ty - L_fn j y ≤ M₀ * Real.exp (-ψ U) * (S ^ 2 * h ^ 2 / 4) := by
        calc Ty - L_fn j y
          _ = M₀ * Real.exp (-ψ (mid j)) * (Real.exp (-w) - (1 - w)) := by
            dsimp [Ty, L_fn]; ring
          _ ≤ M₀ * Real.exp (-ψ U) * (S ^ 2 * h ^ 2 / 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_mid_le hM₀) (ht2_le.trans hw_sq)
              ht2_nn (by positivity)
      have htri : |M₀ * Real.exp (-ψ y) - L_fn j y| ≤
          (Ty - M₀ * Real.exp (-ψ y)) + (Ty - L_fn j y) := by
        calc |M₀ * Real.exp (-ψ y) - L_fn j y|
          _ = |(Ty - L_fn j y) - (Ty - M₀ * Real.exp (-ψ y))| := by ring_nf
          _ ≤ |Ty - L_fn j y| + |Ty - M₀ * Real.exp (-ψ y)| := abs_sub _ _
          _ = (Ty - M₀ * Real.exp (-ψ y)) + (Ty - L_fn j y) := by
            rw [abs_of_nonneg hterm2_nn, abs_of_nonneg hterm1_nn, add_comm]
      dsimp [Cj]; linarith
    calc ∫ y in Ioo (node j) (node (j + 1)), |M₀ * Real.exp (-ψ y) - L_fn j y|
      _ ≤ ∫ _y in Ioo (node j) (node (j + 1)), Cj :=
        setIntegral_mono_on hint_err (integrableOn_const (by simp)) measurableSet_Ioo hpt
      _ = M₀ * Real.exp (-ψ U) * (h ^ 2 *
          (derivWithin ψ (Iio (node (j + 1))) (node (j + 1)) -
            derivWithin ψ (Ioi (node j)) (node j)) + S ^ 2 * h ^ 3 / 4) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le (hnode_lt j).le, hnode_step j,
          smul_eq_mul]
        dsimp [Cj]; ring
  have htele : ∑ j ∈ Finset.range m,
      (derivWithin ψ (Iio (node (j + 1))) (node (j + 1)) -
        derivWithin ψ (Ioi (node j)) (node j)) ≤ S := by
    have h1 := sum_leftDeriv_sub_rightDeriv_le hJ hψ m fun j hj ↦ hsub (hnode_mem j hj)
    have hm_ne : m ≠ 0 := by omega
    simp only [hm_ne, ↓reduceIte, hnode_m, hnode_Zero] at h1
    linarith
  have hp2 : ((V - U) * S) ^ 2 ≤ 9 := by
    calc ((V - U) * S) ^ 2 ≤ 3 ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (sub_pos.mpr hUV).le hS_nn) hprod 2
      _ = 9 := by norm_num
  have hcalc : h ^ 2 * S + (m : ℝ) * (S ^ 2 * h ^ 3 / 4) ≤ (6 / (m : ℝ) ^ 2) * (V - U) := by
    have hrew : h ^ 2 * S + (m : ℝ) * (S ^ 2 * h ^ 3 / 4) =
        ((V - U) / (m : ℝ) ^ 2) * ((V - U) * S + ((V - U) * S) ^ 2 / 4) := by
      dsimp [h]; field_simp [hm_pos.ne']
    rw [hrew, show (6 / (m : ℝ) ^ 2) * (V - U) = ((V - U) / (m : ℝ) ^ 2) * 6 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsum_le : ∑ j ∈ Finset.range m,
      ∫ y in Ioo (node j) (node (j + 1)), |M₀ * Real.exp (-ψ y) - L_fn j y| ≤
        (6 / (m : ℝ) ^ 2) * ((V - U) * (M₀ * Real.exp (-ψ U))) := by
    calc ∑ j ∈ Finset.range m,
        ∫ y in Ioo (node j) (node (j + 1)), |M₀ * Real.exp (-ψ y) - L_fn j y|
      _ ≤ ∑ j ∈ Finset.range m, M₀ * Real.exp (-ψ U) * (h ^ 2 *
          (derivWithin ψ (Iio (node (j + 1))) (node (j + 1)) -
            derivWithin ψ (Ioi (node j)) (node j)) + S ^ 2 * h ^ 3 / 4) :=
        Finset.sum_le_sum fun j hj ↦ hcell_int j (Finset.mem_range.mp hj)
      _ = M₀ * Real.exp (-ψ U) * (h ^ 2 * (∑ j ∈ Finset.range m,
          (derivWithin ψ (Iio (node (j + 1))) (node (j + 1)) -
            derivWithin ψ (Ioi (node j)) (node j))) + (m : ℝ) * (S ^ 2 * h ^ 3 / 4)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      _ ≤ M₀ * Real.exp (-ψ U) * (h ^ 2 * S + (m : ℝ) * (S ^ 2 * h ^ 3 / 4)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_left htele (sq_nonneg h)) _) (by positivity)
      _ ≤ M₀ * Real.exp (-ψ U) * ((6 / (m : ℝ) ^ 2) * (V - U)) :=
        mul_le_mul_of_nonneg_left hcalc (by positivity)
      _ = (6 / (m : ℝ) ^ 2) * ((V - U) * (M₀ * Real.exp (-ψ U))) := by ring
  have hint_f : IntegrableOn (fun y ↦ M₀ * Real.exp (-ψ y)) (Ioo U V) volume :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (hcont.mono hsub).neg)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hlow : (V - U) * (M₀ * Real.exp (-ψ U)) ≤
      Real.exp 1 * ∫ y in Ioo U V, M₀ * Real.exp (-ψ y) := by
    have h1 : ∫ _y in Ioo U V, M₀ * Real.exp (-ψ U - 1) ≤
        ∫ y in Ioo U V, M₀ * Real.exp (-ψ y) := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hint_f measurableSet_Ioo
        fun y hy ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM₀
      linarith [hψ_mono ⟨hy.1.le, hy.2.le⟩ ⟨hUV.le, le_rfl⟩ hy.2.le]
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hUV.le, smul_eq_mul] at h1
    calc (V - U) * (M₀ * Real.exp (-ψ U))
      _ = Real.exp 1 * ((V - U) * (M₀ * Real.exp (-ψ U - 1))) := by
        rw [show -ψ U - 1 = -ψ U + (-1) by ring, Real.exp_add]
        calc (V - U) * (M₀ * Real.exp (-ψ U))
          _ = (V - U) * (M₀ * Real.exp (-ψ U)) * (Real.exp 1 * Real.exp (-1)) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ = Real.exp 1 * ((V - U) * (M₀ * (Real.exp (-ψ U) * Real.exp (-1)))) := by ring
      _ ≤ Real.exp 1 * ∫ y in Ioo U V, M₀ * Real.exp (-ψ y) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
  calc ∑ j ∈ Finset.range m,
      ∫ y in Ioo (node j) (node (j + 1)), |M₀ * Real.exp (-ψ y) - L_fn j y|
    _ ≤ (6 / (m : ℝ) ^ 2) * ((V - U) * (M₀ * Real.exp (-ψ U))) := hsum_le
    _ ≤ (6 / (m : ℝ) ^ 2) * (Real.exp 1 * ∫ y in Ioo U V, M₀ * Real.exp (-ψ y)) :=
      mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = (6 * Real.exp 1 / (m : ℝ) ^ 2) * ∫ y in Ioo U V, M₀ * Real.exp (-ψ y) := by ring

/-! ### Merged slope-height partition on a monotone convex half -/

private lemma convexOn_continuousOn_of_isOpen {J : Set ℝ} {ψ : ℝ → ℝ}
    (hJ : IsOpen J) (hψ : ConvexOn ℝ J ψ) : ContinuousOn ψ J := by
  intro x hx
  have hxi : x ∈ interior J := by rwa [hJ.interior_eq]
  have hR : ContinuousWithinAt ψ (Ici x) x :=
    continuousWithinAt_Ioi_iff_Ici.mp
      (hψ.hasDerivWithinAt_rightDeriv_of_mem_interior hxi).continuousWithinAt
  have hL : ContinuousWithinAt ψ (Iic x) x :=
    continuousWithinAt_Iio_iff_Iic.mp
      (hψ.hasDerivWithinAt_leftDeriv_of_mem_interior hxi).continuousWithinAt
  have huniv : ContinuousWithinAt ψ univ x := by
    rw [← Iic_union_Ici]
    exact hL.union hR
  exact huniv.mono (subset_univ J)

private lemma setIntegral_Ioo_split_fin {F : ℝ → ℝ} {a : ℕ → ℝ} {K : ℕ}
    (hmono : ∀ k < K, a k ≤ a (k + 1)) (hint : IntegrableOn F (Icc (a 0) (a K)) volume) :
    ∫ y in Ioo (a 0) (a K), F y = ∑ k ∈ Finset.range K, ∫ y in Ioo (a k) (a (k + 1)), F y := by
  have hle : ∀ i j, i ≤ j → j ≤ K → a i ≤ a j := by
    intro i j hij hjK
    induction j with
    | zero => obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij; exact le_rfl
    | succ m ihm =>
      rcases Nat.of_le_succ hij with h | rfl
      · exact (ihm h (Nat.le_of_succ_le hjK)).trans (hmono m (Nat.lt_of_succ_le hjK))
      · exact le_rfl
  have hint_iv : ∀ k < K, IntervalIntegrable F volume (a k) (a (k + 1)) := fun k hk ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hmono k hk)]
    exact hint.mono_set (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc (hle 0 k (Nat.zero_le k) hk.le)
        (hle (k + 1) K (Nat.succ_le_of_lt hk) le_rfl)))
  have hsum := (intervalIntegral.sum_integral_adjacent_intervals hint_iv).symm
  rw [intervalIntegral.integral_of_le (hle 0 K (Nat.zero_le K) le_rfl),
    integral_Ioc_eq_integral_Ioo] at hsum
  refine hsum.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [intervalIntegral.integral_of_le (hmono k (Finset.mem_range.mp hk)),
    integral_Ioc_eq_integral_Ioo]

/-- **Merged dyadic-slope and unit-height piecewise-affine `L¹` approximation** on a monotone
convex core: given an open set `J ⊆ ℝ`, a convex function `ψ : ℝ → ℝ` on `J` with `[0, L] ⊆ J`,
`ψ 0 ≤ ψ y` on `[0, L]`, total variation `ψ L - ψ 0 ≤ R`, and normalized endpoint right-slope
`L * derivWithin ψ (Ioi L) L ≤ 2 ^ K`, for every `m ≥ 3` there exists a nonnegative integrable
`((K + R + 1) * m + 2)`-piecewise-affine function `g` vanishing outside `(0, L)` such that
`∫_{(0, L)} |M₀ * exp (-ψ y) - g y| dy ≤ (6 * exp 1 / m ^ 2) * ∫_{(0, L)} M₀ * exp (-ψ y) dy`. -/
theorem exists_isPiecewiseAffineFunction_exp_neg_convex_l1_le {J : Set ℝ} {ψ : ℝ → ℝ}
    (hJ : IsOpen J) (hψ : ConvexOn ℝ J ψ) {M₀ L : ℝ} {K R m : ℕ}
    (hM₀ : 0 ≤ M₀) (hL : 0 < L) (hsub : Icc 0 L ⊆ J)
    (hψ_min : ∀ y ∈ Icc 0 L, ψ 0 ≤ ψ y) (hheight : ψ L - ψ 0 ≤ (R : ℝ))
    (hslope : L * derivWithin ψ (Ioi L) L ≤ (2 : ℝ) ^ K) (hm : 3 ≤ m) :
    ∃ g : ℝ → ℝ,
      IsPiecewiseAffineFunction ((K + R + 1) * m + 2) g ∧
      (∀ y, 0 ≤ g y) ∧
      (∀ y, y ∉ Ioo 0 L → g y = 0) ∧
      Integrable g volume ∧
      ∫ y in Ioo 0 L, |M₀ * Real.exp (-ψ y) - g y| ≤
        (6 * Real.exp 1 / (m : ℝ) ^ 2) * ∫ y in Ioo 0 L, M₀ * Real.exp (-ψ y) := by
  classical
  have hcont : ContinuousOn ψ J := convexOn_continuousOn_of_isOpen hJ hψ
  have h0J : (0 : ℝ) ∈ J := hsub ⟨le_rfl, hL.le⟩
  have hLJ : L ∈ J := hsub ⟨hL.le, le_rfl⟩
  have h0i : (0 : ℝ) ∈ interior J := by rwa [hJ.interior_eq]
  have hLi : L ∈ interior J := by rwa [hJ.interior_eq]
  have hd0 : 0 ≤ derivWithin ψ (Ioi 0) 0 := by
    rw [hψ.rightDeriv_eq_sInf_slope_of_mem_interior h0i]
    refine le_csInf ⟨slope ψ 0 L, L, ⟨hLJ, hL⟩, rfl⟩ ?_
    rintro _ ⟨y, ⟨hyJ, hy0 : 0 < y⟩, rfl⟩
    rcases le_or_gt y L with hyle | hygt
    · rw [slope_def_field, sub_zero]
      exact div_nonneg (sub_nonneg.mpr (hψ_min y ⟨hy0.le, hyle⟩)) hy0.le
    · have hs0 : 0 ≤ (ψ L - ψ 0) / (L - 0) := by
        rw [sub_zero]
        exact div_nonneg (sub_nonneg.mpr (hψ_min L ⟨hL.le, le_rfl⟩)) hL.le
      have hsec := hψ.secant_mono h0J hLJ hyJ hL.ne' hy0.ne' hygt.le
      rw [slope_def_field]; exact hs0.trans hsec
  have hd_nn : ∀ y ∈ Icc 0 L, 0 ≤ derivWithin ψ (Ioi y) y := fun y hy ↦ by
    have hyi : y ∈ interior J := by rw [hJ.interior_eq]; exact hsub hy
    exact hd0.trans (hψ.monotoneOn_rightDeriv h0i hyi hy.1)
  have hψ_mono : ∀ {x y : ℝ}, x ∈ Icc 0 L → y ∈ Icc 0 L → x ≤ y → ψ x ≤ ψ y := by
    intro x y hx hy hxy
    have hnn := mul_nonneg (hd_nn x hx) (sub_nonneg.mpr hxy)
    linarith [subgradient_rightDeriv hJ hψ (hsub hx) (hsub hy)]
  let lam₀ : ℝ := 1 / L
  have hlam₀_pos : 0 < lam₀ := div_pos one_pos hL
  have hdL_le : derivWithin ψ (Ioi L) L ≤ (2 : ℝ) ^ K * lam₀ := by
    dsimp [lam₀]
    rw [mul_one_div, le_div_iff₀ hL, mul_comm]
    exact hslope
  let z_fn : ℝ → ℝ := fun Λ ↦
    if derivWithin ψ (Ioi 0) 0 ≤ Λ then sSup {y ∈ Icc 0 L | derivWithin ψ (Ioi y) y ≤ Λ} else 0
  have hz_mem : ∀ Λ : ℝ, z_fn Λ ∈ Icc 0 L := fun Λ ↦ by
    dsimp [z_fn]; split_ifs with h0Λ
    · refine ⟨le_csSup ⟨L, fun _ hy ↦ hy.1.2⟩ ⟨⟨le_rfl, hL.le⟩, h0Λ⟩,
        csSup_le ⟨0, ⟨le_rfl, hL.le⟩, h0Λ⟩ fun _ hy ↦ hy.1.2⟩
    · exact ⟨le_rfl, hL.le⟩
  have hz_top : z_fn ((2 : ℝ) ^ K * lam₀) = L := by
    have hd0_top : derivWithin ψ (Ioi 0) 0 ≤ (2 : ℝ) ^ K * lam₀ :=
      (hψ.monotoneOn_rightDeriv h0i hLi hL.le).trans hdL_le
    dsimp [z_fn]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hd0_top h]
    exact le_antisymm
      (csSup_le ⟨0, ⟨le_rfl, hL.le⟩, hd0_top⟩ fun _ hy ↦ hy.1.2)
      (le_csSup ⟨L, fun _ hy ↦ hy.1.2⟩ ⟨⟨hL.le, le_rfl⟩, hdL_le⟩)
  have hz_leftDeriv : ∀ {Λ V : ℝ}, 0 < V → V ≤ z_fn Λ → derivWithin ψ (Iio V) V ≤ Λ := by
    intro Λ V hV0 hVz
    have h0Λ : derivWithin ψ (Ioi 0) 0 ≤ Λ := by
      by_contra hnot
      dsimp [z_fn] at hVz
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hVz
      linarith
    have hVz' : V ≤ sSup {y ∈ Icc 0 L | derivWithin ψ (Ioi y) y ≤ Λ} := by
      dsimp [z_fn] at hVz; rwa [ite_eq_left_iff.mpr fun h ↦ absurd h0Λ h] at hVz
    have hVL : V ≤ L := hVz.trans (hz_mem Λ).2
    refine leftDeriv_le_of_forall_lt hJ hψ hcont hV0 (hsub ⟨hV0.le, hVL⟩) ?_
    intro w hwJ hw0 hwV
    have hne : {y ∈ Icc 0 L | derivWithin ψ (Ioi y) y ≤ Λ}.Nonempty :=
      ⟨0, ⟨le_rfl, hL.le⟩, h0Λ⟩
    obtain ⟨y, hyS, hwy⟩ := exists_lt_of_lt_csSup hne (hwV.trans_le hVz')
    have hwi : w ∈ interior J := by rwa [hJ.interior_eq]
    have hyi : y ∈ interior J := by
      rw [hJ.interior_eq]; exact hsub ⟨hyS.1.1, hyS.1.2⟩
    exact (hψ.monotoneOn_rightDeriv hwi hyi hwy.le).trans hyS.2
  have hz_gt_above : ∀ {Λ w : ℝ}, w ∈ Icc 0 L → z_fn Λ < w → Λ < derivWithin ψ (Ioi w) w := by
    intro Λ w hw hzw
    by_contra hle; push Not at hle
    have hwi : w ∈ interior J := by rw [hJ.interior_eq]; exact hsub hw
    have h0Λ : derivWithin ψ (Ioi 0) 0 ≤ Λ :=
      (hψ.monotoneOn_rightDeriv h0i hwi hw.1).trans hle
    have hw_le : w ≤ z_fn Λ := by
      dsimp [z_fn]; rw [ite_eq_left_iff.mpr fun h ↦ absurd h0Λ h]
      exact le_csSup ⟨L, fun _ hy ↦ hy.1.2⟩ ⟨hw, hle⟩
    linarith
  let h_fn : ℕ → ℝ := fun r ↦ sSup {y ∈ Icc 0 L | ψ y - ψ 0 ≤ (r : ℝ)}
  have hh_spec : ∀ r : ℕ, h_fn r ∈ Icc 0 L ∧ ψ (h_fn r) - ψ 0 ≤ (r : ℝ) := fun r ↦ by
    have hcl : IsClosed {y ∈ Icc 0 L | ψ y - ψ 0 ≤ (r : ℝ)} := by
      have heq : {y ∈ Icc 0 L | ψ y - ψ 0 ≤ (r : ℝ)} =
          Icc 0 L ∩ (fun y ↦ ψ y - ψ 0) ⁻¹' Iic (r : ℝ) := rfl
      rw [heq]
      exact ((hcont.mono hsub).sub continuousOn_const).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    exact hcl.csSup_mem ⟨0, ⟨le_rfl, hL.le⟩, by simp⟩
      ⟨L, fun _ hy ↦ hy.1.2⟩
  let S₁ : Finset ℝ := (Finset.range (K + 1)).image fun k ↦ z_fn ((2 : ℝ) ^ k * lam₀)
  let S₂ : Finset ℝ := (Finset.range R).image fun r ↦ h_fn (r + 1)
  let P : Finset ℝ := insert 0 (S₁ ∪ S₂)
  have h0P : (0 : ℝ) ∈ P := Finset.mem_insert_self 0 _
  have hLP : L ∈ P := by
    have hK_mem : z_fn ((2 : ℝ) ^ K * lam₀) ∈ S₁ :=
      Finset.mem_image.mpr ⟨K, Finset.mem_range.mpr (Nat.lt_succ_self K), rfl⟩
    rw [hz_top] at hK_mem
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hK_mem)
  have hP_mem : ∀ p ∈ P, p ∈ Icc 0 L := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp1
    · exact ⟨le_rfl, hL.le⟩
    rcases Finset.mem_union.mp hp1 with hpz | hph
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hpz; exact hz_mem _
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hph; exact (hh_spec (r + 1)).1
  have hP_card_ge : 2 ≤ P.card :=
    Finset.one_lt_card_iff.mpr ⟨0, L, h0P, hLP, hL.ne⟩
  have hP_card_le : P.card ≤ K + R + 2 := by
    have hc1 : P.card ≤ (S₁ ∪ S₂).card + 1 := Finset.card_insert_le _ _
    have hc2 : (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le _ _
    have hc3 : S₁.card ≤ K + 1 := Finset.card_image_le.trans (by simp)
    have hc4 : S₂.card ≤ R := Finset.card_image_le.trans (by simp)
    omega
  let N : ℕ := P.card - 1
  have hN1 : 1 ≤ N := by omega
  have hN_le : N ≤ K + R + 1 := by omega
  have hP_card_eq : P.card = N + 1 := by omega
  let W : Fin (N + 1) ↪o ℝ := P.orderEmbOfFin hP_card_eq
  have hW_mem_P : ∀ q : Fin (N + 1), W q ∈ P := fun q ↦ P.orderEmbOfFin_mem hP_card_eq q
  have hW_Icc : ∀ q : Fin (N + 1), W q ∈ Icc 0 L := fun q ↦ hP_mem (W q) (hW_mem_P q)
  have hP_range : (P : Set ℝ) = Set.range W := (P.range_orderEmbOfFin hP_card_eq).symm
  have hW0 : W 0 = 0 := by
    obtain ⟨q, hq⟩ : 0 ∈ Set.range W := hP_range ▸ Finset.mem_coe.mpr h0P
    exact le_antisymm ((W.monotone (Fin.zero_le q)).trans_eq hq) (hW_Icc 0).1
  have hWL : W (Fin.last N) = L := by
    obtain ⟨q, hq⟩ : L ∈ Set.range W := hP_range ▸ Finset.mem_coe.mpr hLP
    exact le_antisymm (hW_Icc (Fin.last N)).2 (hq.symm.trans_le (W.monotone (Fin.le_last q)))
  have hW_nogap : ∀ (i : Fin N) {p : ℝ}, p ∈ P → W i.castSucc < p → W i.succ ≤ p := by
    intro i p hp hlt
    obtain ⟨q, rfl⟩ : p ∈ Set.range W := hP_range ▸ Finset.mem_coe.mpr hp
    have hiq : i.castSucc < q := W.lt_iff_lt.mp hlt
    have hval : i.succ ≤ q := Fin.le_iff_val_le_val.mpr (by
      rw [Fin.val_succ]; exact Nat.succ_le_of_lt (by simpa [Fin.lt_def] using hiq))
    exact W.monotone hval
  have hcell_lt : ∀ i : Fin N, W i.castSucc < W i.succ := fun i ↦
    W.strictMono Fin.castSucc_lt_succ
  have hcell_height : ∀ i : Fin N, ψ (W i.succ) - ψ (W i.castSucc) ≤ 1 := by
    intro i
    set U := W i.castSucc
    set V := W i.succ
    have hU_mem := hW_Icc i.castSucc
    have hV_mem := hW_Icc i.succ
    have hUV : U < V := hcell_lt i
    have hψU_nn : 0 ≤ ψ U - ψ 0 := sub_nonneg.mpr (hψ_min U hU_mem)
    have hψV_top : ψ V - ψ 0 ≤ (R : ℝ) :=
      (sub_le_sub_right (hψ_mono hV_mem ⟨hL.le, le_rfl⟩ hV_mem.2) (ψ 0)).trans hheight
    let r := Nat.floor (ψ U - ψ 0)
    by_cases hr : R ≤ r
    · have hrU : (R : ℝ) ≤ ψ U - ψ 0 :=
        (Nat.cast_le (α := ℝ).mpr hr).trans (Nat.floor_le hψU_nn)
      linarith
    · push Not at hr
      have hrP : h_fn (r + 1) ∈ P := Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨r, Finset.mem_range.mpr hr, rfl⟩))
      have hψU_lt : ψ U - ψ 0 < ((r + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add] using Nat.lt_floor_add_one (ψ U - ψ 0)
      have hUJ : U ∈ J := hsub hU_mem
      have hcontU : ContinuousAt (fun y ↦ ψ y - ψ 0) U :=
        ((hcont U hUJ).continuousAt (hJ.mem_nhds hUJ)).sub continuousAt_const
      obtain ⟨a, b, hUab, hab_lt⟩ := mem_nhds_iff_exists_Ioo_subset.mp
        (hcontU.preimage_mem_nhds (isOpen_Iio.mem_nhds hψU_lt))
      let u' := (U + min V b) / 2
      have hu'_UV : U < u' ∧ u' < V :=
        ⟨by dsimp [u']; linarith [lt_min hUV hUab.2],
         by dsimp [u']; linarith [min_le_left V b]⟩
      have hu'_ab : u' ∈ Ioo a b :=
        ⟨hUab.1.trans hu'_UV.1,
         by dsimp [u']; linarith [min_le_right V b, lt_min hUV hUab.2]⟩
      have hψu' : ψ u' - ψ 0 ≤ ((r + 1 : ℕ) : ℝ) := (mem_Iio.mp (hab_lt hu'_ab)).le
      have hu'_le_hr : u' ≤ h_fn (r + 1) := le_csSup ⟨L, fun _ hy ↦ hy.1.2⟩
        ⟨⟨hU_mem.1.trans hu'_UV.1.le, hu'_UV.2.le.trans hV_mem.2⟩, hψu'⟩
      have hV_le_hr : V ≤ h_fn (r + 1) := hW_nogap i hrP (hu'_UV.1.trans_le hu'_le_hr)
      have hψV_le : ψ V ≤ ψ (h_fn (r + 1)) := hψ_mono hV_mem (hh_spec (r + 1)).1 hV_le_hr
      have hr_le_U : (r : ℝ) ≤ ψ U - ψ 0 := Nat.floor_le hψU_nn
      have hhr_spec := (hh_spec (r + 1)).2
      push_cast at hhr_spec
      linarith
  have hcell_prod : ∀ i : Fin N,
      (W i.succ - W i.castSucc) * derivWithin ψ (Iio (W i.succ)) (W i.succ) ≤ 3 := by
    intro i
    set U := W i.castSucc
    set V := W i.succ
    have hU_mem := hW_Icc i.castSucc
    have hV_mem := hW_Icc i.succ
    have hUV : U < V := hcell_lt i
    have hV0 : 0 < V := hU_mem.1.trans_lt hUV
    have hz0P : z_fn lam₀ ∈ P := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos K), by simp⟩))
    by_cases hVz0 : V ≤ z_fn lam₀
    · have hdV : derivWithin ψ (Iio V) V ≤ lam₀ := hz_leftDeriv hV0 hVz0
      have hVU_le : V - U ≤ L := by linarith [hU_mem.1, hV_mem.2]
      have h1 : (V - U) * derivWithin ψ (Iio V) V ≤ L * lam₀ := by
        calc (V - U) * derivWithin ψ (Iio V) V
          _ ≤ (V - U) * lam₀ := mul_le_mul_of_nonneg_left hdV (sub_pos.mpr hUV).le
          _ ≤ L * lam₀ := mul_le_mul_of_nonneg_right hVU_le hlam₀_pos.le
      have hLlam : L * lam₀ = 1 := by dsimp [lam₀]; exact mul_one_div_cancel hL.ne'
      linarith
    · push Not at hVz0
      have hz0U : z_fn lam₀ ≤ U := by
        by_contra hlt
        exact (hW_nogap i hz0P (not_le.mp hlt)).not_gt hVz0
      let ks := (Finset.range (K + 1)).filter fun k ↦ U < z_fn ((2 : ℝ) ^ k * lam₀)
      have hK_mem : K ∈ ks := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_self K), by rw [hz_top]; exact hUV.trans_le hV_mem.2⟩
      let k := ks.min' ⟨K, hK_mem⟩
      have hk_mem : k ∈ ks := Finset.min'_mem ks ⟨K, hK_mem⟩
      obtain ⟨hk_lt_K1, hU_lt_zk⟩ := Finset.mem_filter.mp hk_mem
      have hk_lt : k < K + 1 := Finset.mem_range.mp hk_lt_K1
      have hk_ne0 : k ≠ 0 := by
        intro hk0; rw [hk0, pow_zero, one_mul] at hU_lt_zk; linarith
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne0
      have hzk1_le_U : z_fn ((2 : ℝ) ^ (k - 1) * lam₀) ≤ U := by
        by_contra hgt; push Not at hgt
        have hmem_k1 : k - 1 ∈ ks := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hgt⟩
        exact absurd (Finset.min'_le ks (k - 1) hmem_k1) (by omega)
      have hzkP : z_fn ((2 : ℝ) ^ k * lam₀) ∈ P := Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hk_lt_K1, rfl⟩))
      have hV_le_zk : V ≤ z_fn ((2 : ℝ) ^ k * lam₀) := hW_nogap i hzkP hU_lt_zk
      have hdV : derivWithin ψ (Iio V) V ≤ (2 : ℝ) ^ k * lam₀ := hz_leftDeriv hV0 hV_le_zk
      let w := (3 * U + V) / 4
      have hw_UV : U < w ∧ w < V := ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
      have hw_mem : w ∈ Icc 0 L := ⟨hU_mem.1.trans hw_UV.1.le, hw_UV.2.le.trans hV_mem.2⟩
      have hdw_gt : (2 : ℝ) ^ (k - 1) * lam₀ < derivWithin ψ (Ioi w) w :=
        hz_gt_above hw_mem (hzk1_le_U.trans_lt hw_UV.1)
      have hsubg := subgradient_rightDeriv hJ hψ (hsub hw_mem) (hsub hV_mem)
      have hψU_le_w : ψ U ≤ ψ w := hψ_mono hU_mem hw_mem hw_UV.1.le
      have hht := hcell_height i
      have hprod_w : ((2 : ℝ) ^ (k - 1) * lam₀) * ((3 / 4 : ℝ) * (V - U)) ≤ 1 := by
        have hVw : V - w = (3 / 4 : ℝ) * (V - U) := by dsimp [w]; ring
        have h1 : ((2 : ℝ) ^ (k - 1) * lam₀) * (V - w) ≤ derivWithin ψ (Ioi w) w * (V - w) :=
          mul_le_mul_of_nonneg_right hdw_gt.le (sub_pos.mpr hw_UV.2).le
        rw [← hVw]; linarith
      have h2k_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      have hVU_zk : (V - U) * ((2 : ℝ) ^ k * lam₀) ≤ 3 := by
        rw [h2k_eq]
        linarith [show (V - U) * (2 * (2 : ℝ) ^ (k - 1) * lam₀) =
          (8 / 3 : ℝ) * (((2 : ℝ) ^ (k - 1) * lam₀) * ((3 / 4 : ℝ) * (V - U))) by ring]
      exact (mul_le_mul_of_nonneg_left hdV (sub_pos.mpr hUV).le).trans hVU_zk
  let ι := Fin N × Fin m
  let h_step : Fin N → ℝ := fun i ↦ (W i.succ - W i.castSucc) / (m : ℝ)
  let u_p : ι → ℝ := fun p ↦ W p.1.castSucc + (p.2.1 : ℝ) * h_step p.1
  let v_p : ι → ℝ := fun p ↦ W p.1.castSucc + ((p.2.1 + 1 : ℕ) : ℝ) * h_step p.1
  let mid_p : ι → ℝ := fun p ↦ (u_p p + v_p p) / 2
  let s_p : ι → ℝ := fun p ↦ derivWithin ψ (Ioi (mid_p p)) (mid_p p)
  let α_p : ι → ℝ := fun p ↦ -(M₀ * Real.exp (-ψ (mid_p p)) * s_p p)
  let β_p : ι → ℝ := fun p ↦ M₀ * Real.exp (-ψ (mid_p p)) * (1 + s_p p * mid_p p)
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hh_step_pos : ∀ i : Fin N, 0 < h_step i := fun i ↦
    div_pos (sub_pos.mpr (hcell_lt i)) hm_pos
  have huv_in_cell : ∀ p : ι, W p.1.castSucc ≤ u_p p ∧ v_p p ≤ W p.1.succ := fun p ↦ by
    have hnn := mul_nonneg (Nat.cast_nonneg (α := ℝ) p.2.1) (hh_step_pos p.1).le
    refine ⟨by dsimp [u_p]; linarith, ?_⟩
    have hj_le : ((p.2.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr p.2.2
    calc v_p p
      _ ≤ W p.1.castSucc + (m : ℝ) * h_step p.1 := by
        dsimp [v_p]; linarith [mul_le_mul_of_nonneg_right hj_le (hh_step_pos p.1).le]
      _ = W p.1.succ := by
        dsimp [h_step]; rw [mul_div_cancel₀ _ hm_pos.ne', add_sub_cancel]
  have hdisj : Pairwise fun p q : ι ↦ Disjoint (Ioo (u_p p) (v_p p)) (Ioo (u_p q) (v_p q)) := by
    intro p q hpq
    rw [Set.disjoint_left]
    intro y hyp hyq
    rcases ne_or_eq p.1 q.1 with h1 | h1
    · rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hle : W p.1.succ ≤ W q.1.castSucc := W.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
        linarith [hyp.2, (huv_in_cell p).2, (huv_in_cell q).1, hyq.1]
      · have hle : W q.1.succ ≤ W p.1.castSucc := W.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
        linarith [hyq.2, (huv_in_cell q).2, (huv_in_cell p).1, hyp.1]
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · have hle : ((p.2.1 + 1 : ℕ) : ℝ) ≤ (q.2.1 : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
        have hv_le_u : v_p p ≤ u_p q := by
          dsimp [v_p, u_p]; rw [h1]
          linarith [mul_le_mul_of_nonneg_right hle (hh_step_pos q.1).le]
        linarith [hyp.2, hyq.1]
      · have hle : ((q.2.1 + 1 : ℕ) : ℝ) ≤ (p.2.1 : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
        have hv_le_u : v_p q ≤ u_p p := by
          dsimp [v_p, u_p]; rw [h1]
          linarith [mul_le_mul_of_nonneg_right hle (hh_step_pos q.1).le]
        linarith [hyq.2, hyp.1]
  let g : ℝ → ℝ := fun y ↦ ∑ p : ι, (Ioo (u_p p) (v_p p)).indicator (fun z ↦ α_p p * z + β_p p) y
  have hpwl_g : IsPiecewiseAffineFunction ((K + R + 1) * m + 2) g := by
    let s_piv : Finset ℝ := insert L (Finset.univ.image u_p)
    have hcard : s_piv.card + 1 ≤ (K + R + 1) * m + 2 := by
      have hc1 : s_piv.card ≤ (Finset.univ.image u_p).card + 1 := Finset.card_insert_le _ _
      have hc2 : (Finset.univ.image u_p).card ≤ Fintype.card ι :=
        Finset.card_image_le.trans (by simp)
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc2
      have hNm : N * m ≤ (K + R + 1) * m := Nat.mul_le_mul_right m hN_le
      omega
    refine isPiecewiseAffineFunction_sum_indicator_Ioo_of_subset u_p v_p α_p β_p hcard
      (fun p ↦ Finset.mem_insert_of_mem (Finset.mem_image_of_mem u_p (Finset.mem_univ p)))
      (fun p ↦ ?_) hdisj
    rcases p with ⟨i, j⟩
    by_cases hj : j.1 + 1 < m
    · have hv_eq : v_p (i, j) = u_p (i, ⟨j.1 + 1, hj⟩) := by dsimp [v_p, u_p]
      rw [hv_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem u_p (Finset.mem_univ _))
    · have hj_eq : j.1 + 1 = m := by omega
      have hv_eq : v_p (i, j) = W i.succ := by
        dsimp [v_p, h_step]
        rw [hj_eq, mul_div_cancel₀ _ hm_pos.ne', add_sub_cancel]
      rw [hv_eq]
      by_cases hi : i.1 + 1 < N
      · have hW_eq : W i.succ = u_p (⟨i.1 + 1, hi⟩, ⟨0, by omega⟩) := by
          dsimp [u_p]
          have hfin : i.succ = (⟨i.1 + 1, hi⟩ : Fin N).castSucc := by ext; simp
          simp [hfin]
        rw [hW_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem u_p (Finset.mem_univ _))
      · have hi_eq : i.1 + 1 = N := by omega
        have hfin : i.succ = Fin.last N := by ext; simpa using hi_eq
        rw [hfin, hWL]
        exact Finset.mem_insert_self L _
  let L_cell : Fin N → ℕ → ℝ → ℝ := fun i j y ↦
    let mid := (W i.castSucc + (j : ℝ) * h_step i +
      (W i.castSucc + ((j + 1 : ℕ) : ℝ) * h_step i)) / 2
    M₀ * Real.exp (-ψ mid) * (1 - derivWithin ψ (Ioi mid) mid * (y - mid))
  have hL_eq : ∀ p : ι, ∀ y : ℝ, α_p p * y + β_p p = L_cell p.1 p.2.1 y := fun p y ↦ by
    dsimp [α_p, β_p, s_p, mid_p, u_p, v_p, L_cell]; ring
  have hcell_res : ∀ i : Fin N,
      (∀ j < m, ∀ y ∈ Ioo (W i.castSucc + (j : ℝ) * h_step i)
        (W i.castSucc + ((j + 1 : ℕ) : ℝ) * h_step i), 0 ≤ L_cell i j y) ∧
      ∑ j ∈ Finset.range m, ∫ y in Ioo (W i.castSucc + (j : ℝ) * h_step i)
          (W i.castSucc + ((j + 1 : ℕ) : ℝ) * h_step i),
        |M₀ * Real.exp (-ψ y) - L_cell i j y| ≤
        (6 * Real.exp 1 / (m : ℝ) ^ 2) *
          ∫ y in Ioo (W i.castSucc) (W i.succ), M₀ * Real.exp (-ψ y) := fun i ↦ by
    have hU := hW_Icc i.castSucc
    have hV := hW_Icc i.succ
    exact cell_midpoint_approx hJ hψ hcont hM₀ (hcell_lt i)
      ((Icc_subset_Icc hU.1 hV.2).trans hsub)
      (hd_nn _ hU) (hcell_height i) (hcell_prod i) hm
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ Finset.sum_nonneg fun p _ ↦ by
    by_cases hy : y ∈ Ioo (u_p p) (v_p p)
    · rw [indicator_of_mem hy, hL_eq]; exact (hcell_res p.1).1 p.2.1 p.2.2 y hy
    · simp [hy]
  have hg_supp : ∀ y, y ∉ Ioo 0 L → g y = 0 := fun y hy ↦ Finset.sum_eq_zero fun p _ ↦
    indicator_of_notMem (fun hyp : y ∈ Ioo (u_p p) (v_p p) ↦ hy
      ⟨(hW_Icc p.1.castSucc).1.trans_lt ((huv_in_cell p).1.trans_lt hyp.1),
       hyp.2.trans_le ((huv_in_cell p).2.trans (hW_Icc p.1.succ).2)⟩) _
  have hg_int : Integrable g volume := by
    have hp_int : ∀ p : ι,
        Integrable ((Ioo (u_p p) (v_p p)).indicator fun z ↦ α_p p * z + β_p p) volume :=
      fun p ↦ (integrable_indicator_iff measurableSet_Ioo).mpr
        (((continuous_const.mul continuous_id).add continuous_const).continuousOn
          |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    change Integrable (fun y ↦ ∑ p ∈ Finset.univ,
      (Ioo (u_p p) (v_p p)).indicator (fun z ↦ α_p p * z + β_p p) y) volume
    exact Finset.induction_on Finset.univ (by simp) fun p s hp ih ↦ by
      simp only [Finset.sum_insert hp]; exact (hp_int p).add ih
  refine ⟨g, hpwl_g, hg_nn, hg_supp, hg_int, ?_⟩
  let aW : ℕ → ℝ := fun i ↦ if hi : i < N + 1 then W ⟨i, hi⟩ else L
  have haW0 : aW 0 = 0 := by simp [aW, hW0]
  have haWN : aW N = L := by simp only [aW, Nat.lt_succ_self, ↓reduceDIte]; exact hWL
  have haW_mono : ∀ k < N, aW k ≤ aW (k + 1) := fun k hk ↦ by
    simp only [aW, Nat.lt_succ_of_lt hk, Nat.succ_lt_succ hk, ↓reduceDIte]
    exact (hcell_lt ⟨k, hk⟩).le
  have hf_int_0L : IntegrableOn (fun y ↦ M₀ * Real.exp (-ψ y)) (Icc 0 L) volume :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (hcont.mono hsub).neg)).integrableOn_Icc
  have herr_int_0L : IntegrableOn (fun y ↦ |M₀ * Real.exp (-ψ y) - g y|) (Icc 0 L) volume :=
    (hf_int_0L.sub hg_int.integrableOn).norm
  have hsplit_err : ∫ y in Ioo 0 L, |M₀ * Real.exp (-ψ y) - g y| =
      ∑ i : Fin N, ∫ y in Ioo (W i.castSucc) (W i.succ), |M₀ * Real.exp (-ψ y) - g y| := by
    have hs := setIntegral_Ioo_split_fin haW_mono (by rwa [haW0, haWN])
    rw [haW0, haWN, ← Fin.sum_univ_eq_sum_range] at hs
    refine hs.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [aW, Nat.lt_succ_of_lt i.2, Nat.succ_lt_succ i.2, ↓reduceDIte]; rfl
  have hsplit_f : ∑ i : Fin N, ∫ y in Ioo (W i.castSucc) (W i.succ), M₀ * Real.exp (-ψ y) =
      ∫ y in Ioo 0 L, M₀ * Real.exp (-ψ y) := by
    have hs := (setIntegral_Ioo_split_fin haW_mono (by rwa [haW0, haWN] :
      IntegrableOn (fun y ↦ M₀ * Real.exp (-ψ y)) (Icc (aW 0) (aW N)) volume)).symm
    rw [haW0, haWN, ← Fin.sum_univ_eq_sum_range] at hs
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hs
    simp only [aW, Nat.lt_succ_of_lt i.2, Nat.succ_lt_succ i.2, ↓reduceDIte]; rfl
  have hcell_err_le : ∀ i : Fin N,
      ∫ y in Ioo (W i.castSucc) (W i.succ), |M₀ * Real.exp (-ψ y) - g y| ≤
        (6 * Real.exp 1 / (m : ℝ) ^ 2) *
          ∫ y in Ioo (W i.castSucc) (W i.succ), M₀ * Real.exp (-ψ y) := fun i ↦ by
    let node_i : ℕ → ℝ := fun j ↦ W i.castSucc + (j : ℝ) * h_step i
    have hni0 : node_i 0 = W i.castSucc := by simp [node_i]
    have hnim : node_i m = W i.succ := by
      dsimp [node_i, h_step]; rw [mul_div_cancel₀ _ hm_pos.ne', add_sub_cancel]
    have hni_mono : ∀ j < m, node_i j ≤ node_i (j + 1) := fun j _ ↦ by
      dsimp [node_i]; push_cast; linarith [hh_step_pos i]
    have hsp := setIntegral_Ioo_split_fin hni_mono (by
      rw [hni0, hnim]
      exact herr_int_0L.mono_set (Icc_subset_Icc (hW_Icc i.castSucc).1 (hW_Icc i.succ).2))
    rw [hni0, hnim] at hsp; rw [hsp]
    have hcongr : ∑ j ∈ Finset.range m,
        ∫ y in Ioo (node_i j) (node_i (j + 1)), |M₀ * Real.exp (-ψ y) - g y| =
      ∑ j ∈ Finset.range m, ∫ y in Ioo (node_i j) (node_i (j + 1)),
        |M₀ * Real.exp (-ψ y) - L_cell i j y| := by
      refine Finset.sum_congr rfl fun j hj ↦
        setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      let p₀ : ι := (i, ⟨j, Finset.mem_range.mp hj⟩)
      have hg_y : g y = α_p p₀ * y + β_p p₀ := by
        dsimp [g]; rw [Finset.sum_eq_single p₀]
        · exact indicator_of_mem hy _
        · intro q _ hqp₀
          exact indicator_of_notMem (Set.disjoint_left.mp (hdisj hqp₀.symm) hy) _
        · intro h; exact absurd (Finset.mem_univ p₀) h
      rw [hg_y, hL_eq p₀ y]
    rw [hcongr]; exact (hcell_res i).2
  calc ∫ y in Ioo 0 L, |M₀ * Real.exp (-ψ y) - g y|
    _ ≤ ∑ i : Fin N, (6 * Real.exp 1 / (m : ℝ) ^ 2) *
        ∫ y in Ioo (W i.castSucc) (W i.succ), M₀ * Real.exp (-ψ y) := by
      rw [hsplit_err]; exact Finset.sum_le_sum fun i _ ↦ hcell_err_le i
    _ = (6 * Real.exp 1 / (m : ℝ) ^ 2) * ∫ y in Ioo 0 L, M₀ * Real.exp (-ψ y) := by
      rw [← Finset.mul_sum, hsplit_f]

end PaperLib.MeasureTheory
