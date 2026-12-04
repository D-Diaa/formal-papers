module

public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import Mathlib.Basic.Real.ENatENNReal

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Linear Beurling Densities on `ℝ`

Lower and upper linear Beurling densities `D⁻(Γ)` and `D⁺(Γ)` in `ℝ≥0∞` defined via minimum and
maximum closed-interval point counts in `ℕ∞`, together with the finite real-valued specialization
`PaperLib.Real.lowerBeurlingDensityReal` for uniformly discrete subsets of `ℝ`.

## Main declarations

- `PaperLib.Real.minIntervalCount`, `PaperLib.Real.maxIntervalCount`,
  `PaperLib.Real.lowerBeurlingDensity`, `PaperLib.Real.upperBeurlingDensity`,
  `PaperLib.Real.lowerBeurlingDensityReal`: minimum and maximum closed-interval counting functions
  and extended/real linear Beurling densities.
- `PaperLib.Real.lowerBeurlingDensity_mono`, `PaperLib.Real.upperBeurlingDensity_mono`,
  `PaperLib.Real.lowerBeurlingDensity_le_upperBeurlingDensity`,
  `PaperLib.Real.nonempty_of_pos_lowerBeurlingDensity`,
  `PaperLib.Real.exists_uniform_encard_ge_of_lt_lowerBeurlingDensity`,
  `PaperLib.Real.le_lowerBeurlingDensity_of_eventually_encard_ge`: monotonicity, ordering, uniform
  interval-counting extraction above `D⁻(Γ)`, and shifted linear lower bounds.
- `PaperLib.Real.lowerBeurlingDensity_image_add_right`,
  `PaperLib.Real.lowerBeurlingDensity_image_add_left`,
  `PaperLib.Real.lowerBeurlingDensity_image_neg`,
  `PaperLib.Real.lowerBeurlingDensity_image_mul_left`,
  `PaperLib.Real.upperBeurlingDensity_image_add_right`,
  `PaperLib.Real.upperBeurlingDensity_image_neg`,
  `PaperLib.Real.upperBeurlingDensity_image_mul_left`: translation, reflection, and dilation laws.
- `PaperLib.Real.finite_and_ncard_inter_Icc_le_of_isUniformlyDiscreteWith`,
  `PaperLib.Real.upperBeurlingDensity_le_of_isUniformlyDiscreteWith`,
  `PaperLib.Real.lowerBeurlingDensity_eq_ofReal_of_isUniformlyDiscrete`,
  `PaperLib.Real.lt_lowerBeurlingDensityReal_iff_of_isUniformlyDiscrete`: packing bounds and
  agreement with `PaperLib.Real.lowerBeurlingDensityReal` on uniformly discrete sets.
- `PaperLib.Real.isUniformlyDiscreteWith_range_mul_intCast_add`,
  `PaperLib.Real.lowerBeurlingDensity_range_mul_intCast_add`,
  `PaperLib.Real.upperBeurlingDensity_range_mul_intCast_add`,
  `PaperLib.Real.lowerBeurlingDensity_of_finite`: evaluations on shifted scaled integer lattices and
  finite sets, plus non-tautology witnesses.

## References

- H. J. Landau, *Necessary density conditions for sampling and interpolation of certain entire
  functions*, Acta Math. 117 (1967), 37–52, doi:10.1007/BF02395039.
- K. Seip, *Density theorems for sampling and interpolation in the Bargmann–Fock space. I*,
  J. Reine Angew. Math. 429 (1992), 91–106, doi:10.1515/crll.1992.429.91.
- K. Gröchenig, *Foundations of Time–Frequency Analysis*, Birkhäuser, 2001,
  doi:10.1007/978-1-4612-0003-1.
- K. Gröchenig, J. L. Romero, and J. Stöckler, *Sampling theorems for shift-invariant spaces,
  Gabor frames, and totally positive functions*, Invent. Math. 211 (2018), no. 3, 1119–1148,
  doi:10.1007/s00222-017-0760-2.
-/

public section

open Filter Metric Set
open scoped ENNReal Topology

namespace PaperLib.Real

/-! ### 1. Closed-Interval Counting Functions and Linear Beurling Densities -/

/-- Minimum closed-interval point count `n⁻(Γ, r) = ⨅ x : ℝ, #(Γ ∩ [x - r, x + r])` in `ℕ∞`. -/
noncomputable def minIntervalCount (Γ : Set ℝ) (r : ℝ) : ℕ∞ :=
  ⨅ x : ℝ, (Γ ∩ Set.Icc (x - r) (x + r)).encard

/-- Maximum closed-interval point count `n⁺(Γ, r) = ⨆ x : ℝ, #(Γ ∩ [x - r, x + r])` in `ℕ∞`. -/
noncomputable def maxIntervalCount (Γ : Set ℝ) (r : ℝ) : ℕ∞ :=
  ⨆ x : ℝ, (Γ ∩ Set.Icc (x - r) (x + r)).encard

/-- Lower linear Beurling density `D⁻(Γ) = liminf_{r → ∞} n⁻(Γ, r) / (2 r)` in `ℝ≥0∞`. -/
noncomputable def lowerBeurlingDensity (Γ : Set ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun r : ℝ ↦ (minIntervalCount Γ r : ℝ≥0∞) / ENNReal.ofReal (2 * r)) Filter.atTop

/-- Upper linear Beurling density `D⁺(Γ) = limsup_{r → ∞} n⁺(Γ, r) / (2 r)` in `ℝ≥0∞`. -/
noncomputable def upperBeurlingDensity (Γ : Set ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun r : ℝ ↦ (maxIntervalCount Γ r : ℝ≥0∞) / ENNReal.ofReal (2 * r)) Filter.atTop

/-- Finite real-valued lower linear Beurling density defined via `Set.ncard` on closed intervals. -/
noncomputable def lowerBeurlingDensityReal (Γ : Set ℝ) : ℝ :=
  Filter.liminf
    (fun r : ℝ ↦ (sInf ((fun x : ℝ ↦ (Γ ∩ Set.Icc (x - r) (x + r)).ncard) '' Set.univ) : ℝ) /
      (2 * r))
    Filter.atTop

/-- Definitional equation for `PaperLib.Real.minIntervalCount`. -/
lemma minIntervalCount_def (Γ : Set ℝ) (r : ℝ) :
    minIntervalCount Γ r = ⨅ x : ℝ, (Γ ∩ Set.Icc (x - r) (x + r)).encard := by rfl

/-- Definitional equation for `PaperLib.Real.maxIntervalCount`. -/
lemma maxIntervalCount_def (Γ : Set ℝ) (r : ℝ) :
    maxIntervalCount Γ r = ⨆ x : ℝ, (Γ ∩ Set.Icc (x - r) (x + r)).encard := by rfl

/-- Definitional equation for `PaperLib.Real.lowerBeurlingDensity`. -/
lemma lowerBeurlingDensity_def (Γ : Set ℝ) :
    lowerBeurlingDensity Γ =
      Filter.liminf (fun r : ℝ ↦ (minIntervalCount Γ r : ℝ≥0∞) / ENNReal.ofReal (2 * r))
        Filter.atTop := by rfl

/-- Definitional equation for `PaperLib.Real.upperBeurlingDensity`. -/
lemma upperBeurlingDensity_def (Γ : Set ℝ) :
    upperBeurlingDensity Γ =
      Filter.limsup (fun r : ℝ ↦ (maxIntervalCount Γ r : ℝ≥0∞) / ENNReal.ofReal (2 * r))
        Filter.atTop := by rfl

/-- Definitional equation for `PaperLib.Real.lowerBeurlingDensityReal`. -/
lemma lowerBeurlingDensityReal_def (Γ : Set ℝ) :
    lowerBeurlingDensityReal Γ =
      Filter.liminf
        (fun r : ℝ ↦
          (sInf ((fun x : ℝ ↦ (Γ ∩ Set.Icc (x - r) (x + r)).ncard) '' Set.univ) : ℝ) / (2 * r))
        Filter.atTop := by rfl

/-- `minIntervalCount Γ r` bounds `(Γ ∩ [x - r, x + r]).encard` from below for every `x : ℝ`. -/
lemma minIntervalCount_le_encard (Γ : Set ℝ) (r x : ℝ) :
    minIntervalCount Γ r ≤ (Γ ∩ Set.Icc (x - r) (x + r)).encard :=
  iInf_le _ x

/-- Characterization of `k ≤ minIntervalCount Γ r` via uniform closed-interval lower bounds. -/
lemma le_minIntervalCount_iff {Γ : Set ℝ} {r : ℝ} {k : ℕ∞} :
    k ≤ minIntervalCount Γ r ↔ ∀ x : ℝ, k ≤ (Γ ∩ Set.Icc (x - r) (x + r)).encard :=
  le_iInf_iff

/-- `(Γ ∩ [x - r, x + r]).encard` is bounded above by `maxIntervalCount Γ r` for every `x : ℝ`. -/
lemma encard_le_maxIntervalCount (Γ : Set ℝ) (r x : ℝ) :
    (Γ ∩ Set.Icc (x - r) (x + r)).encard ≤ maxIntervalCount Γ r := by
  rw [maxIntervalCount_def]
  exact le_iSup (fun y : ℝ ↦ (Γ ∩ Set.Icc (y - r) (y + r)).encard) x

/-- Characterization of `maxIntervalCount Γ r ≤ k` via uniform closed-interval upper bounds. -/
lemma maxIntervalCount_le_iff {Γ : Set ℝ} {r : ℝ} {k : ℕ∞} :
    maxIntervalCount Γ r ≤ k ↔ ∀ x : ℝ, (Γ ∩ Set.Icc (x - r) (x + r)).encard ≤ k :=
  iSup_le_iff

/-- `minIntervalCount Γ r ≤ maxIntervalCount Γ r` for every subset `Γ ⊆ ℝ` and radius `r : ℝ`. -/
lemma minIntervalCount_le_maxIntervalCount (Γ : Set ℝ) (r : ℝ) :
    minIntervalCount Γ r ≤ maxIntervalCount Γ r :=
  (minIntervalCount_le_encard Γ r 0).trans (encard_le_maxIntervalCount Γ r 0)

/-- Monotonicity of `minIntervalCount` under set inclusion. -/
lemma minIntervalCount_mono {Γ₁ Γ₂ : Set ℝ} (h : Γ₁ ⊆ Γ₂) (r : ℝ) :
    minIntervalCount Γ₁ r ≤ minIntervalCount Γ₂ r :=
  le_minIntervalCount_iff.mpr fun x ↦
    (minIntervalCount_le_encard Γ₁ r x).trans (encard_le_encard (inter_subset_inter_left _ h))

/-- Monotonicity of `maxIntervalCount` under set inclusion. -/
lemma maxIntervalCount_mono {Γ₁ Γ₂ : Set ℝ} (h : Γ₁ ⊆ Γ₂) (r : ℝ) :
    maxIntervalCount Γ₁ r ≤ maxIntervalCount Γ₂ r :=
  maxIntervalCount_le_iff.mpr fun x ↦
    (encard_le_encard (inter_subset_inter_left _ h)).trans (encard_le_maxIntervalCount Γ₂ r x)

/-- Minimum interval count of the empty set is `0`. -/
@[simp, grind =] lemma minIntervalCount_empty (r : ℝ) : minIntervalCount ∅ r = 0 := by
  simp [minIntervalCount_def]

/-- Maximum interval count of the empty set is `0`. -/
@[simp, grind =] lemma maxIntervalCount_empty (r : ℝ) : maxIntervalCount ∅ r = 0 := by
  simp [maxIntervalCount_def]

/-- Minimum interval count of `Set.univ` is `⊤` for every positive radius `r > 0`. -/
lemma minIntervalCount_univ_of_pos {r : ℝ} (hr : 0 < r) : minIntervalCount Set.univ r = ⊤ := by
  rw [eq_top_iff, le_minIntervalCount_iff]
  intro x
  rw [univ_inter, top_le_iff, encard_eq_top_iff]
  exact Set.Icc_infinite (by linarith)

/-- Maximum interval count of `Set.univ` is `⊤` for every positive radius `r > 0`. -/
lemma maxIntervalCount_univ_of_pos {r : ℝ} (hr : 0 < r) : maxIntervalCount Set.univ r = ⊤ :=
  eq_top_iff.mpr ((minIntervalCount_univ_of_pos hr).symm.trans_le
    (minIntervalCount_le_maxIntervalCount Set.univ r))

/-! ### 2. Boundary Values, Monotonicity, and Uniform Counting Extraction -/

/-- The empty subset of `ℝ` has lower linear Beurling density `0`. -/
@[simp, grind =] theorem lowerBeurlingDensity_empty : lowerBeurlingDensity ∅ = 0 := by
  simp [lowerBeurlingDensity_def]

/-- The empty subset of `ℝ` has upper linear Beurling density `0`. -/
@[simp, grind =] theorem upperBeurlingDensity_empty : upperBeurlingDensity ∅ = 0 := by
  simp [upperBeurlingDensity_def]

/-- The empty subset of `ℝ` has real-valued lower linear Beurling density `0`. -/
@[simp, grind =] theorem lowerBeurlingDensityReal_empty : lowerBeurlingDensityReal ∅ = 0 := by
  simp [lowerBeurlingDensityReal_def]

/-- The full line `Set.univ : Set ℝ` has lower linear Beurling density `⊤`. -/
@[simp, grind =] theorem lowerBeurlingDensity_univ : lowerBeurlingDensity Set.univ = ⊤ := by
  have heq : ∀ᶠ r : ℝ in atTop,
      (minIntervalCount Set.univ r : ℝ≥0∞) / ENNReal.ofReal (2 * r) = ⊤ :=
    (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
      rw [minIntervalCount_univ_of_pos hr, ENat.toENNReal_top,
        ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  rw [lowerBeurlingDensity_def, liminf_congr heq, liminf_const]

/-- Monotonicity of `lowerBeurlingDensity` with respect to set inclusion. -/
theorem lowerBeurlingDensity_mono {Γ₁ Γ₂ : Set ℝ} (h : Γ₁ ⊆ Γ₂) :
    lowerBeurlingDensity Γ₁ ≤ lowerBeurlingDensity Γ₂ :=
  liminf_le_liminf (Eventually.of_forall fun r ↦
    ENNReal.div_le_div_right (ENat.toENNReal_mono (minIntervalCount_mono h r)) _)

/-- Monotonicity of `upperBeurlingDensity` with respect to set inclusion. -/
theorem upperBeurlingDensity_mono {Γ₁ Γ₂ : Set ℝ} (h : Γ₁ ⊆ Γ₂) :
    upperBeurlingDensity Γ₁ ≤ upperBeurlingDensity Γ₂ :=
  limsup_le_limsup (Eventually.of_forall fun r ↦
    ENNReal.div_le_div_right (ENat.toENNReal_mono (maxIntervalCount_mono h r)) _)

/-- Ordering `lowerBeurlingDensity Γ ≤ upperBeurlingDensity Γ` for all `Γ ⊆ ℝ`. -/
theorem lowerBeurlingDensity_le_upperBeurlingDensity (Γ : Set ℝ) :
    lowerBeurlingDensity Γ ≤ upperBeurlingDensity Γ :=
  le_trans
    (Filter.liminf_le_limsup (f := atTop)
      (u := fun r : ℝ ↦ (minIntervalCount Γ r : ℝ≥0∞) / ENNReal.ofReal (2 * r)))
    (limsup_le_limsup (Eventually.of_forall fun r ↦
      ENNReal.div_le_div_right (ENat.toENNReal_mono (minIntervalCount_le_maxIntervalCount Γ r)) _))

/-- The full line `Set.univ : Set ℝ` has upper linear Beurling density `⊤`. -/
@[simp, grind =] theorem upperBeurlingDensity_univ : upperBeurlingDensity Set.univ = ⊤ :=
  eq_top_iff.mpr (lowerBeurlingDensity_univ ▸ lowerBeurlingDensity_le_upperBeurlingDensity Set.univ)

/-- Any subset of `ℝ` with strictly positive lower linear Beurling density is nonempty. -/
theorem nonempty_of_pos_lowerBeurlingDensity {Γ : Set ℝ} (h : 0 < lowerBeurlingDensity Γ) :
    Γ.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty.mp hemp, lowerBeurlingDensity_empty] at h
  exact lt_irrefl 0 h

private lemma lt_of_ofReal_lt_ofReal {a b : ℝ} (h : ENNReal.ofReal a < ENNReal.ofReal b) :
    a < b :=
  lt_of_not_ge fun hba ↦ h.not_ge (ENNReal.ofReal_le_ofReal hba)

/-- Uniform closed-interval cardinality extraction from strict supercriticality
`ENNReal.ofReal D < lowerBeurlingDensity Γ`: there exist `D' > D` and `R₀ > 0` such that every
closed interval `[x - r, x + r]` of half-length `r ≥ R₀` contains at least `⌈2 * D' * r⌉₊` points
of `Γ`. -/
theorem exists_uniform_encard_ge_of_lt_lowerBeurlingDensity {Γ : Set ℝ} {D : ℝ} (hD : 0 ≤ D)
    (h : ENNReal.ofReal D < lowerBeurlingDensity Γ) :
    ∃ D' > D, ∃ R₀ > 0, ∀ r ≥ R₀, ∀ x : ℝ,
      (⌈2 * D' * r⌉₊ : ℕ∞) ≤ (Γ ∩ Set.Icc (x - r) (x + r)).encard := by
  have ⟨D', hDD', hD'_lt⟩ : ∃ D' > D, ENNReal.ofReal D' < lowerBeurlingDensity Γ := by
    rcases eq_or_ne (lowerBeurlingDensity Γ) ⊤ with htop | hfin
    · exact ⟨D + 1, by linarith, htop ▸ ENNReal.ofReal_lt_top⟩
    · set L : ℝ := (lowerBeurlingDensity Γ).toReal
      have hL : D < L := lt_of_ofReal_lt_ofReal (by rwa [ENNReal.ofReal_toReal hfin])
      refine ⟨(D + L) / 2, by linarith, ?_⟩
      exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < L)).mpr
        (by linarith : (D + L) / 2 < L)).trans_eq (ENNReal.ofReal_toReal hfin)
  have hD'_pos : 0 < D' := lt_of_le_of_lt hD hDD'
  have hev := eventually_lt_of_lt_liminf hD'_lt
  rw [eventually_atTop] at hev
  obtain ⟨R₁, hR₁⟩ := hev
  refine ⟨D', hDD', max 1 R₁, by positivity, fun r hr x ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_left 1 R₁).trans hr)
  have hgt : ENNReal.ofReal D' < (minIntervalCount Γ r : ℝ≥0∞) / ENNReal.ofReal (2 * r) :=
    hR₁ r ((le_max_right 1 R₁).trans hr)
  refine (?_ : (⌈2 * D' * r⌉₊ : ℕ∞) ≤ minIntervalCount Γ r).trans
    (minIntervalCount_le_encard Γ r x)
  cases hm : minIntervalCount Γ r with
  | top => exact le_top
  | coe m =>
    rw [hm] at hgt
    have h2r_ne0 : ENNReal.ofReal (2 * r) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hmul : ENNReal.ofReal (2 * D' * r) < ENNReal.ofReal (m : ℝ) := by
      have hlt := (ENNReal.lt_div_iff_mul_lt (Or.inl h2r_ne0)
        (Or.inl ENNReal.ofReal_ne_top)).mp hgt
      rwa [← ENNReal.ofReal_mul hD'_pos.le, show D' * (2 * r) = 2 * D' * r by ring,
        ENat.toENNReal_coe, ← ENNReal.ofReal_natCast m] at hlt
    exact WithTop.coe_le_coe.mpr
      (Nat.ceil_le.mpr (lt_of_ofReal_lt_ofReal hmul).le)

/-- Shifted linear lower bound criterion for `lowerBeurlingDensity`: if there exist `L : ℝ` and
`R₀ : ℝ` such that `#(Γ ∩ [x - r, x + r]) ≥ 2 * D * (r - L)` for all `r ≥ R₀` and `x : ℝ`, then
`ENNReal.ofReal D ≤ lowerBeurlingDensity Γ`. -/
theorem le_lowerBeurlingDensity_of_eventually_encard_ge {Γ : Set ℝ} {D L R₀ : ℝ}
    (h : ∀ r ≥ R₀, ∀ x : ℝ,
      ENNReal.ofReal (2 * D * (r - L)) ≤ ((Γ ∩ Set.Icc (x - r) (x + r)).encard : ℝ≥0∞)) :
    ENNReal.ofReal D ≤ lowerBeurlingDensity Γ := by
  have hlim_real : Tendsto (fun r : ℝ ↦ D * ((r - L) / r)) atTop (𝓝 D) := by
    have heq : ∀ᶠ r : ℝ in atTop, D * ((r - L) / r) = D * (1 - L / r) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [sub_div, div_self hr.ne']
    rw [tendsto_congr' heq]
    simpa using (tendsto_const_nhds (x := D)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop tendsto_id))
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (D * ((r - L) / r))) atTop
      (𝓝 (ENNReal.ofReal D)) :=
    (ENNReal.continuous_ofReal.tendsto D).comp hlim_real
  rw [lowerBeurlingDensity_def, ← hlim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop (max 1 R₀)] with r hr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_left 1 R₀).trans hr)
  have hmin : ENNReal.ofReal (2 * D * (r - L)) ≤ (minIntervalCount Γ r : ℝ≥0∞) := by
    cases hm : minIntervalCount Γ r with
    | top => exact le_top
    | coe m =>
      have ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, (Γ ∩ Set.Icc (x₀ - r) (x₀ + r)).encard = m := by
        by_contra! hall
        have hle : ((m + 1 : ℕ) : ℕ∞) ≤ minIntervalCount Γ r :=
          le_minIntervalCount_iff.mpr fun x ↦ Order.add_one_le_of_lt
            (lt_of_le_of_ne (hm ▸ minIntervalCount_le_encard Γ r x) (hall x).symm)
        rw [hm, Nat.cast_add, Nat.cast_one] at hle
        exact (ENat.add_one_le_iff (WithTop.coe_ne_top (a := m))).mp hle |>.false
      simpa [hx₀] using h r ((le_max_right 1 R₀).trans hr) x₀
  calc ENNReal.ofReal (D * ((r - L) / r))
      = ENNReal.ofReal ((2 * D * (r - L)) / (2 * r)) := by
          congr 1; field_simp [hr_pos.ne']
    _ = ENNReal.ofReal (2 * D * (r - L)) / ENNReal.ofReal (2 * r) :=
          ENNReal.ofReal_div_of_pos (by positivity)
    _ ≤ (minIntervalCount Γ r : ℝ≥0∞) / ENNReal.ofReal (2 * r) :=
          ENNReal.div_le_div_right hmin _

/-! ### 3. Translation, Reflection, and Dilation Symmetries -/

private lemma image_add_right_inter_Icc (Γ : Set ℝ) (c x r : ℝ) :
    ((· + c) '' Γ) ∩ Set.Icc (x - r) (x + r) =
      (· + c) '' (Γ ∩ Set.Icc ((x - c) - r) ((x - c) + r)) := by
  ext u
  simp only [mem_inter_iff, mem_image, mem_Icc]
  exact ⟨fun ⟨⟨y, hy, hyu⟩, _h1, _h2⟩ ↦ ⟨y, ⟨hy, by linarith, by linarith⟩, hyu⟩,
    fun ⟨y, ⟨hy, _h1, _h2⟩, hyu⟩ ↦ ⟨⟨y, hy, hyu⟩, by linarith, by linarith⟩⟩

private lemma image_neg_inter_Icc (Γ : Set ℝ) (x r : ℝ) :
    ((- ·) '' Γ) ∩ Set.Icc (x - r) (x + r) =
      (- ·) '' (Γ ∩ Set.Icc ((-x) - r) ((-x) + r)) := by
  ext u
  simp only [mem_inter_iff, mem_image, mem_Icc]
  exact ⟨fun ⟨⟨y, hy, hyu⟩, _h1, _h2⟩ ↦ ⟨y, ⟨hy, by linarith, by linarith⟩, hyu⟩,
    fun ⟨y, ⟨hy, _h1, _h2⟩, hyu⟩ ↦ ⟨⟨y, hy, hyu⟩, by linarith, by linarith⟩⟩

private lemma image_mul_left_inter_Icc {a : ℝ} (ha : 0 < a) (Γ : Set ℝ) (x r : ℝ) :
    ((a * ·) '' Γ) ∩ Set.Icc (x - r) (x + r) =
      (a * ·) '' (Γ ∩ Set.Icc (a⁻¹ * x - r / a) (a⁻¹ * x + r / a)) := by
  ext u
  simp only [mem_inter_iff, mem_image, mem_Icc]
  refine ⟨fun ⟨⟨y, hy, hyu⟩, _h1, _h2⟩ ↦ ⟨y, ⟨hy, ?_, ?_⟩, hyu⟩,
    fun ⟨y, ⟨hy, h1, h2⟩, hyu⟩ ↦ ⟨⟨y, hy, hyu⟩, ?_, ?_⟩⟩
  · have : (x - r) / a ≤ y := (div_le_iff₀ ha).mpr (by linarith)
    linarith [show (x - r) / a = a⁻¹ * x - r / a by ring]
  · have : y ≤ (x + r) / a := (le_div_iff₀ ha).mpr (by linarith)
    linarith [show (x + r) / a = a⁻¹ * x + r / a by ring]
  · have : a * (a⁻¹ * x - r / a) ≤ a * y := mul_le_mul_of_nonneg_left h1 ha.le
    linarith [show a * (a⁻¹ * x - r / a) = x - r by field_simp [ha.ne']]
  · have : a * y ≤ a * (a⁻¹ * x + r / a) := mul_le_mul_of_nonneg_left h2 ha.le
    linarith [show a * (a⁻¹ * x + r / a) = x + r by field_simp [ha.ne']]

/-- Right translation invariance of `minIntervalCount`. -/
lemma minIntervalCount_image_add_right (Γ : Set ℝ) (c r : ℝ) :
    minIntervalCount ((· + c) '' Γ) r = minIntervalCount Γ r := by
  simp only [minIntervalCount_def, image_add_right_inter_Icc,
    (add_left_injective c).encard_image]
  exact (Equiv.subRight c).iInf_comp (g := fun y ↦ (Γ ∩ Set.Icc (y - r) (y + r)).encard)

/-- Right translation invariance of `maxIntervalCount`. -/
lemma maxIntervalCount_image_add_right (Γ : Set ℝ) (c r : ℝ) :
    maxIntervalCount ((· + c) '' Γ) r = maxIntervalCount Γ r := by
  simp only [maxIntervalCount_def, image_add_right_inter_Icc,
    (add_left_injective c).encard_image]
  exact (Equiv.subRight c).iSup_comp (g := fun y ↦ (Γ ∩ Set.Icc (y - r) (y + r)).encard)

/-- Reflection invariance of `minIntervalCount`. -/
lemma minIntervalCount_image_neg (Γ : Set ℝ) (r : ℝ) :
    minIntervalCount ((- ·) '' Γ) r = minIntervalCount Γ r := by
  simp only [minIntervalCount_def, image_neg_inter_Icc, neg_injective.encard_image]
  exact (Equiv.neg ℝ).iInf_comp (g := fun y ↦ (Γ ∩ Set.Icc (y - r) (y + r)).encard)

/-- Reflection invariance of `maxIntervalCount`. -/
lemma maxIntervalCount_image_neg (Γ : Set ℝ) (r : ℝ) :
    maxIntervalCount ((- ·) '' Γ) r = maxIntervalCount Γ r := by
  simp only [maxIntervalCount_def, image_neg_inter_Icc, neg_injective.encard_image]
  exact (Equiv.neg ℝ).iSup_comp (g := fun y ↦ (Γ ∩ Set.Icc (y - r) (y + r)).encard)

/-- Positive dilation scaling of `minIntervalCount`. -/
lemma minIntervalCount_image_mul_left {a : ℝ} (ha : 0 < a) (Γ : Set ℝ) (r : ℝ) :
    minIntervalCount ((a * ·) '' Γ) r = minIntervalCount Γ (r / a) := by
  simp only [minIntervalCount_def, image_mul_left_inter_Icc ha,
    (mul_right_injective₀ ha.ne').encard_image]
  let e : ℝ ≃ ℝ :=
    { toFun := fun x ↦ a⁻¹ * x
      invFun := fun y ↦ a * y
      left_inv := fun x ↦ mul_inv_cancel_left₀ ha.ne' x
      right_inv := fun y ↦ inv_mul_cancel_left₀ ha.ne' y }
  exact e.iInf_comp (g := fun y ↦ (Γ ∩ Set.Icc (y - r / a) (y + r / a)).encard)

/-- Positive dilation scaling of `maxIntervalCount`. -/
lemma maxIntervalCount_image_mul_left {a : ℝ} (ha : 0 < a) (Γ : Set ℝ) (r : ℝ) :
    maxIntervalCount ((a * ·) '' Γ) r = maxIntervalCount Γ (r / a) := by
  simp only [maxIntervalCount_def, image_mul_left_inter_Icc ha,
    (mul_right_injective₀ ha.ne').encard_image]
  let e : ℝ ≃ ℝ :=
    { toFun := fun x ↦ a⁻¹ * x
      invFun := fun y ↦ a * y
      left_inv := fun x ↦ mul_inv_cancel_left₀ ha.ne' x
      right_inv := fun y ↦ inv_mul_cancel_left₀ ha.ne' y }
  exact e.iSup_comp (g := fun y ↦ (Γ ∩ Set.Icc (y - r / a) (y + r / a)).encard)

/-- Right translation invariance of `lowerBeurlingDensity`. -/
theorem lowerBeurlingDensity_image_add_right (Γ : Set ℝ) (c : ℝ) :
    lowerBeurlingDensity ((· + c) '' Γ) = lowerBeurlingDensity Γ := by
  simp only [lowerBeurlingDensity_def, minIntervalCount_image_add_right]

/-- Left translation invariance of `lowerBeurlingDensity`. -/
theorem lowerBeurlingDensity_image_add_left (Γ : Set ℝ) (c : ℝ) :
    lowerBeurlingDensity ((c + ·) '' Γ) = lowerBeurlingDensity Γ := by
  simpa only [add_comm c] using lowerBeurlingDensity_image_add_right Γ c

/-- Right translation invariance of `upperBeurlingDensity`. -/
theorem upperBeurlingDensity_image_add_right (Γ : Set ℝ) (c : ℝ) :
    upperBeurlingDensity ((· + c) '' Γ) = upperBeurlingDensity Γ := by
  simp only [upperBeurlingDensity_def, maxIntervalCount_image_add_right]

/-- Left translation invariance of `upperBeurlingDensity`. -/
theorem upperBeurlingDensity_image_add_left (Γ : Set ℝ) (c : ℝ) :
    upperBeurlingDensity ((c + ·) '' Γ) = upperBeurlingDensity Γ := by
  simpa only [add_comm c] using upperBeurlingDensity_image_add_right Γ c

/-- Reflection invariance of `lowerBeurlingDensity`. -/
theorem lowerBeurlingDensity_image_neg (Γ : Set ℝ) :
    lowerBeurlingDensity ((- ·) '' Γ) = lowerBeurlingDensity Γ := by
  simp only [lowerBeurlingDensity_def, minIntervalCount_image_neg]

/-- Reflection invariance of `upperBeurlingDensity`. -/
theorem upperBeurlingDensity_image_neg (Γ : Set ℝ) :
    upperBeurlingDensity ((- ·) '' Γ) = upperBeurlingDensity Γ := by
  simp only [upperBeurlingDensity_def, maxIntervalCount_image_neg]

private noncomputable def ennrealMulOrderIso {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤) :
    ℝ≥0∞ ≃o ℝ≥0∞ where
  toFun x := c * x
  invFun x := c⁻¹ * x
  left_inv x := by dsimp only; rw [← mul_assoc, ENNReal.inv_mul_cancel hc₀ hc_top, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, ENNReal.mul_inv_cancel hc₀ hc_top, one_mul]
  map_rel_iff' := by
    intro x y
    change c * x ≤ c * y ↔ x ≤ y
    refine ⟨fun h ↦ ?_, fun h ↦ by gcongr⟩
    have hmul : c⁻¹ * (c * x) ≤ c⁻¹ * (c * y) := by gcongr
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hc₀ hc_top, one_mul] using hmul

private lemma div_ofReal_two_mul_eq {a : ℝ} (ha : 0 < a) (r : ℝ) (k : ℝ≥0∞) :
    k / ENNReal.ofReal (2 * r) = ENNReal.ofReal a⁻¹ * (k / ENNReal.ofReal (2 * (r / a))) := by
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hprod : ENNReal.ofReal (2 * r) = ENNReal.ofReal a * ENNReal.ofReal (2 * (r / a)) := by
    rw [← ENNReal.ofReal_mul ha.le, show a * (2 * (r / a)) = 2 * r by field_simp [ha.ne']]
  rw [div_eq_mul_inv k, div_eq_mul_inv k, hprod,
    ENNReal.mul_inv (Or.inl ha0) (Or.inl ENNReal.ofReal_ne_top), ENNReal.ofReal_inv_of_pos ha]
  ring

/-- Positive dilation covariance of `lowerBeurlingDensity`:
`D⁻(a · Γ) = a⁻¹ * D⁻(Γ)` for `a > 0`. -/
theorem lowerBeurlingDensity_image_mul_left {a : ℝ} (ha : 0 < a) (Γ : Set ℝ) :
    lowerBeurlingDensity ((a * ·) '' Γ) = ENNReal.ofReal a⁻¹ * lowerBeurlingDensity Γ := by
  let u : ℝ → ℝ≥0∞ := fun s ↦ (minIntervalCount Γ s : ℝ≥0∞) / ENNReal.ofReal (2 * s)
  have heq : ∀ᶠ r : ℝ in atTop,
      (minIntervalCount ((a * ·) '' Γ) r : ℝ≥0∞) / ENNReal.ofReal (2 * r) =
        ENNReal.ofReal a⁻¹ * u (r / a) :=
    Eventually.of_forall fun r ↦ by
      rw [minIntervalCount_image_mul_left ha, div_ofReal_two_mul_eq ha r]
  have hc₀ : ENNReal.ofReal a⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr ha)).ne'
  rw [lowerBeurlingDensity_def, liminf_congr heq,
    show liminf (fun r : ℝ ↦ ENNReal.ofReal a⁻¹ * u (r / a)) atTop =
        liminf (fun s : ℝ ↦ ENNReal.ofReal a⁻¹ * u s) atTop by
      change liminf ((fun s : ℝ ↦ ENNReal.ofReal a⁻¹ * u s) ∘ (· / a)) atTop = _
      rw [liminf_comp, map_div_atTop_eq a ha],
    lowerBeurlingDensity_def]
  exact ((ennrealMulOrderIso hc₀ ENNReal.ofReal_ne_top).liminf_apply (f := atTop) (u := u)).symm

/-- Positive dilation covariance of `upperBeurlingDensity`:
`D⁺(a · Γ) = a⁻¹ * D⁺(Γ)` for `a > 0`. -/
theorem upperBeurlingDensity_image_mul_left {a : ℝ} (ha : 0 < a) (Γ : Set ℝ) :
    upperBeurlingDensity ((a * ·) '' Γ) = ENNReal.ofReal a⁻¹ * upperBeurlingDensity Γ := by
  let u : ℝ → ℝ≥0∞ := fun s ↦ (maxIntervalCount Γ s : ℝ≥0∞) / ENNReal.ofReal (2 * s)
  have heq : ∀ᶠ r : ℝ in atTop,
      (maxIntervalCount ((a * ·) '' Γ) r : ℝ≥0∞) / ENNReal.ofReal (2 * r) =
        ENNReal.ofReal a⁻¹ * u (r / a) :=
    Eventually.of_forall fun r ↦ by
      rw [maxIntervalCount_image_mul_left ha, div_ofReal_two_mul_eq ha r]
  have hc₀ : ENNReal.ofReal a⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr ha)).ne'
  rw [upperBeurlingDensity_def, limsup_congr heq,
    show limsup (fun r : ℝ ↦ ENNReal.ofReal a⁻¹ * u (r / a)) atTop =
        limsup (fun s : ℝ ↦ ENNReal.ofReal a⁻¹ * u s) atTop by
      change limsup ((fun s : ℝ ↦ ENNReal.ofReal a⁻¹ * u s) ∘ (· / a)) atTop = _
      rw [limsup_comp, map_div_atTop_eq a ha],
    upperBeurlingDensity_def]
  exact ((ennrealMulOrderIso hc₀ ENNReal.ofReal_ne_top).limsup_apply (f := atTop) (u := u)).symm

/-- Nonzero dilation covariance of `lowerBeurlingDensity`:
`D⁻(a · Γ) = |a|⁻¹ * D⁻(Γ)` for `a ≠ 0`. -/
theorem lowerBeurlingDensity_image_mul_left_of_ne_zero {a : ℝ} (ha : a ≠ 0) (Γ : Set ℝ) :
    lowerBeurlingDensity ((a * ·) '' Γ) = ENNReal.ofReal |a|⁻¹ * lowerBeurlingDensity Γ := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have himg : (a * ·) '' Γ = (- ·) '' (((-a) * ·) '' Γ) := by
      ext u; simp [neg_mul]
    rw [himg, lowerBeurlingDensity_image_neg,
      lowerBeurlingDensity_image_mul_left (neg_pos.mpr hneg), abs_of_neg hneg]
  · rw [lowerBeurlingDensity_image_mul_left hpos, abs_of_pos hpos]

/-- Nonzero dilation covariance of `upperBeurlingDensity`:
`D⁺(a · Γ) = |a|⁻¹ * D⁺(Γ)` for `a ≠ 0`. -/
theorem upperBeurlingDensity_image_mul_left_of_ne_zero {a : ℝ} (ha : a ≠ 0) (Γ : Set ℝ) :
    upperBeurlingDensity ((a * ·) '' Γ) = ENNReal.ofReal |a|⁻¹ * upperBeurlingDensity Γ := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have himg : (a * ·) '' Γ = (- ·) '' (((-a) * ·) '' Γ) := by
      ext u; simp [neg_mul]
    rw [himg, upperBeurlingDensity_image_neg,
      upperBeurlingDensity_image_mul_left (neg_pos.mpr hneg), abs_of_neg hneg]
  · rw [upperBeurlingDensity_image_mul_left hpos, abs_of_pos hpos]

/-! ### 4. Uniformly Discrete Sets on `ℝ`, Packing Bounds, and `lowerBeurlingDensityReal` -/

/-- Right translation preserves `δ`-uniform discreteness on `ℝ`. -/
theorem isUniformlyDiscreteWith_image_add_right {δ : ℝ} {Γ : Set ℝ}
    (hΓ : Metric.IsUniformlyDiscreteWith δ Γ) (c : ℝ) :
    Metric.IsUniformlyDiscreteWith δ ((· + c) '' Γ) := by
  refine ⟨hΓ.pos, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  simpa [_root_.Real.dist_eq] using hΓ.le_dist hx hy (fun hxy ↦ hne (congrArg (· + c) hxy))

/-- Right translation preserves uniform discreteness on `ℝ`. -/
theorem isUniformlyDiscrete_image_add_right {Γ : Set ℝ} (hΓ : Metric.IsUniformlyDiscrete Γ)
    (c : ℝ) : Metric.IsUniformlyDiscrete ((· + c) '' Γ) :=
  let ⟨δ, hδ⟩ := hΓ; ⟨δ, isUniformlyDiscreteWith_image_add_right hδ c⟩

/-- Nonzero scaling maps a `δ`-uniformly discrete subset of `ℝ` to an `(|a| * δ)`-uniformly
discrete subset. -/
theorem isUniformlyDiscreteWith_image_mul_left {a δ : ℝ} (ha : a ≠ 0) {Γ : Set ℝ}
    (hΓ : Metric.IsUniformlyDiscreteWith δ Γ) :
    Metric.IsUniformlyDiscreteWith (|a| * δ) ((a * ·) '' Γ) := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  refine ⟨mul_pos ha_pos hΓ.pos, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h ↦ hne (congrArg (a * ·) h)
  rw [_root_.Real.dist_eq, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa [_root_.Real.dist_eq] using hΓ.le_dist hx hy hxy) ha_pos.le

/-- Nonzero scaling preserves uniform discreteness on `ℝ`. -/
theorem isUniformlyDiscrete_image_mul_left {a : ℝ} (ha : a ≠ 0) {Γ : Set ℝ}
    (hΓ : Metric.IsUniformlyDiscrete Γ) : Metric.IsUniformlyDiscrete ((a * ·) '' Γ) :=
  let ⟨δ, hδ⟩ := hΓ; ⟨|a| * δ, isUniformlyDiscreteWith_image_mul_left ha hδ⟩

private lemma finite_and_ncard_inter_Icc_le_bucket {δ : ℝ} {Γ : Set ℝ}
    (hΓ : Metric.IsUniformlyDiscreteWith δ Γ) (x r : ℝ) :
    (Γ ∩ Set.Icc (x - r) (x + r)).Finite ∧
      (Γ ∩ Set.Icc (x - r) (x + r)).ncard ≤ ⌊2 * r / δ⌋₊ + 1 := by
  have hδ : 0 < δ := hΓ.pos
  let S : Set ℝ := Γ ∩ Set.Icc (x - r) (x + r)
  let N : ℕ := ⌊2 * r / δ⌋₊
  let φ : ℝ → ℕ := fun y ↦ ⌊(y - (x - r)) / δ⌋₊
  have hMaps : Set.MapsTo φ S (Set.Iic N) := fun y hy ↦ by
    have _hy1 : x - r ≤ y := hy.2.1
    have hy2 : y ≤ x + r := hy.2.2
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hInj : Set.InjOn φ S := fun y₁ hy₁ y₂ hy₂ hφeq ↦ by
    by_contra hne
    have hu₁_nn : 0 ≤ (y₁ - (x - r)) / δ := div_nonneg (by linarith [hy₁.2.1]) hδ.le
    have hu₂_nn : 0 ≤ (y₂ - (x - r)) / δ := div_nonneg (by linarith [hy₂.2.1]) hδ.le
    have h1_lo : (φ y₁ : ℝ) ≤ (y₁ - (x - r)) / δ := Nat.floor_le hu₁_nn
    have h1_hi : (y₁ - (x - r)) / δ < (φ y₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2_lo : (φ y₁ : ℝ) ≤ (y₂ - (x - r)) / δ := hφeq ▸ Nat.floor_le hu₂_nn
    have h2_hi : (y₂ - (x - r)) / δ < (φ y₁ : ℝ) + 1 := hφeq ▸ Nat.lt_floor_add_one _
    have habs : |(y₁ - y₂) / δ| < 1 := by
      rw [show (y₁ - y₂) / δ = (y₁ - (x - r)) / δ - (y₂ - (x - r)) / δ by ring]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [abs_div, abs_of_pos hδ, div_lt_iff₀ hδ, one_mul] at habs
    exact habs.not_ge (by simpa [_root_.Real.dist_eq] using hΓ.le_dist hy₁.1 hy₂.1 hne)
  have hIic_fin : (Set.Iic N).Finite := Set.finite_Iic N
  have hS_fin : S.Finite :=
    (hIic_fin.subset (mapsTo_iff_image_subset.mp hMaps)).of_finite_image hInj
  have hIic_card : (Set.Iic N).ncard = N + 1 := by
    rw [show Set.Iic N = (Finset.range (N + 1) : Set ℕ) by
      ext k; simp, Set.ncard_coe_finset, Finset.card_range]
  exact ⟨hS_fin, (Set.ncard_le_ncard_of_injOn φ hMaps hInj hIic_fin).trans_eq hIic_card⟩

/-- Real-valued one-dimensional packing bound: for any `δ`-uniformly discrete set `Γ ⊆ ℝ`,
`x : ℝ`, and `r ≥ 0`, `#(Γ ∩ [x - r, x + r]) ≤ 2 * r / δ + 1`. -/
theorem ncard_inter_Icc_le_div_add_one_of_isUniformlyDiscreteWith {δ : ℝ} {Γ : Set ℝ}
    (hΓ : Metric.IsUniformlyDiscreteWith δ Γ) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((Γ ∩ Set.Icc (x - r) (x + r)).ncard : ℝ) ≤ 2 * r / δ + 1 := by
  have hδ : 0 < δ := hΓ.pos
  have hcard : ((Γ ∩ Set.Icc (x - r) (x + r)).ncard : ℝ) ≤ (⌊2 * r / δ⌋₊ : ℝ) + 1 := by
    exact_mod_cast (finite_and_ncard_inter_Icc_le_bucket hΓ x r).2
  exact hcard.trans (add_le_add_left
    (Nat.floor_le (div_nonneg (mul_nonneg zero_le_two hr) hδ.le)) 1)

/-- One-dimensional packing bound: for any `δ`-uniformly discrete set `Γ ⊆ ℝ`, `x : ℝ`, and
`r ≥ 0`, `Γ ∩ [x - r, x + r]` is finite of cardinality at most `⌊2 * r / δ⌋₊ + 1`. -/
theorem finite_and_ncard_inter_Icc_le_of_isUniformlyDiscreteWith {δ : ℝ} {Γ : Set ℝ}
    (hΓ : Metric.IsUniformlyDiscreteWith δ Γ) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (Γ ∩ Set.Icc (x - r) (x + r)).Finite ∧
      (Γ ∩ Set.Icc (x - r) (x + r)).ncard ≤ ⌊2 * r / δ⌋₊ + 1 :=
  ⟨(finite_and_ncard_inter_Icc_le_bucket hΓ x r).1,
    (Nat.le_floor (ncard_inter_Icc_le_div_add_one_of_isUniformlyDiscreteWith hΓ x hr)).trans_eq
      (Nat.floor_add_one (div_nonneg (mul_nonneg zero_le_two hr) hΓ.pos.le))⟩

/-- Packing upper bound on `upperBeurlingDensity`: if `Γ ⊆ ℝ` is `δ`-uniformly discrete, then
`upperBeurlingDensity Γ ≤ ENNReal.ofReal δ⁻¹`. -/
theorem upperBeurlingDensity_le_of_isUniformlyDiscreteWith {δ : ℝ} {Γ : Set ℝ}
    (hΓ : Metric.IsUniformlyDiscreteWith δ Γ) :
    upperBeurlingDensity Γ ≤ ENNReal.ofReal δ⁻¹ := by
  have hδ : 0 < δ := hΓ.pos
  have hlim_real : Tendsto (fun r : ℝ ↦ δ⁻¹ + (2 * r)⁻¹) atTop (𝓝 δ⁻¹) := by
    simpa using (tendsto_const_nhds (x := δ⁻¹)).add
      (tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id))
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (δ⁻¹ + (2 * r)⁻¹)) atTop
      (𝓝 (ENNReal.ofReal δ⁻¹)) :=
    (ENNReal.continuous_ofReal.tendsto δ⁻¹).comp hlim_real
  rw [upperBeurlingDensity_def, ← hlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hmax : maxIntervalCount Γ r ≤ ((⌊2 * r / δ⌋₊ + 1 : ℕ) : ℕ∞) := by
    rw [maxIntervalCount_le_iff]
    intro x
    obtain ⟨hfin, hcard⟩ := finite_and_ncard_inter_Icc_le_of_isUniformlyDiscreteWith hΓ x hr.le
    rw [← hfin.cast_ncard_eq]
    exact WithTop.coe_le_coe.mpr hcard
  have hnum : (maxIntervalCount Γ r : ℝ≥0∞) ≤ ENNReal.ofReal (2 * r / δ + 1) := by
    refine (ENat.toENNReal_mono hmax).trans ?_
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by
      push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ 2 * r / δ)])
  calc (maxIntervalCount Γ r : ℝ≥0∞) / ENNReal.ofReal (2 * r)
      ≤ ENNReal.ofReal (2 * r / δ + 1) / ENNReal.ofReal (2 * r) :=
          ENNReal.div_le_div_right hnum _
    _ = ENNReal.ofReal ((2 * r / δ + 1) / (2 * r)) :=
          (ENNReal.ofReal_div_of_pos (by positivity)).symm
    _ = ENNReal.ofReal (δ⁻¹ + (2 * r)⁻¹) := by
          congr 1; field_simp [hr.ne', hδ.ne']

/-- Every uniformly discrete subset of `ℝ` has finite upper linear Beurling density. -/
theorem upperBeurlingDensity_lt_top_of_isUniformlyDiscrete {Γ : Set ℝ}
    (hΓ : Metric.IsUniformlyDiscrete Γ) : upperBeurlingDensity Γ < ⊤ :=
  let ⟨_, hδ⟩ := hΓ
  (upperBeurlingDensity_le_of_isUniformlyDiscreteWith hδ).trans_lt ENNReal.ofReal_lt_top

/-- Every uniformly discrete subset of `ℝ` has finite lower linear Beurling density. -/
theorem lowerBeurlingDensity_lt_top_of_isUniformlyDiscrete {Γ : Set ℝ}
    (hΓ : Metric.IsUniformlyDiscrete Γ) : lowerBeurlingDensity Γ < ⊤ :=
  (lowerBeurlingDensity_le_upperBeurlingDensity Γ).trans_lt
    (upperBeurlingDensity_lt_top_of_isUniformlyDiscrete hΓ)

private lemma minIntervalCount_eq_sInf_ncard_of_isUniformlyDiscreteWith {δ : ℝ} {Γ : Set ℝ}
    (hΓ : Metric.IsUniformlyDiscreteWith δ Γ) {r : ℝ} (hr : 0 ≤ r) :
    minIntervalCount Γ r =
      ((sInf ((fun x : ℝ ↦ (Γ ∩ Set.Icc (x - r) (x + r)).ncard) '' Set.univ) : ℕ) : ℕ∞) := by
  let S : Set ℕ := (fun x : ℝ ↦ (Γ ∩ Set.Icc (x - r) (x + r)).ncard) '' Set.univ
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, -, hx₀⟩ := Nat.sInf_mem (s := S) (Set.univ_nonempty.image _)
    dsimp only at hx₀
    have hfin := (finite_and_ncard_inter_Icc_le_of_isUniformlyDiscreteWith hΓ x₀ hr).1
    exact (minIntervalCount_le_encard Γ r x₀).trans_eq (by rw [← hfin.cast_ncard_eq, hx₀])
  · rw [le_minIntervalCount_iff]
    intro x
    have hfin := (finite_and_ncard_inter_Icc_le_of_isUniformlyDiscreteWith hΓ x hr).1
    rw [← hfin.cast_ncard_eq]
    exact WithTop.coe_le_coe.mpr (Nat.sInf_le ⟨x, Set.mem_univ x, rfl⟩)

private lemma csInf_ncard_real_eq (Γ : Set ℝ) (r : ℝ) :
    (sInf ((fun x : ℝ ↦ (Γ ∩ Set.Icc (x - r) (x + r)).ncard) '' Set.univ) : ℝ) =
      ((sInf ((fun x : ℝ ↦ (Γ ∩ Set.Icc (x - r) (x + r)).ncard) '' Set.univ) : ℕ) : ℝ) := by
  let S_nat : Set ℕ := (fun x : ℝ ↦ (Γ ∩ Set.Icc (x - r) (x + r)).ncard) '' Set.univ
  obtain ⟨x₀, -, hx₀⟩ := Nat.sInf_mem (s := S_nat) (Set.univ_nonempty.image _)
  dsimp only at hx₀
  refine le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨x, -, rfl⟩; positivity⟩
      ⟨x₀, Set.mem_univ x₀, by dsimp only; exact_mod_cast hx₀⟩)
    (le_csInf (Set.univ_nonempty.image _) ?_)
  rintro _ ⟨x, -, rfl⟩
  exact Nat.cast_le.mpr (Nat.sInf_le ⟨x, Set.mem_univ x, rfl⟩)

/-- For any uniformly discrete subset `Γ ⊆ ℝ`, the extended lower linear Beurling density equals
`ENNReal.ofReal (lowerBeurlingDensityReal Γ)`. -/
theorem lowerBeurlingDensity_eq_ofReal_of_isUniformlyDiscrete {Γ : Set ℝ}
    (hΓ : Metric.IsUniformlyDiscrete Γ) :
    lowerBeurlingDensity Γ = ENNReal.ofReal (lowerBeurlingDensityReal Γ) := by
  obtain ⟨δ, hδ⟩ := hΓ
  have hδ_pos : 0 < δ := hδ.pos
  let u : ℝ → ℝ := fun r ↦
    (sInf ((fun x : ℝ ↦ (Γ ∩ Set.Icc (x - r) (x + r)).ncard) '' Set.univ) : ℝ) / (2 * r)
  have hu_eq : ∀ r : ℝ, u r =
      ((sInf ((fun x : ℝ ↦ (Γ ∩ Set.Icc (x - r) (x + r)).ncard) '' Set.univ) : ℕ) : ℝ) /
        (2 * r) := fun r ↦ by
    dsimp only [u]
    rw [csInf_ncard_real_eq]
  have heq : ∀ᶠ r : ℝ in atTop,
      (minIntervalCount Γ r : ℝ≥0∞) / ENNReal.ofReal (2 * r) = ENNReal.ofReal (u r) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
      rw [hu_eq r, minIntervalCount_eq_sInf_ncard_of_isUniformlyDiscreteWith hδ hr.le,
        ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_div_of_pos (by positivity)]
  have hb_ge : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_of_eventually_ge (a := 0)
      ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
        rw [hu_eq r]
        exact div_nonneg (Nat.cast_nonneg _) (by positivity))
  have hb_le : IsBoundedUnder (· ≤ ·) atTop u := by
    refine isBoundedUnder_of_eventually_le (a := δ⁻¹ + 1)
      ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ ?_)
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hsInf_le : sInf ((fun x : ℝ ↦ (Γ ∩ Set.Icc (x - r) (x + r)).ncard) '' Set.univ) ≤
        ⌊2 * r / δ⌋₊ + 1 :=
      le_trans (Nat.sInf_le ⟨0, Set.mem_univ 0, rfl⟩)
        (finite_and_ncard_inter_Icc_le_of_isUniformlyDiscreteWith hδ 0 hr_pos.le).2
    calc u r = ((sInf ((fun x : ℝ ↦ (Γ ∩ Set.Icc (x - r) (x + r)).ncard) '' Set.univ) : ℕ) : ℝ) /
            (2 * r) := hu_eq r
      _ ≤ ((⌊2 * r / δ⌋₊ + 1 : ℕ) : ℝ) / (2 * r) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hsInf_le) (by positivity)
      _ ≤ (2 * r / δ + 1) / (2 * r) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            push_cast
            linarith [Nat.floor_le (by positivity : 0 ≤ 2 * r / δ)]
      _ = δ⁻¹ + (2 * r)⁻¹ := by field_simp [hr_pos.ne', hδ_pos.ne']
      _ ≤ δ⁻¹ + 1 := by
            gcongr
            exact inv_le_one_of_one_le₀ (by linarith)
  rw [lowerBeurlingDensity_def, liminf_congr heq, lowerBeurlingDensityReal_def]
  exact (Monotone.map_limsInf_of_continuousAt (F := map u atTop)
    (f := ENNReal.ofReal) (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
    ENNReal.continuous_ofReal.continuousAt hb_le.isCobounded_flip hb_ge).symm

/-- Equivalence between `D < lowerBeurlingDensityReal Γ` in `ℝ` and
`ENNReal.ofReal D < lowerBeurlingDensity Γ` in `ℝ≥0∞` for uniformly discrete `Γ` and `D ≥ 0`. -/
theorem lt_lowerBeurlingDensityReal_iff_of_isUniformlyDiscrete {Γ : Set ℝ}
    (hΓ : Metric.IsUniformlyDiscrete Γ) {D : ℝ} (hD : 0 ≤ D) :
    D < lowerBeurlingDensityReal Γ ↔ ENNReal.ofReal D < lowerBeurlingDensity Γ := by
  rw [lowerBeurlingDensity_eq_ofReal_of_isUniformlyDiscrete hΓ]
  exact ⟨fun hlt ↦ (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hD hlt)).mpr hlt,
    lt_of_ofReal_lt_ofReal⟩

/-! ### 5. Scaled Integer Lattices, Finite Sets, and Non-Tautology Witnesses -/

/-- For every `a ≠ 0` and `x₀ : ℝ`, the shifted lattice `{a * k + x₀ | k : ℤ}` is `|a|`-uniformly
discrete. -/
theorem isUniformlyDiscreteWith_range_mul_intCast_add {a : ℝ} (ha : a ≠ 0) (x₀ : ℝ) :
    Metric.IsUniformlyDiscreteWith |a| (Set.range fun k : ℤ ↦ a * (k : ℝ) + x₀) := by
  refine ⟨abs_pos.mpr ha, ?_⟩
  rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
  have hk : k₁ ≠ k₂ := fun h ↦ hne (by simp [h])
  have h1 : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
  calc |a| = |a| * 1 := (mul_one _).symm
    _ ≤ |a| * |(k₁ : ℝ) - (k₂ : ℝ)| := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
    _ = dist (a * (k₁ : ℝ) + x₀) (a * (k₂ : ℝ) + x₀) := by
          rw [_root_.Real.dist_eq, show a * (k₁ : ℝ) + x₀ - (a * (k₂ : ℝ) + x₀) =
            a * ((k₁ : ℝ) - (k₂ : ℝ)) by ring, abs_mul]

/-- Every shifted scaled integer lattice `{a * k + x₀ | k : ℤ}` (`a ≠ 0`) is uniformly discrete. -/
theorem isUniformlyDiscrete_range_mul_intCast_add {a : ℝ} (ha : a ≠ 0) (x₀ : ℝ) :
    Metric.IsUniformlyDiscrete (Set.range fun k : ℤ ↦ a * (k : ℝ) + x₀) :=
  (isUniformlyDiscreteWith_range_mul_intCast_add ha x₀).isUniformlyDiscrete

private lemma one_le_lowerBeurlingDensity_range_intCast :
    (1 : ℝ≥0∞) ≤ lowerBeurlingDensity (Set.range (Int.cast : ℤ → ℝ)) := by
  rw [← ENNReal.ofReal_one]
  refine le_lowerBeurlingDensity_of_eventually_encard_ge (L := 1 / 2) (R₀ := 1) fun r hr x ↦ ?_
  let m₁ : ℤ := ⌈x - r⌉
  let m₂ : ℤ := ⌊x + r⌋
  have hm₁ : (m₁ : ℝ) < x - r + 1 := Int.ceil_lt_add_one (x - r)
  have hm₂ : x + r - 1 < (m₂ : ℝ) := Int.sub_one_lt_floor (x + r)
  have hdiff : 2 * r - 1 < ((m₂ + 1 - m₁ : ℤ) : ℝ) := by push_cast; linarith
  have hpos : (0 : ℝ) < ((m₂ + 1 - m₁ : ℤ) : ℝ) := by linarith
  have hnn : 0 ≤ m₂ + 1 - m₁ := by exact_mod_cast hpos.le
  let F : Finset ℝ := (Finset.Icc m₁ m₂).map ⟨Int.cast, Int.cast_injective⟩
  have hF_sub : (F : Set ℝ) ⊆ (Set.range (Int.cast : ℤ → ℝ)) ∩ Set.Icc (x - r) (x + r) := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨k, hk, rfl⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    exact ⟨⟨k, rfl⟩, (Int.le_ceil (x - r)).trans (Int.cast_le.mpr hk1),
      (Int.cast_le.mpr hk2).trans (Int.floor_le (x + r))⟩
  have hcard : 2 * 1 * (r - 1 / 2) ≤ (F.card : ℝ) := by
    rw [Finset.card_map, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    linarith
  calc ENNReal.ofReal (2 * 1 * (r - 1 / 2))
      ≤ ENNReal.ofReal (F.card : ℝ) := ENNReal.ofReal_le_ofReal hcard
    _ = ((F : Set ℝ).encard : ℝ≥0∞) := by
          rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    _ ≤ (((Set.range (Int.cast : ℤ → ℝ)) ∩ Set.Icc (x - r) (x + r)).encard : ℝ≥0∞) :=
          ENat.toENNReal_mono (encard_le_encard hF_sub)

/-- Exact lower linear Beurling density of a shifted scaled integer lattice (`a ≠ 0`):
`lowerBeurlingDensity {a * k + x₀ | k : ℤ} = ENNReal.ofReal |a|⁻¹`. -/
theorem lowerBeurlingDensity_range_mul_intCast_add {a : ℝ} (ha : a ≠ 0) (x₀ : ℝ) :
    lowerBeurlingDensity (Set.range fun k : ℤ ↦ a * (k : ℝ) + x₀) = ENNReal.ofReal |a|⁻¹ := by
  let Λ : Set ℝ := Set.range fun k : ℤ ↦ a * (k : ℝ) + x₀
  have hle : lowerBeurlingDensity Λ ≤ ENNReal.ofReal |a|⁻¹ :=
    (lowerBeurlingDensity_le_upperBeurlingDensity Λ).trans
      (upperBeurlingDensity_le_of_isUniformlyDiscreteWith
        (isUniformlyDiscreteWith_range_mul_intCast_add ha x₀))
  have hEqSet : Λ = (· + x₀) '' ((a * ·) '' Set.range (Int.cast : ℤ → ℝ)) := by
    ext u
    simp only [Λ, mem_range, mem_image]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨a * (k : ℝ), ⟨(k : ℝ), ⟨k, rfl⟩, rfl⟩, hk⟩,
      fun ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, hk⟩ ↦ ⟨k, hk⟩⟩
  have hge : ENNReal.ofReal |a|⁻¹ ≤ lowerBeurlingDensity Λ := by
    rw [hEqSet, lowerBeurlingDensity_image_add_right,
      lowerBeurlingDensity_image_mul_left_of_ne_zero ha]
    calc ENNReal.ofReal |a|⁻¹ = ENNReal.ofReal |a|⁻¹ * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal |a|⁻¹ * lowerBeurlingDensity (Set.range (Int.cast : ℤ → ℝ)) := by
            gcongr; exact one_le_lowerBeurlingDensity_range_intCast
  exact le_antisymm hle hge

/-- Exact upper linear Beurling density of a shifted scaled integer lattice (`a ≠ 0`):
`upperBeurlingDensity {a * k + x₀ | k : ℤ} = ENNReal.ofReal |a|⁻¹`. -/
theorem upperBeurlingDensity_range_mul_intCast_add {a : ℝ} (ha : a ≠ 0) (x₀ : ℝ) :
    upperBeurlingDensity (Set.range fun k : ℤ ↦ a * (k : ℝ) + x₀) = ENNReal.ofReal |a|⁻¹ :=
  le_antisymm
    (upperBeurlingDensity_le_of_isUniformlyDiscreteWith
      (isUniformlyDiscreteWith_range_mul_intCast_add ha x₀))
    ((lowerBeurlingDensity_range_mul_intCast_add ha x₀).symm.trans_le
      (lowerBeurlingDensity_le_upperBeurlingDensity _))

/-- Exact real-valued lower linear Beurling density of `{a * k + x₀ | k : ℤ}` for `a ≠ 0`. -/
theorem lowerBeurlingDensityReal_range_mul_intCast_add {a : ℝ} (ha : a ≠ 0) (x₀ : ℝ) :
    lowerBeurlingDensityReal (Set.range fun k : ℤ ↦ a * (k : ℝ) + x₀) = |a|⁻¹ := by
  have h := (lowerBeurlingDensity_eq_ofReal_of_isUniformlyDiscrete
    (isUniformlyDiscrete_range_mul_intCast_add ha x₀)).symm.trans
    (lowerBeurlingDensity_range_mul_intCast_add ha x₀)
  have h_nn : 0 ≤ lowerBeurlingDensityReal (Set.range fun k : ℤ ↦ a * (k : ℝ) + x₀) := by
    by_contra! hneg
    rw [ENNReal.ofReal_of_nonpos hneg.le] at h
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr ha))).ne h
  exact (ENNReal.ofReal_eq_ofReal_iff h_nn (inv_nonneg.mpr (abs_nonneg a))).mp h

/-- The integer lattice `Set.range (Int.cast : ℤ → ℝ)` has lower linear Beurling density `1`. -/
@[simp, grind =] theorem lowerBeurlingDensity_range_intCast :
    lowerBeurlingDensity (Set.range (Int.cast : ℤ → ℝ)) = 1 := by
  simpa using lowerBeurlingDensity_range_mul_intCast_add one_ne_zero 0

/-- The integer lattice `Set.range (Int.cast : ℤ → ℝ)` has upper linear Beurling density `1`. -/
@[simp, grind =] theorem upperBeurlingDensity_range_intCast :
    upperBeurlingDensity (Set.range (Int.cast : ℤ → ℝ)) = 1 := by
  simpa using upperBeurlingDensity_range_mul_intCast_add one_ne_zero 0

/-- Every finite subset of `ℝ` has upper linear Beurling density `0`. -/
theorem upperBeurlingDensity_of_finite {Γ : Set ℝ} (hΓ : Γ.Finite) :
    upperBeurlingDensity Γ = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hlim_real : Tendsto (fun r : ℝ ↦ (Γ.ncard : ℝ) / (2 * r)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal ((Γ.ncard : ℝ) / (2 * r))) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ((ENNReal.continuous_ofReal.tendsto 0).comp hlim_real)
  rw [upperBeurlingDensity_def, ← hlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hmax : maxIntervalCount Γ r ≤ (Γ.ncard : ℕ∞) :=
    maxIntervalCount_le_iff.mpr fun x ↦
      (encard_le_encard inter_subset_left).trans_eq hΓ.cast_ncard_eq.symm
  calc (maxIntervalCount Γ r : ℝ≥0∞) / ENNReal.ofReal (2 * r)
      ≤ ((Γ.ncard : ℕ) : ℝ≥0∞) / ENNReal.ofReal (2 * r) :=
          ENNReal.div_le_div_right (ENat.toENNReal_mono hmax) _
    _ = ENNReal.ofReal ((Γ.ncard : ℝ) / (2 * r)) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (by positivity)]

/-- Every finite subset of `ℝ` has lower linear Beurling density `0`. -/
theorem lowerBeurlingDensity_of_finite {Γ : Set ℝ} (hΓ : Γ.Finite) :
    lowerBeurlingDensity Γ = 0 :=
  nonpos_iff_eq_zero.mp
    ((lowerBeurlingDensity_le_upperBeurlingDensity Γ).trans_eq (upperBeurlingDensity_of_finite hΓ))

/-- Every singleton subset of `ℝ` has lower linear Beurling density `0`. -/
@[simp, grind =] theorem lowerBeurlingDensity_singleton (x : ℝ) :
    lowerBeurlingDensity {x} = 0 :=
  lowerBeurlingDensity_of_finite (finite_singleton x)

/-- Every singleton subset of `ℝ` has upper linear Beurling density `0`. -/
@[simp, grind =] theorem upperBeurlingDensity_singleton (x : ℝ) :
    upperBeurlingDensity {x} = 0 :=
  upperBeurlingDensity_of_finite (finite_singleton x)

private lemma infinite_range_inv_natSucc_inter_Icc :
    ((Set.range fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) ∩ Set.Icc 0 1).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹))
    (fun m n hmn ↦ ?_) (fun n ↦ ⟨⟨n, rfl⟩, by positivity, ?_⟩)
  · exact_mod_cast add_right_cancel (inv_injective hmn : (m : ℝ) + 1 = n + 1)
  · exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Non-tautology witness: the accumulating sequence `{(n + 1)⁻¹ | n : ℕ}` in `ℝ` is not uniformly
discrete. -/
theorem not_isUniformlyDiscrete_range_inv_natSucc :
    ¬ Metric.IsUniformlyDiscrete (Set.range fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) :=
  fun ⟨_, hδ⟩ ↦ infinite_range_inv_natSucc_inter_Icc
    (((finite_and_ncard_inter_Icc_le_of_isUniformlyDiscreteWith hδ (1 / 2)
      (r := 1 / 2) (by norm_num)).1).subset
      (inter_subset_inter_right _ (Icc_subset_Icc (by norm_num) (by norm_num))))

/-- Benchmark witness: `{(n + 1)⁻¹ | n : ℕ}` has lower linear Beurling density `0` and upper linear
Beurling density `⊤` (strictly separating `D⁻` and `D⁺` on a bounded subset of `ℝ`). -/
theorem beurlingDensity_range_inv_natSucc :
    lowerBeurlingDensity (Set.range fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) = 0 ∧
      upperBeurlingDensity (Set.range fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) = ⊤ := by
  let Γ : Set ℝ := Set.range fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)
  refine ⟨?_, ?_⟩
  · rw [← nonpos_iff_eq_zero]
    have heq : ∀ᶠ r : ℝ in atTop,
        (minIntervalCount Γ r : ℝ≥0∞) / ENNReal.ofReal (2 * r) = 0 :=
      (eventually_gt_atTop (0 : ℝ)).mono fun r _hr ↦ by
        have hempty : Γ ∩ Set.Icc ((-r - 1) - r) ((-r - 1) + r) = ∅ := by
          ext y
          simp only [Γ, mem_inter_iff, mem_range, mem_Icc, mem_empty_iff_false, iff_false, not_and]
          rintro ⟨n, rfl⟩ - hhi
          have : (0 : ℝ) < ((n + 1 : ℝ)⁻¹) := by positivity
          linarith
        have hm0 : minIntervalCount Γ r = 0 :=
          nonpos_iff_eq_zero.mp ((minIntervalCount_le_encard Γ r (-r - 1)).trans_eq
            (by simp [hempty]))
        simp [hm0]
    rw [lowerBeurlingDensity_def, liminf_congr heq, liminf_const]
  · rw [eq_top_iff]
    have heq : ∀ᶠ r : ℝ in atTop,
        (maxIntervalCount Γ r : ℝ≥0∞) / ENNReal.ofReal (2 * r) = ⊤ :=
      (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by
        have hsub : Γ ∩ Set.Icc 0 1 ⊆ Γ ∩ Set.Icc (0 - r) (0 + r) :=
          inter_subset_inter_right _ (Icc_subset_Icc (by linarith) (by linarith))
        have hinf : (Γ ∩ Set.Icc (0 - r) (0 + r)).Infinite :=
          infinite_range_inv_natSucc_inter_Icc.mono hsub
        have htop : maxIntervalCount Γ r = ⊤ :=
          eq_top_iff.mpr ((encard_eq_top_iff.mpr hinf).symm.trans_le
            (encard_le_maxIntervalCount Γ r 0))
        rw [htop, ENat.toENNReal_top, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    rw [upperBeurlingDensity_def, limsup_congr heq, limsup_const]

end PaperLib.Real
