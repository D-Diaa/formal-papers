module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Quasiadditive Set Functions and Ball Differentiation

This module develops the general theory of quasiadditive set functions on open subsets of a
topological space, pointwise upper and lower open-ball derivatives with respect to a measure,
universal weak-type `(1, 1)` estimates and almost-everywhere finiteness on Besicovitch metric
spaces, and the sharp almost-everywhere comparison `upperBallDeriv ≤ C * lowerBallDeriv` on
finite-dimensional real normed spaces equipped with an additive Haar measure.

## Main declarations

- `MeasureTheory.IsQuasiadditiveOn`, `MeasureTheory.IsQuasiadditive`: open-set and global
  `C`-quasiadditivity predicates for set functions `Φ : Set X → ℝ≥0∞`.
- `MeasureTheory.IsQuasiadditiveOn.tsum_le`, `MeasureTheory.IsQuasiadditiveOn.le_mul_of_subset`,
  `MeasureTheory.IsQuasiadditiveOn.const_mul`, `MeasureTheory.IsQuasiadditiveOn.add`,
  `MeasureTheory.IsQuasiadditive.measure`, `MeasureTheory.IsQuasiadditive.measure_inter`,
  `MeasureTheory.isQuasiadditiveOn_of_monotone_of_iUnion`: indexed disjoint summation via
  `tsum_eq_iSup_sum`, quasi-monotonicity, algebraic closure, `1`-quasiadditivity of measures and
  restrictions, and the monotone finite-union criterion.
- `MeasureTheory.upperBallDeriv`, `MeasureTheory.lowerBallDeriv`,
  `MeasureTheory.tendsto_ball_div_of_upperBallDeriv_le_lowerBallDeriv`,
  `MeasureTheory.exists_ball_le_mul_of_upperBallDeriv_lt`,
  `MeasureTheory.exists_ball_le_real_mul_of_upperBallDeriv_lt_top`: upper/lower open-ball
  derivatives, local germ invariance, convergence criterion, and small-scale ball domination.
- `Besicovitch.mul_measure_lt_upperBallDeriv_le`,
  `Besicovitch.ae_upperBallDeriv_lt_top_of_locally_lt_top`,
  `Besicovitch.measure_lt_upperBallDeriv_le_multiplicity`,
  `Besicovitch.ae_upperBallDeriv_lt_top_normedSpace`: universal weak-type `(1, 1)` Besicovitch
  estimates and almost-everywhere finiteness of `upperBallDeriv` for arbitrary measures on
  Besicovitch metric spaces and finite-dimensional real normed spaces.
- `MeasureTheory.ae_upperBallDeriv_le_mul_lowerBallDeriv`,
  `MeasureTheory.ae_upperBallDeriv_le_mul_lowerBallDeriv_of_lt_top`,
  `MeasureTheory.ae_tendsto_ball_div_of_one`: sharp almost-everywhere oscillation bound
  `upperBallDeriv Φ μ x ≤ C * lowerBallDeriv Φ μ x` on finite-dimensional real normed spaces with
  an additive Haar measure, together with almost-everywhere limit existence when `C = 1`.
- `MeasureTheory.isQuasiadditive_volume_inter_Ioo`,
  `MeasureTheory.not_isQuasiadditiveOn_sqrt_volume_Ioo`,
  `MeasureTheory.upperBallDeriv_sqrt_volume_eq_top`: positive witness of restricted Lebesgue
  measure on `ℝ` and refutation of finite quasiadditivity for `(volume U) ^ (1 / 2)` on `(0, 1)`.
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Open-set quasiadditivity -/

section Quasiadditive

variable {X : Type*} [TopologicalSpace X]

/-- A set function `Φ : Set X → ℝ≥0∞` is `C`-quasiadditive on `W : Set X` if for every open set
`V ⊆ W` and every finite pairwise disjoint family `U : Fin k → Set X` of open subsets of `V`,
`∑ i, Φ (U i) ≤ C * Φ V`. -/
def IsQuasiadditiveOn (Φ : Set X → ℝ≥0∞) (C : ℝ≥0∞) (W : Set X) : Prop :=
  ∀ ⦃V : Set X⦄, IsOpen V → V ⊆ W →
    ∀ {k : ℕ} (U : Fin k → Set X), (∀ i, IsOpen (U i)) → (∀ i, U i ⊆ V) →
      Pairwise (Function.onFun Disjoint U) → ∑ i, Φ (U i) ≤ C * Φ V

/-- Definitional unfolding of `MeasureTheory.IsQuasiadditiveOn`. -/
theorem isQuasiadditiveOn_def (Φ : Set X → ℝ≥0∞) (C : ℝ≥0∞) (W : Set X) :
    IsQuasiadditiveOn Φ C W =
      (∀ ⦃V : Set X⦄, IsOpen V → V ⊆ W →
        ∀ {k : ℕ} (U : Fin k → Set X), (∀ i, IsOpen (U i)) → (∀ i, U i ⊆ V) →
          Pairwise (Function.onFun Disjoint U) → ∑ i, Φ (U i) ≤ C * Φ V) := by
  rfl

/-- Characterization of `MeasureTheory.IsQuasiadditiveOn`. -/
@[simp, grind =]
theorem isQuasiadditiveOn_iff {Φ : Set X → ℝ≥0∞} {C : ℝ≥0∞} {W : Set X} :
    IsQuasiadditiveOn Φ C W ↔
      ∀ ⦃V : Set X⦄, IsOpen V → V ⊆ W →
        ∀ {k : ℕ} (U : Fin k → Set X), (∀ i, IsOpen (U i)) → (∀ i, U i ⊆ V) →
          Pairwise (Function.onFun Disjoint U) → ∑ i, Φ (U i) ≤ C * Φ V :=
  Iff.rfl

/-- A set function `Φ : Set X → ℝ≥0∞` is globally `C`-quasiadditive on `X` if it is
`C`-quasiadditive on `Set.univ`. -/
def IsQuasiadditive (Φ : Set X → ℝ≥0∞) (C : ℝ≥0∞) : Prop :=
  IsQuasiadditiveOn Φ C Set.univ

/-- Definitional unfolding of `MeasureTheory.IsQuasiadditive`. -/
theorem isQuasiadditive_def (Φ : Set X → ℝ≥0∞) (C : ℝ≥0∞) :
    IsQuasiadditive Φ C = IsQuasiadditiveOn Φ C Set.univ := by
  rfl

/-- Characterization of `MeasureTheory.IsQuasiadditive`. -/
@[simp, grind =]
theorem isQuasiadditive_iff {Φ : Set X → ℝ≥0∞} {C : ℝ≥0∞} :
    IsQuasiadditive Φ C ↔ IsQuasiadditiveOn Φ C Set.univ :=
  Iff.rfl

/-- Finite-index-set pairwise disjoint open sums are bounded by `C * Φ V`. -/
theorem IsQuasiadditiveOn.finset_sum_le {Φ : Set X → ℝ≥0∞} {C : ℝ≥0∞} {W : Set X}
    (hΦ : IsQuasiadditiveOn Φ C W) {V : Set X} (hV : IsOpen V) (hVW : V ⊆ W)
    {ι : Type*} (s : Finset ι) (U : ι → Set X) (hU : ∀ i ∈ s, IsOpen (U i))
    (hUV : ∀ i ∈ s, U i ⊆ V) (hdisj : (s : Set ι).Pairwise (Function.onFun Disjoint U)) :
    ∑ i ∈ s, Φ (U i) ≤ C * Φ V := by
  classical
  let e := (Fintype.equivFin s).symm
  have hsum : ∑ i ∈ s, Φ (U i) = ∑ j, Φ (U (e j).1) := by
    rw [← Finset.sum_coe_sort s, ← e.sum_comp (fun x : s ↦ Φ (U x.1))]
  rw [hsum]
  refine hΦ hV hVW (fun j ↦ U (e j).1) (fun j ↦ hU _ (e j).2) (fun j ↦ hUV _ (e j).2) ?_
  intro a b hab
  exact hdisj (e a).2 (e b).2 (Subtype.coe_injective.ne (e.injective.ne hab))

/-- Arbitrary (possibly countable or uncountable) pairwise disjoint open sums are bounded by
`C * Φ V`. -/
theorem IsQuasiadditiveOn.tsum_le {Φ : Set X → ℝ≥0∞} {C : ℝ≥0∞} {W : Set X}
    (hΦ : IsQuasiadditiveOn Φ C W) {V : Set X} (hV : IsOpen V) (hVW : V ⊆ W)
    {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hUV : ∀ i, U i ⊆ V)
    (hdisj : Pairwise (Function.onFun Disjoint U)) :
    ∑' i, Φ (U i) ≤ C * Φ V := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  exact hΦ.finset_sum_le hV hVW s U (fun i _ ↦ hU i) (fun i _ ↦ hUV i)
    (hdisj.set_pairwise _)

/-- Quasi-monotonicity on open subsets of `W`: `Φ U ≤ C * Φ V` for open `U ⊆ V ⊆ W`. -/
theorem IsQuasiadditiveOn.le_mul_of_subset {Φ : Set X → ℝ≥0∞} {C : ℝ≥0∞} {W : Set X}
    (hΦ : IsQuasiadditiveOn Φ C W) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (hVW : V ⊆ W) :
    Φ U ≤ C * Φ V := by
  have h := hΦ hV hVW (fun (_ : Fin 1) ↦ U) (fun _ ↦ hU) (fun _ ↦ hUV)
    (fun a b hab ↦ (hab (Subsingleton.elim a b)).elim)
  simpa only [Fin.sum_univ_one] using h

/-- If some open subset `V ⊆ W` has `C * Φ V < ∞`, then `Φ ∅ = 0`. -/
theorem IsQuasiadditiveOn.apply_empty_eq_zero {Φ : Set X → ℝ≥0∞} {C : ℝ≥0∞} {W : Set X}
    (hΦ : IsQuasiadditiveOn Φ C W) {V : Set X} (hV : IsOpen V) (hVW : V ⊆ W)
    (hfin : C * Φ V < ∞) :
    Φ ∅ = 0 := by
  by_contra hne
  have hpos : 0 < Φ ∅ := pos_iff_ne_zero.mpr hne
  obtain ⟨k, hk⟩ : ∃ k : ℕ, C * Φ V < (k : ℝ≥0∞) * Φ ∅ := by
    rcases eq_top_or_lt_top (Φ ∅) with htop | hlt
    · refine ⟨1, ?_⟩
      simpa [htop] using hfin
    · obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hne hfin.ne
      exact ⟨k, hk⟩
  have hle : (k : ℝ≥0∞) * Φ ∅ ≤ C * Φ V := by
    have hsum := hΦ hV hVW (fun (_ : Fin k) ↦ (∅ : Set X)) (fun _ ↦ isOpen_empty)
      (fun _ ↦ empty_subset V) (fun _ _ _ ↦ disjoint_empty _)
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  exact not_lt_of_ge hle hk

/-- A `0`-quasiadditive set function vanishes on every open subset of `W`. -/
theorem IsQuasiadditiveOn.eq_zero_of_zero {Φ : Set X → ℝ≥0∞} {W : Set X}
    (hΦ : IsQuasiadditiveOn Φ 0 W) {U : Set X} (hU : IsOpen U) (hUW : U ⊆ W) :
    Φ U = 0 := by
  have h := hΦ.le_mul_of_subset hU hU Subset.rfl hUW
  simpa using h

/-- Monotonicity of `IsQuasiadditiveOn` in the constant `C`. -/
theorem IsQuasiadditiveOn.mono {Φ : Set X → ℝ≥0∞} {C C' : ℝ≥0∞} {W : Set X}
    (hΦ : IsQuasiadditiveOn Φ C W) (hCC' : C ≤ C') :
    IsQuasiadditiveOn Φ C' W := fun _ hV hVW _ U hU hUV hdisj ↦
  (hΦ hV hVW U hU hUV hdisj).trans (by gcongr)

/-- Antitonicity of `IsQuasiadditiveOn` in the domain `W`. -/
theorem IsQuasiadditiveOn.mono_set {Φ : Set X → ℝ≥0∞} {C : ℝ≥0∞} {W W' : Set X}
    (hΦ : IsQuasiadditiveOn Φ C W) (hW'W : W' ⊆ W) :
    IsQuasiadditiveOn Φ C W' := fun _ hV hVW' _ U hU hUV hdisj ↦
  hΦ hV (hVW'.trans hW'W) U hU hUV hdisj

/-- The identically zero set function is `C`-quasiadditive on any set `W` for every `C`. -/
theorem isQuasiadditiveOn_zero (C : ℝ≥0∞) (W : Set X) :
    IsQuasiadditiveOn (fun _ : Set X ↦ (0 : ℝ≥0∞)) C W := by
  intro _ _ _ _ _ _ _ _
  simp

/-- Scaling a `C`-quasiadditive set function by `a : ℝ≥0∞` preserves `C`-quasiadditivity. -/
theorem IsQuasiadditiveOn.const_mul {Φ : Set X → ℝ≥0∞} {C : ℝ≥0∞} {W : Set X}
    (hΦ : IsQuasiadditiveOn Φ C W) (a : ℝ≥0∞) :
    IsQuasiadditiveOn (fun U ↦ a * Φ U) C W := by
  intro V hV hVW k U hU hUV hdisj
  calc ∑ i : Fin k, a * Φ (U i)
      = a * ∑ i : Fin k, Φ (U i) := (Finset.mul_sum _ _ _).symm
    _ ≤ a * (C * Φ V) := by gcongr; exact hΦ hV hVW U hU hUV hdisj
    _ = C * (a * Φ V) := mul_left_comm a C (Φ V)

/-- Pointwise sum of a `C₁`-quasiadditive and a `C₂`-quasiadditive set function is
`max C₁ C₂`-quasiadditive. -/
theorem IsQuasiadditiveOn.add {Φ₁ Φ₂ : Set X → ℝ≥0∞} {C₁ C₂ : ℝ≥0∞} {W : Set X}
    (h₁ : IsQuasiadditiveOn Φ₁ C₁ W) (h₂ : IsQuasiadditiveOn Φ₂ C₂ W) :
    IsQuasiadditiveOn (fun U ↦ Φ₁ U + Φ₂ U) (max C₁ C₂) W := by
  intro V hV hVW k U hU hUV hdisj
  calc ∑ i : Fin k, (Φ₁ (U i) + Φ₂ (U i))
      = (∑ i : Fin k, Φ₁ (U i)) + ∑ i : Fin k, Φ₂ (U i) := Finset.sum_add_distrib
    _ ≤ C₁ * Φ₁ V + C₂ * Φ₂ V :=
        add_le_add (h₁ hV hVW U hU hUV hdisj) (h₂ hV hVW U hU hUV hdisj)
    _ ≤ max C₁ C₂ * Φ₁ V + max C₁ C₂ * Φ₂ V := by
        gcongr
        · exact le_max_left C₁ C₂
        · exact le_max_right C₁ C₂
    _ = max C₁ C₂ * (Φ₁ V + Φ₂ V) := (mul_add _ _ _).symm

/-- Any measure on a space with measurable open sets is globally `1`-quasiadditive. -/
theorem IsQuasiadditive.measure [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) :
    IsQuasiadditive (fun U ↦ ν U) 1 := by
  intro V _ _ k U hU hUV hdisj
  rw [one_mul, ← tsum_fintype (L := .unconditional _) (fun i ↦ ν (U i)),
    ← measure_iUnion (fun i j hij ↦ hdisj hij) (fun i ↦ (hU i).measurableSet)]
  exact measure_mono (iUnion_subset hUV)

/-- For any measure `ν` and any (possibly non-measurable) set `E`, the restricted set function
`U ↦ ν (U ∩ E)` is globally `1`-quasiadditive. -/
theorem IsQuasiadditive.measure_inter [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : Measure X) (E : Set X) :
    IsQuasiadditive (fun U ↦ ν (U ∩ E)) 1 := by
  intro V hV hVW k U hU hUV hdisj
  have h1 : IsQuasiadditive (fun U ↦ (ν.restrict E) U) 1 := IsQuasiadditive.measure (ν.restrict E)
  have h_eq : ∀ {A : Set X}, IsOpen A → ν.restrict E A = ν (A ∩ E) := fun hA ↦
    Measure.restrict_apply hA.measurableSet
  simpa only [h_eq hV, fun i ↦ h_eq (hU i)] using h1 hV hVW U hU hUV hdisj

/-- Sufficient criterion: if `Φ` is monotone on open subsets of `W` and `∑ i, Φ (U i) ≤
C * Φ (⋃ i, U i)` for every finite pairwise disjoint family of open subsets of `W`, then `Φ` is
`C`-quasiadditive on `W`. -/
theorem isQuasiadditiveOn_of_monotone_of_iUnion {Φ : Set X → ℝ≥0∞} {C : ℝ≥0∞} {W : Set X}
    (hmono : ∀ ⦃U₁ U₂ : Set X⦄, IsOpen U₁ → IsOpen U₂ → U₁ ⊆ U₂ → U₂ ⊆ W → Φ U₁ ≤ Φ U₂)
    (hunion : ∀ {k : ℕ} (U : Fin k → Set X), (∀ i, IsOpen (U i)) → (∀ i, U i ⊆ W) →
      Pairwise (Function.onFun Disjoint U) → ∑ i, Φ (U i) ≤ C * Φ (⋃ i, U i)) :
    IsQuasiadditiveOn Φ C W := by
  intro V hV hVW k U hU hUV hdisj
  have hUiW : ∀ i, U i ⊆ W := fun i ↦ (hUV i).trans hVW
  calc ∑ i, Φ (U i)
      ≤ C * Φ (⋃ i, U i) := hunion U hU hUiW hdisj
    _ ≤ C * Φ V := by
        gcongr
        exact hmono (isOpen_iUnion hU) hV (iUnion_subset hUV) hVW

end Quasiadditive

/-! ### Upper and lower open-ball derivatives -/

section BallDerivatives

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Pointwise upper open-ball derivative of a set function `Φ : Set X → ℝ≥0∞` with respect to a
measure `μ` at `x ∈ X`, defined as `limsup_{r → 0⁺} Φ (ball x r) / μ (ball x r)` in `ℝ≥0∞`. -/
noncomputable def upperBallDeriv (Φ : Set X → ℝ≥0∞) (μ : Measure X) (x : X) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ Φ (ball x r) / μ (ball x r)) (𝓝[>] 0)

/-- Definitional unfolding of `MeasureTheory.upperBallDeriv`. -/
theorem upperBallDeriv_def (Φ : Set X → ℝ≥0∞) (μ : Measure X) :
    upperBallDeriv Φ μ = fun x ↦ limsup (fun r : ℝ ↦ Φ (ball x r) / μ (ball x r)) (𝓝[>] 0) := by
  rfl

/-- Pointwise evaluation formula for `MeasureTheory.upperBallDeriv`. -/
@[simp, grind =]
theorem upperBallDeriv_apply (Φ : Set X → ℝ≥0∞) (μ : Measure X) (x : X) :
    upperBallDeriv Φ μ x = limsup (fun r : ℝ ↦ Φ (ball x r) / μ (ball x r)) (𝓝[>] 0) := by
  rfl

/-- Pointwise lower open-ball derivative of a set function `Φ : Set X → ℝ≥0∞` with respect to a
measure `μ` at `x ∈ X`, defined as `liminf_{r → 0⁺} Φ (ball x r) / μ (ball x r)` in `ℝ≥0∞`. -/
noncomputable def lowerBallDeriv (Φ : Set X → ℝ≥0∞) (μ : Measure X) (x : X) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ Φ (ball x r) / μ (ball x r)) (𝓝[>] 0)

/-- Definitional unfolding of `MeasureTheory.lowerBallDeriv`. -/
theorem lowerBallDeriv_def (Φ : Set X → ℝ≥0∞) (μ : Measure X) :
    lowerBallDeriv Φ μ = fun x ↦ liminf (fun r : ℝ ↦ Φ (ball x r) / μ (ball x r)) (𝓝[>] 0) := by
  rfl

/-- Pointwise evaluation formula for `MeasureTheory.lowerBallDeriv`. -/
@[simp, grind =]
theorem lowerBallDeriv_apply (Φ : Set X → ℝ≥0∞) (μ : Measure X) (x : X) :
    lowerBallDeriv Φ μ x = liminf (fun r : ℝ ↦ Φ (ball x r) / μ (ball x r)) (𝓝[>] 0) := by
  rfl

/-- At every point `x : X`, `lowerBallDeriv Φ μ x ≤ upperBallDeriv Φ μ x`. -/
theorem lowerBallDeriv_le_upperBallDeriv (Φ : Set X → ℝ≥0∞) (μ : Measure X) (x : X) :
    lowerBallDeriv Φ μ x ≤ upperBallDeriv Φ μ x :=
  liminf_le_limsup

/-- The upper open-ball derivative of the identically zero set function vanishes everywhere. -/
theorem upperBallDeriv_zero (μ : Measure X) (x : X) :
    upperBallDeriv (fun _ : Set X ↦ (0 : ℝ≥0∞)) μ x = 0 := by
  simp [upperBallDeriv_apply]

/-- The lower open-ball derivative of the identically zero set function vanishes everywhere. -/
theorem lowerBallDeriv_zero (μ : Measure X) (x : X) :
    lowerBallDeriv (fun _ : Set X ↦ (0 : ℝ≥0∞)) μ x = 0 := by
  simp [lowerBallDeriv_apply]

/-- Local monotonicity of `upperBallDeriv`: if `Φ (ball x r) ≤ Ψ (ball x r)` for all sufficiently
small `r > 0`, then `upperBallDeriv Φ μ x ≤ upperBallDeriv Ψ μ x`. -/
theorem upperBallDeriv_le_of_eventually {Φ Ψ : Set X → ℝ≥0∞} {μ : Measure X} {x : X}
    (h : ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) r₀, Φ (ball x r) ≤ Ψ (ball x r)) :
    upperBallDeriv Φ μ x ≤ upperBallDeriv Ψ μ x := by
  obtain ⟨r₀, hr₀, hle⟩ := h
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  exact ENNReal.div_le_div_right (hle r hr) _

/-- Local monotonicity of `lowerBallDeriv`: if `Φ (ball x r) ≤ Ψ (ball x r)` for all sufficiently
small `r > 0`, then `lowerBallDeriv Φ μ x ≤ lowerBallDeriv Ψ μ x`. -/
theorem lowerBallDeriv_le_of_eventually {Φ Ψ : Set X → ℝ≥0∞} {μ : Measure X} {x : X}
    (h : ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) r₀, Φ (ball x r) ≤ Ψ (ball x r)) :
    lowerBallDeriv Φ μ x ≤ lowerBallDeriv Ψ μ x := by
  obtain ⟨r₀, hr₀, hle⟩ := h
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  exact ENNReal.div_le_div_right (hle r hr) _

/-- Local germ invariance of `upperBallDeriv`. -/
theorem upperBallDeriv_congr_eventually {Φ Ψ : Set X → ℝ≥0∞} {μ : Measure X} {x : X}
    (h : ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) r₀, Φ (ball x r) = Ψ (ball x r)) :
    upperBallDeriv Φ μ x = upperBallDeriv Ψ μ x := by
  obtain ⟨r₀, hr₀, heq⟩ := h
  exact le_antisymm
    (upperBallDeriv_le_of_eventually ⟨r₀, hr₀, fun r hr ↦ (heq r hr).le⟩)
    (upperBallDeriv_le_of_eventually ⟨r₀, hr₀, fun r hr ↦ (heq r hr).symm.le⟩)

/-- Local germ invariance of `lowerBallDeriv`. -/
theorem lowerBallDeriv_congr_eventually {Φ Ψ : Set X → ℝ≥0∞} {μ : Measure X} {x : X}
    (h : ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) r₀, Φ (ball x r) = Ψ (ball x r)) :
    lowerBallDeriv Φ μ x = lowerBallDeriv Ψ μ x := by
  obtain ⟨r₀, hr₀, heq⟩ := h
  exact le_antisymm
    (lowerBallDeriv_le_of_eventually ⟨r₀, hr₀, fun r hr ↦ (heq r hr).le⟩)
    (lowerBallDeriv_le_of_eventually ⟨r₀, hr₀, fun r hr ↦ (heq r hr).symm.le⟩)

/-- If `upperBallDeriv Φ μ x ≤ lowerBallDeriv Φ μ x`, then the ball ratio
`Φ (ball x r) / μ (ball x r)` converges in `ℝ≥0∞` as `r → 0⁺` to their common value. -/
theorem tendsto_ball_div_of_upperBallDeriv_le_lowerBallDeriv {Φ : Set X → ℝ≥0∞} {μ : Measure X}
    {x : X} (hle : upperBallDeriv Φ μ x ≤ lowerBallDeriv Φ μ x) :
    Tendsto (fun r : ℝ ↦ Φ (ball x r) / μ (ball x r)) (𝓝[>] 0) (𝓝 (upperBallDeriv Φ μ x)) :=
  tendsto_of_le_liminf_of_limsup_le hle le_rfl

/-- If `upperBallDeriv Φ μ x < c` for a positive finite threshold `c ∈ (0, ∞)`, then there exists
`r₀ > 0` such that `Φ (ball x r) ≤ c * μ (ball x r)` for all `r ∈ Set.Ioo 0 r₀`. -/
theorem exists_ball_le_mul_of_upperBallDeriv_lt {Φ : Set X → ℝ≥0∞} {μ : Measure X} {x : X}
    {c : ℝ≥0∞} (hc0 : 0 < c) (hctop : c < ∞) (hlt : upperBallDeriv Φ μ x < c) :
    ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) r₀, Φ (ball x r) ≤ c * μ (ball x r) := by
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, Φ (ball x r) / μ (ball x r) < c :=
    eventually_lt_of_limsup_lt hlt
  obtain ⟨r₀, hr₀, hr⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
  exact ⟨r₀, hr₀, fun r hrI ↦
    (ENNReal.div_le_iff_le_mul (Or.inr hctop.ne) (Or.inr hc0.ne')).mp (hr hrI).le⟩

/-- If `upperBallDeriv Φ μ x < ∞`, then there exist a finite real constant `M > 0` and a scale
`r₀ > 0` such that `Φ (ball x r) ≤ ENNReal.ofReal M * μ (ball x r)` for all
`r ∈ Set.Ioo 0 r₀`. -/
theorem exists_ball_le_real_mul_of_upperBallDeriv_lt_top {Φ : Set X → ℝ≥0∞} {μ : Measure X} {x : X}
    (hlt : upperBallDeriv Φ μ x < ∞) :
    ∃ (M : ℝ) (r₀ : ℝ), 0 < M ∧ 0 < r₀ ∧
      ∀ r ∈ Ioo (0 : ℝ) r₀, Φ (ball x r) ≤ ENNReal.ofReal M * μ (ball x r) := by
  let M : ℝ := (upperBallDeriv Φ μ x).toReal + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hlt_M : upperBallDeriv Φ μ x < ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hlt.ne]
    exact ENNReal.ofReal_lt_ofReal_iff hM_pos |>.mpr (lt_add_one _)
  obtain ⟨r₀, hr₀, hball⟩ := exists_ball_le_mul_of_upperBallDeriv_lt
    (ENNReal.ofReal_pos.mpr hM_pos) ENNReal.ofReal_lt_top hlt_M
  exact ⟨M, r₀, hM_pos, hr₀, hball⟩

end BallDerivatives

end MeasureTheory

/-! ### Universal Besicovitch weak-type `(1, 1)` bounds for quasiadditive set functions -/

namespace Besicovitch

section MetricWeakType

open MeasureTheory

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

omit [OpensMeasurableSpace X] in
/-- **Universal weak-type `(1, 1)` Besicovitch inequality for quasiadditive set functions.**
On a second-countable metric space `(X, d)` with measurable open sets admitting no `(N + 1)`-point
`τ`-satellite configuration (`1 < τ`), let `W : Set X` be open, let `Φ : Set X → ℝ≥0∞` be
`C`-quasiadditive on `W`, and let `μ : Measure X` be an arbitrary measure (no finiteness or
doubling assumptions needed). Then for every `K ⊆ W` and every threshold `t : ℝ≥0∞`,
`t * μ {x ∈ K | t < upperBallDeriv Φ μ x} ≤ (N : ℝ≥0∞) * C * Φ W`. -/
theorem mul_measure_lt_upperBallDeriv_le
    {N : ℕ} {τ : ℝ} (hτ : 1 < τ) (hN : IsEmpty (SatelliteConfig X N τ))
    {Φ : Set X → ℝ≥0∞} {C : ℝ≥0∞} {W : Set X} (hW : IsOpen W) (hΦ : IsQuasiadditiveOn Φ C W)
    {K : Set X} (hKW : K ⊆ W) (μ : Measure X) (t : ℝ≥0∞) :
    t * μ {x ∈ K | t < upperBallDeriv Φ μ x} ≤ (N : ℝ≥0∞) * C * Φ W := by
  classical
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rcases eq_or_ne t ∞ with rfl | httop
  · simp
  let A : Set X := {x ∈ K | t < upperBallDeriv Φ μ x}
  change t * μ A ≤ (N : ℝ≥0∞) * C * Φ W
  rcases A.eq_empty_or_nonempty with hA_empty | hA_ne
  · simp [hA_empty]
  have hball : ∀ x ∈ A, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ball x r ⊆ W ∧
      t * μ (ball x r) ≤ Φ (ball x r) := by
    intro x hx
    obtain ⟨δ, hδ_pos, hδW⟩ := Metric.isOpen_iff.mp hW x (hKW hx.1)
    have hfreq : ∃ᶠ r : ℝ in 𝓝[>] 0, t < Φ (ball x r) / μ (ball x r) :=
      frequently_lt_of_lt_limsup (h := hx.2)
    have hIoo : Ioo 0 (min δ 1) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min hδ_pos zero_lt_one)
    obtain ⟨r, hr_lt, hrI⟩ := (hfreq.and_eventually (eventually_mem_set.mpr hIoo)).exists
    refine ⟨r, hrI.1, hrI.2.le.trans (min_le_right _ _),
      (ball_subset_ball (hrI.2.le.trans (min_le_left _ _))).trans hδW,
      ENNReal.mul_le_of_le_div hr_lt.le⟩
  choose! r hr_pos hr_le1 hr_sub hr_mul using hball
  let pkg : BallPackage A X :=
    { c := fun x ↦ x.1
      r := fun x ↦ r x.1
      rpos := fun x ↦ hr_pos x.1 x.2
      r_bound := 1
      r_le := fun x ↦ hr_le1 x.1 x.2 }
  obtain ⟨u, hdisj, hcov⟩ := exist_disjoint_covering_families hτ hN pkg
  have hcount : ∀ i : Fin N, (u i).Countable := fun i ↦
    (hdisj i).countable_of_nonempty_interior fun j _ ↦
      (nonempty_ball.2 (pkg.rpos j)).mono ball_subset_interior_closedBall
  have hA_cov : A ⊆ ⋃ i : Fin N, ⋃ j ∈ u i, ball j.1 (r j.1) := fun x hx ↦ by
    simpa only [pkg, mem_iUnion] using hcov ⟨⟨x, hx⟩, rfl⟩
  have hfam : ∀ i : Fin N,
      t * μ (⋃ j ∈ u i, ball j.1 (r j.1)) ≤ C * Φ W := by
    intro i
    have : Countable (u i) := (hcount i).to_subtype
    have hdisj_ball : Pairwise (Function.onFun Disjoint fun j : u i ↦ ball j.1.1 (r j.1.1)) :=
      fun a b hab ↦
        (hdisj i a.2 b.2 (Subtype.coe_injective.ne hab)).mono
          ball_subset_closedBall ball_subset_closedBall
    calc t * μ (⋃ j ∈ u i, ball j.1 (r j.1))
        = t * μ (⋃ j : u i, ball j.1.1 (r j.1.1)) := by rw [biUnion_eq_iUnion]
      _ ≤ t * ∑' j : u i, μ (ball j.1.1 (r j.1.1)) := by gcongr; exact measure_iUnion_le _
      _ = ∑' j : u i, t * μ (ball j.1.1 (r j.1.1)) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' j : u i, Φ (ball j.1.1 (r j.1.1)) :=
          tsum_le_tsum fun j ↦ hr_mul j.1.1 j.1.2
      _ ≤ C * Φ W :=
          hΦ.tsum_le hW Subset.rfl (fun j : u i ↦ ball j.1.1 (r j.1.1))
            (fun _ ↦ isOpen_ball) (fun j ↦ hr_sub j.1.1 j.1.2) hdisj_ball
  calc t * μ A
      ≤ t * μ (⋃ i : Fin N, ⋃ j ∈ u i, ball j.1 (r j.1)) := by gcongr
    _ ≤ t * ∑ i : Fin N, μ (⋃ j ∈ u i, ball j.1 (r j.1)) := by
        gcongr; exact measure_iUnion_fintype_le μ _
    _ = ∑ i : Fin N, t * μ (⋃ j ∈ u i, ball j.1 (r j.1)) := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : Fin N, C * Φ W := Finset.sum_le_sum fun i _ ↦ hfam i
    _ = (N : ℝ≥0∞) * (C * Φ W) := by simp
    _ = (N : ℝ≥0∞) * C * Φ W := (mul_assoc _ _ _).symm

omit [OpensMeasurableSpace X] in
/-- Divided form of `Besicovitch.mul_measure_lt_upperBallDeriv_le` for positive finite thresholds
`t ∈ (0, ∞)`. -/
theorem measure_lt_upperBallDeriv_le
    {N : ℕ} {τ : ℝ} (hτ : 1 < τ) (hN : IsEmpty (SatelliteConfig X N τ))
    {Φ : Set X → ℝ≥0∞} {C : ℝ≥0∞} {W : Set X} (hW : IsOpen W) (hΦ : IsQuasiadditiveOn Φ C W)
    {K : Set X} (hKW : K ⊆ W) (μ : Measure X) {t : ℝ≥0∞} (ht0 : 0 < t) (httop : t < ∞) :
    μ {x ∈ K | t < upperBallDeriv Φ μ x} ≤ (N : ℝ≥0∞) * C * Φ W / t :=
  ENNReal.le_div_iff_mul_le (Or.inl ht0.ne') (Or.inl httop.ne) |>.mpr
    (by
      rw [mul_comm]
      exact mul_measure_lt_upperBallDeriv_le hτ hN hW hΦ hKW μ t)

/-- If `C < ∞` and `Φ W < ∞`, then `upperBallDeriv Φ μ x < ∞` for `μ`-almost every `x ∈ W`. -/
theorem ae_upperBallDeriv_lt_top_of_lt_top
    {N : ℕ} {τ : ℝ} (hτ : 1 < τ) (hN : IsEmpty (SatelliteConfig X N τ))
    {Φ : Set X → ℝ≥0∞} {C : ℝ≥0∞} (hC : C < ∞) {W : Set X} (hW : IsOpen W)
    (hΦ : IsQuasiadditiveOn Φ C W) (hΦW : Φ W < ∞) (μ : Measure X) :
    ∀ᵐ x ∂(μ.restrict W), upperBallDeriv Φ μ x < ∞ := by
  let E : Set X := {x ∈ W | upperBallDeriv Φ μ x = ∞}
  have hE_null : μ E = 0 := by
    refine le_antisymm ?_ bot_le
    have htop : (N : ℝ≥0∞) * C * Φ W ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hC.ne) hΦW.ne
    have htend : Tendsto (fun k : ℕ ↦ (N : ℝ≥0∞) * C * Φ W / ((k + 1 : ℕ) : ℝ≥0∞))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (N : ℝ≥0∞) * C * Φ W / ((k + 1 : ℕ) : ℝ≥0∞))
          atTop (𝓝 ((N : ℝ≥0∞) * C * Φ W / ∞)) :=
        ENNReal.Tendsto.const_div
          (ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)) (Or.inr htop)
      simpa [ENNReal.div_top] using hdiv
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall fun k : ℕ ↦ ?_)
    have hsub : E ⊆ {x ∈ W | ((k + 1 : ℕ) : ℝ≥0∞) < upperBallDeriv Φ μ x} := fun x hx ↦
      ⟨hx.1, hx.2.symm ▸ ENNReal.natCast_lt_top (k + 1)⟩
    calc μ E
        ≤ μ {x ∈ W | ((k + 1 : ℕ) : ℝ≥0∞) < upperBallDeriv Φ μ x} := measure_mono hsub
      _ ≤ (N : ℝ≥0∞) * C * Φ W / ((k + 1 : ℕ) : ℝ≥0∞) :=
          measure_lt_upperBallDeriv_le hτ hN hW hΦ Subset.rfl μ
            (Nat.cast_pos.mpr (Nat.succ_pos k)) (ENNReal.natCast_lt_top _)
  rw [ae_iff, Measure.restrict_apply₀']
  · have h_eq : {a | ¬upperBallDeriv Φ μ a < ∞} ∩ W = E := by
      ext x
      simp [E, and_comm]
    rw [h_eq]
    exact hE_null
  · exact hW.measurableSet.nullMeasurableSet

/-- Local finiteness upgrade: if `C < ∞` and every `x ∈ W` has an open neighborhood `U ⊆ W` with
`Φ U < ∞`, then `upperBallDeriv Φ μ x < ∞` for `μ`-almost every `x ∈ W`. -/
theorem ae_upperBallDeriv_lt_top_of_locally_lt_top
    {N : ℕ} {τ : ℝ} (hτ : 1 < τ) (hN : IsEmpty (SatelliteConfig X N τ))
    {Φ : Set X → ℝ≥0∞} {C : ℝ≥0∞} (hC : C < ∞) {W : Set X} (hW : IsOpen W)
    (hΦ : IsQuasiadditiveOn Φ C W)
    (hloc : ∀ x ∈ W, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ Φ U < ∞) (μ : Measure X) :
    ∀ᵐ x ∂(μ.restrict W), upperBallDeriv Φ μ x < ∞ := by
  choose U hU_open hxU hUW hUfin using fun x : W ↦ hloc x.1 x.2
  have hcov_W : W ⊆ ⋃ x : W, U x := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨I, hI_count, hI_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  have hW_sub : W ⊆ ⋃ x ∈ I, U x := hcov_W.trans hI_cov.ge
  have hnull_piece : ∀ x : W, μ {y ∈ U x | ¬upperBallDeriv Φ μ y < ∞} = 0 := by
    intro x
    have hpiece := ae_upperBallDeriv_lt_top_of_lt_top hτ hN hC (hU_open x)
      (hΦ.mono_set (hUW x)) (hUfin x) μ
    rw [ae_iff, Measure.restrict_apply₀' (hU_open x).measurableSet.nullMeasurableSet] at hpiece
    rw [show {y ∈ U x | ¬upperBallDeriv Φ μ y < ∞} =
        {a | ¬upperBallDeriv Φ μ a < ∞} ∩ U x by ext; simp [and_comm]]
    exact hpiece
  have hnull_all : μ {y ∈ W | ¬upperBallDeriv Φ μ y < ∞} = 0 := by
    have hsub : {y ∈ W | ¬upperBallDeriv Φ μ y < ∞} ⊆
        ⋃ x ∈ I, {y ∈ U x | ¬upperBallDeriv Φ μ y < ∞} := by
      intro y hy
      obtain ⟨x, hxI, hyU⟩ := mem_iUnion₂.mp (hW_sub hy.1)
      exact mem_iUnion₂.mpr ⟨x, hxI, hyU, hy.2⟩
    refine measure_mono_null hsub ?_
    exact (measure_biUnion_null_iff hI_count).mpr fun x _ ↦ hnull_piece x
  rw [ae_iff, Measure.restrict_apply₀' hW.measurableSet.nullMeasurableSet]
  rw [show {a | ¬upperBallDeriv Φ μ a < ∞} ∩ W =
      {y ∈ W | ¬upperBallDeriv Φ μ y < ∞} by ext; simp [and_comm]]
  exact hnull_all

end MetricWeakType

section NormedWeakType

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

omit [OpensMeasurableSpace E] in
/-- Weak-type `(1, 1)` Besicovitch inequality for quasiadditive set functions on a
finite-dimensional real normed space `E`, with explicit multiplicity
`Besicovitch.multiplicity E`. -/
theorem measure_lt_upperBallDeriv_le_multiplicity
    {Φ : Set E → ℝ≥0∞} {C : ℝ≥0∞} {W : Set E} (hW : IsOpen W) (hΦ : IsQuasiadditiveOn Φ C W)
    {K : Set E} (hKW : K ⊆ W) (μ : Measure E) {t : ℝ≥0∞} (ht0 : 0 < t) (httop : t < ∞) :
    μ {x ∈ K | t < upperBallDeriv Φ μ x} ≤
      (Besicovitch.multiplicity E : ℝ≥0∞) * C * Φ W / t :=
  measure_lt_upperBallDeriv_le (one_lt_goodτ E) (isEmpty_satelliteConfig_multiplicity E)
    hW hΦ hKW μ ht0 httop

/-- On a finite-dimensional real normed space `E`, every `C`-quasiadditive set function on an open
set `W` with `C < ∞` and `Φ W < ∞` has `upperBallDeriv Φ μ x < ∞` for `μ`-almost every
`x ∈ W`, for any measure `μ`. -/
theorem ae_upperBallDeriv_lt_top_normedSpace
    {Φ : Set E → ℝ≥0∞} {C : ℝ≥0∞} (hC : C < ∞) {W : Set E} (hW : IsOpen W)
    (hΦ : IsQuasiadditiveOn Φ C W) (hΦW : Φ W < ∞) (μ : Measure E) :
    ∀ᵐ x ∂(μ.restrict W), upperBallDeriv Φ μ x < ∞ :=
  ae_upperBallDeriv_lt_top_of_lt_top (one_lt_goodτ E)
    (isEmpty_satelliteConfig_multiplicity E) hC hW hΦ hΦW μ

end NormedWeakType

end Besicovitch

/-! ### Sharp oscillation inequality `upperBallDeriv ≤ C * lowerBallDeriv` on normed spaces -/

namespace MeasureTheory

section HaarComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Private radius-selection helper: inside an open set `U ∋ x`, any frequently holding condition
near `0⁺` produces a radius `r ∈ (0, δ)` with `closedBall x r ⊆ U`. -/
private lemma exists_closedBall_subset_of_frequently {Y : Type*} [PseudoMetricSpace Y]
    {x : Y} {U : Set Y} (hU : IsOpen U) (hxU : x ∈ U) {P : ℝ → Prop}
    (hfreq : ∃ᶠ r : ℝ in 𝓝[>] 0, P r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ Ioo (0 : ℝ) δ, closedBall x r ⊆ U ∧ P r := by
  obtain ⟨δU, hδU_pos, hδU_sub⟩ := Metric.isOpen_iff.mp hU x hxU
  have hIoo : Ioo 0 (min (δU / 2) δ) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min (half_pos hδU_pos) hδ)
  obtain ⟨r, hrP, hrI⟩ := (hfreq.and_eventually (eventually_mem_set.mpr hIoo)).exists
  exact ⟨r, ⟨hrI.1, hrI.2.trans_le (min_le_right _ _)⟩,
    (closedBall_subset_ball (lt_trans (hrI.2.trans_le (min_le_left _ _))
      (half_lt_self hδU_pos))).trans hδU_sub, hrP⟩

/-- Private covering helper: extracts a countable pairwise disjoint family of open balls from
`Besicovitch.exists_disjoint_closedBall_covering_ae` using `μ.addHaar_sphere_of_ne_zero`, giving
`μ T ≤ ∑' x : t, μ (T ∩ ball x.1 (r x.1))`. -/
private lemma exists_disjoint_openBall_covering_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → Set ℝ) (T : Set E) (hf_pos : ∀ x r, r ∈ f x → 0 < r)
    (hf : ∀ x ∈ T, ∀ δ > (0 : ℝ), (f x ∩ Ioo 0 δ).Nonempty) :
    ∃ (t : Set E) (r : E → ℝ), t.Countable ∧ t ⊆ T ∧ (∀ x ∈ t, r x ∈ f x) ∧
      Pairwise (Function.onFun Disjoint fun x : t ↦ ball x.1 (r x.1)) ∧
      μ T ≤ ∑' x : t, μ (T ∩ ball x.1 (r x.1)) := by
  obtain ⟨t, r, ht_count, htT, hr_mem, hcov, hdisj⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae μ f T hf (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
  have : Countable t := ht_count.to_subtype
  have hdisj_ball : Pairwise (Function.onFun Disjoint fun x : t ↦ ball x.1 (r x.1)) :=
    fun a b hab ↦
      (hdisj a.2 b.2 (Subtype.coe_injective.ne hab)).mono
        ball_subset_closedBall ball_subset_closedBall
  have hnull_spheres : μ (⋃ x : t, closedBall x.1 (r x.1) \ ball x.1 (r x.1)) = 0 := by
    refine measure_iUnion_null fun x ↦ ?_
    rw [closedBall_sdiff_ball]
    exact μ.addHaar_sphere_of_ne_zero x.1 (hf_pos x.1 (r x.1) (hr_mem x.1 x.2).1).ne'
  have hT_sub : T ⊆ (T \ ⋃ x ∈ t, closedBall x (r x)) ∪
      (⋃ x : t, closedBall x.1 (r x.1) \ ball x.1 (r x.1)) ∪
      (⋃ x : t, T ∩ ball x.1 (r x.1)) := by
    intro y hy
    by_cases h1 : y ∈ ⋃ x ∈ t, closedBall x (r x)
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp h1
      by_cases h2 : y ∈ ball x (r x)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨x, hx⟩, hy, h2⟩)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨x, hx⟩, hyx, h2⟩))
    · exact Or.inl (Or.inl ⟨hy, h1⟩)
  refine ⟨t, r, ht_count, htT, fun x hx ↦ (hr_mem x hx).1, hdisj_ball, ?_⟩
  calc μ T
      ≤ μ ((T \ ⋃ x ∈ t, closedBall x (r x)) ∪
          (⋃ x : t, closedBall x.1 (r x.1) \ ball x.1 (r x.1)) ∪
          (⋃ x : t, T ∩ ball x.1 (r x.1))) := measure_mono hT_sub
    _ ≤ μ (T \ ⋃ x ∈ t, closedBall x (r x)) +
          μ (⋃ x : t, closedBall x.1 (r x.1) \ ball x.1 (r x.1)) +
          μ (⋃ x : t, T ∩ ball x.1 (r x.1)) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = μ (⋃ x : t, T ∩ ball x.1 (r x.1)) := by rw [hcov, hnull_spheres, zero_add, zero_add]
    _ ≤ ∑' x : t, μ (T ∩ ball x.1 (r x.1)) := measure_iUnion_le _

/-- Private Stage 2 helper: on an open set `O ⊆ W`, if `Q₂ < upperBallDeriv Φ μ y` for all
`y ∈ Sx` where `Sx ⊆ O`, then `Q₂ * μ Sx ≤ C * Φ O`. -/
private lemma mul_measure_le_of_lt_upperBallDeriv (μ : Measure E) [μ.IsAddHaarMeasure]
    {Φ : Set E → ℝ≥0∞} {C Q₂ : ℝ≥0∞} {W O Sx : Set E} (hO : IsOpen O) (hOW : O ⊆ W)
    (hSxO : Sx ⊆ O) (hΦ : IsQuasiadditiveOn Φ C W)
    (hupper : ∀ y ∈ Sx, Q₂ < upperBallDeriv Φ μ y) :
    Q₂ * μ Sx ≤ C * Φ O := by
  let f₂ : E → Set ℝ := fun y ↦
    {ρ | 0 < ρ ∧ closedBall y ρ ⊆ O ∧ Q₂ * μ (ball y ρ) ≤ Φ (ball y ρ)}
  have hf₂ : ∀ y ∈ Sx, ∀ δ > (0 : ℝ), (f₂ y ∩ Ioo 0 δ).Nonempty := by
    intro y hy δ hδ
    obtain ⟨ρ, hρI, hρO, hρ_lt⟩ := exists_closedBall_subset_of_frequently hO (hSxO hy)
      (frequently_lt_of_lt_limsup (h := hupper y hy)) hδ
    exact ⟨ρ, ⟨hρI.1, hρO, ENNReal.mul_le_of_le_div hρ_lt.le⟩, hρI⟩
  obtain ⟨t₂, r₂, ht₂_count, _, hr₂_mem, hdisj_ball₂, hμSx_le⟩ :=
    exists_disjoint_openBall_covering_ae μ f₂ Sx (fun _ _ h ↦ h.1) hf₂
  have : Countable t₂ := ht₂_count.to_subtype
  calc Q₂ * μ Sx
      ≤ Q₂ * ∑' y : t₂, μ (Sx ∩ ball y.1 (r₂ y.1)) := by gcongr
    _ = ∑' y : t₂, Q₂ * μ (Sx ∩ ball y.1 (r₂ y.1)) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' y : t₂, Q₂ * μ (ball y.1 (r₂ y.1)) :=
        tsum_le_tsum fun y ↦ by gcongr; exact inter_subset_right
    _ ≤ ∑' y : t₂, Φ (ball y.1 (r₂ y.1)) := tsum_le_tsum fun y ↦ (hr₂_mem y.1 y.2).2.2
    _ ≤ C * Φ O :=
        hΦ.tsum_le hO hOW (fun y : t₂ ↦ ball y.1 (r₂ y.1)) (fun _ ↦ isOpen_ball)
          (fun y ↦ ball_subset_closedBall.trans (hr₂_mem y.1 y.2).2.1) hdisj_ball₂

/-- Private Stage 1 helper: if `C < ∞`, `0 < Q₁ < ∞`, and `C * Q₁ < Q₂`, then the bounded bad
slice `{x ∈ W ∩ closedBall 0 m | lowerBallDeriv Φ μ x < Q₁ ∧ Q₂ < upperBallDeriv Φ μ x}` has
`μ`-measure `0`. -/
private lemma measure_null_of_lowerBallDeriv_lt_of_lt_upperBallDeriv
    (μ : Measure E) [μ.IsAddHaarMeasure] {Φ : Set E → ℝ≥0∞} {C Q₁ Q₂ : ℝ≥0∞}
    (hC : C < ∞) (hQ₁_pos : 0 < Q₁) (hQ₁_top : Q₁ ≠ ∞) (hCQ : C * Q₁ < Q₂)
    {W : Set E} (hW : IsOpen W) (hΦ : IsQuasiadditiveOn Φ C W) (m : ℕ) :
    μ {x ∈ W ∩ closedBall (0 : E) m |
      lowerBallDeriv Φ μ x < Q₁ ∧ Q₂ < upperBallDeriv Φ μ x} = 0 := by
  let S : Set E := {x ∈ W ∩ closedBall (0 : E) m |
    lowerBallDeriv Φ μ x < Q₁ ∧ Q₂ < upperBallDeriv Φ μ x}
  let W₀ : Set E := W ∩ ball (0 : E) ((m : ℝ) + 1)
  have hW₀_open : IsOpen W₀ := hW.inter isOpen_ball
  have hSW₀ : S ⊆ W₀ := fun x hx ↦
    ⟨hx.1.1, mem_ball.mpr ((mem_closedBall.mp hx.1.2).trans_lt (lt_add_one (m : ℝ)))⟩
  have hS_fin : μ S < ∞ :=
    (measure_mono (hSW₀.trans inter_subset_right)).trans_lt measure_ball_lt_top
  have hCq_ne_top : C * Q₁ ≠ ∞ := ENNReal.mul_ne_top hC.ne hQ₁_top
  suffices h_eps : ∀ ε : ℝ≥0∞, 0 < ε → Q₂ * μ S ≤ C * Q₁ * (μ S + ε) by
    have hle_mul : Q₂ * μ S ≤ C * Q₁ * μ S := by
      have h_tend : Tendsto (fun ε : ℝ≥0∞ ↦ C * Q₁ * (μ S + ε))
          (𝓝[>] 0) (𝓝 (C * Q₁ * (μ S + 0))) :=
        ENNReal.Tendsto.const_mul
          (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds))
          (Or.inr hCq_ne_top)
      rw [add_zero] at h_tend
      exact ge_of_tendsto h_tend (eventually_nhdsWithin_of_forall fun ε hε ↦ h_eps ε hε)
    by_contra hμS_ne
    have hμS_pos : 0 < μ S := pos_iff_ne_zero.mpr hμS_ne
    have hlt : C * Q₁ * μ S < Q₂ * μ S := by
      rw [mul_comm (C * Q₁) (μ S), mul_comm Q₂ (μ S)]
      exact ENNReal.mul_lt_mul_right hμS_pos.ne' hS_fin.ne hCQ
    exact not_lt_of_ge hle_mul hlt
  intro ε hε_pos
  obtain ⟨U', hSU', hU'_open, hμU'⟩ := Set.exists_isOpen_le_add S μ hε_pos.ne'
  let U : Set E := U' ∩ W₀
  have hU_open : IsOpen U := hU'_open.inter hW₀_open
  have hSU : S ⊆ U := subset_inter hSU' hSW₀
  have hUW : U ⊆ W := inter_subset_right.trans inter_subset_left
  have hμU : μ U ≤ μ S + ε := (measure_mono inter_subset_left).trans hμU'
  let f₁ : E → Set ℝ := fun x ↦
    {r | 0 < r ∧ closedBall x r ⊆ U ∧ Φ (ball x r) ≤ Q₁ * μ (ball x r)}
  have hf₁ : ∀ x ∈ S, ∀ δ > (0 : ℝ), (f₁ x ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ hδ
    obtain ⟨r, hrI, hrU, hr_lt⟩ := exists_closedBall_subset_of_frequently hU_open
      (hSU hx) (frequently_lt_of_liminf_lt (h := hx.2.1)) hδ
    exact ⟨r, ⟨hrI.1, hrU,
      (ENNReal.div_le_iff_le_mul (Or.inr hQ₁_top) (Or.inr hQ₁_pos.ne')).mp hr_lt.le⟩, hrI⟩
  obtain ⟨t₁, r₁, ht₁_count, _, hr₁_mem, hdisj_ball₁, hμS_cov₁⟩ :=
    exists_disjoint_openBall_covering_ae μ f₁ S (fun _ _ h ↦ h.1) hf₁
  have : Countable t₁ := ht₁_count.to_subtype
  have hstage₂ : ∀ x : t₁, Q₂ * μ (S ∩ ball x.1 (r₁ x.1)) ≤ C * Q₁ * μ (ball x.1 (r₁ x.1)) := by
    intro x
    have hO_sub : ball x.1 (r₁ x.1) ⊆ W :=
      ball_subset_closedBall.trans (hr₁_mem x.1 x.2).2.1 |>.trans hUW
    calc Q₂ * μ (S ∩ ball x.1 (r₁ x.1))
        ≤ C * Φ (ball x.1 (r₁ x.1)) :=
          mul_measure_le_of_lt_upperBallDeriv μ isOpen_ball hO_sub inter_subset_right hΦ
            fun _ hy ↦ hy.1.2.2
      _ ≤ C * (Q₁ * μ (ball x.1 (r₁ x.1))) := by gcongr; exact (hr₁_mem x.1 x.2).2.2
      _ = C * Q₁ * μ (ball x.1 (r₁ x.1)) := (mul_assoc _ _ _).symm
  have hsum_ball₁ : ∑' x : t₁, μ (ball x.1 (r₁ x.1)) ≤ μ U := by
    rw [← measure_iUnion hdisj_ball₁ (fun _ ↦ measurableSet_ball)]
    exact measure_mono (iUnion_subset fun x ↦ ball_subset_closedBall.trans (hr₁_mem x.1 x.2).2.1)
  calc Q₂ * μ S
      ≤ Q₂ * ∑' x : t₁, μ (S ∩ ball x.1 (r₁ x.1)) := by gcongr
    _ = ∑' x : t₁, Q₂ * μ (S ∩ ball x.1 (r₁ x.1)) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' x : t₁, C * Q₁ * μ (ball x.1 (r₁ x.1)) := tsum_le_tsum hstage₂
    _ = C * Q₁ * ∑' x : t₁, μ (ball x.1 (r₁ x.1)) := ENNReal.tsum_mul_left
    _ ≤ C * Q₁ * μ U := by gcongr
    _ ≤ C * Q₁ * (μ S + ε) := by gcongr

/-- Private rational-separation helper: whenever `C * a < b` in `ℝ≥0∞` with `0 < C < ∞`, there
exist positive rationals `q₁, q₂` with `a < ENNReal.ofReal q₁`, `C * ENNReal.ofReal q₁ <
ENNReal.ofReal q₂`, and `ENNReal.ofReal q₂ < b`. -/
private lemma exists_rat_pair_of_mul_lt {C a b : ℝ≥0∞} (hC0 : C ≠ 0) (hC : C < ∞)
    (hlt : C * a < b) :
    ∃ (q₁ q₂ : ℚ), (0 : ℚ) < q₁ ∧ C * ENNReal.ofReal (q₁ : ℝ) < ENNReal.ofReal (q₂ : ℝ) ∧
      a < ENNReal.ofReal (q₁ : ℝ) ∧ ENNReal.ofReal (q₂ : ℝ) < b := by
  have ha_ne_top : a ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.mul_top hC0] at hlt
    exact not_top_lt hlt
  have hCa_ne_top : C * a ≠ ∞ := ENNReal.mul_ne_top hC.ne ha_ne_top
  obtain ⟨r₂, hr₂_pos, hr₂_lt⟩ :
      ∃ r₂ : ℝ, 0 < r₂ ∧ C * a < ENNReal.ofReal r₂ ∧ ENNReal.ofReal r₂ < b := by
    obtain ⟨m, hm_gt, hm_lt⟩ := exists_between hlt
    have hm_ne_top : m ≠ ∞ := ne_top_of_lt hm_lt
    refine ⟨m.toReal, ENNReal.toReal_pos (pos_of_gt hm_gt).ne' hm_ne_top, ?_, ?_⟩
    · simpa [ENNReal.ofReal_toReal hm_ne_top] using hm_gt
    · simpa [ENNReal.ofReal_toReal hm_ne_top] using hm_lt
  have hr₂_toReal : (C * a).toReal < r₂ := by
    simpa [ENNReal.toReal_ofReal hr₂_pos.le] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hr₂_lt.1
  obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn hr₂_toReal
  have hq₂_pos_real : (0 : ℝ) < (q₂ : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hq₂_gt
  have hq₂_enn_gt : C * a < ENNReal.ofReal (q₂ : ℝ) := by
    rw [← ENNReal.ofReal_toReal hCa_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hq₂_pos_real).mpr hq₂_gt
  have hq₂_enn_lt : ENNReal.ofReal (q₂ : ℝ) < b :=
    (ENNReal.ofReal_le_ofReal hq₂_lt.le).trans_lt hr₂_lt.2
  have ha_lt_div : a < ENNReal.ofReal (q₂ : ℝ) / C :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl hC.ne)).mpr
      (by rw [mul_comm]; exact hq₂_enn_gt)
  have hdiv_ne_top : ENNReal.ofReal (q₂ : ℝ) / C ≠ ∞ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top hC0
  obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (ENNReal.toReal_strict_mono hdiv_ne_top ha_lt_div)
  have hq₁_pos_real : (0 : ℝ) < (q₁ : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hq₁_gt
  have hq₁_pos : (0 : ℚ) < q₁ := Rat.cast_pos.mp hq₁_pos_real
  have ha_lt_q₁ : a < ENNReal.ofReal (q₁ : ℝ) := by
    rw [← ENNReal.ofReal_toReal ha_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hq₁_pos_real).mpr hq₁_gt
  have hCq₁_lt_q₂ : C * ENNReal.ofReal (q₁ : ℝ) < ENNReal.ofReal (q₂ : ℝ) := by
    have hq₁_lt_div : ENNReal.ofReal (q₁ : ℝ) < ENNReal.ofReal (q₂ : ℝ) / C := by
      rw [← ENNReal.ofReal_toReal hdiv_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hq₁_pos_real hq₁_lt)).mpr hq₁_lt
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl hC.ne)).mp hq₁_lt_div
  exact ⟨q₁, q₂, hq₁_pos, hCq₁_lt_q₂, ha_lt_q₁, hq₂_enn_lt⟩

/-- **Sharp almost-everywhere oscillation bound on finite-dimensional real normed spaces.**
Let `E` be a finite-dimensional real normed vector space equipped with its Borel `σ`-algebra and an
additive Haar measure `μ`. Let `W ⊆ E` be open, let `C : ℝ≥0∞` satisfy `C ≠ ∞` (i.e. `C < ∞`),
and let `Φ : Set E → ℝ≥0∞` be `C`-quasiadditive on `W`. Then
`upperBallDeriv Φ μ x ≤ C * lowerBallDeriv Φ μ x` for `μ`-almost every `x ∈ W`. -/
theorem ae_upperBallDeriv_le_mul_lowerBallDeriv
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {Φ : Set E → ℝ≥0∞} {C : ℝ≥0∞} (hC : C < ∞) {W : Set E} (hW : IsOpen W)
    (hΦ : IsQuasiadditiveOn Φ C W) :
    ∀ᵐ x ∂(μ.restrict W), upperBallDeriv Φ μ x ≤ C * lowerBallDeriv Φ μ x := by
  classical
  rcases eq_or_ne C 0 with rfl | hC0
  · refine ae_restrict_of_forall_mem hW.measurableSet fun x hxW ↦ ?_
    obtain ⟨r₀, hr₀, hr₀W⟩ := Metric.isOpen_iff.mp hW x hxW
    have hzero : upperBallDeriv Φ μ x = 0 := by
      have heq : ∃ r₁ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) r₁,
          Φ (ball x r) = (fun _ : Set E ↦ (0 : ℝ≥0∞)) (ball x r) :=
        ⟨r₀, hr₀, fun r hr ↦ hΦ.eq_zero_of_zero isOpen_ball
          ((ball_subset_ball hr.2.le).trans hr₀W)⟩
      rw [upperBallDeriv_congr_eventually (Ψ := fun _ : Set E ↦ (0 : ℝ≥0∞)) heq,
        upperBallDeriv_zero]
    rw [hzero, zero_mul]
  have hbad_sub : {x ∈ W | ¬upperBallDeriv Φ μ x ≤ C * lowerBallDeriv Φ μ x} ⊆
      ⋃ (m : ℕ) (q₁ : ℚ) (q₂ : ℚ),
        if h : (0 : ℚ) < q₁ ∧ C * ENNReal.ofReal (q₁ : ℝ) < ENNReal.ofReal (q₂ : ℝ) then
          {x ∈ W ∩ closedBall (0 : E) m |
            lowerBallDeriv Φ μ x < ENNReal.ofReal (q₁ : ℝ) ∧
            ENNReal.ofReal (q₂ : ℝ) < upperBallDeriv Φ μ x}
        else ∅ := by
    intro x hx
    simp only [mem_ofPred_eq, not_le] at hx
    obtain ⟨hxW, hClow_lt⟩ := hx
    obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
    obtain ⟨q₁, q₂, hq₁_pos, hCq₁_lt_q₂, hlow_lt_q₁, hq₂_enn_lt⟩ :=
      exists_rat_pair_of_mul_lt hC0 hC hClow_lt
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨q₁, mem_iUnion.mpr ⟨q₂, ?_⟩⟩⟩
    split_ifs with h_if
    · exact ⟨⟨hxW, mem_closedBall.mpr (by simpa [dist_zero_right] using hm)⟩,
        hlow_lt_q₁, hq₂_enn_lt⟩
    · exact absurd ⟨hq₁_pos, hCq₁_lt_q₂⟩ h_if
  have hbad_null : μ {x ∈ W | ¬upperBallDeriv Φ μ x ≤ C * lowerBallDeriv Φ μ x} = 0 := by
    refine measure_mono_null hbad_sub ?_
    refine measure_iUnion_null fun m ↦ measure_iUnion_null fun q₁ ↦ measure_iUnion_null fun q₂ ↦ ?_
    split_ifs with h
    · exact measure_null_of_lowerBallDeriv_lt_of_lt_upperBallDeriv μ hC
        (ENNReal.ofReal_pos.mpr (Rat.cast_pos.mpr h.1)) ENNReal.ofReal_ne_top h.2 hW hΦ m
    · exact measure_empty
  rw [ae_iff, Measure.restrict_apply₀' hW.measurableSet.nullMeasurableSet]
  rw [show {a | ¬upperBallDeriv Φ μ a ≤ C * lowerBallDeriv Φ μ a} ∩ W =
      {x ∈ W | ¬upperBallDeriv Φ μ x ≤ C * lowerBallDeriv Φ μ x} by ext; simp [and_comm]]
  exact hbad_null

/-- Global variant of `MeasureTheory.ae_upperBallDeriv_le_mul_lowerBallDeriv` for `W = Set.univ`. -/
theorem ae_upperBallDeriv_le_mul_lowerBallDeriv_univ
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {Φ : Set E → ℝ≥0∞} {C : ℝ≥0∞} (hC : C < ∞) (hΦ : IsQuasiadditive Φ C) :
    ∀ᵐ x ∂μ, upperBallDeriv Φ μ x ≤ C * lowerBallDeriv Φ μ x := by
  simpa using ae_upperBallDeriv_le_mul_lowerBallDeriv hC isOpen_univ hΦ

/-- Combined finiteness and oscillation comparison on `W` when `C < ∞` and `Φ W < ∞`: for
`μ`-almost every `x ∈ W`,
`lowerBallDeriv Φ μ x ≤ upperBallDeriv Φ μ x ≤ C * lowerBallDeriv Φ μ x < ∞`. -/
theorem ae_upperBallDeriv_le_mul_lowerBallDeriv_of_lt_top
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {Φ : Set E → ℝ≥0∞} {C : ℝ≥0∞} (hC : C < ∞) {W : Set E} (hW : IsOpen W)
    (hΦ : IsQuasiadditiveOn Φ C W) (hΦW : Φ W < ∞) :
    ∀ᵐ x ∂(μ.restrict W),
      lowerBallDeriv Φ μ x ≤ upperBallDeriv Φ μ x ∧
      upperBallDeriv Φ μ x ≤ C * lowerBallDeriv Φ μ x ∧
      C * lowerBallDeriv Φ μ x < ∞ := by
  have hfin := Besicovitch.ae_upperBallDeriv_lt_top_normedSpace hC hW hΦ hΦW μ
  have hle := ae_upperBallDeriv_le_mul_lowerBallDeriv (μ := μ) hC hW hΦ
  filter_upwards [hfin, hle] with x hx_fin hx_le
  have hlow_le : lowerBallDeriv Φ μ x ≤ upperBallDeriv Φ μ x :=
    lowerBallDeriv_le_upperBallDeriv Φ μ x
  have hlow_fin : lowerBallDeriv Φ μ x < ∞ := lt_of_le_of_lt hlow_le hx_fin
  exact ⟨hlow_le, hx_le, ENNReal.mul_lt_top hC hlow_fin⟩

/-- When `C = 1`, any `1`-quasiadditive set function on an open set `W` is open-ball
differentiable `μ`-almost everywhere on `W` (with respect to any additive Haar measure `μ`), i.e.
`Φ (ball x r) / μ (ball x r)` converges in `ℝ≥0∞` as `r → 0⁺` to `upperBallDeriv Φ μ x`. -/
theorem ae_tendsto_ball_div_of_one
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {Φ : Set E → ℝ≥0∞} {W : Set E} (hW : IsOpen W) (hΦ : IsQuasiadditiveOn Φ 1 W) :
    ∀ᵐ x ∂(μ.restrict W),
      Tendsto (fun r : ℝ ↦ Φ (ball x r) / μ (ball x r)) (𝓝[>] 0) (𝓝 (upperBallDeriv Φ μ x)) := by
  have hle := ae_upperBallDeriv_le_mul_lowerBallDeriv (μ := μ) ENNReal.one_lt_top hW hΦ
  filter_upwards [hle] with x hx
  rw [one_mul] at hx
  exact tendsto_ball_div_of_upperBallDeriv_le_lowerBallDeriv hx

end HaarComparison

/-! ### Non-vacuity and sharpness counterexample witnesses -/

section Witnesses

/-- Positive witness: `U ↦ volume (U ∩ Ioo (0 : ℝ) 1)` on `ℝ` is globally `1`-quasiadditive with
total mass `1` on `Set.univ`. -/
theorem isQuasiadditive_volume_inter_Ioo :
    IsQuasiadditive (fun U : Set ℝ ↦ volume (U ∩ Ioo (0 : ℝ) 1)) 1 :=
  IsQuasiadditive.measure_inter (volume : Measure ℝ) (Ioo 0 1)

/-- Private helper: `volume (ball (1 / 2 : ℝ) r ∩ Ioo (0 : ℝ) 1) / volume (ball (1 / 2 : ℝ) r) → 1`
as `r → 0⁺`. -/
private lemma tendsto_ball_volume_inter_Ioo_half :
    Tendsto
      (fun r : ℝ ↦ volume (ball (1 / 2 : ℝ) r ∩ Ioo (0 : ℝ) 1) / volume (ball (1 / 2 : ℝ) r))
      (𝓝[>] 0) (𝓝 1) := by
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      volume (ball (1 / 2 : ℝ) r ∩ Ioo (0 : ℝ) 1) / volume (ball (1 / 2 : ℝ) r) = 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    have hsub : ball (1 / 2 : ℝ) r ⊆ Ioo (0 : ℝ) 1 := by
      intro y hy
      rw [mem_ball, Real.dist_eq, abs_lt] at hy
      exact ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩
    rw [inter_eq_left.mpr hsub, ENNReal.div_self]
    · exact (Metric.measure_ball_pos volume (1 / 2 : ℝ) hr.1).ne'
    · exact measure_ball_lt_top.ne
  exact tendsto_const_nhds.congr' (hev.mono fun _ hr ↦ hr.symm)

/-- At `x = 1 / 2`, the upper open-ball derivative of `U ↦ volume (U ∩ Ioo (0 : ℝ) 1)` with
respect to Lebesgue measure on `ℝ` equals `1`. -/
theorem upperBallDeriv_volume_inter_Ioo_half :
    upperBallDeriv (fun U : Set ℝ ↦ volume (U ∩ Ioo (0 : ℝ) 1)) volume (1 / 2 : ℝ) = 1 :=
  tendsto_ball_volume_inter_Ioo_half.limsup_eq

/-- At `x = 1 / 2`, the lower open-ball derivative of `U ↦ volume (U ∩ Ioo (0 : ℝ) 1)` with
respect to Lebesgue measure on `ℝ` equals `1`. -/
theorem lowerBallDeriv_volume_inter_Ioo_half :
    lowerBallDeriv (fun U : Set ℝ ↦ volume (U ∩ Ioo (0 : ℝ) 1)) volume (1 / 2 : ℝ) = 1 :=
  tendsto_ball_volume_inter_Ioo_half.liminf_eq

/-- Sharpness counterexample: the monotone set function `Φ(U) = (volume U) ^ (1 / 2 : ℝ)` on `ℝ`
vanishes at `∅` and has `Φ (Ioo 0 1) = 1 < ∞`, yet is not `C`-quasiadditive on `Ioo 0 1` for any
finite `C < ∞`. -/
theorem not_isQuasiadditiveOn_sqrt_volume_Ioo {C : ℝ≥0∞} (hC : C < ∞) :
    ¬IsQuasiadditiveOn (fun U : Set ℝ ↦ (volume U) ^ (1 / 2 : ℝ)) C (Ioo (0 : ℝ) 1) := by
  intro hΦ
  let m : ℕ := Nat.floor C.toReal + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_gt : C.toReal < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one C.toReal
  let k : ℕ := m ^ 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let U : Fin k → Set ℝ := fun i ↦ Ioo ((i : ℝ) / (k : ℝ)) (((i : ℝ) + 1) / (k : ℝ))
  have hU_open : ∀ i, IsOpen (U i) := fun _ ↦ isOpen_Ioo
  have hU_sub : ∀ i, U i ⊆ Ioo (0 : ℝ) 1 := by
    intro i y hy
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have hi_lt : (i : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt i.isLt
    refine ⟨?_, ?_⟩
    · exact lt_of_le_of_lt (div_nonneg hi0 hk_pos.le) hy.1
    · exact lt_of_lt_of_le hy.2 ((div_le_one hk_pos).mpr hi_lt)
  have hU_disj : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_iff]
    intro y hy
    rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · have hij_le : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij_lt
      have h1 : y < ((i : ℝ) + 1) / (k : ℝ) := hy.1.2
      have h2 : (j : ℝ) / (k : ℝ) < y := hy.2.1
      have h3 : ((i : ℝ) + 1) / (k : ℝ) ≤ (j : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right hij_le hk_pos.le
      linarith
    · have hji_le : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hji_lt
      have h1 : y < ((j : ℝ) + 1) / (k : ℝ) := hy.2.2
      have h2 : (i : ℝ) / (k : ℝ) < y := hy.1.1
      have h3 : ((j : ℝ) + 1) / (k : ℝ) ≤ (i : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right hji_le hk_pos.le
      linarith
  have h_each : ∀ i : Fin k, (volume (U i)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (1 / (m : ℝ)) := by
    intro i
    have hvol : volume (U i) = ENNReal.ofReal (1 / (k : ℝ)) := by
      rw [Real.volume_Ioo]
      congr 1
      field_simp
      ring
    rw [hvol, ENNReal.ofReal_rpow_of_pos (by positivity)]
    congr 1
    have hk_eq : (k : ℝ) = (m : ℝ) ^ 2 := by push_cast [k]; rfl
    rw [hk_eq, one_div, Real.inv_rpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (Nat.cast_nonneg m), one_div]
  have hΦ_Ioo : (volume (Ioo (0 : ℝ) 1)) ^ (1 / 2 : ℝ) = 1 := by
    simp [Real.volume_Ioo]
  have hsum : ∑ i : Fin k, (volume (U i)) ^ (1 / 2 : ℝ) = (m : ℝ≥0∞) := by
    simp_rw [h_each, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    have hk_prod : (k : ℝ) * (1 / (m : ℝ)) = (m : ℝ) := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hk_eq : (k : ℝ) = (m : ℝ) ^ 2 := by push_cast [k]; rfl
      rw [hk_eq]
      field_simp
    rw [hk_prod, ENNReal.ofReal_natCast]
  have hle := hΦ isOpen_Ioo Subset.rfl U hU_open hU_sub hU_disj
  dsimp only at hle
  rw [hsum, hΦ_Ioo, mul_one] at hle
  have hlt : C < (m : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hC.ne, ← ENNReal.ofReal_natCast m]
    exact ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr hm_pos) |>.mpr hm_gt
  exact not_lt_of_ge hle hlt

/-- Private helper: `(volume (ball x r)) ^ (1 / 2 : ℝ) / volume (ball x r) → ∞` as `r → 0⁺`. -/
private lemma tendsto_ball_div_sqrt_volume (x : ℝ) :
    Tendsto (fun r : ℝ ↦ ((volume (ball x r)) ^ (1 / 2 : ℝ)) / volume (ball x r))
      (𝓝[>] 0) (𝓝 ∞) := by
  have heq : ∀ r ∈ Ioi (0 : ℝ),
      ((volume (ball x r)) ^ (1 / 2 : ℝ)) / volume (ball x r) =
        ENNReal.ofReal (1 / Real.sqrt (2 * r)) := by
    intro r hr
    have hr2 : 0 < 2 * r := mul_pos zero_lt_two hr
    rw [Real.volume_ball, ENNReal.ofReal_rpow_of_pos hr2, ← ENNReal.ofReal_div_of_pos hr2]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div_self']
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ (heq r hr).symm) ?_
  refine ENNReal.tendsto_ofReal_atTop.comp ?_
  have h2r : Tendsto (fun r : ℝ ↦ Real.sqrt (2 * r)) (𝓝[>] 0) (𝓝[>] 0) := by
    have hc : Continuous fun r : ℝ ↦ Real.sqrt (2 * r) := by fun_prop
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun r hr ↦ Real.sqrt_pos.mpr (mul_pos zero_lt_two hr)
  simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h2r

/-- At every `x : ℝ`, `upperBallDeriv (fun U ↦ (volume U) ^ (1 / 2 : ℝ)) volume x = ∞`. -/
theorem upperBallDeriv_sqrt_volume_eq_top (x : ℝ) :
    upperBallDeriv (fun U : Set ℝ ↦ (volume U) ^ (1 / 2 : ℝ)) volume x = ∞ :=
  (tendsto_ball_div_sqrt_volume x).limsup_eq

/-- At every `x : ℝ`, `lowerBallDeriv (fun U ↦ (volume U) ^ (1 / 2 : ℝ)) volume x = ∞`. -/
theorem lowerBallDeriv_sqrt_volume_eq_top (x : ℝ) :
    lowerBallDeriv (fun U : Set ℝ ↦ (volume U) ^ (1 / 2 : ℝ)) volume x = ∞ :=
  (tendsto_ball_div_sqrt_volume x).liminf_eq

end Witnesses

end MeasureTheory
