module

public import PaperLib.Probability.MarkovChain.Imprecise.Basic

/-!
# Imprecise Markov Chains: Lower and Upper Hitting Times and Simultaneous Attainment

This module defines the lower and upper expected hitting times of discrete-time imprecise Markov
chains on finite state spaces and proves the Krak–T'Joens–De Bock simultaneous attainment theorem:

1. **Lower and upper expected hitting times**: credal infimum and supremum hitting times
   `lowerMeanHittingTime` and `upperMeanHittingTime` in `ℝ≥0∞`, and their real counterparts
   `realLowerMeanHittingTime` and `realUpperMeanHittingTime` together with `toReal` bridge
   identities under uniform accessibility.
2. **Krak–T'Joens–De Bock simultaneous attainment theorem**: on any nonempty compact credal set
   `𝒯` of row-stochastic matrices with separately specified rows, there exist single matrices
   `T_min, T_max ∈ 𝒯` simultaneously attaining `lowerMeanHittingTime 𝒯 _ A x` and
   `upperMeanHittingTime 𝒯 _ A x` across all starting states `x : X`, proved unconditionally in
   `ℝ≥0∞` without uniform accessibility or convexity, together with real attainment corollaries
   under `IsUniformlyAccessible 𝒯 A`.

## Main declarations

* `PaperLib.ProbabilityTheory.lowerMeanHittingTime`,
  `PaperLib.ProbabilityTheory.upperMeanHittingTime`,
  `PaperLib.ProbabilityTheory.realLowerMeanHittingTime`,
  `PaperLib.ProbabilityTheory.realUpperMeanHittingTime`.
* `PaperLib.ProbabilityTheory.exists_subtype_matrixMeanHittingTime_eq_lowerMeanHittingTime`,
  `PaperLib.ProbabilityTheory.exists_subtype_matrixMeanHittingTime_eq_upperMeanHittingTime`,
  `PaperLib.ProbabilityTheory.exists_mem_matrixMeanHittingTime_eq_lowerMeanHittingTime`,
  `PaperLib.ProbabilityTheory.exists_mem_matrixMeanHittingTime_eq_upperMeanHittingTime`,
  `PaperLib.ProbabilityTheory.exists_mem_realMatrixMeanHittingTime_eq_realLowerMeanHittingTime`,
  `PaperLib.ProbabilityTheory.exists_mem_realMatrixMeanHittingTime_eq_realUpperMeanHittingTime`.
-/

public section

open MeasureTheory Matrix Finset Set Filter ProbabilityTheory
open scoped ENNReal NNReal Matrix Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Lower and Upper Expected Hitting Times -/

section LowerUpperHittingDefs

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The **lower expected hitting time** $\underline{h}_A^{\mathcal{T}}(x) = \inf_{T \in
\mathcal{T}} \mathbb{E}_x^T[\tau_A] \in [0, \infty]$ across a credal set $\mathcal{T}$ of
row-stochastic matrices. -/
noncomputable def lowerMeanHittingTime (𝒯 : Set (Matrix X X ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) : ℝ≥0∞ :=
  ⨅ T : 𝒯, matrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x

/-- The **upper expected hitting time** $\overline{h}_A^{\mathcal{T}}(x) = \sup_{T \in
\mathcal{T}} \mathbb{E}_x^T[\tau_A] \in [0, \infty]$ across a credal set $\mathcal{T}$ of
row-stochastic matrices. -/
noncomputable def upperMeanHittingTime (𝒯 : Set (Matrix X X ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) : ℝ≥0∞ :=
  ⨆ T : 𝒯, matrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x

/-- The real-valued **lower expected hitting time** $\inf_{T \in \mathcal{T}}
\mathrm{toReal}(\mathbb{E}_x^T[\tau_A])$. -/
noncomputable def realLowerMeanHittingTime (𝒯 : Set (Matrix X X ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) : ℝ :=
  sInf (Set.range fun T : 𝒯 ↦ realMatrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x)

/-- The real-valued **upper expected hitting time** $\sup_{T \in \mathcal{T}}
\mathrm{toReal}(\mathbb{E}_x^T[\tau_A])$. -/
noncomputable def realUpperMeanHittingTime (𝒯 : Set (Matrix X X ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) : ℝ :=
  sSup (Set.range fun T : 𝒯 ↦ realMatrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x)

lemma lowerMeanHittingTime_def (𝒯 : Set (Matrix X X ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    lowerMeanHittingTime 𝒯 h𝒯 A x = ⨅ T : 𝒯, matrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x := by rfl

lemma upperMeanHittingTime_def (𝒯 : Set (Matrix X X ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    upperMeanHittingTime 𝒯 h𝒯 A x = ⨆ T : 𝒯, matrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x := by rfl

lemma realLowerMeanHittingTime_def (𝒯 : Set (Matrix X X ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    realLowerMeanHittingTime 𝒯 h𝒯 A x =
      sInf (Set.range fun T : 𝒯 ↦ realMatrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x) := by rfl

lemma realUpperMeanHittingTime_def (𝒯 : Set (Matrix X X ℝ))
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    realUpperMeanHittingTime 𝒯 h𝒯 A x =
      sSup (Set.range fun T : 𝒯 ↦ realMatrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x) := by rfl

lemma lowerMeanHittingTime_le_of_mem {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {T : Matrix X X ℝ} (hT : T ∈ 𝒯)
    (hT_st : IsStochasticMatrix T) (A : Set X) (x : X) :
    lowerMeanHittingTime 𝒯 h𝒯 A x ≤ matrixMeanHittingTime T hT_st A x := by
  rw [lowerMeanHittingTime_def]
  exact iInf_le_of_le ⟨T, hT⟩ le_rfl

lemma le_upperMeanHittingTime_of_mem {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {T : Matrix X X ℝ} (hT : T ∈ 𝒯)
    (hT_st : IsStochasticMatrix T) (A : Set X) (x : X) :
    matrixMeanHittingTime T hT_st A x ≤ upperMeanHittingTime 𝒯 h𝒯 A x := by
  rw [upperMeanHittingTime_def]
  exact le_iSup_of_le ⟨T, hT⟩ le_rfl

lemma realLowerMeanHittingTime_nonneg {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    0 ≤ realLowerMeanHittingTime 𝒯 h𝒯 A x := by
  have : Nonempty 𝒯 := hne.to_subtype
  rw [realLowerMeanHittingTime_def]
  exact Real.sInf_nonneg fun _ ⟨T, h⟩ ↦ h ▸ realMatrixMeanHittingTime_nonneg T.1 (h𝒯 T.1 T.2) A x

lemma realLowerMeanHittingTime_le_of_mem {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {T : Matrix X X ℝ} (hT : T ∈ 𝒯)
    (hT_st : IsStochasticMatrix T) (A : Set X) (x : X) :
    realLowerMeanHittingTime 𝒯 h𝒯 A x ≤ realMatrixMeanHittingTime T hT_st A x := by
  rw [realLowerMeanHittingTime_def]
  refine csInf_le ⟨0, ?_⟩ ⟨⟨T, hT⟩, rfl⟩
  rintro _ ⟨S, rfl⟩
  exact realMatrixMeanHittingTime_nonneg S.1 (h𝒯 S.1 S.2) A x

lemma le_realUpperMeanHittingTime_of_mem {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} {x : X}
    (hbdd : BddAbove (Set.range fun S : 𝒯 ↦ realMatrixMeanHittingTime S.1 (h𝒯 S.1 S.2) A x))
    {T : Matrix X X ℝ} (hT : T ∈ 𝒯) (hT_st : IsStochasticMatrix T) :
    realMatrixMeanHittingTime T hT_st A x ≤ realUpperMeanHittingTime 𝒯 h𝒯 A x := by
  rw [realUpperMeanHittingTime_def]
  exact le_csSup hbdd ⟨⟨T, hT⟩, rfl⟩

@[simp, grind =]
lemma lowerMeanHittingTime_eq_zero_of_mem {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} {x : X} (hx : x ∈ A) :
    lowerMeanHittingTime 𝒯 h𝒯 A x = 0 := by
  obtain ⟨T, hT⟩ := hne
  exact le_antisymm
    ((lowerMeanHittingTime_le_of_mem h𝒯 hT (h𝒯 T hT) A x).trans_eq
      (matrixMeanHittingTime_eq_zero_of_mem T (h𝒯 T hT) hx))
    bot_le

@[simp, grind =]
lemma upperMeanHittingTime_eq_zero_of_mem {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} {x : X} (hx : x ∈ A) :
    upperMeanHittingTime 𝒯 h𝒯 A x = 0 := by
  rw [upperMeanHittingTime_def]
  exact le_antisymm
    (iSup_le fun (T : 𝒯) ↦ (matrixMeanHittingTime_eq_zero_of_mem T.1 (h𝒯 T.1 T.2) hx).le)
    bot_le

@[simp, grind =]
lemma realLowerMeanHittingTime_eq_zero_of_mem {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} {x : X} (hx : x ∈ A) :
    realLowerMeanHittingTime 𝒯 h𝒯 A x = 0 := by
  obtain ⟨T, hT⟩ := hne
  exact le_antisymm
    ((realLowerMeanHittingTime_le_of_mem h𝒯 hT (h𝒯 T hT) A x).trans_eq
      (realMatrixMeanHittingTime_eq_zero_of_mem T (h𝒯 T hT) hx))
    (realLowerMeanHittingTime_nonneg ⟨T, hT⟩ h𝒯 A x)

@[simp, grind =]
lemma realUpperMeanHittingTime_eq_zero_of_mem {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} {x : X} (hx : x ∈ A) :
    realUpperMeanHittingTime 𝒯 h𝒯 A x = 0 := by
  have : Nonempty 𝒯 := hne.to_subtype
  rw [realUpperMeanHittingTime_def]
  have hrange : Set.range (fun T : 𝒯 ↦ realMatrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x) = {0} := by
    ext v
    simp [realMatrixMeanHittingTime_eq_zero_of_mem _ _ hx]
  rw [hrange, csSup_singleton]

/-- Bridge between `(lowerMeanHittingTime 𝒯 h𝒯 A x).toReal` and `realLowerMeanHittingTime 𝒯 h𝒯 A x`
whenever every $T \in \mathcal{T}$ has finite hitting time at $x$. -/
theorem lowerMeanHittingTime_toReal_eq_realLowerMeanHittingTime_of_ne_top {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} {x : X}
    (hfin : ∀ T : 𝒯, matrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x ≠ ⊤) :
    (lowerMeanHittingTime 𝒯 h𝒯 A x).toReal = realLowerMeanHittingTime 𝒯 h𝒯 A x := by
  rw [lowerMeanHittingTime_def, ENNReal.toReal_iInf hfin, realLowerMeanHittingTime_def, sInf_range]
  simp_rw [realMatrixMeanHittingTime_def]

/-- Bridge between `(upperMeanHittingTime 𝒯 h𝒯 A x).toReal` and `realUpperMeanHittingTime 𝒯 h𝒯 A x`
whenever every $T \in \mathcal{T}$ has finite hitting time at $x$. -/
theorem upperMeanHittingTime_toReal_eq_realUpperMeanHittingTime_of_ne_top {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} {x : X}
    (hfin : ∀ T : 𝒯, matrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x ≠ ⊤) :
    (upperMeanHittingTime 𝒯 h𝒯 A x).toReal = realUpperMeanHittingTime 𝒯 h𝒯 A x := by
  rw [upperMeanHittingTime_def, ENNReal.toReal_iSup hfin, realUpperMeanHittingTime_def, sSup_range]
  simp_rw [realMatrixMeanHittingTime_def]

/-- Under `IsUniformlyAccessible 𝒯 A`, `(lowerMeanHittingTime 𝒯 h𝒯 A x).toReal` equals
`realLowerMeanHittingTime 𝒯 h𝒯 A x`. -/
theorem lowerMeanHittingTime_toReal_eq_realLowerMeanHittingTime [DecidableEq X]
    {𝒯 : Set (Matrix X X ℝ)} (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X}
    (hacc : IsUniformlyAccessible 𝒯 A) (x : X) :
    (lowerMeanHittingTime 𝒯 h𝒯 A x).toReal = realLowerMeanHittingTime 𝒯 h𝒯 A x :=
  lowerMeanHittingTime_toReal_eq_realLowerMeanHittingTime_of_ne_top h𝒯
    fun T ↦ (isUniformlyAccessible_iff.mp hacc T.1 T.2).matrixMeanHittingTime_ne_top
      (h𝒯 T.1 T.2) x

/-- Under `IsUniformlyAccessible 𝒯 A`, `(upperMeanHittingTime 𝒯 h𝒯 A x).toReal` equals
`realUpperMeanHittingTime 𝒯 h𝒯 A x`. -/
theorem upperMeanHittingTime_toReal_eq_realUpperMeanHittingTime [DecidableEq X]
    {𝒯 : Set (Matrix X X ℝ)} (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X}
    (hacc : IsUniformlyAccessible 𝒯 A) (x : X) :
    (upperMeanHittingTime 𝒯 h𝒯 A x).toReal = realUpperMeanHittingTime 𝒯 h𝒯 A x :=
  upperMeanHittingTime_toReal_eq_realUpperMeanHittingTime_of_ne_top h𝒯
    fun T ↦ (isUniformlyAccessible_iff.mp hacc T.1 T.2).matrixMeanHittingTime_ne_top
      (h𝒯 T.1 T.2) x

lemma bddAbove_range_realMatrixMeanHittingTime_of_ne_top {𝒯 : Set (Matrix X X ℝ)}
    (hcomp : IsCompact 𝒯) (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X}
    (hfin : ∀ (T : Matrix X X ℝ) (hT : T ∈ 𝒯) (x : X),
      matrixMeanHittingTime T (h𝒯 T hT) A x ≠ ⊤) (x : X) :
    BddAbove (Set.range fun T : 𝒯 ↦ realMatrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x) := by
  have : CompactSpace 𝒯 := isCompact_iff_compactSpace.mp hcomp
  have hcont : Continuous (fun T : 𝒯 ↦ realMatrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x) :=
    (continuous_apply x).comp (continuous_realMatrixMeanHittingTime_of_ne_top h𝒯 hfin)
  simpa only [← Set.image_univ] using (isCompact_univ.image hcont).bddAbove

end LowerUpperHittingDefs

/-! ### 2. Krak–T'Joens–De Bock Simultaneous Attainment Theorem -/

section SimultaneousAttainment

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma realMatrixMeanHittingTime_eq_one_add_sum_on {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) {A S : Set X}
    (hfin : ∀ x ∈ S, matrixMeanHittingTime T hT A x ≠ ⊤)
    (hclosed : ∀ x ∈ S, x ∉ A → ∀ y, 0 < T x y → y ∈ S)
    {z : X} (hzS : z ∈ S) (hzA : z ∉ A) :
    realMatrixMeanHittingTime T hT A z =
      1 + ∑ y, T z y * realMatrixMeanHittingTime T hT A y := by
  have hterm : ∀ y : X, ENNReal.ofReal (T z y) * matrixMeanHittingTime T hT A y ≠ ⊤ := fun y ↦ by
    by_cases hy : y ∈ S
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y hy)
    · have hzero : T z y = 0 := by
        by_contra hne
        exact hy (hclosed z hzS hzA y (lt_of_le_of_ne (hT.nonneg z y) (Ne.symm hne)))
      simp [hzero]
  rw [realMatrixMeanHittingTime_def, matrixMeanHittingTime_eq_one_add_sum T hT hzA,
    ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.sum_ne_top.mpr fun y _ ↦ hterm y),
    ENNReal.toReal_one, ENNReal.toReal_sum fun y _ ↦ hterm y]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hT.nonneg z y), realMatrixMeanHittingTime_def]

private lemma stitchRows_preserves_ne_top_lower {T₁ T₂ : Matrix X X ℝ}
    (hT₁ : IsStochasticMatrix T₁) (hT₂ : IsStochasticMatrix T₂) (A : Set X) :
    let F₁ : Set X := {x : X | matrixMeanHittingTime T₁ hT₁ A x ≠ ⊤}
    let T_hat : Matrix X X ℝ := stitchRows (fun x ↦ x ∈ F₁ \ A) T₁ T₂
    have hT_hat : IsStochasticMatrix T_hat := isStochasticMatrix_stitchRows _ hT₁ hT₂
    (∀ x ∈ F₁, matrixMeanHittingTime T_hat hT_hat A x = matrixMeanHittingTime T₁ hT₁ A x) ∧
      ∀ x : X, matrixMeanHittingTime T₂ hT₂ A x ≠ ⊤ →
        matrixMeanHittingTime T_hat hT_hat A x ≠ ⊤ := by
  classical
  intro F₁ T_hat hT_hat
  have hF₁_closed_T₁ : ∀ x ∈ F₁, x ∉ A → ∀ y, 0 < T₁ x y → y ∈ F₁ :=
    fun _ hx hxA y hy ↦ (matrixMeanHittingTime_ne_top_iff_of_notMem hT₁ hxA).mp hx y hy
  have hF₁_closed_hat : ∀ x ∈ F₁, x ∉ A → ∀ y, 0 < T_hat x y → y ∈ F₁ := by
    intro x hx hxA y hy
    have hxy : T_hat x y = T₁ x y := stitchRows_apply_of T₁ T₂ ⟨hx, hxA⟩ y
    rw [hxy] at hy
    exact hF₁_closed_T₁ x hx hxA y hy
  let g₁ : X → ℝ≥0∞ := fun x ↦ if x ∈ F₁ then matrixMeanHittingTime T₁ hT₁ A x else ⊤
  have hle_g₁ : ∀ x, matrixMeanHittingTime T_hat hT_hat A x ≤ g₁ x := by
    refine matrixMeanHittingTime_le_of_superharmonic T_hat hT_hat fun x hxA ↦ ?_
    by_cases hxF : x ∈ F₁
    · have hrow : T_hat x = T₁ x := stitchRows_row_of T₁ T₂ ⟨hxF, hxA⟩
      have hsum : ∑ y, ENNReal.ofReal (T_hat x y) * g₁ y =
          ∑ y, ENNReal.ofReal (T₁ x y) * matrixMeanHittingTime T₁ hT₁ A y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hrow]
        by_cases hy : y ∈ F₁
        · simp [g₁, hy]
        · have hzero : T₁ x y = 0 := by
            by_contra hne
            exact hy (hF₁_closed_T₁ x hxF hxA y (lt_of_le_of_ne (hT₁.nonneg x y) (Ne.symm hne)))
          simp [hzero]
      rw [hsum, ← matrixMeanHittingTime_eq_one_add_sum T₁ hT₁ hxA]
      simp [g₁, hxF]
    · simp [g₁, hxF]
  have hfin_hat_on_F₁ : ∀ x ∈ F₁, matrixMeanHittingTime T_hat hT_hat A x ≠ ⊤ :=
    fun x hx ↦ ne_top_of_le_ne_top hx (by simpa [g₁, hx] using hle_g₁ x)
  have hT₁_on_F₁ : ∀ x ∈ F₁, matrixMeanHittingTime T_hat hT_hat A x =
      matrixMeanHittingTime T₁ hT₁ A x := by
    intro x hxF
    refine le_antisymm (by simpa [g₁, hxF] using hle_g₁ x) ?_
    have hd : (realMatrixMeanHittingTime T₁ hT₁ A -
        realMatrixMeanHittingTime T_hat hT_hat A) x ≤ 0 := by
      refine le_zero_on_of_subharmonic hT₁ (fun z hz ↦ hz) hF₁_closed_T₁ ?_ ?_ hxF
      · intro z _ hzA
        simp [realMatrixMeanHittingTime_eq_zero_of_mem _ _ hzA]
      · intro z hz hzA
        have h1 := realMatrixMeanHittingTime_eq_one_add_sum_on hT₁ (fun u hu ↦ hu)
          hF₁_closed_T₁ hz hzA
        have h2 := realMatrixMeanHittingTime_eq_one_add_sum_on hT_hat hfin_hat_on_F₁
          hF₁_closed_hat hz hzA
        have hrow : T_hat z = T₁ z := stitchRows_row_of T₁ T₂ ⟨hz, hzA⟩
        have hsum_eq : ∑ y, T₁ z y * realMatrixMeanHittingTime T_hat hT_hat A y =
            ∑ y, T_hat z y * realMatrixMeanHittingTime T_hat hT_hat A y := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hrow]
        simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hsum_eq]
        linarith
    have hreal_le : realMatrixMeanHittingTime T₁ hT₁ A x ≤
        realMatrixMeanHittingTime T_hat hT_hat A x := by
      linarith [Pi.sub_apply (realMatrixMeanHittingTime T₁ hT₁ A)
        (realMatrixMeanHittingTime T_hat hT_hat A) x]
    rw [← ofReal_realMatrixMeanHittingTime hT₁ hxF,
      ← ofReal_realMatrixMeanHittingTime hT_hat (hfin_hat_on_F₁ x hxF)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  refine ⟨hT₁_on_F₁, fun x hx₂ ↦ ?_⟩
  let M : ℝ≥0∞ := ⨆ z ∈ F₁, matrixMeanHittingTime T_hat hT_hat A z
  have hM_ne : M ≠ ⊤ := by
    have hM_le : M ≤ ∑ z ∈ Finset.univ.filter (· ∈ F₁), matrixMeanHittingTime T_hat hT_hat A z :=
      iSup₂_le fun z hz ↦
        Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
    refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun z hz ↦ ?_) hM_le
    exact hfin_hat_on_F₁ z (Finset.mem_filter.mp hz).2
  have hT₂_reach : matrixMeanHittingTime T_hat hT_hat (A ∪ F₁) x ≤
      matrixMeanHittingTime T₂ hT₂ A x := by
    refine matrixMeanHittingTime_le_of_superharmonic T_hat hT_hat (fun z hzAF ↦ ?_) x
    have hzF : z ∉ F₁ := fun h ↦ hzAF (Or.inr h)
    have hrow : T_hat z = T₂ z := stitchRows_row_of_not T₁ T₂ (fun h ↦ hzF h.1)
    simp_rw [hrow]
    exact (matrixMeanHittingTime_eq_one_add_sum T₂ hT₂ (fun h ↦ hzAF (Or.inl h))).symm.le
  let g : X → ℝ≥0∞ := fun z ↦
    if z ∈ A then 0 else if z ∈ F₁ then matrixMeanHittingTime T_hat hT_hat A z else
      matrixMeanHittingTime T_hat hT_hat (A ∪ F₁) z + M
  have hle_g : ∀ z, matrixMeanHittingTime T_hat hT_hat A z ≤ g z := by
    refine matrixMeanHittingTime_le_of_superharmonic T_hat hT_hat fun z hzA ↦ ?_
    by_cases hzF : z ∈ F₁
    · have hsum : ∑ y, ENNReal.ofReal (T_hat z y) * g y =
          ∑ y, ENNReal.ofReal (T_hat z y) * matrixMeanHittingTime T_hat hT_hat A y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hyF : y ∈ F₁
        · by_cases hyA : y ∈ A
          · simp [g, hyA]
          · simp [g, hyA, hyF]
        · have hzero : T_hat z y = 0 := by
            by_contra hne
            exact hyF (hF₁_closed_hat z hzF hzA y
              (lt_of_le_of_ne (hT_hat.nonneg z y) (Ne.symm hne)))
          simp [hzero]
      rw [hsum, ← matrixMeanHittingTime_eq_one_add_sum T_hat hT_hat hzA]
      simp [g, hzA, hzF]
    · have hzAF : z ∉ A ∪ F₁ := fun h ↦ h.elim hzA hzF
      have hterm_le : ∀ y, ENNReal.ofReal (T_hat z y) * g y ≤
          ENNReal.ofReal (T_hat z y) * matrixMeanHittingTime T_hat hT_hat (A ∪ F₁) y +
            ENNReal.ofReal (T_hat z y) * M := fun y ↦ by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        by_cases hyA : y ∈ A
        · simp [g, hyA]
        · by_cases hyF : y ∈ F₁
          · simp only [g, hyA, ↓reduceIte, hyF]
            exact le_add_of_le_right
              (le_iSup₂ (f := fun w _ ↦ matrixMeanHittingTime T_hat hT_hat A w) y hyF)
          · simp [g, hyA, hyF]
      have hsum_M : ∑ y, ENNReal.ofReal (T_hat z y) * M = M := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hT_hat.nonneg z y),
          hT_hat.row_sum z, ENNReal.ofReal_one, one_mul]
      calc 1 + ∑ y, ENNReal.ofReal (T_hat z y) * g y
          ≤ 1 + ∑ y, (ENNReal.ofReal (T_hat z y) * matrixMeanHittingTime T_hat hT_hat (A ∪ F₁) y +
              ENNReal.ofReal (T_hat z y) * M) :=
            add_le_add_right (Finset.sum_le_sum fun y _ ↦ hterm_le y) 1
        _ = (1 + ∑ y, ENNReal.ofReal (T_hat z y) * matrixMeanHittingTime T_hat hT_hat (A ∪ F₁) y) +
              ∑ y, ENNReal.ofReal (T_hat z y) * M := by
            rw [Finset.sum_add_distrib, add_assoc]
        _ = matrixMeanHittingTime T_hat hT_hat (A ∪ F₁) z + M := by
            rw [← matrixMeanHittingTime_eq_one_add_sum T_hat hT_hat hzAF, hsum_M]
        _ = g z := by simp [g, hzA, hzF]
  have hfin_AF : matrixMeanHittingTime T_hat hT_hat (A ∪ F₁) x ≠ ⊤ :=
    ne_top_of_le_ne_top hx₂ hT₂_reach
  have hg_ne_top : g x ≠ ⊤ := by
    by_cases hxA : x ∈ A
    · simp [g, hxA]
    · by_cases hxF : x ∈ F₁
      · simpa [g, hxA, hxF] using hfin_hat_on_F₁ x hxF
      · simpa [g, hxA, hxF] using ENNReal.add_ne_top.mpr ⟨hfin_AF, hM_ne⟩
  exact ne_top_of_le_ne_top hg_ne_top (hle_g x)

private lemma exists_mem_ne_top_on_lower_domain {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (hssr : HasSeparatelySpecifiedRows 𝒯) (A : Set X) :
    ∃ T ∈ 𝒯, ∃ hT : IsStochasticMatrix T,
      ∀ x : X, lowerMeanHittingTime 𝒯 h𝒯 A x ≠ ⊤ →
        matrixMeanHittingTime T hT A x ≠ ⊤ := by
  classical
  let F : Finset X := Finset.univ.filter fun x ↦ lowerMeanHittingTime 𝒯 h𝒯 A x ≠ ⊤
  have hFinset : ∀ S : Finset X, S ⊆ F →
      ∃ T ∈ 𝒯, ∃ hT : IsStochasticMatrix T,
        ∀ x ∈ S, matrixMeanHittingTime T hT A x ≠ ⊤ := by
    intro S hSF
    induction S using Finset.induction with
    | empty =>
      obtain ⟨T₀, hT₀⟩ := hne
      exact ⟨T₀, hT₀, h𝒯 T₀ hT₀, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
    | insert a S haS ih =>
      obtain ⟨T₁, hT₁, hT₁_st, hS_fin⟩ := ih (fun z hz ↦ hSF (Finset.mem_insert_of_mem hz))
      have ha_fin : lowerMeanHittingTime 𝒯 h𝒯 A a ≠ ⊤ :=
        (Finset.mem_filter.mp (hSF (Finset.mem_insert_self a S))).2
      have hex : ∃ T₂ ∈ 𝒯, ∃ hT₂ : IsStochasticMatrix T₂,
          matrixMeanHittingTime T₂ hT₂ A a ≠ ⊤ := by
        by_contra hno
        push Not at hno
        have htop : lowerMeanHittingTime 𝒯 h𝒯 A a = ⊤ := by
          rw [lowerMeanHittingTime_def, iInf_eq_top]
          intro T
          exact hno T.1 T.2 (h𝒯 T.1 T.2)
        exact ha_fin htop
      obtain ⟨T₂, hT₂, hT₂_st, ha_T₂⟩ := hex
      let F₁ : Set X := {x : X | matrixMeanHittingTime T₁ hT₁_st A x ≠ ⊤}
      let That : Matrix X X ℝ := stitchRows (fun x ↦ x ∈ F₁ \ A) T₁ T₂
      have hThat_mem : That ∈ 𝒯 := hssr.stitchRows_mem _ hT₁ hT₂
      have hpres := stitchRows_preserves_ne_top_lower hT₁_st hT₂_st A
      refine ⟨That, hThat_mem, isStochasticMatrix_stitchRows _ hT₁_st hT₂_st, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with hxa | hxS
      · subst hxa
        exact hpres.2 x ha_T₂
      · have hxF₁ : x ∈ F₁ := hS_fin x hxS
        rw [hpres.1 x hxF₁]
        exact hxF₁
  obtain ⟨T, hT, hT_st, hT_fin⟩ := hFinset F (Subset.refl F)
  exact ⟨T, hT, hT_st, fun x hx ↦ hT_fin x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)⟩

private noncomputable def truncatedMatrixHitting (T : Matrix X X ℝ) (A : Set X) :
    ℕ → X → ℝ≥0∞
  | 0, _ => 0
  | n + 1, x =>
      by classical exact
        if x ∈ A then 0 else 1 + ∑ y, ENNReal.ofReal (T x y) * truncatedMatrixHitting T A n y

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma truncatedMatrixHitting_mono_nat (T : Matrix X X ℝ) (A : Set X) :
    ∀ n x, truncatedMatrixHitting T A n x ≤ truncatedMatrixHitting T A (n + 1) x
  | 0, _ => bot_le
  | n + 1, x => by
    by_cases hx : x ∈ A
    · simp [truncatedMatrixHitting, hx]
    · simp only [truncatedMatrixHitting, hx, ↓reduceIte]
      exact add_le_add_right (Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (truncatedMatrixHitting_mono_nat T A n y) bot_le) 1

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma truncatedMatrixHitting_ne_top (T : Matrix X X ℝ) (A : Set X) (n : ℕ) (x : X) :
    truncatedMatrixHitting T A n x ≠ ⊤ := by
  induction n generalizing x with
  | zero => simp [truncatedMatrixHitting]
  | succ n ih =>
    by_cases hx : x ∈ A
    · simp [truncatedMatrixHitting, hx]
    · simp only [truncatedMatrixHitting, hx, ↓reduceIte, ne_eq, ENNReal.add_eq_top,
        ENNReal.one_ne_top, false_or, ENNReal.sum_eq_top, Finset.mem_univ, true_and,
        ENNReal.mul_eq_top, ENNReal.ofReal_ne_top, not_exists]
      intro y h
      rcases h with ⟨_, hy⟩ | ⟨h, _⟩
      · exact ih y hy
      · exact False.elim h

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma continuous_truncatedMatrixHitting (A : Set X) (n : ℕ) (x : X) :
    Continuous (fun T : Matrix X X ℝ ↦ truncatedMatrixHitting T A n x) := by
  induction n generalizing x with
  | zero => simp only [truncatedMatrixHitting]; exact continuous_const
  | succ n ih =>
    by_cases hx : x ∈ A
    · simp only [truncatedMatrixHitting, hx, ↓reduceIte]; exact continuous_const
    · simp only [truncatedMatrixHitting, hx, ↓reduceIte]
      refine Continuous.add continuous_const
        (continuous_finsetSum (s := Finset.univ) (f := fun y (T : Matrix X X ℝ) ↦
          ENNReal.ofReal (T x y) * truncatedMatrixHitting T A n y) fun y _ ↦ ?_)
      have hcoord : Continuous (fun T : Matrix X X ℝ ↦ ENNReal.ofReal (T x y)) :=
        ENNReal.continuous_ofReal.comp ((continuous_apply y).comp (continuous_apply x))
      exact hcoord.ennreal_mul (ih y) (fun _ ↦ Or.inr (truncatedMatrixHitting_ne_top _ A n y))
        (fun _ ↦ Or.inr ENNReal.ofReal_ne_top)

private lemma iSup_truncatedMatrixHitting_eq {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) :
    (⨆ n : ℕ, truncatedMatrixHitting T A n x) = matrixMeanHittingTime T hT A x := by
  classical
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    induction n generalizing x with
    | zero => exact bot_le
    | succ n ih =>
      by_cases hx : x ∈ A
      · simp [truncatedMatrixHitting, hx]
      · simp only [truncatedMatrixHitting, hx, ↓reduceIte]
        rw [matrixMeanHittingTime_eq_one_add_sum T hT hx]
        exact add_le_add_right (Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (ih y) bot_le) 1
  · let g : X → ℝ≥0∞ := fun z ↦ ⨆ n : ℕ, truncatedMatrixHitting T A n z
    refine matrixMeanHittingTime_le_of_superharmonic T hT (g := g) (fun z hzA ↦ ?_) x
    have hstep : ∀ y, ENNReal.ofReal (T z y) * g y =
        ⨆ n : ℕ, ENNReal.ofReal (T z y) * truncatedMatrixHitting T A n y := fun y ↦ by
      rw [ENNReal.mul_iSup]
    have hmono : ∀ y, Monotone (fun n : ℕ ↦
        ENNReal.ofReal (T z y) * truncatedMatrixHitting T A n y) := fun y ↦
      monotone_nat_of_le_succ fun n ↦
        mul_le_mul_of_nonneg_left (truncatedMatrixHitting_mono_nat T A n y) bot_le
    have hsum_iSup : (∑ y, ⨆ n : ℕ, ENNReal.ofReal (T z y) * truncatedMatrixHitting T A n y) =
        ⨆ n : ℕ, ∑ y, ENNReal.ofReal (T z y) * truncatedMatrixHitting T A n y := by
      apply le_antisymm
      · have hfin_sup : ∀ (s : Finset X),
            (∑ y ∈ s, ⨆ n : ℕ, ENNReal.ofReal (T z y) * truncatedMatrixHitting T A n y) ≤
              ⨆ n : ℕ, ∑ y ∈ s, ENNReal.ofReal (T z y) * truncatedMatrixHitting T A n y := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | insert a s has ih =>
            rw [Finset.sum_insert has]
            refine (add_le_add_right ih _).trans ?_
            rw [ENNReal.iSup_add]
            refine iSup_le fun n₁ ↦ ?_
            rw [ENNReal.add_iSup]
            refine iSup_le fun n₂ ↦ ?_
            refine le_iSup_of_le (max n₁ n₂) ?_
            rw [Finset.sum_insert has]
            exact add_le_add (hmono a (le_max_left n₁ n₂))
              (Finset.sum_le_sum fun b _ ↦ hmono b (le_max_right n₁ n₂))
        exact hfin_sup Finset.univ
      · exact iSup_le fun n ↦ Finset.sum_le_sum fun y _ ↦ le_iSup
          (fun k ↦ ENNReal.ofReal (T z y) * truncatedMatrixHitting T A k y) n
    simp_rw [hstep]
    rw [hsum_iSup, ENNReal.add_iSup]
    refine iSup_le fun n ↦ le_iSup_of_le (n + 1) ?_
    simp [truncatedMatrixHitting, hzA]

private lemma lowerSemicontinuous_matrixMeanHittingTime {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) (x : X) :
    LowerSemicontinuous (fun T : 𝒯 ↦ matrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x) := by
  have heq : (fun T : 𝒯 ↦ matrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x) =
      fun T : 𝒯 ↦ ⨆ n : ℕ, truncatedMatrixHitting T.1 A n x :=
    funext fun T ↦ (iSup_truncatedMatrixHitting_eq (h𝒯 T.1 T.2) A x).symm
  rw [heq]
  exact lowerSemicontinuous_iSup fun n ↦
    ((continuous_truncatedMatrixHitting A n x).comp continuous_subtype_val).lowerSemicontinuous

/-- **Krak–T'Joens–De Bock simultaneous attainment for `lowerMeanHittingTime` (subtype form)**:
for every nonempty compact credal set $\mathcal{T}$ of row-stochastic matrices with separately
specified rows and any target set $A \subseteq X$ (with no uniform accessibility or convexity
assumption), there exists a single $T_* \in \mathcal{T}$ simultaneously attaining
$\mathbb{E}_x^{T_*}[\tau_A] = \underline{h}_A^{\mathcal{T}}(x)$ for every $x \in X$. -/
theorem exists_subtype_matrixMeanHittingTime_eq_lowerMeanHittingTime {𝒯 : Set (Matrix X X ℝ)}
    (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯) (hssr : HasSeparatelySpecifiedRows 𝒯)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) :
    ∃ T : 𝒯, ∀ x : X, matrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x =
      lowerMeanHittingTime 𝒯 h𝒯 A x := by
  classical
  let F : Set X := {x : X | lowerMeanHittingTime 𝒯 h𝒯 A x ≠ ⊤}
  let Fset : Finset X := Finset.univ.filter (· ∈ F)
  let obj : 𝒯 → ℝ≥0∞ := fun T ↦ ∑ x ∈ Fset, matrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x
  have hlsc : LowerSemicontinuous obj :=
    lowerSemicontinuous_sum fun x _ ↦ lowerSemicontinuous_matrixMeanHittingTime h𝒯 A x
  have : CompactSpace 𝒯 := isCompact_iff_compactSpace.mp hcomp
  have : Nonempty 𝒯 := hne.to_subtype
  obtain ⟨Tstar, _, hTstar_min⟩ :=
    (hlsc.lowerSemicontinuousOn (s := Set.univ)).exists_isMinOn Set.univ_nonempty isCompact_univ
  obtain ⟨Tfin, hTfin_mem, hTfin_st, hTfin_ne⟩ :=
    exists_mem_ne_top_on_lower_domain hne h𝒯 hssr A
  have hobj_Tstar_lt : obj Tstar < ⊤ := by
    refine (hTstar_min (Set.mem_univ ⟨Tfin, hTfin_mem⟩)).trans_lt ?_
    rw [lt_top_iff_ne_top]
    exact ENNReal.sum_ne_top.mpr fun x hx ↦ hTfin_ne x (Finset.mem_filter.mp hx).2
  have hTstar_fin : ∀ x ∈ F, matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A x ≠ ⊤ :=
    fun x hx ↦ by
      have hx_mem : x ∈ Fset := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      exact ne_top_of_lt ((Finset.single_le_sum (fun _ _ ↦ bot_le) hx_mem).trans_lt hobj_Tstar_lt)
  have hrow_bellman : ∀ x ∈ F, x ∉ A → ∀ r ∈ credalRowSlice 𝒯 x,
      matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A x ≤
        1 + ∑ y, ENNReal.ofReal (r y) *
          matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A y := by
    intro x hxF hxA r hr
    by_cases hsupp : ∀ y, y ∉ F → r y = 0
    · obtain ⟨Tr, hTr_mem, hTr_row⟩ := mem_credalRowSlice_iff.mp hr
      let T₁ : Matrix X X ℝ := stitchRows (fun z ↦ z = x) Tr Tstar.1
      have hT₁_mem : T₁ ∈ 𝒯 := hssr.stitchRows_mem _ hTr_mem Tstar.2
      have hT₁_row_x : T₁ x = r :=
        (stitchRows_row_of (p := fun z ↦ z = x) Tr Tstar.1 rfl).trans hTr_row
      let g : X → ℝ≥0∞ := fun z ↦
        if z ∈ F then
          if z = x then 1 + ∑ y, ENNReal.ofReal (r y) *
            matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A y
          else matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A z
        else ⊤
      have hmin_step :
          1 + ∑ y, ENNReal.ofReal (r y) *
              matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A y <
            matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A x → False := by
        intro hstrict
        have hg_le : ∀ z, g z ≤ matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A z := by
          intro z
          by_cases hzF : z ∈ F
          · by_cases hzx : z = x
            · subst hzx; simpa [g, hzF] using hstrict.le
            · simp [g, hzF, hzx]
          · have htop_eq : matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A z = ⊤ := by
              by_contra hne_top
              exact hzF (ne_top_of_le_ne_top hne_top
                (lowerMeanHittingTime_le_of_mem h𝒯 Tstar.2 (h𝒯 Tstar.1 Tstar.2) A z))
            simp [g, hzF, htop_eq]
        have hT₁_le_g : ∀ z, matrixMeanHittingTime T₁ (h𝒯 T₁ hT₁_mem) A z ≤ g z := by
          refine matrixMeanHittingTime_le_of_superharmonic T₁ (h𝒯 T₁ hT₁_mem) fun z hzA ↦ ?_
          by_cases hzF : z ∈ F
          · by_cases hzx : z = x
            · subst hzx
              have hsum_le : ∑ y, ENNReal.ofReal (T₁ z y) * g y ≤
                  ∑ y, ENNReal.ofReal (r y) *
                    matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A y := by
                refine Finset.sum_le_sum fun y _ ↦ ?_
                rw [congrFun hT₁_row_x y]
                exact mul_le_mul_of_nonneg_left (hg_le y) bot_le
              calc 1 + ∑ y, ENNReal.ofReal (T₁ z y) * g y
                  ≤ 1 + ∑ y, ENNReal.ofReal (r y) *
                      matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A y :=
                    add_le_add_right hsum_le 1
                _ = g z := by simp [g, hzF]
            · have hrow : T₁ z = Tstar.1 z := stitchRows_row_of_not Tr Tstar.1 hzx
              have hsum_le : ∑ y, ENNReal.ofReal (T₁ z y) * g y ≤
                  ∑ y, ENNReal.ofReal (Tstar.1 z y) *
                    matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A y := by
                refine Finset.sum_le_sum fun y _ ↦ ?_
                rw [hrow]
                exact mul_le_mul_of_nonneg_left (hg_le y) bot_le
              calc 1 + ∑ y, ENNReal.ofReal (T₁ z y) * g y
                  ≤ 1 + ∑ y, ENNReal.ofReal (Tstar.1 z y) *
                      matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A y :=
                    add_le_add_right hsum_le 1
                _ = matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A z :=
                    (matrixMeanHittingTime_eq_one_add_sum Tstar.1 (h𝒯 Tstar.1 Tstar.2) hzA).symm
                _ = g z := by simp [g, hzF, hzx]
          · simp [g, hzF]
        have hx_mem : x ∈ Fset := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxF⟩
        have hlt_x : matrixMeanHittingTime T₁ (h𝒯 T₁ hT₁_mem) A x <
            matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A x :=
          (hT₁_le_g x).trans_lt (by simpa [g, hxF] using hstrict)
        have hsum_lt : obj ⟨T₁, hT₁_mem⟩ < obj Tstar := by
          dsimp only [obj]
          rw [← Finset.add_sum_erase _ _ hx_mem, ← Finset.add_sum_erase _ _ hx_mem]
          have hrest_le :
              (∑ z ∈ Fset.erase x, matrixMeanHittingTime T₁ (h𝒯 T₁ hT₁_mem) A z) ≤
                ∑ z ∈ Fset.erase x, matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A z :=
            Finset.sum_le_sum fun z _ ↦ (hT₁_le_g z).trans (hg_le z)
          have hrest_ne_top :
              (∑ z ∈ Fset.erase x, matrixMeanHittingTime T₁ (h𝒯 T₁ hT₁_mem) A z) ≠ ⊤ :=
            ENNReal.sum_ne_top.mpr fun z hz ↦
              ne_top_of_le_ne_top
                (hTstar_fin z (Finset.mem_filter.mp (Finset.erase_subset _ _ hz)).2)
                ((hT₁_le_g z).trans (hg_le z))
          exact ENNReal.add_lt_add_of_lt_of_le hrest_ne_top hlt_x hrest_le
        exact not_le_of_gt hsum_lt (hTstar_min (Set.mem_univ (⟨T₁, hT₁_mem⟩ : 𝒯)))
      exact not_lt.mp hmin_step
    · push Not at hsupp
      obtain ⟨y₀, hy₀_notF, hy₀_ne⟩ := hsupp
      have hy₀_pos : 0 < r y₀ := by
        obtain ⟨Tr, hTr, rfl⟩ := mem_credalRowSlice_iff.mp hr
        exact lt_of_le_of_ne ((h𝒯 Tr hTr).nonneg x y₀) (Ne.symm hy₀_ne)
      have hy₀_top : matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A y₀ = ⊤ := by
        by_contra hne_top
        exact hy₀_notF (ne_top_of_le_ne_top hne_top
          (lowerMeanHittingTime_le_of_mem h𝒯 Tstar.2 (h𝒯 Tstar.1 Tstar.2) A y₀))
      have hterm_top : ENNReal.ofReal (r y₀) *
          matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A y₀ = ⊤ := by
        rw [hy₀_top, ENNReal.mul_top]
        simpa [ENNReal.ofReal_eq_zero] using hy₀_pos
      have hrhs_top : 1 + ∑ y, ENNReal.ofReal (r y) *
          matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A y = ⊤ := by
        rw [ENNReal.add_eq_top]
        right
        rw [ENNReal.sum_eq_top]
        exact ⟨y₀, Finset.mem_univ y₀, hterm_top⟩
      rw [hrhs_top]
      exact le_top
  refine ⟨Tstar, fun x ↦ le_antisymm ?_ (lowerMeanHittingTime_le_of_mem h𝒯 Tstar.2 _ A x)⟩
  by_cases hxF : x ∈ F
  · rw [lowerMeanHittingTime_def]
    refine le_iInf fun T ↦ ?_
    let S : Set X := {z : X | matrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A z ≠ ⊤}
    by_cases hx_top : matrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x = ⊤
    · rw [hx_top]; exact le_top
    · have hxS : x ∈ S := hx_top
      have hS_closed : ∀ z ∈ S, z ∉ A → ∀ y, 0 < T.1 z y → y ∈ S :=
        fun z hz hzA y hy ↦ (matrixMeanHittingTime_ne_top_iff_of_notMem (h𝒯 T.1 T.2) hzA).mp hz y hy
      have hS_sub_F : ∀ z ∈ S, z ∈ F := fun z hz ↦
        ne_top_of_le_ne_top hz (lowerMeanHittingTime_le_of_mem h𝒯 T.2 (h𝒯 T.1 T.2) A z)
      have hd : (realMatrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A -
          realMatrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A) x ≤ 0 := by
        refine le_zero_on_of_subharmonic (h𝒯 T.1 T.2) (fun z hz ↦ hz) hS_closed ?_ ?_ hxS
        · intro z _ hzA
          simp [realMatrixMeanHittingTime_eq_zero_of_mem _ _ hzA]
        · intro z hzS hzA
          have hzF : z ∈ F := hS_sub_F z hzS
          have hT_eq := realMatrixMeanHittingTime_eq_one_add_sum_on (h𝒯 T.1 T.2)
            (fun u hu ↦ hu) hS_closed hzS hzA
          have hbell_z := hrow_bellman z hzF hzA (T.1 z) (row_mem_credalRowSlice T.2 z)
          have hterm_ne : ∀ y : X, ENNReal.ofReal (T.1 z y) *
              matrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A y ≠ ⊤ := fun y ↦ by
            by_cases hyS : y ∈ S
            · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hTstar_fin y (hS_sub_F y hyS))
            · have hzero : T.1 z y = 0 := by
                by_contra hne
                exact hyS (hS_closed z hzS hzA y
                  (lt_of_le_of_ne ((h𝒯 T.1 T.2).nonneg z y) (Ne.symm hne)))
              simp [hzero]
          have hreal_bell : realMatrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A z ≤
              1 + ∑ y, T.1 z y * realMatrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A y := by
            have hle_toReal := ENNReal.toReal_mono (by
              rw [ne_eq, ENNReal.add_eq_top]
              exact not_or.mpr ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.mpr fun y _ ↦ hterm_ne y⟩)
              hbell_z
            rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.sum_ne_top.mpr fun y _ ↦ hterm_ne y),
              ENNReal.toReal_one, ENNReal.toReal_sum fun y _ ↦ hterm_ne y] at hle_toReal
            rw [realMatrixMeanHittingTime_def]
            refine hle_toReal.trans_eq ?_
            congr 1
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((h𝒯 T.1 T.2).nonneg z y),
              realMatrixMeanHittingTime_def]
          simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
          linarith
      have hreal_le : realMatrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A x ≤
          realMatrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x := by
        linarith [Pi.sub_apply (realMatrixMeanHittingTime Tstar.1 (h𝒯 Tstar.1 Tstar.2) A)
          (realMatrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A) x]
      rw [← ofReal_realMatrixMeanHittingTime (h𝒯 Tstar.1 Tstar.2) (hTstar_fin x hxF),
        ← ofReal_realMatrixMeanHittingTime (h𝒯 T.1 T.2) hx_top]
      exact ENNReal.ofReal_le_ofReal hreal_le
  · have htop_lower : lowerMeanHittingTime 𝒯 h𝒯 A x = ⊤ := by
      simpa [F] using hxF
    rw [htop_lower]
    exact le_top

/-- **Krak–T'Joens–De Bock simultaneous attainment for `lowerMeanHittingTime`**:
for every nonempty compact credal set $\mathcal{T}$ of row-stochastic matrices with separately
specified rows and any target set $A \subseteq X$, there exists a single $T_* \in \mathcal{T}$
simultaneously attaining $\mathbb{E}_x^{T_*}[\tau_A] = \underline{h}_A^{\mathcal{T}}(x)$ for every
$x \in X$. -/
theorem exists_mem_matrixMeanHittingTime_eq_lowerMeanHittingTime {𝒯 : Set (Matrix X X ℝ)}
    (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯) (hssr : HasSeparatelySpecifiedRows 𝒯)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) :
    ∃ T ∈ 𝒯, ∃ hT : IsStochasticMatrix T,
      ∀ x : X, matrixMeanHittingTime T hT A x = lowerMeanHittingTime 𝒯 h𝒯 A x := by
  obtain ⟨⟨T, hT_mem⟩, hT_eq⟩ :=
    exists_subtype_matrixMeanHittingTime_eq_lowerMeanHittingTime hne hcomp hssr h𝒯 A
  exact ⟨T, hT_mem, h𝒯 T hT_mem, hT_eq⟩

private lemma stitchRows_preserves_eq_top_upper {T₁ T₂ : Matrix X X ℝ}
    (hT₁ : IsStochasticMatrix T₁) (hT₂ : IsStochasticMatrix T₂) (A : Set X) :
    let U₁ : Set X := {x : X | matrixMeanHittingTime T₁ hT₁ A x = ⊤}
    let T_tilde : Matrix X X ℝ := stitchRows (fun x ↦ x ∈ U₁) T₁ T₂
    have hT_tilde : IsStochasticMatrix T_tilde := isStochasticMatrix_stitchRows _ hT₁ hT₂
    (∀ x ∈ U₁, matrixMeanHittingTime T_tilde hT_tilde A x = ⊤) ∧
      ∀ x : X, matrixMeanHittingTime T₂ hT₂ A x = ⊤ →
        matrixMeanHittingTime T_tilde hT_tilde A x = ⊤ := by
  classical
  intro U₁ T_tilde hT_tilde
  have hU₁_disj : ∀ x ∈ U₁, x ∉ A := fun x hx hxA ↦ by
    have h0 := matrixMeanHittingTime_eq_zero_of_mem T₁ hT₁ hxA
    have htop : matrixMeanHittingTime T₁ hT₁ A x = ⊤ := hx
    rw [h0] at htop
    exact ENNReal.zero_ne_top htop
  have hU₁_pres : ∀ x ∈ U₁, matrixMeanHittingTime T_tilde hT_tilde A x = ⊤ := by
    intro x hxU₁
    by_contra hne_top
    let B : Set X := A ∪ U₁ᶜ
    have hcongr : matrixMeanHittingTime T₁ hT₁ B = matrixMeanHittingTime T_tilde hT_tilde B := by
      refine matrixMeanHittingTime_congr_compl hT₁ hT_tilde fun z hzB ↦ ?_
      have hzU₁ : z ∈ U₁ := by
        by_contra hnot
        exact hzB (Or.inr hnot)
      exact (stitchRows_row_of T₁ T₂ hzU₁).symm
    let M₁ : ℝ≥0∞ := ⨆ y ∈ U₁ᶜ, matrixMeanHittingTime T₁ hT₁ A y
    have hM₁_ne : M₁ ≠ ⊤ := by
      have hM₁_le : M₁ ≤ ∑ y ∈ Finset.univ.filter (· ∈ U₁ᶜ),
          matrixMeanHittingTime T₁ hT₁ A y :=
        iSup₂_le fun y hy ↦
          Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
      exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun y hy ↦
        (Finset.mem_filter.mp hy).2) hM₁_le
    let g : X → ℝ≥0∞ := fun z ↦
      if z ∈ A then 0 else if z ∉ U₁ then matrixMeanHittingTime T₁ hT₁ A z
      else matrixMeanHittingTime T₁ hT₁ B z + M₁
    have hle_g : ∀ z, matrixMeanHittingTime T₁ hT₁ A z ≤ g z := by
      refine matrixMeanHittingTime_le_of_superharmonic T₁ hT₁ fun z hzA ↦ ?_
      by_cases hzU₁ : z ∈ U₁
      · have hterm_le : ∀ y, ENNReal.ofReal (T₁ z y) * g y ≤
            ENNReal.ofReal (T₁ z y) * matrixMeanHittingTime T₁ hT₁ B y +
              ENNReal.ofReal (T₁ z y) * M₁ := fun y ↦ by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          by_cases hyA : y ∈ A
          · simp [g, hyA]
          · by_cases hyU₁ : y ∈ U₁
            · simp [g, hyA, hyU₁]
            · simp only [g, hyA, hyU₁, not_false_eq_true, ↓reduceIte]
              exact le_add_of_le_right
                (le_iSup₂ (f := fun w _ ↦ matrixMeanHittingTime T₁ hT₁ A w) y hyU₁)
        have hsum_M₁ : ∑ y, ENNReal.ofReal (T₁ z y) * M₁ = M₁ := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hT₁.nonneg z y),
            hT₁.row_sum z, ENNReal.ofReal_one, one_mul]
        have hzB : z ∉ B := fun h ↦ h.elim hzA (fun hn ↦ hn hzU₁)
        calc 1 + ∑ y, ENNReal.ofReal (T₁ z y) * g y
            ≤ 1 + ∑ y, (ENNReal.ofReal (T₁ z y) * matrixMeanHittingTime T₁ hT₁ B y +
                ENNReal.ofReal (T₁ z y) * M₁) :=
              add_le_add_right (Finset.sum_le_sum fun y _ ↦ hterm_le y) 1
          _ = (1 + ∑ y, ENNReal.ofReal (T₁ z y) * matrixMeanHittingTime T₁ hT₁ B y) +
                ∑ y, ENNReal.ofReal (T₁ z y) * M₁ := by
              rw [Finset.sum_add_distrib, add_assoc]
          _ = matrixMeanHittingTime T₁ hT₁ B z + M₁ := by
              rw [← matrixMeanHittingTime_eq_one_add_sum T₁ hT₁ hzB, hsum_M₁]
          _ = g z := by simp [g, hzA, hzU₁]
      · have hsum_eq : ∑ y, ENNReal.ofReal (T₁ z y) * g y =
            ∑ y, ENNReal.ofReal (T₁ z y) * matrixMeanHittingTime T₁ hT₁ A y := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hyU₁ : y ∈ U₁
          · have hzero : T₁ z y = 0 := by
              by_contra hne
              have hy_not_U₁ : y ∉ U₁ := (matrixMeanHittingTime_ne_top_iff_of_notMem hT₁ hzA).mp
                hzU₁ y (lt_of_le_of_ne (hT₁.nonneg z y) (Ne.symm hne))
              exact hy_not_U₁ hyU₁
            simp [hzero]
          · by_cases hyA : y ∈ A
            · simp [g, hyA]
            · simp [g, hyA, hyU₁]
        rw [hsum_eq, ← matrixMeanHittingTime_eq_one_add_sum T₁ hT₁ hzA]
        simp [g, hzA, hzU₁]
    have hxB_ne : matrixMeanHittingTime T₁ hT₁ B x ≠ ⊤ := by
      rw [hcongr]
      exact ne_top_of_le_ne_top hne_top
        (matrixMeanHittingTime_anti T_tilde hT_tilde Set.subset_union_left x)
    have hg_ne : g x ≠ ⊤ := by
      have hxA : x ∉ A := hU₁_disj x hxU₁
      simpa [g, hxA, hxU₁] using ENNReal.add_ne_top.mpr ⟨hxB_ne, hM₁_ne⟩
    have hx_ne_top : matrixMeanHittingTime T₁ hT₁ A x ≠ ⊤ :=
      ne_top_of_le_ne_top hg_ne (hle_g x)
    exact hx_ne_top hxU₁
  refine ⟨hU₁_pres, fun x hx₂ ↦ ?_⟩
  let S₂ : Set X := {z : X | matrixMeanHittingTime T_tilde hT_tilde A z ≠ ⊤}
  let g₂ : X → ℝ≥0∞ := fun z ↦ if z ∈ S₂ then matrixMeanHittingTime T_tilde hT_tilde A z else ⊤
  have hle_g₂ : ∀ z, matrixMeanHittingTime T₂ hT₂ A z ≤ g₂ z := by
    refine matrixMeanHittingTime_le_of_superharmonic T₂ hT₂ fun z hzA ↦ ?_
    by_cases hzS : z ∈ S₂
    · have hzU₁ : z ∉ U₁ := fun hzU ↦ hzS (hU₁_pres z hzU)
      have hrow : T₂ z = T_tilde z := (stitchRows_row_of_not T₁ T₂ hzU₁).symm
      have hsum_eq : ∑ y, ENNReal.ofReal (T₂ z y) * g₂ y =
          ∑ y, ENNReal.ofReal (T_tilde z y) * matrixMeanHittingTime T_tilde hT_tilde A y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hrow]
        by_cases hyS : y ∈ S₂
        · simp [g₂, hyS]
        · have hzero : T_tilde z y = 0 := by
            by_contra hne
            exact hyS ((matrixMeanHittingTime_ne_top_iff_of_notMem hT_tilde hzA).mp hzS y
              (lt_of_le_of_ne (hT_tilde.nonneg z y) (Ne.symm hne)))
          simp [hzero]
      rw [hsum_eq, ← matrixMeanHittingTime_eq_one_add_sum T_tilde hT_tilde hzA]
      simp [g₂, hzS]
    · simp [g₂, hzS]
  by_contra hne_top
  have hg₂_x : g₂ x = matrixMeanHittingTime T_tilde hT_tilde A x :=
    ite_eq_left_iff.mpr (fun h ↦ absurd hne_top h)
  have hfin₂ : matrixMeanHittingTime T₂ hT₂ A x ≠ ⊤ :=
    ne_top_of_le_ne_top hne_top (hg₂_x ▸ hle_g₂ x)
  exact hfin₂ hx₂

private lemma exists_mem_eq_top_on_upper_domain {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (hssr : HasSeparatelySpecifiedRows 𝒯) (A : Set X) :
    ∃ T ∈ 𝒯, ∃ hT : IsStochasticMatrix T,
      ∀ x : X, (∃ S ∈ 𝒯, ∃ hS : IsStochasticMatrix S, matrixMeanHittingTime S hS A x = ⊤) →
        matrixMeanHittingTime T hT A x = ⊤ := by
  classical
  let U : Finset X := Finset.univ.filter fun x ↦
    ∃ S ∈ 𝒯, ∃ hS : IsStochasticMatrix S, matrixMeanHittingTime S hS A x = ⊤
  have hFinset : ∀ K : Finset X, K ⊆ U →
      ∃ T ∈ 𝒯, ∃ hT : IsStochasticMatrix T,
        ∀ x ∈ K, matrixMeanHittingTime T hT A x = ⊤ := by
    intro K hKU
    induction K using Finset.induction with
    | empty =>
      obtain ⟨T₀, hT₀⟩ := hne
      exact ⟨T₀, hT₀, h𝒯 T₀ hT₀, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
    | insert a K haK ih =>
      obtain ⟨T₁, hT₁, hT₁_st, hK_top⟩ := ih (fun z hz ↦ hKU (Finset.mem_insert_of_mem hz))
      obtain ⟨T₂, hT₂, hT₂_st, ha_top⟩ :=
        (Finset.mem_filter.mp (hKU (Finset.mem_insert_self a K))).2
      let U₁ : Set X := {x : X | matrixMeanHittingTime T₁ hT₁_st A x = ⊤}
      let Ttilde : Matrix X X ℝ := stitchRows (fun x ↦ x ∈ U₁) T₁ T₂
      have hTtilde_mem : Ttilde ∈ 𝒯 := hssr.stitchRows_mem _ hT₁ hT₂
      have hpres := stitchRows_preserves_eq_top_upper hT₁_st hT₂_st A
      refine ⟨Ttilde, hTtilde_mem, isStochasticMatrix_stitchRows _ hT₁_st hT₂_st, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with hxa | hxK
      · subst hxa
        exact hpres.2 x ha_top
      · exact hpres.1 x (hK_top x hxK)
  obtain ⟨T, hT, hT_st, hT_top⟩ := hFinset U (Subset.refl U)
  exact ⟨T, hT, hT_st, fun x hx ↦ hT_top x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)⟩

/-- **Krak–T'Joens–De Bock simultaneous attainment for `upperMeanHittingTime` (subtype form)**:
for every nonempty compact credal set $\mathcal{T}$ of row-stochastic matrices with separately
specified rows and any target set $A \subseteq X$ (with no uniform accessibility or convexity
assumption), there exists a single $T^* \in \mathcal{T}$ simultaneously attaining
$\mathbb{E}_x^{T^*}[\tau_A] = \overline{h}_A^{\mathcal{T}}(x)$ for every $x \in X$. -/
theorem exists_subtype_matrixMeanHittingTime_eq_upperMeanHittingTime {𝒯 : Set (Matrix X X ℝ)}
    (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯) (hssr : HasSeparatelySpecifiedRows 𝒯)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) :
    ∃ T : 𝒯, ∀ x : X, matrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x =
      upperMeanHittingTime 𝒯 h𝒯 A x := by
  classical
  obtain ⟨Tinf, hTinf_mem, hTinf_st, hTinf_top⟩ :=
    exists_mem_eq_top_on_upper_domain hne h𝒯 hssr A
  let Sinf : Set X := {x : X | ∃ S ∈ 𝒯, ∃ hS : IsStochasticMatrix S,
    matrixMeanHittingTime S hS A x = ⊤}
  let Sfin : Set X := Sinfᶜ
  have hSfin_ne_top : ∀ (T : Matrix X X ℝ) (hT : T ∈ 𝒯),
      ∀ x ∈ Sfin, matrixMeanHittingTime T (h𝒯 T hT) A x ≠ ⊤ := fun T hT x hx htop ↦
    hx ⟨T, hT, h𝒯 T hT, htop⟩
  have hSfin_closed : ∀ (T : Matrix X X ℝ) (hT : T ∈ 𝒯),
      ∀ x ∈ Sfin, x ∉ A → ∀ y, 0 < T x y → y ∈ Sfin := by
    intro T hT x hx hxA y hy hy_inf
    let Uinf : Set X := {z : X | matrixMeanHittingTime Tinf hTinf_st A z = ⊤}
    let T_hat : Matrix X X ℝ := stitchRows (fun z ↦ z ∈ Uinf) Tinf T
    have hT_hat_mem : T_hat ∈ 𝒯 := hssr.stitchRows_mem _ hTinf_mem hT
    have hT_hat_st : IsStochasticMatrix T_hat := isStochasticMatrix_stitchRows _ hTinf_st (h𝒯 T hT)
    have hpres := stitchRows_preserves_eq_top_upper hTinf_st (h𝒯 T hT) A
    have hx_not_Uinf : x ∉ Uinf := fun hxU ↦ hx ⟨Tinf, hTinf_mem, hTinf_st, hxU⟩
    have hy_Uinf : y ∈ Uinf := hTinf_top y hy_inf
    have hy_hat_top : matrixMeanHittingTime T_hat hT_hat_st A y = ⊤ := hpres.1 y hy_Uinf
    have hxy_hat : 0 < T_hat x y := by
      have hval : T_hat x y = T x y := stitchRows_apply_of_not Tinf T hx_not_Uinf y
      rwa [hval]
    have hx_hat_top : matrixMeanHittingTime T_hat hT_hat_st A x = ⊤ := by
      by_contra hne_top
      have hy_fin : matrixMeanHittingTime T_hat hT_hat_st A y ≠ ⊤ :=
        (matrixMeanHittingTime_ne_top_iff_of_notMem hT_hat_st hxA).mp hne_top y hxy_hat
      exact hy_fin hy_hat_top
    exact hx ⟨T_hat, hT_hat_mem, hT_hat_st, hx_hat_top⟩
  have hB_fin : ∀ (T : Matrix X X ℝ) (hT : T ∈ 𝒯) (x : X),
      matrixMeanHittingTime T (h𝒯 T hT) (A ∪ Sinf) x ≠ ⊤ := by
    intro T hT x
    by_cases hxS : x ∈ Sinf
    · rw [matrixMeanHittingTime_eq_zero_of_mem T (h𝒯 T hT) (Or.inr hxS)]
      exact ENNReal.zero_ne_top
    · exact ne_top_of_le_ne_top (hSfin_ne_top T hT x hxS)
        (matrixMeanHittingTime_anti T (h𝒯 T hT) Set.subset_union_left x)
  have hB_eq : ∀ (T : Matrix X X ℝ) (hT : T ∈ 𝒯), ∀ x ∈ Sfin,
      matrixMeanHittingTime T (h𝒯 T hT) A x =
        matrixMeanHittingTime T (h𝒯 T hT) (A ∪ Sinf) x := by
    intro T hT x hxS
    refine le_antisymm ?_ (matrixMeanHittingTime_anti T (h𝒯 T hT) Set.subset_union_left x)
    have hd : (realMatrixMeanHittingTime T (h𝒯 T hT) A -
        realMatrixMeanHittingTime T (h𝒯 T hT) (A ∪ Sinf)) x ≤ 0 := by
      refine le_zero_on_of_subharmonic (h𝒯 T hT) (hSfin_ne_top T hT) (hSfin_closed T hT)
        ?_ ?_ hxS
      · intro z _ hzA
        rw [Pi.sub_apply, realMatrixMeanHittingTime_eq_zero_of_mem T (h𝒯 T hT) hzA,
          realMatrixMeanHittingTime_eq_zero_of_mem T (h𝒯 T hT) (Or.inl hzA), sub_zero]
      · intro z hzS hzA
        have hzB : z ∉ A ∪ Sinf := fun h ↦ h.elim hzA hzS
        have h1 := realMatrixMeanHittingTime_eq_one_add_sum_on (h𝒯 T hT) (hSfin_ne_top T hT)
          (hSfin_closed T hT) hzS hzA
        have h2 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 T hT) (hB_fin T hT) hzB
        simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        linarith
    have hreal_le : realMatrixMeanHittingTime T (h𝒯 T hT) A x ≤
        realMatrixMeanHittingTime T (h𝒯 T hT) (A ∪ Sinf) x := by
      linarith [Pi.sub_apply (realMatrixMeanHittingTime T (h𝒯 T hT) A)
        (realMatrixMeanHittingTime T (h𝒯 T hT) (A ∪ Sinf)) x]
    rw [← ofReal_realMatrixMeanHittingTime (h𝒯 T hT) (hSfin_ne_top T hT x hxS),
      ← ofReal_realMatrixMeanHittingTime (h𝒯 T hT) (hB_fin T hT x)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  let SfinSet : Finset X := Finset.univ.filter (· ∈ Sfin)
  let obj : 𝒯 → ℝ := fun T ↦ ∑ x ∈ SfinSet, realMatrixMeanHittingTime T.1 (h𝒯 T.1 T.2) (A ∪ Sinf) x
  have hcont_obj : Continuous obj :=
    continuous_finsetSum _ fun x _ ↦
      (continuous_apply x).comp (continuous_realMatrixMeanHittingTime_of_ne_top h𝒯 hB_fin)
  have : CompactSpace 𝒯 := isCompact_iff_compactSpace.mp hcomp
  have : Nonempty 𝒯 := hne.to_subtype
  obtain ⟨Tmax, _, hTmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_obj.continuousOn
  let fmax : X → ℝ := realMatrixMeanHittingTime Tmax.1 (h𝒯 Tmax.1 Tmax.2) (A ∪ Sinf)
  obtain ⟨Tup, hTup_mem, hTup_eq⟩ := exists_mem_mulVec_eq_upperTransitionOp hne hcomp hssr fmax
  let T₁ : Matrix X X ℝ := stitchRows (fun z ↦ z ∈ Sfin \ A) Tup Tmax.1
  have hT₁_mem : T₁ ∈ 𝒯 := hssr.stitchRows_mem _ hTup_mem Tmax.2
  have hT₁_bell : ∀ z ∈ Sfin, z ∉ A →
      fmax z ≤ 1 + ∑ y, T₁ z y * fmax y := by
    intro z hzS hzA
    have hzB : z ∉ A ∪ Sinf := fun h ↦ h.elim hzA hzS
    have hrow : T₁ z = Tup z := stitchRows_row_of Tup Tmax.1 ⟨hzS, hzA⟩
    have hdot : ∑ y, T₁ z y * fmax y = upperTransitionOp 𝒯 fmax z := by
      have hmv := congrFun hTup_eq z
      rw [mulVec, dotProduct] at hmv
      simpa [hrow] using hmv
    rw [hdot]
    dsimp only [fmax]
    rw [realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 Tmax.1 Tmax.2)
      (hB_fin Tmax.1 Tmax.2) hzB]
    exact add_le_add_right (le_upperTransitionOp_of_mem h𝒯 Tmax.2 fmax z) 1
  have hmax_le_T₁ : ∀ z ∈ Sfin,
      fmax z ≤ realMatrixMeanHittingTime T₁ (h𝒯 T₁ hT₁_mem) (A ∪ Sinf) z := by
    intro z hzS
    have hd : (fmax - realMatrixMeanHittingTime T₁ (h𝒯 T₁ hT₁_mem) (A ∪ Sinf)) z ≤ 0 := by
      refine le_zero_on_of_subharmonic (h𝒯 T₁ hT₁_mem) (hSfin_ne_top T₁ hT₁_mem)
        (hSfin_closed T₁ hT₁_mem) ?_ ?_ hzS
      · intro w _ hwA
        dsimp only [Pi.sub_apply, fmax]
        rw [realMatrixMeanHittingTime_eq_zero_of_mem Tmax.1 (h𝒯 Tmax.1 Tmax.2) (Or.inl hwA),
          realMatrixMeanHittingTime_eq_zero_of_mem T₁ (h𝒯 T₁ hT₁_mem) (Or.inl hwA), sub_zero]
      · intro w hwS hwA
        have hwB : w ∉ A ∪ Sinf := fun h ↦ h.elim hwA hwS
        have h1 := hT₁_bell w hwS hwA
        have h2 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 T₁ hT₁_mem)
          (hB_fin T₁ hT₁_mem) hwB
        simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        linarith
    linarith [Pi.sub_apply fmax (realMatrixMeanHittingTime T₁ (h𝒯 T₁ hT₁_mem) (A ∪ Sinf)) z]
  have hT₁_eq_max : ∀ z ∈ Sfin,
      realMatrixMeanHittingTime T₁ (h𝒯 T₁ hT₁_mem) (A ∪ Sinf) z = fmax z := by
    intro z hzS
    refine le_antisymm ?_ (hmax_le_T₁ z hzS)
    by_contra hgt
    push Not at hgt
    have hz_mem : z ∈ SfinSet := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzS⟩
    have hobj_lt : obj Tmax < obj ⟨T₁, hT₁_mem⟩ := by
      dsimp only [obj]
      rw [← Finset.add_sum_erase _ _ hz_mem, ← Finset.add_sum_erase _ _ hz_mem]
      refine add_lt_add_of_lt_of_le hgt (Finset.sum_le_sum fun w hw ↦ ?_)
      exact hmax_le_T₁ w (Finset.mem_filter.mp (Finset.erase_subset _ _ hw)).2
    exact not_le_of_gt hobj_lt (hTmax (Set.mem_univ (⟨T₁, hT₁_mem⟩ : 𝒯)))
  have hmax_bell : ∀ z ∈ Sfin, z ∉ A → ∀ (T : Matrix X X ℝ) (hT : T ∈ 𝒯),
      ∑ y, T z y * fmax y ≤ fmax z - 1 := by
    intro z hzS hzA T hT
    have hzB : z ∉ A ∪ Sinf := fun h ↦ h.elim hzA hzS
    have hT₁_eq_z := hT₁_eq_max z hzS
    have h2 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 T₁ hT₁_mem)
      (hB_fin T₁ hT₁_mem) hzB
    have hsum_eq : ∑ y, T₁ z y * realMatrixMeanHittingTime T₁ (h𝒯 T₁ hT₁_mem) (A ∪ Sinf) y =
        ∑ y, T₁ z y * fmax y := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hyS : y ∈ Sfin
      · rw [hT₁_eq_max y hyS]
      · have hzero : T₁ z y = 0 := by
          by_contra hne
          exact hyS (hSfin_closed T₁ hT₁_mem z hzS hzA y
            (lt_of_le_of_ne ((h𝒯 T₁ hT₁_mem).nonneg z y) (Ne.symm hne)))
        simp [hzero]
    have hrow : T₁ z = Tup z := stitchRows_row_of Tup Tmax.1 ⟨hzS, hzA⟩
    have hup_z : ∑ y, T₁ z y * fmax y = upperTransitionOp 𝒯 fmax z := by
      have hmv := congrFun hTup_eq z
      rw [mulVec, dotProduct] at hmv
      simpa [hrow] using hmv
    have hle_up := le_upperTransitionOp_of_mem h𝒯 hT fmax z
    linarith
  have hT_le_fmax : ∀ (T : Matrix X X ℝ) (hT : T ∈ 𝒯), ∀ x ∈ Sfin,
      realMatrixMeanHittingTime T (h𝒯 T hT) (A ∪ Sinf) x ≤ fmax x := by
    intro T hT x hxS
    have hd : (realMatrixMeanHittingTime T (h𝒯 T hT) (A ∪ Sinf) - fmax) x ≤ 0 := by
      refine le_zero_on_of_subharmonic (h𝒯 T hT) (hSfin_ne_top T hT) (hSfin_closed T hT)
        ?_ ?_ hxS
      · intro z _ hzA
        dsimp only [Pi.sub_apply, fmax]
        rw [realMatrixMeanHittingTime_eq_zero_of_mem T (h𝒯 T hT) (Or.inl hzA),
          realMatrixMeanHittingTime_eq_zero_of_mem Tmax.1 (h𝒯 Tmax.1 Tmax.2) (Or.inl hzA),
          sub_zero]
      · intro z hzS hzA
        have hzB : z ∉ A ∪ Sinf := fun h ↦ h.elim hzA hzS
        have h1 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 T hT) (hB_fin T hT) hzB
        have h2 := hmax_bell z hzS hzA T hT
        simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        linarith
    linarith [Pi.sub_apply (realMatrixMeanHittingTime T (h𝒯 T hT) (A ∪ Sinf)) fmax x]
  let Tstar : Matrix X X ℝ := stitchRows (fun z ↦ z ∈ Sinf) Tinf Tmax.1
  have hTstar_mem : Tstar ∈ 𝒯 := hssr.stitchRows_mem _ hTinf_mem Tmax.2
  have hTstar_eq_top : ∀ x ∈ Sinf, matrixMeanHittingTime Tstar (h𝒯 Tstar hTstar_mem) A x = ⊤ := by
    intro x hxS
    let Uinf : Set X := {z : X | matrixMeanHittingTime Tinf hTinf_st A z = ⊤}
    have hUinf_eq : Uinf = Sinf := by
      ext z
      exact ⟨fun hz ↦ ⟨Tinf, hTinf_mem, hTinf_st, hz⟩, fun hz ↦ hTinf_top z hz⟩
    have heq_mat : stitchRows (fun z ↦ z ∈ Uinf) Tinf Tmax.1 = Tstar := by
      simp [Tstar, hUinf_eq]
    have hpres := stitchRows_preserves_eq_top_upper hTinf_st (h𝒯 Tmax.1 Tmax.2) A
    have hxU : x ∈ Uinf := hUinf_eq ▸ hxS
    have h1 := hpres.1 x hxU
    have hcongr_mat := matrixMeanHittingTime_congr_compl
      (isStochasticMatrix_stitchRows _ hTinf_st (h𝒯 Tmax.1 Tmax.2)) (h𝒯 Tstar hTstar_mem)
      (A := A) (fun z _ ↦ congrFun heq_mat z)
    exact (congrFun hcongr_mat x).symm.trans h1
  have hTstar_eq_fmax : ∀ x ∈ Sfin,
      realMatrixMeanHittingTime Tstar (h𝒯 Tstar hTstar_mem) (A ∪ Sinf) x = fmax x := by
    intro x hxS
    refine le_antisymm (hT_le_fmax Tstar hTstar_mem x hxS) ?_
    have hd : (fmax - realMatrixMeanHittingTime Tstar (h𝒯 Tstar hTstar_mem) (A ∪ Sinf)) x ≤ 0 := by
      refine le_zero_on_of_subharmonic (h𝒯 Tstar hTstar_mem) (hSfin_ne_top Tstar hTstar_mem)
        (hSfin_closed Tstar hTstar_mem) ?_ ?_ hxS
      · intro z _ hzA
        dsimp only [Pi.sub_apply, fmax]
        rw [realMatrixMeanHittingTime_eq_zero_of_mem Tmax.1 (h𝒯 Tmax.1 Tmax.2) (Or.inl hzA),
          realMatrixMeanHittingTime_eq_zero_of_mem Tstar (h𝒯 Tstar hTstar_mem) (Or.inl hzA),
          sub_zero]
      · intro z hzS hzA
        have hzB : z ∉ A ∪ Sinf := fun h ↦ h.elim hzA hzS
        have h1 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 Tmax.1 Tmax.2)
          (hB_fin Tmax.1 Tmax.2) hzB
        have h2 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 Tstar hTstar_mem)
          (hB_fin Tstar hTstar_mem) hzB
        have hrow : Tstar z = Tmax.1 z := stitchRows_row_of_not Tinf Tmax.1 hzS
        have hsum_sub : ∑ y, Tstar z y * (fmax -
            realMatrixMeanHittingTime Tstar (h𝒯 Tstar hTstar_mem) (A ∪ Sinf)) y =
            (∑ y, Tmax.1 z y * fmax y) -
              ∑ y, Tstar z y *
                realMatrixMeanHittingTime Tstar (h𝒯 Tstar hTstar_mem) (A ∪ Sinf) y := by
          simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [congrFun hrow y]
        rw [Pi.sub_apply, hsum_sub]
        dsimp only [fmax] at h1 ⊢
        linarith
    linarith [Pi.sub_apply fmax
      (realMatrixMeanHittingTime Tstar (h𝒯 Tstar hTstar_mem) (A ∪ Sinf)) x]
  refine ⟨⟨Tstar, hTstar_mem⟩, fun x ↦
    le_antisymm (le_upperMeanHittingTime_of_mem h𝒯 hTstar_mem _ A x) ?_⟩
  by_cases hxS : x ∈ Sinf
  · rw [hTstar_eq_top x hxS]
    exact le_top
  · rw [upperMeanHittingTime_def]
    refine iSup_le fun T ↦ ?_
    rw [← ofReal_realMatrixMeanHittingTime (h𝒯 T.1 T.2) (hSfin_ne_top T.1 T.2 x hxS),
      ← ofReal_realMatrixMeanHittingTime (h𝒯 Tstar hTstar_mem)
        (hSfin_ne_top Tstar hTstar_mem x hxS)]
    apply ENNReal.ofReal_le_ofReal
    have hT_eq : realMatrixMeanHittingTime T.1 (h𝒯 T.1 T.2) A x =
        realMatrixMeanHittingTime T.1 (h𝒯 T.1 T.2) (A ∪ Sinf) x := by
      rw [realMatrixMeanHittingTime_def, realMatrixMeanHittingTime_def, hB_eq T.1 T.2 x hxS]
    have hTstar_eq : realMatrixMeanHittingTime Tstar (h𝒯 Tstar hTstar_mem) A x =
        realMatrixMeanHittingTime Tstar (h𝒯 Tstar hTstar_mem) (A ∪ Sinf) x := by
      rw [realMatrixMeanHittingTime_def, realMatrixMeanHittingTime_def,
        hB_eq Tstar hTstar_mem x hxS]
    rw [hT_eq, hTstar_eq, hTstar_eq_fmax x hxS]
    exact hT_le_fmax T.1 T.2 x hxS

/-- **Krak–T'Joens–De Bock simultaneous attainment for `upperMeanHittingTime`**:
for every nonempty compact credal set $\mathcal{T}$ of row-stochastic matrices with separately
specified rows and any target set $A \subseteq X$, there exists a single $T^* \in \mathcal{T}$
simultaneously attaining $\mathbb{E}_x^{T^*}[\tau_A] = \overline{h}_A^{\mathcal{T}}(x)$ for every
$x \in X$. -/
theorem exists_mem_matrixMeanHittingTime_eq_upperMeanHittingTime {𝒯 : Set (Matrix X X ℝ)}
    (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯) (hssr : HasSeparatelySpecifiedRows 𝒯)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) :
    ∃ T ∈ 𝒯, ∃ hT : IsStochasticMatrix T,
      ∀ x : X, matrixMeanHittingTime T hT A x = upperMeanHittingTime 𝒯 h𝒯 A x := by
  obtain ⟨⟨T, hT_mem⟩, hT_eq⟩ :=
    exists_subtype_matrixMeanHittingTime_eq_upperMeanHittingTime hne hcomp hssr h𝒯 A
  exact ⟨T, hT_mem, h𝒯 T hT_mem, hT_eq⟩

/-- **Real simultaneous attainment for `realLowerMeanHittingTime`** under uniform accessibility. -/
theorem exists_mem_realMatrixMeanHittingTime_eq_realLowerMeanHittingTime [DecidableEq X]
    {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯)
    (hssr : HasSeparatelySpecifiedRows 𝒯) (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X}
    (hacc : IsUniformlyAccessible 𝒯 A) :
    ∃ T ∈ 𝒯, ∃ hT : IsStochasticMatrix T,
      ∀ x : X, realMatrixMeanHittingTime T hT A x = realLowerMeanHittingTime 𝒯 h𝒯 A x := by
  obtain ⟨T, hT_mem, hT_st, hT_eq⟩ :=
    exists_mem_matrixMeanHittingTime_eq_lowerMeanHittingTime hne hcomp hssr h𝒯 A
  refine ⟨T, hT_mem, hT_st, fun x ↦ ?_⟩
  rw [realMatrixMeanHittingTime_def, hT_eq x,
    lowerMeanHittingTime_toReal_eq_realLowerMeanHittingTime h𝒯 hacc x]

/-- **Real simultaneous attainment for `realUpperMeanHittingTime`** under uniform accessibility. -/
theorem exists_mem_realMatrixMeanHittingTime_eq_realUpperMeanHittingTime [DecidableEq X]
    {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯)
    (hssr : HasSeparatelySpecifiedRows 𝒯) (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X}
    (hacc : IsUniformlyAccessible 𝒯 A) :
    ∃ T ∈ 𝒯, ∃ hT : IsStochasticMatrix T,
      ∀ x : X, realMatrixMeanHittingTime T hT A x = realUpperMeanHittingTime 𝒯 h𝒯 A x := by
  obtain ⟨T, hT_mem, hT_st, hT_eq⟩ :=
    exists_mem_matrixMeanHittingTime_eq_upperMeanHittingTime hne hcomp hssr h𝒯 A
  refine ⟨T, hT_mem, hT_st, fun x ↦ ?_⟩
  rw [realMatrixMeanHittingTime_def, hT_eq x,
    upperMeanHittingTime_toReal_eq_realUpperMeanHittingTime h𝒯 hacc x]

end SimultaneousAttainment

end PaperLib.ProbabilityTheory
