module

public import PaperLib.Analysis.FunctionSpace.SparseRieszMorrey.Basic

/-!
# Riesz–Morrey–Tadmor, Sparse RMT, Congruent RMT, and Logarithmic Morrey Seminorms

Extended-real (`ℝ≥0∞`) Riesz–Morrey–Tadmor (RMT), sparse RMT (`η = 1 / 2`), congruent RMT, and
logarithmic Morrey seminorms for measurable functions and measures on axis-aligned cubes and on
`ι → ℝ` (`[Fintype ι]`), together with their monotonicity, homogeneity, Minkowski subadditivity,
ordering inequalities, `q = ∞` Morrey coincidences, countable sparse-family bounds, and
non-vacuity witnesses on `Fin 2 → ℝ`.

## Main definitions

* `PaperLib.MeasureTheory.eLpSeqNorm`, `PaperLib.MeasureTheory.rmtTerm`,
  `PaperLib.MeasureTheory.rmtTermMeasure`.
* `PaperLib.MeasureTheory.eSparseRMTNormCube`, `PaperLib.MeasureTheory.eRMTNormCube`,
  `PaperLib.MeasureTheory.eCongruentRMTNormCube`, `PaperLib.MeasureTheory.eLogMorreyNormCube`.
* `PaperLib.MeasureTheory.eSparseRMTNorm`, `PaperLib.MeasureTheory.eRMTNorm`,
  `PaperLib.MeasureTheory.eCongruentRMTNorm`, `PaperLib.MeasureTheory.eLogMorreyNorm`.
* `PaperLib.MeasureTheory.eSparseRMTNormCubeMeasure`, `PaperLib.MeasureTheory.eRMTNormCubeMeasure`,
  `PaperLib.MeasureTheory.eLogMorreyNormCubeMeasure`,
  `PaperLib.MeasureTheory.eSparseRMTNormMeasure`, `PaperLib.MeasureTheory.eRMTNormMeasure`,
  `PaperLib.MeasureTheory.eLogMorreyNormMeasure`.

## Main results

* `PaperLib.MeasureTheory.eCongruentRMTNormCube_le_eRMTNormCube`,
  `PaperLib.MeasureTheory.eRMTNormCube_le_eSparseRMTNormCube`,
  `PaperLib.MeasureTheory.eCongruentRMTNorm_le_eRMTNorm`,
  `PaperLib.MeasureTheory.eRMTNorm_le_eSparseRMTNorm`.
* `PaperLib.MeasureTheory.eRMTNormCube_top_eq_eLogMorreyNormCube`,
  `PaperLib.MeasureTheory.eSparseRMTNormCube_top_eq_eLogMorreyNormCube`,
  `PaperLib.MeasureTheory.eCongruentRMTNormCube_top_eq_eLogMorreyNormCube`,
  `PaperLib.MeasureTheory.eRMTNorm_top_eq_eLogMorreyNorm`,
  `PaperLib.MeasureTheory.eSparseRMTNorm_top_eq_eLogMorreyNorm`,
  `PaperLib.MeasureTheory.eCongruentRMTNorm_top_eq_eLogMorreyNorm`.
* `PaperLib.MeasureTheory.tsum_rmtTerm_rpow_le_eSparseRMTNormCube`,
  `PaperLib.MeasureTheory.tsum_rmtTerm_rpow_le_eSparseRMTNorm`,
  `PaperLib.MeasureTheory.exists_eSparseRMTNormCube_pos_lt_top_and_eq_top`.

## References

* D. R. Adams, *Morrey Spaces*, Springer, 2015, DOI: `10.1007/978-3-319-26681-7`.
* L. Grafakos, *Modern Fourier Analysis*, Springer, 2014, DOI: `10.1007/978-1-4939-1230-8`.
* J. M. Conde-Alonso, A. Culiuc, F. Di Plinio, and Y. Ou, *A sparse domination principle for
  rough singular integrals*, Anal. PDE 10 (2017), no. 5, 1255–1284,
  DOI: `10.2140/apde.2017.10.1255`.
* D. R. Adams, *A note on Riesz potentials*, Duke Math. J. 42 (1975), 765–778,
  DOI: `10.1215/s0012-7094-75-04265-9`.
* E. Nakai, *Hardy–Littlewood maximal operator, singular integral operators and the Riesz
  potentials on generalized Morrey spaces*, Math. Nachr. 166 (1994), no. 1, 95–103,
  DOI: `10.1002/mana.19941660108`.
* V. I. Burenkov and V. S. Guliyev, *Necessary and sufficient conditions for the boundedness of
  the Riesz potential in local Morrey-type spaces*, Potential Anal. 30 (2009), no. 3, 211–249,
  DOI: `10.1007/s11118-008-9113-5`.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace PaperLib.MeasureTheory

public section

/-! ### Section 1: Extended `ℓ^q` Sequence Functional -/

section SequenceNorm

/-- The `ℓ^q` extended-real sequence functional: `0` for `q = 0`, `⨆ i, a i` for `q = ∞`, and
`(∑' i, a i ^ q.toReal) ^ (1 / q.toReal)` for `0 < q < ∞`. -/
@[expose] noncomputable def eLpSeqNorm (q : ℝ≥0∞) {I : Type*} (a : I → ℝ≥0∞) : ℝ≥0∞ :=
  if q = 0 then 0 else if q = ∞ then ⨆ i, a i else (∑' i, a i ^ q.toReal) ^ (1 / q.toReal)

lemma eLpSeqNorm_def (q : ℝ≥0∞) {I : Type*} (a : I → ℝ≥0∞) :
    eLpSeqNorm q a = if q = 0 then 0 else if q = ∞ then ⨆ i, a i
      else (∑' i, a i ^ q.toReal) ^ (1 / q.toReal) := rfl

@[simp] theorem eLpSeqNorm_zero_exp {I : Type*} (a : I → ℝ≥0∞) : eLpSeqNorm 0 a = 0 := by
  simp [eLpSeqNorm]

@[simp] theorem eLpSeqNorm_top {I : Type*} (a : I → ℝ≥0∞) : eLpSeqNorm ∞ a = ⨆ i, a i := by
  simp [eLpSeqNorm]

/-- Explicit formula for `eLpSeqNorm` at finite positive exponent `0 < q < ∞`. -/
theorem eLpSeqNorm_of_pos_of_ne_top {q : ℝ≥0∞} (hq₀ : q ≠ 0) (hq : q ≠ ∞) {I : Type*}
    (a : I → ℝ≥0∞) : eLpSeqNorm q a = (∑' i, a i ^ q.toReal) ^ (1 / q.toReal) := by
  simp [eLpSeqNorm, hq₀, hq]

@[simp] theorem eLpSeqNorm_zero_fun (q : ℝ≥0∞) {I : Type*} :
    eLpSeqNorm q (fun _ : I ↦ (0 : ℝ≥0∞)) = 0 := by
  by_cases hq₀ : q = 0; · simp [hq₀]
  by_cases hq : q = ∞; · simp [hq]
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq
  rw [eLpSeqNorm_of_pos_of_ne_top hq₀ hq]; simp [ENNReal.zero_rpow_of_pos, hr]

/-- `eLpSeqNorm` is monotone in the sequence argument. -/
theorem eLpSeqNorm_mono (q : ℝ≥0∞) {I : Type*} {a b : I → ℝ≥0∞} (h : ∀ i, a i ≤ b i) :
    eLpSeqNorm q a ≤ eLpSeqNorm q b := by
  by_cases hq₀ : q = 0; · simp [hq₀]
  by_cases hq : q = ∞; · simpa [hq] using iSup_mono h
  rw [eLpSeqNorm_of_pos_of_ne_top hq₀ hq, eLpSeqNorm_of_pos_of_ne_top hq₀ hq]
  exact ENNReal.rpow_le_rpow
    (tsum_le_tsum (fun i ↦ ENNReal.rpow_le_rpow (h i) ENNReal.toReal_nonneg)) (by positivity)

/-- `eLpSeqNorm` is positively homogeneous of degree `1` for all `q : ℝ≥0∞`. -/
theorem eLpSeqNorm_const_mul (q c : ℝ≥0∞) {I : Type*} (a : I → ℝ≥0∞) :
    eLpSeqNorm q (fun i ↦ c * a i) = c * eLpSeqNorm q a := by
  by_cases hq₀ : q = 0; · simp [hq₀]
  by_cases hq : q = ∞; · simp [hq, ENNReal.mul_iSup]
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq
  rw [eLpSeqNorm_of_pos_of_ne_top hq₀ hq, eLpSeqNorm_of_pos_of_ne_top hq₀ hq]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hr).le,
    ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-- Minkowski's inequality for `eLpSeqNorm` when `1 ≤ q`. -/
theorem eLpSeqNorm_add_le {q : ℝ≥0∞} (hq : 1 ≤ q) {I : Type*} (a b : I → ℝ≥0∞) :
    eLpSeqNorm q (fun i ↦ a i + b i) ≤ eLpSeqNorm q a + eLpSeqNorm q b := by
  have hq₀ : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
  by_cases hq_top : q = ∞
  · rw [hq_top, eLpSeqNorm_top, eLpSeqNorm_top, eLpSeqNorm_top]
    exact iSup_le fun i ↦ add_le_add (le_iSup a i) (le_iSup b i)
  have hr1 : 1 ≤ q.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hq_top hq
  have hr : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hr1
  rw [eLpSeqNorm_of_pos_of_ne_top hq₀ hq_top, eLpSeqNorm_of_pos_of_ne_top hq₀ hq_top,
    eLpSeqNorm_of_pos_of_ne_top hq₀ hq_top]
  set A := (∑' i, a i ^ q.toReal) ^ (1 / q.toReal)
  set B := (∑' i, b i ^ q.toReal) ^ (1 / q.toReal)
  have hfin : ∀ s : Finset I, ∑ i ∈ s, (a i + b i) ^ q.toReal ≤ (A + B) ^ q.toReal := fun s ↦ by
    have hmink : (∑ i ∈ s, (a i + b i) ^ q.toReal) ^ (1 / q.toReal) ≤ A + B :=
      (ENNReal.Lp_add_le s a b hr1).trans <| add_le_add
        (ENNReal.rpow_le_rpow (sum_le_tsum s) (by positivity))
        (ENNReal.rpow_le_rpow (sum_le_tsum s) (by positivity))
    simpa [← ENNReal.rpow_mul, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow hmink hr.le
  have htsum : ∑' i, (a i + b i) ^ q.toReal ≤ (A + B) ^ q.toReal := by
    rw [tsum_eq_iSup_sum]; exact iSup_le hfin
  simpa [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one] using
    ENNReal.rpow_le_rpow htsum (one_div_pos.2 hr).le

end SequenceNorm

/-! ### Section 2: Weighted RMT Cube Terms -/

section CubeTerms

variable {ι F : Type*} [Fintype ι]

/-- The weighted RMT cube term `(1 - (log |Q|)₋)^α * |Q|^{-(1 - 1/p)} * ∫⁻_Q ‖f‖ₑ`. -/
@[expose] noncomputable def rmtTerm [ENorm F] (p α : ℝ) (Q : Set (ι → ℝ))
    (f : (ι → ℝ) → F) : ℝ≥0∞ :=
  ENNReal.ofReal (logWeight α (volume Q).toReal) * (volume Q) ^ (-(1 - 1 / p)) *
    ∫⁻ y in Q, ‖f y‖ₑ ∂volume

lemma rmtTerm_def [ENorm F] (p α : ℝ) (Q : Set (ι → ℝ)) (f : (ι → ℝ) → F) :
    rmtTerm p α Q f = ENNReal.ofReal (logWeight α (volume Q).toReal) *
      (volume Q) ^ (-(1 - 1 / p)) * ∫⁻ y in Q, ‖f y‖ₑ ∂volume := rfl

/-- The weighted RMT cube term `(1 - (log |Q|)₋)^α * |Q|^{-(1 - 1/p)} * μ(Q)` for a measure. -/
@[expose] noncomputable def rmtTermMeasure (p α : ℝ) (Q : Set (ι → ℝ))
    (μ : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (logWeight α (volume Q).toReal) * (volume Q) ^ (-(1 - 1 / p)) * μ Q

lemma rmtTermMeasure_def (p α : ℝ) (Q : Set (ι → ℝ)) (μ : Measure (ι → ℝ)) :
    rmtTermMeasure p α Q μ =
      ENNReal.ofReal (logWeight α (volume Q).toReal) * (volume Q) ^ (-(1 - 1 / p)) * μ Q := rfl

@[simp] theorem rmtTerm_zero [TopologicalSpace F] [ESeminormedAddMonoid F] (p α : ℝ)
    (Q : Set (ι → ℝ)) : rmtTerm p α Q (0 : (ι → ℝ) → F) = 0 := by simp [rmtTerm]

@[simp] theorem rmtTermMeasure_zero (p α : ℝ) (Q : Set (ι → ℝ)) :
    rmtTermMeasure p α Q (0 : Measure (ι → ℝ)) = 0 := by simp [rmtTermMeasure]

/-- On measurable `Q`, `rmtTerm` equals `rmtTermMeasure` of `volume.withDensity (‖f ·‖ₑ)`. -/
theorem rmtTerm_eq_rmtTermMeasure [ENorm F] (p α : ℝ) {Q : Set (ι → ℝ)} (hQ : MeasurableSet Q)
    (f : (ι → ℝ) → F) :
    rmtTerm p α Q f = rmtTermMeasure p α Q (volume.withDensity fun y ↦ ‖f y‖ₑ) := by
  rw [rmtTerm, rmtTermMeasure, withDensity_apply _ hQ]

/-- Pointwise a.e. domination of `‖·‖ₑ` yields monotonicity of `rmtTerm`. -/
theorem rmtTerm_mono_ae [ENorm F] (p α : ℝ) (Q : Set (ι → ℝ)) {f g : (ι → ℝ) → F}
    (h : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) : rmtTerm p α Q f ≤ rmtTerm p α Q g :=
  mul_le_mul_right (lintegral_mono_ae (ae_restrict_of_ae h)) _

/-- `rmtTerm` depends only on the `volume`-a.e. equivalence class of `f`. -/
theorem rmtTerm_congr_ae [ENorm F] (p α : ℝ) (Q : Set (ι → ℝ)) {f g : (ι → ℝ) → F}
    (h : f =ᵐ[volume] g) : rmtTerm p α Q f = rmtTerm p α Q g :=
  le_antisymm (rmtTerm_mono_ae p α Q (h.mono fun _ hy ↦ by rw [hy]))
    (rmtTerm_mono_ae p α Q (h.mono fun _ hy ↦ by rw [hy]))

/-- Positive homogeneity of `rmtTerm` under scalar multiplication. -/
theorem rmtTerm_const_smul {𝕜 : Type*} [NormedRing 𝕜] [SeminormedAddCommGroup F] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] (p α : ℝ) (Q : Set (ι → ℝ)) (a : 𝕜) (f : (ι → ℝ) → F) :
    rmtTerm p α Q (a • f) = ‖a‖ₑ * rmtTerm p α Q f := by
  simp only [rmtTerm, Pi.smul_apply, eNorm_smul, lintegral_const_mul' _ _ eNorm_ne_top]
  rw [mul_left_comm]

/-- Subadditivity of `rmtTerm` when `y ↦ ‖f y‖ₑ` is a.e. measurable. -/
theorem rmtTerm_add_le [TopologicalSpace F] [ESeminormedAddMonoid F] (p α : ℝ) (Q : Set (ι → ℝ))
    {f g : (ι → ℝ) → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) :
    rmtTerm p α Q (f + g) ≤ rmtTerm p α Q f + rmtTerm p α Q g := by
  simp only [rmtTerm, ← mul_add]; refine mul_le_mul_right ?_ _
  exact (lintegral_mono fun y ↦ ESeminormedAddMonoid.eNorm_add_le (f y) (g y)).trans_eq
    (lintegral_add_left' hf.restrict _)

/-- Monotonicity of `rmtTermMeasure` in the measure argument. -/
theorem rmtTermMeasure_mono (p α : ℝ) (Q : Set (ι → ℝ)) {μ ν : Measure (ι → ℝ)} (h : μ ≤ ν) :
    rmtTermMeasure p α Q μ ≤ rmtTermMeasure p α Q ν := mul_le_mul_right (h Q) _

/-- Scalar homogeneity of `rmtTermMeasure`. -/
theorem rmtTermMeasure_smul (p α : ℝ) (Q : Set (ι → ℝ)) (c : ℝ≥0∞) (μ : Measure (ι → ℝ)) :
    rmtTermMeasure p α Q (c • μ) = c * rmtTermMeasure p α Q μ := by
  simp [rmtTermMeasure, mul_left_comm]

/-- Additivity of `rmtTermMeasure` in the measure argument. -/
theorem rmtTermMeasure_add (p α : ℝ) (Q : Set (ι → ℝ)) (μ ν : Measure (ι → ℝ)) :
    rmtTermMeasure p α Q (μ + ν) = rmtTermMeasure p α Q μ + rmtTermMeasure p α Q ν := by
  simp [rmtTermMeasure, mul_add]

end CubeTerms

/-! ### Section 3: RMT, Sparse RMT, Congruent RMT, and Logarithmic Morrey Seminorms -/

section Seminorms

variable {ι F : Type*} [Fintype ι]

/-- The sparse RMT seminorm `‖f‖_{SR_{p,q} log^α(Q₀)}` on `axisCube c L` (`η = 1 / 2`). -/
@[expose] noncomputable def eSparseRMTNormCube [ENorm F] (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (f : (ι → ℝ) → F) : ℝ≥0∞ :=
  ⨆ (𝒬 : ℕ → Option (DyadicSubcubeIdx ι)) (_ : IsSparseSubcubeFamily c L (1 / 2) 𝒬),
    eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 fun q₀ ↦ rmtTerm p α (dyadicSubcubeOfIdx c L q₀) f

lemma eSparseRMTNormCube_def [ENorm F] (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (f : (ι → ℝ) → F) : eSparseRMTNormCube c L p q α f =
      ⨆ (𝒬 : ℕ → Option (DyadicSubcubeIdx ι)) (_ : IsSparseSubcubeFamily c L (1 / 2) 𝒬),
        eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 fun q₀ ↦ rmtTerm p α (dyadicSubcubeOfIdx c L q₀) f :=
  rfl

/-- The RMT seminorm `‖f‖_{R_{p,q} log^α(Q₀)}` over dyadic packings of `axisCube c L`. -/
@[expose] noncomputable def eRMTNormCube [ENorm F] (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (f : (ι → ℝ) → F) : ℝ≥0∞ :=
  ⨆ (𝒬 : ℕ → Option (DyadicSubcubeIdx ι)) (_ : IsPackingSubcubeFamily c L 𝒬),
    eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 fun q₀ ↦ rmtTerm p α (dyadicSubcubeOfIdx c L q₀) f

lemma eRMTNormCube_def [ENorm F] (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ) (f : (ι → ℝ) → F) :
    eRMTNormCube c L p q α f =
      ⨆ (𝒬 : ℕ → Option (DyadicSubcubeIdx ι)) (_ : IsPackingSubcubeFamily c L 𝒬),
        eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 fun q₀ ↦ rmtTerm p α (dyadicSubcubeOfIdx c L q₀) f :=
  rfl

/-- The congruent RMT seminorm `‖f‖_{CR_{p,q} log^α(Q₀)}` over fixed generations `k : ℕ`. -/
@[expose] noncomputable def eCongruentRMTNormCube [ENorm F] (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (f : (ι → ℝ) → F) : ℝ≥0∞ :=
  ⨆ k : ℕ, eLpSeqNorm q fun m : ι → Fin (2 ^ k) ↦ rmtTerm p α (dyadicSubcube c L k m) f

lemma eCongruentRMTNormCube_def [ENorm F] (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (f : (ι → ℝ) → F) : eCongruentRMTNormCube c L p q α f =
      ⨆ k : ℕ, eLpSeqNorm q fun m : ι → Fin (2 ^ k) ↦ rmtTerm p α (dyadicSubcube c L k m) f :=
  rfl

/-- The logarithmic Morrey seminorm `‖f‖_{M^{p,α}(Q₀)}` on `axisCube c L`. -/
@[expose] noncomputable def eLogMorreyNormCube [ENorm F] (c : ι → ℝ) (L p α : ℝ)
    (f : (ι → ℝ) → F) : ℝ≥0∞ :=
  ⨆ q₀ : DyadicSubcubeIdx ι, rmtTerm p α (dyadicSubcubeOfIdx c L q₀) f

lemma eLogMorreyNormCube_def [ENorm F] (c : ι → ℝ) (L p α : ℝ) (f : (ι → ℝ) → F) :
    eLogMorreyNormCube c L p α f =
      ⨆ q₀ : DyadicSubcubeIdx ι, rmtTerm p α (dyadicSubcubeOfIdx c L q₀) f := rfl

/-- The whole-space sparse RMT seminorm `‖f‖_{SR_{p,q} log^α(ℝ^n)}` (`η = 1 / 2`). -/
@[expose] noncomputable def eSparseRMTNorm [ENorm F] (p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (f : (ι → ℝ) → F) : ℝ≥0∞ :=
  ⨆ (𝒬 : ℕ → Option (DyadicCubeIdx ι)) (_ : IsSparseDyadicFamily (1 / 2) 𝒬),
    eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 fun q₀ ↦ rmtTerm p α (dyadicCubeOfIdx q₀) f

lemma eSparseRMTNorm_def [ENorm F] (p : ℝ) (q : ℝ≥0∞) (α : ℝ) (f : (ι → ℝ) → F) :
    eSparseRMTNorm p q α f =
      ⨆ (𝒬 : ℕ → Option (DyadicCubeIdx ι)) (_ : IsSparseDyadicFamily (1 / 2) 𝒬),
        eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 fun q₀ ↦ rmtTerm p α (dyadicCubeOfIdx q₀) f := rfl

/-- The whole-space RMT seminorm `‖f‖_{R_{p,q} log^α(ℝ^n)}`. -/
@[expose] noncomputable def eRMTNorm [ENorm F] (p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (f : (ι → ℝ) → F) : ℝ≥0∞ :=
  ⨆ (𝒬 : ℕ → Option (DyadicCubeIdx ι)) (_ : IsPackingDyadicFamily 𝒬),
    eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 fun q₀ ↦ rmtTerm p α (dyadicCubeOfIdx q₀) f

lemma eRMTNorm_def [ENorm F] (p : ℝ) (q : ℝ≥0∞) (α : ℝ) (f : (ι → ℝ) → F) :
    eRMTNorm p q α f = ⨆ (𝒬 : ℕ → Option (DyadicCubeIdx ι)) (_ : IsPackingDyadicFamily 𝒬),
      eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 fun q₀ ↦ rmtTerm p α (dyadicCubeOfIdx q₀) f := rfl

/-- The whole-space congruent RMT seminorm `‖f‖_{CR_{p,q} log^α(ℝ^n)}` over fixed scales `k : ℤ`. -/
@[expose] noncomputable def eCongruentRMTNorm [ENorm F] (p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (f : (ι → ℝ) → F) : ℝ≥0∞ :=
  ⨆ k : ℤ, eLpSeqNorm q fun m : ι → ℤ ↦ rmtTerm p α (dyadicCubeOfIdx (k, m)) f

lemma eCongruentRMTNorm_def [ENorm F] (p : ℝ) (q : ℝ≥0∞) (α : ℝ) (f : (ι → ℝ) → F) :
    eCongruentRMTNorm p q α f =
      ⨆ k : ℤ, eLpSeqNorm q fun m : ι → ℤ ↦ rmtTerm p α (dyadicCubeOfIdx (k, m)) f := rfl

/-- The whole-space logarithmic Morrey seminorm `‖f‖_{M^{p,α}(ℝ^n)}`. -/
@[expose] noncomputable def eLogMorreyNorm [ENorm F] (p α : ℝ) (f : (ι → ℝ) → F) : ℝ≥0∞ :=
  ⨆ q₀ : DyadicCubeIdx ι, rmtTerm p α (dyadicCubeOfIdx q₀) f

lemma eLogMorreyNorm_def [ENorm F] (p α : ℝ) (f : (ι → ℝ) → F) :
    eLogMorreyNorm p α f = ⨆ q₀ : DyadicCubeIdx ι, rmtTerm p α (dyadicCubeOfIdx q₀) f := rfl

/-- The sparse RMT seminorm for a measure `μ` on `axisCube c L`. -/
@[expose] noncomputable def eSparseRMTNormCubeMeasure (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (μ : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ⨆ (𝒬 : ℕ → Option (DyadicSubcubeIdx ι)) (_ : IsSparseSubcubeFamily c L (1 / 2) 𝒬),
    eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 fun q₀ ↦ rmtTermMeasure p α (dyadicSubcubeOfIdx c L q₀) μ

lemma eSparseRMTNormCubeMeasure_def (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (μ : Measure (ι → ℝ)) : eSparseRMTNormCubeMeasure c L p q α μ =
      ⨆ (𝒬 : ℕ → Option (DyadicSubcubeIdx ι)) (_ : IsSparseSubcubeFamily c L (1 / 2) 𝒬),
        eLpSeqNorm q fun n ↦
          (𝒬 n).elim 0 fun q₀ ↦ rmtTermMeasure p α (dyadicSubcubeOfIdx c L q₀) μ := rfl

/-- The RMT seminorm for a measure `μ` on `axisCube c L`. -/
@[expose] noncomputable def eRMTNormCubeMeasure (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (μ : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ⨆ (𝒬 : ℕ → Option (DyadicSubcubeIdx ι)) (_ : IsPackingSubcubeFamily c L 𝒬),
    eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 fun q₀ ↦ rmtTermMeasure p α (dyadicSubcubeOfIdx c L q₀) μ

lemma eRMTNormCubeMeasure_def (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (μ : Measure (ι → ℝ)) : eRMTNormCubeMeasure c L p q α μ =
      ⨆ (𝒬 : ℕ → Option (DyadicSubcubeIdx ι)) (_ : IsPackingSubcubeFamily c L 𝒬),
        eLpSeqNorm q fun n ↦
          (𝒬 n).elim 0 fun q₀ ↦ rmtTermMeasure p α (dyadicSubcubeOfIdx c L q₀) μ := rfl

/-- The logarithmic Morrey seminorm for a measure `μ` on `axisCube c L`. -/
@[expose] noncomputable def eLogMorreyNormCubeMeasure (c : ι → ℝ) (L p α : ℝ)
    (μ : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ⨆ q₀ : DyadicSubcubeIdx ι, rmtTermMeasure p α (dyadicSubcubeOfIdx c L q₀) μ

lemma eLogMorreyNormCubeMeasure_def (c : ι → ℝ) (L p α : ℝ) (μ : Measure (ι → ℝ)) :
    eLogMorreyNormCubeMeasure c L p α μ =
      ⨆ q₀ : DyadicSubcubeIdx ι, rmtTermMeasure p α (dyadicSubcubeOfIdx c L q₀) μ := rfl

/-- The whole-space sparse RMT seminorm for a measure `μ` on `ι → ℝ`. -/
@[expose] noncomputable def eSparseRMTNormMeasure (p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (μ : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ⨆ (𝒬 : ℕ → Option (DyadicCubeIdx ι)) (_ : IsSparseDyadicFamily (1 / 2) 𝒬),
    eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 fun q₀ ↦ rmtTermMeasure p α (dyadicCubeOfIdx q₀) μ

lemma eSparseRMTNormMeasure_def (p : ℝ) (q : ℝ≥0∞) (α : ℝ) (μ : Measure (ι → ℝ)) :
    eSparseRMTNormMeasure p q α μ =
      ⨆ (𝒬 : ℕ → Option (DyadicCubeIdx ι)) (_ : IsSparseDyadicFamily (1 / 2) 𝒬),
        eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 fun q₀ ↦ rmtTermMeasure p α (dyadicCubeOfIdx q₀) μ :=
  rfl

/-- The whole-space RMT seminorm for a measure `μ` on `ι → ℝ`. -/
@[expose] noncomputable def eRMTNormMeasure (p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (μ : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ⨆ (𝒬 : ℕ → Option (DyadicCubeIdx ι)) (_ : IsPackingDyadicFamily 𝒬),
    eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 fun q₀ ↦ rmtTermMeasure p α (dyadicCubeOfIdx q₀) μ

lemma eRMTNormMeasure_def (p : ℝ) (q : ℝ≥0∞) (α : ℝ) (μ : Measure (ι → ℝ)) :
    eRMTNormMeasure p q α μ =
      ⨆ (𝒬 : ℕ → Option (DyadicCubeIdx ι)) (_ : IsPackingDyadicFamily 𝒬),
        eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 fun q₀ ↦ rmtTermMeasure p α (dyadicCubeOfIdx q₀) μ :=
  rfl

/-- The whole-space logarithmic Morrey seminorm for a measure `μ` on `ι → ℝ`. -/
@[expose] noncomputable def eLogMorreyNormMeasure (p α : ℝ) (μ : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ⨆ q₀ : DyadicCubeIdx ι, rmtTermMeasure p α (dyadicCubeOfIdx q₀) μ

lemma eLogMorreyNormMeasure_def (p α : ℝ) (μ : Measure (ι → ℝ)) :
    eLogMorreyNormMeasure p α μ =
      ⨆ q₀ : DyadicCubeIdx ι, rmtTermMeasure p α (dyadicCubeOfIdx q₀) μ := rfl

end Seminorms

/-! ### Section 4: Density Bridges, Zero, Monotonicity, Homogeneity, and Subadditivity -/

section SeminormAPI

variable {ι F : Type*} [Fintype ι]

private lemma iSup_option_zero {α : Type*} {P : (ℕ → Option α) → Prop} {q : ℝ≥0∞}
    {T : α → ℝ≥0∞} (hT : ∀ a, T a = 0) :
    (⨆ (𝒬 : ℕ → Option α) (_ : P 𝒬), eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 T) = 0 := by
  refine le_antisymm (iSup₂_le fun 𝒬 _ ↦ ?_) bot_le
  have hfun : (fun n ↦ (𝒬 n).elim 0 T) = fun _ ↦ 0 := funext fun n ↦ by cases 𝒬 n <;> simp [hT]
  rw [hfun, eLpSeqNorm_zero_fun]

private lemma iSup_option_mono {α : Type*} {P : (ℕ → Option α) → Prop} {q : ℝ≥0∞}
    {T₁ T₂ : α → ℝ≥0∞} (h : ∀ a, T₁ a ≤ T₂ a) :
    (⨆ (𝒬 : ℕ → Option α) (_ : P 𝒬), eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 T₁) ≤
      ⨆ (𝒬 : ℕ → Option α) (_ : P 𝒬), eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 T₂ :=
  iSup₂_mono fun 𝒬 _ ↦ eLpSeqNorm_mono q fun n ↦ by cases 𝒬 n <;> simp [h]

private lemma iSup_option_const_mul {α : Type*} {P : (ℕ → Option α) → Prop} {q c : ℝ≥0∞}
    {T₁ T₂ : α → ℝ≥0∞} (h : ∀ a, T₁ a = c * T₂ a) :
    (⨆ (𝒬 : ℕ → Option α) (_ : P 𝒬), eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 T₁) =
      c * ⨆ (𝒬 : ℕ → Option α) (_ : P 𝒬), eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 T₂ := by
  simp_rw [ENNReal.mul_iSup]
  refine iSup_congr fun 𝒬 ↦ iSup_congr fun _ ↦ ?_
  have hfun : (fun n ↦ (𝒬 n).elim 0 T₁) = fun n ↦ c * (𝒬 n).elim 0 T₂ :=
    funext fun n ↦ by cases 𝒬 n <;> simp [h]
  rw [hfun, eLpSeqNorm_const_mul]

private lemma iSup_option_add_le {α : Type*} {P : (ℕ → Option α) → Prop} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {T T₁ T₂ : α → ℝ≥0∞} (h : ∀ a, T a ≤ T₁ a + T₂ a) :
    (⨆ (𝒬 : ℕ → Option α) (_ : P 𝒬), eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 T) ≤
      (⨆ (𝒬 : ℕ → Option α) (_ : P 𝒬), eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 T₁) +
      (⨆ (𝒬 : ℕ → Option α) (_ : P 𝒬), eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 T₂) :=
  iSup₂_le fun 𝒬 h𝒬 ↦
    ((eLpSeqNorm_mono q fun n ↦ by cases 𝒬 n <;> simp [h]).trans (eLpSeqNorm_add_le hq _ _)).trans
      (add_le_add (le_iSup₂_of_le 𝒬 h𝒬 le_rfl) (le_iSup₂_of_le 𝒬 h𝒬 le_rfl))

private lemma iSup_option_congr {α : Type*} {P : (ℕ → Option α) → Prop} {q : ℝ≥0∞}
    {T₁ T₂ : α → ℝ≥0∞} (h : ∀ a, T₁ a = T₂ a) :
    (⨆ (𝒬 : ℕ → Option α) (_ : P 𝒬), eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 T₁) =
      ⨆ (𝒬 : ℕ → Option α) (_ : P 𝒬), eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 T₂ :=
  iSup_congr fun 𝒬 ↦ iSup_congr fun _ ↦ congrArg (eLpSeqNorm q) <| funext fun n ↦ by
    cases 𝒬 n with
    | none => rfl
    | some q₀ => exact h q₀

private lemma iSup_option_top_eq {α : Type*} {P : (ℕ → Option α) → Prop} (T : α → ℝ≥0∞)
    (hsingle : ∀ a : α, P fun n ↦ if n = 0 then some a else none) :
    (⨆ (𝒬 : ℕ → Option α) (_ : P 𝒬), eLpSeqNorm ∞ fun n ↦ (𝒬 n).elim 0 T) = ⨆ a, T a := by
  refine le_antisymm (iSup₂_le fun 𝒬 _ ↦ ?_) (iSup_le fun a ↦ ?_)
  · rw [eLpSeqNorm_top]
    exact iSup_le fun n ↦ by cases h : 𝒬 n with | none => simp | some a => simpa using le_iSup T a
  · refine le_iSup₂_of_le (fun n ↦ if n = 0 then some a else none) (hsingle a) ?_
    rw [eLpSeqNorm_top]
    exact le_trans (by simp) (le_iSup (fun n : ℕ ↦ (if n = 0 then some a else none).elim 0 T) 0)

private lemma half_le_one_ennreal : (1 / 2 : ℝ≥0∞) ≤ 1 := by
  rw [one_div]; exact ENNReal.inv_le_one.2 one_le_two

private lemma eq_of_ae_mono [ENorm F] {Φ : ((ι → ℝ) → F) → ℝ≥0∞}
    (hΦ : ∀ {f g}, (∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) → Φ f ≤ Φ g) {f g} (h : f =ᵐ[volume] g) :
    Φ f = Φ g :=
  le_antisymm (hΦ <| h.mono fun _ hy ↦ by rw [hy]) (hΦ <| h.mono fun _ hy ↦ by rw [hy])

section DensityBridges

variable [ENorm F]

/-- `eSparseRMTNormCube` equals `eSparseRMTNormCubeMeasure` of `volume.withDensity (‖f ·‖ₑ)`. -/
theorem eSparseRMTNormCube_eq_measure (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (f : (ι → ℝ) → F) :
    eSparseRMTNormCube c L p q α f =
      eSparseRMTNormCubeMeasure c L p q α (volume.withDensity fun y ↦ ‖f y‖ₑ) :=
  iSup_option_congr fun q₀ ↦
    rmtTerm_eq_rmtTermMeasure p α (measurableSet_dyadicSubcubeOfIdx c L q₀) f

/-- `eRMTNormCube` equals `eRMTNormCubeMeasure` of `volume.withDensity (‖f ·‖ₑ)`. -/
theorem eRMTNormCube_eq_measure (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ) (f : (ι → ℝ) → F) :
    eRMTNormCube c L p q α f =
      eRMTNormCubeMeasure c L p q α (volume.withDensity fun y ↦ ‖f y‖ₑ) :=
  iSup_option_congr fun q₀ ↦
    rmtTerm_eq_rmtTermMeasure p α (measurableSet_dyadicSubcubeOfIdx c L q₀) f

/-- `eLogMorreyNormCube` equals `eLogMorreyNormCubeMeasure` of `volume.withDensity (‖f ·‖ₑ)`. -/
theorem eLogMorreyNormCube_eq_measure (c : ι → ℝ) (L p α : ℝ) (f : (ι → ℝ) → F) :
    eLogMorreyNormCube c L p α f =
      eLogMorreyNormCubeMeasure c L p α (volume.withDensity fun y ↦ ‖f y‖ₑ) :=
  iSup_congr fun q₀ ↦ rmtTerm_eq_rmtTermMeasure p α (measurableSet_dyadicSubcubeOfIdx c L q₀) f

/-- `eSparseRMTNorm` equals `eSparseRMTNormMeasure` of `volume.withDensity (‖f ·‖ₑ)`. -/
theorem eSparseRMTNorm_eq_measure (p : ℝ) (q : ℝ≥0∞) (α : ℝ) (f : (ι → ℝ) → F) :
    eSparseRMTNorm p q α f =
      eSparseRMTNormMeasure p q α (volume.withDensity fun y ↦ ‖f y‖ₑ) :=
  iSup_option_congr fun q₀ ↦ rmtTerm_eq_rmtTermMeasure p α (measurableSet_dyadicCubeOfIdx q₀) f

/-- `eRMTNorm` equals `eRMTNormMeasure` of `volume.withDensity (‖f ·‖ₑ)`. -/
theorem eRMTNorm_eq_measure (p : ℝ) (q : ℝ≥0∞) (α : ℝ) (f : (ι → ℝ) → F) :
    eRMTNorm p q α f = eRMTNormMeasure p q α (volume.withDensity fun y ↦ ‖f y‖ₑ) :=
  iSup_option_congr fun q₀ ↦ rmtTerm_eq_rmtTermMeasure p α (measurableSet_dyadicCubeOfIdx q₀) f

/-- `eLogMorreyNorm` equals `eLogMorreyNormMeasure` of `volume.withDensity (‖f ·‖ₑ)`. -/
theorem eLogMorreyNorm_eq_measure (p α : ℝ) (f : (ι → ℝ) → F) :
    eLogMorreyNorm p α f = eLogMorreyNormMeasure p α (volume.withDensity fun y ↦ ‖f y‖ₑ) :=
  iSup_congr fun q₀ ↦ rmtTerm_eq_rmtTermMeasure p α (measurableSet_dyadicCubeOfIdx q₀) f

end DensityBridges

section ZeroAPI
variable [TopologicalSpace F] [ESeminormedAddMonoid F]

@[simp] theorem eSparseRMTNormCube_zero (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ) :
    eSparseRMTNormCube c L p q α (0 : (ι → ℝ) → F) = 0 := iSup_option_zero fun _ ↦ rmtTerm_zero ..

@[simp] theorem eRMTNormCube_zero (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ) :
    eRMTNormCube c L p q α (0 : (ι → ℝ) → F) = 0 := iSup_option_zero fun _ ↦ rmtTerm_zero ..

@[simp] theorem eCongruentRMTNormCube_zero (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ) :
    eCongruentRMTNormCube c L p q α (0 : (ι → ℝ) → F) = 0 := by simp [eCongruentRMTNormCube]

@[simp] theorem eLogMorreyNormCube_zero (c : ι → ℝ) (L p α : ℝ) :
    eLogMorreyNormCube c L p α (0 : (ι → ℝ) → F) = 0 := by simp [eLogMorreyNormCube]

@[simp] theorem eSparseRMTNorm_zero (p : ℝ) (q : ℝ≥0∞) (α : ℝ) :
    eSparseRMTNorm p q α (0 : (ι → ℝ) → F) = 0 := iSup_option_zero fun _ ↦ rmtTerm_zero ..

@[simp] theorem eRMTNorm_zero (p : ℝ) (q : ℝ≥0∞) (α : ℝ) :
    eRMTNorm p q α (0 : (ι → ℝ) → F) = 0 := iSup_option_zero fun _ ↦ rmtTerm_zero ..

@[simp] theorem eCongruentRMTNorm_zero (p : ℝ) (q : ℝ≥0∞) (α : ℝ) :
    eCongruentRMTNorm p q α (0 : (ι → ℝ) → F) = 0 := by simp [eCongruentRMTNorm]

@[simp] theorem eLogMorreyNorm_zero (p α : ℝ) :
    eLogMorreyNorm p α (0 : (ι → ℝ) → F) = 0 := by simp [eLogMorreyNorm]
end ZeroAPI

section MonoCongrAPI
variable [ENorm F] (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ)

theorem eSparseRMTNormCube_mono_ae {f g : (ι → ℝ) → F} (h : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eSparseRMTNormCube c L p q α f ≤ eSparseRMTNormCube c L p q α g :=
  iSup_option_mono fun _ ↦ rmtTerm_mono_ae p α _ h

theorem eRMTNormCube_mono_ae {f g : (ι → ℝ) → F} (h : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eRMTNormCube c L p q α f ≤ eRMTNormCube c L p q α g :=
  iSup_option_mono fun _ ↦ rmtTerm_mono_ae p α _ h

theorem eCongruentRMTNormCube_mono_ae {f g : (ι → ℝ) → F} (h : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eCongruentRMTNormCube c L p q α f ≤ eCongruentRMTNormCube c L p q α g :=
  iSup_mono fun k ↦ eLpSeqNorm_mono q fun m ↦ rmtTerm_mono_ae p α (dyadicSubcube c L k m) h

theorem eLogMorreyNormCube_mono_ae {f g : (ι → ℝ) → F} (h : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eLogMorreyNormCube c L p α f ≤ eLogMorreyNormCube c L p α g :=
  iSup_mono fun _ ↦ rmtTerm_mono_ae p α _ h

theorem eSparseRMTNorm_mono_ae {f g : (ι → ℝ) → F} (h : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eSparseRMTNorm p q α f ≤ eSparseRMTNorm p q α g :=
  iSup_option_mono fun _ ↦ rmtTerm_mono_ae p α _ h

theorem eRMTNorm_mono_ae {f g : (ι → ℝ) → F} (h : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eRMTNorm p q α f ≤ eRMTNorm p q α g := iSup_option_mono fun _ ↦ rmtTerm_mono_ae p α _ h

theorem eCongruentRMTNorm_mono_ae {f g : (ι → ℝ) → F} (h : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eCongruentRMTNorm p q α f ≤ eCongruentRMTNorm p q α g :=
  iSup_mono fun k ↦ eLpSeqNorm_mono q fun m ↦ rmtTerm_mono_ae p α (dyadicCubeOfIdx (k, m)) h

theorem eLogMorreyNorm_mono_ae {f g : (ι → ℝ) → F} (h : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eLogMorreyNorm p α f ≤ eLogMorreyNorm p α g := iSup_mono fun _ ↦ rmtTerm_mono_ae p α _ h

theorem eSparseRMTNormCube_congr_ae {f g : (ι → ℝ) → F} (h : f =ᵐ[volume] g) :
    eSparseRMTNormCube c L p q α f = eSparseRMTNormCube c L p q α g :=
  eq_of_ae_mono (eSparseRMTNormCube_mono_ae c L p q α) h

theorem eRMTNormCube_congr_ae {f g : (ι → ℝ) → F} (h : f =ᵐ[volume] g) :
    eRMTNormCube c L p q α f = eRMTNormCube c L p q α g :=
  eq_of_ae_mono (eRMTNormCube_mono_ae c L p q α) h

theorem eCongruentRMTNormCube_congr_ae {f g : (ι → ℝ) → F} (h : f =ᵐ[volume] g) :
    eCongruentRMTNormCube c L p q α f = eCongruentRMTNormCube c L p q α g :=
  eq_of_ae_mono (eCongruentRMTNormCube_mono_ae c L p q α) h

theorem eLogMorreyNormCube_congr_ae {f g : (ι → ℝ) → F} (h : f =ᵐ[volume] g) :
    eLogMorreyNormCube c L p α f = eLogMorreyNormCube c L p α g :=
  eq_of_ae_mono (eLogMorreyNormCube_mono_ae c L p α) h

theorem eSparseRMTNorm_congr_ae {f g : (ι → ℝ) → F} (h : f =ᵐ[volume] g) :
    eSparseRMTNorm p q α f = eSparseRMTNorm p q α g :=
  eq_of_ae_mono (eSparseRMTNorm_mono_ae p q α) h

theorem eRMTNorm_congr_ae {f g : (ι → ℝ) → F} (h : f =ᵐ[volume] g) :
    eRMTNorm p q α f = eRMTNorm p q α g := eq_of_ae_mono (eRMTNorm_mono_ae p q α) h

theorem eCongruentRMTNorm_congr_ae {f g : (ι → ℝ) → F} (h : f =ᵐ[volume] g) :
    eCongruentRMTNorm p q α f = eCongruentRMTNorm p q α g :=
  eq_of_ae_mono (eCongruentRMTNorm_mono_ae p q α) h

theorem eLogMorreyNorm_congr_ae {f g : (ι → ℝ) → F} (h : f =ᵐ[volume] g) :
    eLogMorreyNorm p α f = eLogMorreyNorm p α g := eq_of_ae_mono (eLogMorreyNorm_mono_ae p α) h
end MonoCongrAPI

section HomogeneityAPI
variable {𝕜 : Type*} [NormedRing 𝕜] [SeminormedAddCommGroup F] [Module 𝕜 F] [NormSMulClass 𝕜 F]

theorem eSparseRMTNormCube_const_smul (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ) (a : 𝕜)
    (f : (ι → ℝ) → F) :
    eSparseRMTNormCube c L p q α (a • f) = ‖a‖ₑ * eSparseRMTNormCube c L p q α f :=
  iSup_option_const_mul fun _ ↦ rmtTerm_const_smul p α _ a f

theorem eRMTNormCube_const_smul (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ) (a : 𝕜)
    (f : (ι → ℝ) → F) : eRMTNormCube c L p q α (a • f) = ‖a‖ₑ * eRMTNormCube c L p q α f :=
  iSup_option_const_mul fun _ ↦ rmtTerm_const_smul p α _ a f

theorem eCongruentRMTNormCube_const_smul (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ) (a : 𝕜)
    (f : (ι → ℝ) → F) :
    eCongruentRMTNormCube c L p q α (a • f) = ‖a‖ₑ * eCongruentRMTNormCube c L p q α f := by
  simp only [eCongruentRMTNormCube, ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ by simp_rw [rmtTerm_const_smul]; exact eLpSeqNorm_const_mul q ‖a‖ₑ _

theorem eLogMorreyNormCube_const_smul (c : ι → ℝ) (L p α : ℝ) (a : 𝕜) (f : (ι → ℝ) → F) :
    eLogMorreyNormCube c L p α (a • f) = ‖a‖ₑ * eLogMorreyNormCube c L p α f := by
  simp [eLogMorreyNormCube, ENNReal.mul_iSup, rmtTerm_const_smul]

theorem eSparseRMTNorm_const_smul (p : ℝ) (q : ℝ≥0∞) (α : ℝ) (a : 𝕜) (f : (ι → ℝ) → F) :
    eSparseRMTNorm p q α (a • f) = ‖a‖ₑ * eSparseRMTNorm p q α f :=
  iSup_option_const_mul fun _ ↦ rmtTerm_const_smul p α _ a f

theorem eRMTNorm_const_smul (p : ℝ) (q : ℝ≥0∞) (α : ℝ) (a : 𝕜) (f : (ι → ℝ) → F) :
    eRMTNorm p q α (a • f) = ‖a‖ₑ * eRMTNorm p q α f :=
  iSup_option_const_mul fun _ ↦ rmtTerm_const_smul p α _ a f

theorem eCongruentRMTNorm_const_smul (p : ℝ) (q : ℝ≥0∞) (α : ℝ) (a : 𝕜) (f : (ι → ℝ) → F) :
    eCongruentRMTNorm p q α (a • f) = ‖a‖ₑ * eCongruentRMTNorm p q α f := by
  simp only [eCongruentRMTNorm, ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ by simp_rw [rmtTerm_const_smul]; exact eLpSeqNorm_const_mul q ‖a‖ₑ _

theorem eLogMorreyNorm_const_smul (p α : ℝ) (a : 𝕜) (f : (ι → ℝ) → F) :
    eLogMorreyNorm p α (a • f) = ‖a‖ₑ * eLogMorreyNorm p α f := by
  simp [eLogMorreyNorm, ENNReal.mul_iSup, rmtTerm_const_smul]
end HomogeneityAPI

section SubadditivityAPI
variable [TopologicalSpace F] [ESeminormedAddMonoid F]

/-- Minkowski subadditivity of `eSparseRMTNormCube` for `1 ≤ q`. -/
theorem eSparseRMTNormCube_add_le (c : ι → ℝ) (L p : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (α : ℝ)
    {f g : (ι → ℝ) → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) :
    eSparseRMTNormCube c L p q α (f + g) ≤
      eSparseRMTNormCube c L p q α f + eSparseRMTNormCube c L p q α g :=
  iSup_option_add_le hq fun _ ↦ rmtTerm_add_le p α _ hf

/-- Minkowski subadditivity of `eRMTNormCube` for `1 ≤ q`. -/
theorem eRMTNormCube_add_le (c : ι → ℝ) (L p : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (α : ℝ)
    {f g : (ι → ℝ) → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) :
    eRMTNormCube c L p q α (f + g) ≤ eRMTNormCube c L p q α f + eRMTNormCube c L p q α g :=
  iSup_option_add_le hq fun _ ↦ rmtTerm_add_le p α _ hf

/-- Minkowski subadditivity of `eCongruentRMTNormCube` for `1 ≤ q`. -/
theorem eCongruentRMTNormCube_add_le (c : ι → ℝ) (L p : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (α : ℝ)
    {f g : (ι → ℝ) → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) :
    eCongruentRMTNormCube c L p q α (f + g) ≤
      eCongruentRMTNormCube c L p q α f + eCongruentRMTNormCube c L p q α g :=
  iSup_le fun k ↦ ((eLpSeqNorm_mono q fun m : ι → Fin (2 ^ k) ↦
    rmtTerm_add_le p α (dyadicSubcube c L k m) hf (g := g)).trans
      (eLpSeqNorm_add_le hq _ _)).trans <|
    add_le_add (le_iSup (fun j : ℕ ↦ eLpSeqNorm q fun m : ι → Fin (2 ^ j) ↦
      rmtTerm p α (dyadicSubcube c L j m) f) k)
      (le_iSup (fun j : ℕ ↦ eLpSeqNorm q fun m : ι → Fin (2 ^ j) ↦
        rmtTerm p α (dyadicSubcube c L j m) g) k)

/-- Subadditivity of `eLogMorreyNormCube`. -/
theorem eLogMorreyNormCube_add_le (c : ι → ℝ) (L p α : ℝ) {f g : (ι → ℝ) → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) :
    eLogMorreyNormCube c L p α (f + g) ≤
      eLogMorreyNormCube c L p α f + eLogMorreyNormCube c L p α g :=
  iSup_le fun q₀ ↦ (rmtTerm_add_le p α _ hf).trans <|
    add_le_add (le_iSup (fun q₁ ↦ rmtTerm p α (dyadicSubcubeOfIdx c L q₁) f) q₀)
      (le_iSup (fun q₁ ↦ rmtTerm p α (dyadicSubcubeOfIdx c L q₁) g) q₀)

/-- Minkowski subadditivity of `eSparseRMTNorm` for `1 ≤ q`. -/
theorem eSparseRMTNorm_add_le (p : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (α : ℝ) {f g : (ι → ℝ) → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) :
    eSparseRMTNorm p q α (f + g) ≤ eSparseRMTNorm p q α f + eSparseRMTNorm p q α g :=
  iSup_option_add_le hq fun _ ↦ rmtTerm_add_le p α _ hf

/-- Minkowski subadditivity of `eRMTNorm` for `1 ≤ q`. -/
theorem eRMTNorm_add_le (p : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (α : ℝ) {f g : (ι → ℝ) → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) :
    eRMTNorm p q α (f + g) ≤ eRMTNorm p q α f + eRMTNorm p q α g :=
  iSup_option_add_le hq fun _ ↦ rmtTerm_add_le p α _ hf

/-- Minkowski subadditivity of `eCongruentRMTNorm` for `1 ≤ q`. -/
theorem eCongruentRMTNorm_add_le (p : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (α : ℝ) {f g : (ι → ℝ) → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) :
    eCongruentRMTNorm p q α (f + g) ≤
      eCongruentRMTNorm p q α f + eCongruentRMTNorm p q α g :=
  iSup_le fun k ↦ ((eLpSeqNorm_mono q fun m : ι → ℤ ↦
    rmtTerm_add_le p α (dyadicCubeOfIdx (k, m)) hf (g := g)).trans
      (eLpSeqNorm_add_le hq _ _)).trans <|
    add_le_add (le_iSup (fun j : ℤ ↦ eLpSeqNorm q fun m : ι → ℤ ↦
      rmtTerm p α (dyadicCubeOfIdx (j, m)) f) k)
      (le_iSup (fun j : ℤ ↦ eLpSeqNorm q fun m : ι → ℤ ↦
        rmtTerm p α (dyadicCubeOfIdx (j, m)) g) k)

/-- Subadditivity of `eLogMorreyNorm`. -/
theorem eLogMorreyNorm_add_le (p α : ℝ) {f g : (ι → ℝ) → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) :
    eLogMorreyNorm p α (f + g) ≤ eLogMorreyNorm p α f + eLogMorreyNorm p α g :=
  iSup_le fun q₀ ↦ (rmtTerm_add_le p α _ hf).trans <|
    add_le_add (le_iSup (fun q₁ ↦ rmtTerm p α (dyadicCubeOfIdx q₁) f) q₀)
      (le_iSup (fun q₁ ↦ rmtTerm p α (dyadicCubeOfIdx q₁) g) q₀)
end SubadditivityAPI

section MeasureAPI

@[simp] theorem eSparseRMTNormCubeMeasure_zero (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ) :
    eSparseRMTNormCubeMeasure c L p q α (0 : Measure (ι → ℝ)) = 0 :=
  iSup_option_zero fun _ ↦ rmtTermMeasure_zero ..

@[simp] theorem eRMTNormCubeMeasure_zero (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ) :
    eRMTNormCubeMeasure c L p q α (0 : Measure (ι → ℝ)) = 0 :=
  iSup_option_zero fun _ ↦ rmtTermMeasure_zero ..

@[simp] theorem eLogMorreyNormCubeMeasure_zero (c : ι → ℝ) (L p α : ℝ) :
    eLogMorreyNormCubeMeasure c L p α (0 : Measure (ι → ℝ)) = 0 := by
  simp [eLogMorreyNormCubeMeasure]

@[simp] theorem eSparseRMTNormMeasure_zero (p : ℝ) (q : ℝ≥0∞) (α : ℝ) :
    eSparseRMTNormMeasure p q α (0 : Measure (ι → ℝ)) = 0 :=
  iSup_option_zero fun _ ↦ rmtTermMeasure_zero ..

@[simp] theorem eRMTNormMeasure_zero (p : ℝ) (q : ℝ≥0∞) (α : ℝ) :
    eRMTNormMeasure p q α (0 : Measure (ι → ℝ)) = 0 :=
  iSup_option_zero fun _ ↦ rmtTermMeasure_zero ..

@[simp] theorem eLogMorreyNormMeasure_zero (p α : ℝ) :
    eLogMorreyNormMeasure p α (0 : Measure (ι → ℝ)) = 0 := by simp [eLogMorreyNormMeasure]

theorem eSparseRMTNormCubeMeasure_mono (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    {μ ν : Measure (ι → ℝ)} (h : μ ≤ ν) :
    eSparseRMTNormCubeMeasure c L p q α μ ≤ eSparseRMTNormCubeMeasure c L p q α ν :=
  iSup_option_mono fun _ ↦ rmtTermMeasure_mono p α _ h

theorem eRMTNormCubeMeasure_mono (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    {μ ν : Measure (ι → ℝ)} (h : μ ≤ ν) :
    eRMTNormCubeMeasure c L p q α μ ≤ eRMTNormCubeMeasure c L p q α ν :=
  iSup_option_mono fun _ ↦ rmtTermMeasure_mono p α _ h

theorem eLogMorreyNormCubeMeasure_mono (c : ι → ℝ) (L p α : ℝ)
    {μ ν : Measure (ι → ℝ)} (h : μ ≤ ν) :
    eLogMorreyNormCubeMeasure c L p α μ ≤ eLogMorreyNormCubeMeasure c L p α ν :=
  iSup_mono fun _ ↦ rmtTermMeasure_mono p α _ h

theorem eSparseRMTNormMeasure_mono (p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    {μ ν : Measure (ι → ℝ)} (h : μ ≤ ν) :
    eSparseRMTNormMeasure p q α μ ≤ eSparseRMTNormMeasure p q α ν :=
  iSup_option_mono fun _ ↦ rmtTermMeasure_mono p α _ h

theorem eRMTNormMeasure_mono (p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    {μ ν : Measure (ι → ℝ)} (h : μ ≤ ν) :
    eRMTNormMeasure p q α μ ≤ eRMTNormMeasure p q α ν :=
  iSup_option_mono fun _ ↦ rmtTermMeasure_mono p α _ h

theorem eLogMorreyNormMeasure_mono (p α : ℝ) {μ ν : Measure (ι → ℝ)} (h : μ ≤ ν) :
    eLogMorreyNormMeasure p α μ ≤ eLogMorreyNormMeasure p α ν :=
  iSup_mono fun _ ↦ rmtTermMeasure_mono p α _ h

theorem eSparseRMTNormCubeMeasure_smul (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ) (r : ℝ≥0∞)
    (μ : Measure (ι → ℝ)) :
    eSparseRMTNormCubeMeasure c L p q α (r • μ) = r * eSparseRMTNormCubeMeasure c L p q α μ :=
  iSup_option_const_mul fun _ ↦ rmtTermMeasure_smul p α _ r μ

theorem eRMTNormCubeMeasure_smul (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ) (r : ℝ≥0∞)
    (μ : Measure (ι → ℝ)) :
    eRMTNormCubeMeasure c L p q α (r • μ) = r * eRMTNormCubeMeasure c L p q α μ :=
  iSup_option_const_mul fun _ ↦ rmtTermMeasure_smul p α _ r μ

theorem eLogMorreyNormCubeMeasure_smul (c : ι → ℝ) (L p α : ℝ) (r : ℝ≥0∞)
    (μ : Measure (ι → ℝ)) :
    eLogMorreyNormCubeMeasure c L p α (r • μ) = r * eLogMorreyNormCubeMeasure c L p α μ := by
  simp [eLogMorreyNormCubeMeasure, ENNReal.mul_iSup, rmtTermMeasure_smul]

theorem eSparseRMTNormMeasure_smul (p : ℝ) (q : ℝ≥0∞) (α : ℝ) (r : ℝ≥0∞)
    (μ : Measure (ι → ℝ)) :
    eSparseRMTNormMeasure p q α (r • μ) = r * eSparseRMTNormMeasure p q α μ :=
  iSup_option_const_mul fun _ ↦ rmtTermMeasure_smul p α _ r μ

theorem eRMTNormMeasure_smul (p : ℝ) (q : ℝ≥0∞) (α : ℝ) (r : ℝ≥0∞) (μ : Measure (ι → ℝ)) :
    eRMTNormMeasure p q α (r • μ) = r * eRMTNormMeasure p q α μ :=
  iSup_option_const_mul fun _ ↦ rmtTermMeasure_smul p α _ r μ

theorem eLogMorreyNormMeasure_smul (p α : ℝ) (r : ℝ≥0∞) (μ : Measure (ι → ℝ)) :
    eLogMorreyNormMeasure p α (r • μ) = r * eLogMorreyNormMeasure p α μ := by
  simp [eLogMorreyNormMeasure, ENNReal.mul_iSup, rmtTermMeasure_smul]

theorem eSparseRMTNormCubeMeasure_add_le (c : ι → ℝ) (L p : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (α : ℝ)
    (μ ν : Measure (ι → ℝ)) :
    eSparseRMTNormCubeMeasure c L p q α (μ + ν) ≤
      eSparseRMTNormCubeMeasure c L p q α μ + eSparseRMTNormCubeMeasure c L p q α ν :=
  iSup_option_add_le hq fun _ ↦ (rmtTermMeasure_add p α _ μ ν).le

theorem eRMTNormCubeMeasure_add_le (c : ι → ℝ) (L p : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (α : ℝ)
    (μ ν : Measure (ι → ℝ)) :
    eRMTNormCubeMeasure c L p q α (μ + ν) ≤
      eRMTNormCubeMeasure c L p q α μ + eRMTNormCubeMeasure c L p q α ν :=
  iSup_option_add_le hq fun _ ↦ (rmtTermMeasure_add p α _ μ ν).le

theorem eLogMorreyNormCubeMeasure_add_le (c : ι → ℝ) (L p α : ℝ) (μ ν : Measure (ι → ℝ)) :
    eLogMorreyNormCubeMeasure c L p α (μ + ν) ≤
      eLogMorreyNormCubeMeasure c L p α μ + eLogMorreyNormCubeMeasure c L p α ν :=
  iSup_le fun q₀ ↦ (rmtTermMeasure_add p α _ μ ν).le.trans <|
    add_le_add (le_iSup (fun q₁ ↦ rmtTermMeasure p α (dyadicSubcubeOfIdx c L q₁) μ) q₀)
      (le_iSup (fun q₁ ↦ rmtTermMeasure p α (dyadicSubcubeOfIdx c L q₁) ν) q₀)

theorem eSparseRMTNormMeasure_add_le (p : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (α : ℝ)
    (μ ν : Measure (ι → ℝ)) :
    eSparseRMTNormMeasure p q α (μ + ν) ≤
      eSparseRMTNormMeasure p q α μ + eSparseRMTNormMeasure p q α ν :=
  iSup_option_add_le hq fun _ ↦ (rmtTermMeasure_add p α _ μ ν).le

theorem eRMTNormMeasure_add_le (p : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (α : ℝ)
    (μ ν : Measure (ι → ℝ)) :
    eRMTNormMeasure p q α (μ + ν) ≤ eRMTNormMeasure p q α μ + eRMTNormMeasure p q α ν :=
  iSup_option_add_le hq fun _ ↦ (rmtTermMeasure_add p α _ μ ν).le

theorem eLogMorreyNormMeasure_add_le (p α : ℝ) (μ ν : Measure (ι → ℝ)) :
    eLogMorreyNormMeasure p α (μ + ν) ≤
      eLogMorreyNormMeasure p α μ + eLogMorreyNormMeasure p α ν :=
  iSup_le fun q₀ ↦ (rmtTermMeasure_add p α _ μ ν).le.trans <|
    add_le_add (le_iSup (fun q₁ ↦ rmtTermMeasure p α (dyadicCubeOfIdx q₁) μ) q₀)
      (le_iSup (fun q₁ ↦ rmtTermMeasure p α (dyadicCubeOfIdx q₁) ν) q₀)
end MeasureAPI

/-! ### Section 5: Ordering, Coincidence at `q = ∞`, and Sparse-Family Bounds -/

section Comparisons

private lemma eLpSeqNorm_option_encoding {I α : Type*} {q : ℝ≥0∞} {T : α → ℝ≥0∞} {g : I → α}
    {𝒬 : ℕ → Option α}
    (htsum : ∀ F : α → ℝ≥0∞, (∑' n, (𝒬 n).elim 0 F) = ∑' i, F (g i))
    (hiSup : ∀ F : α → ℝ≥0∞, (⨆ n, (𝒬 n).elim 0 F) = ⨆ i, F (g i)) :
    eLpSeqNorm q (fun i ↦ T (g i)) = eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 T := by
  by_cases hq₀ : q = 0; · simp [hq₀]
  by_cases hq : q = ∞; · rw [hq, eLpSeqNorm_top, eLpSeqNorm_top, hiSup]
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq
  rw [eLpSeqNorm_of_pos_of_ne_top hq₀ hq, eLpSeqNorm_of_pos_of_ne_top hq₀ hq]
  have hfun : (fun n ↦ ((𝒬 n).elim 0 T) ^ q.toReal) = fun n ↦ (𝒬 n).elim 0 fun a ↦ T a ^ q.toReal :=
    funext fun n ↦ by cases 𝒬 n <;> simp [ENNReal.zero_rpow_of_pos hr]
  rw [hfun, htsum]

/-- The congruent RMT seminorm is bounded above by the RMT seminorm on `axisCube c L`. -/
theorem eCongruentRMTNormCube_le_eRMTNormCube [ENorm F] (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (f : (ι → ℝ) → F) : eCongruentRMTNormCube c L p q α f ≤ eRMTNormCube c L p q α f := by
  refine iSup_le fun k ↦ ?_
  obtain ⟨𝒬, htsum, hiSup, _, hpack⟩ :=
    exists_option_encoding (ι := ι) (fun m : ι → Fin (2 ^ k) ↦ (⟨k, m⟩ : DyadicSubcubeIdx ι))
  refine le_iSup₂_of_le 𝒬 ((isPackingSubcubeFamily_iff c L 𝒬).2 <|
    hpack (dyadicSubcubeOfIdx c L) (pairwise_disjoint_dyadicSubcube c L k)) ?_
  exact (eLpSeqNorm_option_encoding (T := fun q₀ ↦ rmtTerm p α (dyadicSubcubeOfIdx c L q₀) f)
    htsum hiSup).le

/-- Every packing is `1 / 2`-sparse, so `eRMTNormCube ≤ eSparseRMTNormCube`. -/
theorem eRMTNormCube_le_eSparseRMTNormCube [ENorm F] (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (f : (ι → ℝ) → F) : eRMTNormCube c L p q α f ≤ eSparseRMTNormCube c L p q α f :=
  iSup₂_le fun 𝒬 h𝒬 ↦ le_iSup₂_of_le 𝒬 (h𝒬.isSparse half_le_one_ennreal) le_rfl

/-- The whole-space congruent RMT seminorm is bounded above by the RMT seminorm. -/
theorem eCongruentRMTNorm_le_eRMTNorm [ENorm F] (p : ℝ) (q : ℝ≥0∞) (α : ℝ) (f : (ι → ℝ) → F) :
    eCongruentRMTNorm p q α f ≤ eRMTNorm p q α f := by
  refine iSup_le fun k ↦ ?_
  obtain ⟨𝒬, htsum, hiSup, _, hpack⟩ :=
    exists_option_encoding (ι := ι) (fun m : ι → ℤ ↦ ((k, m) : DyadicCubeIdx ι))
  have hdisj : Pairwise (Disjoint on fun m : ι → ℤ ↦ dyadicCubeOfIdx (k, m)) := fun m₁ m₂ hne ↦ by
    simpa [dyadicCubeOfIdx_mk] using (TauCeti.disjoint_dyadicCube (k := k)).2 hne
  refine le_iSup₂_of_le 𝒬 ((isPackingDyadicFamily_iff 𝒬).2 <| hpack dyadicCubeOfIdx hdisj) ?_
  exact (eLpSeqNorm_option_encoding (T := fun q₀ ↦ rmtTerm p α (dyadicCubeOfIdx q₀) f)
    htsum hiSup).le

/-- On `ι → ℝ`, `eRMTNorm ≤ eSparseRMTNorm`. -/
theorem eRMTNorm_le_eSparseRMTNorm [ENorm F] (p : ℝ) (q : ℝ≥0∞) (α : ℝ) (f : (ι → ℝ) → F) :
    eRMTNorm p q α f ≤ eSparseRMTNorm p q α f :=
  iSup₂_le fun 𝒬 h𝒬 ↦ le_iSup₂_of_le 𝒬 (h𝒬.isSparse half_le_one_ennreal) le_rfl

/-- Measure version of `eRMTNormCube_le_eSparseRMTNormCube`. -/
theorem eRMTNormCubeMeasure_le_eSparseRMTNormCubeMeasure (c : ι → ℝ) (L p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (μ : Measure (ι → ℝ)) :
    eRMTNormCubeMeasure c L p q α μ ≤ eSparseRMTNormCubeMeasure c L p q α μ :=
  iSup₂_le fun 𝒬 h𝒬 ↦ le_iSup₂_of_le 𝒬 (h𝒬.isSparse half_le_one_ennreal) le_rfl

/-- Measure version of `eRMTNorm_le_eSparseRMTNorm`. -/
theorem eRMTNormMeasure_le_eSparseRMTNormMeasure (p : ℝ) (q : ℝ≥0∞) (α : ℝ)
    (μ : Measure (ι → ℝ)) :
    eRMTNormMeasure p q α μ ≤ eSparseRMTNormMeasure p q α μ :=
  iSup₂_le fun 𝒬 h𝒬 ↦ le_iSup₂_of_le 𝒬 (h𝒬.isSparse half_le_one_ennreal) le_rfl

/-- At `q = ∞`, `eRMTNormCube` coincides with `eLogMorreyNormCube`. -/
theorem eRMTNormCube_top_eq_eLogMorreyNormCube [ENorm F] (c : ι → ℝ) (L p α : ℝ)
    (f : (ι → ℝ) → F) : eRMTNormCube c L p ∞ α f = eLogMorreyNormCube c L p α f :=
  iSup_option_top_eq _ fun q₀ ↦ isPackingSubcubeFamily_singleton c L q₀

/-- At `q = ∞`, `eSparseRMTNormCube` coincides with `eLogMorreyNormCube`. -/
theorem eSparseRMTNormCube_top_eq_eLogMorreyNormCube [ENorm F] (c : ι → ℝ) (L p α : ℝ)
    (f : (ι → ℝ) → F) : eSparseRMTNormCube c L p ∞ α f = eLogMorreyNormCube c L p α f :=
  iSup_option_top_eq _ fun q₀ ↦ isSparseSubcubeFamily_singleton c L half_le_one_ennreal q₀

/-- At `q = ∞`, `eCongruentRMTNormCube` coincides with `eLogMorreyNormCube`. -/
theorem eCongruentRMTNormCube_top_eq_eLogMorreyNormCube [ENorm F] (c : ι → ℝ) (L p α : ℝ)
    (f : (ι → ℝ) → F) : eCongruentRMTNormCube c L p ∞ α f = eLogMorreyNormCube c L p α f := by
  simp only [eCongruentRMTNormCube, eLogMorreyNormCube, eLpSeqNorm_top]
  exact iSup_sigma' fun k m ↦ rmtTerm p α (dyadicSubcube c L k m) f

/-- At `q = ∞`, `eRMTNorm` coincides with `eLogMorreyNorm`. -/
theorem eRMTNorm_top_eq_eLogMorreyNorm [ENorm F] (p α : ℝ) (f : (ι → ℝ) → F) :
    eRMTNorm p ∞ α f = eLogMorreyNorm p α f :=
  iSup_option_top_eq _ fun q₀ ↦ isPackingDyadicFamily_singleton q₀

/-- At `q = ∞`, `eSparseRMTNorm` coincides with `eLogMorreyNorm`. -/
theorem eSparseRMTNorm_top_eq_eLogMorreyNorm [ENorm F] (p α : ℝ) (f : (ι → ℝ) → F) :
    eSparseRMTNorm p ∞ α f = eLogMorreyNorm p α f :=
  iSup_option_top_eq _ fun q₀ ↦ isSparseDyadicFamily_singleton half_le_one_ennreal q₀

/-- At `q = ∞`, `eCongruentRMTNorm` coincides with `eLogMorreyNorm`. -/
theorem eCongruentRMTNorm_top_eq_eLogMorreyNorm [ENorm F] (p α : ℝ) (f : (ι → ℝ) → F) :
    eCongruentRMTNorm p ∞ α f = eLogMorreyNorm p α f := by
  simp only [eCongruentRMTNorm, eLogMorreyNorm, eLpSeqNorm_top]
  exact iSup_prod' fun k m ↦ rmtTerm p α (dyadicCubeOfIdx (k, m)) f

/-- Measure version of `eRMTNormCube_top_eq_eLogMorreyNormCube`. -/
theorem eRMTNormCubeMeasure_top_eq_eLogMorreyNormCubeMeasure (c : ι → ℝ) (L p α : ℝ)
    (μ : Measure (ι → ℝ)) :
    eRMTNormCubeMeasure c L p ∞ α μ = eLogMorreyNormCubeMeasure c L p α μ :=
  iSup_option_top_eq _ fun q₀ ↦ isPackingSubcubeFamily_singleton c L q₀

/-- Measure version of `eSparseRMTNormCube_top_eq_eLogMorreyNormCube`. -/
theorem eSparseRMTNormCubeMeasure_top_eq_eLogMorreyNormCubeMeasure (c : ι → ℝ) (L p α : ℝ)
    (μ : Measure (ι → ℝ)) :
    eSparseRMTNormCubeMeasure c L p ∞ α μ = eLogMorreyNormCubeMeasure c L p α μ :=
  iSup_option_top_eq _ fun q₀ ↦ isSparseSubcubeFamily_singleton c L half_le_one_ennreal q₀

/-- Measure version of `eRMTNorm_top_eq_eLogMorreyNorm`. -/
theorem eRMTNormMeasure_top_eq_eLogMorreyNormMeasure (p α : ℝ) (μ : Measure (ι → ℝ)) :
    eRMTNormMeasure p ∞ α μ = eLogMorreyNormMeasure p α μ :=
  iSup_option_top_eq _ fun q₀ ↦ isPackingDyadicFamily_singleton q₀

/-- Measure version of `eSparseRMTNorm_top_eq_eLogMorreyNorm`. -/
theorem eSparseRMTNormMeasure_top_eq_eLogMorreyNormMeasure (p α : ℝ) (μ : Measure (ι → ℝ)) :
    eSparseRMTNormMeasure p ∞ α μ = eLogMorreyNormMeasure p α μ :=
  iSup_option_top_eq _ fun q₀ ↦ isSparseDyadicFamily_singleton half_le_one_ennreal q₀

private lemma tsum_rpow_le_iSup_option {I α : Type*} [Countable I]
    {P : (ℕ → Option α) → Prop} {q : ℝ≥0∞} (hq₀ : q ≠ 0) (hq : q ≠ ∞) (T : α → ℝ≥0∞) (g : I → α)
    (hP : ∀ 𝒬 : ℕ → Option α,
      (∀ F : α → ℝ≥0∞, (∑' n, (𝒬 n).elim 0 F) = ∑' i, F (g i)) →
      (∀ (η : ℝ≥0∞) (Q : α → Set (ι → ℝ)),
        IsSparseSetFamily η (Q ∘ g) → IsSparseSetFamily η fun n ↦ (𝒬 n).elim ∅ Q) → P 𝒬) :
    (∑' i, T (g i) ^ q.toReal) ^ (1 / q.toReal) ≤
      ⨆ (𝒬 : ℕ → Option α) (_ : P 𝒬), eLpSeqNorm q fun n ↦ (𝒬 n).elim 0 T := by
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq
  obtain ⟨𝒬, htsum, _, hsp, _⟩ := exists_option_encoding (ι := ι) g
  refine le_iSup₂_of_le 𝒬 (hP 𝒬 htsum hsp) ?_
  rw [eLpSeqNorm_of_pos_of_ne_top hq₀ hq]
  have hfun : (fun n ↦ ((𝒬 n).elim 0 T) ^ q.toReal) =
      fun n ↦ (𝒬 n).elim 0 fun a ↦ T a ^ q.toReal :=
    funext fun n ↦ by cases 𝒬 n <;> simp [ENNReal.zero_rpow_of_pos hr]
  rw [hfun, htsum]

/-- For any countable `1 / 2`-sparse family `Q : I → DyadicSubcubeIdx ι` and finite positive `q`,
the `ℓ^q` sum of RMT terms is bounded by `eSparseRMTNormCube`. -/
theorem tsum_rmtTerm_rpow_le_eSparseRMTNormCube [ENorm F] {I : Type*} [Countable I]
    (c : ι → ℝ) (L p : ℝ) {q : ℝ≥0∞} (hq₀ : q ≠ 0) (hq : q ≠ ∞) (α : ℝ) (f : (ι → ℝ) → F)
    (Q : I → DyadicSubcubeIdx ι) (hQ : IsSparseSetFamily (1 / 2) (dyadicSubcubeOfIdx c L ∘ Q)) :
    (∑' i, rmtTerm p α (dyadicSubcubeOfIdx c L (Q i)) f ^ q.toReal) ^ (1 / q.toReal) ≤
      eSparseRMTNormCube c L p q α f :=
  tsum_rpow_le_iSup_option (ι := ι) hq₀ hq
    (fun q₀ ↦ rmtTerm p α (dyadicSubcubeOfIdx c L q₀) f) Q fun _ _ hsp ↦
      (isSparseSubcubeFamily_iff c L (1 / 2) _).2 (hsp (1 / 2) _ hQ)

/-- For any countable `1 / 2`-sparse family `Q : I → DyadicCubeIdx ι` and finite positive `q`,
the `ℓ^q` sum of whole-space RMT terms is bounded by `eSparseRMTNorm`. -/
theorem tsum_rmtTerm_rpow_le_eSparseRMTNorm [ENorm F] {I : Type*} [Countable I]
    (p : ℝ) {q : ℝ≥0∞} (hq₀ : q ≠ 0) (hq : q ≠ ∞) (α : ℝ) (f : (ι → ℝ) → F)
    (Q : I → DyadicCubeIdx ι) (hQ : IsSparseSetFamily (1 / 2) (dyadicCubeOfIdx ∘ Q)) :
    (∑' i, rmtTerm p α (dyadicCubeOfIdx (Q i)) f ^ q.toReal) ^ (1 / q.toReal) ≤
      eSparseRMTNorm p q α f :=
  tsum_rpow_le_iSup_option (ι := ι) hq₀ hq
    (fun q₀ ↦ rmtTerm p α (dyadicCubeOfIdx q₀) f) Q fun _ _ hsp ↦
      (isSparseDyadicFamily_iff (1 / 2) _).2 (hsp (1 / 2) _ hQ)

/-- Measure version of `tsum_rmtTerm_rpow_le_eSparseRMTNormCube`. -/
theorem tsum_rmtTermMeasure_rpow_le_eSparseRMTNormCubeMeasure {I : Type*} [Countable I]
    (c : ι → ℝ) (L p : ℝ) {q : ℝ≥0∞} (hq₀ : q ≠ 0) (hq : q ≠ ∞) (α : ℝ)
    (μ : Measure (ι → ℝ)) (Q : I → DyadicSubcubeIdx ι)
    (hQ : IsSparseSetFamily (1 / 2) (dyadicSubcubeOfIdx c L ∘ Q)) :
    (∑' i, rmtTermMeasure p α (dyadicSubcubeOfIdx c L (Q i)) μ ^ q.toReal) ^ (1 / q.toReal) ≤
      eSparseRMTNormCubeMeasure c L p q α μ :=
  tsum_rpow_le_iSup_option (ι := ι) hq₀ hq
    (fun q₀ ↦ rmtTermMeasure p α (dyadicSubcubeOfIdx c L q₀) μ) Q fun _ _ hsp ↦
      (isSparseSubcubeFamily_iff c L (1 / 2) _).2 (hsp (1 / 2) _ hQ)

/-- Measure version of `tsum_rmtTerm_rpow_le_eSparseRMTNorm`. -/
theorem tsum_rmtTermMeasure_rpow_le_eSparseRMTNormMeasure {I : Type*} [Countable I]
    (p : ℝ) {q : ℝ≥0∞} (hq₀ : q ≠ 0) (hq : q ≠ ∞) (α : ℝ)
    (μ : Measure (ι → ℝ)) (Q : I → DyadicCubeIdx ι)
    (hQ : IsSparseSetFamily (1 / 2) (dyadicCubeOfIdx ∘ Q)) :
    (∑' i, rmtTermMeasure p α (dyadicCubeOfIdx (Q i)) μ ^ q.toReal) ^ (1 / q.toReal) ≤
      eSparseRMTNormMeasure p q α μ :=
  tsum_rpow_le_iSup_option (ι := ι) hq₀ hq
    (fun q₀ ↦ rmtTermMeasure p α (dyadicCubeOfIdx q₀) μ) Q fun _ _ hsp ↦
      (isSparseDyadicFamily_iff (1 / 2) _).2 (hsp (1 / 2) _ hQ)

end Comparisons

end SeminormAPI

/-! ### Section 6: Non-Vacuity and Sharpness Witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- Non-vacuity and sharpness on `Fin 2 → ℝ`: for the indicator `f` of `[0, 1)^2`,
`eRMTNormCube 0 1 1 ∞ 0 f = 1` and `eSparseRMTNormCube 0 1 1 ∞ 0 f = 1` (strictly positive and
finite), whereas `eSparseRMTNormCube 0 1 2 1 0 f = ∞`. -/
theorem exists_eSparseRMTNormCube_pos_lt_top_and_eq_top :
    ∃ f : (Fin 2 → ℝ) → ℝ,
      0 < eSparseRMTNormCube (0 : Fin 2 → ℝ) 1 1 ∞ 0 f ∧
      eSparseRMTNormCube (0 : Fin 2 → ℝ) 1 1 ∞ 0 f < ∞ ∧
      0 < eRMTNormCube (0 : Fin 2 → ℝ) 1 1 ∞ 0 f ∧
      eRMTNormCube (0 : Fin 2 → ℝ) 1 1 ∞ 0 f < ∞ ∧
      eSparseRMTNormCube (0 : Fin 2 → ℝ) 1 2 1 0 f = ∞ := by
  let U : Set (Fin 2 → ℝ) := axisCube (0 : Fin 2 → ℝ) 1
  let f : (Fin 2 → ℝ) → ℝ := U.indicator fun _ ↦ (1 : ℝ)
  have hvolU : volume U = 1 := by simp [U, volume_axisCube (0 : Fin 2 → ℝ) zero_le_one]
  have hf_int : ∀ Q : Set (Fin 2 → ℝ), MeasurableSet Q → Q ⊆ U →
      ∫⁻ y in Q, ‖f y‖ₑ ∂volume = volume Q := fun Q hQm hQ ↦ by
    rw [setLIntegral_congr_fun hQm (g := fun _ ↦ (1 : ℝ≥0∞))
      fun y hy ↦ by simp [f, Set.indicator_of_mem (hQ hy)]]; simp
  have hmorrey : eLogMorreyNormCube (0 : Fin 2 → ℝ) 1 1 0 f = 1 := by
    rw [eLogMorreyNormCube]
    refine le_antisymm (iSup_le fun q₀ ↦ ?_)
      (le_trans ?_ (le_iSup (fun q₀ ↦ rmtTerm 1 0 (dyadicSubcubeOfIdx 0 1 q₀) f) ⟨0, fun _ ↦ 0⟩))
    · rw [rmtTerm, hf_int _ (measurableSet_dyadicSubcubeOfIdx _ _ _)
        (dyadicSubcubeOfIdx_subset_axisCube _ _ _)]
      simpa [U, hvolU] using measure_mono (μ := (volume : Measure (Fin 2 → ℝ)))
        (dyadicSubcubeOfIdx_subset_axisCube (0 : Fin 2 → ℝ) 1 q₀)
    · rw [rmtTerm, dyadicSubcubeOfIdx_mk, dyadicSubcube_zero,
        hf_int U (measurableSet_axisCube _ _) Subset.rfl, hvolU]; simp
  have hsr : eSparseRMTNormCube (0 : Fin 2 → ℝ) 1 1 ∞ 0 f = 1 :=
    (eSparseRMTNormCube_top_eq_eLogMorreyNormCube ..).trans hmorrey
  have hrmt : eRMTNormCube (0 : Fin 2 → ℝ) 1 1 ∞ 0 f = 1 :=
    (eRMTNormCube_top_eq_eLogMorreyNormCube ..).trans hmorrey
  refine ⟨f, by simp [hsr], by simp [hsr], by simp [hrmt], by simp [hrmt], eq_top_iff.2 ?_⟩
  refine le_trans ?_ ((eCongruentRMTNormCube_le_eRMTNormCube (0 : Fin 2 → ℝ) 1 2 1 0 f).trans
    (eRMTNormCube_le_eSparseRMTNormCube (0 : Fin 2 → ℝ) 1 2 1 0 f))
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun k ↦ le_trans ?_ (le_iSup (fun j : ℕ ↦
    eLpSeqNorm 1 fun m : Fin 2 → Fin (2 ^ j) ↦ rmtTerm 2 0 (dyadicSubcube 0 1 j m) f) k)
  rw [eLpSeqNorm_of_pos_of_ne_top one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one, tsum_fintype]
  have hterm : ∀ m : Fin 2 → Fin (2 ^ k),
      rmtTerm 2 0 (dyadicSubcube (0 : Fin 2 → ℝ) 1 k m) f = ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹ := by
    intro m
    rw [rmtTerm, hf_int _ (measurableSet_dyadicSubcube _ _ _ _)
      (dyadicSubcube_subset_axisCube _ _ _ _), volume_dyadicSubcube (0 : Fin 2 → ℝ) zero_le_one]
    simp only [logWeight_zero_exp, ENNReal.ofReal_one, one_mul, Fintype.card_fin, one_div]
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ ^ (2 : ℕ) := pow_pos (inv_pos.2 (by positivity)) 2
    rw [show -(1 - (2 : ℝ)⁻¹) = -(2⁻¹ : ℝ) by norm_num, ENNReal.ofReal_rpow_of_pos hpos,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat]
    norm_num [Real.rpow_neg_one]; field_simp
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast ((2 ^ k) ^ 2), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    show (((2 ^ k) ^ 2 : ℕ) : ℝ) * ((2 : ℝ) ^ k)⁻¹ = (2 : ℝ) ^ k by push_cast; field_simp]
  simpa [ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le : (k : ℝ) ≤ 2 ^ k)

end Witnesses

end

end PaperLib.MeasureTheory
