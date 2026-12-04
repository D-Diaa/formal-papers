module

public import PaperLib.InformationTheory.RateDistortion.ConstrainedQuantizer.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.ENNReal

/-!
# Asymptotic Constrained Quantization Error, Quantization Dimensions, and Coefficients

Develops the asymptotic theory of constrained $r$-th quantization built on
`PaperLib.InformationTheory.RateDistortion.ConstrainedQuantizer.Defs`:

1. **Asymptotic constrained quantization error
   (`PaperLib.InformationTheory.asymptoticConstrainedQuantizationError`)**:
   the limiting floor $V_{\infty, r}(P; S) = \inf_{n \ge 1} V_{n,r}(P; S) = \lim_{n \to \infty}
   V_{n,r}(P; S) \in [0, \infty)$, nonnegativity, upper/lower bounds, set antitonicity, isometric
   invariance, convergence $\Delta_n = V_{n,r}(P; S) - V_{\infty, r}(P; S) \to 0$, and equivalence
   between $\Delta_n > 0$ infinitely often and $\Delta_n > 0$ for every $n \ge 1$.
2. **Constrained quantization dimensions and coefficients**:
   guarded dimension ratio `PaperLib.InformationTheory.constrainedQuantizationDimTerm`
   ($-\log 0 = \infty$, $1 / \infty = 0$), lower/upper dimensions
   `PaperLib.InformationTheory.lowerConstrainedQuantizationDim` and
   `PaperLib.InformationTheory.upperConstrainedQuantizationDim` in $[0, \infty]$,
   `PaperLib.InformationTheory.HasConstrainedQuantizationDim`,
   `PaperLib.InformationTheory.constrainedQuantizationDim`, and the $\kappa$-dimensional
   coefficients
   `PaperLib.InformationTheory.lowerConstrainedQuantizationCoeff`,
   `PaperLib.InformationTheory.upperConstrainedQuantizationCoeff`,
   `PaperLib.InformationTheory.HasConstrainedQuantizationCoeff`,
   `PaperLib.InformationTheory.constrainedQuantizationCoeff`, with isometric invariance and
   stabilization.
3. **Coefficient–dimension equivalence**:
   positive lower coefficient implies $\underline{D}_r(P; S) \ge \kappa$, finite upper
   coefficient implies $\overline{D}_r(P; S) \le \kappa$, and positive finite coefficients give
   $D_r(P; S) = \kappa$, plus sharp power-law helpers
   `PaperLib.InformationTheory.constrainedQuantization_coeff_and_dim_of_tendsto`.
4. **Non-vacuity witnesses on $\mathbb{R}$**:
   `PaperLib.InformationTheory.twoPointSymmMeasure` on $\mathbb{R}$ and $[1, \infty)$ (floors $0$
   and $2$, dimension $0$), `PaperLib.InformationTheory.unitIntervalUniformMeasure` on
   $[1, \infty)$ (floor $1/3$, dimension $0$), and
   `PaperLib.InformationTheory.unitIntervalUniformMeasure` on $\mathbb{R}$
   ($V_{n,2} = 1 / (12 n^2)$, $C_{2,1} = 1 / 12$, $D_2 = 1$).

## Main declarations

- `PaperLib.InformationTheory.asymptoticConstrainedQuantizationError`,
  `PaperLib.InformationTheory.tendsto_constrainedQuantizationError_atTop`,
  `PaperLib.InformationTheory.frequently_sub_asymptotic_pos_iff_forall`.
- `PaperLib.InformationTheory.constrainedQuantizationDimTerm`,
  `PaperLib.InformationTheory.lowerConstrainedQuantizationDim`,
  `PaperLib.InformationTheory.upperConstrainedQuantizationDim`,
  `PaperLib.InformationTheory.HasConstrainedQuantizationDim`,
  `PaperLib.InformationTheory.constrainedQuantizationDim`,
  `PaperLib.InformationTheory.lowerConstrainedQuantizationCoeff`,
  `PaperLib.InformationTheory.upperConstrainedQuantizationCoeff`,
  `PaperLib.InformationTheory.HasConstrainedQuantizationCoeff`,
  `PaperLib.InformationTheory.constrainedQuantizationCoeff`.
- `PaperLib.InformationTheory.ofReal_le_lowerConstrainedQuantizationDim`,
  `PaperLib.InformationTheory.upperConstrainedQuantizationDim_le_ofReal`,
  `PaperLib.InformationTheory.lower_upper_constrainedQuantizationDim_eq_of_pos_of_lt_top`,
  `PaperLib.InformationTheory.constrainedQuantizationDim_eq_of_coeff`,
  `PaperLib.InformationTheory.constrainedQuantization_coeff_and_dim_of_tendsto`.
- `PaperLib.InformationTheory.constrainedQuantizationError_unitIntervalUniformMeasure_univ_eq`,
  `PaperLib.InformationTheory.constrainedQuantizationCoeff_unitIntervalUniformMeasure_univ`,
  `PaperLib.InformationTheory.constrainedQuantizationDim_unitIntervalUniformMeasure_univ`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

noncomputable section

namespace PaperLib.InformationTheory

/-! ### Asymptotic Constrained Quantization Error -/

section AsymptoticError

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Constrained quantization error with respect to the zero measure vanishes identically. -/
@[simp]
theorem constrainedQuantizationError_zero_measure (n : ℕ) (r : ℝ) (S : Set X) :
    constrainedQuantizationError n r (0 : Measure X) S = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact constrainedQuantizationError_zero_left r 0 S
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact constrainedQuantizationError_empty n r 0
  obtain ⟨a, ha⟩ := hS
  refine le_antisymm ?_ (constrainedQuantizationError_nonneg n r 0 S)
  calc
    constrainedQuantizationError n r (0 : Measure X) S ≤
        constrainedDistortion r (0 : Measure X) {a} :=
      constrainedQuantizationError_le (Finset.singleton_nonempty a)
        (Finset.coe_singleton a ▸ Set.singleton_subset_iff.2 ha) hn
    _ = 0 := constrainedDistortion_zero_measure r {a}

/-- The asymptotic `r`-th constrained quantization error
`V_{∞,r}(P; S) = inf { V_{k+1,r}(P; S) : k ∈ ℕ } = lim_{n → ∞} V_{n,r}(P; S)`. -/
def asymptoticConstrainedQuantizationError (r : ℝ) (P : Measure X) (S : Set X) : ℝ :=
  sInf (Set.range fun k : ℕ ↦ constrainedQuantizationError (k + 1) r P S)

/-- Definitional unfolding of
`PaperLib.InformationTheory.asymptoticConstrainedQuantizationError`. -/
theorem asymptoticConstrainedQuantizationError_def (r : ℝ) (P : Measure X) (S : Set X) :
    asymptoticConstrainedQuantizationError r P S =
      sInf (Set.range fun k : ℕ ↦ constrainedQuantizationError (k + 1) r P S) := by rfl

/-- The sequence of positive-cardinality quantization errors is bounded below by `0`. -/
theorem asymptoticConstrainedQuantizationError_bddBelow (r : ℝ) (P : Measure X) (S : Set X) :
    BddBelow (Set.range fun k : ℕ ↦ constrainedQuantizationError (k + 1) r P S) :=
  ⟨0, Set.forall_mem_range.2 fun k ↦ constrainedQuantizationError_nonneg (k + 1) r P S⟩

/-- Asymptotic constrained quantization error is nonnegative. -/
theorem asymptoticConstrainedQuantizationError_nonneg (r : ℝ) (P : Measure X) (S : Set X) :
    0 ≤ asymptoticConstrainedQuantizationError r P S :=
  Real.sInf_nonneg
    (Set.forall_mem_range.2 fun k ↦ constrainedQuantizationError_nonneg (k + 1) r P S)

/-- For every `n ≥ 1`, `V_{∞,r}(P; S) ≤ V_{n,r}(P; S)`. -/
theorem asymptoticConstrainedQuantizationError_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} {P : Measure X}
    {S : Set X} :
    asymptoticConstrainedQuantizationError r P S ≤ constrainedQuantizationError n r P S := by
  refine csInf_le (asymptoticConstrainedQuantizationError_bddBelow r P S) ⟨n - 1, ?_⟩
  dsimp only
  rw [Nat.sub_add_cancel hn]

/-- Lower-bound criterion for `asymptoticConstrainedQuantizationError`. -/
theorem le_asymptoticConstrainedQuantizationError {r : ℝ} {P : Measure X} {S : Set X} {c : ℝ}
    (hc : ∀ n : ℕ, 1 ≤ n → c ≤ constrainedQuantizationError n r P S) :
    c ≤ asymptoticConstrainedQuantizationError r P S :=
  le_csInf (Set.range_nonempty _)
    (Set.forall_mem_range.2 fun k ↦ hc (k + 1) (Nat.succ_pos k))

/-- For an empty constraint set `S = ∅`, the asymptotic constrained quantization error is `0`. -/
@[simp]
theorem asymptoticConstrainedQuantizationError_empty (r : ℝ) (P : Measure X) :
    asymptoticConstrainedQuantizationError r P ∅ = 0 :=
  le_antisymm
    ((asymptoticConstrainedQuantizationError_le (n := 1) le_rfl).trans_eq
      (constrainedQuantizationError_empty 1 r P))
    (asymptoticConstrainedQuantizationError_nonneg r P ∅)

/-- For the zero measure, the asymptotic constrained quantization error is `0`. -/
@[simp]
theorem asymptoticConstrainedQuantizationError_zero_measure (r : ℝ) (S : Set X) :
    asymptoticConstrainedQuantizationError r (0 : Measure X) S = 0 :=
  le_antisymm
    ((asymptoticConstrainedQuantizationError_le (n := 1) le_rfl).trans_eq
      (constrainedQuantizationError_zero_measure 1 r S))
    (asymptoticConstrainedQuantizationError_nonneg r 0 S)

/-- At exponent `0`, for a nonempty constraint set `S`, the asymptotic constrained quantization
error equals `P.real Set.univ`. -/
theorem asymptoticConstrainedQuantizationError_zero_exp (P : Measure X) {S : Set X}
    (hS : S.Nonempty) :
    asymptoticConstrainedQuantizationError 0 P S = P.real Set.univ := by
  refine le_antisymm ?_ ?_
  · calc
      asymptoticConstrainedQuantizationError 0 P S ≤
          constrainedQuantizationError 1 0 P S :=
        asymptoticConstrainedQuantizationError_le le_rfl
      _ = P.real Set.univ := constrainedQuantizationError_zero_exp le_rfl P hS
  · exact le_asymptoticConstrainedQuantizationError fun n hn ↦
      (constrainedQuantizationError_zero_exp hn P hS).ge

/-- Asymptotic constrained quantization error is antitone in the constraint set `S` when `S₁` is
nonempty. -/
theorem asymptoticConstrainedQuantizationError_antitone_set {r : ℝ} {P : Measure X}
    {S₁ S₂ : Set X} (hS : S₁.Nonempty) (hsub : S₁ ⊆ S₂) :
    asymptoticConstrainedQuantizationError r P S₂ ≤
      asymptoticConstrainedQuantizationError r P S₁ :=
  le_asymptoticConstrainedQuantizationError fun _ hn ↦
    (asymptoticConstrainedQuantizationError_le hn).trans
      (constrainedQuantizationError_antitone_set hn hS hsub)

/-- Convergence of the constrained quantization error sequence `V_{n,r}(P; S)` to the asymptotic
error `V_{∞,r}(P; S)`. -/
theorem tendsto_constrainedQuantizationError_atTop (r : ℝ) (P : Measure X) (S : Set X) :
    Filter.Tendsto (fun n ↦ constrainedQuantizationError n r P S) Filter.atTop
      (nhds (asymptoticConstrainedQuantizationError r P S)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [constrainedQuantizationError_empty, asymptoticConstrainedQuantizationError_empty]
    exact tendsto_const_nhds
  let f : ℕ → ℝ := fun k ↦ constrainedQuantizationError (k + 1) r P S
  have hanti : Antitone f := fun m n hmn ↦
    constrainedQuantizationError_antitone_nat hS (Nat.succ_pos m) (Nat.succ_le_succ hmn)
  have hlim : Filter.Tendsto f Filter.atTop (nhds (⨅ k : ℕ, f k)) :=
    tendsto_atTop_ciInf hanti (asymptoticConstrainedQuantizationError_bddBelow r P S)
  have hinf : (⨅ k : ℕ, f k) = asymptoticConstrainedQuantizationError r P S := rfl
  rw [hinf] at hlim
  exact (Filter.tendsto_add_atTop_iff_nat 1).1 hlim

/-- The excess error `V_{n,r}(P; S) - V_{∞,r}(P; S)` converges to `0` as `n → ∞`. -/
theorem tendsto_constrainedQuantizationError_sub_asymptotic_atTop (r : ℝ) (P : Measure X)
    (S : Set X) :
    Filter.Tendsto
      (fun n ↦ constrainedQuantizationError n r P S -
        asymptoticConstrainedQuantizationError r P S)
      Filter.atTop (nhds 0) := by
  simpa only [sub_self] using
    (tendsto_constrainedQuantizationError_atTop r P S).sub_const
      (asymptoticConstrainedQuantizationError r P S)

/-- Any limit of `n ↦ constrainedQuantizationError n r P S` coincides with
`asymptoticConstrainedQuantizationError r P S`. -/
theorem asymptoticConstrainedQuantizationError_eq_of_tendsto {r : ℝ} {P : Measure X} {S : Set X}
    {L : ℝ} (h : Filter.Tendsto (fun n ↦ constrainedQuantizationError n r P S) Filter.atTop
      (nhds L)) :
    asymptoticConstrainedQuantizationError r P S = L :=
  tendsto_nhds_unique (tendsto_constrainedQuantizationError_atTop r P S) h

/-- If `constrainedQuantizationError n r P S` eventually equals `L`, then
`asymptoticConstrainedQuantizationError r P S = L`. -/
theorem asymptoticConstrainedQuantizationError_eq_of_eventually_eq {r : ℝ} {P : Measure X}
    {S : Set X} {L : ℝ}
    (h : ∀ᶠ n in Filter.atTop, constrainedQuantizationError n r P S = L) :
    asymptoticConstrainedQuantizationError r P S = L :=
  asymptoticConstrainedQuantizationError_eq_of_tendsto
    (tendsto_const_nhds.congr' (h.mono fun _ hn ↦ hn.symm))

/-- For a nonempty constraint set, `V_{n,r}(P; S) - V_{∞,r}(P; S) > 0` holds infinitely often if
and only if it holds for every `n ≥ 1`. -/
theorem frequently_sub_asymptotic_pos_iff_forall {r : ℝ} {P : Measure X} {S : Set X}
    (hS : S.Nonempty) :
    (∃ᶠ n in Filter.atTop,
      0 < constrainedQuantizationError n r P S -
        asymptoticConstrainedQuantizationError r P S) ↔
      ∀ n : ℕ, 1 ≤ n →
        0 < constrainedQuantizationError n r P S -
          asymptoticConstrainedQuantizationError r P S := by
  constructor
  · intro hfreq n hn
    obtain ⟨m, hmn, hm⟩ := Filter.frequently_atTop.1 hfreq n
    have hle := constrainedQuantizationError_antitone_nat (r := r) (P := P) hS hn hmn
    linarith
  · intro hall
    exact (Filter.eventually_atTop.2 ⟨1, hall⟩).frequently

/-- For a nonempty constraint set, `V_{n,r}(P; S) - V_{∞,r}(P; S) > 0` holds eventually if and
only if it holds for every `n ≥ 1`. -/
theorem eventually_sub_asymptotic_pos_iff_forall {r : ℝ} {P : Measure X} {S : Set X}
    (hS : S.Nonempty) :
    (∀ᶠ n in Filter.atTop,
      0 < constrainedQuantizationError n r P S -
        asymptoticConstrainedQuantizationError r P S) ↔
      ∀ n : ℕ, 1 ≤ n →
        0 < constrainedQuantizationError n r P S -
          asymptoticConstrainedQuantizationError r P S := by
  refine ⟨fun hev n hn ↦ ?_, fun hall ↦ Filter.eventually_atTop.2 ⟨1, hall⟩⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  have hle :=
    constrainedQuantizationError_antitone_nat (r := r) (P := P) hS hn (le_max_left n N)
  have hm := hN (max n N) (le_max_right n N)
  linarith

/-- For a nonempty constraint set, `V_{n,r}(P; S) - V_{∞,r}(P; S) > 0` holds infinitely often if
and only if it holds eventually. -/
theorem frequently_sub_asymptotic_pos_iff_eventually {r : ℝ} {P : Measure X} {S : Set X}
    (hS : S.Nonempty) :
    (∃ᶠ n in Filter.atTop,
      0 < constrainedQuantizationError n r P S -
        asymptoticConstrainedQuantizationError r P S) ↔
      ∀ᶠ n in Filter.atTop,
        0 < constrainedQuantizationError n r P S -
          asymptoticConstrainedQuantizationError r P S :=
  (frequently_sub_asymptotic_pos_iff_forall hS).trans
    (eventually_sub_asymptotic_pos_iff_forall hS).symm

end AsymptoticError

section AsymptoticIsometry

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Isometric equivalences preserve `asymptoticConstrainedQuantizationError`. -/
theorem asymptoticConstrainedQuantizationError_map_isometryEquiv (e : X ≃ᵢ Y) (r : ℝ)
    (P : Measure X) (S : Set X) :
    asymptoticConstrainedQuantizationError r (P.map e) (e '' S) =
      asymptoticConstrainedQuantizationError r P S := by
  simp only [asymptoticConstrainedQuantizationError_def,
    constrainedQuantizationError_map_isometryEquiv]

end AsymptoticIsometry

/-! ### Constrained Quantization Dimensions and Coefficients -/

section DimensionAndCoeff

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The `n`-th term `r * log n / (-log Δ_n)` in `[0, ∞]` for the constrained quantization
dimension, guarding `1 ≤ n` and `0 < Δ_n` and assigning `0` when `Δ_n ≤ 0` (matching `-log 0 = ∞`
and `1 / ∞ = 0`). -/
def constrainedQuantizationDimTerm (r : ℝ) (P : Measure X) (S : Set X) (n : ℕ) : ℝ≥0∞ :=
  let Δ : ℝ :=
    constrainedQuantizationError n r P S - asymptoticConstrainedQuantizationError r P S
  if 1 ≤ n ∧ 0 < Δ then
    ENNReal.ofReal (r * Real.log (n : ℝ)) / ENNReal.ofReal (-Real.log Δ)
  else 0

/-- Definitional unfolding of `PaperLib.InformationTheory.constrainedQuantizationDimTerm`. -/
theorem constrainedQuantizationDimTerm_def (r : ℝ) (P : Measure X) (S : Set X) (n : ℕ) :
    constrainedQuantizationDimTerm r P S n =
      if 1 ≤ n ∧
          0 < constrainedQuantizationError n r P S -
            asymptoticConstrainedQuantizationError r P S
      then
        ENNReal.ofReal (r * Real.log (n : ℝ)) /
          ENNReal.ofReal
            (-Real.log
              (constrainedQuantizationError n r P S -
                asymptoticConstrainedQuantizationError r P S))
      else 0 := by rfl

/-- At `n = 0`, `constrainedQuantizationDimTerm` vanishes. -/
@[simp]
theorem constrainedQuantizationDimTerm_zero (r : ℝ) (P : Measure X) (S : Set X) :
    constrainedQuantizationDimTerm r P S 0 = 0 := by
  simp [constrainedQuantizationDimTerm_def]

/-- At `n = 1`, `constrainedQuantizationDimTerm` vanishes. -/
@[simp]
theorem constrainedQuantizationDimTerm_one (r : ℝ) (P : Measure X) (S : Set X) :
    constrainedQuantizationDimTerm r P S 1 = 0 := by
  simp [constrainedQuantizationDimTerm_def]

/-- Whenever the excess error `Δ_n` is nonpositive (in particular, zero),
`constrainedQuantizationDimTerm` vanishes. -/
theorem constrainedQuantizationDimTerm_of_nonpos {r : ℝ} {P : Measure X} {S : Set X} {n : ℕ}
    (hΔ :
      constrainedQuantizationError n r P S -
        asymptoticConstrainedQuantizationError r P S ≤ 0) :
    constrainedQuantizationDimTerm r P S n = 0 := by
  rw [constrainedQuantizationDimTerm_def]
  split_ifs with hcond
  · exact absurd hcond.2 (not_lt_of_ge hΔ)
  · rfl

/-- When `1 ≤ n` and `0 < Δ_n < 1`, `constrainedQuantizationDimTerm` evaluates to the real ratio
`ENNReal.ofReal (r * Real.log n / (-Real.log Δ_n))`. -/
theorem constrainedQuantizationDimTerm_eq_of_mem_Ioo {r : ℝ} {P : Measure X} {S : Set X} {n : ℕ}
    (hn : 1 ≤ n)
    (hpos :
      0 < constrainedQuantizationError n r P S -
        asymptoticConstrainedQuantizationError r P S)
    (hlt :
      constrainedQuantizationError n r P S -
        asymptoticConstrainedQuantizationError r P S < 1) :
    constrainedQuantizationDimTerm r P S n =
      ENNReal.ofReal
        (r * Real.log (n : ℝ) /
          (-Real.log
            (constrainedQuantizationError n r P S -
              asymptoticConstrainedQuantizationError r P S))) := by
  rw [constrainedQuantizationDimTerm_def]
  split_ifs with hcond
  · have hlog_pos :
        0 <
          -Real.log
            (constrainedQuantizationError n r P S -
              asymptoticConstrainedQuantizationError r P S) :=
      neg_pos.2 (Real.log_neg hpos hlt)
    exact (ENNReal.ofReal_div_of_pos hlog_pos).symm
  · exact absurd ⟨hn, hpos⟩ hcond

/-- The lower `r`-th constrained quantization dimension `D̲_r(P; S)` in `[0, ∞]`. -/
def lowerConstrainedQuantizationDim (r : ℝ) (P : Measure X) (S : Set X) : ℝ≥0∞ :=
  Filter.liminf (constrainedQuantizationDimTerm r P S) Filter.atTop

/-- Definitional unfolding of `PaperLib.InformationTheory.lowerConstrainedQuantizationDim`. -/
theorem lowerConstrainedQuantizationDim_def (r : ℝ) (P : Measure X) (S : Set X) :
    lowerConstrainedQuantizationDim r P S =
      Filter.liminf (constrainedQuantizationDimTerm r P S) Filter.atTop := by rfl

/-- The upper `r`-th constrained quantization dimension `D̄_r(P; S)` in `[0, ∞]`. -/
def upperConstrainedQuantizationDim (r : ℝ) (P : Measure X) (S : Set X) : ℝ≥0∞ :=
  Filter.limsup (constrainedQuantizationDimTerm r P S) Filter.atTop

/-- Definitional unfolding of `PaperLib.InformationTheory.upperConstrainedQuantizationDim`. -/
theorem upperConstrainedQuantizationDim_def (r : ℝ) (P : Measure X) (S : Set X) :
    upperConstrainedQuantizationDim r P S =
      Filter.limsup (constrainedQuantizationDimTerm r P S) Filter.atTop := by rfl

/-- The lower constrained quantization dimension is always at most the upper dimension. -/
theorem lowerConstrainedQuantizationDim_le_upper (r : ℝ) (P : Measure X) (S : Set X) :
    lowerConstrainedQuantizationDim r P S ≤ upperConstrainedQuantizationDim r P S :=
  Filter.liminf_le_limsup

/-- Predicate asserting that the `r`-th constrained quantization dimension exists, i.e., the lower
and upper constrained quantization dimensions coincide in `[0, ∞]`. -/
def HasConstrainedQuantizationDim (r : ℝ) (P : Measure X) (S : Set X) : Prop :=
  lowerConstrainedQuantizationDim r P S = upperConstrainedQuantizationDim r P S

/-- Definitional unfolding of `PaperLib.InformationTheory.HasConstrainedQuantizationDim`. -/
theorem hasConstrainedQuantizationDim_def (r : ℝ) (P : Measure X) (S : Set X) :
    HasConstrainedQuantizationDim r P S =
      (lowerConstrainedQuantizationDim r P S = upperConstrainedQuantizationDim r P S) := by rfl

/-- Characterization of `PaperLib.InformationTheory.HasConstrainedQuantizationDim`. -/
@[simp, grind =]
theorem hasConstrainedQuantizationDim_iff {r : ℝ} {P : Measure X} {S : Set X} :
    HasConstrainedQuantizationDim r P S ↔
      lowerConstrainedQuantizationDim r P S = upperConstrainedQuantizationDim r P S :=
  Iff.rfl

/-- The `r`-th constrained quantization dimension `D_r(P; S)` in `[0, ∞]`. -/
def constrainedQuantizationDim (r : ℝ) (P : Measure X) (S : Set X) : ℝ≥0∞ :=
  lowerConstrainedQuantizationDim r P S

/-- Definitional unfolding of `PaperLib.InformationTheory.constrainedQuantizationDim`. -/
theorem constrainedQuantizationDim_def (r : ℝ) (P : Measure X) (S : Set X) :
    constrainedQuantizationDim r P S = lowerConstrainedQuantizationDim r P S := by rfl

namespace HasConstrainedQuantizationDim

/-- When the constrained quantization dimension exists, `upperConstrainedQuantizationDim` equals
`constrainedQuantizationDim`. -/
theorem upper_eq {r : ℝ} {P : Measure X} {S : Set X} (h : HasConstrainedQuantizationDim r P S) :
    upperConstrainedQuantizationDim r P S = constrainedQuantizationDim r P S :=
  h.symm.trans (constrainedQuantizationDim_def r P S).symm

/-- Convergence of `constrainedQuantizationDimTerm r P S` to `d` implies
`HasConstrainedQuantizationDim r P S`. -/
theorem of_tendsto {r : ℝ} {P : Measure X} {S : Set X} {d : ℝ≥0∞}
    (h : Filter.Tendsto (constrainedQuantizationDimTerm r P S) Filter.atTop (nhds d)) :
    HasConstrainedQuantizationDim r P S :=
  h.liminf_eq.trans h.limsup_eq.symm

/-- Convergence of `constrainedQuantizationDimTerm r P S` to `d` determines
`constrainedQuantizationDim r P S = d`. -/
theorem eq_of_tendsto {r : ℝ} {P : Measure X} {S : Set X} {d : ℝ≥0∞}
    (h : Filter.Tendsto (constrainedQuantizationDimTerm r P S) Filter.atTop (nhds d)) :
    constrainedQuantizationDim r P S = d :=
  (constrainedQuantizationDim_def r P S).trans h.liminf_eq

end HasConstrainedQuantizationDim

/-- The `n`-th term `n ^ (r / κ) * (V_{n,r}(P; S) - V_{∞,r}(P; S))` in `[0, ∞]` for the
`κ`-dimensional constrained quantization coefficient. -/
def constrainedQuantizationCoeffTerm (r κ : ℝ) (P : Measure X) (S : Set X) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((n : ℝ) ^ (r / κ) *
      (constrainedQuantizationError n r P S - asymptoticConstrainedQuantizationError r P S))

/-- Definitional unfolding of `PaperLib.InformationTheory.constrainedQuantizationCoeffTerm`. -/
theorem constrainedQuantizationCoeffTerm_def (r κ : ℝ) (P : Measure X) (S : Set X) (n : ℕ) :
    constrainedQuantizationCoeffTerm r κ P S n =
      ENNReal.ofReal
        ((n : ℝ) ^ (r / κ) *
          (constrainedQuantizationError n r P S -
            asymptoticConstrainedQuantizationError r P S)) := by rfl

/-- At `n = 0`, `constrainedQuantizationCoeffTerm` vanishes. -/
@[simp] theorem constrainedQuantizationCoeffTerm_zero (r κ : ℝ) (P : Measure X) (S : Set X) :
    constrainedQuantizationCoeffTerm r κ P S 0 = 0 := by
  rw [constrainedQuantizationCoeffTerm_def, Nat.cast_zero]
  refine ENNReal.ofReal_of_nonpos ?_
  have hnonpos :
      constrainedQuantizationError 0 r P S - asymptoticConstrainedQuantizationError r P S ≤ 0 := by
    rw [constrainedQuantizationError_zero_left, zero_sub, neg_nonpos]
    exact asymptoticConstrainedQuantizationError_nonneg r P S
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg le_rfl _) hnonpos

/-- Whenever the excess error `Δ_n` is nonpositive (in particular, zero),
`constrainedQuantizationCoeffTerm` vanishes. -/
theorem constrainedQuantizationCoeffTerm_of_nonpos {r κ : ℝ} {P : Measure X} {S : Set X} {n : ℕ}
    (hΔ :
      constrainedQuantizationError n r P S - asymptoticConstrainedQuantizationError r P S ≤ 0) :
    constrainedQuantizationCoeffTerm r κ P S n = 0 := by
  rw [constrainedQuantizationCoeffTerm_def]
  exact ENNReal.ofReal_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (Nat.cast_nonneg n) _) hΔ)

/-- The lower `κ`-dimensional `r`-th constrained quantization coefficient `C̲_{r,κ}(P; S)` in
`[0, ∞]`. -/
def lowerConstrainedQuantizationCoeff (r κ : ℝ) (P : Measure X) (S : Set X) : ℝ≥0∞ :=
  Filter.liminf (constrainedQuantizationCoeffTerm r κ P S) Filter.atTop

/-- Definitional unfolding of `PaperLib.InformationTheory.lowerConstrainedQuantizationCoeff`. -/
theorem lowerConstrainedQuantizationCoeff_def (r κ : ℝ) (P : Measure X) (S : Set X) :
    lowerConstrainedQuantizationCoeff r κ P S =
      Filter.liminf (constrainedQuantizationCoeffTerm r κ P S) Filter.atTop := by rfl

/-- The upper `κ`-dimensional `r`-th constrained quantization coefficient `C̄_{r,κ}(P; S)` in
`[0, ∞]`. -/
def upperConstrainedQuantizationCoeff (r κ : ℝ) (P : Measure X) (S : Set X) : ℝ≥0∞ :=
  Filter.limsup (constrainedQuantizationCoeffTerm r κ P S) Filter.atTop

/-- Definitional unfolding of `PaperLib.InformationTheory.upperConstrainedQuantizationCoeff`. -/
theorem upperConstrainedQuantizationCoeff_def (r κ : ℝ) (P : Measure X) (S : Set X) :
    upperConstrainedQuantizationCoeff r κ P S =
      Filter.limsup (constrainedQuantizationCoeffTerm r κ P S) Filter.atTop := by rfl

/-- The lower constrained quantization coefficient is always at most the upper coefficient. -/
theorem lowerConstrainedQuantizationCoeff_le_upper (r κ : ℝ) (P : Measure X) (S : Set X) :
    lowerConstrainedQuantizationCoeff r κ P S ≤ upperConstrainedQuantizationCoeff r κ P S :=
  Filter.liminf_le_limsup

/-- Predicate asserting that the `κ`-dimensional `r`-th constrained quantization coefficient exists
in `[0, ∞]`. -/
def HasConstrainedQuantizationCoeff (r κ : ℝ) (P : Measure X) (S : Set X) : Prop :=
  lowerConstrainedQuantizationCoeff r κ P S = upperConstrainedQuantizationCoeff r κ P S

/-- Definitional unfolding of `PaperLib.InformationTheory.HasConstrainedQuantizationCoeff`. -/
theorem hasConstrainedQuantizationCoeff_def (r κ : ℝ) (P : Measure X) (S : Set X) :
    HasConstrainedQuantizationCoeff r κ P S =
      (lowerConstrainedQuantizationCoeff r κ P S =
        upperConstrainedQuantizationCoeff r κ P S) := by rfl

/-- Characterization of `PaperLib.InformationTheory.HasConstrainedQuantizationCoeff`. -/
@[simp, grind =]
theorem hasConstrainedQuantizationCoeff_iff {r κ : ℝ} {P : Measure X} {S : Set X} :
    HasConstrainedQuantizationCoeff r κ P S ↔
      lowerConstrainedQuantizationCoeff r κ P S = upperConstrainedQuantizationCoeff r κ P S :=
  Iff.rfl

/-- The `κ`-dimensional `r`-th constrained quantization coefficient `C_{r,κ}(P; S)` in `[0, ∞]`. -/
def constrainedQuantizationCoeff (r κ : ℝ) (P : Measure X) (S : Set X) : ℝ≥0∞ :=
  lowerConstrainedQuantizationCoeff r κ P S

/-- Definitional unfolding of `PaperLib.InformationTheory.constrainedQuantizationCoeff`. -/
theorem constrainedQuantizationCoeff_def (r κ : ℝ) (P : Measure X) (S : Set X) :
    constrainedQuantizationCoeff r κ P S = lowerConstrainedQuantizationCoeff r κ P S := by rfl

namespace HasConstrainedQuantizationCoeff

/-- When the constrained quantization coefficient exists, `upperConstrainedQuantizationCoeff`
equals `constrainedQuantizationCoeff`. -/
theorem upper_eq {r κ : ℝ} {P : Measure X} {S : Set X}
    (h : HasConstrainedQuantizationCoeff r κ P S) :
    upperConstrainedQuantizationCoeff r κ P S = constrainedQuantizationCoeff r κ P S :=
  h.symm.trans (constrainedQuantizationCoeff_def r κ P S).symm

/-- Convergence of `constrainedQuantizationCoeffTerm r κ P S` to `c` implies
`HasConstrainedQuantizationCoeff r κ P S`. -/
theorem of_tendsto {r κ : ℝ} {P : Measure X} {S : Set X} {c : ℝ≥0∞}
    (h : Filter.Tendsto (constrainedQuantizationCoeffTerm r κ P S) Filter.atTop (nhds c)) :
    HasConstrainedQuantizationCoeff r κ P S :=
  h.liminf_eq.trans h.limsup_eq.symm

/-- Convergence of `constrainedQuantizationCoeffTerm r κ P S` to `c` determines
`constrainedQuantizationCoeff r κ P S = c`. -/
theorem eq_of_tendsto {r κ : ℝ} {P : Measure X} {S : Set X} {c : ℝ≥0∞}
    (h : Filter.Tendsto (constrainedQuantizationCoeffTerm r κ P S) Filter.atTop (nhds c)) :
    constrainedQuantizationCoeff r κ P S = c :=
  (constrainedQuantizationCoeff_def r κ P S).trans h.liminf_eq

end HasConstrainedQuantizationCoeff

section StabilizationZero

private theorem tendsto_dimTerm_zero_of_eventually_eq {r : ℝ} {P : Measure X} {S : Set X} {L : ℝ}
    (h : ∀ᶠ n in Filter.atTop, constrainedQuantizationError n r P S = L) :
    Filter.Tendsto (constrainedQuantizationDimTerm r P S) Filter.atTop (nhds 0) := by
  have hinf := asymptoticConstrainedQuantizationError_eq_of_eventually_eq h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with n hn
  exact (constrainedQuantizationDimTerm_of_nonpos (by rw [hn, hinf, sub_self])).symm

private theorem tendsto_coeffTerm_zero_of_eventually_eq {r κ : ℝ} {P : Measure X} {S : Set X}
    {L : ℝ} (h : ∀ᶠ n in Filter.atTop, constrainedQuantizationError n r P S = L) :
    Filter.Tendsto (constrainedQuantizationCoeffTerm r κ P S) Filter.atTop (nhds 0) := by
  have hinf := asymptoticConstrainedQuantizationError_eq_of_eventually_eq h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with n hn
  exact (constrainedQuantizationCoeffTerm_of_nonpos (by rw [hn, hinf, sub_self])).symm

/-- If `V_{n,r}(P; S)` eventually equals `L`, then `lowerConstrainedQuantizationDim` is `0`. -/
theorem lowerConstrainedQuantizationDim_eq_zero_of_eventually_eq {r : ℝ} {P : Measure X}
    {S : Set X} {L : ℝ} (h : ∀ᶠ n in Filter.atTop, constrainedQuantizationError n r P S = L) :
    lowerConstrainedQuantizationDim r P S = 0 :=
  (tendsto_dimTerm_zero_of_eventually_eq h).liminf_eq

/-- If `V_{n,r}(P; S)` eventually equals `L`, then `upperConstrainedQuantizationDim` is `0`. -/
theorem upperConstrainedQuantizationDim_eq_zero_of_eventually_eq {r : ℝ} {P : Measure X}
    {S : Set X} {L : ℝ} (h : ∀ᶠ n in Filter.atTop, constrainedQuantizationError n r P S = L) :
    upperConstrainedQuantizationDim r P S = 0 :=
  (tendsto_dimTerm_zero_of_eventually_eq h).limsup_eq

/-- If `V_{n,r}(P; S)` eventually equals `L`, then `HasConstrainedQuantizationDim` holds. -/
theorem hasConstrainedQuantizationDim_of_eventually_eq {r : ℝ} {P : Measure X} {S : Set X}
    {L : ℝ} (h : ∀ᶠ n in Filter.atTop, constrainedQuantizationError n r P S = L) :
    HasConstrainedQuantizationDim r P S :=
  HasConstrainedQuantizationDim.of_tendsto (tendsto_dimTerm_zero_of_eventually_eq h)

/-- If `V_{n,r}(P; S)` eventually equals `L`, then `constrainedQuantizationDim r P S = 0`. -/
theorem constrainedQuantizationDim_eq_zero_of_eventually_eq {r : ℝ} {P : Measure X} {S : Set X}
    {L : ℝ} (h : ∀ᶠ n in Filter.atTop, constrainedQuantizationError n r P S = L) :
    constrainedQuantizationDim r P S = 0 :=
  HasConstrainedQuantizationDim.eq_of_tendsto (tendsto_dimTerm_zero_of_eventually_eq h)

/-- If `V_{n,r}(P; S)` eventually equals `L`, then `lowerConstrainedQuantizationCoeff` is `0`. -/
theorem lowerConstrainedQuantizationCoeff_eq_zero_of_eventually_eq {r κ : ℝ} {P : Measure X}
    {S : Set X} {L : ℝ} (h : ∀ᶠ n in Filter.atTop, constrainedQuantizationError n r P S = L) :
    lowerConstrainedQuantizationCoeff r κ P S = 0 :=
  (tendsto_coeffTerm_zero_of_eventually_eq h).liminf_eq

/-- If `V_{n,r}(P; S)` eventually equals `L`, then `upperConstrainedQuantizationCoeff` is `0`. -/
theorem upperConstrainedQuantizationCoeff_eq_zero_of_eventually_eq {r κ : ℝ} {P : Measure X}
    {S : Set X} {L : ℝ} (h : ∀ᶠ n in Filter.atTop, constrainedQuantizationError n r P S = L) :
    upperConstrainedQuantizationCoeff r κ P S = 0 :=
  (tendsto_coeffTerm_zero_of_eventually_eq h).limsup_eq

/-- If `V_{n,r}(P; S)` eventually equals `L`, then `HasConstrainedQuantizationCoeff` holds. -/
theorem hasConstrainedQuantizationCoeff_of_eventually_eq {r κ : ℝ} {P : Measure X} {S : Set X}
    {L : ℝ} (h : ∀ᶠ n in Filter.atTop, constrainedQuantizationError n r P S = L) :
    HasConstrainedQuantizationCoeff r κ P S :=
  HasConstrainedQuantizationCoeff.of_tendsto (tendsto_coeffTerm_zero_of_eventually_eq h)

/-- If `V_{n,r}(P; S)` eventually equals `L`, then `constrainedQuantizationCoeff` is `0`. -/
theorem constrainedQuantizationCoeff_eq_zero_of_eventually_eq {r κ : ℝ} {P : Measure X}
    {S : Set X} {L : ℝ} (h : ∀ᶠ n in Filter.atTop, constrainedQuantizationError n r P S = L) :
    constrainedQuantizationCoeff r κ P S = 0 :=
  HasConstrainedQuantizationCoeff.eq_of_tendsto (tendsto_coeffTerm_zero_of_eventually_eq h)

/-- For an empty constraint set, the constrained quantization dimension exists and equals `0`. -/
@[simp] theorem constrainedQuantizationDim_empty (r : ℝ) (P : Measure X) :
    constrainedQuantizationDim r P ∅ = 0 :=
  constrainedQuantizationDim_eq_zero_of_eventually_eq
    (Eventually.of_forall fun n ↦ constrainedQuantizationError_empty n r P)

/-- For the zero measure, the constrained quantization dimension exists and equals `0`. -/
@[simp] theorem constrainedQuantizationDim_zero_measure (r : ℝ) (S : Set X) :
    constrainedQuantizationDim r (0 : Measure X) S = 0 :=
  constrainedQuantizationDim_eq_zero_of_eventually_eq
    (Eventually.of_forall fun n ↦ constrainedQuantizationError_zero_measure n r S)

end StabilizationZero

end DimensionAndCoeff

section DimCoeffIsometry

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Isometric equivalences preserve `constrainedQuantizationDimTerm`. -/
theorem constrainedQuantizationDimTerm_map_isometryEquiv (e : X ≃ᵢ Y) (r : ℝ) (P : Measure X)
    (S : Set X) (n : ℕ) :
    constrainedQuantizationDimTerm r (P.map e) (e '' S) n =
      constrainedQuantizationDimTerm r P S n := by
  simp only [constrainedQuantizationDimTerm_def, constrainedQuantizationError_map_isometryEquiv,
    asymptoticConstrainedQuantizationError_map_isometryEquiv]

/-- Isometric equivalences preserve `lowerConstrainedQuantizationDim`. -/
theorem lowerConstrainedQuantizationDim_map_isometryEquiv (e : X ≃ᵢ Y) (r : ℝ) (P : Measure X)
    (S : Set X) :
    lowerConstrainedQuantizationDim r (P.map e) (e '' S) = lowerConstrainedQuantizationDim r P S :=
  Filter.liminf_congr
    (Eventually.of_forall (constrainedQuantizationDimTerm_map_isometryEquiv e r P S))

/-- Isometric equivalences preserve `upperConstrainedQuantizationDim`. -/
theorem upperConstrainedQuantizationDim_map_isometryEquiv (e : X ≃ᵢ Y) (r : ℝ) (P : Measure X)
    (S : Set X) :
    upperConstrainedQuantizationDim r (P.map e) (e '' S) = upperConstrainedQuantizationDim r P S :=
  Filter.limsup_congr
    (Eventually.of_forall (constrainedQuantizationDimTerm_map_isometryEquiv e r P S))

/-- Isometric equivalences preserve `HasConstrainedQuantizationDim`. -/
theorem hasConstrainedQuantizationDim_map_isometryEquiv_iff (e : X ≃ᵢ Y) (r : ℝ) (P : Measure X)
    (S : Set X) :
    HasConstrainedQuantizationDim r (P.map e) (e '' S) ↔ HasConstrainedQuantizationDim r P S := by
  simp only [hasConstrainedQuantizationDim_iff, lowerConstrainedQuantizationDim_map_isometryEquiv,
    upperConstrainedQuantizationDim_map_isometryEquiv]

/-- Isometric equivalences preserve `constrainedQuantizationDim`. -/
theorem constrainedQuantizationDim_map_isometryEquiv (e : X ≃ᵢ Y) (r : ℝ) (P : Measure X)
    (S : Set X) :
    constrainedQuantizationDim r (P.map e) (e '' S) = constrainedQuantizationDim r P S :=
  lowerConstrainedQuantizationDim_map_isometryEquiv e r P S

/-- Isometric equivalences preserve `constrainedQuantizationCoeffTerm`. -/
theorem constrainedQuantizationCoeffTerm_map_isometryEquiv (e : X ≃ᵢ Y) (r κ : ℝ)
    (P : Measure X) (S : Set X) (n : ℕ) :
    constrainedQuantizationCoeffTerm r κ (P.map e) (e '' S) n =
      constrainedQuantizationCoeffTerm r κ P S n := by
  simp only [constrainedQuantizationCoeffTerm_def, constrainedQuantizationError_map_isometryEquiv,
    asymptoticConstrainedQuantizationError_map_isometryEquiv]

/-- Isometric equivalences preserve `lowerConstrainedQuantizationCoeff`. -/
theorem lowerConstrainedQuantizationCoeff_map_isometryEquiv (e : X ≃ᵢ Y) (r κ : ℝ)
    (P : Measure X) (S : Set X) :
    lowerConstrainedQuantizationCoeff r κ (P.map e) (e '' S) =
      lowerConstrainedQuantizationCoeff r κ P S :=
  Filter.liminf_congr
    (Eventually.of_forall (constrainedQuantizationCoeffTerm_map_isometryEquiv e r κ P S))

/-- Isometric equivalences preserve `upperConstrainedQuantizationCoeff`. -/
theorem upperConstrainedQuantizationCoeff_map_isometryEquiv (e : X ≃ᵢ Y) (r κ : ℝ)
    (P : Measure X) (S : Set X) :
    upperConstrainedQuantizationCoeff r κ (P.map e) (e '' S) =
      upperConstrainedQuantizationCoeff r κ P S :=
  Filter.limsup_congr
    (Eventually.of_forall (constrainedQuantizationCoeffTerm_map_isometryEquiv e r κ P S))

/-- Isometric equivalences preserve `HasConstrainedQuantizationCoeff`. -/
theorem hasConstrainedQuantizationCoeff_map_isometryEquiv_iff (e : X ≃ᵢ Y) (r κ : ℝ)
    (P : Measure X) (S : Set X) :
    HasConstrainedQuantizationCoeff r κ (P.map e) (e '' S) ↔
      HasConstrainedQuantizationCoeff r κ P S := by
  simp only [hasConstrainedQuantizationCoeff_iff,
    lowerConstrainedQuantizationCoeff_map_isometryEquiv,
    upperConstrainedQuantizationCoeff_map_isometryEquiv]

/-- Isometric equivalences preserve `constrainedQuantizationCoeff`. -/
theorem constrainedQuantizationCoeff_map_isometryEquiv (e : X ≃ᵢ Y) (r κ : ℝ) (P : Measure X)
    (S : Set X) :
    constrainedQuantizationCoeff r κ (P.map e) (e '' S) =
      constrainedQuantizationCoeff r κ P S :=
  lowerConstrainedQuantizationCoeff_map_isometryEquiv e r κ P S

end DimCoeffIsometry

/-! ### Coefficient–Dimension Equivalence -/

section CoeffDimEquivalence

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private theorem tendsto_one_div_sub_log_div_atTop {r κ : ℝ} (hr : 0 < r) (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ 1 / κ - Real.log c / (r * Real.log (n : ℝ)))
      Filter.atTop (nhds (1 / κ)) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ r * Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hr (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog)

private theorem tendsto_inv_sub_log_div_atTop {r κ c : ℝ} (hr : 0 < r) (hκ : 0 < κ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal ((1 / κ - Real.log c / (r * Real.log (n : ℝ)))⁻¹))
      Filter.atTop (nhds (ENNReal.ofReal κ)) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 / κ - Real.log c / (r * Real.log (n : ℝ)))⁻¹)
      Filter.atTop (nhds κ) := by
    simpa only [one_div, inv_inv] using
      (tendsto_one_div_sub_log_div_atTop hr c).inv₀ (one_div_ne_zero hκ.ne')
  exact ENNReal.tendsto_ofReal hinv

private theorem eventually_pos_one_div_sub_log_div {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (c : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < 1 / κ - Real.log c / (r * Real.log (n : ℝ)) :=
  (tendsto_one_div_sub_log_div_atTop hr c).eventually (eventually_gt_nhds (one_div_pos.2 hκ))

/-- If the lower `κ`-dimensional constrained quantization coefficient is strictly positive, then
the lower constrained quantization dimension is at least `κ`. -/
theorem ofReal_le_lowerConstrainedQuantizationDim {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    {P : Measure X} {S : Set X}
    (hpos : 0 < lowerConstrainedQuantizationCoeff r κ P S) :
    ENNReal.ofReal κ ≤ lowerConstrainedQuantizationDim r P S := by
  let coeff := lowerConstrainedQuantizationCoeff r κ P S
  have hc_ex : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c < coeff := by
    rcases eq_or_ne coeff ⊤ with htop | hne
    · exact ⟨1, one_pos, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · refine ⟨coeff.toReal / 2, half_pos (ENNReal.toReal_pos hpos.ne' hne), ?_⟩
      calc
        ENNReal.ofReal (coeff.toReal / 2) < ENNReal.ofReal coeff.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hpos.ne' hne)).2
            (half_lt_self (ENNReal.toReal_pos hpos.ne' hne))
        _ = coeff := ENNReal.ofReal_toReal hne
  obtain ⟨c, hc_pos, hc_lt⟩ := hc_ex
  have hev_coeff := Filter.eventually_lt_of_lt_liminf hc_lt
  have hev_delta : ∀ᶠ n in Filter.atTop,
      constrainedQuantizationError n r P S - asymptoticConstrainedQuantizationError r P S < 1 :=
    (tendsto_constrainedQuantizationError_sub_asymptotic_atTop r P S).eventually
      (eventually_lt_nhds one_pos)
  have hle_ev : ∀ᶠ n : ℕ in Filter.atTop,
      ENNReal.ofReal ((1 / κ - Real.log c / (r * Real.log (n : ℝ)))⁻¹) ≤
        constrainedQuantizationDimTerm r P S n := by
    filter_upwards [Filter.eventually_ge_atTop 2, hev_coeff, hev_delta,
      eventually_pos_one_div_sub_log_div hr hκ c] with n hn2 hcn hΔlt _
    set Δ : ℝ :=
      constrainedQuantizationError n r P S - asymptoticConstrainedQuantizationError r P S
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnrpow_pos : 0 < (n : ℝ) ^ (r / κ) := Real.rpow_pos_of_pos hn_pos _
    have hprod : c < (n : ℝ) ^ (r / κ) * Δ := by
      rw [constrainedQuantizationCoeffTerm_def] at hcn
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc_pos.le).1 hcn
    have hΔpos : 0 < Δ := by
      by_contra hnot
      have hmul : (n : ℝ) ^ (r / κ) * Δ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hnrpow_pos.le (le_of_not_gt hnot)
      linarith
    have hcden : c / (n : ℝ) ^ (r / κ) < Δ := (div_lt_iff₀' hnrpow_pos).2 hprod
    have hlog_cmp : Real.log c - (r / κ) * Real.log (n : ℝ) < Real.log Δ := by
      have hlt := Real.log_lt_log (div_pos hc_pos hnrpow_pos) hcden
      rwa [Real.log_div hc_pos.ne' hnrpow_pos.ne', Real.log_rpow hn_pos] at hlt
    have hneg_log_pos : 0 < -Real.log Δ := neg_pos.2 (Real.log_neg hΔpos hΔlt)
    have hneg_log_lt : -Real.log Δ < (r / κ) * Real.log (n : ℝ) - Real.log c := by linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hrlogn_pos : 0 < r * Real.log (n : ℝ) := mul_pos hr hlogn_pos
    have hratio_lt : -Real.log Δ / (r * Real.log (n : ℝ)) <
        1 / κ - Real.log c / (r * Real.log (n : ℝ)) := by
      have hdiv_lt := div_lt_div_of_pos_right hneg_log_lt hrlogn_pos
      convert hdiv_lt using 1
      field_simp [hr.ne', hκ.ne', hlogn_pos.ne']
    have hinv_lt : (1 / κ - Real.log c / (r * Real.log (n : ℝ)))⁻¹ <
        r * Real.log (n : ℝ) / (-Real.log Δ) := by
      have h1 := inv_strictAnti₀ (div_pos hneg_log_pos hrlogn_pos) hratio_lt
      rwa [inv_div] at h1
    rw [constrainedQuantizationDimTerm_eq_of_mem_Ioo (by omega) hΔpos hΔlt]
    exact ENNReal.ofReal_le_ofReal hinv_lt.le
  rw [← (tendsto_inv_sub_log_div_atTop hr hκ (c := c)).liminf_eq]
  exact Filter.liminf_le_liminf hle_ev

/-- If the upper `κ`-dimensional constrained quantization coefficient is finite, then the upper
constrained quantization dimension is at most `κ`. -/
theorem upperConstrainedQuantizationDim_le_ofReal {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    {P : Measure X} {S : Set X}
    (htop : upperConstrainedQuantizationCoeff r κ P S < ⊤) :
    upperConstrainedQuantizationDim r P S ≤ ENNReal.ofReal κ := by
  let coeff := upperConstrainedQuantizationCoeff r κ P S
  let C : ℝ := max 1 coeff.toReal + 1
  have hC_pos : 0 < C := by dsimp only [C]; linarith [le_max_left (1 : ℝ) coeff.toReal]
  have hcoeff_lt : coeff < ENNReal.ofReal C := by
    have htoReal : coeff.toReal < C := by
      dsimp only [C]; linarith [le_max_right (1 : ℝ) coeff.toReal]
    calc
      coeff = ENNReal.ofReal coeff.toReal := (ENNReal.ofReal_toReal htop.ne).symm
      _ < ENNReal.ofReal C := (ENNReal.ofReal_lt_ofReal_iff hC_pos).2 htoReal
  have hev_coeff := Filter.eventually_lt_of_limsup_lt hcoeff_lt
  have hev_small : ∀ᶠ n : ℕ in Filter.atTop, C * (n : ℝ) ^ (-(r / κ)) < 1 := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(r / κ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (div_pos hr hκ)).comp tendsto_natCast_atTop_atTop
    have htend : Filter.Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(r / κ))) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using h0.const_mul C
    exact htend.eventually (eventually_lt_nhds one_pos)
  have hle_ev : ∀ᶠ n : ℕ in Filter.atTop,
      constrainedQuantizationDimTerm r P S n ≤
        ENNReal.ofReal ((1 / κ - Real.log C / (r * Real.log (n : ℝ)))⁻¹) := by
    filter_upwards [Filter.eventually_ge_atTop 2, hev_coeff, hev_small,
      eventually_pos_one_div_sub_log_div hr hκ C] with n hn2 hCn hCsmall hden
    set Δ : ℝ :=
      constrainedQuantizationError n r P S - asymptoticConstrainedQuantizationError r P S
    by_cases hΔpos : 0 < Δ
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hnrpow_pos : 0 < (n : ℝ) ^ (r / κ) := Real.rpow_pos_of_pos hn_pos _
      have hprod : (n : ℝ) ^ (r / κ) * Δ < C := by
        rw [constrainedQuantizationCoeffTerm_def] at hCn
        exact (ENNReal.ofReal_lt_ofReal_iff hC_pos).1 hCn
      have hΔlt_div : Δ < C / (n : ℝ) ^ (r / κ) := (lt_div_iff₀' hnrpow_pos).2 hprod
      have hdiv_lt_one : C / (n : ℝ) ^ (r / κ) < 1 := by
        rwa [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      have hΔlt : Δ < 1 := hΔlt_div.trans hdiv_lt_one
      have hlog_cmp : Real.log Δ < Real.log C - (r / κ) * Real.log (n : ℝ) := by
        have hlt := Real.log_lt_log hΔpos hΔlt_div
        rwa [Real.log_div hC_pos.ne' hnrpow_pos.ne', Real.log_rpow hn_pos] at hlt
      have hneg_log_gt : (r / κ) * Real.log (n : ℝ) - Real.log C < -Real.log Δ := by linarith
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hrlogn_pos : 0 < r * Real.log (n : ℝ) := mul_pos hr hlogn_pos
      have hratio_gt :
          1 / κ - Real.log C / (r * Real.log (n : ℝ)) < -Real.log Δ / (r * Real.log (n : ℝ)) := by
        have hdiv_lt := div_lt_div_of_pos_right hneg_log_gt hrlogn_pos
        convert hdiv_lt using 1
        field_simp [hr.ne', hκ.ne', hlogn_pos.ne']
      have hinv_lt :
          r * Real.log (n : ℝ) / (-Real.log Δ) <
            (1 / κ - Real.log C / (r * Real.log (n : ℝ)))⁻¹ := by
        have h1 := inv_strictAnti₀ hden hratio_gt
        rwa [inv_div] at h1
      rw [constrainedQuantizationDimTerm_eq_of_mem_Ioo (by omega) hΔpos hΔlt]
      exact ENNReal.ofReal_le_ofReal hinv_lt.le
    · rw [constrainedQuantizationDimTerm_of_nonpos (le_of_not_gt hΔpos)]
      exact zero_le
  rw [← (tendsto_inv_sub_log_div_atTop hr hκ (c := C)).limsup_eq]
  exact Filter.limsup_le_limsup hle_ev

/-- Combined coefficient–dimension theorem: if `0 < C̲_{r,κ}(P; S)` and `C̄_{r,κ}(P; S) < ∞`,
then both the lower and upper constrained quantization dimensions equal `ENNReal.ofReal κ`. -/
theorem lower_upper_constrainedQuantizationDim_eq_of_pos_of_lt_top {r κ : ℝ} (hr : 0 < r)
    (hκ : 0 < κ) {P : Measure X} {S : Set X}
    (hpos : 0 < lowerConstrainedQuantizationCoeff r κ P S)
    (htop : upperConstrainedQuantizationCoeff r κ P S < ⊤) :
    lowerConstrainedQuantizationDim r P S = ENNReal.ofReal κ ∧
      upperConstrainedQuantizationDim r P S = ENNReal.ofReal κ := by
  have hlo := ofReal_le_lowerConstrainedQuantizationDim hr hκ hpos
  have hhi := upperConstrainedQuantizationDim_le_ofReal hr hκ htop
  have hmid := lowerConstrainedQuantizationDim_le_upper r P S
  exact ⟨le_antisymm (hmid.trans hhi) hlo, le_antisymm hhi (hlo.trans hmid)⟩

/-- Positive finite `κ`-dimensional constrained quantization coefficients imply existence of the
constrained quantization dimension. -/
theorem hasConstrainedQuantizationDim_of_coeff {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    {P : Measure X} {S : Set X}
    (hpos : 0 < lowerConstrainedQuantizationCoeff r κ P S)
    (htop : upperConstrainedQuantizationCoeff r κ P S < ⊤) :
    HasConstrainedQuantizationDim r P S := by
  obtain ⟨hlo, hhi⟩ := lower_upper_constrainedQuantizationDim_eq_of_pos_of_lt_top hr hκ hpos htop
  exact hlo.trans hhi.symm

/-- Positive finite `κ`-dimensional constrained quantization coefficients determine
`D_r(P; S) = ENNReal.ofReal κ`. -/
theorem constrainedQuantizationDim_eq_of_coeff {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    {P : Measure X} {S : Set X}
    (hpos : 0 < lowerConstrainedQuantizationCoeff r κ P S)
    (htop : upperConstrainedQuantizationCoeff r κ P S < ⊤) :
    constrainedQuantizationDim r P S = ENNReal.ofReal κ :=
  (constrainedQuantizationDim_def r P S).trans
    (lower_upper_constrainedQuantizationDim_eq_of_pos_of_lt_top hr hκ hpos htop).1

/-- Two-sided asymptotic power-law bounds `c ≤ n^{r/κ} (V_{n,r} - V_{∞,r}) ≤ C` (`0 < c`, `0 < C`)
yield positive finite coefficients and exact constrained quantization dimension `κ`. -/
theorem constrainedQuantizationDim_of_bounds {r κ c C : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hc : 0 < c) {P : Measure X} {S : Set X}
    (hlo :
      ∀ᶠ n : ℕ in Filter.atTop,
        c ≤ (n : ℝ) ^ (r / κ) *
          (constrainedQuantizationError n r P S -
            asymptoticConstrainedQuantizationError r P S))
    (hhi :
      ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ) ^ (r / κ) *
          (constrainedQuantizationError n r P S -
            asymptoticConstrainedQuantizationError r P S) ≤ C) :
    ENNReal.ofReal c ≤ lowerConstrainedQuantizationCoeff r κ P S ∧
      upperConstrainedQuantizationCoeff r κ P S ≤ ENNReal.ofReal C ∧
      HasConstrainedQuantizationDim r P S ∧
      constrainedQuantizationDim r P S = ENNReal.ofReal κ := by
  have hc_le : ENNReal.ofReal c ≤ lowerConstrainedQuantizationCoeff r κ P S := by
    rw [← Filter.liminf_const (f := (Filter.atTop : Filter ℕ)) (ENNReal.ofReal c)]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [hlo] with n hn
    exact ENNReal.ofReal_le_ofReal hn
  have hC_le : upperConstrainedQuantizationCoeff r κ P S ≤ ENNReal.ofReal C := by
    rw [← Filter.limsup_const (f := (Filter.atTop : Filter ℕ)) (ENNReal.ofReal C)]
    refine Filter.limsup_le_limsup ?_
    filter_upwards [hhi] with n hn
    exact ENNReal.ofReal_le_ofReal hn
  have hpos : 0 < lowerConstrainedQuantizationCoeff r κ P S :=
    (ENNReal.ofReal_pos.2 hc).trans_le hc_le
  have htop : upperConstrainedQuantizationCoeff r κ P S < ⊤ :=
    hC_le.trans_lt ENNReal.ofReal_lt_top
  exact ⟨hc_le, hC_le, hasConstrainedQuantizationDim_of_coeff hr hκ hpos htop,
    constrainedQuantizationDim_eq_of_coeff hr hκ hpos htop⟩

/-- If `n ^ (r / κ) * (V_{n,r}(P; S) - V_{∞,r}(P; S))` converges to `C`, then the
`κ`-dimensional coefficient term converges in `ℝ≥0∞` to `ENNReal.ofReal C`. -/
theorem tendsto_constrainedQuantizationCoeffTerm_of_tendsto {r κ C : ℝ} {P : Measure X}
    {S : Set X}
    (htend :
      Filter.Tendsto
        (fun n : ℕ ↦
          (n : ℝ) ^ (r / κ) *
            (constrainedQuantizationError n r P S -
              asymptoticConstrainedQuantizationError r P S))
        Filter.atTop (nhds C)) :
    Filter.Tendsto (constrainedQuantizationCoeffTerm r κ P S) Filter.atTop
      (nhds (ENNReal.ofReal C)) :=
  ENNReal.tendsto_ofReal htend

/-- Exact lower coefficient from a real asymptotic power law `n ^ (r / κ) * Δ_n → C`. -/
theorem lowerConstrainedQuantizationCoeff_eq_of_tendsto {r κ C : ℝ} {P : Measure X} {S : Set X}
    (htend :
      Filter.Tendsto
        (fun n : ℕ ↦
          (n : ℝ) ^ (r / κ) *
            (constrainedQuantizationError n r P S -
              asymptoticConstrainedQuantizationError r P S))
        Filter.atTop (nhds C)) :
    lowerConstrainedQuantizationCoeff r κ P S = ENNReal.ofReal C :=
  (tendsto_constrainedQuantizationCoeffTerm_of_tendsto htend).liminf_eq

/-- Exact upper coefficient from a real asymptotic power law `n ^ (r / κ) * Δ_n → C`. -/
theorem upperConstrainedQuantizationCoeff_eq_of_tendsto {r κ C : ℝ} {P : Measure X} {S : Set X}
    (htend :
      Filter.Tendsto
        (fun n : ℕ ↦
          (n : ℝ) ^ (r / κ) *
            (constrainedQuantizationError n r P S -
              asymptoticConstrainedQuantizationError r P S))
        Filter.atTop (nhds C)) :
    upperConstrainedQuantizationCoeff r κ P S = ENNReal.ofReal C :=
  (tendsto_constrainedQuantizationCoeffTerm_of_tendsto htend).limsup_eq

/-- Sharp coefficient and dimension evaluation from an explicit asymptotic power law
`n ^ (r / κ) * (V_{n,r}(P; S) - V_{∞,r}(P; S)) → C > 0`. -/
theorem constrainedQuantization_coeff_and_dim_of_tendsto {r κ C : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hC : 0 < C) {P : Measure X} {S : Set X}
    (htend :
      Filter.Tendsto
        (fun n : ℕ ↦
          (n : ℝ) ^ (r / κ) *
            (constrainedQuantizationError n r P S -
              asymptoticConstrainedQuantizationError r P S))
        Filter.atTop (nhds C)) :
    lowerConstrainedQuantizationCoeff r κ P S = ENNReal.ofReal C ∧
      upperConstrainedQuantizationCoeff r κ P S = ENNReal.ofReal C ∧
      HasConstrainedQuantizationCoeff r κ P S ∧
      constrainedQuantizationCoeff r κ P S = ENNReal.ofReal C ∧
      lowerConstrainedQuantizationDim r P S = ENNReal.ofReal κ ∧
      upperConstrainedQuantizationDim r P S = ENNReal.ofReal κ ∧
      HasConstrainedQuantizationDim r P S ∧
      constrainedQuantizationDim r P S = ENNReal.ofReal κ := by
  have hloC := lowerConstrainedQuantizationCoeff_eq_of_tendsto htend
  have hhiC := upperConstrainedQuantizationCoeff_eq_of_tendsto htend
  have hhasC : HasConstrainedQuantizationCoeff r κ P S := hloC.trans hhiC.symm
  have hcoeff : constrainedQuantizationCoeff r κ P S = ENNReal.ofReal C :=
    (constrainedQuantizationCoeff_def r κ P S).trans hloC
  have hpos : 0 < lowerConstrainedQuantizationCoeff r κ P S := by
    rw [hloC]; exact ENNReal.ofReal_pos.2 hC
  have htop : upperConstrainedQuantizationCoeff r κ P S < ⊤ := by
    rw [hhiC]; exact ENNReal.ofReal_lt_top
  obtain ⟨hloD, hhiD⟩ := lower_upper_constrainedQuantizationDim_eq_of_pos_of_lt_top hr hκ hpos htop
  have hdim : constrainedQuantizationDim r P S = ENNReal.ofReal κ :=
    (constrainedQuantizationDim_def r P S).trans hloD
  exact ⟨hloC, hhiC, hhasC, hcoeff, hloD, hhiD, hloD.trans hhiD.symm, hdim⟩

end CoeffDimEquivalence

/-! ### Non-Vacuity Witnesses on $\mathbb{R}$ -/

section Witnesses

/-- For `twoPointSymmMeasure` unconstrained on `ℝ`, every `n ≥ 2` achieves `0` quadratic error. -/
theorem constrainedQuantizationError_twoPointSymmMeasure_univ_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    constrainedQuantizationError n 2 twoPointSymmMeasure Set.univ = 0 := by
  refine le_antisymm ?_ (constrainedQuantizationError_nonneg n 2 twoPointSymmMeasure Set.univ)
  calc
    constrainedQuantizationError n 2 twoPointSymmMeasure Set.univ ≤
        constrainedQuantizationError 2 2 twoPointSymmMeasure Set.univ :=
      constrainedQuantizationError_antitone_nat Set.univ_nonempty (by omega) hn
    _ = 0 := constrainedQuantizationError_twoPointSymmMeasure_two

/-- The asymptotic quadratic error of `twoPointSymmMeasure` on `ℝ` is `0`. -/
theorem asymptoticConstrainedQuantizationError_twoPointSymmMeasure_univ :
    asymptoticConstrainedQuantizationError 2 twoPointSymmMeasure Set.univ = 0 :=
  asymptoticConstrainedQuantizationError_eq_of_eventually_eq
    (Filter.eventually_atTop.2 ⟨2, fun _ hn ↦
      constrainedQuantizationError_twoPointSymmMeasure_univ_eq_zero hn⟩)

/-- `twoPointSymmMeasure` has constrained quantization dimension `0` on `ℝ`. -/
theorem constrainedQuantizationDim_twoPointSymmMeasure_univ :
    HasConstrainedQuantizationDim 2 twoPointSymmMeasure Set.univ ∧
      constrainedQuantizationDim 2 twoPointSymmMeasure Set.univ = 0 :=
  have hev : ∀ᶠ n in Filter.atTop,
      constrainedQuantizationError n 2 twoPointSymmMeasure Set.univ = 0 :=
    Filter.eventually_atTop.2 ⟨2, fun _ hn ↦
      constrainedQuantizationError_twoPointSymmMeasure_univ_eq_zero hn⟩
  ⟨hasConstrainedQuantizationDim_of_eventually_eq hev,
    constrainedQuantizationDim_eq_zero_of_eventually_eq hev⟩

/-- Constrained to `[1, ∞)`, `twoPointSymmMeasure` has constant quadratic quantization error `2`
for all `n ≥ 1`. -/
theorem constrainedQuantizationError_twoPointSymmMeasure_ici_eq {n : ℕ} (hn : 1 ≤ n) :
    constrainedQuantizationError n 2 twoPointSymmMeasure (Set.Ici 1) = 2 := by
  refine le_antisymm ?_ ?_
  · calc
      constrainedQuantizationError n 2 twoPointSymmMeasure (Set.Ici 1) ≤
          constrainedQuantizationError 1 2 twoPointSymmMeasure (Set.Ici 1) :=
        constrainedQuantizationError_antitone_nat ⟨1, Set.self_mem_Ici⟩ le_rfl hn
      _ = 2 := constrainedQuantizationError_twoPointSymmMeasure_ici
  · refine le_constrainedQuantizationError hn ⟨1, Set.self_mem_Ici⟩ fun γ hγ hγS _ ↦ ?_
    rw [constrainedDistortion_def]
    have h1 : Integrable (fun x : ℝ ↦ Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1)) :=
      (integrable_dirac (by norm_num)).smul_measure (by simp)
    have h2 : Integrable (fun x : ℝ ↦ Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
      (integrable_dirac (by norm_num)).smul_measure (by simp)
    rw [twoPointSymmMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
    have hge2 : (2 : ℝ) ≤ Metric.infDist (-1 : ℝ) (γ : Set ℝ) := by
      refine (Metric.le_infDist hγ).2 fun a ha ↦ ?_
      have ha1 : (1 : ℝ) ≤ a := hγS ha
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    have hsq : (4 : ℝ) ≤ Metric.infDist (-1 : ℝ) (γ : Set ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    have hnonneg : 0 ≤ Metric.infDist (1 : ℝ) (γ : Set ℝ) ^ (2 : ℝ) :=
      Real.rpow_nonneg Metric.infDist_nonneg 2
    simp only [smul_eq_mul, hhalf]
    linarith

/-- Constrained to `[1, ∞)`, `twoPointSymmMeasure` has strictly positive asymptotic floor `2` and
dimension `0`. -/
theorem constrainedQuantizationDim_twoPointSymmMeasure_ici :
    asymptoticConstrainedQuantizationError 2 twoPointSymmMeasure (Set.Ici 1) = 2 ∧
      HasConstrainedQuantizationDim 2 twoPointSymmMeasure (Set.Ici 1) ∧
      constrainedQuantizationDim 2 twoPointSymmMeasure (Set.Ici 1) = 0 := by
  have hev : ∀ᶠ n in Filter.atTop,
      constrainedQuantizationError n 2 twoPointSymmMeasure (Set.Ici 1) = 2 :=
    Filter.eventually_atTop.2 ⟨1, fun _ hn ↦
      constrainedQuantizationError_twoPointSymmMeasure_ici_eq hn⟩
  exact ⟨asymptoticConstrainedQuantizationError_eq_of_eventually_eq hev,
    hasConstrainedQuantizationDim_of_eventually_eq hev,
    constrainedQuantizationDim_eq_zero_of_eventually_eq hev⟩

/-- Constrained to `[1, ∞)`, `unitIntervalUniformMeasure` has constant quadratic quantization error
`1 / 3` for all `n ≥ 1`. -/
theorem constrainedQuantizationError_unitIntervalUniformMeasure_ici_eq {n : ℕ} (hn : 1 ≤ n) :
    constrainedQuantizationError n 2 unitIntervalUniformMeasure (Set.Ici 1) = 1 / 3 := by
  refine le_antisymm ?_ ?_
  · calc
      constrainedQuantizationError n 2 unitIntervalUniformMeasure (Set.Ici 1) ≤
          constrainedQuantizationError 1 2 unitIntervalUniformMeasure (Set.Ici 1) :=
        constrainedQuantizationError_antitone_nat ⟨1, Set.self_mem_Ici⟩ le_rfl hn
      _ = 1 / 3 := constrainedQuantizationError_unitIntervalUniformMeasure_ici
  · refine le_constrainedQuantizationError hn ⟨1, Set.self_mem_Ici⟩ fun γ hγ hγS _ ↦ ?_
    have hint_inf := integrable_infDist_rpow (by norm_num : (0 : ℝ) ≤ 2)
      (hasFiniteMoment_unitIntervalUniformMeasure _) γ
    have hint_one : Integrable (fun x : ℝ ↦ dist x 1 ^ (2 : ℝ)) unitIntervalUniformMeasure := by
      simpa only [Finset.coe_singleton, Metric.infDist_singleton] using
        integrable_infDist_rpow (by norm_num) (hasFiniteMoment_unitIntervalUniformMeasure _) {1}
    have hmono : ∀ᵐ x ∂unitIntervalUniformMeasure,
        dist x 1 ^ (2 : ℝ) ≤ Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ) := by
      rw [unitIntervalUniformMeasure_def]
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have h1x : 1 - x ≤ Metric.infDist x (γ : Set ℝ) := by
        refine (Metric.le_infDist hγ).2 fun a ha ↦ ?_
        have ha1 : (1 : ℝ) ≤ a := hγS ha
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]
        linarith
      have hx1 : dist x 1 = 1 - x := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]
        ring
      rw [hx1]
      exact Real.rpow_le_rpow (sub_nonneg.2 hx.2) h1x (by norm_num)
    have hle := integral_mono_ae hint_one hint_inf hmono
    have h1 := constrainedDistortion_unitIntervalUniformMeasure_singleton 1
    rw [constrainedDistortion_singleton] at h1
    rw [constrainedDistortion_def]
    linarith

/-- Constrained to `[1, ∞)`, `unitIntervalUniformMeasure` has asymptotic floor `1 / 3` and
dimension `0`. -/
theorem constrainedQuantizationDim_unitIntervalUniformMeasure_ici :
    asymptoticConstrainedQuantizationError 2 unitIntervalUniformMeasure (Set.Ici 1) = 1 / 3 ∧
      HasConstrainedQuantizationDim 2 unitIntervalUniformMeasure (Set.Ici 1) ∧
      constrainedQuantizationDim 2 unitIntervalUniformMeasure (Set.Ici 1) = 0 := by
  have hev : ∀ᶠ n in Filter.atTop,
      constrainedQuantizationError n 2 unitIntervalUniformMeasure (Set.Ici 1) = 1 / 3 :=
    Filter.eventually_atTop.2 ⟨1, fun _ hn ↦
      constrainedQuantizationError_unitIntervalUniformMeasure_ici_eq hn⟩
  exact ⟨asymptoticConstrainedQuantizationError_eq_of_eventually_eq hev,
    hasConstrainedQuantizationDim_of_eventually_eq hev,
    constrainedQuantizationDim_eq_zero_of_eventually_eq hev⟩

private theorem intervalIntegral_sq_sub (a u v : ℝ) :
    ∫ x in u..v, (x - a) ^ 2 = ((v - a) ^ 3 - (u - a) ^ 3) / 3 := by
  rw [intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ y ^ 2) a]
  have hderiv : ∀ x ∈ Set.uIcc (u - a) (v - a),
      HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * t ^ 3) (x ^ 2) x := fun x _ ↦ by
    convert (hasDerivAt_pow 3 x).const_mul (1 / 3 : ℝ) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow 2).intervalIntegrable _ _)]
  ring

private theorem cubic_sum_ge {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ 3 / (s.card : ℝ) ^ 2 ≤ ∑ i ∈ s, (f i) ^ 3 := by
  let k : ℝ := (s.card : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.2 hs.card_pos
  have hk_ne : k ≠ 0 := hk_pos.ne'
  let c : ℝ := (∑ i ∈ s, f i) / k
  have hc_nonneg : 0 ≤ c := div_nonneg (Finset.sum_nonneg hf) hk_pos.le
  have hsum_diff : ∑ i ∈ s, (f i - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp only [c, k]
    rw [mul_div_cancel₀ _ hk_ne, sub_self]
  have hterm : ∀ i ∈ s, 0 ≤ (f i) ^ 3 - c ^ 3 - 3 * c ^ 2 * (f i - c) := by
    intro i hi
    have hid : (f i) ^ 3 - c ^ 3 - 3 * c ^ 2 * (f i - c) = (f i - c) ^ 2 * (f i + 2 * c) := by
      ring
    rw [hid]
    exact mul_nonneg (sq_nonneg _) (by linarith [hf i hi])
  have hsum_nonneg := Finset.sum_nonneg hterm
  have hsum_eq :
      ∑ i ∈ s, ((f i) ^ 3 - c ^ 3 - 3 * c ^ 2 * (f i - c)) =
        (∑ i ∈ s, (f i) ^ 3) - (∑ i ∈ s, f i) ^ 3 / k ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      hsum_diff, mul_zero, sub_zero]
    dsimp only [c]
    field_simp [hk_ne]
    ring
  linarith

private theorem setIntegral_sq_sub_ge_volume_cube {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Icc (0 : ℝ) 1) (a : ℝ) :
    (volume.real A) ^ 3 / 12 ≤ ∫ x in A, (x - a) ^ 2 ∂volume := by
  let ℓ : ℝ := volume.real A
  have hℓ : 0 ≤ ℓ := measureReal_nonneg
  have hfin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono hsub)
  let I : Set ℝ := Set.Icc (a - ℓ / 2) (a + ℓ / 2)
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hI_vol : volume I = ENNReal.ofReal ℓ := by rw [Real.volume_Icc]; congr 1; ring
  have hI_fin : volume I ≠ ⊤ := hI_vol ▸ ENNReal.ofReal_ne_top
  have hI_real : volume.real I = ℓ := by rw [measureReal_def, hI_vol, ENNReal.toReal_ofReal hℓ]
  have hdiff_eq : volume.real (A \ I) = volume.real (I \ A) := by
    have hA_split := measureReal_inter_add_sdiff (s := A) hI_meas hfin
    have hI_split := measureReal_inter_add_sdiff (s := I) hA hI_fin
    rw [Set.inter_comm] at hI_split
    have : volume.real A = volume.real I := hI_real.symm
    linarith
  have hcont : Continuous fun x : ℝ ↦ (x - a) ^ 2 := (continuous_id.sub continuous_const).pow 2
  have hAI_int : IntegrableOn (fun x : ℝ ↦ (x - a) ^ 2) (A \ I) volume :=
    hcont.integrableOn_Icc.mono_set (Set.sdiff_subset.trans hsub)
  have hIA_int : IntegrableOn (fun x : ℝ ↦ (x - a) ^ 2) (I \ A) volume :=
    hcont.integrableOn_Icc.mono_set Set.sdiff_subset
  have hAnI_int : IntegrableOn (fun x : ℝ ↦ (x - a) ^ 2) (A ∩ I) volume :=
    hcont.integrableOn_Icc.mono_set (Set.inter_subset_left.trans hsub)
  have hAI_fin : volume (A \ I) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.sdiff_subset)
  have hIA_fin : volume (I \ A) ≠ ⊤ := ne_top_of_le_ne_top hI_fin (measure_mono Set.sdiff_subset)
  have hAI_ge : (ℓ / 2) ^ 2 * volume.real (A \ I) ≤ ∫ x in A \ I, (x - a) ^ 2 ∂volume := by
    have hpt : ∀ x ∈ A \ I, (ℓ / 2) ^ 2 ≤ (x - a) ^ 2 := fun x ⟨_, hxI⟩ ↦ by
      simp only [I, Set.mem_Icc, not_and_or, not_le] at hxI
      have habs : ℓ / 2 ≤ |x - a| := by
        rcases hxI with hx | hx <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]]
        · linarith
        · linarith
      exact (sq_le_sq' (by linarith) habs).trans_eq (sq_abs _)
    calc
      (ℓ / 2) ^ 2 * volume.real (A \ I) = ∫ _ in A \ I, (ℓ / 2) ^ 2 ∂volume := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in A \ I, (x - a) ^ 2 ∂volume :=
        setIntegral_mono_on (integrableOn_const hAI_fin) hAI_int (hA.diff hI_meas) hpt
  have hIA_le : ∫ x in I \ A, (x - a) ^ 2 ∂volume ≤ (ℓ / 2) ^ 2 * volume.real (I \ A) := by
    have hpt : ∀ x ∈ I \ A, (x - a) ^ 2 ≤ (ℓ / 2) ^ 2 := fun x ⟨hxI, _⟩ ↦ by
      simp only [I, Set.mem_Icc] at hxI
      have habs : |x - a| ≤ ℓ / 2 := abs_le.2 ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
      exact (sq_abs _).symm.trans_le (sq_le_sq' (by linarith [abs_nonneg (x - a)]) habs)
    calc
      ∫ x in I \ A, (x - a) ^ 2 ∂volume ≤ ∫ _ in I \ A, (ℓ / 2) ^ 2 ∂volume :=
        setIntegral_mono_on hIA_int (integrableOn_const hIA_fin) (hI_meas.diff hA) hpt
      _ = (ℓ / 2) ^ 2 * volume.real (I \ A) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hA_eq : ∫ x in A, (x - a) ^ 2 ∂volume =
      (∫ x in A ∩ I, (x - a) ^ 2 ∂volume) + ∫ x in A \ I, (x - a) ^ 2 ∂volume := by
    nth_rw 1 [← Set.inter_union_sdiff A I]
    exact setIntegral_union (Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right)
      (hA.diff hI_meas) hAnI_int hAI_int
  have hI_eq : ∫ x in I, (x - a) ^ 2 ∂volume =
      (∫ x in A ∩ I, (x - a) ^ 2 ∂volume) + ∫ x in I \ A, (x - a) ^ 2 ∂volume := by
    have hunion : (A ∩ I) ∪ (I \ A) = I := by rw [Set.inter_comm]; exact Set.inter_union_sdiff I A
    nth_rw 1 [← hunion]
    exact setIntegral_union (Disjoint.mono_left Set.inter_subset_left disjoint_sdiff_self_right)
      (hI_meas.diff hA) hAnI_int hIA_int
  have hI_val : ∫ x in I, (x - a) ^ 2 ∂volume = ℓ ^ 3 / 12 := by
    dsimp only [I]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : a - ℓ / 2 ≤ a + ℓ / 2),
      intervalIntegral_sq_sub]
    ring
  rw [hdiff_eq] at hAI_ge
  linarith

private theorem constrainedQuantizationError_unitIntervalUniformMeasure_univ_le {n : ℕ}
    (hn : 1 ≤ n) :
    constrainedQuantizationError n 2 unitIntervalUniformMeasure Set.univ ≤
      1 / (12 * (n : ℝ) ^ 2) := by
  classical
  let pts : Fin n → ℝ := fun i ↦ (2 * (i : ℝ) + 1) / (2 * (n : ℝ))
  let γ : Finset ℝ := Finset.univ.image pts
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hγ_ne : γ.Nonempty := hfin_ne.image pts
  have hγ_card : γ.card ≤ n := (Finset.card_image_le).trans (by simp)
  refine (constrainedQuantizationError_le hγ_ne (Set.subset_univ _) hγ_card).trans ?_
  rw [constrainedDistortion_def, unitIntervalUniformMeasure_def,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let b : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hint_inf : ∀ k : ℕ,
      IntervalIntegrable (fun x : ℝ ↦ Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ)) volume (b k)
        (b (k + 1)) := fun k ↦
    ((Metric.continuous_infDist_pt (γ : Set ℝ)).rpow_const
      fun _ ↦ Or.inr (by norm_num)).intervalIntegrable _ _
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (a := b)
    (f := fun x : ℝ ↦ Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ)) (n := n)
    (fun k _ ↦ hint_inf k)
  rw [show b 0 = 0 by simp [b], show b n = 1 by simp [b, hn0]] at hsplit
  rw [← hsplit]
  have hterm : ∀ k ∈ Finset.range n,
      ∫ x in b k..b (k + 1), Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ) ≤ 1 / (12 * (n : ℝ) ^ 3) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.1 hk
    let mid : ℝ := pts ⟨k, hk_lt⟩
    have hmid_mem : mid ∈ (γ : Set ℝ) :=
      Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨k, hk_lt⟩, Finset.mem_univ _, rfl⟩)
    have hble : b k ≤ b (k + 1) := by dsimp only [b]; gcongr; exact Nat.cast_le.2 (Nat.le_succ k)
    have hle_pt : ∀ x ∈ Set.Icc (b k) (b (k + 1)),
        Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ) ≤ (x - mid) ^ 2 := fun x _ ↦
      (Real.rpow_le_rpow Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hmid_mem)
        (by norm_num)).trans_eq (by rw [Real.rpow_two, Real.dist_eq, sq_abs])
    have hquad_int : IntervalIntegrable (fun x : ℝ ↦ (x - mid) ^ 2) volume (b k) (b (k + 1)) :=
      ((continuous_id.sub continuous_const).pow 2).intervalIntegrable _ _
    have hquad_val : ∫ x in b k..b (k + 1), (x - mid) ^ 2 = 1 / (12 * (n : ℝ) ^ 3) := by
      rw [intervalIntegral_sq_sub]; dsimp only [b, mid, pts]; push_cast; field_simp [hn0]; ring
    exact (intervalIntegral.integral_mono_on hble (hint_inf k) hquad_int hle_pt).trans_eq
      hquad_val
  calc
    ∑ k ∈ Finset.range n, ∫ x in b k..b (k + 1), Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ) ≤
        ∑ _k ∈ Finset.range n, (1 / (12 * (n : ℝ) ^ 3) : ℝ) := Finset.sum_le_sum hterm
    _ = 1 / (12 * (n : ℝ) ^ 2) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hn0]

private theorem le_constrainedQuantizationError_unitIntervalUniformMeasure_univ {n : ℕ}
    (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) ^ 2) ≤
      constrainedQuantizationError n 2 unitIntervalUniformMeasure Set.univ := by
  refine le_constrainedQuantizationError hn Set.univ_nonempty fun γ hγ _ hcard ↦ ?_
  obtain ⟨V, hmeas, hdisj, hcov, hsub⟩ := exists_measurable_voronoiPartition hγ
  have hP := hasFiniteMoment_unitIntervalUniformMeasure (ENNReal.ofReal 2)
  rw [constrainedDistortion_eq_sum_setIntegral_of_voronoiPartition (by norm_num) hP hmeas hdisj hcov
    (fun a ha ↦ (hsub a ha).2)]
  have hcell_eq : ∀ a ∈ γ,
      ∫ x in V a, dist x a ^ (2 : ℝ) ∂unitIntervalUniformMeasure =
        ∫ x in V a ∩ Set.Icc (0 : ℝ) 1, (x - a) ^ 2 ∂volume := fun a ha ↦ by
    rw [unitIntervalUniformMeasure_def, Measure.restrict_restrict (hmeas a ha)]
    refine setIntegral_congr_fun ((hmeas a ha).inter measurableSet_Icc) fun x _ ↦ ?_
    rw [Real.rpow_two, Real.dist_eq, sq_abs]
  rw [Finset.sum_congr rfl hcell_eq]
  have hcell_ge : ∀ a ∈ γ,
      (volume.real (V a ∩ Set.Icc (0 : ℝ) 1)) ^ 3 / 12 ≤
        ∫ x in V a ∩ Set.Icc (0 : ℝ) 1, (x - a) ^ 2 ∂volume := fun a ha ↦
    setIntegral_sq_sub_ge_volume_cube
      ((hmeas a ha).inter measurableSet_Icc) Set.inter_subset_right a
  have hvol_sum : ∑ a ∈ γ, volume.real (V a ∩ Set.Icc (0 : ℝ) 1) = 1 := by
    have hdisj_inter : (γ : Set ℝ).PairwiseDisjoint fun a ↦ V a ∩ Set.Icc (0 : ℝ) 1 :=
      fun a ha b hb hab ↦ (hdisj ha hb hab).mono Set.inter_subset_left Set.inter_subset_left
    have hunion_inter : (⋃ a ∈ γ, V a ∩ Set.Icc (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_and_right]
      refine ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ?_⟩
      rcases Set.mem_iUnion₂.1 (hcov.symm ▸ Set.mem_univ x) with ⟨a, ha, hva⟩
      exact ⟨⟨a, ha, hva⟩, hx⟩
    have hadd := measureReal_biUnion_finset hdisj_inter
      (fun a ha ↦ (hmeas a ha).inter measurableSet_Icc)
      (fun a _ ↦ ne_top_of_le_ne_top (isCompact_Icc.measure_ne_top (μ := volume))
        (measure_mono Set.inter_subset_right))
    rw [hunion_inter] at hadd
    rw [← hadd, measureReal_def, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hcubic := cubic_sum_ge γ hγ (fun a ↦ volume.real (V a ∩ Set.Icc (0 : ℝ) 1))
    (fun _ _ ↦ measureReal_nonneg)
  rw [hvol_sum, one_pow] at hcubic
  have hcard_le : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (γ.card : ℝ) ^ 2 := by
    have : (0 : ℝ) < (γ.card : ℝ) := Nat.cast_pos.2 hγ.card_pos
    gcongr
  calc
    1 / (12 * (n : ℝ) ^ 2) = (1 / (n : ℝ) ^ 2) / 12 := by ring
    _ ≤ (1 / (γ.card : ℝ) ^ 2) / 12 := by gcongr
    _ ≤ (∑ a ∈ γ, (volume.real (V a ∩ Set.Icc (0 : ℝ) 1)) ^ 3) / 12 := by gcongr
    _ = ∑ a ∈ γ, (volume.real (V a ∩ Set.Icc (0 : ℝ) 1)) ^ 3 / 12 := Finset.sum_div _ _ _
    _ ≤ ∑ a ∈ γ, ∫ x in V a ∩ Set.Icc (0 : ℝ) 1, (x - a) ^ 2 ∂volume :=
      Finset.sum_le_sum hcell_ge

/-- Exact `n`-point unconstrained quadratic quantization error of `Unif([0, 1])`:
`V_{n,2}(Unif([0, 1]); ℝ) = 1 / (12 * n ^ 2)` for every `n ≥ 1`. -/
theorem constrainedQuantizationError_unitIntervalUniformMeasure_univ_eq {n : ℕ} (hn : 1 ≤ n) :
    constrainedQuantizationError n 2 unitIntervalUniformMeasure Set.univ =
      1 / (12 * (n : ℝ) ^ 2) :=
  le_antisymm (constrainedQuantizationError_unitIntervalUniformMeasure_univ_le hn)
    (le_constrainedQuantizationError_unitIntervalUniformMeasure_univ hn)

/-- The asymptotic quadratic quantization error of `Unif([0, 1])` on `ℝ` is `0`. -/
theorem asymptoticConstrainedQuantizationError_unitIntervalUniformMeasure_univ :
    asymptoticConstrainedQuantizationError 2 unitIntervalUniformMeasure Set.univ = 0 := by
  refine asymptoticConstrainedQuantizationError_eq_of_tendsto ?_
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (12 * (n : ℝ) ^ 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop))
  refine hpow.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (constrainedQuantizationError_unitIntervalUniformMeasure_univ_eq hn).symm

private theorem tendsto_unitIntervalUniformMeasure_univ :
    Filter.Tendsto
      (fun n : ℕ ↦
        (n : ℝ) ^ ((2 : ℝ) / 1) *
          (constrainedQuantizationError n 2 unitIntervalUniformMeasure Set.univ -
            asymptoticConstrainedQuantizationError 2 unitIntervalUniformMeasure Set.univ))
      Filter.atTop (nhds (1 / 12 : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [constrainedQuantizationError_unitIntervalUniformMeasure_univ_eq hn,
    asymptoticConstrainedQuantizationError_unitIntervalUniformMeasure_univ, sub_zero, div_one,
    Real.rpow_two]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp [hn0]

/-- For `Unif([0, 1])` on `ℝ`, the `1`-dimensional quadratic quantization coefficient exists and
equals `1 / 12`. -/
theorem constrainedQuantizationCoeff_unitIntervalUniformMeasure_univ :
    HasConstrainedQuantizationCoeff 2 1 unitIntervalUniformMeasure Set.univ ∧
      constrainedQuantizationCoeff 2 1 unitIntervalUniformMeasure Set.univ =
        ENNReal.ofReal (1 / 12) := by
  have hres := constrainedQuantization_coeff_and_dim_of_tendsto (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 12) tendsto_unitIntervalUniformMeasure_univ
  exact ⟨hres.2.2.1, hres.2.2.2.1⟩

/-- `Unif([0, 1])` has constrained quantization dimension `1` on `ℝ`. -/
theorem constrainedQuantizationDim_unitIntervalUniformMeasure_univ :
    HasConstrainedQuantizationDim 2 unitIntervalUniformMeasure Set.univ ∧
      constrainedQuantizationDim 2 unitIntervalUniformMeasure Set.univ = 1 := by
  have hres := constrainedQuantization_coeff_and_dim_of_tendsto (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 12) tendsto_unitIntervalUniformMeasure_univ
  refine ⟨hres.2.2.2.2.2.2.1, ?_⟩
  simpa only [ENNReal.ofReal_one] using hres.2.2.2.2.2.2.2

end Witnesses

end PaperLib.InformationTheory

end
