module

public import PaperLib.Analysis.HomogeneousHardy.Polynomial

/-!
# Admissible $(p, q, s)$-Atoms on the CR Heisenberg Group and Tempered Pairing

This module defines admissible triples `(p, q, s)` and $(p, q, s)$-atoms on `CRHeisenberg n`,
develops their $L^1$, translation, and anisotropic Carnot dilation properties, introduces the
Heisenberg Schwartz seminorm `heisenbergSchwartzNorm`, proves the uniform atomic pairing bound
$\left|\int_{\mathbb{H}^n} a(x)\,\varphi(x)\,dV(x)\right| \le C\,\|\varphi\|_{\mathcal{S}, s+1}$
and unconditional convergence of $\ell^p$-weighted atomic series in `TemperedDist n`, and
exhibits an explicit nontrivial $(1, \infty, 0)$-atom on `CRHeisenberg n`.

## Main declarations

- `CRHeisenberg.IsAdmissibleTriple`: admissibility $0 < p \le 1 \le q \le \infty$, $p \ne q$, and
  $s \ge \lfloor Q (1/p - 1) \rfloor$, with `CRHeisenberg.IsAdmissibleTriple.s_nonneg`,
  `CRHeisenberg.IsAdmissibleTriple.q_ne_zero`, and
  `CRHeisenberg.IsAdmissibleTriple.tail_exponent_pos`.
- `CRHeisenberg.IsAtom`: $(p, q, s)$-atoms on `CRHeisenberg n` with $L^1$ bounds
  (`CRHeisenberg.IsAtom.eLpNorm_one_le`, `CRHeisenberg.IsAtom.integrable`,
  `CRHeisenberg.IsAtom.integral_norm_le`), $L^\infty$ bound
  (`CRHeisenberg.IsAtom.ae_norm_le_of_top`), continuous convenience constructor
  (`CRHeisenberg.IsAtom.of_continuous_top`), left translation
  invariance (`CRHeisenberg.IsAtom.leftTranslate`), and Carnot dilation equivariance
  (`CRHeisenberg.IsAtom.dilation`, `CRHeisenberg.IsAtom.toUnitBall`,
  `CRHeisenberg.IsAtom.ofUnitBall`).
- `CRHeisenberg.heisenbergSchwartzNorm`: the Heisenberg Schwartz norm
  $\|\varphi\|_{\mathcal{S}, N}$ with `CRHeisenberg.heisenbergSchwartzNorm_nonneg`,
  `CRHeisenberg.heisenbergSchwartzNorm_le_sup_seminorm`, and
  `CRHeisenberg.mul_norm_iteratedFDeriv_le_heisenbergSchwartzNorm`.
- `CRHeisenberg.exists_atom_schwartz_pairing_const`,
  `CRHeisenberg.exists_atom_seminorm_pairing_const`: uniform pairing bounds for $(p, q, s)$-atoms
  against `SchwartzSpace n`.
- `CRHeisenberg.summable_norm_of_summable_norm_rpow`,
  `CRHeisenberg.summable_atom_schwartz_pairing`,
  `CRHeisenberg.hasSum_toTemperedDist_of_atoms`, `CRHeisenberg.toTemperedDist_tsum_apply`:
  $\ell^p \hookrightarrow \ell^1$ summability ($0 < p \le 1$) and unconditional convergence of
  atomic series in `TemperedDist n`.
- `CRHeisenberg.simpleStepAtom`, `CRHeisenberg.isAtom_simpleStepAtom`: explicit nontrivial
  $(1, \infty, 0)$-atom on `CRHeisenberg n`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal SchwartzMap

namespace CRHeisenberg

/-! ### 1. Admissible Triples `(p, q, s)` -/

section AdmissibleTriple

/-- An ordered triple `(p, q, s)` is **admissible** on `CRHeisenberg n` when $0 < p \le 1 \le q
\le \infty$, $p \ne q$, and $s \in \mathbb{Z}$ satisfies $s \ge \lfloor Q (1/p - 1) \rfloor$
with homogeneous dimension $Q = 2n + 2$. -/
def IsAdmissibleTriple (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℤ) : Prop :=
  0 < p ∧ p ≤ 1 ∧ 1 ≤ q ∧ ENNReal.ofReal p ≠ q ∧
    Int.floor ((homogDim n : ℝ) * (1 / p - 1)) ≤ s

/-- Definitional unfolding of `CRHeisenberg.IsAdmissibleTriple`. -/
theorem isAdmissibleTriple_def (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℤ) :
    IsAdmissibleTriple n p q s =
      (0 < p ∧ p ≤ 1 ∧ 1 ≤ q ∧ ENNReal.ofReal p ≠ q ∧
        Int.floor ((homogDim n : ℝ) * (1 / p - 1)) ≤ s) :=
  rfl

@[simp, grind =]
theorem isAdmissibleTriple_iff (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℤ) :
    IsAdmissibleTriple n p q s ↔
      0 < p ∧ p ≤ 1 ∧ 1 ≤ q ∧ ENNReal.ofReal p ≠ q ∧
        Int.floor ((homogDim n : ℝ) * (1 / p - 1)) ≤ s :=
  Iff.rfl

theorem IsAdmissibleTriple.p_pos {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (h : IsAdmissibleTriple n p q s) : 0 < p := h.1

theorem IsAdmissibleTriple.p_le_one {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (h : IsAdmissibleTriple n p q s) : p ≤ 1 := h.2.1

theorem IsAdmissibleTriple.one_le_q {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (h : IsAdmissibleTriple n p q s) : 1 ≤ q := h.2.2.1

theorem IsAdmissibleTriple.ofReal_p_ne_q {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (h : IsAdmissibleTriple n p q s) : ENNReal.ofReal p ≠ q := h.2.2.2.1

theorem IsAdmissibleTriple.floor_le_s {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (h : IsAdmissibleTriple n p q s) : Int.floor ((homogDim n : ℝ) * (1 / p - 1)) ≤ s :=
  h.2.2.2.2

/-- Any admissible vanishing-moment order `s : ℤ` is nonnegative. -/
theorem IsAdmissibleTriple.s_nonneg {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (h : IsAdmissibleTriple n p q s) : 0 ≤ s := by
  have h1p : 1 ≤ 1 / p := one_le_one_div h.p_pos h.p_le_one
  have hprod : 0 ≤ (homogDim n : ℝ) * (1 / p - 1) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1p)
  exact (Int.floor_nonneg.mpr hprod).trans h.floor_le_s

/-- Any admissible integrability exponent `q : ℝ≥0∞` is nonzero. -/
theorem IsAdmissibleTriple.q_ne_zero {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (h : IsAdmissibleTriple n p q s) : q ≠ 0 :=
  (zero_lt_one.trans_le h.one_le_q).ne'

/-- Positivity of the atomic Taylor tail exponent $Q (1 - 1/p) + s + 1$ for every admissible
triple `(p, q, s)`. -/
theorem IsAdmissibleTriple.tail_exponent_pos {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (h : IsAdmissibleTriple n p q s) :
    0 < (homogDim n : ℝ) * (1 - 1 / p) + (s.toNat + 1 : ℝ) := by
  have hs_nat : (s.toNat : ℝ) = (s : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h.s_nonneg
  have hlt := Int.lt_floor_add_one ((homogDim n : ℝ) * (1 / p - 1))
  have hle : (Int.floor ((homogDim n : ℝ) * (1 / p - 1)) : ℝ) ≤ (s : ℝ) :=
    Int.cast_le.mpr h.floor_le_s
  rw [hs_nat]
  linarith

end AdmissibleTriple

/-! ### 2. Haar Ball Measure Helpers -/

section BallHelpers

variable {n : ℕ}

private lemma haarMeasure_ball_one_pos {R : ℝ} (hR : 0 < R) :
    0 < HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) R) :=
  Metric.isOpen_ball.measure_pos _ ⟨1, Metric.mem_ball_self hR⟩

private lemma haarMeasure_ball_one_ne_top {R : ℝ} (hR : 0 < R) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) R) ≠ ⊤ := by
  have h1 : HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) 1) <
      ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top
  rw [haarMeasure_ball 1 hR]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1.ne

private lemma haarMeasure_ball_eq_ball_one (x₀ : CRHeisenberg n) {R : ℝ} (hR : 0 < R) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball x₀ R) =
      HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) R) := by
  rw [haarMeasure_ball x₀ hR, haarMeasure_ball 1 hR]

private lemma haarMeasure_ball_one_toReal_pos {R : ℝ} (hR : 0 < R) :
    0 < (HomogeneousGroup.haarMeasure (CRHeisenberg n)
      (Metric.ball (1 : CRHeisenberg n) R)).toReal :=
  ENNReal.toReal_pos (haarMeasure_ball_one_pos hR).ne' (haarMeasure_ball_one_ne_top hR)

private lemma haarMeasure_ball_one_rpow_eq_ofReal {R : ℝ} (hR : 0 < R) (t : ℝ) :
    (HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) R)) ^ t =
      ENNReal.ofReal ((HomogeneousGroup.haarMeasure (CRHeisenberg n)
        (Metric.ball (1 : CRHeisenberg n) R)).toReal ^ t) := by
  conv_lhs =>
    rw [← ENNReal.ofReal_toReal (haarMeasure_ball_one_ne_top (n := n) hR)]
  exact ENNReal.ofReal_rpow_of_pos (haarMeasure_ball_one_toReal_pos hR)

end BallHelpers

/-! ### 3. $(p, q, s)$-Atoms on `CRHeisenberg n` -/

section Atoms

/-- A measurable function `a : CRHeisenberg n → ℂ` is a **$(p, q, s)$-atom** centered at
`x₀ : CRHeisenberg n` of radius `R > 0` if `(p, q, s)` is admissible, `a` vanishes outside
`Metric.ball x₀ R`, satisfies the $L^q$-size bound
`eLpNorm a q μ ≤ μ (Metric.ball 1 R) ^ ((q.toReal)⁻¹ - p⁻¹)` (with `1 / ∞ := 0`), and has
vanishing moments against every polynomial in `homogPolySubmodule n s.toNat`. -/
def IsAtom (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℤ) (x₀ : CRHeisenberg n) (R : ℝ)
    (a : CRHeisenberg n → ℂ) : Prop :=
  IsAdmissibleTriple n p q s ∧
    0 < R ∧
    AEStronglyMeasurable a (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ∧
    (∀ x, x ∉ Metric.ball x₀ R → a x = 0) ∧
    eLpNorm a q (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ≤
      (HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) R)) ^
        ((q.toReal)⁻¹ - p⁻¹) ∧
    (∀ P ∈ homogPolySubmodule n s.toNat,
      ∫ x : CRHeisenberg n, a x * P x ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = 0)

/-- Definitional unfolding of `CRHeisenberg.IsAtom`. -/
theorem isAtom_def (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℤ) (x₀ : CRHeisenberg n) (R : ℝ)
    (a : CRHeisenberg n → ℂ) :
    IsAtom n p q s x₀ R a =
      (IsAdmissibleTriple n p q s ∧
        0 < R ∧
        AEStronglyMeasurable a (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ∧
        (∀ x, x ∉ Metric.ball x₀ R → a x = 0) ∧
        eLpNorm a q (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ≤
          (HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) R)) ^
            ((q.toReal)⁻¹ - p⁻¹) ∧
        (∀ P ∈ homogPolySubmodule n s.toNat,
          ∫ x : CRHeisenberg n, a x * P x ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = 0)) :=
  rfl

@[simp, grind =]
theorem isAtom_iff (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℤ) (x₀ : CRHeisenberg n) (R : ℝ)
    (a : CRHeisenberg n → ℂ) :
    IsAtom n p q s x₀ R a ↔
      IsAdmissibleTriple n p q s ∧
        0 < R ∧
        AEStronglyMeasurable a (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ∧
        (∀ x, x ∉ Metric.ball x₀ R → a x = 0) ∧
        eLpNorm a q (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ≤
          (HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) R)) ^
            ((q.toReal)⁻¹ - p⁻¹) ∧
        (∀ P ∈ homogPolySubmodule n s.toNat,
          ∫ x : CRHeisenberg n, a x * P x ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = 0) :=
  Iff.rfl

variable {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ} {x₀ : CRHeisenberg n} {R : ℝ}
  {a : CRHeisenberg n → ℂ}

/-- Admissibility of the triple `(p, q, s)` extracted from `IsAtom`. -/
theorem IsAtom.admissible (ha : IsAtom n p q s x₀ R a) : IsAdmissibleTriple n p q s :=
  ha.1

/-- Positivity of the supporting ball radius `R` of an atom. -/
theorem IsAtom.radius_pos (ha : IsAtom n p q s x₀ R a) : 0 < R :=
  ha.2.1

/-- Haar measurability of an atom. -/
theorem IsAtom.aestronglyMeasurable (ha : IsAtom n p q s x₀ R a) :
    AEStronglyMeasurable a (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
  ha.2.2.1

/-- Support condition of an atom: `a x = 0` outside `Metric.ball x₀ R`. -/
theorem IsAtom.eq_zero_of_notMem (ha : IsAtom n p q s x₀ R a) {x : CRHeisenberg n}
    (hx : x ∉ Metric.ball x₀ R) : a x = 0 :=
  ha.2.2.2.1 x hx

/-- Size bound of an atom in `L^q`. -/
theorem IsAtom.eLpNorm_le (ha : IsAtom n p q s x₀ R a) :
    eLpNorm a q (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ≤
      (HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) R)) ^
        ((q.toReal)⁻¹ - p⁻¹) :=
  ha.2.2.2.2.1

/-- Moment vanishing of an atom against every homogeneous polynomial of degree `≤ s.toNat`. -/
theorem IsAtom.integral_mul_poly_eq_zero (ha : IsAtom n p q s x₀ R a) {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s.toNat) :
    ∫ x : CRHeisenberg n, a x * P x ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = 0 :=
  ha.2.2.2.2.2 P hP

/-- Every $(p, q, s)$-atom belongs to `L^q` with respect to Haar measure. -/
theorem IsAtom.memLp_q (ha : IsAtom n p q s x₀ R a) :
    MemLp a q (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  refine ha.eLpNorm_le.trans_lt ?_
  rw [haarMeasure_ball_one_rpow_eq_ofReal ha.radius_pos]
  exact ENNReal.ofReal_lt_top

/-- Hölder $L^1$ bound for any $(p, q, s)$-atom:
`eLpNorm a 1 μ ≤ μ (Metric.ball 1 R) ^ (1 - p⁻¹)`. -/
theorem IsAtom.eLpNorm_one_le (ha : IsAtom n p q s x₀ R a) :
    eLpNorm a 1 (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ≤
      (HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) R)) ^
        (1 - p⁻¹) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let B := Metric.ball x₀ R
  have hsupp : Function.support a ⊆ B :=
    Function.support_subset_iff'.mpr fun x hx ↦ ha.eq_zero_of_notMem hx
  have hres1 : eLpNorm a 1 μ = eLpNorm a 1 (μ.restrict B) :=
    (eLpNorm_restrict_eq_of_support_subset ha.aestronglyMeasurable hsupp).symm
  have hresq : eLpNorm a q μ = eLpNorm a q (μ.restrict B) :=
    (eLpNorm_restrict_eq_of_support_subset ha.aestronglyMeasurable hsupp).symm
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := μ.restrict B) (f := a) ha.admissible.one_le_q ha.aestronglyMeasurable.restrict
  have huniv : (μ.restrict B) Set.univ = μ (Metric.ball (1 : CRHeisenberg n) R) := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact haarMeasure_ball_eq_ball_one x₀ ha.radius_pos
  have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal = 1 - (q.toReal)⁻¹ := by
    simp [one_div]
  rw [huniv, hexp, ← hres1, ← hresq] at hholder
  have hmul : eLpNorm a q μ *
      (μ (Metric.ball (1 : CRHeisenberg n) R)) ^ (1 - (q.toReal)⁻¹) ≤
      (μ (Metric.ball (1 : CRHeisenberg n) R)) ^ ((q.toReal)⁻¹ - p⁻¹) *
        (μ (Metric.ball (1 : CRHeisenberg n) R)) ^ (1 - (q.toReal)⁻¹) := by
    gcongr; exact ha.eLpNorm_le
  have hadd :
      (μ (Metric.ball (1 : CRHeisenberg n) R)) ^ ((q.toReal)⁻¹ - p⁻¹) *
        (μ (Metric.ball (1 : CRHeisenberg n) R)) ^ (1 - (q.toReal)⁻¹) =
      (μ (Metric.ball (1 : CRHeisenberg n) R)) ^ (1 - p⁻¹) := by
    rw [← ENNReal.rpow_add _ _ (haarMeasure_ball_one_pos ha.radius_pos).ne'
      (haarMeasure_ball_one_ne_top ha.radius_pos)]
    congr 1
    ring
  exact hholder.trans (hmul.trans_eq hadd)

/-- Every $(p, q, s)$-atom is Haar-integrable on `CRHeisenberg n`. -/
theorem IsAtom.integrable (ha : IsAtom n p q s x₀ R a) :
    Integrable a (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  refine (memLp_one_iff_integrable).mp (ha.eLpNorm_one_le.trans_lt ?_)
  rw [haarMeasure_ball_one_rpow_eq_ofReal ha.radius_pos]
  exact ENNReal.ofReal_lt_top

/-- Quantitative $L^1$ norm bound for a $(p, q, s)$-atom in terms of `R` and the unit ball volume:
`∫ x, ‖a x‖ ∂μ ≤ (μ (ball 1 1)).toReal ^ (1 - p⁻¹) * R ^ ((homogDim n : ℝ) * (1 - p⁻¹))`. -/
theorem IsAtom.integral_norm_le (ha : IsAtom n p q s x₀ R a) :
    ∫ x : CRHeisenberg n, ‖a x‖ ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≤
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)
        (Metric.ball (1 : CRHeisenberg n) 1)).toReal ^ (1 - p⁻¹) *
        R ^ ((homogDim n : ℝ) * (1 - p⁻¹)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hR : 0 < R := ha.radius_pos
  have hint_eq : ∫ x : CRHeisenberg n, ‖a x‖ ∂μ = (eLpNorm a 1 μ).toReal := by
    rw [integral_norm_eq_lintegral_eNorm ha.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm ha.aestronglyMeasurable]
  have hne_top : (μ (Metric.ball (1 : CRHeisenberg n) R)) ^ (1 - p⁻¹) ≠ ⊤ := by
    rw [haarMeasure_ball_one_rpow_eq_ofReal hR]
    exact ENNReal.ofReal_ne_top
  have htoReal :
      (eLpNorm a 1 μ).toReal ≤ (μ (Metric.ball (1 : CRHeisenberg n) R)).toReal ^ (1 - p⁻¹) := by
    rw [ENNReal.toReal_rpow]
    exact ENNReal.toReal_mono hne_top ha.eLpNorm_one_le
  have hball_toReal :
      (μ (Metric.ball (1 : CRHeisenberg n) R)).toReal =
        R ^ homogDim n * (μ (Metric.ball (1 : CRHeisenberg n) 1)).toReal := by
    rw [haarMeasure_ball 1 hR, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [hint_eq]
  refine htoReal.trans_eq ?_
  rw [hball_toReal, Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
    ← Real.rpow_natCast R (homogDim n), ← Real.rpow_mul hR.le, mul_comm]

/-- Pointwise a.e. uniform bound for a $(p, \infty, s)$-atom. -/
theorem IsAtom.ae_norm_le_of_top (ha : IsAtom n p ⊤ s x₀ R a) :
    ∀ᵐ x ∂HomogeneousGroup.haarMeasure (CRHeisenberg n),
      ‖a x‖ ≤ (HomogeneousGroup.haarMeasure (CRHeisenberg n)
        (Metric.ball (1 : CRHeisenberg n) R)).toReal ^ (-p⁻¹) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hbound : eLpNormEssSup a μ ≤
      ENNReal.ofReal ((μ (Metric.ball (1 : CRHeisenberg n) R)).toReal ^ (-p⁻¹)) := by
    have h := ha.eLpNorm_le
    rw [eLpNorm_exponent_top ha.aestronglyMeasurable, ENNReal.toReal_top, inv_zero,
      zero_sub] at h
    exact h.trans_eq (haarMeasure_ball_one_rpow_eq_ofReal ha.radius_pos (-p⁻¹))
  filter_upwards [ae_le_eLpNormEssSup (f := a) (μ := μ)] with x hx
  have hx' : ENNReal.ofReal ‖a x‖ ≤
      ENNReal.ofReal ((μ (Metric.ball (1 : CRHeisenberg n) R)).toReal ^ (-p⁻¹)) := by
    rw [ofReal_norm]
    exact hx.trans hbound
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg ENNReal.toReal_nonneg _)).mp hx'

/-- Convenience constructor for bounded measurable $(p, \infty, s)$-atoms. -/
theorem IsAtom.of_bound_top {n : ℕ} {p : ℝ} {s : ℤ} {x₀ : CRHeisenberg n} {R : ℝ}
    {a : CRHeisenberg n → ℂ} (hadm : IsAdmissibleTriple n p ⊤ s) (hR : 0 < R)
    (hmeas : AEStronglyMeasurable a (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hsupp : ∀ x, x ∉ Metric.ball x₀ R → a x = 0)
    (hbound : ∀ x ∈ Metric.ball x₀ R, ‖a x‖ ≤
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)
        (Metric.ball (1 : CRHeisenberg n) R)).toReal ^ (-p⁻¹))
    (hvanish : ∀ P ∈ homogPolySubmodule n s.toNat,
      ∫ x : CRHeisenberg n, a x * P x ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = 0) :
    IsAtom n p ⊤ s x₀ R a := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let M : ℝ := (μ (Metric.ball (1 : CRHeisenberg n) R)).toReal ^ (-p⁻¹)
  refine ⟨hadm, hR, hmeas, hsupp, ?_, hvanish⟩
  have hpt : ∀ x, ‖a x‖ ≤ M := fun x ↦ by
    by_cases hx : x ∈ Metric.ball x₀ R
    · exact hbound x hx
    · rw [hsupp x hx, norm_zero]
      exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  rw [eLpNorm_exponent_top hmeas, ENNReal.toReal_top, inv_zero, zero_sub,
    haarMeasure_ball_one_rpow_eq_ofReal hR]
  exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ hpt)

/-- Convenience constructor for continuous bounded $(p, \infty, s)$-atoms supported in
`Metric.ball x₀ R`. -/
theorem IsAtom.of_continuous_top {n : ℕ} {p : ℝ} {s : ℤ} {x₀ : CRHeisenberg n} {R : ℝ}
    {a : CRHeisenberg n → ℂ} (hadm : IsAdmissibleTriple n p ⊤ s) (hR : 0 < R)
    (hcont : Continuous a) (hsupp : ∀ x, x ∉ Metric.ball x₀ R → a x = 0)
    (hbound : ∀ x ∈ Metric.ball x₀ R, ‖a x‖ ≤
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)
        (Metric.ball (1 : CRHeisenberg n) R)).toReal ^ (-p⁻¹))
    (hvanish : ∀ P ∈ homogPolySubmodule n s.toNat,
      ∫ x : CRHeisenberg n, a x * P x ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = 0) :
    IsAtom n p ⊤ s x₀ R a :=
  IsAtom.of_bound_top hadm hR hcont.aestronglyMeasurable hsupp hbound hvanish

/-- Left translation preserves $(p, q, s)$-atoms: translating `a` by `g` centers the atom at
`g * x₀` with the same radius `R`. -/
theorem IsAtom.leftTranslate (ha : IsAtom n p q s x₀ R a) (g : CRHeisenberg n) :
    IsAtom n p q s (g * x₀) R (fun x ↦ a (g⁻¹ * x)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hmp : MeasurePreserving (fun x : CRHeisenberg n ↦ g⁻¹ * x) μ μ :=
    measurePreserving_mul_left μ g⁻¹
  refine ⟨ha.admissible, ha.radius_pos, ?_, ?_, ?_, ?_⟩
  · exact ha.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  · intro x hx
    apply ha.eq_zero_of_notMem
    intro hmem
    apply hx
    rw [Metric.mem_ball] at hmem ⊢
    rwa [← (isometry_mul_left g⁻¹).dist_eq, inv_mul_cancel_left]
  · change eLpNorm (a ∘ fun x ↦ g⁻¹ * x) q μ ≤ _
    rw [eLpNorm_comp_measurePreserving ha.aestronglyMeasurable hmp]
    exact ha.eLpNorm_le
  · intro P hP
    rw [← integral_mul_left_eq_self (fun x ↦ a (g⁻¹ * x) * P x) g]
    simp_rw [inv_mul_cancel_left]
    exact ha.integral_mul_poly_eq_zero (leftTranslate_mem_homogPolySubmodule hP g)

/-- Positive anisotropic Carnot dilation scales $(p, q, s)$-atoms from `ball x₀ R` to
`ball (dilation r x₀) (r * R)`. -/
theorem IsAtom.dilation (ha : IsAtom n p q s x₀ R a) {r : ℝ} (hr : 0 < r) :
    IsAtom n p q s (CRHeisenberg.dilation r x₀) (r * R)
      (fun x ↦ r ^ (-(homogDim n : ℝ) / p) • a (CRHeisenberg.dilation r⁻¹ x)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  let e : CRHeisenberg n ≃ᵐ CRHeisenberg n :=
    (HomogeneousGroup.dilationHomeomorph r⁻¹ hr_inv).toMeasurableEquiv
  have he_eq : ∀ x : CRHeisenberg n, e x = CRHeisenberg.dilation r⁻¹ x :=
    fun x ↦ homogeneousGroup_dilation_eq hr_inv.le x
  have hmap : Measure.map e μ = ENNReal.ofReal (r ^ (homogDim n : ℝ)) • μ := by
    have hfun : (e : CRHeisenberg n → CRHeisenberg n) = HomogeneousGroup.dilation r⁻¹ := rfl
    rw [hfun, HomogeneousGroup.map_dilation_haarMeasure (G := CRHeisenberg n) hr_inv, homDim_eq,
      Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg]
  have hqmp : QuasiMeasurePreserving e μ μ := by
    refine ⟨e.measurable.aemeasurable, ?_⟩
    rw [hmap]
    exact Measure.smul_absolutelyContinuous
  have hmeas : AEStronglyMeasurable
      (fun x ↦ r ^ (-(homogDim n : ℝ) / p) • a (CRHeisenberg.dilation r⁻¹ x)) μ := by
    have hcomp : (fun x ↦ a (CRHeisenberg.dilation r⁻¹ x)) = a ∘ e :=
      funext fun x ↦ by rw [← he_eq]; rfl
    exact (hcomp ▸ ha.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).const_smul
      (r ^ (-(homogDim n : ℝ) / p))
  refine ⟨ha.admissible, mul_pos hr ha.radius_pos, hmeas, ?_, ?_, ?_⟩
  · intro x hx
    have hnot : CRHeisenberg.dilation r⁻¹ x ∉ Metric.ball x₀ R := by
      intro hmem
      apply hx
      rw [Metric.mem_ball] at hmem ⊢
      calc dist x (CRHeisenberg.dilation r x₀)
          = dist (CRHeisenberg.dilation r (CRHeisenberg.dilation r⁻¹ x))
              (CRHeisenberg.dilation r x₀) := by
            rw [dilation_dilation, mul_inv_cancel₀ hr.ne', dilation_one, MonoidHom.id_apply]
        _ = |r| * dist (CRHeisenberg.dilation r⁻¹ x) x₀ :=
            dist_dilation r (CRHeisenberg.dilation r⁻¹ x) x₀
        _ = r * dist (CRHeisenberg.dilation r⁻¹ x) x₀ := by rw [abs_of_pos hr]
        _ < r * R := mul_lt_mul_of_pos_left hmem hr
    dsimp only
    rw [ha.eq_zero_of_notMem hnot, smul_zero]
  · have hfn : (fun x ↦ r ^ (-(homogDim n : ℝ) / p) • a (CRHeisenberg.dilation r⁻¹ x)) =
        r ^ (-(homogDim n : ℝ) / p) • (a ∘ e) :=
      funext fun x ↦ by simp [he_eq]
    rw [hfn, eLpNorm_const_smul, ← e.measurableEmbedding.eLpNorm_map_measure, hmap,
      eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne']
    have hnorm : ‖r ^ (-(homogDim n : ℝ) / p)‖ₑ =
        ENNReal.ofReal (r ^ (-(homogDim n : ℝ) / p)) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    have hmeas_pow :
        (ENNReal.ofReal (r ^ (homogDim n : ℝ))) ^ (1 / q).toReal =
          ENNReal.ofReal (r ^ ((homogDim n : ℝ) * (q.toReal)⁻¹)) := by
      rw [one_div, ENNReal.toReal_inv, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _),
        ← Real.rpow_mul hr.le]
    rw [hnorm, smul_eq_mul, hmeas_pow, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
    have hexp_eq : -(homogDim n : ℝ) / p + (homogDim n : ℝ) * (q.toReal)⁻¹ =
        (homogDim n : ℝ) * ((q.toReal)⁻¹ - p⁻¹) := by ring
    have hball_eq : μ (Metric.ball (1 : CRHeisenberg n) (r * R)) =
        ENNReal.ofReal (r ^ homogDim n) * μ (Metric.ball (1 : CRHeisenberg n) R) := by
      rw [haarMeasure_ball 1 (mul_pos hr ha.radius_pos), mul_pow,
        ENNReal.ofReal_mul (pow_nonneg hr.le _), mul_assoc, ← haarMeasure_ball 1 ha.radius_pos]
    rw [hexp_eq]
    calc ENNReal.ofReal (r ^ ((homogDim n : ℝ) * ((q.toReal)⁻¹ - p⁻¹))) * eLpNorm a q μ
        ≤ ENNReal.ofReal (r ^ ((homogDim n : ℝ) * ((q.toReal)⁻¹ - p⁻¹))) *
            (μ (Metric.ball (1 : CRHeisenberg n) R)) ^ ((q.toReal)⁻¹ - p⁻¹) := by
          gcongr; exact ha.eLpNorm_le
      _ = (μ (Metric.ball (1 : CRHeisenberg n) (r * R))) ^ ((q.toReal)⁻¹ - p⁻¹) := by
          rw [hball_eq, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
            (haarMeasure_ball_one_ne_top ha.radius_pos)]
          congr 1
          rw [← Real.rpow_natCast r (homogDim n),
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), ← Real.rpow_mul hr.le]
  · intro P hP
    have hsm :
        (fun x ↦ (r ^ (-(homogDim n : ℝ) / p) • a (CRHeisenberg.dilation r⁻¹ x)) * P x) =
        fun x ↦ r ^ (-(homogDim n : ℝ) / p) • (a (CRHeisenberg.dilation r⁻¹ x) * P x) := by
      ext x; rw [smul_mul_assoc]
    rw [hsm, integral_smul]
    have hcomp := HomogeneousGroup.integral_comp_dilation (G := CRHeisenberg n) hr
      (fun x ↦ a (CRHeisenberg.dilation r⁻¹ x) * P x)
    have hzero : ∫ x : CRHeisenberg n,
        a (CRHeisenberg.dilation r⁻¹ (HomogeneousGroup.dilation r x)) *
          P (HomogeneousGroup.dilation r x) ∂μ = 0 := by
      have hsimp : (fun x : CRHeisenberg n ↦
          a (CRHeisenberg.dilation r⁻¹ (HomogeneousGroup.dilation r x)) *
            P (HomogeneousGroup.dilation r x)) =
          fun x ↦ a x * P (CRHeisenberg.dilation r x) := by
        ext x
        rw [homogeneousGroup_dilation_eq hr.le, dilation_dilation, inv_mul_cancel₀ hr.ne',
          dilation_one, MonoidHom.id_apply]
      rw [hsimp]
      exact ha.integral_mul_poly_eq_zero (dilation_mem_homogPolySubmodule hP r)
    rw [hzero, eq_comm, smul_eq_zero] at hcomp
    have hint0 : ∫ x : CRHeisenberg n, a (CRHeisenberg.dilation r⁻¹ x) * P x ∂μ = 0 :=
      hcomp.resolve_left (Real.rpow_pos_of_pos hr _).ne'
    rw [hint0, smul_zero]

/-- Pullback of any $(p, q, s)$-atom on `Metric.ball x₀ R` to a $(p, q, s)$-atom on the unit ball
`Metric.ball (1 : CRHeisenberg n) 1`. -/
theorem IsAtom.toUnitBall (ha : IsAtom n p q s x₀ R a) :
    IsAtom n p q s (1 : CRHeisenberg n) 1
      (fun y ↦ R ^ ((homogDim n : ℝ) / p) • a (x₀ * CRHeisenberg.dilation R y)) := by
  have h1 := (ha.leftTranslate x₀⁻¹).dilation (inv_pos.mpr ha.radius_pos)
  simpa only [inv_mul_cancel, map_one, inv_mul_cancel₀ ha.radius_pos.ne', inv_inv,
    Real.inv_rpow ha.radius_pos.le, neg_div, ← Real.rpow_neg ha.radius_pos.le, neg_neg] using h1

/-- Pushforward of a $(p, q, s)$-atom on the unit ball `Metric.ball (1 : CRHeisenberg n) 1` to
a $(p, q, s)$-atom on `Metric.ball x₀ R`. -/
theorem IsAtom.ofUnitBall (ha : IsAtom n p q s (1 : CRHeisenberg n) 1 a) (x₀ : CRHeisenberg n)
    {R : ℝ} (hR : 0 < R) :
    IsAtom n p q s x₀ R
      (fun x ↦ R ^ (-(homogDim n : ℝ) / p) • a (CRHeisenberg.dilation R⁻¹ (x₀⁻¹ * x))) := by
  have h1 := (ha.dilation hR).leftTranslate x₀
  simpa only [map_one, mul_one] using h1

end Atoms

/-! ### 4. Heisenberg Schwartz Seminorm `heisenbergSchwartzNorm` -/

section SchwartzNorm

private lemma schwartzEval_comp_symm_eq {n : ℕ} (φ : SchwartzSpace n) :
    schwartzEval φ ∘ (euclidCoords n).symm = ⇑φ :=
  funext (schwartzEval_comp_euclidCoords_symm φ)

/-- The Heisenberg Schwartz norm
`‖φ‖_{\mathcal{S}, N} := max_{k ≤ N} sup_{y ∈ H^n} (1 + |y|_K)^N ‖D^k(φ ∘ Φ⁻¹)(Φ(y))‖`. -/
noncomputable def heisenbergSchwartzNorm (n N : ℕ) (φ : SchwartzSpace n) : ℝ :=
  ⨆ k : Fin (N + 1), ⨆ y : CRHeisenberg n,
    (1 + koranyiNorm y) ^ N *
      ‖iteratedFDeriv ℝ (k : ℕ) (schwartzEval φ ∘ (euclidCoords n).symm) (euclidCoords n y)‖

/-- Definitional unfolding of `CRHeisenberg.heisenbergSchwartzNorm`. -/
theorem heisenbergSchwartzNorm_def (n N : ℕ) (φ : SchwartzSpace n) :
    heisenbergSchwartzNorm n N φ =
      ⨆ k : Fin (N + 1), ⨆ y : CRHeisenberg n,
        (1 + koranyiNorm y) ^ N *
          ‖iteratedFDeriv ℝ (k : ℕ) (schwartzEval φ ∘ (euclidCoords n).symm)
            (euclidCoords n y)‖ :=
  rfl

private lemma weighted_iteratedFDeriv_le_sup_seminorm (n N : ℕ) (φ : SchwartzSpace n)
    (k : Fin (N + 1)) (y : CRHeisenberg n) :
    (1 + koranyiNorm y) ^ N *
      ‖iteratedFDeriv ℝ (k : ℕ) (schwartzEval φ ∘ (euclidCoords n).symm) (euclidCoords n y)‖ ≤
      4 ^ N * (Finset.Iic (N, N)).sup (fun q ↦ SchwartzMap.seminorm ℂ q.1 q.2) φ := by
  rw [schwartzEval_comp_symm_eq]
  have hK : (1 + koranyiNorm y) ^ N ≤ 2 ^ N * (1 + ‖euclidCoords n y‖) ^ N := by
    refine (pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg y])
      (one_add_koranyiNorm_le_two_mul_one_add_norm_euclidCoords y) N).trans_eq ?_
    rw [mul_pow]
  have hk_le : (k : ℕ) ≤ N := Nat.le_of_lt_succ k.isLt
  have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, N))
    le_rfl hk_le φ (euclidCoords n y)
  calc (1 + koranyiNorm y) ^ N * ‖iteratedFDeriv ℝ (k : ℕ) φ (euclidCoords n y)‖
      ≤ 2 ^ N * ((1 + ‖euclidCoords n y‖) ^ N *
          ‖iteratedFDeriv ℝ (k : ℕ) φ (euclidCoords n y)‖) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
    _ ≤ 2 ^ N * (2 ^ N * (Finset.Iic (N, N)).sup (fun q ↦ SchwartzMap.seminorm ℂ q.1 q.2) φ) :=
        mul_le_mul_of_nonneg_left hsem (by positivity)
    _ = 4 ^ N * (Finset.Iic (N, N)).sup (fun q ↦ SchwartzMap.seminorm ℂ q.1 q.2) φ := by
        rw [← mul_assoc, ← mul_pow]; norm_num

/-- For every derivative order `k : Fin (N + 1)`, the weighted derivative norms over
`y : CRHeisenberg n` are bounded above. -/
theorem bddAbove_heisenbergSchwartzNorm_inner (n N : ℕ) (φ : SchwartzSpace n) (k : Fin (N + 1)) :
    BddAbove (Set.range fun y : CRHeisenberg n ↦
      (1 + koranyiNorm y) ^ N *
        ‖iteratedFDeriv ℝ (k : ℕ) (schwartzEval φ ∘ (euclidCoords n).symm)
          (euclidCoords n y)‖) :=
  ⟨4 ^ N * (Finset.Iic (N, N)).sup (fun q ↦ SchwartzMap.seminorm ℂ q.1 q.2) φ, by
    rintro _ ⟨y, rfl⟩
    exact weighted_iteratedFDeriv_le_sup_seminorm n N φ k y⟩

/-- Nonnegativity of `CRHeisenberg.heisenbergSchwartzNorm`. -/
theorem heisenbergSchwartzNorm_nonneg (n N : ℕ) (φ : SchwartzSpace n) :
    0 ≤ heisenbergSchwartzNorm n N φ :=
  Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun y ↦
    mul_nonneg (pow_nonneg (by linarith [koranyiNorm_nonneg y]) N) (norm_nonneg _)

/-- Upper bound for `heisenbergSchwartzNorm n N φ` in terms of the finite Euclidean Schwartz
seminorm supremum over `Finset.Iic (2 * N, N)`. -/
theorem heisenbergSchwartzNorm_le_sup_seminorm (n N : ℕ) (φ : SchwartzSpace n) :
    heisenbergSchwartzNorm n N φ ≤
      4 ^ N * (Finset.Iic (2 * N, N)).sup (fun q ↦ SchwartzMap.seminorm ℂ q.1 q.2) φ := by
  have hsub : Finset.Iic (N, N) ⊆ Finset.Iic (2 * N, N) := fun q hq ↦ by
    simp only [Finset.mem_Iic, Prod.le_def] at hq ⊢
    exact ⟨hq.1.trans (by omega), hq.2⟩
  have hsup : (Finset.Iic (N, N)).sup (fun q ↦ SchwartzMap.seminorm ℂ q.1 q.2) φ ≤
      (Finset.Iic (2 * N, N)).sup (fun q ↦ SchwartzMap.seminorm ℂ q.1 q.2) φ :=
    Seminorm.le_def.1 (Finset.sup_mono hsub) φ
  refine ciSup_le fun k ↦ ciSup_le fun y ↦ ?_
  exact (weighted_iteratedFDeriv_le_sup_seminorm n N φ k y).trans (by gcongr)

/-- Pointwise bound on `(1 + koranyiNorm y)^N * ‖D^k(φ ∘ Φ⁻¹)(Φ(y))‖` by
`heisenbergSchwartzNorm n N φ` for `k ≤ N`. -/
theorem mul_norm_iteratedFDeriv_le_heisenbergSchwartzNorm {n N k : ℕ} (hk : k ≤ N)
    (φ : SchwartzSpace n) (y : CRHeisenberg n) :
    (1 + koranyiNorm y) ^ N *
      ‖iteratedFDeriv ℝ k (schwartzEval φ ∘ (euclidCoords n).symm) (euclidCoords n y)‖ ≤
      heisenbergSchwartzNorm n N φ := by
  let kfin : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hinner :
      (1 + koranyiNorm y) ^ N *
        ‖iteratedFDeriv ℝ (kfin : ℕ) (schwartzEval φ ∘ (euclidCoords n).symm)
          (euclidCoords n y)‖ ≤
        ⨆ z : CRHeisenberg n,
          (1 + koranyiNorm z) ^ N *
            ‖iteratedFDeriv ℝ (kfin : ℕ) (schwartzEval φ ∘ (euclidCoords n).symm)
              (euclidCoords n z)‖ :=
    le_ciSup (bddAbove_heisenbergSchwartzNorm_inner n N φ kfin) y
  have houter :
      (⨆ z : CRHeisenberg n,
        (1 + koranyiNorm z) ^ N *
          ‖iteratedFDeriv ℝ (kfin : ℕ) (schwartzEval φ ∘ (euclidCoords n).symm)
            (euclidCoords n z)‖) ≤
        heisenbergSchwartzNorm n N φ :=
    le_ciSup (f := fun j : Fin (N + 1) ↦ ⨆ z : CRHeisenberg n,
      (1 + koranyiNorm z) ^ N *
        ‖iteratedFDeriv ℝ (j : ℕ) (schwartzEval φ ∘ (euclidCoords n).symm) (euclidCoords n z)‖)
      (Set.Finite.bddAbove (Set.finite_range _)) kfin
  exact hinner.trans houter

/-- Variant of `mul_norm_iteratedFDeriv_le_heisenbergSchwartzNorm` with weight power
`(1 + koranyiNorm y) ^ k` for `k ≤ N`. -/
theorem pow_mul_norm_iteratedFDeriv_le_heisenbergSchwartzNorm {n N k : ℕ} (hk : k ≤ N)
    (φ : SchwartzSpace n) (y : CRHeisenberg n) :
    (1 + koranyiNorm y) ^ k *
      ‖iteratedFDeriv ℝ k (schwartzEval φ ∘ (euclidCoords n).symm) (euclidCoords n y)‖ ≤
      heisenbergSchwartzNorm n N φ := by
  have h1 : 1 ≤ 1 + koranyiNorm y := by linarith [koranyiNorm_nonneg y]
  have hpow : (1 + koranyiNorm y) ^ k ≤ (1 + koranyiNorm y) ^ N := pow_le_pow_right₀ h1 hk
  exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
    (mul_norm_iteratedFDeriv_le_heisenbergSchwartzNorm hk φ y)

/-- Pointwise bound `‖schwartzEval φ y‖ ≤ heisenbergSchwartzNorm n N φ`. -/
theorem norm_schwartzEval_le_heisenbergSchwartzNorm (n N : ℕ) (φ : SchwartzSpace n)
    (y : CRHeisenberg n) :
    ‖schwartzEval φ y‖ ≤ heisenbergSchwartzNorm n N φ := by
  have h := pow_mul_norm_iteratedFDeriv_le_heisenbergSchwartzNorm (Nat.zero_le N) φ y
  rw [pow_zero, one_mul, schwartzEval_comp_symm_eq, norm_iteratedFDeriv_zero] at h
  exact h

end SchwartzNorm

/-! ### 5. Uniform Tempered Pairing and $\mathcal{S}'$-Convergence of Atomic Series -/

section AtomicPairing

/-- Uniform tempered pairing bound for $(p, q, s)$-atoms: there exists `C > 0` depending only on
`(n, p, s)` such that every $(p, q, s)$-atom `a` satisfies
`‖toTemperedDistOfIntegrable a ha.integrable φ‖ ≤ C * heisenbergSchwartzNorm n (s.toNat + 1) φ`
for all `φ : SchwartzSpace n`. -/
theorem exists_atom_schwartz_pairing_const (n : ℕ) {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s) :
    ∃ C > 0, ∀ {x₀ : CRHeisenberg n} {R : ℝ} {a : CRHeisenberg n → ℂ}
      (ha : IsAtom n p q s x₀ R a) (φ : SchwartzSpace n),
      ‖toTemperedDistOfIntegrable a ha.integrable φ‖ ≤
        C * heisenbergSchwartzNorm n (s.toNat + 1) φ := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let c₁ : ℝ := (μ (Metric.ball (1 : CRHeisenberg n) 1)).toReal ^ (1 - p⁻¹)
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (haarMeasure_ball_one_toReal_pos zero_lt_one) _
  let K : ℝ := homogTaylorConst n s.toNat
  have hK_pos : 0 < K := homogTaylorConst_pos n s.toNat
  let C : ℝ := c₁ * max 1 K
  have hC_pos : 0 < C := mul_pos hc₁_pos (lt_max_of_lt_left zero_lt_one)
  refine ⟨C, hC_pos, fun {x₀ R a} ha φ ↦ ?_⟩
  rw [toTemperedDistOfIntegrable_apply]
  have hM_nn : 0 ≤ heisenbergSchwartzNorm n (s.toNat + 1) φ :=
    heisenbergSchwartzNorm_nonneg n (s.toNat + 1) φ
  have h1p : 1 - p⁻¹ ≤ 0 := sub_nonpos.mpr (one_le_inv₀ hadm.p_pos |>.mpr hadm.p_le_one)
  by_cases hR1 : 1 ≤ R
  · have hRpow : R ^ ((homogDim n : ℝ) * (1 - p⁻¹)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hR1
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h1p)
    have hint_norm : ∫ x : CRHeisenberg n, ‖a x‖ ∂μ ≤ c₁ :=
      ha.integral_norm_le.trans (by
        calc c₁ * R ^ ((homogDim n : ℝ) * (1 - p⁻¹)) ≤ c₁ * 1 :=
              mul_le_mul_of_nonneg_left hRpow hc₁_pos.le
          _ = c₁ := mul_one _)
    calc ‖∫ x : CRHeisenberg n, a x * schwartzEval φ x ∂μ‖
        ≤ ∫ x : CRHeisenberg n, ‖a x * schwartzEval φ x‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : CRHeisenberg n, ‖a x‖ * heisenbergSchwartzNorm n (s.toNat + 1) φ ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (ha.integrable.norm.mul_const _) (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (norm_schwartzEval_le_heisenbergSchwartzNorm n (s.toNat + 1) φ x) (norm_nonneg _)
      _ = (∫ x : CRHeisenberg n, ‖a x‖ ∂μ) * heisenbergSchwartzNorm n (s.toNat + 1) φ :=
          integral_mul_const _ _
      _ ≤ c₁ * heisenbergSchwartzNorm n (s.toNat + 1) φ :=
          mul_le_mul_of_nonneg_right hint_norm hM_nn
      _ ≤ C * heisenbergSchwartzNorm n (s.toNat + 1) φ := by
          refine mul_le_mul_of_nonneg_right ?_ hM_nn
          exact le_mul_of_one_le_right hc₁_pos.le (le_max_left 1 K)
  · push Not at hR1
    let P : CRHeisenberg n → ℂ := homogTaylorPoly x₀ s.toNat (schwartzEval φ)
    have hP_mem : P ∈ homogPolySubmodule n s.toNat :=
      homogTaylorPoly_mem x₀ s.toNat (schwartzEval φ)
    have hP_cont : Continuous P := continuous_of_mem_homogPolySubmodule hP_mem
    have hcomp_B : IsCompact (Metric.closedBall x₀ R) := by
      rw [closedBall_eq_left_mul_dilation x₀ ha.radius_pos]
      have hcomp1 : IsCompact (Metric.closedBall (1 : CRHeisenberg n) 1) := by
        have hB := ((isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).prod
          (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image (homeomorphProd n).symm.continuous
        refine hB.of_isClosed_subset Metric.isClosed_closedBall fun p hp ↦ ?_
        rw [Metric.mem_closedBall, dist_one_right] at hp
        refine ⟨(p.horiz, p.vert), ⟨?_, ?_⟩, rfl⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          exact (norm_horiz_le_koranyiNorm p).trans hp
        · exact abs_le.mp ((abs_vert_le_sq_koranyiNorm p).trans
            (by nlinarith [koranyiNorm_nonneg p]))
      have hcont_dil : Continuous (CRHeisenberg.dilation R : CRHeisenberg n → CRHeisenberg n) :=
        (HomogeneousGroup.continuous_dilation R).congr fun x ↦
          homogeneousGroup_dilation_eq ha.radius_pos.le x
      exact hcomp1.image ((continuous_const_mul x₀).comp hcont_dil)
    obtain ⟨MP, hMP⟩ := hcomp_B.bddAbove_image hP_cont.norm.continuousOn
    let MP' : ℝ := max 0 MP
    have hint_aP : Integrable (fun x ↦ a x * P x) μ := by
      refine (ha.integrable.norm.const_mul MP').mono'
        (ha.aestronglyMeasurable.mul hP_cont.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Metric.ball x₀ R
      · rw [norm_mul, mul_comm MP']
        exact mul_le_mul_of_nonneg_left
          ((hMP ⟨x, Metric.ball_subset_closedBall hx, rfl⟩).trans (le_max_right 0 MP))
          (norm_nonneg _)
      · rw [ha.eq_zero_of_notMem hx, zero_mul, norm_zero]
        positivity
    have hint_aφ : Integrable (fun x ↦ a x * schwartzEval φ x) μ := by
      refine (ha.integrable.norm.mul_const (heisenbergSchwartzNorm n (s.toNat + 1) φ)).mono'
        (ha.aestronglyMeasurable.mul (continuous_schwartzEval φ).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_schwartzEval_le_heisenbergSchwartzNorm n (s.toNat + 1) φ x) (norm_nonneg _)
    have hsub_int : ∫ x : CRHeisenberg n, a x * schwartzEval φ x ∂μ =
        ∫ x : CRHeisenberg n, a x * (schwartzEval φ x - P x) ∂μ := by
      have h0 : ∫ x : CRHeisenberg n, a x * P x ∂μ = 0 := ha.integral_mul_poly_eq_zero hP_mem
      calc ∫ x : CRHeisenberg n, a x * schwartzEval φ x ∂μ
          = (∫ x : CRHeisenberg n, a x * schwartzEval φ x ∂μ) -
              (∫ x : CRHeisenberg n, a x * P x ∂μ) := by rw [h0, sub_zero]
        _ = ∫ x : CRHeisenberg n, (a x * schwartzEval φ x - a x * P x) ∂μ :=
            (integral_sub hint_aφ hint_aP).symm
        _ = ∫ x : CRHeisenberg n, a x * (schwartzEval φ x - P x) ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); ring
    have hsmooth : ContDiff ℝ (s.toNat + 1 : ℕ) (schwartzEval φ ∘ (euclidCoords n).symm) := by
      rw [schwartzEval_comp_symm_eq]
      exact (φ.smooth (⊤ : ℕ∞)).of_le (mod_cast le_top)
    have hbound_taylor : ∀ z : CRHeisenberg n, koranyiNorm (x₀⁻¹ * z) ≤ min 1 R →
        ∀ k ≤ s.toNat + 1,
          (1 + koranyiNorm z) ^ k *
            ‖iteratedFDeriv ℝ k (schwartzEval φ ∘ (euclidCoords n).symm) (euclidCoords n z)‖ ≤
            heisenbergSchwartzNorm n (s.toNat + 1) φ :=
      fun z _ k hk ↦ pow_mul_norm_iteratedFDeriv_le_heisenbergSchwartzNorm hk φ z
    have hpt : ∀ x : CRHeisenberg n,
        ‖a x * (schwartzEval φ x - P x)‖ ≤
          ‖a x‖ * (K * heisenbergSchwartzNorm n (s.toNat + 1) φ * R ^ (s.toNat + 1)) := by
      intro x
      by_cases hx : x ∈ Metric.ball x₀ R
      · have hxK : koranyiNorm (x₀⁻¹ * x) ≤ min 1 R := by
          rw [min_eq_right hR1.le, ← dist_def, dist_comm]
          exact (Metric.mem_ball.mp hx).le
        have htay := norm_sub_homogTaylorPoly_le (x₀ := x₀) (s := s.toNat) (φ := schwartzEval φ)
          ha.radius_pos hM_nn hsmooth hbound_taylor hxK
        have hkpow : koranyiNorm (x₀⁻¹ * x) ^ (s.toNat + 1) ≤ R ^ (s.toNat + 1) :=
          pow_le_pow_left₀ (koranyiNorm_nonneg _) (hxK.trans (min_le_right 1 R)) (s.toNat + 1)
        have hrem : ‖schwartzEval φ x - P x‖ ≤
            K * heisenbergSchwartzNorm n (s.toNat + 1) φ * R ^ (s.toNat + 1) :=
          htay.trans (mul_le_mul_of_nonneg_left hkpow (mul_nonneg hK_pos.le hM_nn))
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hrem (norm_nonneg _)
      · rw [ha.eq_zero_of_notMem hx]
        simp
    have hR_tail : R ^ ((homogDim n : ℝ) * (1 - p⁻¹) + (s.toNat + 1 : ℝ)) ≤ 1 := by
      refine Real.rpow_le_one ha.radius_pos.le hR1.le ?_
      simpa [one_div] using hadm.tail_exponent_pos.le
    rw [hsub_int]
    calc ‖∫ x : CRHeisenberg n, a x * (schwartzEval φ x - P x) ∂μ‖
        ≤ ∫ x : CRHeisenberg n, ‖a x * (schwartzEval φ x - P x)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : CRHeisenberg n,
            ‖a x‖ * (K * heisenbergSchwartzNorm n (s.toNat + 1) φ * R ^ (s.toNat + 1)) ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (ha.integrable.norm.mul_const _) (ae_of_all _ hpt)
      _ = (∫ x : CRHeisenberg n, ‖a x‖ ∂μ) *
            (K * heisenbergSchwartzNorm n (s.toNat + 1) φ * R ^ (s.toNat + 1)) :=
          integral_mul_const _ _
      _ ≤ (c₁ * R ^ ((homogDim n : ℝ) * (1 - p⁻¹))) *
            (K * heisenbergSchwartzNorm n (s.toNat + 1) φ * R ^ (s.toNat + 1)) :=
          mul_le_mul_of_nonneg_right ha.integral_norm_le
            (mul_nonneg (mul_nonneg hK_pos.le hM_nn) (pow_nonneg ha.radius_pos.le _))
      _ = c₁ * K * R ^ ((homogDim n : ℝ) * (1 - p⁻¹) + (s.toNat + 1 : ℝ)) *
            heisenbergSchwartzNorm n (s.toNat + 1) φ := by
          rw [Real.rpow_add ha.radius_pos, ← Nat.cast_add_one, Real.rpow_natCast]
          ring
      _ ≤ c₁ * K * 1 * heisenbergSchwartzNorm n (s.toNat + 1) φ := by
          gcongr
      _ = (c₁ * K) * heisenbergSchwartzNorm n (s.toNat + 1) φ := by ring
      _ ≤ C * heisenbergSchwartzNorm n (s.toNat + 1) φ := by
          refine mul_le_mul_of_nonneg_right ?_ hM_nn
          exact mul_le_mul_of_nonneg_left (le_max_right 1 K) hc₁_pos.le

/-- Companion uniform tempered pairing bound in terms of the finite Euclidean Schwartz seminorm
supremum `Finset.Iic (2 * (s.toNat + 1), s.toNat + 1)`. -/
theorem exists_atom_seminorm_pairing_const (n : ℕ) {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s) :
    ∃ C > 0, ∀ {x₀ : CRHeisenberg n} {R : ℝ} {a : CRHeisenberg n → ℂ}
      (ha : IsAtom n p q s x₀ R a) (φ : SchwartzSpace n),
      ‖toTemperedDistOfIntegrable a ha.integrable φ‖ ≤
        C * (Finset.Iic (2 * (s.toNat + 1), s.toNat + 1)).sup
          (fun r ↦ SchwartzMap.seminorm ℂ r.1 r.2) φ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_atom_schwartz_pairing_const n hadm
  refine ⟨C₀ * 4 ^ (s.toNat + 1), mul_pos hC₀_pos (by positivity), fun ha φ ↦ ?_⟩
  refine (hC₀ ha φ).trans ?_
  calc C₀ * heisenbergSchwartzNorm n (s.toNat + 1) φ
      ≤ C₀ * (4 ^ (s.toNat + 1) * (Finset.Iic (2 * (s.toNat + 1), s.toNat + 1)).sup
          (fun r ↦ SchwartzMap.seminorm ℂ r.1 r.2) φ) :=
        mul_le_mul_of_nonneg_left (heisenbergSchwartzNorm_le_sup_seminorm n (s.toNat + 1) φ)
          hC₀_pos.le
    _ = C₀ * 4 ^ (s.toNat + 1) * (Finset.Iic (2 * (s.toNat + 1), s.toNat + 1)).sup
          (fun r ↦ SchwartzMap.seminorm ℂ r.1 r.2) φ := by ring

/-- For $0 < p \le 1$, $\ell^p$-summability implies $\ell^1$-summability: if `∑ k, ‖f k‖ ^ p`
converges, then `∑ k, ‖f k‖` converges. -/
theorem summable_norm_of_summable_norm_rpow {ι E : Type*} [NormedAddCommGroup E]
    {f : ι → E} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hf : Summable (fun k ↦ ‖f k‖ ^ p)) :
    Summable (fun k ↦ ‖f k‖) := by
  refine Summable.of_norm_bounded_eventually hf ?_
  have hlt : ∀ᶠ k in Filter.cofinite, ‖f k‖ ^ p < 1 :=
    hf.tendsto_cofinite_zero.eventually_lt_const zero_lt_one
  filter_upwards [hlt] with k hk
  rw [Real.norm_of_nonneg (norm_nonneg (f k))]
  have hk1 : ‖f k‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hpow : 1 < ‖f k‖ ^ p := Real.one_lt_rpow hgt hp0
    linarith
  simpa using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (f k)) hk1 hp0.le hp1

/-- Pointwise absolute summability of an $\ell^p$-weighted atomic pairing sequence against any
Schwartz test function `φ : SchwartzSpace n`. -/
theorem summable_atom_schwartz_pairing {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s) {x₀ : ℕ → CRHeisenberg n} {R : ℕ → ℝ}
    {a : ℕ → CRHeisenberg n → ℂ} (ha : ∀ k, IsAtom n p q s (x₀ k) (R k) (a k))
    {β : ℕ → ℂ} (hβ : Summable (fun k ↦ ‖β k‖ ^ p)) (φ : SchwartzSpace n) :
    Summable (fun k ↦ β k * toTemperedDistOfIntegrable (a k) (ha k).integrable φ) := by
  obtain ⟨C, _, hC⟩ := exists_atom_schwartz_pairing_const n hadm
  have hβ1 : Summable (fun k ↦ ‖β k‖) :=
    summable_norm_of_summable_norm_rpow hadm.p_pos hadm.p_le_one hβ
  refine Summable.of_norm_bounded (hβ1.mul_right (C * heisenbergSchwartzNorm n (s.toNat + 1) φ))
    fun k ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC (ha k) φ) (norm_nonneg _)

private lemma finset_sum_atom_apply {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    {x₀ : ℕ → CRHeisenberg n} {R : ℕ → ℝ} {a : ℕ → CRHeisenberg n → ℂ}
    (ha : ∀ k, IsAtom n p q s (x₀ k) (R k) (a k)) (β : ℕ → ℂ) (φ : SchwartzSpace n)
    (t : Finset ℕ) :
    (∑ k ∈ t, β k • toTemperedDistOfIntegrable (a k) (ha k).integrable) φ =
      ∑ k ∈ t, β k * toTemperedDistOfIntegrable (a k) (ha k).integrable φ := by
  change PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ
    (∑ k ∈ t, β k • toTemperedDistOfIntegrable (a k) (ha k).integrable) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ rfl

/-- Every $\ell^p$-weighted series `∑ k, β k • T_{a_k}` of $(p, q, s)$-atoms converges
unconditionally in `TemperedDist n`. -/
theorem hasSum_toTemperedDist_of_atoms {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s) {x₀ : ℕ → CRHeisenberg n} {R : ℕ → ℝ}
    {a : ℕ → CRHeisenberg n → ℂ} (ha : ∀ k, IsAtom n p q s (x₀ k) (R k) (a k))
    {β : ℕ → ℂ} (hβ : Summable (fun k ↦ ‖β k‖ ^ p)) :
    ∃ f : TemperedDist n,
      HasSum (fun k ↦ β k • toTemperedDistOfIntegrable (a k) (ha k).integrable) f := by
  obtain ⟨C, hC_pos, hC⟩ := exists_atom_seminorm_pairing_const n hadm
  have hβ1 : Summable (fun k ↦ ‖β k‖) :=
    summable_norm_of_summable_norm_rpow hadm.p_pos hadm.p_le_one hβ
  have hsum : ∀ φ : SchwartzSpace n,
      Summable (fun k ↦ β k * toTemperedDistOfIntegrable (a k) (ha k).integrable φ) :=
    summable_atom_schwartz_pairing hadm ha hβ
  let S₀ : Finset (ℕ × ℕ) := Finset.Iic (2 * (s.toNat + 1), s.toNat + 1)
  let L_fun : SchwartzSpace n → ℂ :=
    fun φ ↦ ∑' k : ℕ, β k * toTemperedDistOfIntegrable (a k) (ha k).integrable φ
  have hL_add : ∀ φ ψ : SchwartzSpace n, L_fun (φ + ψ) = L_fun φ + L_fun ψ := fun φ ψ ↦ by
    dsimp [L_fun]; simp_rw [map_add, mul_add]; exact (hsum φ).tsum_add (hsum ψ)
  have hL_smul : ∀ (c : ℂ) (φ : SchwartzSpace n), L_fun (c • φ) = c • L_fun φ := fun c φ ↦ by
    dsimp [L_fun]; simp_rw [map_smul, smul_eq_mul, mul_left_comm]; exact tsum_mul_left
  have hL_bound : ∃ (S : Finset (ℕ × ℕ)) (K : ℝ), 0 ≤ K ∧ ∀ φ : SchwartzSpace n,
      ‖L_fun φ‖ ≤ K * S.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (2 * n + 1))) ℂ)
        φ := by
    refine ⟨S₀, (∑' k : ℕ, ‖β k‖) * C, mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) hC_pos.le,
      fun φ ↦ ?_⟩
    have hnorm_sum : Summable
        (fun k ↦ ‖β k * toTemperedDistOfIntegrable (a k) (ha k).integrable φ‖) :=
      (hsum φ).norm
    have hmaj : Summable
        (fun k ↦ ‖β k‖ * (C * S₀.sup (fun r ↦ SchwartzMap.seminorm ℂ r.1 r.2) φ)) :=
      hβ1.mul_right _
    have hsup_eq : S₀.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (2 * n + 1))) ℂ) φ =
        S₀.sup (fun r ↦ SchwartzMap.seminorm ℂ r.1 r.2) φ := rfl
    rw [hsup_eq]
    calc ‖L_fun φ‖
        ≤ ∑' k : ℕ, ‖β k * toTemperedDistOfIntegrable (a k) (ha k).integrable φ‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, ‖β k‖ * (C * S₀.sup (fun r ↦ SchwartzMap.seminorm ℂ r.1 r.2) φ) :=
          hnorm_sum.tsum_le_tsum (fun k ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hC (ha k) φ) (norm_nonneg _)) hmaj
      _ = (∑' k : ℕ, ‖β k‖) * C * S₀.sup (fun r ↦ SchwartzMap.seminorm ℂ r.1 r.2) φ := by
          rw [tsum_mul_right, mul_assoc]
  let f : TemperedDist n :=
    ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) (SchwartzSpace n) ℂ
      (SchwartzMap.mkCLMtoNormedSpace L_fun hL_add hL_smul hL_bound)
  refine ⟨f, ?_⟩
  rw [HasSum, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro φ
  simp_rw [finset_sum_atom_apply ha β φ]
  exact (hsum φ).hasSum

/-- Evaluation of the distributional limit `∑' k, β k • T_{a_k}` on a Schwartz function `φ`. -/
theorem toTemperedDist_tsum_apply {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s) {x₀ : ℕ → CRHeisenberg n} {R : ℕ → ℝ}
    {a : ℕ → CRHeisenberg n → ℂ} (ha : ∀ k, IsAtom n p q s (x₀ k) (R k) (a k))
    {β : ℕ → ℂ} (hβ : Summable (fun k ↦ ‖β k‖ ^ p)) (φ : SchwartzSpace n) :
    (∑' k : ℕ, β k • toTemperedDistOfIntegrable (a k) (ha k).integrable) φ =
      ∑' k : ℕ, β k * toTemperedDistOfIntegrable (a k) (ha k).integrable φ := by
  obtain ⟨f, hf⟩ := hasSum_toTemperedDist_of_atoms hadm ha hβ
  rw [hf.tsum_eq]
  have hf_eval := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).continuous.tendsto f
  have hlim : HasSum
      (fun k ↦ β k * toTemperedDistOfIntegrable (a k) (ha k).integrable φ) (f φ) := by
    have hcomp := hf_eval.comp hf
    refine hcomp.congr fun t ↦ ?_
    change PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ
      (∑ k ∈ t, β k • toTemperedDistOfIntegrable (a k) (ha k).integrable) = _
    exact finset_sum_atom_apply ha β φ t
  exact hlim.tsum_eq.symm

end AtomicPairing

/-! ### 6. Intended-Domain Non-Vacuity and Negative Benchmarks -/

section ConcreteAtoms

/-- Explicit nontrivial $(1, \infty, 0)$-atom on `CRHeisenberg n`, taking value `V₁⁻¹` on
`Metric.ball 1 (1/2)` and `-V₁⁻¹ * α / (1 - α)` on the annulus `ball 1 1 \ ball 1 (1/2)`, where
`V₁ = μ (ball 1 1)` and `α = (1/2) ^ homogDim n`. -/
noncomputable def simpleStepAtom (n : ℕ) : CRHeisenberg n → ℂ :=
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let V₁ : ℝ := (μ (Metric.ball (1 : CRHeisenberg n) 1)).toReal
  let α : ℝ := (1 / 2 : ℝ) ^ homogDim n
  let B₀ : Set (CRHeisenberg n) := Metric.ball (1 : CRHeisenberg n) (1 / 2)
  let A : Set (CRHeisenberg n) :=
    Metric.ball (1 : CRHeisenberg n) 1 \ Metric.ball (1 : CRHeisenberg n) (1 / 2)
  fun x ↦ ((V₁⁻¹ : ℝ) : ℂ) *
    (B₀.indicator (fun _ ↦ (1 : ℂ)) x + A.indicator (fun _ ↦ ((-(α / (1 - α)) : ℝ) : ℂ)) x)

private lemma mem_homogPolySubmodule_zero_iff_const {n : ℕ} {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n 0) : ∃ c : ℂ, P = fun _ ↦ c := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨J, hJ, rfl⟩
      have hJ0 : J = 0 := by
        have hdeg : J.homogDegree = 0 := Nat.eq_zero_of_le_zero hJ
        rw [HomogMultiIndex.homogDegree_def] at hdeg
        ext k
        · have hk := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (J.hol i)) (Finset.mem_univ k)
          simp only [HomogMultiIndex.zero_hol, Pi.zero_apply]; omega
        · have hk := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (J.anti i)) (Finset.mem_univ k)
          simp only [HomogMultiIndex.zero_anti, Pi.zero_apply]; omega
        · simp only [HomogMultiIndex.zero_vert]; omega
      rw [hJ0]
      exact ⟨1, funext fun p ↦ homogMonomial_zero p⟩
  | zero => exact ⟨0, rfl⟩
  | add x y _ _ hx hy =>
      rcases hx with ⟨cx, rfl⟩
      rcases hy with ⟨cy, rfl⟩
      exact ⟨cx + cy, rfl⟩
  | smul c x _ hx =>
      rcases hx with ⟨cx, rfl⟩
      exact ⟨c * cx, rfl⟩

/-- `CRHeisenberg.simpleStepAtom n` is a genuine $(1, \infty, 0)$-atom centered at `1` with
radius `1` for every `n : ℕ`. -/
theorem isAtom_simpleStepAtom (n : ℕ) :
    IsAtom n 1 ⊤ 0 (1 : CRHeisenberg n) 1 (simpleStepAtom n) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let V₁ : ℝ := (μ (Metric.ball (1 : CRHeisenberg n) 1)).toReal
  let α : ℝ := (1 / 2 : ℝ) ^ homogDim n
  let B₀ : Set (CRHeisenberg n) := Metric.ball (1 : CRHeisenberg n) (1 / 2)
  let B₁ : Set (CRHeisenberg n) := Metric.ball (1 : CRHeisenberg n) 1
  let A : Set (CRHeisenberg n) := B₁ \ B₀
  have hQ_ge2 : 2 ≤ homogDim n := by rw [homogDim_def]; omega
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 4 := by
    calc α = (1 / 2 : ℝ) ^ homogDim n := rfl
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by positivity) (by norm_num) hQ_ge2
      _ = 1 / 4 := by norm_num
  have h1α_pos : 0 < 1 - α := by linarith
  have hratio_nn : 0 ≤ α / (1 - α) := div_nonneg hα_pos.le h1α_pos.le
  have hratio_le : α / (1 - α) ≤ 1 := (div_le_one h1α_pos).mpr (by linarith)
  have hV₁_pos : 0 < V₁ := haarMeasure_ball_one_toReal_pos zero_lt_one
  have hadm : IsAdmissibleTriple n 1 ⊤ 0 := by
    refine ⟨zero_lt_one, le_rfl, le_top, ENNReal.ofReal_ne_top, ?_⟩
    simp
  have hB₀_meas : MeasurableSet B₀ := Metric.isOpen_ball.measurableSet
  have hB₁_meas : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hA_meas : MeasurableSet A := hB₁_meas.diff hB₀_meas
  have hB₀_sub : B₀ ⊆ B₁ := Metric.ball_subset_ball (by norm_num)
  have hmeas : AEStronglyMeasurable (simpleStepAtom n) μ := by
    have hfun : simpleStepAtom n = fun x ↦ ((V₁⁻¹ : ℝ) : ℂ) *
        (B₀.indicator (fun _ ↦ (1 : ℂ)) x +
          A.indicator (fun _ ↦ ((-(α / (1 - α)) : ℝ) : ℂ)) x) :=
      rfl
    rw [hfun]
    exact (((measurable_const.indicator hB₀_meas).add
      (measurable_const.indicator hA_meas)).const_mul _).aestronglyMeasurable
  have hsupp : ∀ x, x ∉ B₁ → simpleStepAtom n x = 0 := fun x hx ↦ by
    have hx0 : x ∉ B₀ := fun hm ↦ hx (hB₀_sub hm)
    have hxA : x ∉ A := fun hm ↦ hx hm.1
    change ((V₁⁻¹ : ℝ) : ℂ) *
        (B₀.indicator (fun _ ↦ (1 : ℂ)) x +
          A.indicator (fun _ ↦ ((-(α / (1 - α)) : ℝ) : ℂ)) x) = 0
    simp [Set.indicator_of_notMem hx0, Set.indicator_of_notMem hxA]
  have hbound : ∀ x ∈ B₁, ‖simpleStepAtom n x‖ ≤ V₁ ^ (-(1 : ℝ)⁻¹) := fun x _ ↦ by
    rw [inv_one, Real.rpow_neg_one]
    change ‖((V₁⁻¹ : ℝ) : ℂ) *
        (B₀.indicator (fun _ ↦ (1 : ℂ)) x +
          A.indicator (fun _ ↦ ((-(α / (1 - α)) : ℝ) : ℂ)) x)‖ ≤
      V₁⁻¹
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hV₁_pos.le)]
    have hinner : ‖B₀.indicator (fun _ ↦ (1 : ℂ)) x +
        A.indicator (fun _ ↦ ((-(α / (1 - α)) : ℝ) : ℂ)) x‖ ≤ 1 := by
      by_cases hx0 : x ∈ B₀
      · have hxA : x ∉ A := fun hm ↦ hm.2 hx0
        simp [Set.indicator_of_mem hx0, Set.indicator_of_notMem hxA]
      · by_cases hxA : x ∈ A
        · rw [Set.indicator_of_notMem hx0, Set.indicator_of_mem hxA, zero_add,
            Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hratio_nn]
          exact hratio_le
        · simp [Set.indicator_of_notMem hx0, Set.indicator_of_notMem hxA]
    calc V₁⁻¹ * ‖B₀.indicator (fun _ ↦ (1 : ℂ)) x +
            A.indicator (fun _ ↦ ((-(α / (1 - α)) : ℝ) : ℂ)) x‖
        ≤ V₁⁻¹ * 1 := mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hV₁_pos.le)
      _ = V₁⁻¹ := mul_one _
  refine IsAtom.of_bound_top hadm zero_lt_one hmeas hsupp hbound fun P hP ↦ ?_
  rw [Int.toNat_zero] at hP
  obtain ⟨c, rfl⟩ := mem_homogPolySubmodule_zero_iff_const hP
  have hB₀_lt : μ B₀ < ⊤ := (haarMeasure_ball_one_ne_top (n := n) (by norm_num)).lt_top
  have hB₁_lt : μ B₁ < ⊤ := (haarMeasure_ball_one_ne_top (n := n) zero_lt_one).lt_top
  have hA_lt : μ A < ⊤ := (measure_mono Set.sdiff_subset).trans_lt hB₁_lt
  have hB₀_vol : (μ B₀).toReal = α * V₁ := by
    change (μ (Metric.ball (1 : CRHeisenberg n) (1 / 2))).toReal = _
    rw [haarMeasure_ball 1 (by norm_num : (0 : ℝ) < 1 / 2), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hA_vol : (μ A).toReal = (1 - α) * V₁ := by
    have hdiff : μ A = μ B₁ - μ B₀ :=
      measure_sdiff hB₀_sub hB₀_meas.nullMeasurableSet hB₀_lt.ne
    rw [hdiff, ENNReal.toReal_sub_of_le (measure_mono hB₀_sub) hB₁_lt.ne, hB₀_vol]
    change V₁ - α * V₁ = (1 - α) * V₁
    ring
  have hint1 : Integrable (B₀.indicator (fun _ ↦ (1 : ℂ))) μ :=
    (integrableOn_const hB₀_lt.ne).integrable_indicator hB₀_meas
  have hint2 : Integrable (A.indicator (fun _ ↦ ((-(α / (1 - α)) : ℝ) : ℂ))) μ :=
    (integrableOn_const hA_lt.ne).integrable_indicator hA_meas
  have hsum_int : ∫ x : CRHeisenberg n, simpleStepAtom n x ∂μ = 0 := by
    have hfun : simpleStepAtom n = fun x ↦ ((V₁⁻¹ : ℝ) : ℂ) *
        (B₀.indicator (fun _ ↦ (1 : ℂ)) x +
          A.indicator (fun _ ↦ ((-(α / (1 - α)) : ℝ) : ℂ)) x) :=
      rfl
    rw [hfun, integral_const_mul, integral_add hint1 hint2,
      integral_indicator_const (1 : ℂ) hB₀_meas,
      integral_indicator_const ((-(α / (1 - α)) : ℝ) : ℂ) hA_meas,
      Complex.real_smul, Complex.real_smul, measureReal_def, measureReal_def,
      hB₀_vol, hA_vol, mul_one]
    have hcanc :
        (((1 - α) * V₁ : ℝ) : ℂ) * ((-(α / (1 - α)) : ℝ) : ℂ) = -(((α * V₁ : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_neg]
      congr 1
      field_simp [h1α_pos.ne']
    rw [hcanc, add_neg_cancel, mul_zero]
  have hmul_c : (fun x : CRHeisenberg n ↦ simpleStepAtom n x * c) =
      fun x ↦ c * simpleStepAtom n x := funext fun x ↦ mul_comm _ _
  rw [hmul_c, integral_const_mul, hsum_int, mul_zero]

/-- `CRHeisenberg.simpleStepAtom n` is nonzero at the group identity `1`. -/
theorem simpleStepAtom_one_ne_zero (n : ℕ) : simpleStepAtom n 1 ≠ 0 := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let V₁ : ℝ := (μ (Metric.ball (1 : CRHeisenberg n) 1)).toReal
  have hV₁_pos : 0 < V₁ := haarMeasure_ball_one_toReal_pos zero_lt_one
  have heval : simpleStepAtom n 1 = ((V₁⁻¹ : ℝ) : ℂ) := by
    change ((V₁⁻¹ : ℝ) : ℂ) * (_ + _) = ((V₁⁻¹ : ℝ) : ℂ)
    simp [Metric.mem_ball]
  rw [heval, Complex.ofReal_ne_zero]
  exact inv_ne_zero hV₁_pos.ne'

/-- Negative admissibility benchmark: `(1, 1, s)` is never admissible because `p = q = 1`. -/
theorem not_isAdmissibleTriple_one_one (n : ℕ) (s : ℤ) : ¬ IsAdmissibleTriple n 1 1 s := by
  intro h
  exact h.ofReal_p_ne_q ENNReal.ofReal_one

/-- Negative atom benchmark: the nonzero constant indicator on `Metric.ball 1 1` fails moment
vanishing and is not a $(1, \infty, 0)$-atom. -/
theorem not_isAtom_const_ball (n : ℕ) :
    ¬ IsAtom n 1 ⊤ 0 (1 : CRHeisenberg n) 1
      (Set.indicator (Metric.ball (1 : CRHeisenberg n) 1) (fun _ ↦ (1 : ℂ))) := by
  intro ha
  have h0 := ha.integral_mul_poly_eq_zero (const_mem_homogPolySubmodule 1 0)
  have hvol_pos : 0 < (HomogeneousGroup.haarMeasure (CRHeisenberg n)
      (Metric.ball (1 : CRHeisenberg n) 1)).toReal :=
    haarMeasure_ball_one_toReal_pos zero_lt_one
  have heq : (∫ x : CRHeisenberg n,
      Set.indicator (Metric.ball (1 : CRHeisenberg n) 1) (fun _ ↦ (1 : ℂ)) x * 1
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      ((HomogeneousGroup.haarMeasure (CRHeisenberg n)
        (Metric.ball (1 : CRHeisenberg n) 1)).toReal : ℂ) := by
    simp_rw [mul_one]
    rw [integral_indicator_const (1 : ℂ) Metric.isOpen_ball.measurableSet,
      Complex.real_smul, measureReal_def, mul_one]
  rw [heq, Complex.ofReal_eq_zero] at h0
  exact hvol_pos.ne' h0

/-- Intended-domain inhabitation check for `n = 1` (the 3-dimensional CR Heisenberg group). -/
example : ∃ a : CRHeisenberg 1 → ℂ, IsAtom 1 1 ⊤ 0 1 1 a ∧ a 1 ≠ 0 :=
  ⟨simpleStepAtom 1, isAtom_simpleStepAtom 1, simpleStepAtom_one_ne_zero 1⟩

end ConcreteAtoms

end CRHeisenberg
