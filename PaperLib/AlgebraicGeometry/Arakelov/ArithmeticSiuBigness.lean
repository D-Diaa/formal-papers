module

public import PaperLib.AlgebraicGeometry.Arakelov.ArithmeticChowRing
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.BernsteinMarkov
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.BlichfeldtSmallSection
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.FiltrationPigeonhole
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.GradedSectionLattice
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.NumberFieldVolume
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.PolydiscCauchy
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.ProjectiveToricVolume
public import Mathlib.Data.ZMod.Basic

/-!
# Yuan's Arithmetic Siu Inequality, Arithmetic Hilbert–Samuel, and Bigness

Let $\mathcal{X} \to \mathrm{Spec}\,\mathcal{O}_K$ be a regular projective arithmetic variety of
relative dimension $d \ge 0$ (arithmetic dimension $d + 1 \ge 1$) equipped with Hermitian line
bundles $\overline{\mathcal{L}}, \overline{\mathcal{M}}$. Following S. Zhang (1995, *J. Amer. Math.
Soc.* 8, 187–221) and X. Yuan (2008, *Invent. Math.* 173, 603–649, Theorem A, Theorem 2.2, and
Corollary 2.4), this headline module synthesizes Gillet–Soulé arithmetic Chow ring intersection
theory (`ArithmeticChowRing`), graded Euclidean section lattices and Gromov–Blichfeldt
Hilbert–Samuel asymptotics (`GradedSectionLattice`), and exact divisor-restriction filtration
telescoping (`FiltrationPigeonhole`) into a complete theory of Yuan's arithmetic Siu inequality,
arithmetic bigness, unconditional realizations across all dimensions $d \ge 0$, and sharpness
disproofs:

1. **Arithmetic Chow Ring Siu Intersection Calculus and Constant-Metric Shifts**
   (`siuIntersectionDiff_eq_arithVol_sub`, `siuIntersectionDiff_self`, `siuIntersectionDiff_smul`,
   `siuIntersectionDiff_eq_of_isNumericallyEquiv`, `siuIntersectionDiff_add_constMetric`):
   algebraic properties, numerical-equivalence invariance, and constant-metric shift formulas for
   $\widehat{\mathrm{vol}}(\overline{\mathcal{L}}) -
   (d + 1)\,\widehat{\deg}(\overline{\mathcal{L}}^d \cdot \overline{\mathcal{M}})$ in any
   `IsArithmeticChowRing (d + 1)`.
2. **Ample Divisor-Restriction Filtrations and Unified Lattice–Filtration Siu Theorem**
   (`AmpleDivisorFiltration`, `yuan_ample_filtration_siu_ereal`, `yuan_ample_filtration_siu_real`,
   `yuan_lattice_filtration_siu_ereal`): $m$-step exact small-section filtrations along an effective
   divisor, factorial-ratio Siu subtraction in `EReal` and `ℝ`, and unified derivation from
   `GradedSectionLattice.SectionLattice` covolume convergence + `HasBernsteinMarkovProperty`.
3. **General Nef Arithmetic Siu Theorem and Super-Exponential Bigness Criterion**
   (`yuan_nef_arithmetic_siu`, `yuan_nef_arithmetic_siu_ereal`,
   `yuan_arith_bigness_small_sections`, `yuan_arith_bigness_exp_section_count`): diagonal ample
   perturbation `(L + ε • A, M + ε • A)` extending Siu's inequality to nef cones with zero
   continuity assumption on the volume functional, and production of $\exp(\alpha m^{d+1})$ small
   global sections whenever $(d + 1)\,\widehat{\deg}(L^d \cdot M) < \widehat{\mathrm{vol}}(L)$.
4. **Unconditional Classical Realizations Across All Dimensions and Sharpness Disproofs**:
   concrete divisor filtrations (`primeCongruenceFiltration` in $d = 0$, `jetHyperplaneFiltration`
   in $d = 1$), unconditional Hilbert–Samuel and Yuan Siu realizations over every `[NumberField K]`
   ($d = 0$) and on $\mathbb{P}^d_{\mathbb{Z}}$ for all $d \ge 1$, and three sharpness disproofs
   establishing necessity of nefness in $d = 0$, necessity of archimedean nefness in $d \ge 1$, and
   exactness of the constant `d + 1` for all `1 ≤ d` and every `c < d + 1`.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.ArithmeticSiuBigness

open Filter Topology
open scoped Nat

/-! ### Part 1: Arithmetic Chow Ring Siu Calculus and Constant-Metric Shift Identities -/

section ChowRingSiuIdentities

variable {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]

/-- Bridge identifying `FiltrationPigeonhole.siuIntersectionDiff arithDeg d L M` with
`arithVol arithDeg (d + 1) L - (d + 1) * arithDeg (L ^ d * M)`. -/
theorem siuIntersectionDiff_eq_arithVol_sub (arithDeg : R →ₗ[ℝ] ℝ) (d : ℕ) (L M : R) :
    FiltrationPigeonhole.siuIntersectionDiff arithDeg d L M =
      arithVol arithDeg (d + 1) L - (d + 1 : ℝ) * arithDeg (L ^ d * M) := by
  rw [FiltrationPigeonhole.siuIntersectionDiff_def, arithVol_def]

/-- At `M = 0`, `siuIntersectionDiff arithDeg d L 0` reduces to `arithVol arithDeg (d + 1) L`. -/
theorem siuIntersectionDiff_zero_right (arithDeg : R →ₗ[ℝ] ℝ) (d : ℕ) (L : R) :
    FiltrationPigeonhole.siuIntersectionDiff arithDeg d L 0 = arithVol arithDeg (d + 1) L := by
  rw [siuIntersectionDiff_eq_arithVol_sub, mul_zero, map_zero, mul_zero, sub_zero]

/-- On the diagonal `(L, L)`, `siuIntersectionDiff arithDeg d L L` equals
`-d * arithVol arithDeg (d + 1) L`. -/
theorem siuIntersectionDiff_self (arithDeg : R →ₗ[ℝ] ℝ) (d : ℕ) (L : R) :
    FiltrationPigeonhole.siuIntersectionDiff arithDeg d L L =
      -(d : ℝ) * arithVol arithDeg (d + 1) L := by
  rw [siuIntersectionDiff_eq_arithVol_sub, ← pow_succ, ← arithVol_def]
  ring

/-- Degree-`(d + 1)` joint scalar homogeneity of `siuIntersectionDiff`. -/
theorem siuIntersectionDiff_smul (arithDeg : R →ₗ[ℝ] ℝ) (d : ℕ) (t : ℝ) (L M : R) :
    FiltrationPigeonhole.siuIntersectionDiff arithDeg d (t • L) (t • M) =
      t ^ (d + 1) * FiltrationPigeonhole.siuIntersectionDiff arithDeg d L M := by
  rw [siuIntersectionDiff_eq_arithVol_sub, siuIntersectionDiff_eq_arithVol_sub, arithVol_smul,
    smul_pow, smul_mul_smul_comm, ← pow_succ, map_smul, smul_eq_mul]
  ring

/-- Numerical equivalence invariance of Yuan's Siu intersection difference. -/
theorem siuIntersectionDiff_eq_of_isNumericallyEquiv {arithDeg : R →ₗ[ℝ] ℝ} (d : ℕ)
    {L₁ L₂ M₁ M₂ : R} (hL : IsNumericallyEquiv arithDeg L₁ L₂)
    (hM : IsNumericallyEquiv arithDeg M₁ M₂) :
    FiltrationPigeonhole.siuIntersectionDiff arithDeg d L₁ M₁ =
      FiltrationPigeonhole.siuIntersectionDiff arithDeg d L₂ M₂ := by
  rw [siuIntersectionDiff_eq_arithVol_sub, siuIntersectionDiff_eq_arithVol_sub,
    arithVol_eq_of_isNumericallyEquiv hL (d + 1)]
  congr 2
  have h1 : arithDeg (L₁ ^ d * M₁) = arithDeg (M₁ * L₂ ^ d) := by
    rw [mul_comm (L₁ ^ d) M₁]
    exact arithDeg_mul_pow_eq_of_isNumericallyEquiv hL M₁ d
  have h2 : arithDeg (M₁ * L₂ ^ d) = arithDeg (L₂ ^ d * M₂) := by
    have hdiff := (isNumericallyEquiv_iff arithDeg M₁ M₂).mp hM (L₂ ^ d)
    rw [mul_sub, map_sub] at hdiff
    rw [mul_comm]
    exact sub_eq_zero.mp hdiff
  exact h1.trans h2

/-- Constant-metric shift expansion of `arithDeg ((L + (0, c₁))^d * (M + (0, c₂)))` in any
`IsArithmeticChowRing (d + 1)` with `1 ≤ d`. -/
theorem arithDeg_add_constMetric_pow_mul_add_constMetric
    {d : ℕ} (hd : 1 ≤ d) {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
    [IsArithmeticChowRing (d + 1) arithDeg chern complexInt pureArchClosed]
    (L M : R) (c₁ c₂ : ℝ) :
    arithDeg ((L + constMetric pureArchClosed c₁) ^ d * (M + constMetric pureArchClosed c₂)) =
      arithDeg (L ^ d * M) + c₂ * complexVol chern complexInt (d + 1) L +
        (d : ℝ) * c₁ * complexInt (chern M * chern L ^ (d - 1)) := by
  have hn2 : 2 ≤ d + 1 := by omega
  have hshift := arithDeg_mul_add_constMetric_pow
    (dim := d + 1) (arithDeg := arithDeg) (chern := chern)
    (complexInt := complexInt) (pureArchClosed := pureArchClosed) hn2
    (M + constMetric pureArchClosed c₂) L c₁
  simp only [Nat.add_sub_cancel, show d + 1 - 2 = d - 1 by omega] at hshift
  rw [mul_comm, hshift,
    chern_add_constMetric (dim := d + 1) (arithDeg := arithDeg) (complexInt := complexInt)]
  have hfirst :
      arithDeg ((M + constMetric pureArchClosed c₂) * L ^ d) =
        arithDeg (L ^ d * M) + c₂ * complexVol chern complexInt (d + 1) L := by
    rw [add_mul, map_add, mul_comm M (L ^ d), mul_comm (constMetric pureArchClosed c₂) (L ^ d),
      pow_mul_constMetric (dim := d + 1) (arithDeg := arithDeg)
        (chern := chern) (complexInt := complexInt),
      IsArithmeticChowRing.arithDeg_pureArchClosed_apply (dim := d + 1) (chern := chern),
      map_smul, smul_eq_mul, complexVol_def, Nat.add_sub_cancel]
  rw [hfirst]

/-- **Constant-Metric Shift Siu Identity** in any `IsArithmeticChowRing (d + 1)` (`1 ≤ d`). -/
theorem siuIntersectionDiff_add_constMetric
    {d : ℕ} (hd : 1 ≤ d) {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
    [IsArithmeticChowRing (d + 1) arithDeg chern complexInt pureArchClosed]
    (L M : R) (c₁ c₂ : ℝ) :
    FiltrationPigeonhole.siuIntersectionDiff arithDeg d
        (L + constMetric pureArchClosed c₁) (M + constMetric pureArchClosed c₂) =
      FiltrationPigeonhole.siuIntersectionDiff arithDeg d L M +
        (d + 1 : ℝ) * (c₁ - c₂) * complexVol chern complexInt (d + 1) L -
        (d + 1 : ℝ) * (d : ℝ) * c₁ * complexInt (chern M * chern L ^ (d - 1)) := by
  have hn1 : 1 ≤ d + 1 := Nat.le_add_left 1 d
  rw [siuIntersectionDiff_eq_arithVol_sub, siuIntersectionDiff_eq_arithVol_sub,
    arithVol_add_constMetric (dim := d + 1) (chern := chern) (complexInt := complexInt) hn1,
    arithDeg_add_constMetric_pow_mul_add_constMetric (chern := chern) hd]
  push_cast
  ring

/-- Pure-archimedean right-hand shift specialization (`M = 0`): comparing `L + (0, c₁)` against a
trivial bundle with constant metric `(0, c₂)` shifts `arithVol` by
`(d + 1) * (c₁ - c₂) * complexVol`. -/
theorem siuIntersectionDiff_add_constMetric_pure_right
    {d : ℕ} (hd : 1 ≤ d) {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
    [IsArithmeticChowRing (d + 1) arithDeg chern complexInt pureArchClosed]
    (L : R) (c₁ c₂ : ℝ) :
    FiltrationPigeonhole.siuIntersectionDiff arithDeg d
        (L + constMetric pureArchClosed c₁) (constMetric pureArchClosed c₂) =
      arithVol arithDeg (d + 1) L +
        (d + 1 : ℝ) * (c₁ - c₂) * complexVol chern complexInt (d + 1) L := by
  have h := siuIntersectionDiff_add_constMetric (arithDeg := arithDeg) (chern := chern)
    (complexInt := complexInt) (pureArchClosed := pureArchClosed) hd L 0 c₁ c₂
  rw [zero_add, siuIntersectionDiff_zero_right, map_zero, zero_mul, map_zero, mul_zero, sub_zero]
    at h
  exact h

end ChowRingSiuIdentities

/-! ### Part 2: Ample Divisor-Restriction Filtrations and Unified Lattice–Filtration Siu -/

section AmpleFiltrationSiu

/-- Yuan's $m$-step exact divisor-restriction small-section filtration
`0 → G m (j + 1) →[incl m j] G m j →[restrict m j] Q m j` (`j < m`) in relative dimension `d`,
equipped with ambient/step small-section finsets `smallSec m j`, quotient finsets `quotSec m j`,
and degree-`d` polynomial quotient log-cardinality bound `quotLogBound m`. -/
structure AmpleDivisorFiltration (d : ℕ)
    (G Q : ℕ → ℕ → Type*)
    [∀ m j, AddCommGroup (G m j)] [∀ m j, AddCommGroup (Q m j)] where
  /-- Step inclusion `G m (j + 1) →+ G m j` of sections vanishing to order `j + 1`. -/
  incl : ∀ m j, G m (j + 1) →+ G m j
  /-- Injectivity of every step inclusion `incl m j`. -/
  incl_injective : ∀ m j, Function.Injective (incl m j)
  /-- Step divisor-restriction homomorphism `G m j →+ Q m j`. -/
  restrict : ∀ m j, G m j →+ Q m j
  /-- Left-exactness `ker (restrict m j) ⊆ range (incl m j)` for all `j < m`. -/
  exact : ∀ m, ∀ j < m, ∀ y : G m j, restrict m j y = 0 → y ∈ (incl m j).range
  /-- Small-section finset `S m j ⊆ G m j` at tensor power `m` and filtration step `j`. -/
  smallSec : ∀ m j, Finset (G m j)
  /-- Quotient small-section finset `SQ m j ⊆ Q m j` bounding restricted sections. -/
  quotSec : ∀ m j, Finset (Q m j)
  /-- Nonemptiness of the ambient small-section finset `S m 0` for every `m`. -/
  smallSec_zero_pos : ∀ m, 0 < (smallSec m 0).card
  /-- Nonemptiness of every quotient finset `SQ m j` for `j < m`. -/
  quotSec_pos : ∀ m, ∀ j < m, 0 < (quotSec m j).card
  /-- Restriction image containment `restrict m j (S m j) ⊆ SQ m j` for `j < m`. -/
  maps_to_quot :
    ∀ m, ∀ j < m, restrict m j '' (smallSec m j : Set (G m j)) ⊆ (quotSec m j : Set (Q m j))
  /-- Pairwise fiber-difference lifting `incl m j x = y₁ - y₂ → x ∈ S m (j + 1)` for `j < m`. -/
  fiber_diff_mem :
    ∀ m, ∀ j < m, ∀ y₁ ∈ smallSec m j, ∀ y₂ ∈ smallSec m j,
      ∀ x : G m (j + 1), incl m j x = y₁ - y₂ → x ∈ smallSec m (j + 1)
  /-- Uniform step upper bound `Q_top m` on `log #(SQ m j)` across `j < m`. -/
  quotLogBound : ℕ → ℝ
  /-- Stepwise logarithmic bound `log #(SQ m j) ≤ quotLogBound m` for `j < m`. -/
  log_quotSec_le : ∀ m, ∀ j < m, Real.log ((quotSec m j).card : ℝ) ≤ quotLogBound m
  /-- Polynomial growth constant for `quotLogBound` in relative dimension `d`. -/
  quotGrowthConst : ℝ
  /-- Degree-`d` polynomial growth bound `quotLogBound m ≤ quotGrowthConst * (m + 1) ^ d`. -/
  quotLogBound_le : ∀ m : ℕ, quotLogBound m ≤ quotGrowthConst * ((m : ℝ) + 1) ^ d

variable {G Q : ℕ → ℕ → Type*} [∀ m j, AddCommGroup (G m j)] [∀ m j, AddCommGroup (Q m j)]

/-- Ambient effective $\widehat{h}^0$ sequence `m ↦ log #(S m 0)` of an `AmpleDivisorFiltration`. -/
noncomputable def AmpleDivisorFiltration.ambientH0Seq {d : ℕ}
    (F : AmpleDivisorFiltration d G Q) (m : ℕ) : ℝ :=
  Real.log ((F.smallSec m 0).card : ℝ)

/-- Unfolding `@[simp]` lemma for `AmpleDivisorFiltration.ambientH0Seq`. -/
@[simp]
theorem AmpleDivisorFiltration.ambientH0Seq_apply {d : ℕ}
    (F : AmpleDivisorFiltration d G Q) (m : ℕ) :
    F.ambientH0Seq m = Real.log ((F.smallSec m 0).card : ℝ) := rfl

/-- Terminal difference-bundle effective $\widehat{h}^0$ sequence `m ↦ log #(S m m)` of an
`AmpleDivisorFiltration`. -/
noncomputable def AmpleDivisorFiltration.diffH0Seq {d : ℕ}
    (F : AmpleDivisorFiltration d G Q) (m : ℕ) : ℝ :=
  Real.log ((F.smallSec m m).card : ℝ)

/-- Unfolding `@[simp]` lemma for `AmpleDivisorFiltration.diffH0Seq`. -/
@[simp]
theorem AmpleDivisorFiltration.diffH0Seq_apply {d : ℕ}
    (F : AmpleDivisorFiltration d G Q) (m : ℕ) :
    F.diffH0Seq m = Real.log ((F.smallSec m m).card : ℝ) := rfl

/-- Normalized degree-`d` divisor-restriction upper bound `((d! / m^d) * quotLogBound m)`. -/
noncomputable def AmpleDivisorFiltration.rescaledQuotBound {d : ℕ}
    (F : AmpleDivisorFiltration d G Q) (m : ℕ) : ℝ :=
  ((d.factorial : ℝ) / (m : ℝ) ^ d) * F.quotLogBound m

/-- Unfolding `@[simp]` lemma for `AmpleDivisorFiltration.rescaledQuotBound`. -/
@[simp]
theorem AmpleDivisorFiltration.rescaledQuotBound_apply {d : ℕ}
    (F : AmpleDivisorFiltration d G Q) (m : ℕ) :
    F.rescaledQuotBound m = ((d.factorial : ℝ) / (m : ℝ) ^ d) * F.quotLogBound m := rfl

/-- Multiplicative cardinality bound `#(S m 0) ≤ #(S m m) * ∏_{j < m} #(SQ m j)`. -/
theorem AmpleDivisorFiltration.card_ambient_le_mul_prod {d : ℕ}
    (F : AmpleDivisorFiltration d G Q) (m : ℕ) :
    (F.smallSec m 0).card ≤
      (F.smallSec m m).card * ∏ j ∈ Finset.range m, (F.quotSec m j).card :=
  FiltrationPigeonhole.card_filtration_le_mul_prod (F.incl m) (F.incl_injective m) (F.restrict m)
    (F.exact m) (F.smallSec m) (F.quotSec m) (F.maps_to_quot m) (F.fiber_diff_mem m)

/-- Terminal nonemptiness `0 < #(S m m)` at every tensor power `m`. -/
theorem AmpleDivisorFiltration.diffSec_card_pos {d : ℕ}
    (F : AmpleDivisorFiltration d G Q) (m : ℕ) :
    0 < (F.smallSec m m).card :=
  FiltrationPigeonhole.card_pos_filtration_of_pos (F.incl m) (F.incl_injective m) (F.restrict m)
    (F.exact m) (F.smallSec m) (F.quotSec m) (F.maps_to_quot m) (F.fiber_diff_mem m)
    (F.smallSec_zero_pos m)

/-- Logarithmic telescoping lower bound `ambientH0Seq m - m * quotLogBound m ≤ diffH0Seq m`. -/
theorem AmpleDivisorFiltration.ambientH0_sub_mul_quotBound_le_diffH0 {d : ℕ}
    (F : AmpleDivisorFiltration d G Q) (m : ℕ) :
    F.ambientH0Seq m - (m : ℝ) * F.quotLogBound m ≤ F.diffH0Seq m := by
  have htel := FiltrationPigeonhole.log_card_filtration_ge_sub_sum (F.incl m) (F.incl_injective m)
    (F.restrict m) (F.exact m) (F.smallSec m) (F.quotSec m) (F.maps_to_quot m)
    (F.fiber_diff_mem m) (F.smallSec_zero_pos m) (F.quotSec_pos m)
  have hsum_le : ∑ j ∈ Finset.range m, Real.log ((F.quotSec m j).card : ℝ) ≤
      (m : ℝ) * F.quotLogBound m := by
    calc
      ∑ j ∈ Finset.range m, Real.log ((F.quotSec m j).card : ℝ) ≤
          ∑ _j ∈ Finset.range m, F.quotLogBound m :=
        Finset.sum_le_sum fun j hj ↦ F.log_quotSec_le m j (Finset.mem_range.mp hj)
      _ = (m : ℝ) * F.quotLogBound m := by simp
  rw [AmpleDivisorFiltration.ambientH0Seq_apply, AmpleDivisorFiltration.diffH0Seq_apply]
  linarith

/-- **Yuan's Ample Filtration Siu Theorem (`EReal` `liminf` Form)** over any commutative
`ℝ`-algebra `R` equipped with an arithmetic degree map `arithDeg : R →ₗ[ℝ] ℝ` (in particular any
`IsArithmeticChowRing (d + 1)`). -/
theorem yuan_ample_filtration_siu_liminf_ereal
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (F : AmpleDivisorFiltration d G Q) (L M : R)
    (hAmb : (arithVol arithDeg (d + 1) L : EReal) ≤
      Filter.liminf
        (fun m : ℕ ↦ ((GradedSectionLattice.rescaledH0Seq d F.ambientH0Seq m : ℝ) : EReal))
        Filter.atTop)
    (hQuot : Filter.Tendsto F.rescaledQuotBound Filter.atTop (nhds (arithDeg (L ^ d * M)))) :
    ((arithVol arithDeg (d + 1) L - (d + 1 : ℝ) * arithDeg (L ^ d * M) : ℝ) : EReal) ≤
      Filter.liminf
        (fun m : ℕ ↦ ((GradedSectionLattice.rescaledH0Seq d F.diffH0Seq m : ℝ) : EReal))
        Filter.atTop := by
  have ha : (arithVol arithDeg (d + 1) L : EReal) ≤
      Filter.liminf
        (fun m : ℕ ↦ ((FiltrationPigeonhole.volScale d m * F.ambientH0Seq m : ℝ) : EReal))
        Filter.atTop := by
    simpa only [GradedSectionLattice.rescaledH0Seq_apply] using hAmb
  have hQ : Filter.Tendsto
      (fun m : ℕ ↦ ((d.factorial : ℝ) / (m : ℝ) ^ d) * F.quotLogBound m)
      Filter.atTop (nhds (arithDeg (L ^ d * M))) :=
    (funext F.rescaledQuotBound_apply) ▸ hQuot
  have herr : Filter.Tendsto (fun m : ℕ ↦ (0 : ℝ) / (m : ℝ) ^ (d + 1)) Filter.atTop (nhds 0) := by
    simp only [zero_div, tendsto_const_nhds]
  have hq_le : ∀ᶠ m in Filter.atTop,
      ∀ j ∈ Finset.range m, Real.log ((F.quotSec m j).card : ℝ) ≤ F.quotLogBound m :=
    Eventually.of_forall fun m j hj ↦ F.log_quotSec_le m j (Finset.mem_range.mp hj)
  have hstep : ∀ᶠ m in Filter.atTop,
      F.ambientH0Seq m - ∑ j ∈ Finset.range m, Real.log ((F.quotSec m j).card : ℝ) - 0 ≤
        F.diffH0Seq m := by
    refine Eventually.of_forall fun m ↦ ?_
    rw [sub_zero]
    exact FiltrationPigeonhole.log_card_filtration_ge_sub_sum (F.incl m) (F.incl_injective m)
      (F.restrict m) (F.exact m) (F.smallSec m) (F.quotSec m) (F.maps_to_quot m)
      (F.fiber_diff_mem m) (F.smallSec_zero_pos m) (F.quotSec_pos m)
  have hres := FiltrationPigeonhole.ereal_siu_liminf_ge d ha hQ herr hq_le hstep
  simpa only [GradedSectionLattice.rescaledH0Seq_apply] using hres

/-- **Yuan's Ample Filtration Siu Theorem (`arithSectionVolEReal` Form)**. -/
theorem yuan_ample_filtration_siu_ereal
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (F : AmpleDivisorFiltration d G Q) (L M : R)
    (hAmb : (arithVol arithDeg (d + 1) L : EReal) ≤
      Filter.liminf
        (fun m : ℕ ↦ ((GradedSectionLattice.rescaledH0Seq d F.ambientH0Seq m : ℝ) : EReal))
        Filter.atTop)
    (hQuot : Filter.Tendsto F.rescaledQuotBound Filter.atTop (nhds (arithDeg (L ^ d * M)))) :
    ((arithVol arithDeg (d + 1) L - (d + 1 : ℝ) * arithDeg (L ^ d * M) : ℝ) : EReal) ≤
      GradedSectionLattice.arithSectionVolEReal d F.diffH0Seq := by
  rw [GradedSectionLattice.arithSectionVolEReal_def]
  exact (yuan_ample_filtration_siu_liminf_ereal F L M hAmb hQuot).trans Filter.liminf_le_limsup

/-- Error-perturbed **Ample Filtration Siu Theorem** allowing a sub-leading gauge/division error
`err m` (`err m / m^(d + 1) → 0`) between `F.diffH0Seq` and an effective $\widehat{h}^0$ sequence
`h_diff`. -/
theorem yuan_ample_filtration_siu_with_err_ereal
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (F : AmpleDivisorFiltration d G Q) (L M : R) {err h_diff : ℕ → ℝ}
    (hAmb : (arithVol arithDeg (d + 1) L : EReal) ≤
      Filter.liminf
        (fun m : ℕ ↦ ((GradedSectionLattice.rescaledH0Seq d F.ambientH0Seq m : ℝ) : EReal))
        Filter.atTop)
    (hQuot : Filter.Tendsto F.rescaledQuotBound Filter.atTop (nhds (arithDeg (L ^ d * M))))
    (herr : Filter.Tendsto (fun m : ℕ ↦ err m / (m : ℝ) ^ (d + 1)) Filter.atTop (nhds 0))
    (hdiff_ge : ∀ᶠ m in Filter.atTop, F.diffH0Seq m - err m ≤ h_diff m) :
    ((arithVol arithDeg (d + 1) L - (d + 1 : ℝ) * arithDeg (L ^ d * M) : ℝ) : EReal) ≤
      GradedSectionLattice.arithSectionVolEReal d h_diff := by
  have ha : (arithVol arithDeg (d + 1) L : EReal) ≤
      Filter.liminf
        (fun m : ℕ ↦ ((FiltrationPigeonhole.volScale d m * F.ambientH0Seq m : ℝ) : EReal))
        Filter.atTop := by
    simpa only [GradedSectionLattice.rescaledH0Seq_apply] using hAmb
  have hQ : Filter.Tendsto
      (fun m : ℕ ↦ ((d.factorial : ℝ) / (m : ℝ) ^ d) * F.quotLogBound m)
      Filter.atTop (nhds (arithDeg (L ^ d * M))) :=
    (funext F.rescaledQuotBound_apply) ▸ hQuot
  have hq_le : ∀ᶠ m in Filter.atTop,
      ∀ j ∈ Finset.range m, Real.log ((F.quotSec m j).card : ℝ) ≤ F.quotLogBound m :=
    Eventually.of_forall fun m j hj ↦ F.log_quotSec_le m j (Finset.mem_range.mp hj)
  have hstep : ∀ᶠ m in Filter.atTop,
      F.ambientH0Seq m - ∑ j ∈ Finset.range m, Real.log ((F.quotSec m j).card : ℝ) - err m ≤
        h_diff m := by
    filter_upwards [hdiff_ge] with m hm
    have htel := FiltrationPigeonhole.log_card_filtration_ge_sub_sum (F.incl m)
      (F.incl_injective m) (F.restrict m) (F.exact m) (F.smallSec m) (F.quotSec m)
      (F.maps_to_quot m) (F.fiber_diff_mem m) (F.smallSec_zero_pos m) (F.quotSec_pos m)
    linarith [show F.ambientH0Seq m = Real.log ((F.smallSec m 0).card : ℝ) from rfl,
      show F.diffH0Seq m = Real.log ((F.smallSec m m).card : ℝ) from rfl]
  rw [GradedSectionLattice.arithSectionVolEReal_def]
  simpa only [GradedSectionLattice.rescaledH0Seq_apply] using
    FiltrationPigeonhole.ereal_siu_limsup_ge d ha hQ herr hq_le hstep

/-- **`ℝ`-Valued Ample Filtration Siu Theorem** under `IsBoundedUnder` on `F.diffH0Seq`. -/
theorem yuan_ample_filtration_siu_real
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (F : AmpleDivisorFiltration d G Q) (L M : R)
    (hub_diff : Filter.atTop.IsBoundedUnder (· ≤ ·)
      (GradedSectionLattice.rescaledH0Seq d F.diffH0Seq))
    (hAmb : arithVol arithDeg (d + 1) L ≤
      Filter.liminf (GradedSectionLattice.rescaledH0Seq d F.ambientH0Seq) Filter.atTop)
    (hQuot : Filter.Tendsto F.rescaledQuotBound Filter.atTop (nhds (arithDeg (L ^ d * M)))) :
    arithVol arithDeg (d + 1) L - (d + 1 : ℝ) * arithDeg (L ^ d * M) ≤
      GradedSectionLattice.arithSectionVol d F.diffH0Seq := by
  have hres_eq (f : ℕ → ℝ) :
      GradedSectionLattice.rescaledH0Seq d f =
        fun m : ℕ ↦ FiltrationPigeonhole.volScale d m * f m :=
    funext (GradedSectionLattice.rescaledH0Seq_apply d f)
  have ha_bdd : Filter.atTop.IsBoundedUnder (· ≥ ·)
      (fun m : ℕ ↦ FiltrationPigeonhole.volScale d m * F.ambientH0Seq m) := by
    refine ⟨0, Filter.eventually_map.mpr ?_⟩
    refine Eventually.of_forall fun m ↦ ?_
    rw [AmpleDivisorFiltration.ambientH0Seq_apply]
    exact mul_nonneg (FiltrationPigeonhole.volScale_nonneg d m)
      (Real.log_nonneg (Nat.one_le_cast.mpr (F.smallSec_zero_pos m)))
  have hub_raw : Filter.atTop.IsBoundedUnder (· ≤ ·)
      (fun m : ℕ ↦ FiltrationPigeonhole.volScale d m * F.diffH0Seq m) :=
    hres_eq F.diffH0Seq ▸ hub_diff
  have ha_raw : arithVol arithDeg (d + 1) L ≤
      Filter.liminf (fun m : ℕ ↦ FiltrationPigeonhole.volScale d m * F.ambientH0Seq m)
        Filter.atTop :=
    hres_eq F.ambientH0Seq ▸ hAmb
  have hQ : Filter.Tendsto
      (fun m : ℕ ↦ ((d.factorial : ℝ) / (m : ℝ) ^ d) * F.quotLogBound m)
      Filter.atTop (nhds (arithDeg (L ^ d * M))) :=
    (funext F.rescaledQuotBound_apply) ▸ hQuot
  have herr : Filter.Tendsto (fun m : ℕ ↦ (0 : ℝ) / (m : ℝ) ^ (d + 1)) Filter.atTop (nhds 0) := by
    simp only [zero_div, tendsto_const_nhds]
  have hq_le : ∀ᶠ m in Filter.atTop,
      ∀ j ∈ Finset.range m, Real.log ((F.quotSec m j).card : ℝ) ≤ F.quotLogBound m :=
    Eventually.of_forall fun m j hj ↦ F.log_quotSec_le m j (Finset.mem_range.mp hj)
  have hstep : ∀ᶠ m in Filter.atTop,
      F.ambientH0Seq m - ∑ j ∈ Finset.range m, Real.log ((F.quotSec m j).card : ℝ) - 0 ≤
        F.diffH0Seq m := by
    refine Eventually.of_forall fun m ↦ ?_
    rw [sub_zero]
    exact FiltrationPigeonhole.log_card_filtration_ge_sub_sum (F.incl m) (F.incl_injective m)
      (F.restrict m) (F.exact m) (F.smallSec m) (F.quotSec m) (F.maps_to_quot m)
      (F.fiber_diff_mem m) (F.smallSec_zero_pos m) (F.quotSec_pos m)
  rw [GradedSectionLattice.arithSectionVol_def, hres_eq F.diffH0Seq]
  exact FiltrationPigeonhole.real_siu_limsup_ge d ha_bdd hub_raw ha_raw hQ herr hq_le hstep

/-- Ample filtration bigness corollary: if `(d + 1) * arithDeg (L ^ d * M) < arithVol arithDeg
(d + 1) L`, then `F.diffH0Seq` is arithmetically big. -/
theorem yuan_ample_filtration_bigness
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (F : AmpleDivisorFiltration d G Q) (L M : R)
    (hAmb : (arithVol arithDeg (d + 1) L : EReal) ≤
      Filter.liminf
        (fun m : ℕ ↦ ((GradedSectionLattice.rescaledH0Seq d F.ambientH0Seq m : ℝ) : EReal))
        Filter.atTop)
    (hQuot : Filter.Tendsto F.rescaledQuotBound Filter.atTop (nhds (arithDeg (L ^ d * M))))
    (hlt : (d + 1 : ℝ) * arithDeg (L ^ d * M) < arithVol arithDeg (d + 1) L) :
    GradedSectionLattice.IsArithBig d F.diffH0Seq := by
  rw [GradedSectionLattice.isArithBig_iff]
  have hpos : (0 : EReal) <
      ((arithVol arithDeg (d + 1) L - (d + 1 : ℝ) * arithDeg (L ^ d * M) : ℝ) : EReal) :=
    EReal.coe_pos.mpr (sub_pos.mpr hlt)
  exact hpos.trans_le (yuan_ample_filtration_siu_ereal F L M hAmb hQuot)

/-- **Unified Lattice–Filtration Ample Siu Synthesis**: combining a
`GradedSectionLattice.SectionLattice` for the ambient Hermitian bundle `L` (with
`HasBernsteinMarkovProperty` and covolume convergence to `arithVol L`) with an
`AmpleDivisorFiltration` along `M` (`G_amb.effectiveH0Seq m ≤ F.ambientH0Seq m` eventually) yields
Yuan's Siu lower bound on `F.diffH0Seq` from $L^2$ covolume + Bernstein–Markov + exact-sequence
pigeonhole alone. -/
theorem yuan_lattice_filtration_siu_ereal
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (G_amb : GradedSectionLattice.SectionLattice d)
    (F : AmpleDivisorFiltration d G Q) (L M : R)
    (hBM : BernsteinMarkov.HasBernsteinMarkovProperty G_amb.distort)
    (hcov : Filter.Tendsto (GradedSectionLattice.rescaledH0Seq d G_amb.covolumeEulerCharSeq)
      Filter.atTop (nhds (arithVol arithDeg (d + 1) L)))
    (hdom : ∀ᶠ m in Filter.atTop, G_amb.effectiveH0Seq m ≤ F.ambientH0Seq m)
    (hQuot : Filter.Tendsto F.rescaledQuotBound Filter.atTop (nhds (arithDeg (L ^ d * M)))) :
    ((arithVol arithDeg (d + 1) L - (d + 1 : ℝ) * arithDeg (L ^ d * M) : ℝ) : EReal) ≤
      GradedSectionLattice.arithSectionVolEReal d F.diffH0Seq := by
  have hgb := (GradedSectionLattice.gromov_blichfeldt_volEReal_ge_of_tendsto G_amb hBM hcov).1
  have hmono :
      Filter.liminf
          (fun m : ℕ ↦ ((GradedSectionLattice.rescaledH0Seq d G_amb.effectiveH0Seq m : ℝ) : EReal))
          Filter.atTop ≤
        Filter.liminf
          (fun m : ℕ ↦ ((GradedSectionLattice.rescaledH0Seq d F.ambientH0Seq m : ℝ) : EReal))
          Filter.atTop := by
    refine Filter.liminf_le_liminf ?_
    filter_upwards [hdom] with m hm
    rw [EReal.coe_le_coe_iff, GradedSectionLattice.rescaledH0Seq_apply,
      GradedSectionLattice.rescaledH0Seq_apply]
    exact mul_le_mul_of_nonneg_left hm (FiltrationPigeonhole.volScale_nonneg d m)
  exact yuan_ample_filtration_siu_ereal F L M (hgb.trans hmono) hQuot

end AmpleFiltrationSiu

/-! ### Part 3: Yuan's General Nef Arithmetic Siu Theorem and Bigness Criterion -/

section GeneralNefSiuAndBigness

/-- **Yuan's General Nef Arithmetic Siu Theorem (`ℝ`-Valued, Zero Continuity on `V`)**
(Yuan 2008, Theorem 2.2): over any commutative `ℝ`-algebra `R` equipped with `arithDeg : R →ₗ[ℝ] ℝ`
(in particular any `IsArithmeticChowRing (d + 1)`), if `X + ε • A ∈ Ample` for every `X ∈ Nef` and
`ε > 0` and Siu's inequality holds on `Ample × Ample`, then Siu's inequality holds on `Nef × Nef`
with zero continuity assumption on `V : R → ℝ`. -/
theorem yuan_nef_arithmetic_siu
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (V : R → ℝ) (Nef Ample : Set R) (A : R)
    (hPert : ∀ X ∈ Nef, ∀ ε : ℝ, 0 < ε → X + ε • A ∈ Ample)
    (hAmpleSiu : ∀ X ∈ Ample, ∀ Y ∈ Ample,
      arithVol arithDeg (d + 1) X - (d + 1 : ℝ) * arithDeg (X ^ d * Y) ≤ V (X - Y))
    {L M : R} (hL : L ∈ Nef) (hM : M ∈ Nef) :
    arithVol arithDeg (d + 1) L - (d + 1 : ℝ) * arithDeg (L ^ d * M) ≤ V (L - M) := by
  rw [← siuIntersectionDiff_eq_arithVol_sub]
  refine FiltrationPigeonhole.nef_perturbation_siu_of_ample_diag arithDeg V d L M A fun ε hε ↦ ?_
  rw [siuIntersectionDiff_eq_arithVol_sub]
  exact hAmpleSiu (L + ε • A) (hPert L hL ε hε) (M + ε • A) (hPert M hM ε hε)

/-- **Yuan's General Nef Arithmetic Siu Theorem (`EReal`-Valued, Zero Continuity on `V`)**. -/
theorem yuan_nef_arithmetic_siu_ereal
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (V : R → EReal) (Nef Ample : Set R) (A : R)
    (hPert : ∀ X ∈ Nef, ∀ ε : ℝ, 0 < ε → X + ε • A ∈ Ample)
    (hAmpleSiu : ∀ X ∈ Ample, ∀ Y ∈ Ample,
      ((arithVol arithDeg (d + 1) X - (d + 1 : ℝ) * arithDeg (X ^ d * Y) : ℝ) : EReal) ≤
        V (X - Y))
    {L M : R} (hL : L ∈ Nef) (hM : M ∈ Nef) :
    ((arithVol arithDeg (d + 1) L - (d + 1 : ℝ) * arithDeg (L ^ d * M) : ℝ) : EReal) ≤
      V (L - M) := by
  rw [← siuIntersectionDiff_eq_arithVol_sub]
  refine FiltrationPigeonhole.ereal_nef_perturbation_siu_of_ample_diag arithDeg V d L M A
    fun ε hε ↦ ?_
  rw [siuIntersectionDiff_eq_arithVol_sub]
  exact hAmpleSiu (L + ε • A) (hPert L hL ε hε) (M + ε • A) (hPert M hM ε hε)

/-- Single-cone Kodaira-interior specialization of `yuan_nef_arithmetic_siu`: if `Nef : Set R` is
closed under `+ ε • A` (`ε > 0`) and Siu's inequality holds on
`{U ∈ Nef | ∃ δ > 0, U - δ • A ∈ Nef}`, then Siu's inequality holds for all `L, M ∈ Nef`. -/
theorem yuan_nef_cone_arithmetic_siu
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (V : R → ℝ) (Nef : Set R) (A : R)
    (hCone : ∀ X ∈ Nef, ∀ ε : ℝ, 0 < ε → X + ε • A ∈ Nef)
    (hBigNef : ∀ U ∈ Nef, ∀ W ∈ Nef,
      (∃ δ : ℝ, 0 < δ ∧ U - δ • A ∈ Nef) →
      (∃ δ : ℝ, 0 < δ ∧ W - δ • A ∈ Nef) →
      arithVol arithDeg (d + 1) U - (d + 1 : ℝ) * arithDeg (U ^ d * W) ≤ V (U - W))
    {L M : R} (hL : L ∈ Nef) (hM : M ∈ Nef) :
    arithVol arithDeg (d + 1) L - (d + 1 : ℝ) * arithDeg (L ^ d * M) ≤ V (L - M) :=
  yuan_nef_arithmetic_siu V Nef {U ∈ Nef | ∃ δ : ℝ, 0 < δ ∧ U - δ • A ∈ Nef} A
    (fun X hX ε hε ↦ ⟨hCone X hX ε hε, ε, hε, by rwa [add_sub_cancel_right]⟩)
    (fun U ⟨hUNef, hUBig⟩ W ⟨hWNef, hWBig⟩ ↦ hBigNef U hUNef W hWNef hUBig hWBig) hL hM

/-- `EReal` single-cone Kodaira-interior specialization of `yuan_nef_arithmetic_siu_ereal`. -/
theorem yuan_nef_cone_arithmetic_siu_ereal
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (V : R → EReal) (Nef : Set R) (A : R)
    (hCone : ∀ X ∈ Nef, ∀ ε : ℝ, 0 < ε → X + ε • A ∈ Nef)
    (hBigNef : ∀ U ∈ Nef, ∀ W ∈ Nef,
      (∃ δ : ℝ, 0 < δ ∧ U - δ • A ∈ Nef) →
      (∃ δ : ℝ, 0 < δ ∧ W - δ • A ∈ Nef) →
      ((arithVol arithDeg (d + 1) U - (d + 1 : ℝ) * arithDeg (U ^ d * W) : ℝ) : EReal) ≤
        V (U - W))
    {L M : R} (hL : L ∈ Nef) (hM : M ∈ Nef) :
    ((arithVol arithDeg (d + 1) L - (d + 1 : ℝ) * arithDeg (L ^ d * M) : ℝ) : EReal) ≤
      V (L - M) :=
  yuan_nef_arithmetic_siu_ereal V Nef {U ∈ Nef | ∃ δ : ℝ, 0 < δ ∧ U - δ • A ∈ Nef} A
    (fun X hX ε hε ↦ ⟨hCone X hX ε hε, ε, hε, by rwa [add_sub_cancel_right]⟩)
    (fun U ⟨hUNef, hUBig⟩ W ⟨hWNef, hWBig⟩ ↦ hBigNef U hUNef W hWNef hUBig hWBig) hL hM

/-- **Yuan's Arithmetic Bigness Criterion (Corollary 2.4, `ℝ` Volume Form)**: if `L, M ∈ Nef`
satisfy `(d + 1) * arithDeg (L ^ d * M) < arithVol arithDeg (d + 1) L`, then `0 < V (L - M)`. -/
theorem yuan_arith_bigness_criterion_real
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (V : R → ℝ) (Nef Ample : Set R) (A : R)
    (hPert : ∀ X ∈ Nef, ∀ ε : ℝ, 0 < ε → X + ε • A ∈ Ample)
    (hAmpleSiu : ∀ X ∈ Ample, ∀ Y ∈ Ample,
      arithVol arithDeg (d + 1) X - (d + 1 : ℝ) * arithDeg (X ^ d * Y) ≤ V (X - Y))
    {L M : R} (hL : L ∈ Nef) (hM : M ∈ Nef)
    (hlt : (d + 1 : ℝ) * arithDeg (L ^ d * M) < arithVol arithDeg (d + 1) L) :
    0 < V (L - M) :=
  (sub_pos.mpr hlt).trans_le (yuan_nef_arithmetic_siu V Nef Ample A hPert hAmpleSiu hL hM)

/-- **Yuan's Arithmetic Bigness Criterion (`EReal` Volume Form)**: if `L, M ∈ Nef` satisfy
`(d + 1) * arithDeg (L ^ d * M) < arithVol arithDeg (d + 1) L`, then `(0 : EReal) < V (L - M)`. -/
theorem yuan_arith_bigness_criterion_ereal
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (V : R → EReal) (Nef Ample : Set R) (A : R)
    (hPert : ∀ X ∈ Nef, ∀ ε : ℝ, 0 < ε → X + ε • A ∈ Ample)
    (hAmpleSiu : ∀ X ∈ Ample, ∀ Y ∈ Ample,
      ((arithVol arithDeg (d + 1) X - (d + 1 : ℝ) * arithDeg (X ^ d * Y) : ℝ) : EReal) ≤
        V (X - Y))
    {L M : R} (hL : L ∈ Nef) (hM : M ∈ Nef)
    (hlt : (d + 1 : ℝ) * arithDeg (L ^ d * M) < arithVol arithDeg (d + 1) L) :
    (0 : EReal) < V (L - M) :=
  (EReal.coe_pos.mpr (sub_pos.mpr hlt)).trans_le
    (yuan_nef_arithmetic_siu_ereal V Nef Ample A hPert hAmpleSiu hL hM)

/-- **Yuan's Small-Section Growth Criterion**: for an assignment `h_sec : R → ℕ → ℝ` of effective
$\widehat{h}^0$ sequences satisfying Siu's inequality on `Ample × Ample`, the strict intersection
inequality `(d + 1) * arithDeg (L ^ d * M) < arithVol arithDeg (d + 1) L` on `Nef × Nef` produces
`IsArithBig d (h_sec (L - M))` and polynomial `α * m^(d + 1)` small-section growth frequently. -/
theorem yuan_arith_bigness_small_sections
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (h_sec : R → ℕ → ℝ) (Nef Ample : Set R) (A : R)
    (hPert : ∀ X ∈ Nef, ∀ ε : ℝ, 0 < ε → X + ε • A ∈ Ample)
    (hAmpleSiu : ∀ X ∈ Ample, ∀ Y ∈ Ample,
      ((arithVol arithDeg (d + 1) X - (d + 1 : ℝ) * arithDeg (X ^ d * Y) : ℝ) : EReal) ≤
        GradedSectionLattice.arithSectionVolEReal d (h_sec (X - Y)))
    {L M : R} (hL : L ∈ Nef) (hM : M ∈ Nef)
    (hlt : (d + 1 : ℝ) * arithDeg (L ^ d * M) < arithVol arithDeg (d + 1) L) :
    GradedSectionLattice.IsArithBig d (h_sec (L - M)) ∧
      ∃ α > 0, ∃ᶠ m : ℕ in Filter.atTop, α * (m : ℝ) ^ (d + 1) ≤ h_sec (L - M) m := by
  have hbig : GradedSectionLattice.IsArithBig d (h_sec (L - M)) := by
    rw [GradedSectionLattice.isArithBig_iff]
    exact yuan_arith_bigness_criterion_ereal
      (fun Z ↦ GradedSectionLattice.arithSectionVolEReal d (h_sec Z))
      Nef Ample A hPert hAmpleSiu hL hM hlt
  exact ⟨hbig, (GradedSectionLattice.isArithBig_iff_exists_pos_frequently_ge d (h_sec (L - M))).mp
    hbig⟩

/-- **Super-Exponential Small-Section Cardinality Production**: when `h_sec Z m = Real.log (N Z m)`
counts integral small sections `N : R → ℕ → ℕ`, `(d + 1) * arithDeg (L^d * M) < arithVol arithDeg
(d + 1) L` implies `Real.exp (α * m^(d + 1)) ≤ N (L - M) m` for infinitely many `m : ℕ`. -/
theorem yuan_arith_bigness_exp_section_count
    {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ} {arithDeg : R →ₗ[ℝ] ℝ}
    (N : R → ℕ → ℕ) (Nef Ample : Set R) (A : R)
    (hPert : ∀ X ∈ Nef, ∀ ε : ℝ, 0 < ε → X + ε • A ∈ Ample)
    (hAmpleSiu : ∀ X ∈ Ample, ∀ Y ∈ Ample,
      ((arithVol arithDeg (d + 1) X - (d + 1 : ℝ) * arithDeg (X ^ d * Y) : ℝ) : EReal) ≤
        GradedSectionLattice.arithSectionVolEReal d (fun m ↦ Real.log (N (X - Y) m : ℝ)))
    {L M : R} (hL : L ∈ Nef) (hM : M ∈ Nef)
    (hlt : (d + 1 : ℝ) * arithDeg (L ^ d * M) < arithVol arithDeg (d + 1) L) :
    ∃ α > 0, ∃ᶠ m : ℕ in Filter.atTop, Real.exp (α * (m : ℝ) ^ (d + 1)) ≤ (N (L - M) m : ℝ) := by
  obtain ⟨_, α, hα_pos, hfreq⟩ := yuan_arith_bigness_small_sections
    (fun Z m ↦ Real.log (N Z m : ℝ)) Nef Ample A hPert hAmpleSiu hL hM hlt
  refine ⟨α, hα_pos, (hfreq.and_eventually (Filter.eventually_gt_atTop 0)).mono ?_⟩
  rintro m ⟨hm_log, hm_pos⟩
  have hpos_lhs : 0 < α * (m : ℝ) ^ (d + 1) :=
    mul_pos hα_pos (pow_pos (Nat.cast_pos.mpr hm_pos) (d + 1))
  have hNm_pos : 0 < N (L - M) m := by
    rcases Nat.eq_zero_or_pos (N (L - M) m) with h0 | hp
    · rw [h0, Nat.cast_zero, Real.log_zero] at hm_log
      linarith
    · exact hp
  have hexp := Real.exp_le_exp.mpr hm_log
  rwa [Real.exp_log (Nat.cast_pos.mpr hNm_pos)] at hexp

end GeneralNefSiuAndBigness

/-! ### Part 4: Unconditional Classical Realizations Across All Dimensions & Sharpness -/

section ConcreteDivisorFiltrations

/-- Subgroup `p^j ℤ ⊆ ℤ` of integers vanishing to order `≥ j` at a positive integer `p`. -/
def primePowerSubgroup (p j : ℕ) : AddSubgroup ℤ :=
  AddSubgroup.zmultiples ((p : ℤ) ^ j)

/-- `@[simp]` membership characterization for `primePowerSubgroup`. -/
@[simp]
theorem mem_primePowerSubgroup (p j : ℕ) (x : ℤ) :
    x ∈ primePowerSubgroup p j ↔ ((p : ℤ) ^ j) ∣ x := by
  rw [primePowerSubgroup, AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simpa [zsmul_eq_mul, mul_comm] using hk.symm⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by simpa [zsmul_eq_mul, mul_comm] using hk.symm⟩⟩

/-- Order-`j` congruence restriction `p^j ℤ →+ ZMod p` sending `y ↦ (y / p^j : ZMod p)`. -/
def primeStepModHom (p : ℕ) (j : ℕ) : primePowerSubgroup p j →+ ZMod p where
  toFun y := ((y.1 / (p : ℤ) ^ j : ℤ) : ZMod p)
  map_zero' := by simp
  map_add' a b := by
    obtain ⟨ka, hka⟩ := (mem_primePowerSubgroup p j a.1).mp a.2
    obtain ⟨kb, hkb⟩ := (mem_primePowerSubgroup p j b.1).mp b.2
    by_cases hp : p = 0
    · subst hp
      rcases j with _ | j
      · simp
      · simp [zero_pow (Nat.succ_ne_zero j)]
    · have hpZ_ne : (p : ℤ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.mpr hp)
      change (((a.1 + b.1) / (p : ℤ) ^ j : ℤ) : ZMod p) =
        ((a.1 / (p : ℤ) ^ j : ℤ) : ZMod p) + ((b.1 / (p : ℤ) ^ j : ℤ) : ZMod p)
      have hab : a.1 + b.1 = (p : ℤ) ^ j * (ka + kb) := by linarith
      rw [hab, hka, hkb, Int.mul_ediv_cancel_left _ hpZ_ne, Int.mul_ediv_cancel_left _ hpZ_ne,
        Int.mul_ediv_cancel_left _ hpZ_ne, Int.cast_add]

/-- `@[simp]` evaluation formula for `primeStepModHom`. -/
@[simp]
theorem primeStepModHom_apply (p j : ℕ) (y : primePowerSubgroup p j) :
    primeStepModHom p j y = ((y.1 / (p : ℤ) ^ j : ℤ) : ZMod p) := rfl

/-- Concrete unconditional producer 1 for `AmpleDivisorFiltration`: the $p$-adic congruence
filtration ($d = 0$) on $\mathbb{Z}$ along $[p] \in \mathrm{Spec}\,\mathbb{Z}$ (`0 < p`). -/
noncomputable def primeCongruenceFiltration (p : ℕ) (hp : 0 < p) (B : ℕ) :
    AmpleDivisorFiltration 0 (fun _ j ↦ primePowerSubgroup p j) (fun _ _ ↦ ZMod p) := by
  classical
  have _ : NeZero p := ⟨hp.ne'⟩
  have hanti : ∀ j, primePowerSubgroup p (j + 1) ≤ primePowerSubgroup p j := by
    intro j x hx
    rw [mem_primePowerSubgroup] at hx ⊢
    obtain ⟨k, hk⟩ := hx
    refine ⟨(p : ℤ) * k, ?_⟩
    rw [hk, pow_succ]
    ring
  refine
    { incl := fun _ j ↦ FiltrationPigeonhole.stepIncl (primePowerSubgroup p) j (hanti j)
      incl_injective := fun _ j ↦
        FiltrationPigeonhole.stepIncl_injective (primePowerSubgroup p) j (hanti j)
      restrict := fun _ j ↦ primeStepModHom p j
      exact := fun _ j _ y hy ↦ by
        refine FiltrationPigeonhole.mem_range_stepIncl_of_map_eq_zero (primePowerSubgroup p) j
          (hanti j) (primeStepModHom p j) (fun z hz ↦ ?_) hy
        obtain ⟨k, hk⟩ := (mem_primePowerSubgroup p j z.1).mp z.2
        have hpZ_ne : (p : ℤ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.mpr hp.ne')
        rw [primeStepModHom_apply, hk, Int.mul_ediv_cancel_left _ hpZ_ne,
          ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
        obtain ⟨q, hq⟩ := hz
        rw [mem_primePowerSubgroup, hk, hq, pow_succ]
        exact ⟨q, by ring⟩
      smallSec := fun _ j ↦
        (Finset.Icc (-(2 ^ j * B : ℤ)) (2 ^ j * B : ℤ)).subtype (· ∈ primePowerSubgroup p j)
      quotSec := fun _ _ ↦ Finset.univ
      smallSec_zero_pos := fun _ ↦
        Finset.card_pos.mpr ⟨⟨0, (primePowerSubgroup p 0).zero_mem⟩, by simp⟩
      quotSec_pos := fun _ _ _ ↦ Finset.card_pos.mpr ⟨0, Finset.mem_univ 0⟩
      maps_to_quot := fun _ _ _ _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)
      fiber_diff_mem := fun _ j _ y₁ hy₁ y₂ hy₂ x hx ↦ by
        rw [Finset.mem_subtype, Finset.mem_Icc] at hy₁ hy₂ ⊢
        have hval : (x : ℤ) = (y₁ : ℤ) - (y₂ : ℤ) := congrArg Subtype.val hx
        rw [hval, pow_succ']
        constructor
        · linarith [hy₁.1, hy₂.2]
        · linarith [hy₁.2, hy₂.1]
      quotLogBound := fun _ ↦ Real.log (p : ℝ)
      log_quotSec_le := fun _ _ _ ↦ by
        rw [Finset.card_univ, ZMod.card p]
      quotGrowthConst := Real.log (p : ℝ)
      quotLogBound_le := fun _ ↦ by simp }

/-- Subgroup of homogeneous degree-`m` polynomials on $\mathbb{P}^1_{\mathbb{Z}}$
(`Fin (m + 1) → ℤ`) vanishing to jet order `j` along `{X_0 = 0}` (`c_i = 0` for `(i : ℕ) < j`). -/
def jetVanishSubgroup (m j : ℕ) : AddSubgroup (Fin (m + 1) → ℤ) where
  carrier := {c | ∀ i : Fin (m + 1), (i : ℕ) < j → c i = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb i hi := by simp [ha i hi, hb i hi]
  neg_mem' {a} ha i hi := by simp [ha i hi]

/-- `@[simp]` membership characterization for `jetVanishSubgroup`. -/
@[simp]
theorem mem_jetVanishSubgroup (m j : ℕ) (c : Fin (m + 1) → ℤ) :
    c ∈ jetVanishSubgroup m j ↔ ∀ i : Fin (m + 1), (i : ℕ) < j → c i = 0 := Iff.rfl

/-- `j`-th jet evaluation homomorphism `jetVanishSubgroup m j →+ ℤ` extracting `c ⟨j, hj⟩` when
`j < m + 1` (and `0` otherwise). -/
def jetCoeffHom (m j : ℕ) : jetVanishSubgroup m j →+ ℤ where
  toFun y := if hj : j < m + 1 then y.1 ⟨j, hj⟩ else 0
  map_zero' := by simp
  map_add' a b := by
    by_cases hj : j < m + 1
    · simp [hj]
    · simp [hj]

/-- `@[simp]` evaluation formula for `jetCoeffHom`. -/
@[simp]
theorem jetCoeffHom_apply (m j : ℕ) (y : jetVanishSubgroup m j) :
    jetCoeffHom m j y = if hj : j < m + 1 then y.1 ⟨j, hj⟩ else 0 := rfl

/-- Concrete unconditional producer 2 for `AmpleDivisorFiltration`: the hyperplane jet-vanishing
filtration ($d = 1$) on $H^0(\mathbb{P}^1_{\mathbb{Z}}, \mathcal{O}(m)) \simeq \mathbb{Z}^{m + 1}$
built from `FiltrationPigeonhole.polyBox`. -/
noncomputable def jetHyperplaneFiltration (B : ℕ) :
    AmpleDivisorFiltration 1 (fun m j ↦ jetVanishSubgroup m j) (fun _ _ ↦ ℤ) := by
  classical
  have hanti : ∀ m j, jetVanishSubgroup m (j + 1) ≤ jetVanishSubgroup m j := by
    intro m j c hc i hi
    exact hc i (Nat.lt_succ_of_lt hi)
  refine
    { incl := fun m j ↦ FiltrationPigeonhole.stepIncl (jetVanishSubgroup m) j (hanti m j)
      incl_injective := fun m j ↦
        FiltrationPigeonhole.stepIncl_injective (jetVanishSubgroup m) j (hanti m j)
      restrict := jetCoeffHom
      exact := fun m j hj y hy ↦ by
        refine FiltrationPigeonhole.mem_range_stepIncl_of_map_eq_zero (jetVanishSubgroup m) j
          (hanti m j) (jetCoeffHom m j) (fun z hz ↦ ?_) hy
        rw [mem_jetVanishSubgroup]
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact z.2 i hlt
        · have hjm : j < m + 1 := Nat.lt_succ_of_lt hj
          simp only [jetCoeffHom_apply, hjm, ↓reduceDIte] at hz
          have hi_eq : i = ⟨j, hjm⟩ := Fin.ext heq
          rwa [hi_eq]
      smallSec := fun m j ↦
        (FiltrationPigeonhole.polyBox m (2 ^ j * B)).subtype (· ∈ jetVanishSubgroup m j)
      quotSec := fun _ j ↦ Finset.Icc (-((2 ^ j * B : ℕ) : ℤ)) ((2 ^ j * B : ℕ) : ℤ)
      smallSec_zero_pos := fun m ↦
        Finset.card_pos.mpr ⟨⟨0, (jetVanishSubgroup m 0).zero_mem⟩, by
          rw [Finset.mem_subtype, FiltrationPigeonhole.mem_polyBox]
          intro _
          simp⟩
      quotSec_pos := fun _ j _ ↦ by
        rw [Int.card_Icc]
        omega
      maps_to_quot := fun m j hj _ hmem ↦ by
        rcases hmem with ⟨y, hy, rfl⟩
        have hjm : j < m + 1 := Nat.lt_succ_of_lt hj
        rw [Finset.mem_coe, Finset.mem_subtype, FiltrationPigeonhole.mem_polyBox] at hy
        rw [Finset.mem_coe, Finset.mem_Icc]
        simp only [jetCoeffHom_apply, hjm, ↓reduceDIte]
        exact hy ⟨j, hjm⟩
      fiber_diff_mem := fun m j _ y₁ hy₁ y₂ hy₂ x hx ↦ by
        rw [Finset.mem_subtype, FiltrationPigeonhole.mem_polyBox] at hy₁ hy₂ ⊢
        intro k
        have hxk : (x : Fin (m + 1) → ℤ) k =
            (y₁ : Fin (m + 1) → ℤ) k - (y₂ : Fin (m + 1) → ℤ) k :=
          congrFun (congrArg Subtype.val hx) k
        have h1 := hy₁ k
        have h2 := hy₂ k
        rw [hxk, pow_succ']
        push_cast at h1 h2 ⊢
        constructor
        · linarith
        · linarith
      quotLogBound := fun m ↦ Real.log ((2 * B + 1 : ℕ) : ℝ) + (m : ℝ) * Real.log 2
      log_quotSec_le := fun m j hj ↦ by
        have hcard : (Finset.Icc (-((2 ^ j * B : ℕ) : ℤ)) ((2 ^ j * B : ℕ) : ℤ)).card =
            2 * (2 ^ j * B) + 1 := by
          rw [Int.card_Icc]
          omega
        rw [hcard]
        have hle_prod : ((2 * (2 ^ j * B) + 1 : ℕ) : ℝ) ≤
            ((2 * B + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m := by
          have hj_pow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m :=
            pow_le_pow_right₀ one_le_two hj.le
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
          push_cast
          nlinarith
        have hpos_lhs : (0 : ℝ) < ((2 * (2 ^ j * B) + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_log hpos_lhs hle_prod
        rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
      quotGrowthConst := Real.log ((2 * B + 1 : ℕ) : ℝ) + Real.log 2
      quotLogBound_le := fun m ↦ by
        rw [pow_one]
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
        have hlogB : 0 ≤ Real.log ((2 * B + 1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * B + 1 by omega))
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith }

end ConcreteDivisorFiltrations

section NumberFieldRealization

open NumberField

/-- In relative dimension `d = 0`, `rescaledH0Seq 0` on `k ↦ nfEffectiveH0 (k • D)` equals
`nfEffectiveH0 (m • D) / m` for every `m : ℕ`. -/
theorem rescaledH0Seq_zero_nfEffectiveH0 {K : Type*} [Field K] [NumberField K]
    (D : ArakelovDivisor K) (m : ℕ) :
    GradedSectionLattice.rescaledH0Seq 0
        (fun k ↦ NumberFieldVolume.nfEffectiveH0 (k • D)) m =
      NumberFieldVolume.nfEffectiveH0 (m • D) / (m : ℝ) := by
  rw [GradedSectionLattice.rescaledH0Seq_eq_div, Nat.factorial_one, Nat.cast_one, pow_one,
    one_div_mul_eq_div]

/-- Unconditional identification of `arithSectionVol 0` with `NumberFieldVolume.nfArithVol` over
every number field `K`. -/
theorem arithSectionVol_nfEffectiveH0_eq {K : Type*} [Field K] [NumberField K]
    (D : ArakelovDivisor K) :
    GradedSectionLattice.arithSectionVol 0
        (fun m ↦ NumberFieldVolume.nfEffectiveH0 (m • D)) =
      NumberFieldVolume.nfArithVol D := by
  apply GradedSectionLattice.arithSectionVol_eq_of_tendsto
  exact (NumberFieldVolume.tendsto_nfEffectiveH0_div_nfArithVol D).congr fun m ↦
    (rescaledH0Seq_zero_nfEffectiveH0 D m).symm

/-- Unconditional `EReal` volume identification over every number field `K`. -/
theorem arithSectionVolEReal_nfEffectiveH0_eq {K : Type*} [Field K] [NumberField K]
    (D : ArakelovDivisor K) :
    GradedSectionLattice.arithSectionVolEReal 0
        (fun m ↦ NumberFieldVolume.nfEffectiveH0 (m • D)) =
      (NumberFieldVolume.nfArithVol D : EReal) := by
  apply GradedSectionLattice.arithSectionVolEReal_eq_of_tendsto
  exact (NumberFieldVolume.tendsto_nfEffectiveH0_div_nfArithVol D).congr fun m ↦
    (rescaledH0Seq_zero_nfEffectiveH0 D m).symm

/-- **Unconditional $d = 0$ Arithmetic Hilbert–Samuel Characterization** over any number field `K`:
`arithSectionVol 0` equals `D.degree` if and only if `D` is nef. -/
theorem arithSectionVol_nfEffectiveH0_eq_degree_iff_isNef {K : Type*} [Field K] [NumberField K]
    (D : ArakelovDivisor K) :
    GradedSectionLattice.arithSectionVol 0
        (fun m ↦ NumberFieldVolume.nfEffectiveH0 (m • D)) = D.degree ↔
      NumberFieldVolume.IsNefArakelovDivisor D := by
  rw [arithSectionVol_nfEffectiveH0_eq, NumberFieldVolume.nfArithVol_eq_degree_iff_isNef]

/-- **Unconditional $d = 0$ Bigness Characterization** over any number field `K`: `D` is
arithmetically big (`IsArithBig 0`) if and only if `0 < D.degree`. -/
theorem isArithBig_nfEffectiveH0_iff_degree_pos {K : Type*} [Field K] [NumberField K]
    (D : ArakelovDivisor K) :
    GradedSectionLattice.IsArithBig 0
        (fun m ↦ NumberFieldVolume.nfEffectiveH0 (m • D)) ↔ 0 < D.degree := by
  rw [GradedSectionLattice.isArithBig_iff, arithSectionVolEReal_nfEffectiveH0_eq,
    ← EReal.coe_zero, EReal.coe_lt_coe_iff, NumberFieldVolume.nfArithVol_pos_iff]

/-- Concrete Arakelov witness on $\overline{\mathrm{Spec}\,\mathbb{Z}}$ (`K = ℚ`): the unit
archimedean divisor `(0, 1)` satisfies `GradedSectionLattice.IsArithBig 0`. -/
theorem isArithBig_nfRat_ofInfinite_one :
    GradedSectionLattice.IsArithBig 0
      (fun m ↦ NumberFieldVolume.nfEffectiveH0
        (m • ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ (1 : ℝ))) := by
  rw [isArithBig_nfEffectiveH0_iff_degree_pos, NumberFieldVolume.degree_ofInfinite_rat]
  exact zero_lt_one

/-- **Unconditional $d = 0$ Yuan Arithmetic Siu Inequality** over every number field `K` (both on
`ArakelovDivisor K` via `arithSectionVol 0` and on `ArakelovClassGroup K`). -/
theorem yuan_siu_numberField {K : Type*} [Field K] [NumberField K]
    (L M : ArakelovDivisor K) (x y : ArakelovClassGroup K) :
    L.degree - M.degree ≤
        GradedSectionLattice.arithSectionVol 0
          (fun m ↦ NumberFieldVolume.nfEffectiveH0 (m • (L - M))) ∧
      x.degree - y.degree ≤ NumberFieldVolume.nfClassArithVol (x - y) := by
  rw [arithSectionVol_nfEffectiveH0_eq]
  exact ⟨NumberFieldVolume.arithmetic_siu_inequality L M,
    NumberFieldVolume.class_arithmetic_siu_inequality x y⟩

/-- **Unconditional $d = 0$ Yuan Bigness and Exponential Small-Section Production** over every
number field `K`: whenever `M.degree < L.degree`, `L - M` is `IsArithBig 0` and its small global
sections grow exponentially at rate at least `L.degree - M.degree > 0`. -/
theorem yuan_bigness_numberField {K : Type*} [Field K] [NumberField K]
    {L M : ArakelovDivisor K} (h : M.degree < L.degree) :
    GradedSectionLattice.IsArithBig 0
        (fun m ↦ NumberFieldVolume.nfEffectiveH0 (m • (L - M))) ∧
      ∃ c > 0, ∃ α ≥ L.degree - M.degree, 0 < α ∧ ∀ᶠ m : ℕ in Filter.atTop,
        c * Real.exp ((m : ℝ) * α) ≤
          (NumberFieldVolume.nfSmallSectionCount (m • (L - M)) : ℝ) := by
  refine ⟨?_, NumberFieldVolume.exists_exp_globalSections_sub_of_degree_lt h⟩
  rw [isArithBig_nfEffectiveH0_iff_degree_pos, map_sub]
  exact sub_pos.mpr h

end NumberFieldRealization

section ProjectiveRealization

/-- Bridge identifying `rescaledH0Seq d` of homogeneous small sections on
$\mathbb{P}^d_{\mathbb{Z}}$ with `ProjectiveToricVolume.projSectionVolSeq d a c`. -/
@[simp]
theorem rescaledH0Seq_projSmallSections_eq (d : ℕ) (a : ℤ) (c : ℝ) (m : ℕ) :
    GradedSectionLattice.rescaledH0Seq d
        (fun k ↦ Real.log (Nat.card (ProjectiveToricVolume.projSmallSections d a c k) : ℝ)) m =
      ProjectiveToricVolume.projSectionVolSeq d a c m := by
  rw [GradedSectionLattice.rescaledH0Seq_eq_div, ProjectiveToricVolume.projSectionVolSeq_apply]

/-- Unconditional identification of `arithSectionVol d` on $\mathbb{P}^d_{\mathbb{Z}}$ (`1 ≤ d`)
with `ProjectiveToricVolume.projArithSectionVol d a c`. -/
theorem arithSectionVol_projective_eq {d : ℕ} (hd : 1 ≤ d) (a : ℤ) (c : ℝ) :
    GradedSectionLattice.arithSectionVol d
        (fun m ↦ Real.log (Nat.card (ProjectiveToricVolume.projSmallSections d a c m) : ℝ)) =
      ProjectiveToricVolume.projArithSectionVol d a c := by
  apply GradedSectionLattice.arithSectionVol_eq_of_tendsto
  exact (ProjectiveToricVolume.tendsto_projSectionVolSeq hd a c).congr fun m ↦
    (rescaledH0Seq_projSmallSections_eq d a c m).symm

/-- Unconditional `EReal` identification of `arithSectionVolEReal d` on $\mathbb{P}^d_{\mathbb{Z}}$
(`1 ≤ d`). -/
theorem arithSectionVolEReal_projective_eq {d : ℕ} (hd : 1 ≤ d) (a : ℤ) (c : ℝ) :
    GradedSectionLattice.arithSectionVolEReal d
        (fun m ↦ Real.log (Nat.card (ProjectiveToricVolume.projSmallSections d a c m) : ℝ)) =
      (ProjectiveToricVolume.projArithSectionVol d a c : EReal) := by
  apply GradedSectionLattice.arithSectionVolEReal_eq_of_tendsto
  exact (ProjectiveToricVolume.tendsto_projSectionVolSeq hd a c).congr fun m ↦
    (rescaledH0Seq_projSmallSections_eq d a c m).symm

/-- **Unconditional Arithmetic Hilbert–Samuel Synthesis on $\mathbb{P}^d_{\mathbb{Z}}$** (`1 ≤ d`):
for every nef twisted bundle `IsProjNef a c`, `arithSectionVol d` equals the top arithmetic Chow
self-intersection `arithVol (projectiveArithDeg (d + 1) 0) (d + 1) (projTwistedBundle d a c)`. -/
theorem arithHilbertSamuel_projective_synthesis {d : ℕ} (hd : 1 ≤ d) {a : ℤ} {c : ℝ}
    (hnef : ProjectiveToricVolume.IsProjNef a c) :
    GradedSectionLattice.arithSectionVol d
        (fun m ↦ Real.log (Nat.card (ProjectiveToricVolume.projSmallSections d a c m) : ℝ)) =
      arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
        (ProjectiveToricVolume.projTwistedBundle d (a : ℝ) c) := by
  rw [arithSectionVol_projective_eq hd, ProjectiveToricVolume.arithHilbertSamuel_projective hd hnef]

/-- **Exact Bigness Characterization on $\mathbb{P}^d_{\mathbb{Z}}$** (`1 ≤ d`): `(a, c)` is
arithmetically big (`IsArithBig d`) if and only if `0 < a ∧ 0 < c`. -/
theorem isArithBig_projective_iff {d : ℕ} (hd : 1 ≤ d) (a : ℤ) (c : ℝ) :
    GradedSectionLattice.IsArithBig d
        (fun m ↦ Real.log (Nat.card (ProjectiveToricVolume.projSmallSections d a c m) : ℝ)) ↔
      0 < a ∧ 0 < c := by
  rw [GradedSectionLattice.isArithBig_iff, arithSectionVolEReal_projective_eq hd,
    ← EReal.coe_zero, EReal.coe_lt_coe_iff, ProjectiveToricVolume.projArithSectionVol_eq hd]
  split_ifs with h
  · refine ⟨fun _ ↦ h, fun _ ↦ ?_⟩
    have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast h.1
    exact mul_pos (mul_pos (by positivity) (pow_pos ha d)) h.2
  · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun h' ↦ absurd h' h⟩

/-- Concrete projective witness: the twisted hyperplane bundle `(1, 1)` on
$\mathbb{P}^d_{\mathbb{Z}}$ is arithmetically big in every projective dimension `1 ≤ d`. -/
theorem isArithBig_projective_hyperplane {d : ℕ} (hd : 1 ≤ d) :
    GradedSectionLattice.IsArithBig d
      (fun m ↦ Real.log (Nat.card (ProjectiveToricVolume.projSmallSections d 1 1 m) : ℝ)) :=
  (isArithBig_projective_iff hd 1 1).mpr ⟨by omega, zero_lt_one⟩

/-- **Unconditional Yuan's Arithmetic Siu Synthesis on $\mathbb{P}^d_{\mathbb{Z}}$** (`1 ≤ d`). -/
theorem yuan_siu_projective_synthesis {d : ℕ} (hd : 1 ≤ d) {a₁ a₂ : ℤ} {c₁ c₂ : ℝ}
    (h₁ : ProjectiveToricVolume.IsProjNef a₁ c₁)
    (h₂ : ProjectiveToricVolume.IsProjNef a₂ c₂) :
    FiltrationPigeonhole.siuIntersectionDiff (projectiveArithDeg (d + 1) 0) d
        (ProjectiveToricVolume.projTwistedBundle d (a₁ : ℝ) c₁)
        (ProjectiveToricVolume.projTwistedBundle d (a₂ : ℝ) c₂) ≤
      GradedSectionLattice.arithSectionVol d
        (fun m ↦
          Real.log (Nat.card (ProjectiveToricVolume.projSmallSections d (a₁ - a₂) (c₁ - c₂) m) :
            ℝ)) := by
  rw [siuIntersectionDiff_eq_arithVol_sub, arithSectionVol_projective_eq hd]
  exact ProjectiveToricVolume.arithSiu_projective hd h₁ h₂

/-- **Yuan's Bigness Criterion Corollary on $\mathbb{P}^d_{\mathbb{Z}}$** (`1 ≤ d`): for nef pairs
`(a₁, c₁)` and `(a₂, c₂)`, strict Siu inequality `(d + 1) * (a₁^d * c₂ + d * a₁^(d - 1) * a₂ * c₁)
< (d + 1) * a₁^d * c₁` forces `0 < projArithSectionVol d (a₁ - a₂) (c₁ - c₂)` and `IsArithBig d`
for `(a₁ - a₂, c₁ - c₂)`. -/
theorem yuan_bigness_projective_corollary {d : ℕ} (hd : 1 ≤ d) {a₁ a₂ : ℤ} {c₁ c₂ : ℝ}
    (h₁ : ProjectiveToricVolume.IsProjNef a₁ c₁)
    (h₂ : ProjectiveToricVolume.IsProjNef a₂ c₂)
    (hlt : (d + 1 : ℝ) * ((a₁ : ℝ) ^ d * c₂ + (d : ℝ) * (a₁ : ℝ) ^ (d - 1) * (a₂ : ℝ) * c₁) <
      (d + 1 : ℝ) * (a₁ : ℝ) ^ d * c₁) :
    0 < ProjectiveToricVolume.projArithSectionVol d (a₁ - a₂) (c₁ - c₂) ∧
      GradedSectionLattice.IsArithBig d
        (fun m ↦
          Real.log (Nat.card (ProjectiveToricVolume.projSmallSections d (a₁ - a₂) (c₁ - c₂) m) :
            ℝ)) := by
  have hsiu := ProjectiveToricVolume.arithSiu_projective hd h₁ h₂
  rw [ProjectiveToricVolume.arithVol_projTwistedBundle,
    ProjectiveToricVolume.arithDeg_pow_mul_projTwistedBundle hd] at hsiu
  have hpos : 0 < ProjectiveToricVolume.projArithSectionVol d (a₁ - a₂) (c₁ - c₂) := by
    linarith
  refine ⟨hpos, ?_⟩
  rw [GradedSectionLattice.isArithBig_iff, arithSectionVolEReal_projective_eq hd]
  exact EReal.coe_pos.mpr hpos

end ProjectiveRealization

section SharpnessDisproofs

/-- **Sharpness Theorem 1 (Necessity of Nefness in $d = 0$)**: there exist non-nef Arakelov
divisors over `ℚ` violating both the arithmetic Hilbert–Samuel identity (`arithSectionVol 0 ≠
degree`) and the nef-volume form of Yuan's Siu inequality. -/
theorem sharp_nefness_dim_zero :
    (∃ D : NumberField.ArakelovDivisor ℚ,
      ¬ NumberFieldVolume.IsNefArakelovDivisor D ∧
        GradedSectionLattice.arithSectionVol 0
          (fun m ↦ NumberFieldVolume.nfEffectiveH0 (m • D)) = 0 ∧
        GradedSectionLattice.arithSectionVol 0
          (fun m ↦ NumberFieldVolume.nfEffectiveH0 (m • D)) ≠ D.degree) ∧
    (∃ L M : NumberField.ArakelovDivisor ℚ,
      ¬ NumberFieldVolume.IsNefArakelovDivisor L ∧
        GradedSectionLattice.arithSectionVol 0
          (fun m ↦ NumberFieldVolume.nfEffectiveH0 (m • (L - M))) <
          GradedSectionLattice.arithSectionVol 0
            (fun m ↦ NumberFieldVolume.nfEffectiveH0 (m • L)) - M.degree) := by
  obtain ⟨D, hD_not, _, hD_vol, hD_ne⟩ :=
    NumberFieldVolume.exists_not_isNef_nfArithVol_ne_degree_rat
  obtain ⟨L, M, hL_not, hLM_lt⟩ :=
    NumberFieldVolume.exists_not_isNef_siu_strict_failure_rat
  refine ⟨⟨D, hD_not, ?_, ?_⟩, ⟨L, M, hL_not, ?_⟩⟩
  · rwa [arithSectionVol_nfEffectiveH0_eq]
  · rwa [arithSectionVol_nfEffectiveH0_eq]
  · rwa [arithSectionVol_nfEffectiveH0_eq, arithSectionVol_nfEffectiveH0_eq]

/-- **Sharpness Theorem 2 (Necessity of Archimedean Nefness on $\mathbb{P}^1_{\mathbb{Z}}$)**:
dropping archimedean nefness breaks both the arithmetic Hilbert–Samuel formula (`0 ≠ -2` at
`(1, -1)`) and Yuan's arithmetic Siu inequality (`0 < 2` for nef `L = (1, 0)` and non-nef
`M = (2, -1)`). -/
theorem sharp_archimedean_nefness_projective :
    (¬ ProjectiveToricVolume.IsProjNef 1 (-1) ∧
      GradedSectionLattice.arithSectionVol 1
        (fun m ↦ Real.log (Nat.card (ProjectiveToricVolume.projSmallSections 1 1 (-1) m) : ℝ)) ≠
        arithVol (projectiveArithDeg 2 0) 2
          (ProjectiveToricVolume.projTwistedBundle 1 1 (-1))) ∧
    (ProjectiveToricVolume.IsProjNef 1 0 ∧
      ¬ ProjectiveToricVolume.IsProjNef 2 (-1) ∧
      GradedSectionLattice.arithSectionVol 1
        (fun m ↦
          Real.log (Nat.card (ProjectiveToricVolume.projSmallSections 1 (1 - 2) (0 - (-1)) m) :
            ℝ)) <
        FiltrationPigeonhole.siuIntersectionDiff (projectiveArithDeg 2 0) 1
          (ProjectiveToricVolume.projTwistedBundle 1 1 0)
          (ProjectiveToricVolume.projTwistedBundle 1 2 (-1))) := by
  have hhs := ProjectiveToricVolume.arithHilbertSamuel_counterexample_non_nef
  have hsiu := ProjectiveToricVolume.arithSiu_counterexample_non_nef
  refine ⟨⟨hhs.1, ?_⟩, ⟨hsiu.1, hsiu.2.1, ?_⟩⟩
  · rw [arithSectionVol_projective_eq le_rfl]
    exact hhs.2.2.2
  · rw [arithSectionVol_projective_eq le_rfl, siuIntersectionDiff_eq_arithVol_sub]
    simpa using hsiu.2.2.2.2

/-- **Sharpness Theorem 3 (Exactness of the Constant `d + 1` in Yuan's Arithmetic Siu Inequality)**:
for EVERY projective dimension `1 ≤ d` and EVERY real constant `c < (d + 1 : ℝ)`, the nef pair
`L = (1, 1)` (`IsProjNef 1 1`) and `M = (0, 1)` (`IsProjNef 0 1`) on $\mathbb{P}^d_{\mathbb{Z}}$
satisfies `projArithSectionVol d (1 - 0) (1 - 1) = 0`, `arithVol L = d + 1`, and
`projectiveArithDeg (L^d * M) = 1`, hence strictly violates the candidate inequality with constant
`c`. -/
theorem sharp_yuan_siu_constant_projective {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : c < (d + 1 : ℝ)) :
    ProjectiveToricVolume.IsProjNef 1 1 ∧
      ProjectiveToricVolume.IsProjNef 0 1 ∧
      ProjectiveToricVolume.projArithSectionVol d (1 - 0) (1 - 1) = 0 ∧
      arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
        (ProjectiveToricVolume.projTwistedBundle d 1 1) = (d + 1 : ℝ) ∧
      projectiveArithDeg (d + 1) 0
        (ProjectiveToricVolume.projTwistedBundle d 1 1 ^ d *
          ProjectiveToricVolume.projTwistedBundle d 0 1) = 1 ∧
      ProjectiveToricVolume.projArithSectionVol d (1 - 0) (1 - 1) <
        arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
          (ProjectiveToricVolume.projTwistedBundle d 1 1) -
        c * projectiveArithDeg (d + 1) 0
          (ProjectiveToricVolume.projTwistedBundle d 1 1 ^ d *
            ProjectiveToricVolume.projTwistedBundle d 0 1) := by
  have hnef_01 : ProjectiveToricVolume.IsProjNef 0 1 := by
    rw [ProjectiveToricVolume.isProjNef_def]
    exact ⟨le_rfl, zero_le_one⟩
  have hvol_diff : ProjectiveToricVolume.projArithSectionVol d (1 - 0) (1 - 1) = 0 := by
    rw [ProjectiveToricVolume.projArithSectionVol_eq hd]
    norm_num
  have hvol_L :
      arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
        (ProjectiveToricVolume.projTwistedBundle d 1 1) = (d + 1 : ℝ) := by
    rw [ProjectiveToricVolume.arithVol_projTwistedBundle]
    simp
  have hdeg_LM :
      projectiveArithDeg (d + 1) 0
        (ProjectiveToricVolume.projTwistedBundle d 1 1 ^ d *
          ProjectiveToricVolume.projTwistedBundle d 0 1) = 1 := by
    rw [ProjectiveToricVolume.arithDeg_pow_mul_projTwistedBundle hd]
    simp
  refine ⟨ProjectiveToricVolume.isProjNef_one_one, hnef_01, hvol_diff, hvol_L, hdeg_LM, ?_⟩
  rw [hvol_diff, hvol_L, hdeg_LM]
  linarith

end SharpnessDisproofs

end AlgebraicGeometry.Arakelov.ArithmeticSiuBigness
