module

public import PaperLib.AlgebraicGeometry.Curves.BrillNoether
public import PaperLib.AlgebraicGeometry.Curves.Clifford
public import PaperLib.RingTheory.GradedResolution.PropertyNp
public import TauCeti.AlgebraicGeometry.Curves.Category

import Mathlib.Tactic.IntervalCases

/-!
# Curve Clifford Index and Syzygy Conjectures (Green's and Farkas's Conjectures)

This module develops the curve-level Clifford index on
`TauCeti.AlgebraicGeometry.RegularProperCurveCat` and formalizes Green's canonical syzygy
conjecture and Farkas's special and nonspecial syzygy conjectures as (under standard Lean axioms)
`Prop` predicates on
canonical Layer 1–3 carriers following the `Mathlib` `RiemannHypothesis` pattern:

1. **Curve Clifford index**: `cliffordIndexSet`, `cliffordIndex`, `genericCliffordIndex`, odd/even
   formulas, and the rational witness `(hyperellipticSepticRegularCurve ℚ).cliffordIndex ℚ = 0`.
2. **Green's Conjecture**: `IsCanonicalStrandSupported`, `SatisfiesGreensPropertyNp`,
   `SatisfiesGreensVanishing`, `SatisfiesGreenLazarsfeldBound`, their exact equivalences, the
   Noether ($p = 0$), Petri–Babbage ($p = 1$), and Voisin–Schreyer ($p = 2$) specializations, the
   Generic Green $\Rightarrow$ MRC deduction under Gorenstein symmetry (all $g \ge 3$), and
   positive (`canonicalGenus15ExpectedSeries`, `canonicalGenus7ExpectedSeries`,
   `canonicalGenus9ExpectedSeries`) plus Schreyer finite-characteristic counterexample
   (`schreyerCharTwoGenus7Series`, `schreyerCharThreeGenus9Series`) witnesses.
3. **Farkas's Special and Nonspecial Syzygy Conjectures**: special parameters (`farkasSpecialDim`,
   `farkasSpecialGenus`, `farkasSpecialDegree`, $\rho = 0$, Riemann–Roch $d - g + s = r$), odd/even
   nonspecial parameters (`farkasOdd*`, `farkasEven*`), `SatisfiesFarkasSpecialSyzygy` and
   `SatisfiesFarkasNonspecialSyzygy`, purity $\iff$ property $N_p$ on two-strand curve Betti
   series with vanishing middle Hilbert numerator, and positive/perturbed witnesses
   (`farkasGenus7Deg14Series`, `farkasGenus8Deg14Series`, `farkasGenus8Deg14PerturbedSeries`).

## Main declarations

* `TauCeti.AlgebraicGeometry.RegularProperCurveCat.cliffordIndexSet`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.cliffordIndex`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.cliffordIndex_le_of_isCliffordContributing`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.exists_isCliffordContributing_of_nonempty`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.le_cliffordIndex_iff`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.hyperellipticSepticRegularCurve`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.cliffordIndex_hyperellipticSepticCurve_rat`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.genericCliffordIndex`
* `AlgebraicGeometry.IsCanonicalStrandSupported`, `AlgebraicGeometry.SatisfiesGreensPropertyNp`,
  `AlgebraicGeometry.SatisfiesGreensVanishing`, `AlgebraicGeometry.SatisfiesGreenLazarsfeldBound`,
  `AlgebraicGeometry.satisfiesGreensVanishing_iff_propertyNp_and_bound`,
  `AlgebraicGeometry.satisfiesGreensPropertyNp_iff_satisfiesGreensVanishing`,
  `AlgebraicGeometry.satisfiesMRC_of_satisfiesGreensPropertyNp_of_isGorensteinSymmetric`
* `AlgebraicGeometry.canonicalGenus7ExpectedSeries`,
  `AlgebraicGeometry.schreyerCharTwoGenus7Series`,
  `AlgebraicGeometry.canonicalGenus9ExpectedSeries`,
  `AlgebraicGeometry.schreyerCharThreeGenus9Series`
* `AlgebraicGeometry.farkasSpecialDim`, `AlgebraicGeometry.farkasSpecialGenus`,
  `AlgebraicGeometry.farkasSpecialDegree`, `AlgebraicGeometry.SatisfiesFarkasSpecialSyzygy`,
  `AlgebraicGeometry.farkasOddGenus`, `AlgebraicGeometry.farkasOddDegree`,
  `AlgebraicGeometry.farkasOddDim`, `AlgebraicGeometry.farkasEvenGenus`,
  `AlgebraicGeometry.farkasEvenDegree`, `AlgebraicGeometry.farkasEvenDim`,
  `AlgebraicGeometry.SatisfiesFarkasNonspecialSyzygy`,
  `AlgebraicGeometry.isPureSeries_iff_hasPropertyNp_of_two_strand`,
  `AlgebraicGeometry.farkasGenus8Deg14Series`, `AlgebraicGeometry.farkasGenus8Deg14PerturbedSeries`
-/

@[expose] public section

open TauCeti.Bigraded AddMonoidAlgebra
open scoped LaurentPolynomial

/-! ### 1. Curve Clifford index on `RegularProperCurveCat` and generic Clifford index -/

namespace TauCeti.AlgebraicGeometry.RegularProperCurveCat

section CurveCliffordIndex

universe u

/-- The set of natural-number Clifford indices $\mathrm{cliff}_k(L) \in \mathbb{N}$ attained by
Clifford-contributing invertible sheaves $L$ ($h^0_k(X, L) \ge 2$ and $h^1_k(X, L) \ge 2$) on
`X : RegularProperCurveCat k`. -/
def cliffordIndexSet (k : Type u) [Field k] (X : RegularProperCurveCat k) : Set ℕ :=
  { c : ℕ | ∃ L : InvertibleSheaf X.toScheme,
    L.IsCliffordContributing k ∧ L.cliffordIndex k = (c : ℤ) }

/-- Definitional equation for `cliffordIndexSet`. -/
theorem cliffordIndexSet_def (k : Type u) [Field k] (X : RegularProperCurveCat k) :
    X.cliffordIndexSet k = { c : ℕ | ∃ L : InvertibleSheaf X.toScheme,
      L.IsCliffordContributing k ∧ L.cliffordIndex k = (c : ℤ) } := rfl

/-- Membership characterization for `cliffordIndexSet`: `c ∈ X.cliffordIndexSet k` iff some
Clifford-contributing invertible sheaf on `X` has Clifford index `c`. -/
@[grind =]
theorem mem_cliffordIndexSet_iff {k : Type u} [Field k] {X : RegularProperCurveCat k} {c : ℕ} :
    c ∈ X.cliffordIndexSet k ↔
      ∃ L : InvertibleSheaf X.toScheme,
        L.IsCliffordContributing k ∧ L.cliffordIndex k = (c : ℤ) := Iff.rfl

/-- The **Clifford index** $\mathrm{cliff}_k(X) := \inf \mathrm{cliffordIndexSet}_k(X)$ of a
regular proper curve `X : RegularProperCurveCat k`. When `(X.cliffordIndexSet k).Nonempty`, this is
the minimum Clifford index among all Clifford-contributing invertible sheaves on `X` (defaulting to
`0` via `Nat.sInf` only when no Clifford-contributing sheaf exists, e.g. $g \le 2$). -/
noncomputable def cliffordIndex (k : Type u) [Field k] (X : RegularProperCurveCat k) : ℕ :=
  sInf (X.cliffordIndexSet k)

/-- Definitional equation for `cliffordIndex`. -/
theorem cliffordIndex_def (k : Type u) [Field k] (X : RegularProperCurveCat k) :
    X.cliffordIndex k = sInf (X.cliffordIndexSet k) := rfl

/-- Every Clifford-contributing invertible sheaf `L` on `X` bounds `X.cliffordIndex k` above by
`L.cliffordIndex k` when `k` is integrally closed in `k(X)`. -/
theorem cliffordIndex_le_of_isCliffordContributing {k : Type u} [Field k]
    {X : RegularProperCurveCat k} (hk : IsIntegrallyClosedIn k X.toScheme.functionField)
    {L : InvertibleSheaf X.toScheme} (hL : L.IsCliffordContributing k) :
    (X.cliffordIndex k : ℤ) ≤ L.cliffordIndex k := by
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (hL.cliffordIndex_nonneg hk)
  have hle : X.cliffordIndex k ≤ c := Nat.sInf_le ⟨L, hL, hc⟩
  omega

/-- When `X.cliffordIndexSet k` is nonempty, `X.cliffordIndex k` is attained by a
Clifford-contributing invertible sheaf `L`. -/
theorem exists_isCliffordContributing_of_nonempty {k : Type u} [Field k]
    {X : RegularProperCurveCat k} (hne : (X.cliffordIndexSet k).Nonempty) :
    ∃ L : InvertibleSheaf X.toScheme,
      L.IsCliffordContributing k ∧ L.cliffordIndex k = (X.cliffordIndex k : ℤ) :=
  Nat.sInf_mem hne

/-- Lower-bound characterization of `X.cliffordIndex k` when `k` is integrally closed in `k(X)`
and `X.cliffordIndexSet k` is nonempty. -/
theorem le_cliffordIndex_iff {k : Type u} [Field k] {X : RegularProperCurveCat k}
    (hk : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hne : (X.cliffordIndexSet k).Nonempty) (c : ℕ) :
    c ≤ X.cliffordIndex k ↔
      ∀ L : InvertibleSheaf X.toScheme,
        L.IsCliffordContributing k → (c : ℤ) ≤ L.cliffordIndex k := by
  refine ⟨fun hc L hL ↦
      (Int.ofNat_le.mpr hc).trans (cliffordIndex_le_of_isCliffordContributing hk hL),
    fun h ↦ ?_⟩
  obtain ⟨L, hL, hLcliff⟩ := exists_isCliffordContributing_of_nonempty hne
  have hle := h L hL
  omega

/-- The genus-`3` hyperelliptic curve $y^2 = x^7 - 1$ over a field `k` packaged in
`RegularProperCurveCat k`. -/
noncomputable def hyperellipticSepticRegularCurve (k : Type u) [Field k] :
    RegularProperCurveCat k where
  toScheme := hyperellipticSepticCurve k
  over := inferInstance
  isCurveOver := twoChartModel.isCurveOver (hF := isFunctionField_hyperellipticSeptic k)
    (hx := hyperellipticSepticCoordX_ne_zero k) (transcendental_hyperellipticSepticCoordX k)
  isDiscreteValuationRing_stalk := inferInstance

/-- The underlying scheme of `hyperellipticSepticRegularCurve k` is `hyperellipticSepticCurve k`. -/
@[simp, grind =]
theorem hyperellipticSepticRegularCurve_toScheme (k : Type u) [Field k] :
    (hyperellipticSepticRegularCurve k).toScheme = hyperellipticSepticCurve k := rfl

/-- Away from characteristics `2` and `7`, the hyperelliptic septic curve $y^2 = x^7 - 1$ over `k`
has Clifford index `0`, witnessed by `hyperellipticSepticPencilSheaf k`. -/
theorem cliffordIndex_hyperellipticSepticRegularCurve {k : Type u} [Field k]
    (h2 : (2 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    (hyperellipticSepticRegularCurve k).cliffordIndex k = 0 := by
  obtain ⟨_, _, _, _, hcliff, hcontrib⟩ :=
    isCliffordContributing_hyperellipticSepticPencilSheaf k h2 h7
  have hmem : (0 : ℕ) ∈ (hyperellipticSepticRegularCurve k).cliffordIndexSet k :=
    ⟨hyperellipticSepticPencilSheaf k, hcontrib, by exact_mod_cast hcliff⟩
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le hmem)

/-- On the genus-`3` hyperelliptic septic curve $y^2 = x^7 - 1$ over $\mathbb{Q}$, the Clifford
index equals `0`. -/
theorem cliffordIndex_hyperellipticSepticCurve_rat :
    (hyperellipticSepticRegularCurve ℚ).cliffordIndex ℚ = 0 :=
  cliffordIndex_hyperellipticSepticRegularCurve (by norm_num) (by norm_num)

/-- The **generic Clifford index** $\lfloor (g - 1) / 2 \rfloor \in \mathbb{N}$ of a general smooth
projective curve of genus `g`. -/
def genericCliffordIndex (g : ℕ) : ℕ := (g - 1) / 2

/-- Definitional equation for `genericCliffordIndex`. -/
theorem genericCliffordIndex_def (g : ℕ) : genericCliffordIndex g = (g - 1) / 2 := rfl

/-- For odd genus $g = 2k + 1$, `genericCliffordIndex (2 * k + 1) = k`. -/
@[simp, grind =]
theorem genericCliffordIndex_odd (k : ℕ) : genericCliffordIndex (2 * k + 1) = k := by
  rw [genericCliffordIndex_def]; omega

/-- For even genus $g = 2k + 2$, `genericCliffordIndex (2 * k + 2) = k`. -/
@[simp, grind =]
theorem genericCliffordIndex_even (k : ℕ) : genericCliffordIndex (2 * k + 2) = k := by
  rw [genericCliffordIndex_def]; omega

/-- For $g \ge 3$, `genericCliffordIndex g ≤ g - 2`. -/
theorem genericCliffordIndex_le_sub_two {g : ℕ} (hg : 3 ≤ g) :
    genericCliffordIndex g ≤ g - 2 := by
  rw [genericCliffordIndex_def]; omega

end CurveCliffordIndex

end TauCeti.AlgebraicGeometry.RegularProperCurveCat

/-! ### 2. Green's Conjecture predicates, equivalences, and Schreyer witnesses -/

namespace AlgebraicGeometry

section GreensConjecture

/-- A bigraded Betti series `P : TauCeti.Bigraded.Series` is **canonical-strand supported** for
genus `g : ℕ` (`g ≥ 3`) when it has the exact two-strand shape of a canonical curve in
$\mathbb{P}^{g - 1}$: `(0, 0) ↦ 1`, strands $j = i + 1, i + 2$ for $1 \le i < g - 2$, Gorenstein
socle `(g - 2, g + 1) ↦ 1`, and zero outside homological degrees $[0, g - 2]$. -/
def IsCanonicalStrandSupported (g : ℕ) (P : Series) : Prop :=
  P.coeff (0, 0) = 1 ∧ (∀ j : ℤ, j ≠ 0 → P.coeff (0, j) = 0) ∧
    (∀ i : ℕ, 1 ≤ i → i < g - 2 → ∀ j : ℤ, P.coeff ((i : ℤ), j) ≠ 0 →
      j = (i : ℤ) + 1 ∨ j = (i : ℤ) + 2) ∧
    P.coeff (((g - 2 : ℕ) : ℤ), (g : ℤ) + 1) = 1 ∧
    (∀ j : ℤ, j ≠ (g : ℤ) + 1 → P.coeff (((g - 2 : ℕ) : ℤ), j) = 0) ∧
    (∀ m j : ℤ, m < 0 ∨ ((g - 2 : ℕ) : ℤ) < m → P.coeff (m, j) = 0)

/-- Definitional equation for `IsCanonicalStrandSupported`. -/
theorem isCanonicalStrandSupported_def (g : ℕ) (P : Series) :
    IsCanonicalStrandSupported g P =
      (P.coeff (0, 0) = 1 ∧ (∀ j : ℤ, j ≠ 0 → P.coeff (0, j) = 0) ∧
        (∀ i : ℕ, 1 ≤ i → i < g - 2 → ∀ j : ℤ, P.coeff ((i : ℤ), j) ≠ 0 →
          j = (i : ℤ) + 1 ∨ j = (i : ℤ) + 2) ∧
        P.coeff (((g - 2 : ℕ) : ℤ), (g : ℤ) + 1) = 1 ∧
        (∀ j : ℤ, j ≠ (g : ℤ) + 1 → P.coeff (((g - 2 : ℕ) : ℤ), j) = 0) ∧
        (∀ m j : ℤ, m < 0 ∨ ((g - 2 : ℕ) : ℤ) < m → P.coeff (m, j) = 0)) := rfl

/-- Characterization of `IsCanonicalStrandSupported g P` by its strand-support and socle
conditions. -/
@[grind =]
theorem isCanonicalStrandSupported_iff {g : ℕ} {P : Series} :
    IsCanonicalStrandSupported g P ↔
      P.coeff (0, 0) = 1 ∧ (∀ j : ℤ, j ≠ 0 → P.coeff (0, j) = 0) ∧
        (∀ i : ℕ, 1 ≤ i → i < g - 2 → ∀ j : ℤ, P.coeff ((i : ℤ), j) ≠ 0 →
          j = (i : ℤ) + 1 ∨ j = (i : ℤ) + 2) ∧
        P.coeff (((g - 2 : ℕ) : ℤ), (g : ℤ) + 1) = 1 ∧
        (∀ j : ℤ, j ≠ (g : ℤ) + 1 → P.coeff (((g - 2 : ℕ) : ℤ), j) = 0) ∧
        (∀ m j : ℤ, m < 0 ∨ ((g - 2 : ℕ) : ℤ) < m → P.coeff (m, j) = 0) := Iff.rfl

/-- **Green's Conjecture (Property $N_p$ formulation)**: `HasPropertyNp p P ↔ p < c` for all
`p : ℕ`. -/
def SatisfiesGreensPropertyNp (P : Series) (c : ℕ) : Prop :=
  ∀ p : ℕ, HasPropertyNp p P ↔ p < c

/-- Definitional equation for `SatisfiesGreensPropertyNp`. -/
theorem satisfiesGreensPropertyNp_def (P : Series) (c : ℕ) :
    SatisfiesGreensPropertyNp P c = (∀ p : ℕ, HasPropertyNp p P ↔ p < c) := rfl

/-- Characterization of `SatisfiesGreensPropertyNp P c` as `∀ p, HasPropertyNp p P ↔ p < c`. -/
@[grind =]
theorem satisfiesGreensPropertyNp_iff {P : Series} {c : ℕ} :
    SatisfiesGreensPropertyNp P c ↔ ∀ p : ℕ, HasPropertyNp p P ↔ p < c := Iff.rfl

/-- **Green's Conjecture (Koszul vanishing formulation)**: for every $i < g - 2$,
$\beta_{i, i+2}(P) = 0 \iff i < c$. -/
def SatisfiesGreensVanishing (g : ℕ) (P : Series) (c : ℕ) : Prop :=
  ∀ i : ℕ, i < g - 2 → (P.coeff ((i : ℤ), (i : ℤ) + 2) = 0 ↔ i < c)

/-- Definitional equation for `SatisfiesGreensVanishing`. -/
theorem satisfiesGreensVanishing_def (g : ℕ) (P : Series) (c : ℕ) :
    SatisfiesGreensVanishing g P c =
      (∀ i : ℕ, i < g - 2 → (P.coeff ((i : ℤ), (i : ℤ) + 2) = 0 ↔ i < c)) := rfl

/-- Characterization of `SatisfiesGreensVanishing g P c` via row-$2$ Betti vanishing for
$i < g - 2$. -/
@[grind =]
theorem satisfiesGreensVanishing_iff {g : ℕ} {P : Series} {c : ℕ} :
    SatisfiesGreensVanishing g P c ↔
      ∀ i : ℕ, i < g - 2 → (P.coeff ((i : ℤ), (i : ℤ) + 2) = 0 ↔ i < c) := Iff.rfl

/-- **Green–Lazarsfeld lower bound**: $\beta_{i, i+2}(P) \ne 0$ whenever $c \le i < g - 2$. -/
def SatisfiesGreenLazarsfeldBound (g : ℕ) (P : Series) (c : ℕ) : Prop :=
  ∀ i : ℕ, c ≤ i → i < g - 2 → P.coeff ((i : ℤ), (i : ℤ) + 2) ≠ 0

/-- Definitional equation for `SatisfiesGreenLazarsfeldBound`. -/
theorem satisfiesGreenLazarsfeldBound_def (g : ℕ) (P : Series) (c : ℕ) :
    SatisfiesGreenLazarsfeldBound g P c =
      (∀ i : ℕ, c ≤ i → i < g - 2 → P.coeff ((i : ℤ), (i : ℤ) + 2) ≠ 0) := rfl

/-- Characterization of `SatisfiesGreenLazarsfeldBound g P c` via row-$2$ nonvanishing for
$c \le i < g - 2$. -/
@[grind =]
theorem satisfiesGreenLazarsfeldBound_iff {g : ℕ} {P : Series} {c : ℕ} :
    SatisfiesGreenLazarsfeldBound g P c ↔
      ∀ i : ℕ, c ≤ i → i < g - 2 → P.coeff ((i : ℤ), (i : ℤ) + 2) ≠ 0 := Iff.rfl

/-- Green's vanishing criterion implies the Green–Lazarsfeld lower bound. -/
theorem SatisfiesGreensVanishing.satisfiesGreenLazarsfeldBound {g c : ℕ} {P : Series}
    (hvan : SatisfiesGreensVanishing g P c) : SatisfiesGreenLazarsfeldBound g P c :=
  fun i hci hig hzero ↦ absurd ((hvan i hig).mp hzero) (not_lt.mpr hci)

/-- **Noether specialization ($p = 0$)**: under Green's criterion, `HasPropertyNp 0 P ↔ 1 ≤ c`. -/
theorem SatisfiesGreensPropertyNp.noether_iff {P : Series} {c : ℕ}
    (h : SatisfiesGreensPropertyNp P c) : HasPropertyNp 0 P ↔ 1 ≤ c := by
  rw [h 0]; omega

/-- **Petri–Babbage specialization ($p = 1$)**: under Green's criterion,
`HasPropertyNp 1 P ↔ 2 ≤ c`. -/
theorem SatisfiesGreensPropertyNp.petri_babbage_iff {P : Series} {c : ℕ}
    (h : SatisfiesGreensPropertyNp P c) : HasPropertyNp 1 P ↔ 2 ≤ c := by
  rw [h 1]; omega

/-- **Voisin–Schreyer specialization ($p = 2$)**: under Green's criterion,
`HasPropertyNp 2 P ↔ 3 ≤ c`. -/
theorem SatisfiesGreensPropertyNp.voisin_schreyer_iff {P : Series} {c : ℕ}
    (h : SatisfiesGreensPropertyNp P c) : HasPropertyNp 2 P ↔ 3 ≤ c := by
  rw [h 2]; omega

private lemma hasPropertyNp_iff_forall_row_two_of_isCanonicalStrandSupported {g : ℕ}
    {P : Series} (hcan : IsCanonicalStrandSupported g P) {p : ℕ} (hp : p < g - 2) :
    HasPropertyNp p P ↔ ∀ i : ℕ, i ≤ p → P.coeff ((i : ℤ), (i : ℤ) + 2) = 0 := by
  have ⟨_, hzero, hmid, _, _, _⟩ := hcan
  refine ⟨fun h i hip ↦ h i ((i : ℤ) + 2) hip le_rfl, fun h i j hip hij ↦ ?_⟩
  by_contra hne
  rcases eq_or_ne i 0 with rfl | hi0
  · exact hne (hzero j (by omega))
  · rcases hmid i (Nat.pos_of_ne_zero hi0) (lt_of_le_of_lt hip hp) j hne with rfl | rfl
    · omega
    · exact hne (h i hip)

/-- **Exact (under standard Lean axioms) decomposition of Green's vanishing formulation**: for $g
  \ge
3$, $c \le g - 2$,
and any canonical-strand-supported series `P`, `SatisfiesGreensVanishing g P c` holds if and only if
both `SatisfiesGreensPropertyNp P c` and `SatisfiesGreenLazarsfeldBound g P c` hold. -/
theorem satisfiesGreensVanishing_iff_propertyNp_and_bound {g c : ℕ} (hg : 3 ≤ g)
    (hc : c ≤ g - 2) {P : Series} (hcan : IsCanonicalStrandSupported g P) :
    SatisfiesGreensVanishing g P c ↔
      SatisfiesGreensPropertyNp P c ∧ SatisfiesGreenLazarsfeldBound g P c := by
  have ⟨_, _, _, hsocle, _, _⟩ := hcan
  constructor
  · intro hvan
    refine ⟨fun p ↦ ⟨fun hp ↦ ?_, fun hpc ↦ ?_⟩, hvan.satisfiesGreenLazarsfeldBound⟩
    · by_contra hcp
      have hle : c ≤ p := not_lt.mp hcp
      by_cases hcg : c < g - 2
      · exact absurd (hp c ((c : ℤ) + 2) hle le_rfl)
          (hvan.satisfiesGreenLazarsfeldBound c le_rfl hcg)
      · have hceqg : c = g - 2 := by omega
        have hsoc : P.coeff (((g - 2 : ℕ) : ℤ), (g : ℤ) + 1) ≠ 0 := by
          rw [hsocle]; exact one_ne_zero
        exact hsoc (hp (g - 2) ((g : ℤ) + 1) (hceqg ▸ hle) (by omega))
    · have hpg : p < g - 2 := lt_of_lt_of_le hpc hc
      exact (hasPropertyNp_iff_forall_row_two_of_isCanonicalStrandSupported hcan hpg).mpr
        fun i hip ↦ (hvan i (lt_of_le_of_lt hip hpg)).mpr (lt_of_le_of_lt hip hpc)
  · rintro ⟨hnp, hgl⟩ i hig
    exact ⟨fun hcoeff ↦ by_contra fun hci ↦ hgl i (not_lt.mp hci) hig hcoeff,
      fun hic ↦ (hasPropertyNp_iff_forall_row_two_of_isCanonicalStrandSupported hcan hig).mp
        ((hnp i).mpr hic) i le_rfl⟩

/-- **Exact equivalence under standard Lean axioms between Property $N_p$ and Koszul vanishing
formulations of Green's
Conjecture**: for $g \ge 3$, $c \le g - 2$, and any canonical-strand-supported series `P` whose
row-$2$ nonvanishing persists upward,
`SatisfiesGreensPropertyNp P c ↔ SatisfiesGreensVanishing g P c`. -/
theorem satisfiesGreensPropertyNp_iff_satisfiesGreensVanishing {g c : ℕ} (hg : 3 ≤ g)
    (hc : c ≤ g - 2) {P : Series} (hcan : IsCanonicalStrandSupported g P)
    (hpersist : ∀ i : ℕ, 1 ≤ i → i + 1 < g - 2 →
      P.coeff ((i : ℤ), (i : ℤ) + 2) ≠ 0 →
      P.coeff (((i + 1 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ) + 2) ≠ 0) :
    SatisfiesGreensPropertyNp P c ↔ SatisfiesGreensVanishing g P c := by
  rw [satisfiesGreensVanishing_iff_propertyNp_and_bound hg hc hcan]
  refine ⟨fun hnp ↦ ⟨hnp, fun i hci hig ↦ ?_⟩, And.left⟩
  have ⟨_, hzero, _, _, _, _⟩ := hcan
  have hcpos : 1 ≤ c := by
    by_contra hc0
    obtain rfl : c = 0 := by omega
    exact absurd ((hnp 0).mp (hasPropertyNp_zero_iff.mpr fun j hj ↦ hzero j (by omega)))
      (lt_irrefl 0)
  have hcc : P.coeff ((c : ℤ), (c : ℤ) + 2) ≠ 0 := by
    have hnot : ¬ HasPropertyNp c P := fun h ↦ absurd ((hnp c).mp h) (lt_irrefl c)
    have hprev : HasPropertyNp (c - 1) P := (hnp (c - 1)).mpr (by omega)
    intro h0
    apply hnot
    refine (hasPropertyNp_iff_forall_row_two_of_isCanonicalStrandSupported hcan
      (lt_of_le_of_lt hci hig)).mpr fun m hm ↦ ?_
    rcases eq_or_ne m c with rfl | hne
    · exact h0
    · exact hprev m ((m : ℤ) + 2) (by omega) le_rfl
  obtain ⟨d, hd⟩ : ∃ d : ℕ, c + d = i := ⟨i - c, by omega⟩
  induction d generalizing i with
  | zero =>
    obtain rfl : i = c := by omega
    exact hcc
  | succ d ih =>
    have hstep := hpersist (c + d) (by omega) (by omega) (ih (c + d) (by omega) (by omega) rfl)
    have hcd : c + d + 1 = i := by omega
    rwa [hcd] at hstep

/-- **Generic Green's Conjecture implies the Minimal Resolution Conjecture**: for every genus
$g \ge 3$ (both odd and even), any canonical-strand-supported Gorenstein-symmetric Betti series
`P` satisfying `SatisfiesGreensPropertyNp P (genericCliffordIndex g)` satisfies `SatisfiesMRC P`.
-/
theorem satisfiesMRC_of_satisfiesGreensPropertyNp_of_isGorensteinSymmetric {g : ℕ} (hg : 3 ≤ g)
    {P : Series} (hcan : IsCanonicalStrandSupported g P)
    (hsym : IsGorensteinSymmetric (g - 2) ((g : ℤ) + 1) P)
    (hgreen : SatisfiesGreensPropertyNp P
      (TauCeti.AlgebraicGeometry.RegularProperCurveCat.genericCliffordIndex g)) :
    SatisfiesMRC P := by
  have ⟨_, hzero, hmid, _, hsocZero, hbound⟩ := hcan
  set k : ℕ := TauCeti.AlgebraicGeometry.RegularProperCurveCat.genericCliffordIndex g
  have hkdef : k = (g - 1) / 2 := rfl
  have hnp : HasPropertyNp (k - 1) P := (hgreen (k - 1)).mpr (by omega)
  have hshape : ∀ m j : ℤ, P.coeff (m, j) ≠ 0 →
      (m = 0 ∧ j = 0) ∨
        (∃ i : ℕ, 1 ≤ i ∧ i ≤ k - 1 ∧ m = (i : ℤ) ∧ j = (i : ℤ) + 1) ∨
        (g = 2 * k + 2 ∧ m = (k : ℤ) ∧ (j = (k : ℤ) + 1 ∨ j = (k : ℤ) + 2)) ∨
        (∃ i : ℕ, g - 1 - k ≤ i ∧ i < g - 2 ∧ m = (i : ℤ) ∧ j = (i : ℤ) + 2) ∨
        (m = ((g - 2 : ℕ) : ℤ) ∧ j = (g : ℤ) + 1) := by
    intro m j hne
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp fun hlt ↦ hne (hbound m j (Or.inl hlt)))
    have hng : n ≤ g - 2 :=
      Int.ofNat_le.mp (not_lt.mp fun hgt ↦ hne (hbound n j (Or.inr hgt)))
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Or.inl ⟨rfl, by_contra fun hj ↦ hne (hzero j hj)⟩
    · rcases eq_or_ne n (g - 2) with rfl | hng'
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by_contra fun hj ↦ hne (hsocZero j hj)⟩)))
      · have hnlt : n < g - 2 := lt_of_le_of_ne hng hng'
        have hj : j = (n : ℤ) + 1 ∨ j = (n : ℤ) + 2 := hmid n (Nat.pos_of_ne_zero hn0) hnlt j hne
        by_cases hnk : n ≤ k - 1
        · exact Or.inr (Or.inl ⟨n, Nat.pos_of_ne_zero hn0, hnk, rfl,
            hj.elim id fun _ ↦ absurd (hnp n j hnk (by omega)) hne⟩)
        · by_cases hmidEven : n = k ∧ g = 2 * k + 2
          · exact Or.inr (Or.inr (Or.inl ⟨hmidEven.2, by rw [hmidEven.1],
              by rwa [hmidEven.1] at hj⟩))
          · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨n, by omega, hnlt, rfl, ?_⟩)))
            have hdual_ne : P.coeff (((g - 2 - n : ℕ) : ℤ), (g : ℤ) + 1 - j) ≠ 0 := by
              rwa [← hsym n j hng]
            rcases hmid (g - 2 - n) (by omega) (by omega) ((g : ℤ) + 1 - j) hdual_ne with _ | _
            · omega
            · exact absurd (hnp (g - 2 - n) ((g : ℤ) + 1 - j) (by omega) (by omega)) hdual_ne
  intro j m₁ m₂ h₁ h₂
  rcases hshape m₁ j h₁ with ⟨rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, rfl, _ | _⟩ |
      ⟨_, _, _, rfl, _⟩ | ⟨rfl, _⟩ <;>
    rcases hshape m₂ j h₂ with ⟨rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, rfl, _ | _⟩ |
      ⟨_, _, _, rfl, _⟩ | ⟨rfl, _⟩ <;> omega

/-! #### Explicit canonical Betti series and Schreyer finite-characteristic counterexamples -/

private lemma coeff_sum_fin_single {c : ℕ} (d : Fin (c + 1) → ℤ) (b : Fin (c + 1) → ℕ) (m a : ℤ) :
    (∑ u : Fin (c + 1), (single ((u : ℤ), d u) (b u) : Series)).coeff (m, a) =
      ∑ u : Fin (c + 1), (single ((u : ℤ), d u) (b u) : Series).coeff (m, a) := by
  classical
  have h : ∀ (s : Finset (Fin (c + 1))) (f : Fin (c + 1) → Series),
      (∑ u ∈ s, f u).coeff (m, a) = ∑ u ∈ s, (f u).coeff (m, a) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
      rw [Finset.sum_insert hx, coeff_add, Finsupp.add_apply, ih, Finset.sum_insert hx]
  exact h Finset.univ _

private lemma coeff_sum_fin_eq_ite {c : ℕ} (d : Fin (c + 1) → ℤ) (b : Fin (c + 1) → ℕ)
    {i : ℕ} (hi : i ≤ c) (j : ℤ) :
    (∑ u : Fin (c + 1), (single ((u : ℤ), d u) (b u) : Series)).coeff ((i : ℤ), j) =
      if d ⟨i, Nat.lt_succ_of_le hi⟩ = j then b ⟨i, Nat.lt_succ_of_le hi⟩ else 0 := by
  let u₀ : Fin (c + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  rw [coeff_sum_fin_single, Finset.sum_eq_single u₀]
  · rw [coeff_single, Finsupp.single_apply]; simp [u₀]
  · intro v _ hne
    rw [coeff_single, Finsupp.single_apply]
    split_ifs with heq
    · exact absurd (Fin.ext (Nat.cast_injective (Prod.mk.inj heq).1)) hne
    · rfl
  · exact fun hu ↦ absurd (Finset.mem_univ u₀) hu

private lemma coeff_sum_fin_eq_zero_of_out {c : ℕ} (d : Fin (c + 1) → ℤ) (b : Fin (c + 1) → ℕ)
    {m j : ℤ} (hm : m < 0 ∨ (c : ℤ) < m) :
    (∑ u : Fin (c + 1), (single ((u : ℤ), d u) (b u) : Series)).coeff (m, j) = 0 := by
  rw [coeff_sum_fin_single]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [coeff_single, Finsupp.single_apply, ite_eq_right_iff]
  intro heq; have h1 := (Prod.mk.inj heq).1; omega

private lemma isPureOfShifts_sum_fin {c : ℕ} (d : Fin (c + 1) → ℤ) (b : Fin (c + 1) → ℕ) :
    IsPureOfShifts (∑ u : Fin (c + 1), (single ((u : ℤ), d u) (b u) : Series)) d := by
  rw [isPureOfShifts_iff]
  intro m a hne
  rw [coeff_sum_fin_single] at hne
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [coeff_single, Finsupp.single_apply_ne_zero] at hu
  exact ⟨u, (Prod.mk.inj hu.1).1, (Prod.mk.inj hu.1).2⟩

private lemma isCanonicalStrandSupported_sum_fin {g : ℕ}
    (d : Fin (g - 2 + 1) → ℤ) (b : Fin (g - 2 + 1) → ℕ)
    (h0d : d 0 = 0) (h0b : b 0 = 1)
    (hlastd : d ⟨g - 2, Nat.lt_succ_self _⟩ = (g : ℤ) + 1)
    (hlastb : b ⟨g - 2, Nat.lt_succ_self _⟩ = 1)
    (hmid : ∀ u : Fin (g - 2 + 1), 1 ≤ (u : ℕ) → (u : ℕ) < g - 2 →
      d u = (u : ℤ) + 1 ∨ d u = (u : ℤ) + 2) :
    IsCanonicalStrandSupported g
      (∑ u : Fin (g - 2 + 1), (single ((u : ℤ), d u) (b u) : Series)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ _ hm ↦ coeff_sum_fin_eq_zero_of_out d b hm⟩
  · simpa [h0d, h0b] using coeff_sum_fin_eq_ite d b (Nat.zero_le (g - 2)) 0
  · intro j hj
    simpa [h0d, Ne.symm hj] using coeff_sum_fin_eq_ite d b (Nat.zero_le (g - 2)) j
  · intro i hi1 hig j hne
    rw [coeff_sum_fin_eq_ite d b (le_of_lt hig) j] at hne
    split_ifs at hne with hd
    · rw [← hd]; exact hmid ⟨i, Nat.lt_succ_of_le (le_of_lt hig)⟩ hi1 hig
    · exact absurd rfl hne
  · simpa [hlastd, hlastb] using coeff_sum_fin_eq_ite d b le_rfl ((g : ℤ) + 1)
  · intro j hj
    have h := coeff_sum_fin_eq_ite d b le_rfl j
    rw [hlastd] at h
    simpa [Ne.symm hj] using h

private lemma isGorensteinSymmetric_sum_fin {c : ℕ} (s : ℤ)
    (d : Fin (c + 1) → ℤ) (b : Fin (c + 1) → ℕ)
    (hdual : ∀ u : Fin (c + 1), b u = b ⟨c - u, by omega⟩ ∧ d u + d ⟨c - u, by omega⟩ = s) :
    IsGorensteinSymmetric c s (∑ u : Fin (c + 1), (single ((u : ℤ), d u) (b u) : Series)) := by
  intro i j hic
  rw [coeff_sum_fin_eq_ite d b hic j, coeff_sum_fin_eq_ite d b (Nat.sub_le c i) (s - j)]
  obtain ⟨hb, hd⟩ := hdual ⟨i, Nat.lt_succ_of_le hic⟩
  dsimp at hb hd
  have hiff : d ⟨i, Nat.lt_succ_of_le hic⟩ = j ↔
      d ⟨c - i, Nat.lt_succ_of_le (Nat.sub_le c i)⟩ = s - j := by omega
  by_cases hj : d ⟨i, Nat.lt_succ_of_le hic⟩ = j
  · simp [hj, hiff.mp hj, hb]
  · simp [hj, mt hiff.mpr hj]

private lemma satisfiesGreensVanishing_sum_fin {g c : ℕ}
    (d : Fin (g - 2 + 1) → ℤ) (b : Fin (g - 2 + 1) → ℕ)
    (hchk : ∀ u : Fin (g - 2 + 1), (u : ℕ) < g - 2 →
      ((if d u = (u : ℤ) + 2 then b u else 0) = 0 ↔ (u : ℕ) < c)) :
    SatisfiesGreensVanishing g
      (∑ u : Fin (g - 2 + 1), (single ((u : ℤ), d u) (b u) : Series)) c := fun i hig ↦ by
  rw [coeff_sum_fin_eq_ite d b (le_of_lt hig) ((i : ℤ) + 2)]
  exact hchk ⟨i, Nat.lt_succ_of_le (le_of_lt hig)⟩ hig

private lemma euler_add_adjacent_cancel (P : Series) (i : ℕ) (j : ℤ) (r : ℕ) :
    euler (P + single ((i : ℤ), j) r + single (((i + 1 : ℕ) : ℤ), j) r) = euler P := by
  have hcancel :
      euler (single ((i : ℤ), j) r + single (((i + 1 : ℕ) : ℤ), j) r : Series) = 0 := by
    rw [map_add, euler_single, euler_single, Int.coe_negOnePow_natCast,
      Int.coe_negOnePow_natCast, pow_succ, mul_neg_one, ← mul_add,
      LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.single_eq_C_mul_T]
    simp only [map_neg, neg_mul, add_neg_cancel, mul_zero]
  rw [add_assoc, map_add, hcancel, add_zero]

private lemma coeff_add_pair_left_ne_zero (P : Series) (i : ℕ) (j : ℤ) :
    (P + single ((i : ℤ), j) 1 + single (((i + 1 : ℕ) : ℤ), j) 1).coeff ((i : ℤ), j) ≠ 0 := by
  rw [coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply, coeff_single, coeff_single]
  simp

private lemma coeff_add_pair_right_ne_zero (P : Series) (i : ℕ) (j : ℤ) :
    (P + single ((i : ℤ), j) 1 + single (((i + 1 : ℕ) : ℤ), j) 1).coeff
      (((i + 1 : ℕ) : ℤ), j) ≠ 0 := by
  rw [coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply, coeff_single, coeff_single]
  simp

/-- `canonicalGenus15ExpectedSeries` is canonical-strand supported for genus $g = 15$. -/
theorem isCanonicalStrandSupported_canonicalGenus15ExpectedSeries :
    IsCanonicalStrandSupported 15 canonicalGenus15ExpectedSeries := by
  rw [canonicalGenus15ExpectedSeries_def]
  exact isCanonicalStrandSupported_sum_fin (g := 15) _ _ rfl rfl rfl rfl (by decide)

/-- `canonicalGenus15ExpectedSeries` satisfies Green's vanishing criterion at $c = 7$. -/
theorem satisfiesGreensVanishing_canonicalGenus15ExpectedSeries :
    SatisfiesGreensVanishing 15 canonicalGenus15ExpectedSeries 7 := by
  rw [canonicalGenus15ExpectedSeries_def]
  exact satisfiesGreensVanishing_sum_fin (g := 15) (c := 7) _ _ (by decide)

/-- `canonicalGenus15ExpectedSeries` satisfies Green's property-$N_p$ criterion at $c = 7$. -/
theorem satisfiesGreensPropertyNp_canonicalGenus15ExpectedSeries :
    SatisfiesGreensPropertyNp canonicalGenus15ExpectedSeries 7 :=
  ((satisfiesGreensVanishing_iff_propertyNp_and_bound (g := 15) (c := 7) (by decide) (by decide)
    isCanonicalStrandSupported_canonicalGenus15ExpectedSeries).mp
    satisfiesGreensVanishing_canonicalGenus15ExpectedSeries).1

/-- Expected canonical Betti series of a general genus-$7$ curve in characteristic $0$:
`(1, 10, 16, 16, 10, 1)` on shifts `(0, 2, 3, 5, 6, 8)`. -/
noncomputable def canonicalGenus7ExpectedSeries : Series :=
  ∑ u : Fin 6, single ((u : ℤ), (![0, 2, 3, 5, 6, 8] : Fin 6 → ℤ) u)
    ((![1, 10, 16, 16, 10, 1] : Fin 6 → ℕ) u)

/-- Definitional equation for `canonicalGenus7ExpectedSeries`. -/
theorem canonicalGenus7ExpectedSeries_def :
    canonicalGenus7ExpectedSeries =
      ∑ u : Fin 6, single ((u : ℤ), (![0, 2, 3, 5, 6, 8] : Fin 6 → ℤ) u)
        ((![1, 10, 16, 16, 10, 1] : Fin 6 → ℕ) u) := rfl

/-- `canonicalGenus7ExpectedSeries` is canonical-strand supported for genus $g = 7$. -/
theorem isCanonicalStrandSupported_canonicalGenus7ExpectedSeries :
    IsCanonicalStrandSupported 7 canonicalGenus7ExpectedSeries := by
  rw [canonicalGenus7ExpectedSeries_def]
  exact isCanonicalStrandSupported_sum_fin (g := 7) _ _ rfl rfl rfl rfl (by decide)

/-- `canonicalGenus7ExpectedSeries` is Gorenstein symmetric of length $5$ and socle shift $8$. -/
theorem isGorensteinSymmetric_canonicalGenus7ExpectedSeries :
    IsGorensteinSymmetric 5 8 canonicalGenus7ExpectedSeries := by
  rw [canonicalGenus7ExpectedSeries_def]
  exact isGorensteinSymmetric_sum_fin 8 _ _ (by decide)

/-- `canonicalGenus7ExpectedSeries` satisfies Green's vanishing criterion at $c = 3$. -/
theorem satisfiesGreensVanishing_canonicalGenus7ExpectedSeries :
    SatisfiesGreensVanishing 7 canonicalGenus7ExpectedSeries 3 := by
  rw [canonicalGenus7ExpectedSeries_def]
  exact satisfiesGreensVanishing_sum_fin (g := 7) (c := 3) _ _ (by decide)

/-- `canonicalGenus7ExpectedSeries` satisfies Green's property-$N_p$ criterion at $c = 3$. -/
theorem satisfiesGreensPropertyNp_canonicalGenus7ExpectedSeries :
    SatisfiesGreensPropertyNp canonicalGenus7ExpectedSeries 3 :=
  ((satisfiesGreensVanishing_iff_propertyNp_and_bound (g := 7) (c := 3) (by decide) (by decide)
    isCanonicalStrandSupported_canonicalGenus7ExpectedSeries).mp
    satisfiesGreensVanishing_canonicalGenus7ExpectedSeries).1

/-- `canonicalGenus7ExpectedSeries` satisfies the Minimal Resolution Conjecture. -/
theorem satisfiesMRC_canonicalGenus7ExpectedSeries :
    SatisfiesMRC canonicalGenus7ExpectedSeries :=
  satisfiesMRC_of_satisfiesGreensPropertyNp_of_isGorensteinSymmetric (g := 7) (by decide)
    isCanonicalStrandSupported_canonicalGenus7ExpectedSeries
    isGorensteinSymmetric_canonicalGenus7ExpectedSeries
    satisfiesGreensPropertyNp_canonicalGenus7ExpectedSeries

/-- **Schreyer's characteristic-$2$ genus-$7$ counterexample Betti series**: adding the extra
self-dual syzygy pair $\beta_{2, 4} = \beta_{3, 4} = 1$ to `canonicalGenus7ExpectedSeries`. -/
noncomputable def schreyerCharTwoGenus7Series : Series :=
  canonicalGenus7ExpectedSeries + single (2, 4) 1 + single (3, 4) 1

/-- Definitional equation for `schreyerCharTwoGenus7Series`. -/
theorem schreyerCharTwoGenus7Series_def :
    schreyerCharTwoGenus7Series =
      canonicalGenus7ExpectedSeries + single (2, 4) 1 + single (3, 4) 1 := rfl

/-- `schreyerCharTwoGenus7Series` remains Gorenstein symmetric of length $5$ and socle shift $8$. -/
theorem isGorensteinSymmetric_schreyerCharTwoGenus7Series :
    IsGorensteinSymmetric 5 8 schreyerCharTwoGenus7Series := by
  rw [schreyerCharTwoGenus7Series_def, add_assoc]
  exact isGorensteinSymmetric_canonicalGenus7ExpectedSeries.add
    (isGorensteinSymmetric_single_add_single 5 8 (i := 2) (by decide) 4 1)

/-- `schreyerCharTwoGenus7Series` has the same Hilbert numerator (`euler`) as
`canonicalGenus7ExpectedSeries`. -/
theorem euler_schreyerCharTwoGenus7Series :
    euler schreyerCharTwoGenus7Series = euler canonicalGenus7ExpectedSeries :=
  euler_add_adjacent_cancel canonicalGenus7ExpectedSeries 2 4 1

/-- `schreyerCharTwoGenus7Series` violates the Minimal Resolution Conjecture. -/
theorem not_satisfiesMRC_schreyerCharTwoGenus7Series :
    ¬ SatisfiesMRC schreyerCharTwoGenus7Series :=
  isGorensteinSymmetric_schreyerCharTwoGenus7Series.not_satisfiesMRC_of_middle_ne_zero
    (k := 4) (by decide) (by simp [schreyerCharTwoGenus7Series_def, coeff_single])

/-- `schreyerCharTwoGenus7Series` fails Green–Lazarsfeld property $N_2$. -/
theorem not_hasPropertyNp_two_schreyerCharTwoGenus7Series :
    ¬ HasPropertyNp 2 schreyerCharTwoGenus7Series :=
  isGorensteinSymmetric_schreyerCharTwoGenus7Series.not_hasPropertyNp_of_middle_ne_zero
    (k := 4) (by decide) (by simp [schreyerCharTwoGenus7Series_def, coeff_single])

/-- `schreyerCharTwoGenus7Series` violates Green's Conjecture at generic Clifford index $c = 3$. -/
theorem not_satisfiesGreensPropertyNp_schreyerCharTwoGenus7Series :
    ¬ SatisfiesGreensPropertyNp schreyerCharTwoGenus7Series 3 :=
  fun h ↦ not_hasPropertyNp_two_schreyerCharTwoGenus7Series ((h 2).mpr (by decide))

/-- Expected canonical Betti series of a general genus-$9$ curve in characteristic $0$:
`(1, 21, 64, 70, 70, 64, 21, 1)` on shifts `(0, 2, 3, 4, 6, 7, 8, 10)`. -/
noncomputable def canonicalGenus9ExpectedSeries : Series :=
  ∑ u : Fin 8, single ((u : ℤ), (![0, 2, 3, 4, 6, 7, 8, 10] : Fin 8 → ℤ) u)
    ((![1, 21, 64, 70, 70, 64, 21, 1] : Fin 8 → ℕ) u)

/-- Definitional equation for `canonicalGenus9ExpectedSeries`. -/
theorem canonicalGenus9ExpectedSeries_def :
    canonicalGenus9ExpectedSeries =
      ∑ u : Fin 8, single ((u : ℤ), (![0, 2, 3, 4, 6, 7, 8, 10] : Fin 8 → ℤ) u)
        ((![1, 21, 64, 70, 70, 64, 21, 1] : Fin 8 → ℕ) u) := rfl

/-- `canonicalGenus9ExpectedSeries` is canonical-strand supported for genus $g = 9$. -/
theorem isCanonicalStrandSupported_canonicalGenus9ExpectedSeries :
    IsCanonicalStrandSupported 9 canonicalGenus9ExpectedSeries := by
  rw [canonicalGenus9ExpectedSeries_def]
  exact isCanonicalStrandSupported_sum_fin (g := 9) _ _ rfl rfl rfl rfl (by decide)

/-- `canonicalGenus9ExpectedSeries` is Gorenstein symmetric of length $7$ and socle shift $10$. -/
theorem isGorensteinSymmetric_canonicalGenus9ExpectedSeries :
    IsGorensteinSymmetric 7 10 canonicalGenus9ExpectedSeries := by
  rw [canonicalGenus9ExpectedSeries_def]
  exact isGorensteinSymmetric_sum_fin 10 _ _ (by decide)

/-- `canonicalGenus9ExpectedSeries` satisfies Green's vanishing criterion at $c = 4$. -/
theorem satisfiesGreensVanishing_canonicalGenus9ExpectedSeries :
    SatisfiesGreensVanishing 9 canonicalGenus9ExpectedSeries 4 := by
  rw [canonicalGenus9ExpectedSeries_def]
  exact satisfiesGreensVanishing_sum_fin (g := 9) (c := 4) _ _ (by decide)

/-- `canonicalGenus9ExpectedSeries` satisfies Green's property-$N_p$ criterion at $c = 4$. -/
theorem satisfiesGreensPropertyNp_canonicalGenus9ExpectedSeries :
    SatisfiesGreensPropertyNp canonicalGenus9ExpectedSeries 4 :=
  ((satisfiesGreensVanishing_iff_propertyNp_and_bound (g := 9) (c := 4) (by decide) (by decide)
    isCanonicalStrandSupported_canonicalGenus9ExpectedSeries).mp
    satisfiesGreensVanishing_canonicalGenus9ExpectedSeries).1

/-- `canonicalGenus9ExpectedSeries` satisfies the Minimal Resolution Conjecture. -/
theorem satisfiesMRC_canonicalGenus9ExpectedSeries :
    SatisfiesMRC canonicalGenus9ExpectedSeries :=
  satisfiesMRC_of_satisfiesGreensPropertyNp_of_isGorensteinSymmetric (g := 9) (by decide)
    isCanonicalStrandSupported_canonicalGenus9ExpectedSeries
    isGorensteinSymmetric_canonicalGenus9ExpectedSeries
    satisfiesGreensPropertyNp_canonicalGenus9ExpectedSeries

/-- **Schreyer's characteristic-$3$ genus-$9$ counterexample Betti series**: adding the extra
self-dual syzygy pair $\beta_{3, 5} = \beta_{4, 5} = 1$ to `canonicalGenus9ExpectedSeries`. -/
noncomputable def schreyerCharThreeGenus9Series : Series :=
  canonicalGenus9ExpectedSeries + single (3, 5) 1 + single (4, 5) 1

/-- Definitional equation for `schreyerCharThreeGenus9Series`. -/
theorem schreyerCharThreeGenus9Series_def :
    schreyerCharThreeGenus9Series =
      canonicalGenus9ExpectedSeries + single (3, 5) 1 + single (4, 5) 1 := rfl

/-- `schreyerCharThreeGenus9Series` remains Gorenstein symmetric of length $7$ and shift $10$. -/
theorem isGorensteinSymmetric_schreyerCharThreeGenus9Series :
    IsGorensteinSymmetric 7 10 schreyerCharThreeGenus9Series := by
  rw [schreyerCharThreeGenus9Series_def, add_assoc]
  exact isGorensteinSymmetric_canonicalGenus9ExpectedSeries.add
    (isGorensteinSymmetric_single_add_single 7 10 (i := 3) (by decide) 5 1)

/-- `schreyerCharThreeGenus9Series` has the same Hilbert numerator (`euler`) as
`canonicalGenus9ExpectedSeries`. -/
theorem euler_schreyerCharThreeGenus9Series :
    euler schreyerCharThreeGenus9Series = euler canonicalGenus9ExpectedSeries :=
  euler_add_adjacent_cancel canonicalGenus9ExpectedSeries 3 5 1

/-- `schreyerCharThreeGenus9Series` violates the Minimal Resolution Conjecture. -/
theorem not_satisfiesMRC_schreyerCharThreeGenus9Series :
    ¬ SatisfiesMRC schreyerCharThreeGenus9Series :=
  isGorensteinSymmetric_schreyerCharThreeGenus9Series.not_satisfiesMRC_of_middle_ne_zero
    (k := 5) (by decide) (by simp [schreyerCharThreeGenus9Series_def, coeff_single])

/-- `schreyerCharThreeGenus9Series` fails Green–Lazarsfeld property $N_3$. -/
theorem not_hasPropertyNp_three_schreyerCharThreeGenus9Series :
    ¬ HasPropertyNp 3 schreyerCharThreeGenus9Series :=
  isGorensteinSymmetric_schreyerCharThreeGenus9Series.not_hasPropertyNp_of_middle_ne_zero
    (k := 5) (by decide) (by simp [schreyerCharThreeGenus9Series_def, coeff_single])

/-- `schreyerCharThreeGenus9Series` violates Green's Conjecture at $c = 4$. -/
theorem not_satisfiesGreensPropertyNp_schreyerCharThreeGenus9Series :
    ¬ SatisfiesGreensPropertyNp schreyerCharThreeGenus9Series 4 :=
  fun h ↦ not_hasPropertyNp_three_schreyerCharThreeGenus9Series ((h 3).mpr (by decide))

end GreensConjecture

/-! ### 3. Farkas's special and nonspecial syzygy conjectures -/

section FarkasSyzygyConjectures

/-- Projective dimension $r(p, s) := (s + 1)(p + 2) - 2$ in Farkas's special syzygy conjecture. -/
def farkasSpecialDim (p s : ℕ) : ℕ := (s + 1) * (p + 2) - 2

/-- Definitional equation for `farkasSpecialDim`. -/
theorem farkasSpecialDim_def (p s : ℕ) : farkasSpecialDim p s = (s + 1) * (p + 2) - 2 := rfl

/-- Genus $g(p, s) := (r(p, s) + 1) s$ in Farkas's special syzygy conjecture. -/
def farkasSpecialGenus (p s : ℕ) : ℕ := (farkasSpecialDim p s + 1) * s

/-- Definitional equation for `farkasSpecialGenus`. -/
theorem farkasSpecialGenus_def (p s : ℕ) :
    farkasSpecialGenus p s = (farkasSpecialDim p s + 1) * s := rfl

/-- Degree $d(p, s) := r(p, s)(s + 1)$ in Farkas's special syzygy conjecture. -/
def farkasSpecialDegree (p s : ℕ) : ℕ := farkasSpecialDim p s * (s + 1)

/-- Definitional equation for `farkasSpecialDegree`. -/
theorem farkasSpecialDegree_def (p s : ℕ) :
    farkasSpecialDegree p s = farkasSpecialDim p s * (s + 1) := rfl

/-- **Brill–Noether zero-dimensionality of Farkas's special parameters**:
$\rho(g(p, s), r(p, s), d(p, s)) = 0$ for all $p, s \in \mathbb{N}$. -/
@[simp, grind =]
theorem brillNoetherNumber_farkasSpecial (p s : ℕ) :
    brillNoetherNumber (farkasSpecialGenus p s) (farkasSpecialDim p s)
      (farkasSpecialDegree p s) = 0 := by
  rw [brillNoetherNumber_def, farkasSpecialGenus_def, farkasSpecialDegree_def]
  push_cast; ring

/-- **Riemann–Roch speciality identity for Farkas's special parameters**:
$d(p, s) - g(p, s) + s = r(p, s)$. -/
theorem farkasSpecial_riemann_roch (p s : ℕ) :
    (farkasSpecialDegree p s : ℤ) - farkasSpecialGenus p s + s = farkasSpecialDim p s := by
  rw [farkasSpecialDegree_def, farkasSpecialGenus_def]
  push_cast; ring

/-- **Farkas's special syzygy conjecture predicate**: purity (`IsPureSeries P`) and
Green–Lazarsfeld property $N_p$ (`HasPropertyNp p P`). -/
def SatisfiesFarkasSpecialSyzygy (p : ℕ) (P : Series) : Prop :=
  IsPureSeries P ∧ HasPropertyNp p P

/-- Definitional equation for `SatisfiesFarkasSpecialSyzygy`. -/
theorem satisfiesFarkasSpecialSyzygy_def (p : ℕ) (P : Series) :
    SatisfiesFarkasSpecialSyzygy p P = (IsPureSeries P ∧ HasPropertyNp p P) := rfl

/-- Characterization of `SatisfiesFarkasSpecialSyzygy p P` as
`IsPureSeries P ∧ HasPropertyNp p P`. -/
@[simp, grind =]
theorem satisfiesFarkasSpecialSyzygy_iff {p : ℕ} {P : Series} :
    SatisfiesFarkasSpecialSyzygy p P ↔ IsPureSeries P ∧ HasPropertyNp p P := Iff.rfl

/-- Odd-genus parameter $g = 2p + 3$ in Farkas's nonspecial syzygy conjecture. -/
def farkasOddGenus (p : ℕ) : ℕ := 2 * p + 3

/-- Definitional equation for `farkasOddGenus`. -/
theorem farkasOddGenus_def (p : ℕ) : farkasOddGenus p = 2 * p + 3 := rfl

/-- Degree $d = 2g = 4p + 6$ in the odd-genus case of Farkas's nonspecial syzygy conjecture. -/
def farkasOddDegree (p : ℕ) : ℕ := 2 * farkasOddGenus p

/-- Definitional equation for `farkasOddDegree`. -/
theorem farkasOddDegree_def (p : ℕ) : farkasOddDegree p = 2 * farkasOddGenus p := rfl

/-- Projective dimension $r = g = 2p + 3$ in the odd-genus case of Farkas's nonspecial conjecture.
-/
def farkasOddDim (p : ℕ) : ℕ := farkasOddGenus p

/-- Definitional equation for `farkasOddDim`. -/
theorem farkasOddDim_def (p : ℕ) : farkasOddDim p = farkasOddGenus p := rfl

/-- Nonspecial Riemann–Roch identity $d - g = r$ in the odd-genus Farkas series. -/
theorem farkasOdd_riemann_roch (p : ℕ) :
    (farkasOddDegree p : ℤ) - farkasOddGenus p = farkasOddDim p := by
  rw [farkasOddDegree_def, farkasOddDim_def]; push_cast; ring

/-- Even-genus parameter $g = 2p + 6$ in Farkas's nonspecial syzygy conjecture. -/
def farkasEvenGenus (p : ℕ) : ℕ := 2 * p + 6

/-- Definitional equation for `farkasEvenGenus`. -/
theorem farkasEvenGenus_def (p : ℕ) : farkasEvenGenus p = 2 * p + 6 := rfl

/-- Degree $d = 2g - 2 = 4p + 10$ in the even-genus case of Farkas's nonspecial conjecture. -/
def farkasEvenDegree (p : ℕ) : ℕ := 2 * farkasEvenGenus p - 2

/-- Definitional equation for `farkasEvenDegree`. -/
theorem farkasEvenDegree_def (p : ℕ) : farkasEvenDegree p = 2 * farkasEvenGenus p - 2 := rfl

/-- Projective dimension $r = g - 2 = 2p + 4$ in the even-genus case of Farkas's nonspecial
conjecture. -/
def farkasEvenDim (p : ℕ) : ℕ := farkasEvenGenus p - 2

/-- Definitional equation for `farkasEvenDim`. -/
theorem farkasEvenDim_def (p : ℕ) : farkasEvenDim p = farkasEvenGenus p - 2 := rfl

/-- Nonspecial Riemann–Roch identity $d - g = r$ in the even-genus Farkas series. -/
theorem farkasEven_riemann_roch (p : ℕ) :
    (farkasEvenDegree p : ℤ) - farkasEvenGenus p = farkasEvenDim p := by
  rw [farkasEvenDegree_def, farkasEvenDim_def, farkasEvenGenus_def]; omega

/-- **Farkas's nonspecial syzygy conjecture predicate**: purity (`IsPureSeries P`) and
Green–Lazarsfeld property $N_p$ (`HasPropertyNp p P`). -/
def SatisfiesFarkasNonspecialSyzygy (p : ℕ) (P : Series) : Prop :=
  IsPureSeries P ∧ HasPropertyNp p P

/-- Definitional equation for `SatisfiesFarkasNonspecialSyzygy`. -/
theorem satisfiesFarkasNonspecialSyzygy_def (p : ℕ) (P : Series) :
    SatisfiesFarkasNonspecialSyzygy p P = (IsPureSeries P ∧ HasPropertyNp p P) := rfl

/-- Characterization of `SatisfiesFarkasNonspecialSyzygy p P` as
`IsPureSeries P ∧ HasPropertyNp p P`. -/
@[simp, grind =]
theorem satisfiesFarkasNonspecialSyzygy_iff {p : ℕ} {P : Series} :
    SatisfiesFarkasNonspecialSyzygy p P ↔ IsPureSeries P ∧ HasPropertyNp p P := Iff.rfl

/-- **Under standard Lean axioms, cancellation of the middle Betti pair from vanishing Hilbert
numerator**: on a
two-strand series supported on `(0, 0)`, strands $1$ and $2$ for $1 \le i \le c$, and an optional
row-$3$ tail at `(c, c + 3)` (covering both nonspecial and special curves), vanishing of
`(euler P).coeff (p + 2)` forces `P.coeff (p + 1, p + 2) = P.coeff (p, p + 2)` for `p < c`. -/
theorem coeff_succ_eq_coeff_of_euler_eq_zero_of_two_strand {c p : ℕ} (hpc : p < c) {P : Series}
    (hbound : ∀ m j : ℤ, m < 0 ∨ (c : ℤ) < m → P.coeff (m, j) = 0)
    (hzero : ∀ j : ℤ, j ≠ 0 → P.coeff (0, j) = 0)
    (hmid : ∀ i : ℕ, 1 ≤ i → i < c → ∀ j : ℤ, P.coeff ((i : ℤ), j) ≠ 0 →
      j = (i : ℤ) + 1 ∨ j = (i : ℤ) + 2)
    (hlast : ∀ j : ℤ, P.coeff ((c : ℤ), j) ≠ 0 →
      j = (c : ℤ) + 1 ∨ j = (c : ℤ) + 2 ∨ j = (c : ℤ) + 3)
    (heuler : (euler P).coeff ((p : ℤ) + 2) = 0) :
    P.coeff (((p + 1 : ℕ) : ℤ), (p : ℤ) + 2) = P.coeff ((p : ℤ), (p : ℤ) + 2) := by
  classical
  rw [coeff_euler, Finsupp.sum] at heuler
  let g₁ : ℤ × ℤ := (((p + 1 : ℕ) : ℤ), (p : ℤ) + 2)
  let g₂ : ℤ × ℤ := ((p : ℤ), (p : ℤ) + 2)
  have hterm : ∀ g ∈ P.coeff.support,
      (if g.2 = (p : ℤ) + 2 then (g.1.negOnePow : ℤ) * (P.coeff g : ℤ) else 0) =
        (if g = g₁ then (g₁.1.negOnePow : ℤ) * (P.coeff g₁ : ℤ) else 0) +
          (if g = g₂ then (g₂.1.negOnePow : ℤ) * (P.coeff g₂ : ℤ) else 0) := by
    intro g hg
    by_cases h1 : g = g₁
    · subst h1; simp [g₁, g₂]
    · by_cases h2 : g = g₂
      · subst h2; simp [g₁, g₂]
      · suffices g.2 ≠ (p : ℤ) + 2 by simp [this, h1, h2]
        intro hg2
        have hne : P.coeff g ≠ 0 := Finsupp.mem_support_iff.mp hg
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
          (not_lt.mp fun hlt ↦ hne (hbound g.1 g.2 (Or.inl hlt)))
        have hnc : n ≤ c := Int.ofNat_le.mp
          (not_lt.mp fun hgt ↦ hne (hbound g.1 g.2 (Or.inr (hn ▸ hgt))))
        have hgn : P.coeff ((n : ℤ), g.2) ≠ 0 := by rwa [← hn]
        rcases eq_or_ne n 0 with rfl | hn0
        · exact hgn (hzero g.2 (by omega))
        · rcases eq_or_ne n c with rfl | hnc'
          · rcases hlast g.2 hgn with _ | _ | _
            · exact h1 (Prod.ext (by dsimp [g₁]; omega) hg2)
            · exact h2 (Prod.ext (by dsimp [g₂]; omega) hg2)
            · omega
          · rcases hmid n (Nat.pos_of_ne_zero hn0) (lt_of_le_of_ne hnc hnc') g.2 hgn with _ | _
            · exact h1 (Prod.ext (by dsimp [g₁]; omega) hg2)
            · exact h2 (Prod.ext (by dsimp [g₂]; omega) hg2)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    at heuler
  have hite : ∀ g : ℤ × ℤ,
      (if g ∈ P.coeff.support then (g.1.negOnePow : ℤ) * (P.coeff g : ℤ) else 0) =
        (g.1.negOnePow : ℤ) * (P.coeff g : ℤ) := fun g ↦ by
    split_ifs with hg
    · rfl
    · rw [Finsupp.notMem_support_iff.mp hg, Nat.cast_zero, mul_zero]
  rw [hite g₁, hite g₂] at heuler
  simp only [g₁, g₂, Int.coe_negOnePow_natCast, pow_succ, mul_neg_one] at heuler
  have hfac : (-1 : ℤ) ^ p *
      ((P.coeff ((p : ℤ), (p : ℤ) + 2) : ℤ) -
        (P.coeff (((p + 1 : ℕ) : ℤ), (p : ℤ) + 2) : ℤ)) = 0 := by linarith
  have hsub := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero p (by norm_num))
  omega

/-- **Purity $\iff$ Property $N_p$ equivalence on two-strand curve Betti series** (covering both
Farkas's special and nonspecial conjectures): for a two-strand curve Betti series `P` of length `c`
(`p < c`, with an optional pure row-$3$ tail at `i = c`) whose linear strand is active for
$1 \le i \le p$, whose middle Hilbert numerator vanishes (`(euler P).coeff (p + 2) = 0`), and whose
linear-strand vanishing persists upward from $p + 1$, `IsPureSeries P ↔ HasPropertyNp p P`. -/
theorem isPureSeries_iff_hasPropertyNp_of_two_strand {c p : ℕ} (hpc : p < c) {P : Series}
    (hbound : ∀ m j : ℤ, m < 0 ∨ (c : ℤ) < m → P.coeff (m, j) = 0)
    (hzero : ∀ j : ℤ, j ≠ 0 → P.coeff (0, j) = 0)
    (hmid : ∀ i : ℕ, 1 ≤ i → i < c → ∀ j : ℤ, P.coeff ((i : ℤ), j) ≠ 0 →
      j = (i : ℤ) + 1 ∨ j = (i : ℤ) + 2)
    (hlast : ∀ j₁ j₂ : ℤ, P.coeff ((c : ℤ), j₁) ≠ 0 → P.coeff ((c : ℤ), j₂) ≠ 0 → j₁ = j₂)
    (hlast_supp : ∀ j : ℤ, P.coeff ((c : ℤ), j) ≠ 0 →
      j = (c : ℤ) + 1 ∨ j = (c : ℤ) + 2 ∨ j = (c : ℤ) + 3)
    (hlin : ∀ i : ℕ, 1 ≤ i → i ≤ p → P.coeff ((i : ℤ), (i : ℤ) + 1) ≠ 0)
    (heuler : (euler P).coeff ((p : ℤ) + 2) = 0)
    (hpersist : P.coeff (((p + 1 : ℕ) : ℤ), (p : ℤ) + 2) = 0 →
      ∀ i : ℕ, p + 1 ≤ i → i < c → P.coeff ((i : ℤ), (i : ℤ) + 1) = 0) :
    IsPureSeries P ↔ HasPropertyNp p P := by
  constructor
  · intro hpure i j hip hij
    by_contra hne
    rcases eq_or_ne i 0 with rfl | hi0
    · exact hne (hzero j (by omega))
    · have := hpure (i : ℤ) j ((i : ℤ) + 1) hne (hlin i (Nat.pos_of_ne_zero hi0) hip)
      omega
  · intro hnp m j₁ j₂ h₁ h₂
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp fun hlt ↦ h₁ (hbound m j₁ (Or.inl hlt)))
    have hnc : n ≤ c := Int.ofNat_le.mp (not_lt.mp fun hgt ↦ h₁ (hbound n j₁ (Or.inr hgt)))
    rcases eq_or_ne n 0 with rfl | hn0
    · exact (by_contra fun h ↦ h₁ (hzero j₁ h)).trans (by_contra fun h ↦ h₂ (hzero j₂ h)).symm
    · rcases eq_or_ne n c with rfl | hnc'
      · exact hlast j₁ j₂ h₁ h₂
      · have hnlt : n < c := lt_of_le_of_ne hnc hnc'
        have hj₁ := hmid n (Nat.pos_of_ne_zero hn0) hnlt j₁ h₁
        have hj₂ := hmid n (Nat.pos_of_ne_zero hn0) hnlt j₂ h₂
        rcases le_or_gt n p with hle | hgt
        · exact (hj₁.elim id fun _ ↦ absurd (hnp n j₁ hle (by omega)) h₁).trans
            (hj₂.elim id fun _ ↦ absurd (hnp n j₂ hle (by omega)) h₂).symm
        · have hp2 : P.coeff (((p + 1 : ℕ) : ℤ), (p : ℤ) + 2) = 0 := by
            rw [coeff_succ_eq_coeff_of_euler_eq_zero_of_two_strand hpc hbound hzero hmid
              hlast_supp heuler]
            exact hnp p ((p : ℤ) + 2) le_rfl le_rfl
          have hlin0 := hpersist hp2 n hgt hnlt
          exact (hj₁.elim (fun h ↦ absurd (h ▸ hlin0) h₁) id).trans
            (hj₂.elim (fun h ↦ absurd (h ▸ hlin0) h₂) id).symm

/-- `canonicalGenus7ExpectedSeries` witnesses Farkas's special syzygy conjecture at
$(p, s) = (2, 1)$ ($g = 7$, $d = 12$, $r = 6$). -/
theorem satisfiesFarkasSpecialSyzygy_canonicalGenus7ExpectedSeries :
    SatisfiesFarkasSpecialSyzygy 2 canonicalGenus7ExpectedSeries :=
  ⟨(isPureOfShifts_sum_fin _ _).isPureSeries,
    (satisfiesGreensPropertyNp_canonicalGenus7ExpectedSeries 2).mpr (by decide)⟩

/-- `farkasGenus7Deg14Series` satisfies Farkas's odd-genus nonspecial syzygy criterion at $p = 2$
($g = 7$, $d = 14$, $r = 7$). -/
theorem satisfiesFarkasNonspecialSyzygy_farkasGenus7Deg14Series :
    SatisfiesFarkasNonspecialSyzygy 2 farkasGenus7Deg14Series :=
  ⟨isPureOfShifts_farkasGenus7Deg14Series.isPureSeries, hasPropertyNp_two_farkasGenus7Deg14Series⟩

/-- Explicit pure Betti series `(1, 7, 35, 56, 35, 8)` on shifts `(0, 2, 4, 5, 6, 7)` for a
general genus-$8$, degree-$14$ nonspecial curve in $\mathbb{P}^6$ (Farkas's even-genus nonspecial
case at $p = 1$: $g = 8$, $d = 14$, $r = 6$). -/
noncomputable def farkasGenus8Deg14Series : Series :=
  ∑ u : Fin 6, single ((u : ℤ), (![0, 2, 4, 5, 6, 7] : Fin 6 → ℤ) u)
    ((![1, 7, 35, 56, 35, 8] : Fin 6 → ℕ) u)

/-- Definitional equation for `farkasGenus8Deg14Series`. -/
theorem farkasGenus8Deg14Series_def :
    farkasGenus8Deg14Series =
      ∑ u : Fin 6, single ((u : ℤ), (![0, 2, 4, 5, 6, 7] : Fin 6 → ℤ) u)
        ((![1, 7, 35, 56, 35, 8] : Fin 6 → ℕ) u) := rfl

/-- `farkasGenus8Deg14Series` is pure of shifts `![0, 2, 4, 5, 6, 7]`. -/
theorem isPureOfShifts_farkasGenus8Deg14Series :
    IsPureOfShifts farkasGenus8Deg14Series ![0, 2, 4, 5, 6, 7] :=
  isPureOfShifts_sum_fin _ _

/-- `farkasGenus8Deg14Series` is pure (`IsPureSeries`). -/
theorem isPureSeries_farkasGenus8Deg14Series : IsPureSeries farkasGenus8Deg14Series :=
  isPureOfShifts_farkasGenus8Deg14Series.isPureSeries

/-- `farkasGenus8Deg14Series` satisfies the Minimal Resolution Conjecture. -/
theorem satisfiesMRC_farkasGenus8Deg14Series : SatisfiesMRC farkasGenus8Deg14Series :=
  isPureOfShifts_farkasGenus8Deg14Series.satisfiesMRC (Fin.strictMono_iff_lt_succ.mpr (by decide))

/-- `farkasGenus8Deg14Series` satisfies Green–Lazarsfeld property $N_1$. -/
theorem hasPropertyNp_one_farkasGenus8Deg14Series : HasPropertyNp 1 farkasGenus8Deg14Series := by
  rw [farkasGenus8Deg14Series_def]
  intro i j hi1 hij
  rw [coeff_sum_fin_single]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [coeff_single, Finsupp.single_apply, ite_eq_right_iff]
  intro heq
  obtain ⟨h1, rfl⟩ := Prod.mk.inj heq
  have hu : (u : ℕ) ≤ 1 := Nat.cast_injective h1 ▸ hi1
  have hlt : (![0, 2, 4, 5, 6, 7] : Fin 6 → ℤ) u < (u : ℤ) + 2 :=
    (by decide : ∀ v : Fin 6, (v : ℕ) ≤ 1 → (![0, 2, 4, 5, 6, 7] : Fin 6 → ℤ) v < (v : ℤ) + 2) u hu
  omega

/-- `farkasGenus8Deg14Series` fails Green–Lazarsfeld property $N_2$ (`β_{2, 4} = 35 ≠ 0`). -/
theorem not_hasPropertyNp_two_farkasGenus8Deg14Series :
    ¬ HasPropertyNp 2 farkasGenus8Deg14Series := fun hnp ↦ by
  have h24 := hnp 2 4 le_rfl (by omega)
  rw [farkasGenus8Deg14Series_def, coeff_sum_fin_eq_ite _ _ (by decide) 4] at h24
  simp at h24

/-- `farkasGenus8Deg14Series` satisfies Farkas's nonspecial syzygy criterion at $p = 1$. -/
theorem satisfiesFarkasNonspecialSyzygy_farkasGenus8Deg14Series :
    SatisfiesFarkasNonspecialSyzygy 1 farkasGenus8Deg14Series :=
  ⟨isPureSeries_farkasGenus8Deg14Series, hasPropertyNp_one_farkasGenus8Deg14Series⟩

/-- Perturbed non-pure Betti series with the same Hilbert numerator as `farkasGenus8Deg14Series`:
adding the cancelling Koszul syzygy pair $\beta_{1, 3} = \beta_{2, 3} = 1$. -/
noncomputable def farkasGenus8Deg14PerturbedSeries : Series :=
  farkasGenus8Deg14Series + single (1, 3) 1 + single (2, 3) 1

/-- Definitional equation for `farkasGenus8Deg14PerturbedSeries`. -/
theorem farkasGenus8Deg14PerturbedSeries_def :
    farkasGenus8Deg14PerturbedSeries =
      farkasGenus8Deg14Series + single (1, 3) 1 + single (2, 3) 1 := rfl

/-- `farkasGenus8Deg14PerturbedSeries` has the same Euler characteristic (`euler`) as
`farkasGenus8Deg14Series`. -/
theorem euler_farkasGenus8Deg14PerturbedSeries :
    euler farkasGenus8Deg14PerturbedSeries = euler farkasGenus8Deg14Series :=
  euler_add_adjacent_cancel farkasGenus8Deg14Series 1 3 1

/-- `farkasGenus8Deg14PerturbedSeries` is NOT pure (`β_{1, 2} = 7 ≠ 0` and `β_{1, 3} = 1 ≠ 0`). -/
theorem not_isPureSeries_farkasGenus8Deg14PerturbedSeries :
    ¬ IsPureSeries farkasGenus8Deg14PerturbedSeries := fun hpure ↦ by
  have hbase : farkasGenus8Deg14Series.coeff (1, 2) = 7 := by
    simpa [farkasGenus8Deg14Series_def] using
      coeff_sum_fin_eq_ite (![0, 2, 4, 5, 6, 7] : Fin 6 → ℤ)
        (![1, 7, 35, 56, 35, 8] : Fin 6 → ℕ) (i := 1) (by decide) 2
  have h12 : farkasGenus8Deg14PerturbedSeries.coeff (1, 2) ≠ 0 := by
    rw [farkasGenus8Deg14PerturbedSeries_def, coeff_add, coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hbase]
    simp [coeff_single]
  have h13 : farkasGenus8Deg14PerturbedSeries.coeff (1, 3) ≠ 0 :=
    coeff_add_pair_left_ne_zero farkasGenus8Deg14Series 1 3
  have := hpure 1 2 3 h12 h13
  omega

/-- `farkasGenus8Deg14PerturbedSeries` violates the Minimal Resolution Conjecture. -/
theorem not_satisfiesMRC_farkasGenus8Deg14PerturbedSeries :
    ¬ SatisfiesMRC farkasGenus8Deg14PerturbedSeries := fun hmrc ↦ by
  have := hmrc 3 1 2
    (coeff_add_pair_left_ne_zero farkasGenus8Deg14Series 1 3)
    (coeff_add_pair_right_ne_zero farkasGenus8Deg14Series 1 3)
  omega

/-- `farkasGenus8Deg14PerturbedSeries` fails Green–Lazarsfeld property $N_1$. -/
theorem not_hasPropertyNp_one_farkasGenus8Deg14PerturbedSeries :
    ¬ HasPropertyNp 1 farkasGenus8Deg14PerturbedSeries := fun hnp ↦
  coeff_add_pair_left_ne_zero farkasGenus8Deg14Series 1 3 (hnp 1 3 le_rfl (by omega))

/-- `farkasGenus8Deg14PerturbedSeries` fails Farkas's nonspecial syzygy criterion at $p = 1$. -/
theorem not_satisfiesFarkasNonspecialSyzygy_farkasGenus8Deg14PerturbedSeries :
    ¬ SatisfiesFarkasNonspecialSyzygy 1 farkasGenus8Deg14PerturbedSeries :=
  fun h ↦ not_hasPropertyNp_one_farkasGenus8Deg14PerturbedSeries h.2

end FarkasSyzygyConjectures

end AlgebraicGeometry
