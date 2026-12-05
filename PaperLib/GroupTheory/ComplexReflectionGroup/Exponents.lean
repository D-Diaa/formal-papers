module

public import PaperLib.GroupTheory.ComplexReflectionGroup.Monomial
public import PaperLib.GroupTheory.ComplexReflectionGroup.ShephardTodd
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RepresentationTheory.ReflectingHyperplane

/-!
# Exponents, Coexponents, Duality, Coincidental Groups, and Hyperplane Arrangement Forms

This module develops the exponent and coexponent numerology of irreducible complex reflection
groups across Type $A_m$, the Shephard–Todd imprimitive family $G(de, e, n)$, and all $34$
primitive labels $G_4, \ldots, G_{37}$ (`ShephardToddPrimitive`), proves the exact classifications
of duality and coincidental reflection groups, and formalizes reflecting hyperplanes, defining
linear forms, and homogeneous arrangement product polynomials bridged to
`TauCeti.RepresentationTheory.ReflectingHyperplane`.

## Main declarations

- `ComplexReflectionGroup.degreeFromExponent`,
  `ComplexReflectionGroup.reflectionCountFromExponent`,
  `ComplexReflectionGroup.hyperplaneCountFromCoexponent`,
  `ComplexReflectionGroup.IsDualityData`, `ComplexReflectionGroup.IsArithProgData`,
  `ComplexReflectionGroup.IsCoincidentalData`: fundamental invariant degrees, reflection and
  hyperplane counts, exponent–coexponent duality, arithmetic progressions, and coincidental data.
- `ComplexReflectionGroup.degreeFromExponent_eq_of_arithProg`,
  `ComplexReflectionGroup.reflectionCountFromExponent_eq_of_arithProg`,
  `ComplexReflectionGroup.coexponent_eq_of_isCoincidentalData`,
  `ComplexReflectionGroup.hyperplaneCountFromCoexponent_eq_of_isCoincidentalData`: degree,
  coexponent, and binomial sum formulas for arithmetic-progression and coincidental tuples.
- `ComplexReflectionGroup.typeAExponent`, `ComplexReflectionGroup.typeACoexponent`,
  `ComplexReflectionGroup.isCoincidentalData_typeA`,
  `ComplexReflectionGroup.imprimitiveDegree`, `ComplexReflectionGroup.imprimitiveExponent`,
  `ComplexReflectionGroup.imprimitiveCoexponent`,
  `ComplexReflectionGroup.imprimitive_isDualityData_iff`,
  `ComplexReflectionGroup.imprimitive_isCoincidentalData_iff`: Type $A_m$ and $G(de, e, n)$
  exponents, coexponents, and complete `iff` classifications of duality and coincidentalness.
- `ComplexReflectionGroup.ShephardToddPrimitive.isDualityData_iff`,
  `ComplexReflectionGroup.ShephardToddPrimitive.card_filter_isDualityData`,
  `ComplexReflectionGroup.ShephardToddPrimitive.isCoincidentalData_iff`,
  `ComplexReflectionGroup.ShephardToddPrimitive.card_filter_isCoincidentalData`: classification of
  the $26$ primitive duality groups and $16$ primitive coincidental groups among $G_4, \ldots,
  G_{37}$.
- `Subgroup.IsReflectingHyperplane`, `Subgroup.reflectingHyperplanes`,
  `Subgroup.reflectingHyperplanes_eq_linearRepresentation`,
  `Subgroup.map_mem_reflectingHyperplanes`, `Subgroup.top_notMem_reflectingHyperplanes`: reflecting
  hyperplanes of $G \le \mathrm{GL}_K(V)$, $G$-equivariance, properness, and the `TauCeti` bridge
  to `Representation.reflectingHyperplanes`.
- `ComplexReflectionGroup.IsDefiningLinearForm`, `ComplexReflectionGroup.evalBasis`,
  `ComplexReflectionGroup.linearFormToPoly`, `ComplexReflectionGroup.hyperplaneProductPoly`,
  `ComplexReflectionGroup.isHomogeneous_linearFormToPoly`,
  `ComplexReflectionGroup.evalBasis_linearFormToPoly`,
  `ComplexReflectionGroup.isHomogeneous_hyperplaneProductPoly`,
  `ComplexReflectionGroup.evalBasis_hyperplaneProductPoly`,
  `ComplexReflectionGroup.evalBasis_hyperplaneProductPoly_eq_zero_iff`: defining linear forms,
  basis-coordinate polynomial evaluation, homogeneous linear and arrangement product polynomials,
  and union-of-kernels zero locus over integral domains.
-/

@[expose] public section

namespace ComplexReflectionGroup

section DualityAndCoincidentalNumerology

/-- Fundamental invariant degrees $d_i = e_i + 1$ associated to an exponent tuple
$e : \mathrm{Fin}\, n \to \mathbb{N}$. -/
def degreeFromExponent {n : ℕ} (e : Fin n → ℕ) (i : Fin n) : ℕ := e i + 1

theorem degreeFromExponent_def {n : ℕ} (e : Fin n → ℕ) :
    degreeFromExponent e = fun i ↦ e i + 1 := rfl

@[simp, grind =] theorem degreeFromExponent_apply {n : ℕ} (e : Fin n → ℕ) (i : Fin n) :
    degreeFromExponent e i = e i + 1 := rfl

/-- Sum $N = \sum_{i=0}^{n-1} e_i$ of an exponent tuple $e : \mathrm{Fin}\, n \to \mathbb{N}$. -/
def reflectionCountFromExponent {n : ℕ} (e : Fin n → ℕ) : ℕ := ∑ i : Fin n, e i

@[simp, grind =] theorem reflectionCountFromExponent_eq_sum {n : ℕ} (e : Fin n → ℕ) :
    reflectionCountFromExponent e = ∑ i : Fin n, e i := rfl

/-- Sum $N^* = \sum_{i=0}^{n-1} e^*_i$ of a coexponent tuple
$e^* : \mathrm{Fin}\, n \to \mathbb{N}$. -/
def hyperplaneCountFromCoexponent {n : ℕ} (eStar : Fin n → ℕ) : ℕ := ∑ i : Fin n, eStar i

@[simp, grind =] theorem hyperplaneCountFromCoexponent_eq_sum {n : ℕ} (eStar : Fin n → ℕ) :
    hyperplaneCountFromCoexponent eStar = ∑ i : Fin n, eStar i := rfl

/-- Exponent–coexponent duality for $n$-tuples $e, e^* : \mathrm{Fin}\, n \to \mathbb{N}$:
$n \ge 1$ and $e_i + e^*_{n - 1 - i} = e_{n - 1} + 1$ for all $0 \le i < n$. -/
def IsDualityData {n : ℕ} (e eStar : Fin n → ℕ) : Prop :=
  ∃ hn : 0 < n, ∀ i : Fin n,
    e i + eStar ⟨n - 1 - i.1, by omega⟩ = e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ + 1

@[simp, grind =] theorem isDualityData_iff {n : ℕ} (e eStar : Fin n → ℕ) :
    IsDualityData e eStar ↔
      ∃ hn : 0 < n, ∀ i : Fin n,
        e i + eStar ⟨n - 1 - i.1, by omega⟩ = e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ + 1 := Iff.rfl

/-- Decidability of `IsDualityData` on finite tuples `Fin n → ℕ`. -/
instance instDecidableIsDualityData {n : ℕ} (e eStar : Fin n → ℕ) :
    Decidable (IsDualityData e eStar) := decidable_of_iff' _ (isDualityData_iff e eStar)

/-- Arithmetic-progression predicate on $e : \mathrm{Fin}\, n \to \mathbb{N}$: whenever $n \ge 1$,
there exists $a \in \mathbb{N}$ with $e_i = e_0 + a i$ for all $0 \le i < n$. -/
def IsArithProgData {n : ℕ} (e : Fin n → ℕ) : Prop :=
  ∀ hn : 0 < n, ∃ a : ℕ, ∀ i : Fin n, e i = e ⟨0, hn⟩ + a * i.1

@[simp, grind =] theorem isArithProgData_iff {n : ℕ} (e : Fin n → ℕ) :
    IsArithProgData e ↔ ∀ hn : 0 < n, ∃ a : ℕ, ∀ i : Fin n, e i = e ⟨0, hn⟩ + a * i.1 := Iff.rfl

/-- Quantifier-free characterization of `IsArithProgData` via the consecutive difference
$e_1 - e_0$ when $n \ge 2$. -/
theorem isArithProgData_iff_sub {n : ℕ} (e : Fin n → ℕ) :
    IsArithProgData e ↔
      ∀ h2 : 2 ≤ n, e ⟨0, by omega⟩ ≤ e ⟨1, by omega⟩ ∧
        ∀ i : Fin n, e i = e ⟨0, by omega⟩ + (e ⟨1, by omega⟩ - e ⟨0, by omega⟩) * i.1 := by
  refine ⟨fun h h2 ↦ ?_, fun h hn ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h (by omega)
    have h1 := ha ⟨1, by omega⟩; simp only [mul_one] at h1
    exact ⟨by omega, fun i ↦ by rw [show e ⟨1, by omega⟩ - e ⟨0, by omega⟩ = a by omega, ha i]⟩
  · by_cases h2 : 2 ≤ n
    · exact ⟨e ⟨1, by omega⟩ - e ⟨0, by omega⟩, (h h2).2⟩
    · refine ⟨0, fun i ↦ ?_⟩
      obtain rfl : i = ⟨0, hn⟩ := Fin.ext (by omega); simp

/-- Decidability of `IsArithProgData` via `isArithProgData_iff_sub`. -/
instance instDecidableIsArithProgData {n : ℕ} (e : Fin n → ℕ) :
    Decidable (IsArithProgData e) := decidable_of_iff' _ (isArithProgData_iff_sub e)

/-- Coincidental exponent–coexponent data: $(e, e^*)$ satisfies exponent–coexponent duality,
$e^*_0 = 1$ whenever $n \ge 1$, and $e$ forms an arithmetic progression. -/
def IsCoincidentalData {n : ℕ} (e eStar : Fin n → ℕ) : Prop :=
  IsDualityData e eStar ∧ (∀ hn : 0 < n, eStar ⟨0, hn⟩ = 1) ∧ IsArithProgData e

@[simp, grind =] theorem isCoincidentalData_iff {n : ℕ} (e eStar : Fin n → ℕ) :
    IsCoincidentalData e eStar ↔
      IsDualityData e eStar ∧ (∀ hn : 0 < n, eStar ⟨0, hn⟩ = 1) ∧ IsArithProgData e := Iff.rfl

/-- Decidability of `IsCoincidentalData` on finite tuples `Fin n → ℕ`. -/
instance instDecidableIsCoincidentalData {n : ℕ} (e eStar : Fin n → ℕ) :
    Decidable (IsCoincidentalData e eStar) := decidable_of_iff' _ (isCoincidentalData_iff e eStar)

/-- Every coincidental pair satisfies exponent–coexponent duality. -/
theorem IsCoincidentalData.isDualityData {n : ℕ} {e eStar : Fin n → ℕ}
    (h : IsCoincidentalData e eStar) : IsDualityData e eStar := h.1

/-- Every coincidental pair has initial coexponent $e^*_0 = 1$ when $0 < n$. -/
theorem IsCoincidentalData.coexponent_zero {n : ℕ} {e eStar : Fin n → ℕ}
    (h : IsCoincidentalData e eStar) (hn : 0 < n) : eStar ⟨0, hn⟩ = 1 := h.2.1 hn

/-- Every coincidental pair has arithmetic-progression exponents. -/
theorem IsCoincidentalData.isArithProgData {n : ℕ} {e eStar : Fin n → ℕ}
    (h : IsCoincidentalData e eStar) : IsArithProgData e := h.2.2

/-- If $e_i = e_0 + a i$ for all $0 \le i < n$ ($0 < n$), then the associated invariant degrees
satisfy $d_i = e_0 + 1 + a i$. -/
theorem degreeFromExponent_eq_of_arithProg {n : ℕ} {e : Fin n → ℕ} (hn : 0 < n) {a : ℕ}
    (ha : ∀ i : Fin n, e i = e ⟨0, hn⟩ + a * i.1) (i : Fin n) :
    degreeFromExponent e i = e ⟨0, hn⟩ + 1 + a * i.1 := by
  rw [degreeFromExponent_apply, ha i]; omega

/-- If $e_i = e_0 + a i$ for all $0 \le i < n$ ($0 < n$), then the exponent sum satisfies
$N = n e_0 + a \binom{n}{2}$. -/
theorem reflectionCountFromExponent_eq_of_arithProg {n : ℕ} {e : Fin n → ℕ} (hn : 0 < n) {a : ℕ}
    (ha : ∀ i : Fin n, e i = e ⟨0, hn⟩ + a * i.1) :
    reflectionCountFromExponent e = n * e ⟨0, hn⟩ + a * n.choose 2 := by
  have hsum_idx : (∑ i : Fin n, i.1) = n.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range fun k ↦ k, Finset.sum_range_id, Nat.choose_two_right]
  calc
    reflectionCountFromExponent e = ∑ i : Fin n, (e ⟨0, hn⟩ + a * i.1) :=
      Finset.sum_congr rfl fun i _ ↦ ha i
    _ = (∑ _ : Fin n, e ⟨0, hn⟩) + ∑ i : Fin n, a * i.1 := Finset.sum_add_distrib
    _ = n * e ⟨0, hn⟩ + a * n.choose 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum,
        hsum_idx]

/-- If $(e, e^*)$ is coincidental and $e_i = e_0 + a i$ for all $0 \le i < n$ ($0 < n$), then
$e^*_i = 1 + a i$ for all $0 \le i < n$. -/
theorem coexponent_eq_of_isCoincidentalData {n : ℕ} {e eStar : Fin n → ℕ}
    (hC : IsCoincidentalData e eStar) (hn : 0 < n) {a : ℕ}
    (ha : ∀ i : Fin n, e i = e ⟨0, hn⟩ + a * i.1) (i : Fin n) :
    eStar i = 1 + a * i.1 := by
  obtain ⟨_, hdual⟩ := hC.1
  let j : Fin n := ⟨n - 1 - i.1, by omega⟩
  have hdj := hdual j
  have hj_rev : (⟨n - 1 - j.1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [j]; omega)
  rw [hj_rev, ha j, ha ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩] at hdj
  dsimp only at hdj
  have hj_mul : a * j.1 + a * i.1 = a * (n - 1) := by
    rw [← mul_add]; exact congr_arg (a * ·) (by dsimp [j]; omega)
  omega

/-- If $(e, e^*)$ is coincidental and $e_i = e_0 + a i$ for all $0 \le i < n$ ($0 < n$), then
the coexponent sum satisfies $N^* = n + a \binom{n}{2}$. -/
theorem hyperplaneCountFromCoexponent_eq_of_isCoincidentalData {n : ℕ} {e eStar : Fin n → ℕ}
    (hC : IsCoincidentalData e eStar) (hn : 0 < n) {a : ℕ}
    (ha : ∀ i : Fin n, e i = e ⟨0, hn⟩ + a * i.1) :
    hyperplaneCountFromCoexponent eStar = n + a * n.choose 2 := by
  have heStar := coexponent_eq_of_isCoincidentalData hC hn ha
  have hsum_idx : (∑ i : Fin n, i.1) = n.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range fun k ↦ k, Finset.sum_range_id, Nat.choose_two_right]
  calc
    hyperplaneCountFromCoexponent eStar = ∑ i : Fin n, (1 + a * i.1) :=
      Finset.sum_congr rfl fun i _ ↦ heStar i
    _ = (∑ _ : Fin n, 1) + ∑ i : Fin n, a * i.1 := Finset.sum_add_distrib
    _ = n + a * n.choose 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
        ← Finset.mul_sum, hsum_idx]

/-- The $3$-tuple `![1, 5, 7]` does not form an arithmetic progression. -/
theorem not_isArithProgData_one_five_seven : ¬ IsArithProgData ![1, 5, 7] := by decide

/-- The $2$-tuple pair `(![5, 7], ![1, 11])` (realized by $G_{12}$) fails exponent–coexponent
duality. -/
theorem not_isDualityData_five_seven_one_eleven : ¬ IsDualityData ![5, 7] ![1, 11] := by decide

/-- The $3$-tuple pair `(![3, 5, 13], ![1, 9, 11])` (realized by $G_{24}$) satisfies
exponent–coexponent duality with initial coexponent $e^*_0 = 1$ while failing coincidentalness. -/
theorem isDualityData_and_not_isCoincidentalData_three_five_thirteen :
    IsDualityData ![3, 5, 13] ![1, 9, 11] ∧
      (![1, 9, 11] : Fin 3 → ℕ) 0 = 1 ∧
      ¬ IsCoincidentalData ![3, 5, 13] ![1, 9, 11] := by decide

/-- Nontrivial positive witness for `IsArithProgData` on `Fin 3 → ℕ`. -/
theorem exists_isArithProgData : ∃ e : Fin 3 → ℕ, Function.Injective e ∧ IsArithProgData e :=
  ⟨![1, 3, 5], by decide⟩

/-- Nontrivial negative witness for `IsArithProgData` on `Fin 3 → ℕ`. -/
theorem exists_not_isArithProgData : ∃ e : Fin 3 → ℕ, ¬ IsArithProgData e :=
  ⟨![1, 5, 7], not_isArithProgData_one_five_seven⟩

/-- Nontrivial positive witness for `IsDualityData` on `Fin 2 → ℕ`. -/
theorem exists_isDualityData : ∃ e eStar : Fin 2 → ℕ, IsDualityData e eStar :=
  ⟨![3, 5], ![1, 3], by decide⟩

/-- Nontrivial negative witness for `IsDualityData` on `Fin 2 → ℕ`. -/
theorem exists_not_isDualityData : ∃ e eStar : Fin 2 → ℕ, ¬ IsDualityData e eStar :=
  ⟨![5, 7], ![1, 11], not_isDualityData_five_seven_one_eleven⟩

/-- Nontrivial positive witness for `IsCoincidentalData` on `Fin 3 → ℕ`. -/
theorem exists_isCoincidentalData : ∃ e eStar : Fin 3 → ℕ, IsCoincidentalData e eStar :=
  ⟨![1, 5, 9], ![1, 5, 9], by decide⟩

/-- Nontrivial separation witness showing `IsCoincidentalData` is strictly stronger than
`IsDualityData` even when $e^*_0 = 1$. -/
theorem exists_isDualityData_and_not_isCoincidentalData :
    ∃ e eStar : Fin 3 → ℕ,
      IsDualityData e eStar ∧ eStar 0 = 1 ∧ ¬ IsCoincidentalData e eStar :=
  ⟨![3, 5, 13], ![1, 9, 11], isDualityData_and_not_isCoincidentalData_three_five_thirteen⟩

end DualityAndCoincidentalNumerology

section TypeAAndImprimitiveNumerology

/-- Exponents $e_i(A_m) = i + 1$ ($0 \le i < m$) of the Type $A_m$ reflection group. -/
def typeAExponent (m : ℕ) (i : Fin m) : ℕ := i.1 + 1

theorem typeAExponent_def (m : ℕ) : typeAExponent m = fun i ↦ i.1 + 1 := rfl

@[simp, grind =] theorem typeAExponent_apply (m : ℕ) (i : Fin m) :
    typeAExponent m i = i.1 + 1 := rfl

/-- Coexponents $e^*_i(A_m) = i + 1$ ($0 \le i < m$) of the Type $A_m$ reflection group. -/
def typeACoexponent (m : ℕ) (i : Fin m) : ℕ := i.1 + 1

theorem typeACoexponent_def (m : ℕ) : typeACoexponent m = fun i ↦ i.1 + 1 := rfl

@[simp, grind =] theorem typeACoexponent_apply (m : ℕ) (i : Fin m) :
    typeACoexponent m i = i.1 + 1 := rfl

/-- For $m \ge 1$, the Type $A_m$ pair `(typeAExponent m, typeACoexponent m)` is coincidental
with gap $a = 1$ and initial exponent $e_0 = 1$. -/
theorem isCoincidentalData_typeA {m : ℕ} (hm : 1 ≤ m) :
    IsCoincidentalData (typeAExponent m) (typeACoexponent m) := by
  refine ⟨⟨hm, fun i ↦ ?_⟩, fun _ ↦ rfl, fun _ ↦ ⟨1, fun i ↦ ?_⟩⟩
  · simp only [typeAExponent_apply, typeACoexponent_apply]; omega
  · simp only [typeAExponent_apply]; omega

/-- Nondecreasingly sorted fundamental invariant degrees $d_i(d, e, n)$ of the monomial group
$G(de, e, n)$ ($0 \le i < n$), with $p = \lfloor (n - 1) / e \rfloor$ (extended totally to all
$d, e, n \in \mathbb{N}$ via natural floor division and truncating subtraction). -/
def imprimitiveDegree (d e n : ℕ) (i : Fin n) : ℕ :=
  let p := (n - 1) / e
  if i.1 < p then (i.1 + 1) * (d * e)
  else if i.1 = p then d * n
  else i.1 * (d * e)

theorem imprimitiveDegree_def (d e n : ℕ) :
    imprimitiveDegree d e n = fun i ↦
      let p := (n - 1) / e
      if i.1 < p then (i.1 + 1) * (d * e)
      else if i.1 = p then d * n
      else i.1 * (d * e) := rfl

@[simp, grind =] theorem imprimitiveDegree_apply (d e n : ℕ) (i : Fin n) :
    imprimitiveDegree d e n i =
      if i.1 < (n - 1) / e then (i.1 + 1) * (d * e)
      else if i.1 = (n - 1) / e then d * n
      else i.1 * (d * e) := rfl

/-- For $1 \le d$ and $1 \le e$, every degree `imprimitiveDegree d e n i` is at least $1$. -/
theorem one_le_imprimitiveDegree {d e n : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (i : Fin n) :
    1 ≤ imprimitiveDegree d e n i := by
  rw [imprimitiveDegree_apply]
  have hp0 : 0 ≤ (n - 1) / e := Nat.zero_le _
  split_ifs with h1 h2
  · exact Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hd he)
  · exact Nat.mul_pos hd (Nat.pos_of_ne_zero fun hn0 ↦ Fin.elim0 (hn0 ▸ i))
  · exact Nat.mul_pos (by omega) (Nat.mul_pos hd he)

/-- Nondecreasingly sorted exponents $e_i(d, e, n) = d_i(d, e, n) - 1$ of the monomial group
$G(de, e, n)$ ($0 \le i < n$). -/
def imprimitiveExponent (d e n : ℕ) (i : Fin n) : ℕ := imprimitiveDegree d e n i - 1

theorem imprimitiveExponent_def (d e n : ℕ) :
    imprimitiveExponent d e n = fun i ↦ imprimitiveDegree d e n i - 1 := rfl

@[simp, grind =] theorem imprimitiveExponent_apply (d e n : ℕ) (i : Fin n) :
    imprimitiveExponent d e n i = imprimitiveDegree d e n i - 1 := rfl

/-- Guarded inverse of natural subtraction: for $1 \le d$ and $1 \le e$,
`imprimitiveExponent d e n i + 1 = imprimitiveDegree d e n i`. -/
theorem imprimitiveExponent_add_one {d e n : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (i : Fin n) :
    imprimitiveExponent d e n i + 1 = imprimitiveDegree d e n i :=
  Nat.sub_add_cancel (one_le_imprimitiveDegree hd he i)

/-- For $1 \le d$ and $1 \le e$, `degreeFromExponent` recovers `imprimitiveDegree` from
`imprimitiveExponent`. -/
theorem degreeFromExponent_imprimitiveExponent {d e n : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    degreeFromExponent (imprimitiveExponent d e n) = imprimitiveDegree d e n :=
  funext fun i ↦ imprimitiveExponent_add_one hd he i

/-- Nondecreasingly sorted coexponents $e^*_i(d, e, n)$ of the monomial group $G(de, e, n)$
($0 \le i < n$), equal to $1 + i d e$ when $d \ge 2$ and sorted from
$\{1 + k e \mid 0 \le k \le n - 2\} \cup \{(n - 1)(e - 1)\}$ via $q = (n - 1) - \lfloor (n - 1) /
e \rfloor$ when $d < 2$. -/
def imprimitiveCoexponent (d e n : ℕ) (i : Fin n) : ℕ :=
  if 2 ≤ d then 1 + i.1 * (d * e)
  else
    let q := (n - 1) - (n - 1) / e
    if i.1 < q then 1 + i.1 * e
    else if i.1 = q then (n - 1) * (e - 1)
    else 1 + (i.1 - 1) * e

theorem imprimitiveCoexponent_def (d e n : ℕ) :
    imprimitiveCoexponent d e n = fun i ↦
      if 2 ≤ d then 1 + i.1 * (d * e)
      else
        let q := (n - 1) - (n - 1) / e
        if i.1 < q then 1 + i.1 * e
        else if i.1 = q then (n - 1) * (e - 1)
        else 1 + (i.1 - 1) * e := rfl

@[simp, grind =] theorem imprimitiveCoexponent_of_two_le {d e n : ℕ} (hd : 2 ≤ d) (i : Fin n) :
    imprimitiveCoexponent d e n i = 1 + i.1 * (d * e) := by simp [imprimitiveCoexponent, hd]

@[simp, grind =] theorem imprimitiveCoexponent_of_lt_two {d e n : ℕ} (hd : d < 2) (i : Fin n) :
    imprimitiveCoexponent d e n i =
      if i.1 < (n - 1) - (n - 1) / e then 1 + i.1 * e
      else if i.1 = (n - 1) - (n - 1) / e then (n - 1) * (e - 1)
      else 1 + (i.1 - 1) * e := by
  have hnot : ¬ 2 ≤ d := by omega
  simp [imprimitiveCoexponent, hnot]

/-- At $e = 1$, the invariant degrees of $G(d, 1, n)$ satisfy $d_i(d, 1, n) = (i + 1) d$. -/
@[grind =] theorem imprimitiveDegree_one (d n : ℕ) (i : Fin n) :
    imprimitiveDegree d 1 n i = (i.1 + 1) * d := by
  simp only [imprimitiveDegree_apply, Nat.div_one, mul_one]
  split_ifs with h1 h2
  · rfl
  · rw [show i.1 + 1 = n by omega, Nat.mul_comm]
  · omega

/-- At $e = 1$, the exponents of $G(d, 1, n)$ satisfy $e_i(d, 1, n) = (i + 1) d - 1$. -/
@[grind =] theorem imprimitiveExponent_one (d n : ℕ) (i : Fin n) :
    imprimitiveExponent d 1 n i = (i.1 + 1) * d - 1 := by
  rw [imprimitiveExponent_apply, imprimitiveDegree_one]

/-- At $e = 1$ with $2 \le d$, the coexponents of $G(d, 1, n)$ satisfy
$e^*_i(d, 1, n) = 1 + i d$. -/
theorem imprimitiveCoexponent_one {d n : ℕ} (hd : 2 ≤ d) (i : Fin n) :
    imprimitiveCoexponent d 1 n i = 1 + i.1 * d := by
  simp [imprimitiveCoexponent_of_two_le hd]

/-- For $2 \le d$ and $1 \le n$, `(imprimitiveExponent d 1 n, imprimitiveCoexponent d 1 n)` is
coincidental with gap $a = d$. -/
theorem isCoincidentalData_imprimitive_one {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    IsCoincidentalData (imprimitiveExponent d 1 n) (imprimitiveCoexponent d 1 n) := by
  refine ⟨⟨hn, fun i ↦ ?_⟩, fun _ ↦ ?_, fun _ ↦ ⟨d, fun i ↦ ?_⟩⟩
  · rw [imprimitiveExponent_one, imprimitiveCoexponent_one hd, imprimitiveExponent_one]
    have hmul : (i.1 + 1) * d + (n - 1 - i.1) * d = n * d := by
      rw [← add_mul]; exact congr_arg (· * d) (by omega)
    have hlast : (n - 1 + 1) * d = n * d := congr_arg (· * d) (by omega)
    have hpos1 : 1 ≤ (i.1 + 1) * d := Nat.mul_pos (Nat.succ_pos _) (by omega)
    have hpos2 : 1 ≤ n * d := Nat.mul_pos hn (by omega)
    dsimp only; omega
  · rw [imprimitiveCoexponent_one hd]; simp
  · rw [imprimitiveExponent_one, imprimitiveExponent_one]
    dsimp only
    rw [Nat.zero_add, Nat.one_mul, show (i.1 + 1) * d = d + d * i.1 by ring]
    omega

private lemma isDualityData_imprimitive_one_left {e n : ℕ} (hn : 2 ≤ n) (he : 2 ≤ e) :
    IsDualityData (imprimitiveExponent 1 e n) (imprimitiveCoexponent 1 e n) := by
  have hn0 : 0 < n := by omega
  have hlt2 : (1 : ℕ) < 2 := by decide
  have hp_lt : (n - 1) / e < n - 1 := Nat.div_lt_self (by omega) he
  have hdeg_pos : ∀ i : Fin n, 1 ≤ imprimitiveDegree 1 e n i :=
    one_le_imprimitiveDegree le_rfl (by omega)
  have hlast : imprimitiveExponent 1 e n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ + 1 =
      (n - 1) * e := by
    rw [imprimitiveExponent_add_one le_rfl (by omega), imprimitiveDegree_apply, one_mul]
    dsimp only; split_ifs <;> omega
  refine ⟨hn0, fun i ↦ ?_⟩
  rw [hlast]
  have hge1 := hdeg_pos i
  suffices hsum : imprimitiveDegree 1 e n i +
      imprimitiveCoexponent 1 e n ⟨n - 1 - i.1, by omega⟩ = (n - 1) * e + 1 by
    rw [imprimitiveExponent_apply]; omega
  simp only [imprimitiveDegree_apply, imprimitiveCoexponent_of_lt_two hlt2, one_mul]
  split_ifs
  · omega
  · omega
  · calc
      (i.1 + 1) * e + (1 + (n - 1 - i.1 - 1) * e)
        = ((i.1 + 1) + (n - 1 - i.1 - 1)) * e + 1 := by ring
      _ = (n - 1) * e + 1 := by congr 2; omega
  · omega
  · have hmul : (n - 1) * e = (n - 1) * (e - 1) + (n - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega]
      ring
    omega
  · omega
  · calc
      i.1 * e + (1 + (n - 1 - i.1) * e) = (i.1 + (n - 1 - i.1)) * e + 1 := by ring
      _ = (n - 1) * e + 1 := by congr 2; omega
  · omega
  · omega

/-- Classification of exponent–coexponent duality in the monomial family $G(de, e, n)$
($1 \le d$, $1 \le e$, $2 \le n$, $2 \le d e$): `(imprimitiveExponent d e n,
imprimitiveCoexponent d e n)` satisfies `IsDualityData` if and only if $d = 1$ or $e = 1$. -/
theorem imprimitive_isDualityData_iff {d e n : ℕ}
    (hd : 1 ≤ d) (he : 1 ≤ e) (hn : 2 ≤ n) (hde : 2 ≤ d * e) :
    IsDualityData (imprimitiveExponent d e n) (imprimitiveCoexponent d e n) ↔ d = 1 ∨ e = 1 := by
  have hn0 : 0 < n := by omega
  constructor
  · intro ⟨_, hdual⟩
    by_contra hne
    have hd2 : 2 ≤ d := by omega
    have he2 : 2 ≤ e := by omega
    have h0 := hdual ⟨0, hn0⟩
    have hp_lt : (n - 1) / e < n - 1 := Nat.div_lt_self (by omega) he2
    have hlast : imprimitiveExponent d e n ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ + 1 =
        (n - 1) * (d * e) := by
      rw [imprimitiveExponent_add_one hd he, imprimitiveDegree_apply]
      dsimp only; split_ifs <;> omega
    have hco_last : imprimitiveCoexponent d e n ⟨n - 1 - 0, by omega⟩ =
        1 + (n - 1) * (d * e) := by
      rw [imprimitiveCoexponent_of_two_le hd2]; simp
    dsimp only at h0
    rw [hco_last, hlast] at h0; omega
  · rintro (rfl | rfl)
    · exact isDualityData_imprimitive_one_left hn (by simpa using hde)
    · exact (isCoincidentalData_imprimitive_one (by simpa using hde) hn0).1

/-- Classification of coincidental numerology in the irreducible monomial family $G(de, e, n)$
($1 \le d$, $1 \le e$, $2 \le n$, $2 \le d e$, $(d e, e, n) \neq (2, 2, 2)$):
`(imprimitiveExponent d e n, imprimitiveCoexponent d e n)` satisfies `IsCoincidentalData` if and
only if $e = 1$, $(d, e, n) = (1, 2, 3)$, or $(d, n) = (1, 2)$ with $3 \le e$. -/
theorem imprimitive_isCoincidentalData_iff {d e n : ℕ}
    (hd : 1 ≤ d) (he : 1 ≤ e) (hn : 2 ≤ n) (hde : 2 ≤ d * e)
    (hne222 : (d * e, e, n) ≠ (2, 2, 2)) :
    IsCoincidentalData (imprimitiveExponent d e n) (imprimitiveCoexponent d e n) ↔
      e = 1 ∨ (d = 1 ∧ e = 2 ∧ n = 3) ∨ (d = 1 ∧ 3 ≤ e ∧ n = 2) := by
  have hn0 : 0 < n := by omega
  constructor
  · intro hC
    rcases (imprimitive_isDualityData_iff hd he hn hde).mp hC.1 with rfl | rfl
    · right
      have he2 : 2 ≤ e := by simpa using hde
      by_cases hn2 : n = 2
      · right
        have he_ne2 : e ≠ 2 := fun he_eq ↦ hne222 (by simp [he_eq, hn2])
        exact ⟨rfl, by omega, hn2⟩
      · left
        have hn3_le : 3 ≤ n := by omega
        obtain ⟨a, ha⟩ := hC.2.2 hn0
        obtain ⟨p, hp_def⟩ : ∃ p : ℕ, (n - 1) / e = p := ⟨(n - 1) / e, rfl⟩
        have hp_lt : p < n - 1 := hp_def ▸ Nat.div_lt_self (by omega) he2
        have hdeg_eq : ∀ k (hk : k < n), imprimitiveDegree 1 e n ⟨k, hk⟩ =
            if k < p then (k + 1) * e else if k = p then n else k * e := by
          intro k hk; simp [imprimitiveDegree_apply, hp_def]
        have hd_ap : ∀ k (hk : k < n),
            imprimitiveDegree 1 e n ⟨k, hk⟩ = imprimitiveDegree 1 e n ⟨0, hn0⟩ + a * k := by
          intro k hk
          have hk_exp := ha ⟨k, hk⟩
          have h1 := one_le_imprimitiveDegree le_rfl he ⟨k, hk⟩
          have h0 := one_le_imprimitiveDegree le_rfl he ⟨0, hn0⟩
          rw [imprimitiveExponent_apply, imprimitiveExponent_apply] at hk_exp
          dsimp only at hk_exp; omega
        have hd_last : imprimitiveDegree 1 e n ⟨n - 1, by omega⟩ = (n - 1) * e := by
          rw [hdeg_eq]; split_ifs <;> omega
        by_cases hp0 : p = 0
        · have hd0 : imprimitiveDegree 1 e n ⟨0, hn0⟩ = n := by rw [hdeg_eq]; simp [hp0]
          have hd1 : imprimitiveDegree 1 e n ⟨1, by omega⟩ = e := by rw [hdeg_eq]; simp [hp0]
          have hd2 : imprimitiveDegree 1 e n ⟨2, by omega⟩ = 2 * e := by rw [hdeg_eq]; simp [hp0]
          have hap1 := hd_ap 1 (by omega); have hap2 := hd_ap 2 (by omega)
          rw [hd0, hd1] at hap1; rw [hd0, hd2] at hap2; omega
        · have hp1 : 1 ≤ p := by omega
          have hd0 : imprimitiveDegree 1 e n ⟨0, hn0⟩ = e := by rw [hdeg_eq]; split_ifs <;> omega
          have hap_last := hd_ap (n - 1) (by omega); rw [hd_last, hd0] at hap_last
          have hdp : imprimitiveDegree 1 e n ⟨p, by omega⟩ = n := by
            rw [hdeg_eq]; split_ifs <;> omega
          have hap_p := hd_ap p (by omega); rw [hdp, hd0] at hap_p
          by_cases hp_ge2 : 2 ≤ p
          · have hd1 : imprimitiveDegree 1 e n ⟨1, by omega⟩ = 2 * e := by
              rw [hdeg_eq]; split_ifs <;> omega
            have hap1 := hd_ap 1 (by omega); rw [hd1, hd0] at hap1
            have ha_eq : a = e := by omega
            rw [ha_eq] at hap_last
            have hlin : (n - 1) * e = e + (n - 1) * e := by linear_combination hap_last
            omega
          · have hp_eq1 : p = 1 := by omega
            by_cases hn3 : n = 3
            · subst hn3
              have hdiv : 2 / e = 1 := hp_def.trans hp_eq1
              have he_le2 : e ≤ 2 := by
                by_contra hgt
                have h0 : 2 / e = 0 := Nat.div_eq_of_lt (by omega)
                omega
              exact ⟨rfl, by omega, rfl⟩
            · have hn4 : 4 ≤ n := by omega
              have hd2 : imprimitiveDegree 1 e n ⟨2, by omega⟩ = 2 * e := by
                rw [hdeg_eq]; split_ifs <;> omega
              have hap2 := hd_ap 2 (by omega); rw [hd2, hd0] at hap2
              have he_eq : e = 2 * a := by omega
              rw [hp_eq1, mul_one] at hap_p
              have hn_eq : n = 3 * a := by omega
              have ha_pos : 1 ≤ a := by omega
              rw [he_eq, hn_eq] at hap_last
              have hquad : (3 * a - 1) * 2 = 2 + (3 * a - 1) := by
                apply Nat.eq_of_mul_eq_mul_right ha_pos
                calc
                  (3 * a - 1) * 2 * a = (3 * a - 1) * (2 * a) := by ring
                  _ = 2 * a + a * (3 * a - 1) := hap_last
                  _ = (2 + (3 * a - 1)) * a := by ring
              omega
    · exact Or.inl rfl
  · rintro (rfl | ⟨rfl, rfl, rfl⟩ | ⟨rfl, he3, rfl⟩)
    · exact isCoincidentalData_imprimitive_one (by simpa using hde) hn0
    · decide
    · have hp0 : (2 - 1) / e = 0 := Nat.div_eq_of_lt (by omega)
      refine ⟨isDualityData_imprimitive_one_left (by decide) (by omega), fun _ ↦ ?_,
        fun _ ↦ ⟨e - 2, fun i ↦ ?_⟩⟩
      · simp [hp0]
      · fin_cases i
        · simp [imprimitiveExponent_apply, imprimitiveDegree_apply, hp0]
        · simp [imprimitiveExponent_apply, imprimitiveDegree_apply, hp0]
          omega

/-- Sharpness witness for `(d * e, e, n) ≠ (2, 2, 2)` in `imprimitive_isCoincidentalData_iff`:
at `(d, e, n) = (1, 2, 2)` (reducible $G(2, 2, 2) \cong C_2 \times C_2$), the tuple pair
`(![1, 1], ![1, 1])` satisfies `IsCoincidentalData` outside the irreducible branches. -/
theorem isCoincidentalData_imprimitive_one_two_two :
    IsCoincidentalData (imprimitiveExponent 1 2 2) (imprimitiveCoexponent 1 2 2) := by decide

end TypeAAndImprimitiveNumerology

section PrimitiveDualityAndCoincidental

namespace ShephardToddPrimitive

/-- For every primitive label $g \in \mathcal{P}_{\mathrm{ST}}$, `degreeFromExponent g.exponents`
equals `g.degrees`. -/
@[simp, grind =] theorem degreeFromExponent_exponents (g : ShephardToddPrimitive) :
    degreeFromExponent g.exponents = g.degrees := funext g.exponents_add_one

/-- For every primitive label $g \in \mathcal{P}_{\mathrm{ST}}$,
`reflectionCountFromExponent g.exponents` equals $\sum_{(n_j, k_j)} n_j (k_j - 1)$. -/
theorem reflectionCountFromExponent_exponents (g : ShephardToddPrimitive) :
    reflectionCountFromExponent g.exponents =
      (g.reflectionType.map fun p ↦ p.1 * (p.2 - 1)).sum :=
  g.sum_exponents_eq_reflectionCount

/-- For every primitive label $g \in \mathcal{P}_{\mathrm{ST}}$,
`hyperplaneCountFromCoexponent g.coexponents` equals $\sum_{(n_j, k_j)} n_j$. -/
theorem hyperplaneCountFromCoexponent_coexponents (g : ShephardToddPrimitive) :
    hyperplaneCountFromCoexponent g.coexponents = (g.reflectionType.map Prod.fst).sum :=
  g.sum_coexponents_eq_hyperplaneCount

/-- Among the $34$ Shephard–Todd primitive labels, `(g.exponents, g.coexponents)` satisfies
exponent–coexponent duality if and only if
$g \notin \{G_7, G_{11}, G_{12}, G_{13}, G_{15}, G_{19}, G_{22}, G_{31}\}$. -/
theorem isDualityData_iff (g : ShephardToddPrimitive) :
    IsDualityData g.exponents g.coexponents ↔
      g ∉ ({.G7, .G11, .G12, .G13, .G15, .G19, .G22, .G31} : Finset ShephardToddPrimitive) := by
  cases g <;> decide

/-- Exactly $26$ of the $34$ Shephard–Todd primitive labels satisfy exponent–coexponent duality. -/
theorem card_filter_isDualityData :
    (Finset.univ.filter fun g : ShephardToddPrimitive ↦
      IsDualityData g.exponents g.coexponents).card = 26 := by decide

/-- Among the $34$ Shephard–Todd primitive labels, `(g.exponents, g.coexponents)` is coincidental
if and only if $g \in \{G_4, G_5, G_6, G_8, G_9, G_{10}, G_{14}, G_{16}, G_{17}, G_{18}, G_{20},
G_{21}, G_{23}, G_{25}, G_{26}, G_{32}\}$. -/
theorem isCoincidentalData_iff (g : ShephardToddPrimitive) :
    IsCoincidentalData g.exponents g.coexponents ↔
      g ∈ ({.G4, .G5, .G6, .G8, .G9, .G10, .G14, .G16, .G17, .G18, .G20, .G21,
            .G23, .G25, .G26, .G32} : Finset ShephardToddPrimitive) := by
  cases g <;> decide

/-- Exactly $16$ of the $34$ Shephard–Todd primitive labels are coincidental. -/
theorem card_filter_isCoincidentalData :
    (Finset.univ.filter fun g : ShephardToddPrimitive ↦
      IsCoincidentalData g.exponents g.coexponents).card = 16 := by decide

end ShephardToddPrimitive

end PrimitiveDualityAndCoincidental

end ComplexReflectionGroup

namespace Subgroup

section ReflectingHyperplanesDivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A submodule $W \le V$ is a *reflecting hyperplane* of $G \le \mathrm{GL}_K(V)$ if $W = V^s$
for some linear reflection $s \in \mathcal{R}(G)$. -/
def IsReflectingHyperplane (G : Subgroup (V ≃ₗ[K] V)) (W : Submodule K V) : Prop :=
  ∃ s ∈ G.reflections, (s : V →ₗ[K] V).fixedSubmodule = W

@[simp, grind =] theorem isReflectingHyperplane_iff {G : Subgroup (V ≃ₗ[K] V)}
    {W : Submodule K V} :
    G.IsReflectingHyperplane W ↔ ∃ s ∈ G.reflections, (s : V →ₗ[K] V).fixedSubmodule = W := Iff.rfl

/-- The set $\mathcal{A}(G)$ of reflecting hyperplanes of $G \le \mathrm{GL}_K(V)$. -/
def reflectingHyperplanes (G : Subgroup (V ≃ₗ[K] V)) : Set (Submodule K V) :=
  {W | G.IsReflectingHyperplane W}

theorem reflectingHyperplanes_def (G : Subgroup (V ≃ₗ[K] V)) :
    G.reflectingHyperplanes = {W | G.IsReflectingHyperplane W} := rfl

@[simp, grind =] theorem mem_reflectingHyperplanes_iff {G : Subgroup (V ≃ₗ[K] V)}
    {W : Submodule K V} :
    W ∈ G.reflectingHyperplanes ↔ G.IsReflectingHyperplane W := Iff.rfl

/-- Monotonicity of `Subgroup.reflectingHyperplanes` with respect to subgroup inclusion. -/
theorem reflectingHyperplanes_mono {H G : Subgroup (V ≃ₗ[K] V)} (h : H ≤ G) :
    H.reflectingHyperplanes ⊆ G.reflectingHyperplanes :=
  fun _ ⟨s, hs, hfix⟩ ↦ ⟨s, reflections_mono h hs, hfix⟩

@[simp] theorem reflectingHyperplanes_bot : (⊥ : Subgroup (V ≃ₗ[K] V)).reflectingHyperplanes = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hs, _⟩ ↦ by rw [reflections_bot] at hs; exact hs

@[simp] theorem reflectingHyperplanes_reflectionSubgroup (G : Subgroup (V ≃ₗ[K] V)) :
    G.reflectionSubgroup.reflectingHyperplanes = G.reflectingHyperplanes := by
  ext W; simp [reflections_reflectionSubgroup]

/-- Every reflecting hyperplane $W \in \mathcal{A}(G)$ has codimension $1$ in $V$. -/
theorem finrank_quotient_of_mem_reflectingHyperplanes {G : Subgroup (V ≃ₗ[K] V)}
    {W : Submodule K V} (hW : W ∈ G.reflectingHyperplanes) :
    Module.finrank K (V ⧸ W) = 1 := by
  rcases hW with ⟨s, hs, rfl⟩
  exact (LinearEquiv.isReflection_iff_finrank_quotient_fixedSubmodule s).mp
    (mem_reflections_iff.mp hs).2

/-- Acting by $g \in G$ preserves the reflecting hyperplane arrangement $\mathcal{A}(G)$: if
$W \in \mathcal{A}(G)$, then $g(W) \in \mathcal{A}(G)$. -/
theorem map_mem_reflectingHyperplanes {G : Subgroup (V ≃ₗ[K] V)} {g : V ≃ₗ[K] V} (hg : g ∈ G)
    {W : Submodule K V} (hW : W ∈ G.reflectingHyperplanes) :
    W.map g.toLinearMap ∈ G.reflectingHyperplanes := by
  rcases hW with ⟨s, hs, rfl⟩
  rcases mem_reflections_iff.mp hs with ⟨hsG, hsRefl⟩
  refine ⟨g * s * g⁻¹, mem_reflections_iff.mpr
    ⟨G.mul_mem (G.mul_mem hg hsG) (G.inv_mem hg),
      (LinearEquiv.isReflection_conj_iff g s).mpr hsRefl⟩, ?_⟩
  exact (g.map_fixedSubmodule (by ext; simp)).symm

/-- The full module $\top \le V$ is never a reflecting hyperplane of $G \le \mathrm{GL}_K(V)$. -/
theorem not_isReflectingHyperplane_top (G : Subgroup (V ≃ₗ[K] V)) :
    ¬ G.IsReflectingHyperplane ⊤ := by
  rintro ⟨s, hs, hfix⟩
  refine (mem_reflections_iff.mp hs).2.ne_one (LinearEquiv.ext fun x ↦ ?_)
  exact LinearMap.mem_fixedSubmodule_iff.mp (hfix ▸ Submodule.mem_top)

/-- For every subgroup $G \le \mathrm{GL}_K(V)$, $\top \notin \mathcal{A}(G)$. -/
theorem top_notMem_reflectingHyperplanes (G : Subgroup (V ≃ₗ[K] V)) :
    (⊤ : Submodule K V) ∉ G.reflectingHyperplanes :=
  G.not_isReflectingHyperplane_top

end ReflectingHyperplanesDivisionRing

section ReflectingHyperplanesField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **TauCeti Bridge**: for a finite subgroup $G \le \mathrm{GL}_K(V)$ over a field $K$, the set
`G.reflectingHyperplanes` coincides with the underlying set of
`G.linearRepresentation.reflectingHyperplanes`
(`TauCeti.RepresentationTheory.ReflectingHyperplane`). -/
theorem reflectingHyperplanes_eq_linearRepresentation (G : Subgroup (V ≃ₗ[K] V)) [Finite G] :
    G.reflectingHyperplanes =
      (G.linearRepresentation.reflectingHyperplanes : Set (Submodule K V)) := by
  ext W
  rw [mem_reflectingHyperplanes_iff, isReflectingHyperplane_iff, Finset.mem_coe,
    Representation.mem_reflectingHyperplanes]
  have hrep : ∀ g : G, (G.linearRepresentation g : V →ₗ[K] V) = (g.1 : V →ₗ[K] V) :=
    fun g ↦ LinearMap.ext (G.linearRepresentation_apply g)
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases mem_reflections_iff.mp hs with ⟨hsG, hsRefl⟩
    refine ⟨⟨s, hsG⟩, ?_, by rw [hrep]⟩
    rw [hrep]
    exact (LinearEquiv.isReflection_iff_finrank_quotient_fixedSubmodule s).mp hsRefl
  · rintro ⟨⟨s, hsG⟩, hfin, rfl⟩
    rw [hrep] at hfin ⊢
    exact ⟨s, mem_reflections_iff.mpr
      ⟨hsG, (LinearEquiv.isReflection_iff_finrank_quotient_fixedSubmodule s).mpr hfin⟩, rfl⟩

/-- Membership equivalence between `G.linearRepresentation.reflectingHyperplanes` and
`G.reflectingHyperplanes` for finite $G \le \mathrm{GL}_K(V)$. -/
@[grind =] theorem mem_reflectingHyperplanes_linearRepresentation_iff
    (G : Subgroup (V ≃ₗ[K] V)) [Finite G] {W : Submodule K V} :
    W ∈ G.linearRepresentation.reflectingHyperplanes ↔ W ∈ G.reflectingHyperplanes := by
  rw [G.reflectingHyperplanes_eq_linearRepresentation, Finset.mem_coe]

end ReflectingHyperplanesField

end Subgroup

namespace ComplexReflectionGroup

section ReflectingHyperplaneWitnesses

/-- On $\mathbb{Q}^2$, the line $\mathbb{Q} \cdot (1, 1)$ is a reflecting hyperplane of the
permutation group $G(1, 1, 2)$. -/
theorem span_one_one_mem_reflectingHyperplanes_imprimitiveGroupG_rat :
    (ℚ ∙ (![1, 1] : Fin 2 → ℚ)) ∈ (imprimitiveGroupG ℚ (Fin 2) 1 1).reflectingHyperplanes := by
  rw [Subgroup.mem_reflectingHyperplanes_iff, Subgroup.isReflectingHyperplane_iff]
  refine ⟨permLinearEquiv (R := ℚ) (Equiv.swap 0 1), Subgroup.mem_reflections_iff.mpr
    ⟨mem_imprimitiveGroupG_iff.mpr ⟨1, Equiv.swap 0 1, by simp, (permLinearEquiv_def _).symm⟩,
      isReflection_permLinearEquiv_swap (by decide)⟩, ?_⟩
  ext v
  rw [LinearMap.mem_fixedSubmodule_iff, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨v 0, funext fun i ↦ ?_⟩
    fin_cases i
    · simp
    · have h1 := congr_fun hv 1
      simpa [permLinearEquiv_apply] using h1
  · rintro ⟨c, rfl⟩
    have h11 : (![1, 1] : Fin 2 → ℚ) = 1 := funext fun i ↦ by fin_cases i <;> rfl
    rw [h11, LinearEquiv.coe_coe, map_smul, permLinearEquiv_one_vec]

/-- Equivalent form of `span_one_one_mem_reflectingHyperplanes_imprimitiveGroupG_rat` for
`diagOneSubspace ℚ (Fin 2)`. -/
theorem diagOneSubspace_mem_reflectingHyperplanes_imprimitiveGroupG_rat :
    diagOneSubspace ℚ (Fin 2) ∈ (imprimitiveGroupG ℚ (Fin 2) 1 1).reflectingHyperplanes := by
  have h11 : (![1, 1] : Fin 2 → ℚ) = 1 := funext fun i ↦ by fin_cases i <;> rfl
  rw [diagOneSubspace_def, ← h11]
  exact span_one_one_mem_reflectingHyperplanes_imprimitiveGroupG_rat

/-- Nontrivial positive witness for `Subgroup.IsReflectingHyperplane` on $\mathbb{Q}^2$. -/
theorem exists_isReflectingHyperplane_imprimitiveGroupG_rat :
    ∃ W : Submodule ℚ (Fin 2 → ℚ),
      (imprimitiveGroupG ℚ (Fin 2) 1 1).IsReflectingHyperplane W :=
  ⟨ℚ ∙ (![1, 1] : Fin 2 → ℚ), span_one_one_mem_reflectingHyperplanes_imprimitiveGroupG_rat⟩

/-- Nontrivial negative witness for `Subgroup.IsReflectingHyperplane` on $\mathbb{Q}^2$. -/
theorem exists_not_isReflectingHyperplane_imprimitiveGroupG_rat :
    ∃ W : Submodule ℚ (Fin 2 → ℚ),
      ¬ (imprimitiveGroupG ℚ (Fin 2) 1 1).IsReflectingHyperplane W :=
  ⟨⊤, (imprimitiveGroupG ℚ (Fin 2) 1 1).not_isReflectingHyperplane_top⟩

end ReflectingHyperplaneWitnesses

section DefiningLinearFormsAndArrangementPolynomials

section SemiringForms

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- A linear functional $\ell \in \mathrm{Hom}_R(V, R)$ is a *defining linear form* for a
submodule $W \le V$ if $\ell \neq 0$ and $\ker(\ell) = W$. -/
def IsDefiningLinearForm (W : Submodule R V) (ℓ : Module.Dual R V) : Prop :=
  ℓ ≠ 0 ∧ LinearMap.ker ℓ = W

@[simp, grind =] theorem isDefiningLinearForm_iff {W : Submodule R V} {ℓ : Module.Dual R V} :
    IsDefiningLinearForm W ℓ ↔ ℓ ≠ 0 ∧ LinearMap.ker ℓ = W := Iff.rfl

/-- The zero linear functional $0 \in V^*$ is never a defining linear form for any submodule
$W \le V$. -/
theorem not_isDefiningLinearForm_zero (W : Submodule R V) : ¬ IsDefiningLinearForm W 0 :=
  fun h ↦ h.1 rfl

end SemiringForms

/-- Over a division ring $K$, every reflecting hyperplane $W \in \mathcal{A}(G)$ admits a defining
linear form $\ell \in V^*$. -/
theorem exists_isDefiningLinearForm_of_mem_reflectingHyperplanes {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {G : Subgroup (V ≃ₗ[K] V)} {W : Submodule K V}
    (hW : W ∈ G.reflectingHyperplanes) :
    ∃ ℓ : Module.Dual K V, IsDefiningLinearForm W ℓ :=
  W.exists_dual_ker_eq_of_finrank_quotient_eq_one
    (G.finrank_quotient_of_mem_reflectingHyperplanes hW)

section ArrangementPolynomials

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Coordinate evaluation $\mathrm{ev}_b(v) : R[X_i]_{i \in \iota} \to_{\mathrm{Alg}_R} R$ sending
each indeterminate $X_i$ to the $i$-th $b$-coordinate `(b.repr v) i` of $v \in V$. -/
noncomputable def evalBasis (b : Module.Basis ι R V) (v : V) : MvPolynomial ι R →ₐ[R] R :=
  MvPolynomial.aeval (b.repr v)

theorem evalBasis_def (b : Module.Basis ι R V) (v : V) :
    evalBasis b v = MvPolynomial.aeval (b.repr v) := rfl

@[simp, grind =] theorem evalBasis_X (b : Module.Basis ι R V) (v : V) (i : ι) :
    evalBasis b v (MvPolynomial.X i) = b.repr v i := MvPolynomial.aeval_X (b.repr v) i

/-- Evaluating a constant polynomial `MvPolynomial.C r` via `evalBasis b v` returns `r`. -/
@[grind =] theorem evalBasis_C (b : Module.Basis ι R V) (v : V) (r : R) :
    evalBasis b v (MvPolynomial.C r) = r := MvPolynomial.aeval_C (b.repr v) r

/-- Linear polynomial $L_b(\ell) = \sum_{i \in \iota} \ell(b_i) X_i \in R[X_i]_{i \in \iota}$
representing $\ell \in V^*$ in a finite $R$-basis $b$ of $V$. -/
noncomputable def linearFormToPoly [Fintype ι] (b : Module.Basis ι R V)
    (ℓ : Module.Dual R V) : MvPolynomial ι R :=
  ∑ i : ι, MvPolynomial.C (ℓ (b i)) * MvPolynomial.X i

theorem linearFormToPoly_def [Fintype ι] (b : Module.Basis ι R V) (ℓ : Module.Dual R V) :
    linearFormToPoly b ℓ = ∑ i : ι, MvPolynomial.C (ℓ (b i)) * MvPolynomial.X i := rfl

@[simp] theorem linearFormToPoly_zero [Fintype ι] (b : Module.Basis ι R V) :
    linearFormToPoly b 0 = 0 := by simp [linearFormToPoly]

/-- For every finite $R$-basis $b$ of $V$ and $\ell \in V^*$, `linearFormToPoly b ℓ` is
homogeneous of degree $1$. -/
theorem isHomogeneous_linearFormToPoly [Fintype ι] (b : Module.Basis ι R V)
    (ℓ : Module.Dual R V) : (linearFormToPoly b ℓ).IsHomogeneous 1 :=
  (MvPolynomial.homogeneousSubmodule ι R 1).sum_mem fun i _ ↦ by
    simpa only [zero_add, MvPolynomial.mem_homogeneousSubmodule] using
      (MvPolynomial.isHomogeneous_C ι (ℓ (b i))).mul (MvPolynomial.isHomogeneous_X R i)

/-- Evaluating `linearFormToPoly b ℓ` at the $b$-coordinates of $v \in V$ recovers $\ell(v)$. -/
@[simp, grind =] theorem evalBasis_linearFormToPoly [Fintype ι] (b : Module.Basis ι R V)
    (ℓ : Module.Dual R V) (v : V) : evalBasis b v (linearFormToPoly b ℓ) = ℓ v := by
  rw [linearFormToPoly_def, map_sum]
  simp only [map_mul, evalBasis_C, evalBasis_X]
  have hv := congr_arg ℓ (b.sum_repr v)
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using hv

/-- Arrangement product polynomial $Q_b(\ell) = \prod_{h \in H} L_b(\ell_h) \in
R[X_i]_{i \in \iota}$ associated to a finite family of linear forms $\ell : H \to V^*$. -/
noncomputable def hyperplaneProductPoly {H : Type*} [Fintype ι] [Fintype H]
    (b : Module.Basis ι R V) (ℓ : H → Module.Dual R V) : MvPolynomial ι R :=
  ∏ h : H, linearFormToPoly b (ℓ h)

theorem hyperplaneProductPoly_def {H : Type*} [Fintype ι] [Fintype H]
    (b : Module.Basis ι R V) (ℓ : H → Module.Dual R V) :
    hyperplaneProductPoly b ℓ = ∏ h : H, linearFormToPoly b (ℓ h) := rfl

/-- For every finite $R$-basis $b$ of $V$ and finite family $\ell : H \to V^*$,
`hyperplaneProductPoly b ℓ` is homogeneous of degree $|H|$. -/
theorem isHomogeneous_hyperplaneProductPoly {H : Type*} [Fintype ι] [Fintype H]
    (b : Module.Basis ι R V) (ℓ : H → Module.Dual R V) :
    (hyperplaneProductPoly b ℓ).IsHomogeneous (Fintype.card H) := by
  rw [hyperplaneProductPoly_def, show Fintype.card H = ∑ _ : H, 1 by simp]
  exact MvPolynomial.IsHomogeneous.prod _ _ _ fun h _ ↦ isHomogeneous_linearFormToPoly b (ℓ h)

/-- Evaluating `hyperplaneProductPoly b ℓ` at the $b$-coordinates of $v \in V$ gives
$\prod_{h \in H} \ell_h(v)$. -/
@[simp, grind =] theorem evalBasis_hyperplaneProductPoly {H : Type*} [Fintype ι] [Fintype H]
    (b : Module.Basis ι R V) (ℓ : H → Module.Dual R V) (v : V) :
    evalBasis b v (hyperplaneProductPoly b ℓ) = ∏ h : H, ℓ h v := by
  rw [hyperplaneProductPoly_def, map_prod]
  exact Finset.prod_congr rfl fun h _ ↦ evalBasis_linearFormToPoly b (ℓ h) v

/-- Over an integral domain $R$, `evalBasis b v (hyperplaneProductPoly b ℓ) = 0` if and only if
$v \in \ker(\ell_h)$ for some $h \in H$. -/
theorem evalBasis_hyperplaneProductPoly_eq_zero_iff {H : Type*} [IsDomain R] [Fintype ι] [Fintype H]
    (b : Module.Basis ι R V) (ℓ : H → Module.Dual R V) (v : V) :
    evalBasis b v (hyperplaneProductPoly b ℓ) = 0 ↔ ∃ h : H, v ∈ LinearMap.ker (ℓ h) := by
  rw [evalBasis_hyperplaneProductPoly, Finset.prod_eq_zero_iff]
  simp [LinearMap.mem_ker]

end ArrangementPolynomials

section DefiningLinearFormWitnesses

/-- On $\mathbb{Q}^2$, the coordinate-sum functional $(v_0, v_1) \mapsto v_0 + v_1$
(`LinearMap.proj 0 + LinearMap.proj 1`) is a defining linear form for
`zeroSumHyperplane ℚ (Fin 2)`. -/
theorem isDefiningLinearForm_zeroSumHyperplane_rat :
    IsDefiningLinearForm (zeroSumHyperplane ℚ (Fin 2))
      (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0 +
        LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1) := by
  rw [isDefiningLinearForm_iff]
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h1 := LinearMap.congr_fun h0 ![1, 0]
    norm_num at h1
  · ext v
    rw [LinearMap.mem_ker, mem_zeroSumHyperplane_iff, Fin.sum_univ_two]
    rfl

/-- Equivalent `Fintype.linearCombination` formulation of
`isDefiningLinearForm_zeroSumHyperplane_rat` on $\mathbb{Q}^2$. -/
theorem isDefiningLinearForm_linearCombination_zeroSumHyperplane_rat :
    IsDefiningLinearForm (zeroSumHyperplane ℚ (Fin 2))
      (Fintype.linearCombination ℚ (fun _ : Fin 2 ↦ (1 : ℚ))) := by
  rw [isDefiningLinearForm_iff, zeroSumHyperplane_def]
  refine ⟨fun h0 ↦ ?_, rfl⟩
  have h1 := LinearMap.congr_fun h0 ![1, 0]
  simp [Fintype.linearCombination_apply, Fin.sum_univ_two] at h1

/-- Nontrivial positive witness for `IsDefiningLinearForm` on $\mathbb{Q}^2$. -/
theorem exists_isDefiningLinearForm_zeroSumHyperplane_rat :
    ∃ ℓ : Module.Dual ℚ (Fin 2 → ℚ), IsDefiningLinearForm (zeroSumHyperplane ℚ (Fin 2)) ℓ :=
  ⟨LinearMap.proj 0 + LinearMap.proj 1, isDefiningLinearForm_zeroSumHyperplane_rat⟩

/-- Nontrivial negative witness for `IsDefiningLinearForm` on $\mathbb{Q}^2$. -/
theorem exists_not_isDefiningLinearForm_zeroSumHyperplane_rat :
    ∃ ℓ : Module.Dual ℚ (Fin 2 → ℚ), ¬ IsDefiningLinearForm (zeroSumHyperplane ℚ (Fin 2)) ℓ :=
  ⟨0, not_isDefiningLinearForm_zero (zeroSumHyperplane ℚ (Fin 2))⟩

end DefiningLinearFormWitnesses

end DefiningLinearFormsAndArrangementPolynomials

end ComplexReflectionGroup

end
