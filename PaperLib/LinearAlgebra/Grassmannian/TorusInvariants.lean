module

public import PaperLib.AlgebraicGeometry.FlagVarieties.PluckerFunctionField
public import PaperLib.Combinatorics.SetFamily.SubsetIncidence

import Mathlib.Tactic.FinCases

/-!
# Diagonal Torus Rational Invariants and Chart Cross-Ratios on the Grassmannian

This module defines the field of diagonal-torus rational invariants
$K(\mathrm{Gr}(k, \iota))^{T}$ inside `PluckerFunctionField K ι k`, constructs the Laurent
Plücker monomials attached to integer weight vectors, and relates affine chart cross-ratios to
exchange vectors in the subset-incidence left kernel:

1. **Torus-invariant subfield and Laurent Plücker monomials**:
   - `Module.Grassmannian.pluckerTorusInvariantField K ι k`: the intermediate field of
     `↥(PluckerFunctionField K ι k)` fixed pointwise by `diagFunctionAlgEquiv K d` for all
     `d : ι → Kˣ`.
   - `Module.Grassmannian.laurentPluckerMonomial K v`: the Laurent monomial
     $\prod_{I} p_I^{v_I}$ in `↥(PluckerConeField K ι k)` for `v : Set.powersetCard ι k → ℤ`,
     which lies in `pluckerTorusInvariantField K ι k` whenever `1 ≤ k` and `v` lies in the
     subset-incidence left kernel `Matrix.subsetIncidenceLeftKer k ι`.
2. **Chart cross-ratios and exchange vectors**:
   - `Module.Grassmannian.pluckerChartCrossRatio K J₀ s₀ q₀ p`: the affine chart cross-ratio
     $(y_{s, q} y_{s_0, q_0}) / (y_{s, q_0} y_{s_0, q})$, shown to equal $\pm 1$ times the
     Laurent monomial of an explicit exchange vector in `Matrix.subsetIncidenceLeftKer k ι`.
   - Explicit formulas `Module.Grassmannian.laurentPluckerMonomialInField_witness24Vec1` and
     `Module.Grassmannian.laurentPluckerMonomialInField_witness24Vec2` on $\mathrm{Gr}(2, 4)$.

## Main declarations

- `Module.Grassmannian.pluckerTorusInvariantField`,
  `Module.Grassmannian.mem_pluckerTorusInvariantField_iff`
- `Module.Grassmannian.laurentPluckerMonomial`, `Module.Grassmannian.laurentPluckerMonomialInField`,
  `Module.Grassmannian.laurentPluckerMonomialInField_mem_torusInvariantField`
- `Module.Grassmannian.diagFunctionAlgEquiv_pluckerChartRatio`,
  `Module.Grassmannian.pluckerChartCrossRatio`,
  `Module.Grassmannian.pluckerChartCrossRatio_eq_sign_smul_laurent`,
  `Module.Grassmannian.pluckerChartCrossRatio_mem_torusInvariantField`
- `Module.Grassmannian.laurentPluckerMonomialInField_witness24Vec1`,
  `Module.Grassmannian.laurentPluckerMonomialInField_witness24Vec2`

-:
  - Section `\label{sec:la-grassmannian-torus-invariants}` (standard torus invariant theory of
    Grassmannians via Plücker coordinates and affine charts; cf. V. L. Popov and E. B. Vinberg,
    *Invariant Theory*, Algebraic Geometry IV, Springer, 1994, and B. Sturmfels, *Algorithms in
    Invariant Theory*, 2nd ed., Springer, 2008):
    - Definition `\label{def:la-grass-torus-inv-field}`: `pluckerTorusInvariantField`,
      `laurentPluckerMonomial`, `laurentPluckerMonomialInField`.
    - Lemma `\label{lem:la-grass-torus-cross-ratio}`: `diagFunctionAlgEquiv_pluckerChartRatio`,
      `pluckerChartCrossRatio`, `exchangeVector_chart_mem_leftKer`,
      `pluckerChartCrossRatio_eq_sign_smul_laurent`,
      `pluckerChartCrossRatio_mem_torusInvariantField`,
      `laurentPluckerMonomialInField_witness24Vec1`, `laurentPluckerMonomialInField_witness24Vec2`.
-/

public section

namespace Module.Grassmannian

section TorusInvariantField

/-- The intermediate field of diagonal-torus rational invariants
$K(\mathrm{Gr}(k, \iota))^{T}$ inside `↥(PluckerFunctionField K ι k)`. -/
@[expose]
noncomputable def pluckerTorusInvariantField (K : Type*) [Field K] (ι : Type*) [LinearOrder ι]
    (k : ℕ) : IntermediateField K ↥(PluckerFunctionField K ι k) where
  carrier := {f | ∀ d : ι → Kˣ, diagFunctionAlgEquiv K d f = f}
  mul_mem' {a b} ha hb d := by rw [map_mul, ha d, hb d]
  one_mem' d := map_one _
  add_mem' {a b} ha hb d := by rw [map_add, ha d, hb d]
  zero_mem' d := map_zero _
  algebraMap_mem' c d := (diagFunctionAlgEquiv K d).commutes c
  inv_mem' {a} ha d := by rw [map_inv₀, ha d]

/-- Definitional equation for `pluckerTorusInvariantField`. -/
theorem pluckerTorusInvariantField_def (K : Type*) [Field K] (ι : Type*) [LinearOrder ι]
    (k : ℕ) :
    (pluckerTorusInvariantField K ι k : Set ↥(PluckerFunctionField K ι k)) =
      {f | ∀ d : ι → Kˣ, diagFunctionAlgEquiv K d f = f} :=
  rfl

/-- Membership characterization for `pluckerTorusInvariantField`. -/
@[simp, grind =]
theorem mem_pluckerTorusInvariantField_iff {K : Type*} [Field K] {ι : Type*} [LinearOrder ι]
    {k : ℕ} {f : ↥(PluckerFunctionField K ι k)} :
    f ∈ pluckerTorusInvariantField K ι k ↔ ∀ d : ι → Kˣ, diagFunctionAlgEquiv K d f = f :=
  Iff.rfl

private lemma prod_zpow_const {α R : Type*} [Field R] (s : Finset α) (b : R) (hb : b ≠ 0)
    (f : α → ℤ) : (∏ i ∈ s, b ^ (f i)) = b ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hb]

private lemma prod_zpow_const_exp {α R : Type*} [Field R] (s : Finset α) (a : α → R)
    (m : ℤ) : (∏ i ∈ s, (a i) ^ m) = (∏ i ∈ s, a i) ^ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, ih, mul_zpow]

private lemma prod_smul_algebra {α K L : Type*} [CommMonoid K] [CommMonoid L]
    [MulAction K L] [IsScalarTower K L L] [SMulCommClass K L L]
    (s : Finset α) (a : α → K) (b : α → L) :
    (∏ i ∈ s, a i • b i) = (∏ i ∈ s, a i) • (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.prod_insert hx, ih,
      smul_mul_smul_comm]

private lemma smul_zpow_field {K L : Type*} [Field K] [Field L] [Algebra K L]
    (c : K) (x : L) (m : ℤ) : (c • x) ^ m = (c ^ m) • (x ^ m) := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_zpow, map_zpow₀]

/-- Laurent monomial $\prod_I p_I^{v_I}$ in `↥(PluckerConeField K ι k)` attached to an integer
weight vector `v : Set.powersetCard ι k → ℤ`. -/
@[expose]
noncomputable def laurentPluckerMonomial (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {k : ℕ} (v : Set.powersetCard ι k → ℤ) : ↥(PluckerConeField K ι k) :=
  ⟨∏ I : Set.powersetCard ι k, (genericPluckerCoord K ι k I) ^ (v I),
    prod_mem fun I _ ↦ zpow_mem (genericPluckerCoord_mem_pluckerConeField K ι k I) (v I)⟩

/-- Definitional equation for `laurentPluckerMonomial`. -/
theorem laurentPluckerMonomial_def (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {k : ℕ} (v : Set.powersetCard ι k → ℤ) :
    laurentPluckerMonomial K v =
      ⟨∏ I : Set.powersetCard ι k, (genericPluckerCoord K ι k I) ^ (v I),
        prod_mem fun I _ ↦ zpow_mem (genericPluckerCoord_mem_pluckerConeField K ι k I) (v I)⟩ :=
  rfl

/-- Coercion of `laurentPluckerMonomial` to `PluckerAmbientField K ι k`. -/
@[simp]
theorem coe_laurentPluckerMonomial (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {k : ℕ} (v : Set.powersetCard ι k → ℤ) :
    (laurentPluckerMonomial K v : PluckerAmbientField K ι k) =
      ∏ I : Set.powersetCard ι k, (genericPluckerCoord K ι k I) ^ (v I) :=
  rfl

/-- Every `laurentPluckerMonomial` is nonzero. -/
theorem laurentPluckerMonomial_ne_zero (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {k : ℕ} (v : Set.powersetCard ι k → ℤ) :
    laurentPluckerMonomial K v ≠ 0 := by
  intro h
  have hv : (laurentPluckerMonomial K v : PluckerAmbientField K ι k) = 0 := congrArg Subtype.val h
  rw [coe_laurentPluckerMonomial, Finset.prod_eq_zero_iff] at hv
  obtain ⟨I, _, hI⟩ := hv
  exact zpow_ne_zero (v I) (genericPluckerCoord_ne_zero K ι k I) hI

/-- `laurentPluckerMonomial` sends `0` to `1`. -/
@[simp]
theorem laurentPluckerMonomial_zero (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {k : ℕ} :
    laurentPluckerMonomial K (0 : Set.powersetCard ι k → ℤ) = 1 := by
  apply Subtype.ext
  simp

/-- Multiplicativity of `laurentPluckerMonomial` under addition of exponent vectors. -/
theorem laurentPluckerMonomial_add (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {k : ℕ} (v w : Set.powersetCard ι k → ℤ) :
    laurentPluckerMonomial K (v + w) =
      laurentPluckerMonomial K v * laurentPluckerMonomial K w := by
  apply Subtype.ext
  simp only [IntermediateField.coe_mul, coe_laurentPluckerMonomial, Pi.add_apply]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun I _ ↦ ?_
  exact zpow_add₀ (genericPluckerCoord_ne_zero K ι k I) (v I) (w I)

/-- `laurentPluckerMonomial` sends `-v` to the inverse. -/
theorem laurentPluckerMonomial_neg (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {k : ℕ} (v : Set.powersetCard ι k → ℤ) :
    laurentPluckerMonomial K (-v) = (laurentPluckerMonomial K v)⁻¹ := by
  apply Subtype.ext
  simp only [IntermediateField.coe_inv, coe_laurentPluckerMonomial, Pi.neg_apply, zpow_neg]
  rw [Finset.prod_inv_distrib]

/-- `laurentPluckerMonomial` sends `v - w` to the quotient. -/
theorem laurentPluckerMonomial_sub (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {k : ℕ} (v w : Set.powersetCard ι k → ℤ) :
    laurentPluckerMonomial K (v - w) =
      laurentPluckerMonomial K v / laurentPluckerMonomial K w := by
  rw [sub_eq_add_neg, div_eq_mul_inv, laurentPluckerMonomial_add, laurentPluckerMonomial_neg]

/-- `laurentPluckerMonomial` sends `m • v` to the `m`-th integer power. -/
theorem laurentPluckerMonomial_smul (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {k : ℕ} (m : ℤ) (v : Set.powersetCard ι k → ℤ) :
    laurentPluckerMonomial K (m • v) = (laurentPluckerMonomial K v) ^ m := by
  apply Subtype.ext
  have hval : (((laurentPluckerMonomial K v) ^ m : ↥(PluckerConeField K ι k)) :
      PluckerAmbientField K ι k) =
      (laurentPluckerMonomial K v : PluckerAmbientField K ι k) ^ m :=
    map_zpow₀ (PluckerConeField K ι k).val (laurentPluckerMonomial K v) m
  rw [coe_laurentPluckerMonomial, hval, coe_laurentPluckerMonomial, ← prod_zpow_const_exp]
  refine Finset.prod_congr rfl fun I _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

/-- Scaling weight of `laurentPluckerMonomial K v` under `diagConeAlgEquiv K d`. -/
theorem diagConeAlgEquiv_laurentPluckerMonomial (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {k : ℕ} (d : ι → Kˣ) (v : Set.powersetCard ι k → ℤ) :
    diagConeAlgEquiv K d (laurentPluckerMonomial K v) =
      (∏ i : ι, (d i : K) ^
        (∑ I : Set.powersetCard ι k, if i ∈ (I : Finset ι) then v I else 0)) •
        laurentPluckerMonomial K v := by
  apply Subtype.ext
  rw [coe_diagConeAlgEquiv_apply, IntermediateField.coe_smul, coe_laurentPluckerMonomial,
    map_prod]
  have hterm : ∀ I : Set.powersetCard ι k,
      diagAmbientAlgEquiv K d ((genericPluckerCoord K ι k I) ^ (v I)) =
        (∏ i : ι, (d i : K) ^ (if i ∈ (I : Finset ι) then v I else 0)) •
          (genericPluckerCoord K ι k I) ^ (v I) := by
    intro I
    rw [map_zpow₀, diagAmbientAlgEquiv_genericPluckerCoord, smul_zpow_field]
    congr 1
    have hprod_I : (∏ i ∈ (I : Finset ι), (d i : K)) =
        ∏ i : ι, if i ∈ (I : Finset ι) then (d i : K) else 1 := by
      rw [← Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ite_eq_right hi]
      exact Finset.prod_congr rfl fun i hi ↦ (ite_eq_left hi).symm
    rw [hprod_I, ← prod_zpow_const_exp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ (I : Finset ι) <;> simp [hi]
  simp_rw [hterm]
  rw [prod_smul_algebra]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact prod_zpow_const Finset.univ (d i : K) (d i).ne_zero _

/-- Any Laurent Plücker monomial with zero total exponent sum lies in `PluckerFunctionField K ι k`.
-/
theorem laurentPluckerMonomial_mem_pluckerFunctionField_of_sum_eq_zero (K : Type*) [Field K]
    {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ} {v : Set.powersetCard ι k → ℤ}
    (hsum : (∑ I : Set.powersetCard ι k, v I) = 0) :
    (laurentPluckerMonomial K v : PluckerAmbientField K ι k) ∈ PluckerFunctionField K ι k := by
  by_cases hne : Nonempty (Set.powersetCard ι k)
  · obtain ⟨J₀⟩ := hne
    have hmem : (∏ I : Set.powersetCard ι k,
        (genericPluckerCoord K ι k I / genericPluckerCoord K ι k J₀) ^ (v I)) ∈
        PluckerFunctionField K ι k :=
      prod_mem fun I _ ↦
        zpow_mem (div_genericPluckerCoord_mem_pluckerFunctionField K ι k I J₀) (v I)
    have heq : (∏ I : Set.powersetCard ι k,
        (genericPluckerCoord K ι k I / genericPluckerCoord K ι k J₀) ^ (v I)) =
        (laurentPluckerMonomial K v : PluckerAmbientField K ι k) := by
      simp_rw [div_zpow]
      rw [Finset.prod_div_distrib,
        prod_zpow_const Finset.univ _ (genericPluckerCoord_ne_zero K ι k J₀) v,
        hsum, zpow_zero, div_one, coe_laurentPluckerMonomial]
    rwa [← heq]
  · have hemp : IsEmpty (Set.powersetCard ι k) := not_nonempty_iff.mp hne
    have h1 : (laurentPluckerMonomial K v : PluckerAmbientField K ι k) = 1 := by
      rw [coe_laurentPluckerMonomial, Finset.univ_eq_empty, Finset.prod_empty]
    rw [h1]
    exact (PluckerFunctionField K ι k).one_mem

/-- For `1 ≤ k`, every vector `v ∈ Matrix.subsetIncidenceLeftKer k ι` defines a Laurent Plücker
monomial in `PluckerFunctionField K ι k`. -/
theorem laurentPluckerMonomial_mem_pluckerFunctionField (K : Type*) [Field K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] {k : ℕ} (hk : 1 ≤ k)
    {v : Set.powersetCard ι k → ℤ} (hv : v ∈ Matrix.subsetIncidenceLeftKer k ι) :
    (laurentPluckerMonomial K v : PluckerAmbientField K ι k) ∈ PluckerFunctionField K ι k :=
  laurentPluckerMonomial_mem_pluckerFunctionField_of_sum_eq_zero K
    (Matrix.sum_eq_zero_of_mem_subsetIncidenceLeftKer hk hv)

/-- The Laurent Plücker monomial $f_v \in K(\mathrm{Gr}(k, \iota))$ attached to
`v ∈ Matrix.subsetIncidenceLeftKer k ι` when `1 ≤ k`. -/
@[expose]
noncomputable def laurentPluckerMonomialInField (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {k : ℕ} (hk : 1 ≤ k)
    {v : Set.powersetCard ι k → ℤ} (hv : v ∈ Matrix.subsetIncidenceLeftKer k ι) :
    ↥(PluckerFunctionField K ι k) :=
  ⟨(laurentPluckerMonomial K v : PluckerAmbientField K ι k),
    laurentPluckerMonomial_mem_pluckerFunctionField K hk hv⟩

/-- Coercion of `laurentPluckerMonomialInField` to `PluckerAmbientField K ι k`. -/
@[simp]
theorem coe_laurentPluckerMonomialInField (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {k : ℕ} (hk : 1 ≤ k)
    {v : Set.powersetCard ι k → ℤ} (hv : v ∈ Matrix.subsetIncidenceLeftKer k ι) :
    (laurentPluckerMonomialInField K hk hv : PluckerAmbientField K ι k) =
      ∏ I : Set.powersetCard ι k, (genericPluckerCoord K ι k I) ^ (v I) :=
  rfl

/-- `laurentPluckerMonomialInField` is nonzero. -/
theorem laurentPluckerMonomialInField_ne_zero (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {k : ℕ} (hk : 1 ≤ k)
    {v : Set.powersetCard ι k → ℤ} (hv : v ∈ Matrix.subsetIncidenceLeftKer k ι) :
    laurentPluckerMonomialInField K hk hv ≠ 0 := by
  intro h
  have hv0 : (laurentPluckerMonomialInField K hk hv : PluckerAmbientField K ι k) = 0 :=
    congrArg Subtype.val h
  rw [coe_laurentPluckerMonomialInField, ← coe_laurentPluckerMonomial] at hv0
  exact laurentPluckerMonomial_ne_zero K v (Subtype.ext hv0)

/-- `laurentPluckerMonomialInField` sends `0` to `1`. -/
@[simp]
theorem laurentPluckerMonomialInField_zero (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {k : ℕ} (hk : 1 ≤ k) :
    laurentPluckerMonomialInField K hk (Matrix.subsetIncidenceLeftKer k ι).zero_mem = 1 := by
  apply Subtype.ext
  rw [coe_laurentPluckerMonomialInField, ← coe_laurentPluckerMonomial, laurentPluckerMonomial_zero]
  rfl

/-- Additivity law $f_{v + w} = f_v \cdot f_w$ in `↥(PluckerFunctionField K ι k)`. -/
theorem laurentPluckerMonomialInField_add (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {k : ℕ} (hk : 1 ≤ k)
    {v w : Set.powersetCard ι k → ℤ}
    (hv : v ∈ Matrix.subsetIncidenceLeftKer k ι) (hw : w ∈ Matrix.subsetIncidenceLeftKer k ι) :
    laurentPluckerMonomialInField K hk ((Matrix.subsetIncidenceLeftKer k ι).add_mem hv hw) =
      laurentPluckerMonomialInField K hk hv * laurentPluckerMonomialInField K hk hw := by
  apply Subtype.ext
  have h := congrArg Subtype.val (laurentPluckerMonomial_add K v w)
  rw [IntermediateField.coe_mul, coe_laurentPluckerMonomial, coe_laurentPluckerMonomial,
    coe_laurentPluckerMonomial] at h
  rw [IntermediateField.coe_mul, coe_laurentPluckerMonomialInField,
    coe_laurentPluckerMonomialInField, coe_laurentPluckerMonomialInField]
  exact h

/-- Integer power law $f_{m \cdot v} = f_v^m$ in `↥(PluckerFunctionField K ι k)`. -/
theorem laurentPluckerMonomialInField_smul (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {k : ℕ} (hk : 1 ≤ k) (m : ℤ)
    {v : Set.powersetCard ι k → ℤ} (hv : v ∈ Matrix.subsetIncidenceLeftKer k ι) :
    laurentPluckerMonomialInField K hk
        ((Matrix.subsetIncidenceLeftKer k ι).smul_mem m hv) =
      (laurentPluckerMonomialInField K hk hv) ^ m := by
  apply Subtype.ext
  have h := congrArg Subtype.val (laurentPluckerMonomial_smul K m v)
  have h1 : (((laurentPluckerMonomial K v) ^ m : ↥(PluckerConeField K ι k)) :
      PluckerAmbientField K ι k) =
      (laurentPluckerMonomial K v : PluckerAmbientField K ι k) ^ m :=
    map_zpow₀ (PluckerConeField K ι k).val (laurentPluckerMonomial K v) m
  have h2 : (((laurentPluckerMonomialInField K hk hv) ^ m : ↥(PluckerFunctionField K ι k)) :
      PluckerAmbientField K ι k) =
      (laurentPluckerMonomialInField K hk hv : PluckerAmbientField K ι k) ^ m :=
    map_zpow₀ (PluckerFunctionField K ι k).val (laurentPluckerMonomialInField K hk hv) m
  rw [h1, coe_laurentPluckerMonomial, coe_laurentPluckerMonomial] at h
  rw [h2, coe_laurentPluckerMonomialInField, coe_laurentPluckerMonomialInField]
  exact h

/-- Every `laurentPluckerMonomialInField` attached to `v ∈ Matrix.subsetIncidenceLeftKer k ι`
is invariant under the diagonal torus action (`pluckerTorusInvariantField K ι k`). -/
theorem laurentPluckerMonomialInField_mem_torusInvariantField (K : Type*) [Field K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] {k : ℕ} (hk : 1 ≤ k)
    {v : Set.powersetCard ι k → ℤ} (hv : v ∈ Matrix.subsetIncidenceLeftKer k ι) :
    laurentPluckerMonomialInField K hk hv ∈ pluckerTorusInvariantField K ι k := by
  rw [mem_pluckerTorusInvariantField_iff]
  intro d
  apply Subtype.ext
  have hcone := congrArg Subtype.val (diagConeAlgEquiv_laurentPluckerMonomial K d v)
  have hker := Matrix.mem_subsetIncidenceLeftKer_iff.mp hv
  have hprod : (∏ i : ι, (d i : K) ^
      (∑ I : Set.powersetCard ι k, if i ∈ (I : Finset ι) then v I else 0)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [hker i, zpow_zero]
  rw [coe_diagConeAlgEquiv_apply, IntermediateField.coe_smul, hprod, one_smul] at hcone
  rwa [coe_diagFunctionAlgEquiv_apply, coe_laurentPluckerMonomialInField,
    ← coe_laurentPluckerMonomial]

end TorusInvariantField

section ChartCrossRatios

private lemma pluckerChartRatio_ne_zero (K : Type*) [Field K] {ι : Type*} [LinearOrder ι]
    {k : ℕ} (J₀ : Set.powersetCard ι k) (p : PluckerChartIdx J₀) :
    pluckerChartRatio K J₀ p ≠ 0 := by
  intro h
  have hv : (pluckerChartRatio K J₀ p : PluckerAmbientField K ι k) = 0 := congrArg Subtype.val h
  rw [coe_pluckerChartRatio, zsmul_eq_mul, mul_eq_zero, div_eq_zero_iff] at hv
  rcases hv with hε | hcoord | hcoord
  · rcases Int.units_eq_one_or (pluckerChartSign J₀ p) with hu | hu <;> simp [hu] at hε
  · exact genericPluckerCoord_ne_zero K ι k _ hcoord
  · exact genericPluckerCoord_ne_zero K ι k _ hcoord

private lemma mem_pluckerChartSubset_iff {ι : Type*} [LinearOrder ι] {k : ℕ}
    (J₀ : Set.powersetCard ι k) (p : PluckerChartIdx J₀) (j : ι) :
    j ∈ (pluckerChartSubset J₀ p : Finset ι) ↔
      j = p.2.1 ∨ (j ∈ (J₀ : Finset ι) ∧ j ≠ Set.powersetCard.ofFinEmbEquiv.symm J₀ p.1) := by
  rw [pluckerChartSubset_def, Set.powersetCard.mem_coe_iff,
    Set.powersetCard.mem_ofFinEmb_iff_mem_range]
  change j ∈ Set.range (Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm J₀) p.1 p.2.1) ↔ _
  constructor
  · rintro ⟨t, rfl⟩
    by_cases htp : t = p.1
    · subst htp; simp
    · rw [Function.update_of_ne htp]
      refine Or.inr ⟨Set.powersetCard.mem_coe_iff.mpr
        ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J₀ _).mp ⟨t, rfl⟩), ?_⟩
      exact fun heq ↦ htp ((Set.powersetCard.ofFinEmbEquiv.symm J₀).injective heq)
  · rintro (rfl | ⟨hjJ₀, hjne⟩)
    · exact ⟨p.1, Function.update_self _ _ _⟩
    · obtain ⟨t, ht⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J₀ j).mpr
        (Set.powersetCard.mem_coe_iff.mp hjJ₀)
      have htp : t ≠ p.1 := fun htp ↦ hjne (ht ▸ htp ▸ rfl)
      exact ⟨t, by rw [Function.update_of_ne htp, ht]⟩

private lemma indicator_pluckerChartSubset {ι : Type*} [DecidableEq ι] [LinearOrder ι] {k : ℕ}
    (J₀ : Set.powersetCard ι k) (p : PluckerChartIdx J₀) (j : ι) :
    (if j ∈ (pluckerChartSubset J₀ p : Finset ι) then (1 : ℤ) else 0) =
      (if j ∈ (J₀ : Finset ι) then 1 else 0) +
        (if j = p.2.1 then 1 else 0) -
        (if j = Set.powersetCard.ofFinEmbEquiv.symm J₀ p.1 then 1 else 0) := by
  have hτ_mem : Set.powersetCard.ofFinEmbEquiv.symm J₀ p.1 ∈ (J₀ : Finset ι) :=
    Set.powersetCard.mem_coe_iff.mpr
      ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J₀ _).mp ⟨p.1, rfl⟩)
  by_cases hj : j ∈ (J₀ : Finset ι)
  · have hne2 : j ≠ p.2.1 := fun heq ↦ p.2.2 (heq ▸ hj)
    rcases eq_or_ne j (Set.powersetCard.ofFinEmbEquiv.symm J₀ p.1) with rfl | hjp
    · have hnot : (Set.powersetCard.ofFinEmbEquiv.symm J₀ p.1) ∉
          (pluckerChartSubset J₀ p : Finset ι) := by
        rw [mem_pluckerChartSubset_iff]
        tauto
      simp only [hnot, hj, hne2, ↓reduceIte]
      norm_num
    · have hmem : j ∈ (pluckerChartSubset J₀ p : Finset ι) := by
        rw [mem_pluckerChartSubset_iff]
        exact Or.inr ⟨hj, hjp⟩
      simp only [hmem, hj, hne2, hjp, ↓reduceIte]
      norm_num
  · have hnp : j ≠ Set.powersetCard.ofFinEmbEquiv.symm J₀ p.1 := fun heq ↦ hj (heq ▸ hτ_mem)
    rcases eq_or_ne j p.2.1 with rfl | h2
    · have hmem : p.2.1 ∈ (pluckerChartSubset J₀ p : Finset ι) := by
        rw [mem_pluckerChartSubset_iff]
        exact Or.inl rfl
      simp only [hmem, hj, hnp, ↓reduceIte]
      norm_num
    · have hnot : j ∉ (pluckerChartSubset J₀ p : Finset ι) := by
        rw [mem_pluckerChartSubset_iff]
        tauto
      simp only [hnot, hj, h2, hnp, ↓reduceIte]
      norm_num

/-- Diagonal torus scaling formula for the affine chart coordinates `pluckerChartRatio K J₀ p`. -/
theorem diagFunctionAlgEquiv_pluckerChartRatio (K : Type*) [Field K] {ι : Type*} [LinearOrder ι]
    {k : ℕ} (d : ι → Kˣ) (J₀ : Set.powersetCard ι k) (p : PluckerChartIdx J₀) :
    diagFunctionAlgEquiv K d (pluckerChartRatio K J₀ p) =
      (d p.2.1 * (d (Set.powersetCard.ofFinEmbEquiv.symm J₀ p.1))⁻¹ : Kˣ) •
        pluckerChartRatio K J₀ p := by
  classical
  let τ₀ := Set.powersetCard.ofFinEmbEquiv.symm J₀
  have hτ₀_mem : τ₀ p.1 ∈ (J₀ : Finset ι) := Set.powersetCard.mem_coe_iff.mpr
    ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J₀ _).mp ⟨p.1, rfl⟩)
  have hsub_eq : (pluckerChartSubset J₀ p : Finset ι) =
      insert p.2.1 ((J₀ : Finset ι).erase (τ₀ p.1)) := by
    ext j
    rw [mem_pluckerChartSubset_iff, Finset.mem_insert, Finset.mem_erase]
    tauto
  have hnotMem_erase : p.2.1 ∉ (J₀ : Finset ι).erase (τ₀ p.1) :=
    fun h ↦ p.2.2 (Finset.mem_of_mem_erase h)
  have hprod_sub : (∏ i ∈ (pluckerChartSubset J₀ p : Finset ι), (d i : K)) * (d (τ₀ p.1) : K) =
      (d p.2.1 : K) * (∏ i ∈ (J₀ : Finset ι), (d i : K)) := by
    rw [hsub_eq, Finset.prod_insert hnotMem_erase, mul_assoc,
      Finset.prod_erase_mul (J₀ : Finset ι) (fun i ↦ (d i : K)) hτ₀_mem]
  have hprod_J₀_ne : (∏ i ∈ (J₀ : Finset ι), (d i : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (d i).ne_zero
  have hratio : (∏ i ∈ (pluckerChartSubset J₀ p : Finset ι), (d i : K)) /
      (∏ i ∈ (J₀ : Finset ι), (d i : K)) =
      ((d p.2.1 * (d (τ₀ p.1))⁻¹ : Kˣ) : K) := by
    rw [div_eq_iff hprod_J₀_ne]
    apply mul_right_cancel₀ (d (τ₀ p.1)).ne_zero
    calc
      (∏ i ∈ (pluckerChartSubset J₀ p : Finset ι), (d i : K)) * (d (τ₀ p.1) : K)
          = (d p.2.1 : K) * (∏ i ∈ (J₀ : Finset ι), (d i : K)) := hprod_sub
      _ = ((d p.2.1 * (d (τ₀ p.1))⁻¹ : Kˣ) : K) * (∏ i ∈ (J₀ : Finset ι), (d i : K)) *
            (d (τ₀ p.1) : K) := by
          simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          field_simp [(d (τ₀ p.1)).ne_zero]
  apply Subtype.ext
  rw [coe_diagFunctionAlgEquiv_apply, IntermediateField.coe_smul, coe_pluckerChartRatio,
    map_zsmul, diagAmbientAlgEquiv_div_genericPluckerCoord, hratio, Units.smul_def, smul_comm]

/-- Affine chart cross-ratio $(y_{s, q} y_{s_0, q_0}) / (y_{s, q_0} y_{s_0, q})$ on chart `J₀`
anchored at `(s₀, q₀)`. -/
@[expose]
noncomputable def pluckerChartCrossRatio (K : Type*) [Field K] {ι : Type*} [LinearOrder ι]
    {k : ℕ} (J₀ : Set.powersetCard ι k) (s₀ : Fin k)
    (q₀ : {q : ι // q ∉ (J₀ : Finset ι)}) (p : PluckerChartIdx J₀) :
    ↥(PluckerFunctionField K ι k) :=
  (pluckerChartRatio K J₀ p * pluckerChartRatio K J₀ (s₀, q₀)) /
    (pluckerChartRatio K J₀ (p.1, q₀) * pluckerChartRatio K J₀ (s₀, p.2))

/-- Definitional equation for `pluckerChartCrossRatio`. -/
theorem pluckerChartCrossRatio_def (K : Type*) [Field K] {ι : Type*} [LinearOrder ι]
    {k : ℕ} (J₀ : Set.powersetCard ι k) (s₀ : Fin k)
    (q₀ : {q : ι // q ∉ (J₀ : Finset ι)}) (p : PluckerChartIdx J₀) :
    pluckerChartCrossRatio K J₀ s₀ q₀ p =
      (pluckerChartRatio K J₀ p * pluckerChartRatio K J₀ (s₀, q₀)) /
        (pluckerChartRatio K J₀ (p.1, q₀) * pluckerChartRatio K J₀ (s₀, p.2)) :=
  rfl

/-- The exchange vector associated to the four chart subsets `(p, (s₀, q₀), (p.1, q₀), (s₀, p.2))`
belongs to `Matrix.subsetIncidenceLeftKer k ι`. -/
theorem exchangeVector_chart_mem_leftKer {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {k : ℕ} (J₀ : Set.powersetCard ι k) (s₀ : Fin k)
    (q₀ : {q : ι // q ∉ (J₀ : Finset ι)}) (p : PluckerChartIdx J₀) :
    Matrix.exchangeVector
        (pluckerChartSubset J₀ p)
        (pluckerChartSubset J₀ (s₀, q₀))
        (pluckerChartSubset J₀ (p.1, q₀))
        (pluckerChartSubset J₀ (s₀, p.2)) ∈ Matrix.subsetIncidenceLeftKer k ι := by
  rw [Matrix.exchangeVector_mem_subsetIncidenceLeftKer_iff]
  intro j
  simp only [indicator_pluckerChartSubset]
  ring

private lemma laurentPluckerMonomial_pi_single_one (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {k : ℕ} (I : Set.powersetCard ι k) :
    (laurentPluckerMonomial K (Pi.single I (1 : ℤ)) : PluckerAmbientField K ι k) =
      genericPluckerCoord K ι k I := by
  rw [coe_laurentPluckerMonomial, Finset.prod_eq_single I]
  · simp
  · intro J _ hJI
    simp [Pi.single_eq_of_ne hJI]
  · intro hI
    exact absurd (Finset.mem_univ I) hI

private lemma int_units_coe_sq (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

/-- Every `pluckerChartCrossRatio` equals a sign `±1` times the Laurent monomial of the
corresponding exchange vector in `Matrix.subsetIncidenceLeftKer k ι`. -/
theorem pluckerChartCrossRatio_eq_sign_smul_laurent (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {k : ℕ} (hk : 1 ≤ k) (J₀ : Set.powersetCard ι k)
    (s₀ : Fin k) (q₀ : {q : ι // q ∉ (J₀ : Finset ι)}) (p : PluckerChartIdx J₀) :
    ∃ ε : ℤˣ,
      pluckerChartCrossRatio K J₀ s₀ q₀ p =
        (ε : ℤ) • laurentPluckerMonomialInField K hk
          (exchangeVector_chart_mem_leftKer J₀ s₀ q₀ p) := by
  let u₁ := pluckerChartSign J₀ p
  let u₂ := pluckerChartSign J₀ (s₀, q₀)
  let u₃ := pluckerChartSign J₀ (p.1, q₀)
  let u₄ := pluckerChartSign J₀ (s₀, p.2)
  refine ⟨u₁ * u₂ * u₃ * u₄, ?_⟩
  apply Subtype.ext
  have hexch : (laurentPluckerMonomial K
      (Matrix.exchangeVector
        (pluckerChartSubset J₀ p)
        (pluckerChartSubset J₀ (s₀, q₀))
        (pluckerChartSubset J₀ (p.1, q₀))
        (pluckerChartSubset J₀ (s₀, p.2))) : PluckerAmbientField K ι k) =
      (genericPluckerCoord K ι k (pluckerChartSubset J₀ p) *
        genericPluckerCoord K ι k (pluckerChartSubset J₀ (s₀, q₀))) /
      (genericPluckerCoord K ι k (pluckerChartSubset J₀ (p.1, q₀)) *
        genericPluckerCoord K ι k (pluckerChartSubset J₀ (s₀, p.2))) := by
    rw [Matrix.exchangeVector_def, laurentPluckerMonomial_sub, laurentPluckerMonomial_sub,
      laurentPluckerMonomial_add]
    simp only [IntermediateField.coe_div, IntermediateField.coe_mul,
      laurentPluckerMonomial_pi_single_one, div_div]
  rw [pluckerChartCrossRatio_def, IntermediateField.coe_div, IntermediateField.coe_mul,
    IntermediateField.coe_mul, zsmul_eq_mul, IntermediateField.coe_mul,
    SubringClass.coe_intCast, coe_laurentPluckerMonomialInField,
    ← coe_laurentPluckerMonomial, coe_pluckerChartRatio, coe_pluckerChartRatio,
    coe_pluckerChartRatio, coe_pluckerChartRatio, hexch]
  have hJ₀_ne : genericPluckerCoord K ι k J₀ ≠ 0 := genericPluckerCoord_ne_zero K ι k J₀
  have hI₂_ne : genericPluckerCoord K ι k (pluckerChartSubset J₀ (p.1, q₀)) ≠ 0 :=
    genericPluckerCoord_ne_zero K ι k _
  have hJ₂_ne : genericPluckerCoord K ι k (pluckerChartSubset J₀ (s₀, p.2)) ≠ 0 :=
    genericPluckerCoord_ne_zero K ι k _
  have hu₃_ne : ((u₃ : ℤ) : PluckerAmbientField K ι k) ≠ 0 := by
    rcases Int.units_eq_one_or u₃ with h | h <;> simp [h]
  have hu₄_ne : ((u₄ : ℤ) : PluckerAmbientField K ι k) ≠ 0 := by
    rcases Int.units_eq_one_or u₄ with h | h <;> simp [h]
  have hu₃_sq : ((u₃ : ℤ) : PluckerAmbientField K ι k) *
      ((u₃ : ℤ) : PluckerAmbientField K ι k) = 1 := by
    rcases Int.units_eq_one_or u₃ with h | h <;> simp [h]
  have hu₄_sq : ((u₄ : ℤ) : PluckerAmbientField K ι k) *
      ((u₄ : ℤ) : PluckerAmbientField K ι k) = 1 := by
    rcases Int.units_eq_one_or u₄ with h | h <;> simp [h]
  simp only [zsmul_eq_mul, Units.val_mul, Int.cast_mul]
  field_simp [hJ₀_ne, hI₂_ne, hJ₂_ne, hu₃_ne, hu₄_ne]
  rw [div_eq_iff (mul_ne_zero hu₃_ne hu₄_ne)]
  change ((u₁ : ℤ) : PluckerAmbientField K ι k) *
      genericPluckerCoord K ι k (pluckerChartSubset J₀ p) *
      ((u₂ : ℤ) : PluckerAmbientField K ι k) *
      genericPluckerCoord K ι k (pluckerChartSubset J₀ (s₀, q₀)) =
    genericPluckerCoord K ι k (pluckerChartSubset J₀ p) *
      genericPluckerCoord K ι k (pluckerChartSubset J₀ (s₀, q₀)) *
      ((u₁ : ℤ) : PluckerAmbientField K ι k) * ((u₂ : ℤ) : PluckerAmbientField K ι k) *
      ((u₃ : ℤ) : PluckerAmbientField K ι k) * ((u₄ : ℤ) : PluckerAmbientField K ι k) *
      (((u₃ : ℤ) : PluckerAmbientField K ι k) * ((u₄ : ℤ) : PluckerAmbientField K ι k))
  calc
    ((u₁ : ℤ) : PluckerAmbientField K ι k) *
        genericPluckerCoord K ι k (pluckerChartSubset J₀ p) *
        ((u₂ : ℤ) : PluckerAmbientField K ι k) *
        genericPluckerCoord K ι k (pluckerChartSubset J₀ (s₀, q₀))
        = genericPluckerCoord K ι k (pluckerChartSubset J₀ p) *
            genericPluckerCoord K ι k (pluckerChartSubset J₀ (s₀, q₀)) *
            ((u₁ : ℤ) : PluckerAmbientField K ι k) * ((u₂ : ℤ) : PluckerAmbientField K ι k) *
            (((u₃ : ℤ) : PluckerAmbientField K ι k) * ((u₃ : ℤ) : PluckerAmbientField K ι k)) *
            (((u₄ : ℤ) : PluckerAmbientField K ι k) * ((u₄ : ℤ) : PluckerAmbientField K ι k)) := by
          rw [hu₃_sq, hu₄_sq]; ring
    _ = genericPluckerCoord K ι k (pluckerChartSubset J₀ p) *
          genericPluckerCoord K ι k (pluckerChartSubset J₀ (s₀, q₀)) *
          ((u₁ : ℤ) : PluckerAmbientField K ι k) * ((u₂ : ℤ) : PluckerAmbientField K ι k) *
          ((u₃ : ℤ) : PluckerAmbientField K ι k) * ((u₄ : ℤ) : PluckerAmbientField K ι k) *
          (((u₃ : ℤ) : PluckerAmbientField K ι k) * ((u₄ : ℤ) : PluckerAmbientField K ι k)) := by
        ring

/-- Every `pluckerChartCrossRatio` lies in `pluckerTorusInvariantField K ι k`. -/
theorem pluckerChartCrossRatio_mem_torusInvariantField (K : Type*) [Field K] {ι : Type*}
    [LinearOrder ι] {k : ℕ} (J₀ : Set.powersetCard ι k) (s₀ : Fin k)
    (q₀ : {q : ι // q ∉ (J₀ : Finset ι)}) (p : PluckerChartIdx J₀) :
    pluckerChartCrossRatio K J₀ s₀ q₀ p ∈ pluckerTorusInvariantField K ι k := by
  rw [mem_pluckerTorusInvariantField_iff]
  intro d
  rw [pluckerChartCrossRatio_def, map_div₀, map_mul, map_mul,
    diagFunctionAlgEquiv_pluckerChartRatio, diagFunctionAlgEquiv_pluckerChartRatio,
    diagFunctionAlgEquiv_pluckerChartRatio, diagFunctionAlgEquiv_pluckerChartRatio]
  let τ₀ := Set.powersetCard.ofFinEmbEquiv.symm J₀
  have hne : ∀ s : Fin k, (d (τ₀ s) : K) ≠ 0 := fun s ↦ (d (τ₀ s)).ne_zero
  have hq : (d p.2.1 : K) ≠ 0 := (d p.2.1).ne_zero
  have hq₀ : (d q₀.1 : K) ≠ 0 := (d q₀.1).ne_zero
  have hy₁ : pluckerChartRatio K J₀ (p.1, q₀) ≠ 0 := pluckerChartRatio_ne_zero K J₀ (p.1, q₀)
  have hy₂ : pluckerChartRatio K J₀ (s₀, p.2) ≠ 0 := pluckerChartRatio_ne_zero K J₀ (s₀, p.2)
  simp only [Units.smul_def, Algebra.smul_def, Units.val_mul, Units.val_inv_eq_inv_val,
    map_mul, map_inv₀]
  have hscal :
      ((algebraMap K ↥(PluckerFunctionField K ι k)) (d p.2.1 : K) *
        ((algebraMap K ↥(PluckerFunctionField K ι k)) (d (τ₀ p.1) : K))⁻¹) *
      ((algebraMap K ↥(PluckerFunctionField K ι k)) (d q₀.1 : K) *
        ((algebraMap K ↥(PluckerFunctionField K ι k)) (d (τ₀ s₀) : K))⁻¹) =
      ((algebraMap K ↥(PluckerFunctionField K ι k)) (d q₀.1 : K) *
        ((algebraMap K ↥(PluckerFunctionField K ι k)) (d (τ₀ p.1) : K))⁻¹) *
      ((algebraMap K ↥(PluckerFunctionField K ι k)) (d p.2.1 : K) *
        ((algebraMap K ↥(PluckerFunctionField K ι k)) (d (τ₀ s₀) : K))⁻¹) := by ring
  calc
    ((algebraMap K _ (d p.2.1 : K) * (algebraMap K _ (d (τ₀ p.1) : K))⁻¹) *
        pluckerChartRatio K J₀ p *
        ((algebraMap K _ (d q₀.1 : K) * (algebraMap K _ (d (τ₀ s₀) : K))⁻¹) *
          pluckerChartRatio K J₀ (s₀, q₀))) /
      ((algebraMap K _ (d q₀.1 : K) * (algebraMap K _ (d (τ₀ p.1) : K))⁻¹) *
        pluckerChartRatio K J₀ (p.1, q₀) *
        ((algebraMap K _ (d p.2.1 : K) * (algebraMap K _ (d (τ₀ s₀) : K))⁻¹) *
          pluckerChartRatio K J₀ (s₀, p.2)))
        = (((algebraMap K _ (d p.2.1 : K) * (algebraMap K _ (d (τ₀ p.1) : K))⁻¹) *
            (algebraMap K _ (d q₀.1 : K) * (algebraMap K _ (d (τ₀ s₀) : K))⁻¹)) *
            (pluckerChartRatio K J₀ p * pluckerChartRatio K J₀ (s₀, q₀))) /
          (((algebraMap K _ (d q₀.1 : K) * (algebraMap K _ (d (τ₀ p.1) : K))⁻¹) *
            (algebraMap K _ (d p.2.1 : K) * (algebraMap K _ (d (τ₀ s₀) : K))⁻¹)) *
            (pluckerChartRatio K J₀ (p.1, q₀) * pluckerChartRatio K J₀ (s₀, p.2))) := by ring
    _ = (pluckerChartRatio K J₀ p * pluckerChartRatio K J₀ (s₀, q₀)) /
          (pluckerChartRatio K J₀ (p.1, q₀) * pluckerChartRatio K J₀ (s₀, p.2)) := by
        rw [hscal]
        refine mul_div_mul_left _ _ (mul_ne_zero ?_ ?_)
        · exact mul_ne_zero ((map_ne_zero (algebraMap K _)).mpr hq₀)
            (inv_ne_zero ((map_ne_zero (algebraMap K _)).mpr (hne p.1)))
        · exact mul_ne_zero ((map_ne_zero (algebraMap K _)).mpr hq)
            (inv_ne_zero ((map_ne_zero (algebraMap K _)).mpr (hne s₀)))

/-- Explicit ratio formula for `laurentPluckerMonomialInField` on `Matrix.witness24Vec1`:
$(p_{01} p_{23}) / (p_{03} p_{12})$. -/
theorem laurentPluckerMonomialInField_witness24Vec1 (K : Type*) [Field K] :
    (laurentPluckerMonomialInField K (by decide : 1 ≤ 2) Matrix.witness24Vec1_mem :
      PluckerAmbientField K (Fin 4) 2) =
      (genericPluckerCoord K (Fin 4) 2 (Matrix.fin4PairEquiv 0) *
        genericPluckerCoord K (Fin 4) 2 (Matrix.fin4PairEquiv 5)) /
      (genericPluckerCoord K (Fin 4) 2 (Matrix.fin4PairEquiv 2) *
        genericPluckerCoord K (Fin 4) 2 (Matrix.fin4PairEquiv 3)) := by
  rw [coe_laurentPluckerMonomialInField, ← Equiv.prod_comp Matrix.fin4PairEquiv]
  have h1 := congrFun Matrix.witness24Vec1_comp_fin4PairEquiv
  simp only [Function.comp_apply] at h1
  simp_rw [h1]
  rw [Fin.prod_univ_six]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zpow_one, zpow_zero, zpow_neg_one, mul_one]
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- Explicit ratio formula for `laurentPluckerMonomialInField` on `Matrix.witness24Vec2`:
$(p_{02} p_{13}) / (p_{03} p_{12})$. -/
theorem laurentPluckerMonomialInField_witness24Vec2 (K : Type*) [Field K] :
    (laurentPluckerMonomialInField K (by decide : 1 ≤ 2) Matrix.witness24Vec2_mem :
      PluckerAmbientField K (Fin 4) 2) =
      (genericPluckerCoord K (Fin 4) 2 (Matrix.fin4PairEquiv 1) *
        genericPluckerCoord K (Fin 4) 2 (Matrix.fin4PairEquiv 4)) /
      (genericPluckerCoord K (Fin 4) 2 (Matrix.fin4PairEquiv 2) *
        genericPluckerCoord K (Fin 4) 2 (Matrix.fin4PairEquiv 3)) := by
  rw [coe_laurentPluckerMonomialInField, ← Equiv.prod_comp Matrix.fin4PairEquiv]
  have h2 := congrFun Matrix.witness24Vec2_comp_fin4PairEquiv
  simp only [Function.comp_apply] at h2
  simp_rw [h2]
  rw [Fin.prod_univ_six]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zpow_one, zpow_zero, zpow_neg_one, mul_one]
  rw [div_eq_mul_inv, mul_inv]
  ring

end ChartCrossRatios

end Module.Grassmannian
