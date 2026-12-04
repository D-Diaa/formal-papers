/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.CrossRatio

/-!
# Configuration Moduli Spaces of Genus-Zero Marked Projective Lines

For a field `K` and an integer `m`, the genus-zero marked configuration space
`AlgebraicGeometry.GenusZeroMarked K m` parametrizes `PGL(2, K)`-equivalence classes of ordered
`m`-tuples of pairwise distinct points on the projective line `OnePoint K` (`Fin m ↪ OnePoint K`).

When `m = n + 3`, sharp triple transitivity of `PGL(2, K)` on `OnePoint K` identifies
`GenusZeroMarked K (n + 3)` canonically with the affine hyperplane-arrangement complement
`GenusZeroMarked.chartDomain K n` consisting of injective tuples `x : Fin n → K` avoiding `0` and
`1`, via normalization of the first three marked points to `(0, 1, ∞)` and evaluation of
`OnePoint.crossRatio` at the remaining `n` marked points.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `AlgebraicGeometry.GenusZeroMarked`: `PGL(2, K)`-orbits on `Fin m ↪ OnePoint K`.
* `AlgebraicGeometry.GenusZeroMarked.mk`: quotient projection from `Fin m ↪ OnePoint K`.
* `AlgebraicGeometry.GenusZeroMarked.forgetEmb`, `AlgebraicGeometry.GenusZeroMarked.forget`:
  functorial multi-point and single-point forgetful maps induced by index embeddings.
* `AlgebraicGeometry.GenusZeroMarked.instMulActionPerm`: canonical `Equiv.Perm (Fin m)` action
  permuting marked points.
* `AlgebraicGeometry.GenusZeroMarked.chartDomain`: the arrangement complement
  `{ x : Fin n → K | (∀ i, x i ≠ 0 ∧ x i ≠ 1) ∧ Function.Injective x }`.
* `AlgebraicGeometry.GenusZeroMarked.chartEmbedding`,
  `AlgebraicGeometry.GenusZeroMarked.chartMap`,
  `AlgebraicGeometry.GenusZeroMarked.chartCoord`,
  `AlgebraicGeometry.GenusZeroMarked.chartEquiv`: explicit two-sided bijection between
  `chartDomain K n` and `GenusZeroMarked K (n + 3)`.
* `AlgebraicGeometry.GenusZeroMarked.chartPermEquiv`: conjugated `Equiv.Perm (Fin (n + 3))` action
  on `chartDomain K n` given by normalized cross-ratios.

## Main results

* `AlgebraicGeometry.GenusZeroMarked.instSubsingletonThree`,
  `AlgebraicGeometry.GenusZeroMarked.instUniqueThree`: uniqueness of the three-pointed moduli
  space `GenusZeroMarked K 3`.
* `AlgebraicGeometry.GenusZeroMarked.chartEquiv`: canonical bijection between `chartDomain K n`
  and `GenusZeroMarked K (n + 3)`.
* `AlgebraicGeometry.GenusZeroMarked.chartPermEquiv_one`,
  `AlgebraicGeometry.GenusZeroMarked.chartPermEquiv_mul`,
  `AlgebraicGeometry.GenusZeroMarked.chartPermEquiv_apply_coe`: group action laws and explicit
  cross-ratio coordinate formula for the conjugated symmetric-group action.

## References

* F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks $M_{g,n}$*,
  Math. Scand. **52** (1983), 161–199.
* S. Keel, *Intersection theory of moduli space of stable $n$-pointed curves of genus zero*,
  Trans. Amer. Math. Soc. **330** (1992), 545–574.
-/

public section

noncomputable section

open scoped MatrixGroups OnePoint

namespace AlgebraicGeometry

/-- The configuration moduli space `M_{0,m}(K)` of `PGL(2, K)`-equivalence classes of ordered
`m`-tuples of pairwise distinct points on the projective line `OnePoint K`. -/
@[expose]
def GenusZeroMarked (K : Type*) [Field K] [DecidableEq K] (m : ℕ) : Type _ :=
  MulAction.orbitRel.Quotient PGL(2, K) (Fin m ↪ OnePoint K)

namespace GenusZeroMarked

section PermConfig

/-- Left `Equiv.Perm (Fin m)` action on `Fin m ↪ α` defined by precomposing with `σ.symm`. -/
def permConfig {α : Type*} {m : ℕ} (σ : Equiv.Perm (Fin m)) (z : Fin m ↪ α) : Fin m ↪ α :=
  σ.symm.toEmbedding.trans z

@[simp, grind =]
theorem permConfig_apply {α : Type*} {m : ℕ} (σ : Equiv.Perm (Fin m)) (z : Fin m ↪ α)
    (i : Fin m) : permConfig σ z i = z (σ.symm i) := by
  rfl

@[simp]
theorem permConfig_one {α : Type*} {m : ℕ} (z : Fin m ↪ α) :
    permConfig 1 z = z := by
  ext i
  rfl

/-- Multiplicativity of the left `Equiv.Perm (Fin m)` action on embeddings `Fin m ↪ α`. -/
theorem permConfig_mul {α : Type*} {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (z : Fin m ↪ α) :
    permConfig (σ * τ) z = permConfig σ (permConfig τ z) := by
  ext i
  rfl

end PermConfig

section Basic

variable {K : Type*} [Field K] [DecidableEq K]

/-- Quotient constructor sending a configuration `z : Fin m ↪ OnePoint K` of `m` pairwise distinct
points on `OnePoint K` to its `PGL(2, K)`-equivalence class in `GenusZeroMarked K m`. -/
def mk {m : ℕ} (z : Fin m ↪ OnePoint K) : GenusZeroMarked K m :=
  Quotient.mk'' z

/-- Induction principle for `GenusZeroMarked K m`. -/
@[elab_as_elim]
theorem ind {m : ℕ} {P : GenusZeroMarked K m → Prop} (h : ∀ z : Fin m ↪ OnePoint K, P (mk z))
    (q : GenusZeroMarked K m) : P q :=
  Quotient.inductionOn' q h

/-- Two configurations `z, w : Fin m ↪ OnePoint K` define the same class in `GenusZeroMarked K m`
if and only if some `γ : PGL(2, K)` carries `z` to `w` pointwise. -/
@[simp, grind =]
theorem mk_eq_mk_iff {m : ℕ} {z w : Fin m ↪ OnePoint K} :
    mk z = mk w ↔ ∃ γ : PGL(2, K), ∀ i : Fin m, γ • z i = w i := by
  unfold GenusZeroMarked mk
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨γ⁻¹, fun i ↦ inv_smul_smul γ (w i)⟩
  · rintro ⟨γ, hγ⟩
    refine ⟨γ⁻¹, ?_⟩
    ext i
    change γ⁻¹ • w i = z i
    rw [← hγ i, inv_smul_smul]

@[simp]
theorem mk_pgl_smul {m : ℕ} (γ : PGL(2, K)) (z : Fin m ↪ OnePoint K) :
    mk (γ • z) = mk z :=
  mk_eq_mk_iff.mpr ⟨γ⁻¹, fun i ↦ inv_smul_smul γ (z i)⟩

/-- Multi-point forgetful map `GenusZeroMarked K m → GenusZeroMarked K r` induced by an injection
`e : Fin r ↪ Fin m` selecting `r` marked indices. -/
def forgetEmb {r m : ℕ} (e : Fin r ↪ Fin m) : GenusZeroMarked K m → GenusZeroMarked K r :=
  Quotient.lift (fun z ↦ mk (e.trans z)) fun z w hzw ↦ by
    obtain ⟨γ, rfl⟩ := hzw
    exact mk_eq_mk_iff.mpr ⟨γ⁻¹, fun i ↦ inv_smul_smul γ (w (e i))⟩

@[simp, grind =]
theorem forgetEmb_mk {r m : ℕ} (e : Fin r ↪ Fin m) (z : Fin m ↪ OnePoint K) :
    forgetEmb e (mk z) = mk (e.trans z) := by
  rfl

@[simp]
theorem forgetEmb_refl (m : ℕ) (q : GenusZeroMarked K m) :
    forgetEmb (Function.Embedding.refl (Fin m)) q = q := by
  induction q using ind with | h z => rfl

/-- Functoriality of multi-point forgetful maps under composition of index embeddings. -/
theorem forgetEmb_trans {s r m : ℕ} (d : Fin s ↪ Fin r) (e : Fin r ↪ Fin m)
    (q : GenusZeroMarked K m) :
    forgetEmb d (forgetEmb e q) = forgetEmb (d.trans e) q := by
  induction q using ind with | h z => rfl

/-- Single-point forgetful map `GenusZeroMarked K (m + 1) → GenusZeroMarked K m` forgetting the
`i`-th marked point via `Fin.succAboveEmb i`. -/
def forget {m : ℕ} (i : Fin (m + 1)) : GenusZeroMarked K (m + 1) → GenusZeroMarked K m :=
  forgetEmb (Fin.succAboveEmb i)

/-- Definitional unfolding of `forget` as `forgetEmb (Fin.succAboveEmb i)`. -/
theorem forget_def {m : ℕ} (i : Fin (m + 1)) :
    forget (K := K) i = forgetEmb (Fin.succAboveEmb i) := by
  rfl

@[simp, grind =]
theorem forget_mk {m : ℕ} (i : Fin (m + 1)) (z : Fin (m + 1) ↪ OnePoint K) :
    forget i (mk z) = mk ((Fin.succAboveEmb i).trans z) := by
  rfl

/-- Canonical left `Equiv.Perm (Fin m)` action on `GenusZeroMarked K m` permuting the `m` marked
points. -/
instance instMulActionPerm {m : ℕ} : MulAction (Equiv.Perm (Fin m)) (GenusZeroMarked K m) where
  smul σ := Quotient.lift (fun z ↦ mk (permConfig σ z)) fun z w hzw ↦ by
    obtain ⟨γ, rfl⟩ := hzw
    exact mk_eq_mk_iff.mpr ⟨γ⁻¹, fun i ↦ inv_smul_smul γ (w (σ.symm i))⟩
  one_smul q := by
    induction q using ind with | h z =>
      change mk (permConfig 1 z) = mk z
      rw [permConfig_one]
  mul_smul σ τ q := by
    induction q using ind with | h z =>
      change mk (permConfig (σ * τ) z) = mk (permConfig σ (permConfig τ z))
      rw [permConfig_mul]

@[simp, grind =]
theorem perm_smul_mk {m : ℕ} (σ : Equiv.Perm (Fin m)) (z : Fin m ↪ OnePoint K) :
    σ • mk z = mk (permConfig σ z) := by
  rfl

/-- Compatibility between index embeddings and the symmetric group action on marked points. -/
theorem forgetEmb_perm_smul {r m : ℕ} (e : Fin r ↪ Fin m) (σ : Equiv.Perm (Fin m))
    (q : GenusZeroMarked K m) :
    forgetEmb e (σ • q) = forgetEmb (e.trans σ.symm.toEmbedding) q := by
  induction q using ind with | h z =>
    rw [perm_smul_mk, forgetEmb_mk, forgetEmb_mk]
    rfl

end Basic

section ThreePointed

/-- The standard three-point reference configuration `(0, 1, ∞)` on `OnePoint K`. -/
def baseThreeConfig (K : Type*) [Field K] : Fin 3 ↪ OnePoint K :=
  ⟨![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

@[simp]
theorem baseThreeConfig_zero {K : Type*} [Field K] :
    baseThreeConfig K 0 = ((0 : K) : OnePoint K) := by
  rfl

@[simp]
theorem baseThreeConfig_one {K : Type*} [Field K] :
    baseThreeConfig K 1 = ((1 : K) : OnePoint K) := by
  rfl

@[simp]
theorem baseThreeConfig_two {K : Type*} [Field K] :
    baseThreeConfig K 2 = (OnePoint.infty : OnePoint K) := by
  rfl

variable {K : Type*} [Field K] [DecidableEq K]

/-- Sharp triple transitivity of `PGL(2, K)` makes `GenusZeroMarked K 3` a subsingleton. -/
instance instSubsingletonThree : Subsingleton (GenusZeroMarked K 3) where
  allEq q₁ q₂ := by
    induction q₁ using ind with | h z =>
    induction q₂ using ind with | h w =>
    have hz01 : z 0 ≠ z 1 := z.injective.ne (by decide)
    have hz02 : z 0 ≠ z 2 := z.injective.ne (by decide)
    have hz12 : z 1 ≠ z 2 := z.injective.ne (by decide)
    have hw01 : w 0 ≠ w 1 := w.injective.ne (by decide)
    have hw02 : w 0 ≠ w 2 := w.injective.ne (by decide)
    have hw12 : w 1 ≠ w 2 := w.injective.ne (by decide)
    obtain ⟨γz, ⟨hgz0, hgz1, hgz2⟩, -⟩ :=
      OnePoint.existsUnique_pgl_smul_zero_one_infty_eq hz01 hz02 hz12
    obtain ⟨γw, ⟨hgw0, hgw1, hgw2⟩, -⟩ :=
      OnePoint.existsUnique_pgl_smul_zero_one_infty_eq hw01 hw02 hw12
    refine mk_eq_mk_iff.mpr ⟨γw * γz⁻¹, fun i ↦ ?_⟩
    fin_cases i <;> dsimp
    · rw [mul_smul, inv_smul_eq_iff.mpr hgz0.symm, hgw0]
    · rw [mul_smul, inv_smul_eq_iff.mpr hgz1.symm, hgw1]
    · rw [mul_smul, inv_smul_eq_iff.mpr hgz2.symm, hgw2]

/-- Default inhabitant of `GenusZeroMarked K 3` represented by `(0, 1, ∞)`. -/
instance instInhabitedThree : Inhabited (GenusZeroMarked K 3) :=
  ⟨mk (baseThreeConfig K)⟩

/-- `GenusZeroMarked K 3` has a unique point over every field `K`. -/
instance instUniqueThree : Unique (GenusZeroMarked K 3) :=
  uniqueOfSubsingleton (mk (baseThreeConfig K))

end ThreePointed

section AffineChart

/-- The hyperplane arrangement complement `K^n \ A_n` parametrizing `GenusZeroMarked K (n + 3)`,
consisting of injective tuples `x : Fin n → K` avoiding `0` and `1`. -/
def chartDomain (K : Type*) [Zero K] [One K] (n : ℕ) : Set (Fin n → K) :=
  { x : Fin n → K | (∀ i : Fin n, x i ≠ 0 ∧ x i ≠ 1) ∧ Function.Injective x }

/-- Definitional characterization of `chartDomain K n`. -/
theorem chartDomain_def (K : Type*) [Zero K] [One K] (n : ℕ) :
    chartDomain K n =
      { x : Fin n → K | (∀ i : Fin n, x i ≠ 0 ∧ x i ≠ 1) ∧ Function.Injective x } := by
  rfl

@[simp, grind =]
theorem mem_chartDomain_iff {K : Type*} [Zero K] [One K] {n : ℕ} {x : Fin n → K} :
    x ∈ chartDomain K n ↔ (∀ i : Fin n, x i ≠ 0 ∧ x i ≠ 1) ∧ Function.Injective x := by
  rfl

/-- Raw tuple `(0, 1, ∞, x_0, ..., x_{n-1}) : Fin (n + 3) → OnePoint K` for `x : Fin n → K`. -/
def chartTuple {K : Type*} [Zero K] [One K] {n : ℕ} (x : Fin n → K) (i : Fin (n + 3)) :
    OnePoint K :=
  if h0 : i.1 = 0 then ((0 : K) : OnePoint K)
  else if h1 : i.1 = 1 then ((1 : K) : OnePoint K)
  else if h2 : i.1 = 2 then OnePoint.infty
  else (x ⟨i.1 - 3, by omega⟩ : OnePoint K)

@[simp]
theorem chartTuple_zero {K : Type*} [Zero K] [One K] {n : ℕ} (x : Fin n → K) :
    chartTuple x 0 = ((0 : K) : OnePoint K) := by
  simp [chartTuple]

@[simp]
theorem chartTuple_one {K : Type*} [Zero K] [One K] {n : ℕ} (x : Fin n → K) :
    chartTuple x 1 = ((1 : K) : OnePoint K) := by
  simp [chartTuple]

@[simp]
theorem chartTuple_two {K : Type*} [Zero K] [One K] {n : ℕ} (x : Fin n → K) :
    chartTuple x ⟨2, by omega⟩ = (OnePoint.infty : OnePoint K) := by
  simp [chartTuple]

@[simp]
theorem chartTuple_add_three {K : Type*} [Zero K] [One K] {n : ℕ} (x : Fin n → K) (j : Fin n) :
    chartTuple x ⟨j.1 + 3, by omega⟩ = (x j : OnePoint K) := by
  simp [chartTuple]

private lemma chartTuple_of_three_le {K : Type*} [Zero K] [One K] {n : ℕ} (x : Fin n → K)
    {i : Fin (n + 3)} (hi : 3 ≤ i.1) :
    chartTuple x i = (x ⟨i.1 - 3, by omega⟩ : OnePoint K) := by
  have h0 : i.1 ≠ 0 := by omega
  have h1 : i.1 ≠ 1 := by omega
  have h2 : i.1 ≠ 2 := by omega
  simp [chartTuple, h0, h1, h2]

private lemma chartTuple_three_le_ne {K : Type*} [Zero K] [One K] {n : ℕ} {x : Fin n → K}
    (hx01 : ∀ j : Fin n, x j ≠ 0 ∧ x j ≠ 1) {i : Fin (n + 3)} (hi : 3 ≤ i.1) :
    chartTuple x i ≠ ((0 : K) : OnePoint K) ∧
      chartTuple x i ≠ ((1 : K) : OnePoint K) ∧
      chartTuple x i ≠ (OnePoint.infty : OnePoint K) := by
  rw [chartTuple_of_three_le x hi]
  refine ⟨?_, ?_, OnePoint.coe_ne_infty _⟩
  · intro h
    exact (hx01 ⟨i.1 - 3, by omega⟩).1 (OnePoint.coe_injective h)
  · intro h
    exact (hx01 ⟨i.1 - 3, by omega⟩).2 (OnePoint.coe_injective h)

private lemma chartTuple_injective {K : Type*} [Zero K] [One K] [NeZero (1 : K)] {n : ℕ}
    {x : Fin n → K} (hx01 : ∀ j : Fin n, x j ≠ 0 ∧ x j ≠ 1) (hxinj : Function.Injective x) :
    Function.Injective (chartTuple x) := by
  intro i j hij
  wlog hi_le : i.1 ≤ j.1 generalizing i j
  · exact (this hij.symm (by omega)).symm
  by_cases hi0 : i.1 = 0
  · have hci : chartTuple x i = ((0 : K) : OnePoint K) := by
      rw [show i = 0 from Fin.ext hi0, chartTuple_zero]
    rw [hci] at hij
    by_cases hj0 : j.1 = 0
    · exact Fin.ext (by omega)
    · by_cases hj1 : j.1 = 1
      · rw [show j = 1 from Fin.ext hj1, chartTuple_one] at hij
        exact absurd (OnePoint.coe_injective hij) zero_ne_one
      · by_cases hj2 : j.1 = 2
        · rw [show j = ⟨2, by omega⟩ from Fin.ext hj2, chartTuple_two] at hij
          exact absurd hij (OnePoint.coe_ne_infty 0)
        · exact absurd hij.symm (chartTuple_three_le_ne hx01 (by omega)).1
  · by_cases hi1 : i.1 = 1
    · have hci : chartTuple x i = ((1 : K) : OnePoint K) := by
        rw [show i = 1 from Fin.ext hi1, chartTuple_one]
      rw [hci] at hij
      by_cases hj1 : j.1 = 1
      · exact Fin.ext (by omega)
      · by_cases hj2 : j.1 = 2
        · rw [show j = ⟨2, by omega⟩ from Fin.ext hj2, chartTuple_two] at hij
          exact absurd hij (OnePoint.coe_ne_infty 1)
        · exact absurd hij.symm (chartTuple_three_le_ne hx01 (by omega)).2.1
    · by_cases hi2 : i.1 = 2
      · have hci : chartTuple x i = (OnePoint.infty : OnePoint K) := by
          rw [show i = ⟨2, by omega⟩ from Fin.ext hi2, chartTuple_two]
        rw [hci] at hij
        by_cases hj2 : j.1 = 2
        · exact Fin.ext (by omega)
        · exact absurd hij.symm (chartTuple_three_le_ne hx01 (by omega)).2.2
      · rw [chartTuple_of_three_le x (by omega), chartTuple_of_three_le x (by omega)] at hij
        have hidx := congrArg Fin.val (hxinj (OnePoint.coe_injective hij))
        dsimp at hidx
        exact Fin.ext (by omega)

/-- For `x ∈ chartDomain K n`, the tuple `(0, 1, ∞, x_0, ..., x_{n-1})` is an injective map
`Fin (n + 3) ↪ OnePoint K`. -/
def chartEmbedding {K : Type*} [Zero K] [One K] [NeZero (1 : K)] {n : ℕ}
    (x : chartDomain K n) : Fin (n + 3) ↪ OnePoint K where
  toFun := chartTuple x.1
  inj' := chartTuple_injective x.2.1 x.2.2

@[simp]
theorem chartEmbedding_apply {K : Type*} [Zero K] [One K] [NeZero (1 : K)] {n : ℕ}
    (x : chartDomain K n) (i : Fin (n + 3)) :
    chartEmbedding x i = chartTuple x.1 i := by
  rfl

variable {K : Type*} [Field K] [DecidableEq K]

/-- The affine chart parameterization `ψ_n : chartDomain K n → GenusZeroMarked K (n + 3)` sending
`x` to `[0, 1, ∞, x_0, ..., x_{n-1}]`. -/
def chartMap {n : ℕ} (x : chartDomain K n) : GenusZeroMarked K (n + 3) :=
  mk (chartEmbedding x)

/-- Definitional unfolding of `chartMap x` as `mk (chartEmbedding x)`. -/
theorem chartMap_def {n : ℕ} (x : chartDomain K n) :
    chartMap x = mk (chartEmbedding x) := by
  rfl

private lemma fin_ne_of_val_ne {m a b : ℕ} {ha : a < m} {hb : b < m} (hab : a ≠ b) :
    (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ :=
  fun h ↦ hab (congrArg Fin.val h)

private lemma existsUnique_field_crossRatio {n : ℕ} (z : Fin (n + 3) ↪ OnePoint K) (j : Fin n) :
    ∃! c : K, (c ≠ 0 ∧ c ≠ 1) ∧
      OnePoint.crossRatio (z ⟨0, by omega⟩) (z ⟨1, by omega⟩) (z ⟨2, by omega⟩)
        (z ⟨j.1 + 3, by omega⟩) = (c : OnePoint K) := by
  have h01 : z ⟨0, by omega⟩ ≠ z ⟨1, by omega⟩ := z.injective.ne (fin_ne_of_val_ne (by omega))
  have h02 : z ⟨0, by omega⟩ ≠ z ⟨2, by omega⟩ := z.injective.ne (fin_ne_of_val_ne (by omega))
  have h12 : z ⟨1, by omega⟩ ≠ z ⟨2, by omega⟩ := z.injective.ne (fin_ne_of_val_ne (by omega))
  have hj0 : z ⟨j.1 + 3, by omega⟩ ≠ z ⟨0, by omega⟩ :=
    z.injective.ne (fin_ne_of_val_ne (by omega))
  have hj1 : z ⟨j.1 + 3, by omega⟩ ≠ z ⟨1, by omega⟩ :=
    z.injective.ne (fin_ne_of_val_ne (by omega))
  have hj2 : z ⟨j.1 + 3, by omega⟩ ≠ z ⟨2, by omega⟩ :=
    z.injective.ne (fin_ne_of_val_ne (by omega))
  have hne_inf : OnePoint.crossRatio (z ⟨0, by omega⟩) (z ⟨1, by omega⟩) (z ⟨2, by omega⟩)
      (z ⟨j.1 + 3, by omega⟩) ≠ OnePoint.infty := by
    rw [ne_eq, OnePoint.crossRatio_eq_infty_iff]
    push Not
    exact ⟨⟨h01, h02, h12⟩, hj2⟩
  obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.mp hne_inf
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hj0 ((OnePoint.crossRatio_eq_zero_iff.mp hc.symm).2)
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hj1 ((OnePoint.crossRatio_eq_one_iff.mp hc.symm).2)
  refine ⟨c, ⟨⟨hc0, hc1⟩, hc.symm⟩, fun d hd ↦ ?_⟩
  exact OnePoint.coe_injective (hd.2.symm.trans hc.symm)

/-- Normalized `K`-valued cross-ratio coordinates of a configuration `z : Fin (n + 3) ↪ OnePoint K`
sending the first three points `(z_0, z_1, z_2)` to `(0, 1, ∞)`. -/
def configChartCoord {n : ℕ} (z : Fin (n + 3) ↪ OnePoint K) : chartDomain K n :=
  ⟨fun j ↦ (existsUnique_field_crossRatio z j).choose, by
    refine ⟨fun j ↦ (existsUnique_field_crossRatio z j).choose_spec.1.1, fun i j hij ↦ ?_⟩
    dsimp at hij
    have h01 : z ⟨0, by omega⟩ ≠ z ⟨1, by omega⟩ :=
      z.injective.ne (fin_ne_of_val_ne (by omega))
    have h02 : z ⟨0, by omega⟩ ≠ z ⟨2, by omega⟩ :=
      z.injective.ne (fin_ne_of_val_ne (by omega))
    have h12 : z ⟨1, by omega⟩ ≠ z ⟨2, by omega⟩ :=
      z.injective.ne (fin_ne_of_val_ne (by omega))
    have hi := (existsUnique_field_crossRatio z i).choose_spec.1.2
    have hj := (existsUnique_field_crossRatio z j).choose_spec.1.2
    have hcr : OnePoint.crossRatio (z ⟨0, by omega⟩) (z ⟨1, by omega⟩) (z ⟨2, by omega⟩)
        (z ⟨i.1 + 3, by omega⟩) =
      OnePoint.crossRatio (z ⟨0, by omega⟩) (z ⟨1, by omega⟩) (z ⟨2, by omega⟩)
        (z ⟨j.1 + 3, by omega⟩) :=
      hi.trans ((congrArg (fun c : K ↦ (c : OnePoint K)) hij).trans hj.symm)
    have hzj := (OnePoint.crossRatio_bijective ⟨h01, h02, h12⟩).1 hcr
    have hidx := congrArg Fin.val (z.injective hzj)
    dsimp at hidx
    ext
    omega⟩

@[simp, grind =]
theorem coe_configChartCoord_apply {n : ℕ} (z : Fin (n + 3) ↪ OnePoint K) (j : Fin n) :
    ((configChartCoord z).1 j : OnePoint K) =
      OnePoint.crossRatio (z ⟨0, by omega⟩) (z ⟨1, by omega⟩) (z ⟨2, by omega⟩)
        (z ⟨j.1 + 3, by omega⟩) :=
  (existsUnique_field_crossRatio z j).choose_spec.1.2.symm

private lemma configChartCoord_pgl_smul {n : ℕ} (γ : PGL(2, K)) (z : Fin (n + 3) ↪ OnePoint K) :
    configChartCoord (γ • z) = configChartCoord z := by
  ext j
  apply OnePoint.coe_injective
  rw [coe_configChartCoord_apply, coe_configChartCoord_apply]
  exact OnePoint.crossRatio_smul γ (z ⟨0, by omega⟩) (z ⟨1, by omega⟩) (z ⟨2, by omega⟩)
    (z ⟨j.1 + 3, by omega⟩)

/-- Inverse coordinate map `ϕ_n : GenusZeroMarked K (n + 3) → chartDomain K n` extracting the `n`
normalized cross-ratios with respect to the first three marked points. -/
def chartCoord {n : ℕ} : GenusZeroMarked K (n + 3) → chartDomain K n :=
  Quotient.lift configChartCoord fun z w hzw ↦ by
    obtain ⟨γ, rfl⟩ := hzw
    exact configChartCoord_pgl_smul γ w

@[simp, grind =]
theorem coe_chartCoord_mk_apply {n : ℕ} (z : Fin (n + 3) ↪ OnePoint K) (j : Fin n) :
    ((chartCoord (mk z)).1 j : OnePoint K) =
      OnePoint.crossRatio (z ⟨0, by omega⟩) (z ⟨1, by omega⟩) (z ⟨2, by omega⟩)
        (z ⟨j.1 + 3, by omega⟩) :=
  coe_configChartCoord_apply z j

end AffineChart

/-- Canonical equivalence `chartDomain K n ≃ GenusZeroMarked K (n + 3)` between the hyperplane
arrangement complement `K^n \ A_n` and `M_{0,n+3}(K)`. -/
def chartEquiv (K : Type*) [Field K] [DecidableEq K] (n : ℕ) :
    chartDomain K n ≃ GenusZeroMarked K (n + 3) where
  toFun := chartMap
  invFun := chartCoord
  left_inv x := by
    ext j
    apply OnePoint.coe_injective
    rw [chartMap_def, coe_chartCoord_mk_apply]
    simp only [Fin.zero_eta, Fin.mk_one, chartEmbedding_apply, chartTuple_zero, chartTuple_one,
      chartTuple_two, chartTuple_add_three, OnePoint.crossRatio_zero_one_infty]
  right_inv q := by
    induction q using ind with | h z =>
    have h01 : z ⟨0, by omega⟩ ≠ z ⟨1, by omega⟩ :=
      z.injective.ne (fin_ne_of_val_ne (by omega))
    have h02 : z ⟨0, by omega⟩ ≠ z ⟨2, by omega⟩ :=
      z.injective.ne (fin_ne_of_val_ne (by omega))
    have h12 : z ⟨1, by omega⟩ ≠ z ⟨2, by omega⟩ :=
      z.injective.ne (fin_ne_of_val_ne (by omega))
    obtain ⟨γ, ⟨hγ0, hγ1, hγ2⟩, -⟩ :=
      OnePoint.existsUnique_pgl_smul_zero_one_infty_eq h01 h02 h12
    rw [chartMap_def]
    refine mk_eq_mk_iff.mpr ⟨γ, fun i ↦ ?_⟩
    rcases i with ⟨mi, hmi⟩
    by_cases hi0 : mi = 0
    · subst hi0
      rw [show (⟨0, hmi⟩ : Fin (n + 3)) = 0 from rfl, chartEmbedding_apply, chartTuple_zero]
      exact hγ0
    · by_cases hi1 : mi = 1
      · subst hi1
        rw [show (⟨1, hmi⟩ : Fin (n + 3)) = 1 from rfl, chartEmbedding_apply, chartTuple_one]
        exact hγ1
      · by_cases hi2 : mi = 2
        · subst hi2
          rw [chartEmbedding_apply, chartTuple_two]
          exact hγ2
        · let j : Fin n := ⟨mi - 3, by omega⟩
          have hi : (⟨mi, hmi⟩ : Fin (n + 3)) = ⟨j.1 + 3, by omega⟩ :=
            Fin.ext (by dsimp [j]; omega)
          rw [hi, chartEmbedding_apply, chartTuple_add_three, coe_chartCoord_mk_apply]
          have hsmul := OnePoint.crossRatio_eq_smul (z ⟨j.1 + 3, by omega⟩) (g := γ⁻¹)
            (inv_smul_eq_iff.mpr hγ0.symm)
            (inv_smul_eq_iff.mpr hγ1.symm)
            (inv_smul_eq_iff.mpr hγ2.symm)
          rw [hsmul, smul_inv_smul]

section AffineChartPerm

variable {K : Type*} [Field K] [DecidableEq K]

@[simp, grind =]
theorem chartEquiv_apply {n : ℕ} (x : chartDomain K n) :
    chartEquiv K n x = chartMap x := by
  rfl

@[simp, grind =]
theorem chartEquiv_symm_apply {n : ℕ} (q : GenusZeroMarked K (n + 3)) :
    (chartEquiv K n).symm q = chartCoord q := by
  rfl

/-- Conjugated action `G_σ` of `Equiv.Perm (Fin (n + 3))` by self-equivalences of the affine
arrangement complement `chartDomain K n`. -/
def chartPermEquiv {n : ℕ} (σ : Equiv.Perm (Fin (n + 3))) :
    chartDomain K n ≃ chartDomain K n :=
  (chartEquiv K n).trans ((MulAction.toPerm σ).trans (chartEquiv K n).symm)

@[simp, grind =]
theorem chartPermEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin (n + 3))) (x : chartDomain K n) :
    chartPermEquiv σ x = chartCoord (σ • chartMap x) := by
  rfl

@[simp]
theorem chartPermEquiv_one {n : ℕ} :
    chartPermEquiv (K := K) (1 : Equiv.Perm (Fin (n + 3))) = Equiv.refl (chartDomain K n) := by
  ext x j
  rw [chartPermEquiv_apply, one_smul, ← chartEquiv_apply, ← chartEquiv_symm_apply,
    Equiv.symm_apply_apply]
  rfl

/-- Multiplicativity of the conjugated permutation action on `chartDomain K n`. -/
theorem chartPermEquiv_mul {n : ℕ} (σ τ : Equiv.Perm (Fin (n + 3))) (x : chartDomain K n) :
    chartPermEquiv (σ * τ) x = chartPermEquiv σ (chartPermEquiv τ x) := by
  change (chartEquiv K n).symm ((σ * τ) • chartEquiv K n x) =
    (chartEquiv K n).symm (σ • chartEquiv K n ((chartEquiv K n).symm (τ • chartEquiv K n x)))
  rw [Equiv.apply_symm_apply, mul_smul]

/-- Explicit cross-ratio formula for the `j`-th coordinate of `chartPermEquiv σ x` (`G_σ(x)`). -/
theorem chartPermEquiv_apply_coe {n : ℕ} (σ : Equiv.Perm (Fin (n + 3))) (x : chartDomain K n)
    (j : Fin n) :
    ((chartPermEquiv σ x).1 j : OnePoint K) =
      OnePoint.crossRatio
        (chartTuple x.1 (σ.symm ⟨0, by omega⟩))
        (chartTuple x.1 (σ.symm ⟨1, by omega⟩))
        (chartTuple x.1 (σ.symm ⟨2, by omega⟩))
        (chartTuple x.1 (σ.symm ⟨j.1 + 3, by omega⟩)) := by
  rw [chartPermEquiv_apply, chartMap_def, perm_smul_mk, coe_chartCoord_mk_apply]
  rfl

end AffineChartPerm

example : Nonempty (chartDomain ℚ 2) :=
  ⟨⟨![(2 : ℚ), 3], by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij⟩⟩

end GenusZeroMarked

end AlgebraicGeometry
