module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Group.Int.TypeTags

/-!
# Four-Chart Clutching Cocycle and Equivariant Line-Bundle Slope Additivity

For a group `Γ`, a left `Γ`-set `X`, a torus coordinate group `Gm`, and two group homomorphisms
`x₁ x₂ : Gm →* Γ`, we formalize Iritani's four-chart clutching construction on `Bool × Bool` gluing
copies of `Gm × Gm × X` into a bundle over $\mathbb{P}^1 \times \mathbb{P}^1$:
* Reflexive and triple cocycle laws (`fourChartTransition_refl`, `fourChartTransition_comp`,
  `fourChartEquiv`) when `x₁` and `x₂` commute (`∀ z w, Commute (x₁ z) (x₂ w)`).
* Horizontal, vertical, and diagonal slice restrictions (`fourChartTransition_horizontal`,
  `fourChartTransition_vertical`, `fourChartTransition_diagonal`), recovering two-chart clutching
  (`twoChartTransition`) along $x_1$, $x_2$, and the pointwise product `diagCochar`.
* Equivariant character transition 1-cocycles (`fourChartCocycle`, `fourChartCocycle_mul`) and
  additive degree/slope pairings (`cocharDegree_diagCochar`, `lineBundleSlope_diagCochar`).
* Nontrivial witnesses on `Multiplicative ℤ` and a hypothesis-sharpness counterexample on
  `Equiv.Perm (Fin 3)` refuting the triple cocycle law when `x₁` and `x₂` fail to commute.

## Main declarations

* `AlgebraicGeometry.LaurentBundle.twoChartTransition`, `twoChartEquiv`
* `AlgebraicGeometry.LaurentBundle.fourChartBase`, `fourChartTransition`, `fourChartEquiv`
* `AlgebraicGeometry.LaurentBundle.fourChartTransition_refl`, `fourChartTransition_comp`
* `AlgebraicGeometry.LaurentBundle.diagCochar`, `fourChartCocycle`, `fourChartCocycle_mul`
* `AlgebraicGeometry.LaurentBundle.cocharDegree`, `cocharDegree_diagCochar`, `lineBundleSlope`,
  `lineBundleSlope_diagCochar`
* `AlgebraicGeometry.LaurentBundle.fourChartTransition_comp_ne_of_noncommute`
-/

@[expose] public section

namespace AlgebraicGeometry.LaurentBundle

/-! ### 1. Two-Chart and Four-Chart Coordinate and Fiber Transitions -/

section Transitions

/-- Single-factor clutching transition `(z, y) ↦ (z^{ε_{a, b}}, x(z^{1 - δ_{a, b}}) • y)` between
charts `a, b : Bool` on `Gm × X`. -/
def twoChartTransition {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x : Gm →* Γ) (a b : Bool) (p : Gm × X) : Gm × X :=
  (if a == b then p.1 else p.1⁻¹, x (if a == b then 1 else p.1) • p.2)

lemma twoChartTransition_def {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x : Gm →* Γ) (a b : Bool) (p : Gm × X) :
    twoChartTransition x a b p =
      (if a == b then p.1 else p.1⁻¹, x (if a == b then 1 else p.1) • p.2) := rfl

@[simp, grind =]
lemma twoChartTransition_apply {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x : Gm →* Γ) (a b : Bool) (z : Gm) (y : X) :
    twoChartTransition x a b (z, y) =
      (if a == b then z else z⁻¹, x (if a == b then 1 else z) • y) := rfl

private lemma singleChartFactor_mul {Γ Gm : Type*} [Group Γ] [Group Gm] (x : Gm →* Γ)
    (a b c : Bool) (z : Gm) :
    x (if b == c then 1 else if a == b then z else z⁻¹) * x (if a == b then 1 else z) =
      x (if a == c then 1 else z) := by
  cases a <;> cases b <;> cases c <;> simp

/-- Triple cocycle law for two-chart clutching transitions on `Bool`. -/
theorem twoChartTransition_comp {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x : Gm →* Γ) (a b c : Bool) :
    twoChartTransition (X := X) x b c ∘ twoChartTransition x a b = twoChartTransition x a c := by
  funext ⟨z, y⟩
  refine Prod.ext (by cases a <;> cases b <;> cases c <;> simp) ?_
  dsimp only [Function.comp_apply, twoChartTransition_apply]
  rw [← mul_smul, singleChartFactor_mul]

@[simp]
lemma twoChartTransition_comp_apply {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x : Gm →* Γ) (a b c : Bool) (p : Gm × X) :
    twoChartTransition x b c (twoChartTransition x a b p) = twoChartTransition x a c p :=
  congrFun (twoChartTransition_comp x a b c) p

@[simp]
lemma twoChartTransition_same {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x : Gm →* Γ) (a : Bool) (p : Gm × X) :
    twoChartTransition x a a p = p := by
  rcases p with ⟨z, y⟩; simp

/-- Bundled two-chart clutching bijection `Gm × X ≃ Gm × X` between charts `a, b : Bool`. -/
def twoChartEquiv {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x : Gm →* Γ) (a b : Bool) : Gm × X ≃ Gm × X where
  toFun := twoChartTransition x a b
  invFun := twoChartTransition x b a
  left_inv p := by simp
  right_inv p := by simp

lemma twoChartEquiv_def {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x : Gm →* Γ) (a b : Bool) (p : Gm × X) :
    twoChartEquiv x a b p = twoChartTransition x a b p := rfl

@[simp, grind =]
lemma twoChartEquiv_apply {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x : Gm →* Γ) (a b : Bool) (z : Gm) (y : X) :
    twoChartEquiv x a b (z, y) =
      (if a == b then z else z⁻¹, x (if a == b then 1 else z) • y) := rfl

@[simp]
lemma twoChartEquiv_symm {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x : Gm →* Γ) (a b : Bool) :
    (twoChartEquiv (X := X) x a b).symm = twoChartEquiv x b a := rfl

/-- Four-chart torus coordinate transition `(z, w) ↦ (z^{ε_{i, i'}}, w^{ε_{j, j'}})` on
`Bool × Bool`. -/
def fourChartBase {Gm : Type*} [Group Gm] (ij ij' : Bool × Bool) : Gm × Gm ≃ Gm × Gm where
  toFun zw := (if ij.1 == ij'.1 then zw.1 else zw.1⁻¹, if ij.2 == ij'.2 then zw.2 else zw.2⁻¹)
  invFun zw := (if ij'.1 == ij.1 then zw.1 else zw.1⁻¹, if ij'.2 == ij.2 then zw.2 else zw.2⁻¹)
  left_inv := fun ⟨_, _⟩ ↦ by cases ij.1 <;> cases ij'.1 <;> cases ij.2 <;> cases ij'.2 <;> simp
  right_inv := fun ⟨_, _⟩ ↦ by cases ij.1 <;> cases ij'.1 <;> cases ij.2 <;> cases ij'.2 <;> simp

lemma fourChartBase_def {Gm : Type*} [Group Gm] (ij ij' : Bool × Bool) (zw : Gm × Gm) :
    fourChartBase ij ij' zw =
      (if ij.1 == ij'.1 then zw.1 else zw.1⁻¹, if ij.2 == ij'.2 then zw.2 else zw.2⁻¹) := rfl

@[simp, grind =]
lemma fourChartBase_apply {Gm : Type*} [Group Gm] (ij ij' : Bool × Bool) (z w : Gm) :
    fourChartBase ij ij' (z, w) =
      (if ij.1 == ij'.1 then z else z⁻¹, if ij.2 == ij'.2 then w else w⁻¹) := rfl

@[simp]
lemma fourChartBase_refl {Gm : Type*} [Group Gm] (ij : Bool × Bool) :
    fourChartBase ij ij = Equiv.refl (Gm × Gm) := by
  ext ⟨z, w⟩ <;> simp

@[simp]
lemma fourChartBase_symm {Gm : Type*} [Group Gm] (ij ij' : Bool × Bool) :
    (fourChartBase ij ij' : Gm × Gm ≃ Gm × Gm).symm = fourChartBase ij' ij := rfl

@[simp]
lemma fourChartBase_trans {Gm : Type*} [Group Gm] (ij ij' ij'' : Bool × Bool) :
    (fourChartBase ij ij').trans (fourChartBase ij' ij'') =
      (fourChartBase ij ij'' : Gm × Gm ≃ Gm × Gm) := by
  rcases ij with ⟨i, j⟩; rcases ij' with ⟨i', j'⟩; rcases ij'' with ⟨i'', j''⟩
  ext ⟨z, w⟩ <;> [cases i <;> cases i' <;> cases i'' <;> simp;
    cases j <;> cases j' <;> cases j'' <;> simp]

private lemma fourChartFactor_inv_mul {Γ Gm : Type*} [Group Γ] [Group Gm] (x₁ x₂ : Gm →* Γ)
    (i j i' j' : Bool) (z w : Gm) :
    (x₂ (if j' == j then 1 else if j == j' then w else w⁻¹) *
        x₁ (if i' == i then 1 else if i == i' then z else z⁻¹)) *
      (x₁ (if i == i' then 1 else z) * x₂ (if j == j' then 1 else w)) = 1 := by
  have h1 : x₁ (if i' == i then 1 else if i == i' then z else z⁻¹) *
      x₁ (if i == i' then 1 else z) = 1 := by simpa using singleChartFactor_mul x₁ i i' i z
  have h2 : x₂ (if j' == j then 1 else if j == j' then w else w⁻¹) *
      x₂ (if j == j' then 1 else w) = 1 := by simpa using singleChartFactor_mul x₂ j j' j w
  calc
    (x₂ (if j' == j then 1 else if j == j' then w else w⁻¹) *
        x₁ (if i' == i then 1 else if i == i' then z else z⁻¹)) *
      (x₁ (if i == i' then 1 else z) * x₂ (if j == j' then 1 else w))
      = x₂ (if j' == j then 1 else if j == j' then w else w⁻¹) *
          (x₁ (if i' == i then 1 else if i == i' then z else z⁻¹) *
            x₁ (if i == i' then 1 else z)) *
          x₂ (if j == j' then 1 else w) := by simp only [mul_assoc]
    _ = 1 := by rw [h1, mul_one, h2]

/-- Four-chart clutching transition map `τ_{(i, j) → (i', j')}` on `Gm × Gm × X` associated to two
group homomorphisms `x₁ x₂ : Gm →* Γ` and a left `Γ`-action on `X`. -/
def fourChartTransition {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x₁ x₂ : Gm →* Γ) (ij ij' : Bool × Bool) (p : Gm × Gm × X) : Gm × Gm × X :=
  (if ij.1 == ij'.1 then p.1 else p.1⁻¹,
    if ij.2 == ij'.2 then p.2.1 else p.2.1⁻¹,
    (x₁ (if ij.1 == ij'.1 then 1 else p.1) * x₂ (if ij.2 == ij'.2 then 1 else p.2.1)) • p.2.2)

lemma fourChartTransition_def {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x₁ x₂ : Gm →* Γ) (ij ij' : Bool × Bool) (p : Gm × Gm × X) :
    fourChartTransition x₁ x₂ ij ij' p =
      (if ij.1 == ij'.1 then p.1 else p.1⁻¹,
        if ij.2 == ij'.2 then p.2.1 else p.2.1⁻¹,
        (x₁ (if ij.1 == ij'.1 then 1 else p.1) *
          x₂ (if ij.2 == ij'.2 then 1 else p.2.1)) • p.2.2) := rfl

@[simp, grind =]
lemma fourChartTransition_apply {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x₁ x₂ : Gm →* Γ) (ij ij' : Bool × Bool) (z w : Gm) (y : X) :
    fourChartTransition x₁ x₂ ij ij' (z, w, y) =
      (if ij.1 == ij'.1 then z else z⁻¹,
        if ij.2 == ij'.2 then w else w⁻¹,
        (x₁ (if ij.1 == ij'.1 then 1 else z) * x₂ (if ij.2 == ij'.2 then 1 else w)) • y) := rfl

/-- Reflexive cocycle identity $\tau_{(i, j) \to (i, j)} = \mathrm{id}$. -/
theorem fourChartTransition_refl {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x₁ x₂ : Gm →* Γ) (ij : Bool × Bool) :
    fourChartTransition (X := X) x₁ x₂ ij ij = id := by
  funext ⟨z, w, y⟩; simp

@[simp]
lemma fourChartTransition_same {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x₁ x₂ : Gm →* Γ) (ij : Bool × Bool) (p : Gm × Gm × X) :
    fourChartTransition x₁ x₂ ij ij p = p :=
  congrFun (fourChartTransition_refl x₁ x₂ ij) p

/-- Triple cocycle law $\tau_{(i', j') \to (i'', j'')} \circ \tau_{(i, j) \to (i', j')} =
\tau_{(i, j) \to (i'', j'')}$ when `x₁` and `x₂` commute elementwise. -/
theorem fourChartTransition_comp {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    {x₁ x₂ : Gm →* Γ} (hcomm : ∀ z w : Gm, Commute (x₁ z) (x₂ w))
    (ij ij' ij'' : Bool × Bool) :
    fourChartTransition (X := X) x₁ x₂ ij' ij'' ∘ fourChartTransition x₁ x₂ ij ij' =
      fourChartTransition x₁ x₂ ij ij'' := by
  rcases ij with ⟨i, j⟩; rcases ij' with ⟨i', j'⟩; rcases ij'' with ⟨i'', j''⟩
  funext ⟨z, w, y⟩
  refine Prod.ext (by cases i <;> cases i' <;> cases i'' <;> simp)
    (Prod.ext (by cases j <;> cases j' <;> cases j'' <;> simp) ?_)
  dsimp only [Function.comp_apply, fourChartTransition_apply]
  rw [← mul_smul]; congr 1
  let a₁ := x₁ (if i' == i'' then 1 else if i == i' then z else z⁻¹)
  let b₁ := x₂ (if j' == j'' then 1 else if j == j' then w else w⁻¹)
  let a₂ := x₁ (if i == i' then 1 else z)
  let b₂ := x₂ (if j == j' then 1 else w)
  have hba : b₁ * a₂ = a₂ * b₁ := (hcomm _ _).symm.eq
  calc
    (a₁ * b₁) * (a₂ * b₂) = a₁ * (b₁ * a₂) * b₂ := by simp only [mul_assoc]
    _ = a₁ * (a₂ * b₁) * b₂ := by rw [hba]
    _ = (a₁ * a₂) * (b₁ * b₂) := by simp only [mul_assoc]
    _ = x₁ (if i == i'' then 1 else z) * x₂ (if j == j'' then 1 else w) := by
        rw [singleChartFactor_mul x₁ i i' i'' z, singleChartFactor_mul x₂ j j' j'' w]

@[simp]
lemma fourChartTransition_comp_apply {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    {x₁ x₂ : Gm →* Γ} (hcomm : ∀ z w : Gm, Commute (x₁ z) (x₂ w))
    (ij ij' ij'' : Bool × Bool) (p : Gm × Gm × X) :
    fourChartTransition x₁ x₂ ij' ij'' (fourChartTransition x₁ x₂ ij ij' p) =
      fourChartTransition x₁ x₂ ij ij'' p :=
  congrFun (fourChartTransition_comp hcomm ij ij' ij'') p

/-- Bundled four-chart clutching bijection `Gm × Gm × X ≃ Gm × Gm × X` between charts
`ij, ij' : Bool × Bool`. -/
def fourChartEquiv {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x₁ x₂ : Gm →* Γ) (ij ij' : Bool × Bool) : Gm × Gm × X ≃ Gm × Gm × X where
  toFun := fourChartTransition x₁ x₂ ij ij'
  invFun p :=
    (if ij'.1 == ij.1 then p.1 else p.1⁻¹,
      if ij'.2 == ij.2 then p.2.1 else p.2.1⁻¹,
      (x₂ (if ij'.2 == ij.2 then 1 else p.2.1) *
        x₁ (if ij'.1 == ij.1 then 1 else p.1)) • p.2.2)
  left_inv := fun ⟨z, w, y⟩ ↦ by
    rcases ij with ⟨i, j⟩; rcases ij' with ⟨i', j'⟩
    refine Prod.ext (by cases i <;> cases i' <;> simp)
      (Prod.ext (by cases j <;> cases j' <;> simp) ?_)
    dsimp only [fourChartTransition_apply]
    rw [← mul_smul, fourChartFactor_inv_mul x₁ x₂ i j i' j' z w, one_smul]
  right_inv := fun ⟨z, w, y⟩ ↦ by
    rcases ij with ⟨i, j⟩; rcases ij' with ⟨i', j'⟩
    refine Prod.ext (by cases i <;> cases i' <;> simp)
      (Prod.ext (by cases j <;> cases j' <;> simp) ?_)
    dsimp only [fourChartTransition_apply]
    rw [← mul_smul, fourChartFactor_inv_mul x₂ x₁ j' i' j i w z, one_smul]

lemma fourChartEquiv_def {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x₁ x₂ : Gm →* Γ) (ij ij' : Bool × Bool) (p : Gm × Gm × X) :
    fourChartEquiv x₁ x₂ ij ij' p = fourChartTransition x₁ x₂ ij ij' p := rfl

@[simp, grind =]
lemma fourChartEquiv_apply {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x₁ x₂ : Gm →* Γ) (ij ij' : Bool × Bool) (z w : Gm) (y : X) :
    fourChartEquiv x₁ x₂ ij ij' (z, w, y) =
      (if ij.1 == ij'.1 then z else z⁻¹,
        if ij.2 == ij'.2 then w else w⁻¹,
        (x₁ (if ij.1 == ij'.1 then 1 else z) * x₂ (if ij.2 == ij'.2 then 1 else w)) • y) := rfl

/-- Reflexive law `fourChartEquiv x₁ x₂ ij ij = Equiv.refl _`. -/
@[simp]
theorem fourChartEquiv_refl {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x₁ x₂ : Gm →* Γ) (ij : Bool × Bool) :
    fourChartEquiv x₁ x₂ ij ij = Equiv.refl (Gm × Gm × X) := by
  ext ⟨z, w, y⟩ <;> simp

/-- Symmetry law `(fourChartEquiv x₁ x₂ ij ij').symm = fourChartEquiv x₁ x₂ ij' ij` when `x₁` and
`x₂` commute. -/
@[simp]
theorem fourChartEquiv_symm {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    {x₁ x₂ : Gm →* Γ} (hcomm : ∀ z w : Gm, Commute (x₁ z) (x₂ w)) (ij ij' : Bool × Bool) :
    (fourChartEquiv (X := X) x₁ x₂ ij ij').symm = fourChartEquiv x₁ x₂ ij' ij := by
  refine Equiv.ext fun ⟨z, w, y⟩ ↦ Prod.ext rfl (Prod.ext rfl ?_)
  change (x₂ (if ij'.2 == ij.2 then 1 else w) * x₁ (if ij'.1 == ij.1 then 1 else z)) • y =
    (x₁ (if ij'.1 == ij.1 then 1 else z) * x₂ (if ij'.2 == ij.2 then 1 else w)) • y
  rw [(hcomm _ _).eq]

/-- Triple cocycle law `(fourChartEquiv x₁ x₂ ij ij').trans (fourChartEquiv x₁ x₂ ij' ij'') =
fourChartEquiv x₁ x₂ ij ij''` when `x₁` and `x₂` commute. -/
@[simp]
theorem fourChartEquiv_trans {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    {x₁ x₂ : Gm →* Γ} (hcomm : ∀ z w : Gm, Commute (x₁ z) (x₂ w))
    (ij ij' ij'' : Bool × Bool) :
    (fourChartEquiv (X := X) x₁ x₂ ij ij').trans (fourChartEquiv x₁ x₂ ij' ij'') =
      fourChartEquiv x₁ x₂ ij ij'' :=
  Equiv.ext (fourChartTransition_comp_apply hcomm ij ij' ij'')

/-! ### 2. Horizontal, Vertical, and Diagonal Slice Specializations -/

/-- Pointwise product homomorphism $z \mapsto x_1(z) x_2(z)$ attached to two commuting group
homomorphisms `x₁ x₂ : Gm →* Γ`. -/
def diagCochar {Γ Gm : Type*} [Group Γ] [Group Gm] (x₁ x₂ : Gm →* Γ)
    (hcomm : ∀ z w : Gm, Commute (x₁ z) (x₂ w)) : Gm →* Γ where
  toFun z := x₁ z * x₂ z
  map_one' := by simp
  map_mul' z w := by
    rw [map_mul, map_mul]
    calc
      (x₁ z * x₁ w) * (x₂ z * x₂ w) = x₁ z * (x₁ w * x₂ z) * x₂ w := by simp only [mul_assoc]
      _ = x₁ z * (x₂ z * x₁ w) * x₂ w := by rw [(hcomm w z).eq]
      _ = (x₁ z * x₂ z) * (x₁ w * x₂ w) := by simp only [mul_assoc]

lemma diagCochar_def {Γ Gm : Type*} [Group Γ] [Group Gm] (x₁ x₂ : Gm →* Γ)
    (hcomm : ∀ z w : Gm, Commute (x₁ z) (x₂ w)) (z : Gm) :
    diagCochar x₁ x₂ hcomm z = x₁ z * x₂ z := rfl

@[simp, grind =]
lemma diagCochar_apply {Γ Gm : Type*} [Group Γ] [Group Gm] (x₁ x₂ : Gm →* Γ)
    (hcomm : ∀ z w : Gm, Commute (x₁ z) (x₂ w)) (z : Gm) :
    diagCochar x₁ x₂ hcomm z = x₁ z * x₂ z := rfl

/-- Horizontal slice restriction ($j = j'$, $i \neq i'$):
$(z, w, y) \mapsto (z^{-1}, w, x_1(z) \cdot y)$. -/
theorem fourChartTransition_horizontal {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x₁ x₂ : Gm →* Γ) {i i' : Bool} (hi : i ≠ i') (j : Bool) (z w : Gm) (y : X) :
    fourChartTransition x₁ x₂ (i, j) (i', j) (z, w, y) = (z⁻¹, w, x₁ z • y) := by
  simp [beq_false_of_ne hi]

/-- Horizontal slice at $w = 1$ ($j = j'$) recovers `twoChartTransition x₁ i i'`. -/
theorem fourChartTransition_horizontal_eq_twoChartTransition {Γ Gm X : Type*}
    [Group Γ] [Group Gm] [MulAction Γ X] (x₁ x₂ : Gm →* Γ) (i i' j : Bool) (z : Gm) (y : X) :
    fourChartTransition x₁ x₂ (i, j) (i', j) (z, 1, y) =
      ((twoChartTransition x₁ i i' (z, y)).1, 1, (twoChartTransition x₁ i i' (z, y)).2) := by
  simp

/-- Vertical slice restriction ($i = i'$, $j \neq j'$):
$(z, w, y) \mapsto (z, w^{-1}, x_2(w) \cdot y)$. -/
theorem fourChartTransition_vertical {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x₁ x₂ : Gm →* Γ) (i : Bool) {j j' : Bool} (hj : j ≠ j') (z w : Gm) (y : X) :
    fourChartTransition x₁ x₂ (i, j) (i, j') (z, w, y) = (z, w⁻¹, x₂ w • y) := by
  simp [beq_false_of_ne hj]

/-- Vertical slice at $z = 1$ ($i = i'$) recovers `twoChartTransition x₂ j j'`. -/
theorem fourChartTransition_vertical_eq_twoChartTransition {Γ Gm X : Type*}
    [Group Γ] [Group Gm] [MulAction Γ X] (x₁ x₂ : Gm →* Γ) (i j j' : Bool) (w : Gm) (y : X) :
    fourChartTransition x₁ x₂ (i, j) (i, j') (1, w, y) =
      (1, (twoChartTransition x₂ j j' (w, y)).1, (twoChartTransition x₂ j j' (w, y)).2) := by
  simp

/-- Diagonal slice restriction ($a \neq b$, $w = z$):
$(z, z, y) \mapsto (z^{-1}, z^{-1}, (x_1(z) x_2(z)) \cdot y)$. -/
theorem fourChartTransition_diagonal {Γ Gm X : Type*} [Group Γ] [Group Gm] [MulAction Γ X]
    (x₁ x₂ : Gm →* Γ) {a b : Bool} (hab : a ≠ b) (z : Gm) (y : X) :
    fourChartTransition x₁ x₂ (a, a) (b, b) (z, z, y) = (z⁻¹, z⁻¹, (x₁ z * x₂ z) • y) := by
  simp [beq_false_of_ne hab]

/-- Diagonal slice ($i = j = a$, $i' = j' = b$, $w = z$) recovers two-chart clutching by
`diagCochar x₁ x₂ hcomm`. -/
theorem fourChartTransition_diagonal_eq_twoChartTransition {Γ Gm X : Type*}
    [Group Γ] [Group Gm] [MulAction Γ X] {x₁ x₂ : Gm →* Γ}
    (hcomm : ∀ z w : Gm, Commute (x₁ z) (x₂ w)) (a b : Bool) (z : Gm) (y : X) :
    fourChartTransition x₁ x₂ (a, a) (b, b) (z, z, y) =
      ((twoChartTransition (diagCochar x₁ x₂ hcomm) a b (z, y)).1,
        (twoChartTransition (diagCochar x₁ x₂ hcomm) a b (z, y)).1,
        (twoChartTransition (diagCochar x₁ x₂ hcomm) a b (z, y)).2) := by
  cases a <;> cases b <;> simp

end Transitions

/-! ### 3. Character Compatibility and Additive Degree Pairings -/

section CharacterAndDegree

/-- Scalar transition cocycle induced on `Gm × Gm` by a character `χ : Γ →* M` into a commutative
group `M`. -/
def fourChartCocycle {Γ Gm M : Type*} [Group Γ] [Group Gm] [CommGroup M]
    (x₁ x₂ : Gm →* Γ) (χ : Γ →* M) (ij ij' : Bool × Bool) (zw : Gm × Gm) : M :=
  χ (x₁ (if ij.1 == ij'.1 then 1 else zw.1) * x₂ (if ij.2 == ij'.2 then 1 else zw.2))

lemma fourChartCocycle_def {Γ Gm M : Type*} [Group Γ] [Group Gm] [CommGroup M]
    (x₁ x₂ : Gm →* Γ) (χ : Γ →* M) (ij ij' : Bool × Bool) (zw : Gm × Gm) :
    fourChartCocycle x₁ x₂ χ ij ij' zw =
      χ (x₁ (if ij.1 == ij'.1 then 1 else zw.1) *
        x₂ (if ij.2 == ij'.2 then 1 else zw.2)) := rfl

@[simp, grind =]
lemma fourChartCocycle_apply {Γ Gm M : Type*} [Group Γ] [Group Gm] [CommGroup M]
    (x₁ x₂ : Gm →* Γ) (χ : Γ →* M) (ij ij' : Bool × Bool) (z w : Gm) :
    fourChartCocycle x₁ x₂ χ ij ij' (z, w) =
      χ (x₁ (if ij.1 == ij'.1 then 1 else z)) * χ (x₂ (if ij.2 == ij'.2 then 1 else w)) :=
  map_mul χ _ _

@[simp]
lemma fourChartCocycle_refl {Γ Gm M : Type*} [Group Γ] [Group Gm] [CommGroup M]
    (x₁ x₂ : Gm →* Γ) (χ : Γ →* M) (ij : Bool × Bool) (zw : Gm × Gm) :
    fourChartCocycle x₁ x₂ χ ij ij zw = 1 := by
  rcases zw with ⟨z, w⟩; simp

/-- One-cocycle law for the character transition factors across triples of charts in
`Bool × Bool`. -/
theorem fourChartCocycle_mul {Γ Gm M : Type*} [Group Γ] [Group Gm] [CommGroup M]
    (x₁ x₂ : Gm →* Γ) (χ : Γ →* M) (ij ij' ij'' : Bool × Bool) (zw : Gm × Gm) :
    fourChartCocycle x₁ x₂ χ ij' ij'' (fourChartBase ij ij' zw) *
        fourChartCocycle x₁ x₂ χ ij ij' zw =
      fourChartCocycle x₁ x₂ χ ij ij'' zw := by
  rcases zw with ⟨z, w⟩; rcases ij with ⟨i, j⟩
  rcases ij' with ⟨i', j'⟩; rcases ij'' with ⟨i'', j''⟩
  rw [fourChartBase_apply, fourChartCocycle_apply, fourChartCocycle_apply, fourChartCocycle_apply,
    mul_mul_mul_comm]
  have h1 := congrArg χ (singleChartFactor_mul x₁ i i' i'' z)
  have h2 := congrArg χ (singleChartFactor_mul x₂ j j' j'' w)
  rw [map_mul] at h1 h2; rw [h1, h2]

/-- Horizontal slice restriction of `fourChartCocycle` ($j = j'$, $i \neq i'$). -/
theorem fourChartCocycle_horizontal {Γ Gm M : Type*} [Group Γ] [Group Gm] [CommGroup M]
    (x₁ x₂ : Gm →* Γ) (χ : Γ →* M) {i i' : Bool} (hi : i ≠ i') (j : Bool) (z w : Gm) :
    fourChartCocycle x₁ x₂ χ (i, j) (i', j) (z, w) = χ (x₁ z) := by
  simp [beq_false_of_ne hi]

/-- Vertical slice restriction of `fourChartCocycle` ($i = i'$, $j \neq j'$). -/
theorem fourChartCocycle_vertical {Γ Gm M : Type*} [Group Γ] [Group Gm] [CommGroup M]
    (x₁ x₂ : Gm →* Γ) (χ : Γ →* M) (i : Bool) {j j' : Bool} (hj : j ≠ j') (z w : Gm) :
    fourChartCocycle x₁ x₂ χ (i, j) (i, j') (z, w) = χ (x₂ w) := by
  simp [beq_false_of_ne hj]

/-- Diagonal slice restriction of `fourChartCocycle` ($a \neq b$, $w = z$). -/
theorem fourChartCocycle_diagonal {Γ Gm M : Type*} [Group Γ] [Group Gm] [CommGroup M]
    (x₁ x₂ : Gm →* Γ) (χ : Γ →* M) {a b : Bool} (hab : a ≠ b) (z : Gm) :
    fourChartCocycle x₁ x₂ χ (a, a) (b, b) (z, z) = χ (x₁ z) * χ (x₂ z) := by
  simp [beq_false_of_ne hab]

/-- Composing `χ : Γ →* M` with `diagCochar x₁ x₂ hcomm` equals the pointwise product `(χ.comp x₁)
* (χ.comp x₂)` in `Gm →* M`. -/
@[simp]
theorem chi_comp_diagCochar {Γ Gm M : Type*} [Group Γ] [Group Gm] [CommGroup M]
    (x₁ x₂ : Gm →* Γ) (hcomm : ∀ z w : Gm, Commute (x₁ z) (x₂ w)) (χ : Γ →* M) :
    χ.comp (diagCochar x₁ x₂ hcomm) = (χ.comp x₁) * (χ.comp x₂) := by
  ext z; simp

/-- Abstract degree pairing $\deg_\chi(x) = \mathrm{ord}(\chi \circ x) \in D$ induced by an
additive valuation homomorphism `ord : Additive (Gm →* M) →+ D`. -/
def cocharDegree {Γ Gm M D : Type*} [Group Γ] [Group Gm] [CommGroup M] [AddCommMonoid D]
    (ord : Additive (Gm →* M) →+ D) (χ : Γ →* M) (x : Gm →* Γ) : D :=
  ord (Additive.ofMul (χ.comp x))

lemma cocharDegree_def {Γ Gm M D : Type*} [Group Γ] [Group Gm] [CommGroup M] [AddCommMonoid D]
    (ord : Additive (Gm →* M) →+ D) (χ : Γ →* M) (x : Gm →* Γ) :
    cocharDegree ord χ x = ord (Additive.ofMul (χ.comp x)) := rfl

@[simp, grind =]
lemma cocharDegree_apply {Γ Gm M D : Type*} [Group Γ] [Group Gm] [CommGroup M] [AddCommMonoid D]
    (ord : Additive (Gm →* M) →+ D) (χ : Γ →* M) (x : Gm →* Γ) :
    cocharDegree ord χ x = ord (Additive.ofMul (χ.comp x)) := rfl

/-- Additivity of `cocharDegree` along the diagonal cocharacter:
$\deg_\chi(x_1 \cdot x_2) = \deg_\chi(x_1) + \deg_\chi(x_2)$. -/
theorem cocharDegree_diagCochar {Γ Gm M D : Type*} [Group Γ] [Group Gm] [CommGroup M]
    [AddCommMonoid D] (ord : Additive (Gm →* M) →+ D) (χ : Γ →* M) (x₁ x₂ : Gm →* Γ)
    (hcomm : ∀ z w : Gm, Commute (x₁ z) (x₂ w)) :
    cocharDegree ord χ (diagCochar x₁ x₂ hcomm) =
      cocharDegree ord χ x₁ + cocharDegree ord χ x₂ := by
  rw [cocharDegree_def, chi_comp_diagCochar, ofMul_mul, map_add]; rfl

/-- Canonical group homomorphism `Multiplicative ℤ →* G` sending `ofAdd k` to `g ^ k`. -/
def zpowCocharOfElem {G : Type*} [Group G] (g : G) : Multiplicative ℤ →* G where
  toFun z := g ^ Multiplicative.toAdd z
  map_one' := zpow_zero g
  map_mul' z w := by rw [toAdd_mul, zpow_add]

lemma zpowCocharOfElem_def {G : Type*} [Group G] (g : G) (z : Multiplicative ℤ) :
    zpowCocharOfElem g z = g ^ Multiplicative.toAdd z := rfl

@[simp, grind =]
lemma zpowCocharOfElem_apply {G : Type*} [Group G] (g : G) (z : Multiplicative ℤ) :
    zpowCocharOfElem g z = g ^ Multiplicative.toAdd z := rfl

/-- Canonical additive order homomorphism `Additive (Multiplicative ℤ →* Multiplicative ℤ) →+ ℤ`
extracting the winding exponent at `ofAdd 1`. -/
def multiplicativeIntOrd : Additive (Multiplicative ℤ →* Multiplicative ℤ) →+ ℤ where
  toFun f := Multiplicative.toAdd ((Additive.toMul f) (Multiplicative.ofAdd 1))
  map_zero' := rfl
  map_add' f g := by
    change Multiplicative.toAdd
      ((Additive.toMul f * Additive.toMul g) (Multiplicative.ofAdd 1)) = _
    rw [MonoidHom.mul_apply, toAdd_mul]

lemma multiplicativeIntOrd_def (f : Additive (Multiplicative ℤ →* Multiplicative ℤ)) :
    multiplicativeIntOrd f =
      Multiplicative.toAdd ((Additive.toMul f) (Multiplicative.ofAdd 1)) := rfl

@[simp, grind =]
lemma multiplicativeIntOrd_apply (f : Multiplicative ℤ →* Multiplicative ℤ) :
    multiplicativeIntOrd (Additive.ofMul f) =
      Multiplicative.toAdd (f (Multiplicative.ofAdd 1)) := rfl

/-- Integer degree pairing $\deg_\chi(x) \in \mathbb{Z}$ between a cocharacter
`x : Multiplicative ℤ →* Γ` and a character `χ : Γ →* Multiplicative ℤ`. -/
def lineBundleSlope {Γ : Type*} [Group Γ] (x : Multiplicative ℤ →* Γ)
    (χ : Γ →* Multiplicative ℤ) : ℤ :=
  cocharDegree multiplicativeIntOrd χ x

lemma lineBundleSlope_def {Γ : Type*} [Group Γ] (x : Multiplicative ℤ →* Γ)
    (χ : Γ →* Multiplicative ℤ) :
    lineBundleSlope x χ = Multiplicative.toAdd (χ (x (Multiplicative.ofAdd 1))) := rfl

lemma apply_ofAdd_eq_lineBundleSlope {Γ : Type*} [Group Γ] (x : Multiplicative ℤ →* Γ)
    (χ : Γ →* Multiplicative ℤ) (k : ℤ) :
    χ (x (Multiplicative.ofAdd k)) = Multiplicative.ofAdd (k * lineBundleSlope x χ) := by
  have hk : Multiplicative.ofAdd k = (Multiplicative.ofAdd (1 : ℤ)) ^ k := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
  rw [hk, map_zpow, map_zpow]
  change Multiplicative.ofAdd (k • lineBundleSlope x χ) = _
  rw [smul_eq_mul]

/-- Diagonal degree additivity $\deg_\chi(\Delta) = \deg_\chi(x_1) + \deg_\chi(x_2)$ on
`Multiplicative ℤ`. -/
@[simp]
theorem lineBundleSlope_diagCochar {Γ : Type*} [Group Γ] (x₁ x₂ : Multiplicative ℤ →* Γ)
    (hcomm : ∀ z w : Multiplicative ℤ, Commute (x₁ z) (x₂ w))
    (χ : Γ →* Multiplicative ℤ) :
    lineBundleSlope (diagCochar x₁ x₂ hcomm) χ = lineBundleSlope x₁ χ + lineBundleSlope x₂ χ :=
  cocharDegree_diagCochar multiplicativeIntOrd χ x₁ x₂ hcomm

end CharacterAndDegree

/-! ### 4. Non-Vacuity Witness and Non-Commuting Sharpness Counterexample -/

section Witnesses

/-- Commuting cocharacter witness $x_1(z) = z^2$ on `Multiplicative ℤ`. -/
def witnessCocharTwo : Multiplicative ℤ →* Multiplicative ℤ :=
  zpowCocharOfElem (Multiplicative.ofAdd 2)

/-- Commuting cocharacter witness $x_2(w) = w^3$ on `Multiplicative ℤ`. -/
def witnessCocharThree : Multiplicative ℤ →* Multiplicative ℤ :=
  zpowCocharOfElem (Multiplicative.ofAdd 3)

/-- Elementwise commutativity of `witnessCocharTwo` and `witnessCocharThree`. -/
theorem commute_witnessCochar (z w : Multiplicative ℤ) :
    Commute (witnessCocharTwo z) (witnessCocharThree w) :=
   mul_comm _ _

/-- Active `[Nontrivial]` four-chart clutching witness on `Multiplicative ℤ` moving fiber points
nontrivially and exhibiting nonzero additive diagonal slope $2 + 3 = 5$. -/
theorem fourChartTransition_witness_nontrivial :
    fourChartTransition witnessCocharTwo witnessCocharThree (false, false) (true, true)
        (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, (1 : Multiplicative ℤ)) =
      (Multiplicative.ofAdd (-1), Multiplicative.ofAdd (-1), Multiplicative.ofAdd 5) ∧
    lineBundleSlope (diagCochar witnessCocharTwo witnessCocharThree commute_witnessCochar)
        (MonoidHom.id (Multiplicative ℤ)) = 5 := by
  constructor
  · simp only [fourChartTransition_apply, witnessCocharTwo, witnessCocharThree,
      zpowCocharOfElem_apply, smul_eq_mul, mul_one]
    rfl
  · rw [lineBundleSlope_diagCochar]
    rfl

/-- First non-commuting cocharacter `ofAdd 1 ↦ swap 0 1` into `Equiv.Perm (Fin 3)`. -/
def permCochar01 : Multiplicative ℤ →* Equiv.Perm (Fin 3) :=
  zpowCocharOfElem (Equiv.swap 0 1)

/-- Second non-commuting cocharacter `ofAdd 1 ↦ swap 1 2` into `Equiv.Perm (Fin 3)`. -/
def permCochar12 : Multiplicative ℤ →* Equiv.Perm (Fin 3) :=
  zpowCocharOfElem (Equiv.swap 1 2)

/-- The cocharacters `permCochar01` and `permCochar12` do not commute on `Multiplicative ℤ`. -/
theorem not_commute_permCochar01_permCochar12 :
    ¬ ∀ z w : Multiplicative ℤ, Commute (permCochar01 z) (permCochar12 w) := by
  intro hcomm
  have h0 := Equiv.Perm.ext_iff.mp (hcomm (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)).eq 0
  simp only [permCochar01, permCochar12, zpowCocharOfElem_apply, toAdd_ofAdd, zpow_one,
    Equiv.Perm.coe_mul, Function.comp_apply] at h0
  exact absurd h0 (by decide)

/-- Hypothesis sharpness for `fourChartTransition_comp`: without commutativity of `x₁` and `x₂`,
the four-chart triple cocycle law fails on `Equiv.Perm (Fin 3)` acting on `Fin 3`. -/
theorem fourChartTransition_comp_ne_of_noncommute :
    fourChartTransition permCochar01 permCochar12 (true, false) (true, true)
        (fourChartTransition permCochar01 permCochar12 (false, false) (true, false)
          (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, (0 : Fin 3))) ≠
      fourChartTransition permCochar01 permCochar12 (false, false) (true, true)
        (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, (0 : Fin 3)) := by
  intro hEq
  have h3 := congrArg (fun p ↦ p.2.2) hEq
  simp only [fourChartTransition_apply, permCochar01, permCochar12, zpowCocharOfElem_apply,
    Equiv.Perm.smul_def, Equiv.Perm.coe_mul, Function.comp_apply] at h3
  exact absurd h3 (by decide)

end Witnesses

end AlgebraicGeometry.LaurentBundle
