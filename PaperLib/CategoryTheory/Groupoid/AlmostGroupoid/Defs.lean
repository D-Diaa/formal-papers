module

public import PaperLib.CategoryTheory.Groupoid.PartialGroupoid

/-!
# Almost Groupoids: Algebraic Theory, Isotropy Decomposition, and Partial Groupoid Bridge

Single-sorted algebraic theory of *almost groupoids* (M. Ivan 2023; Gh. Ivan 2025): partial
multiplication `mul?` defined precisely on pairs sharing a common local unit `θ x = θ y`, total
inversion `inv`, ergonomic constructor `AlmostGroupoid.ofPartialMul`, composability (`Comp`),
totalized composable multiplication (`mul`), recursive powers (`npow`), local unit set (`units`),
cancellation, uniqueness of local units and inverses, anti-multiplicativity and involution of
inversion, bidirectional equivalence `AlmostGroupoid.equivPartialGroupoid` with single-sorted
`PartialGroupoid`s satisfying `dom = ran`, vertex `IsotropyGroup` (`Group`) and `IsAbelian`
characterization, and canonical constructors (`empty`, `ofGroup`, `null`, `prod`, `sum`, `sigma`).

## Main definitions

- `PaperLib.CategoryTheory.AlmostGroupoid`: single-sorted algebraic almost groupoid structure on a
  carrier `G`.
- `PaperLib.CategoryTheory.AlmostGroupoid.ofPartialMul`: constructor from a fiberwise
  multiplication on fibers of `θ`.
- `PaperLib.CategoryTheory.AlmostGroupoid.Comp`, `PaperLib.CategoryTheory.AlmostGroupoid.mul`,
  `PaperLib.CategoryTheory.AlmostGroupoid.units`, `PaperLib.CategoryTheory.AlmostGroupoid.npow`:
  composability, totalized multiplication, local unit set, and fiberwise natural powers.
- `PaperLib.CategoryTheory.AlmostGroupoid.toPartialGroupoid`,
  `PaperLib.CategoryTheory.AlmostGroupoid.ofPartialGroupoid`,
  `PaperLib.CategoryTheory.AlmostGroupoid.equivPartialGroupoid`: bidirectional equivalence with
  isotropy-pure `PartialGroupoid`s (`dom = ran`).
- `PaperLib.CategoryTheory.AlmostGroupoid.isotropySet`,
  `PaperLib.CategoryTheory.AlmostGroupoid.IsotropyGroup`,
  `PaperLib.CategoryTheory.AlmostGroupoid.instGroupIsotropyGroup`,
  `PaperLib.CategoryTheory.AlmostGroupoid.IsAbelian`: isotropy fibers, vertex isotropy groups, and
  commutativity.
- `PaperLib.CategoryTheory.AlmostGroupoid.empty`,
  `PaperLib.CategoryTheory.AlmostGroupoid.ofGroup`, `PaperLib.CategoryTheory.AlmostGroupoid.null`,
  `PaperLib.CategoryTheory.AlmostGroupoid.prod`, `PaperLib.CategoryTheory.AlmostGroupoid.sum`,
  `PaperLib.CategoryTheory.AlmostGroupoid.sigma`: canonical almost groupoid constructors.

## Main results

- `PaperLib.CategoryTheory.AlmostGroupoid.comp_iff`,
  `PaperLib.CategoryTheory.AlmostGroupoid.comp_comm`,
  `PaperLib.CategoryTheory.AlmostGroupoid.θ_θ`, `PaperLib.CategoryTheory.AlmostGroupoid.θ_inv`,
  `PaperLib.CategoryTheory.AlmostGroupoid.θ_mul`,
  `PaperLib.CategoryTheory.AlmostGroupoid.units_eq_range_θ`,
  `PaperLib.CategoryTheory.AlmostGroupoid.isUnit_iff_mul?_self_eq_some`: fundamental composability,
  local-unit, and idempotent characterizations.
- `PaperLib.CategoryTheory.AlmostGroupoid.mul_assoc`,
  `PaperLib.CategoryTheory.AlmostGroupoid.mul_left_cancel`,
  `PaperLib.CategoryTheory.AlmostGroupoid.mul_right_cancel`,
  `PaperLib.CategoryTheory.AlmostGroupoid.θ_unique`,
  `PaperLib.CategoryTheory.AlmostGroupoid.inv_unique`,
  `PaperLib.CategoryTheory.AlmostGroupoid.inv_inv`,
  `PaperLib.CategoryTheory.AlmostGroupoid.inv_mul`,
  `PaperLib.CategoryTheory.AlmostGroupoid.pow_comp_self`: associativity, cancellation, uniqueness,
  inversion, and power laws.
- `PaperLib.CategoryTheory.AlmostGroupoid.isAbelian_iff_comp_mul_comm`: abelianness equals
  commutativity on all composable pairs.

## References

- P. J. Higgins, *Notes on Categories and Groupoids*, Van Nostrand Reinhold, 1971.
- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics,
  vol. 5, Springer-Verlag, 1998, `doi:10.1007/978-1-4757-4721-8`, ISBN 978-0-387-98403-2.
- Gh. Ivan, *On three generalizations of the group concept: groupoid, generalized group and almost
  groupoid*, `arXiv:2510.27652` (2025).
- M. Ivan, *Almost groupoids and their substructures*, `arXiv:2602.04897` (2026).
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
universe u v w

/-! ### Core Almost Groupoid Structure and Ergonomic Constructor -/

/-- Single-sorted algebraic *almost groupoid* on a carrier `G` (M. Ivan 2023), consisting of a
unit projection `θ : G → G`, a partial binary multiplication `mul? : G → G → Option G` defined
precisely on pairs `(x, y)` with `θ x = θ y`, and a total inversion `inv : G → G` satisfying
partial associativity, two-sided local unit laws, and two-sided local inverse laws. -/
@[ext] structure AlmostGroupoid (G : Type u) where
  /-- Local unit projection sending `x` to its unit `θ x`. -/
  θ : G → G
  /-- Partial binary multiplication, returning `none` when `θ x ≠ θ y`. -/
  mul? : G → G → Option G
  /-- Total inversion map sending `x` to its inverse `inv x`. -/
  inv : G → G
  /-- Composability criterion: `x * y` is defined iff `θ x = θ y`. -/
  comp_iff_θ_eq : ∀ x y : G, (mul? x y).isSome ↔ θ x = θ y
  /-- Partial associativity: `x * (y * z) = (x * y) * z` as `Option G`. -/
  mul?_assoc : ∀ x y z : G, (mul? y z).bind (mul? x ·) = (mul? x y).bind (mul? · z)
  /-- Left local unit law: `(θ x) * x = x`. -/
  mul?_θ_self : ∀ x : G, mul? (θ x) x = some x
  /-- Right local unit law: `x * (θ x) = x`. -/
  mul?_self_θ : ∀ x : G, mul? x (θ x) = some x
  /-- Left local inverse law: `x⁻¹ * x = θ x`. -/
  mul?_inv_self : ∀ x : G, mul? (inv x) x = some (θ x)
  /-- Right local inverse law: `x * x⁻¹ = θ x`. -/
  mul?_self_inv : ∀ x : G, mul? x (inv x) = some (θ x)

attribute [simp, grind =] AlmostGroupoid.mul?_θ_self AlmostGroupoid.mul?_self_θ
  AlmostGroupoid.mul?_inv_self AlmostGroupoid.mul?_self_inv

namespace AlmostGroupoid

section OfPartialMul
variable {G : Type u}

/-- Construct an `AlmostGroupoid G` from `θ : G → G`, a totalized partial multiplication
`mul : ∀ x y : G, θ x = θ y → G` on fibers of `θ`, and `inv : G → G` satisfying the fiberwise unit,
associativity, and inverse identities. -/
noncomputable def ofPartialMul (θ : G → G) (mul : ∀ x y : G, θ x = θ y → G) (inv : G → G)
    (θ_θ : ∀ x : G, θ (θ x) = θ x)
    (θ_inv : ∀ x : G, θ (inv x) = θ x)
    (θ_mul : ∀ (x y : G) (h : θ x = θ y), θ (mul x y h) = θ x)
    (mul_assoc : ∀ (x y z : G) (hxy : θ x = θ y) (hyz : θ y = θ z),
      mul (mul x y hxy) z ((θ_mul x y hxy).trans (hxy.trans hyz)) =
        mul x (mul y z hyz) (hxy.trans (θ_mul y z hyz).symm))
    (θ_mul_self : ∀ x : G, mul (θ x) x (θ_θ x) = x)
    (mul_self_θ : ∀ x : G, mul x (θ x) (θ_θ x).symm = x)
    (inv_mul_self : ∀ x : G, mul (inv x) x (θ_inv x) = θ x)
    (mul_self_inv : ∀ x : G, mul x (inv x) (θ_inv x).symm = θ x) : AlmostGroupoid G where
  θ := θ
  mul? x y := by classical exact if h : θ x = θ y then some (mul x y h) else none
  inv := inv
  comp_iff_θ_eq x y := by classical by_cases h : θ x = θ y <;> simp [h]
  mul?_assoc x y z := by
    classical
    by_cases hyz : θ y = θ z
    · rw [dite_eq_left_of_eq_true (eq_true hyz), Option.bind_some]
      by_cases hxy : θ x = θ y
      · have h1 : θ x = θ (mul y z hyz) := hxy.trans (θ_mul y z hyz).symm
        have h2 : θ (mul x y hxy) = θ z := (θ_mul x y hxy).trans (hxy.trans hyz)
        rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true hxy),
          Option.bind_some, dite_eq_left_of_eq_true (eq_true h2)]
        exact congrArg some (mul_assoc x y z hxy hyz).symm
      · have h1 : ¬ θ x = θ (mul y z hyz) := fun hc ↦ hxy (hc.trans (θ_mul y z hyz))
        rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false hxy),
          Option.bind_none]
    · rw [dite_eq_right_of_eq_false (eq_false hyz), Option.bind_none]
      by_cases hxy : θ x = θ y
      · have h2 : ¬ θ (mul x y hxy) = θ z := fun hc ↦ hyz (hxy.symm.trans ((θ_mul x y hxy) ▸ hc))
        rw [dite_eq_left_of_eq_true (eq_true hxy), Option.bind_some,
          dite_eq_right_of_eq_false (eq_false h2)]
      · rw [dite_eq_right_of_eq_false (eq_false hxy), Option.bind_none]
  mul?_θ_self x := by
    classical rw [dite_eq_left_of_eq_true (eq_true (θ_θ x))]; exact congrArg some (θ_mul_self x)
  mul?_self_θ x := by
    classical
    rw [dite_eq_left_of_eq_true (eq_true (θ_θ x).symm)]; exact congrArg some (mul_self_θ x)
  mul?_inv_self x := by
    classical rw [dite_eq_left_of_eq_true (eq_true (θ_inv x))]; exact congrArg some (inv_mul_self x)
  mul?_self_inv x := by
    classical
    rw [dite_eq_left_of_eq_true (eq_true (θ_inv x).symm)]; exact congrArg some (mul_self_inv x)

@[simp, grind =] lemma ofPartialMul_θ (θ : G → G) (mul : ∀ x y : G, θ x = θ y → G) (inv : G → G)
    (hθθ hθi hθm hma hθms hmsθ hims hmsi) (x : G) :
    (ofPartialMul θ mul inv hθθ hθi hθm hma hθms hmsθ hims hmsi).θ x = θ x := by rfl

@[simp, grind =] lemma ofPartialMul_inv (θ : G → G) (mul : ∀ x y : G, θ x = θ y → G) (inv : G → G)
    (hθθ hθi hθm hma hθms hmsθ hims hmsi) (x : G) :
    (ofPartialMul θ mul inv hθθ hθi hθm hma hθms hmsθ hims hmsi).inv x = inv x := by rfl

@[simp, grind =] lemma ofPartialMul_mul?_of_eq (θ : G → G) (mul : ∀ x y : G, θ x = θ y → G)
    (inv : G → G) (hθθ hθi hθm hma hθms hmsθ hims hmsi) {x y : G} (h : θ x = θ y) :
    (ofPartialMul θ mul inv hθθ hθi hθm hma hθms hmsθ hims hmsi).mul? x y = some (mul x y h) := by
  classical exact dite_eq_left_of_eq_true (eq_true h)

@[simp, grind =] lemma ofPartialMul_mul?_of_ne (θ : G → G) (mul : ∀ x y : G, θ x = θ y → G)
    (inv : G → G) (hθθ hθi hθm hma hθms hmsθ hims hmsi) {x y : G} (h : θ x ≠ θ y) :
    (ofPartialMul θ mul inv hθθ hθi hθm hma hθms hmsθ hims hmsi).mul? x y = none := by
  classical exact dite_eq_right_of_eq_false (eq_false h)

end OfPartialMul

/-! ### Composability, Totalized Multiplication, Units, and Fundamental Algebraic Laws -/

section Basic
variable {G : Type u} (𝒜 : AlmostGroupoid G)

/-- Composability predicate: `𝒜.Comp x y` asserts that `𝒜.mul? x y` is defined. -/
@[expose] def Comp (x y : G) : Prop := (𝒜.mul? x y).isSome

lemma comp_def (x y : G) : 𝒜.Comp x y = ((𝒜.mul? x y).isSome = true) := rfl

lemma comp_iff_isSome {x y : G} : 𝒜.Comp x y ↔ (𝒜.mul? x y).isSome := Iff.rfl

/-- Composability in `𝒜` is equivalent to sharing the same local unit: `θ x = θ y`. -/
@[simp, grind =] theorem comp_iff {x y : G} : 𝒜.Comp x y ↔ 𝒜.θ x = 𝒜.θ y := 𝒜.comp_iff_θ_eq x y

/-- Composability in an almost groupoid is symmetric: `Comp x y ↔ Comp y x`. -/
theorem comp_comm {x y : G} : 𝒜.Comp x y ↔ 𝒜.Comp y x := by simp [eq_comm]

/-- Every element is composable with itself. -/
theorem comp_self (x : G) : 𝒜.Comp x x := by simp

/-- Totalized product `x * y` on composable pairs `(x, y)` in `𝒜`. -/
def mul (x y : G) (h : 𝒜.Comp x y) : G := (𝒜.mul? x y).get h

lemma mul?_eq_some {x y : G} (h : 𝒜.Comp x y) :
    𝒜.mul? x y = some (𝒜.mul x y h) := (Option.some_get h).symm

lemma mul?_eq_some_iff {x y z : G} : 𝒜.mul? x y = some z ↔ ∃ h : 𝒜.Comp x y, 𝒜.mul x y h = z :=
  ⟨fun hz ↦ ⟨by rw [comp_def, hz]; rfl, by simp [mul, hz]⟩,
    fun ⟨h, hz⟩ ↦ (𝒜.mul?_eq_some h).trans (congrArg some hz)⟩

lemma mul?_eq_none_iff {x y : G} : 𝒜.mul? x y = none ↔ ¬ 𝒜.Comp x y := by
  rw [comp_iff_isSome, Option.eq_none_iff_forall_ne_some, Option.isSome_iff_exists]; push Not; rfl

lemma mul_eq_of_mul?_eq_some {x y z : G} (hz : 𝒜.mul? x y = some z) (h : 𝒜.Comp x y) :
    𝒜.mul x y h = z :=
  Option.some.inj ((𝒜.mul?_eq_some h).symm.trans hz)

lemma mul_eq_iff {x y z : G} (h : 𝒜.Comp x y) : 𝒜.mul x y h = z ↔ 𝒜.mul? x y = some z :=
  ⟨fun hz ↦ (𝒜.mul?_eq_some h).trans (congrArg some hz), fun hz ↦ 𝒜.mul_eq_of_mul?_eq_some hz h⟩

@[simp, grind =] lemma ofPartialMul_mul (θ : G → G) (mul : ∀ x y : G, θ x = θ y → G)
    (inv : G → G) (hθθ hθi hθm hma hθms hmsθ hims hmsi) {x y : G}
    (h : (ofPartialMul θ mul inv hθθ hθi hθm hma hθms hmsθ hims hmsi).Comp x y) :
    (ofPartialMul θ mul inv hθθ hθi hθm hma hθms hmsθ hims hmsi).mul x y h =
      mul x y (by simpa using h) :=
  (ofPartialMul θ mul inv hθθ hθi hθm hma hθms hmsθ hims hmsi).mul_eq_of_mul?_eq_some
    (ofPartialMul_mul?_of_eq θ mul inv hθθ hθi hθm hma hθms hmsθ hims hmsi (by simpa using h)) h

/-- The local unit map `θ` is idempotent: `θ (θ x) = θ x`. -/
@[simp, grind =] theorem θ_θ (x : G) : 𝒜.θ (𝒜.θ x) = 𝒜.θ x :=
  (𝒜.comp_iff_θ_eq (𝒜.θ x) x).mp (by rw [𝒜.mul?_θ_self x]; rfl)

/-- Inversion preserves local units: `θ (inv x) = θ x`. -/
@[simp, grind =] theorem θ_inv (x : G) : 𝒜.θ (𝒜.inv x) = 𝒜.θ x :=
  (𝒜.comp_iff_θ_eq (𝒜.inv x) x).mp (by rw [𝒜.mul?_inv_self x]; rfl)

/-- Composable multiplication preserves local units: `θ (x * y) = θ x`. -/
@[simp, grind =] theorem θ_mul {x y : G} (h : 𝒜.Comp x y) : 𝒜.θ (𝒜.mul x y h) = 𝒜.θ x := by
  have hxy : 𝒜.θ x = 𝒜.θ y := 𝒜.comp_iff.mp h
  have ha := 𝒜.mul?_assoc x y (𝒜.inv y)
  rw [𝒜.mul?_self_inv y, Option.bind_some, ← hxy, 𝒜.mul?_self_θ x, 𝒜.mul?_eq_some h,
    Option.bind_some] at ha
  exact ((𝒜.comp_iff_θ_eq _ _).mp (by rw [← ha]; rfl)).trans ((𝒜.θ_inv y).trans hxy.symm)

lemma θ_mul_of_mul?_eq_some {x y z : G} (hz : 𝒜.mul? x y = some z) : 𝒜.θ z = 𝒜.θ x := by
  have hc : 𝒜.Comp x y := by rw [comp_def, hz]; rfl
  rw [← 𝒜.mul_eq_of_mul?_eq_some hz hc, 𝒜.θ_mul hc]

lemma comp_θ_left (x : G) : 𝒜.Comp (𝒜.θ x) x := by simp

lemma comp_θ_right (x : G) : 𝒜.Comp x (𝒜.θ x) := by simp

lemma mul?_θ_self' {x y : G} (h : 𝒜.θ x = 𝒜.θ y) : 𝒜.mul? (𝒜.θ x) y = some y :=
  h ▸ 𝒜.mul?_θ_self y

lemma mul?_self_θ' {x y : G} (h : 𝒜.θ x = 𝒜.θ y) : 𝒜.mul? x (𝒜.θ y) = some x :=
  h ▸ 𝒜.mul?_self_θ x

@[simp, grind =] lemma mul_θ_left (x : G) (h : 𝒜.Comp (𝒜.θ x) x := 𝒜.comp_θ_left x) :
    𝒜.mul (𝒜.θ x) x h = x := 𝒜.mul_eq_of_mul?_eq_some (𝒜.mul?_θ_self x) h

@[simp, grind =] lemma mul_θ_right (x : G) (h : 𝒜.Comp x (𝒜.θ x) := 𝒜.comp_θ_right x) :
    𝒜.mul x (𝒜.θ x) h = x := 𝒜.mul_eq_of_mul?_eq_some (𝒜.mul?_self_θ x) h

lemma comp_inv_self (x : G) : 𝒜.Comp (𝒜.inv x) x := by simp

lemma comp_self_inv (x : G) : 𝒜.Comp x (𝒜.inv x) := by simp

@[simp, grind =] lemma mul_inv_self (x : G) (h : 𝒜.Comp (𝒜.inv x) x := 𝒜.comp_inv_self x) :
    𝒜.mul (𝒜.inv x) x h = 𝒜.θ x := 𝒜.mul_eq_of_mul?_eq_some (𝒜.mul?_inv_self x) h

@[simp, grind =] lemma mul_self_inv (x : G) (h : 𝒜.Comp x (𝒜.inv x) := 𝒜.comp_self_inv x) :
    𝒜.mul x (𝒜.inv x) h = 𝒜.θ x := 𝒜.mul_eq_of_mul?_eq_some (𝒜.mul?_self_inv x) h

/-- Left inverse cancellation: if `x * y` is defined, then `x⁻¹ * (x * y) = y`. -/
theorem mul?_inv_mul_left {x y : G} (h : 𝒜.Comp x y) :
    𝒜.mul? (𝒜.inv x) (𝒜.mul x y h) = some y := by
  have ha := 𝒜.mul?_assoc (𝒜.inv x) x y
  rwa [𝒜.mul?_eq_some h, Option.bind_some, 𝒜.mul?_inv_self x, Option.bind_some,
    𝒜.mul?_θ_self' (𝒜.comp_iff.mp h)] at ha

/-- Right inverse cancellation: if `x * y` is defined, then `(x * y) * y⁻¹ = x`. -/
theorem mul?_mul_inv_right {x y : G} (h : 𝒜.Comp x y) :
    𝒜.mul? (𝒜.mul x y h) (𝒜.inv y) = some x := by
  have ha := (𝒜.mul?_assoc x y (𝒜.inv y)).symm
  rwa [𝒜.mul?_eq_some h, Option.bind_some, 𝒜.mul?_self_inv y, Option.bind_some,
    𝒜.mul?_self_θ' (𝒜.comp_iff.mp h)] at ha

/-- Left cancellation law: if `x * y₁ = x * y₂`, then `y₁ = y₂`. -/
theorem mul_left_cancel {x y₁ y₂ : G} (h₁ : 𝒜.Comp x y₁) (h₂ : 𝒜.Comp x y₂)
    (heq : 𝒜.mul x y₁ h₁ = 𝒜.mul x y₂ h₂) : y₁ = y₂ :=
  Option.some.inj ((heq ▸ 𝒜.mul?_inv_mul_left h₁).symm.trans (𝒜.mul?_inv_mul_left h₂))

/-- Right cancellation law: if `x₁ * y = x₂ * y`, then `x₁ = x₂`. -/
theorem mul_right_cancel {x₁ x₂ y : G} (h₁ : 𝒜.Comp x₁ y) (h₂ : 𝒜.Comp x₂ y)
    (heq : 𝒜.mul x₁ y h₁ = 𝒜.mul x₂ y h₂) : x₁ = x₂ :=
  Option.some.inj ((heq ▸ 𝒜.mul?_mul_inv_right h₁).symm.trans (𝒜.mul?_mul_inv_right h₂))

/-- Uniqueness of the local unit: if `e * x = x` or `x * e = x`, then `e = θ x`. -/
theorem θ_unique {x e : G} (h : 𝒜.mul? e x = some x ∨ 𝒜.mul? x e = some x) : e = 𝒜.θ x := by
  rcases h with hl | hr
  · have hc : 𝒜.Comp e x := by rw [comp_def, hl]; rfl
    exact 𝒜.mul_right_cancel hc (𝒜.comp_θ_left x)
      ((𝒜.mul_eq_of_mul?_eq_some hl hc).trans (𝒜.mul_θ_left x).symm)
  · have hc : 𝒜.Comp x e := by rw [comp_def, hr]; rfl
    exact 𝒜.mul_left_cancel hc (𝒜.comp_θ_right x)
      ((𝒜.mul_eq_of_mul?_eq_some hr hc).trans (𝒜.mul_θ_right x).symm)

/-- Uniqueness of the local inverse: if `y * x = θ x` or `x * y = θ x`, then `y = inv x`. -/
theorem inv_unique {x y : G} (h : 𝒜.mul? y x = some (𝒜.θ x) ∨ 𝒜.mul? x y = some (𝒜.θ x)) :
    y = 𝒜.inv x := by
  rcases h with hl | hr
  · have hc : 𝒜.Comp y x := by rw [comp_def, hl]; rfl
    exact 𝒜.mul_right_cancel hc (𝒜.comp_inv_self x)
      ((𝒜.mul_eq_of_mul?_eq_some hl hc).trans (𝒜.mul_inv_self x).symm)
  · have hc : 𝒜.Comp x y := by rw [comp_def, hr]; rfl
    exact 𝒜.mul_left_cancel hc (𝒜.comp_self_inv x)
      ((𝒜.mul_eq_of_mul?_eq_some hr hc).trans (𝒜.mul_self_inv x).symm)

/-- The set `G₀ = {u ∈ G | θ u = u}` of local units of `𝒜`. -/
def units : Set G := {u : G | 𝒜.θ u = u}

lemma units_def : 𝒜.units = {u : G | 𝒜.θ u = u} := by rfl

@[simp, grind =] lemma mem_units_iff {u : G} : u ∈ 𝒜.units ↔ 𝒜.θ u = u := Iff.rfl

lemma θ_mem_units (x : G) : 𝒜.θ x ∈ 𝒜.units := 𝒜.θ_θ x

/-- The unit set `G₀` coincides with `Set.range 𝒜.θ` (surjectivity of `θ : G → G₀`). -/
theorem units_eq_range_θ : 𝒜.units = Set.range 𝒜.θ :=
  Set.ext fun u ↦ ⟨fun hu ↦ ⟨u, hu⟩, fun ⟨x, hx⟩ ↦ hx ▸ 𝒜.θ_θ x⟩

/-- An element lies in `𝒜.units` iff it is idempotent under `mul?` (`mul? u u = some u`). -/
theorem isUnit_iff_mul?_self_eq_some {u : G} : u ∈ 𝒜.units ↔ 𝒜.mul? u u = some u :=
  ⟨fun hu ↦ by rw [mem_units_iff] at hu; nth_rw 2 [← hu]; exact 𝒜.mul?_self_θ u,
    fun huu ↦ (𝒜.θ_unique (.inl huu)).symm⟩

/-- Every unit element satisfies `u * u = u`. -/
theorem mul_θ_of_mem_units {u : G} (hu : u ∈ 𝒜.units) (h : 𝒜.Comp u u := 𝒜.comp_self u) :
    𝒜.mul u u h = u :=
  𝒜.mul_eq_of_mul?_eq_some (𝒜.isUnit_iff_mul?_self_eq_some.mp hu) h

lemma mul_left_of_mem_units {u x : G} (hu : u ∈ 𝒜.units) (h : 𝒜.Comp u x) :
    𝒜.mul u x h = x :=
  𝒜.mul_eq_of_mul?_eq_some ((𝒜.mem_units_iff.mp hu) ▸ 𝒜.mul?_θ_self' (𝒜.comp_iff.mp h)) h

lemma mul_right_of_mem_units {x u : G} (hu : u ∈ 𝒜.units) (h : 𝒜.Comp x u) :
    𝒜.mul x u h = x :=
  𝒜.mul_eq_of_mul?_eq_some ((𝒜.mem_units_iff.mp hu) ▸ 𝒜.mul?_self_θ' (𝒜.comp_iff.mp h)) h

/-- Every unit element is fixed by inversion: `inv u = u`. -/
theorem inv_eq_of_mem_units {u : G} (hu : u ∈ 𝒜.units) : 𝒜.inv u = u := by
  symm
  refine 𝒜.inv_unique (.inl ?_)
  rw [𝒜.mem_units_iff.mp hu]
  exact 𝒜.isUnit_iff_mul?_self_eq_some.mp hu

/-- Inversion is involutive: `(x⁻¹)⁻¹ = x`. -/
@[simp, grind =] theorem inv_inv (x : G) : 𝒜.inv (𝒜.inv x) = x :=
  (𝒜.inv_unique (.inl (by rw [𝒜.θ_inv x]; exact 𝒜.mul?_self_inv x))).symm

/-- Inversion preserves composability in reverse order: `Comp (inv y) (inv x) ↔ Comp x y`. -/
theorem comp_inv_iff {x y : G} : 𝒜.Comp (𝒜.inv y) (𝒜.inv x) ↔ 𝒜.Comp x y := by
  simp [eq_comm]

lemma comp_mul_left {x y z : G} (hxy : 𝒜.Comp x y) (hyz : 𝒜.Comp y z) :
    𝒜.Comp (𝒜.mul x y hxy) z := by
  rw [comp_iff, 𝒜.θ_mul hxy]; exact (𝒜.comp_iff.mp hxy).trans (𝒜.comp_iff.mp hyz)

lemma comp_mul_right {x y z : G} (hxy : 𝒜.Comp x y) (hyz : 𝒜.Comp y z) :
    𝒜.Comp x (𝒜.mul y z hyz) := by
  rw [comp_iff, 𝒜.θ_mul hyz]; exact 𝒜.comp_iff.mp hxy

/-- Associativity of totalized composable multiplication: `(x * y) * z = x * (y * z)`. -/
theorem mul_assoc {x y z : G} (hxy : 𝒜.Comp x y) (hyz : 𝒜.Comp y z) :
    𝒜.mul (𝒜.mul x y hxy) z (𝒜.comp_mul_left hxy hyz) =
      𝒜.mul x (𝒜.mul y z hyz) (𝒜.comp_mul_right hxy hyz) :=
  Option.some.inj (by
    have ha := (𝒜.mul?_assoc x y z).symm
    rwa [𝒜.mul?_eq_some hxy, Option.bind_some, 𝒜.mul?_eq_some hyz, Option.bind_some,
      𝒜.mul?_eq_some (𝒜.comp_mul_left hxy hyz), 𝒜.mul?_eq_some (𝒜.comp_mul_right hxy hyz)] at ha)

/-- Inversion is anti-multiplicative on composable pairs: `(x * y)⁻¹ = y⁻¹ * x⁻¹`. -/
theorem inv_mul {x y : G} (hxy : 𝒜.Comp x y) :
    𝒜.inv (𝒜.mul x y hxy) = 𝒜.mul (𝒜.inv y) (𝒜.inv x) (𝒜.comp_inv_iff.mpr hxy) := by
  symm
  refine 𝒜.inv_unique (.inl ?_)
  have hc1 : 𝒜.Comp (𝒜.inv y) (𝒜.inv x) := 𝒜.comp_inv_iff.mpr hxy
  have ha := (𝒜.mul?_assoc (𝒜.inv y) (𝒜.inv x) (𝒜.mul x y hxy)).symm
  rw [𝒜.mul?_eq_some hc1, Option.bind_some, 𝒜.mul?_inv_mul_left hxy, Option.bind_some,
    𝒜.mul?_inv_self y, ← 𝒜.comp_iff.mp hxy] at ha
  rw [𝒜.θ_mul hxy]
  exact ha

/-- Fiber-valued natural power `(x^n, θ (x^n) = θ x)` of `x` in `𝒜`. -/
def npowSub (x : G) : ℕ → {y : G // 𝒜.θ y = 𝒜.θ x}
  | 0 => ⟨𝒜.θ x, 𝒜.θ_θ x⟩
  | n + 1 => ⟨𝒜.mul (npowSub x n).1 x (𝒜.comp_iff.mpr (npowSub x n).2),
      (𝒜.θ_mul _).trans (npowSub x n).2⟩

/-- Natural-number power `x^n` of an element `x` inside its local fiber `{y | θ y = θ x}`. -/
def npow (x : G) (n : ℕ) : G := (𝒜.npowSub x n).1

@[simp, grind =] lemma θ_npow (x : G) (n : ℕ) : 𝒜.θ (𝒜.npow x n) = 𝒜.θ x := (𝒜.npowSub x n).2

/-- Every natural power `npow x n` is composable with `x`, so `x², x³, ...` are all defined. -/
theorem pow_comp_self (x : G) (n : ℕ) : 𝒜.Comp (𝒜.npow x n) x :=
  𝒜.comp_iff.mpr (𝒜.θ_npow x n)

@[simp, grind =] lemma npow_zero (x : G) : 𝒜.npow x 0 = 𝒜.θ x := by rfl

@[simp, grind =] lemma npow_succ (x : G) (n : ℕ) :
    𝒜.npow x (n + 1) = 𝒜.mul (𝒜.npow x n) x (𝒜.pow_comp_self x n) := by rfl

lemma npow_one (x : G) : 𝒜.npow x 1 = x := 𝒜.mul_θ_left x _

end Basic

/-! ### Bidirectional Bridge with `PartialGroupoid` -/

section ToPartialGroupoid
variable {G : Type u} (𝒜 : AlmostGroupoid G)

lemma isPartialIdentity_θ (g : G) : IsPartialIdentity 𝒜.mul? (𝒜.θ g) :=
  ⟨fun _ hx ↦ 𝒜.mul?_θ_self' ((𝒜.comp_iff_θ_eq _ _).mp hx ▸ (𝒜.θ_θ g).symm),
   fun _ hx ↦ 𝒜.mul?_self_θ' (((𝒜.comp_iff_θ_eq _ _).mp hx).trans (𝒜.θ_θ g))⟩

/-- View an `AlmostGroupoid G` as a Lawson `PartialGroupoid G` with `dom = ran = θ`. -/
@[expose] def toPartialGroupoid : PartialGroupoid G where
  mul? := 𝒜.mul?
  mul?_assoc := 𝒜.mul?_assoc
  comp_assoc_iff g h l := by
    refine ⟨fun hb ↦ ?_, fun ⟨hgh, hhl⟩ ↦ ?_⟩
    · rcases hhl : 𝒜.mul? h l with _ | hl
      · rw [hhl, Option.bind_none] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [hhl, Option.bind_some] at hb
        have h1 : 𝒜.θ g = 𝒜.θ hl := (𝒜.comp_iff_θ_eq g hl).mp hb
        have h2 : 𝒜.θ hl = 𝒜.θ h := 𝒜.θ_mul_of_mul?_eq_some hhl
        exact ⟨(𝒜.comp_iff_θ_eq g h).mpr (h1.trans h2), rfl⟩
    · rw [𝒜.mul?_eq_some hhl, Option.bind_some]
      exact (𝒜.comp_iff_θ_eq _ _).mpr (((𝒜.comp_iff_θ_eq g h).mp hgh).trans (𝒜.θ_mul hhl).symm)
  exists_left_right_id g := ⟨⟨𝒜.θ g, 𝒜.isPartialIdentity_θ g, 𝒜.mul?_θ_self g⟩,
    ⟨𝒜.θ g, 𝒜.isPartialIdentity_θ g, 𝒜.mul?_self_θ g⟩⟩
  exists_inv g := ⟨𝒜.inv g, ⟨𝒜.θ g, 𝒜.isPartialIdentity_θ g, 𝒜.mul?_inv_self g⟩,
    ⟨𝒜.θ g, 𝒜.isPartialIdentity_θ g, 𝒜.mul?_self_inv g⟩⟩

@[simp, grind =] lemma toPartialGroupoid_mul? (x y : G) :
    𝒜.toPartialGroupoid.mul? x y = 𝒜.mul? x y := rfl

@[simp, grind =] lemma toPartialGroupoid_comp_iff {x y : G} :
    𝒜.toPartialGroupoid.Comp x y ↔ 𝒜.Comp x y := Iff.rfl

@[simp, grind =] lemma toPartialGroupoid_mul {x y : G} (h : 𝒜.toPartialGroupoid.Comp x y) :
    𝒜.toPartialGroupoid.mul x y h = 𝒜.mul x y h := by rfl

@[simp, grind =] lemma toPartialGroupoid_dom (x : G) :
    𝒜.toPartialGroupoid.dom x = 𝒜.θ x :=
  (𝒜.toPartialGroupoid.dom_unique (𝒜.isPartialIdentity_θ x) (𝒜.comp_θ_right x)).symm

@[simp, grind =] lemma toPartialGroupoid_ran (x : G) :
    𝒜.toPartialGroupoid.ran x = 𝒜.θ x :=
  (𝒜.toPartialGroupoid.ran_unique (𝒜.isPartialIdentity_θ x) (𝒜.comp_θ_left x)).symm

@[simp, grind =] lemma toPartialGroupoid_inv (x : G) :
    𝒜.toPartialGroupoid.inv x = 𝒜.inv x :=
  (𝒜.toPartialGroupoid.inv_eq_of_mul?_eq_some_dom (by simp)).symm

@[simp, grind =] lemma toPartialGroupoid_isIdentity_iff {e : G} :
    𝒜.toPartialGroupoid.IsIdentity e ↔ e ∈ 𝒜.units :=
  𝒜.toPartialGroupoid.isIdentity_iff_mul?_self_eq_some.trans 𝒜.isUnit_iff_mul?_self_eq_some.symm

@[simp, grind =] lemma toPartialGroupoid_identities :
    𝒜.toPartialGroupoid.identities = 𝒜.units := by ext e; simp

@[simp, grind =] lemma toPartialGroupoid_isotropyBundle :
    𝒜.toPartialGroupoid.isotropyBundle = Set.univ := by ext x; simp

end ToPartialGroupoid

section OfPartialGroupoid
variable {G : Type u}

/-- Construct an `AlmostGroupoid G` from any `PartialGroupoid G` satisfying `∀ g, dom g = ran g`. -/
noncomputable def ofPartialGroupoid (𝒢 : PartialGroupoid G) (h : ∀ g : G, 𝒢.dom g = 𝒢.ran g) :
    AlmostGroupoid G where
  θ := 𝒢.dom
  mul? := 𝒢.mul?
  inv := 𝒢.inv
  comp_iff_θ_eq x y := by rw [← 𝒢.comp_iff_isSome, 𝒢.comp_iff_dom_eq_ran, ← h y]
  mul?_assoc := 𝒢.mul?_assoc
  mul?_θ_self x := by rw [h x]; exact 𝒢.mul?_ran x
  mul?_self_θ := 𝒢.mul?_dom
  mul?_inv_self := 𝒢.mul?_inv_self
  mul?_self_inv x := by rw [𝒢.mul?_self_inv x, ← h x]

@[simp, grind =] lemma ofPartialGroupoid_θ (𝒢 : PartialGroupoid G)
    (h : ∀ g : G, 𝒢.dom g = 𝒢.ran g) (x : G) : (ofPartialGroupoid 𝒢 h).θ x = 𝒢.dom x := by rfl

@[simp, grind =] lemma ofPartialGroupoid_mul? (𝒢 : PartialGroupoid G)
    (h : ∀ g : G, 𝒢.dom g = 𝒢.ran g) (x y : G) :
    (ofPartialGroupoid 𝒢 h).mul? x y = 𝒢.mul? x y := by rfl

@[simp, grind =] lemma ofPartialGroupoid_inv (𝒢 : PartialGroupoid G)
    (h : ∀ g : G, 𝒢.dom g = 𝒢.ran g) (x : G) : (ofPartialGroupoid 𝒢 h).inv x = 𝒢.inv x := by rfl

@[simp, grind =] lemma ofPartialGroupoid_toPartialGroupoid (𝒢 : PartialGroupoid G)
    (h : ∀ g : G, 𝒢.dom g = 𝒢.ran g) : (ofPartialGroupoid 𝒢 h).toPartialGroupoid = 𝒢 :=
  PartialGroupoid.ext rfl

@[simp, grind =] lemma toPartialGroupoid_ofPartialGroupoid (𝒜 : AlmostGroupoid G)
    (h : ∀ g : G, 𝒜.toPartialGroupoid.dom g = 𝒜.toPartialGroupoid.ran g) :
    ofPartialGroupoid 𝒜.toPartialGroupoid h = 𝒜 :=
  AlmostGroupoid.ext (funext 𝒜.toPartialGroupoid_dom) rfl (funext 𝒜.toPartialGroupoid_inv)

/-- Canonical equivalence between `AlmostGroupoid G` and partial groupoids on `G` whose domain and
range maps coincide (`∀ g, dom g = ran g`). -/
noncomputable def equivPartialGroupoid (G : Type u) :
    AlmostGroupoid G ≃ {𝒢 : PartialGroupoid G // ∀ g : G, 𝒢.dom g = 𝒢.ran g} where
  toFun 𝒜 := ⟨𝒜.toPartialGroupoid, fun g ↦ by simp⟩
  invFun 𝒢 := ofPartialGroupoid 𝒢.1 𝒢.2
  left_inv 𝒜 := toPartialGroupoid_ofPartialGroupoid 𝒜 _
  right_inv 𝒢 := Subtype.ext (ofPartialGroupoid_toPartialGroupoid 𝒢.1 𝒢.2)

@[simp, grind =] lemma equivPartialGroupoid_apply_coe (𝒜 : AlmostGroupoid G) :
    (equivPartialGroupoid G 𝒜 : PartialGroupoid G) = 𝒜.toPartialGroupoid := by rfl

@[simp, grind =] lemma equivPartialGroupoid_symm_apply
    (𝒢 : {𝒢 : PartialGroupoid G // ∀ g : G, 𝒢.dom g = 𝒢.ran g}) :
    (equivPartialGroupoid G).symm 𝒢 = ofPartialGroupoid 𝒢.1 𝒢.2 := by rfl

end OfPartialGroupoid

/-! ### Isotropy Groups and Abelian Almost Groupoids -/

section Isotropy
variable {G : Type u} (𝒜 : AlmostGroupoid G)

/-- The isotropy fiber `G(u) = {x ∈ G | θ x = u}` over `u ∈ G`. -/
def isotropySet (u : G) : Set G := {x : G | 𝒜.θ x = u}

lemma isotropySet_def (u : G) : 𝒜.isotropySet u = {x : G | 𝒜.θ x = u} := by rfl

@[simp, grind =] lemma mem_isotropySet_iff {u x : G} : x ∈ 𝒜.isotropySet u ↔ 𝒜.θ x = u := Iff.rfl

@[simp, grind =] lemma toPartialGroupoid_isotropySet (u : G) :
    𝒜.toPartialGroupoid.isotropySet u = 𝒜.isotropySet u := by ext x; simp

lemma disjoint_isotropySet {u₁ u₂ : G} (hne : u₁ ≠ u₂) :
    Disjoint (𝒜.isotropySet u₁) (𝒜.isotropySet u₂) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)

/-- The isotropy group `G(u) = {x : G // θ x = u}` attached to a local unit `u ∈ 𝒜.units`. -/
abbrev IsotropyGroup (u : G) (_hu : u ∈ 𝒜.units) : Type u := {x : G // 𝒜.θ x = u}

/-- Group structure on the isotropy fiber `𝒜.IsotropyGroup u hu` at `u ∈ 𝒜.units`. -/
instance instGroupIsotropyGroup (u : G) (hu : u ∈ 𝒜.units) : Group (𝒜.IsotropyGroup u hu) where
  one := ⟨u, 𝒜.mem_units_iff.mp hu⟩
  mul a b := ⟨𝒜.mul a.1 b.1 (𝒜.comp_iff.mpr (a.2.trans b.2.symm)), (𝒜.θ_mul _).trans a.2⟩
  inv a := ⟨𝒜.inv a.1, (𝒜.θ_inv a.1).trans a.2⟩
  mul_assoc _ _ _ := Subtype.ext (𝒜.mul_assoc _ _)
  one_mul _ := Subtype.ext (𝒜.mul_left_of_mem_units hu _)
  mul_one _ := Subtype.ext (𝒜.mul_right_of_mem_units hu _)
  inv_mul_cancel a := Subtype.ext ((𝒜.mul_inv_self a.1 _).trans a.2)

namespace IsotropyGroup

@[simp] lemma coe_one {u : G} (hu : u ∈ 𝒜.units) : (1 : 𝒜.IsotropyGroup u hu).1 = u := rfl

@[simp] lemma coe_mul {u : G} (hu : u ∈ 𝒜.units) (a b : 𝒜.IsotropyGroup u hu) :
    (a * b : 𝒜.IsotropyGroup u hu).1 =
      𝒜.mul a.1 b.1 (𝒜.comp_iff.mpr (a.2.trans b.2.symm)) := rfl

@[simp] lemma coe_inv {u : G} (hu : u ∈ 𝒜.units) (a : 𝒜.IsotropyGroup u hu) :
    (a⁻¹ : 𝒜.IsotropyGroup u hu).1 = 𝒜.inv a.1 := rfl

@[simp] lemma coe_pow {u : G} (hu : u ∈ 𝒜.units) (a : 𝒜.IsotropyGroup u hu) (n : ℕ) :
    (a ^ n : 𝒜.IsotropyGroup u hu).1 = 𝒜.npow a.1 n := by
  induction n with
  | zero => exact a.2.symm
  | succ n ih =>
    rw [pow_succ, coe_mul, npow_succ]
    congr 1

end IsotropyGroup

/-- Multiplicative equivalence between `𝒜.IsotropyGroup u hu` and the isotropy group of
`𝒜.toPartialGroupoid` at `u`. -/
noncomputable def isotropyGroupMulEquiv (u : G) (hu : u ∈ 𝒜.units) :
    𝒜.IsotropyGroup u hu ≃*
      𝒜.toPartialGroupoid.IsotropyGroup u (𝒜.toPartialGroupoid_isIdentity_iff.mpr hu) where
  toFun a := ⟨a.1, by simp [a.2], by simp [a.2]⟩
  invFun a := ⟨a.1, by simpa using a.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- An almost groupoid `𝒜` is *abelian* (commutative) if every isotropy group `G(u)` is abelian. -/
def IsAbelian : Prop :=
  ∀ u (hu : u ∈ 𝒜.units), ∀ a b : 𝒜.IsotropyGroup u hu, a * b = b * a

lemma isAbelian_def :
    𝒜.IsAbelian = ∀ u (hu : u ∈ 𝒜.units), ∀ a b : 𝒜.IsotropyGroup u hu, a * b = b * a := by rfl

/-- `𝒜` is abelian iff every composable pair commutes under `𝒜.mul`. -/
theorem isAbelian_iff_comp_mul_comm :
    𝒜.IsAbelian ↔ ∀ x y (h : 𝒜.Comp x y), 𝒜.mul x y h = 𝒜.mul y x (𝒜.comp_comm.mp h) := by
  refine ⟨fun hab x y h ↦ ?_, fun hcomm u hu a b ↦ Subtype.ext (hcomm a.1 b.1 _)⟩
  exact congrArg Subtype.val
    (hab (𝒜.θ x) (𝒜.θ_mem_units x) ⟨x, rfl⟩ ⟨y, (𝒜.comp_iff.mp h).symm⟩)

end Isotropy

/-! ### Canonical Constructors -/

/-- The unique almost groupoid on `Empty`. -/
def empty : AlmostGroupoid Empty where
  θ := Empty.elim
  mul? x _ := x.elim
  inv := Empty.elim
  comp_iff_θ_eq x := x.elim
  mul?_assoc x := x.elim
  mul?_θ_self x := x.elim
  mul?_self_θ x := x.elim
  mul?_inv_self x := x.elim
  mul?_self_inv x := x.elim

@[simp, grind =] lemma empty_θ (x : Empty) : empty.θ x = x.elim := by rfl

@[simp, grind =] lemma empty_mul? (x _y : Empty) : empty.mul? x _y = none := x.elim

lemma empty_comp_iff {x _y : Empty} : empty.Comp x _y ↔ False := x.elim

@[simp, grind =] lemma empty_mul {x _y : Empty} (h : empty.Comp x _y) : empty.mul x _y h = x :=
  x.elim

@[simp, grind =] lemma empty_inv (x : Empty) : empty.inv x = x.elim := by rfl

@[simp, grind =] lemma empty_units : empty.units = ∅ := Set.eq_empty_of_isEmpty _

section OfGroup
variable (G : Type u) [Group G]

/-- Every group `G` forms a total `AlmostGroupoid G` over `{1}` with `θ _ = 1`. -/
def ofGroup : AlmostGroupoid G where
  θ _ := 1
  mul? x y := some (x * y)
  inv x := x⁻¹
  comp_iff_θ_eq _ _ := by simp
  mul?_assoc _ _ _ := by simp [_root_.mul_assoc]
  mul?_θ_self x := congrArg some (one_mul x)
  mul?_self_θ x := congrArg some (mul_one x)
  mul?_inv_self x := congrArg some (inv_mul_cancel x)
  mul?_self_inv x := congrArg some (mul_inv_cancel x)

variable {G}

@[simp, grind =] lemma ofGroup_θ (x : G) : (ofGroup G).θ x = 1 := by rfl

@[simp, grind =] lemma ofGroup_mul? (x y : G) : (ofGroup G).mul? x y = some (x * y) := by rfl

lemma ofGroup_comp (x y : G) : (ofGroup G).Comp x y := by simp

lemma ofGroup_comp_iff {x y : G} : (ofGroup G).Comp x y ↔ True := by simp

@[simp, grind =] lemma ofGroup_mul (x y : G) (h : (ofGroup G).Comp x y := ofGroup_comp x y) :
    (ofGroup G).mul x y h = x * y := by rfl

@[simp, grind =] lemma ofGroup_inv (x : G) : (ofGroup G).inv x = x⁻¹ := by rfl

@[simp, grind =] lemma ofGroup_units : (ofGroup G).units = {(1 : G)} := by
  ext x; simp [eq_comm]

@[simp, grind =] lemma ofGroup_toPartialGroupoid :
    (ofGroup G).toPartialGroupoid = PartialGroupoid.ofGroup G :=
  PartialGroupoid.ext rfl

/-- `ofGroup G` is abelian iff every pair of elements in `G` commutes. -/
theorem ofGroup_isAbelian_iff : (ofGroup G).IsAbelian ↔ ∀ x y : G, x * y = y * x := by
  rw [(ofGroup G).isAbelian_iff_comp_mul_comm]
  exact ⟨fun h x y ↦ h x y (ofGroup_comp x y), fun h x y _ ↦ h x y⟩

/-- Any commutative group defines an abelian almost groupoid. -/
theorem ofCommGroup_isAbelian {A : Type u} [CommGroup A] : (ofGroup A).IsAbelian :=
  ofGroup_isAbelian_iff.mpr mul_comm

end OfGroup

section Null
variable (G₀ : Type u)

/-- The *null almost groupoid* on any type `G₀`, with `θ = id`, `inv = id`, and `u * u = u`. -/
noncomputable def null : AlmostGroupoid G₀ :=
  ofPartialMul id (fun x _ _ ↦ x) id
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

variable {G₀}

@[simp, grind =] lemma null_θ (u : G₀) : (null G₀).θ u = u := by rfl

lemma null_mul?_of_eq {x y : G₀} (h : x = y) : (null G₀).mul? x y = some x :=
  ofPartialMul_mul?_of_eq _ _ _ _ _ _ _ _ _ _ _ h

@[simp, grind =] lemma null_mul?_self (u : G₀) : (null G₀).mul? u u = some u :=
  null_mul?_of_eq rfl

lemma null_mul?_of_ne {x y : G₀} (h : x ≠ y) : (null G₀).mul? x y = none :=
  ofPartialMul_mul?_of_ne _ _ _ _ _ _ _ _ _ _ _ h

lemma null_comp_iff {x y : G₀} : (null G₀).Comp x y ↔ x = y := by simp

@[simp, grind =] lemma null_mul {x y : G₀} (h : (null G₀).Comp x y) :
    (null G₀).mul x y h = x :=
  (null G₀).mul_eq_of_mul?_eq_some (null_mul?_of_eq (by simpa using h)) h

@[simp, grind =] lemma null_inv (u : G₀) : (null G₀).inv u = u := by rfl

@[simp, grind =] lemma null_units : (null G₀).units = Set.univ := by ext u; simp

/-- Every null almost groupoid is abelian. -/
theorem null_isAbelian : (null G₀).IsAbelian :=
  (null G₀).isAbelian_iff_comp_mul_comm.mpr fun x y h ↦ by simp [show x = y by simpa using h]

end Null

section Prod
variable {G₁ : Type u} {G₂ : Type v} (𝒜₁ : AlmostGroupoid G₁) (𝒜₂ : AlmostGroupoid G₂)

/-- Direct product of two almost groupoids on `G₁ × G₂`. -/
def prod : AlmostGroupoid (G₁ × G₂) where
  θ p := (𝒜₁.θ p.1, 𝒜₂.θ p.2)
  mul? p q := match 𝒜₁.mul? p.1 q.1, 𝒜₂.mul? p.2 q.2 with
    | some a, some b => some (a, b)
    | _, _ => none
  inv p := (𝒜₁.inv p.1, 𝒜₂.inv p.2)
  comp_iff_θ_eq p q := by
    rw [Prod.ext_iff, ← 𝒜₁.comp_iff_θ_eq, ← 𝒜₂.comp_iff_θ_eq]
    cases 𝒜₁.mul? p.1 q.1 <;> cases 𝒜₂.mul? p.2 q.2 <;> simp
  mul?_assoc p q r := by
    have h1 := 𝒜₁.mul?_assoc p.1 q.1 r.1
    have h2 := 𝒜₂.mul?_assoc p.2 q.2 r.2
    rcases hqr1 : 𝒜₁.mul? q.1 r.1 with _ | qr1 <;>
      rcases hqr2 : 𝒜₂.mul? q.2 r.2 with _ | qr2 <;>
      rcases hpq1 : 𝒜₁.mul? p.1 q.1 with _ | pq1 <;>
      rcases hpq2 : 𝒜₂.mul? p.2 q.2 with _ | pq2
    · rfl
    · rfl
    · rfl
    · dsimp only [Option.bind_none, Option.bind_some]
      rw [hqr1, hpq1, Option.bind_none, Option.bind_some] at h1
      rw [← h1]
    · rfl
    · rfl
    · rfl
    · dsimp only [Option.bind_none, Option.bind_some]
      rw [hqr1, hpq1, Option.bind_none, Option.bind_some] at h1
      rw [← h1]
    · rfl
    · rfl
    · rfl
    · dsimp only [Option.bind_none, Option.bind_some]
      rw [hqr2, hpq2, Option.bind_none, Option.bind_some] at h2
      rw [← h2]
      cases 𝒜₁.mul? pq1 r.1 <;> rfl
    · dsimp only [Option.bind_none, Option.bind_some]
      rw [hqr1, hpq1, Option.bind_some, Option.bind_none] at h1
      rw [h1]
    · dsimp only [Option.bind_none, Option.bind_some]
      rw [hqr1, hpq1, Option.bind_some, Option.bind_none] at h1
      rw [h1]
    · dsimp only [Option.bind_none, Option.bind_some]
      rw [hqr2, hpq2, Option.bind_some, Option.bind_none] at h2
      rw [h2]
      cases 𝒜₁.mul? p.1 qr1 <;> rfl
    · dsimp only [Option.bind_some]
      rw [hqr1, hpq1, Option.bind_some, Option.bind_some] at h1
      rw [hqr2, hpq2, Option.bind_some, Option.bind_some] at h2
      rw [h1, h2]
  mul?_θ_self p := by simp
  mul?_self_θ p := by simp
  mul?_inv_self p := by simp
  mul?_self_inv p := by simp

@[simp, grind =] lemma prod_θ (p : G₁ × G₂) :
    (𝒜₁.prod 𝒜₂).θ p = (𝒜₁.θ p.1, 𝒜₂.θ p.2) := by rfl

lemma prod_mul? (p q : G₁ × G₂) : (𝒜₁.prod 𝒜₂).mul? p q =
    match 𝒜₁.mul? p.1 q.1, 𝒜₂.mul? p.2 q.2 with
    | some a, some b => some (a, b)
    | _, _ => none := by rfl

lemma prod_comp_iff {p q : G₁ × G₂} :
    (𝒜₁.prod 𝒜₂).Comp p q ↔ 𝒜₁.Comp p.1 q.1 ∧ 𝒜₂.Comp p.2 q.2 := by
  simp [Prod.ext_iff]

@[simp, grind =] lemma prod_mul {p q : G₁ × G₂} (h : (𝒜₁.prod 𝒜₂).Comp p q) :
    (𝒜₁.prod 𝒜₂).mul p q h =
      (𝒜₁.mul p.1 q.1 ((𝒜₁.prod_comp_iff 𝒜₂).mp h).1,
        𝒜₂.mul p.2 q.2 ((𝒜₁.prod_comp_iff 𝒜₂).mp h).2) := by
  have hc := (𝒜₁.prod_comp_iff 𝒜₂).mp h
  refine (𝒜₁.prod 𝒜₂).mul_eq_of_mul?_eq_some ?_ h
  rw [prod_mul?, 𝒜₁.mul?_eq_some hc.1, 𝒜₂.mul?_eq_some hc.2]

@[simp, grind =] lemma prod_inv (p : G₁ × G₂) :
    (𝒜₁.prod 𝒜₂).inv p = (𝒜₁.inv p.1, 𝒜₂.inv p.2) := by rfl

@[simp, grind =] lemma prod_units :
    (𝒜₁.prod 𝒜₂).units = 𝒜₁.units ×ˢ 𝒜₂.units := by
  ext ⟨a, b⟩; simp

@[simp, grind =] lemma prod_toPartialGroupoid :
    (𝒜₁.prod 𝒜₂).toPartialGroupoid = 𝒜₁.toPartialGroupoid.prod 𝒜₂.toPartialGroupoid :=
  PartialGroupoid.ext rfl

/-- `𝒜₁.prod 𝒜₂` is abelian if both `𝒜₁` and `𝒜₂` are abelian. -/
theorem prod_isAbelian (h₁ : 𝒜₁.IsAbelian) (h₂ : 𝒜₂.IsAbelian) : (𝒜₁.prod 𝒜₂).IsAbelian := by
  rw [(𝒜₁.prod 𝒜₂).isAbelian_iff_comp_mul_comm]
  intro p q h
  have hc := (𝒜₁.prod_comp_iff 𝒜₂).mp h
  rw [prod_mul, prod_mul, 𝒜₁.isAbelian_iff_comp_mul_comm.mp h₁ p.1 q.1 hc.1,
    𝒜₂.isAbelian_iff_comp_mul_comm.mp h₂ p.2 q.2 hc.2]

end Prod

section Sum
variable {G₁ : Type u} {G₂ : Type v} (𝒜₁ : AlmostGroupoid G₁) (𝒜₂ : AlmostGroupoid G₂)

/-- Disjoint union `G₁ ⊕ G₂` of two almost groupoids. -/
def sum : AlmostGroupoid (G₁ ⊕ G₂) where
  θ := Sum.map 𝒜₁.θ 𝒜₂.θ
  mul?
    | .inl x, .inl y => (𝒜₁.mul? x y).map .inl
    | .inr x, .inr y => (𝒜₂.mul? x y).map .inr
    | _, _ => none
  inv := Sum.map 𝒜₁.inv 𝒜₂.inv
  comp_iff_θ_eq x y := by
    cases x <;> cases y <;> simp [𝒜₁.comp_iff_θ_eq, 𝒜₂.comp_iff_θ_eq]
  mul?_assoc x y z := by
    cases x <;> cases y <;> cases z
    · simpa [Option.bind_map, Option.map_bind] using
        congrArg (Option.map Sum.inl) (𝒜₁.mul?_assoc _ _ _)
    · dsimp only; cases 𝒜₁.mul? _ _ <;> rfl
    · rfl
    · dsimp only; cases 𝒜₂.mul? _ _ <;> rfl
    · dsimp only; cases 𝒜₁.mul? _ _ <;> rfl
    · rfl
    · dsimp only; cases 𝒜₂.mul? _ _ <;> rfl
    · simpa [Option.bind_map, Option.map_bind] using
        congrArg (Option.map Sum.inr) (𝒜₂.mul?_assoc _ _ _)
  mul?_θ_self x := by cases x <;> simp
  mul?_self_θ x := by cases x <;> simp
  mul?_inv_self x := by cases x <;> simp
  mul?_self_inv x := by cases x <;> simp

@[simp, grind =] lemma sum_θ_inl (x : G₁) : (𝒜₁.sum 𝒜₂).θ (.inl x) = .inl (𝒜₁.θ x) := by rfl

@[simp, grind =] lemma sum_θ_inr (x : G₂) : (𝒜₁.sum 𝒜₂).θ (.inr x) = .inr (𝒜₂.θ x) := by rfl

@[simp, grind =] lemma sum_mul?_inl_inl (x y : G₁) :
    (𝒜₁.sum 𝒜₂).mul? (.inl x) (.inl y) = (𝒜₁.mul? x y).map .inl := by rfl

@[simp, grind =] lemma sum_mul?_inr_inr (x y : G₂) :
    (𝒜₁.sum 𝒜₂).mul? (.inr x) (.inr y) = (𝒜₂.mul? x y).map .inr := by rfl

@[simp, grind =] lemma sum_mul?_inl_inr (x : G₁) (y : G₂) :
    (𝒜₁.sum 𝒜₂).mul? (.inl x) (.inr y) = none := by rfl

@[simp, grind =] lemma sum_mul?_inr_inl (x : G₂) (y : G₁) :
    (𝒜₁.sum 𝒜₂).mul? (.inr x) (.inl y) = none := by rfl

lemma sum_comp_iff {p q : G₁ ⊕ G₂} :
    (𝒜₁.sum 𝒜₂).Comp p q ↔
      (∃ x y, p = .inl x ∧ q = .inl y ∧ 𝒜₁.Comp x y) ∨
      (∃ x y, p = .inr x ∧ q = .inr y ∧ 𝒜₂.Comp x y) := by
  cases p <;> cases q <;> simp

@[simp, grind =] lemma sum_mul_inl {x y : G₁} (h : (𝒜₁.sum 𝒜₂).Comp (.inl x) (.inl y)) :
    (𝒜₁.sum 𝒜₂).mul (.inl x) (.inl y) h = .inl (𝒜₁.mul x y (by simpa using h)) :=
  (𝒜₁.sum 𝒜₂).mul_eq_of_mul?_eq_some
    (by rw [sum_mul?_inl_inl, 𝒜₁.mul?_eq_some (by simpa using h), Option.map_some]) h

@[simp, grind =] lemma sum_mul_inr {x y : G₂} (h : (𝒜₁.sum 𝒜₂).Comp (.inr x) (.inr y)) :
    (𝒜₁.sum 𝒜₂).mul (.inr x) (.inr y) h = .inr (𝒜₂.mul x y (by simpa using h)) :=
  (𝒜₁.sum 𝒜₂).mul_eq_of_mul?_eq_some
    (by rw [sum_mul?_inr_inr, 𝒜₂.mul?_eq_some (by simpa using h), Option.map_some]) h

@[simp, grind =] lemma sum_inv_inl (x : G₁) : (𝒜₁.sum 𝒜₂).inv (.inl x) = .inl (𝒜₁.inv x) := by rfl

@[simp, grind =] lemma sum_inv_inr (x : G₂) : (𝒜₁.sum 𝒜₂).inv (.inr x) = .inr (𝒜₂.inv x) := by rfl

@[simp, grind =] lemma sum_units :
    (𝒜₁.sum 𝒜₂).units = Sum.inl '' 𝒜₁.units ∪ Sum.inr '' 𝒜₂.units := by
  ext p; cases p <;> simp

end Sum

section Sigma
variable {ι : Type v} {G : ι → Type u} (𝒜 : ∀ i, AlmostGroupoid (G i))

/-- Indexed disjoint union `Σ i, G i` of a family of almost groupoids. -/
noncomputable def sigma : AlmostGroupoid (Σ i, G i) where
  θ p := ⟨p.1, (𝒜 p.1).θ p.2⟩
  mul? p q := by
    classical exact if h : q.1 = p.1 then ((𝒜 p.1).mul? p.2 (h ▸ q.2)).map (Sigma.mk p.1) else none
  inv p := ⟨p.1, (𝒜 p.1).inv p.2⟩
  comp_iff_θ_eq p q := by
    classical
    rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
    by_cases hij : j = i
    · subst hij; simp [(𝒜 j).comp_iff_θ_eq]
    · simp [hij, Ne.symm hij]
  mul?_assoc p q r := by
    classical
    rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩; rcases r with ⟨k, z⟩
    by_cases hkj : k = j
    · subst hkj
      by_cases hki : k = i
      · subst hki
        simpa [Option.bind_map, Option.map_bind] using
          congrArg (Option.map (Sigma.mk k)) ((𝒜 k).mul?_assoc x y z)
      · simp only [↓reduceDIte, hki, Option.bind_none]
        cases (𝒜 k).mul? y z <;> simp only [Option.map_none, Option.map_some, Option.bind_none,
          Option.bind_some, hki, ↓reduceDIte]
    · simp only [hkj, ↓reduceDIte, Option.bind_none]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceDIte]
        cases (𝒜 j).mul? x y <;> simp only [Option.map_none, Option.map_some, Option.bind_none,
          Option.bind_some, hkj, ↓reduceDIte]
      · simp only [hji, ↓reduceDIte, Option.bind_none]
  mul?_θ_self p := by classical rcases p with ⟨i, x⟩; simp
  mul?_self_θ p := by classical rcases p with ⟨i, x⟩; simp
  mul?_inv_self p := by classical rcases p with ⟨i, x⟩; simp
  mul?_self_inv p := by classical rcases p with ⟨i, x⟩; simp

@[simp, grind =] lemma sigma_θ (p : Σ i, G i) : (sigma 𝒜).θ p = ⟨p.1, (𝒜 p.1).θ p.2⟩ := by rfl

@[simp, grind =] lemma sigma_mul?_same (i : ι) (x y : G i) :
    (sigma 𝒜).mul? ⟨i, x⟩ ⟨i, y⟩ = ((𝒜 i).mul? x y).map (Sigma.mk i) := by
  classical simp only [sigma, ↓reduceDIte]

lemma sigma_mul?_ne {i j : ι} (hne : j ≠ i) (x : G i) (y : G j) :
    (sigma 𝒜).mul? ⟨i, x⟩ ⟨j, y⟩ = none := by
  classical simp only [sigma, hne, ↓reduceDIte]

lemma sigma_comp_iff {p q : Σ i, G i} :
    (sigma 𝒜).Comp p q ↔ ∃ h : q.1 = p.1, (𝒜 p.1).Comp p.2 (h ▸ q.2) := by
  rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij]

@[simp, grind =] lemma sigma_mul_same {i : ι} {x y : G i} (h : (sigma 𝒜).Comp ⟨i, x⟩ ⟨i, y⟩) :
    (sigma 𝒜).mul ⟨i, x⟩ ⟨i, y⟩ h = ⟨i, (𝒜 i).mul x y (by simpa using h)⟩ :=
  (sigma 𝒜).mul_eq_of_mul?_eq_some
    (by rw [sigma_mul?_same, (𝒜 i).mul?_eq_some (by simpa using h), Option.map_some]) h

@[simp, grind =] lemma sigma_inv (p : Σ i, G i) : (sigma 𝒜).inv p = ⟨p.1, (𝒜 p.1).inv p.2⟩ := by
  rfl

@[simp, grind =] lemma sigma_units :
    (sigma 𝒜).units = {p | p.2 ∈ (𝒜 p.1).units} := by
  ext ⟨i, x⟩; simp

@[simp, grind =] lemma sigma_toPartialGroupoid :
    (sigma 𝒜).toPartialGroupoid = PartialGroupoid.sigma (fun i ↦ (𝒜 i).toPartialGroupoid) :=
  PartialGroupoid.ext rfl

end Sigma

end AlmostGroupoid
end PaperLib.CategoryTheory
