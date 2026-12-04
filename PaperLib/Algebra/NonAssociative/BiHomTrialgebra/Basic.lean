module

public import PaperLib.Algebra.NonAssociative.BiHomAlgebra.Basic

/-!
# BiHom-Associative Trialgebras, Morphisms, Constructions, and Twisting

Foundational theory of BiHom-associative trialgebras over a commutative ring `R` built on the
canonical `BiHomModule`, `BiHomModuleHom`, and `BiHomModuleEquiv` carriers from
`PaperLib.Algebra.NonAssociative.BiHomAlgebra.Basic`, following Loday's associative trialgebra
axioms twisted by two commuting linear maps `α, β : A →ₗ[R] A`.

## Main definitions

- `PaperLib.BiHomTrialgebra`, `PaperLib.BiHomTrialgebra.alpha`, `PaperLib.BiHomTrialgebra.beta`,
  `PaperLib.BiHomTrialgebra.IsMultiplicative`, `PaperLib.BiHomTrialgebra.zero`: BiHom-associative
  trialgebras `(A, ⊣, ⊢, ⊥, α, β)`, multiplicativity, and the zero trialgebra.
- `PaperLib.BiHomTrialgebraHom`, `PaperLib.BiHomTrialgebraEquiv`, `PaperLib.BiHomSubalgebra`:
  morphisms, equivalences, and BiHom-subalgebras.
- `PaperLib.BiHomTrialgebra.prod`, `PaperLib.BiHomTrialgebra.graphSubmodule`,
  `PaperLib.BiHomTrialgebra.transport`, `PaperLib.BiHomTrialgebra.transportEquiv`,
  `PaperLib.BiHomTrialgebraEquiv.conjTransport`, `PaperLib.BiHomTrialgebra.yauTwist`,
  `PaperLib.BiHomTrialgebra.untwist`: direct sums, graphs, transport along linear equivalences,
  automorphism conjugation, Yau twisting, and untwisting.

## Main results

- `PaperLib.BiHomTrialgebra.isBiHomSubalgebra_graph_iff`: graph subalgebra characterization of
  BiHom-associative trialgebra morphisms.
- `PaperLib.BiHomTrialgebra.isMultiplicative_transport`: multiplicativity is preserved under
  transport along linear equivalences.
- `PaperLib.BiHomTrialgebra.alpha_eq_beta_of_comp`: involution twist swapping (`α² = id` and
  `α ∘ β = id` imply `α = β`).

## References

- J.-L. Loday and M. Ronco, *Trialgebras and families of polytopes*, Contemp. Math. 346 (2004),
  369–398, DOI `10.1090/conm/346/06296`.
- G. Graziani, A. Makhlouf, C. Menini, and F. Panaite, *BiHom-Associative Algebras, BiHom-Lie
  Algebras and BiHom-Bialgebras*, SIGMA 11 (2015), 086, DOI `10.3842/sigma.2015.086`.
- A. Makhlouf and S. D. Silvestrov, *Hom-algebra structures*, J. Gen. Lie Theory Appl. 2 (2008),
  51–64, DOI `10.4303/jglta/s070206`.
- J.-L. Loday and B. Vallette, *Algebraic Operads*, Springer-Verlag, Berlin, 2012,
  DOI `10.1007/978-3-642-30362-3`.
-/

public section

universe u v w

namespace PaperLib

/-! ### 1. BiHom-Associative Trialgebras, Multiplicativity, and Morphisms -/

/-- A *BiHom-associative trialgebra* over a commutative ring `R` is a BiHom-module `(A, α, β)`
equipped with three `R`-bilinear operations `dashv` (`⊣`), `vdash` (`⊢`), and `bot` (`⊥`) such that
the eleven Loday-type BiHom-associative trialgebra identities hold. -/
@[ext]
structure BiHomTrialgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A]
    extends BiHomModule R A where
  /-- The left product `⊣ : A →ₗ[R] A →ₗ[R] A`. -/
  dashv : A →ₗ[R] A →ₗ[R] A
  /-- The right product `⊢ : A →ₗ[R] A →ₗ[R] A`. -/
  vdash : A →ₗ[R] A →ₗ[R] A
  /-- The middle product `⊥ : A →ₗ[R] A →ₗ[R] A`. -/
  bot : A →ₗ[R] A →ₗ[R] A
  /-- Axiom `(x ⊣ y) ⊣ β(z) = α(x) ⊣ (y ⊣ z)`. -/
  dashv_dashv' : ∀ x y z : A,
    dashv (dashv x y) (rightTwist z) = dashv (leftTwist x) (dashv y z)
  /-- Axiom `(x ⊣ y) ⊣ β(z) = α(x) ⊣ (y ⊢ z)`. -/
  dashv_vdash' : ∀ x y z : A,
    dashv (dashv x y) (rightTwist z) = dashv (leftTwist x) (vdash y z)
  /-- Axiom `(x ⊣ y) ⊣ β(z) = α(x) ⊣ (y ⊥ z)`. -/
  dashv_bot' : ∀ x y z : A,
    dashv (dashv x y) (rightTwist z) = dashv (leftTwist x) (bot y z)
  /-- Loday axiom `(x ⊢ y) ⊣ β(z) = α(x) ⊢ (y ⊣ z)`. -/
  vdash_dashv' : ∀ x y z : A,
    dashv (vdash x y) (rightTwist z) = vdash (leftTwist x) (dashv y z)
  /-- Axiom `(x ⊣ y) ⊢ β(z) = α(x) ⊢ (y ⊢ z)`. -/
  dashv_vdash_vdash' : ∀ x y z : A,
    vdash (dashv x y) (rightTwist z) = vdash (leftTwist x) (vdash y z)
  /-- Axiom `(x ⊥ y) ⊢ β(z) = α(x) ⊢ (y ⊢ z)`. -/
  bot_vdash' : ∀ x y z : A,
    vdash (bot x y) (rightTwist z) = vdash (leftTwist x) (vdash y z)
  /-- Axiom `(x ⊢ y) ⊢ β(z) = α(x) ⊢ (y ⊢ z)`. -/
  vdash_vdash' : ∀ x y z : A,
    vdash (vdash x y) (rightTwist z) = vdash (leftTwist x) (vdash y z)
  /-- Axiom `(x ⊥ y) ⊣ β(z) = α(x) ⊥ (y ⊣ z)`. -/
  bot_dashv' : ∀ x y z : A,
    dashv (bot x y) (rightTwist z) = bot (leftTwist x) (dashv y z)
  /-- Axiom `(x ⊣ y) ⊥ β(z) = α(x) ⊥ (y ⊢ z)`. -/
  dashv_bot_vdash' : ∀ x y z : A,
    bot (dashv x y) (rightTwist z) = bot (leftTwist x) (vdash y z)
  /-- Axiom `(x ⊢ y) ⊥ β(z) = α(x) ⊢ (y ⊥ z)`. -/
  vdash_bot' : ∀ x y z : A,
    bot (vdash x y) (rightTwist z) = vdash (leftTwist x) (bot y z)
  /-- Axiom `(x ⊥ y) ⊥ β(z) = α(x) ⊥ (y ⊥ z)`. -/
  bot_bot' : ∀ x y z : A,
    bot (bot x y) (rightTwist z) = bot (leftTwist x) (bot y z)

namespace BiHomTrialgebra

section BasicAPI

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- The first twisting endomorphism `α` of a BiHom-associative trialgebra (`T.leftTwist`). -/
def alpha (T : BiHomTrialgebra R A) : A →ₗ[R] A := T.leftTwist

/-- The second twisting endomorphism `β` of a BiHom-associative trialgebra (`T.rightTwist`). -/
def beta (T : BiHomTrialgebra R A) : A →ₗ[R] A := T.rightTwist

/-- Definitional unfolding of `BiHomTrialgebra.alpha`. -/
theorem alpha_def (T : BiHomTrialgebra R A) : T.alpha = T.leftTwist := by rfl

/-- Definitional unfolding of `BiHomTrialgebra.beta`. -/
theorem beta_def (T : BiHomTrialgebra R A) : T.beta = T.rightTwist := by rfl

/-- Commutation of `alpha` and `beta` in a BiHom-associative trialgebra. -/
theorem comm_alpha_beta (T : BiHomTrialgebra R A) (x : A) :
    T.alpha (T.beta x) = T.beta (T.alpha x) :=
  T.comm_twist x

/-- Composition form of `α ∘ β = β ∘ α`. -/
theorem alpha_comp_beta (T : BiHomTrialgebra R A) :
    T.alpha.comp T.beta = T.beta.comp T.alpha :=
  LinearMap.ext fun x ↦ T.comm_alpha_beta x

/-- Axiom `(x ⊣ y) ⊣ β(z) = α(x) ⊣ (y ⊣ z)`. -/
theorem dashv_dashv (T : BiHomTrialgebra R A) (x y z : A) :
    T.dashv (T.dashv x y) (T.beta z) = T.dashv (T.alpha x) (T.dashv y z) :=
  T.dashv_dashv' x y z

/-- Axiom `(x ⊣ y) ⊣ β(z) = α(x) ⊣ (y ⊢ z)`. -/
theorem dashv_vdash (T : BiHomTrialgebra R A) (x y z : A) :
    T.dashv (T.dashv x y) (T.beta z) = T.dashv (T.alpha x) (T.vdash y z) :=
  T.dashv_vdash' x y z

/-- Axiom `(x ⊣ y) ⊣ β(z) = α(x) ⊣ (y ⊥ z)`. -/
theorem dashv_bot (T : BiHomTrialgebra R A) (x y z : A) :
    T.dashv (T.dashv x y) (T.beta z) = T.dashv (T.alpha x) (T.bot y z) :=
  T.dashv_bot' x y z

/-- Loday axiom `(x ⊢ y) ⊣ β(z) = α(x) ⊢ (y ⊣ z)`. -/
theorem vdash_dashv (T : BiHomTrialgebra R A) (x y z : A) :
    T.dashv (T.vdash x y) (T.beta z) = T.vdash (T.alpha x) (T.dashv y z) :=
  T.vdash_dashv' x y z

/-- Axiom `(x ⊣ y) ⊢ β(z) = α(x) ⊢ (y ⊢ z)`. -/
theorem dashv_vdash_vdash (T : BiHomTrialgebra R A) (x y z : A) :
    T.vdash (T.dashv x y) (T.beta z) = T.vdash (T.alpha x) (T.vdash y z) :=
  T.dashv_vdash_vdash' x y z

/-- Axiom `(x ⊥ y) ⊢ β(z) = α(x) ⊢ (y ⊢ z)`. -/
theorem bot_vdash (T : BiHomTrialgebra R A) (x y z : A) :
    T.vdash (T.bot x y) (T.beta z) = T.vdash (T.alpha x) (T.vdash y z) :=
  T.bot_vdash' x y z

/-- Axiom `(x ⊢ y) ⊢ β(z) = α(x) ⊢ (y ⊢ z)`. -/
theorem vdash_vdash (T : BiHomTrialgebra R A) (x y z : A) :
    T.vdash (T.vdash x y) (T.beta z) = T.vdash (T.alpha x) (T.vdash y z) :=
  T.vdash_vdash' x y z

/-- Axiom `(x ⊥ y) ⊣ β(z) = α(x) ⊥ (y ⊣ z)`. -/
theorem bot_dashv (T : BiHomTrialgebra R A) (x y z : A) :
    T.dashv (T.bot x y) (T.beta z) = T.bot (T.alpha x) (T.dashv y z) :=
  T.bot_dashv' x y z

/-- Axiom `(x ⊣ y) ⊥ β(z) = α(x) ⊥ (y ⊢ z)`. -/
theorem dashv_bot_vdash (T : BiHomTrialgebra R A) (x y z : A) :
    T.bot (T.dashv x y) (T.beta z) = T.bot (T.alpha x) (T.vdash y z) :=
  T.dashv_bot_vdash' x y z

/-- Axiom `(x ⊢ y) ⊥ β(z) = α(x) ⊢ (y ⊥ z)`. -/
theorem vdash_bot (T : BiHomTrialgebra R A) (x y z : A) :
    T.bot (T.vdash x y) (T.beta z) = T.vdash (T.alpha x) (T.bot y z) :=
  T.vdash_bot' x y z

/-- Axiom `(x ⊥ y) ⊥ β(z) = α(x) ⊥ (y ⊥ z)`. -/
theorem bot_bot (T : BiHomTrialgebra R A) (x y z : A) :
    T.bot (T.bot x y) (T.beta z) = T.bot (T.alpha x) (T.bot y z) :=
  T.bot_bot' x y z


/-- A BiHom-associative trialgebra `T` is *multiplicative* if both `α` and `β` are endomorphisms
with respect to `⊣`, `⊢`, and `⊥`. -/
class IsMultiplicative (T : BiHomTrialgebra R A) : Prop where
  /-- `α(x ⊣ y) = α(x) ⊣ α(y)`. -/
  map_dashv_alpha : ∀ x y : A, T.alpha (T.dashv x y) = T.dashv (T.alpha x) (T.alpha y)
  /-- `β(x ⊣ y) = β(x) ⊣ β(y)`. -/
  map_dashv_beta : ∀ x y : A, T.beta (T.dashv x y) = T.dashv (T.beta x) (T.beta y)
  /-- `α(x ⊢ y) = α(x) ⊢ α(y)`. -/
  map_vdash_alpha : ∀ x y : A, T.alpha (T.vdash x y) = T.vdash (T.alpha x) (T.alpha y)
  /-- `β(x ⊢ y) = β(x) ⊢ β(y)`. -/
  map_vdash_beta : ∀ x y : A, T.beta (T.vdash x y) = T.vdash (T.beta x) (T.beta y)
  /-- `α(x ⊥ y) = α(x) ⊥ α(y)`. -/
  map_bot_alpha : ∀ x y : A, T.alpha (T.bot x y) = T.bot (T.alpha x) (T.alpha y)
  /-- `β(x ⊥ y) = β(x) ⊥ β(y)`. -/
  map_bot_beta : ∀ x y : A, T.beta (T.bot x y) = T.bot (T.beta x) (T.beta y)

/-- Characterization of `BiHomTrialgebra.IsMultiplicative`. -/
@[grind =]
theorem isMultiplicative_iff (T : BiHomTrialgebra R A) :
    T.IsMultiplicative ↔
      (∀ x y : A, T.alpha (T.dashv x y) = T.dashv (T.alpha x) (T.alpha y)) ∧
      (∀ x y : A, T.beta (T.dashv x y) = T.dashv (T.beta x) (T.beta y)) ∧
      (∀ x y : A, T.alpha (T.vdash x y) = T.vdash (T.alpha x) (T.alpha y)) ∧
      (∀ x y : A, T.beta (T.vdash x y) = T.vdash (T.beta x) (T.beta y)) ∧
      (∀ x y : A, T.alpha (T.bot x y) = T.bot (T.alpha x) (T.alpha y)) ∧
      (∀ x y : A, T.beta (T.bot x y) = T.bot (T.beta x) (T.beta y)) :=
  ⟨fun h ↦ ⟨h.map_dashv_alpha, h.map_dashv_beta, h.map_vdash_alpha, h.map_vdash_beta,
    h.map_bot_alpha, h.map_bot_beta⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

variable (R A) in
/-- The zero BiHom-associative trialgebra on `A` with identity twists and zero products. -/
def zero : BiHomTrialgebra R A where
  toBiHomModule := BiHomModule.id R A
  dashv := 0
  vdash := 0
  bot := 0
  dashv_dashv' _ _ _ := rfl
  dashv_vdash' _ _ _ := rfl
  dashv_bot' _ _ _ := rfl
  vdash_dashv' _ _ _ := rfl
  dashv_vdash_vdash' _ _ _ := rfl
  bot_vdash' _ _ _ := rfl
  vdash_vdash' _ _ _ := rfl
  bot_dashv' _ _ _ := rfl
  dashv_bot_vdash' _ _ _ := rfl
  vdash_bot' _ _ _ := rfl
  bot_bot' _ _ _ := rfl

instance instZero : Zero (BiHomTrialgebra R A) := ⟨BiHomTrialgebra.zero R A⟩

instance instInhabited : Inhabited (BiHomTrialgebra R A) := ⟨0⟩

@[simp, grind =]
theorem zero_alpha : (0 : BiHomTrialgebra R A).alpha = LinearMap.id := by rfl

@[simp, grind =]
theorem zero_beta : (0 : BiHomTrialgebra R A).beta = LinearMap.id := by rfl

@[simp, grind =]
theorem zero_dashv_apply (x y : A) : (0 : BiHomTrialgebra R A).dashv x y = 0 := by rfl

@[simp, grind =]
theorem zero_vdash_apply (x y : A) : (0 : BiHomTrialgebra R A).vdash x y = 0 := by rfl

@[simp, grind =]
theorem zero_bot_apply (x y : A) : (0 : BiHomTrialgebra R A).bot x y = 0 := by rfl

instance instIsMultiplicativeZero : (0 : BiHomTrialgebra R A).IsMultiplicative where
  map_dashv_alpha _ _ := rfl
  map_dashv_beta _ _ := rfl
  map_vdash_alpha _ _ := rfl
  map_vdash_beta _ _ := rfl
  map_bot_alpha _ _ := rfl
  map_bot_beta _ _ := rfl

end BasicAPI

end BiHomTrialgebra

/-! ### 2. Morphisms, Equivalences, and Subalgebras -/

/-- A morphism of BiHom-associative trialgebras `f : T₁ → T₂` is an `R`-linear map commuting
with `α` and `β` and preserving `⊣`, `⊢`, and `⊥`. -/
@[ext]
structure BiHomTrialgebraHom {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A]
    {B : Type w} [AddCommGroup B] [Module R B]
    (T₁ : BiHomTrialgebra R A) (T₂ : BiHomTrialgebra R B) extends
    BiHomModuleHom T₁.toBiHomModule T₂.toBiHomModule where
  /-- Preservation of `⊣`. -/
  map_dashv' : ∀ x y : A, toLinearMap (T₁.dashv x y) = T₂.dashv (toLinearMap x) (toLinearMap y)
  /-- Preservation of `⊢`. -/
  map_vdash' : ∀ x y : A, toLinearMap (T₁.vdash x y) = T₂.vdash (toLinearMap x) (toLinearMap y)
  /-- Preservation of `⊥`. -/
  map_bot' : ∀ x y : A, toLinearMap (T₁.bot x y) = T₂.bot (toLinearMap x) (toLinearMap y)

namespace BiHomTrialgebraHom

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B]
variable {C : Type*} [AddCommGroup C] [Module R C]
variable {T₁ : BiHomTrialgebra R A} {T₂ : BiHomTrialgebra R B} {T₃ : BiHomTrialgebra R C}

instance : FunLike (BiHomTrialgebraHom T₁ T₂) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact BiHomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)

instance : LinearMapClass (BiHomTrialgebraHom T₁ T₂) R A B where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp, grind =]
theorem coe_toBiHomModuleHom (f : BiHomTrialgebraHom T₁ T₂) (x : A) :
    f.toBiHomModuleHom x = f x := by rfl

@[simp, grind =]
theorem map_alpha (f : BiHomTrialgebraHom T₁ T₂) (x : A) :
    f (T₁.alpha x) = T₂.alpha (f x) :=
  f.map_leftTwist' x

@[simp, grind =]
theorem map_beta (f : BiHomTrialgebraHom T₁ T₂) (x : A) :
    f (T₁.beta x) = T₂.beta (f x) :=
  f.map_rightTwist' x

@[simp, grind =]
theorem map_dashv (f : BiHomTrialgebraHom T₁ T₂) (x y : A) :
    f (T₁.dashv x y) = T₂.dashv (f x) (f y) :=
  f.map_dashv' x y

@[simp, grind =]
theorem map_vdash (f : BiHomTrialgebraHom T₁ T₂) (x y : A) :
    f (T₁.vdash x y) = T₂.vdash (f x) (f y) :=
  f.map_vdash' x y

@[simp, grind =]
theorem map_bot (f : BiHomTrialgebraHom T₁ T₂) (x y : A) :
    f (T₁.bot x y) = T₂.bot (f x) (f y) :=
  f.map_bot' x y

/-- Identity morphism of a BiHom-associative trialgebra. -/
def id (T : BiHomTrialgebra R A) : BiHomTrialgebraHom T T where
  toBiHomModuleHom := BiHomModuleHom.id T.toBiHomModule
  map_dashv' _ _ := rfl
  map_vdash' _ _ := rfl
  map_bot' _ _ := rfl

@[simp, grind =]
theorem id_apply (T : BiHomTrialgebra R A) (x : A) : BiHomTrialgebraHom.id T x = x := by rfl

/-- Composition of BiHom-associative trialgebra morphisms. -/
def comp (g : BiHomTrialgebraHom T₂ T₃) (f : BiHomTrialgebraHom T₁ T₂) :
    BiHomTrialgebraHom T₁ T₃ where
  toBiHomModuleHom := g.toBiHomModuleHom.comp f.toBiHomModuleHom
  map_dashv' x y := by
    change g (f (T₁.dashv x y)) = T₃.dashv (g (f x)) (g (f y))
    simp
  map_vdash' x y := by
    change g (f (T₁.vdash x y)) = T₃.vdash (g (f x)) (g (f y))
    simp
  map_bot' x y := by
    change g (f (T₁.bot x y)) = T₃.bot (g (f x)) (g (f y))
    simp

@[simp, grind =]
theorem comp_apply (g : BiHomTrialgebraHom T₂ T₃) (f : BiHomTrialgebraHom T₁ T₂) (x : A) :
    (g.comp f) x = g (f x) := by rfl

end BiHomTrialgebraHom

/-- An equivalence (isomorphism) of BiHom-associative trialgebras. -/
@[ext]
structure BiHomTrialgebraEquiv {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A]
    {B : Type w} [AddCommGroup B] [Module R B]
    (T₁ : BiHomTrialgebra R A) (T₂ : BiHomTrialgebra R B) extends
    BiHomModuleEquiv T₁.toBiHomModule T₂.toBiHomModule where
  /-- Preservation of `⊣`. -/
  map_dashv' : ∀ x y : A,
    toLinearEquiv (T₁.dashv x y) = T₂.dashv (toLinearEquiv x) (toLinearEquiv y)
  /-- Preservation of `⊢`. -/
  map_vdash' : ∀ x y : A,
    toLinearEquiv (T₁.vdash x y) = T₂.vdash (toLinearEquiv x) (toLinearEquiv y)
  /-- Preservation of `⊥`. -/
  map_bot' : ∀ x y : A,
    toLinearEquiv (T₁.bot x y) = T₂.bot (toLinearEquiv x) (toLinearEquiv y)

namespace BiHomTrialgebraEquiv

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B]
variable {C : Type*} [AddCommGroup C] [Module R C]
variable {T₁ : BiHomTrialgebra R A} {T₂ : BiHomTrialgebra R B} {T₃ : BiHomTrialgebra R C}

instance : EquivLike (BiHomTrialgebraEquiv T₁ T₂) A B where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂
    congr
    exact BiHomModuleEquiv.ext (LinearEquiv.ext fun x ↦ congrFun h x)

instance : LinearEquivClass (BiHomTrialgebraEquiv T₁ T₂) R A B where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

/-- Inverse of a BiHom-associative trialgebra isomorphism. -/
def symm (e : BiHomTrialgebraEquiv T₁ T₂) : BiHomTrialgebraEquiv T₂ T₁ where
  toBiHomModuleEquiv := e.toBiHomModuleEquiv.symm
  map_dashv' x y := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (T₂.dashv x y)) =
      e.toLinearEquiv (T₁.dashv (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [e.map_dashv', e.toLinearEquiv.apply_symm_apply, e.toLinearEquiv.apply_symm_apply,
      e.toLinearEquiv.apply_symm_apply])
  map_vdash' x y := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (T₂.vdash x y)) =
      e.toLinearEquiv (T₁.vdash (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [e.map_vdash', e.toLinearEquiv.apply_symm_apply, e.toLinearEquiv.apply_symm_apply,
      e.toLinearEquiv.apply_symm_apply])
  map_bot' x y := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (T₂.bot x y)) =
      e.toLinearEquiv (T₁.bot (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [e.map_bot', e.toLinearEquiv.apply_symm_apply, e.toLinearEquiv.apply_symm_apply,
      e.toLinearEquiv.apply_symm_apply])

@[simp, grind =]
theorem coe_toBiHomModuleEquiv (e : BiHomTrialgebraEquiv T₁ T₂) (x : A) :
    e.toBiHomModuleEquiv x = e x := by rfl

@[simp, grind =]
theorem coe_toLinearEquiv (e : BiHomTrialgebraEquiv T₁ T₂) (x : A) :
    e.toLinearEquiv x = e x := by rfl

theorem coe_toLinearEquiv_symm (e : BiHomTrialgebraEquiv T₁ T₂) (y : B) :
    e.toLinearEquiv.symm y = e.symm y := by rfl

@[simp, grind =]
theorem symm_apply_apply (e : BiHomTrialgebraEquiv T₁ T₂) (x : A) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp, grind =]
theorem apply_symm_apply (e : BiHomTrialgebraEquiv T₁ T₂) (y : B) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

@[simp, grind =]
theorem map_alpha (e : BiHomTrialgebraEquiv T₁ T₂) (x : A) :
    e (T₁.alpha x) = T₂.alpha (e x) :=
  e.map_leftTwist' x

@[simp, grind =]
theorem map_beta (e : BiHomTrialgebraEquiv T₁ T₂) (x : A) :
    e (T₁.beta x) = T₂.beta (e x) :=
  e.map_rightTwist' x

@[simp, grind =]
theorem map_dashv (e : BiHomTrialgebraEquiv T₁ T₂) (x y : A) :
    e (T₁.dashv x y) = T₂.dashv (e x) (e y) :=
  e.map_dashv' x y

@[simp, grind =]
theorem map_vdash (e : BiHomTrialgebraEquiv T₁ T₂) (x y : A) :
    e (T₁.vdash x y) = T₂.vdash (e x) (e y) :=
  e.map_vdash' x y

@[simp, grind =]
theorem map_bot (e : BiHomTrialgebraEquiv T₁ T₂) (x y : A) :
    e (T₁.bot x y) = T₂.bot (e x) (e y) :=
  e.map_bot' x y

/-- Reflexive isomorphism of a BiHom-associative trialgebra. -/
def refl (T : BiHomTrialgebra R A) : BiHomTrialgebraEquiv T T where
  toLinearEquiv := LinearEquiv.refl R A
  map_leftTwist' _ := rfl
  map_rightTwist' _ := rfl
  map_dashv' _ _ := rfl
  map_vdash' _ _ := rfl
  map_bot' _ _ := rfl

@[simp, grind =]
theorem refl_apply (T : BiHomTrialgebra R A) (x : A) : refl T x = x := by rfl

/-- Composition of BiHom-associative trialgebra isomorphisms. -/
def trans (e₁ : BiHomTrialgebraEquiv T₁ T₂) (e₂ : BiHomTrialgebraEquiv T₂ T₃) :
    BiHomTrialgebraEquiv T₁ T₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_leftTwist' x := by
    change e₂ (e₁ (T₁.alpha x)) = T₃.alpha (e₂ (e₁ x))
    simp
  map_rightTwist' x := by
    change e₂ (e₁ (T₁.beta x)) = T₃.beta (e₂ (e₁ x))
    simp
  map_dashv' x y := by simp
  map_vdash' x y := by simp
  map_bot' x y := by simp

@[simp, grind =]
theorem trans_apply (e₁ : BiHomTrialgebraEquiv T₁ T₂) (e₂ : BiHomTrialgebraEquiv T₂ T₃) (x : A) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- Underlying morphism of a BiHom-associative trialgebra isomorphism. -/
def toBiHomTrialgebraHom (e : BiHomTrialgebraEquiv T₁ T₂) : BiHomTrialgebraHom T₁ T₂ where
  toBiHomModuleHom := e.toBiHomModuleEquiv.toBiHomModuleHom
  map_dashv' := e.map_dashv'
  map_vdash' := e.map_vdash'
  map_bot' := e.map_bot'

@[simp, grind =]
theorem toBiHomTrialgebraHom_apply (e : BiHomTrialgebraEquiv T₁ T₂) (x : A) :
    e.toBiHomTrialgebraHom x = e x := by rfl

end BiHomTrialgebraEquiv

/-- A *BiHom-subalgebra* of a BiHom-associative trialgebra `T` is an `R`-submodule closed under
`α`, `β`, `⊣`, `⊢`, and `⊥`. -/
@[ext]
structure BiHomSubalgebra {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
    (T : BiHomTrialgebra R A) where
  /-- The underlying `R`-submodule. -/
  toSubmodule : Submodule R A
  /-- Closure under `α`. -/
  alpha_mem' : ∀ {x : A}, x ∈ toSubmodule → T.alpha x ∈ toSubmodule
  /-- Closure under `β`. -/
  beta_mem' : ∀ {x : A}, x ∈ toSubmodule → T.beta x ∈ toSubmodule
  /-- Closure under `⊣`. -/
  dashv_mem' : ∀ {x y : A}, x ∈ toSubmodule → y ∈ toSubmodule → T.dashv x y ∈ toSubmodule
  /-- Closure under `⊢`. -/
  vdash_mem' : ∀ {x y : A}, x ∈ toSubmodule → y ∈ toSubmodule → T.vdash x y ∈ toSubmodule
  /-- Closure under `⊥`. -/
  bot_mem' : ∀ {x y : A}, x ∈ toSubmodule → y ∈ toSubmodule → T.bot x y ∈ toSubmodule

namespace BiHomSubalgebra

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
variable {T : BiHomTrialgebra R A}

instance : SetLike (BiHomSubalgebra T) A where
  coe S := S.toSubmodule
  coe_injective S₁ S₂ h := by
    cases S₁; cases S₂
    congr
    exact SetLike.coe_injective h

@[simp, grind =]
theorem mem_toSubmodule {S : BiHomSubalgebra T} {x : A} : x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl

theorem alpha_mem (S : BiHomSubalgebra T) {x : A} (hx : x ∈ S) : T.alpha x ∈ S :=
  S.alpha_mem' hx

theorem beta_mem (S : BiHomSubalgebra T) {x : A} (hx : x ∈ S) : T.beta x ∈ S :=
  S.beta_mem' hx

theorem dashv_mem (S : BiHomSubalgebra T) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    T.dashv x y ∈ S :=
  S.dashv_mem' hx hy

theorem vdash_mem (S : BiHomSubalgebra T) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    T.vdash x y ∈ S :=
  S.vdash_mem' hx hy

theorem bot_mem (S : BiHomSubalgebra T) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    T.bot x y ∈ S :=
  S.bot_mem' hx hy

end BiHomSubalgebra

/-! ### 3. Direct Sums, Graph Criterion, Transport, and Twisting -/

namespace BiHomTrialgebra

section ProdAndGraph

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B]

/-- Componentwise product of two `R`-bilinear maps on `A × B`. -/
def prodBilin (op₁ : A →ₗ[R] A →ₗ[R] A) (op₂ : B →ₗ[R] B →ₗ[R] B) :
    (A × B) →ₗ[R] (A × B) →ₗ[R] (A × B) :=
  LinearMap.mk₂ R (fun x y ↦ (op₁ x.1 y.1, op₂ x.2 y.2))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp))

@[simp, grind =]
theorem prodBilin_apply (op₁ : A →ₗ[R] A →ₗ[R] A) (op₂ : B →ₗ[R] B →ₗ[R] B) (x y : A × B) :
    prodBilin op₁ op₂ x y = (op₁ x.1 y.1, op₂ x.2 y.2) := by rfl

/-- Direct sum (product) of two BiHom-associative trialgebras `T₁ × T₂`. -/
def prod (T₁ : BiHomTrialgebra R A) (T₂ : BiHomTrialgebra R B) :
    BiHomTrialgebra R (A × B) where
  toBiHomModule := T₁.toBiHomModule.prod T₂.toBiHomModule
  dashv := prodBilin T₁.dashv T₂.dashv
  vdash := prodBilin T₁.vdash T₂.vdash
  bot := prodBilin T₁.bot T₂.bot
  dashv_dashv' x y z := Prod.ext (T₁.dashv_dashv x.1 y.1 z.1) (T₂.dashv_dashv x.2 y.2 z.2)
  dashv_vdash' x y z := Prod.ext (T₁.dashv_vdash x.1 y.1 z.1) (T₂.dashv_vdash x.2 y.2 z.2)
  dashv_bot' x y z := Prod.ext (T₁.dashv_bot x.1 y.1 z.1) (T₂.dashv_bot x.2 y.2 z.2)
  vdash_dashv' x y z := Prod.ext (T₁.vdash_dashv x.1 y.1 z.1) (T₂.vdash_dashv x.2 y.2 z.2)
  dashv_vdash_vdash' x y z :=
    Prod.ext (T₁.dashv_vdash_vdash x.1 y.1 z.1) (T₂.dashv_vdash_vdash x.2 y.2 z.2)
  bot_vdash' x y z := Prod.ext (T₁.bot_vdash x.1 y.1 z.1) (T₂.bot_vdash x.2 y.2 z.2)
  vdash_vdash' x y z := Prod.ext (T₁.vdash_vdash x.1 y.1 z.1) (T₂.vdash_vdash x.2 y.2 z.2)
  bot_dashv' x y z := Prod.ext (T₁.bot_dashv x.1 y.1 z.1) (T₂.bot_dashv x.2 y.2 z.2)
  dashv_bot_vdash' x y z :=
    Prod.ext (T₁.dashv_bot_vdash x.1 y.1 z.1) (T₂.dashv_bot_vdash x.2 y.2 z.2)
  vdash_bot' x y z := Prod.ext (T₁.vdash_bot x.1 y.1 z.1) (T₂.vdash_bot x.2 y.2 z.2)
  bot_bot' x y z := Prod.ext (T₁.bot_bot x.1 y.1 z.1) (T₂.bot_bot x.2 y.2 z.2)

@[simp, grind =]
theorem prod_alpha_apply (T₁ : BiHomTrialgebra R A) (T₂ : BiHomTrialgebra R B) (x : A × B) :
    (T₁.prod T₂).alpha x = (T₁.alpha x.1, T₂.alpha x.2) := by rfl

@[simp, grind =]
theorem prod_beta_apply (T₁ : BiHomTrialgebra R A) (T₂ : BiHomTrialgebra R B) (x : A × B) :
    (T₁.prod T₂).beta x = (T₁.beta x.1, T₂.beta x.2) := by rfl

@[simp, grind =]
theorem prod_dashv_apply (T₁ : BiHomTrialgebra R A) (T₂ : BiHomTrialgebra R B) (x y : A × B) :
    (T₁.prod T₂).dashv x y = (T₁.dashv x.1 y.1, T₂.dashv x.2 y.2) := by rfl

@[simp, grind =]
theorem prod_vdash_apply (T₁ : BiHomTrialgebra R A) (T₂ : BiHomTrialgebra R B) (x y : A × B) :
    (T₁.prod T₂).vdash x y = (T₁.vdash x.1 y.1, T₂.vdash x.2 y.2) := by rfl

@[simp, grind =]
theorem prod_bot_apply (T₁ : BiHomTrialgebra R A) (T₂ : BiHomTrialgebra R B) (x y : A × B) :
    (T₁.prod T₂).bot x y = (T₁.bot x.1 y.1, T₂.bot x.2 y.2) := by rfl

/-- The graph `{(x, f x) | x ∈ A}` of an `R`-linear map `f : A →ₗ[R] B`, as an `R`-submodule
of `A × B`. -/
def graphSubmodule (f : A →ₗ[R] B) : Submodule R (A × B) where
  carrier := {p | p.2 = f p.1}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change a.2 = f a.1 at ha
    change b.2 = f b.1 at hb
    change a.2 + b.2 = f (a.1 + b.1)
    rw [map_add, ha, hb]
  smul_mem' r p hp := by
    change p.2 = f p.1 at hp
    change r • p.2 = f (r • p.1)
    rw [map_smul, hp]

@[simp, grind =]
theorem mem_graphSubmodule_iff (f : A →ₗ[R] B) (p : A × B) :
    p ∈ graphSubmodule f ↔ p.2 = f p.1 :=
  Iff.rfl

/-- An `R`-linear map `f : A →ₗ[R] B` extends to a BiHom-associative trialgebra morphism
`T₁ → T₂` if and only if its graph `f.graph` is a BiHom-subalgebra of `T₁.prod T₂`. -/
theorem isBiHomSubalgebra_graph_iff (T₁ : BiHomTrialgebra R A) (T₂ : BiHomTrialgebra R B)
    (f : A →ₗ[R] B) :
    (∃ φ : BiHomTrialgebraHom T₁ T₂, φ.toLinearMap = f) ↔
      ∃ S : BiHomSubalgebra (T₁.prod T₂), S.toSubmodule = graphSubmodule f := by
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨⟨graphSubmodule φ.toLinearMap, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    · intro x hx; rw [mem_graphSubmodule_iff] at hx ⊢
      change T₂.alpha x.2 = φ.toLinearMap (T₁.alpha x.1)
      rw [hx]; exact (φ.map_alpha x.1).symm
    · intro x hx; rw [mem_graphSubmodule_iff] at hx ⊢
      change T₂.beta x.2 = φ.toLinearMap (T₁.beta x.1)
      rw [hx]; exact (φ.map_beta x.1).symm
    · intro x y hx hy; rw [mem_graphSubmodule_iff] at hx hy ⊢
      change T₂.dashv x.2 y.2 = φ.toLinearMap (T₁.dashv x.1 y.1)
      rw [hx, hy]; exact (φ.map_dashv x.1 y.1).symm
    · intro x y hx hy; rw [mem_graphSubmodule_iff] at hx hy ⊢
      change T₂.vdash x.2 y.2 = φ.toLinearMap (T₁.vdash x.1 y.1)
      rw [hx, hy]; exact (φ.map_vdash x.1 y.1).symm
    · intro x y hx hy; rw [mem_graphSubmodule_iff] at hx hy ⊢
      change T₂.bot x.2 y.2 = φ.toLinearMap (T₁.bot x.1 y.1)
      rw [hx, hy]; exact (φ.map_bot x.1 y.1).symm
  · rintro ⟨S, hS⟩
    have mem_iff (p : A × B) : p ∈ S ↔ p.2 = f p.1 := by
      rw [← BiHomSubalgebra.mem_toSubmodule, hS, mem_graphSubmodule_iff]
    refine ⟨
      { toLinearMap := f
        map_leftTwist' := fun x ↦
          ((mem_iff _).mp (S.alpha_mem ((mem_iff (x, f x)).mpr rfl))).symm
        map_rightTwist' := fun x ↦
          ((mem_iff _).mp (S.beta_mem ((mem_iff (x, f x)).mpr rfl))).symm
        map_dashv' := fun x y ↦ by
          simpa using ((mem_iff _).mp
            (S.dashv_mem ((mem_iff (x, f x)).mpr rfl) ((mem_iff (y, f y)).mpr rfl))).symm
        map_vdash' := fun x y ↦ by
          simpa using ((mem_iff _).mp
            (S.vdash_mem ((mem_iff (x, f x)).mpr rfl) ((mem_iff (y, f y)).mpr rfl))).symm
        map_bot' := fun x y ↦ by
          simpa using ((mem_iff _).mp
            (S.bot_mem ((mem_iff (x, f x)).mpr rfl) ((mem_iff (y, f y)).mpr rfl))).symm }, rfl⟩

end ProdAndGraph

section Transport

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B]

/-- Conjugate an `R`-bilinear operation `op` along a linear equivalence `e : A ≃ₗ[R] B`. -/
def transportBilin (op : A →ₗ[R] A →ₗ[R] A) (e : A ≃ₗ[R] B) :
    B →ₗ[R] B →ₗ[R] B :=
  LinearMap.mk₂ R (fun x y ↦ e (op (e.symm x) (e.symm y)))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp, grind =]
theorem transportBilin_apply (op : A →ₗ[R] A →ₗ[R] A) (e : A ≃ₗ[R] B) (x y : B) :
    transportBilin op e x y = e (op (e.symm x) (e.symm y)) := by rfl

/-- Transport of a BiHom-associative trialgebra `T` on `A` along an `R`-linear equivalence
`e : A ≃ₗ[R] B`, with `α' = e ∘ α ∘ e⁻¹`, `β' = e ∘ β ∘ e⁻¹`, and conjugated products. -/
def transport (T : BiHomTrialgebra R A) (e : A ≃ₗ[R] B) : BiHomTrialgebra R B where
  leftTwist := e.conj T.leftTwist
  rightTwist := e.conj T.rightTwist
  dashv := transportBilin T.dashv e
  vdash := transportBilin T.vdash e
  bot := transportBilin T.bot e
  comm_twist' x := by
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact congrArg e (T.comm_twist (e.symm x))
  dashv_dashv' x y z := by
    simpa [LinearEquiv.conj_apply_apply, alpha_def, beta_def] using
      congrArg e (T.dashv_dashv (e.symm x) (e.symm y) (e.symm z))
  dashv_vdash' x y z := by
    simpa [LinearEquiv.conj_apply_apply, alpha_def, beta_def] using
      congrArg e (T.dashv_vdash (e.symm x) (e.symm y) (e.symm z))
  dashv_bot' x y z := by
    simpa [LinearEquiv.conj_apply_apply, alpha_def, beta_def] using
      congrArg e (T.dashv_bot (e.symm x) (e.symm y) (e.symm z))
  vdash_dashv' x y z := by
    simpa [LinearEquiv.conj_apply_apply, alpha_def, beta_def] using
      congrArg e (T.vdash_dashv (e.symm x) (e.symm y) (e.symm z))
  dashv_vdash_vdash' x y z := by
    simpa [LinearEquiv.conj_apply_apply, alpha_def, beta_def] using
      congrArg e (T.dashv_vdash_vdash (e.symm x) (e.symm y) (e.symm z))
  bot_vdash' x y z := by
    simpa [LinearEquiv.conj_apply_apply, alpha_def, beta_def] using
      congrArg e (T.bot_vdash (e.symm x) (e.symm y) (e.symm z))
  vdash_vdash' x y z := by
    simpa [LinearEquiv.conj_apply_apply, alpha_def, beta_def] using
      congrArg e (T.vdash_vdash (e.symm x) (e.symm y) (e.symm z))
  bot_dashv' x y z := by
    simpa [LinearEquiv.conj_apply_apply, alpha_def, beta_def] using
      congrArg e (T.bot_dashv (e.symm x) (e.symm y) (e.symm z))
  dashv_bot_vdash' x y z := by
    simpa [LinearEquiv.conj_apply_apply, alpha_def, beta_def] using
      congrArg e (T.dashv_bot_vdash (e.symm x) (e.symm y) (e.symm z))
  vdash_bot' x y z := by
    simpa [LinearEquiv.conj_apply_apply, alpha_def, beta_def] using
      congrArg e (T.vdash_bot (e.symm x) (e.symm y) (e.symm z))
  bot_bot' x y z := by
    simpa [LinearEquiv.conj_apply_apply, alpha_def, beta_def] using
      congrArg e (T.bot_bot (e.symm x) (e.symm y) (e.symm z))

@[simp, grind =]
theorem transport_leftTwist_apply (T : BiHomTrialgebra R A) (e : A ≃ₗ[R] B) (x : B) :
    (T.transport e).leftTwist x = e (T.leftTwist (e.symm x)) := by rfl

@[simp, grind =]
theorem transport_rightTwist_apply (T : BiHomTrialgebra R A) (e : A ≃ₗ[R] B) (x : B) :
    (T.transport e).rightTwist x = e (T.rightTwist (e.symm x)) := by rfl

@[simp, grind =]
theorem transport_alpha_apply (T : BiHomTrialgebra R A) (e : A ≃ₗ[R] B) (x : B) :
    (T.transport e).alpha x = e (T.alpha (e.symm x)) := by rfl

@[simp, grind =]
theorem transport_beta_apply (T : BiHomTrialgebra R A) (e : A ≃ₗ[R] B) (x : B) :
    (T.transport e).beta x = e (T.beta (e.symm x)) := by rfl

@[simp, grind =]
theorem transport_dashv_apply (T : BiHomTrialgebra R A) (e : A ≃ₗ[R] B) (x y : B) :
    (T.transport e).dashv x y = e (T.dashv (e.symm x) (e.symm y)) := by rfl

@[simp, grind =]
theorem transport_vdash_apply (T : BiHomTrialgebra R A) (e : A ≃ₗ[R] B) (x y : B) :
    (T.transport e).vdash x y = e (T.vdash (e.symm x) (e.symm y)) := by rfl

@[simp, grind =]
theorem transport_bot_apply (T : BiHomTrialgebra R A) (e : A ≃ₗ[R] B) (x y : B) :
    (T.transport e).bot x y = e (T.bot (e.symm x) (e.symm y)) := by rfl

/-- The canonical isomorphism `T ≃ₜ T.transport e` induced by `e : A ≃ₗ[R] B`. -/
def transportEquiv (T : BiHomTrialgebra R A) (e : A ≃ₗ[R] B) :
    BiHomTrialgebraEquiv T (T.transport e) where
  toLinearEquiv := e
  map_leftTwist' x := by simp
  map_rightTwist' x := by simp
  map_dashv' x y := by simp
  map_vdash' x y := by simp
  map_bot' x y := by simp

@[simp, grind =]
theorem transportEquiv_apply (T : BiHomTrialgebra R A) (e : A ≃ₗ[R] B) (x : A) :
    T.transportEquiv e x = e x := by rfl

/-- Transport along a linear equivalence preserves multiplicativity. -/
instance isMultiplicative_transport (T : BiHomTrialgebra R A) [T.IsMultiplicative]
    (e : A ≃ₗ[R] B) : (T.transport e).IsMultiplicative where
  map_dashv_alpha x y := by simp [IsMultiplicative.map_dashv_alpha]
  map_dashv_beta x y := by simp [IsMultiplicative.map_dashv_beta]
  map_vdash_alpha x y := by simp [IsMultiplicative.map_vdash_alpha]
  map_vdash_beta x y := by simp [IsMultiplicative.map_vdash_beta]
  map_bot_alpha x y := by simp [IsMultiplicative.map_bot_alpha]
  map_bot_beta x y := by simp [IsMultiplicative.map_bot_beta]

end Transport

end BiHomTrialgebra

section ConjAutomorphism

namespace BiHomTrialgebraEquiv

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B]

/-- Conjugating an automorphism `φ : T ≃ₜ T` by a linear equivalence `e : A ≃ₗ[R] B` yields an
automorphism of `T.transport e`. -/
def conjTransport {T : BiHomTrialgebra R A}
    (φ : BiHomTrialgebraEquiv T T) (e : A ≃ₗ[R] B) :
    BiHomTrialgebraEquiv (T.transport e) (T.transport e) :=
  BiHomTrialgebraEquiv.trans
    (BiHomTrialgebraEquiv.trans (BiHomTrialgebraEquiv.symm (T.transportEquiv e)) φ)
    (T.transportEquiv e)

@[simp, grind =]
theorem conjTransport_apply {T : BiHomTrialgebra R A}
    (φ : BiHomTrialgebraEquiv T T) (e : A ≃ₗ[R] B) (x : B) :
    φ.conjTransport e x = e (φ (e.symm x)) := by
  rfl

end BiHomTrialgebraEquiv

end ConjAutomorphism

namespace BiHomTrialgebra

section Twisting

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- Twist an `R`-bilinear operation `op` on the left by `f` and on the right by `g`. -/
def twistBilin (op : A →ₗ[R] A →ₗ[R] A) (f g : A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ op (f x) (g y))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp, grind =]
theorem twistBilin_apply (op : A →ₗ[R] A →ₗ[R] A) (f g : A →ₗ[R] A) (x y : A) :
    twistBilin op f g x y = op (f x) (g y) := by rfl

private lemma untwist_symm_op {e : A ≃ₗ[R] A} {m : A →ₗ[R] A} (hm : e.toLinearMap = m)
    {op : A →ₗ[R] A →ₗ[R] A} (hop : ∀ x y : A, m (op x y) = op (m x) (m y)) (x y : A) :
    e.symm (op x y) = op (e.symm x) (e.symm y) := by
  apply e.injective
  have he : ∀ z : A, e z = m z := fun z ↦ DFunLike.congr_fun hm z
  rw [e.apply_symm_apply, he, hop, ← he, ← he, e.apply_symm_apply, e.apply_symm_apply]

private lemma untwist_comm_symm (T : BiHomTrialgebra R A) {eα eβ : A ≃ₗ[R] A}
    (hα : eα.toLinearMap = T.alpha) (hβ : eβ.toLinearMap = T.beta) (x : A) :
    eα.symm (eβ.symm x) = eβ.symm (eα.symm x) := by
  apply eα.injective; apply eβ.injective
  have h1 : eβ (eα (eα.symm (eβ.symm x))) = x := by simp
  have h2 : eβ (eα (eβ.symm (eα.symm x))) = eα (eβ (eβ.symm (eα.symm x))) := by
    have hαe : ∀ z : A, eα z = T.alpha z := fun z ↦ DFunLike.congr_fun hα z
    have hβe : ∀ z : A, eβ z = T.beta z := fun z ↦ DFunLike.congr_fun hβ z
    simp only [hαe, hβe]
    exact (T.comm_alpha_beta _).symm
  rw [h1, h2]; simp

private lemma untwist_axiom {eα eβ : A ≃ₗ[R] A} {mα mβ : A →ₗ[R] A}
    (hα : eα.toLinearMap = mα) (hβ : eβ.toLinearMap = mβ)
    {op₁ op₂ op₃ op₄ : A →ₗ[R] A →ₗ[R] A}
    (hmul : ∀ x y : A, eα.symm (op₁ x y) = op₁ (eα.symm x) (eα.symm y))
    (hmul2 : ∀ x y : A, eβ.symm (op₂ x y) = op₂ (eβ.symm x) (eβ.symm y))
    (hcomm : ∀ u : A, eα.symm (eβ.symm u) = eβ.symm (eα.symm u))
    (hax : ∀ a b c : A, op₃ (op₁ a b) (mβ c) = op₄ (mα a) (op₂ b c))
    (x y z : A) :
    op₃ (eα.symm (op₁ (eα.symm x) (eβ.symm y))) (eβ.symm z) =
      op₄ (eα.symm x) (eβ.symm (op₂ (eα.symm y) (eβ.symm z))) := by
  have hx : eα.symm x = mα (eα.symm (eα.symm x)) := by
    rw [← DFunLike.congr_fun hα (eα.symm (eα.symm x)), LinearEquiv.coe_toLinearMap,
      eα.apply_symm_apply]
  have hz : eβ.symm z = mβ (eβ.symm (eβ.symm z)) := by
    rw [← DFunLike.congr_fun hβ (eβ.symm (eβ.symm z)), LinearEquiv.coe_toLinearMap,
      eβ.apply_symm_apply]
  rw [hmul, hmul2, hcomm y]
  conv_lhs => rw [hz]
  conv_rhs => rw [hx]
  exact hax (eα.symm (eα.symm x)) (eβ.symm (eα.symm y)) (eβ.symm (eβ.symm z))

private lemma yau_axiom {mα0 : A →ₗ[R] A} {mβ0 : A →ₗ[R] A}
    (hα0 : mα0 = LinearMap.id) (hβ0 : mβ0 = LinearMap.id)
    (α β : A →ₗ[R] A) (hcomm : ∀ u : A, α (β u) = β (α u))
    {op₁ op₂ op₃ op₄ : A →ₗ[R] A →ₗ[R] A}
    (hα1 : ∀ x y : A, α (op₁ x y) = op₁ (α x) (α y))
    (hβ2 : ∀ x y : A, β (op₂ x y) = op₂ (β x) (β y))
    (hax : ∀ a b c : A, op₃ (op₁ a b) (mβ0 c) = op₄ (mα0 a) (op₂ b c))
    (x y z : A) :
    op₃ (α (op₁ (α x) (β y))) (β (β z)) = op₄ (α (α x)) (β (op₂ (α y) (β z))) := by
  rw [hα1, hβ2, hcomm y]
  simpa [hα0, hβ0] using hax (α (α x)) (β (α y)) (β (β z))

/-- **Yau twisting** of an ordinary associative trialgebra `T` (with `T.alpha = LinearMap.id` and
`T.beta = LinearMap.id`) by two commuting trialgebra endomorphisms `α, β : A →ₗ[R] A`: defines
`x ⊣' y = α(x) ⊣ β(y)`, `x ⊢' y = α(x) ⊢ β(y)`, `x ⊥' y = α(x) ⊥ β(y)`. -/
def yauTwist (T : BiHomTrialgebra R A) (hα0 : T.alpha = LinearMap.id) (hβ0 : T.beta = LinearMap.id)
    (α β : A →ₗ[R] A) (hcomm : ∀ x : A, α (β x) = β (α x))
    (hαd : ∀ x y : A, α (T.dashv x y) = T.dashv (α x) (α y))
    (hαv : ∀ x y : A, α (T.vdash x y) = T.vdash (α x) (α y))
    (hαb : ∀ x y : A, α (T.bot x y) = T.bot (α x) (α y))
    (hβd : ∀ x y : A, β (T.dashv x y) = T.dashv (β x) (β y))
    (hβv : ∀ x y : A, β (T.vdash x y) = T.vdash (β x) (β y))
    (hβb : ∀ x y : A, β (T.bot x y) = T.bot (β x) (β y)) :
    BiHomTrialgebra R A where
  leftTwist := α
  rightTwist := β
  dashv := twistBilin T.dashv α β
  vdash := twistBilin T.vdash α β
  bot := twistBilin T.bot α β
  comm_twist' := hcomm
  dashv_dashv' x y z := by
    simpa [alpha_def, beta_def] using
      yau_axiom hα0 hβ0 α β hcomm hαd hβd T.dashv_dashv x y z
  dashv_vdash' x y z := by
    simpa [alpha_def, beta_def] using
      yau_axiom hα0 hβ0 α β hcomm hαd hβv T.dashv_vdash x y z
  dashv_bot' x y z := by
    simpa [alpha_def, beta_def] using
      yau_axiom hα0 hβ0 α β hcomm hαd hβb T.dashv_bot x y z
  vdash_dashv' x y z := by
    simpa [alpha_def, beta_def] using
      yau_axiom hα0 hβ0 α β hcomm hαv hβd T.vdash_dashv x y z
  dashv_vdash_vdash' x y z := by
    simpa [alpha_def, beta_def] using
      yau_axiom hα0 hβ0 α β hcomm hαd hβv T.dashv_vdash_vdash x y z
  bot_vdash' x y z := by
    simpa [alpha_def, beta_def] using
      yau_axiom hα0 hβ0 α β hcomm hαb hβv T.bot_vdash x y z
  vdash_vdash' x y z := by
    simpa [alpha_def, beta_def] using
      yau_axiom hα0 hβ0 α β hcomm hαv hβv T.vdash_vdash x y z
  bot_dashv' x y z := by
    simpa [alpha_def, beta_def] using
      yau_axiom hα0 hβ0 α β hcomm hαb hβd T.bot_dashv x y z
  dashv_bot_vdash' x y z := by
    simpa [alpha_def, beta_def] using
      yau_axiom hα0 hβ0 α β hcomm hαd hβv T.dashv_bot_vdash x y z
  vdash_bot' x y z := by
    simpa [alpha_def, beta_def] using
      yau_axiom hα0 hβ0 α β hcomm hαv hβb T.vdash_bot x y z
  bot_bot' x y z := by
    simpa [alpha_def, beta_def] using
      yau_axiom hα0 hβ0 α β hcomm hαb hβb T.bot_bot x y z

@[simp, grind =]
theorem yauTwist_alpha (T : BiHomTrialgebra R A) (hα0 : T.alpha = LinearMap.id)
    (hβ0 : T.beta = LinearMap.id) (α β : A →ₗ[R] A)
    (hcomm : ∀ x : A, α (β x) = β (α x))
    (hαd : ∀ x y : A, α (T.dashv x y) = T.dashv (α x) (α y))
    (hαv : ∀ x y : A, α (T.vdash x y) = T.vdash (α x) (α y))
    (hαb : ∀ x y : A, α (T.bot x y) = T.bot (α x) (α y))
    (hβd : ∀ x y : A, β (T.dashv x y) = T.dashv (β x) (β y))
    (hβv : ∀ x y : A, β (T.vdash x y) = T.vdash (β x) (β y))
    (hβb : ∀ x y : A, β (T.bot x y) = T.bot (β x) (β y)) :
    (T.yauTwist hα0 hβ0 α β hcomm hαd hαv hαb hβd hβv hβb).alpha = α := by rfl

@[simp, grind =]
theorem yauTwist_beta (T : BiHomTrialgebra R A) (hα0 : T.alpha = LinearMap.id)
    (hβ0 : T.beta = LinearMap.id) (α β : A →ₗ[R] A)
    (hcomm : ∀ x : A, α (β x) = β (α x))
    (hαd : ∀ x y : A, α (T.dashv x y) = T.dashv (α x) (α y))
    (hαv : ∀ x y : A, α (T.vdash x y) = T.vdash (α x) (α y))
    (hαb : ∀ x y : A, α (T.bot x y) = T.bot (α x) (α y))
    (hβd : ∀ x y : A, β (T.dashv x y) = T.dashv (β x) (β y))
    (hβv : ∀ x y : A, β (T.vdash x y) = T.vdash (β x) (β y))
    (hβb : ∀ x y : A, β (T.bot x y) = T.bot (β x) (β y)) :
    (T.yauTwist hα0 hβ0 α β hcomm hαd hαv hαb hβd hβv hβb).beta = β := by rfl

/-- **Untwisting** a multiplicative BiHom-associative trialgebra `T` whose structure maps
`T.alpha, T.beta` are invertible (`eα, eβ : A ≃ₗ[R] A`): defines an ordinary associative
trialgebra (`alpha = id`, `beta = id`) with `x •' y = α⁻¹(x) • β⁻¹(y)`. -/
def untwist (T : BiHomTrialgebra R A) [T.IsMultiplicative] (eα eβ : A ≃ₗ[R] A)
    (hα : eα.toLinearMap = T.alpha) (hβ : eβ.toLinearMap = T.beta) :
    BiHomTrialgebra R A where
  toBiHomModule := BiHomModule.id R A
  dashv := twistBilin T.dashv eα.symm.toLinearMap eβ.symm.toLinearMap
  vdash := twistBilin T.vdash eα.symm.toLinearMap eβ.symm.toLinearMap
  bot := twistBilin T.bot eα.symm.toLinearMap eβ.symm.toLinearMap
  dashv_dashv' x y z := by
    simpa using untwist_axiom hα hβ
      (untwist_symm_op hα IsMultiplicative.map_dashv_alpha)
      (untwist_symm_op hβ IsMultiplicative.map_dashv_beta)
      (untwist_comm_symm T hα hβ) T.dashv_dashv x y z
  dashv_vdash' x y z := by
    simpa using untwist_axiom hα hβ
      (untwist_symm_op hα IsMultiplicative.map_dashv_alpha)
      (untwist_symm_op hβ IsMultiplicative.map_vdash_beta)
      (untwist_comm_symm T hα hβ) T.dashv_vdash x y z
  dashv_bot' x y z := by
    simpa using untwist_axiom hα hβ
      (untwist_symm_op hα IsMultiplicative.map_dashv_alpha)
      (untwist_symm_op hβ IsMultiplicative.map_bot_beta)
      (untwist_comm_symm T hα hβ) T.dashv_bot x y z
  vdash_dashv' x y z := by
    simpa using untwist_axiom hα hβ
      (untwist_symm_op hα IsMultiplicative.map_vdash_alpha)
      (untwist_symm_op hβ IsMultiplicative.map_dashv_beta)
      (untwist_comm_symm T hα hβ) T.vdash_dashv x y z
  dashv_vdash_vdash' x y z := by
    simpa using untwist_axiom hα hβ
      (untwist_symm_op hα IsMultiplicative.map_dashv_alpha)
      (untwist_symm_op hβ IsMultiplicative.map_vdash_beta)
      (untwist_comm_symm T hα hβ) T.dashv_vdash_vdash x y z
  bot_vdash' x y z := by
    simpa using untwist_axiom hα hβ
      (untwist_symm_op hα IsMultiplicative.map_bot_alpha)
      (untwist_symm_op hβ IsMultiplicative.map_vdash_beta)
      (untwist_comm_symm T hα hβ) T.bot_vdash x y z
  vdash_vdash' x y z := by
    simpa using untwist_axiom hα hβ
      (untwist_symm_op hα IsMultiplicative.map_vdash_alpha)
      (untwist_symm_op hβ IsMultiplicative.map_vdash_beta)
      (untwist_comm_symm T hα hβ) T.vdash_vdash x y z
  bot_dashv' x y z := by
    simpa using untwist_axiom hα hβ
      (untwist_symm_op hα IsMultiplicative.map_bot_alpha)
      (untwist_symm_op hβ IsMultiplicative.map_dashv_beta)
      (untwist_comm_symm T hα hβ) T.bot_dashv x y z
  dashv_bot_vdash' x y z := by
    simpa using untwist_axiom hα hβ
      (untwist_symm_op hα IsMultiplicative.map_dashv_alpha)
      (untwist_symm_op hβ IsMultiplicative.map_vdash_beta)
      (untwist_comm_symm T hα hβ) T.dashv_bot_vdash x y z
  vdash_bot' x y z := by
    simpa using untwist_axiom hα hβ
      (untwist_symm_op hα IsMultiplicative.map_vdash_alpha)
      (untwist_symm_op hβ IsMultiplicative.map_bot_beta)
      (untwist_comm_symm T hα hβ) T.vdash_bot x y z
  bot_bot' x y z := by
    simpa using untwist_axiom hα hβ
      (untwist_symm_op hα IsMultiplicative.map_bot_alpha)
      (untwist_symm_op hβ IsMultiplicative.map_bot_beta)
      (untwist_comm_symm T hα hβ) T.bot_bot x y z

@[simp, grind =]
theorem untwist_dashv_apply (T : BiHomTrialgebra R A) [T.IsMultiplicative] (eα eβ : A ≃ₗ[R] A)
    (hα : eα.toLinearMap = T.alpha) (hβ : eβ.toLinearMap = T.beta) (x y : A) :
    (T.untwist eα eβ hα hβ).dashv x y = T.dashv (eα.symm x) (eβ.symm y) := by rfl

@[simp, grind =]
theorem untwist_vdash_apply (T : BiHomTrialgebra R A) [T.IsMultiplicative] (eα eβ : A ≃ₗ[R] A)
    (hα : eα.toLinearMap = T.alpha) (hβ : eβ.toLinearMap = T.beta) (x y : A) :
    (T.untwist eα eβ hα hβ).vdash x y = T.vdash (eα.symm x) (eβ.symm y) := by rfl

@[simp, grind =]
theorem untwist_bot_apply (T : BiHomTrialgebra R A) [T.IsMultiplicative] (eα eβ : A ≃ₗ[R] A)
    (hα : eα.toLinearMap = T.alpha) (hβ : eβ.toLinearMap = T.beta) (x y : A) :
    (T.untwist eα eβ hα hβ).bot x y = T.bot (eα.symm x) (eβ.symm y) := by rfl

/-- If `α² = id` and `α ∘ β = id`, then `α = β` (so swapping `α` and `β` preserves the
BiHom-associative trialgebra). -/
theorem alpha_eq_beta_of_comp (T : BiHomTrialgebra R A)
    (hα2 : T.alpha.comp T.alpha = LinearMap.id)
    (hαβ : T.alpha.comp T.beta = LinearMap.id) :
    T.alpha = T.beta := by
  ext x
  have h1 : T.alpha (T.alpha (T.beta x)) = T.beta x := DFunLike.congr_fun hα2 (T.beta x)
  have h2 : T.alpha (T.beta x) = x := DFunLike.congr_fun hαβ x
  rw [h2] at h1
  exact h1

end Twisting

end BiHomTrialgebra

end PaperLib
