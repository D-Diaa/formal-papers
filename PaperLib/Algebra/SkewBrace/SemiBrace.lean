module

public import PaperLib.Algebra.SkewBrace.Basic
public import PaperLib.GroupTheory.Factorization.ZappaSzep

/-!
# Left Semi-Braces, Structure Maps, and Matched Products

This module develops the theory of left semi-braces following Catino, Colazzo, and Stefanelli
(2017, *J. Algebra* 475), Jespers and Van Antwerpen (2019, *Forum Math.* 31), and Catino,
Colazzo, and Stefanelli (2020, *Proc. Edinb. Math. Soc.* 63). Every theorem in this file is
proved under standard Lean axioms.

A **left semi-brace** (`SemiBrace.LeftSemiBrace`) on $B$ couples an additive semigroup $(B, +)$
with a multiplicative group $(B, \cdot)$ via $a \cdot (b + c) = a \cdot b + a \cdot (a^{-1} + c)$.
Under additive left cancellation (`SemiBrace.LeftCancelSemiBrace`), $1$ acts as a left identity
for $+$, the maps $\lambda_a(b) = a \cdot (a^{-1} + b)$ form a group homomorphism
$\lambda : (B, \cdot) \to \mathrm{Aut}(B, +)$, and $r_B(a, b) = (\lambda_a(b), \rho_b(a))$ with
$\rho_b(a) = (a^{-1} + b)^{-1} \cdot b$ is a left non-degenerate set-theoretic Yang–Baxter
solution. Given a matched pair of left semi-braces (`SemiBrace.MatchedPair`), their external
matched product (`SemiBrace.MatchedProduct`) inherits a left semi-brace structure whose
multiplicative group is isomorphic to the Zappa–Szép product of the induced group matched pair.

## Main declarations

- `SemiBrace.LeftSemiBrace`, `SemiBrace.LeftCancelSemiBrace`,
  `SemiBrace.toSkewLeftBraceOfAddGroup`, `SemiBrace.skewLeftBrace_iff_semiBrace`: left semi-brace
  typeclasses and bridges to `SkewLeftBrace`.
- `SemiBrace.add_eq_add_one_add`, `SemiBrace.one_add_one`, `SemiBrace.one_add`: additive
  idempotency of $1$ and left-identity law under left cancellation.
- `SemiBrace.AddSemigroupEnd`, `SemiBrace.lambdaFun`, `SemiBrace.rhoFun`,
  `SemiBrace.lambdaMulHom`, `SemiBrace.lambdaAddEquiv`, `SemiBrace.lambda`,
  `SemiBrace.toBraidSolution`, `SemiBrace.isYBESolution_toBraidSolution`: structure maps,
  endomorphism/automorphism actions, left-cancellation criteria, and Yang–Baxter braid solutions.
- `SemiBrace.Hom`, `SemiBrace.Equiv`, `SemiBrace.RightZeroSemiBrace`,
  `SemiBrace.LeftZeroSemiBrace`: bundled morphisms, isomorphisms, and right-zero/left-zero
  semi-brace sharpness models on groups.
- `SemiBrace.MatchedPair`, `SemiBrace.MatchedPair.toGroupMatchedPair`,
  `SemiBrace.MatchedProduct`, `SemiBrace.MatchedProduct.mulEquivZappaSzep`,
  `SemiBrace.MatchedProduct.instLeftSemiBrace`: matched pairs and matched products of left
  semi-braces.
-/

public section

namespace SemiBrace

open PaperLib

/-! ### 1. Core typeclasses, idempotent unity, and skew left brace bridges -/

/-- A **left semi-brace** on a type $B$ couples an additive semigroup $(B, +)$ and a
multiplicative group $(B, \cdot)$ via $a \cdot (b + c) = a \cdot b + a \cdot (a^{-1} + c)$. -/
class LeftSemiBrace (B : Type*) extends AddSemigroup B, Group B where
  /-- Left semi-brace distributivity $a \cdot (b + c) = a \cdot b + a \cdot (a^{-1} + c)$. -/
  mul_add : ∀ a b c : B, a * (b + c) = a * b + a * (a⁻¹ + c)

/-- A **left cancellative semi-brace** is a left semi-brace whose additive semigroup is left
cancellative. -/
class LeftCancelSemiBrace (B : Type*) extends LeftSemiBrace B, AddLeftCancelSemigroup B

/-- Construct a `LeftCancelSemiBrace` from a `LeftSemiBrace` equipped with `IsLeftCancelAdd`. -/
@[instance_reducible]
def LeftSemiBrace.toLeftCancelSemiBrace (B : Type*) [LeftSemiBrace B] [IsLeftCancelAdd B] :
    LeftCancelSemiBrace B where
  mul_add := LeftSemiBrace.mul_add

section BasicIdentities

variable {B : Type*} [LeftSemiBrace B]

/-- Left semi-brace distributivity $a \cdot (b + c) = a \cdot b + a \cdot (a^{-1} + c)$. -/
theorem mul_add (a b c : B) : a * (b + c) = a * b + a * (a⁻¹ + c) :=
  LeftSemiBrace.mul_add a b c

/-- In any left semi-brace, $b + c = b + (1 + c)$ for all $b, c \in B$. -/
theorem add_eq_add_one_add (b c : B) : b + c = b + (1 + c) := by
  simpa only [one_mul, inv_one] using LeftSemiBrace.mul_add (1 : B) b c

/-- In any left semi-brace, the multiplicative identity $1$ satisfies $1 + 1 = 1$. -/
@[simp, grind =]
theorem one_add_one : (1 : B) + 1 = 1 := by
  let e : B := (1 : B) + 1
  have he1 : (1 : B) + e = e := (add_eq_add_one_add 1 1).symm
  have he2 : e + 1 = e := by change (1 + 1) + 1 = e; rw [add_assoc, he1]
  have hm := LeftSemiBrace.mul_add e⁻¹ e 1
  rw [he2, inv_inv, he2, inv_mul_cancel] at hm
  exact hm.symm

/-- In a left cancellative semi-brace, $1$ is a left identity for addition: $1 + b = b$. -/
@[simp, grind =]
theorem one_add [IsLeftCancelAdd B] (b : B) : (1 : B) + b = b :=
  add_left_cancel (add_eq_add_one_add (1 : B) b).symm

end BasicIdentities

/-- Every skew left brace is canonically a left semi-brace. -/
instance (priority := 100) instLeftSemiBraceOfSkewLeftBrace {A : Type*} [SkewLeftBrace A] :
    LeftSemiBrace A where
  mul_add a b c := by
    rw [SkewLeftBrace.mul_add a a⁻¹ c, mul_inv_cancel, SkewLeftBrace.one_eq_zero, zero_sub,
      ← add_assoc, ← sub_eq_add_neg, ← SkewLeftBrace.mul_add]

/-- Every skew left brace is canonically a left cancellative semi-brace. -/
instance (priority := 100) instLeftCancelSemiBraceOfSkewLeftBrace {A : Type*} [SkewLeftBrace A] :
    LeftCancelSemiBrace A where
  mul_add := LeftSemiBrace.mul_add

/-- If $(B, +)$ and $(B, \cdot)$ are groups satisfying the left semi-brace law, then $1 = 0$. -/
theorem one_eq_zero_of_addGroup {B : Type*} [AddGroup B] [Group B]
    (hmul : ∀ a b c : B, a * (b + c) = a * b + a * (a⁻¹ + c)) : (1 : B) = 0 := by
  simpa only [add_zero, zero_add, one_mul, inv_one] using (hmul 1 0 0).symm

/-- Groups $(B, +)$ and $(B, \cdot)$ satisfying the left semi-brace law satisfy the skew left
brace law $a \cdot (b + c) = a \cdot b - a + a \cdot c$. -/
theorem skew_mul_add_of_addGroup {B : Type*} [AddGroup B] [Group B]
    (hmul : ∀ a b c : B, a * (b + c) = a * b + a * (a⁻¹ + c)) (a b c : B) :
    a * (b + c) = a * b - a + a * c := by
  have ha0 : a * 0 = a := by rw [← one_eq_zero_of_addGroup hmul, mul_one]
  have h0c := hmul a 0 c
  rw [zero_add, ha0] at h0c
  rw [hmul a b c, eq_neg_add_of_add_eq h0c.symm, ← add_assoc, ← sub_eq_add_neg]

/-- Promote additive and multiplicative group structures satisfying the left semi-brace law to a
`SkewLeftBrace`. -/
@[instance_reducible]
def toSkewLeftBraceOfAddGroup (B : Type*) [AddGroup B] [Group B]
    (hmul : ∀ a b c : B, a * (b + c) = a * b + a * (a⁻¹ + c)) : SkewLeftBrace B where
  mul_add := skew_mul_add_of_addGroup hmul

/-- On any carrier with additive and multiplicative group structures, the skew left brace law and
the left semi-brace law are equivalent. -/
theorem skewLeftBrace_iff_semiBrace {B : Type*} [AddGroup B] [Group B] :
    (∀ a b c : B, a * (b + c) = a * b - a + a * c) ↔
      (∀ a b c : B, a * (b + c) = a * b + a * (a⁻¹ + c)) :=
  ⟨fun h ↦ by let _ : SkewLeftBrace B := { mul_add := h }; exact LeftSemiBrace.mul_add,
    skew_mul_add_of_addGroup⟩

/-! ### 2. Structure maps $\lambda$, $\rho$, semigroup endomorphisms, and Yang–Baxter solutions -/

/-- Bundled additive semigroup endomorphisms of $(B, +)$, forming a monoid under composition. -/
@[ext]
structure AddSemigroupEnd (B : Type*) [Add B] extends B →ₙ+ B

namespace AddSemigroupEnd

variable {B : Type*} [Add B]

/-- `AddSemigroupEnd B` is a bundled function type from $B$ to $B$. -/
instance instFunLike : FunLike (AddSemigroupEnd B) B B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Every `AddSemigroupEnd B` preserves addition. -/
instance instAddHomClass : AddHomClass (AddSemigroupEnd B) B B where
  map_add f := f.map_add'

/-- Identity endomorphism of $(B, +)$. -/
instance instOne : One (AddSemigroupEnd B) where one := ⟨AddHom.id B⟩

/-- Composition of additive semigroup endomorphisms. -/
instance instMul : Mul (AddSemigroupEnd B) where mul f g := ⟨f.toAddHom.comp g.toAddHom⟩

@[simp, grind =] theorem one_apply (b : B) : (1 : AddSemigroupEnd B) b = b := by rfl

@[simp, grind =] theorem mul_apply (f g : AddSemigroupEnd B) (b : B) : (f * g) b = f (g b) := by
  rfl

/-- Composition makes `AddSemigroupEnd B` a monoid with identity $\mathrm{id}_B$. -/
instance instMonoid : Monoid (AddSemigroupEnd B) where
  mul_assoc _ _ _ := by rfl
  one_mul _ := by rfl
  mul_one _ := by rfl

end AddSemigroupEnd

section StructureMaps

variable {B : Type*} [LeftSemiBrace B]

/-- Left structure map $\lambda_a(b) = a \cdot (a^{-1} + b)$ of a left semi-brace. -/
def lambdaFun (a b : B) : B := a * (a⁻¹ + b)

theorem lambdaFun_def (a : B) : lambdaFun a = fun b ↦ a * (a⁻¹ + b) := by rfl

@[grind =]
theorem lambdaFun_apply (a b : B) : lambdaFun a b = a * (a⁻¹ + b) := by rfl

/-- Right structure map $\rho_b(a) = (a^{-1} + b)^{-1} \cdot b$ of a left semi-brace. -/
def rhoFun (b a : B) : B := (a⁻¹ + b)⁻¹ * b

theorem rhoFun_def (b : B) : rhoFun b = fun a ↦ (a⁻¹ + b)⁻¹ * b := by rfl

@[grind =]
theorem rhoFun_apply (b a : B) : rhoFun b a = (a⁻¹ + b)⁻¹ * b := by rfl

/-- On any skew left brace, `SemiBrace.lambdaFun` agrees with `SkewLeftBrace.lambdaFun`. -/
theorem lambdaFun_eq_skewLeftBrace {A : Type*} [SkewLeftBrace A] (a b : A) :
    lambdaFun a b = SkewLeftBrace.lambdaFun a b := by
  rw [lambdaFun_apply, SkewLeftBrace.mul_add, mul_inv_cancel, SkewLeftBrace.one_eq_zero,
    zero_sub, SkewLeftBrace.lambdaFun_apply]

/-- Relation $\rho_b(a) = \lambda_a(b)^{-1} \cdot (a \cdot b)$ in any left semi-brace. -/
theorem rhoFun_eq_lambdaFun_inv_mul (a b : B) : rhoFun b a = (lambdaFun a b)⁻¹ * (a * b) := by
  rw [lambdaFun_apply, mul_inv_rev, mul_assoc, inv_mul_cancel_left, rhoFun_apply]

/-- On any skew left brace, `SemiBrace.rhoFun` agrees with `SkewLeftBrace.rhoFun`. -/
theorem rhoFun_eq_skewLeftBrace {A : Type*} [SkewLeftBrace A] (b a : A) :
    rhoFun b a = SkewLeftBrace.rhoFun b a := by
  rw [rhoFun_eq_lambdaFun_inv_mul, lambdaFun_eq_skewLeftBrace,
    SkewLeftBrace.rhoFun_eq_lambdaFun_inv_mul]

/-- Factorization $\lambda_a(b) \cdot \rho_b(a) = a \cdot b$ in any left semi-brace. -/
@[simp, grind =]
theorem lambdaFun_mul_rhoFun (a b : B) : lambdaFun a b * rhoFun b a = a * b := by
  rw [rhoFun_eq_lambdaFun_inv_mul, mul_inv_cancel_left]

/-- Reconstruction of addition from multiplication: $a \cdot \lambda_{a^{-1}}(b) = a + b$. -/
@[simp, grind =]
theorem mul_lambdaFun_inv (a b : B) : a * lambdaFun a⁻¹ b = a + b := by
  rw [lambdaFun_apply, inv_inv, mul_inv_cancel_left]

/-- Equivalent form $a + b = a \cdot \lambda_{a^{-1}}(b)$ in any left semi-brace. -/
theorem add_eq_mul_lambdaFun_inv (a b : B) : a + b = a * lambdaFun a⁻¹ b :=
  (mul_lambdaFun_inv a b).symm

/-- For every $a \in B$, $\lambda_a$ is an endomorphism of $(B, +)$. -/
@[grind =]
theorem lambdaFun_add (a b c : B) : lambdaFun a (b + c) = lambdaFun a b + lambdaFun a c := by
  rw [lambdaFun_apply, ← add_assoc, LeftSemiBrace.mul_add, ← lambdaFun_apply, ← lambdaFun_apply]

/-- Evaluation $\lambda_1(b) = 1 + b$ in any left semi-brace. -/
theorem lambdaFun_one_eq_one_add (b : B) : lambdaFun (1 : B) b = 1 + b := by
  rw [lambdaFun_apply, inv_one, one_mul]

/-- Bundled additive semigroup endomorphism $\lambda_a : (B, +) \to (B, +)$. -/
def lambdaAddHom (a : B) : B →ₙ+ B := ⟨lambdaFun a, lambdaFun_add a⟩

theorem lambdaAddHom_def (a : B) : lambdaAddHom a = ⟨lambdaFun a, lambdaFun_add a⟩ := by rfl

@[simp, grind =]
theorem lambdaAddHom_apply (a b : B) : lambdaAddHom a b = lambdaFun a b := by rfl

/-- Semigroup action law $\lambda_{a \cdot b}(c) = \lambda_a(\lambda_b(c))$ in any left
semi-brace. -/
@[grind =]
theorem lambdaFun_mul (a b c : B) : lambdaFun (a * b) c = lambdaFun a (lambdaFun b c) := by
  rw [lambdaFun_apply, mul_inv_rev, mul_assoc, LeftSemiBrace.mul_add b (b⁻¹ * a⁻¹) c,
    mul_inv_cancel_left, ← lambdaFun_apply b c, ← lambdaFun_apply a]

variable (B) in
/-- Multiplicative homomorphism $\lambda : (B, \cdot) \to \mathrm{End}(B, +)$ of a left
semi-brace. -/
def lambdaMulHom : B →ₙ* AddSemigroupEnd B where
  toFun a := ⟨lambdaAddHom a⟩
  map_mul' a b := by ext c; exact lambdaFun_mul a b c

theorem lambdaMulHom_def (a : B) : lambdaMulHom B a = ⟨lambdaAddHom a⟩ := by rfl

@[simp, grind =]
theorem lambdaMulHom_apply (a b : B) : lambdaMulHom B a b = lambdaFun a b := by rfl

/-- A left semi-brace is additively left cancellative if and only if $1 + b = b$ for all $b$. -/
theorem isLeftCancelAdd_iff_one_add : IsLeftCancelAdd B ↔ ∀ b : B, (1 : B) + b = b := by
  refine ⟨fun _ ↦ one_add, fun h1 ↦ ⟨fun a b c hab ↦ ?_⟩⟩
  dsimp only at hab
  have hl1 : ∀ x : B, lambdaFun (1 : B) x = x := fun x ↦ by rw [lambdaFun_one_eq_one_add, h1]
  have hlinv : ∀ x : B, lambdaFun a (lambdaFun a⁻¹ x) = x := fun x ↦ by
    rw [← lambdaFun_mul, mul_inv_cancel, hl1]
  rw [add_eq_mul_lambdaFun_inv a b, add_eq_mul_lambdaFun_inv a c] at hab
  rw [← hlinv b, mul_left_cancel hab, hlinv c]

/-- A left semi-brace is additively left cancellative if and only if $\lambda_1 = \mathrm{id}$. -/
theorem isLeftCancelAdd_iff_lambdaFun_one_eq_id :
    IsLeftCancelAdd B ↔ lambdaFun (1 : B) = id := by
  rw [isLeftCancelAdd_iff_one_add, funext_iff]
  simp only [lambdaFun_one_eq_one_add, id_eq]

/-- In a left cancellative semi-brace, $\lambda_1(b) = b$. -/
@[simp, grind =]
theorem lambdaFun_one [IsLeftCancelAdd B] (b : B) : lambdaFun (1 : B) b = b := by
  rw [lambdaFun_one_eq_one_add, one_add]

/-- Left inverse law $\lambda_{a^{-1}}(\lambda_a(b)) = b$ under additive left cancellation. -/
@[simp, grind =]
theorem lambdaFun_inv_self [IsLeftCancelAdd B] (a b : B) :
    lambdaFun a⁻¹ (lambdaFun a b) = b := by
  rw [← lambdaFun_mul, inv_mul_cancel, lambdaFun_one]

/-- Right inverse law $\lambda_a(\lambda_{a^{-1}}(b)) = b$ under additive left cancellation. -/
@[simp, grind =]
theorem lambdaFun_self_inv [IsLeftCancelAdd B] (a b : B) :
    lambdaFun a (lambdaFun a⁻¹ b) = b := by
  rw [← lambdaFun_mul, mul_inv_cancel, lambdaFun_one]

/-- Under additive left cancellation, every $\lambda_a$ is bijective on $B$. -/
theorem bijective_lambdaFun [IsLeftCancelAdd B] (a : B) : Function.Bijective (lambdaFun a) :=
  ⟨Function.LeftInverse.injective (lambdaFun_inv_self a),
    Function.RightInverse.surjective (lambdaFun_self_inv a)⟩

/-- A left semi-brace is additively left cancellative iff every $\lambda_a$ is bijective. -/
theorem isLeftCancelAdd_iff_bijective_lambdaFun :
    IsLeftCancelAdd B ↔ ∀ a : B, Function.Bijective (lambdaFun a) := by
  refine ⟨fun _ ↦ bijective_lambdaFun, fun hbij ↦ ?_⟩
  rw [isLeftCancelAdd_iff_lambdaFun_one_eq_id]
  ext b
  obtain ⟨x, rfl⟩ := (hbij 1).2 b
  simpa only [one_mul, id_eq] using (lambdaFun_mul (1 : B) 1 x).symm

/-- Bundled additive automorphism $\lambda_a \in \mathrm{Aut}(B, +)$ under left cancellation. -/
def lambdaAddEquiv [IsLeftCancelAdd B] (a : B) : AddAut B :=
  ⟨⟨lambdaFun a, lambdaFun a⁻¹, lambdaFun_inv_self a, lambdaFun_self_inv a⟩, lambdaFun_add a⟩

@[simp, grind =]
theorem lambdaAddEquiv_apply [IsLeftCancelAdd B] (a b : B) :
    lambdaAddEquiv a b = lambdaFun a b := by rfl

@[simp, grind =]
theorem lambdaAddEquiv_symm_apply [IsLeftCancelAdd B] (a b : B) :
    (lambdaAddEquiv a).symm b = lambdaFun a⁻¹ b := by rfl

variable (B) in
/-- Group homomorphism $\lambda : (B, \cdot) \to \mathrm{Aut}(B, +)$ under left cancellation. -/
def lambda [IsLeftCancelAdd B] : B →* Multiplicative (AddAut B) where
  toFun a := Multiplicative.ofAdd (lambdaAddEquiv a)
  map_one' := by ext b; exact lambdaFun_one b
  map_mul' a b := by ext c; exact lambdaFun_mul a b c

theorem lambda_def [IsLeftCancelAdd B] (a : B) :
    lambda B a = Multiplicative.ofAdd (lambdaAddEquiv a) := by rfl

@[simp, grind =]
theorem lambda_apply [IsLeftCancelAdd B] (a b : B) :
    (lambda B a).toAdd b = lambdaFun a b := by rfl

/-- Decomposition $a \cdot b = a + \lambda_a(b)$ in a left cancellative semi-brace. -/
theorem mul_eq_add_lambdaFun [IsLeftCancelAdd B] (a b : B) : a * b = a + lambdaFun a b := by
  rw [add_eq_mul_lambdaFun_inv, lambdaFun_inv_self]

/-- Anti-action identity $\rho_{b \cdot c}(a) = \rho_c(\rho_b(a))$ under left cancellation. -/
theorem rhoFun_mul [IsLeftCancelAdd B] (a b c : B) :
    rhoFun (b * c) a = rhoFun c (rhoFun b a) := by
  have key : b * ((rhoFun b a)⁻¹ + c) = a⁻¹ + b * c := by
    calc
      b * ((rhoFun b a)⁻¹ + c)
        = b * (b⁻¹ * (a⁻¹ + b) + c) := by rw [rhoFun_apply, mul_inv_rev, inv_inv]
      _ = (a⁻¹ + b) + b * (b⁻¹ + c) := by rw [LeftSemiBrace.mul_add, mul_inv_cancel_left]
      _ = a⁻¹ + (b * 1 + b * (b⁻¹ + c)) := by rw [add_assoc, mul_one]
      _ = a⁻¹ + b * c := by rw [← LeftSemiBrace.mul_add, one_add]
  have hinv : ((rhoFun b a)⁻¹ + c)⁻¹ * b⁻¹ = (a⁻¹ + b * c)⁻¹ := by rw [← key, mul_inv_rev]
  rw [rhoFun_apply, ← hinv, mul_assoc, inv_mul_cancel_left, ← rhoFun_apply]

/-- Cocycle law $\lambda_a(b \cdot c) = \lambda_a(b) \cdot \lambda_{\rho_b(a)}(c)$ under left
cancellation. -/
theorem lambdaFun_mul_right [IsLeftCancelAdd B] (a b c : B) :
    lambdaFun a (b * c) = lambdaFun a b * lambdaFun (rhoFun b a) c := by
  apply mul_right_cancel (b := rhoFun (b * c) a)
  calc
    lambdaFun a (b * c) * rhoFun (b * c) a = (a * b) * c := by
      rw [lambdaFun_mul_rhoFun, mul_assoc]
    _ = lambdaFun a b * (rhoFun b a * c) := by rw [← lambdaFun_mul_rhoFun a b, mul_assoc]
    _ = (lambdaFun a b * lambdaFun (rhoFun b a) c) * rhoFun (b * c) a := by
      rw [← lambdaFun_mul_rhoFun (rhoFun b a) c, ← mul_assoc, rhoFun_mul]

variable (B) in
/-- Braid map $r_B(a, b) = (\lambda_a(b), \rho_b(a))$ associated to a left semi-brace $B$. -/
def toBraidSolution : B × B → B × B := fun p ↦ (lambdaFun p.1 p.2, rhoFun p.2 p.1)

variable (B) in
theorem toBraidSolution_def :
    toBraidSolution B = fun p ↦ (lambdaFun p.1 p.2, rhoFun p.2 p.1) := by rfl

@[simp, grind =]
theorem toBraidSolution_apply (a b : B) :
    toBraidSolution B (a, b) = (lambdaFun a b, rhoFun b a) := by rfl

@[simp, grind =]
theorem ybeLeft_toBraidSolution (a : B) :
    YangBaxter.ybeLeft (toBraidSolution B) a = lambdaFun a := by rfl

@[simp, grind =]
theorem ybeRight_toBraidSolution (b : B) :
    YangBaxter.ybeRight (toBraidSolution B) b = rhoFun b := by rfl

/-- On any skew left brace $A$, `SemiBrace.toBraidSolution A` agrees with
`SkewLeftBrace.toBraidSolution A`. -/
theorem toBraidSolution_eq_skewLeftBrace (A : Type*) [SkewLeftBrace A] :
    toBraidSolution A = SkewLeftBrace.toBraidSolution A := by
  funext ⟨a, b⟩
  simp only [toBraidSolution_apply, SkewLeftBrace.toBraidSolution_apply,
    lambdaFun_eq_skewLeftBrace, rhoFun_eq_skewLeftBrace]

/-- For every left cancellative semi-brace $B$, $r_B(a, b) = (\lambda_a(b), \rho_b(a))$ satisfies
the set-theoretic Yang–Baxter equation. -/
theorem isYBESolution_toBraidSolution [IsLeftCancelAdd B] :
    YangBaxter.IsYBESolution (toBraidSolution B) := by
  rw [YangBaxter.isYBESolution_iff_forall]
  intro a b c
  simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, toBraidSolution_apply]
  have h1 : lambdaFun (lambdaFun a b) (lambdaFun (rhoFun b a) c) =
      lambdaFun a (lambdaFun b c) := by
    rw [← lambdaFun_mul, lambdaFun_mul_rhoFun, lambdaFun_mul]
  have h3 : rhoFun c (rhoFun b a) = rhoFun (rhoFun c b) (rhoFun (lambdaFun b c) a) := by
    rw [← rhoFun_mul, ← lambdaFun_mul_rhoFun b c, rhoFun_mul]
  have hprod :
      lambdaFun (lambdaFun a b) (lambdaFun (rhoFun b a) c) *
        rhoFun (lambdaFun (rhoFun b a) c) (lambdaFun a b) * rhoFun c (rhoFun b a) =
      lambdaFun a (lambdaFun b c) *
        lambdaFun (rhoFun (lambdaFun b c) a) (rhoFun c b) *
        rhoFun (rhoFun c b) (rhoFun (lambdaFun b c) a) := by
    calc
      lambdaFun (lambdaFun a b) (lambdaFun (rhoFun b a) c) *
          rhoFun (lambdaFun (rhoFun b a) c) (lambdaFun a b) * rhoFun c (rhoFun b a)
        = (lambdaFun a b * lambdaFun (rhoFun b a) c) * rhoFun c (rhoFun b a) := by
          rw [lambdaFun_mul_rhoFun]
      _ = lambdaFun a (b * c) * rhoFun (b * c) a := by rw [← lambdaFun_mul_right, ← rhoFun_mul]
      _ = a * (lambdaFun b c * rhoFun c b) := by rw [lambdaFun_mul_rhoFun, lambdaFun_mul_rhoFun]
      _ = lambdaFun a (lambdaFun b c) * (rhoFun (lambdaFun b c) a * rhoFun c b) := by
          rw [← mul_assoc, ← lambdaFun_mul_rhoFun a (lambdaFun b c), mul_assoc]
      _ = lambdaFun a (lambdaFun b c) * lambdaFun (rhoFun (lambdaFun b c) a) (rhoFun c b) *
          rhoFun (rhoFun c b) (rhoFun (lambdaFun b c) a) := by
          rw [← lambdaFun_mul_rhoFun (rhoFun (lambdaFun b c) a) (rhoFun c b), mul_assoc]
  rw [h1, h3] at hprod
  exact Prod.ext h1 (Prod.ext (mul_left_cancel (mul_right_cancel hprod)) h3)

/-- Left non-degeneracy of the braid solution associated to a left cancellative semi-brace. -/
theorem bijective_ybeLeft_toBraidSolution [IsLeftCancelAdd B] (a : B) :
    Function.Bijective (YangBaxter.ybeLeft (toBraidSolution B) a) := by
  rw [ybeLeft_toBraidSolution]; exact bijective_lambdaFun a

/-- When $A$ is a skew left brace, every right map $\rho_b$ is bijective on $A$. -/
theorem bijective_rhoFun_of_skewLeftBrace {A : Type*} [SkewLeftBrace A] (b : A) :
    Function.Bijective (rhoFun b) := by
  rw [funext (rhoFun_eq_skewLeftBrace b)]
  exact ⟨Function.LeftInverse.injective fun a ↦ SkewLeftBrace.rhoFun_inv_rhoFun a b,
    Function.RightInverse.surjective fun a ↦ SkewLeftBrace.rhoFun_rhoFun_inv a b⟩

end StructureMaps

/-! ### 3. Morphisms, equivalences, and group-backed zero-semigroup semi-braces -/

/-- Bundled homomorphism between left semi-braces, preserving addition and multiplication. -/
@[ext]
structure Hom (B C : Type*) [LeftSemiBrace B] [LeftSemiBrace C] extends B →ₙ+ C, B →* C

/-- Reinterpret a `SemiBrace.Hom` as a `MonoidHom`. -/
add_decl_doc Hom.toMonoidHom

namespace Hom

variable {B C D : Type*} [LeftSemiBrace B] [LeftSemiBrace C] [LeftSemiBrace D]

/-- `SemiBrace.Hom B C` is a bundled function type from $B$ to $C$. -/
instance instFunLike : FunLike (Hom B C) B C where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Every `SemiBrace.Hom` preserves addition. -/
instance instAddHomClass : AddHomClass (Hom B C) B C where map_add f := f.map_add'

/-- Every `SemiBrace.Hom` is a multiplicative monoid homomorphism. -/
instance instMonoidHomClass : MonoidHomClass (Hom B C) B C where
  map_mul f := f.map_mul'
  map_one f := f.map_one'

@[simp, grind =] theorem toAddHom_apply (f : Hom B C) (b : B) : f.toAddHom b = f b := by rfl

@[simp, grind =] theorem toMonoidHom_apply (f : Hom B C) (b : B) : f.toMonoidHom b = f b := by
  rfl

/-- Every left semi-brace homomorphism intertwines $\lambda$. -/
@[grind =]
theorem map_lambdaFun (f : Hom B C) (a b : B) : f (lambdaFun a b) = lambdaFun (f a) (f b) := by
  rw [lambdaFun_apply, lambdaFun_apply, map_mul, map_add, map_inv]

/-- Every left semi-brace homomorphism intertwines $\rho$. -/
@[grind =]
theorem map_rhoFun (f : Hom B C) (b a : B) : f (rhoFun b a) = rhoFun (f b) (f a) := by
  rw [rhoFun_apply, rhoFun_apply, map_mul, map_inv, map_add, map_inv]

variable (B) in
/-- Identity homomorphism of a left semi-brace. -/
def id : Hom B B := ⟨⟨fun b ↦ b, fun _ _ ↦ rfl⟩, rfl, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem id_apply (b : B) : Hom.id B b = b := by rfl

/-- Composition of left semi-brace homomorphisms. -/
def comp (g : Hom C D) (f : Hom B C) : Hom B D :=
  ⟨g.toAddHom.comp f.toAddHom, by simp only [AddHom.toFun_eq_coe, AddHom.coe_comp,
    Function.comp_apply, toAddHom_apply, map_one],
    fun x y ↦ by simp only [AddHom.toFun_eq_coe, AddHom.coe_comp, Function.comp_apply,
      toAddHom_apply, map_mul]⟩

@[simp, grind =]
theorem comp_apply (g : Hom C D) (f : Hom B C) (b : B) : g.comp f b = g (f b) := by rfl

@[simp] theorem comp_id (f : Hom B C) : f.comp (Hom.id B) = f := by ext; rfl

@[simp] theorem id_comp (f : Hom B C) : (Hom.id C).comp f = f := by ext; rfl

/-- View a `SkewLeftBraceHom` as a `SemiBrace.Hom`. -/
def ofSkewLeftBraceHom {A₁ A₂ : Type*} [SkewLeftBrace A₁] [SkewLeftBrace A₂]
    (f : SkewLeftBraceHom A₁ A₂) : Hom A₁ A₂ :=
  ⟨f.toAddMonoidHom.toAddHom, map_one f, map_mul f⟩

@[simp, grind =]
theorem ofSkewLeftBraceHom_apply {A₁ A₂ : Type*} [SkewLeftBrace A₁] [SkewLeftBrace A₂]
    (f : SkewLeftBraceHom A₁ A₂) (a : A₁) : ofSkewLeftBraceHom f a = f a := by rfl

end Hom

/-- Bundled isomorphism between left semi-braces, preserving addition and multiplication. -/
@[ext]
structure Equiv (B C : Type*) [LeftSemiBrace B] [LeftSemiBrace C] extends B ≃+ C, B ≃* C

/-- Reinterpret a `SemiBrace.Equiv` as a `MulEquiv`. -/
add_decl_doc Equiv.toMulEquiv

namespace Equiv

variable {B C D : Type*} [LeftSemiBrace B] [LeftSemiBrace C] [LeftSemiBrace D]

/-- `SemiBrace.Equiv B C` is a bundled equivalence type between $B$ and $C$. -/
instance instEquivLike : EquivLike (Equiv B C) B C where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

/-- Every `SemiBrace.Equiv` is an additive equivalence. -/
instance instAddEquivClass : AddEquivClass (Equiv B C) B C where map_add e := e.map_add'

/-- Every `SemiBrace.Equiv` is a multiplicative equivalence. -/
instance instMulEquivClass : MulEquivClass (Equiv B C) B C where map_mul e := e.map_mul'

@[simp, grind =] theorem toAddEquiv_apply (e : Equiv B C) (b : B) : e.toAddEquiv b = e b := by rfl

@[simp, grind =] theorem toMulEquiv_apply (e : Equiv B C) (b : B) : e.toMulEquiv b = e b := by rfl

/-- Underlying `SemiBrace.Hom` of a left semi-brace isomorphism. -/
def toHom (e : Equiv B C) : Hom B C := ⟨e.toAddEquiv.toAddHom, map_one e, map_mul e⟩

@[simp, grind =] theorem toHom_apply (e : Equiv B C) (b : B) : e.toHom b = e b := by rfl

/-- Every left semi-brace isomorphism intertwines $\lambda$. -/
@[grind =]
theorem map_lambdaFun (e : Equiv B C) (a b : B) : e (lambdaFun a b) = lambdaFun (e a) (e b) :=
  e.toHom.map_lambdaFun a b

/-- Every left semi-brace isomorphism intertwines $\rho$. -/
@[grind =]
theorem map_rhoFun (e : Equiv B C) (b a : B) : e (rhoFun b a) = rhoFun (e b) (e a) :=
  e.toHom.map_rhoFun b a

variable (B) in
/-- Identity isomorphism of a left semi-brace. -/
def refl : Equiv B B := ⟨AddEquiv.refl B, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem refl_apply (b : B) : Equiv.refl B b = b := by rfl

/-- Inverse of a left semi-brace isomorphism. -/
def symm (e : Equiv B C) : Equiv C B := ⟨e.toAddEquiv.symm, e.toMulEquiv.symm.map_mul'⟩

@[simp, grind =]
theorem symm_apply_apply (e : Equiv B C) (b : B) : e.symm (e b) = b :=
  e.toEquiv.symm_apply_apply b

@[simp, grind =]
theorem apply_symm_apply (e : Equiv B C) (c : C) : e (e.symm c) = c :=
  e.toEquiv.apply_symm_apply c

/-- Composition of left semi-brace isomorphisms. -/
def trans (e₁ : Equiv B C) (e₂ : Equiv C D) : Equiv B D :=
  ⟨e₁.toAddEquiv.trans e₂.toAddEquiv, (e₁.toMulEquiv.trans e₂.toMulEquiv).map_mul'⟩

@[simp, grind =]
theorem trans_apply (e₁ : Equiv B C) (e₂ : Equiv C D) (b : B) : e₁.trans e₂ b = e₂ (e₁ b) := by
  rfl

/-- Upgrade a bijective `SemiBrace.Hom` to a `SemiBrace.Equiv`. -/
noncomputable def ofBijective (f : Hom B C) (hf : Function.Bijective f) : Equiv B C :=
  let e := _root_.Equiv.ofBijective f hf
  ⟨⟨e, map_add f⟩, map_mul f⟩

@[simp, grind =]
theorem ofBijective_apply (f : Hom B C) (hf : Function.Bijective f) (b : B) :
    ofBijective f hf b = f b := by rfl

/-- View a `SkewLeftBraceEquiv` as a `SemiBrace.Equiv`. -/
def ofSkewLeftBraceEquiv {A₁ A₂ : Type*} [SkewLeftBrace A₁] [SkewLeftBrace A₂]
    (e : SkewLeftBraceEquiv A₁ A₂) : Equiv A₁ A₂ := ⟨e.toAddEquiv, e.map_mul'⟩

@[simp, grind =]
theorem ofSkewLeftBraceEquiv_apply {A₁ A₂ : Type*} [SkewLeftBrace A₁] [SkewLeftBrace A₂]
    (e : SkewLeftBraceEquiv A₁ A₂) (a : A₁) : ofSkewLeftBraceEquiv e a = e a := by rfl

/-- View a `SemiBrace.Equiv` between skew left braces as a `SkewLeftBraceEquiv`. -/
def toSkewLeftBraceEquiv {A₁ A₂ : Type*} [SkewLeftBrace A₁] [SkewLeftBrace A₂]
    (e : Equiv A₁ A₂) : SkewLeftBraceEquiv A₁ A₂ := ⟨e.toAddEquiv, e.map_mul'⟩

@[simp, grind =]
theorem toSkewLeftBraceEquiv_apply {A₁ A₂ : Type*} [SkewLeftBrace A₁] [SkewLeftBrace A₂]
    (e : Equiv A₁ A₂) (a : A₁) : toSkewLeftBraceEquiv e a = e a := by rfl

end Equiv

/-- Right-zero semi-brace on a group $G$: $a + b = b$ with the given group multiplication. -/
@[ext]
structure RightZeroSemiBrace (G : Type*) where
  /-- Wrap an element of $G$ in `RightZeroSemiBrace G`. -/
  ofVal ::
  /-- Underlying group element. -/
  val : G

namespace RightZeroSemiBrace

/-- Canonical bijection with the underlying carrier $G$. -/
def equiv (G : Type*) : RightZeroSemiBrace G ≃ G := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

section Carrier

variable {G : Type*}

/-- Right-zero addition $x + y = y$. -/
instance instAddLeftCancelSemigroup : AddLeftCancelSemigroup (RightZeroSemiBrace G) where
  add _ y := y
  add_assoc _ _ _ := rfl
  add_left_cancel _ _ _ h := h

@[simp, grind =] theorem add_def (x y : RightZeroSemiBrace G) : x + y = y := by rfl

/-- Group structure transported from $G$. -/
instance instGroup [Group G] : Group (RightZeroSemiBrace G) where
  one := ⟨1⟩
  mul x y := ⟨x.val * y.val⟩
  inv x := ⟨x.val⁻¹⟩
  mul_assoc _ _ _ := congrArg ofVal (mul_assoc _ _ _)
  one_mul _ := congrArg ofVal (one_mul _)
  mul_one _ := congrArg ofVal (mul_one _)
  inv_mul_cancel _ := congrArg ofVal (inv_mul_cancel _)

/-- Right-zero addition on a group forms a left cancellative semi-brace. -/
instance instLeftCancelSemiBrace [Group G] : LeftCancelSemiBrace (RightZeroSemiBrace G) where
  mul_add _ _ _ := rfl

instance instNontrivial [Nontrivial G] : Nontrivial (RightZeroSemiBrace G) :=
  (equiv G).surjective.nontrivial

@[simp, grind =]
theorem lambdaFun_eq_mul [Group G] (a b : RightZeroSemiBrace G) : lambdaFun a b = a * b := by rfl

@[simp, grind =]
theorem rhoFun_eq_one [Group G] (b a : RightZeroSemiBrace G) : rhoFun b a = 1 :=
  congrArg ofVal (inv_mul_cancel b.val)

/-- On any nontrivial group $G$, $\rho_1$ on `RightZeroSemiBrace G` is not bijective. -/
theorem not_bijective_rhoFun_one [Group G] [Nontrivial G] :
    ¬ Function.Bijective (rhoFun (1 : RightZeroSemiBrace G)) := by
  intro ⟨hinj, _⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (RightZeroSemiBrace G)
  exact hxy (hinj (by simp))

end Carrier

end RightZeroSemiBrace

/-- Left-zero semi-brace on a group $G$: $a + b = a$ with the given group multiplication. -/
@[ext]
structure LeftZeroSemiBrace (G : Type*) where
  /-- Wrap an element of $G$ in `LeftZeroSemiBrace G`. -/
  ofVal ::
  /-- Underlying group element. -/
  val : G

namespace LeftZeroSemiBrace

/-- Canonical bijection with the underlying carrier $G$. -/
def equiv (G : Type*) : LeftZeroSemiBrace G ≃ G := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

section Carrier

variable {G : Type*}

/-- Left-zero addition $x + y = x$. -/
instance instAddSemigroup : AddSemigroup (LeftZeroSemiBrace G) where
  add x _ := x
  add_assoc _ _ _ := rfl

@[simp, grind =] theorem add_def (x y : LeftZeroSemiBrace G) : x + y = x := by rfl

/-- Group structure transported from $G$. -/
instance instGroup [Group G] : Group (LeftZeroSemiBrace G) where
  one := ⟨1⟩
  mul x y := ⟨x.val * y.val⟩
  inv x := ⟨x.val⁻¹⟩
  mul_assoc _ _ _ := congrArg ofVal (mul_assoc _ _ _)
  one_mul _ := congrArg ofVal (one_mul _)
  mul_one _ := congrArg ofVal (mul_one _)
  inv_mul_cancel _ := congrArg ofVal (inv_mul_cancel _)

/-- Left-zero addition on a group forms a left semi-brace. -/
instance instLeftSemiBrace [Group G] : LeftSemiBrace (LeftZeroSemiBrace G) where
  mul_add _ _ _ := rfl

instance instNontrivial [Nontrivial G] : Nontrivial (LeftZeroSemiBrace G) :=
  (equiv G).surjective.nontrivial

@[simp, grind =]
theorem lambdaFun_eq_one [Group G] (a b : LeftZeroSemiBrace G) : lambdaFun a b = 1 :=
  congrArg ofVal (mul_inv_cancel a.val)

@[simp, grind =]
theorem rhoFun_eq_mul [Group G] (b a : LeftZeroSemiBrace G) : rhoFun b a = a * b := by
  rw [rhoFun_apply, add_def, inv_inv]

/-- On any nontrivial group $G$, `LeftZeroSemiBrace G` is not additively left cancellative. -/
theorem not_isLeftCancelAdd [Group G] [Nontrivial G] :
    ¬ IsLeftCancelAdd (LeftZeroSemiBrace G) := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (LeftZeroSemiBrace G)
  exact hxy (@add_left_cancel _ _ h 1 x y rfl)

/-- On any nontrivial group $G$, $\lambda_1 \ne \mathrm{id}$ on `LeftZeroSemiBrace G`. -/
theorem lambdaFun_one_ne_id [Group G] [Nontrivial G] :
    lambdaFun (1 : LeftZeroSemiBrace G) ≠ id := fun h ↦
  not_isLeftCancelAdd (isLeftCancelAdd_iff_lambdaFun_one_eq_id.mpr h)

end Carrier

end LeftZeroSemiBrace

/-! ### 4. Matched pairs and matched products of left semi-braces -/

/-- A **matched pair of left semi-braces** $(S, T, \alpha, \beta)$ consists of group homomorphisms
$\alpha : (T, \cdot) \to \mathrm{Aut}(S, +)$ and $\beta : (S, \cdot) \to \mathrm{Aut}(T, +)$
satisfying the mutual compatibility laws of Catino, Colazzo, and Stefanelli (2020). -/
@[ext]
structure MatchedPair (S T : Type*) [LeftSemiBrace S] [LeftSemiBrace T] where
  /-- Action $\alpha : (T, \cdot) \to \mathrm{Aut}(S, +)$. -/
  alpha : T →* Multiplicative (AddAut S)
  /-- Action $\beta : (S, \cdot) \to \mathrm{Aut}(T, +)$. -/
  beta : S →* Multiplicative (AddAut T)
  /-- Compatibility $\alpha_u(\alpha_u^{-1}(a) \cdot b) = a \cdot \alpha_{\beta_a^{-1}(u)}(b)$. -/
  alpha_mul : ∀ (u : T) (a b : S),
    (alpha u).toAdd ((alpha u).toAdd.symm a * b) = a * (alpha ((beta a).toAdd.symm u)).toAdd b
  /-- Compatibility $\beta_a(\beta_a^{-1}(u) \cdot v) = u \cdot \beta_{\alpha_u^{-1}(a)}(v)$. -/
  beta_mul : ∀ (a : S) (u v : T),
    (beta a).toAdd ((beta a).toAdd.symm u * v) = u * (beta ((alpha u).toAdd.symm a)).toAdd v

namespace MatchedPair

/-- Trivial matched pair of left semi-braces with identity actions $\alpha = 1$, $\beta = 1$. -/
def trivial (S T : Type*) [LeftSemiBrace S] [LeftSemiBrace T] : MatchedPair S T where
  alpha := 1
  beta := 1
  alpha_mul _ _ _ := rfl
  beta_mul _ _ _ := rfl

section Identities

variable {S T : Type*} [LeftSemiBrace S] [LeftSemiBrace T]

instance instInhabited : Inhabited (MatchedPair S T) := ⟨trivial S T⟩

private theorem alpha_one_apply (sys : MatchedPair S T) (a : S) : (sys.alpha 1).toAdd a = a := by
  rw [map_one, toAdd_one, AddAut.zero_apply]

private theorem alpha_one_symm_apply (sys : MatchedPair S T) (a : S) :
    (sys.alpha 1).toAdd.symm a = a := by rw [map_one, toAdd_one]; rfl

private theorem beta_one_symm_apply (sys : MatchedPair S T) (u : T) :
    (sys.beta 1).toAdd.symm u = u := by rw [map_one, toAdd_one]; rfl

private theorem alpha_mul_apply (sys : MatchedPair S T) (u v : T) (a : S) :
    (sys.alpha (u * v)).toAdd a = (sys.alpha u).toAdd ((sys.alpha v).toAdd a) := by
  rw [map_mul, toAdd_mul, AddAut.add_apply]

private theorem beta_mul_symm_apply (sys : MatchedPair S T) (a b : S) (u : T) :
    (sys.beta (a * b)).toAdd.symm u = (sys.beta b).toAdd.symm ((sys.beta a).toAdd.symm u) := by
  apply (sys.beta (a * b)).toAdd.injective
  rw [AddEquiv.apply_symm_apply, map_mul, toAdd_mul, AddAut.add_apply, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]

/-- Every automorphism $\alpha_u$ fixes $1 \in S$. -/
@[simp, grind =]
theorem alpha_one (sys : MatchedPair S T) (u : T) : (sys.alpha u).toAdd 1 = 1 := by
  have h := sys.alpha_mul u 1 1
  rw [mul_one, AddEquiv.apply_symm_apply, beta_one_symm_apply, one_mul] at h
  exact h.symm

/-- Every automorphism $\beta_a$ fixes $1 \in T$. -/
@[simp, grind =]
theorem beta_one (sys : MatchedPair S T) (a : S) : (sys.beta a).toAdd 1 = 1 := by
  have h := sys.beta_mul a 1 1
  rw [mul_one, AddEquiv.apply_symm_apply, alpha_one_symm_apply, one_mul] at h
  exact h.symm

@[simp, grind =]
theorem alpha_symm_one (sys : MatchedPair S T) (u : T) : (sys.alpha u).toAdd.symm 1 = 1 := by
  have h : (sys.alpha u⁻¹).toAdd 1 = (sys.alpha u).toAdd.symm 1 := by rw [map_inv, toAdd_inv]; rfl
  rw [← h, alpha_one]

@[simp, grind =]
theorem beta_symm_one (sys : MatchedPair S T) (a : S) : (sys.beta a).toAdd.symm 1 = 1 := by
  have h : (sys.beta a⁻¹).toAdd 1 = (sys.beta a).toAdd.symm 1 := by rw [map_inv, toAdd_inv]; rfl
  rw [← h, beta_one]

/-- Cocycle form
$\alpha_u(a \cdot b) = \alpha_u(a) \cdot \alpha_{\beta_{\alpha_u(a)}^{-1}(u)}(b)$. -/
theorem alpha_mul_right (sys : MatchedPair S T) (u : T) (a b : S) :
    (sys.alpha u).toAdd (a * b) = (sys.alpha u).toAdd a *
      (sys.alpha ((sys.beta ((sys.alpha u).toAdd a)).toAdd.symm u)).toAdd b := by
  have h := sys.alpha_mul u ((sys.alpha u).toAdd a) b
  rwa [AddEquiv.symm_apply_apply] at h

/-- Cocycle form
$\beta_a(u \cdot v) = \beta_a(u) \cdot \beta_{\alpha_{\beta_a(u)}^{-1}(a)}(v)$. -/
theorem beta_mul_right (sys : MatchedPair S T) (a : S) (u v : T) :
    (sys.beta a).toAdd (u * v) = (sys.beta a).toAdd u *
      (sys.beta ((sys.alpha ((sys.beta a).toAdd u)).toAdd.symm a)).toAdd v := by
  have h := sys.beta_mul a ((sys.beta a).toAdd u) v
  rwa [AddEquiv.symm_apply_apply] at h

/-- Inverse formula $(\alpha_u^{-1}(a))^{-1} = \alpha_{\beta_a^{-1}(u)}^{-1}(a^{-1})$. -/
theorem inv_alpha_symm (sys : MatchedPair S T) (u : T) (a : S) :
    ((sys.alpha u).toAdd.symm a)⁻¹ =
      (sys.alpha ((sys.beta a).toAdd.symm u)).toAdd.symm a⁻¹ := by
  have h := sys.alpha_mul u a ((sys.alpha ((sys.beta a).toAdd.symm u)).toAdd.symm a⁻¹)
  rw [AddEquiv.apply_symm_apply, mul_inv_cancel, ← sys.alpha_one u] at h
  exact mul_eq_one_iff_inv_eq.mp ((sys.alpha u).toAdd.injective h)

/-- Inverse formula $(\beta_a^{-1}(u))^{-1} = \beta_{\alpha_u^{-1}(a)}^{-1}(u^{-1})$. -/
theorem inv_beta_symm (sys : MatchedPair S T) (a : S) (u : T) :
    ((sys.beta a).toAdd.symm u)⁻¹ =
      (sys.beta ((sys.alpha u).toAdd.symm a)).toAdd.symm u⁻¹ := by
  have h := sys.beta_mul a u ((sys.beta ((sys.alpha u).toAdd.symm a)).toAdd.symm u⁻¹)
  rw [AddEquiv.apply_symm_apply, mul_inv_cancel, ← sys.beta_one a] at h
  exact mul_eq_one_iff_inv_eq.mp ((sys.beta a).toAdd.injective h)

/-- Intertwining identity $\lambda_a(\alpha_{\beta_a^{-1}(u)}(b)) =
\alpha_u(\lambda_{\alpha_u^{-1}(a)}(b))$. -/
theorem lambdaFun_comp_alpha (sys : MatchedPair S T) (a b : S) (u : T) :
    lambdaFun a ((sys.alpha ((sys.beta a).toAdd.symm u)).toAdd b) =
      (sys.alpha u).toAdd (lambdaFun ((sys.alpha u).toAdd.symm a) b) := by
  rw [lambdaFun_apply ((sys.alpha u).toAdd.symm a) b, sys.alpha_mul, map_add,
    sys.inv_alpha_symm, AddEquiv.apply_symm_apply, ← lambdaFun_apply]

/-- Symmetric intertwining identity $\lambda_u(\beta_{\alpha_u^{-1}(a)}(v)) =
\beta_a(\lambda_{\beta_a^{-1}(u)}(v))$. -/
theorem lambdaFun_comp_beta (sys : MatchedPair S T) (a : S) (u v : T) :
    lambdaFun u ((sys.beta ((sys.alpha u).toAdd.symm a)).toAdd v) =
      (sys.beta a).toAdd (lambdaFun ((sys.beta a).toAdd.symm u) v) := by
  rw [lambdaFun_apply ((sys.beta a).toAdd.symm u) v, sys.beta_mul, map_add,
    sys.inv_beta_symm, AddEquiv.apply_symm_apply, ← lambdaFun_apply]

/-- Underlying matched pair of multiplicative groups $(S, T)$ induced by `sys`, with
$u \triangleright a = \alpha_u(a)$ and $u \triangleleft a = \beta_{\alpha_u(a)}^{-1}(u)$. -/
def toGroupMatchedPair (sys : MatchedPair S T) : _root_.MatchedPair S T where
  actLeft u a := (sys.alpha u).toAdd a
  actRight u a := (sys.beta ((sys.alpha u).toAdd a)).toAdd.symm u
  one_actLeft := sys.alpha_one_apply
  mul_actLeft := sys.alpha_mul_apply
  actRight_one u := by rw [sys.alpha_one, sys.beta_one_symm_apply]
  actRight_mul u a b := by rw [sys.alpha_mul_right, sys.beta_mul_symm_apply]
  actLeft_mul := sys.alpha_mul_right
  mul_actRight u₁ u₂ a := by
    let y := (sys.alpha u₂).toAdd a
    let x := (sys.alpha u₁).toAdd y
    change (sys.beta ((sys.alpha (u₁ * u₂)).toAdd a)).toAdd.symm (u₁ * u₂) =
      (sys.beta x).toAdd.symm u₁ * (sys.beta y).toAdd.symm u₂
    rw [sys.alpha_mul_apply]
    apply (sys.beta x).toAdd.injective
    rw [AddEquiv.apply_symm_apply, sys.beta_mul x u₁ ((sys.beta y).toAdd.symm u₂)]
    have hy : (sys.alpha u₁).toAdd.symm x = y := AddEquiv.symm_apply_apply _ y
    rw [hy, AddEquiv.apply_symm_apply]

@[simp, grind =]
theorem toGroupMatchedPair_actLeft (sys : MatchedPair S T) (u : T) (a : S) :
    sys.toGroupMatchedPair.actLeft u a = (sys.alpha u).toAdd a := by rfl

@[simp, grind =]
theorem toGroupMatchedPair_actRight (sys : MatchedPair S T) (u : T) (a : S) :
    sys.toGroupMatchedPair.actRight u a =
      (sys.beta ((sys.alpha u).toAdd a)).toAdd.symm u := by rfl

end Identities

end MatchedPair

/-- External **matched product** $S \bowtie T$ associated to a `SemiBrace.MatchedPair`, carrying
componentwise addition and mutual Zappa–Szép multiplication. -/
structure MatchedProduct {S T : Type*} [LeftSemiBrace S] [LeftSemiBrace T]
    (sys : MatchedPair S T) where
  /-- First ($S$-)coordinate. -/
  fst : S
  /-- Second ($T$-)coordinate. -/
  snd : T

namespace MatchedProduct

section SemiBraceOps

variable {S T : Type*} [LeftSemiBrace S] [LeftSemiBrace T]

/-- Coordinatewise extensionality for `MatchedProduct`. -/
@[ext]
theorem ext {sys : MatchedPair S T} {x y : MatchedProduct sys}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp_all

/-- Underlying set equivalence between `MatchedProduct sys` and $S \times T$. -/
def equivProd (sys : MatchedPair S T) : MatchedProduct sys ≃ S × T :=
  ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Componentwise additive semigroup structure on `MatchedProduct sys`. -/
instance instAddSemigroup (sys : MatchedPair S T) : AddSemigroup (MatchedProduct sys) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)

@[simp, grind =]
theorem add_fst {sys : MatchedPair S T} (x y : MatchedProduct sys) :
    (x + y).fst = x.fst + y.fst := by rfl

@[simp, grind =]
theorem add_snd {sys : MatchedPair S T} (x y : MatchedProduct sys) :
    (x + y).snd = x.snd + y.snd := by rfl

/-- Additive left cancellation passes to `MatchedProduct sys`. -/
instance instAddLeftCancelSemigroup (sys : MatchedPair S T) [IsLeftCancelAdd S]
    [IsLeftCancelAdd T] : AddLeftCancelSemigroup (MatchedProduct sys) where
  add_left_cancel _ _ _ h :=
    ext (add_left_cancel (congrArg fst h)) (add_left_cancel (congrArg snd h))

/-- Multiplicative identity $(1, 1)$ of `MatchedProduct sys`. -/
instance instOne (sys : MatchedPair S T) : One (MatchedProduct sys) where one := ⟨1, 1⟩

@[simp, grind =] theorem one_fst {sys : MatchedPair S T} : (1 : MatchedProduct sys).fst = 1 := by
  rfl

@[simp, grind =] theorem one_snd {sys : MatchedPair S T} : (1 : MatchedProduct sys).snd = 1 := by
  rfl

/-- Mutual Zappa–Szép multiplication on `MatchedProduct sys`. -/
instance instMul (sys : MatchedPair S T) : Mul (MatchedProduct sys) where
  mul x y :=
    ⟨x.fst * (sys.alpha ((sys.beta x.fst).toAdd.symm x.snd)).toAdd y.fst,
      x.snd * (sys.beta ((sys.alpha x.snd).toAdd.symm x.fst)).toAdd y.snd⟩

@[simp, grind =]
theorem mul_fst {sys : MatchedPair S T} (x y : MatchedProduct sys) :
    (x * y).fst = x.fst * (sys.alpha ((sys.beta x.fst).toAdd.symm x.snd)).toAdd y.fst := by rfl

@[simp, grind =]
theorem mul_snd {sys : MatchedPair S T} (x y : MatchedProduct sys) :
    (x * y).snd = x.snd * (sys.beta ((sys.alpha x.snd).toAdd.symm x.fst)).toAdd y.snd := by rfl

/-- Multiplicative inverse $(a, u)^{-1} = ((\alpha_u^{-1}(a))^{-1}, (\beta_a^{-1}(u))^{-1})$. -/
instance instInv (sys : MatchedPair S T) : Inv (MatchedProduct sys) where
  inv x := ⟨((sys.alpha x.snd).toAdd.symm x.fst)⁻¹, ((sys.beta x.fst).toAdd.symm x.snd)⁻¹⟩

@[simp, grind =]
theorem inv_fst {sys : MatchedPair S T} (x : MatchedProduct sys) :
    x⁻¹.fst = ((sys.alpha x.snd).toAdd.symm x.fst)⁻¹ := by rfl

@[simp, grind =]
theorem inv_snd {sys : MatchedPair S T} (x : MatchedProduct sys) :
    x⁻¹.snd = ((sys.beta x.fst).toAdd.symm x.snd)⁻¹ := by rfl

/-- Multiplicative isomorphism $(a, u) \mapsto (a, \beta_a^{-1}(u))$ onto
`ZappaSzepProduct sys.toGroupMatchedPair`. -/
def mulEquivZappaSzep (sys : MatchedPair S T) :
    MatchedProduct sys ≃* ZappaSzepProduct sys.toGroupMatchedPair where
  toFun x := ⟨x.fst, (sys.beta x.fst).toAdd.symm x.snd⟩
  invFun z := ⟨z.fst, (sys.beta z.fst).toAdd z.snd⟩
  left_inv _ := ext rfl (AddEquiv.apply_symm_apply _ _)
  right_inv _ := ZappaSzepProduct.ext rfl (AddEquiv.symm_apply_apply _ _)
  map_mul' x y := by
    let k₁ := (sys.beta x.fst).toAdd.symm x.snd
    let k₂ := (sys.beta y.fst).toAdd.symm y.snd
    let d := (sys.alpha k₁).toAdd y.fst
    refine ZappaSzepProduct.ext rfl ?_
    change (sys.beta (x.fst * d)).toAdd.symm
        (x.snd * (sys.beta ((sys.alpha x.snd).toAdd.symm x.fst)).toAdd y.snd) =
      (sys.beta d).toAdd.symm k₁ * k₂
    apply (sys.beta (x.fst * d)).toAdd.injective
    rw [AddEquiv.apply_symm_apply, map_mul sys.beta, toAdd_mul, AddAut.add_apply,
      sys.beta_mul d k₁ k₂]
    have hd : (sys.alpha k₁).toAdd.symm d = y.fst := AddEquiv.symm_apply_apply _ y.fst
    have hk₂ : (sys.beta y.fst).toAdd k₂ = y.snd := AddEquiv.apply_symm_apply _ y.snd
    rw [hd, hk₂, sys.beta_mul x.fst x.snd]

@[simp, grind =]
theorem mulEquivZappaSzep_fst (sys : MatchedPair S T) (x : MatchedProduct sys) :
    (mulEquivZappaSzep sys x).fst = x.fst := by rfl

@[simp, grind =]
theorem mulEquivZappaSzep_snd (sys : MatchedPair S T) (x : MatchedProduct sys) :
    (mulEquivZappaSzep sys x).snd = (sys.beta x.fst).toAdd.symm x.snd := by rfl

/-- Multiplicative group structure on `MatchedProduct sys`. -/
instance instGroup (sys : MatchedPair S T) : Group (MatchedProduct sys) where
  mul_assoc x y z := (mulEquivZappaSzep sys).injective (by simp only [map_mul, mul_assoc])
  one_mul x := ext
    (by rw [mul_fst, one_fst, one_snd, sys.beta_symm_one, map_one, toAdd_one,
          AddAut.zero_apply, one_mul])
    (by rw [mul_snd, one_fst, one_snd, sys.alpha_symm_one, map_one, toAdd_one,
          AddAut.zero_apply, one_mul])
  mul_one x := ext (by simp) (by simp)
  inv_mul_cancel x := by
    let a := x.fst
    let u := x.snd
    let k := (sys.beta a).toAdd.symm u
    let b := (sys.alpha u).toAdd.symm a
    have hbx : (sys.beta x⁻¹.fst).toAdd.symm x⁻¹.snd = u⁻¹ := by
      change (sys.beta b⁻¹).toAdd.symm k⁻¹ = u⁻¹
      rw [sys.inv_alpha_symm u a, ← sys.inv_beta_symm a⁻¹ k, map_inv sys.beta, toAdd_inv]
      exact congrArg Inv.inv (AddEquiv.apply_symm_apply (sys.beta a).toAdd u)
    have hax : (sys.alpha x⁻¹.snd).toAdd.symm x⁻¹.fst = a⁻¹ := by
      change (sys.alpha k⁻¹).toAdd.symm b⁻¹ = a⁻¹
      rw [sys.inv_beta_symm a u, ← sys.inv_alpha_symm u⁻¹ b, map_inv sys.alpha, toAdd_inv]
      exact congrArg Inv.inv (AddEquiv.apply_symm_apply (sys.alpha u).toAdd a)
    refine ext ?_ ?_
    · change b⁻¹ * (sys.alpha ((sys.beta x⁻¹.fst).toAdd.symm x⁻¹.snd)).toAdd a = 1
      rw [hbx, map_inv sys.alpha, toAdd_inv]; exact inv_mul_cancel b
    · change k⁻¹ * (sys.beta ((sys.alpha x⁻¹.snd).toAdd.symm x⁻¹.fst)).toAdd u = 1
      rw [hax, map_inv sys.beta, toAdd_inv]; exact inv_mul_cancel k

/-- Catino–Colazzo–Stefanelli matched product theorem: `MatchedProduct sys` is a left semi-brace.
-/
instance instLeftSemiBrace (sys : MatchedPair S T) : LeftSemiBrace (MatchedProduct sys) where
  mul_add x y z := ext
    (by simp only [add_fst, mul_fst, inv_fst, map_add]
        rw [LeftSemiBrace.mul_add, sys.inv_alpha_symm, AddEquiv.apply_symm_apply])
    (by simp only [add_snd, mul_snd, inv_snd, map_add]
        rw [LeftSemiBrace.mul_add, sys.inv_beta_symm, AddEquiv.apply_symm_apply])

/-- The matched product of additively left cancellative semi-braces is a left cancellative
semi-brace. -/
instance instLeftCancelSemiBrace (sys : MatchedPair S T) [IsLeftCancelAdd S]
    [IsLeftCancelAdd T] : LeftCancelSemiBrace (MatchedProduct sys) where
  mul_add := LeftSemiBrace.mul_add

end SemiBraceOps

/-- Componentwise additive group structure on `MatchedProduct sys` when $S$ and $T$ are skew left
braces. -/
instance instAddGroup {S T : Type*} [SkewLeftBrace S] [SkewLeftBrace T]
    (sys : MatchedPair S T) : AddGroup (MatchedProduct sys) :=
  { instAddSemigroup sys with
    zero := ⟨0, 0⟩
    neg x := ⟨-x.fst, -x.snd⟩
    sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
    nsmul n x := ⟨n • x.fst, n • x.snd⟩
    zsmul z x := ⟨z • x.fst, z • x.snd⟩
    zero_add x := ext (zero_add x.fst) (zero_add x.snd)
    add_zero x := ext (add_zero x.fst) (add_zero x.snd)
    neg_add_cancel x := ext (neg_add_cancel x.fst) (neg_add_cancel x.snd)
    sub_eq_add_neg x y := ext (sub_eq_add_neg x.fst y.fst) (sub_eq_add_neg x.snd y.snd)
    nsmul_zero x := ext (zero_nsmul x.fst) (zero_nsmul x.snd)
    nsmul_succ n x := ext (succ_nsmul x.fst n) (succ_nsmul x.snd n)
    zsmul_zero' x := ext (zero_zsmul x.fst) (zero_zsmul x.snd)
    zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.fst) (SubNegMonoid.zsmul_succ' n x.snd)
    zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.fst) (SubNegMonoid.zsmul_neg' n x.snd) }

/-- When $S$ and $T$ are skew left braces, their semi-brace matched product is a skew left
brace. -/
instance instSkewLeftBrace {S T : Type*} [SkewLeftBrace S] [SkewLeftBrace T]
    (sys : MatchedPair S T) : SkewLeftBrace (MatchedProduct sys) :=
  toSkewLeftBraceOfAddGroup (MatchedProduct sys) LeftSemiBrace.mul_add

/-- Componentwise abelian additive group structure on `MatchedProduct sys` when $S$ and $T$ are
classical left braces. -/
instance instAddCommGroup {S T : Type*} [LeftBrace S] [LeftBrace T]
    (sys : MatchedPair S T) : AddCommGroup (MatchedProduct sys) :=
  { instAddGroup sys with
    add_comm := fun x y ↦ ext (add_comm x.fst y.fst) (add_comm x.snd y.snd) }

/-- When $S$ and $T$ are classical left braces, their semi-brace matched product is a left
brace. -/
instance instLeftBrace {S T : Type*} [LeftBrace S] [LeftBrace T]
    (sys : MatchedPair S T) : LeftBrace (MatchedProduct sys) where
  mul_add_add_self a b c := by
    rw [SkewLeftBrace.mul_add, sub_eq_add_neg, add_assoc, add_comm (a * c) a, ← add_assoc,
      neg_add_cancel_right]

end MatchedProduct

end SemiBrace
