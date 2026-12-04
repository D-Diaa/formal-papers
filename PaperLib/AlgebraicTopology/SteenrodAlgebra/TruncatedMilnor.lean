module

public import Mathlib.Data.ZMod.Defs

/-!
# Truncated Milnor Polynomial Hopf Duals, Frobenius Nilpotence, and Non-Cocommutativity

This module formalizes the three-variable polynomial and six-variable tensor-square coefficient
models for the truncated Milnor polynomial Hopf algebra quotients
$P(3, 2, 1) = \mathbb{F}_2[\xi_1, \xi_2, \xi_3]/(\xi_1^8, \xi_2^4, \xi_3^2)$ and
$P(3, 2) = \mathbb{F}_2[\xi_1, \xi_2]/(\xi_1^8, \xi_2^4)$ alongside the non-Hopf quotient
$\mathbb{F}_2[\xi_1, \xi_3]/(\xi_1^8, \xi_3^2)$, proving the algebraic Frobenius power formulas
$(\psi(\xi_i))^{2^k} = \psi(\xi_i^{2^k})$ for iterated multiplication on the tensor square,
nilpotence $\psi(\xi_1)^8 = 0$, $\psi(\xi_2)^4 = 0$, $\psi(\xi_3)^2 = 0$ modulo
$(\xi_1^8, \xi_2^4, \xi_3^2)$, cocommutativity of $\psi(\xi_1)$ and non-cocommutativity of
$\psi(\xi_2)$ and $\psi(\xi_3)$, and the top-class coproduct identities and counterexamples over
both `Bool` and $\mathbb{Z}/2\mathbb{Z}$.

## Main declarations

- `AlgebraicTopology.boolToZMod2`, `AlgebraicTopology.shiftPB`, `AlgebraicTopology.onePB`,
  `AlgebraicTopology.mulChi1B`, `AlgebraicTopology.mulChi2B`, `AlgebraicTopology.mulChi3B`,
  `AlgebraicTopology.chiMonB`, `AlgebraicTopology.chiMonZMod`, `AlgebraicTopology.TensorB`,
  `AlgebraicTopology.addTB`, `AlgebraicTopology.shiftTB`, `AlgebraicTopology.oneTB`,
  `AlgebraicTopology.mulPsi1Pow2B`, `AlgebraicTopology.mulPsi2Pow2B`,
  `AlgebraicTopology.mulPsi3Pow2B`, `AlgebraicTopology.mulPsi1B`, `AlgebraicTopology.mulPsi2B`,
  `AlgebraicTopology.mulPsi3B`, `AlgebraicTopology.psiMonB`, `AlgebraicTopology.psiMonZMod`,
  `AlgebraicTopology.VanishesOn321`, `AlgebraicTopology.psi1TopB`, `AlgebraicTopology.rhsLeftB`,
  `AlgebraicTopology.rhsRightB`, `AlgebraicTopology.rhsLeftZMod`,
  `AlgebraicTopology.rhsRightZMod`: polynomial and tensor-square coefficient models over `Bool` and
  `ZMod 2`, conjugate monomial operators, truncation predicate, and iterated Milnor coproduct
  evaluation on $\xi_1^{r_1} \xi_2^{r_2} \xi_3^{r_3}$.
- `AlgebraicTopology.mulPsi1B_iterate_two_pow`, `AlgebraicTopology.mulPsi2B_iterate_two_pow`,
  `AlgebraicTopology.mulPsi3B_iterate_two_pow`, `AlgebraicTopology.mulPsi1B_pow_eight`,
  `AlgebraicTopology.mulPsi2B_pow_four`, `AlgebraicTopology.mulPsi3B_pow_two`,
  `AlgebraicTopology.psiMonB_eq_false_of_ge`, `AlgebraicTopology.psiMonZMod_eq_zero_of_ge`,
  `AlgebraicTopology.psiMonB_100_eq_swap`, `AlgebraicTopology.psiMonB_010_ne_swap`,
  `AlgebraicTopology.psiMonB_001_ne_swap`, `AlgebraicTopology.psiMonZMod_010_ne_swap`,
  `AlgebraicTopology.psiMonZMod_001_ne_swap`: Frobenius power identities for iterated
  multiplication, nilpotence modulo $(\xi_1^8, \xi_2^4, \xi_3^2)$, cocommutativity of
  $\psi(\xi_1)$, and non-cocommutativity of $\psi(\xi_2)$ and $\psi(\xi_3)$.
- `AlgebraicTopology.top_coproduct_left_321`, `AlgebraicTopology.top_coproduct_right_321`,
  `AlgebraicTopology.top_coproduct_left_320`, `AlgebraicTopology.top_coproduct_right_320`,
  `AlgebraicTopology.not_top_coproduct_left_301`, `AlgebraicTopology.not_top_coproduct_right_301`,
  `AlgebraicTopology.top_coproduct_left_zmod_321`, `AlgebraicTopology.top_coproduct_right_zmod_321`,
  `AlgebraicTopology.top_coproduct_left_zmod_320`, `AlgebraicTopology.top_coproduct_right_zmod_320`,
  `AlgebraicTopology.not_top_coproduct_left_zmod_301`,
  `AlgebraicTopology.not_top_coproduct_right_zmod_301`: top-class coproduct formulas for $(3, 2, 1)$
  and $(3, 2)$ and their failure for $(3, 0, 1)$.
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### 1. Truncated polynomial/tensor-square models and Frobenius nilpotence -/

section TruncatedMilnorCoefficientModels

/-- Embedding $\iota : \{\mathrm{false}, \mathrm{true}\} \to \mathbb{Z}/2\mathbb{Z}$ from `Bool`
into `ZMod 2` sending `true` to $1$ and `false` to $0$. -/
def boolToZMod2 (b : Bool) : ZMod 2 := cond b 1 0

/-- Definitional unfolding of `AlgebraicTopology.boolToZMod2`. -/
theorem boolToZMod2_def (b : Bool) : boolToZMod2 b = cond b 1 0 := rfl

/-- Evaluation of `AlgebraicTopology.boolToZMod2` on `false`. -/
@[simp, grind =] theorem boolToZMod2_false : boolToZMod2 false = 0 := rfl

/-- Evaluation of `AlgebraicTopology.boolToZMod2` on `true`. -/
@[simp, grind =] theorem boolToZMod2_true : boolToZMod2 true = 1 := rfl

/-- Injectivity of `AlgebraicTopology.boolToZMod2`. -/
theorem boolToZMod2_injective : Function.Injective boolToZMod2 := by
  intro b₁ b₂ h; revert b₁ b₂ h; decide

/-- Shift a three-variable `Bool`-valued polynomial coefficient function
$f : \mathbb{N}^3 \to \{\mathrm{false}, \mathrm{true}\}$ by multiplying by the monomial
$\xi_1^{m_1} \xi_2^{m_2} \xi_3^{m_3}$. -/
def shiftPB (m₁ m₂ m₃ : ℕ) (f : ℕ → ℕ → ℕ → Bool) (a₁ a₂ a₃ : ℕ) :
    Bool :=
  if m₃ ≤ a₃ && m₂ ≤ a₂ && m₁ ≤ a₁ then
    f (a₁ - m₁) (a₂ - m₂) (a₃ - m₃)
  else false

/-- Definitional unfolding of `AlgebraicTopology.shiftPB`. -/
theorem shiftPB_def (m₁ m₂ m₃ : ℕ) (f : ℕ → ℕ → ℕ → Bool)
    (a₁ a₂ a₃ : ℕ) :
    shiftPB m₁ m₂ m₃ f a₁ a₂ a₃ =
      if m₃ ≤ a₃ && m₂ ≤ a₂ && m₁ ≤ a₁ then
        f (a₁ - m₁) (a₂ - m₂) (a₃ - m₃)
      else false := rfl

/-- Shifting by the zero exponent triple $(0, 0, 0)$ leaves any polynomial coefficient function
unchanged. -/
@[simp, grind =] theorem shiftPB_zero (f : ℕ → ℕ → ℕ → Bool) : shiftPB 0 0 0 f = f := by
  funext a₁ a₂ a₃; simp [shiftPB]

/-- Composition of two polynomial shift operators adds their exponent triples. -/
theorem shiftPB_comp (m₁ m₂ m₃ m₁' m₂' m₃' : ℕ) (f : ℕ → ℕ → ℕ → Bool) :
    shiftPB m₁ m₂ m₃ (shiftPB m₁' m₂' m₃' f) =
      shiftPB (m₁ + m₁') (m₂ + m₂') (m₃ + m₃') f := by
  funext a₁ a₂ a₃; dsimp [shiftPB]
  split_ifs <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.sub_sub] at * <;> omega

/-- The multiplicative unit polynomial $1 = \xi(0, 0, 0)$ in $\mathbb{F}_2[\xi_1, \xi_2, \xi_3]$. -/
def onePB (a₁ a₂ a₃ : ℕ) : Bool := a₃ == 0 && a₂ == 0 && a₁ == 0

/-- Definitional unfolding of `AlgebraicTopology.onePB`. -/
theorem onePB_def (a₁ a₂ a₃ : ℕ) :
    onePB a₁ a₂ a₃ = (a₃ == 0 && a₂ == 0 && a₁ == 0) := rfl

/-- The constant term $(0, 0, 0)$ of `AlgebraicTopology.onePB` is `true`. -/
@[simp, grind =] theorem onePB_zero : onePB 0 0 0 = true := rfl

/-- Multiply a polynomial coefficient function by $\chi(\xi_1) = \xi_1$. -/
def mulChi1B (f : ℕ → ℕ → ℕ → Bool) (a₁ a₂ a₃ : ℕ) : Bool :=
  shiftPB 1 0 0 f a₁ a₂ a₃

/-- Definitional unfolding of `AlgebraicTopology.mulChi1B`. -/
theorem mulChi1B_def (f : ℕ → ℕ → ℕ → Bool) (a₁ a₂ a₃ : ℕ) :
    mulChi1B f a₁ a₂ a₃ = shiftPB 1 0 0 f a₁ a₂ a₃ := rfl

/-- Iterating `AlgebraicTopology.mulChi1B` $r_1$ times shifts the first exponent by $r_1$. -/
theorem mulChi1B_iterate (r₁ : ℕ) (f : ℕ → ℕ → ℕ → Bool) :
    (mulChi1B^[r₁]) f = shiftPB r₁ 0 0 f := by
  induction r₁ generalizing f with
  | zero => exact (shiftPB_zero f).symm
  | succ r₁ ih =>
    have hm : mulChi1B f = shiftPB 1 0 0 f := rfl
    rw [Function.iterate_succ_apply, ih (mulChi1B f), hm, shiftPB_comp, Nat.add_zero]

/-- Multiply a polynomial coefficient function by
$\chi(\xi_2) = \xi_2 + \xi_1^2 \chi(\xi_1) = \xi_2 + \xi_1^3$. -/
def mulChi2B (f : ℕ → ℕ → ℕ → Bool) (a₁ a₂ a₃ : ℕ) : Bool :=
  bne (shiftPB 0 1 0 f a₁ a₂ a₃) (shiftPB 2 0 0 (mulChi1B f) a₁ a₂ a₃)

/-- Definitional unfolding of `AlgebraicTopology.mulChi2B`. -/
theorem mulChi2B_def (f : ℕ → ℕ → ℕ → Bool) (a₁ a₂ a₃ : ℕ) :
    mulChi2B f a₁ a₂ a₃ =
      bne (shiftPB 0 1 0 f a₁ a₂ a₃) (shiftPB 2 0 0 (mulChi1B f) a₁ a₂ a₃) := rfl

/-- Multiply a polynomial coefficient function by
$\chi(\xi_3) = \xi_3 + \xi_2^2 \chi(\xi_1) + \xi_1^4 \chi(\xi_2)$. -/
def mulChi3B (f : ℕ → ℕ → ℕ → Bool) (a₁ a₂ a₃ : ℕ) : Bool :=
  bne (shiftPB 0 0 1 f a₁ a₂ a₃)
    (bne (shiftPB 0 2 0 (mulChi1B f) a₁ a₂ a₃) (shiftPB 4 0 0 (mulChi2B f) a₁ a₂ a₃))

/-- Definitional unfolding of `AlgebraicTopology.mulChi3B`. -/
theorem mulChi3B_def (f : ℕ → ℕ → ℕ → Bool) (a₁ a₂ a₃ : ℕ) :
    mulChi3B f a₁ a₂ a₃ =
      bne (shiftPB 0 0 1 f a₁ a₂ a₃)
        (bne (shiftPB 0 2 0 (mulChi1B f) a₁ a₂ a₃)
          (shiftPB 4 0 0 (mulChi2B f) a₁ a₂ a₃)) := rfl

/-- The Milnor antipode $\chi(\xi(r_1, r_2, r_3)) = \chi(\xi_1)^{r_1} \chi(\xi_2)^{r_2}
\chi(\xi_3)^{r_3}$ evaluated via `Function.iterate` at the monomial $\xi(a_1, a_2, a_3)$. -/
def chiMonB (r₁ r₂ r₃ : ℕ) : ℕ → ℕ → ℕ → Bool :=
  (mulChi1B^[r₁]) ((mulChi2B^[r₂]) ((mulChi3B^[r₃]) onePB))

/-- Definitional unfolding of `AlgebraicTopology.chiMonB`. -/
theorem chiMonB_def (r₁ r₂ r₃ : ℕ) :
    chiMonB r₁ r₂ r₃ = (mulChi1B^[r₁]) ((mulChi2B^[r₂]) ((mulChi3B^[r₃]) onePB)) := rfl

/-- At exponent triple $(0, 0, 0)$, `AlgebraicTopology.chiMonB` evaluates to `onePB`. -/
@[simp, grind =] theorem chiMonB_zero : chiMonB 0 0 0 = onePB := rfl

private lemma chiMonB_zero_eq_closed {r₂ a₁ a₂ a₃ : ℕ}
    (hr₂ : r₂ < 4) (ha₁ : a₁ < 8) (ha₂ : a₂ < 4) (ha₃ : a₃ < 2) :
    (mulChi2B^[r₂]) onePB a₁ a₂ a₃ =
      (a₃ == 0 && decide (a₂ ≤ r₂) && a₁ == 3 * (r₂ - a₂) &&
        !(r₂ == 2 && a₂ == 1)) := by
  rcases (by omega : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3) with rfl | rfl | rfl | rfl <;>
    · simp only [Function.iterate_zero, Function.iterate_succ_apply, id_eq]
      revert a₃ ha₃; revert a₂ ha₂; revert a₁ ha₁; decide

private lemma chiMonB_one_eq_closed {r₂ a₁ a₂ a₃ : ℕ}
    (hr₂ : r₂ < 4) (ha₁ : a₁ < 8) (ha₂ : a₂ < 4) (ha₃ : a₃ < 2) :
    (mulChi2B^[r₂]) (mulChi3B onePB) a₁ a₂ a₃ =
      (if a₃ == 1 then
        decide (a₂ ≤ r₂) && a₁ == 3 * (r₂ - a₂) && !(r₂ == 2 && a₂ == 1)
      else if r₂ == 0 then decide (a₂ < 3) && a₁ + 3 * a₂ == 7
      else a₂ == 3 && a₁ + 2 == 3 * r₂) := by
  rcases (by omega : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3) with rfl | rfl | rfl | rfl <;>
    · simp only [Function.iterate_zero, Function.iterate_succ_apply, id_eq]
      revert a₃ ha₃; revert a₂ ha₂; revert a₁ ha₁; decide

private lemma chiMonB_eq_closed {r₁ r₂ r₃ a₁ a₂ a₃ : ℕ}
    (hr₂ : r₂ < 4) (hr₃ : r₃ < 2) (ha₁ : a₁ < 8) (ha₂ : a₂ < 4) (ha₃ : a₃ < 2) :
    chiMonB r₁ r₂ r₃ a₁ a₂ a₃ =
      (decide (r₁ ≤ a₁) &&
        if r₃ == 0 then
          a₃ == 0 && decide (a₂ ≤ r₂) && a₁ - r₁ == 3 * (r₂ - a₂) &&
            !(r₂ == 2 && a₂ == 1)
        else if a₃ == 1 then
          decide (a₂ ≤ r₂) && a₁ - r₁ == 3 * (r₂ - a₂) && !(r₂ == 2 && a₂ == 1)
        else if r₂ == 0 then decide (a₂ < 3) && (a₁ - r₁) + 3 * a₂ == 7
        else a₂ == 3 && (a₁ - r₁) + 2 == 3 * r₂) := by
  rw [chiMonB, mulChi1B_iterate, shiftPB]
  by_cases hr₁ : r₁ ≤ a₁
  · have hx₁ : a₁ - r₁ < 8 := by omega
    rcases (by omega : r₃ = 0 ∨ r₃ = 1) with rfl | rfl
    · simp only [Function.iterate_zero, id_eq, Nat.zero_le, decide_true, hr₁, Bool.and_self,
        ↓reduceIte, beq_self_eq_true, Bool.true_and, Nat.sub_zero]
      exact chiMonB_zero_eq_closed hr₂ hx₁ ha₂ ha₃
    · have h10 : ((1 : ℕ) == 0) = false := rfl
      simp only [Function.iterate_one, Nat.zero_le, decide_true, hr₁, Bool.and_self, ↓reduceIte,
        h10, Bool.false_eq_true, Bool.true_and, Nat.sub_zero]
      exact chiMonB_one_eq_closed hr₂ hx₁ ha₂ ha₃
  · simp [hr₁]

/-- The $\mathbb{Z}/2\mathbb{Z}$-valued coefficient (`ZMod 2`) of $\xi(a_1, a_2, a_3)$ in
$\chi(\xi(r_1, r_2, r_3))$. -/
def chiMonZMod (r₁ r₂ r₃ a₁ a₂ a₃ : ℕ) : ZMod 2 :=
  boolToZMod2 (chiMonB r₁ r₂ r₃ a₁ a₂ a₃)

/-- Definitional unfolding of `AlgebraicTopology.chiMonZMod`. -/
theorem chiMonZMod_def (r₁ r₂ r₃ a₁ a₂ a₃ : ℕ) :
    chiMonZMod r₁ r₂ r₃ a₁ a₂ a₃ =
      boolToZMod2 (chiMonB r₁ r₂ r₃ a₁ a₂ a₃) := rfl

/-- Six-variable `Bool`-valued tensor-square coefficient functions
$\mathbb{N}^6 \to \{\mathrm{false}, \mathrm{true}\}$ representing elements of
$\mathbb{F}_2[\xi_1, \xi_2, \xi_3] \otimes \mathbb{F}_2[\xi_1, \xi_2, \xi_3]$. -/
abbrev TensorB : Type := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

/-- Pointwise $\mathbb{F}_2$-addition (Boolean exclusive-or `bne`) of two tensor coefficient
functions. -/
def addTB (F G : TensorB) (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) : Bool :=
  bne (F a₁ a₂ a₃ b₁ b₂ b₃) (G a₁ a₂ a₃ b₁ b₂ b₃)

/-- Definitional unfolding of `AlgebraicTopology.addTB`. -/
theorem addTB_def (F G : TensorB) (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) :
    addTB F G a₁ a₂ a₃ b₁ b₂ b₃ =
      bne (F a₁ a₂ a₃ b₁ b₂ b₃) (G a₁ a₂ a₃ b₁ b₂ b₃) := rfl

/-- Pointwise $\mathbb{F}_2$-addition of any tensor with itself vanishes identically. -/
@[simp, grind =] theorem addTB_self (F : TensorB) : addTB F F = fun _ _ _ _ _ _ ↦ false := by
  funext a₁ a₂ a₃ b₁ b₂ b₃; simp [addTB]

/-- Shift a six-variable tensor coefficient function $F \in \mathcal{T}$ by multiplying by the pure
tensor $\xi(m_1, m_2, m_3) \otimes \xi(n_1, n_2, n_3)$. -/
def shiftTB (m₁ m₂ m₃ n₁ n₂ n₃ : ℕ) (F : TensorB)
    (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) : Bool :=
  if m₃ ≤ a₃ && n₃ ≤ b₃ && m₂ ≤ a₂ && n₂ ≤ b₂ && m₁ ≤ a₁ &&
      n₁ ≤ b₁ then
    F (a₁ - m₁) (a₂ - m₂) (a₃ - m₃) (b₁ - n₁) (b₂ - n₂) (b₃ - n₃)
  else false

/-- Definitional unfolding of `AlgebraicTopology.shiftTB`. -/
theorem shiftTB_def (m₁ m₂ m₃ n₁ n₂ n₃ : ℕ) (F : TensorB)
    (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) :
    shiftTB m₁ m₂ m₃ n₁ n₂ n₃ F a₁ a₂ a₃ b₁ b₂ b₃ =
      if m₃ ≤ a₃ && n₃ ≤ b₃ && m₂ ≤ a₂ && n₂ ≤ b₂ && m₁ ≤ a₁ &&
          n₁ ≤ b₁ then
        F (a₁ - m₁) (a₂ - m₂) (a₃ - m₃) (b₁ - n₁) (b₂ - n₂) (b₃ - n₃)
      else false := rfl

/-- Shifting by the zero exponent sextuple $(0, 0, 0, 0, 0, 0)$ leaves any tensor unchanged. -/
@[simp, grind =] theorem shiftTB_zero (F : TensorB) : shiftTB 0 0 0 0 0 0 F = F := by
  funext a₁ a₂ a₃ b₁ b₂ b₃; simp [shiftTB]

/-- Composition of two pure-tensor shift operators adds their exponent vectors. -/
theorem shiftTB_comp (m₁ m₂ m₃ n₁ n₂ n₃ m₁' m₂' m₃' n₁' n₂' n₃' : ℕ)
    (F : TensorB) :
    shiftTB m₁ m₂ m₃ n₁ n₂ n₃ (shiftTB m₁' m₂' m₃' n₁' n₂' n₃' F) =
      shiftTB (m₁ + m₁') (m₂ + m₂') (m₃ + m₃')
        (n₁ + n₁') (n₂ + n₂') (n₃ + n₃') F := by
  funext a₁ a₂ a₃ b₁ b₂ b₃; dsimp [shiftTB]
  split_ifs <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.sub_sub] at * <;> omega

/-- Pure-tensor shift operators preserve $\mathbb{F}_2$-addition `AlgebraicTopology.addTB`. -/
theorem shiftTB_add (m₁ m₂ m₃ n₁ n₂ n₃ : ℕ) (F G : TensorB) :
    shiftTB m₁ m₂ m₃ n₁ n₂ n₃ (addTB F G) =
      addTB (shiftTB m₁ m₂ m₃ n₁ n₂ n₃ F)
        (shiftTB m₁ m₂ m₃ n₁ n₂ n₃ G) := by
  funext a₁ a₂ a₃ b₁ b₂ b₃; dsimp [shiftTB, addTB]; split_ifs <;> rfl

/-- The multiplicative unit $1 \otimes 1$ in the tensor square of
$\mathbb{F}_2[\xi_1, \xi_2, \xi_3]$. -/
def oneTB (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) : Bool :=
  a₃ == 0 && b₃ == 0 && a₂ == 0 && b₂ == 0 && a₁ == 0 && b₁ == 0

/-- Definitional unfolding of `AlgebraicTopology.oneTB`. -/
theorem oneTB_def (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) :
    oneTB a₁ a₂ a₃ b₁ b₂ b₃ =
      (a₃ == 0 && b₃ == 0 && a₂ == 0 && b₂ == 0 && a₁ == 0 && b₁ == 0) := rfl

/-- The $(0, 0, 0, 0, 0, 0)$ entry of `AlgebraicTopology.oneTB` is `true`. -/
@[simp, grind =] theorem oneTB_zero : oneTB 0 0 0 0 0 0 = true := rfl

/-- Multiply a tensor by $\psi(\xi_1)^{2^k} = \xi_1^{2^k} \otimes 1 + 1 \otimes \xi_1^{2^k}$. -/
def mulPsi1Pow2B (k : ℕ) (F : TensorB) : TensorB :=
  addTB (shiftTB (2 ^ k) 0 0 0 0 0 F) (shiftTB 0 0 0 (2 ^ k) 0 0 F)

/-- Definitional unfolding of `AlgebraicTopology.mulPsi1Pow2B`. -/
theorem mulPsi1Pow2B_def (k : ℕ) (F : TensorB) :
    mulPsi1Pow2B k F = addTB (shiftTB (2 ^ k) 0 0 0 0 0 F) (shiftTB 0 0 0 (2 ^ k) 0 0 F) := rfl

/-- Multiply a tensor by
$\psi(\xi_2)^{2^k} = \xi_2^{2^k} \otimes 1 + \xi_1^{2^{k+1}} \otimes \xi_1^{2^k} +
1 \otimes \xi_2^{2^k}$. -/
def mulPsi2Pow2B (k : ℕ) (F : TensorB) : TensorB :=
  addTB (addTB (shiftTB 0 (2 ^ k) 0 0 0 0 F) (shiftTB (2 ^ (k + 1)) 0 0 (2 ^ k) 0 0 F))
        (shiftTB 0 0 0 0 (2 ^ k) 0 F)

/-- Definitional unfolding of `AlgebraicTopology.mulPsi2Pow2B`. -/
theorem mulPsi2Pow2B_def (k : ℕ) (F : TensorB) :
    mulPsi2Pow2B k F =
      addTB (addTB (shiftTB 0 (2 ^ k) 0 0 0 0 F) (shiftTB (2 ^ (k + 1)) 0 0 (2 ^ k) 0 0 F))
        (shiftTB 0 0 0 0 (2 ^ k) 0 F) := rfl

/-- Multiply a tensor by
$\psi(\xi_3)^{2^k} = \xi_3^{2^k} \otimes 1 + \xi_2^{2^{k+1}} \otimes \xi_1^{2^k} +
\xi_1^{2^{k+2}} \otimes \xi_2^{2^k} + 1 \otimes \xi_3^{2^k}$. -/
def mulPsi3Pow2B (k : ℕ) (F : TensorB) : TensorB :=
  addTB (addTB (shiftTB 0 0 (2 ^ k) 0 0 0 F) (shiftTB 0 (2 ^ (k + 1)) 0 (2 ^ k) 0 0 F))
        (addTB (shiftTB (2 ^ (k + 2)) 0 0 0 (2 ^ k) 0 F) (shiftTB 0 0 0 0 0 (2 ^ k) F))

/-- Definitional unfolding of `AlgebraicTopology.mulPsi3Pow2B`. -/
theorem mulPsi3Pow2B_def (k : ℕ) (F : TensorB) :
    mulPsi3Pow2B k F =
      addTB (addTB (shiftTB 0 0 (2 ^ k) 0 0 0 F) (shiftTB 0 (2 ^ (k + 1)) 0 (2 ^ k) 0 0 F))
        (addTB (shiftTB (2 ^ (k + 2)) 0 0 0 (2 ^ k) 0 F) (shiftTB 0 0 0 0 0 (2 ^ k) F)) := rfl

/-- Single-step multiplication by $\psi(\xi_1) = \xi_1 \otimes 1 + 1 \otimes \xi_1$. -/
abbrev mulPsi1B : TensorB → TensorB := mulPsi1Pow2B 0

/-- Single-step multiplication by $\psi(\xi_2) = \xi_2 \otimes 1 + \xi_1^2 \otimes \xi_1 +
1 \otimes \xi_2$. -/
abbrev mulPsi2B : TensorB → TensorB := mulPsi2Pow2B 0

/-- Single-step multiplication by $\psi(\xi_3) = \xi_3 \otimes 1 + \xi_2^2 \otimes \xi_1 +
\xi_1^4 \otimes \xi_2 + 1 \otimes \xi_3$. -/
abbrev mulPsi3B : TensorB → TensorB := mulPsi3Pow2B 0

/-- The Milnor coproduct $\psi(\xi(r_1, r_2, r_3)) = \psi(\xi_3)^{r_3} \psi(\xi_2)^{r_2}
\psi(\xi_1)^{r_1}(1 \otimes 1)$ evaluated via `Function.iterate` for all
$(r_1, r_2, r_3) \in \mathbb{N}^3$. -/
def psiMonB (r₁ r₂ r₃ : ℕ) : TensorB :=
  (mulPsi3B^[r₃]) ((mulPsi2B^[r₂]) ((mulPsi1B^[r₁]) oneTB))

/-- Definitional unfolding of `AlgebraicTopology.psiMonB`. -/
theorem psiMonB_def (r₁ r₂ r₃ : ℕ) :
    psiMonB r₁ r₂ r₃ = (mulPsi3B^[r₃]) ((mulPsi2B^[r₂]) ((mulPsi1B^[r₁]) oneTB)) := rfl

/-- At exponent triple $(0, 0, 0)$, `AlgebraicTopology.psiMonB` evaluates to `oneTB`. -/
@[simp, grind =] theorem psiMonB_zero : psiMonB 0 0 0 = oneTB := rfl

/-- The $\mathbb{Z}/2\mathbb{Z}$-valued coefficient (`ZMod 2`) of
$\xi(a_1, a_2, a_3) \otimes \xi(b_1, b_2, b_3)$ in $\psi(\xi(r_1, r_2, r_3))$. -/
def psiMonZMod (r₁ r₂ r₃ a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) : ZMod 2 :=
  boolToZMod2 (psiMonB r₁ r₂ r₃ a₁ a₂ a₃ b₁ b₂ b₃)

/-- Definitional unfolding of `AlgebraicTopology.psiMonZMod`. -/
theorem psiMonZMod_def (r₁ r₂ r₃ a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) :
    psiMonZMod r₁ r₂ r₃ a₁ a₂ a₃ b₁ b₂ b₃ =
      boolToZMod2 (psiMonB r₁ r₂ r₃ a₁ a₂ a₃ b₁ b₂ b₃) := rfl

/-- Squaring `AlgebraicTopology.mulPsi1Pow2B` at exponent $k$ increments the Frobenius exponent
$k \mapsto k + 1$. -/
theorem mulPsi1Pow2B_sq (k : ℕ) (F : TensorB) :
    mulPsi1Pow2B k (mulPsi1Pow2B k F) = mulPsi1Pow2B (k + 1) F := by
  have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by omega
  simp only [mulPsi1Pow2B, shiftTB_add, shiftTB_comp, Nat.add_zero, Nat.zero_add, h2]
  funext a₁ a₂ a₃ b₁ b₂ b₃; dsimp [addTB]
  generalize shiftTB (2 ^ (k + 1)) 0 0 0 0 0 F a₁ a₂ a₃ b₁ b₂ b₃ = x₁
  generalize shiftTB (2 ^ k) 0 0 (2 ^ k) 0 0 F a₁ a₂ a₃ b₁ b₂ b₃ = x₂
  generalize shiftTB 0 0 0 (2 ^ (k + 1)) 0 0 F a₁ a₂ a₃ b₁ b₂ b₃ = x₃
  revert x₁ x₂ x₃; decide

/-- Squaring `AlgebraicTopology.mulPsi2Pow2B` at exponent $k$ increments the Frobenius exponent
$k \mapsto k + 1$. -/
theorem mulPsi2Pow2B_sq (k : ℕ) (F : TensorB) :
    mulPsi2Pow2B k (mulPsi2Pow2B k F) = mulPsi2Pow2B (k + 1) F := by
  have h2 : ∀ n, 2 ^ n + 2 ^ n = 2 ^ (n + 1) := fun _ ↦ by omega
  simp only [mulPsi2Pow2B, shiftTB_add, shiftTB_comp, Nat.add_zero, Nat.zero_add, h2]
  funext a₁ a₂ a₃ b₁ b₂ b₃; dsimp [addTB]
  generalize shiftTB 0 (2 ^ (k + 1)) 0 0 0 0 F a₁ a₂ a₃ b₁ b₂ b₃ = x₁
  generalize shiftTB (2 ^ (k + 1)) (2 ^ k) 0 (2 ^ k) 0 0 F a₁ a₂ a₃ b₁ b₂ b₃ = x₂
  generalize shiftTB 0 (2 ^ k) 0 0 (2 ^ k) 0 F a₁ a₂ a₃ b₁ b₂ b₃ = x₃
  generalize shiftTB (2 ^ (k + 2)) 0 0 (2 ^ (k + 1)) 0 0 F a₁ a₂ a₃ b₁ b₂ b₃ = x₄
  generalize shiftTB (2 ^ (k + 1)) 0 0 (2 ^ k) (2 ^ k) 0 F a₁ a₂ a₃ b₁ b₂ b₃ = x₅
  generalize shiftTB 0 0 0 0 (2 ^ (k + 1)) 0 F a₁ a₂ a₃ b₁ b₂ b₃ = x₆
  revert x₁ x₂ x₃ x₄ x₅ x₆; decide

/-- Squaring `AlgebraicTopology.mulPsi3Pow2B` at exponent $k$ increments the Frobenius exponent
$k \mapsto k + 1$. -/
theorem mulPsi3Pow2B_sq (k : ℕ) (F : TensorB) :
    mulPsi3Pow2B k (mulPsi3Pow2B k F) = mulPsi3Pow2B (k + 1) F := by
  have h2 : ∀ n, 2 ^ n + 2 ^ n = 2 ^ (n + 1) := fun _ ↦ by omega
  simp only [mulPsi3Pow2B, shiftTB_add, shiftTB_comp, Nat.add_zero, Nat.zero_add, h2]
  funext a₁ a₂ a₃ b₁ b₂ b₃; dsimp [addTB]
  generalize shiftTB 0 0 (2 ^ (k + 1)) 0 0 0 F a₁ a₂ a₃ b₁ b₂ b₃ = x₁
  generalize shiftTB 0 (2 ^ (k + 1)) (2 ^ k) (2 ^ k) 0 0 F a₁ a₂ a₃ b₁ b₂ b₃ = x₂
  generalize shiftTB (2 ^ (k + 2)) 0 (2 ^ k) 0 (2 ^ k) 0 F a₁ a₂ a₃ b₁ b₂ b₃ = x₃
  generalize shiftTB 0 0 (2 ^ k) 0 0 (2 ^ k) F a₁ a₂ a₃ b₁ b₂ b₃ = x₄
  generalize shiftTB 0 (2 ^ (k + 2)) 0 (2 ^ (k + 1)) 0 0 F a₁ a₂ a₃ b₁ b₂ b₃ = x₅
  generalize shiftTB (2 ^ (k + 2)) (2 ^ (k + 1)) 0 (2 ^ k) (2 ^ k) 0 F
    a₁ a₂ a₃ b₁ b₂ b₃ = x₆
  generalize shiftTB 0 (2 ^ (k + 1)) 0 (2 ^ k) 0 (2 ^ k) F a₁ a₂ a₃ b₁ b₂ b₃ = x₇
  generalize shiftTB (2 ^ (k + 3)) 0 0 0 (2 ^ (k + 1)) 0 F a₁ a₂ a₃ b₁ b₂ b₃ = x₈
  generalize shiftTB (2 ^ (k + 2)) 0 0 0 (2 ^ k) (2 ^ k) F a₁ a₂ a₃ b₁ b₂ b₃ = x₉
  generalize shiftTB 0 0 0 0 0 (2 ^ (k + 1)) F a₁ a₂ a₃ b₁ b₂ b₃ = x₁₀
  cases x₂ <;> cases x₃ <;> cases x₄ <;> cases x₆ <;> cases x₇ <;> cases x₉ <;>
    simp [Bool.bne_assoc]

private lemma iterate_two_pow_of_sq {α : Type*} {f : ℕ → α → α}
    (hsq : ∀ k x, f k (f k x) = f (k + 1) x) (k : ℕ) (x : α) :
    ((f 0)^[2 ^ k]) x = f k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
    rw [h2, Function.iterate_add_apply, ih, ih, hsq]

/-- Iterating `AlgebraicTopology.mulPsi1B` $2^k$ times equals `AlgebraicTopology.mulPsi1Pow2B` at
exponent $k$. -/
theorem mulPsi1B_iterate_two_pow (k : ℕ) (F : TensorB) :
    (mulPsi1B^[2 ^ k]) F = mulPsi1Pow2B k F :=
  iterate_two_pow_of_sq mulPsi1Pow2B_sq k F

/-- Iterating `AlgebraicTopology.mulPsi2B` $2^k$ times equals `AlgebraicTopology.mulPsi2Pow2B` at
exponent $k$. -/
theorem mulPsi2B_iterate_two_pow (k : ℕ) (F : TensorB) :
    (mulPsi2B^[2 ^ k]) F = mulPsi2Pow2B k F :=
  iterate_two_pow_of_sq mulPsi2Pow2B_sq k F

/-- Iterating `AlgebraicTopology.mulPsi3B` $2^k$ times equals `AlgebraicTopology.mulPsi3Pow2B` at
exponent $k$. -/
theorem mulPsi3B_iterate_two_pow (k : ℕ) (F : TensorB) :
    (mulPsi3B^[2 ^ k]) F = mulPsi3Pow2B k F :=
  iterate_two_pow_of_sq mulPsi3Pow2B_sq k F

/-- Predicate stating that a tensor $H \in \mathcal{T}$ vanishes on all basis elements of
$P(3, 2, 1) \otimes P(3, 2, 1)$, i.e., for $a_1, b_1 < 8$, $a_2, b_2 < 4$, and $a_3, b_3 < 2$. -/
def VanishesOn321 (H : TensorB) : Prop :=
  ∀ a₁ < 8, ∀ b₁ < 8, ∀ a₂ < 4, ∀ b₂ < 4, ∀ a₃ < 2, ∀ b₃ < 2,
    H a₁ a₂ a₃ b₁ b₂ b₃ = false

/-- Definitional unfolding of `AlgebraicTopology.VanishesOn321`. -/
@[grind =] theorem vanishesOn321_iff (H : TensorB) :
    VanishesOn321 H ↔
      ∀ a₁ < 8, ∀ b₁ < 8, ∀ a₂ < 4, ∀ b₂ < 4, ∀ a₃ < 2, ∀ b₃ < 2,
        H a₁ a₂ a₃ b₁ b₂ b₃ = false :=
  Iff.rfl

/-- Any pure-tensor shift operator `AlgebraicTopology.shiftTB` preserves
`AlgebraicTopology.VanishesOn321`. -/
theorem vanishesOn321_shiftTB (m₁ m₂ m₃ n₁ n₂ n₃ : ℕ) {H : TensorB}
    (hH : VanishesOn321 H) :
    VanishesOn321 (shiftTB m₁ m₂ m₃ n₁ n₂ n₃ H) := by
  intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ a₃ ha₃ b₃ hb₃
  dsimp [shiftTB]; split_ifs
  · exact hH _ (by omega) _ (by omega) _ (by omega) _ (by omega) _ (by omega) _ (by omega)
  · rfl

/-- Pointwise addition `AlgebraicTopology.addTB` preserves `AlgebraicTopology.VanishesOn321`. -/
theorem vanishesOn321_addTB {F G : TensorB} (hF : VanishesOn321 F) (hG : VanishesOn321 G) :
    VanishesOn321 (addTB F G) := by
  intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ a₃ ha₃ b₃ hb₃
  dsimp [addTB]
  rw [hF a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ a₃ ha₃ b₃ hb₃,
      hG a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ a₃ ha₃ b₃ hb₃]; rfl

/-- Iterating any operator that preserves `AlgebraicTopology.VanishesOn321` also preserves
`AlgebraicTopology.VanishesOn321`. -/
theorem vanishesOn321_iterate {L : TensorB → TensorB}
    (hL : ∀ H, VanishesOn321 H → VanishesOn321 (L H)) (n : ℕ) {H : TensorB}
    (hH : VanishesOn321 H) : VanishesOn321 ((L^[n]) H) := by
  induction n generalizing H with
  | zero => exact hH
  | succ n ih => exact ih (hL _ hH)

/-- Nilpotence $\psi(\xi_1)^8 = 0$ on $P(3, 2, 1) \otimes P(3, 2, 1)$ for every tensor $F$. -/
theorem mulPsi1B_pow_eight (F : TensorB) : VanishesOn321 ((mulPsi1B^[8]) F) := by
  have h8 : (8 : ℕ) = 2 ^ 3 := rfl
  rw [h8, mulPsi1B_iterate_two_pow 3 F]
  intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ a₃ ha₃ b₃ hb₃
  dsimp [mulPsi1Pow2B, addTB, shiftTB]
  split_ifs <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at * <;> first | rfl | omega

/-- Nilpotence $\psi(\xi_2)^4 = 0$ on $P(3, 2, 1) \otimes P(3, 2, 1)$ for every tensor $F$. -/
theorem mulPsi2B_pow_four (F : TensorB) : VanishesOn321 ((mulPsi2B^[4]) F) := by
  have h4 : (4 : ℕ) = 2 ^ 2 := rfl
  rw [h4, mulPsi2B_iterate_two_pow 2 F]
  intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ a₃ ha₃ b₃ hb₃
  dsimp [mulPsi2Pow2B, addTB, shiftTB]
  split_ifs <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at * <;> first | rfl | omega

/-- Nilpotence $\psi(\xi_3)^2 = 0$ on $P(3, 2, 1) \otimes P(3, 2, 1)$ for every tensor $F$. -/
theorem mulPsi3B_pow_two (F : TensorB) : VanishesOn321 ((mulPsi3B^[2]) F) := by
  have h2 : (2 : ℕ) = 2 ^ 1 := rfl
  rw [h2, mulPsi3B_iterate_two_pow 1 F]
  intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ a₃ ha₃ b₃ hb₃
  dsimp [mulPsi3Pow2B, addTB, shiftTB]
  split_ifs <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at * <;> first | rfl | omega

/-- Whenever $r_1 \ge 8$, $r_2 \ge 4$, or $r_3 \ge 2$, $\psi(\xi(r_1, r_2, r_3))$ vanishes on the
basis of $P(3, 2, 1) \otimes P(3, 2, 1)$. -/
theorem psiMonB_eq_false_of_ge {r₁ r₂ r₃ : ℕ}
    (h : 8 ≤ r₁ ∨ 4 ≤ r₂ ∨ 2 ≤ r₃) :
    VanishesOn321 (psiMonB r₁ r₂ r₃) := by
  have h1 : ∀ H, VanishesOn321 H → VanishesOn321 (mulPsi1B H) := fun _ hH ↦
    vanishesOn321_addTB (vanishesOn321_shiftTB _ _ _ _ _ _ hH)
      (vanishesOn321_shiftTB _ _ _ _ _ _ hH)
  have h2 : ∀ H, VanishesOn321 H → VanishesOn321 (mulPsi2B H) := fun _ hH ↦
    vanishesOn321_addTB
      (vanishesOn321_addTB (vanishesOn321_shiftTB _ _ _ _ _ _ hH)
        (vanishesOn321_shiftTB _ _ _ _ _ _ hH))
      (vanishesOn321_shiftTB _ _ _ _ _ _ hH)
  have h3 : ∀ H, VanishesOn321 H → VanishesOn321 (mulPsi3B H) := fun _ hH ↦
    vanishesOn321_addTB
      (vanishesOn321_addTB (vanishesOn321_shiftTB _ _ _ _ _ _ hH)
        (vanishesOn321_shiftTB _ _ _ _ _ _ hH))
      (vanishesOn321_addTB (vanishesOn321_shiftTB _ _ _ _ _ _ hH)
        (vanishesOn321_shiftTB _ _ _ _ _ _ hH))
  dsimp [psiMonB]
  rcases h with hr₁ | hr₂ | hr₃
  · have heq : r₁ = (r₁ - 8) + 8 := by omega
    rw [heq, Function.iterate_add_apply]
    exact vanishesOn321_iterate h3 r₃
      (vanishesOn321_iterate h2 r₂
        (vanishesOn321_iterate h1 (r₁ - 8) (mulPsi1B_pow_eight oneTB)))
  · have heq : r₂ = (r₂ - 4) + 4 := by omega
    rw [heq, Function.iterate_add_apply]
    exact vanishesOn321_iterate h3 r₃
      (vanishesOn321_iterate h2 (r₂ - 4) (mulPsi2B_pow_four ((mulPsi1B^[r₁]) oneTB)))
  · have heq : r₃ = (r₃ - 2) + 2 := by omega
    rw [heq, Function.iterate_add_apply]
    exact vanishesOn321_iterate h3 (r₃ - 2)
      (mulPsi3B_pow_two ((mulPsi2B^[r₂]) ((mulPsi1B^[r₁]) oneTB)))

/-- Over $\mathbb{Z}/2\mathbb{Z}$ (`ZMod 2`), $\psi(\xi(r_1, r_2, r_3)) = 0$ on the basis of
$P(3, 2, 1) \otimes P(3, 2, 1)$ whenever $r_1 \ge 8$, $r_2 \ge 4$, or $r_3 \ge 2$. -/
theorem psiMonZMod_eq_zero_of_ge {r₁ r₂ r₃ : ℕ}
    (h : 8 ≤ r₁ ∨ 4 ≤ r₂ ∨ 2 ≤ r₃)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) (ha₁ : a₁ < 8) (hb₁ : b₁ < 8)
    (ha₂ : a₂ < 4) (hb₂ : b₂ < 4) (ha₃ : a₃ < 2) (hb₃ : b₃ < 2) :
    psiMonZMod r₁ r₂ r₃ a₁ a₂ a₃ b₁ b₂ b₃ = 0 := by
  dsimp [psiMonZMod]
  rw [psiMonB_eq_false_of_ge h a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ a₃ ha₃ b₃ hb₃]
  rfl

/-- The identically zero tensor satisfies `AlgebraicTopology.VanishesOn321`. -/
theorem vanishesOn321_false : VanishesOn321 (fun _ _ _ _ _ _ ↦ false) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ rfl

/-- The tensor $\psi(\xi_1^8) = \xi_1^8 \otimes 1 + 1 \otimes \xi_1^8$ is nonzero in the ambient
polynomial tensor square $\mathbb{F}_2[\xi_1, \xi_2, \xi_3]^{\otimes 2}$. -/
theorem psiMonB_eight_zero_zero_ne_false : psiMonB 8 0 0 ≠ fun _ _ _ _ _ _ ↦ false := by
  intro h
  have h8 : psiMonB 8 0 0 8 0 0 0 0 0 = false := by rw [h]
  revert h8; decide

/-- Nonzero positive witness: $\psi(\xi_1^8)$ satisfies `AlgebraicTopology.VanishesOn321`. -/
theorem vanishesOn321_psiMonB_eight_zero_zero : VanishesOn321 (psiMonB 8 0 0) :=
  psiMonB_eq_false_of_ge (Or.inl le_rfl)

/-- Non-vacuity witness for `AlgebraicTopology.VanishesOn321`. -/
theorem exists_vanishesOn321 : ∃ H : TensorB, VanishesOn321 H :=
  ⟨psiMonB 8 0 0, vanishesOn321_psiMonB_eight_zero_zero⟩

/-- Non-tautology witness: the unit tensor $1 \otimes 1$ (`AlgebraicTopology.oneTB`) does not
satisfy `AlgebraicTopology.VanishesOn321`. -/
theorem not_vanishesOn321_oneTB : ¬ VanishesOn321 oneTB := by
  intro h
  have h0 := h 0 (by omega) 0 (by omega) 0 (by omega) 0 (by omega) 0 (by omega) 0 (by omega)
  revert h0; decide

/-- Existential non-tautology witness for `AlgebraicTopology.VanishesOn321`. -/
theorem exists_not_vanishesOn321 : ∃ H : TensorB, ¬ VanishesOn321 H :=
  ⟨oneTB, not_vanishesOn321_oneTB⟩

/-- Cocommutativity of the primitive generator $\psi(\xi_1) = \xi_1 \otimes 1 + 1 \otimes \xi_1$
at all exponent triples $(a_1, a_2, a_3), (b_1, b_2, b_3) \in \mathbb{N}^3$. -/
theorem psiMonB_100_eq_swap (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) :
    psiMonB 1 0 0 a₁ a₂ a₃ b₁ b₂ b₃ = psiMonB 1 0 0 b₁ b₂ b₃ a₁ a₂ a₃ := by
  dsimp [psiMonB, mulPsi1B, mulPsi1Pow2B, addTB, shiftTB, oneTB]
  simp only [Nat.zero_le, decide_true, Bool.true_and, Bool.and_true]
  rw [show ∀ x y : Bool, bne x y = bne y x by decide]
  congr 1 <;> split_ifs <;>
    (cases a₃ == 0 <;> cases b₃ == 0 <;> cases a₂ == 0 <;> cases b₂ == 0 <;>
      simp [Bool.and_comm])

/-- Non-cocommutativity of $\psi(\xi_2) = \xi_2 \otimes 1 + \xi_1^2 \otimes \xi_1 + 1 \otimes \xi_2$
over `Bool`, witnessed by $\xi_1^2 \otimes \xi_1 \ne \xi_1 \otimes \xi_1^2$. -/
theorem psiMonB_010_ne_swap :
    psiMonB 0 1 0 2 0 0 1 0 0 ≠ psiMonB 0 1 0 1 0 0 2 0 0 := by decide

/-- Non-cocommutativity of $\psi(\xi_3) = \xi_3 \otimes 1 + \xi_2^2 \otimes \xi_1 +
\xi_1^4 \otimes \xi_2 + 1 \otimes \xi_3$ over `Bool`, witnessed by
$\xi_1^4 \otimes \xi_2 \ne \xi_2 \otimes \xi_1^4$. -/
theorem psiMonB_001_ne_swap :
    psiMonB 0 0 1 4 0 0 0 1 0 ≠ psiMonB 0 0 1 0 1 0 4 0 0 := by decide

/-- Non-cocommutativity of $\psi(\xi_2)$ over $\mathbb{Z}/2\mathbb{Z}$ (`ZMod 2`). -/
theorem psiMonZMod_010_ne_swap :
    psiMonZMod 0 1 0 2 0 0 1 0 0 ≠ psiMonZMod 0 1 0 1 0 0 2 0 0 := by decide

/-- Non-cocommutativity of $\psi(\xi_3)$ over $\mathbb{Z}/2\mathbb{Z}$ (`ZMod 2`). -/
theorem psiMonZMod_001_ne_swap :
    psiMonZMod 0 0 1 4 0 0 0 1 0 ≠ psiMonZMod 0 0 1 0 1 0 4 0 0 := by decide

end TruncatedMilnorCoefficientModels

/-! ### 2. Top-class coproduct profiles in $P(3, 2, 1)$ and $P(3, 2)$ and failure in $P(3, 0, 1)$ -/

section TopClassCoproductProfiles

/-- Support-short-circuited Frobenius expansion of $\psi(\xi_1)^7(1 \otimes 1) =
\psi(\xi_1) \psi(\xi_1^2) \psi(\xi_1^4)(1 \otimes 1)$, supported where
$a_2 = a_3 = b_2 = b_3 = 0$. -/
def psi1TopB (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) : Bool :=
  a₃ == 0 && b₃ == 0 && a₂ == 0 && b₂ == 0 &&
    mulPsi1Pow2B 0 (mulPsi1Pow2B 1 (mulPsi1Pow2B 2 oneTB)) a₁ 0 0 b₁ 0 0

/-- Definitional unfolding of `AlgebraicTopology.psi1TopB`. -/
theorem psi1TopB_def (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) :
    psi1TopB a₁ a₂ a₃ b₁ b₂ b₃ =
      (a₃ == 0 && b₃ == 0 && a₂ == 0 && b₂ == 0 &&
        mulPsi1Pow2B 0 (mulPsi1Pow2B 1 (mulPsi1Pow2B 2 oneTB)) a₁ 0 0 b₁ 0 0) := rfl

/-- Multiplication by $\psi(\xi_1)^{2^k}$ preserves support in $a_2 = a_3 = b_2 = b_3 = 0$. -/
theorem mulPsi1Pow2B_eq_at_zero (k : ℕ) (F : TensorB)
    (hF : ∀ a₁ a₂ a₃ b₁ b₂ b₃,
      F a₁ a₂ a₃ b₁ b₂ b₃ =
        (a₃ == 0 && b₃ == 0 && a₂ == 0 && b₂ == 0 && F a₁ 0 0 b₁ 0 0))
    (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) :
    mulPsi1Pow2B k F a₁ a₂ a₃ b₁ b₂ b₃ =
      (a₃ == 0 && b₃ == 0 && a₂ == 0 && b₂ == 0 && mulPsi1Pow2B k F a₁ 0 0 b₁ 0 0) := by
  dsimp [mulPsi1Pow2B, addTB, shiftTB]
  rw [hF (a₁ - 2 ^ k) a₂ a₃ b₁ b₂ b₃, hF a₁ a₂ a₃ (b₁ - 2 ^ k) b₂ b₃]
  cases a₃ == 0 <;> cases b₃ == 0 <;> cases a₂ == 0 <;> cases b₂ == 0 <;> simp

/-- Equivalence of the $7$-fold iterate of `AlgebraicTopology.mulPsi1B` on
`AlgebraicTopology.oneTB` with its Frobenius binary-digit expansion
`AlgebraicTopology.psi1TopB`. -/
theorem mulPsi1B_iterate_seven_oneTB : (mulPsi1B^[7]) oneTB = psi1TopB := by
  have hone : ∀ a₁ a₂ a₃ b₁ b₂ b₃,
      oneTB a₁ a₂ a₃ b₁ b₂ b₃ =
        (a₃ == 0 && b₃ == 0 && a₂ == 0 && b₂ == 0 && oneTB a₁ 0 0 b₁ 0 0) := by
    intro a₁ a₂ a₃ b₁ b₂ b₃; dsimp [oneTB]
    cases a₃ == 0 <;> cases b₃ == 0 <;> cases a₂ == 0 <;> cases b₂ == 0 <;> simp
  have h124 := mulPsi1Pow2B_eq_at_zero 0 _
    (mulPsi1Pow2B_eq_at_zero 1 _ (mulPsi1Pow2B_eq_at_zero 2 oneTB hone))
  have h7 : (7 : ℕ) = 2 ^ 0 + (2 ^ 1 + 2 ^ 2) := rfl
  rw [h7, Function.iterate_add_apply, Function.iterate_add_apply,
    mulPsi1B_iterate_two_pow 0, mulPsi1B_iterate_two_pow 1, mulPsi1B_iterate_two_pow 2]
  funext a₁ a₂ a₃ b₁ b₂ b₃
  exact h124 a₁ a₂ a₃ b₁ b₂ b₃

/-- Frobenius binary-digit expansion of $\psi(\xi(7, 3, 1))$. -/
theorem psiMonB_731_eq :
    psiMonB 7 3 1 = mulPsi3Pow2B 0 (mulPsi2Pow2B 0 (mulPsi2Pow2B 1 psi1TopB)) := by
  have h3 : (3 : ℕ) = 2 ^ 0 + 2 ^ 1 := rfl
  rw [psiMonB, Function.iterate_one, h3, mulPsi1B_iterate_seven_oneTB, Function.iterate_add_apply,
    mulPsi2B_iterate_two_pow 0, mulPsi2B_iterate_two_pow 1]

/-- Frobenius binary-digit expansion of $\psi(\xi(7, 3, 0))$. -/
theorem psiMonB_730_eq :
    psiMonB 7 3 0 = mulPsi2Pow2B 0 (mulPsi2Pow2B 1 psi1TopB) := by
  have h3 : (3 : ℕ) = 2 ^ 0 + 2 ^ 1 := rfl
  rw [psiMonB, Function.iterate_zero, id_eq, h3, mulPsi1B_iterate_seven_oneTB,
    Function.iterate_add_apply, mulPsi2B_iterate_two_pow 0, mulPsi2B_iterate_two_pow 1]

/-- Frobenius binary-digit expansion of $\psi(\xi(7, 0, 1))$. -/
theorem psiMonB_701_eq : psiMonB 7 0 1 = mulPsi3Pow2B 0 psi1TopB := by
  rw [psiMonB, Function.iterate_one, Function.iterate_zero, id_eq, mulPsi1B_iterate_seven_oneTB]

/-- The coefficient of $\xi(a_1, a_2, a_3) \otimes \xi(b_1, b_2, b_3)$ in the left-conjugate sum
$\sum_{R' + R'' = (M_1, M_2, M_3)} \chi(\xi(R')) \otimes \xi(R'')$. -/
def rhsLeftB (M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) : Bool :=
  if b₁ ≤ M₁ && b₂ ≤ M₂ && b₃ ≤ M₃ then
    chiMonB (M₁ - b₁) (M₂ - b₂) (M₃ - b₃) a₁ a₂ a₃
  else false

/-- Definitional unfolding of `AlgebraicTopology.rhsLeftB`. -/
theorem rhsLeftB_def (M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) :
    rhsLeftB M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃ =
      if b₁ ≤ M₁ && b₂ ≤ M₂ && b₃ ≤ M₃ then
        chiMonB (M₁ - b₁) (M₂ - b₂) (M₃ - b₃) a₁ a₂ a₃
      else false := rfl

/-- The coefficient of $\xi(a_1, a_2, a_3) \otimes \xi(b_1, b_2, b_3)$ in the right-conjugate sum
$\sum_{R' + R'' = (M_1, M_2, M_3)} \xi(R') \otimes \chi(\xi(R''))$. -/
def rhsRightB (M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) : Bool :=
  if a₁ ≤ M₁ && a₂ ≤ M₂ && a₃ ≤ M₃ then
    chiMonB (M₁ - a₁) (M₂ - a₂) (M₃ - a₃) b₁ b₂ b₃
  else false

/-- Definitional unfolding of `AlgebraicTopology.rhsRightB`. -/
theorem rhsRightB_def (M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) :
    rhsRightB M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃ =
      if a₁ ≤ M₁ && a₂ ≤ M₂ && a₃ ≤ M₃ then
        chiMonB (M₁ - a₁) (M₂ - a₂) (M₃ - a₃) b₁ b₂ b₃
      else false := rfl

/-- The $\mathbb{Z}/2\mathbb{Z}$-valued coefficient (`ZMod 2`) in the left-conjugate top coproduct
sum. -/
def rhsLeftZMod (M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) : ZMod 2 :=
  boolToZMod2 (rhsLeftB M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃)

/-- Definitional unfolding of `AlgebraicTopology.rhsLeftZMod`. -/
theorem rhsLeftZMod_def (M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) :
    rhsLeftZMod M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃ =
      boolToZMod2 (rhsLeftB M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃) := rfl

/-- The $\mathbb{Z}/2\mathbb{Z}$-valued coefficient (`ZMod 2`) in the right-conjugate top coproduct
sum. -/
def rhsRightZMod (M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) : ZMod 2 :=
  boolToZMod2 (rhsRightB M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃)

/-- Definitional unfolding of `AlgebraicTopology.rhsRightZMod`. -/
theorem rhsRightZMod_def (M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) :
    rhsRightZMod M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃ =
      boolToZMod2 (rhsRightB M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃) := rfl

private lemma psi1TopB_sum_inv (a₁ : ℕ) (ha₁ : a₁ < 8) (b₁ : ℕ) (hb₁ : b₁ < 8)
    (a₂ a₃ b₂ b₃ : ℕ) :
    psi1TopB a₁ a₂ a₃ b₁ b₂ b₃ =
      if 7 ≤ a₁ + b₁ then psi1TopB (a₁ + b₁ - 7) a₂ a₃ 7 b₂ b₃ else false := by
  have h0 : ∀ x < 8, ∀ y < 8,
      mulPsi1Pow2B 0 (mulPsi1Pow2B 1 (mulPsi1Pow2B 2 oneTB)) x 0 0 y 0 0 =
        if 7 ≤ x + y then
          mulPsi1Pow2B 0 (mulPsi1Pow2B 1 (mulPsi1Pow2B 2 oneTB)) (x + y - 7) 0 0 7 0 0
        else false := by decide
  dsimp [psi1TopB]
  rw [h0 a₁ ha₁ b₁ hb₁]; split_ifs <;> simp

private lemma shiftTB_sum_inv (m₁ m₂ m₃ n₁ n₂ n₃ : ℕ) {F : TensorB}
    (hF : ∀ x < 8, ∀ y < 8, ∀ a₂ a₃ b₂ b₃,
      F x a₂ a₃ y b₂ b₃ =
        if 7 ≤ x + y then F (x + y - 7) a₂ a₃ 7 b₂ b₃ else false)
    (a₁ : ℕ) (ha₁ : a₁ < 8) (b₁ : ℕ) (hb₁ : b₁ < 8) (a₂ a₃ b₂ b₃ : ℕ) :
    shiftTB m₁ m₂ m₃ n₁ n₂ n₃ F a₁ a₂ a₃ b₁ b₂ b₃ =
      if 7 ≤ a₁ + b₁ then
        shiftTB m₁ m₂ m₃ n₁ n₂ n₃ F (a₁ + b₁ - 7) a₂ a₃ 7 b₂ b₃
      else false := by
  have heval : ∀ x < 8, ∀ y < 8,
      shiftTB m₁ m₂ m₃ n₁ n₂ n₃ F x a₂ a₃ y b₂ b₃ =
        if m₃ ≤ a₃ && n₃ ≤ b₃ && m₂ ≤ a₂ && n₂ ≤ b₂ &&
            7 + m₁ + n₁ ≤ x + y then
          F (x + y - m₁ - n₁ - 7) (a₂ - m₂) (a₃ - m₃) 7 (b₂ - n₂) (b₃ - n₃)
        else false := by
    intro x hx y hy; dsimp [shiftTB]
    split_ifs with h1 h2 h2
    · rw [hF (x - m₁) (by omega) (y - n₁) (by omega)]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      rw [ite_eq_left_iff.mpr fun hlt ↦ absurd (by omega) hlt]
      exact congrArg
        (fun z ↦ F z (a₂ - m₂) (a₃ - m₃) 7 (b₂ - n₂) (b₃ - n₃)) (by omega)
    · rw [hF (x - m₁) (by omega) (y - n₁) (by omega)]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      exact ite_eq_right_iff.mpr fun hge ↦ absurd (by omega) h2
    · exfalso; apply h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢; omega
    · rfl
  rw [heval a₁ ha₁ b₁ hb₁]
  by_cases hsum : 7 ≤ a₁ + b₁
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum h,
      heval (a₁ + b₁ - 7) (by omega) 7 (by omega)]
    split_ifs with h1 h2 h2
    · exact congrArg
        (fun z ↦ F z (a₂ - m₂) (a₃ - m₃) 7 (b₂ - n₂) (b₃ - n₃)) (by omega)
    · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2; omega
    · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2; omega
    · rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum]
    split_ifs with h1
    · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; omega
    · rfl

private lemma addTB_sum_inv {F G : TensorB}
    (hF : ∀ x < 8, ∀ y < 8, ∀ a₂ a₃ b₂ b₃,
      F x a₂ a₃ y b₂ b₃ =
        if 7 ≤ x + y then F (x + y - 7) a₂ a₃ 7 b₂ b₃ else false)
    (hG : ∀ x < 8, ∀ y < 8, ∀ a₂ a₃ b₂ b₃,
      G x a₂ a₃ y b₂ b₃ =
        if 7 ≤ x + y then G (x + y - 7) a₂ a₃ 7 b₂ b₃ else false)
    (a₁ : ℕ) (ha₁ : a₁ < 8) (b₁ : ℕ) (hb₁ : b₁ < 8) (a₂ a₃ b₂ b₃ : ℕ) :
    addTB F G a₁ a₂ a₃ b₁ b₂ b₃ =
      if 7 ≤ a₁ + b₁ then addTB F G (a₁ + b₁ - 7) a₂ a₃ 7 b₂ b₃ else false := by
  dsimp [addTB]
  rw [hF a₁ ha₁ b₁ hb₁, hG a₁ ha₁ b₁ hb₁]; split_ifs <;> rfl

private lemma mulPsi2Pow2B_sum_inv (k : ℕ) {F : TensorB}
    (hF : ∀ x < 8, ∀ y < 8, ∀ a₂ a₃ b₂ b₃,
      F x a₂ a₃ y b₂ b₃ =
        if 7 ≤ x + y then F (x + y - 7) a₂ a₃ 7 b₂ b₃ else false)
    (a₁ : ℕ) (ha₁ : a₁ < 8) (b₁ : ℕ) (hb₁ : b₁ < 8) (a₂ a₃ b₂ b₃ : ℕ) :
    mulPsi2Pow2B k F a₁ a₂ a₃ b₁ b₂ b₃ =
      if 7 ≤ a₁ + b₁ then
        mulPsi2Pow2B k F (a₁ + b₁ - 7) a₂ a₃ 7 b₂ b₃
      else false :=
  addTB_sum_inv
    (addTB_sum_inv (shiftTB_sum_inv _ _ _ _ _ _ hF) (shiftTB_sum_inv _ _ _ _ _ _ hF))
    (shiftTB_sum_inv _ _ _ _ _ _ hF)
    a₁ ha₁ b₁ hb₁ a₂ a₃ b₂ b₃

private lemma rhsLeftB_top_eq_closed {M₂ M₃ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hM₂ : M₂ < 4) (hM₃ : M₃ < 2) (ha₁ : a₁ < 8) (hb₁ : b₁ < 8)
    (ha₂ : a₂ < 4) (hb₂ : b₂ ≤ M₂) (ha₃ : a₃ < 2) (hb₃ : b₃ ≤ M₃) :
    rhsLeftB 7 M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃ =
      if 7 ≤ a₁ + b₁ then
        if M₃ - b₃ == 0 then
          a₃ == 0 && decide (a₂ ≤ M₂ - b₂) &&
            a₁ + b₁ - 7 == 3 * (M₂ - b₂ - a₂) && !(M₂ - b₂ == 2 && a₂ == 1)
        else if a₃ == 1 then
          decide (a₂ ≤ M₂ - b₂) && a₁ + b₁ - 7 == 3 * (M₂ - b₂ - a₂) &&
            !(M₂ - b₂ == 2 && a₂ == 1)
        else if M₂ - b₂ == 0 then decide (a₂ < 3) && (a₁ + b₁ - 7) + 3 * a₂ == 7
        else a₂ == 3 && (a₁ + b₁ - 7) + 2 == 3 * (M₂ - b₂)
      else false := by
  dsimp [rhsLeftB]
  simp only [Nat.lt_succ_iff.mp hb₁, hb₂, hb₃, decide_true, Bool.and_self, ↓reduceIte]
  rw [chiMonB_eq_closed (by omega) (by omega) ha₁ ha₂ ha₃]
  by_cases hsum : 7 ≤ a₁ + b₁
  · have hda : a₁ - (7 - b₁) = a₁ + b₁ - 7 := by omega
    simp [hsum, show 7 - b₁ ≤ a₁ by omega, hda]
  · simp [hsum, show ¬(7 - b₁ ≤ a₁) by omega]

private lemma rhsRightB_eq_rhsLeftB_swap (M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) :
    rhsRightB M₁ M₂ M₃ a₁ a₂ a₃ b₁ b₂ b₃ =
      rhsLeftB M₁ M₂ M₃ b₁ b₂ b₃ a₁ a₂ a₃ := rfl

private lemma symm_chiMon2_closed {d x₂ y₂ : ℕ}
    (hd : d < 8) (hx₂ : x₂ < 4) (hy₂ : y₂ < 4) :
    (decide (x₂ ≤ 3 - y₂) && d == 3 * (3 - y₂ - x₂) &&
        !(3 - y₂ == 2 && x₂ == 1)) =
      (decide (y₂ ≤ 3 - x₂) && d == 3 * (3 - x₂ - y₂) &&
        !(3 - x₂ == 2 && y₂ == 1)) := by
  revert y₂ hy₂; revert x₂ hx₂; revert d hd; decide

/-- In $P(3, 2, 1) = \mathbb{F}_2[\xi_1, \xi_2, \xi_3]/(\xi_1^8, \xi_2^4, \xi_3^2)$, the antipode
fixes the top monomial $\xi_1^7 \xi_2^3 \xi_3$: $\chi(\xi(7, 3, 1)) = \xi(7, 3, 1)$. -/
theorem chiMonB_top_321 (a₁ a₂ a₃ : ℕ)
    (ha₁ : a₁ < 8) (ha₂ : a₂ < 4) (ha₃ : a₃ < 2) :
    chiMonB 7 3 1 a₁ a₂ a₃ = (a₁ == 7 && a₂ == 3 && a₃ == 1) := by
  rw [chiMonB, mulChi1B_iterate, shiftPB, Function.iterate_one]
  by_cases ha : 7 ≤ a₁
  · simp only [Nat.zero_le, decide_true, ha, Bool.and_self, ↓reduceIte, Nat.sub_zero]
    rw [chiMonB_one_eq_closed (by omega) (by omega) ha₂ ha₃]
    rcases (by omega : a₁ = 7) with rfl
    revert a₃ ha₃; revert a₂ ha₂; decide
  · simp only [Nat.zero_le, decide_true, ha, decide_false, Bool.and_false]
    have hne : (a₁ == 7) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp [hne]

/-- Equality of the two conjugate sums
$\sum_{R'+R''=(7,3,1)} \chi(\xi(R')) \otimes \xi(R'') =
\sum_{R'+R''=(7,3,1)} \xi(R') \otimes \chi(\xi(R''))$ in $P(3, 2, 1)$. -/
theorem rhsLeftB_eq_rhsRightB_321 (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ)
    (ha₁ : a₁ < 8) (hb₁ : b₁ < 8) (ha₂ : a₂ < 4) (hb₂ : b₂ < 4)
    (ha₃ : a₃ < 2) (hb₃ : b₃ < 2) :
    rhsLeftB 7 3 1 a₁ a₂ a₃ b₁ b₂ b₃ =
      rhsRightB 7 3 1 a₁ a₂ a₃ b₁ b₂ b₃ := by
  rw [rhsRightB_eq_rhsLeftB_swap,
    rhsLeftB_top_eq_closed (by omega) (by omega) ha₁ hb₁ ha₂ (by omega) ha₃ (by omega),
    rhsLeftB_top_eq_closed (by omega) (by omega) hb₁ ha₁ hb₂ (by omega) hb₃ (by omega),
    Nat.add_comm b₁ a₁]
  by_cases hsum : 7 ≤ a₁ + b₁
  · simp only [hsum, ↓reduceIte]
    have hd : a₁ + b₁ - 7 < 8 := by omega
    have h10 : ((1 : ℕ) == 0) = false := rfl
    have h01 : ((0 : ℕ) == 1) = false := rfl
    rcases (by omega : a₃ = 0 ∨ a₃ = 1) with rfl | rfl <;>
      rcases (by omega : b₃ = 0 ∨ b₃ = 1) with rfl | rfl
    · simp only [Nat.sub_zero, h10, h01, Bool.false_eq_true, ↓reduceIte]
      exact (by decide : ∀ d < 8, ∀ x₂ < 4, ∀ y₂ < 4,
        (if 3 - y₂ == 0 then decide (x₂ < 3) && d + 3 * x₂ == 7
        else x₂ == 3 && d + 2 == 3 * (3 - y₂)) =
        (if 3 - x₂ == 0 then decide (y₂ < 3) && d + 3 * y₂ == 7
        else y₂ == 3 && d + 2 == 3 * (3 - x₂))) (a₁ + b₁ - 7) hd a₂ ha₂ b₂ hb₂
    · simp only [Nat.sub_self, Nat.sub_zero, beq_self_eq_true, h10,
        Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      exact symm_chiMon2_closed hd ha₂ hb₂
    · simp only [Nat.sub_self, Nat.sub_zero, beq_self_eq_true, h10,
        Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      exact symm_chiMon2_closed hd ha₂ hb₂
    · simp only [Nat.sub_self, beq_self_eq_true, h10, ↓reduceIte, Bool.false_and]
  · simp [hsum]

/-- First top-class coproduct identity in $P(3, 2, 1)$ (dual to $\mathcal{A}(2)$):
$\psi(\xi_1^7 \xi_2^3 \xi_3) = \sum_{R'+R''=(7,3,1)} \chi(\xi(R')) \otimes \xi(R'')$. -/
theorem top_coproduct_left_321 (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ)
    (ha₁ : a₁ < 8) (hb₁ : b₁ < 8) (ha₂ : a₂ < 4) (hb₂ : b₂ < 4)
    (ha₃ : a₃ < 2) (hb₃ : b₃ < 2) :
    psiMonB 7 3 1 a₁ a₂ a₃ b₁ b₂ b₃ = rhsLeftB 7 3 1 a₁ a₂ a₃ b₁ b₂ b₃ := by
  have hinv : ∀ x < 8, ∀ y < 8, ∀ x₂ x₃ y₂ y₃,
      mulPsi3Pow2B 0 (mulPsi2Pow2B 0 (mulPsi2Pow2B 1 psi1TopB)) x x₂ x₃ y y₂ y₃ =
        if 7 ≤ x + y then
          mulPsi3Pow2B 0 (mulPsi2Pow2B 0 (mulPsi2Pow2B 1 psi1TopB))
            (x + y - 7) x₂ x₃ 7 y₂ y₃
        else false := by
    have h2 := mulPsi2Pow2B_sum_inv 0 (mulPsi2Pow2B_sum_inv 1 psi1TopB_sum_inv)
    exact addTB_sum_inv
      (addTB_sum_inv (shiftTB_sum_inv _ _ _ _ _ _ h2) (shiftTB_sum_inv _ _ _ _ _ _ h2))
      (addTB_sum_inv (shiftTB_sum_inv _ _ _ _ _ _ h2) (shiftTB_sum_inv _ _ _ _ _ _ h2))
  rw [psiMonB_731_eq, hinv a₁ ha₁ b₁ hb₁,
    rhsLeftB_top_eq_closed (by omega) (by omega) ha₁ hb₁ ha₂ (by omega) ha₃ (by omega)]
  by_cases hsum : 7 ≤ a₁ + b₁
  · simp only [hsum, ↓reduceIte]
    have hd : a₁ + b₁ - 7 < 8 := by omega
    have h10 : ((1 : ℕ) == 0) = false := rfl
    have h01 : ((0 : ℕ) == 1) = false := rfl
    rcases (by omega : a₃ = 0 ∨ a₃ = 1) with rfl | rfl <;>
      rcases (by omega : b₃ = 0 ∨ b₃ = 1) with rfl | rfl
    · simp only [Nat.sub_zero, h10, h01, Bool.false_eq_true, ↓reduceIte]
      exact (by decide : ∀ d < 8, ∀ x₂ < 4, ∀ y₂ < 4,
        mulPsi3Pow2B 0 (mulPsi2Pow2B 0 (mulPsi2Pow2B 1 psi1TopB)) d x₂ 0 7 y₂ 0 =
          (if 3 - y₂ == 0 then decide (x₂ < 3) && d + 3 * x₂ == 7
          else x₂ == 3 && d + 2 == 3 * (3 - y₂))) (a₁ + b₁ - 7) hd a₂ ha₂ b₂ hb₂
    · simp only [Nat.sub_self, beq_self_eq_true, ↓reduceIte, Bool.true_and]
      exact (by decide : ∀ d < 8, ∀ x₂ < 4, ∀ y₂ < 4,
        mulPsi3Pow2B 0 (mulPsi2Pow2B 0 (mulPsi2Pow2B 1 psi1TopB)) d x₂ 0 7 y₂ 1 =
          (decide (x₂ ≤ 3 - y₂) && d == 3 * (3 - y₂ - x₂) &&
            !(3 - y₂ == 2 && x₂ == 1)))
        (a₁ + b₁ - 7) hd a₂ ha₂ b₂ hb₂
    · simp only [Nat.sub_zero, h10, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact (by decide : ∀ d < 8, ∀ x₂ < 4, ∀ y₂ < 4,
        mulPsi3Pow2B 0 (mulPsi2Pow2B 0 (mulPsi2Pow2B 1 psi1TopB)) d x₂ 1 7 y₂ 0 =
          (decide (x₂ ≤ 3 - y₂) && d == 3 * (3 - y₂ - x₂) &&
            !(3 - y₂ == 2 && x₂ == 1)))
        (a₁ + b₁ - 7) hd a₂ ha₂ b₂ hb₂
    · simp only [Nat.sub_self, beq_self_eq_true, h10, ↓reduceIte, Bool.false_and]
      exact (by decide : ∀ d < 8, ∀ x₂ < 4, ∀ y₂ < 4,
        mulPsi3Pow2B 0 (mulPsi2Pow2B 0 (mulPsi2Pow2B 1 psi1TopB)) d x₂ 1 7 y₂ 1 = false)
        (a₁ + b₁ - 7) hd a₂ ha₂ b₂ hb₂
  · simp [hsum]

/-- Second top-class coproduct identity in $P(3, 2, 1)$:
$\psi(\xi_1^7 \xi_2^3 \xi_3) = \sum_{R'+R''=(7,3,1)} \xi(R') \otimes \chi(\xi(R''))$. -/
theorem top_coproduct_right_321 (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ)
    (ha₁ : a₁ < 8) (hb₁ : b₁ < 8) (ha₂ : a₂ < 4) (hb₂ : b₂ < 4)
    (ha₃ : a₃ < 2) (hb₃ : b₃ < 2) :
    psiMonB 7 3 1 a₁ a₂ a₃ b₁ b₂ b₃ =
      rhsRightB 7 3 1 a₁ a₂ a₃ b₁ b₂ b₃ := by
  rw [top_coproduct_left_321 a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hb₁ ha₂ hb₂ ha₃ hb₃,
    rhsLeftB_eq_rhsRightB_321 a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hb₁ ha₂ hb₂ ha₃ hb₃]

/-- In $P(3, 2) \cong P(3, 2, 0) = \mathbb{F}_2[\xi_1, \xi_2]/(\xi_1^8, \xi_2^4)$, the antipode
fixes the top monomial $\xi_1^7 \xi_2^3$: $\chi(\xi(7, 3, 0)) = \xi(7, 3, 0)$. -/
theorem chiMonB_top_320 (a₁ a₂ a₃ : ℕ)
    (ha₁ : a₁ < 8) (ha₂ : a₂ < 4) (ha₃ : a₃ < 1) :
    chiMonB 7 3 0 a₁ a₂ a₃ = (a₁ == 7 && a₂ == 3 && a₃ == 0) := by
  rw [chiMonB, mulChi1B_iterate, shiftPB, Function.iterate_zero, id_eq]
  by_cases ha : 7 ≤ a₁
  · simp only [Nat.zero_le, decide_true, ha, Bool.and_self, ↓reduceIte, Nat.sub_zero]
    rw [chiMonB_zero_eq_closed (by omega) (by omega) ha₂ (by omega)]
    rcases (by omega : a₁ = 7) with rfl
    rcases (by omega : a₃ = 0) with rfl
    revert a₂ ha₂; decide
  · simp only [Nat.zero_le, decide_true, ha, decide_false, Bool.and_false]
    have hne : (a₁ == 7) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp [hne]

/-- Equality of the two conjugate sums
$\sum_{R'+R''=(7,3)} \chi(\xi(R')) \otimes \xi(R'') =
\sum_{R'+R''=(7,3)} \xi(R') \otimes \chi(\xi(R''))$ in $P(3, 2)$. -/
theorem rhsLeftB_eq_rhsRightB_320 (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ)
    (ha₁ : a₁ < 8) (hb₁ : b₁ < 8) (ha₂ : a₂ < 4) (hb₂ : b₂ < 4)
    (ha₃ : a₃ < 1) (hb₃ : b₃ < 1) :
    rhsLeftB 7 3 0 a₁ a₂ a₃ b₁ b₂ b₃ =
      rhsRightB 7 3 0 a₁ a₂ a₃ b₁ b₂ b₃ := by
  rcases (by omega : a₃ = 0) with rfl
  rcases (by omega : b₃ = 0) with rfl
  rw [rhsRightB_eq_rhsLeftB_swap,
    rhsLeftB_top_eq_closed (by omega) (by omega) ha₁ hb₁ ha₂ (by omega) (by omega) (by omega),
    rhsLeftB_top_eq_closed (by omega) (by omega) hb₁ ha₁ hb₂ (by omega) (by omega) (by omega),
    Nat.add_comm b₁ a₁]
  by_cases hsum : 7 ≤ a₁ + b₁
  · simp only [hsum, ↓reduceIte, Nat.sub_self, beq_self_eq_true, Bool.true_and]
    exact symm_chiMon2_closed (by omega) ha₂ hb₂
  · simp [hsum]

/-- First top-class coproduct identity in $P(3, 2)$ (dual to $\mathcal{B}(2)$):
$\psi(\xi_1^7 \xi_2^3) = \sum_{R'+R''=(7,3)} \chi(\xi(R')) \otimes \xi(R'')$. -/
theorem top_coproduct_left_320 (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ)
    (ha₁ : a₁ < 8) (hb₁ : b₁ < 8) (ha₂ : a₂ < 4) (hb₂ : b₂ < 4)
    (ha₃ : a₃ < 1) (hb₃ : b₃ < 1) :
    psiMonB 7 3 0 a₁ a₂ a₃ b₁ b₂ b₃ = rhsLeftB 7 3 0 a₁ a₂ a₃ b₁ b₂ b₃ := by
  rcases (by omega : a₃ = 0) with rfl
  rcases (by omega : b₃ = 0) with rfl
  have hinv := mulPsi2Pow2B_sum_inv 0 (mulPsi2Pow2B_sum_inv 1 psi1TopB_sum_inv)
  rw [psiMonB_730_eq, hinv a₁ ha₁ b₁ hb₁,
    rhsLeftB_top_eq_closed (by omega) (by omega) ha₁ hb₁ ha₂ (by omega) (by omega) (by omega)]
  by_cases hsum : 7 ≤ a₁ + b₁
  · simp only [hsum, ↓reduceIte, Nat.sub_self, beq_self_eq_true, Bool.true_and]
    exact (by decide : ∀ d < 8, ∀ x₂ < 4, ∀ y₂ < 4,
      mulPsi2Pow2B 0 (mulPsi2Pow2B 1 psi1TopB) d x₂ 0 7 y₂ 0 =
        (decide (x₂ ≤ 3 - y₂) && d == 3 * (3 - y₂ - x₂) &&
          !(3 - y₂ == 2 && x₂ == 1)))
      (a₁ + b₁ - 7) (by omega) a₂ ha₂ b₂ hb₂
  · simp [hsum]

/-- Second top-class coproduct identity in $P(3, 2)$:
$\psi(\xi_1^7 \xi_2^3) = \sum_{R'+R''=(7,3)} \xi(R') \otimes \chi(\xi(R''))$. -/
theorem top_coproduct_right_320 (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ)
    (ha₁ : a₁ < 8) (hb₁ : b₁ < 8) (ha₂ : a₂ < 4) (hb₂ : b₂ < 4)
    (ha₃ : a₃ < 1) (hb₃ : b₃ < 1) :
    psiMonB 7 3 0 a₁ a₂ a₃ b₁ b₂ b₃ =
      rhsRightB 7 3 0 a₁ a₂ a₃ b₁ b₂ b₃ := by
  rw [top_coproduct_left_320 a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hb₁ ha₂ hb₂ ha₃ hb₃,
    rhsLeftB_eq_rhsRightB_320 a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hb₁ ha₂ hb₂ ha₃ hb₃]

/-- Refutation of the first top-class coproduct identity in $P(3, 0, 1)$:
$\psi(\xi_1^7 \xi_3) \ne \sum_{R'+R''=(7,0,1)} \chi(\xi(R')) \otimes \xi(R'')$ modulo
$(\xi_1^8, \xi_2, \xi_3^2)$. -/
theorem not_top_coproduct_left_301 :
    ¬ (∀ a₁ < 8, ∀ b₁ < 8, ∀ a₂ < 1, ∀ b₂ < 1, ∀ a₃ < 2, ∀ b₃ < 2,
      psiMonB 7 0 1 a₁ a₂ a₃ b₁ b₂ b₃ =
        rhsLeftB 7 0 1 a₁ a₂ a₃ b₁ b₂ b₃) := by
  intro h
  have h7 := h 7 (by omega) 7 (by omega) 0 (by omega) 0 (by omega) 0 (by omega) 0 (by omega)
  rw [psiMonB_701_eq, rhsLeftB,
    chiMonB_eq_closed (by omega) (by omega) (by omega) (by omega) (by omega)] at h7
  revert h7; decide

/-- Refutation of the second top-class coproduct identity in $P(3, 0, 1)$:
$\psi(\xi_1^7 \xi_3) \ne \sum_{R'+R''=(7,0,1)} \xi(R') \otimes \chi(\xi(R''))$ modulo
$(\xi_1^8, \xi_2, \xi_3^2)$. -/
theorem not_top_coproduct_right_301 :
    ¬ (∀ a₁ < 8, ∀ b₁ < 8, ∀ a₂ < 1, ∀ b₂ < 1, ∀ a₃ < 2, ∀ b₃ < 2,
      psiMonB 7 0 1 a₁ a₂ a₃ b₁ b₂ b₃ =
        rhsRightB 7 0 1 a₁ a₂ a₃ b₁ b₂ b₃) := by
  intro h
  have h7 := h 7 (by omega) 7 (by omega) 0 (by omega) 0 (by omega) 0 (by omega) 0 (by omega)
  rw [psiMonB_701_eq, rhsRightB_eq_rhsLeftB_swap,
    rhsLeftB_top_eq_closed (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)] at h7
  revert h7; decide

/-- Over $\mathbb{Z}/2\mathbb{Z}$ (`ZMod 2`),
$\chi(\xi_1^7 \xi_2^3 \xi_3) = \xi_1^7 \xi_2^3 \xi_3$ in $P(3, 2, 1)$. -/
theorem chiMonZMod_top_321 (a₁ a₂ a₃ : ℕ)
    (ha₁ : a₁ < 8) (ha₂ : a₂ < 4) (ha₃ : a₃ < 2) :
    chiMonZMod 7 3 1 a₁ a₂ a₃ = boolToZMod2 (a₁ == 7 && a₂ == 3 && a₃ == 1) :=
  congrArg boolToZMod2 (chiMonB_top_321 a₁ a₂ a₃ ha₁ ha₂ ha₃)

/-- Left-conjugate top-class coproduct identity in $P(3, 2, 1)$ over $\mathbb{Z}/2\mathbb{Z}$
(`ZMod 2`). -/
theorem top_coproduct_left_zmod_321 (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ)
    (ha₁ : a₁ < 8) (hb₁ : b₁ < 8) (ha₂ : a₂ < 4) (hb₂ : b₂ < 4)
    (ha₃ : a₃ < 2) (hb₃ : b₃ < 2) :
    psiMonZMod 7 3 1 a₁ a₂ a₃ b₁ b₂ b₃ =
      rhsLeftZMod 7 3 1 a₁ a₂ a₃ b₁ b₂ b₃ :=
  congrArg boolToZMod2
    (top_coproduct_left_321 a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hb₁ ha₂ hb₂ ha₃ hb₃)

/-- Right-conjugate top-class coproduct identity in $P(3, 2, 1)$ over $\mathbb{Z}/2\mathbb{Z}$
(`ZMod 2`). -/
theorem top_coproduct_right_zmod_321 (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ)
    (ha₁ : a₁ < 8) (hb₁ : b₁ < 8) (ha₂ : a₂ < 4) (hb₂ : b₂ < 4)
    (ha₃ : a₃ < 2) (hb₃ : b₃ < 2) :
    psiMonZMod 7 3 1 a₁ a₂ a₃ b₁ b₂ b₃ =
      rhsRightZMod 7 3 1 a₁ a₂ a₃ b₁ b₂ b₃ :=
  congrArg boolToZMod2
    (top_coproduct_right_321 a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hb₁ ha₂ hb₂ ha₃ hb₃)

/-- Over $\mathbb{Z}/2\mathbb{Z}$ (`ZMod 2`), $\chi(\xi_1^7 \xi_2^3) = \xi_1^7 \xi_2^3$ in
$P(3, 2)$. -/
theorem chiMonZMod_top_320 (a₁ a₂ a₃ : ℕ)
    (ha₁ : a₁ < 8) (ha₂ : a₂ < 4) (ha₃ : a₃ < 1) :
    chiMonZMod 7 3 0 a₁ a₂ a₃ = boolToZMod2 (a₁ == 7 && a₂ == 3 && a₃ == 0) :=
  congrArg boolToZMod2 (chiMonB_top_320 a₁ a₂ a₃ ha₁ ha₂ ha₃)

/-- Left-conjugate top-class coproduct identity in $P(3, 2)$ over $\mathbb{Z}/2\mathbb{Z}$
(`ZMod 2`). -/
theorem top_coproduct_left_zmod_320 (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ)
    (ha₁ : a₁ < 8) (hb₁ : b₁ < 8) (ha₂ : a₂ < 4) (hb₂ : b₂ < 4)
    (ha₃ : a₃ < 1) (hb₃ : b₃ < 1) :
    psiMonZMod 7 3 0 a₁ a₂ a₃ b₁ b₂ b₃ =
      rhsLeftZMod 7 3 0 a₁ a₂ a₃ b₁ b₂ b₃ :=
  congrArg boolToZMod2
    (top_coproduct_left_320 a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hb₁ ha₂ hb₂ ha₃ hb₃)

/-- Right-conjugate top-class coproduct identity in $P(3, 2)$ over $\mathbb{Z}/2\mathbb{Z}$
(`ZMod 2`). -/
theorem top_coproduct_right_zmod_320 (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ)
    (ha₁ : a₁ < 8) (hb₁ : b₁ < 8) (ha₂ : a₂ < 4) (hb₂ : b₂ < 4)
    (ha₃ : a₃ < 1) (hb₃ : b₃ < 1) :
    psiMonZMod 7 3 0 a₁ a₂ a₃ b₁ b₂ b₃ =
      rhsRightZMod 7 3 0 a₁ a₂ a₃ b₁ b₂ b₃ :=
  congrArg boolToZMod2
    (top_coproduct_right_320 a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hb₁ ha₂ hb₂ ha₃ hb₃)

/-- Over $\mathbb{Z}/2\mathbb{Z}$ (`ZMod 2`), the left-conjugate top-class coproduct identity fails
in $P(3, 0, 1)$ at $\xi(7, 0, 0) \otimes \xi(7, 0, 0)$. -/
theorem not_top_coproduct_left_zmod_301 :
    psiMonZMod 7 0 1 7 0 0 7 0 0 ≠ rhsLeftZMod 7 0 1 7 0 0 7 0 0 := by
  intro h
  have hb := boolToZMod2_injective h
  rw [psiMonB_701_eq,
    rhsLeftB_top_eq_closed (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)] at hb
  revert hb; decide

/-- Over $\mathbb{Z}/2\mathbb{Z}$ (`ZMod 2`), the right-conjugate top-class coproduct identity
fails in $P(3, 0, 1)$ at $\xi(7, 0, 0) \otimes \xi(7, 0, 0)$. -/
theorem not_top_coproduct_right_zmod_301 :
    psiMonZMod 7 0 1 7 0 0 7 0 0 ≠ rhsRightZMod 7 0 1 7 0 0 7 0 0 := by
  intro h
  have hb := boolToZMod2_injective h
  rw [psiMonB_701_eq, rhsRightB_eq_rhsLeftB_swap,
    rhsLeftB_top_eq_closed (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)] at hb
  revert hb; decide

end TopClassCoproductProfiles

end AlgebraicTopology
