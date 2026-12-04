module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Tactic.NoncommRing

/-!
# Hua's Identity, Inversion-Preserving Additive Maps, and Vukman's Theorem

This module develops Hua's algebraic identities on division rings of arbitrary characteristic,
Hua's dichotomy theorem for additive inversion-preserving maps between division rings, degree-$n$
commuting and shifted Hua recurrences for additive functional identities involving inversion, and
Vukman's theorem characterizing degree-$2$ skew and two-map inversion identities on noncommutative
division rings of characteristic different from $2$.

## Main declarations

- `DivisionRing.hua_identity`, `DivisionRing.hua_identity_sub`,
  `DivisionRing.inv_one_sub_eq_one_add_inv`, `DivisionRing.inv_one_sub_eq_one_sub_inv`,
  `DivisionRing.inv_sub_sq_mul`: Hua's algebraic identity and partial-fraction specializations.
- `DivisionRing.map_ne_zero_of_map_inv`, `DivisionRing.map_mul_self_of_map_inv`,
  `DivisionRing.hua_theorem`, `DivisionRing.ringHomOfMapMul`, `DivisionRing.ringHomOfMapMulRev`,
  `DivisionRing.exists_ringHom_or_op_of_map_inv`: Hua's theorem in arbitrary characteristic.
- `DivisionRing.huaPhi`, `DivisionRing.hua_apply_sub_apply_mul_self`,
  `DivisionRing.apply_sq_mul_of_commute`, `DivisionRing.apply_sq_mul_of_add_pow_mul_inv_of_commute`,
  `DivisionRing.shifted_huaPhi_mul_of_commute`,
  `DivisionRing.two_mul_apply_eq_huaPhi_mul_apply_one`: Hua recurrences and parity identities.
- `DivisionRing.eq_zero_of_add_sq_mul_inv`, `DivisionRing.eq_of_apply_eq_sq_mul_inv`,
  `DivisionRing.apply_eq_mul_apply_one_of_apply_eq_sq_mul_inv`: Vukman's theorem and two-map
  degree-$2$ characterization in characteristic $\neq 2$.
- `DivisionRing.not_isMulCommutative_quaternion`, `DivisionRing.quaternion_mulRight_i_ne_zero`,
  `DivisionRing.quaternion_star_not_map_mul`, `DivisionRing.ratFuncDerivAddHom`,
  `DivisionRing.ratFuncDerivAddHom_rat_ne_zero`: quaternionic and rational-function witnesses.
-/

@[expose] public section

section HuaAlgebraicIdentities

namespace DivisionRing

variable {D : Type*} [DivisionRing D]

/-- In a division ring $D$, if $a b \neq 1$, then $1 - a b \neq 0$. -/
lemma one_sub_mul_ne_zero {a b : D} (hab : a * b ≠ 1) : 1 - a * b ≠ 0 := sub_ne_zero.mpr hab.symm

/-- In a division ring $D$, if $b \neq 0$ and $a b \neq 1$, then $b^{-1} - a \neq 0$. -/
lemma inv_sub_ne_zero {a b : D} (hb : b ≠ 0) (hab : a * b ≠ 1) : b⁻¹ - a ≠ 0 :=
  fun h ↦ hab (by rw [← sub_eq_zero.mp h, inv_mul_cancel₀ hb])

/-- In a division ring $D$, if $b \neq 0$ and $a b \neq 1$, then $a - b^{-1} \neq 0$. -/
lemma sub_inv_ne_zero {a b : D} (hb : b ≠ 0) (hab : a * b ≠ 1) : a - b⁻¹ ≠ 0 :=
  fun h ↦ hab (by rw [sub_eq_zero.mp h, inv_mul_cancel₀ hb])

/-- In a division ring $D$, $a - a b a = (1 - a b) a$ holds for all $a, b \in D$. -/
lemma sub_mul_self_eq_one_sub_mul_mul (a b : D) : a - a * b * a = (1 - a * b) * a := by
  rw [sub_mul, one_mul]

/-- In a division ring $D$, if $b \neq 0$, then $a - a b a = a b (b^{-1} - a)$ holds for all
$a \in D$. -/
lemma sub_mul_self_eq_mul_inv_sub {a b : D} (hb : b ≠ 0) : a - a * b * a = a * b * (b⁻¹ - a) := by
  rw [mul_sub, mul_assoc a b b⁻¹, mul_inv_cancel₀ hb, mul_one]

/-- In a division ring $D$, if $a \neq 0$ and $a b \neq 1$, then $a - a b a \neq 0$. -/
lemma sub_mul_self_ne_zero {a b : D} (ha : a ≠ 0) (hab : a * b ≠ 1) : a - a * b * a ≠ 0 := by
  rw [sub_mul_self_eq_one_sub_mul_mul]; exact mul_ne_zero (one_sub_mul_ne_zero hab) ha

/-- In a division ring $D$, if $y \neq 1$, then $1 - y \neq 0$. -/
lemma one_sub_ne_zero {y : D} (hy1 : y ≠ 1) : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm

/-- In a division ring $D$, if $y \neq 0$ and $y \neq 1$, then $y^{-1} - 1 \neq 0$. -/
lemma inv_sub_one_ne_zero {y : D} (hy0 : y ≠ 0) (hy1 : y ≠ 1) : y⁻¹ - 1 ≠ 0 :=
  inv_sub_ne_zero hy0 (by rwa [one_mul])

/-- In a division ring $D$, if $y \neq 0$ and $y \neq 1$, then $1 - y^{-1} \neq 0$. -/
lemma one_sub_inv_ne_zero {y : D} (hy0 : y ≠ 0) (hy1 : y ≠ 1) : 1 - y⁻¹ ≠ 0 :=
  sub_inv_ne_zero hy0 (by rwa [one_mul])

/-- In a division ring $D$, $(y - y^2) a = y (1 - y) a$ holds for all $y, a \in D$. -/
lemma sub_sq_mul_eq (y a : D) : (y - y ^ 2) * a = y * (1 - y) * a := by rw [sq, mul_sub, mul_one]

/-- In a division ring $D$, if $a \neq 0$, $y \neq 0$, and $y \neq 1$, then $(y - y^2) a \neq 0$. -/
lemma sub_sq_mul_ne_zero {a y : D} (ha : a ≠ 0) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    (y - y ^ 2) * a ≠ 0 := by
  rw [sub_sq_mul_eq]; exact mul_ne_zero (mul_ne_zero hy0 (one_sub_ne_zero hy1)) ha

/-- **Hua's algebraic identity**: in a division ring $D$, for $a, b \in D$ with $a \neq 0$,
$b \neq 0$, and $a b \neq 1$, one has $(a - a b a)^{-1} = a^{-1} + (b^{-1} - a)^{-1}$. -/
theorem hua_identity {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b ≠ 1) :
    (a - a * b * a)⁻¹ = a⁻¹ + (b⁻¹ - a)⁻¹ := by
  have hmul : (a - a * b * a) * (a⁻¹ + (b⁻¹ - a)⁻¹) = 1 := by
    calc (a - a * b * a) * (a⁻¹ + (b⁻¹ - a)⁻¹)
      _ = (1 - a * b) * a * a⁻¹ + a * b * (b⁻¹ - a) * (b⁻¹ - a)⁻¹ := by
          rw [mul_add, ← sub_mul_self_eq_one_sub_mul_mul, ← sub_mul_self_eq_mul_inv_sub hb]
      _ = (1 - a * b) + a * b := by
          rw [mul_assoc (1 - a * b), mul_inv_cancel₀ ha, mul_one, mul_assoc (a * b),
            mul_inv_cancel₀ (inv_sub_ne_zero hb hab), mul_one]
      _ = 1 := sub_add_cancel 1 (a * b)
  calc (a - a * b * a)⁻¹
    _ = (a - a * b * a)⁻¹ * ((a - a * b * a) * (a⁻¹ + (b⁻¹ - a)⁻¹)) := by rw [hmul, mul_one]
    _ = a⁻¹ + (b⁻¹ - a)⁻¹ := by
        rw [← mul_assoc, inv_mul_cancel₀ (sub_mul_self_ne_zero ha hab), one_mul]

/-- In a division ring $D$, $(a - a b a)^{-1} = a^{-1} - (a - b^{-1})^{-1}$ holds for all
$a, b \in D$ with $a \neq 0$, $b \neq 0$, and $a b \neq 1$. -/
theorem hua_identity_sub {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b ≠ 1) :
    (a - a * b * a)⁻¹ = a⁻¹ - (a - b⁻¹)⁻¹ := by
  rw [hua_identity ha hb hab, ← neg_sub a b⁻¹, inv_neg, ← sub_eq_add_neg]

/-- In a division ring $D$, $(1 - y)^{-1} = 1 + (y^{-1} - 1)^{-1}$ holds for $y \in D$ with
$y \neq 0$ and $y \neq 1$. -/
theorem inv_one_sub_eq_one_add_inv {y : D} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    (1 - y)⁻¹ = 1 + (y⁻¹ - 1)⁻¹ := by
  simpa only [one_mul, mul_one, inv_one] using
    hua_identity (one_ne_zero : (1 : D) ≠ 0) hy0 (by rwa [one_mul])

/-- In a division ring $D$, $(1 - y)^{-1} = 1 - (1 - y^{-1})^{-1}$ holds for $y \in D$ with
$y \neq 0$ and $y \neq 1$. -/
theorem inv_one_sub_eq_one_sub_inv {y : D} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    (1 - y)⁻¹ = 1 - (1 - y⁻¹)⁻¹ := by
  simpa only [one_mul, mul_one, inv_one] using
    hua_identity_sub (one_ne_zero : (1 : D) ≠ 0) hy0 (by rwa [one_mul])

/-- In a division ring $D$, $((y - y^2) a)^{-1} = (y a)^{-1} + ((1 - y) a)^{-1}$ holds for all
$a, y \in D$ with $y \neq 0$ and $y \neq 1$. -/
theorem inv_sub_sq_mul (a : D) {y : D} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    ((y - y ^ 2) * a)⁻¹ = (y * a)⁻¹ + ((1 - y) * a)⁻¹ := by
  have hy : (y - y ^ 2)⁻¹ = y⁻¹ + (1 - y)⁻¹ := by
    simpa only [mul_one, ← sq, inv_one] using
      hua_identity hy0 (one_ne_zero : (1 : D) ≠ 0) (by rwa [mul_one])
  rw [mul_inv_rev, hy, mul_add, ← mul_inv_rev, ← mul_inv_rev]

end DivisionRing

end HuaAlgebraicIdentities

section HuaTheorem

namespace DivisionRing

variable {D E : Type*} [DivisionRing D] [DivisionRing E]

/-- If $\sigma : D \to+ E$ between division rings satisfies $\sigma(1) = 1$ and
$\sigma(x^{-1}) = \sigma(x)^{-1}$ ($x \neq 0$), then $\sigma(x) \neq 0$ for every $x \neq 0$. -/
theorem map_ne_zero_of_map_inv {σ : D →+ E} (h1 : σ 1 = 1)
    (hinv : ∀ x : D, x ≠ 0 → σ x⁻¹ = (σ x)⁻¹) {x : D} (hx : x ≠ 0) : σ x ≠ 0 := by
  intro h0; let y : D := -x
  have hy0 : y ≠ 0 := neg_ne_zero.mpr hx
  have hσy : σ y = 0 := by simp [y, h0]
  have hy1 : y ≠ 1 := fun hy ↦ zero_ne_one (by simpa only [hσy, h1] using congrArg σ hy)
  have heq := congrArg σ (inv_one_sub_eq_one_add_inv hy0 hy1)
  rw [hinv (1 - y) (one_sub_ne_zero hy1), map_sub, h1, hσy, sub_zero, map_add, h1,
    hinv (y⁻¹ - 1) (inv_sub_one_ne_zero hy0 hy1), map_sub, hinv y hy0, hσy, inv_zero, h1,
    zero_sub, inv_neg, (inv_one : (1 : E)⁻¹ = 1), add_neg_cancel] at heq
  exact one_ne_zero heq

/-- Any additive map $\sigma : D \to+ E$ between division rings with $\sigma(1) = 1$ and
$\sigma(x^{-1}) = \sigma(x)^{-1}$ ($x \neq 0$) is injective. -/
theorem injective_of_map_inv {σ : D →+ E} (h1 : σ 1 = 1)
    (hinv : ∀ x : D, x ≠ 0 → σ x⁻¹ = (σ x)⁻¹) : Function.Injective σ :=
  (injective_iff_map_eq_zero σ).mpr fun _ hx ↦
    by_contra fun hne ↦ map_ne_zero_of_map_inv h1 hinv hne hx

/-- For $\sigma : D \to+ E$ between division rings with $\sigma(1) = 1$,
$\sigma(x) \sigma(x^{-1}) = 1$ ($x \neq 0$) holds if and only if $\sigma(x^{-1}) = \sigma(x)^{-1}$
($x \neq 0$). -/
theorem mul_map_inv_eq_one_iff {σ : D →+ E} (h1 : σ 1 = 1) :
    (∀ x : D, x ≠ 0 → σ x * σ x⁻¹ = 1) ↔ (∀ x : D, x ≠ 0 → σ x⁻¹ = (σ x)⁻¹) := by
  refine ⟨fun hmul x hx ↦ ?_, fun hinv x hx ↦ ?_⟩
  · have hσx : σ x ≠ 0 := fun h0 ↦ (zero_ne_one : (0 : E) ≠ 1) (by simpa [h0] using hmul x hx)
    calc σ x⁻¹ = (σ x)⁻¹ * (σ x * σ x⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hσx, one_mul]
      _ = (σ x)⁻¹ := by rw [hmul x hx, mul_one]
  · rw [hinv x hx, mul_inv_cancel₀ (map_ne_zero_of_map_inv h1 hinv hx)]

/-- If $\sigma : D \to+ E$ between division rings satisfies $\sigma(1) = 1$ and
$\sigma(x^{-1}) = \sigma(x)^{-1}$ ($x \neq 0$), then $\sigma(a b a) = \sigma(a)\sigma(b)\sigma(a)$
holds for all $a, b \in D$. -/
theorem map_mul_self_of_map_inv {σ : D →+ E} (h1 : σ 1 = 1)
    (hinv : ∀ x : D, x ≠ 0 → σ x⁻¹ = (σ x)⁻¹) (a b : D) : σ (a * b * a) = σ a * σ b * σ a := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hab : a * b = 1
  · have hba : b = a⁻¹ := by
      calc b = a⁻¹ * (a * b) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        _ = a⁻¹ := by rw [hab, mul_one]
    rw [hab, one_mul, hba, hinv a ha, mul_inv_cancel₀ (map_ne_zero_of_map_inv h1 hinv ha), one_mul]
  · have hσa : σ a ≠ 0 := map_ne_zero_of_map_inv h1 hinv ha
    have hσb : σ b ≠ 0 := map_ne_zero_of_map_inv h1 hinv hb
    have hσab : σ a * σ b ≠ 1 := fun hcon ↦ hab <| by
      have hb_eq : σ b = σ a⁻¹ := by
        calc σ b = (σ a)⁻¹ * (σ a * σ b) := by rw [← mul_assoc, inv_mul_cancel₀ hσa, one_mul]
          _ = σ a⁻¹ := by rw [hcon, mul_one, hinv a ha]
      rw [injective_of_map_inv h1 hinv hb_eq, mul_inv_cancel₀ ha]
    have hD := congrArg σ (hua_identity ha hb hab)
    rw [hinv (a - a * b * a) (sub_mul_self_ne_zero ha hab), map_sub, map_add, hinv a ha,
      hinv (b⁻¹ - a) (inv_sub_ne_zero hb hab), map_sub, hinv b hb] at hD
    exact sub_right_injective (inv_inj.mp (hD.trans (hua_identity hσa hσb hσab).symm))

/-- If $\sigma : D \to+ E$ between division rings satisfies $\sigma(1) = 1$ and
$\sigma(x^{-1}) = \sigma(x)^{-1}$ ($x \neq 0$), then $\sigma(a^2) = \sigma(a)^2$ for all
$a \in D$. -/
theorem map_sq_of_map_inv {σ : D →+ E} (h1 : σ 1 = 1)
    (hinv : ∀ x : D, x ≠ 0 → σ x⁻¹ = (σ x)⁻¹) (a : D) : σ (a ^ 2) = (σ a) ^ 2 := by
  have h := map_mul_self_of_map_inv h1 hinv a 1
  rwa [mul_one, ← sq, h1, mul_one, ← sq] at h

/-- If $\sigma : D \to+ E$ between division rings satisfies $\sigma(1) = 1$ and
$\sigma(x^{-1}) = \sigma(x)^{-1}$ ($x \neq 0$), then
$\sigma(a b c + c b a) = \sigma(a)\sigma(b)\sigma(c) + \sigma(c)\sigma(b)\sigma(a)$ for all
$a, b, c \in D$. -/
theorem map_mul_add_mul_rev_of_map_inv {σ : D →+ E} (h1 : σ 1 = 1)
    (hinv : ∀ x : D, x ≠ 0 → σ x⁻¹ = (σ x)⁻¹) (a b c : D) :
    σ (a * b * c + c * b * a) = σ a * σ b * σ c + σ c * σ b * σ a := by
  have hexp : (a + c) * b * (a + c) = a * b * a + c * b * c + (a * b * c + c * b * a) := by
    noncomm_ring
  have heq := map_mul_self_of_map_inv h1 hinv (a + c) b
  rw [hexp, map_add, map_add, map_mul_self_of_map_inv h1 hinv a b,
    map_mul_self_of_map_inv h1 hinv c b, map_add σ a c] at heq
  linear_combination (norm := noncomm_ring) heq

/-- If $\sigma : D \to+ E$ between division rings satisfies $\sigma(1) = 1$ and
$\sigma(x^{-1}) = \sigma(x)^{-1}$ ($x \neq 0$), then
$(\sigma(a b) - \sigma(a)\sigma(b))(\sigma(a b) - \sigma(b)\sigma(a)) = 0$ for all $a, b \in D$. -/
theorem mul_sub_map_mul_mul_sub_map_mul_rev_of_map_inv {σ : D →+ E} (h1 : σ 1 = 1)
    (hinv : ∀ x : D, x ≠ 0 → σ x⁻¹ = (σ x)⁻¹) (a b : D) :
    (σ (a * b) - σ a * σ b) * (σ (a * b) - σ b * σ a) = 0 := by
  let u : D := a * b
  have hid : u * b * a + a * b * u = u ^ 2 + a * b ^ 2 * a := by dsimp only [u]; noncomm_ring
  have heq := congrArg σ hid
  rw [map_mul_add_mul_rev_of_map_inv h1 hinv u b a, map_add, map_sq_of_map_inv h1 hinv u,
    map_mul_self_of_map_inv h1 hinv a (b ^ 2), map_sq_of_map_inv h1 hinv b] at heq
  dsimp only [u] at heq ⊢
  linear_combination (norm := noncomm_ring) -heq

private lemma forall_or_forall_of_add_of_sub {G : Type*} [AddCommGroup G] {P Q : G → Prop}
    (hP : ∀ x y : G, P x → P y → P (x + y)) (hQ : ∀ x y : G, Q x → Q y → Q (x - y))
    (hor : ∀ x : G, P x ∨ Q x) : (∀ x : G, P x) ∨ (∀ x : G, Q x) := by
  by_contra h
  obtain ⟨x, hx⟩ := not_forall.mp (not_or.mp h).1
  obtain ⟨y, hy⟩ := not_forall.mp (not_or.mp h).2
  rcases hor (x - y) with hPxy | hQxy
  · exact hx (sub_add_cancel x y ▸ hP (x - y) y hPxy ((hor y).resolve_right hy))
  · exact hy (sub_sub_cancel x y ▸ hQ x (x - y) ((hor x).resolve_left hx) hQxy)

/-- **Hua's Theorem**: let $D$ and $E$ be division rings of arbitrary characteristic and let
$\sigma : D \to+ E$ satisfy $\sigma(1) = 1$ and $\sigma(x^{-1}) = \sigma(x)^{-1}$ ($x \neq 0$).
Then $\sigma$ is either multiplicative or anti-multiplicative. -/
theorem hua_theorem {σ : D →+ E} (h1 : σ 1 = 1) (hinv : ∀ x : D, x ≠ 0 → σ x⁻¹ = (σ x)⁻¹) :
    (∀ a b : D, σ (a * b) = σ a * σ b) ∨ (∀ a b : D, σ (a * b) = σ b * σ a) := by
  have hPr (a b₁ b₂ : D) (h₁ : σ (a * b₁) = σ a * σ b₁) (h₂ : σ (a * b₂) = σ a * σ b₂) :
      σ (a * (b₁ + b₂)) = σ a * σ (b₁ + b₂) := by rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
  have hQr (a b₁ b₂ : D) (h₁ : σ (a * b₁) = σ b₁ * σ a) (h₂ : σ (a * b₂) = σ b₂ * σ a) :
      σ (a * (b₁ - b₂)) = σ (b₁ - b₂) * σ a := by rw [mul_sub, map_sub, h₁, h₂, map_sub, sub_mul]
  have hPl (a₁ a₂ b : D) (h₁ : σ (a₁ * b) = σ a₁ * σ b) (h₂ : σ (a₂ * b) = σ a₂ * σ b) :
      σ ((a₁ + a₂) * b) = σ (a₁ + a₂) * σ b := by rw [add_mul, map_add, h₁, h₂, map_add, add_mul]
  have hQl (a₁ a₂ b : D) (h₁ : σ (a₁ * b) = σ b * σ a₁) (h₂ : σ (a₂ * b) = σ b * σ a₂) :
      σ ((a₁ - a₂) * b) = σ b * σ (a₁ - a₂) := by rw [sub_mul, map_sub, h₁, h₂, map_sub, mul_sub]
  refine forall_or_forall_of_add_of_sub (fun a₁ a₂ h₁ h₂ b ↦ hPl a₁ a₂ b (h₁ b) (h₂ b))
    (fun a₁ a₂ h₁ h₂ b ↦ hQl a₁ a₂ b (h₁ b) (h₂ b)) fun a ↦
      forall_or_forall_of_add_of_sub (hPr a) (hQr a) fun b ↦
        (mul_eq_zero.mp (mul_sub_map_mul_mul_sub_map_mul_rev_of_map_inv h1 hinv a b)).imp
          sub_eq_zero.mp sub_eq_zero.mp

/-- Upgrade a unital multiplicative additive map $\sigma : D \to+ E$ to $D \to+* E$. -/
def ringHomOfMapMul (σ : D →+ E) (h1 : σ 1 = 1) (hmul : ∀ a b : D, σ (a * b) = σ a * σ b) :
    D →+* E :=
  { toFun := σ, map_one' := h1, map_mul' := hmul, map_zero' := σ.map_zero, map_add' := σ.map_add }

/-- Definitional unfolding of `DivisionRing.ringHomOfMapMul`. -/
lemma ringHomOfMapMul_def (σ : D →+ E) (h1 : σ 1 = 1)
    (hmul : ∀ a b : D, σ (a * b) = σ a * σ b) :
    ringHomOfMapMul σ h1 hmul =
      { toFun := σ, map_one' := h1, map_mul' := hmul,
        map_zero' := σ.map_zero, map_add' := σ.map_add } := rfl

/-- Evaluating `DivisionRing.ringHomOfMapMul` at $x$ recovers $\sigma(x)$. -/
@[simp, grind =] lemma ringHomOfMapMul_apply (σ : D →+ E) (h1 : σ 1 = 1)
    (hmul : ∀ a b : D, σ (a * b) = σ a * σ b) (x : D) : ringHomOfMapMul σ h1 hmul x = σ x := rfl

/-- Upgrade a unital anti-multiplicative additive map $\sigma : D \to+ E$ to
$D \to+* E^{\mathrm{op}}$. -/
def ringHomOfMapMulRev (σ : D →+ E) (h1 : σ 1 = 1) (hrev : ∀ a b : D, σ (a * b) = σ b * σ a) :
    D →+* Eᵐᵒᵖ :=
  { toFun := fun x ↦ MulOpposite.op (σ x), map_one' := by simp [h1],
    map_mul' := fun a b ↦ by simp [hrev a b], map_zero' := by simp, map_add' := fun a b ↦ by simp }

/-- Definitional unfolding of `DivisionRing.ringHomOfMapMulRev`. -/
lemma ringHomOfMapMulRev_def (σ : D →+ E) (h1 : σ 1 = 1)
    (hrev : ∀ a b : D, σ (a * b) = σ b * σ a) :
    ringHomOfMapMulRev σ h1 hrev =
      { toFun := fun x ↦ MulOpposite.op (σ x), map_one' := by simp [h1],
        map_mul' := fun a b ↦ by simp [hrev a b], map_zero' := by simp,
        map_add' := fun a b ↦ by simp } := rfl

/-- Unwrapping `MulOpposite.unop` of `DivisionRing.ringHomOfMapMulRev` at $x$ recovers
$\sigma(x)$. -/
@[simp, grind =] lemma unop_ringHomOfMapMulRev_apply (σ : D →+ E) (h1 : σ 1 = 1)
    (hrev : ∀ a b : D, σ (a * b) = σ b * σ a) (x : D) :
    (ringHomOfMapMulRev σ h1 hrev x).unop = σ x := rfl

/-- Bundled Hua theorem: if $\sigma : D \to+ E$ between division rings satisfies $\sigma(1) = 1$
and $\sigma(x^{-1}) = \sigma(x)^{-1}$ ($x \neq 0$), then $\sigma$ lifts either to a ring
homomorphism $D \to+* E$ or to $D \to+* E^{\mathrm{op}}$. -/
theorem exists_ringHom_or_op_of_map_inv {σ : D →+ E} (h1 : σ 1 = 1)
    (hinv : ∀ x : D, x ≠ 0 → σ x⁻¹ = (σ x)⁻¹) :
    (∃ φ : D →+* E, ∀ x : D, φ x = σ x) ∨ (∃ ψ : D →+* Eᵐᵒᵖ, ∀ x : D, (ψ x).unop = σ x) :=
  (hua_theorem h1 hinv).imp (fun hmul ↦ ⟨ringHomOfMapMul σ h1 hmul, fun _ ↦ rfl⟩)
    (fun hrev ↦ ⟨ringHomOfMapMulRev σ h1 hrev, fun _ ↦ rfl⟩)

end DivisionRing

end HuaTheorem

section HuaRecurrenceRelations

namespace DivisionRing

variable {D : Type*} [DivisionRing D]

/-- The degree-$n$ Hua auxiliary expression $\Phi_n(y) = 1 - (1 - y)^n + y^n$ on $D$. -/
def huaPhi (n : ℕ) (y : D) : D := 1 - (1 - y) ^ n + y ^ n

/-- Function-level definitional unfolding of `DivisionRing.huaPhi`. -/
lemma huaPhi_def (n : ℕ) : (huaPhi n : D → D) = fun y ↦ 1 - (1 - y) ^ n + y ^ n := rfl

/-- Evaluating `DivisionRing.huaPhi` at $(n, y)$ gives $1 - (1 - y)^n + y^n$. -/
@[simp, defeq, grind =] lemma huaPhi_apply (n : ℕ) (y : D) :
    huaPhi n y = 1 - (1 - y) ^ n + y ^ n := rfl

/-- At degree $0$, $\Phi_0(y) = 1$ for every $y \in D$. -/
lemma huaPhi_zero (y : D) : huaPhi 0 y = 1 := by simp

/-- At degree $1$, $\Phi_1(y) = 2 y$ for every $y \in D$. -/
lemma huaPhi_one (y : D) : huaPhi 1 y = 2 * y := by dsimp only [huaPhi]; noncomm_ring

/-- At degree $2$, $\Phi_2(y) = 2 y$ for every $y \in D$. -/
lemma huaPhi_two (y : D) : huaPhi 2 y = 2 * y := by dsimp only [huaPhi]; noncomm_ring

/-- For $n \ge 1$, $\Phi_n(0) = 0$ in any division ring $D$. -/
lemma huaPhi_zero_right {n : ℕ} (hn : 1 ≤ n) : huaPhi n (0 : D) = 0 := by
  simp [zero_pow (by omega : n ≠ 0)]

/-- For $n \ge 1$, $\Phi_n(1) = 2$ in any division ring $D$. -/
lemma huaPhi_one_right {n : ℕ} (hn : 1 ≤ n) : huaPhi n (1 : D) = 2 := by
  simp only [huaPhi_apply, sub_self, zero_pow (by omega : n ≠ 0), one_pow, sub_zero]; norm_num

/-- On a division ring $D$, if $f, g : D \to+ D$ satisfy $f(x) = x^n g(x^{-1})$ for all nonzero
$x \in D$, then $g(x) = x^n f(x^{-1})$ holds for all nonzero $x \in D$. -/
lemma symm_of_apply_eq_pow_mul_inv {f g : D →+ D} {n : ℕ}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) {x : D} (hx : x ≠ 0) : g x = x ^ n * f x⁻¹ := by
  have hinv := hfg x⁻¹ (inv_ne_zero hx); rw [inv_inv, inv_pow] at hinv
  calc g x = x ^ n * ((x ^ n)⁻¹ * g x) := by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hx), one_mul]
    _ = x ^ n * f x⁻¹ := by rw [← hinv]

/-- On a division ring $D$, if $f, g : D \to+ D$ satisfy $f(x) = x^n g(x^{-1})$ for all nonzero
$x \in D$, then $(f + g)(x) = x^n (f + g)(x^{-1})$ holds for all nonzero $x \in D$. -/
lemma add_apply_eq_pow_mul_inv {f g : D →+ D} {n : ℕ}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) {x : D} (hx : x ≠ 0) :
    (f + g) x = x ^ n * (f + g) x⁻¹ := by
  simp only [AddMonoidHom.add_apply, hfg x hx, symm_of_apply_eq_pow_mul_inv hfg hx, mul_add]; abel

/-- On a division ring $D$, if $f, g : D \to+ D$ satisfy $f(x) = x^n g(x^{-1})$ for all nonzero
$x \in D$, then $(f - g)(x) + x^n (f - g)(x^{-1}) = 0$ holds for all nonzero $x \in D$. -/
lemma sub_apply_add_pow_mul_inv_eq_zero {f g : D →+ D} {n : ℕ}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) {x : D} (hx : x ≠ 0) :
    (f - g) x + x ^ n * (f - g) x⁻¹ = 0 := by
  simp only [AddMonoidHom.sub_apply, hfg x hx, symm_of_apply_eq_pow_mul_inv hfg hx, mul_sub]; abel

/-- **Degree-$0$ Hua difference identity**: on a division ring $D$, if $f, g : D \to+ M$ satisfy
$f(x) = g(x^{-1})$ ($x \neq 0$), then $f(a) - f(a b a) = g(b)$ for $a, b \neq 0$ with
$a b \neq 1$. -/
theorem hua_apply_sub_apply_mul_self {M : Type*} [AddCommGroup M] {f g : D →+ M}
    (hfg : ∀ x : D, x ≠ 0 → f x = g x⁻¹) {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b ≠ 1) :
    f a - f (a * b * a) = g b := by
  have heq := congrArg g (hua_identity ha hb hab)
  rw [map_add, ← hfg (a - a * b * a) (sub_mul_self_ne_zero ha hab), map_sub, ← hfg a ha,
    ← hfg (b⁻¹ - a) (inv_sub_ne_zero hb hab), map_sub, hfg b⁻¹ (inv_ne_zero hb), inv_inv] at heq
  exact heq.trans (add_sub_cancel (f a) (g b))

/-- On a division ring $D$, if $f, g : D \to+ M$ satisfy $f(x) = g(x^{-1})$ ($x \neq 0$), then
$g(a) - g(a b a) = f(b)$ for $a, b \neq 0$ with $a b \neq 1$. -/
theorem hua_apply_sub_apply_mul_self_symm {M : Type*} [AddCommGroup M] {f g : D →+ M}
    (hfg : ∀ x : D, x ≠ 0 → f x = g x⁻¹) {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b ≠ 1) :
    g a - g (a * b * a) = f b :=
  hua_apply_sub_apply_mul_self
    (fun x hx ↦ by simpa only [inv_inv] using (hfg x⁻¹ (inv_ne_zero hx)).symm) ha hb hab

private lemma apply_sq_mul_of_mul_pow_mul_inv_of_commute {h : D →+ D} {c : D} (hc : c ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (hh : ∀ x : D, x ≠ 0 → h x = c * (x ^ n * h x⁻¹)) {a y : D}
    (hcomm : Commute a y) : h (y ^ 2 * a) = huaPhi n y * h (y * a) - y ^ n * h a := by
  have hn0 : n ≠ 0 := by omega
  by_cases ha : a = 0
  · simp [ha]
  by_cases hy0 : y = 0
  · simp [hy0, zero_pow hn0]
  by_cases hy1 : y = 1
  · simp only [hy1, one_pow, one_mul, huaPhi_apply, sub_self, zero_pow hn0, sub_zero]; noncomm_ring
  have hu : (y - y ^ 2) * a ≠ 0 := sub_sq_mul_ne_zero ha hy0 hy1
  have hya : y * a ≠ 0 := mul_ne_zero hy0 ha
  have h1ya : (1 - y) * a ≠ 0 := mul_ne_zero (one_sub_ne_zero hy1) ha
  have heq := congrArg h (inv_sub_sq_mul a hy0 hy1)
  rw [map_add, hh _ (inv_ne_zero hu), hh _ (inv_ne_zero hya), hh _ (inv_ne_zero h1ya),
    inv_inv, inv_inv, inv_inv, ← mul_add] at heq
  have hcancel := mul_left_cancel₀ hc heq
  have hcy1 : Commute y (1 - y) := (Commute.one_right y).sub_right (Commute.refl y)
  have hca1 : Commute (1 - y) a := (Commute.one_left a).sub_left hcomm.symm
  let w : D := ((y - y ^ 2) * a) ^ n
  have ht1 : w * (((y * a)⁻¹) ^ n * h (y * a)) = (1 - y) ^ n * h (y * a) := by
    have hf1 : (y - y ^ 2) * a = (1 - y) * (y * a) := by noncomm_ring
    dsimp only [w]; rw [hf1, (hcy1.symm.mul_right hca1).mul_pow, mul_assoc ((1 - y) ^ n),
      ← mul_assoc ((y * a) ^ n), inv_pow, mul_inv_cancel₀ (pow_ne_zero n hya), one_mul]
  have ht2 : w * ((((1 - y) * a)⁻¹) ^ n * h ((1 - y) * a)) = y ^ n * h ((1 - y) * a) := by
    dsimp only [w]; rw [sub_sq_mul_eq, mul_assoc y (1 - y) a, (hcy1.mul_right hcomm.symm).mul_pow,
      mul_assoc (y ^ n), ← mul_assoc (((1 - y) * a) ^ n), inv_pow,
      mul_inv_cancel₀ (pow_ne_zero n h1ya), one_mul]
  have hmul : w * ((((y - y ^ 2) * a)⁻¹) ^ n * h ((y - y ^ 2) * a)) =
      w * (((y * a)⁻¹) ^ n * h (y * a) + (((1 - y) * a)⁻¹) ^ n * h ((1 - y) * a)) :=
    congrArg (w * ·) hcancel
  rw [mul_add, ht1, ht2] at hmul; dsimp only [w] at hmul
  rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero n hu), one_mul, sub_mul y (y ^ 2) a,
    map_sub, sub_mul 1 y a, one_mul, map_sub] at hmul
  dsimp only [huaPhi]; linear_combination (norm := noncomm_ring) -hmul

/-- **Symmetric degree-$n$ commuting Hua recurrence**: on a division ring $D$, if $1 \le n$ and
$h : D \to+ D$ satisfies $h(x) = x^n h(x^{-1})$ ($x \neq 0$), then
$h(y^2 a) = \Phi_n(y) h(y a) - y^n h(a)$ for commuting $a, y \in D$. -/
theorem apply_sq_mul_of_commute {h : D →+ D} {n : ℕ} (hn : 1 ≤ n)
    (hh : ∀ x : D, x ≠ 0 → h x = x ^ n * h x⁻¹) {a y : D} (hcomm : Commute a y) :
    h (y ^ 2 * a) = huaPhi n y * h (y * a) - y ^ n * h a :=
  apply_sq_mul_of_mul_pow_mul_inv_of_commute (one_ne_zero : (1 : D) ≠ 0) hn
    (fun x hx ↦ by rw [one_mul, hh x hx]) hcomm

/-- **Skew degree-$n$ commuting Hua recurrence**: on a division ring $D$, if $1 \le n$ and
$h : D \to+ D$ satisfies $h(x) + x^n h(x^{-1}) = 0$ ($x \neq 0$), then
$h(y^2 a) = \Phi_n(y) h(y a) - y^n h(a)$ for commuting $a, y \in D$. -/
theorem apply_sq_mul_of_add_pow_mul_inv_of_commute {h : D →+ D} {n : ℕ} (hn : 1 ≤ n)
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0) {a y : D} (hcomm : Commute a y) :
    h (y ^ 2 * a) = huaPhi n y * h (y * a) - y ^ n * h a :=
  apply_sq_mul_of_mul_pow_mul_inv_of_commute (neg_ne_zero.mpr (one_ne_zero : (1 : D) ≠ 0)) hn
    (fun x hx ↦ by rw [neg_one_mul, eq_neg_of_add_eq_zero_left (hh x hx)]) hcomm

private lemma shifted_huaPhi_mul_of_recurrence {h : D →+ D} {n : ℕ}
    (hrec : ∀ a y : D, Commute a y → h (y ^ 2 * a) = huaPhi n y * h (y * a) - y ^ n * h a)
    {a y : D} (hcomm : Commute a y) :
    (huaPhi n (y + 1) - huaPhi n y - 2) * h (y * a) = ((-y) ^ n - y ^ n) * h a := by
  have hy1 := hrec a (y + 1) (hcomm.add_right (Commute.one_right a))
  have hlhs : (y + 1) ^ 2 * a = y ^ 2 * a + (y * a + y * a) + a := by noncomm_ring
  have hrhs : (y + 1) * a = y * a + a := by noncomm_ring
  have hsub : 1 - (y + 1) = -y := by abel
  rw [hlhs, map_add, map_add, map_add, hrec a y hcomm, hrhs, map_add] at hy1
  dsimp only [huaPhi] at hy1 ⊢; rw [hsub] at hy1 ⊢
  linear_combination (norm := noncomm_ring) -hy1

/-- On a division ring $D$, if $1 \le n$ and $h : D \to+ D$ satisfies $h(x) = x^n h(x^{-1})$
($x \neq 0$), then $(\Phi_n(y + 1) - \Phi_n(y) - 2) h(y a) = ((-y)^n - y^n) h(a)$ for commuting
$a, y \in D$. -/
theorem shifted_huaPhi_mul_of_commute {h : D →+ D} {n : ℕ} (hn : 1 ≤ n)
    (hh : ∀ x : D, x ≠ 0 → h x = x ^ n * h x⁻¹) {a y : D} (hcomm : Commute a y) :
    (huaPhi n (y + 1) - huaPhi n y - 2) * h (y * a) = ((-y) ^ n - y ^ n) * h a :=
  shifted_huaPhi_mul_of_recurrence (fun _ _ ↦ apply_sq_mul_of_commute hn hh) hcomm

/-- On a division ring $D$, if $1 \le n$ and $h : D \to+ D$ satisfies $h(x) + x^n h(x^{-1}) = 0$
($x \neq 0$), then $(\Phi_n(y + 1) - \Phi_n(y) - 2) h(y a) = ((-y)^n - y^n) h(a)$ for commuting
$a, y \in D$. -/
theorem shifted_huaPhi_mul_of_add_pow_mul_inv_of_commute {h : D →+ D} {n : ℕ} (hn : 1 ≤ n)
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0) {a y : D} (hcomm : Commute a y) :
    (huaPhi n (y + 1) - huaPhi n y - 2) * h (y * a) = ((-y) ^ n - y ^ n) * h a :=
  shifted_huaPhi_mul_of_recurrence
    (fun _ _ ↦ apply_sq_mul_of_add_pow_mul_inv_of_commute hn hh) hcomm

/-- On a division ring $D$, if $1 \le n$, $h : D \to+ D$ satisfies $h(x) = x^n h(x^{-1})$
($x \neq 0$), and $x, y \in D$ commute with $y \neq 0$ and $y^n = (-y)^n$, then
$(\Phi_n(y + 1) - \Phi_n(y) - 2) h(x) = 0$. -/
theorem shifted_huaPhi_mul_eq_zero_of_pow_eq_neg_pow {h : D →+ D} {n : ℕ} (hn : 1 ≤ n)
    (hh : ∀ x : D, x ≠ 0 → h x = x ^ n * h x⁻¹) {x y : D} (hcomm : Commute x y) (hy : y ≠ 0)
    (hpow : y ^ n = (-y) ^ n) : (huaPhi n (y + 1) - huaPhi n y - 2) * h x = 0 := by
  have h := shifted_huaPhi_mul_of_commute hn hh ((Commute.refl y).inv_left₀.mul_left hcomm)
  rwa [← mul_assoc y y⁻¹ x, mul_inv_cancel₀ hy, one_mul, hpow, sub_self, zero_mul] at h

/-- On a division ring $D$, if $1 \le n$, $h : D \to+ D$ satisfies $h(x) + x^n h(x^{-1}) = 0$
($x \neq 0$), and $x, y \in D$ commute with $y \neq 0$ and $y^n = (-y)^n$, then
$(\Phi_n(y + 1) - \Phi_n(y) - 2) h(x) = 0$. -/
theorem shifted_huaPhi_mul_eq_zero_of_add_pow_mul_inv {h : D →+ D} {n : ℕ} (hn : 1 ≤ n)
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0) {x y : D} (hcomm : Commute x y) (hy : y ≠ 0)
    (hpow : y ^ n = (-y) ^ n) : (huaPhi n (y + 1) - huaPhi n y - 2) * h x = 0 := by
  have h := shifted_huaPhi_mul_of_add_pow_mul_inv_of_commute hn hh
    ((Commute.refl y).inv_left₀.mul_left hcomm)
  rwa [← mul_assoc y y⁻¹ x, mul_inv_cancel₀ hy, one_mul, hpow, sub_self, zero_mul] at h

/-- On a division ring $D$, if $n \ge 1$ is even, $h : D \to+ D$ satisfies $h(x) = x^n h(x^{-1})$
($x \neq 0$), and $x, y \in D$ commute with $y \neq 0$, then
$(\Phi_n(y + 1) - \Phi_n(y) - 2) h(x) = 0$. -/
theorem shifted_huaPhi_mul_eq_zero_of_even {h : D →+ D} {n : ℕ} (heven : Even n) (hn : 1 ≤ n)
    (hh : ∀ x : D, x ≠ 0 → h x = x ^ n * h x⁻¹) {x y : D} (hcomm : Commute x y) (hy : y ≠ 0) :
    (huaPhi n (y + 1) - huaPhi n y - 2) * h x = 0 :=
  shifted_huaPhi_mul_eq_zero_of_pow_eq_neg_pow hn hh hcomm hy (heven.neg_pow y).symm

/-- On a characteristic-$2$ division ring $D$, if $1 \le n$, $h : D \to+ D$ satisfies
$h(x) = x^n h(x^{-1})$ ($x \neq 0$), and $x, y \in D$ commute with $y \neq 0$, then
$(\Phi_n(y + 1) - \Phi_n(y) - 2) h(x) = 0$. -/
theorem shifted_huaPhi_mul_eq_zero_of_charP_two [CharP D 2] {h : D →+ D} {n : ℕ} (hn : 1 ≤ n)
    (hh : ∀ x : D, x ≠ 0 → h x = x ^ n * h x⁻¹) {x y : D} (hcomm : Commute x y) (hy : y ≠ 0) :
    (huaPhi n (y + 1) - huaPhi n y - 2) * h x = 0 := by
  have h2 : (2 : D) = 0 := CharP.cast_eq_zero D 2
  have hneg : -y = y := by linear_combination (norm := noncomm_ring) -h2 * y
  exact shifted_huaPhi_mul_eq_zero_of_pow_eq_neg_pow hn hh hcomm hy (by rw [hneg])

private lemma eq_zero_of_odd_of_mul_pow_mul_inv (h2 : (2 : D) ≠ 0) {h : D →+ D} {c : D} {n : ℕ}
    (hodd : Odd n) (hh : ∀ x : D, x ≠ 0 → h x = c * (x ^ n * h x⁻¹)) : h = 0 := by
  ext x; rw [AddMonoidHom.zero_apply]
  by_cases hx : x = 0
  · simp [hx]
  have hneg := hh (-x) (neg_ne_zero.mpr hx)
  rw [map_neg, hodd.neg_pow, inv_neg, map_neg, neg_mul_neg, ← hh x hx] at hneg
  have htwo : -h x + h x = 0 := neg_add_cancel (h x)
  rw [hneg, ← two_mul] at htwo
  exact (mul_eq_zero.mp htwo).resolve_left h2

/-- On a division ring $D$ with $2 \neq 0$, if $n$ is odd and $h : D \to+ D$ satisfies
$h(x) = x^n h(x^{-1})$ for all nonzero $x \in D$, then $h = 0$. -/
theorem eq_zero_of_odd_of_apply_eq_pow_mul_inv (h2 : (2 : D) ≠ 0) {h : D →+ D} {n : ℕ}
    (hodd : Odd n) (hh : ∀ x : D, x ≠ 0 → h x = x ^ n * h x⁻¹) : h = 0 :=
  eq_zero_of_odd_of_mul_pow_mul_inv (c := 1) h2 hodd fun x hx ↦ by rw [one_mul, hh x hx]

/-- On a division ring $D$ with $2 \neq 0$, if $n$ is odd and $h : D \to+ D$ satisfies
$h(x) + x^n h(x^{-1}) = 0$ for all nonzero $x \in D$, then $h = 0$. -/
theorem eq_zero_of_odd_of_add_pow_mul_inv (h2 : (2 : D) ≠ 0) {h : D →+ D} {n : ℕ}
    (hodd : Odd n) (hh : ∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0) : h = 0 :=
  eq_zero_of_odd_of_mul_pow_mul_inv (c := -1) h2 hodd fun x hx ↦ by
    rw [neg_one_mul, eq_neg_of_add_eq_zero_left (hh x hx)]

/-- On a division ring $D$, if $n \ge 1$ is even and $f : D \to+ D$ satisfies
$f(x) = x^n f(x^{-1})$ ($x \neq 0$), then $2 f(y) = \Phi_n(y) f(1)$ for every $y \in D$. -/
theorem two_mul_apply_eq_huaPhi_mul_apply_one {f : D →+ D} {n : ℕ} (heven : Even n) (hn : 1 ≤ n)
    (hf : ∀ x : D, x ≠ 0 → f x = x ^ n * f x⁻¹) (y : D) : 2 * f y = huaPhi n y * f 1 := by
  have hn0 : n ≠ 0 := by omega
  by_cases hy0 : y = 0
  · simp [hy0, zero_pow hn0]
  by_cases hy1 : y = 1
  · simp only [hy1, huaPhi_apply, sub_self, zero_pow hn0, one_pow, sub_zero]; noncomm_ring
  have h1y : 1 - y ≠ 0 := one_sub_ne_zero hy1
  have h1yinv : 1 - y⁻¹ ≠ 0 := one_sub_inv_ne_zero hy0 hy1
  have hinv_eq : (1 - y⁻¹)⁻¹ = -((1 - y)⁻¹ * y) := by
    have hprod : (1 - y⁻¹) * (-((1 - y)⁻¹ * y)) = 1 := by
      have hcomm : (1 - y) * y⁻¹ = y⁻¹ * (1 - y) := by
        rw [sub_mul, one_mul, mul_sub, mul_one, mul_inv_cancel₀ hy0, inv_mul_cancel₀ hy0]
      have hsub : 1 - y⁻¹ = -((1 - y) * y⁻¹) := by
        rw [sub_mul, one_mul, mul_inv_cancel₀ hy0, neg_sub]
      rw [hsub, neg_mul_neg, hcomm, mul_assoc y⁻¹, ← mul_assoc (1 - y), mul_inv_cancel₀ h1y,
        one_mul, inv_mul_cancel₀ hy0]
    calc (1 - y⁻¹)⁻¹ = (1 - y⁻¹)⁻¹ * ((1 - y⁻¹) * (-((1 - y)⁻¹ * y))) := by rw [hprod, mul_one]
      _ = -((1 - y)⁻¹ * y) := by rw [← mul_assoc, inv_mul_cancel₀ h1yinv, one_mul]
  have hpow : ((1 - y⁻¹)⁻¹) ^ n = ((1 - y) ^ n)⁻¹ * y ^ n := by
    have hcy : Commute ((1 - y)⁻¹) y := ((Commute.one_left y).sub_left (Commute.refl y)).inv_left₀
    rw [hinv_eq, heven.neg_pow, hcy.mul_pow, inv_pow]
  have heq := congrArg f (inv_one_sub_eq_one_sub_inv hy0 hy1)
  rw [map_sub, hf _ (inv_ne_zero h1y), inv_inv, inv_pow, map_sub, hf _ (inv_ne_zero h1yinv),
    inv_inv, hpow, map_sub, mul_assoc (((1 - y) ^ n)⁻¹), mul_sub (y ^ n), ← hf y hy0] at heq
  let w : D := (1 - y) ^ n
  have hmul : w * (((1 - y) ^ n)⁻¹ * (f 1 - f y)) =
      w * (f 1 - ((1 - y) ^ n)⁻¹ * (y ^ n * f 1 - f y)) := congrArg (w * ·) heq
  dsimp only [w] at hmul
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n h1y), one_mul, mul_sub,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n h1y), one_mul] at hmul
  dsimp only [huaPhi]; linear_combination (norm := noncomm_ring) -hmul

/-- On a division ring $D$ with $2 \neq 0$, if $f : D \to+ D$ satisfies $f(x) = x^2 f(x^{-1})$
for all nonzero $x \in D$, then $f(x) = x f(1)$ for every $x \in D$. -/
theorem apply_eq_mul_apply_one_of_apply_eq_sq_mul_self_inv (h2 : (2 : D) ≠ 0) {f : D →+ D}
    (hf : ∀ x : D, x ≠ 0 → f x = x ^ 2 * f x⁻¹) (x : D) : f x = x * f 1 := by
  have heq := two_mul_apply_eq_huaPhi_mul_apply_one (⟨1, rfl⟩ : Even 2) (by decide : 1 ≤ 2) hf x
  rw [huaPhi_two, mul_assoc] at heq
  have hsub : 2 * (f x - x * f 1) = 0 := by rw [mul_sub, heq, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h2)

end DivisionRing

end HuaRecurrenceRelations

section VukmanTheorem

namespace DivisionRing

variable {D : Type*} [DivisionRing D]

/-- On a division ring $D$ with $2 \neq 0$, if $h : D \to+ D$ satisfies
$h(x) + x^2 h(x^{-1}) = 0$ for all nonzero $x \in D$, then $h(y^2) = 2 y h(y)$ holds for all
$y \in D$. -/
lemma apply_sq_of_add_sq_mul_inv (h2 : (2 : D) ≠ 0) {h : D →+ D}
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ 2 * h x⁻¹ = 0) (y : D) : h (y ^ 2) = 2 * y * h y := by
  have h1 : h 1 = 0 := by
    have h1_eq := hh 1 one_ne_zero; rw [one_pow, inv_one, one_mul, ← two_mul] at h1_eq
    exact (mul_eq_zero.mp h1_eq).resolve_left h2
  have hy := apply_sq_mul_of_add_pow_mul_inv_of_commute (by decide : 1 ≤ 2) hh (Commute.one_left y)
  rwa [mul_one, mul_one, h1, mul_zero, sub_zero, huaPhi_two] at hy

/-- On a division ring $D$ with $2 \neq 0$, if $h : D \to+ D$ satisfies
$h(x) + x^2 h(x^{-1}) = 0$ for all nonzero $x \in D$, then $h(x y + y x) = 2 x h(y) + 2 y h(x)$
holds for all $x, y \in D$. -/
lemma apply_mul_add_mul_comm_of_add_sq_mul_inv (h2 : (2 : D) ≠ 0) {h : D →+ D}
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ 2 * h x⁻¹ = 0) (x y : D) :
    h (x * y + y * x) = 2 * x * h y + 2 * y * h x := by
  have hsq := apply_sq_of_add_sq_mul_inv h2 hh
  have hexp : (x + y) ^ 2 = x ^ 2 + (x * y + y * x) + y ^ 2 := by noncomm_ring
  have heq := hsq (x + y); rw [hexp, map_add, map_add, hsq x, hsq y, map_add h x y] at heq
  linear_combination (norm := noncomm_ring) heq

/-- On a division ring $D$ with $2 \neq 0$, if $h : D \to+ D$ satisfies
$h(x) + x^2 h(x^{-1}) = 0$ for all nonzero $x \in D$, then
$h(x y x) = x^2 h(y) + (3 x y - y x) h(x)$ holds for all $x, y \in D$. -/
lemma apply_mul_self_of_add_sq_mul_inv (h2 : (2 : D) ≠ 0) {h : D →+ D}
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ 2 * h x⁻¹ = 0) (x y : D) :
    h (x * y * x) = x ^ 2 * h y + (3 * x * y - y * x) * h x := by
  have hsq := apply_sq_of_add_sq_mul_inv h2 hh
  have hv1 := apply_mul_add_mul_comm_of_add_sq_mul_inv h2 hh
  have hid : x * y * x + x * y * x =
      (x * (x * y + y * x) + (x * y + y * x) * x) - (x ^ 2 * y + y * x ^ 2) := by noncomm_ring
  have heq := congrArg h hid
  rw [map_add, map_sub, hv1 x (x * y + y * x), hv1 x y, hv1 (x ^ 2) y, hsq x] at heq
  have htwo : 2 * (h (x * y * x) - (x ^ 2 * h y + (3 * x * y - y * x) * h x)) = 0 := by
    linear_combination (norm := noncomm_ring) heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp htwo).resolve_left h2)

/-- On a division ring $D$ with $2 \neq 0$, if $h : D \to+ D$ satisfies
$h(x) + x^2 h(x^{-1}) = 0$ for all nonzero $x \in D$, then
$h(x y z + z y x) = (x z + z x) h(y) + (3 x y - y x) h(z) + (3 z y - y z) h(x)$ holds for all
$x, y, z \in D$. -/
lemma apply_mul_add_mul_rev_of_add_sq_mul_inv (h2 : (2 : D) ≠ 0) {h : D →+ D}
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ 2 * h x⁻¹ = 0) (x y z : D) :
    h (x * y * z + z * y * x) =
      (x * z + z * x) * h y + (3 * x * y - y * x) * h z + (3 * z * y - y * z) * h x := by
  have hv2 := apply_mul_self_of_add_sq_mul_inv h2 hh
  have hexp : (x + z) * y * (x + z) = x * y * x + z * y * z + (x * y * z + z * y * x) := by
    noncomm_ring
  have heq := hv2 (x + z) y; rw [hexp, map_add, map_add, hv2 x y, hv2 z y, map_add h x z] at heq
  linear_combination (norm := noncomm_ring) heq

/-- On a division ring $D$ with $2 \neq 0$, if $h : D \to+ D$ satisfies
$h(x) + x^2 h(x^{-1}) = 0$ for all nonzero $x \in D$, then
$[[x, y], y] h(x) + [[x, y], x] h(y) = 0$ holds for all $x, y \in D$. -/
lemma double_commutator_add_of_add_sq_mul_inv (h2 : (2 : D) ≠ 0) {h : D →+ D}
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ 2 * h x⁻¹ = 0) (x y : D) :
    ((x * y - y * x) * y - y * (x * y - y * x)) * h x +
      ((x * y - y * x) * x - x * (x * y - y * x)) * h y = 0 := by
  have hsq := apply_sq_of_add_sq_mul_inv h2 hh
  have hv1 := apply_mul_add_mul_comm_of_add_sq_mul_inv h2 hh
  have hv2 := apply_mul_self_of_add_sq_mul_inv h2 hh
  have hv3 := apply_mul_add_mul_rev_of_add_sq_mul_inv h2 hh
  let u : D := x * y + y * x
  have hid : x * y * u + u * y * x = u ^ 2 + x * y ^ 2 * x - y * x ^ 2 * y := by
    dsimp only [u]; noncomm_ring
  have heq := congrArg h hid
  rw [hv3 x y u, map_sub, map_add h (u ^ 2) (x * y ^ 2 * x), hsq u, hv2 x (y ^ 2), hv2 y (x ^ 2),
    hsq x, hsq y, hv1 x y] at heq
  have htwo : 2 * (((x * y - y * x) * y - y * (x * y - y * x)) * h x +
      ((x * y - y * x) * x - x * (x * y - y * x)) * h y) = 0 := by
    dsimp only [u] at heq; linear_combination (norm := noncomm_ring) heq
  exact (mul_eq_zero.mp htwo).resolve_left h2

/-- On a division ring $D$ with $2 \neq 0$, if $h : D \to+ D$ satisfies
$h(x) + x^2 h(x^{-1}) = 0$ for all nonzero $x \in D$, then $[[x, y], x] h(x) = 0$ holds for all
$x, y \in D$. -/
lemma double_commutator_mul_apply_eq_zero_of_add_sq_mul_inv (h2 : (2 : D) ≠ 0) {h : D →+ D}
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ 2 * h x⁻¹ = 0) (x y : D) :
    ((x * y - y * x) * x - x * (x * y - y * x)) * h x = 0 := by
  have hv4_yx := double_commutator_add_of_add_sq_mul_inv h2 hh x (y + x)
  have hv4_y := double_commutator_add_of_add_sq_mul_inv h2 hh x y
  rw [map_add] at hv4_yx
  have htwo : 2 * (((x * y - y * x) * x - x * (x * y - y * x)) * h x) = 0 := by
    linear_combination (norm := noncomm_ring) hv4_yx - hv4_y
  exact (mul_eq_zero.mp htwo).resolve_left h2

/-- On a division ring $D$ with $2 \neq 0$, if $x \in D$ satisfies $[[x, y], x] = 0$ for all
$y \in D$, then $x$ belongs to the center $Z(D)$. -/
lemma mem_center_of_double_commutator_eq_zero (h2 : (2 : D) ≠ 0) {x : D}
    (hdc : ∀ y : D, (x * y - y * x) * x - x * (x * y - y * x) = 0) : x ∈ Subring.center D := by
  rw [Subring.mem_center_iff]; intro y
  have hy2 := hdc (y ^ 2); have hy := hdc y
  have htwo : 2 * ((x * y - y * x) * (x * y - y * x)) = 0 := by
    linear_combination (norm := noncomm_ring) -hy2 + hy * y + y * hy
  exact (sub_eq_zero.mp (mul_self_eq_zero.mp ((mul_eq_zero.mp htwo).resolve_left h2))).symm

/-- On a division ring $D$ with $2 \neq 0$, any additive map $h : D \to+ D$ satisfying
$h(x) + x^2 h(x^{-1}) = 0$ ($x \neq 0$) vanishes on every $x \notin Z(D)$. -/
lemma apply_eq_zero_of_not_mem_center_of_add_sq_mul_inv (h2 : (2 : D) ≠ 0) {h : D →+ D}
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ 2 * h x⁻¹ = 0) {x : D} (hx : x ∉ Subring.center D) :
    h x = 0 := by
  by_contra hne; refine hx (mem_center_of_double_commutator_eq_zero h2 fun y ↦ ?_)
  exact (mul_eq_zero.mp
    (double_commutator_mul_apply_eq_zero_of_add_sq_mul_inv h2 hh x y)).resolve_right hne

/-- **Vukman's Theorem**: on a noncommutative division ring $D$ with $2 \neq 0$, any additive map
$h : D \to+ D$ satisfying $h(x) + x^2 h(x^{-1}) = 0$ for all $x \neq 0$ vanishes identically. -/
theorem eq_zero_of_add_sq_mul_inv (h2 : (2 : D) ≠ 0) (hnc : ¬ IsMulCommutative D) {h : D →+ D}
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ 2 * h x⁻¹ = 0) : h = 0 := by
  have hex : ∃ u : D, u ∉ Subring.center D := by
    by_contra hall
    exact hnc ⟨⟨fun a b ↦ Subring.mem_center_iff.mp (not_not.mp (not_exists.mp hall b)) a⟩⟩
  obtain ⟨u, hu⟩ := hex; ext z; rw [AddMonoidHom.zero_apply]
  by_cases hz : z ∈ Subring.center D
  · have huz : u + z ∉ Subring.center D := fun hmem ↦
      hu (by simpa only [add_sub_cancel_right] using (Subring.center D).sub_mem hmem hz)
    have h1 := apply_eq_zero_of_not_mem_center_of_add_sq_mul_inv h2 hh huz
    rw [map_add, apply_eq_zero_of_not_mem_center_of_add_sq_mul_inv h2 hh hu, zero_add] at h1
    exact h1
  · exact apply_eq_zero_of_not_mem_center_of_add_sq_mul_inv h2 hh hz

/-- Two-map degree-$2$ equality theorem: on a noncommutative division ring $D$ with $2 \neq 0$, if
$f, g : D \to+ D$ satisfy $f(x) = x^2 g(x^{-1})$ ($x \neq 0$), then $f = g$. -/
theorem eq_of_apply_eq_sq_mul_inv (h2 : (2 : D) ≠ 0) (hnc : ¬ IsMulCommutative D) {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ 2 * g x⁻¹) : f = g :=
  sub_eq_zero.mp (eq_zero_of_add_sq_mul_inv h2 hnc fun _ hx ↦
    sub_apply_add_pow_mul_inv_eq_zero hfg hx)

/-- Two-map degree-$2$ structure theorem: on a noncommutative division ring $D$ with $2 \neq 0$,
if $f, g : D \to+ D$ satisfy $f(x) = x^2 g(x^{-1})$ ($x \neq 0$), then $f(x) = x f(1)$. -/
theorem apply_eq_mul_apply_one_of_apply_eq_sq_mul_inv (h2 : (2 : D) ≠ 0)
    (hnc : ¬ IsMulCommutative D) {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ 2 * g x⁻¹) (x : D) : f x = x * f 1 := by
  have heq := eq_of_apply_eq_sq_mul_inv h2 hnc hfg; subst heq
  exact apply_eq_mul_apply_one_of_apply_eq_sq_mul_self_inv h2 hfg x

end DivisionRing

end VukmanTheorem

section QuaternionAndRatFuncWitnesses

open scoped Polynomial

namespace DivisionRing

/-- Over any ring $R$ with $2 \neq 0$, $\mathrm{Quaternion}\;R$ is noncommutative. -/
theorem not_isMulCommutative_quaternion {R : Type*} [Ring R] (h2 : (2 : R) ≠ 0) :
    ¬ IsMulCommutative (Quaternion R) := by
  intro h; have hij : (1 : R) = -1 := by
    simpa using congrArg (·.imK) (h.is_comm.comm (⟨0, 1, 0, 0⟩ : Quaternion R) ⟨0, 0, 1, 0⟩)
  have htwo : -(1 : R) + 1 = 0 := neg_add_cancel 1
  rw [← hij, one_add_one_eq_two] at htwo; exact h2 htwo

/-- Every additive map $h : \mathrm{Quaternion}\;\mathbb{R} \to+ \mathrm{Quaternion}\;\mathbb{R}$
satisfying $h(x) + x^2 h(x^{-1}) = 0$ for all nonzero $x \in \mathrm{Quaternion}\;\mathbb{R}$
vanishes identically. -/
theorem quaternion_eq_zero_of_add_sq_mul_inv {h : Quaternion ℝ →+ Quaternion ℝ}
    (hh : ∀ x : Quaternion ℝ, x ≠ 0 → h x + x ^ 2 * h x⁻¹ = 0) : h = 0 :=
  eq_zero_of_add_sq_mul_inv (fun h0 ↦ (by norm_num : (1 : ℝ) + 1 ≠ 0)
    (by simpa [← one_add_one_eq_two] using congrArg (·.re) h0))
    (not_isMulCommutative_quaternion (by norm_num : (2 : ℝ) ≠ 0)) hh

/-- On a division ring $D$, right multiplication $x \mapsto x q_0$ satisfies
$f(x) = x^2 f(x^{-1})$ for every $q_0 \in D$ and every nonzero $x \in D$. -/
lemma mulRight_apply_eq_sq_mul_inv {D : Type*} [DivisionRing D] (q₀ : D) {x : D} (hx : x ≠ 0) :
    AddMonoidHom.mulRight q₀ x = x ^ 2 * AddMonoidHom.mulRight q₀ x⁻¹ := by
  simp only [AddMonoidHom.mulRight_apply, sq, mul_assoc x x (x⁻¹ * q₀),
    ← mul_assoc x x⁻¹ q₀, mul_inv_cancel₀ hx, one_mul]

/-- Right multiplication by $i = \langle 0, 1, 0, 0 \rangle$ on $\mathrm{Quaternion}\;\mathbb{R}$
is a nonzero additive endomorphism satisfying $f(x) = x^2 f(x^{-1})$. -/
theorem quaternion_mulRight_i_ne_zero :
    AddMonoidHom.mulRight (⟨0, 1, 0, 0⟩ : Quaternion ℝ) ≠ 0 := by
  intro h; have himI := congrArg (·.imI) (DFunLike.congr_fun h 1); norm_num at himI

/-- Quaternion conjugation on $\mathrm{Quaternion}\;\mathbb{R}$ fixes $1$. -/
lemma quaternion_star_apply_one :
    (starAddEquiv : Quaternion ℝ ≃+ Quaternion ℝ).toAddMonoidHom 1 = 1 := star_one (Quaternion ℝ)

/-- Quaternion conjugation on $\mathrm{Quaternion}\;\mathbb{R}$ commutes with inversion. -/
lemma quaternion_star_apply_inv (x : Quaternion ℝ) :
    (starAddEquiv : Quaternion ℝ ≃+ Quaternion ℝ).toAddMonoidHom x⁻¹ =
      ((starAddEquiv : Quaternion ℝ ≃+ Quaternion ℝ).toAddMonoidHom x)⁻¹ := star_inv₀ x

/-- Quaternion conjugation on $\mathrm{Quaternion}\;\mathbb{R}$ reverses multiplication. -/
lemma quaternion_star_apply_mul_rev (a b : Quaternion ℝ) :
    (starAddEquiv : Quaternion ℝ ≃+ Quaternion ℝ).toAddMonoidHom (a * b) =
      (starAddEquiv : Quaternion ℝ ≃+ Quaternion ℝ).toAddMonoidHom b *
        (starAddEquiv : Quaternion ℝ ≃+ Quaternion ℝ).toAddMonoidHom a := star_mul a b

/-- Quaternion conjugation on $\mathrm{Quaternion}\;\mathbb{R}$ is not multiplicative. -/
theorem quaternion_star_not_map_mul :
    ¬ ∀ a b : Quaternion ℝ,
      (starAddEquiv : Quaternion ℝ ≃+ Quaternion ℝ).toAddMonoidHom (a * b) =
        (starAddEquiv : Quaternion ℝ ≃+ Quaternion ℝ).toAddMonoidHom a *
          (starAddEquiv : Quaternion ℝ ≃+ Quaternion ℝ).toAddMonoidHom b := by
  intro h; have himK := congrArg (·.imK) (h ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩)
  simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, starAddEquiv_apply,
    QuaternionAlgebra.star_mk, Quaternion.imK_mul] at himK
  norm_num at himK

private lemma poly_aeval_dual_fst (K : Type*) [Field K] (p : K[X]) :
    ((Polynomial.aeval (TrivSqZeroExt.inl (algebraMap K[X] (RatFunc K) Polynomial.X) +
      TrivSqZeroExt.inr 1 : TrivSqZeroExt (RatFunc K) (RatFunc K))) p).fst =
      algebraMap K[X] (RatFunc K) p := by
  let ψ : K[X] →ₐ[K] RatFunc K := (TrivSqZeroExt.fstHom K (RatFunc K) (RatFunc K)).comp
    (Polynomial.aeval (TrivSqZeroExt.inl (algebraMap K[X] (RatFunc K) Polynomial.X) +
      TrivSqZeroExt.inr 1))
  have heq : ψ = IsScalarTower.toAlgHom K K[X] (RatFunc K) := by
    apply Polynomial.algHom_ext; simp [ψ]
  simpa [ψ] using DFunLike.congr_fun heq p

/-- The dual-number lift $K(X) \to+* K(X)[\varepsilon]/(\varepsilon^2)$ sending $X \mapsto X +
\varepsilon$ via universal localization of $K[X]$ at its nonzero polynomials. -/
noncomputable def ratFuncDualRingHom (K : Type*) [Field K] :
    RatFunc K →+* TrivSqZeroExt (RatFunc K) (RatFunc K) :=
  IsLocalization.lift (M := nonZeroDivisors K[X])
    (g := (Polynomial.aeval (TrivSqZeroExt.inl (algebraMap K[X] (RatFunc K) Polynomial.X) +
      TrivSqZeroExt.inr 1 : TrivSqZeroExt (RatFunc K) (RatFunc K))).toRingHom)
    (fun y ↦ by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, poly_aeval_dual_fst]
      exact IsLocalization.map_units (RatFunc K) y)

/-- Definitional unfolding of `DivisionRing.ratFuncDualRingHom` via `IsLocalization.lift`. -/
lemma ratFuncDualRingHom_def (K : Type*) [Field K] :
    ratFuncDualRingHom K =
      IsLocalization.lift (M := nonZeroDivisors K[X])
        (g := (Polynomial.aeval (TrivSqZeroExt.inl (algebraMap K[X] (RatFunc K) Polynomial.X) +
          TrivSqZeroExt.inr 1 : TrivSqZeroExt (RatFunc K) (RatFunc K))).toRingHom)
        (fun y ↦ by
          rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, poly_aeval_dual_fst]
          exact IsLocalization.map_units (RatFunc K) y) := rfl

/-- Over any field $K$, the first component of `DivisionRing.ratFuncDualRingHom` at $z \in K(X)$
is $z$. -/
@[simp, grind =] lemma fst_ratFuncDualRingHom (K : Type*) [Field K] (z : RatFunc K) :
    (ratFuncDualRingHom K z).fst = z := by
  let φ : RatFunc K →+* RatFunc K :=
    (TrivSqZeroExt.fstHom K (RatFunc K) (RatFunc K)).toRingHom.comp (ratFuncDualRingHom K)
  suffices φ = RingHom.id (RatFunc K) from DFunLike.congr_fun this z
  refine IsLocalization.ringHom_ext (nonZeroDivisors K[X]) (RingHom.ext fun p ↦ ?_)
  simpa [φ, ratFuncDualRingHom] using poly_aeval_dual_fst K p

/-- Formal differentiation $\frac{d}{dX} : K(X) \to+ K(X)$, defined as the $\varepsilon$-component
of `DivisionRing.ratFuncDualRingHom`. -/
noncomputable def ratFuncDerivAddHom (K : Type*) [Field K] : RatFunc K →+ RatFunc K :=
  (TrivSqZeroExt.sndHom (RatFunc K) (RatFunc K)).toAddMonoidHom.comp
    (ratFuncDualRingHom K).toAddMonoidHom

/-- Definitional unfolding of `DivisionRing.ratFuncDerivAddHom` via
`DivisionRing.ratFuncDualRingHom`. -/
lemma ratFuncDerivAddHom_def (K : Type*) [Field K] :
    ratFuncDerivAddHom K =
      (TrivSqZeroExt.sndHom (RatFunc K) (RatFunc K)).toAddMonoidHom.comp
        (ratFuncDualRingHom K).toAddMonoidHom := rfl

/-- Over any field $K$, the $\varepsilon$-component of `DivisionRing.ratFuncDualRingHom` at
$z \in K(X)$ is `ratFuncDerivAddHom K z`. -/
@[simp, defeq, grind =] lemma snd_ratFuncDualRingHom (K : Type*) [Field K] (z : RatFunc K) :
    (ratFuncDualRingHom K z).snd = ratFuncDerivAddHom K z := rfl

/-- Over any field $K$, `DivisionRing.ratFuncDualRingHom` decomposes as
$z \mapsto z + d(z)\varepsilon$ in $K(X)[\varepsilon]/(\varepsilon^2)$. -/
theorem ratFuncDualRingHom_eq_inl_add_inr (K : Type*) [Field K] (z : RatFunc K) :
    ratFuncDualRingHom K z =
      TrivSqZeroExt.inl z + TrivSqZeroExt.inr (ratFuncDerivAddHom K z) := by
  ext <;> simp

/-- Over any field $K$, `DivisionRing.ratFuncDualRingHom` maps `RatFunc.X` to $X + \varepsilon$. -/
@[simp, grind =] lemma ratFuncDualRingHom_X (K : Type*) [Field K] :
    ratFuncDualRingHom K RatFunc.X =
      TrivSqZeroExt.inl RatFunc.X + TrivSqZeroExt.inr 1 := by
  rw [← RatFunc.algebraMap_X, ratFuncDualRingHom_def, IsLocalization.lift_eq]; simp

/-- Over any field $K$, formal differentiation on $K(X)$ satisfies $d(X) = 1$. -/
@[simp, grind =] lemma ratFuncDerivAddHom_X (K : Type*) [Field K] :
    ratFuncDerivAddHom K RatFunc.X = 1 := by
  rw [← snd_ratFuncDualRingHom, ratFuncDualRingHom_X]; simp

/-- Formal differentiation on $K(X)$ satisfies the Leibniz rule $d(x y) = x\, d(y) + d(x)\, y$. -/
lemma ratFuncDerivAddHom_mul (K : Type*) [Field K] (x y : RatFunc K) :
    ratFuncDerivAddHom K (x * y) = x * ratFuncDerivAddHom K y + ratFuncDerivAddHom K x * y := by
  simpa only [← snd_ratFuncDualRingHom, TrivSqZeroExt.snd_mul, fst_ratFuncDualRingHom,
    smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using
      congrArg TrivSqZeroExt.snd ((ratFuncDualRingHom K).map_mul x y)

/-- Over any field $K$, formal differentiation $d : K(X) \to+ K(X)$ satisfies Vukman's skew
degree-$2$ inversion equation $d(x) + x^2 d(x^{-1}) = 0$ for every nonzero $x \in K(X)$. -/
theorem ratFuncDerivAddHom_add_sq_mul_inv (K : Type*) [Field K] {x : RatFunc K} (hx : x ≠ 0) :
    ratFuncDerivAddHom K x + x ^ 2 * ratFuncDerivAddHom K x⁻¹ = 0 := by
  have hm := ratFuncDerivAddHom_mul K 1 1; rw [one_mul, one_mul, mul_one] at hm
  have h1 : ratFuncDerivAddHom K 1 = 0 := by linear_combination -hm
  have hinv := ratFuncDerivAddHom_mul K x x⁻¹; rw [mul_inv_cancel₀ hx, h1] at hinv
  have hmul : x * (x * ratFuncDerivAddHom K x⁻¹ + ratFuncDerivAddHom K x * x⁻¹) = 0 := by
    rw [← hinv, mul_zero]
  rw [mul_add, ← mul_assoc, ← sq, mul_comm (ratFuncDerivAddHom K x) x⁻¹, ← mul_assoc,
    mul_inv_cancel₀ hx, one_mul, add_comm] at hmul
  exact hmul

/-- On the commutative rational function field $\mathbb{Q}(X)$, formal differentiation satisfies
$d(X) = 1$. -/
theorem ratFuncDerivAddHom_rat_X : ratFuncDerivAddHom ℚ RatFunc.X = 1 :=
  ratFuncDerivAddHom_X ℚ

/-- On the commutative rational function field $\mathbb{Q}(X)$, formal differentiation
`DivisionRing.ratFuncDerivAddHom` over $\mathbb{Q}$ is nonzero. -/
theorem ratFuncDerivAddHom_rat_ne_zero : ratFuncDerivAddHom ℚ ≠ 0 := by
  intro h; have hX := DFunLike.congr_fun h RatFunc.X
  rw [ratFuncDerivAddHom_rat_X, AddMonoidHom.zero_apply] at hX
  exact one_ne_zero hX

end DivisionRing

end QuaternionAndRatFuncWitnesses
