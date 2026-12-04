/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cuspidal Tame Symbols, Periodic $B_2$ Distribution, and Kato Stabilization

Cuspidal boundary calculus for Kato's Euler system on $Y(M, N) \subset X(M, N)$ following
K. Kato (2004), *Astérisque* 295, Prop. 1.8 and §§1.2--1.3, 2.2--2.3, and A. J. Scholl (1998),
*LMS LNS* 254, §§1.2--1.3 and Prop. 1.3.2: leading Laurent germs, exact tame symbols, periodic
$B_2$ distribution, Kato valuation integrality, cusp transport, parabolic liftability, and finite
cyclotomic roots `isPrimitiveRoot_three_five_zmod11` and `isPrimitiveRoot_two_thirtyFive_zmod71`.
-/

@[expose] public section

namespace PaperLib.NumberTheory.EulerSystems.CuspidalTameZero

/-! ### 1. Discrete-Valuation Leading Laurent Germs and Exact Tame Symbol -/

/-- Multiplicative leading Laurent germ $(v_x(f), \mathrm{lead}_x(f))$ at a cusp over $k$. -/
structure LaurentLead (k : Type*) [Field k] where
  /-- Discrete valuation order $\mathrm{ord}_x(f) \in \mathbb{Z}$. -/
  ord : ℤ
  /-- Nonzero leading residue coefficient $\mathrm{lead}_x(f) \in k^\times$. -/
  lead : kˣ

/-- Extensionality of leading Laurent germs by valuation order and leading unit. -/
@[scoped ext] theorem laurentLead_ext {k : Type*} [Field k] {f g : LaurentLead k}
    (hord : f.ord = g.ord) (hlead : f.lead = g.lead) : f = g := by
  rcases f with ⟨o₁, l₁⟩
  rcases g with ⟨o₂, l₂⟩
  exact congrArg₂ LaurentLead.mk hord hlead

/-- Commutative group structure on `LaurentLead k` multiplying leading units and adding orders. -/
scoped instance instCommGroupLaurentLead (k : Type*) [Field k] :
    CommGroup (LaurentLead k) where
  mul a b := ⟨a.ord + b.ord, a.lead * b.lead⟩
  one := ⟨0, 1⟩
  inv a := ⟨-a.ord, a.lead⁻¹⟩
  div a b := ⟨a.ord - b.ord, a.lead / b.lead⟩
  npow n a := ⟨(n : ℤ) * a.ord, a.lead ^ n⟩
  npow_zero a := laurentLead_ext (zero_mul a.ord) (pow_zero a.lead)
  npow_succ n a := laurentLead_ext (by
    change ((n + 1 : ℕ) : ℤ) * a.ord = (n : ℤ) * a.ord + a.ord
    push_cast
    ring) (pow_succ a.lead n)
  zpow n a := ⟨n * a.ord, a.lead ^ n⟩
  zpow_zero' a := laurentLead_ext (zero_mul a.ord) (zpow_zero a.lead)
  zpow_succ' n a := laurentLead_ext (by
    change ((n.succ : ℕ) : ℤ) * a.ord = (n : ℤ) * a.ord + a.ord
    rw [Nat.succ_eq_add_one]
    push_cast
    ring) (by
    rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    exact zpow_add_one a.lead (n : ℤ))
  zpow_neg' n a := laurentLead_ext (by
    change Int.negSucc n * a.ord = -(((n + 1 : ℕ) : ℤ) * a.ord)
    rw [Int.negSucc_eq]
    push_cast
    ring) (zpow_negSucc a.lead n)
  mul_assoc a b c := laurentLead_ext (add_assoc a.ord b.ord c.ord) (mul_assoc a.lead b.lead c.lead)
  one_mul a := laurentLead_ext (zero_add a.ord) (one_mul a.lead)
  mul_one a := laurentLead_ext (add_zero a.ord) (mul_one a.lead)
  div_eq_mul_inv a b := laurentLead_ext (sub_eq_add_neg a.ord b.ord) (div_eq_mul_inv a.lead b.lead)
  inv_mul_cancel a := laurentLead_ext (neg_add_cancel a.ord) (inv_mul_cancel a.lead)
  mul_comm a b := laurentLead_ext (add_comm a.ord b.ord) (mul_comm a.lead b.lead)

/-- Valuation order of a product of germs is the sum of orders. -/
@[scoped simp] theorem laurentLead_mul_ord {k : Type*} [Field k] (f g : LaurentLead k) :
    (f * g).ord = f.ord + g.ord := rfl

/-- Leading unit of a product of germs is the product of leading units. -/
@[scoped simp] theorem laurentLead_mul_lead {k : Type*} [Field k] (f g : LaurentLead k) :
    (f * g).lead = f.lead * g.lead := rfl

/-- Valuation order of an inverse germ is negated. -/
@[scoped simp] theorem laurentLead_inv_ord {k : Type*} [Field k] (f : LaurentLead k) :
    f⁻¹.ord = -f.ord := rfl

/-- Leading unit of an inverse germ is inverted. -/
@[scoped simp] theorem laurentLead_inv_lead {k : Type*} [Field k] (f : LaurentLead k) :
    f⁻¹.lead = f.lead⁻¹ := rfl

/-- Valuation order of a natural-number power of a germ scales by $n$. -/
@[scoped simp] theorem laurentLead_npow_ord {k : Type*} [Field k] (f : LaurentLead k) (n : ℕ) :
    (f ^ n).ord = (n : ℤ) * f.ord := rfl

/-- Leading unit of a natural-number power of a germ is raised to $n$. -/
@[scoped simp] theorem laurentLead_npow_lead {k : Type*} [Field k] (f : LaurentLead k) (n : ℕ) :
    (f ^ n).lead = f.lead ^ n := rfl

/-- Negated leading germ $-f = (v_x(f), -\mathrm{lead}_x(f))$. -/
def negGerm {k : Type*} [Field k] (f : LaurentLead k) : LaurentLead k := ⟨f.ord, -f.lead⟩

/-- Basic involution and factorization properties of `negGerm`. -/
theorem negGerm_properties {k : Type*} [Field k] (f : LaurentLead k) :
    (negGerm f).ord = f.ord ∧ (negGerm f).lead = -f.lead ∧
      negGerm (negGerm f) = f ∧ negGerm f = ⟨0, -1⟩ * f :=
  ⟨rfl, rfl, laurentLead_ext rfl (neg_neg f.lead),
    laurentLead_ext (zero_add f.ord).symm (neg_one_mul f.lead).symm⟩

/-- Exact discrete-valuation tame symbol $\partial_x(f, g) \in k^\times$ on `LaurentLead k`. -/
def tameSym {k : Type*} [Field k] (f g : LaurentLead k) : kˣ :=
  ((-1 : kˣ) ^ (f.ord * g.ord)) * (f.lead ^ g.ord) * (g.lead ^ (-f.ord))

/-- Left identity law $\partial_x(1, g) = 1$. -/
@[scoped simp] theorem tameSym_one_left {k : Type*} [Field k] (g : LaurentLead k) :
    tameSym (1 : LaurentLead k) g = 1 := by
  change ((-1 : kˣ) ^ ((0 : ℤ) * g.ord)) * ((1 : kˣ) ^ g.ord) * (g.lead ^ (-(0 : ℤ))) = 1
  simp

/-- Right identity law $\partial_x(f, 1) = 1$. -/
@[scoped simp] theorem tameSym_one_right {k : Type*} [Field k] (f : LaurentLead k) :
    tameSym f (1 : LaurentLead k) = 1 := by
  change ((-1 : kˣ) ^ (f.ord * 0)) * (f.lead ^ (0 : ℤ)) * ((1 : kˣ) ^ (-f.ord)) = 1
  simp

/-- Left multiplicativity $\partial_x(f_1 f_2, g) = \partial_x(f_1, g) \partial_x(f_2, g)$. -/
theorem tameSym_mul_left {k : Type*} [Field k] (f₁ f₂ g : LaurentLead k) :
    tameSym (f₁ * f₂) g = tameSym f₁ g * tameSym f₂ g := by
  dsimp only [tameSym]
  change ((-1 : kˣ) ^ ((f₁.ord + f₂.ord) * g.ord)) * ((f₁.lead * f₂.lead) ^ g.ord) *
    (g.lead ^ (-(f₁.ord + f₂.ord))) = _
  rw [add_mul, zpow_add, mul_zpow, neg_add, zpow_add]
  ext
  simp only [Units.val_mul]
  ring

/-- Right multiplicativity $\partial_x(f, g_1 g_2) = \partial_x(f, g_1) \partial_x(f, g_2)$. -/
theorem tameSym_mul_right {k : Type*} [Field k] (f g₁ g₂ : LaurentLead k) :
    tameSym f (g₁ * g₂) = tameSym f g₁ * tameSym f g₂ := by
  dsimp only [tameSym]
  change ((-1 : kˣ) ^ (f.ord * (g₁.ord + g₂.ord))) * (f.lead ^ (g₁.ord + g₂.ord)) *
    ((g₁.lead * g₂.lead) ^ (-f.ord)) = _
  rw [mul_add, zpow_add, zpow_add, mul_zpow]
  ext
  simp only [Units.val_mul]
  ring

/-- Tame symbol bundled as a bilinear group homomorphism. -/
def tameSymBihom (k : Type*) [Field k] : LaurentLead k →* LaurentLead k →* kˣ where
  toFun f :=
    { toFun := fun g => tameSym f g
      map_one' := tameSym_one_right f
      map_mul' := fun g₁ g₂ => tameSym_mul_right f g₁ g₂ }
  map_one' := MonoidHom.ext fun g => tameSym_one_left g
  map_mul' f₁ f₂ := MonoidHom.ext fun g => tameSym_mul_left f₁ f₂ g

/-- Evaluation of `tameSymBihom` agrees with `tameSym`. -/
@[scoped simp] theorem tameSymBihom_apply (k : Type*) [Field k] (f g : LaurentLead k) :
    tameSymBihom k f g = tameSym f g := rfl

/-- Left integer-power law $\partial_x(f^n, g) = \partial_x(f, g)^n$. -/
theorem tameSym_zpow_left {k : Type*} [Field k] (f g : LaurentLead k) (n : ℤ) :
    tameSym (f ^ n) g = tameSym f g ^ n :=
  congrArg (fun φ : LaurentLead k →* kˣ => φ g) (MonoidHom.map_zpow (tameSymBihom k) f n)

/-- Right integer-power law $\partial_x(f, g^n) = \partial_x(f, g)^n$. -/
theorem tameSym_zpow_right {k : Type*} [Field k] (f g : LaurentLead k) (n : ℤ) :
    tameSym f (g ^ n) = tameSym f g ^ n :=
  MonoidHom.map_zpow (tameSymBihom k f) g n

private theorem neg_one_unit_inv {k : Type*} [Field k] : (-1 : kˣ)⁻¹ = (-1 : kˣ) :=
  inv_eq_of_mul_eq_one_right (Units.ext (by simp))

private theorem neg_one_unit_sq {k : Type*} [Field k] : (-1 : kˣ) ^ (2 : ℤ) = 1 :=
  zpow_natCast (-1 : kˣ) 2 ▸ Units.ext (by simp)

private theorem neg_one_unit_zpow_even {k : Type*} [Field k] {m : ℤ} (hm : Even m) :
    (-1 : kˣ) ^ m = 1 := by
  rcases hm with ⟨t, rfl⟩
  rw [show t + t = (2 : ℤ) * t by ring, zpow_mul, neg_one_unit_sq, one_zpow]

private theorem two_dvd_mul_sub_one_int (z : ℤ) : (2 : ℤ) ∣ z * (z - 1) := by
  rcases Int.even_or_odd z with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t * (2 * t - 1), by ring⟩
  · exact ⟨(2 * t + 1) * t, by ring⟩

/-- Exact skew-symmetry $\partial_x(g, f) = \partial_x(f, g)^{-1}$. -/
theorem tameSym_symm_inv {k : Type*} [Field k] (f g : LaurentLead k) :
    tameSym g f = (tameSym f g)⁻¹ := by
  dsimp only [tameSym]
  rw [mul_inv_rev, mul_inv_rev, ← zpow_neg, ← zpow_neg, neg_neg, ← inv_zpow, neg_one_unit_inv,
    mul_comm f.ord g.ord]
  ext
  simp only [Units.val_mul]
  ring

/-- Diagonal tame symbol identity $\partial_x(f, f) = (-1)^{v_x(f)}$. -/
theorem tameSym_self {k : Type*} [Field k] (f : LaurentLead k) :
    tameSym f f = (-1 : kˣ) ^ f.ord := by
  dsimp only [tameSym]
  rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  obtain ⟨m, hm⟩ := two_dvd_mul_sub_one_int f.ord
  have heven : Even (f.ord * f.ord - f.ord) :=
    ⟨m, by linarith [show f.ord * (f.ord - 1) = f.ord * f.ord - f.ord by ring]⟩
  rw [show f.ord * f.ord = f.ord + (f.ord * f.ord - f.ord) by ring, zpow_add,
    neg_one_unit_zpow_even heven, mul_one]

/-- Diagonal $2$-torsion law $\partial_x(f, f)^2 = 1$. -/
theorem tameSym_self_sq {k : Type*} [Field k] (f : LaurentLead k) : tameSym f f ^ 2 = 1 := by
  rw [tameSym_self, ← zpow_natCast (_ : kˣ) 2, ← zpow_mul, mul_comm f.ord _, zpow_mul]
  change ((-1 : kˣ) ^ (2 : ℤ)) ^ f.ord = 1
  rw [neg_one_unit_sq, one_zpow]

/-- Exact Bass--Tate law $\partial_x(f, -f) = 1$ on leading Laurent germs. -/
@[scoped simp] theorem tameSym_negGerm {k : Type*} [Field k] (f : LaurentLead k) :
    tameSym f (negGerm f) = 1 := by
  rw [(negGerm_properties f).2.2.2, tameSym_mul_right, tameSym_self]
  have hconst : tameSym f ⟨0, -1⟩ = (-1 : kˣ) ^ (-f.ord) := by simp [tameSym]
  rw [hconst, ← zpow_add, neg_add_cancel, zpow_zero]

/-- Unramified vanishing: two germs of valuation order $0$ have trivial tame symbol. -/
theorem tameSym_of_ord_eq_zero {k : Type*} [Field k] {f g : LaurentLead k}
    (hf : f.ord = 0) (hg : g.ord = 0) : tameSym f g = 1 := by simp [tameSym, hf, hg]

/-- Unramified-left evaluation: if $v_x(f) = 0$ and $v_x(g) = m$, then $\partial_x(f,g)=f(x)^m$. -/
theorem tameSym_of_left_ord_eq_zero {k : Type*} [Field k] {f g : LaurentLead k}
    (hf : f.ord = 0) {m : ℤ} (hg : g.ord = m) : tameSym f g = f.lead ^ m := by
  simp [tameSym, hf, hg]

/-- Ultrametric Steinberg vanishing across all three valuation regimes of $(f, 1 - f)_x$. -/
theorem tame_steinberg_regimes {k : Type*} [Field k] (f : LaurentLead k) :
    (0 < f.ord → tameSym f ⟨0, 1⟩ = 1) ∧
      (∀ h1 : 1 - (f.lead : k) ≠ 0,
        f.ord = 0 → tameSym f ⟨0, Units.mk0 (1 - (f.lead : k)) h1⟩ = 1) ∧
      (f.ord < 0 → tameSym f (negGerm f) = 1) :=
  ⟨fun _ => tameSym_one_right f, fun _ hf0 => tameSym_of_ord_eq_zero hf0 rfl,
    fun _ => tameSym_negGerm f⟩

/-! ### 2. Second Bernoulli Polynomial $B_2(t)$, Raabe Distribution, and Kato Integrality -/

/-- Second Bernoulli polynomial $B_2(X) = X^2 - X + \frac{1}{6} \in \mathbb{Q}[X]$. -/
noncomputable def bernoulliTwoPoly : Polynomial ℚ :=
  Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (1 / 6 : ℚ)

/-- Compatibility of `bernoulliTwoPoly` with `Polynomial.bernoulli 2`. -/
theorem bernoulliTwoPoly_eq_bernoulli : bernoulliTwoPoly = Polynomial.bernoulli 2 := by
  symm
  rw [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.reduceSub,
    Nat.choose_one_right, Nat.cast_ofNat, Nat.sub_self, Nat.choose_self, bernoulli_zero,
    bernoulli_one, bernoulli_two, ← Polynomial.C_mul_X_pow_eq_monomial]
  rw [show (-1 / 2 * 2 : ℚ) = -1 by norm_num, show (6⁻¹ : ℚ) = 1 / 6 by norm_num, map_neg, map_one]
  dsimp only [bernoulliTwoPoly]
  ring

/-- Quadratic second Bernoulli function $B_2(t) = t^2 - t + \frac{1}{6}$ on $\mathbb{Q}$. -/
def bernoulliTwo (t : ℚ) : ℚ := t ^ 2 - t + 1 / 6

/-- Evaluating `bernoulliTwoPoly` at $t \in \mathbb{Q}$ yields `bernoulliTwo t`. -/
@[scoped simp] theorem bernoulliTwoPoly_eval (t : ℚ) :
    bernoulliTwoPoly.eval t = bernoulliTwo t := by simp [bernoulliTwoPoly, bernoulliTwo]

/-- Boundary evaluation $B_2(0) = \frac{1}{6}$. -/
@[scoped simp] theorem bernoulliTwo_zero : bernoulliTwo 0 = 1 / 6 := by norm_num [bernoulliTwo]

/-- Midpoint evaluation $B_2(\frac{1}{2}) = -\frac{1}{12}$. -/
@[scoped simp] theorem bernoulliTwo_half : bernoulliTwo (1 / 2) = -1 / 12 := by
  norm_num [bernoulliTwo]

/-- Reflection symmetry $B_2(1 - t) = B_2(t)$ on $\mathbb{Q}$. -/
theorem bernoulliTwo_one_sub (t : ℚ) : bernoulliTwo (1 - t) = bernoulliTwo t := by
  dsimp only [bernoulliTwo]
  ring

private theorem sum_range_id_rat (m : ℕ) :
    2 * (∑ j ∈ Finset.range m, (j : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem sum_range_sq_rat (m : ℕ) :
    6 * (∑ j ∈ Finset.range m, (j : ℚ) ^ 2) = (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Polynomial Raabe multiplication identity for $B_2$ on $\mathbb{Q}$ ($1 \le m$):
$\sum_{j=0}^{m-1} B_2(u + j/m) = \frac{1}{m} B_2(m u)$. -/
theorem bernoulliTwo_raabe {m : ℕ} (hm : 1 ≤ m) (u : ℚ) :
    ∑ j ∈ Finset.range m, bernoulliTwo (u + (j : ℚ) / (m : ℚ)) =
      (1 / (m : ℚ)) * bernoulliTwo ((m : ℚ) * u) := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  apply mul_left_cancel₀ (show (6 : ℚ) * (m : ℚ) ^ 2 ≠ 0 by positivity)
  rw [Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range m,
      (6 * (m : ℚ) ^ 2) * bernoulliTwo (u + (j : ℚ) / (m : ℚ)) =
        (6 * (m : ℚ) ^ 2 * u ^ 2 - 6 * (m : ℚ) ^ 2 * u + (m : ℚ) ^ 2) +
          (6 * (m : ℚ) * (2 * u - 1)) * (j : ℚ) + 6 * (j : ℚ) ^ 2 := by
    intro j _
    dsimp only [bernoulliTwo]
    field_simp [hm0]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    show (6 * (m : ℚ) * (2 * u - 1)) * (∑ j ∈ Finset.range m, (j : ℚ)) =
      (3 * (m : ℚ) * (2 * u - 1)) * (2 * ∑ j ∈ Finset.range m, (j : ℚ)) by ring,
    sum_range_id_rat m, sum_range_sq_rat m]
  dsimp only [bernoulliTwo]
  field_simp [hm0]
  ring

/-- Periodic Bernoulli function $\widetilde{B}_2(x) = B_2(\langle x \rangle)$ on $\mathbb{Q}$. -/
def periodicB2 (x : ℚ) : ℚ := bernoulliTwo (Int.fract x)

/-- Evaluation of $\widetilde{B}_2(0) = \frac{1}{6}$. -/
@[scoped simp] theorem periodicB2_zero : periodicB2 0 = 1 / 6 := by simp [periodicB2]

/-- Evaluation of $\widetilde{B}_2(\frac{1}{2}) = -\frac{1}{12}$. -/
@[scoped simp] theorem periodicB2_half : periodicB2 (1 / 2) = -1 / 12 := by
  rw [periodicB2, show Int.fract (1 / 2 : ℚ) = 1 / 2 from
    Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩, bernoulliTwo_half]

/-- Integer shift invariance $\widetilde{B}_2(x + n) = \widetilde{B}_2(x)$ on $\mathbb{Q}$. -/
@[scoped simp] theorem periodicB2_add_int (x : ℚ) (n : ℤ) :
    periodicB2 (x + (n : ℚ)) = periodicB2 x := by simp [periodicB2, Int.fract_add_intCast]

/-- Even reflection symmetry $\widetilde{B}_2(-x) = \widetilde{B}_2(x)$ on $\mathbb{Q}$. -/
theorem periodicB2_neg (x : ℚ) : periodicB2 (-x) = periodicB2 x := by
  dsimp only [periodicB2]
  by_cases hx : Int.fract x = 0
  · rw [hx, Int.fract_neg_eq_zero.mpr hx]
  · rw [Int.fract_neg hx, bernoulliTwo_one_sub]

private theorem sum_bij_zmod_val {M : Type*} [AddCommMonoid M] (k : ℤ) {m : ℕ} (hm : 1 ≤ m)
    (f : ℕ → M) :
    (∑ j ∈ Finset.range m, f (((k + (j : ℤ)) % (m : ℤ)).natAbs)) =
      ∑ r ∈ Finset.range m, f r := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  refine Finset.sum_bij (fun j _ => ((k + (j : ℤ)) % (m : ℤ)).natAbs) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    have hnn := Int.emod_nonneg (k + (j : ℤ)) hmZ.ne'
    have hlt := Int.emod_lt_of_pos (k + (j : ℤ)) hmZ
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ hEq
    rw [Finset.mem_range] at hj₁ hj₂
    have hnn1 := Int.emod_nonneg (k + (j₁ : ℤ)) hmZ.ne'
    have hnn2 := Int.emod_nonneg (k + (j₂ : ℤ)) hmZ.ne'
    have hEqZ : (k + (j₁ : ℤ)) % (m : ℤ) = (k + (j₂ : ℤ)) % (m : ℤ) := by omega
    have hjmod := Int.ModEq.add_left_cancel' k (hEqZ : (k + (j₁ : ℤ)) ≡ (k + (j₂ : ℤ)) [ZMOD m])
    change (j₁ : ℤ) % (m : ℤ) = (j₂ : ℤ) % (m : ℤ) at hjmod
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hjmod
    exact_mod_cast hjmod
  · intro r hr
    rw [Finset.mem_range] at hr
    let j : ℕ := (((r : ℤ) - k) % (m : ℤ)).natAbs
    have hnn := Int.emod_nonneg ((r : ℤ) - k) hmZ.ne'
    have hlt := Int.emod_lt_of_pos ((r : ℤ) - k) hmZ
    refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Int.natAbs_of_nonneg hnn, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl (m : ℤ)),
      ← Int.add_emod, add_sub_cancel, Int.emod_eq_of_lt (by omega) (by omega), Int.natAbs_natCast]

/-- Raabe--Kubert distribution law for the periodic second Bernoulli function $\widetilde{B}_2$
($1 \le m$): $\sum_{j=0}^{m-1} \widetilde{B}_2(x + j/m) = \frac{1}{m}\widetilde{B}_2(m x)$. -/
theorem periodicB2_raabe {m : ℕ} (hm : 1 ≤ m) (x : ℚ) :
    ∑ j ∈ Finset.range m, periodicB2 (x + (j : ℚ) / (m : ℚ)) =
      (1 / (m : ℚ)) * periodicB2 ((m : ℚ) * x) := by
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  let k : ℤ := ⌊(m : ℚ) * x⌋
  let u : ℚ := Int.fract ((m : ℚ) * x)
  have hmx : (m : ℚ) * x = (k : ℚ) + u := (Int.floor_add_fract ((m : ℚ) * x)).symm
  have hstep : ∀ j ∈ Finset.range m,
      periodicB2 (x + (j : ℚ) / (m : ℚ)) =
        periodicB2 ((u + ((((k + (j : ℤ)) % (m : ℤ)).natAbs : ℕ) : ℚ)) / (m : ℚ)) := by
    intro j _
    let q : ℤ := (k + (j : ℤ)) / (m : ℤ)
    let r : ℕ := ((k + (j : ℤ)) % (m : ℤ)).natAbs
    have hrZ : (r : ℤ) = (k + (j : ℤ)) % (m : ℤ) :=
      Int.natAbs_of_nonneg (Int.emod_nonneg _ hmZ.ne')
    have hdivQ : (m : ℚ) * (q : ℚ) + (r : ℚ) = (k : ℚ) + (j : ℚ) := by
      exact_mod_cast (hrZ.symm ▸ Int.mul_ediv_add_emod (k + (j : ℤ)) (m : ℤ) :
        (m : ℤ) * q + (r : ℤ) = k + (j : ℤ))
    have hx_eq : x + (j : ℚ) / (m : ℚ) = (u + (r : ℚ)) / (m : ℚ) + (q : ℚ) := by
      rw [show x = ((k : ℚ) + u) / (m : ℚ) by rw [← hmx, mul_div_cancel_left₀ x hmQ.ne']]
      field_simp [hmQ.ne']
      linarith
    rw [hx_eq, periodicB2_add_int]
  rw [Finset.sum_congr rfl hstep,
    sum_bij_zmod_val k hm (fun r => periodicB2 ((u + (r : ℚ)) / (m : ℚ)))]
  have hfract : ∀ r ∈ Finset.range m,
      periodicB2 ((u + (r : ℚ)) / (m : ℚ)) = bernoulliTwo (u / (m : ℚ) + (r : ℚ) / (m : ℚ)) := by
    intro r hr
    have hu0 : 0 ≤ u := Int.fract_nonneg _
    have hu1 : u < 1 := Int.fract_lt_one _
    have hr_le : (r : ℚ) + 1 ≤ (m : ℚ) := by exact_mod_cast Finset.mem_range.mp hr
    dsimp only [periodicB2]
    rw [Int.fract_eq_self.mpr ⟨div_nonneg (by positivity) hmQ.le,
      (div_lt_one hmQ).mpr (by linarith)⟩, add_div]
  rw [Finset.sum_congr rfl hfract, bernoulliTwo_raabe hm (u / (m : ℚ)), mul_div_cancel₀ u hmQ.ne']
  rfl

/-- Unstabilized rational Siegel $q^{1/N}$-valuation order $\frac{N}{2}\widetilde{B}_2(a/N)$ at
the cusp $\infty$ (for positive level $N \ge 1$). -/
def unstabSiegelOrd (N : ℕ) (a : ℤ) : ℚ :=
  ((N : ℚ) / 2) * periodicB2 ((a : ℚ) / (N : ℚ))

/-- Kato's ${}_c$-stabilized rational $q^{1/N}$-valuation order at the cusp $\infty$ ($N \ge 1$):
$\frac{N}{2}\bigl(c^2 \widetilde{B}_2(a/N) - \widetilde{B}_2(ca/N)\bigr)$. -/
def katoStabOrd (N : ℕ) (c : ℕ) (a : ℤ) : ℚ :=
  ((N : ℚ) / 2) * ((c : ℚ) ^ 2 * periodicB2 ((a : ℚ) / (N : ℚ)) -
    periodicB2 (((c : ℚ) * (a : ℚ)) / (N : ℚ)))

/-- Exact closed integer formula for Kato's ${}_c$-stabilized $q^{1/N}$-order at $\infty$. -/
def katoStabOrdInt (N : ℕ) (c : ℕ) (a : ℤ) : ℤ :=
  let r : ℤ := a % (N : ℤ)
  let k : ℤ := ((c : ℤ) * r) / (N : ℤ)
  let r' : ℤ := ((c : ℤ) * r) % (N : ℤ)
  (N : ℤ) * ((k * (k - 1)) / 2) + k * r' -
    r * (((c : ℤ) * ((c : ℤ) - 1)) / 2) + (N : ℤ) * (((c : ℤ) ^ 2 - 1) / 12)

private theorem not_two_dvd_of_coprime_six {c : ℕ} (hc : Nat.Coprime c 6) : ¬ (2 ∣ c) :=
  fun hd2 => by
    have hg : 2 ∣ Nat.gcd c 6 := Nat.dvd_gcd hd2 (by decide)
    rw [hc.gcd_eq_one] at hg
    omega

/-- Every natural number $c$ coprime to $6$ satisfies $24 \mid c^2 - 1$ in $\mathbb{Z}$. -/
theorem twentyFour_dvd_sq_sub_one_of_coprime_six {c : ℕ} (hc : Nat.Coprime c 6) :
    (24 : ℤ) ∣ (c : ℤ) ^ 2 - 1 := by
  have h2 := not_two_dvd_of_coprime_six hc
  have h3 : ¬ (3 ∣ c) := fun hd3 => by
    have hg : 3 ∣ Nat.gcd c 6 := Nat.dvd_gcd hd3 (by decide)
    rw [hc.gcd_eq_one] at hg
    omega
  let q : ℤ := (c / 12 : ℕ)
  let r : ℤ := (c % 12 : ℕ)
  have hdiv : (c : ℤ) = 12 * q + r := by
    dsimp only [q, r]
    exact_mod_cast (Nat.div_add_mod c 12).symm
  have hmod : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 := by omega
  rcases hmod with hr | hr | hr | hr
  · exact ⟨6 * q ^ 2 + q, by
      linear_combination ((c : ℤ) + 12 * q + r) * hdiv + (24 * q + r + 1) * hr⟩
  · exact ⟨6 * q ^ 2 + 5 * q + 1, by
      linear_combination ((c : ℤ) + 12 * q + r) * hdiv + (24 * q + r + 5) * hr⟩
  · exact ⟨6 * q ^ 2 + 7 * q + 2, by
      linear_combination ((c : ℤ) + 12 * q + r) * hdiv + (24 * q + r + 7) * hr⟩
  · exact ⟨6 * q ^ 2 + 11 * q + 5, by
      linear_combination ((c : ℤ) + 12 * q + r) * hdiv + (24 * q + r + 11) * hr⟩

/-- Every natural number $c$ coprime to $6$ satisfies $12 \mid c^2 - 1$ in $\mathbb{Z}$. -/
theorem twelve_dvd_sq_sub_one_of_coprime_six {c : ℕ} (hc : Nat.Coprime c 6) :
    (12 : ℤ) ∣ (c : ℤ) ^ 2 - 1 := by
  obtain ⟨m, hm⟩ := twentyFour_dvd_sq_sub_one_of_coprime_six hc
  exact ⟨2 * m, by linarith⟩

private theorem fract_int_div_nat (N : ℕ) [NeZero N] (a : ℤ) :
    Int.fract ((a : ℚ) / (N : ℚ)) = ((a % (N : ℤ) : ℤ) : ℚ) / (N : ℚ) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hNZ : (0 : ℤ) < (N : ℤ) := by omega
  have hNQ : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hNZ
  refine Int.fract_eq_iff.mpr ⟨div_nonneg (by exact_mod_cast Int.emod_nonneg a hNZ.ne') hNQ.le,
    (div_lt_one hNQ).mpr (by exact_mod_cast Int.emod_lt_of_pos a hNZ), ⟨a / (N : ℤ), ?_⟩⟩
  have hdivQ : (N : ℚ) * ((a / (N : ℤ) : ℤ) : ℚ) + ((a % (N : ℤ) : ℤ) : ℚ) = (a : ℚ) := by
    exact_mod_cast Int.mul_ediv_add_emod a (N : ℤ)
  field_simp [hNQ.ne']
  linarith

private theorem int_ediv_cast_rat {a b : ℤ} (hd : b ∣ a) (hb : b ≠ 0) :
    ((a / b : ℤ) : ℚ) = (a : ℚ) / (b : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  rw [Int.mul_ediv_cancel_left _ hb, Int.cast_mul, mul_div_cancel_left₀ _ hbQ]

/-- Kato Prop. 1.8(1) exact valuation identity: for every level $N \ge 1$, every $c$ with
$\gcd(c, 6) = 1$, and every $a \in \mathbb{Z}$, `katoStabOrdInt N c a` casts to `katoStabOrd`. -/
theorem katoStabOrdInt_cast_eq (N : ℕ) [NeZero N] {c : ℕ} (hc : Nat.Coprime c 6) (a : ℤ) :
    (katoStabOrdInt N c a : ℚ) = katoStabOrd N c a := by
  have hNQ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let r : ℤ := a % (N : ℤ)
  let k : ℤ := ((c : ℤ) * r) / (N : ℤ)
  let r' : ℤ := ((c : ℤ) * r) % (N : ℤ)
  have hca_mod : ((c : ℤ) * a) % (N : ℤ) = r' := by
    dsimp only [r, r']
    rw [Int.mul_emod (c : ℤ) a, Int.mul_emod (c : ℤ) (a % (N : ℤ)),
      Int.emod_emod_of_dvd a (dvd_refl (N : ℤ))]
  have hr'Q : (r' : ℚ) = (c : ℚ) * (r : ℚ) - (N : ℚ) * (k : ℚ) := by
    have hcrQ : (N : ℚ) * (k : ℚ) + (r' : ℚ) = (c : ℚ) * (r : ℚ) := by
      exact_mod_cast Int.mul_ediv_add_emod ((c : ℤ) * r) (N : ℤ)
    linarith
  have hm2kQ := int_ediv_cast_rat (two_dvd_mul_sub_one_int k) (by decide)
  have hm2cQ := int_ediv_cast_rat (two_dvd_mul_sub_one_int (c : ℤ)) (by decide)
  have hm12Q := int_ediv_cast_rat (twelve_dvd_sq_sub_one_of_coprime_six hc) (by decide)
  change (((N : ℤ) * ((k * (k - 1)) / 2) + k * r' - r * (((c : ℤ) * ((c : ℤ) - 1)) / 2) +
    (N : ℤ) * (((c : ℤ) ^ 2 - 1) / 12) : ℤ) : ℚ) = katoStabOrd N c a
  dsimp only [katoStabOrd, periodicB2, bernoulliTwo]
  have hf2 : Int.fract (((c : ℚ) * (a : ℚ)) / (N : ℚ)) = (r' : ℚ) / (N : ℚ) := by
    rw [show ((c : ℚ) * (a : ℚ)) / (N : ℚ) = (((c : ℤ) * a : ℤ) : ℚ) / (N : ℚ) by simp,
      fract_int_div_nat N ((c : ℤ) * a), hca_mod]
  rw [fract_int_div_nat N a, hf2]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_one,
    Int.cast_ofNat, Int.cast_natCast, hm2kQ, hm2cQ, hm12Q, hr'Q]
  field_simp [hNQ]
  ring

/-- Integrality of Kato's ${}_c$-stabilized cuspidal valuation order whenever $\gcd(c, 6) = 1$. -/
theorem katoStabOrd_integrality (N : ℕ) [NeZero N] {c : ℕ} (hc : Nat.Coprime c 6) (a : ℤ) :
    ∃ m : ℤ, (m : ℚ) = katoStabOrd N c a :=
  ⟨katoStabOrdInt N c a, katoStabOrdInt_cast_eq N hc a⟩

/-- At $a = 0$, `katoStabOrdInt N c 0` equals $N \cdot \frac{c^2 - 1}{12}$. -/
@[scoped simp] theorem katoStabOrdInt_zero (N c : ℕ) :
    katoStabOrdInt N c 0 = (N : ℤ) * (((c : ℤ) ^ 2 - 1) / 12) := by simp [katoStabOrdInt]

/-- When $\gcd(c, 6) = 1$, `katoStabOrdInt N c 0` is an even integer for all $N$. -/
theorem even_katoStabOrdInt_zero (N : ℕ) {c : ℕ} (hc : Nat.Coprime c 6) :
    Even (katoStabOrdInt N c 0) := by
  rw [katoStabOrdInt_zero]
  obtain ⟨m, hm⟩ := twentyFour_dvd_sq_sub_one_of_coprime_six hc
  rw [show (c : ℤ) ^ 2 - 1 = 12 * (2 * m) by linarith, Int.mul_ediv_cancel_left _ (by decide)]
  exact ⟨(N : ℤ) * m, by ring⟩

/-- Periodicity of `katoStabOrdInt` modulo $N$ and even reflection invariance. -/
theorem katoStabOrdInt_symmetries (N : ℕ) [NeZero N] {c : ℕ} (hc : Nat.Coprime c 6) (a q : ℤ) :
    katoStabOrdInt N c (a + q * (N : ℤ)) = katoStabOrdInt N c a ∧
      katoStabOrdInt N c (-a) = katoStabOrdInt N c a := by
  refine ⟨by simp only [katoStabOrdInt, Int.add_mul_emod_self_right], ?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [katoStabOrdInt_cast_eq N hc (-a), katoStabOrdInt_cast_eq N hc a]
  dsimp only [katoStabOrd]
  have h1 : ((-a : ℤ) : ℚ) / (N : ℚ) = -((a : ℚ) / (N : ℚ)) := by simp [div_eq_mul_inv]
  have h2 : ((c : ℚ) * ((-a : ℤ) : ℚ)) / (N : ℚ) = -(((c : ℚ) * (a : ℚ)) / (N : ℚ)) := by
    simp [div_eq_mul_inv, mul_neg]
  rw [h1, h2, periodicB2_neg, periodicB2_neg]

/-! ### 3. $\mathrm{SL}_2(\mathbb{Z})$ Cusp Transport and Kato--Scholl Exact Tame Residue -/

/-- Scalar multiplication of a torsion pair $p \in (\mathbb{Z}/L\mathbb{Z})^2$ by $c$. -/
def scaleTors (L : ℕ) (c : ℕ) (p : ZMod L × ZMod L) : ZMod L × ZMod L :=
  ((c : ZMod L) * p.1, (c : ZMod L) * p.2)

/-- Iterated scalar multiplication on $(\mathbb{Z}/L\mathbb{Z})^2$ multiplies scalars. -/
@[scoped simp] theorem scaleTors_scaleTors (L : ℕ) (c₁ c₂ : ℕ) (p : ZMod L × ZMod L) :
    scaleTors L c₁ (scaleTors L c₂ p) = scaleTors L (c₁ * c₂) p :=
  Prod.ext (by simp [scaleTors, Nat.cast_mul, mul_assoc])
    (by simp [scaleTors, Nat.cast_mul, mul_assoc])

private theorem scaleTors_val (L c : ℕ) (pt : ZMod L × ZMod L) :
    (scaleTors L c pt).1.val = (c * pt.1.val) % L ∧
      (scaleTors L c pt).2.val = (c * pt.2.val) % L := by
  dsimp only [scaleTors]
  exact ⟨by rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod],
    by rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]⟩

/-- Right $\mathrm{SL}_2(\mathbb{Z})$ cusp-transport action
$(\alpha, \beta) \mapsto (\alpha \gamma_{00} + \beta \gamma_{10},\, \alpha \gamma_{01} + \beta
\gamma_{11})$ on $(\mathbb{Z}/L\mathbb{Z})^2$. -/
def torsCuspAct (L : ℕ) (p : ZMod L × ZMod L)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ZMod L × ZMod L :=
  (p.1 * (γ.1 0 0 : ZMod L) + p.2 * (γ.1 1 0 : ZMod L),
   p.1 * (γ.1 0 1 : ZMod L) + p.2 * (γ.1 1 1 : ZMod L))

/-- Identity matrix $1 \in \mathrm{SL}_2(\mathbb{Z})$ acts trivially on torsion pairs. -/
@[scoped simp] theorem torsCuspAct_one (L : ℕ) (p : ZMod L × ZMod L) :
    torsCuspAct L p 1 = p :=
  Prod.ext (by simp [torsCuspAct]) (by simp [torsCuspAct])

/-- Right group action law `torsCuspAct L p (γ * δ) = torsCuspAct L (torsCuspAct L p γ) δ`. -/
theorem torsCuspAct_mul (L : ℕ) (p : ZMod L × ZMod L)
    (γ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    torsCuspAct L p (γ * δ) = torsCuspAct L (torsCuspAct L p γ) δ := by
  ext
  · simp only [torsCuspAct, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, Int.cast_add, Int.cast_mul]
    ring
  · simp only [torsCuspAct, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, Int.cast_add, Int.cast_mul]
    ring

/-- The zero torsion pair $(0, 0)$ is fixed by every $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
@[scoped simp] theorem torsCuspAct_zero (L : ℕ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    torsCuspAct L (0, 0) γ = (0, 0) := by simp [torsCuspAct]

/-- `torsCuspAct` commutes with scalar multiplication `scaleTors`. -/
theorem torsCuspAct_scaleTors (L : ℕ) (c : ℕ) (p : ZMod L × ZMod L)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    torsCuspAct L (scaleTors L c p) γ = scaleTors L c (torsCuspAct L p γ) := by
  ext
  · dsimp only [torsCuspAct, scaleTors]
    ring
  · dsimp only [torsCuspAct, scaleTors]
    ring

/-- Nonvanishing of torsion indices is preserved under $\mathrm{SL}_2(\mathbb{Z})$ transport. -/
theorem torsCuspAct_eq_zero_iff (L : ℕ) (p : ZMod L × ZMod L)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    torsCuspAct L p γ = (0, 0) ↔ p = (0, 0) := by
  refine ⟨fun h => ?_, fun hp => by rw [hp, torsCuspAct_zero]⟩
  have hinv := congrArg (fun q => torsCuspAct L q γ⁻¹) h
  rwa [← torsCuspAct_mul, mul_inv_cancel, torsCuspAct_one, torsCuspAct_zero] at hinv

/-- Nonvanishing of `scaleTors L c p` is preserved under right $\mathrm{SL}_2(\mathbb{Z})$
cusp transport. -/
theorem scaleTors_torsCuspAct_ne_zero (L c : ℕ) {p : ZMod L × ZMod L}
    (hcp : scaleTors L c p ≠ (0, 0)) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    scaleTors L c (torsCuspAct L p γ) ≠ (0, 0) :=
  torsCuspAct_scaleTors L c p γ ▸ mt (torsCuspAct_eq_zero_iff L _ γ).mp hcp

/-- If $\gcd(c, L) = 1$, then `scaleTors L c p` is nonzero whenever $p \neq (0, 0)$. -/
theorem scaleTors_ne_zero_of_coprime (L : ℕ) {c : ℕ} (hcL : Nat.Coprime c L)
    {p : ZMod L × ZMod L} (hp : p ≠ (0, 0)) : scaleTors L c p ≠ (0, 0) := by
  intro h0
  have hbez : (c : ℤ) * Nat.gcdA c L + (L : ℤ) * Nat.gcdB c L = 1 := by
    simpa [hcL.gcd_eq_one] using (Nat.gcd_eq_gcd_ab c L).symm
  have hc_inv : (Nat.gcdA c L : ZMod L) * (c : ZMod L) = 1 := by
    simpa [mul_comm] using congrArg (Int.cast : ℤ → ZMod L) hbez
  have h1 : (c : ZMod L) * p.1 = 0 := congrArg Prod.fst h0
  have h2 : (c : ZMod L) * p.2 = 0 := congrArg Prod.snd h0
  apply hp
  ext
  · rw [← one_mul p.1, ← hc_inv, mul_assoc, h1, mul_zero]
  · rw [← one_mul p.2, ← hc_inv, mul_assoc, h2, mul_zero]

/-- Canonical embedding $(x \bmod M,\, y \bmod N) \mapsto (\frac{L}{M}x,\, \frac{L}{N}y)$ of
asymmetric $Y(M, N)$ torsion indices into $(\mathbb{Z}/\mathrm{lcm}(M, N)\mathbb{Z})^2$. -/
def mnTorsEmbed (M N : ℕ) (x : ZMod M) (y : ZMod N) :
    ZMod (Nat.lcm M N) × ZMod (Nat.lcm M N) :=
  ((((Nat.lcm M N / M : ℕ) : ZMod (Nat.lcm M N)) * (x.val : ZMod (Nat.lcm M N))),
   (((Nat.lcm M N / N : ℕ) : ZMod (Nat.lcm M N)) * (y.val : ZMod (Nat.lcm M N))))

private theorem div_lcm_pos {A L : ℕ} (hL : 0 < L) (hdvd : A ∣ L) : 0 < L / A := by
  have hmul : (L / A) * A = L := Nat.div_mul_cancel hdvd
  by_contra hle
  rw [Nat.eq_zero_of_not_pos hle, zero_mul] at hmul
  exact hL.ne hmul

private theorem lcm_scale_val {A L : ℕ} [NeZero A] (hL0 : 0 < L) (hdvd : A ∣ L) (x : ZMod A) :
    (((L / A : ℕ) : ZMod L) * (x.val : ZMod L)).val = (L / A) * x.val := by
  have hmul : (L / A) * A = L := Nat.div_mul_cancel hdvd
  have hpos : 0 < L / A := div_lcm_pos hL0 hdvd
  rw [← Nat.cast_mul, @ZMod.val_natCast L,
    Nat.mod_eq_of_lt (lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left x.val_lt hpos) hmul)]

/-- Injectivity of `mnTorsEmbed M N` for positive levels $M, N$. -/
theorem mnTorsEmbed_injective (M N : ℕ) [NeZero M] [NeZero N] :
    Function.Injective2 (mnTorsEmbed M N) := by
  intro x₁ x₂ y₁ y₂ hEq
  have hL0 : 0 < Nat.lcm M N := Nat.lcm_pos (Nat.pos_of_ne_zero (NeZero.ne M))
    (Nat.pos_of_ne_zero (NeZero.ne N))
  have h1 := congrArg (fun p => p.1.val) hEq
  have h2 := congrArg (fun p => p.2.val) hEq
  dsimp only [mnTorsEmbed] at h1 h2
  rw [lcm_scale_val hL0 (Nat.dvd_lcm_left M N), lcm_scale_val hL0 (Nat.dvd_lcm_left M N)] at h1
  rw [lcm_scale_val hL0 (Nat.dvd_lcm_right M N), lcm_scale_val hL0 (Nat.dvd_lcm_right M N)] at h2
  exact ⟨ZMod.val_injective M (Nat.eq_of_mul_eq_mul_left
      (div_lcm_pos hL0 (Nat.dvd_lcm_left M N)) h1),
    ZMod.val_injective N (Nat.eq_of_mul_eq_mul_left
      (div_lcm_pos hL0 (Nat.dvd_lcm_right M N)) h2)⟩

/-- Constant-term cyclotomic factor at $\infty$: equals $1 - \zeta^v \in k^\times$ when $u = 0$
and $1 \in k^\times$ when $u \neq 0$. -/
noncomputable def siegelZeroFactor (L : ℕ) [NeZero L] {k : Type*} [Field k] (ζ : k)
    (hζ : IsPrimitiveRoot ζ L) (p : ZMod L × ZMod L) (hp : p ≠ (0, 0)) : kˣ :=
  if h1 : p.1 = 0 then
    Units.mk0 (1 - ζ ^ p.2.val) (by
      have hv : p.2 ≠ 0 := fun h2 => hp (Prod.ext h1 h2)
      have hval_ne : p.2.val ≠ 0 := fun h0 => hv (ZMod.val_injective L (by simpa using h0))
      exact sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hval_ne p.2.val_lt).symm)
  else
    1

/-- Evaluation of `siegelZeroFactor` when $p_1 = 0$. -/
@[scoped simp] theorem siegelZeroFactor_val_of_fst_eq_zero (L : ℕ) [NeZero L] {k : Type*}
    [Field k] (ζ : k) (hζ : IsPrimitiveRoot ζ L) {p : ZMod L × ZMod L} (hp : p ≠ (0, 0))
    (h1 : p.1 = 0) : (siegelZeroFactor L ζ hζ p hp : k) = 1 - ζ ^ p.2.val := by
  dsimp only [siegelZeroFactor]
  split_ifs
  rfl

/-- Evaluation of `siegelZeroFactor` when $p_1 \neq 0$. -/
@[scoped simp] theorem siegelZeroFactor_of_fst_ne_zero (L : ℕ) [NeZero L] {k : Type*} [Field k]
    (ζ : k) (hζ : IsPrimitiveRoot ζ L) {p : ZMod L × ZMod L} (hp : p ≠ (0, 0)) (h1 : p.1 ≠ 0) :
    siegelZeroFactor L ζ hζ p hp = 1 := by
  dsimp only [siegelZeroFactor]
  split_ifs with h0
  · exact absurd h0 h1
  · rfl

/-- Leading unit in $k^\times$ at $\infty$ of Kato's ${}_c$-stabilized Siegel unit ${}_c g_p$. -/
noncomputable def katoSiegelInfLead (L : ℕ) [NeZero L] {k : Type*} [Field k] (ζ : k)
    (hζ : IsPrimitiveRoot ζ L) (c : ℕ) (p : ZMod L × ZMod L) (hp : p ≠ (0, 0))
    (hcp : scaleTors L c p ≠ (0, 0)) : kˣ :=
  let ζu : kˣ := Units.mk0 ζ (hζ.ne_zero (NeZero.ne L))
  let q : ℕ := (c * p.1.val) / L
  ((-ζu ^ p.2.val) ^ (-(((c * (c - 1)) / 2 : ℕ) : ℤ))) * ((-1 : kˣ) ^ q) *
    (ζu ^ (q * c * p.2.val)) *
    (siegelZeroFactor L ζ hζ p hp ^ (c ^ 2) / siegelZeroFactor L ζ hζ (scaleTors L c p) hcp)

/-- Leading `LaurentLead k` germ at $\infty$ of Kato's ${}_c$-stabilized Siegel unit ${}_c g_p$. -/
noncomputable def katoSiegelInfGerm (L : ℕ) [NeZero L] {k : Type*} [Field k] (ζ : k)
    (hζ : IsPrimitiveRoot ζ L) (c : ℕ) (p : ZMod L × ZMod L) (hp : p ≠ (0, 0))
    (hcp : scaleTors L c p ≠ (0, 0)) : LaurentLead k :=
  ⟨katoStabOrdInt L c (p.1.val : ℤ), katoSiegelInfLead L ζ hζ c p hp hcp⟩

/-- Leading `LaurentLead k` germ of ${}_c g_p$ at a cusp $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
noncomputable def katoSiegelCuspGerm (L : ℕ) [NeZero L] {k : Type*} [Field k] (ζ : k)
    (hζ : IsPrimitiveRoot ζ L) (c : ℕ) (p : ZMod L × ZMod L) (hp : p ≠ (0, 0))
    (hcp : scaleTors L c p ≠ (0, 0)) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    LaurentLead k :=
  katoSiegelInfGerm L ζ hζ c (torsCuspAct L p γ) (mt (torsCuspAct_eq_zero_iff L p γ).mp hp)
    (scaleTors_torsCuspAct_ne_zero L c hcp γ)

/-- At $\gamma = 1 \in \mathrm{SL}_2(\mathbb{Z})$, `katoSiegelCuspGerm` is `katoSiegelInfGerm`. -/
@[scoped simp] theorem katoSiegelCuspGerm_one (L : ℕ) [NeZero L] {k : Type*} [Field k] (ζ : k)
    (hζ : IsPrimitiveRoot ζ L) (c : ℕ) (p : ZMod L × ZMod L) (hp : p ≠ (0, 0))
    (hcp : scaleTors L c p ≠ (0, 0)) :
    katoSiegelCuspGerm L ζ hζ c p hp hcp 1 = katoSiegelInfGerm L ζ hζ c p hp hcp := by
  apply laurentLead_ext
  · simp [katoSiegelCuspGerm, katoSiegelInfGerm]
  · dsimp only [katoSiegelCuspGerm, katoSiegelInfGerm]
    congr 1
    exact torsCuspAct_one L p

/-- Exact $\mathrm{SL}_2(\mathbb{Z})$ cusp-transport equivariance of `katoSiegelCuspGerm`. -/
theorem katoSiegelCuspGerm_mul (L : ℕ) [NeZero L] {k : Type*} [Field k] (ζ : k)
    (hζ : IsPrimitiveRoot ζ L) (c : ℕ) (p : ZMod L × ZMod L) (hp : p ≠ (0, 0))
    (hcp : scaleTors L c p ≠ (0, 0)) (γ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    katoSiegelCuspGerm L ζ hζ c p hp hcp (γ * δ) =
      katoSiegelCuspGerm L ζ hζ c (torsCuspAct L p γ) (mt (torsCuspAct_eq_zero_iff L p γ).mp hp)
        (scaleTors_torsCuspAct_ne_zero L c hcp γ) δ := by
  apply laurentLead_ext
  · simp [katoSiegelCuspGerm, katoSiegelInfGerm, torsCuspAct_mul]
  · dsimp only [katoSiegelCuspGerm, katoSiegelInfGerm]
    congr 1
    exact torsCuspAct_mul L p γ δ

/-- Cuspidal tame residue in $k^\times$ of $\{{}_c g_p,\, {}_d g_q\}$ at $\gamma$. -/
noncomputable def cuspBeilinsonResidue (L : ℕ) [NeZero L] {k : Type*} [Field k] (ζ : k)
    (hζ : IsPrimitiveRoot ζ L) (c d : ℕ) (p q : ZMod L × ZMod L) (hp : p ≠ (0, 0))
    (hcp : scaleTors L c p ≠ (0, 0)) (hq : q ≠ (0, 0)) (hdq : scaleTors L d q ≠ (0, 0))
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : kˣ :=
  tameSym (katoSiegelCuspGerm L ζ hζ c p hp hcp γ) (katoSiegelCuspGerm L ζ hζ d q hq hdq γ)

/-- $\mathrm{SL}_2(\mathbb{Z})$-equivariance of `cuspBeilinsonResidue` across all cusps. -/
theorem cuspBeilinsonResidue_mul (L : ℕ) [NeZero L] {k : Type*} [Field k] (ζ : k)
    (hζ : IsPrimitiveRoot ζ L) (c d : ℕ) (p q : ZMod L × ZMod L) (hp : p ≠ (0, 0))
    (hcp : scaleTors L c p ≠ (0, 0)) (hq : q ≠ (0, 0)) (hdq : scaleTors L d q ≠ (0, 0))
    (γ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    cuspBeilinsonResidue L ζ hζ c d p q hp hcp hq hdq (γ * δ) =
      cuspBeilinsonResidue L ζ hζ c d (torsCuspAct L p γ) (torsCuspAct L q γ)
        (mt (torsCuspAct_eq_zero_iff L p γ).mp hp) (scaleTors_torsCuspAct_ne_zero L c hcp γ)
        (mt (torsCuspAct_eq_zero_iff L q γ).mp hq) (scaleTors_torsCuspAct_ne_zero L d hdq γ) δ := by
  dsimp only [cuspBeilinsonResidue]
  rw [katoSiegelCuspGerm_mul, katoSiegelCuspGerm_mul]

/-- Skew-symmetry of `cuspBeilinsonResidue` upon swapping $({}_c g_p, {}_d g_q)$. -/
theorem cuspBeilinsonResidue_symm_inv (L : ℕ) [NeZero L] {k : Type*} [Field k] (ζ : k)
    (hζ : IsPrimitiveRoot ζ L) (c d : ℕ) (p q : ZMod L × ZMod L) (hp : p ≠ (0, 0))
    (hcp : scaleTors L c p ≠ (0, 0)) (hq : q ≠ (0, 0)) (hdq : scaleTors L d q ≠ (0, 0))
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    cuspBeilinsonResidue L ζ hζ d c q p hq hdq hp hcp γ =
      (cuspBeilinsonResidue L ζ hζ c d p q hp hcp hq hdq γ)⁻¹ :=
  tameSym_symm_inv _ _

private theorem lcm_div_mul_natCast_ne_zero {A L : ℕ} (hA : 3 ≤ A) (hL0 : 0 < L)
    (hdvd : A ∣ L) {c : ℕ} (hcA : Nat.Coprime c A) :
    ((c : ZMod L) * ((L / A : ℕ) : ZMod L)) ≠ 0 := by
  intro h0
  have hq_mul : (L / A) * A = L := Nat.div_mul_cancel hdvd
  have hq_pos : 0 < L / A := div_lcm_pos hL0 hdvd
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
  have hmul_dvd : (L / A) * A ∣ (L / A) * c := by
    rw [hq_mul, mul_comm]
    exact h0
  have hdvdA : A ∣ c := (Nat.mul_dvd_mul_iff_left hq_pos).mp hmul_dvd
  have hg : A ∣ Nat.gcd c A := Nat.dvd_gcd hdvdA (dvd_refl A)
  rw [hcA.gcd_eq_one] at hg
  have hle1 : A ≤ 1 := Nat.le_of_dvd (by decide) hg
  omega

/-- Nonvanishing of `mnTorsEmbed M N 1 0` and its $c$-multiple when $3 \le M$ and $\gcd(c, M)=1$. -/
theorem mnFirstEmbed_ne_zero (M N : ℕ) (hM : 3 ≤ M) (hN : 3 ≤ N) {c : ℕ}
    (hcM : Nat.Coprime c M) :
    mnTorsEmbed M N 1 0 ≠ (0, 0) ∧
      scaleTors (Nat.lcm M N) c (mnTorsEmbed M N 1 0) ≠ (0, 0) := by
  have hL0 : 0 < Nat.lcm M N := Nat.lcm_pos (by omega) (by omega)
  have hval1 : (1 : ZMod M).val = 1 := @ZMod.val_one M ⟨by omega⟩
  have hc1 := lcm_div_mul_natCast_ne_zero hM hL0 (Nat.dvd_lcm_left M N) (Nat.coprime_one_left M)
  have hcc := lcm_div_mul_natCast_ne_zero hM hL0 (Nat.dvd_lcm_left M N) hcM
  exact ⟨fun h => hc1 (by simpa [mnTorsEmbed, hval1] using congrArg Prod.fst h),
    fun h => hcc (by simpa [scaleTors, mnTorsEmbed, hval1] using congrArg Prod.fst h)⟩

/-- Nonvanishing of `mnTorsEmbed M N 0 1` and its $d$-multiple when $3 \le N$ and $\gcd(d, N)=1$. -/
theorem mnSecondEmbed_ne_zero (M N : ℕ) (hM : 3 ≤ M) (hN : 3 ≤ N) {d : ℕ}
    (hdN : Nat.Coprime d N) :
    mnTorsEmbed M N 0 1 ≠ (0, 0) ∧
      scaleTors (Nat.lcm M N) d (mnTorsEmbed M N 0 1) ≠ (0, 0) := by
  have hL0 : 0 < Nat.lcm M N := Nat.lcm_pos (by omega) (by omega)
  have hval1 : (1 : ZMod N).val = 1 := @ZMod.val_one N ⟨by omega⟩
  have hd1 := lcm_div_mul_natCast_ne_zero hN hL0 (Nat.dvd_lcm_right M N) (Nat.coprime_one_left N)
  have hdd := lcm_div_mul_natCast_ne_zero hN hL0 (Nat.dvd_lcm_right M N) hdN
  exact ⟨fun h => hd1 (by simpa [mnTorsEmbed, hval1] using congrArg Prod.snd h),
    fun h => hdd (by simpa [scaleTors, mnTorsEmbed, hval1] using congrArg Prod.snd h)⟩

/-- Cuspidal tame residue on $X(M, N)$ ($3 \le M,\, 3 \le N$) of Kato's canonical Beilinson element
${}_{c, d} z_{M, N} = \{{}_c g_{1/M, 0},\, {}_d g_{0, 1/N}\}$ at any cusp
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
noncomputable def katoCanonicalResidueMN (M N : ℕ) (hM : 3 ≤ M) (hN : 3 ≤ N)
    {k : Type*} [Field k] (ζ : k) (hζ : IsPrimitiveRoot ζ (Nat.lcm M N)) (c d : ℕ)
    (hc : Nat.Coprime c (6 * M)) (hd : Nat.Coprime d (6 * N))
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : kˣ :=
  @cuspBeilinsonResidue (Nat.lcm M N) ⟨(Nat.lcm_pos (by omega) (by omega)).ne'⟩ k _ ζ hζ c d
    (mnTorsEmbed M N 1 0) (mnTorsEmbed M N 0 1)
    (mnFirstEmbed_ne_zero M N hM hN (hc.coprime_dvd_right (Nat.dvd_mul_left M 6))).1
    (mnFirstEmbed_ne_zero M N hM hN (hc.coprime_dvd_right (Nat.dvd_mul_left M 6))).2
    (mnSecondEmbed_ne_zero M N hM hN (hd.coprime_dvd_right (Nat.dvd_mul_left N 6))).1
    (mnSecondEmbed_ne_zero M N hM hN (hd.coprime_dvd_right (Nat.dvd_mul_left N 6))).2
    γ

/-- Kato Prop. 1.8(2) and Scholl Prop. 1.3.2 exact residue formula at the cusp $\infty$
($\gamma = 1 \in \mathrm{SL}_2(\mathbb{Z})$): the tame residue of ${}_{c, d} z_{M, N}$ at $\infty$
equals the stabilized $N$-cyclotomic leading unit of ${}_d g_{0, 1/N}$ raised to
$-\mathrm{ord}_\infty({}_c g_{1/M, 0})$. -/
theorem katoCanonicalResidueMN_one (M N : ℕ) (hM : 3 ≤ M) (hN : 3 ≤ N)
    {k : Type*} [Field k] (ζ : k) (hζ : IsPrimitiveRoot ζ (Nat.lcm M N)) (c d : ℕ)
    (hc : Nat.Coprime c (6 * M)) (hd : Nat.Coprime d (6 * N)) :
    katoCanonicalResidueMN M N hM hN ζ hζ c d hc hd 1 =
      (@katoSiegelInfLead (Nat.lcm M N) ⟨(Nat.lcm_pos (by omega) (by omega)).ne'⟩ k _ ζ hζ d
        (mnTorsEmbed M N 0 1)
        (mnSecondEmbed_ne_zero M N hM hN (hd.coprime_dvd_right (Nat.dvd_mul_left N 6))).1
        (mnSecondEmbed_ne_zero M N hM hN (hd.coprime_dvd_right (Nat.dvd_mul_left N 6))).2) ^
        (-katoStabOrdInt (Nat.lcm M N) c ((Nat.lcm M N / M : ℕ) : ℤ)) := by
  have hL0 : 0 < Nat.lcm M N := Nat.lcm_pos (by omega) (by omega)
  let instL : NeZero (Nat.lcm M N) := ⟨hL0.ne'⟩
  let instM : NeZero M := ⟨by omega⟩
  have hcM : Nat.Coprime c M := hc.coprime_dvd_right (Nat.dvd_mul_left M 6)
  have hd6 : Nat.Coprime d 6 := hd.coprime_dvd_right (Nat.dvd_mul_right 6 N)
  dsimp only [katoCanonicalResidueMN, cuspBeilinsonResidue]
  rw [@katoSiegelCuspGerm_one (Nat.lcm M N) instL, @katoSiegelCuspGerm_one (Nat.lcm M N) instL]
  dsimp only [katoSiegelInfGerm, tameSym]
  have hp1_ne : (mnTorsEmbed M N 1 0).1 ≠ 0 := fun h0 =>
    (mnFirstEmbed_ne_zero M N hM hN hcM).1 (Prod.ext h0 (by simp [mnTorsEmbed]))
  have hcp1_ne : (scaleTors (Nat.lcm M N) c (mnTorsEmbed M N 1 0)).1 ≠ 0 := fun h0 =>
    (mnFirstEmbed_ne_zero M N hM hN hcM).2 (Prod.ext h0 (by simp [scaleTors, mnTorsEmbed]))
  have hp2_zero : (mnTorsEmbed M N 1 0).2.val = 0 := by simp [mnTorsEmbed]
  have hp1_val : (mnTorsEmbed M N 1 0).1.val = Nat.lcm M N / M := by
    dsimp only [mnTorsEmbed]
    rw [@lcm_scale_val M (Nat.lcm M N) instM hL0 (Nat.dvd_lcm_left M N) 1,
      @ZMod.val_one M ⟨by omega⟩, mul_one]
  have heven_ord2 : Even (katoStabOrdInt (Nat.lcm M N) d
      ((mnTorsEmbed M N 0 1).1.val : ℤ)) := by
    rw [show (mnTorsEmbed M N 0 1).1.val = 0 by simp [mnTorsEmbed], Nat.cast_zero]
    exact even_katoStabOrdInt_zero (Nat.lcm M N) hd6
  have hsign1 := neg_one_unit_zpow_even (k := k) (heven_ord2.mul_left
    (katoStabOrdInt (Nat.lcm M N) c ((mnTorsEmbed M N 1 0).1.val : ℤ)))
  have hlead1_sq : (@katoSiegelInfLead (Nat.lcm M N) instL k _ ζ hζ c (mnTorsEmbed M N 1 0)
      (mnFirstEmbed_ne_zero M N hM hN hcM).1
      (mnFirstEmbed_ne_zero M N hM hN hcM).2) ^ (2 : ℤ) = 1 := by
    dsimp only [katoSiegelInfLead]
    rw [@siegelZeroFactor_of_fst_ne_zero (Nat.lcm M N) instL _ _ ζ hζ _ _ hp1_ne,
      @siegelZeroFactor_of_fst_ne_zero (Nat.lcm M N) instL _ _ ζ hζ _ _ hcp1_ne, hp2_zero]
    simp only [pow_zero, mul_zero, one_pow, div_one, mul_one]
    rw [show (-(1 : kˣ)) = (-1 : kˣ) by simp, ← zpow_natCast (-1 : kˣ), ← zpow_add, ← zpow_mul,
      mul_comm _ (2 : ℤ), zpow_mul, neg_one_unit_sq, one_zpow]
  rcases heven_ord2 with ⟨t, ht⟩
  have hlead1_even : (@katoSiegelInfLead (Nat.lcm M N) instL k _ ζ hζ c (mnTorsEmbed M N 1 0)
      (mnFirstEmbed_ne_zero M N hM hN hcM).1 (mnFirstEmbed_ne_zero M N hM hN hcM).2) ^
      (katoStabOrdInt (Nat.lcm M N) d ((mnTorsEmbed M N 0 1).1.val : ℤ)) = 1 := by
    rw [ht, show t + t = (2 : ℤ) * t by ring, zpow_mul, hlead1_sq, one_zpow]
  rw [hsign1, hlead1_even, one_mul, one_mul, hp1_val]

/-! ### 4. Kato $(c_1, c_2)$-Stabilization Cocycle and Parabolic Liftability -/

private theorem periodicB2_scaleTors_div (L : ℕ) [NeZero L] (a c : ℕ) (pt : ZMod L × ZMod L) :
    periodicB2 (((a : ℚ) * ((scaleTors L c pt).1.val : ℚ)) / (L : ℚ)) =
      periodicB2 (((a : ℚ) * (c : ℚ) * (pt.1.val : ℚ)) / (L : ℚ)) := by
  have hL0 : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  let q : ℕ := (c * pt.1.val) / L
  have hdiv : L * q + (scaleTors L c pt).1.val = c * pt.1.val := by
    rw [(scaleTors_val L c pt).1]
    exact Nat.div_add_mod (c * pt.1.val) L
  have hdivQ : (c : ℚ) * (pt.1.val : ℚ) = (L : ℚ) * (q : ℚ) + ((scaleTors L c pt).1.val : ℚ) := by
    exact_mod_cast hdiv.symm
  let aq : ℤ := (a * q : ℕ)
  have hsh : ((a : ℚ) * (c : ℚ) * (pt.1.val : ℚ)) / (L : ℚ) =
      ((a : ℚ) * ((scaleTors L c pt).1.val : ℚ)) / (L : ℚ) + (aq : ℚ) := by
    have haq : (aq : ℚ) = (a : ℚ) * (q : ℚ) := by simp [aq]
    rw [haq, mul_assoc (a : ℚ), hdivQ]
    field_simp [hL0]
    ring
  rw [hsh, periodicB2_add_int]

private theorem two_mul_choose_two_odd {c : ℕ} (hc_odd : ¬ (2 ∣ c)) :
    2 * (((c * (c - 1)) / 2 : ℕ) : ℤ) = (c : ℤ) * ((c : ℤ) - 1) := by
  have hdiv : 2 * ((c * (c - 1)) / 2) = c * (c - 1) :=
    Nat.mul_div_cancel' (by
      rcases Nat.even_or_odd c with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (2 * t - 1), by omega⟩
      · refine ⟨(2 * t + 1) * t, ?_⟩
        rw [Nat.add_sub_cancel]
        ring)
  rcases eq_or_ne c 0 with rfl | hc_pos
  · simp at hc_odd
  · have hcast : (2 : ℤ) * (((c * (c - 1)) / 2 : ℕ) : ℤ) = (c : ℤ) * (((c - 1 : ℕ) : ℤ)) := by
      exact_mod_cast hdiv
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc_pos), Nat.cast_one] at hcast
    exact hcast

private theorem katoLead_stab_factor {k : Type*} [Field k] (ζu : kˣ)
    (m k0 c0 w c_other ka va : ℕ) (FA FB FC FD : kˣ) :
    (((-(ζu ^ w)) ^ (-(m : ℤ)) * (-1 : kˣ) ^ k0 * ζu ^ (k0 * c0 * w) *
        (FA ^ (c0 ^ 2) / FB)) ^ (c_other ^ 2) *
      ((-(ζu ^ va)) ^ (-(m : ℤ)) * (-1 : kˣ) ^ ka * ζu ^ (ka * c0 * va) *
        (FC ^ (c0 ^ 2) / FD))⁻¹) =
    ((-1 : kˣ) ^ (-(m : ℤ) * (c_other : ℤ) ^ 2 + (c_other : ℤ) ^ 2 * (k0 : ℤ) +
        (m : ℤ) - (ka : ℤ))) *
      (ζu ^ (-(w : ℤ) * (m : ℤ) * (c_other : ℤ) ^ 2 +
        (c_other : ℤ) ^ 2 * ((k0 : ℤ) * (c0 : ℤ) * (w : ℤ)) +
        (va : ℤ) * (m : ℤ) - (ka : ℤ) * (c0 : ℤ) * (va : ℤ))) *
      (FA ^ ((c0 * c_other) ^ 2) * FB ^ (-((c_other : ℤ) ^ 2)) *
        FC ^ (-((c0 : ℤ) ^ 2)) * FD) := by
  have hneg : ∀ (u : ℕ) (n : ℤ), (-(ζu ^ u)) ^ n = (-1 : kˣ) ^ n * ζu ^ ((u : ℤ) * n) := by
    intro u n
    rw [show -(ζu ^ u) = (-1 : kˣ) * (ζu ^ u) by simp, mul_zpow, ← zpow_natCast ζu u, ← zpow_mul]
  rw [hneg w (-(m : ℤ)), hneg va (-(m : ℤ))]
  simp only [← zpow_natCast, div_eq_mul_inv, mul_zpow, inv_zpow, ← zpow_neg, ← zpow_mul,
    mul_inv_rev, inv_inv]
  have hexp1 : (-1 : kˣ) ^ (-(m : ℤ) * ((c_other ^ 2 : ℕ) : ℤ)) *
      (-1 : kˣ) ^ ((k0 : ℤ) * ((c_other ^ 2 : ℕ) : ℤ)) * (-1 : kˣ) ^ (- -(m : ℤ)) *
      (-1 : kˣ) ^ (-(ka : ℤ)) = (-1 : kˣ) ^ (-(m : ℤ) * (c_other : ℤ) ^ 2 +
      (c_other : ℤ) ^ 2 * (k0 : ℤ) + (m : ℤ) - (ka : ℤ)) := by
    simp only [← zpow_add]
    congr 1
    push_cast
    ring
  have hexp2 : ζu ^ ((w : ℤ) * -(m : ℤ) * ((c_other ^ 2 : ℕ) : ℤ)) *
      ζu ^ (((k0 * c0 * w : ℕ) : ℤ) * ((c_other ^ 2 : ℕ) : ℤ)) *
      ζu ^ (-((va : ℤ) * -(m : ℤ))) * ζu ^ (-((ka * c0 * va : ℕ) : ℤ)) =
      ζu ^ (-(w : ℤ) * (m : ℤ) * (c_other : ℤ) ^ 2 +
      (c_other : ℤ) ^ 2 * ((k0 : ℤ) * (c0 : ℤ) * (w : ℤ)) +
      (va : ℤ) * (m : ℤ) - (ka : ℤ) * (c0 : ℤ) * (va : ℤ)) := by
    simp only [← zpow_add]
    congr 1
    push_cast
    ring
  have hexpF : FA ^ (((c0 ^ 2 : ℕ) : ℤ) * ((c_other ^ 2 : ℕ) : ℤ)) =
      FA ^ (((c0 * c_other) ^ 2 : ℕ) : ℤ) := by
    congr 1
    push_cast
    ring
  rw [← hexp1, ← hexp2, ← hexpF, Nat.cast_pow, Nat.cast_pow]
  ext
  simp only [Units.val_mul]
  ring

private theorem katoSiegelInfGerm_stab_comm (L : ℕ) [NeZero L] {k : Type*} [Field k] (ζ : k)
    (hζ : IsPrimitiveRoot ζ L) {c₁ c₂ : ℕ} (hc₁ : Nat.Coprime c₁ 6) (hc₂ : Nat.Coprime c₂ 6)
    (pt : ZMod L × ZMod L) (hpt : pt ≠ (0, 0)) (hc₁pt : scaleTors L c₁ pt ≠ (0, 0))
    (hc₂pt : scaleTors L c₂ pt ≠ (0, 0)) (hc₁₂pt : scaleTors L (c₁ * c₂) pt ≠ (0, 0)) :
    katoSiegelInfGerm L ζ hζ c₁ pt hpt hc₁pt ^ (c₂ ^ 2) *
        (katoSiegelInfGerm L ζ hζ c₁ (scaleTors L c₂ pt) hc₂pt (by rwa [scaleTors_scaleTors]))⁻¹ =
      katoSiegelInfGerm L ζ hζ c₂ pt hpt hc₂pt ^ (c₁ ^ 2) *
        (katoSiegelInfGerm L ζ hζ c₂ (scaleTors L c₁ pt) hc₁pt
          (by rwa [scaleTors_scaleTors, mul_comm]))⁻¹ := by
  have hc₁₂_sub : scaleTors L c₁ (scaleTors L c₂ pt) ≠ (0, 0) := by rwa [scaleTors_scaleTors]
  have hc₂₁_sub : scaleTors L c₂ (scaleTors L c₁ pt) ≠ (0, 0) := by
    rwa [scaleTors_scaleTors, mul_comm]
  apply laurentLead_ext
  · apply Int.cast_injective (α := ℚ)
    simp only [laurentLead_mul_ord, laurentLead_npow_ord, laurentLead_inv_ord, katoSiegelInfGerm,
      Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_natCast, Nat.cast_pow,
      katoStabOrdInt_cast_eq L hc₁, katoStabOrdInt_cast_eq L hc₂]
    dsimp only [katoStabOrd]
    push_cast
    have hp1 := periodicB2_scaleTors_div L 1 c₂ pt
    have hp2 := periodicB2_scaleTors_div L 1 c₁ pt
    simp only [Nat.cast_one, one_mul] at hp1 hp2
    rw [hp1, hp2, periodicB2_scaleTors_div L c₁ c₂ pt, periodicB2_scaleTors_div L c₂ c₁ pt,
      show (c₂ : ℚ) * (c₁ : ℚ) * (pt.1.val : ℚ) = (c₁ : ℚ) * (c₂ : ℚ) * (pt.1.val : ℚ) by ring]
    ring
  · simp only [laurentLead_mul_lead, laurentLead_npow_lead, laurentLead_inv_lead, katoSiegelInfGerm]
    let ζu : kˣ := Units.mk0 ζ (hζ.ne_zero (NeZero.ne L))
    let u : ℕ := pt.1.val
    let v : ℕ := pt.2.val
    let u₁ : ℕ := (scaleTors L c₁ pt).1.val
    let v₁ : ℕ := (scaleTors L c₁ pt).2.val
    let u₂ : ℕ := (scaleTors L c₂ pt).1.val
    let v₂ : ℕ := (scaleTors L c₂ pt).2.val
    let k₁ : ℕ := (c₁ * u) / L
    let k₂ : ℕ := (c₂ * u) / L
    let k₁₂ : ℕ := (c₁ * u₂) / L
    let k₂₁ : ℕ := (c₂ * u₁) / L
    let m₁ : ℕ := (c₁ * (c₁ - 1)) / 2
    let m₂ : ℕ := (c₂ * (c₂ - 1)) / 2
    have hu₁_eq : u₁ = (c₁ * u) % L := (scaleTors_val L c₁ pt).1
    have hu₂_eq : u₂ = (c₂ * u) % L := (scaleTors_val L c₂ pt).1
    have hu₁₂_mod : (c₁ * u₂) % L = (c₂ * u₁) % L := by
      rw [hu₂_eq, hu₁_eq, Nat.mul_mod c₁ ((c₂ * u) % L) L, Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod c₂ ((c₁ * u) % L) L, Nat.mod_mod, ← Nat.mul_mod]
      ring_nf
    have hk_rel : (c₂ : ℤ) * (k₁ : ℤ) - (k₁₂ : ℤ) = (c₁ : ℤ) * (k₂ : ℤ) - (k₂₁ : ℤ) := by
      have hd1Z : (L : ℤ) * (k₁ : ℤ) + (u₁ : ℤ) = (c₁ : ℤ) * (u : ℤ) := by
        exact_mod_cast (hu₁_eq ▸ Nat.div_add_mod (c₁ * u) L)
      have hd2Z : (L : ℤ) * (k₂ : ℤ) + (u₂ : ℤ) = (c₂ : ℤ) * (u : ℤ) := by
        exact_mod_cast (hu₂_eq ▸ Nat.div_add_mod (c₂ * u) L)
      have hd12Z : (L : ℤ) * (k₁₂ : ℤ) + (((c₁ * u₂) % L : ℕ) : ℤ) = (c₁ : ℤ) * (u₂ : ℤ) := by
        exact_mod_cast Nat.div_add_mod (c₁ * u₂) L
      have hd21Z : (L : ℤ) * (k₂₁ : ℤ) + (((c₁ * u₂) % L : ℕ) : ℤ) = (c₂ : ℤ) * (u₁ : ℤ) := by
        rw [hu₁₂_mod]
        exact_mod_cast Nat.div_add_mod (c₂ * u₁) L
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne L) : (L : ℤ) ≠ 0)
      linear_combination (c₂ : ℤ) * hd1Z - hd12Z - (c₁ : ℤ) * hd2Z + hd21Z
    have hc₁_odd := not_two_dvd_of_coprime_six hc₁
    have hc₂_odd := not_two_dvd_of_coprime_six hc₂
    have hm_symm : (m₁ : ℤ) * ((c₂ : ℤ) ^ 2 - (c₂ : ℤ)) =
        (m₂ : ℤ) * ((c₁ : ℤ) ^ 2 - (c₁ : ℤ)) := by
      apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
      linear_combination ((c₂ : ℤ) ^ 2 - (c₂ : ℤ)) * two_mul_choose_two_odd hc₁_odd -
        ((c₁ : ℤ) ^ 2 - (c₁ : ℤ)) * two_mul_choose_two_odd hc₂_odd
    let E₁ : ℤ := -(m₁ : ℤ) * (c₂ : ℤ) ^ 2 + (c₂ : ℤ) ^ 2 * (k₁ : ℤ) + (m₁ : ℤ) - (k₁₂ : ℤ)
    let E₂ : ℤ := -(m₂ : ℤ) * (c₁ : ℤ) ^ 2 + (c₁ : ℤ) ^ 2 * (k₂ : ℤ) + (m₂ : ℤ) - (k₂₁ : ℤ)
    have hsign_eq : (-1 : kˣ) ^ E₁ = (-1 : kˣ) ^ E₂ := by
      obtain ⟨s1, hs1⟩ := twelve_dvd_sq_sub_one_of_coprime_six hc₁
      obtain ⟨s2, hs2⟩ := twelve_dvd_sq_sub_one_of_coprime_six hc₂
      have ht1 : (c₁ : ℤ) = 2 * ((c₁ / 2 : ℕ) : ℤ) + 1 := by omega
      have ht2 : (c₂ : ℤ) = 2 * ((c₂ / 2 : ℕ) : ℤ) + 1 := by omega
      have heven : Even (E₁ - E₂) :=
        ⟨-6 * (m₁ : ℤ) * s2 + 6 * (m₂ : ℤ) * s1 + 6 * (k₁ : ℤ) * s2 - 6 * (k₂ : ℤ) * s1 -
          ((c₂ / 2 : ℕ) : ℤ) * (k₁ : ℤ) + ((c₁ / 2 : ℕ) : ℤ) * (k₂ : ℤ), by
          linear_combination -(m₁ : ℤ) * hs2 + (m₂ : ℤ) * hs1 + (k₁ : ℤ) * hs2 -
            (k₂ : ℤ) * hs1 + hk_rel - (k₁ : ℤ) * ht2 + (k₂ : ℤ) * ht1⟩
      rw [show E₁ = E₂ + (E₁ - E₂) by ring, zpow_add, neg_one_unit_zpow_even heven, mul_one]
    let Z₁ : ℤ := -(v : ℤ) * (m₁ : ℤ) * (c₂ : ℤ) ^ 2 +
      (c₂ : ℤ) ^ 2 * ((k₁ : ℤ) * (c₁ : ℤ) * (v : ℤ)) +
      (v₂ : ℤ) * (m₁ : ℤ) - (k₁₂ : ℤ) * (c₁ : ℤ) * (v₂ : ℤ)
    let Z₂ : ℤ := -(v : ℤ) * (m₂ : ℤ) * (c₁ : ℤ) ^ 2 +
      (c₁ : ℤ) ^ 2 * ((k₂ : ℤ) * (c₂ : ℤ) * (v : ℤ)) +
      (v₁ : ℤ) * (m₂ : ℤ) - (k₂₁ : ℤ) * (c₂ : ℤ) * (v₁ : ℤ)
    have hzeta_eq : ζu ^ Z₁ = ζu ^ Z₂ := by
      let qv₁ : ℤ := ((c₁ * v) / L : ℕ)
      let qv₂ : ℤ := ((c₂ * v) / L : ℕ)
      have hv1Z : (L : ℤ) * qv₁ + (v₁ : ℤ) = (c₁ : ℤ) * (v : ℤ) := by
        dsimp only [qv₁, v₁, v]
        exact_mod_cast ((scaleTors_val L c₁ pt).2 ▸ Nat.div_add_mod (c₁ * pt.2.val) L)
      have hv2Z : (L : ℤ) * qv₂ + (v₂ : ℤ) = (c₂ : ℤ) * (v : ℤ) := by
        dsimp only [qv₂, v₂, v]
        exact_mod_cast ((scaleTors_val L c₂ pt).2 ▸ Nat.div_add_mod (c₂ * pt.2.val) L)
      have hZ_diff : Z₁ = Z₂ + (L : ℤ) * (qv₁ * ((m₂ : ℤ) - (k₂₁ : ℤ) * (c₂ : ℤ)) -
          qv₂ * ((m₁ : ℤ) - (k₁₂ : ℤ) * (c₁ : ℤ))) := by
        linear_combination ((m₁ : ℤ) - (k₁₂ : ℤ) * (c₁ : ℤ)) * hv2Z -
          ((m₂ : ℤ) - (k₂₁ : ℤ) * (c₂ : ℤ)) * hv1Z - (v : ℤ) * hm_symm +
          (c₁ : ℤ) * (c₂ : ℤ) * (v : ℤ) * hk_rel
      have hpowL : ζu ^ (L : ℤ) = 1 := by
        rw [zpow_natCast]
        ext
        simpa [ζu] using hζ.pow_eq_one
      rw [hZ_diff, zpow_add, zpow_mul, hpowL, one_zpow, mul_one]
    have hzero_12 : siegelZeroFactor L ζ hζ (scaleTors L c₁ (scaleTors L c₂ pt)) hc₁₂_sub =
        siegelZeroFactor L ζ hζ (scaleTors L c₂ (scaleTors L c₁ pt)) hc₂₁_sub := by
      have hsc : scaleTors L c₁ (scaleTors L c₂ pt) = scaleTors L c₂ (scaleTors L c₁ pt) := by
        rw [scaleTors_scaleTors, scaleTors_scaleTors, mul_comm]
      congr 1
    dsimp only [katoSiegelInfLead]
    rw [hzero_12, katoLead_stab_factor ζu m₁ k₁ c₁ v c₂ k₁₂ v₂,
      katoLead_stab_factor ζu m₂ k₂ c₂ v c₁ k₂₁ v₁, hsign_eq, hzeta_eq,
      show (c₁ * c₂) ^ 2 = (c₂ * c₁) ^ 2 by ring]
    ext
    simp only [Units.val_mul]
    ring

/-- Kato's auxiliary $(c_1, c_2)$-stabilization cocycle law on cuspidal germs: at every cusp
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$, applying $(c_2^2 - [c_2])$ to ${}_{c_1} g_p$ coincides
identically in `LaurentLead k` with applying $(c_1^2 - [c_1])$ to ${}_{c_2} g_p$. -/
theorem katoSiegelCuspGerm_stab_comm (L : ℕ) [NeZero L] {k : Type*} [Field k] (ζ : k)
    (hζ : IsPrimitiveRoot ζ L) {c₁ c₂ : ℕ} (hc₁ : Nat.Coprime c₁ 6) (hc₂ : Nat.Coprime c₂ 6)
    (p : ZMod L × ZMod L) (hp : p ≠ (0, 0)) (hc₁p : scaleTors L c₁ p ≠ (0, 0))
    (hc₂p : scaleTors L c₂ p ≠ (0, 0)) (hc₁₂p : scaleTors L (c₁ * c₂) p ≠ (0, 0))
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    katoSiegelCuspGerm L ζ hζ c₁ p hp hc₁p γ ^ (c₂ ^ 2) *
        (katoSiegelCuspGerm L ζ hζ c₁ (scaleTors L c₂ p) hc₂p
          (by rwa [scaleTors_scaleTors]) γ)⁻¹ =
      katoSiegelCuspGerm L ζ hζ c₂ p hp hc₂p γ ^ (c₁ ^ 2) *
        (katoSiegelCuspGerm L ζ hζ c₂ (scaleTors L c₁ p) hc₁p
          (by rwa [scaleTors_scaleTors, mul_comm]) γ)⁻¹ := by
  let pt : ZMod L × ZMod L := torsCuspAct L p γ
  have hpt : pt ≠ (0, 0) := mt (torsCuspAct_eq_zero_iff L p γ).mp hp
  have hc₁pt := scaleTors_torsCuspAct_ne_zero L c₁ hc₁p γ
  have hc₂pt := scaleTors_torsCuspAct_ne_zero L c₂ hc₂p γ
  have hc₁₂pt := scaleTors_torsCuspAct_ne_zero L (c₁ * c₂) hc₁₂p γ
  have hsub : ∀ (a b : ℕ) (hb : scaleTors L b p ≠ (0, 0))
      (hab : scaleTors L a (scaleTors L b p) ≠ (0, 0))
      (hb' : scaleTors L b pt ≠ (0, 0)) (hab' : scaleTors L a (scaleTors L b pt) ≠ (0, 0)),
      katoSiegelCuspGerm L ζ hζ a (scaleTors L b p) hb hab γ =
        katoSiegelInfGerm L ζ hζ a (scaleTors L b pt) hb' hab' := by
    intro a b hb hab hb' hab'
    dsimp only [katoSiegelCuspGerm]
    have hEq : torsCuspAct L (scaleTors L b p) γ = scaleTors L b pt :=
      torsCuspAct_scaleTors L b p γ
    congr 1
  rw [hsub c₁ c₂ hc₂p _ hc₂pt (by rwa [scaleTors_scaleTors]),
    hsub c₂ c₁ hc₁p _ hc₁pt (by rwa [scaleTors_scaleTors, mul_comm])]
  exact katoSiegelInfGerm_stab_comm L ζ hζ hc₁ hc₂ pt hpt hc₁pt hc₂pt hc₁₂pt

/-- Cuspidal tame residue of a finite $\mathbb{Z}$-weighted chain $\sum_{i \in s} w_i \{F_i, G_i\}$
at a cusp $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
def cuspSymbolChainResidue {ι k : Type*} [Field k] (s : Finset ι) (w : ι → ℤ)
    (F G : ι → Matrix.SpecialLinearGroup (Fin 2) ℤ → LaurentLead k)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : kˣ :=
  ∏ i ∈ s, tameSym (F i γ) (G i γ) ^ w i

/-- Multiplicativity of `cuspSymbolChainResidue` under addition of integer weight vectors. -/
theorem cuspSymbolChainResidue_add_weights {ι k : Type*} [Field k] (s : Finset ι)
    (w₁ w₂ : ι → ℤ) (F G : ι → Matrix.SpecialLinearGroup (Fin 2) ℤ → LaurentLead k)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    cuspSymbolChainResidue s (fun i => w₁ i + w₂ i) F G γ =
      cuspSymbolChainResidue s w₁ F G γ * cuspSymbolChainResidue s w₂ F G γ := by
  simp only [cuspSymbolChainResidue, zpow_add, Finset.prod_mul_distrib]

/-- Parabolic / unramified liftability predicate: a weighted chain of cuspidal symbol pairs has
trivial tame residue $= 1$ simultaneously at every cusp $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
def IsParabolicLiftable {ι k : Type*} [Field k] (s : Finset ι) (w : ι → ℤ)
    (F G : ι → Matrix.SpecialLinearGroup (Fin 2) ℤ → LaurentLead k) : Prop :=
  ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, cuspSymbolChainResidue s w F G γ = 1

/-- Necessary and sufficient valuation-leading-unit characterization of `IsParabolicLiftable`
across all cusps $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem isParabolicLiftable_iff {ι k : Type*} [Field k] (s : Finset ι) (w : ι → ℤ)
    (F G : ι → Matrix.SpecialLinearGroup (Fin 2) ℤ → LaurentLead k) :
    IsParabolicLiftable s w F G ↔
      ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        (∏ i ∈ s, (((-1 : kˣ) ^ ((F i γ).ord * (G i γ).ord)) *
          ((F i γ).lead ^ (G i γ).ord) * ((G i γ).lead ^ (-(F i γ).ord))) ^ w i) = 1 :=
  Iff.rfl

/-- Exact cuspidal cancellation of Kato's auxiliary $(c_1, c_2)$-stabilization difference residue
at every cusp $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem katoStabDiffResidue_eq_one (L : ℕ) [NeZero L] {k : Type*} [Field k] (ζ : k)
    (hζ : IsPrimitiveRoot ζ L) {c₁ c₂ : ℕ} (d : ℕ) (hc₁ : Nat.Coprime c₁ 6)
    (hc₂ : Nat.Coprime c₂ 6) (p q : ZMod L × ZMod L) (hp : p ≠ (0, 0))
    (hc₁p : scaleTors L c₁ p ≠ (0, 0)) (hc₂p : scaleTors L c₂ p ≠ (0, 0))
    (hc₁₂p : scaleTors L (c₁ * c₂) p ≠ (0, 0)) (hq : q ≠ (0, 0))
    (hdq : scaleTors L d q ≠ (0, 0)) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    cuspBeilinsonResidue L ζ hζ c₁ d p q hp hc₁p hq hdq γ ^ (c₂ ^ 2) *
        (cuspBeilinsonResidue L ζ hζ c₁ d (scaleTors L c₂ p) q hc₂p
          (by rwa [scaleTors_scaleTors]) hq hdq γ)⁻¹ *
        (cuspBeilinsonResidue L ζ hζ c₂ d p q hp hc₂p hq hdq γ ^ (c₁ ^ 2))⁻¹ *
        cuspBeilinsonResidue L ζ hζ c₂ d (scaleTors L c₁ p) q hc₁p
          (by rwa [scaleTors_scaleTors, mul_comm]) hq hdq γ = 1 := by
  let g₂ := katoSiegelCuspGerm L ζ hζ d q hq hdq γ
  let A₁ := katoSiegelCuspGerm L ζ hζ c₁ p hp hc₁p γ
  let B₁ := katoSiegelCuspGerm L ζ hζ c₁ (scaleTors L c₂ p) hc₂p (by rwa [scaleTors_scaleTors]) γ
  let A₂ := katoSiegelCuspGerm L ζ hζ c₂ p hp hc₂p γ
  let B₂ := katoSiegelCuspGerm L ζ hζ c₂ (scaleTors L c₁ p) hc₁p
    (by rwa [scaleTors_scaleTors, mul_comm]) γ
  have htame := congrArg (fun x => tameSym x g₂)
    (katoSiegelCuspGerm_stab_comm L ζ hζ hc₁ hc₂ p hp hc₁p hc₂p hc₁₂p γ)
  change tameSym A₁ g₂ ^ (c₂ ^ 2) * (tameSym B₁ g₂)⁻¹ * (tameSym A₂ g₂ ^ (c₁ ^ 2))⁻¹ *
    tameSym B₂ g₂ = 1
  have hlhs : tameSym (A₁ ^ (c₂ ^ 2) * B₁⁻¹) g₂ = tameSym A₁ g₂ ^ (c₂ ^ 2) * (tameSym B₁ g₂)⁻¹ := by
    rw [tameSym_mul_left, ← zpow_natCast A₁, tameSym_zpow_left, zpow_natCast,
      show B₁⁻¹ = B₁ ^ (-1 : ℤ) by simp, tameSym_zpow_left, zpow_neg_one]
  have hrhs : tameSym (A₂ ^ (c₁ ^ 2) * B₂⁻¹) g₂ = tameSym A₂ g₂ ^ (c₁ ^ 2) * (tameSym B₂ g₂)⁻¹ := by
    rw [tameSym_mul_left, ← zpow_natCast A₂, tameSym_zpow_left, zpow_natCast,
      show B₂⁻¹ = B₂ ^ (-1 : ℤ) by simp, tameSym_zpow_left, zpow_neg_one]
  rw [hlhs, hrhs] at htame
  rw [htame, mul_assoc (tameSym A₂ g₂ ^ (c₁ ^ 2)), mul_comm (tameSym B₂ g₂)⁻¹, ← mul_assoc,
    mul_inv_cancel, one_mul, inv_mul_cancel]

/-- Four-term Kato stabilization weight vector $(c_2^2, -1, -c_1^2, 1)$ on `Fin 4`. -/
def katoStabChainWeights (c₁ c₂ : ℕ) : Fin 4 → ℤ :=
  ![(c₂ : ℤ) ^ 2, -1, -((c₁ : ℤ) ^ 2), 1]

/-- First germ family of the four-term Kato $(c_1, c_2)$-stabilization chain on `Fin 4`. -/
noncomputable def katoStabChainFirst (L : ℕ) [NeZero L] {k : Type*} [Field k] (ζ : k)
    (hζ : IsPrimitiveRoot ζ L) (c₁ c₂ : ℕ) (p : ZMod L × ZMod L) (hp : p ≠ (0, 0))
    (hc₁p : scaleTors L c₁ p ≠ (0, 0)) (hc₂p : scaleTors L c₂ p ≠ (0, 0))
    (hc₁₂p : scaleTors L (c₁ * c₂) p ≠ (0, 0)) :
    Fin 4 → Matrix.SpecialLinearGroup (Fin 2) ℤ → LaurentLead k :=
  ![katoSiegelCuspGerm L ζ hζ c₁ p hp hc₁p,
    katoSiegelCuspGerm L ζ hζ c₁ (scaleTors L c₂ p) hc₂p (by rwa [scaleTors_scaleTors]),
    katoSiegelCuspGerm L ζ hζ c₂ p hp hc₂p,
    katoSiegelCuspGerm L ζ hζ c₂ (scaleTors L c₁ p) hc₁p
      (by rwa [scaleTors_scaleTors, mul_comm])]

/-- Parabolic liftability of the four-term Kato $(c_1, c_2)$-stabilization chain across all cusps
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem isParabolicLiftable_katoStabChain (L : ℕ) [NeZero L] {k : Type*} [Field k] (ζ : k)
    (hζ : IsPrimitiveRoot ζ L) {c₁ c₂ : ℕ} (d : ℕ) (hc₁ : Nat.Coprime c₁ 6)
    (hc₂ : Nat.Coprime c₂ 6) (p q : ZMod L × ZMod L) (hp : p ≠ (0, 0))
    (hc₁p : scaleTors L c₁ p ≠ (0, 0)) (hc₂p : scaleTors L c₂ p ≠ (0, 0))
    (hc₁₂p : scaleTors L (c₁ * c₂) p ≠ (0, 0)) (hq : q ≠ (0, 0))
    (hdq : scaleTors L d q ≠ (0, 0)) :
    IsParabolicLiftable Finset.univ (katoStabChainWeights c₁ c₂)
      (katoStabChainFirst L ζ hζ c₁ c₂ p hp hc₁p hc₂p hc₁₂p)
      (fun _ => katoSiegelCuspGerm L ζ hζ d q hq hdq) := by
  intro γ
  dsimp only [cuspSymbolChainResidue, katoStabChainWeights, katoStabChainFirst]
  rw [Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← Nat.cast_pow,
    zpow_natCast, zpow_neg, zpow_one]
  exact katoStabDiffResidue_eq_one L ζ hζ d hc₁ hc₂ p q hp hc₁p hc₂p hc₁₂p hq hdq γ

end PaperLib.NumberTheory.EulerSystems.CuspidalTameZero
