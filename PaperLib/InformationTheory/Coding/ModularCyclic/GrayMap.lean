module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.RingTheory.Ideal.Span

/-!
# Homogeneous Weight and Ling–Solé Gray Map on $(\mathbb{Z} / p^2 \mathbb{Z})^I$

Metric and $p$-adic digit theory of the Ling–Solé Gray map from $(\mathbb{Z} / p^2 \mathbb{Z})^I$
to $(\mathbb{Z} / p \mathbb{Z})^{I \times \mathrm{Fin}\, p}$:

1. $p$-adic digit maps `ModularCyclic.zmodSqModP`, `ModularCyclic.zmodSqQuotP`, and
   `ModularCyclic.zmodSqLiftP`, compatibility with `ZMod.castHom`, and $p$-torsion ideal structure.
2. Homogeneous weight `ModularCyclic.zmodSqHomWeight`, word weight `ModularCyclic.wordHomWeight`,
   homogeneous distance `ModularCyclic.wordHomDist`, and Gray maps `ModularCyclic.zmodSqGray` and
   `ModularCyclic.wordGrayMap`, proving distance-preserving isometry to `hammingDist`,
   injectivity, and metric laws.

## Main declarations

* `ModularCyclic.zmodSqModP`, `ModularCyclic.zmodSqQuotP`, `ModularCyclic.zmodSqLiftP`,
  `ModularCyclic.zmodSqModP_eq_castHom`, `ModularCyclic.zmodSqLiftP_add`,
  `ModularCyclic.zmodSqLiftP_injective`, `ModularCyclic.setOf_nsmul_eq_zero_eq_range_zmodSqLiftP`.
* `ModularCyclic.zmodSqHomWeight`, `ModularCyclic.wordHomWeight`, `ModularCyclic.wordHomDist`,
  `ModularCyclic.zmodSqGray`, `ModularCyclic.wordGrayMap`, `ModularCyclic.hammingDist_zmodSqGray`,
  `ModularCyclic.hammingDist_wordGrayMap`, `ModularCyclic.hammingNorm_wordGrayMap`,
  `ModularCyclic.zmodSqGray_injective`, `ModularCyclic.wordGrayMap_injective`,
  `ModularCyclic.zmodSqGray_zmodSqLiftP`, `ModularCyclic.wordHomDist_triangle`,
  `ModularCyclic.wordHomDist_eq_zero_iff`.
-/

@[expose] public section

open Finset

namespace ModularCyclic

/-! ### 1. Digits, homogeneous weight, and classical Gray map -/

section GrayIsometry

/-- Low $p$-adic digit $\tilde{x} \bmod p \in \mathbb{Z} / p \mathbb{Z}$ of `x : ZMod (p ^ 2)`. -/
def zmodSqModP (p : ℕ) (x : ZMod (p ^ 2)) : ZMod p := ((x.val % p : ℕ) : ZMod p)

/-- Definitional formula for `ModularCyclic.zmodSqModP`. -/
theorem zmodSqModP_def (p : ℕ) (x : ZMod (p ^ 2)) : zmodSqModP p x = ((x.val % p : ℕ) : ZMod p) :=
  rfl

/-- Casting `x.val % p` to `ZMod p` agrees with casting `x.val` directly. -/
theorem zmodSqModP_eq_natCast_val (p : ℕ) (x : ZMod (p ^ 2)) : zmodSqModP p x = (x.val : ZMod p) :=
  ZMod.natCast_mod x.val p

/-- When `p ≠ 0`, `zmodSqModP p` coincides with `ZMod.castHom : ZMod (p ^ 2) →+* ZMod p`. -/
theorem zmodSqModP_eq_castHom (p : ℕ) [NeZero p] (x : ZMod (p ^ 2)) :
    zmodSqModP p x = ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  rw [zmodSqModP_eq_natCast_val, ZMod.castHom_apply, ZMod.cast_eq_val]

@[simp, grind =] theorem zmodSqModP_zero (p : ℕ) : zmodSqModP p 0 = 0 := by simp [zmodSqModP_def]

@[simp, grind =] theorem zmodSqModP_one (p : ℕ) [NeZero p] : zmodSqModP p 1 = 1 := by
  rw [zmodSqModP_eq_castHom, map_one]

@[simp, grind =] theorem zmodSqModP_add (p : ℕ) [NeZero p] (x y : ZMod (p ^ 2)) :
    zmodSqModP p (x + y) = zmodSqModP p x + zmodSqModP p y := by
  simp only [zmodSqModP_eq_castHom, map_add]

@[simp, grind =] theorem zmodSqModP_neg (p : ℕ) [NeZero p] (x : ZMod (p ^ 2)) :
    zmodSqModP p (-x) = -zmodSqModP p x := by simp only [zmodSqModP_eq_castHom, map_neg]

@[simp, grind =] theorem zmodSqModP_sub (p : ℕ) [NeZero p] (x y : ZMod (p ^ 2)) :
    zmodSqModP p (x - y) = zmodSqModP p x - zmodSqModP p y := by
  simp only [zmodSqModP_eq_castHom, map_sub]

@[simp, grind =] theorem zmodSqModP_mul (p : ℕ) [NeZero p] (x y : ZMod (p ^ 2)) :
    zmodSqModP p (x * y) = zmodSqModP p x * zmodSqModP p y := by
  simp only [zmodSqModP_eq_castHom, map_mul]

@[simp, grind =] theorem zmodSqModP_natCast (p : ℕ) [NeZero p] (n : ℕ) :
    zmodSqModP p (n : ZMod (p ^ 2)) = (n : ZMod p) := by rw [zmodSqModP_eq_castHom, map_natCast]

/-- Canonical representative of `zmodSqModP p x` in `{0, ..., p - 1}` when `p ≠ 0`. -/
theorem val_zmodSqModP (p : ℕ) [NeZero p] (x : ZMod (p ^ 2)) :
    (zmodSqModP p x).val = x.val % p := ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos p))

/-- High $p$-adic digit $\lfloor \tilde{x} / p \rfloor \bmod p$ of `x : ZMod (p ^ 2)`. -/
def zmodSqQuotP (p : ℕ) (x : ZMod (p ^ 2)) : ZMod p := ((x.val / p : ℕ) : ZMod p)

/-- Definitional formula for `ModularCyclic.zmodSqQuotP`. -/
theorem zmodSqQuotP_def (p : ℕ) (x : ZMod (p ^ 2)) : zmodSqQuotP p x = ((x.val / p : ℕ) : ZMod p) :=
  rfl

@[simp, grind =] theorem zmodSqQuotP_zero (p : ℕ) : zmodSqQuotP p 0 = 0 := by simp [zmodSqQuotP_def]

/-- Canonical representative of `zmodSqQuotP p x` in `{0, ..., p - 1}` when `p ≠ 0`. -/
theorem val_zmodSqQuotP (p : ℕ) [NeZero p] (x : ZMod (p ^ 2)) :
    (zmodSqQuotP p x).val = x.val / p := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  exact ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr (sq p ▸ ZMod.val_lt x))

/-- Canonical lift $a \mapsto p \tilde{a} \in \mathbb{Z} / p^2 \mathbb{Z}$ onto `(p)`. -/
def zmodSqLiftP (p : ℕ) (a : ZMod p) : ZMod (p ^ 2) := (p : ZMod (p ^ 2)) * (a.val : ZMod (p ^ 2))

/-- Definitional formula for `ModularCyclic.zmodSqLiftP`. -/
theorem zmodSqLiftP_def (p : ℕ) (a : ZMod p) :
    zmodSqLiftP p a = (p : ZMod (p ^ 2)) * (a.val : ZMod (p ^ 2)) := rfl

@[simp, grind =] theorem zmodSqLiftP_zero (p : ℕ) : zmodSqLiftP p 0 = 0 := by simp [zmodSqLiftP_def]

/-- Evaluating `zmodSqLiftP p` on a natural-number cast multiplies by `p` in `ZMod (p ^ 2)`. -/
theorem zmodSqLiftP_natCast (p n : ℕ) :
    zmodSqLiftP p (n : ZMod p) = (p : ZMod (p ^ 2)) * (n : ZMod (p ^ 2)) := by
  rw [zmodSqLiftP_def, ZMod.val_natCast]
  have hdiv : p * (n % p) + p ^ 2 * (n / p) = p * n := by have := Nat.div_add_mod n p; nlinarith
  have hcast : ((p * (n % p) + p ^ 2 * (n / p) : ℕ) : ZMod (p ^ 2)) =
      ((p * n : ℕ) : ZMod (p ^ 2)) := congrArg Nat.cast hdiv
  push_cast at hcast
  rwa [← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero] at hcast

/-- The lift `zmodSqLiftP p` is additive when `p ≠ 0`. -/
@[simp, grind =] theorem zmodSqLiftP_add (p : ℕ) [NeZero p] (a b : ZMod p) :
    zmodSqLiftP p (a + b) = zmodSqLiftP p a + zmodSqLiftP p b := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_add]
  rw [zmodSqLiftP_natCast, Nat.cast_add, mul_add, zmodSqLiftP_def, zmodSqLiftP_def]

@[simp, grind =] theorem zmodSqLiftP_neg (p : ℕ) [NeZero p] (a : ZMod p) :
    zmodSqLiftP p (-a) = -zmodSqLiftP p a := by
  rw [eq_neg_iff_add_eq_zero, ← zmodSqLiftP_add, neg_add_cancel, zmodSqLiftP_zero]

@[simp, grind =] theorem zmodSqLiftP_sub (p : ℕ) [NeZero p] (a b : ZMod p) :
    zmodSqLiftP p (a - b) = zmodSqLiftP p a - zmodSqLiftP p b := by
  rw [sub_eq_add_neg, zmodSqLiftP_add, zmodSqLiftP_neg, sub_eq_add_neg]

@[simp, grind =] theorem natCast_mul_zmodSqLiftP (p : ℕ) (a : ZMod p) :
    (p : ZMod (p ^ 2)) * zmodSqLiftP p a = 0 := by
  rw [zmodSqLiftP_def, ← mul_assoc, ← sq, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- Every element in the image of `zmodSqLiftP p` is $p$-torsion in `ZMod (p ^ 2)`. -/
theorem nsmul_self_zmodSqLiftP (p : ℕ) (a : ZMod p) : p • zmodSqLiftP p a = 0 := by
  rw [nsmul_eq_mul, natCast_mul_zmodSqLiftP]

/-- Canonical representative of `zmodSqLiftP p a` in `{0, ..., p ^ 2 - 1}` when `p ≠ 0`. -/
theorem val_zmodSqLiftP (p : ℕ) [NeZero p] (a : ZMod p) :
    (zmodSqLiftP p a).val = p * a.val := by
  rw [zmodSqLiftP_def, ← Nat.cast_mul]
  exact ZMod.val_natCast_of_lt (sq p ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) (NeZero.pos p))

/-- Reducing `zmodSqLiftP p a` modulo `p` yields `0`. -/
@[simp, grind =] theorem zmodSqModP_zmodSqLiftP (p : ℕ) (a : ZMod p) :
    zmodSqModP p (zmodSqLiftP p a) = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [zmodSqLiftP_def]
  · have : NeZero p := ⟨hp⟩; simp [zmodSqLiftP_def]

/-- Taking the high $p$-adic digit of `zmodSqLiftP p a` recovers `a` when `p ≠ 0`. -/
@[simp, grind =] theorem zmodSqQuotP_zmodSqLiftP (p : ℕ) [NeZero p] (a : ZMod p) :
    zmodSqQuotP p (zmodSqLiftP p a) = a := by
  rw [zmodSqQuotP_def, val_zmodSqLiftP, Nat.mul_div_right _ (NeZero.pos p), ZMod.natCast_zmod_val]

/-- The lift `zmodSqLiftP p` is injective when `p ≠ 0`. -/
theorem zmodSqLiftP_injective (p : ℕ) [NeZero p] : Function.Injective (zmodSqLiftP p) :=
  Function.LeftInverse.injective (zmodSqQuotP_zmodSqLiftP p)

/-- Unique $p$-adic digit decomposition $x = p \theta_0 + \theta_1$ in `ZMod (p ^ 2)`. -/
theorem zmodSqLiftP_quot_add_mod (p : ℕ) [NeZero p] (x : ZMod (p ^ 2)) :
    zmodSqLiftP p (zmodSqQuotP p x) + ((zmodSqModP p x).val : ZMod (p ^ 2)) = x := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  rw [zmodSqLiftP_def, val_zmodSqQuotP, val_zmodSqModP, ← Nat.cast_mul, ← Nat.cast_add,
    Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- Two elements of `ZMod (p ^ 2)` with the same low and high $p$-adic digits are equal. -/
theorem eq_of_zmodSqModP_eq_of_zmodSqQuotP_eq {p : ℕ} [NeZero p] {x y : ZMod (p ^ 2)}
    (hmod : zmodSqModP p x = zmodSqModP p y) (hquot : zmodSqQuotP p x = zmodSqQuotP p y) :
    x = y := by rw [← zmodSqLiftP_quot_add_mod p x, ← zmodSqLiftP_quot_add_mod p y, hmod, hquot]

/-- Characterization of `zmodSqModP p x = 0` as $p$-torsion $p \cdot x = 0$ when `p ≠ 0`. -/
theorem nsmul_self_eq_zero_iff_zmodSqModP_eq_zero {p : ℕ} [NeZero p] (x : ZMod (p ^ 2)) :
    p • x = 0 ↔ zmodSqModP p x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hmod ↦ ?_⟩
  · have hlt : p * (zmodSqModP p x).val < p ^ 2 :=
      sq p ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (NeZero.pos p)
    have h1 := congrArg (p • ·) (zmodSqLiftP_quot_add_mod p x)
    rw [smul_add, nsmul_self_zmodSqLiftP, zero_add, hx, nsmul_eq_mul, ← Nat.cast_mul] at h1
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero, mul_eq_zero] at hval
    rcases hval with hp0 | hmod0
    · exact absurd hp0 (NeZero.ne p)
    · rw [← ZMod.natCast_zmod_val (zmodSqModP p x), hmod0, Nat.cast_zero]
  · rw [← zmodSqLiftP_quot_add_mod p x, hmod, ZMod.val_zero, Nat.cast_zero, add_zero,
      nsmul_self_zmodSqLiftP]

/-- The $p$-torsion subgroup `{x : ZMod (p ^ 2) | p • x = 0}` equals `Set.range (zmodSqLiftP p)`. -/
theorem setOf_nsmul_eq_zero_eq_range_zmodSqLiftP (p : ℕ) [NeZero p] :
    {x : ZMod (p ^ 2) | p • x = 0} = Set.range (zmodSqLiftP p) := by
  ext x
  simp only [Set.mem_ofPred_eq, nsmul_self_eq_zero_iff_zmodSqModP_eq_zero, Set.mem_range]
  exact ⟨fun h ↦ ⟨zmodSqQuotP p x, by simpa [h] using zmodSqLiftP_quot_add_mod p x⟩,
    fun ⟨a, ha⟩ ↦ ha ▸ zmodSqModP_zmodSqLiftP p a⟩

/-- Membership in `(p) ⊆ ZMod (p ^ 2)` is equivalent to `zmodSqModP p x = 0` when `p ≠ 0`. -/
theorem mem_span_singleton_iff_zmodSqModP_eq_zero {p : ℕ} [NeZero p] (x : ZMod (p ^ 2)) :
    x ∈ Ideal.span {(p : ZMod (p ^ 2))} ↔ zmodSqModP p x = 0 := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨y, hy⟩ ↦ by simp [hy], fun hmod ↦ ⟨((zmodSqQuotP p x).val : ZMod (p ^ 2)), ?_⟩⟩
  have h := zmodSqLiftP_quot_add_mod p x
  rw [hmod, ZMod.val_zero, Nat.cast_zero, add_zero, zmodSqLiftP_def] at h
  exact h.symm

/-- Homogeneous weight on `ZMod (p ^ 2)`: `0` at `0`, `p` on `(p) \ {0}`, and `p - 1` outside `(p)`.
-/
def zmodSqHomWeight (p : ℕ) (x : ZMod (p ^ 2)) : ℕ :=
  if x = 0 then 0 else if zmodSqModP p x = 0 then p else p - 1

/-- Definitional formula for `ModularCyclic.zmodSqHomWeight`. -/
theorem zmodSqHomWeight_def (p : ℕ) (x : ZMod (p ^ 2)) :
    zmodSqHomWeight p x = if x = 0 then 0 else if zmodSqModP p x = 0 then p else p - 1 := rfl

/-- Reformulation of `zmodSqHomWeight` via `Ideal.span {(p : ZMod (p ^ 2))}` when `p ≠ 0`. -/
theorem zmodSqHomWeight_eq_ite_mem_span (p : ℕ) [NeZero p] (x : ZMod (p ^ 2))
    [Decidable (x ∈ Ideal.span {(p : ZMod (p ^ 2))})] :
    zmodSqHomWeight p x =
      if x = 0 then 0 else if x ∈ Ideal.span {(p : ZMod (p ^ 2))} then p else p - 1 := by
  rw [zmodSqHomWeight_def]; split_ifs with hx hmod hmem hmem
  · rfl
  · rfl
  · exact absurd ((mem_span_singleton_iff_zmodSqModP_eq_zero x).mpr hmod) hmem
  · exact absurd ((mem_span_singleton_iff_zmodSqModP_eq_zero x).mp hmem) hmod
  · rfl

@[simp, grind =] theorem zmodSqHomWeight_zero (p : ℕ) : zmodSqHomWeight p 0 = 0 := by
  simp [zmodSqHomWeight_def]

@[simp, grind =] theorem zmodSqHomWeight_neg (p : ℕ) [NeZero p] (x : ZMod (p ^ 2)) :
    zmodSqHomWeight p (-x) = zmodSqHomWeight p x := by simp [zmodSqHomWeight_def, neg_eq_zero]

@[simp, grind =] theorem zmodSqHomWeight_eq_zero_iff (p : ℕ) [Fact p.Prime] {x : ZMod (p ^ 2)} :
    zmodSqHomWeight p x = 0 ↔ x = 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [zmodSqHomWeight_def]; split_ifs with hx <;> simp [hx] <;> omega

/-- Coordinatewise homogeneous weight $\sum_{i \in \iota} \mathrm{wt}_{\mathrm{hom}}(u_i)$. -/
def wordHomWeight (p : ℕ) {ι : Type*} [Fintype ι] (u : ι → ZMod (p ^ 2)) : ℕ :=
  ∑ i : ι, zmodSqHomWeight p (u i)

/-- Definitional formula for `ModularCyclic.wordHomWeight`. -/
theorem wordHomWeight_def (p : ℕ) {ι : Type*} [Fintype ι] (u : ι → ZMod (p ^ 2)) :
    wordHomWeight p u = ∑ i : ι, zmodSqHomWeight p (u i) := rfl

@[simp, grind =] theorem wordHomWeight_zero (p : ℕ) {ι : Type*} [Fintype ι] :
    wordHomWeight p (0 : ι → ZMod (p ^ 2)) = 0 := by simp [wordHomWeight_def]

@[simp, grind =] theorem wordHomWeight_neg (p : ℕ) [NeZero p] {ι : Type*} [Fintype ι]
    (u : ι → ZMod (p ^ 2)) : wordHomWeight p (-u) = wordHomWeight p u := by simp [wordHomWeight_def]

/-- Homogeneous distance $d_{\mathrm{hom}}(u, v) = \mathrm{wt}_{\mathrm{hom}}(u - v)$. -/
def wordHomDist (p : ℕ) {ι : Type*} [Fintype ι] (u v : ι → ZMod (p ^ 2)) : ℕ :=
  wordHomWeight p (u - v)

/-- Definitional formula for `ModularCyclic.wordHomDist`. -/
theorem wordHomDist_def (p : ℕ) {ι : Type*} [Fintype ι] (u v : ι → ZMod (p ^ 2)) :
    wordHomDist p u v = wordHomWeight p (u - v) := rfl

/-- Homogeneous distance from a word to itself is `0`. -/
@[simp, grind =] theorem wordHomDist_self (p : ℕ) {ι : Type*} [Fintype ι] (u : ι → ZMod (p ^ 2)) :
    wordHomDist p u u = 0 := by simp [wordHomDist_def]

@[simp, grind =] theorem wordHomDist_zero_right (p : ℕ) {ι : Type*} [Fintype ι]
    (u : ι → ZMod (p ^ 2)) : wordHomDist p u 0 = wordHomWeight p u := by simp [wordHomDist_def]

/-- Symmetry of homogeneous distance when `p ≠ 0`. -/
theorem wordHomDist_comm (p : ℕ) [NeZero p] {ι : Type*} [Fintype ι] (u v : ι → ZMod (p ^ 2)) :
    wordHomDist p u v = wordHomDist p v u := by
  rw [wordHomDist_def, wordHomDist_def, ← wordHomWeight_neg, neg_sub]

/-- Classical Ling–Solé Gray map $\phi \colon \mathbb{Z} / p^2 \mathbb{Z} \to \mathbb{F}_p^p$. -/
def zmodSqGray (p : ℕ) (θ : ZMod (p ^ 2)) : Fin p → ZMod p :=
  fun j ↦ zmodSqQuotP p θ + zmodSqModP p θ * (j.val : ZMod p)

/-- Definitional formula for `ModularCyclic.zmodSqGray`. -/
theorem zmodSqGray_def (p : ℕ) (θ : ZMod (p ^ 2)) :
    zmodSqGray p θ = fun j ↦ zmodSqQuotP p θ + zmodSqModP p θ * (j.val : ZMod p) := rfl

@[simp, grind =] theorem zmodSqGray_apply (p : ℕ) (θ : ZMod (p ^ 2)) (j : Fin p) :
    zmodSqGray p θ j = zmodSqQuotP p θ + zmodSqModP p θ * (j.val : ZMod p) := rfl

@[simp, grind =] theorem zmodSqGray_zero (p : ℕ) : zmodSqGray p 0 = 0 := by
  ext j; simp [zmodSqGray_apply]

/-- On $p$-torsion lifts `zmodSqLiftP p a`, the Gray map produces the constant tuple `(a, ..., a)`.
-/
@[simp, grind =] theorem zmodSqGray_zmodSqLiftP (p : ℕ) [NeZero p] (a : ZMod p) :
    zmodSqGray p (zmodSqLiftP p a) = fun _ ↦ a := by ext j; simp [zmodSqGray_apply]

/-- Coordinatewise Gray map $\phi_\iota \colon (\mathbb{Z} / p^2 \mathbb{Z})^\iota \to
(\mathbb{Z} / p \mathbb{Z})^{\iota \times \mathrm{Fin}\, p}$. -/
def wordGrayMap (p : ℕ) (ι : Type*) (u : ι → ZMod (p ^ 2)) : ι × Fin p → ZMod p :=
  fun ij ↦ zmodSqGray p (u ij.1) ij.2

/-- Definitional formula for `ModularCyclic.wordGrayMap`. -/
theorem wordGrayMap_def (p : ℕ) (ι : Type*) (u : ι → ZMod (p ^ 2)) :
    wordGrayMap p ι u = fun ij ↦ zmodSqGray p (u ij.1) ij.2 := rfl

@[simp, grind =] theorem wordGrayMap_apply (p : ℕ) (ι : Type*) (u : ι → ZMod (p ^ 2))
    (ij : ι × Fin p) : wordGrayMap p ι u ij = zmodSqGray p (u ij.1) ij.2 := rfl

@[simp, grind =] theorem wordGrayMap_zero (p : ℕ) (ι : Type*) : wordGrayMap p ι 0 = 0 := by
  ext ij; simp [wordGrayMap_apply]

/-- For prime `p`, `zmodSqGray p` sends homogeneous distance to Hamming distance. -/
theorem hammingDist_zmodSqGray (p : ℕ) [Fact p.Prime] (θ η : ZMod (p ^ 2)) :
    hammingDist (zmodSqGray p θ) (zmodSqGray p η) = zmodSqHomWeight p (θ - η) := by
  classical
  rw [hammingDist, zmodSqHomWeight_def]
  set a : ZMod p := zmodSqQuotP p θ - zmodSqQuotP p η
  set b : ZMod p := zmodSqModP p θ - zmodSqModP p η
  have hne : ∀ j : Fin p, zmodSqGray p θ j ≠ zmodSqGray p η j ↔ a + b * (j.val : ZMod p) ≠ 0 := by
    intro j; rw [← sub_ne_zero]
    have hring : zmodSqGray p θ j - zmodSqGray p η j = a + b * (j.val : ZMod p) := by
      rw [zmodSqGray_apply, zmodSqGray_apply]; dsimp [a, b]; ring
    rw [hring]
  simp_rw [hne, zmodSqModP_sub p θ η]
  by_cases hθη : θ = η
  · subst hθη; simp [a, b]
  · simp only [sub_eq_zero, hθη, ↓reduceIte]
    by_cases hb : b = 0
    · have hb_eq : zmodSqModP p θ = zmodSqModP p η := sub_eq_zero.mp hb
      have ha : a ≠ 0 := fun ha0 ↦
        hθη (eq_of_zmodSqModP_eq_of_zmodSqQuotP_eq hb_eq (sub_eq_zero.mp ha0))
      simp only [hb, hb_eq, zero_mul, add_zero, ↓reduceIte, ne_eq, ha, not_false_eq_true,
        filter_true, card_univ, Fintype.card_fin]
    · have hb_ne : zmodSqModP p θ ≠ zmodSqModP p η := sub_ne_zero.mp hb
      simp only [hb_ne, ↓reduceIte]
      let c : ZMod p := -b⁻¹ * a
      let j₀ : Fin p := ⟨c.val, ZMod.val_lt c⟩
      have hfilter : ({j : Fin p | a + b * (j.val : ZMod p) ≠ 0} : Finset (Fin p)) =
          Finset.univ.erase j₀ := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, and_true]
        refine not_congr ⟨fun h0 ↦ Fin.ext ?_, fun hj ↦ ?_⟩
        · have hjc : (j.val : ZMod p) = c := by
            calc (j.val : ZMod p) = b⁻¹ * (b * (j.val : ZMod p)) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
              _ = c := by rw [eq_neg_of_add_eq_zero_right h0]; ring
          have hv := congrArg ZMod.val hjc
          rwa [ZMod.val_natCast_of_lt j.isLt] at hv
        · rw [hj]; simp only [j₀, ZMod.natCast_zmod_val, c]
          calc a + b * (-b⁻¹ * a) = a - (b * b⁻¹) * a := by ring
            _ = 0 := by rw [mul_inv_cancel₀ hb, one_mul, sub_self]
      rw [hfilter, card_erase_of_mem (mem_univ j₀), card_univ, Fintype.card_fin]

@[simp, grind =] theorem hammingNorm_zmodSqGray (p : ℕ) [Fact p.Prime] (θ : ZMod (p ^ 2)) :
    hammingNorm (zmodSqGray p θ) = zmodSqHomWeight p θ := by
  rw [← hammingDist_zero_right, ← zmodSqGray_zero, hammingDist_zmodSqGray, sub_zero]

/-- For prime `p`, `wordGrayMap p ι` is an isometry from `wordHomDist` to `hammingDist`. -/
theorem hammingDist_wordGrayMap (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    (u v : ι → ZMod (p ^ 2)) :
    hammingDist (wordGrayMap p ι u) (wordGrayMap p ι v) = wordHomDist p u v := by
  classical
  rw [hammingDist, wordHomDist_def, wordHomWeight_def]
  simp_rw [Pi.sub_apply, ← hammingDist_zmodSqGray, hammingDist]
  have huniv : (Finset.univ : Finset (ι × Fin p)) =
      (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset (Fin p)) := rfl
  rw [huniv, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]; rfl

/-- For prime `p`, the Hamming weight of `wordGrayMap p ι u` equals `wordHomWeight p u`. -/
@[simp, grind =] theorem hammingNorm_wordGrayMap (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    (u : ι → ZMod (p ^ 2)) : hammingNorm (wordGrayMap p ι u) = wordHomWeight p u := by
  rw [← hammingDist_zero_right, ← wordGrayMap_zero, hammingDist_wordGrayMap, wordHomDist_zero_right]

/-- For prime `p`, the classical Gray map `zmodSqGray p` is injective. -/
theorem zmodSqGray_injective (p : ℕ) [Fact p.Prime] : Function.Injective (zmodSqGray p) := by
  intro θ η h
  have hd : hammingDist (zmodSqGray p θ) (zmodSqGray p η) = 0 := by rw [h, hammingDist_self]
  rwa [hammingDist_zmodSqGray, zmodSqHomWeight_eq_zero_iff, sub_eq_zero] at hd

/-- For prime `p` and any coordinate type `ι`, `wordGrayMap p ι` is injective. -/
theorem wordGrayMap_injective (p : ℕ) [Fact p.Prime] (ι : Type*) :
    Function.Injective (wordGrayMap p ι) := fun _ _ h ↦
  funext fun i ↦ zmodSqGray_injective p (funext fun j ↦ congrFun h (i, j))

/-- Triangle inequality for `wordHomDist` over `ZMod (p ^ 2)` when `p` is prime. -/
theorem wordHomDist_triangle (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    (u v w : ι → ZMod (p ^ 2)) : wordHomDist p u w ≤ wordHomDist p u v + wordHomDist p v w := by
  simp only [← hammingDist_wordGrayMap]; exact hammingDist_triangle _ _ _

/-- For prime `p`, `wordHomDist p u v = 0` if and only if `u = v`. -/
@[simp, grind =] theorem wordHomDist_eq_zero_iff (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    {u v : ι → ZMod (p ^ 2)} : wordHomDist p u v = 0 ↔ u = v := by
  rw [← hammingDist_wordGrayMap, hammingDist_eq_zero, (wordGrayMap_injective p ι).eq_iff]

@[simp, grind =] theorem wordHomWeight_eq_zero_iff (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    {u : ι → ZMod (p ^ 2)} : wordHomWeight p u = 0 ↔ u = 0 := by
  rw [← wordHomDist_zero_right, wordHomDist_eq_zero_iff]

end GrayIsometry

end ModularCyclic
