module

public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Difference Rings and the Inversive Hull

This module develops inversive ring endomorphisms and the colimit inversive hull (perfection) of
commutative difference rings `(R, σ)` modeled on canonical ring endomorphisms `σ : R →+* R`:

- Inversiveness (`RingHom.IsInversive`) and basic closure properties (`RingHom.isInversive_id`,
  `RingHom.IsInversive.comp`, `RingEquiv.isInversive`).
- The colimit inversive hull (`RingHom.InversiveHull`) realized as the quotient of `R × ℕ` by
  `RingHom.inversiveHullSetoid`, equipped with its canonical `CommRing` and `Nontrivial`
  structures, level homomorphisms (`RingHom.toInversiveHullAt`, `RingHom.toInversiveHull`), and
  canonical inversive automorphism (`RingHom.inversiveHullAut`).
- The universal property (`RingHom.inversiveHullLift`, `RingHom.existsUnique_inversiveHull_ringHom`)
  characterizing `(σ.InversiveHull, σ.inversiveHullAut)` as initial among inversive difference
  rings under `(R, σ)`, together with preservation of integral domains
  (`RingHom.isDomain_inversiveHull`), fields (`RingHom.InversiveHull.instField` with `toCommRing`
  definitionally equal to `RingHom.InversiveHull.instCommRing`), and algebraic closure
  (`RingHom.InversiveHull.instIsAlgClosed`).

## Main declarations

- `RingHom.IsInversive`, `RingHom.inversiveHullSetoid`, `RingHom.InversiveHull`,
  `RingHom.InversiveHull.mk`: inversiveness and the inversive hull quotient on `R × ℕ`.
- `RingHom.toInversiveHullAt`, `RingHom.toInversiveHull`, `RingHom.inversiveHullAut`,
  `RingHom.inversiveHullEquivOfIsInversive`: canonical level maps, base morphism, and
  automorphism on the inversive hull.
- `RingHom.inversiveHullLift`, `RingHom.existsUnique_inversiveHull_ringHom`: universal property
  into difference rings with bijective endomorphism.
- `RingHom.isDomain_inversiveHull`, `RingHom.InversiveHull.instField`,
  `RingHom.InversiveHull.instIsAlgClosed`: preservation of domains, fields, and algebraic closure.
-/

@[expose] public section

namespace RingHom

section IsInversiveSemiring

variable {R : Type*} [Semiring R]

/-- A ring endomorphism $\sigma : R \to R$ of a semiring is inversive if its underlying map is
bijective (equivalently, $\sigma$ is a ring automorphism). -/
def IsInversive (σ : R →+* R) : Prop :=
  Function.Bijective σ

/-- Definitional equality for `RingHom.IsInversive`. -/
lemma isInversive_def (σ : R →+* R) : σ.IsInversive = Function.Bijective σ :=
  rfl

/-- Unfolding equivalence for `RingHom.IsInversive`. -/
@[simp, grind =]
lemma isInversive_iff {σ : R →+* R} : σ.IsInversive ↔ Function.Bijective σ :=
  Iff.rfl

/-- An inversive ring endomorphism is injective. -/
lemma IsInversive.injective {σ : R →+* R} (hσ : σ.IsInversive) : Function.Injective σ :=
  hσ.1

/-- An inversive ring endomorphism is surjective. -/
lemma IsInversive.surjective {σ : R →+* R} (hσ : σ.IsInversive) : Function.Surjective σ :=
  hσ.2

/-- The identity ring endomorphism is inversive. -/
theorem isInversive_id : (RingHom.id R).IsInversive :=
  Function.bijective_id

/-- The composition of two inversive ring endomorphisms is inversive. -/
theorem IsInversive.comp {σ τ : R →+* R} (hσ : σ.IsInversive) (hτ : τ.IsInversive) :
    (σ.comp τ).IsInversive := by
  rw [isInversive_iff, RingHom.coe_comp]
  exact Function.Bijective.comp hσ hτ

/-- Every ring automorphism `e : R ≃+* R` is inversive when viewed as a ring endomorphism. -/
theorem _root_.RingEquiv.isInversive (e : R ≃+* R) : (e : R →+* R).IsInversive :=
  e.bijective

end IsInversiveSemiring

section InversiveHullCommRing

variable {R : Type*} [CommRing R]

/-- The directed-colimit equivalence relation on $R \times \mathbb{N}$ associated to a ring
endomorphism $\sigma : R \to R$: pairs $(a, m)$ and $(b, n)$ are equivalent when
$\sigma^{n + k}(a) = \sigma^{m + k}(b)$ for some $k \in \mathbb{N}$. -/
def inversiveHullSetoid (σ : R →+* R) : Setoid (R × ℕ) where
  r p q := ∃ k : ℕ, (σ^[q.2 + k]) p.1 = (σ^[p.2 + k]) q.1
  iseqv := by
    refine ⟨fun _ ↦ ⟨0, rfl⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, ?_⟩
    rintro ⟨a, m⟩ ⟨b, n⟩ ⟨c, l⟩ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨n + k₁ + k₂, ?_⟩
    have h1 : l + (n + k₁ + k₂) = (l + k₂) + (n + k₁) := by omega
    have h2 : m + (n + k₁ + k₂) = (m + k₁) + (n + k₂) := by omega
    rw [h1, Function.iterate_add_apply, hk₁, ← Function.iterate_add_apply,
      Nat.add_comm (l + k₂) (m + k₁), Function.iterate_add_apply, hk₂,
      ← Function.iterate_add_apply, h2]

/-- The inversive hull (perfection) of a commutative ring $R$ along an endomorphism
$\sigma : R \to R$, realized as the quotient of $R \times \mathbb{N}$ by
`RingHom.inversiveHullSetoid`. Element $(a, m)$ represents the formal $\sigma^{-m}(a)$. -/
def InversiveHull (σ : R →+* R) : Type _ :=
  Quotient (inversiveHullSetoid σ)

namespace InversiveHull

/-- The equivalence class of $(a, m)$ in `σ.InversiveHull`, representing $\sigma^{-m}(a)$. -/
def mk (σ : R →+* R) (a : R) (m : ℕ) : σ.InversiveHull :=
  Quotient.mk (inversiveHullSetoid σ) (a, m)

/-- Definitional equality for `RingHom.InversiveHull.mk`. -/
lemma mk_def (σ : R →+* R) (a : R) (m : ℕ) :
    mk σ a m = Quotient.mk (inversiveHullSetoid σ) (a, m) :=
  rfl

/-- Every element of `σ.InversiveHull` is represented as `mk σ a m` for some $a \in R$ and
$m \in \mathbb{N}$. -/
theorem exists_rep {σ : R →+* R} (x : σ.InversiveHull) : ∃ (a : R) (m : ℕ), mk σ a m = x := by
  rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
  exact ⟨a, m, rfl⟩

/-- Equality criterion for representatives in `σ.InversiveHull`: `mk σ a m = mk σ b n` if and only
if $\sigma^{n + k}(a) = \sigma^{m + k}(b)$ for some $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem mk_eq_mk_iff {σ : R →+* R} {a b : R} {m n : ℕ} :
    mk σ a m = mk σ b n ↔ ∃ k : ℕ, (σ^[n + k]) a = (σ^[m + k]) b :=
  Quotient.eq

/-- When $\sigma$ is injective, two formal iterates $\sigma^{-m}(a)$ and $\sigma^{-n}(b)$ agree in
the inversive hull if and only if $\sigma^n(a) = \sigma^m(b)$. -/
theorem mk_eq_mk_iff_of_injective {σ : R →+* R} (hσ : Function.Injective σ)
    {a b : R} {m n : ℕ} :
    mk σ a m = mk σ b n ↔ (σ^[n]) a = (σ^[m]) b := by
  rw [mk_eq_mk_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ hσ.iterate k ?_, fun h ↦ ⟨0, by simpa using h⟩⟩
  simpa only [Nat.add_comm _ k, Function.iterate_add_apply] using hk

/-- Shifting numerator and level simultaneously by $k$ steps preserves the class in
`σ.InversiveHull`. -/
theorem mk_iterate_add (σ : R →+* R) (a : R) (m k : ℕ) :
    mk σ ((σ^[k]) a) (m + k) = mk σ a m :=
  mk_eq_mk_iff.mpr ⟨0, by simp [Function.iterate_add_apply]⟩

/-- One-step shift simplification: `mk σ (σ a) (m + 1) = mk σ a m`. -/
@[simp]
theorem mk_apply_succ (σ : R →+* R) (a : R) (m : ℕ) :
    mk σ (σ a) (m + 1) = mk σ a m :=
  mk_iterate_add σ a m 1

private lemma iterate_shift_pair (σ : R →+* R) {a₁ a₂ : R} {m₁ m₂ k₁ : ℕ}
    (h : (σ^[m₂ + k₁]) a₁ = (σ^[m₁ + k₁]) a₂) (n₁ n₂ k₂ : ℕ) :
    (σ^[(m₂ + n₂) + (k₁ + k₂)]) ((σ^[n₁]) a₁) =
      (σ^[(m₁ + n₁) + (k₁ + k₂)]) ((σ^[n₂]) a₂) := by
  have e1 : (m₂ + n₂) + (k₁ + k₂) + n₁ = (n₁ + n₂ + k₂) + (m₂ + k₁) := by omega
  have e2 : (n₁ + n₂ + k₂) + (m₁ + k₁) = (m₁ + n₁) + (k₁ + k₂) + n₂ := by omega
  rw [← Function.iterate_add_apply, e1, Function.iterate_add_apply, h,
    ← Function.iterate_add_apply, e2, Function.iterate_add_apply]

/-- Zero element of `σ.InversiveHull`, represented by $(0, 0)$. -/
instance instZero (σ : R →+* R) : Zero σ.InversiveHull :=
  ⟨mk σ 0 0⟩

/-- Multiplicative identity of `σ.InversiveHull`, represented by $(1, 0)$. -/
instance instOne (σ : R →+* R) : One σ.InversiveHull :=
  ⟨mk σ 1 0⟩

/-- Negation on `σ.InversiveHull`, acting componentwise on representatives. -/
instance instNeg (σ : R →+* R) : Neg σ.InversiveHull where
  neg := Quotient.lift (fun p ↦ mk σ (-p.1) p.2) fun ⟨_, _⟩ ⟨_, _⟩ ⟨k, hk⟩ ↦
    mk_eq_mk_iff.mpr ⟨k, by rw [iterate_map_neg, iterate_map_neg, hk]⟩

/-- Addition on `σ.InversiveHull`, given by
$\sigma^{-m}(a) + \sigma^{-n}(b) = \sigma^{-(m+n)}(\sigma^n(a) + \sigma^m(b))$. -/
instance instAdd (σ : R →+* R) : Add σ.InversiveHull where
  add := Quotient.lift₂ (fun p q ↦ mk σ ((σ^[q.2]) p.1 + (σ^[p.2]) q.1) (p.2 + q.2))
    fun ⟨_, m₁⟩ ⟨_, n₁⟩ ⟨a₂, m₂⟩ ⟨_, n₂⟩ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ by
      rw [mk_eq_mk_iff]
      refine ⟨k₁ + k₂, ?_⟩
      rw [iterate_map_add, iterate_map_add, iterate_shift_pair σ hk₁ n₁ n₂ k₂]
      have h2 := iterate_shift_pair σ hk₂ m₁ m₂ k₁
      simpa only [Nat.add_comm m₂ n₂, Nat.add_comm m₁ n₁, Nat.add_comm k₂ k₁] using
        congrArg ((σ^[(m₁ + n₁) + (k₁ + k₂)]) ((σ^[n₂]) a₂) + ·) h2

/-- Multiplication on `σ.InversiveHull`, given by
$\sigma^{-m}(a) \cdot \sigma^{-n}(b) = \sigma^{-(m+n)}(\sigma^n(a) \cdot \sigma^m(b))$. -/
instance instMul (σ : R →+* R) : Mul σ.InversiveHull where
  mul := Quotient.lift₂ (fun p q ↦ mk σ ((σ^[q.2]) p.1 * (σ^[p.2]) q.1) (p.2 + q.2))
    fun ⟨_, m₁⟩ ⟨_, n₁⟩ ⟨a₂, m₂⟩ ⟨_, n₂⟩ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ by
      rw [mk_eq_mk_iff]
      refine ⟨k₁ + k₂, ?_⟩
      rw [iterate_map_mul, iterate_map_mul, iterate_shift_pair σ hk₁ n₁ n₂ k₂]
      have h2 := iterate_shift_pair σ hk₂ m₁ m₂ k₁
      simpa only [Nat.add_comm m₂ n₂, Nat.add_comm m₁ n₁, Nat.add_comm k₂ k₁] using
        congrArg ((σ^[(m₁ + n₁) + (k₁ + k₂)]) ((σ^[n₂]) a₂) * ·) h2

/-- At any level $m$, the representative of $0 \in R$ equals $0$ in `σ.InversiveHull`. -/
@[simp]
theorem mk_zero (σ : R →+* R) (m : ℕ) : mk σ 0 m = 0 :=
  mk_eq_mk_iff.mpr ⟨0, by simp [iterate_map_zero]⟩

/-- At any level $m$, the representative of $1 \in R$ equals $1$ in `σ.InversiveHull`. -/
@[simp]
theorem mk_one (σ : R →+* R) (m : ℕ) : mk σ 1 m = 1 :=
  mk_eq_mk_iff.mpr ⟨0, by simp [iterate_map_one]⟩

/-- Formula for adding two representatives in `σ.InversiveHull`. -/
@[simp]
theorem mk_add (σ : R →+* R) (a b : R) (m n : ℕ) :
    mk σ a m + mk σ b n = mk σ ((σ^[n]) a + (σ^[m]) b) (m + n) :=
  rfl

/-- Formula for negating a representative in `σ.InversiveHull`. -/
@[simp]
theorem mk_neg (σ : R →+* R) (a : R) (m : ℕ) :
    -mk σ a m = mk σ (-a) m :=
  rfl

/-- Formula for multiplying two representatives in `σ.InversiveHull`. -/
@[simp]
theorem mk_mul (σ : R →+* R) (a b : R) (m n : ℕ) :
    mk σ a m * mk σ b n = mk σ ((σ^[n]) a * (σ^[m]) b) (m + n) :=
  rfl

/-- Addition of two representatives at the same level $m$ adds their numerators at level $m$. -/
theorem mk_add_same (σ : R →+* R) (a b : R) (m : ℕ) :
    mk σ a m + mk σ b m = mk σ (a + b) m := by
  rw [mk_add, ← iterate_map_add, mk_iterate_add]

/-- Multiplication of two representatives at the same level $m$ multiplies their numerators at
level $m$. -/
theorem mk_mul_same (σ : R →+* R) (a b : R) (m : ℕ) :
    mk σ a m * mk σ b m = mk σ (a * b) m := by
  rw [mk_mul, ← iterate_map_mul, mk_iterate_add]

private lemma lift_common_three (σ : R →+* R) (a b c : R) (m n l : ℕ) :
    mk σ a m = mk σ ((σ^[n + l]) a) (m + n + l) ∧
      mk σ b n = mk σ ((σ^[m + l]) b) (m + n + l) ∧
      mk σ c l = mk σ ((σ^[m + n]) c) (m + n + l) := by
  have e1 : m + n + l = m + (n + l) := by omega
  have e2 : m + n + l = n + (m + l) := by omega
  have e3 : m + n + l = l + (m + n) := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, mk_iterate_add]
  · rw [e2, mk_iterate_add]
  · rw [e3, mk_iterate_add]

/-- Commutative ring structure on the inversive hull `σ.InversiveHull` of a commutative ring $R$
along $\sigma : R \to R$. -/
instance instCommRing (σ : R →+* R) : CommRing σ.InversiveHull where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    rcases Quotient.exists_rep y with ⟨⟨b, n⟩, rfl⟩
    rcases Quotient.exists_rep z with ⟨⟨c, l⟩, rfl⟩
    obtain ⟨ha, hb, hc⟩ := lift_common_three σ a b c m n l
    change mk σ a m + mk σ b n + mk σ c l = mk σ a m + (mk σ b n + mk σ c l)
    rw [ha, hb, hc, mk_add_same, mk_add_same, mk_add_same, mk_add_same, add_assoc]
  zero_add x := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    change (0 : σ.InversiveHull) + mk σ a m = mk σ a m
    rw [← mk_zero σ m, mk_add_same, zero_add]
  add_zero x := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    change mk σ a m + (0 : σ.InversiveHull) = mk σ a m
    rw [← mk_zero σ m, mk_add_same, add_zero]
  neg_add_cancel x := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    change -mk σ a m + mk σ a m = 0
    rw [mk_neg, mk_add_same, neg_add_cancel, mk_zero]
  add_comm x y := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    rcases Quotient.exists_rep y with ⟨⟨b, n⟩, rfl⟩
    change mk σ a m + mk σ b n = mk σ b n + mk σ a m
    rw [mk_add, mk_add, add_comm ((σ^[n]) a), Nat.add_comm]
  mul_assoc x y z := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    rcases Quotient.exists_rep y with ⟨⟨b, n⟩, rfl⟩
    rcases Quotient.exists_rep z with ⟨⟨c, l⟩, rfl⟩
    obtain ⟨ha, hb, hc⟩ := lift_common_three σ a b c m n l
    change mk σ a m * mk σ b n * mk σ c l = mk σ a m * (mk σ b n * mk σ c l)
    rw [ha, hb, hc, mk_mul_same, mk_mul_same, mk_mul_same, mk_mul_same, mul_assoc]
  zero_mul x := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    change (0 : σ.InversiveHull) * mk σ a m = 0
    rw [← mk_zero σ m, mk_mul_same, zero_mul, mk_zero]
  mul_zero x := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    change mk σ a m * (0 : σ.InversiveHull) = 0
    rw [← mk_zero σ m, mk_mul_same, mul_zero, mk_zero]
  one_mul x := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    change (1 : σ.InversiveHull) * mk σ a m = mk σ a m
    rw [← mk_one σ m, mk_mul_same, one_mul]
  mul_one x := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    change mk σ a m * (1 : σ.InversiveHull) = mk σ a m
    rw [← mk_one σ m, mk_mul_same, mul_one]
  left_distrib x y z := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    rcases Quotient.exists_rep y with ⟨⟨b, n⟩, rfl⟩
    rcases Quotient.exists_rep z with ⟨⟨c, l⟩, rfl⟩
    obtain ⟨ha, hb, hc⟩ := lift_common_three σ a b c m n l
    change mk σ a m * (mk σ b n + mk σ c l) = mk σ a m * mk σ b n + mk σ a m * mk σ c l
    rw [ha, hb, hc, mk_add_same, mk_mul_same, mk_mul_same, mk_mul_same, mk_add_same, mul_add]
  right_distrib x y z := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    rcases Quotient.exists_rep y with ⟨⟨b, n⟩, rfl⟩
    rcases Quotient.exists_rep z with ⟨⟨c, l⟩, rfl⟩
    obtain ⟨ha, hb, hc⟩ := lift_common_three σ a b c m n l
    change (mk σ a m + mk σ b n) * mk σ c l = mk σ a m * mk σ c l + mk σ b n * mk σ c l
    rw [ha, hb, hc, mk_add_same, mk_mul_same, mk_mul_same, mk_mul_same, mk_add_same, add_mul]
  mul_comm x y := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    rcases Quotient.exists_rep y with ⟨⟨b, n⟩, rfl⟩
    change mk σ a m * mk σ b n = mk σ b n * mk σ a m
    rw [mk_mul, mk_mul, mul_comm ((σ^[n]) a), Nat.add_comm]

/-- Formula for subtracting two representatives in `σ.InversiveHull`. -/
@[simp]
theorem mk_sub (σ : R →+* R) (a b : R) (m n : ℕ) :
    mk σ a m - mk σ b n = mk σ ((σ^[n]) a - (σ^[m]) b) (m + n) := by
  rw [sub_eq_add_neg, mk_neg, mk_add, iterate_map_neg, ← sub_eq_add_neg]

/-- Raising a representative `mk σ a m` to the $k$-th power raises its numerator to the $k$-th
power at the same level $m$. -/
@[simp]
theorem mk_pow (σ : R →+* R) (a : R) (m k : ℕ) :
    mk σ a m ^ k = mk σ (a ^ k) m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, mk_mul_same, ← pow_succ]

/-- Over a nontrivial commutative ring $R$, the inversive hull `σ.InversiveHull` is nontrivial
for every ring endomorphism $\sigma : R \to R$. -/
instance instNontrivial [Nontrivial R] (σ : R →+* R) : Nontrivial σ.InversiveHull where
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (α := R) <| by
    have h01 : mk σ 0 0 = mk σ 1 0 := h
    obtain ⟨k, hk⟩ := mk_eq_mk_iff.mp h01
    simp [iterate_map_zero, iterate_map_one] at hk⟩

end InversiveHull

/-- The level-$m$ ring homomorphism $R \to \sigma.\mathrm{InversiveHull}$ sending $a$ to the class
of $(a, m)$. -/
def toInversiveHullAt (σ : R →+* R) (m : ℕ) : R →+* σ.InversiveHull where
  toFun a := InversiveHull.mk σ a m
  map_one' := InversiveHull.mk_one σ m
  map_mul' a b := (InversiveHull.mk_mul_same σ a b m).symm
  map_zero' := InversiveHull.mk_zero σ m
  map_add' a b := (InversiveHull.mk_add_same σ a b m).symm

/-- Definitional characterization of `RingHom.toInversiveHullAt` as a function. -/
theorem toInversiveHullAt_def (σ : R →+* R) (m : ℕ) :
    ⇑(σ.toInversiveHullAt m) = fun a ↦ InversiveHull.mk σ a m :=
  rfl

/-- Pointwise evaluation of `RingHom.toInversiveHullAt` at level $m$. -/
@[simp, grind =]
theorem toInversiveHullAt_apply (σ : R →+* R) (m : ℕ) (a : R) :
    σ.toInversiveHullAt m a = InversiveHull.mk σ a m :=
  rfl

/-- Composing the level-$(m + k)$ map with $\sigma^k$ recovers the level-$m$ map into the
inversive hull. -/
theorem toInversiveHullAt_comp_iterate (σ : R →+* R) (m k : ℕ) (a : R) :
    σ.toInversiveHullAt (m + k) ((σ^[k]) a) = σ.toInversiveHullAt m a :=
  InversiveHull.mk_iterate_add σ a m k

/-- The canonical base ring homomorphism $R \to \sigma.\mathrm{InversiveHull}$ sending $a$ to
`InversiveHull.mk σ a 0`. -/
def toInversiveHull (σ : R →+* R) : R →+* σ.InversiveHull where
  toFun a := InversiveHull.mk σ a 0
  map_one' := rfl
  map_mul' a b := (InversiveHull.mk_mul_same σ a b 0).symm
  map_zero' := rfl
  map_add' a b := (InversiveHull.mk_add_same σ a b 0).symm

/-- Relation between `RingHom.toInversiveHull` and level-$0$ `RingHom.toInversiveHullAt`. -/
theorem toInversiveHull_def (σ : R →+* R) :
    σ.toInversiveHull = σ.toInversiveHullAt 0 :=
  rfl

/-- Evaluation formula for `RingHom.toInversiveHull` in terms of `InversiveHull.mk`. -/
@[grind =]
theorem toInversiveHull_apply (σ : R →+* R) (a : R) :
    σ.toInversiveHull a = InversiveHull.mk σ a 0 :=
  rfl

/-- The canonical ring automorphism on `σ.InversiveHull` extending $\sigma$, mapping
$\mathrm{mk}\,\sigma\,a\,m \mapsto \mathrm{mk}\,\sigma\,(\sigma(a))\,m$ with inverse
$\mathrm{mk}\,\sigma\,a\,m \mapsto \mathrm{mk}\,\sigma\,a\,(m + 1)$. -/
def inversiveHullAut (σ : R →+* R) : σ.InversiveHull ≃+* σ.InversiveHull where
  toFun := Quotient.lift (fun p ↦ InversiveHull.mk σ (σ p.1) p.2)
    fun ⟨a, m⟩ ⟨b, n⟩ ⟨k, hk⟩ ↦ InversiveHull.mk_eq_mk_iff.mpr ⟨k, by
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
        Function.iterate_succ_apply', Function.iterate_succ_apply', hk]⟩
  invFun := Quotient.lift (fun p ↦ InversiveHull.mk σ p.1 (p.2 + 1))
    fun ⟨a, m⟩ ⟨b, n⟩ ⟨k, hk⟩ ↦ InversiveHull.mk_eq_mk_iff.mpr ⟨k, by
      have e1 : n + 1 + k = (n + k) + 1 := by omega
      have e2 : m + 1 + k = (m + k) + 1 := by omega
      rw [e1, e2, Function.iterate_succ_apply', Function.iterate_succ_apply', hk]⟩
  left_inv x := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    exact InversiveHull.mk_apply_succ σ a m
  right_inv x := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    exact InversiveHull.mk_apply_succ σ a m
  map_mul' x y := by
    rcases InversiveHull.exists_rep x with ⟨a, m, rfl⟩
    rcases InversiveHull.exists_rep y with ⟨b, n, rfl⟩
    change InversiveHull.mk σ (σ ((σ^[n]) a * (σ^[m]) b)) (m + n) =
      InversiveHull.mk σ ((σ^[n]) (σ a) * (σ^[m]) (σ b)) (m + n)
    rw [map_mul, ← Function.iterate_succ_apply' (f := σ), Function.iterate_succ_apply,
      ← Function.iterate_succ_apply' (f := σ), Function.iterate_succ_apply]
  map_add' x y := by
    rcases InversiveHull.exists_rep x with ⟨a, m, rfl⟩
    rcases InversiveHull.exists_rep y with ⟨b, n, rfl⟩
    change InversiveHull.mk σ (σ ((σ^[n]) a + (σ^[m]) b)) (m + n) =
      InversiveHull.mk σ ((σ^[n]) (σ a) + (σ^[m]) (σ b)) (m + n)
    rw [map_add, ← Function.iterate_succ_apply' (f := σ), Function.iterate_succ_apply,
      ← Function.iterate_succ_apply' (f := σ), Function.iterate_succ_apply]

/-- Forward action of `RingHom.inversiveHullAut` on a representative `InversiveHull.mk σ a m`. -/
@[simp, grind =]
theorem inversiveHullAut_apply (σ : R →+* R) (a : R) (m : ℕ) :
    σ.inversiveHullAut (InversiveHull.mk σ a m) = InversiveHull.mk σ (σ a) m :=
  rfl

/-- Inverse action of `RingHom.inversiveHullAut` on a representative `InversiveHull.mk σ a m`,
incrementing the level by $1$. -/
@[simp, grind =]
theorem inversiveHullAut_symm_apply (σ : R →+* R) (a : R) (m : ℕ) :
    σ.inversiveHullAut.symm (InversiveHull.mk σ a m) = InversiveHull.mk σ a (m + 1) :=
  rfl

/-- Iterating the inverse of `RingHom.inversiveHullAut` $m$ times on `σ.toInversiveHull a` yields
the representative `InversiveHull.mk σ a m`. -/
theorem inversiveHullAut_symm_iterate_toInversiveHull (σ : R →+* R) (a : R) (m : ℕ) :
    (σ.inversiveHullAut.symm^[m]) (σ.toInversiveHull a) = InversiveHull.mk σ a m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, inversiveHullAut_symm_apply]

/-- The canonical morphism `σ.toInversiveHull` intertwines $\sigma$ on $R$ with the canonical
automorphism `σ.inversiveHullAut` on `σ.InversiveHull`. -/
theorem inversiveHullAut_comp_toInversiveHull (σ : R →+* R) :
    σ.inversiveHullAut.toRingHom.comp σ.toInversiveHull = σ.toInversiveHull.comp σ := by
  ext a
  rfl

/-- Pointwise intertwining identity between `RingHom.inversiveHullAut` and
`RingHom.toInversiveHull`. -/
@[simp]
theorem inversiveHullAut_toInversiveHull (σ : R →+* R) (a : R) :
    σ.inversiveHullAut (σ.toInversiveHull a) = σ.toInversiveHull (σ a) :=
  rfl

/-- The canonical morphism `σ.toInversiveHull` is injective if and only if $\sigma$ itself is
injective. -/
theorem injective_toInversiveHull_iff (σ : R →+* R) :
    Function.Injective σ.toInversiveHull ↔ Function.Injective σ := by
  refine ⟨fun hinj a b hab ↦ hinj ?_, fun hσ a b hab ↦ ?_⟩
  · rw [toInversiveHull_apply, toInversiveHull_apply, InversiveHull.mk_eq_mk_iff]
    exact ⟨1, by simpa using hab⟩
  · rw [toInversiveHull_apply, toInversiveHull_apply,
      InversiveHull.mk_eq_mk_iff_of_injective hσ] at hab
    simpa using hab

/-- The canonical automorphism on `σ.InversiveHull` is inversive as a ring endomorphism. -/
theorem isInversive_inversiveHullAut (σ : R →+* R) :
    (σ.inversiveHullAut : σ.InversiveHull →+* σ.InversiveHull).IsInversive :=
  σ.inversiveHullAut.bijective

/-- If $\sigma$ is inversive, then the canonical morphism $R \to \sigma.\mathrm{InversiveHull}$ is
bijective. -/
theorem IsInversive.bijective_toInversiveHull {σ : R →+* R} (hσ : σ.IsInversive) :
    Function.Bijective σ.toInversiveHull := by
  refine ⟨(σ.injective_toInversiveHull_iff).mpr hσ.injective, fun x ↦ ?_⟩
  rcases InversiveHull.exists_rep x with ⟨b, m, rfl⟩
  obtain ⟨a, rfl⟩ := hσ.surjective.iterate m b
  refine ⟨a, ?_⟩
  have hm := InversiveHull.mk_iterate_add σ a 0 m
  rw [Nat.zero_add] at hm
  rw [toInversiveHull_apply, hm]

/-- The canonical morphism `σ.toInversiveHull` is bijective if and only if $\sigma$ is inversive. -/
theorem bijective_toInversiveHull_iff (σ : R →+* R) :
    Function.Bijective σ.toInversiveHull ↔ σ.IsInversive := by
  refine ⟨fun hbij ↦ ⟨(σ.injective_toInversiveHull_iff).mp hbij.1, fun b ↦ ?_⟩,
    IsInversive.bijective_toInversiveHull⟩
  have hinj : Function.Injective σ := (σ.injective_toInversiveHull_iff).mp hbij.1
  obtain ⟨a, ha⟩ := hbij.2 (InversiveHull.mk σ b 1)
  rw [toInversiveHull_apply, InversiveHull.mk_eq_mk_iff_of_injective hinj] at ha
  exact ⟨a, by simpa using ha⟩

/-- When $\sigma$ is already inversive, `σ.toInversiveHull` upgrades to a ring isomorphism
$R \simeq_{+\cdot} \sigma.\mathrm{InversiveHull}$. -/
noncomputable def inversiveHullEquivOfIsInversive {σ : R →+* R} (hσ : σ.IsInversive) :
    R ≃+* σ.InversiveHull :=
  RingEquiv.ofBijective σ.toInversiveHull hσ.bijective_toInversiveHull

/-- Definitional equality for `RingHom.inversiveHullEquivOfIsInversive`. -/
theorem inversiveHullEquivOfIsInversive_def {σ : R →+* R} (hσ : σ.IsInversive) :
    σ.inversiveHullEquivOfIsInversive hσ =
      RingEquiv.ofBijective σ.toInversiveHull hσ.bijective_toInversiveHull :=
  rfl

/-- Forward evaluation of `RingHom.inversiveHullEquivOfIsInversive` coincides with
`RingHom.toInversiveHull`. -/
@[simp]
theorem inversiveHullEquivOfIsInversive_apply {σ : R →+* R} (hσ : σ.IsInversive) (a : R) :
    σ.inversiveHullEquivOfIsInversive hσ a = σ.toInversiveHull a :=
  rfl

/-- Left-inverse cancellation for `RingHom.inversiveHullEquivOfIsInversive` on
`RingHom.toInversiveHull`. -/
@[simp]
theorem inversiveHullEquivOfIsInversive_symm_toInversiveHull {σ : R →+* R} (hσ : σ.IsInversive)
    (a : R) :
    (σ.inversiveHullEquivOfIsInversive hσ).symm (σ.toInversiveHull a) = a :=
  (σ.inversiveHullEquivOfIsInversive hσ).symm_apply_apply a

section UniversalProperty

variable {S : Type*} [CommRing S]

/-- Universal lift from `σ.InversiveHull` into any commutative ring $S$ equipped with a ring
automorphism $\tau : S \simeq_{+\cdot} S$ and a difference morphism $\varphi : R \to S$ satisfying
$\varphi \circ \sigma = \tau \circ \varphi$, sending $\mathrm{mk}\,\sigma\,a\,m$ to
$\tau^{-m}(\varphi(a))$. -/
def inversiveHullLift (σ : R →+* R) (τ : S ≃+* S) (φ : R →+* S)
    (hφ : φ.comp σ = τ.toRingHom.comp φ) : σ.InversiveHull →+* S where
  toFun := Quotient.lift (fun p ↦ (τ.symm^[p.2]) (φ p.1))
    fun ⟨a, m⟩ ⟨b, n⟩ ⟨k, hk⟩ ↦ by
      dsimp only at hk ⊢
      apply τ.injective.iterate (m + n + k)
      have e1 : m + n + k = (n + k) + m := by omega
      have e2 : m + n + k = (m + k) + n := by omega
      have hsem : Function.Semiconj φ σ τ := RingHom.congr_fun hφ
      have hφk := congrArg φ hk
      rw [hsem.iterate_right, hsem.iterate_right] at hφk
      conv_lhs =>
        rw [e1, Function.iterate_add_apply, Function.RightInverse.iterate τ.apply_symm_apply, hφk]
      conv_rhs =>
        rw [e2, Function.iterate_add_apply, Function.RightInverse.iterate τ.apply_symm_apply]
  map_one' := by
    change (τ.symm^[0]) (φ 1) = 1
    simp
  map_mul' x y := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    rcases Quotient.exists_rep y with ⟨⟨b, n⟩, rfl⟩
    change (τ.symm^[m + n]) (φ ((σ^[n]) a * (σ^[m]) b)) =
      (τ.symm^[m]) (φ a) * (τ.symm^[n]) (φ b)
    have hsem : Function.Semiconj φ σ τ := RingHom.congr_fun hφ
    rw [map_mul, hsem.iterate_right, hsem.iterate_right, iterate_map_mul,
      Function.iterate_add_apply, Function.LeftInverse.iterate τ.symm_apply_apply]
    conv_lhs =>
      rhs
      rw [Nat.add_comm m n, Function.iterate_add_apply,
        Function.LeftInverse.iterate τ.symm_apply_apply]
  map_zero' := by
    change (τ.symm^[0]) (φ 0) = 0
    simp
  map_add' x y := by
    rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
    rcases Quotient.exists_rep y with ⟨⟨b, n⟩, rfl⟩
    change (τ.symm^[m + n]) (φ ((σ^[n]) a + (σ^[m]) b)) =
      (τ.symm^[m]) (φ a) + (τ.symm^[n]) (φ b)
    have hsem : Function.Semiconj φ σ τ := RingHom.congr_fun hφ
    rw [map_add, hsem.iterate_right, hsem.iterate_right, iterate_map_add,
      Function.iterate_add_apply, Function.LeftInverse.iterate τ.symm_apply_apply]
    conv_lhs =>
      rhs
      rw [Nat.add_comm m n, Function.iterate_add_apply,
        Function.LeftInverse.iterate τ.symm_apply_apply]

/-- Function-level characterization of `RingHom.inversiveHullLift` along `InversiveHull.mk`. -/
theorem inversiveHullLift_def (σ : R →+* R) (τ : S ≃+* S) (φ : R →+* S)
    (hφ : φ.comp σ = τ.toRingHom.comp φ) (m : ℕ) :
    (fun a ↦ σ.inversiveHullLift τ φ hφ (InversiveHull.mk σ a m)) =
      fun a ↦ (τ.symm^[m]) (φ a) :=
  rfl

/-- Evaluation of `RingHom.inversiveHullLift` on a representative `InversiveHull.mk σ a m`. -/
@[simp, grind =]
theorem inversiveHullLift_mk (σ : R →+* R) (τ : S ≃+* S) (φ : R →+* S)
    (hφ : φ.comp σ = τ.toRingHom.comp φ) (a : R) (m : ℕ) :
    σ.inversiveHullLift τ φ hφ (InversiveHull.mk σ a m) = (τ.symm^[m]) (φ a) :=
  rfl

/-- `RingHom.inversiveHullLift` extends $\varphi$ along `σ.toInversiveHull`. -/
theorem inversiveHullLift_comp_toInversiveHull (σ : R →+* R) (τ : S ≃+* S) (φ : R →+* S)
    (hφ : φ.comp σ = τ.toRingHom.comp φ) :
    (σ.inversiveHullLift τ φ hφ).comp σ.toInversiveHull = φ := by
  ext a
  rfl

/-- Pointwise evaluation of `RingHom.inversiveHullLift` along `RingHom.toInversiveHull`. -/
@[simp]
theorem inversiveHullLift_toInversiveHull (σ : R →+* R) (τ : S ≃+* S) (φ : R →+* S)
    (hφ : φ.comp σ = τ.toRingHom.comp φ) (a : R) :
    σ.inversiveHullLift τ φ hφ (σ.toInversiveHull a) = φ a :=
  rfl

/-- `RingHom.inversiveHullLift` intertwines `σ.inversiveHullAut` with $\tau$. -/
theorem inversiveHullLift_comp_inversiveHullAut (σ : R →+* R) (τ : S ≃+* S) (φ : R →+* S)
    (hφ : φ.comp σ = τ.toRingHom.comp φ) :
    (σ.inversiveHullLift τ φ hφ).comp σ.inversiveHullAut.toRingHom =
      τ.toRingHom.comp (σ.inversiveHullLift τ φ hφ) := by
  ext x
  rcases InversiveHull.exists_rep x with ⟨a, m, rfl⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    inversiveHullAut_apply, inversiveHullLift_mk]
  have hcomm : Function.Commute (τ : S → S) τ.symm := fun s ↦ by simp
  have hφa : φ (σ a) = τ (φ a) := RingHom.congr_fun hφ a
  rw [hφa, (hcomm.iterate_right m) (φ a)]

/-- Any difference homomorphism out of `σ.InversiveHull` extending $\varphi$ and intertwining
`σ.inversiveHullAut` with $\tau$ equals `σ.inversiveHullLift τ φ hφ`. -/
theorem inversiveHullLift_unique (σ : R →+* R) (τ : S ≃+* S) (φ : R →+* S)
    (hφ : φ.comp σ = τ.toRingHom.comp φ) {ψ : σ.InversiveHull →+* S}
    (hψ₁ : ψ.comp σ.toInversiveHull = φ)
    (hψ₂ : ψ.comp σ.inversiveHullAut.toRingHom = τ.toRingHom.comp ψ) :
    ψ = σ.inversiveHullLift τ φ hφ := by
  have hsymm : ∀ z : σ.InversiveHull, ψ (σ.inversiveHullAut.symm z) = τ.symm (ψ z) := fun z ↦ by
    apply τ.injective
    rw [τ.apply_symm_apply]
    have hz := RingHom.congr_fun hψ₂ (σ.inversiveHullAut.symm z)
    simpa using hz.symm
  have hiter : ∀ (m : ℕ) (z : σ.InversiveHull),
      ψ ((σ.inversiveHullAut.symm^[m]) z) = (τ.symm^[m]) (ψ z) := fun m z ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hsymm, ih]
  ext x
  rcases InversiveHull.exists_rep x with ⟨a, m, rfl⟩
  rw [inversiveHullLift_mk, ← σ.inversiveHullAut_symm_iterate_toInversiveHull a m, hiter,
    ← RingHom.comp_apply, hψ₁]

/-- Universal property of the inversive hull: for any commutative ring $S$, ring automorphism
$\tau : S \simeq_{+\cdot} S$, and ring homomorphism $\varphi : R \to S$ satisfying
$\varphi \circ \sigma = \tau \circ \varphi$, there exists a unique ring homomorphism
$\psi : \sigma.\mathrm{InversiveHull} \to S$ extending $\varphi$ along `σ.toInversiveHull` and
intertwining `σ.inversiveHullAut` with $\tau$. -/
theorem existsUnique_inversiveHull_ringHom (σ : R →+* R) (τ : S ≃+* S) (φ : R →+* S)
    (hφ : φ.comp σ = τ.toRingHom.comp φ) :
    ∃! ψ : σ.InversiveHull →+* S,
      ψ.comp σ.toInversiveHull = φ ∧
        ψ.comp σ.inversiveHullAut.toRingHom = τ.toRingHom.comp ψ :=
  ⟨σ.inversiveHullLift τ φ hφ,
    ⟨σ.inversiveHullLift_comp_toInversiveHull τ φ hφ,
      σ.inversiveHullLift_comp_inversiveHullAut τ φ hφ⟩,
    fun _ ⟨h₁, h₂⟩ ↦ σ.inversiveHullLift_unique τ φ hφ h₁ h₂⟩

end UniversalProperty

/-- If $R$ is an integral domain and $\sigma : R \to R$ is injective, then `σ.InversiveHull` is an
integral domain. -/
theorem isDomain_inversiveHull [IsDomain R] {σ : R →+* R} (hσ : Function.Injective σ) :
    IsDomain σ.InversiveHull := by
  have hnozero : NoZeroDivisors σ.InversiveHull :=
    { eq_zero_or_eq_zero_of_mul_eq_zero := fun {x y} hxy ↦ by
        rcases Quotient.exists_rep x with ⟨⟨a, m⟩, rfl⟩
        rcases Quotient.exists_rep y with ⟨⟨b, n⟩, rfl⟩
        change InversiveHull.mk σ a m * InversiveHull.mk σ b n = 0 at hxy
        rw [InversiveHull.mk_mul, ← InversiveHull.mk_zero σ (m + n),
          InversiveHull.mk_eq_mk_iff_of_injective hσ] at hxy
        have hmul : (σ^[n]) a * (σ^[m]) b = 0 :=
          (hσ.iterate (m + n)) (by simpa [iterate_map_zero] using hxy)
        rcases mul_eq_zero.mp hmul with ha | hb
        · left
          have ha0 : a = 0 := (hσ.iterate n) (by simpa [iterate_map_zero] using ha)
          change InversiveHull.mk σ a m = 0
          simp [ha0]
        · right
          have hb0 : b = 0 := (hσ.iterate m) (by simpa [iterate_map_zero] using hb)
          change InversiveHull.mk σ b n = 0
          simp [hb0] }
  exact NoZeroDivisors.to_isDomain σ.InversiveHull

end InversiveHullCommRing

section InversiveHullField

variable {K : Type*} [Field K]

namespace InversiveHull

/-- Field structure on the inversive hull `σ.InversiveHull` of a field $K$ along any ring
endomorphism $\sigma : K \to K$, whose underlying `CommRing` structure is definitionally equal to
`RingHom.InversiveHull.instCommRing`. -/
noncomputable instance instField (σ : K →+* K) : Field σ.InversiveHull where
  inv := Quotient.lift (fun p ↦ mk σ p.1⁻¹ p.2) fun ⟨a, m⟩ ⟨b, n⟩ h ↦ by
    have hab : (σ^[n]) a = (σ^[m]) b :=
      (mk_eq_mk_iff_of_injective σ.injective).mp (Quotient.sound h)
    have hinv : Function.Semiconj (·⁻¹) σ σ := fun y ↦ (map_inv₀ σ y).symm
    rw [mk_eq_mk_iff_of_injective σ.injective, ← hinv.iterate_right n,
      ← hinv.iterate_right m, hab]
  mul_inv_cancel := by
    rintro ⟨a, m⟩ ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact ha (mk_zero σ m)
    change mk σ a m * mk σ a⁻¹ m = 1
    rw [mk_mul_same, mul_inv_cancel₀ ha0, mk_one]
  inv_zero := by
    change mk σ (0 : K)⁻¹ 0 = 0
    simp
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl
  qsmul := _
  qsmul_def := fun _ _ ↦ rfl

/-- Formula for inverting a representative in the inversive hull of a field. -/
@[simp]
theorem mk_inv (σ : K →+* K) (a : K) (m : ℕ) : (mk σ a m)⁻¹ = mk σ a⁻¹ m :=
  rfl

/-- The `CommRing` underlying `RingHom.InversiveHull.instField` is definitionally equal to
`RingHom.InversiveHull.instCommRing`. -/
theorem instField_toCommRing_eq (σ : K →+* K) :
    (instField σ : Field σ.InversiveHull).toCommRing = instCommRing σ :=
  rfl

/-- If $K$ is an algebraically closed field, then the inversive hull `σ.InversiveHull` is
algebraically closed for every ring endomorphism $\sigma : K \to K$. -/
instance instIsAlgClosed [IsAlgClosed K] (σ : K →+* K) : IsAlgClosed σ.InversiveHull := by
  classical
  refine IsAlgClosed.of_exists_root σ.InversiveHull fun P _ hirr ↦ ?_
  choose a m hrep using fun i : ℕ ↦ exists_rep (P.coeff i)
  let M : ℕ := P.support.sup m
  let Q : Polynomial K := ∑ i ∈ P.support, Polynomial.monomial i ((σ^[M - m i]) (a i))
  have hmap : Q.map (σ.toInversiveHullAt M) = P := by
    rw [Polynomial.map_sum]
    conv_rhs => rw [← Polynomial.sum_monomial_eq P, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Polynomial.map_monomial, toInversiveHullAt_apply]
    have hle : m i ≤ M := Finset.le_sup (f := m) hi
    have hmk : mk σ ((σ^[M - m i]) (a i)) M = P.coeff i := by
      conv_lhs => arg 3; rw [(Nat.add_sub_of_le hle).symm]
      rw [mk_iterate_add]
      exact hrep i
    exact congrArg (Polynomial.monomial i) hmk
  have hQdeg : Q.degree ≠ 0 := by
    rw [← Polynomial.degree_map_eq_of_injective (σ.toInversiveHullAt M).injective Q, hmap]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q hQdeg
  refine ⟨σ.toInversiveHullAt M r, ?_⟩
  rw [← hmap, Polynomial.eval_map, Polynomial.eval₂_at_apply, hr, map_zero]

end InversiveHull

/-- Over a field $K$, the canonical morphism $K \to \sigma.\mathrm{InversiveHull}$ is injective for
every ring endomorphism $\sigma : K \to K$. -/
theorem injective_toInversiveHull (σ : K →+* K) : Function.Injective σ.toInversiveHull :=
  (σ.injective_toInversiveHull_iff).mpr σ.injective

end InversiveHullField

end RingHom
