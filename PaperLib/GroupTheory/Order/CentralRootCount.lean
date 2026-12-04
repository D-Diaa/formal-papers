module

public import PaperLib.GroupTheory.Order.FrobeniusCount

import Mathlib.Data.ZMod.Units
import TauCeti.GroupTheory.OrderOfElement.PPart

/-!
# Power Images, Central Root Fibers, and Generalized Frobenius Divisibility

This module extends `PaperLib.GroupTheory.Order.FrobeniusCount` from roots of the identity
(`x ^ n = 1`) to arbitrary target elements `x ^ r = a` in monoids and finite groups:

1. **Power images and shifted power fibers (`Monoid`, `MulEquiv`, `CommGroup`)**:
   - `Monoid.powImage n M = {a : M | ∃ x : M, x ^ n = a}` ($M^n$) and
     `Monoid.powFiber n a = {x : M | x ^ n = a}` (matching `Monoid.powSolSet n M` at $a = 1$),
     direct-product and indexed-product identities, `MulEquiv` transport equivalences, and for
     commutative groups, identification with the range of `powMonoidHom n`.
2. **Prime-exponent order dichotomy (`Group`)**:
   - When `r` is prime and `x ^ r = a`, `orderOf x = orderOf a` or `orderOf x = r * orderOf a`.
3. **Generalized Frobenius solution-count theorem (`Group`)**:
   - For any finite group `G`, any `r : ℕ`, and any `a : G`,
     `Nat.gcd r (Nat.card (Subgroup.centralizer {a})) ∣ Nat.card (Monoid.powFiber r a)`.
   - Established via centralizer reduction, `(p', p)`-splitting into `ConjAct` orbits on the
     `p'`-part, and prime-power central quotient induction on the `p`-part.
4. **Concrete witnesses**:
   - Realization and centralizer-sharpness on `Equiv.Perm (Fin 3)` and `Multiplicative (ZMod 6)`.

## Main declarations

- `Monoid.powImage`, `Monoid.powImage_def`, `Monoid.mem_powImage_iff`, `Monoid.powImage_zero`,
  `Monoid.powImage_one`, `Monoid.one_mem_powImage`, `Monoid.powImage_prod`,
  `Monoid.natCard_powImage_prod`, `Monoid.powImage_pi`, `Monoid.natCard_powImage_pi`,
  `CommGroup.powImage_eq_range_powMonoidHom`, `MulEquiv.image_powImage`,
  `MulEquiv.powImageEquiv`, `MulEquiv.natCard_powImage_eq`.
- `Monoid.powFiber`, `Monoid.powFiber_def`, `Monoid.mem_powFiber_iff`,
  `Monoid.powFiber_one_eq_powSolSet`, `Monoid.powFiber_zero_of_eq_one`,
  `Monoid.powFiber_zero_of_ne_one`, `Monoid.powFiber_one`, `Monoid.powFiber_prod`,
  `Monoid.natCard_powFiber_prod`, `MulEquiv.image_powFiber`, `MulEquiv.powFiberEquiv`,
  `MulEquiv.natCard_powFiber_eq`.
- `Group.orderOf_eq_or_eq_prime_mul_of_pow_eq`, `Group.powFiber_subset_centralizer`,
  `Group.natCard_powFiber_eq_centralizer`, `Group.prime_pow_dvd_natCard_powFiber_of_mem_center`,
  `Group.gcd_natCard_dvd_natCard_powFiber_of_mem_center`,
  `Group.gcd_natCard_centralizer_dvd_natCard_powFiber`.
- `Group.natCard_powFiber_perm_fin_three_witness`,
  `Group.natCard_powFiber_multiplicative_zmod_six_witness`.
-/

public section

/-! ### 1. Power Images and Shifted Power Fibers in Monoids -/

namespace Monoid

/-- The $n$-th power image $M^n = \{a \in M \mid \exists x \in M,\; x^n = a\}$ of a monoid $M$. -/
@[expose] def powImage (n : ℕ) (M : Type*) [Monoid M] : Set M := {a : M | ∃ x : M, x ^ n = a}

/-- Definitional expansion of `Monoid.powImage`. -/
theorem powImage_def (n : ℕ) (M : Type*) [Monoid M] :
    powImage n M = {a : M | ∃ x : M, x ^ n = a} := rfl

/-- An element $a \in M$ lies in `Monoid.powImage n M` if and only if $a = x^n$ for some
$x \in M$. -/
@[simp, grind =]
theorem mem_powImage_iff {M : Type*} [Monoid M] {n : ℕ} {a : M} :
    a ∈ powImage n M ↔ ∃ x : M, x ^ n = a := Iff.rfl

/-- The $0$-th power image of any monoid $M$ is $\{1\}$. -/
@[simp]
theorem powImage_zero (M : Type*) [Monoid M] : powImage 0 M = {1} := by
  ext a; simp [eq_comm]

/-- The $1$-st power image of any monoid $M$ is `Set.univ`. -/
@[simp]
theorem powImage_one (M : Type*) [Monoid M] : powImage 1 M = Set.univ := by
  ext a; simp

/-- The identity $1$ always belongs to `Monoid.powImage n M`. -/
theorem one_mem_powImage (n : ℕ) (M : Type*) [Monoid M] : (1 : M) ∈ powImage n M :=
  ⟨1, one_pow n⟩

/-- On a direct product of monoids, $(M_1 \times M_2)^n = M_1^n \times M_2^n$. -/
theorem powImage_prod (n : ℕ) (M₁ M₂ : Type*) [Monoid M₁] [Monoid M₂] :
    powImage n (M₁ × M₂) = powImage n M₁ ×ˢ powImage n M₂ := by
  ext ⟨a₁, a₂⟩
  simp only [mem_powImage_iff, Set.mem_prod, Prod.ext_iff]
  exact ⟨fun ⟨⟨x₁, x₂⟩, h₁, h₂⟩ ↦ ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩,
    fun ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩ ↦ ⟨(x₁, x₂), h₁, h₂⟩⟩

/-- Multiplicativity of `Nat.card` for power images across direct products:
$|(M_1 \times M_2)^n| = |M_1^n| \cdot |M_2^n|$. -/
theorem natCard_powImage_prod (n : ℕ) (M₁ M₂ : Type*) [Monoid M₁] [Monoid M₂] :
    Nat.card (powImage n (M₁ × M₂)) = Nat.card (powImage n M₁) * Nat.card (powImage n M₂) := by
  rw [powImage_prod, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.Set.prod (powImage n M₁) (powImage n M₂))

/-- On an indexed product of monoids,
$(\prod_i M_i)^n = \mathrm{Set.pi}\;\mathrm{univ}\;(M_i^n)$. -/
theorem powImage_pi {ι : Type*} (n : ℕ) (M : ι → Type*) [∀ i, Monoid (M i)] :
    powImage n (∀ i, M i) = Set.univ.pi (fun i ↦ powImage n (M i)) := by
  ext f
  simp only [mem_powImage_iff, Set.mem_pi, Set.mem_univ, forall_true_left, funext_iff,
    Pi.pow_apply]
  exact ⟨fun ⟨x, hx⟩ i ↦ ⟨x i, hx i⟩, fun h ↦
    ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩⟩

/-- Multiplicativity of `Nat.card` for power images across finite indexed products:
$|(\prod_i M_i)^n| = \prod_i |M_i^n|$. -/
theorem natCard_powImage_pi {ι : Type*} [Fintype ι] (n : ℕ) (M : ι → Type*) [∀ i, Monoid (M i)] :
    Nat.card (powImage n (∀ i, M i)) = ∏ i : ι, Nat.card (powImage n (M i)) := by
  rw [powImage_pi, ← Nat.card_pi]
  exact Nat.card_congr (Equiv.Set.univPi (fun i ↦ powImage n (M i)))

/-- The shifted $n$-th power fiber $\{x \in M \mid x^n = a\}$ at $a \in M$. -/
@[expose] def powFiber (n : ℕ) {M : Type*} [Monoid M] (a : M) : Set M := {x : M | x ^ n = a}

/-- Definitional expansion of `Monoid.powFiber`. -/
theorem powFiber_def (n : ℕ) {M : Type*} [Monoid M] (a : M) :
    powFiber n a = {x : M | x ^ n = a} := rfl

/-- An element $x \in M$ lies in `Monoid.powFiber n a` if and only if $x^n = a$. -/
@[simp, grind =]
theorem mem_powFiber_iff {M : Type*} [Monoid M] {n : ℕ} {a x : M} :
    x ∈ powFiber n a ↔ x ^ n = a := Iff.rfl

/-- At $a = 1$, `Monoid.powFiber n 1` coincides with `Monoid.powSolSet n M`. -/
@[simp]
theorem powFiber_one_eq_powSolSet (n : ℕ) (M : Type*) [Monoid M] :
    powFiber n (1 : M) = powSolSet n M := rfl

/-- At $n = 0$ and $a = 1$, the fiber `Monoid.powFiber 0 (1 : M)` is `Set.univ`. -/
theorem powFiber_zero_of_eq_one (M : Type*) [Monoid M] : powFiber 0 (1 : M) = Set.univ := by
  ext; simp

/-- At $n = 0$ and $a \ne 1$, the fiber `Monoid.powFiber 0 a` is empty. -/
theorem powFiber_zero_of_ne_one {M : Type*} [Monoid M] {a : M} (ha : a ≠ 1) :
    powFiber 0 a = ∅ := by
  ext; simp [ha.symm]

/-- At $n = 1$, `Monoid.powFiber 1 a` is the singleton $\{a\}$. -/
@[simp]
theorem powFiber_one {M : Type*} [Monoid M] (a : M) : powFiber 1 a = {a} := by
  ext; simp

/-- On a direct product of monoids, the fiber of $(a_1, a_2)$ is the Cartesian product of the
fibers of $a_1$ and $a_2$. -/
theorem powFiber_prod (n : ℕ) {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (a₁ : M₁) (a₂ : M₂) :
    powFiber n (a₁, a₂) = powFiber n a₁ ×ˢ powFiber n a₂ := by
  ext ⟨x₁, x₂⟩; simp [Prod.ext_iff]

/-- Multiplicativity of `Nat.card` for power fibers across direct products. -/
theorem natCard_powFiber_prod (n : ℕ) {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (a₁ : M₁) (a₂ : M₂) :
    Nat.card (powFiber n (a₁, a₂)) = Nat.card (powFiber n a₁) * Nat.card (powFiber n a₂) := by
  rw [powFiber_prod, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.Set.prod (powFiber n a₁) (powFiber n a₂))

end Monoid

namespace CommGroup

/-- In a commutative group $A$, `Monoid.powImage n A` equals the carrier of the subgroup
`(powMonoidHom n).range`. -/
theorem powImage_eq_range_powMonoidHom (n : ℕ) (A : Type*) [CommGroup A] :
    Monoid.powImage n A = ((powMonoidHom (α := A) n).range : Set A) := by
  ext a; simp

end CommGroup

/-! ### 2. Multiplicative Isomorphism Transport -/

namespace MulEquiv

/-- Any multiplicative equivalence $e : M_1 \simeq_* M_2$ maps $M_1^n$ onto $M_2^n$. -/
theorem image_powImage {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (n : ℕ) :
    e '' Monoid.powImage n M₁ = Monoid.powImage n M₂ := by
  ext a
  simp only [Set.mem_image, Monoid.mem_powImage_iff]
  refine ⟨fun ⟨_, ⟨x, rfl⟩, h⟩ ↦ ⟨e x, by rw [← map_pow, h]⟩,
    fun ⟨y, hy⟩ ↦ ⟨e.symm a, ⟨e.symm y, by rw [← map_pow, hy]⟩, e.apply_symm_apply a⟩⟩

/-- Explicit equivalence between $n$-th power images induced by $e : M_1 \simeq_* M_2$. -/
@[expose] def powImageEquiv {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (n : ℕ) :
    Monoid.powImage n M₁ ≃ Monoid.powImage n M₂ where
  toFun a := ⟨e a.1, let ⟨x, hx⟩ := a.2; ⟨e x, by rw [← map_pow, hx]⟩⟩
  invFun b := ⟨e.symm b.1, let ⟨y, hy⟩ := b.2; ⟨e.symm y, by rw [← map_pow, hy]⟩⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)

/-- Forward evaluation of `MulEquiv.powImageEquiv` applies $e$. -/
@[simp, grind =]
theorem powImageEquiv_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (a : Monoid.powImage n M₁) :
    (e.powImageEquiv n a : M₂) = e a.1 := rfl

/-- Inverse evaluation of `MulEquiv.powImageEquiv` applies $e^{-1}$. -/
@[simp, grind =]
theorem powImageEquiv_symm_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (b : Monoid.powImage n M₂) :
    ((e.powImageEquiv n).symm b : M₁) = e.symm b.1 := rfl

/-- The identity monoid isomorphism induces `Equiv.refl` on `Monoid.powImage`. -/
@[simp]
theorem powImageEquiv_refl (M : Type*) [Monoid M] (n : ℕ) :
    (MulEquiv.refl M).powImageEquiv n = Equiv.refl _ := rfl

/-- `MulEquiv.powImageEquiv` respects composition of monoid isomorphisms. -/
@[simp]
theorem powImageEquiv_trans {M₁ M₂ M₃ : Type*} [Monoid M₁] [Monoid M₂] [Monoid M₃]
    (e₁₂ : M₁ ≃* M₂) (e₂₃ : M₂ ≃* M₃) (n : ℕ) :
    (e₁₂.trans e₂₃).powImageEquiv n = (e₁₂.powImageEquiv n).trans (e₂₃.powImageEquiv n) := rfl

/-- Multiplicative isomorphisms preserve the cardinality of $n$-th power images. -/
theorem natCard_powImage_eq {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (n : ℕ) :
    Nat.card (Monoid.powImage n M₁) = Nat.card (Monoid.powImage n M₂) :=
  Nat.card_congr (e.powImageEquiv n)

/-- Any multiplicative equivalence $e : M_1 \simeq_* M_2$ maps `powFiber n a` onto
`powFiber n (e a)`. -/
theorem image_powFiber {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (a : M₁) :
    e '' Monoid.powFiber n a = Monoid.powFiber n (e a) := by
  ext y
  simp only [Set.mem_image, Monoid.mem_powFiber_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, ← map_pow, hx],
    fun hy ↦ ⟨e.symm y, e.injective (by rw [map_pow, e.apply_symm_apply, hy]),
      e.apply_symm_apply y⟩⟩

/-- Explicit equivalence between shifted power fibers induced by $e : M_1 \simeq_* M_2$. -/
@[expose]
def powFiberEquiv {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (n : ℕ) (a : M₁) :
    Monoid.powFiber n a ≃ Monoid.powFiber n (e a) where
  toFun x := ⟨e x.1, by rw [Monoid.mem_powFiber_iff, ← map_pow, x.2]⟩
  invFun y := ⟨e.symm y.1, e.injective (by rw [map_pow, e.apply_symm_apply, y.2])⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- Forward evaluation of `MulEquiv.powFiberEquiv` applies $e$. -/
@[simp, grind =]
theorem powFiberEquiv_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (a : M₁) (x : Monoid.powFiber n a) :
    (e.powFiberEquiv n a x : M₂) = e x.1 := rfl

/-- Inverse evaluation of `MulEquiv.powFiberEquiv` applies $e^{-1}$. -/
@[simp, grind =]
theorem powFiberEquiv_symm_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (a : M₁) (y : Monoid.powFiber n (e a)) :
    ((e.powFiberEquiv n a).symm y : M₁) = e.symm y.1 := rfl

/-- The identity monoid isomorphism induces `Equiv.refl` on `Monoid.powFiber`. -/
@[simp]
theorem powFiberEquiv_refl (M : Type*) [Monoid M] (n : ℕ) (a : M) :
    (MulEquiv.refl M).powFiberEquiv n a = Equiv.refl _ := rfl

/-- `MulEquiv.powFiberEquiv` respects composition of monoid isomorphisms. -/
@[simp]
theorem powFiberEquiv_trans {M₁ M₂ M₃ : Type*} [Monoid M₁] [Monoid M₂] [Monoid M₃]
    (e₁₂ : M₁ ≃* M₂) (e₂₃ : M₂ ≃* M₃) (n : ℕ) (a : M₁) :
    (e₁₂.trans e₂₃).powFiberEquiv n a =
      (e₁₂.powFiberEquiv n a).trans (e₂₃.powFiberEquiv n (e₁₂ a)) := rfl

/-- Multiplicative isomorphisms preserve the cardinality of shifted power fibers. -/
theorem natCard_powFiber_eq {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (a : M₁) :
    Nat.card (Monoid.powFiber n a) = Nat.card (Monoid.powFiber n (e a)) :=
  Nat.card_congr (e.powFiberEquiv n a)

end MulEquiv

/-! ### 3. Prime-Exponent Order Dichotomy and Centralizer Reduction -/

namespace Group

section OrderDichotomy

/-- If $r$ is prime and $x^r = a$ in a group $G$, then $\mathrm{ord}(x) = \mathrm{ord}(a)$ or
$\mathrm{ord}(x) = r \cdot \mathrm{ord}(a)$. -/
theorem orderOf_eq_or_eq_prime_mul_of_pow_eq {G : Type*} [Group G] {r : ℕ} (hr : r.Prime)
    {x a : G} (hx : x ^ r = a) :
    orderOf x = orderOf a ∨ orderOf x = r * orderOf a := by
  have ha : orderOf a = orderOf x / (orderOf x).gcd r := by
    rw [← hx, orderOf_pow' x hr.ne_zero]
  rcases hr.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right (orderOf x) r) with h1 | hr_gcd
  · left; rw [ha, h1, Nat.div_one]
  · right
    have hdvd : r ∣ orderOf x := hr_gcd ▸ Nat.gcd_dvd_left (orderOf x) r
    rw [ha, hr_gcd, Nat.mul_div_cancel' hdvd]

/-- Every solution $x \in G$ to $x^r = a$ commutes with $a$, hence lies in $C_G(a)$. -/
theorem powFiber_subset_centralizer {G : Type*} [Group G] (r : ℕ) (a : G) :
    Monoid.powFiber r a ⊆ (Subgroup.centralizer ({a} : Set G) : Set G) := by
  intro x hx
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
  rw [Monoid.mem_powFiber_iff] at hx
  rw [← hx]
  exact (Commute.self_pow x r).eq

/-- Identifying the $r$-th root fiber of $a$ in $G$ with its fiber inside $C_G(a)$. -/
theorem natCard_powFiber_eq_centralizer {G : Type*} [Group G] (r : ℕ) (a : G) :
    Nat.card (Monoid.powFiber r a) =
      Nat.card (Monoid.powFiber r
        (⟨a, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ :
          Subgroup.centralizer ({a} : Set G))) := by
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨⟨x, powFiber_subset_centralizer r a hx⟩,
          Subtype.ext (by simpa [Subgroup.coe_pow] using hx)⟩
      invFun := fun ⟨x, hx⟩ ↦
        ⟨x.1, by simpa [Subgroup.coe_pow, Subtype.ext_iff] using hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end OrderDichotomy

/-! ### 4. Generalized Frobenius Theorem for Central Targets -/

section GeneralizedFrobenius

universe u

private lemma exists_mul_modEq_one_of_coprime {a n : ℕ} (hn : 0 < n) (hcop : a.Coprime n) :
    ∃ b : ℕ, a * b ≡ 1 [MOD n] := by
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn.ne') with rfl | hn1
  · exact ⟨1, Nat.modEq_one⟩
  · have : NeZero n := ⟨hn.ne'⟩
    let u : (ZMod n)ˣ := ZMod.unitOfCoprime a hcop
    refine ⟨(u⁻¹ : (ZMod n)ˣ).val.val, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hmul : u * u⁻¹ = 1 := mul_inv_cancel u
    have hcoe := congrArg (fun x : (ZMod n)ˣ ↦ (x : ZMod n)) hmul
    simp [u, ZMod.coe_unitOfCoprime] at hcoe ⊢

private lemma pow_eq_self_of_modEq_one {G : Type*} [Group G] {y : G} {m N : ℕ}
    (hpow : y ^ N = 1) (hm : m ≡ 1 [MOD N]) : y ^ m = y := by
  have hdvd : orderOf y ∣ N := orderOf_dvd_of_pow_eq_one hpow
  have hmod : m % orderOf y = 1 % orderOf y := hm.of_dvd hdvd
  rw [← pow_mod_orderOf y m, hmod, pow_mod_orderOf, pow_one]

private lemma natCard_powFiber_pow_coprime {K : Type u} [Group K] {p e f j : ℕ}
    (hp : p.Prime) {b : K} (hord : orderOf b = p ^ f) (hcop : j.Coprime p) :
    Nat.card (Monoid.powFiber (p ^ e) (b ^ j)) = Nat.card (Monoid.powFiber (p ^ e) b) := by
  have hM : 0 < p ^ (e + f) := pow_pos hp.pos _
  have hcopM : j.Coprime (p ^ (e + f)) := hcop.pow_right _
  obtain ⟨k, hjk⟩ := exists_mul_modEq_one_of_coprime hM hcopM
  have hkj : k * j ≡ 1 [MOD p ^ (e + f)] := by simpa [mul_comm] using hjk
  have hpow_b : b ^ (p ^ (e + f)) = 1 := by
    rw [pow_add, pow_mul', ← hord, pow_orderOf_eq_one, one_pow]
  have hpow_mem : ∀ {y c : K}, c ^ (p ^ f) = 1 → y ∈ Monoid.powFiber (p ^ e) c →
      y ^ (p ^ (e + f)) = 1 := fun hc hy ↦ by
    rw [pow_add, pow_mul, Monoid.mem_powFiber_iff.mp hy, hc]
  have hbj_pow : (b ^ j) ^ (p ^ f) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
  have hb_pow : b ^ (p ^ f) = 1 := by rw [← hord, pow_orderOf_eq_one]
  refine (Nat.card_congr
    { toFun := fun ⟨y, hy⟩ ↦ ⟨y ^ k, by
        rw [Monoid.mem_powFiber_iff, ← pow_mul, mul_comm k (p ^ e), pow_mul,
          Monoid.mem_powFiber_iff.mp hy, ← pow_mul]
        exact pow_eq_self_of_modEq_one hpow_b hjk⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x ^ j, by
        rw [Monoid.mem_powFiber_iff, ← pow_mul, mul_comm j (p ^ e), pow_mul,
          Monoid.mem_powFiber_iff.mp hx]⟩
      left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        change (y ^ k) ^ j = y
        rw [← pow_mul]; exact pow_eq_self_of_modEq_one (hpow_mem hbj_pow hy) hkj
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        change (x ^ j) ^ k = x
        rw [← pow_mul]; exact pow_eq_self_of_modEq_one (hpow_mem hb_pow hx) hjk })

private lemma natCard_powFiber_quotient_preimage {K : Type u} [Group K]
    (C : Subgroup K) [C.Normal] (m : ℕ) (b : K) :
    Nat.card {w : K | (QuotientGroup.mk' C w) ^ m = QuotientGroup.mk' C b} =
      Nat.card (Monoid.powFiber m (QuotientGroup.mk' C b)) * Nat.card C := by
  let q := QuotientGroup.mk' C
  let s : K ⧸ C → K := Quotient.out
  have hs : ∀ y : K ⧸ C, q (s y) = y := fun y ↦ by
    change QuotientGroup.mk' C (Quotient.out y) = y
    exact Quotient.out_eq' y
  have h1 : Nat.card {w : K | (q w) ^ m = q b} =
      Nat.card (Monoid.powFiber m (q b) × C) :=
    Nat.card_congr
      { toFun := fun ⟨w, hw⟩ ↦ ⟨⟨q w, hw⟩, ⟨(s (q w))⁻¹ * w, by
          rw [← QuotientGroup.eq_one_iff]
          change q ((s (q w))⁻¹ * w) = 1
          rw [map_mul, map_inv, hs, inv_mul_cancel]⟩⟩
        invFun := fun ⟨⟨y, hy⟩, z⟩ ↦ ⟨s y * z.1, by
          have hz1 : q z.1 = 1 := by
            change QuotientGroup.mk' C z.1 = 1
            exact (QuotientGroup.eq_one_iff z.1).mpr z.2
          change (q (s y * z.1)) ^ m = q b
          rw [map_mul, hs, hz1, mul_one]
          exact hy⟩
        left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (mul_inv_cancel_left (s (q w)) w)
        right_inv := fun ⟨⟨y, _⟩, z⟩ ↦ by
          have hz1 : q z.1 = 1 := by
            change QuotientGroup.mk' C z.1 = 1
            exact (QuotientGroup.eq_one_iff z.1).mpr z.2
          have hq : q (s y * z.1) = y := by rw [map_mul, hs, hz1, mul_one]
          refine Prod.ext (Subtype.ext hq) (Subtype.ext ?_)
          simp [hq] }
  rw [h1, Nat.card_prod]

private lemma natCard_powFiber_quotient_sigma {K : Type u} [Group K]
    (C : Subgroup K) [C.Normal] (m : ℕ) (b : K) :
    Nat.card {w : K | (QuotientGroup.mk' C w) ^ m = QuotientGroup.mk' C b} =
      Nat.card (Σ z : C, Monoid.powFiber m (b * (z : K))) := by
  let q := QuotientGroup.mk' C
  refine Nat.card_congr
    { toFun := fun ⟨w, hw⟩ ↦ ⟨⟨b⁻¹ * w ^ m, by
        rw [← QuotientGroup.eq_one_iff]
        change q (b⁻¹ * w ^ m) = 1
        rw [map_mul, map_inv, map_pow]
        have hw' : q w ^ m = q b := hw
        rw [hw', inv_mul_cancel]⟩,
        ⟨w, by rw [Monoid.mem_powFiber_iff, mul_inv_cancel_left]⟩⟩
      invFun := fun ⟨z, ⟨w, hw⟩⟩ ↦ ⟨w, by
        have hw' : w ^ m = b * z.1 := hw
        change q w ^ m = q b
        have hz1 : q z.1 = 1 := by
          change QuotientGroup.mk' C z.1 = 1
          exact (QuotientGroup.eq_one_iff z.1).mpr z.2
        rw [← map_pow, hw', map_mul, hz1, mul_one]⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ ↦ by
        have hw' : w ^ m = b * z := hw
        have hz' : b⁻¹ * w ^ m = z := by rw [hw', inv_mul_cancel_left]
        subst hz'; rfl }

private lemma natCard_sigma_fintype {α : Type*} [Fintype α] (β : α → Type*)
    [∀ a, Finite (β a)] :
    Nat.card (Σ a : α, β a) = ∑ a : α, Nat.card (β a) := by
  classical
  let _ := fun a ↦ Fintype.ofFinite (β a)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card]

private lemma orderOf_pow_prime_of_pow_eq {K : Type u} [Group K] {p e f : ℕ} (hp : p.Prime)
    (hf : 1 ≤ f) {b w : K} (hb : orderOf b = p ^ f) (hw : w ^ (p ^ e) = b) :
    orderOf w = p ^ (e + f) := by
  have hw_dvd : orderOf w ∣ p ^ (e + f) := orderOf_dvd_of_pow_eq_one <| by
    rw [pow_add, pow_mul, hw, ← hb, pow_orderOf_eq_one]
  obtain ⟨m, _, hm_eq⟩ := (Nat.dvd_prime_pow hp).mp hw_dvd
  have hord_b : orderOf b = orderOf w / (orderOf w).gcd (p ^ e) := by
    rw [← hw, orderOf_pow' w (pow_ne_zero e hp.ne_zero)]
  rcases le_or_gt e m with hem | hme
  · have hgcd : (p ^ m).gcd (p ^ e) = p ^ e := Nat.gcd_eq_right (pow_dvd_pow p hem)
    rw [hm_eq, hgcd, Nat.pow_div hem hp.pos, hb] at hord_b
    have hsub := Nat.pow_right_injective hp.one_lt hord_b
    rw [hm_eq, show m = e + f by omega]
  · have hgcd : (p ^ m).gcd (p ^ e) = p ^ m := Nat.gcd_eq_left (pow_dvd_pow p hme.le)
    rw [hm_eq, hgcd, Nat.div_self (pow_pos hp.pos _), hb] at hord_b
    have hpf : 1 < p ^ f := one_lt_pow₀ hp.one_lt (by omega)
    exact absurd hord_b.symm hpf.ne

private noncomputable def finEquivZPowersOfOrderOf {K : Type u} [Group K] [Finite K]
    {c : K} {p : ℕ} (hc : orderOf c = p) : Fin p ≃ Subgroup.zpowers c := by
  classical
  let _ := Fintype.ofFinite (Subgroup.zpowers c)
  have hlt_inj : ∀ {i j : Fin p}, (i : ℕ) < (j : ℕ) → c ^ (i : ℕ) ≠ c ^ (j : ℕ) := by
    intro i j hij heq
    have hsub : c ^ ((j : ℕ) - (i : ℕ)) = 1 := by
      have hmul : c ^ (i : ℕ) * c ^ ((j : ℕ) - (i : ℕ)) = c ^ (i : ℕ) * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hij.le, heq, mul_one]
      exact mul_left_cancel hmul
    have hdvd : p ∣ (j : ℕ) - (i : ℕ) :=
      Nat.dvd_trans (dvd_of_eq hc.symm) (orderOf_dvd_of_pow_eq_one hsub)
    have hlt : (j : ℕ) - (i : ℕ) < p := lt_of_le_of_lt (Nat.sub_le _ _) j.2
    have hzero : (j : ℕ) - (i : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  let f : Fin p → Subgroup.zpowers c := fun i ↦ ⟨c ^ (i : ℕ), pow_mem (Subgroup.mem_zpowers c) _⟩
  have hinj : Function.Injective f := fun i j hij ↦ by
    have heq : c ^ (i : ℕ) = c ^ (j : ℕ) := congrArg Subtype.val hij
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq' | hgt
    · exact False.elim (hlt_inj hlt heq)
    · exact Fin.ext heq'
    · exact False.elim (hlt_inj hgt heq.symm)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_zpowers, hc]⟩)

private lemma natCard_powFiber_quotient_sigma_fin {K : Type u} [Group K] [Finite K]
    {c : K} [(Subgroup.zpowers c).Normal] {p m : ℕ} (hc : orderOf c = p) (b : K) :
    Nat.card {w : K | (QuotientGroup.mk' (Subgroup.zpowers c) w) ^ m =
        QuotientGroup.mk' (Subgroup.zpowers c) b} =
      ∑ i : Fin p, Nat.card (Monoid.powFiber m (b * c ^ (i : ℕ))) := by
  rw [natCard_powFiber_quotient_sigma (Subgroup.zpowers c) m b]
  let e := finEquivZPowersOfOrderOf hc
  let P : Subgroup.zpowers c → Type u := fun z ↦ Monoid.powFiber m (b * (z : K))
  rw [← Nat.card_congr (Equiv.sigmaCongrLeft (β := P) e)]
  exact natCard_sigma_fintype (fun i : Fin p ↦ Monoid.powFiber m (b * c ^ (i : ℕ)))

private lemma coprime_prime_sub_one {p : ℕ} (hp : p.Prime) : Nat.Coprime p (p - 1) := by
  refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
  have hsub : p - (p - 1) = 1 := by have := hp.one_lt; omega
  have hdiv := Nat.dvd_sub (Nat.gcd_dvd_left p (p - 1)) (Nat.gcd_dvd_right p (p - 1))
  rwa [hsub] at hdiv

private lemma prime_pow_dvd_natCard_powFiber_of_mem_center_aux {p e : ℕ} (hp : p.Prime) :
    ∀ (f : ℕ) {K : Type u} [Group K] [Finite K] {b : K},
      b ∈ Subgroup.center K → orderOf b = p ^ f →
      Nat.gcd (p ^ e) (Nat.card K) ∣ Nat.card (Monoid.powFiber (p ^ e) b) := by
  intro f
  induction f with
  | zero =>
    intro K _ _ b _ hord
    have hb1 : b = 1 := orderOf_eq_one_iff.mp (hord.trans (pow_zero p))
    subst hb1
    rw [Monoid.powFiber_one_eq_powSolSet]
    exact Group.gcd_natCard_dvd_natCard_powSolSet (p ^ e)
  | succ f' ih =>
    intro K _ _ b hbZ hord
    rcases Nat.eq_zero_or_pos e with rfl | he_pos
    · simp
    rcases Set.eq_empty_or_nonempty (Monoid.powFiber (p ^ e) b) with hemp | ⟨w₀, hw₀⟩
    · simp [hemp]
    have hpow_dvd_K : p ^ (e + (f' + 1)) ∣ Nat.card K := by
      have hw_ord : orderOf w₀ = p ^ (e + (f' + 1)) :=
        orderOf_pow_prime_of_pow_eq hp (Nat.succ_le_succ (Nat.zero_le f')) hord hw₀
      exact hw_ord ▸ orderOf_dvd_natCard w₀
    have hpe_dvd_K : p ^ e ∣ Nat.card K :=
      (pow_dvd_pow p (Nat.le_add_right e _)).trans hpow_dvd_K
    rw [Nat.gcd_eq_left hpe_dvd_K]
    rcases f' with _ | f''
    · have hord1 : orderOf b = p := by simpa using hord
      have hord1p : orderOf b = p ^ 1 := by simpa using hord1
      let C : Subgroup K := Subgroup.zpowers b
      have hC_le : C ≤ Subgroup.center K := Subgroup.zpowers_le.mpr hbZ
      have hC_norm : C.Normal := Subgroup.normal_of_le_center hC_le
      have hC_card : Nat.card C = p := by rw [Nat.card_zpowers, hord1]
      have hK_mul : Nat.card K = Nat.card (K ⧸ C) * p := by
        rw [← hC_card]; exact Subgroup.card_eq_card_quotient_mul_card_subgroup C
      have hpe_dvd_Q : p ^ e ∣ Nat.card (K ⧸ C) := by
        have hpe1 : p ^ e * p ∣ Nat.card (K ⧸ C) * p := by
          rw [← hK_mul, ← pow_succ]; exact (pow_dvd_pow p (Nat.le_refl (e + 1))).trans hpow_dvd_K
        exact (Nat.mul_dvd_mul_iff_right hp.pos).mp hpe1
      have hpre : p ^ e ∣ Nat.card {w : K | (QuotientGroup.mk' C w) ^ (p ^ e) =
          QuotientGroup.mk' C b} := by
        rw [natCard_powFiber_quotient_preimage C (p ^ e) b, hC_card]
        have hqb : QuotientGroup.mk' C b = 1 :=
          (QuotientGroup.eq_one_iff b).mpr (Subgroup.mem_zpowers b)
        rw [hqb, Monoid.powFiber_one_eq_powSolSet]
        have hfg := Group.gcd_natCard_dvd_natCard_powSolSet (G := K ⧸ C) (p ^ e)
        rw [Nat.gcd_eq_left hpe_dvd_Q] at hfg
        exact hfg.trans (dvd_mul_right _ p)
      have hsig : Nat.card {w : K | (QuotientGroup.mk' C w) ^ (p ^ e) =
          QuotientGroup.mk' C b} =
          Nat.card (Monoid.powSolSet (p ^ e) K) +
            (p - 1) * Nat.card (Monoid.powFiber (p ^ e) b) := by
        rw [natCard_powFiber_quotient_sigma_fin hord1 b]
        let i₀ : Fin p := ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hi₀ : b * b ^ (i₀ : ℕ) = 1 := by
          change b * b ^ (p - 1) = 1
          rw [← pow_succ', Nat.sub_add_cancel hp.pos, ← hord1, pow_orderOf_eq_one]
        have hrest : ∀ i ∈ Finset.univ.erase i₀,
            Nat.card (Monoid.powFiber (p ^ e) (b * b ^ (i : ℕ))) =
              Nat.card (Monoid.powFiber (p ^ e) b) := by
          intro i hi
          have hne : (i : ℕ) ≠ p - 1 := fun h ↦
            (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have hlt : (i : ℕ) + 1 < p := by omega
          have hcop : Nat.Coprime ((i : ℕ) + 1) p :=
            (hp.coprime_iff_not_dvd.mpr
              (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hlt)).symm
          rw [← pow_succ']
          exact natCard_powFiber_pow_coprime hp hord1p hcop
        rw [hi₀, Monoid.powFiber_one_eq_powSolSet, Finset.sum_congr rfl hrest, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, smul_eq_mul]
      rw [hsig] at hpre
      have hsol : p ^ e ∣ Nat.card (Monoid.powSolSet (p ^ e) K) := by
        simpa [Nat.gcd_eq_left hpe_dvd_K] using
          Group.gcd_natCard_dvd_natCard_powSolSet (G := K) (p ^ e)
      have hmul : p ^ e ∣ (p - 1) * Nat.card (Monoid.powFiber (p ^ e) b) :=
        (Nat.dvd_add_right hsol).mp hpre
      have hcop_pe : Nat.Coprime (p ^ e) (p - 1) := (coprime_prime_sub_one hp).pow_left e
      exact hcop_pe.dvd_of_dvd_mul_left hmul
    · let c : K := b ^ (p ^ (f'' + 1))
      have hc_ord : orderOf c = p := by
        dsimp only [c]
        rw [orderOf_pow' b (pow_ne_zero _ hp.ne_zero), hord,
          Nat.gcd_eq_right (pow_dvd_pow p (Nat.le_succ _)),
          Nat.pow_div (Nat.le_succ _) hp.pos, show (f'' + 1).succ - (f'' + 1) = 1 by omega,
          pow_one]
      let C : Subgroup K := Subgroup.zpowers c
      have hcZ : c ∈ Subgroup.center K := Subgroup.pow_mem (Subgroup.center K) hbZ _
      have hC_le : C ≤ Subgroup.center K := Subgroup.zpowers_le.mpr hcZ
      have hC_norm : C.Normal := Subgroup.normal_of_le_center hC_le
      have hC_card : Nat.card C = p := by rw [Nat.card_zpowers, hc_ord]
      have hK_mul : Nat.card K = Nat.card (K ⧸ C) * p := by
        rw [← hC_card]; exact Subgroup.card_eq_card_quotient_mul_card_subgroup C
      have hpe_dvd_Q : p ^ e ∣ Nat.card (K ⧸ C) := by
        have hpe1 : p ^ e * p ∣ Nat.card (K ⧸ C) * p := by
          rw [← hK_mul, ← pow_succ]
          exact (pow_dvd_pow p (by omega)).trans hpow_dvd_K
        exact (Nat.mul_dvd_mul_iff_right hp.pos).mp hpe1
      let q := QuotientGroup.mk' C
      have hqb_Z : q b ∈ Subgroup.center (K ⧸ C) := by
        rw [Subgroup.mem_center_iff]
        intro y
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective C y
        change q x * q b = q b * q x
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hbZ x]
      have hqb_ord : orderOf (q b) = p ^ (f'' + 1) := by
        have hdvd1 : orderOf (q b) ∣ p ^ (f'' + 1) := orderOf_dvd_of_pow_eq_one <| by
          change q b ^ (p ^ (f'' + 1)) = 1
          rw [← map_pow]
          exact (QuotientGroup.eq_one_iff _).mpr ⟨1, by simp [c]⟩
        have hpow_c : ∀ z ∈ C, z ^ p = 1 := by
          rintro z ⟨k, rfl⟩
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hc_ord,
            pow_orderOf_eq_one, one_zpow]
        have hmem_C : b ^ orderOf (q b) ∈ C := by
          rw [← QuotientGroup.eq_one_iff]
          change q (b ^ orderOf (q b)) = 1
          rw [map_pow, pow_orderOf_eq_one]
        have hdvd2 : p ^ (f'' + 1) ∣ orderOf (q b) := by
          have hp_pow : b ^ (orderOf (q b) * p) = 1 := by
            rw [pow_mul]; exact hpow_c _ hmem_C
          have hfull : p ^ (f'' + 2) ∣ orderOf (q b) * p := hord ▸ orderOf_dvd_of_pow_eq_one hp_pow
          rw [pow_succ] at hfull
          exact (Nat.mul_dvd_mul_iff_right hp.pos).mp hfull
        exact Nat.dvd_antisymm hdvd1 hdvd2
      have hih := ih (K := K ⧸ C) hqb_Z hqb_ord
      rw [Nat.gcd_eq_left hpe_dvd_Q] at hih
      have hpre : p * p ^ e ∣ Nat.card {w : K | (q w) ^ (p ^ e) = q b} := by
        change p * p ^ e ∣ Nat.card {w : K | (QuotientGroup.mk' C w) ^ (p ^ e) =
          QuotientGroup.mk' C b}
        rw [natCard_powFiber_quotient_preimage C (p ^ e) b, hC_card, mul_comm _ p]
        exact mul_dvd_mul_left p hih
      have hsig : Nat.card {w : K | (q w) ^ (p ^ e) = q b} =
          p * Nat.card (Monoid.powFiber (p ^ e) b) := by
        change Nat.card {w : K | (QuotientGroup.mk' C w) ^ (p ^ e) =
          QuotientGroup.mk' C b} = _
        rw [natCard_powFiber_quotient_sigma_fin hc_ord b]
        have hterm : ∀ i : Fin p,
            Nat.card (Monoid.powFiber (p ^ e) (b * c ^ (i : ℕ))) =
              Nat.card (Monoid.powFiber (p ^ e) b) := by
          intro i
          dsimp only [c]
          rw [← pow_mul, ← pow_succ']
          have hcop : Nat.Coprime (p ^ (f'' + 1) * (i : ℕ) + 1) p := by
            refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
            have hp_dvd : p ∣ p ^ (f'' + 1) * (i : ℕ) :=
              dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero f'')) _
            exact hp.not_dvd_one ((Nat.dvd_add_right hp_dvd).mp hdvd)
          exact natCard_powFiber_pow_coprime hp hord hcop
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin,
          smul_eq_mul]
      rw [hsig] at hpre
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hpre

/-- For any finite group `K`, prime `p`, central element `b ∈ Subgroup.center K` of `p`-power
order, and exponent `e`, `Nat.gcd (p ^ e) (Nat.card K)` divides
`Nat.card (Monoid.powFiber (p ^ e) b)`. -/
theorem prime_pow_dvd_natCard_powFiber_of_mem_center {K : Type u} [Group K] [Finite K]
    {p e f : ℕ} (hp : p.Prime) {b : K} (hbZ : b ∈ Subgroup.center K)
    (hord : orderOf b = p ^ f) :
    Nat.gcd (p ^ e) (Nat.card K) ∣ Nat.card (Monoid.powFiber (p ^ e) b) :=
  prime_pow_dvd_natCard_powFiber_of_mem_center_aux hp f hbZ hord

private noncomputable def centralizerConjMulEquiv {H : Type u} [Group H] (g : ConjAct H) (s : H) :
    Subgroup.centralizer ({s} : Set H) ≃* Subgroup.centralizer ({g • s} : Set H) where
  toFun x := ⟨g • x.1, Subgroup.mem_centralizer_singleton_iff.mpr <| (commute_iff_eq _ _).mpr <| by
    rw [← smul_mul', (Subgroup.mem_centralizer_singleton_iff.mp x.2).eq, smul_mul']⟩
  invFun y := ⟨g⁻¹ • y.1,
    Subgroup.mem_centralizer_singleton_iff.mpr <| (commute_iff_eq _ _).mpr <| by
      have hy := (Subgroup.mem_centralizer_singleton_iff.mp y.2).eq
      simpa only [smul_mul', inv_smul_smul] using congrArg (g⁻¹ • ·) hy⟩
  left_inv x := Subtype.ext (inv_smul_smul g x.1)
  right_inv y := Subtype.ext (smul_inv_smul g y.1)
  map_mul' x₁ x₂ := Subtype.ext (smul_mul' g x₁.1 x₂.1)

private lemma natCard_orbit_conjAct_elem {H : Type u} [Group H] (s : H) :
    Nat.card (MulAction.orbit (ConjAct H) s) = (Subgroup.centralizer ({s} : Set H)).index := by
  have hcomap : Subgroup.comap ConjAct.toConjAct.toMonoidHom
      (MulAction.stabilizer (ConjAct H) s) = Subgroup.centralizer ({s} : Set H) := by
    ext g
    change (ConjAct.toConjAct g) • s = s ↔ g ∈ Subgroup.centralizer ({s} : Set H)
    rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, Subgroup.mem_centralizer_singleton_iff]
    exact mul_inv_eq_iff_eq_mul
  have hidx : (Subgroup.comap ConjAct.toConjAct.toMonoidHom
      (MulAction.stabilizer (ConjAct H) s)).index =
      (MulAction.stabilizer (ConjAct H) s).index :=
    Subgroup.index_comap_of_surjective _ ConjAct.toConjAct.surjective
  exact (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct H) s)).trans
    ((Subgroup.index_eq_card (MulAction.stabilizer (ConjAct H) s)).symm.trans
      (hidx.symm.trans (congrArg Subgroup.index hcomap)))

private lemma dvd_sum_conjAct_invariant_elem {H : Type u} [Group H]
    (s : Finset H) (hs : ∀ (g : ConjAct H), ∀ x ∈ s, g • x ∈ s)
    (f : H → ℕ) (hf : ∀ (g : ConjAct H), ∀ x ∈ s, f (g • x) = f x)
    {n : ℕ} (hdvd : ∀ x ∈ s, n ∣ (Subgroup.centralizer ({x} : Set H)).index * f x) :
    n ∣ ∑ x ∈ s, f x := by
  classical
  let Ω : Finset (MulAction.orbitRel.Quotient (ConjAct H) H) :=
    s.image (Quotient.mk (MulAction.orbitRel (ConjAct H) H))
  have hmaps : ∀ x ∈ s, Quotient.mk (MulAction.orbitRel (ConjAct H) H) x ∈ Ω :=
    fun x hx ↦ Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.dvd_sum fun ω hω ↦ ?_
  obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.mp hω
  let fib := s.filter fun y ↦
    Quotient.mk (MulAction.orbitRel (ConjAct H) H) y =
      Quotient.mk (MulAction.orbitRel (ConjAct H) H) x
  have hmem_fib : ∀ y, y ∈ fib ↔ y ∈ MulAction.orbit (ConjAct H) x := fun y ↦ by
    simp only [fib, Finset.mem_filter, Quotient.eq, MulAction.orbitRel_apply]
    exact ⟨fun h ↦ h.2, fun ⟨g, hg⟩ ↦ ⟨hg ▸ hs g x hxs, ⟨g, hg⟩⟩⟩
  have hconst : ∀ y ∈ fib, f y = f x := fun y hy ↦ by
    obtain ⟨g, rfl⟩ := (hmem_fib y).mp hy
    exact hf g x hxs
  have hcard_fib : fib.card = (Subgroup.centralizer ({x} : Set H)).index := by
    rw [← natCard_orbit_conjAct_elem x, ← Fintype.card_coe fib, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight hmem_fib)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hcard_fib]
  exact hdvd x hxs

private lemma sigma_heq_powFiber {H : Type u} [Group H] {P : H → Prop} {m : ℕ}
    {b : H → H} {hb : ∀ s, b s ∈ Subgroup.centralizer ({s} : Set H)}
    {s₁ s₂ : {s : H // P s}}
    {u₁ : Monoid.powFiber m (⟨b s₁.1, hb s₁.1⟩ : Subgroup.centralizer ({s₁.1} : Set H))}
    {u₂ : Monoid.powFiber m (⟨b s₂.1, hb s₂.1⟩ : Subgroup.centralizer ({s₂.1} : Set H))}
    (hs : s₁.1 = s₂.1) (hu : (u₁.1.1 : H) = (u₂.1.1 : H)) :
    (⟨s₁, u₁⟩ : Σ s : {s : H // P s},
      Monoid.powFiber m (⟨b s.1, hb s.1⟩ : Subgroup.centralizer ({s.1} : Set H))) = ⟨s₂, u₂⟩ := by
  have hs' : s₁ = s₂ := Subtype.ext hs
  subst hs'
  exact congrArg (Sigma.mk s₁) (Subtype.ext (Subtype.ext hu))

private lemma powFiberSplitToFun_np_and_pow {H : Type u} [Group H] [Finite H]
    {p r : ℕ} (hp : p.Prime) {a a₁ : H} (ha₁_eq : a₁ = TauCeti.pFreePart p a)
    {x : H} (hx : x ^ r = a) :
    ¬ p ∣ orderOf (TauCeti.pFreePart p x) ∧ (TauCeti.pFreePart p x) ^ r = a₁ := by
  have hx0 : orderOf x ≠ 0 := (orderOf_pos x).ne'
  have hs_np : ¬ p ∣ orderOf (TauCeti.pFreePart p x) := TauCeti.not_dvd_orderOf_pFreePart hp hx0
  have hu_ord : orderOf (TauCeti.pPart p x) = p ^ (orderOf x).factorization p :=
    TauCeti.orderOf_pPart p x
  have hcomm_su : Commute (TauCeti.pFreePart p x) (TauCeti.pPart p x) :=
    TauCeti.commute_pFreePart_pPart p x
  have hmul_su_r : (TauCeti.pFreePart p x) ^ r * (TauCeti.pPart p x) ^ r = a := by
    rw [← hcomm_su.mul_pow, TauCeti.pFreePart_mul_pPart, hx]
  have hcomm_r : Commute ((TauCeti.pFreePart p x) ^ r) ((TauCeti.pPart p x) ^ r) :=
    (hcomm_su.pow_left r).pow_right r
  have hsr_np : ¬ p ∣ orderOf ((TauCeti.pFreePart p x) ^ r) :=
    fun hd ↦ hs_np (hd.trans (orderOf_pow_dvd r))
  have hur_dvd : orderOf ((TauCeti.pPart p x) ^ r) ∣ p ^ (orderOf x).factorization p :=
    (orderOf_pow_dvd r).trans hu_ord.dvd
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hur_dvd
  exact ⟨hs_np, ha₁_eq ▸ TauCeti.eq_pFreePart hp hcomm_r hmul_su_r hsr_np hj⟩

private lemma powFiberSplitToFun_snd_mem {H : Type u} [Group H] [Finite H]
    {p r e m L k : ℕ} (hp : p.Prime) (hr_eq : p ^ e * m = r)
    (hL_eq : L = (Nat.card H).factorization p) (hmk : m * k ≡ 1 [MOD p ^ L])
    {a a₂ : H} (ha₂_eq : a₂ = TauCeti.pPart p a)
    (ha₂k_cent : ∀ s : H, a₂ ^ k ∈ Subgroup.centralizer ({s} : Set H))
    {x : H} (hx : x ^ r = a) :
    (⟨TauCeti.pPart p x, Subgroup.mem_centralizer_singleton_iff.mpr
        (TauCeti.commute_pFreePart_pPart p x).symm.eq⟩ :
        Subgroup.centralizer ({TauCeti.pFreePart p x} : Set H)) ∈
      Monoid.powFiber (p ^ e)
        (⟨a₂ ^ k, ha₂k_cent (TauCeti.pFreePart p x)⟩ :
          Subgroup.centralizer ({TauCeti.pFreePart p x} : Set H)) := by
  have hx0 : orderOf x ≠ 0 := (orderOf_pos x).ne'
  have hs_np : ¬ p ∣ orderOf (TauCeti.pFreePart p x) := TauCeti.not_dvd_orderOf_pFreePart hp hx0
  have hu_ord : orderOf (TauCeti.pPart p x) = p ^ (orderOf x).factorization p :=
    TauCeti.orderOf_pPart p x
  have hcomm_su : Commute (TauCeti.pFreePart p x) (TauCeti.pPart p x) :=
    TauCeti.commute_pFreePart_pPart p x
  have hmul_su_r : (TauCeti.pFreePart p x) ^ r * (TauCeti.pPart p x) ^ r = a := by
    rw [← hcomm_su.mul_pow, TauCeti.pFreePart_mul_pPart, hx]
  have hcomm_r : Commute ((TauCeti.pFreePart p x) ^ r) ((TauCeti.pPart p x) ^ r) :=
    (hcomm_su.pow_left r).pow_right r
  have hsr_np : ¬ p ∣ orderOf ((TauCeti.pFreePart p x) ^ r) :=
    fun hd ↦ hs_np (hd.trans (orderOf_pow_dvd r))
  have hur_dvd : orderOf ((TauCeti.pPart p x) ^ r) ∣ p ^ (orderOf x).factorization p :=
    (orderOf_pow_dvd r).trans hu_ord.dvd
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hur_dvd
  have hu_eq : (TauCeti.pPart p x) ^ r = a₂ :=
    ha₂_eq ▸ TauCeti.eq_pPart hp hcomm_r hmul_su_r hsr_np hj
  have hu_dvd_L : orderOf (TauCeti.pPart p x) ∣ p ^ L := by
    rw [hu_ord, hL_eq]
    exact Nat.ordProj_dvd_ordProj_of_dvd Nat.card_pos.ne' (orderOf_dvd_natCard x) p
  have hu_mk : (TauCeti.pPart p x) ^ (m * k) = TauCeti.pPart p x :=
    pow_eq_self_of_modEq_one (orderOf_dvd_iff_pow_eq_one.mp hu_dvd_L) hmk
  have hu_pe : (TauCeti.pPart p x) ^ (p ^ e) = a₂ ^ k := by
    calc (TauCeti.pPart p x) ^ (p ^ e)
        = ((TauCeti.pPart p x) ^ (m * k)) ^ (p ^ e) := by rw [hu_mk]
      _ = ((TauCeti.pPart p x) ^ (p ^ e * m)) ^ k := by
        rw [← pow_mul, ← pow_mul, show m * k * p ^ e = p ^ e * m * k by ring]
      _ = a₂ ^ k := by rw [hr_eq, hu_eq]
  exact Subtype.ext (by simpa [Subgroup.coe_pow] using hu_pe)

private lemma powFiberSplitInvFun_mem {H : Type u} [Group H]
    {p r e m k : ℕ} (hr_eq : p ^ e * m = r) {a a₁ a₂ : H}
    (ha_mul : a₁ * a₂ = a) (ha₂_mk : a₂ ^ (m * k) = a₂)
    (ha₂k_cent : ∀ s : H, a₂ ^ k ∈ Subgroup.centralizer ({s} : Set H))
    (s : {s : H // ¬ p ∣ orderOf s ∧ s ^ r = a₁})
    (u : Monoid.powFiber (p ^ e) (⟨a₂ ^ k, ha₂k_cent s.1⟩ : Subgroup.centralizer ({s.1} : Set H))) :
    (s.1 : H) * (u.1.1 : H) ∈ Monoid.powFiber r a := by
  have hu_pe : (u.1.1 : H) ^ (p ^ e) = a₂ ^ k := by
    simpa [Subgroup.coe_pow] using congrArg Subtype.val u.2
  have hcomm_su : Commute (s.1 : H) (u.1.1 : H) :=
    (Subgroup.mem_centralizer_singleton_iff.mp u.1.2).symm
  have hsr : (s.1 : H) ^ r = a₁ := s.2.2
  have hur : (u.1.1 : H) ^ r = a₂ := by
    calc (u.1.1 : H) ^ r = (u.1.1 : H) ^ (p ^ e * m) := congrArg ((u.1.1 : H) ^ ·) hr_eq.symm
      _ = ((u.1.1 : H) ^ (p ^ e)) ^ m := pow_mul _ _ _
      _ = (a₂ ^ k) ^ m := by rw [hu_pe]
      _ = a₂ ^ (m * k) := by rw [← pow_mul, mul_comm k m]
      _ = a₂ := ha₂_mk
  rw [Monoid.mem_powFiber_iff, hcomm_su.mul_pow, hsr, hur, ha_mul]

private noncomputable def powFiberSplitEquiv {H : Type u} [Group H] [Finite H]
    {p r e m L k : ℕ} (hp : p.Prime) (hr_eq : p ^ e * m = r)
    (hL_eq : L = (Nat.card H).factorization p) (hmk : m * k ≡ 1 [MOD p ^ L])
    {a a₁ a₂ : H} (ha_mul : a₁ * a₂ = a)
    (ha₁_eq : a₁ = TauCeti.pFreePart p a) (ha₂_eq : a₂ = TauCeti.pPart p a)
    (ha₂_pow_L : a₂ ^ (p ^ L) = 1) (ha₂_mk : a₂ ^ (m * k) = a₂)
    (ha₂k_cent : ∀ s : H, a₂ ^ k ∈ Subgroup.centralizer ({s} : Set H)) :
    Monoid.powFiber r a ≃
      Σ s : {s : H // ¬ p ∣ orderOf s ∧ s ^ r = a₁}, Monoid.powFiber (p ^ e)
        (⟨a₂ ^ k, ha₂k_cent s.1⟩ : Subgroup.centralizer ({s.1} : Set H)) where
  toFun x :=
    ⟨⟨TauCeti.pFreePart p x.1, powFiberSplitToFun_np_and_pow hp ha₁_eq x.2⟩,
      ⟨⟨TauCeti.pPart p x.1, Subgroup.mem_centralizer_singleton_iff.mpr
          (TauCeti.commute_pFreePart_pPart p x.1).symm.eq⟩,
        powFiberSplitToFun_snd_mem hp hr_eq hL_eq hmk ha₂_eq ha₂k_cent x.2⟩⟩
  invFun su := ⟨(su.1.1 : H) * (su.2.1.1 : H),
    powFiberSplitInvFun_mem hr_eq ha_mul ha₂_mk ha₂k_cent su.1 su.2⟩
  left_inv x := Subtype.ext (TauCeti.pFreePart_mul_pPart p x.1)
  right_inv su := by
    rcases su with ⟨s, u⟩
    have hs_np : ¬ p ∣ orderOf (s.1 : H) := s.2.1
    have hu_pe : (u.1.1 : H) ^ (p ^ e) = a₂ ^ k := by
      simpa [Subgroup.coe_pow] using congrArg Subtype.val u.2
    have hu_pow_eL : (u.1.1 : H) ^ (p ^ (e + L)) = 1 := by
      rw [pow_add, pow_mul, hu_pe, ← pow_mul, mul_comm k (p ^ L), pow_mul, ha₂_pow_L, one_pow]
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hu_pow_eL)
    have hcomm_su : Commute (s.1 : H) (u.1.1 : H) :=
      (Subgroup.mem_centralizer_singleton_iff.mp u.1.2).symm
    have hs' : TauCeti.pFreePart p ((s.1 : H) * (u.1.1 : H)) = s.1 :=
      (TauCeti.eq_pFreePart hp hcomm_su rfl hs_np hj).symm
    have hu' : TauCeti.pPart p ((s.1 : H) * (u.1.1 : H)) = (u.1.1 : H) :=
      (TauCeti.eq_pPart hp hcomm_su rfl hs_np hj).symm
    exact sigma_heq_powFiber (H := H) (P := fun s ↦ ¬ p ∣ orderOf s ∧ s ^ r = a₁)
      (m := p ^ e) (b := fun _ ↦ a₂ ^ k) (hb := ha₂k_cent) hs' hu'

private lemma prime_pow_dvd_natCard_powFiber_of_mem_center_split {H : Type u} [Group H] [Finite H]
    {r p : ℕ} (hr : r ≠ 0) (hp : p.Prime) {a : H} (haZ : a ∈ Subgroup.center H) :
    Nat.gcd (p ^ r.factorization p) (Nat.card H) ∣ Nat.card (Monoid.powFiber r a) := by
  classical
  let _ := Fintype.ofFinite H
  let e := r.factorization p
  let m := ordCompl[p] r
  have hr_eq : p ^ e * m = r := Nat.ordProj_mul_ordCompl_eq_self r p
  let L := (Nat.card H).factorization p
  have hcop_mL : m.Coprime (p ^ L) :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hr)).symm.pow_right L
  obtain ⟨k, hmk⟩ := exists_mul_modEq_one_of_coprime (pow_pos hp.pos L) hcop_mL
  let a₁ := TauCeti.pFreePart p a
  let a₂ := TauCeti.pPart p a
  have ha₁_Z : a₁ ∈ Subgroup.center H :=
    (Subgroup.zpowers_le.mpr haZ) (TauCeti.pFreePart_mem_zpowers p a)
  have ha₂_eq : a₂ = a₁⁻¹ * a := eq_inv_mul_of_mul_eq (TauCeti.pFreePart_mul_pPart p a)
  have ha₂_Z : a₂ ∈ Subgroup.center H :=
    ha₂_eq ▸ (Subgroup.center H).mul_mem ((Subgroup.center H).inv_mem ha₁_Z) haZ
  have ha₂_ord_dvd : orderOf a₂ ∣ p ^ L := by
    rw [TauCeti.orderOf_pPart p a]
    exact Nat.ordProj_dvd_ordProj_of_dvd Nat.card_pos.ne' (orderOf_dvd_natCard a) p
  have ha₂_pow_L : a₂ ^ (p ^ L) = 1 := orderOf_dvd_iff_pow_eq_one.mp ha₂_ord_dvd
  have ha₂_mk : a₂ ^ (m * k) = a₂ := pow_eq_self_of_modEq_one ha₂_pow_L hmk
  let S : Finset H := Finset.univ.filter fun s : H ↦ ¬ p ∣ orderOf s ∧ s ^ r = a₁
  have ha₂k_cent : ∀ s : H, a₂ ^ k ∈ Subgroup.centralizer ({s} : Set H) := fun s ↦
    Subgroup.mem_centralizer_singleton_iff.mpr
      (Subgroup.mem_center_iff.mp ((Subgroup.center H).pow_mem ha₂_Z k) s).symm
  let eqv := powFiberSplitEquiv hp hr_eq rfl hmk (TauCeti.pFreePart_mul_pPart p a)
    rfl rfl ha₂_pow_L ha₂_mk ha₂k_cent
  rw [Nat.card_congr eqv]
  let eS : {s : H // ¬ p ∣ orderOf s ∧ s ^ r = a₁} ≃ S :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_filter.mp s.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcongrS := Equiv.sigmaCongrLeft (β := fun s : S ↦ Monoid.powFiber (p ^ e)
    (⟨a₂ ^ k, ha₂k_cent s.1⟩ : Subgroup.centralizer ({s.1} : Set H))) eS
  rw [Nat.card_congr hcongrS, natCard_sigma_fintype,
    Finset.sum_coe_sort S (fun s : H ↦
      Nat.card (Monoid.powFiber (p ^ e)
        (⟨a₂ ^ k, ha₂k_cent s⟩ : Subgroup.centralizer ({s} : Set H))))]
  have hS_inv : ∀ (g : ConjAct H), ∀ s ∈ S, g • s ∈ S := fun g s hs ↦ by
    obtain ⟨_, hnp, hsr⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hsc : SemiconjBy (ConjAct.ofConjAct g) s (g • s) := by
        rw [ConjAct.smul_def, SemiconjBy]; group
      rwa [← hsc.orderOf_eq]
    · rw [ConjAct.smul_def, conj_pow, hsr]
      have hcomm := (Subgroup.mem_center_iff.mp ha₁_Z (ConjAct.ofConjAct g)).symm
      rw [← hcomm, mul_inv_cancel_right]
  let f : H → ℕ := fun s ↦ Nat.card (Monoid.powFiber (p ^ e)
    (⟨a₂ ^ k, ha₂k_cent s⟩ : Subgroup.centralizer ({s} : Set H)))
  have hf_inv : ∀ (g : ConjAct H), ∀ s ∈ S, f (g • s) = f s := fun g s _ ↦ by
    dsimp only [f]
    let φ := centralizerConjMulEquiv g s
    have hφ : φ ⟨a₂ ^ k, ha₂k_cent s⟩ = ⟨a₂ ^ k, ha₂k_cent (g • s)⟩ := by
      apply Subtype.ext
      change g • (a₂ ^ k) = a₂ ^ k
      rw [ConjAct.smul_def]
      have hcomm := (Subgroup.mem_center_iff.mp ((Subgroup.center H).pow_mem ha₂_Z k)
        (ConjAct.ofConjAct g)).symm
      rw [← hcomm, mul_inv_cancel_right]
    rw [← hφ]
    exact (φ.natCard_powFiber_eq (p ^ e) ⟨a₂ ^ k, ha₂k_cent s⟩).symm
  refine dvd_sum_conjAct_invariant_elem S hS_inv f hf_inv fun s _ ↦ ?_
  have hb_Z : (⟨a₂ ^ k, ha₂k_cent s⟩ : Subgroup.centralizer ({s} : Set H)) ∈
      Subgroup.center (Subgroup.centralizer ({s} : Set H)) := by
    rw [Subgroup.mem_center_iff]
    intro x
    exact Subtype.ext (Subgroup.mem_center_iff.mp ((Subgroup.center H).pow_mem ha₂_Z k) x.1)
  have hb_ord : ∃ j, orderOf (⟨a₂ ^ k, ha₂k_cent s⟩ :
      Subgroup.centralizer ({s} : Set H)) = p ^ j := by
    have hdvd : orderOf (a₂ ^ k) ∣ p ^ L := (orderOf_pow_dvd k).trans ha₂_ord_dvd
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hcoe_ord : orderOf (⟨a₂ ^ k, ha₂k_cent s⟩ : Subgroup.centralizer ({s} : Set H)) =
        orderOf (a₂ ^ k) :=
      (Subgroup.orderOf_coe (⟨a₂ ^ k, ha₂k_cent s⟩ : Subgroup.centralizer ({s} : Set H))).symm
    exact ⟨j, hcoe_ord.trans hj⟩
  obtain ⟨j, hj⟩ := hb_ord
  have hcent := prime_pow_dvd_natCard_powFiber_of_mem_center (e := e) hp hb_Z hj
  have hmul := mul_dvd_mul_left (Subgroup.centralizer ({s} : Set H)).index hcent
  rw [← Nat.gcd_mul_left, mul_comm (Subgroup.centralizer ({s} : Set H)).index
    (Nat.card (Subgroup.centralizer ({s} : Set H))), Subgroup.card_mul_index] at hmul
  exact (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _))
    (Nat.gcd_dvd_right _ _)).trans hmul

/-- **Generalized Frobenius theorem (central target)**: for any finite group `H`, any `r : ℕ`,
and any central element `a ∈ Subgroup.center H`, `Nat.gcd r (Nat.card H)` divides
`Nat.card (Monoid.powFiber r a)`. -/
theorem gcd_natCard_dvd_natCard_powFiber_of_mem_center {H : Type u} [Group H] [Finite H]
    (r : ℕ) {a : H} (haZ : a ∈ Subgroup.center H) :
    Nat.gcd r (Nat.card H) ∣ Nat.card (Monoid.powFiber r a) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · rw [Nat.gcd_zero_left]
    rcases eq_or_ne a 1 with rfl | ha1
    · rw [Monoid.powFiber_zero_of_eq_one, Nat.card_coe_set_eq, Set.ncard_univ]
    · rw [Monoid.powFiber_zero_of_ne_one ha1, Nat.card_coe_set_eq, Set.ncard_empty]
      exact dvd_zero _
  · rcases eq_or_ne (Nat.card (Monoid.powFiber r a)) 0 with hM0 | hM0
    · rw [hM0]; exact dvd_zero _
    · let d := Nat.gcd r (Nat.card H)
      have hd0 : d ≠ 0 := (Nat.gcd_pos_of_pos_left (Nat.card H) hr_pos).ne'
      refine (Nat.ordProj_dvd_ordProj_iff_dvd hd0 hM0).mp fun p ↦ ?_
      by_cases hp : p.Prime
      · have hpow_dvd_d : ordProj[p] d ∣ d := Nat.ordProj_dvd d p
        have hpow_dvd_H : ordProj[p] d ∣ Nat.card H :=
          hpow_dvd_d.trans (Nat.gcd_dvd_right r (Nat.card H))
        have hpow_dvd_r : ordProj[p] d ∣ r :=
          hpow_dvd_d.trans (Nat.gcd_dvd_left r (Nat.card H))
        have hpow_dvd_pe : ordProj[p] d ∣ p ^ r.factorization p := by
          have h := Nat.ordProj_dvd_ordProj_of_dvd hr_pos.ne' hpow_dvd_r p
          rwa [Nat.ordProj_self_pow hp] at h
        have hM_dvd : ordProj[p] d ∣ Nat.card (Monoid.powFiber r a) :=
          (Nat.dvd_gcd hpow_dvd_pe hpow_dvd_H).trans
            (prime_pow_dvd_natCard_powFiber_of_mem_center_split hr_pos.ne' hp haZ)
        have hproj := Nat.ordProj_dvd_ordProj_of_dvd hM0 hM_dvd p
        rwa [Nat.ordProj_self_pow hp] at hproj
      · rw [Nat.ordProj_of_not_prime d p hp]
        exact one_dvd _

/-- **Generalized Frobenius theorem (`C_G(a)` form)**: in any finite group `G`, for every
`r : ℕ` and every `a : G`, `Nat.gcd r (Nat.card (Subgroup.centralizer {a}))` divides
`Nat.card (Monoid.powFiber r a)`. -/
theorem gcd_natCard_centralizer_dvd_natCard_powFiber {G : Type u} [Group G] [Finite G]
    (r : ℕ) (a : G) :
    Nat.gcd r (Nat.card (Subgroup.centralizer ({a} : Set G))) ∣
      Nat.card (Monoid.powFiber r a) := by
  rw [natCard_powFiber_eq_centralizer r a]
  refine gcd_natCard_dvd_natCard_powFiber_of_mem_center r ?_
  rw [Subgroup.mem_center_iff]
  intro x
  exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp x.2)

end GeneralizedFrobenius

/-! ### 5. Concrete Positive and Centralizer-Sharpness Witnesses -/

section Witnesses

private lemma natCard_powFiber_eq_card_filter {M : Type*} [Monoid M] [Fintype M]
    (n : ℕ) (a : M) [DecidablePred fun x : M ↦ x ^ n = a] :
    Nat.card (Monoid.powFiber n a) = (Finset.univ.filter fun x : M ↦ x ^ n = a).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (Monoid.powFiber n a)]
  congr 1; ext; simp

private lemma natCard_centralizer_singleton_eq_card_filter {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (a : G) :
    Nat.card (Subgroup.centralizer ({a} : Set G)) =
      (Finset.univ.filter fun x : G ↦ a * x = x * a).card := by
  classical
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (Subgroup.centralizer ({a} : Set G) : Set G) = _
  rw [← Set.toFinset_card (Subgroup.centralizer ({a} : Set G) : Set G)]
  congr 1; ext x; simp [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, eq_comm]

/-- Centralizer-sharpness witness on $S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$:
for the transposition $a = \mathrm{swap}\;0\;1$ (centralizer order $2$) and $r = 3$, there is
exactly $1$ cube root ($x^3 = a$ only for $x = a$), matching
$\gcd(3, |C_{S_3}(a)|) = 1 \mid 1$, whereas $\gcd(3, |S_3|) = 3 \nmid 1$; at $r = 2$,
`Monoid.powFiber 2 a` is empty (size $0$, divisible by $\gcd(2, 2) = 2$), while for the
$3$-cycle $c = \mathrm{swap}\;0\;1 \cdot \mathrm{swap}\;1\;2$, `Monoid.powFiber 2 c` has
cardinality $1$. -/
theorem natCard_powFiber_perm_fin_three_witness :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    Nat.card (Subgroup.centralizer ({a} : Set (Equiv.Perm (Fin 3)))) = 2 ∧
    Nat.card (Monoid.powFiber 3 a) = 1 ∧
    Nat.gcd 3 (Nat.card (Subgroup.centralizer ({a} : Set (Equiv.Perm (Fin 3))))) ∣
      Nat.card (Monoid.powFiber 3 a) ∧
    ¬ (Nat.gcd 3 (Nat.card (Equiv.Perm (Fin 3))) ∣ Nat.card (Monoid.powFiber 3 a)) ∧
    Nat.card (Monoid.powFiber 2 a) = 0 ∧
    Nat.card (Monoid.powFiber 2 c) = 1 := by
  dsimp only
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hcent : Nat.card (Subgroup.centralizer ({a} : Set (Equiv.Perm (Fin 3)))) = 2 := by
    rw [natCard_centralizer_singleton_eq_card_filter]; decide
  have hfib3a : Nat.card (Monoid.powFiber 3 a) = 1 := by
    rw [natCard_powFiber_eq_card_filter]; decide
  have hfib2a : Nat.card (Monoid.powFiber 2 a) = 0 := by
    rw [natCard_powFiber_eq_card_filter]; decide
  have hfib2c : Nat.card (Monoid.powFiber 2 c) = 1 := by
    rw [natCard_powFiber_eq_card_filter]; decide
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨hcent, hfib3a, ?_, ?_, hfib2a, hfib2c⟩
  · rw [hcent, hfib3a]; norm_num
  · rw [hcardS3, hfib3a]; norm_num

/-- Non-identity central fiber witness on `Multiplicative (ZMod 6)`:
$|C_G(a)| = 6$ for $a = \mathrm{ofAdd}\;2$ and $b = \mathrm{ofAdd}\;3$, with
`Nat.card (Monoid.powFiber 2 a) = 2` (divisible by $\gcd(2, 6) = 2$) and
`Nat.card (Monoid.powFiber 3 b) = 3` (divisible by $\gcd(3, 6) = 3$). -/
theorem natCard_powFiber_multiplicative_zmod_six_witness :
    let a : Multiplicative (ZMod 6) := Multiplicative.ofAdd (2 : ZMod 6)
    let b : Multiplicative (ZMod 6) := Multiplicative.ofAdd (3 : ZMod 6)
    Nat.card (Subgroup.centralizer ({a} : Set (Multiplicative (ZMod 6)))) = 6 ∧
    Nat.card (Monoid.powFiber 2 a) = 2 ∧
    Nat.gcd 2 (Nat.card (Subgroup.centralizer ({a} : Set (Multiplicative (ZMod 6))))) ∣
      Nat.card (Monoid.powFiber 2 a) ∧
    Nat.card (Monoid.powFiber 3 b) = 3 ∧
    Nat.gcd 3 (Nat.card (Subgroup.centralizer ({b} : Set (Multiplicative (ZMod 6))))) ∣
      Nat.card (Monoid.powFiber 3 b) := by
  dsimp only
  let a : Multiplicative (ZMod 6) := Multiplicative.ofAdd (2 : ZMod 6)
  let b : Multiplicative (ZMod 6) := Multiplicative.ofAdd (3 : ZMod 6)
  have hcent_a : Nat.card (Subgroup.centralizer ({a} : Set (Multiplicative (ZMod 6)))) = 6 := by
    rw [Subgroup.centralizer_eq_top_iff_subset.mpr (fun _ _ ↦ Subgroup.mem_center_iff.mpr
      (fun _ ↦ mul_comm _ _)), Subgroup.card_top, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  have hcent_b : Nat.card (Subgroup.centralizer ({b} : Set (Multiplicative (ZMod 6)))) = 6 := by
    rw [Subgroup.centralizer_eq_top_iff_subset.mpr (fun _ _ ↦ Subgroup.mem_center_iff.mpr
      (fun _ ↦ mul_comm _ _)), Subgroup.card_top, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  have hfib2 : Nat.card (Monoid.powFiber 2 a) = 2 := by
    rw [natCard_powFiber_eq_card_filter]; decide
  have hfib3 : Nat.card (Monoid.powFiber 3 b) = 3 := by
    rw [natCard_powFiber_eq_card_filter]; decide
  refine ⟨hcent_a, hfib2, ?_, hfib3, ?_⟩
  · rw [hcent_a, hfib2]; norm_num
  · rw [hcent_b, hfib3]; norm_num

end Witnesses

end Group
