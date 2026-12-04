module

public import PaperLib.Algebra.Field.Centralizer
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Algebra.CharP.Subring
import Mathlib.RingTheory.LittleWedderburn
import TauCeti.Algebra.Ring.Subgroup

/-!
# Infinitude, Finite Exponent, and Kaplansky's Central-Power Theorem for Division Rings

This module develops structural commutativity theorems and explicit characteristic-$0$ and
commutative witnesses for division rings:
1. **Center and centralizer subfields, and infinitude of noncommutative division rings**: the
   subset centralizer subfield `Subfield.setCentralizer` (over `Subfield.center` from
   `PaperLib.Algebra.Field.Centralizer`), the commutative-subfield `Field` instance
   `Subfield.instFieldOfIsMulCommutative`, equivalence between `Subring.center R = ⊤`
   (`Subfield.center D = ⊤`) and `IsMulCommutative`, infinitude of noncommutative division rings via
   Wedderburn's little theorem (`DivisionRing.infinite_of_not_isMulCommutative`), and finite-set
   avoidance lemmas.
2. **The Herstein--Jacobson finite-exponent theorem**: finite cyclic normalizing subring extensions
   (`DivisionRing.exists_finite_subring_of_pow_eq_one`, built via `AddSubgroup.multiplierRing`),
   inner-derivation eigenvalues over finite subrings
   (`DivisionRing.exists_ne_zero_commutator_eq_mul_of_finite_subring`), and commutativity under
   $x^k = 1$ for $k \ge 1$ (`DivisionRing.isMulCommutative_of_pow_eq_one`).
3. **Non-torsion power sets and Kaplansky's central-power theorem**: injectivity and infinitude of
   powers of non-torsion elements, polynomial vanishing on infinite commuting sets
   (`DivisionRing.eq_zero_of_sum_mul_pow_eq_zero_of_infinite`), reduction from $x^k \in Z(D)$ to
   prime-power central exponents, elimination of prime-power exponents via powers of right inner
   derivations, and full commutativity (`DivisionRing.isMulCommutative_of_pow_mem_center`), along
   with `Subfield.center`, `Commute`, central-power `iff`, and prime-characteristic $(n,m)$-Engel
   and $n$-Engel corollaries.
4. **Characteristic-$0$ and commutative witnesses**: noncommutativity and central-power /
   bounded-exponent witness properties on `Quaternion ℝ`, alongside commutative witnesses on `ℚ`
   and `ZMod 2`.

## Main declarations
- `Subfield.setCentralizer`, `Subfield.instFieldOfIsMulCommutative`,
  `Subring.center_eq_top_iff_isMulCommutative`, `Subfield.center_eq_top_iff_isMulCommutative`
- `DivisionRing.infinite_of_not_isMulCommutative`, `DivisionRing.exists_ne_zero_notMem_finset`,
  `DivisionRing.exists_add_ne_zero_and_mul_ne_one`
- `DivisionRing.isMulCommutative_of_pow_eq_one`, `DivisionRing.center_eq_top_of_pow_eq_one`,
  `DivisionRing.exists_ne_zero_pow_ne_one_of_not_isMulCommutative`
- `DivisionRing.pow_injective_of_forall_pow_ne_one`,
  `DivisionRing.infinite_range_pow_of_forall_pow_ne_one`,
  `DivisionRing.eq_zero_of_sum_mul_pow_eq_zero_of_infinite`
- `DivisionRing.isMulCommutative_of_pow_mem_center`,
  `DivisionRing.forall_pow_mem_center_iff_isMulCommutative`,
  `DivisionRing.isMulCommutative_of_mulRight_sub_mulLeft_pow_pow_apply_eq_zero`,
  `DivisionRing.exists_pow_notMem_center_of_not_isMulCommutative`
- `DivisionRing.not_isMulCommutative_quaternion_real`, `DivisionRing.isMulCommutative_rat`,
  `DivisionRing.pow_one_eq_one_zmod_two`
-/

@[expose] public section

section CenterCharacterization

variable {R : Type*} [Ring R]

namespace Subring

/-- The center subring of an associative ring $R$ equals $\top$ if and only if $R$ is
multiplicatively commutative. -/
theorem center_eq_top_iff_isMulCommutative :
    Subring.center R = ⊤ ↔ IsMulCommutative R := by
  rw [Subring.eq_top_iff', isMulCommutative_iff]
  exact ⟨fun h a b ↦ (Subring.mem_center_iff.mp (h b)) a,
    fun h a ↦ Subring.mem_center_iff.mpr fun b ↦ h b a⟩

end Subring

/-- In any associative ring $R$, the polynomial-product identity
$\bigl(\sum_{r=0}^n y^{n-r} x^r\bigr)(x - y) = x^{n+1} - y^{n+1}$ holds whenever $x$ and $y$
commute. -/
lemma DivisionRing.geom_sum₂_mul_sub_of_commute {x y : R} (hxy : Commute x y) (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), y ^ (n - r) * x ^ r) * (x - y) = x ^ (n + 1) - y ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hshift : ∑ r ∈ Finset.range (n + 1), y ^ (n + 1 - r) * x ^ r =
        y * ∑ r ∈ Finset.range (n + 1), y ^ (n - r) * x ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), pow_succ', mul_assoc]
    rw [hshift, add_mul, mul_assoc, ih, mul_sub, ← pow_succ', mul_sub, hxy.pow_left (n + 1),
      ← pow_succ]
    abel

/-- Polynomial difference factorization
$\bigl(\sum_{r=0}^{N-1} c_r s^r\bigr)(s - s_0) = \sum_{k=0}^N d_k s^k - \sum_{k=0}^N d_k s_0^k$
in any associative ring $R$ when $s$ and $s_0$ commute, with
$c_r = \sum_{j=r}^{N-1} d_{j+1} s_0^{j-r}$. -/
lemma DivisionRing.sum_geom_coeff_mul_sub_eq_sum_sub {s s₀ : R} (hcomm : Commute s s₀)
    (d : ℕ → R) (N : ℕ) :
    (∑ r ∈ Finset.range N,
        (∑ j ∈ Finset.range N, d (j + 1) * (if r ≤ j then s₀ ^ (j - r) else 0)) * s ^ r) *
      (s - s₀) =
      ∑ k ∈ Finset.range (N + 1), d k * s ^ k - ∑ k ∈ Finset.range (N + 1), d k * s₀ ^ k := by
  rw [← Finset.sum_sub_distrib, Finset.sum_range_succ', pow_zero, pow_zero, sub_self, add_zero]
  calc (∑ r ∈ Finset.range N,
          (∑ j ∈ Finset.range N, d (j + 1) * (if r ≤ j then s₀ ^ (j - r) else 0)) * s ^ r) *
        (s - s₀)
    _ = ∑ j ∈ Finset.range N, d (j + 1) * ((∑ r ∈ Finset.range N,
          (if r ≤ j then s₀ ^ (j - r) else 0) * s ^ r) * (s - s₀)) := by
      rw [Finset.sum_mul]
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
    _ = ∑ j ∈ Finset.range N, d (j + 1) * (s ^ (j + 1) - s₀ ^ (j + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ congrArg (d (j + 1) * ·) ?_
      have hsub_sum : ∑ r ∈ Finset.range N, (if r ≤ j then s₀ ^ (j - r) else 0) * s ^ r =
          ∑ r ∈ Finset.range (j + 1), s₀ ^ (j - r) * s ^ r := by
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))]
        · exact Finset.sum_congr rfl fun r hr ↦ by
            simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)]
        · exact fun r _ hr ↦ by
            rw [ite_eq_right_iff.mpr fun hle ↦
              False.elim (hr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))), zero_mul]
      rw [hsub_sum, DivisionRing.geom_sum₂_mul_sub_of_commute hcomm]
    _ = ∑ k ∈ Finset.range N, (d (k + 1) * s ^ (k + 1) - d (k + 1) * s₀ ^ (k + 1)) := by
      simp only [mul_sub]

private lemma expChar_moduleEnd_int (p : ℕ) [ExpChar R p] : ExpChar (Module.End ℤ R) p :=
  expChar_of_injective_ringHom (Algebra.lmul_injective (R := ℤ) (A := R)) p

/-- In any associative ring $R$ of exponential characteristic $p$, the $p^t$-th power of the right
inner derivation $z \mapsto z y - y z$ in $\mathrm{End}_{\mathbb{Z}}(R)$ equals the right inner
derivation by $y^{p^t}$. -/
lemma DivisionRing.mulRight_sub_mulLeft_pow_expChar_pow (p : ℕ) [ExpChar R p] (t : ℕ) (y : R) :
    (LinearMap.mulRight ℤ y - LinearMap.mulLeft ℤ y) ^ p ^ t =
      LinearMap.mulRight ℤ (y ^ p ^ t) - LinearMap.mulLeft ℤ (y ^ p ^ t) := by
  have : ExpChar (Module.End ℤ R) p := expChar_moduleEnd_int p
  rw [sub_pow_expChar_pow_of_commute p t (LinearMap.commute_mulLeft_right y y).symm,
    LinearMap.pow_mulRight, LinearMap.pow_mulLeft]

end CenterCharacterization

section DivisionRingCenterAndAvoidance

variable {D : Type*} [DivisionRing D]

namespace Subfield

/-- The center subfield of a division ring $D$ equals $\top$ if and only if $D$ is
multiplicatively commutative. -/
theorem center_eq_top_iff_isMulCommutative :
    Subfield.center D = ⊤ ↔ IsMulCommutative D := by
  rw [Subfield.ext_iff, isMulCommutative_iff]
  exact ⟨fun h a b ↦ (Subfield.mem_center_iff.mp ((h b).mpr (Subfield.mem_top b))) a,
    fun h a ↦ ⟨fun _ ↦ Subfield.mem_top a, fun _ ↦ Subfield.mem_center_iff.mpr fun b ↦ h b a⟩⟩

/-- The centralizer of a subset $S \subseteq D$ of a division ring $D$ as a bundled subfield. -/
def setCentralizer (S : Set D) : Subfield D :=
  (Subring.centralizer S).toSubfield fun _ hx y hy ↦ (Commute.inv_right₀ (hx y hy)).eq

/-- Definitional unfolding of `Subfield.setCentralizer S` in terms of `Subring.centralizer S`. -/
lemma setCentralizer_def (S : Set D) :
    Subfield.setCentralizer S =
      (Subring.centralizer S).toSubfield fun _ hx y hy ↦ (Commute.inv_right₀ (hx y hy)).eq :=
  rfl

/-- An element $x \in D$ belongs to `Subfield.setCentralizer S` if and only if $y x = x y$ for all
$y \in S$. -/
@[simp, grind =]
lemma mem_setCentralizer_iff {S : Set D} {x : D} :
    x ∈ Subfield.setCentralizer S ↔ ∀ y ∈ S, y * x = x * y :=
  Subring.mem_centralizer_iff

/-- Every element $u \in D$ belongs to its singleton centralizer subfield
`Subfield.setCentralizer {u}`. -/
lemma mem_setCentralizer_singleton_self (u : D) :
    u ∈ Subfield.setCentralizer ({u} : Set D) :=
  Subfield.mem_setCentralizer_iff.mpr fun _ hy ↦ by rcases hy with rfl; rfl

/- Reusing `E.toDivisionRing` via `__` keeps `.toDivisionRing`, `Subfield.toField` (when `D` is a
`Field`), and `Subfield.instFieldCenter` (when `E = Subfield.center D`) definitionally equal. -/
/-- Any multiplicatively commutative subfield of a division ring is a commutative field. -/
noncomputable instance instFieldOfIsMulCommutative (E : Subfield D)
    [IsMulCommutative E] : Field E where
  __ := E.toDivisionRing
  mul_comm := (IsMulCommutative.is_comm (M := E)).comm

end Subfield

namespace DivisionRing

/-- Every finite division ring is multiplicatively commutative (Wedderburn's little theorem). -/
theorem isMulCommutative_of_finite [Finite D] : IsMulCommutative D :=
  let f : Field D := Finite.divisionRing_to_field D
  isMulCommutative_iff.mpr f.mul_comm

/-- Every noncommutative division ring is infinite. -/
theorem infinite_of_not_isMulCommutative (hD : ¬ IsMulCommutative D) : Infinite D := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  exact hD isMulCommutative_of_finite

/-- The underlying universe set `Set.univ` of any noncommutative division ring is infinite. -/
theorem infinite_univ_of_not_isMulCommutative (hD : ¬ IsMulCommutative D) :
    (Set.univ : Set D).Infinite := by
  have : Infinite D := infinite_of_not_isMulCommutative hD
  exact Set.infinite_univ

/-- Every finite subset of an infinite division ring omits at least one nonzero element. -/
theorem exists_ne_zero_notMem_finset [Infinite D] (s : Finset D) :
    ∃ x : D, x ≠ 0 ∧ x ∉ s := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (insert (0 : D) s)
  rw [Finset.mem_insert, not_or] at hx
  exact ⟨x, hx.1, hx.2⟩

/-- Every finite subset of a noncommutative division ring omits at least one nonzero element. -/
theorem exists_ne_zero_notMem_finset_of_not_isMulCommutative (hD : ¬ IsMulCommutative D)
    (s : Finset D) : ∃ x : D, x ≠ 0 ∧ x ∉ s := by
  have : Infinite D := infinite_of_not_isMulCommutative hD
  exact exists_ne_zero_notMem_finset s

/-- In a division ring $D$, if $x \ne a^{-1}$, then $a x \ne 1$. -/
lemma mul_ne_one_of_ne_inv {a x : D} (hx : x ≠ a⁻¹) : a * x ≠ 1 := fun h ↦
  hx (by rw [← mul_one a⁻¹, ← h, inv_mul_cancel_left₀ (left_ne_zero_of_mul_eq_one h)])

/-- In any infinite division ring $D$ and for any $a \in D$, there exist $b_1, b_2 \in D$ such
that $b_1 \ne 0$, $b_2 \ne 0$, $b_1 + b_2 \ne 0$, $a b_1 \ne 1$, $a b_2 \ne 1$, and
$a(b_1 + b_2) \ne 1$. -/
theorem exists_add_ne_zero_and_mul_ne_one [Infinite D] (a : D) :
    ∃ b₁ b₂ : D, b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ b₁ + b₂ ≠ 0 ∧
      a * b₁ ≠ 1 ∧ a * b₂ ≠ 1 ∧ a * (b₁ + b₂) ≠ 1 := by
  classical
  obtain ⟨b₁, hb₁0, hb₁s⟩ := exists_ne_zero_notMem_finset ({a⁻¹} : Finset D)
  rw [Finset.mem_singleton] at hb₁s
  obtain ⟨b₂, hb₂0, hb₂s⟩ := exists_ne_zero_notMem_finset ({-b₁, a⁻¹, a⁻¹ - b₁} : Finset D)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb₂s
  rcases hb₂s with ⟨hb₂_neg, hb₂_inv, hb₂_sub⟩
  exact ⟨b₁, b₂, hb₁0, hb₂0, fun h ↦ hb₂_neg (eq_neg_of_add_eq_zero_right h),
    mul_ne_one_of_ne_inv hb₁s, mul_ne_one_of_ne_inv hb₂_inv,
    mul_ne_one_of_ne_inv fun h ↦ hb₂_sub (eq_sub_of_add_eq' h)⟩

/-- In any noncommutative division ring $D$ and for any $a \in D$, there exist $b_1, b_2 \in D$
such that $b_1 \ne 0$, $b_2 \ne 0$, $b_1 + b_2 \ne 0$, $a b_1 \ne 1$, $a b_2 \ne 1$, and
$a(b_1 + b_2) \ne 1$. -/
theorem exists_add_ne_zero_and_mul_ne_one_of_not_isMulCommutative (hD : ¬ IsMulCommutative D)
    (a : D) :
    ∃ b₁ b₂ : D, b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ b₁ + b₂ ≠ 0 ∧
      a * b₁ ≠ 1 ∧ a * b₂ ≠ 1 ∧ a * (b₁ + b₂) ≠ 1 := by
  have : Infinite D := infinite_of_not_isMulCommutative hD
  exact exists_add_ne_zero_and_mul_ne_one a

end DivisionRing

end DivisionRingCenterAndAvoidance

section FiniteExponentHelpers

namespace DivisionRing

open Polynomial

/-- Over any finite field $K$, the polynomial $X^{|K|} - X$ factors as $\prod_{c \in K} (X - c)$. -/
lemma X_pow_card_sub_X_eq_prod {K : Type*} [Field K] [Fintype K] :
    (X ^ Fintype.card K - X : K[X]) = ∏ c : K, (X - C c) := by
  have h1 : (1 : ℕ) < Fintype.card K := Fintype.one_lt_card
  have hmon : (X ^ Fintype.card K - X : K[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact mod_cast h1)
  have hdeg : (X ^ Fintype.card K - X : K[X]).roots.card =
      (X ^ Fintype.card K - X : K[X]).natDegree := by
    rw [FiniteField.roots_X_pow_card_sub_X, Finset.card_val, Finset.card_univ,
      natDegree_X_pow_sub_X h1]
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hdeg
  rw [FiniteField.roots_X_pow_card_sub_X] at hprod
  exact hprod.symm

/-- If a list product of module endomorphisms annihilates a nonzero vector $v$, then at least one
endomorphism in the list has a nonzero kernel element. -/
lemma exists_mem_of_list_prod_end_apply_eq_zero {α R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {l : List α} {f : α → Module.End R M} {v : M} (hv : v ≠ 0)
    (hprod : (l.map f).prod v = 0) :
    ∃ c ∈ l, ∃ u : M, u ≠ 0 ∧ f c u = 0 := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, one_apply_eq_self] at hprod
    exact False.elim (hv hprod)
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp] at hprod
    by_cases hw : (l.map f).prod v = 0
    · rcases ih hw with ⟨c, hc, u, hu, hfu⟩
      exact ⟨c, List.mem_cons_of_mem a hc, u, hu, hfu⟩
    · exact ⟨a, List.mem_cons_self, (l.map f).prod v, hw, hprod⟩

/-- Every positive natural number $k \ge 1$ factors relative to a prime $p$ as $k = p^r m$ with
$m \ge 1$ and $p \nmid m$. -/
lemma exists_prime_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    ∃ r m : ℕ, 1 ≤ m ∧ ¬ p ∣ m ∧ k = p ^ r * m := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hdvd : p ∣ k
    · rcases hdvd with ⟨k', hk'⟩
      have hk'_pos : 1 ≤ k' := by
        rcases Nat.eq_zero_or_pos k' with rfl | hpos
        · simp at hk'; omega
        · exact hpos
      rcases ih k' (by nlinarith [hp.one_lt]) hk'_pos with ⟨r, m, hm1, hndvd, hkm⟩
      exact ⟨r + 1, m, hm1, hndvd, by rw [hk', hkm, pow_succ', mul_assoc]⟩
    · exact ⟨0, k, hk, hdvd, by simp⟩

/-- For any module endomorphism $f \in \mathrm{End}_R(M)$ and $b \in M$, if $f(b) \ne 0$ and
$f^n(b) = 0$ for some $n \ge 1$, then there exists $t \ge 1$ such that $f^t(b) \ne 0$ and
$f^{t+1}(b) = 0$. -/
lemma exists_pow_apply_ne_zero_and_succ_eq_zero {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {f : Module.End R M} {b : M} (hb : f b ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hzero : (f ^ n) b = 0) :
    ∃ t : ℕ, 1 ≤ t ∧ (f ^ t) b ≠ 0 ∧ (f ^ (t + 1)) b = 0 := by
  induction n with
  | zero => omega
  | succ n ihn =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [zero_add, pow_one] at hzero
      exact False.elim (hb hzero)
    · by_cases hprev : (f ^ n) b = 0
      · exact ihn (by omega) hprev
      · exact ⟨n, by omega, hprev, hzero⟩

end DivisionRing

end FiniteExponentHelpers

section FiniteExponentTheorem

namespace DivisionRing

open Polynomial

variable {D : Type*} [DivisionRing D]

/-- If $S$ is a finite subring of a division ring $D$ and $u \in D$ satisfies $u^k = 1$ ($k \ge 1$)
and $u S u^{-1} \subseteq S$, then there exists a finite subring $R$ of $D$ containing both $S$
and $u$. -/
lemma exists_finite_subring_of_pow_eq_one (S : Subring D) [Finite S] {k : ℕ} (hk : 1 ≤ k)
    {u : D} (hu : u ^ k = 1) (hconj : ∀ s ∈ S, u * s * u⁻¹ ∈ S) :
    ∃ R : Subring D, Finite R ∧ S ≤ R ∧ u ∈ R := by
  classical
  have hu0 : u ≠ 0 := by rintro rfl; rw [zero_pow (by omega : k ≠ 0)] at hu; exact zero_ne_one hu
  let φ : (Fin k → S) → D := fun c ↦ ∑ j : Fin k, (c j : D) * u ^ (j : ℕ)
  let A : AddSubgroup D :=
    { carrier := Set.range φ
      zero_mem' := ⟨0, by simp [φ]⟩
      add_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by simp [φ, add_mul, Finset.sum_add_distrib]⟩
      neg_mem' := by
        rintro _ ⟨c, rfl⟩
        exact ⟨-c, by simp [φ, neg_mul, Finset.sum_neg_distrib]⟩ }
  have hmemA : ∀ (s : D), s ∈ S → ∀ j : Fin k, s * u ^ (j : ℕ) ∈ A := fun s hs j ↦
    ⟨fun i ↦ if i = j then ⟨s, hs⟩ else 0, by simp [φ, apply_ite Subtype.val]⟩
  let R : Subring D := A.multiplierRing
  have hSR : S ≤ R := by
    intro s hs
    rw [AddSubgroup.mem_multiplierRing]
    rintro _ ⟨c, rfl⟩
    exact ⟨fun j ↦ ⟨s, hs⟩ * c j, by simp [φ, Finset.mul_sum, mul_assoc]⟩
  have huR : u ∈ R := by
    rw [AddSubgroup.mem_multiplierRing]
    rintro _ ⟨c, rfl⟩
    rw [show u * φ c = ∑ j : Fin k, u * ((c j : D) * u ^ (j : ℕ)) from Finset.mul_sum ..]
    refine AddSubgroup.sum_mem A fun j _ ↦ ?_
    have hstep : u * ((c j : D) * u ^ (j : ℕ)) = (u * (c j : D) * u⁻¹) * u ^ ((j : ℕ) + 1) := by
      calc u * ((c j : D) * u ^ (j : ℕ))
        _ = u * (c j : D) * (u⁻¹ * u) * u ^ (j : ℕ) := by
          rw [inv_mul_cancel₀ hu0, mul_one, mul_assoc]
        _ = (u * (c j : D) * u⁻¹) * u ^ ((j : ℕ) + 1) := by
          rw [← mul_assoc (u * (c j : D)) u⁻¹ u, mul_assoc (u * (c j : D) * u⁻¹) u _, ← pow_succ']
    rw [hstep]
    by_cases hj : (j : ℕ) + 1 < k
    · exact hmemA _ (hconj (c j) (c j).2) ⟨(j : ℕ) + 1, hj⟩
    · rw [show (j : ℕ) + 1 = k by omega, hu, ← pow_zero u]
      exact hmemA _ (hconj (c j) (c j).2) ⟨0, hk⟩
  have h1A : (1 : D) ∈ A := by simpa using hmemA 1 S.one_mem ⟨0, hk⟩
  have hRA : (R : Set D) ⊆ A := fun x hx ↦ by
    simpa using (AddSubgroup.mem_multiplierRing.mp hx) 1 h1A
  have hA_fin : Finite A := Set.finite_range φ
  exact ⟨R, Finite.of_injective (Set.inclusion hRA) (Set.inclusion_injective hRA), hSR, huR⟩

private lemma surjective_fin_to_bot_subring_of_charP (p : ℕ) [CharP D p] [Fact p.Prime] :
    Function.Surjective (fun i : Fin p ↦ (⟨(i.val : D), natCast_mem _ _⟩ : (⊥ : Subring D))) := by
  have hp : p.Prime := Fact.out
  rintro ⟨x, hx⟩
  rcases Subring.mem_bot.mp hx with ⟨n, rfl⟩
  have hmod0 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hlt : n % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos n (Nat.cast_pos.mpr hp.pos)
  refine ⟨⟨(n % (p : ℤ)).toNat, by omega⟩, Subtype.ext ?_⟩
  have hcast := congrArg (Int.cast (R := D)) (Int.mul_ediv_add_emod n p)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul,
    zero_add] at hcast
  have htoNat : ((n % (p : ℤ)).toNat : ℤ) = n % (p : ℤ) := Int.toNat_of_nonneg hmod0
  calc (((n % (p : ℤ)).toNat : ℕ) : D)
    _ = (((n % (p : ℤ)).toNat : ℤ) : D) := (Int.cast_natCast _).symm
    _ = ((n % (p : ℤ) : ℤ) : D) := by rw [htoNat]
    _ = (n : D) := hcast

/-- In a division ring $D$ of prime characteristic $p$, the prime subring $\bot$ is finite. -/
lemma finite_bot_subring_of_charP (p : ℕ) [CharP D p] [Fact p.Prime] :
    Finite (⊥ : Subring D) :=
  Finite.of_surjective _ (surjective_fin_to_bot_subring_of_charP p)

variable (D) in
/-- In a division ring $D$ of prime characteristic $p$, the prime subring $\bot$ has cardinality
at most $p$. -/
theorem natCard_bot_subring_le_of_charP (p : ℕ) [CharP D p] [Fact p.Prime] :
    Nat.card (⊥ : Subring D) ≤ p := by
  simpa using Nat.card_le_card_of_surjective _ (surjective_fin_to_bot_subring_of_charP p)

/-- Let $D$ be a division ring of prime characteristic $p$, let $K$ be a finite subring of $D$,
and let $a \in K \setminus Z(D)$. Then there exist a nonzero $c \in K$ and a nonzero $u \in D$
such that $u a - a u = c u$. -/
theorem exists_ne_zero_commutator_eq_mul_of_finite_subring (p : ℕ) [CharP D p] [Fact p.Prime]
    (K : Subring D) [Finite K] {a : D} (haK : a ∈ K) (haZ : a ∉ Subring.center D) :
    ∃ c ∈ K, c ≠ 0 ∧ ∃ u : D, u ≠ 0 ∧ u * a - a * u = c * u := by
  classical
  cases nonempty_fintype K
  let hK_field : Field K := (Finite.isDomain_to_isField K).toField
  have : CharP K p := (K.subtype.charP_iff K.subtype_injective p).mpr inferInstance
  rcases FiniteField.card K p with ⟨d, _, hcard⟩
  let L : K →+* Module.End ℤ D :=
    { toFun := fun c ↦ LinearMap.mulLeft ℤ (c : D)
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y ↦ by ext; simp [add_mul] }
  let δ : Module.End ℤ D := LinearMap.mulRight ℤ a - LinearMap.mulLeft ℤ a
  have hcomm : ∀ c : K, Commute (L c) δ := fun c ↦ by
    have hca : (c : D) * a = a * (c : D) := congrArg Subtype.val (hK_field.mul_comm c ⟨a, haK⟩)
    refine Commute.sub_right (by ext z; simp [L, mul_assoc]) ?_
    ext z
    simp only [L, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_apply_eq_comp,
      LinearMap.mulLeft_apply, ← mul_assoc, hca]
  have hδq : δ ^ Fintype.card K - δ = 0 := by
    have haq : a ^ p ^ (d : ℕ) = a :=
      congrArg Subtype.val (hcard ▸ FiniteField.pow_card (⟨a, haK⟩ : K))
    rw [hcard, mulRight_sub_mulLeft_pow_expChar_pow p (d : ℕ) a, haq, sub_self]
  let l : List K := (Finset.univ.erase (0 : K)).toList
  have hpoly : (X ^ Fintype.card K - X : K[X]) = (l.map fun c ↦ X - C c).prod * X := by
    rw [X_pow_card_sub_X_eq_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : K)),
      map_zero, sub_zero, ← Finset.prod_map_toList]
  let ev : K[X] →+* Module.End ℤ D := eval₂RingHom' L δ hcomm
  have hev := congrArg ev hpoly
  simp only [ev, map_sub, map_pow, map_mul, map_list_prod, List.map_map, eval₂RingHom'_apply,
    eval₂_X] at hev
  rw [hδq] at hev
  obtain ⟨b, hb⟩ : ∃ b : D, δ b ≠ 0 := by
    obtain ⟨b, hb⟩ := not_forall.mp (mt Subring.mem_center_iff.mpr haZ)
    exact ⟨b, sub_ne_zero.mpr hb⟩
  have hzero : (l.map (ev ∘ fun c ↦ X - C c)).prod (δ b) = 0 := by
    simpa only [mul_apply_eq_comp, LinearMap.zero_apply, eval₂RingHom'_apply] using
      LinearMap.congr_fun hev.symm b
  rcases exists_mem_of_list_prod_end_apply_eq_zero hb hzero with ⟨c, hc, u, hu, hcu⟩
  have hc0 : (c : K) ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_toList.mp hc)
  refine ⟨(c : D), c.2, fun h0 ↦ hc0 (Subtype.ext h0), u, hu, sub_eq_zero.mp ?_⟩
  simpa [ev, δ, L] using hcu

/-- No division ring of characteristic zero can satisfy $x^k = 1$ for all nonzero $x$ when
$k \ge 1$. -/
theorem not_charZero_of_pow_eq_one {k : ℕ} (hk : 1 ≤ k) (h : ∀ x : D, x ≠ 0 → x ^ k = 1) :
    ¬ CharZero D := by
  intro _
  have heq : 2 ^ k = 1 := Nat.cast_injective (R := D) (by simpa using h 2 two_ne_zero)
  have hgt : 1 < 2 ^ k := one_lt_pow₀ one_lt_two (by omega)
  omega

/-- Every division ring of prime characteristic $p$ whose nonzero elements satisfy $x^k = 1$
($k \ge 1$) is multiplicatively commutative. -/
lemma isMulCommutative_of_pow_eq_one_charP (p : ℕ) [CharP D p] [Fact p.Prime] {k : ℕ}
    (hk : 1 ≤ k) (h : ∀ x : D, x ≠ 0 → x ^ k = 1) : IsMulCommutative D := by
  by_contra hD
  have hZne : Subring.center D ≠ ⊤ := mt Subring.center_eq_top_iff_isMulCommutative.mp hD
  obtain ⟨a, haZ⟩ : ∃ a : D, a ∉ Subring.center D :=
    not_forall.mp (mt (Subring.eq_top_iff' _).mpr hZne)
  have ha0 : a ≠ 0 := fun h0 ↦ haZ (h0 ▸ Subring.zero_mem _)
  have hbot_fin : Finite (⊥ : Subring D) := finite_bot_subring_of_charP p
  have hbot_conj : ∀ s ∈ (⊥ : Subring D), a * s * a⁻¹ ∈ (⊥ : Subring D) := by
    intro s hs
    rcases Subring.mem_bot.mp hs with ⟨n, rfl⟩
    exact Subring.mem_bot.mpr
      ⟨n, by rw [(Int.commute_cast a n).eq, mul_assoc, mul_inv_cancel₀ ha0, mul_one]⟩
  rcases exists_finite_subring_of_pow_eq_one (⊥ : Subring D) hk (h a ha0) hbot_conj with
    ⟨K₀, hK₀_fin, _, haK₀⟩
  let K : Subring D := Subring.closure ({a} : Set D)
  have hKK₀ : K ≤ K₀ := Subring.closure_le.mpr (Set.singleton_subset_iff.mpr haK₀)
  have hK_fin : Finite K :=
    Finite.of_injective (Subring.inclusion hKK₀) (Subring.inclusion_injective hKK₀)
  rcases exists_ne_zero_commutator_eq_mul_of_finite_subring p K (Subring.subset_closure rfl)
      haZ with ⟨c, hcK, hc0, u, hu0, hua⟩
  let conjU : D →+* D :=
    { toFun := fun x ↦ u * x * u⁻¹
      map_one' := by rw [mul_one, mul_inv_cancel₀ hu0]
      map_mul' := fun x y ↦ by
        calc u * (x * y) * u⁻¹
          _ = u * x * (u⁻¹ * u) * (y * u⁻¹) := by
            rw [inv_mul_cancel₀ hu0, mul_one, ← mul_assoc u x y, mul_assoc (u * x) y u⁻¹]
          _ = u * x * u⁻¹ * (u * y * u⁻¹) := by simp only [mul_assoc]
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [mul_add, add_mul] }
  have hua_conj : a ∈ K.comap conjU := by
    have h1 := congrArg (· * u⁻¹) hua
    simp only [sub_mul, mul_assoc, mul_inv_cancel₀ hu0, mul_one] at h1
    rw [← mul_assoc u a u⁻¹] at h1
    rw [Subring.mem_comap, show conjU a = u * a * u⁻¹ from rfl, sub_eq_iff_eq_add'.mp h1]
    exact K.add_mem (Subring.subset_closure rfl) hcK
  have hK_conj : ∀ s ∈ K, u * s * u⁻¹ ∈ K :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hua_conj)
  rcases exists_finite_subring_of_pow_eq_one K hk (h u hu0) hK_conj with ⟨R, hR_fin, hKR, huR⟩
  have hu_comm : u * a = a * u := congrArg Subtype.val
    ((Finite.isDomain_to_isField R).mul_comm ⟨u, huR⟩ ⟨a, hKR (Subring.subset_closure rfl)⟩)
  rw [hu_comm, sub_self] at hua
  exact mul_ne_zero hc0 hu0 hua.symm

/-- **Herstein--Jacobson finite-exponent theorem**: if $D$ is a division ring and $k \ge 1$ is
such that $x^k = 1$ for every nonzero $x \in D$, then $D$ is multiplicatively commutative. -/
theorem isMulCommutative_of_pow_eq_one {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ x : D, x ≠ 0 → x ^ k = 1) : IsMulCommutative D := by
  obtain ⟨p, hp⟩ := ExpChar.exists D
  rcases hp with _ | ⟨hp_prime, _⟩
  · exact False.elim (not_charZero_of_pow_eq_one hk h inferInstance)
  · have : Fact p.Prime := ⟨hp_prime⟩
    exact isMulCommutative_of_pow_eq_one_charP p hk h

/-- On a division ring $D$, if $k \ge 1$ and $x^k = 1$ for every nonzero $x \in D$, then the center
subring of $D$ equals $\top$. -/
theorem center_eq_top_of_pow_eq_one {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ x : D, x ≠ 0 → x ^ k = 1) : Subring.center D = ⊤ :=
  Subring.center_eq_top_iff_isMulCommutative.mpr (isMulCommutative_of_pow_eq_one hk h)

/-- On a division ring $D$, if $k \ge 1$ and $x^k = 1$ for every nonzero $x \in D$, then the center
subfield of $D$ equals $\top$. -/
theorem subfieldCenter_eq_top_of_pow_eq_one {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ x : D, x ≠ 0 → x ^ k = 1) : Subfield.center D = ⊤ :=
  Subfield.center_eq_top_iff_isMulCommutative.mpr (isMulCommutative_of_pow_eq_one hk h)

/-- In any noncommutative division ring $D$, for every $k \ge 1$ there exists a nonzero $x \in D$
with $x^k \ne 1$. -/
theorem exists_ne_zero_pow_ne_one_of_not_isMulCommutative (hD : ¬ IsMulCommutative D) {k : ℕ}
    (hk : 1 ≤ k) : ∃ x : D, x ≠ 0 ∧ x ^ k ≠ 1 := by
  by_contra hall
  push Not at hall
  exact hD (isMulCommutative_of_pow_eq_one hk hall)

end DivisionRing

end FiniteExponentTheorem

section KaplanskyCentralPowerTheorem

namespace DivisionRing

variable {D : Type*} [DivisionRing D]

/-- If $t \in D$ is nonzero and satisfies $t^k \ne 1$ for all $k \ge 1$, then the natural-power map
$m \mapsto t^m$ is injective on $\mathbb{N}$. -/
theorem pow_injective_of_forall_pow_ne_one {t : D} (ht0 : t ≠ 0)
    (ht : ∀ k : ℕ, 1 ≤ k → t ^ k ≠ 1) : Function.Injective (fun m : ℕ ↦ t ^ m) := by
  intro i j hij
  dsimp only at hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hsub : t ^ i * 1 = t ^ i * t ^ (j - i) := by
      rw [mul_one, ← pow_add, Nat.add_sub_of_le hlt.le, hij]
    exact False.elim (ht (j - i) (by omega) (mul_left_cancel₀ (pow_ne_zero i ht0) hsub).symm)
  · rfl
  · have hsub : t ^ j * t ^ (i - j) = t ^ j * 1 := by
      rw [mul_one, ← pow_add, Nat.add_sub_of_le hgt.le, hij]
    exact False.elim (ht (i - j) (by omega) (mul_left_cancel₀ (pow_ne_zero j ht0) hsub))

/-- If $t \in D$ is nonzero and satisfies $t^k \ne 1$ for all $k \ge 1$, then the range
$\{t^m : m \in \mathbb{N}\}$ is an infinite subset of $D$. -/
theorem infinite_range_pow_of_forall_pow_ne_one {t : D} (ht0 : t ≠ 0)
    (ht : ∀ k : ℕ, 1 ≤ k → t ^ k ≠ 1) : (Set.range (fun m : ℕ ↦ t ^ m)).Infinite :=
  Set.infinite_range_of_injective (pow_injective_of_forall_pow_ne_one ht0 ht)

/-- Any two elements in the power range $\{t^m : m \in \mathbb{N}\}$ of $t \in D$ commute. -/
theorem commute_range_pow (t : D) {a b : D} (ha : a ∈ Set.range (fun m : ℕ ↦ t ^ m))
    (hb : b ∈ Set.range (fun m : ℕ ↦ t ^ m)) : Commute a b := by
  rcases ha with ⟨i, rfl⟩
  rcases hb with ⟨j, rfl⟩
  exact (Commute.refl t).pow_pow i j

/-- If $S$ is an infinite pairwise-commuting subset of a division ring $D$ and the polynomial
expression $\sum_{j=0}^{N-1} d_j s^j$ vanishes for every $s \in S$, then $d_i = 0$ for all
$i < N$. -/
theorem eq_zero_of_sum_mul_pow_eq_zero_of_infinite {S : Set D} (hS_inf : S.Infinite)
    (hS_comm : ∀ x ∈ S, ∀ y ∈ S, Commute x y) {N : ℕ} {d : ℕ → D}
    (hd : ∀ s ∈ S, ∑ j ∈ Finset.range N, d j * s ^ j = 0) {i : ℕ} (hi : i < N) : d i = 0 := by
  induction N generalizing S d i with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN0
    · obtain rfl : i = 0 := by omega
      rcases hS_inf.nonempty with ⟨s₀, hs₀⟩
      simpa using hd s₀ hs₀
    · rcases Nat.exists_eq_succ_of_ne_zero hN0 with ⟨M, rfl⟩
      rcases hS_inf.nonempty with ⟨s₀, hs₀⟩
      let S' : Set D := S \ {s₀}
      have hS'_inf : S'.Infinite := hS_inf.sdiff (Set.finite_singleton s₀)
      have hS'_comm : ∀ x ∈ S', ∀ y ∈ S', Commute x y := fun x hx y hy ↦ hS_comm x hx.1 y hy.1
      let c : ℕ → D := fun r ↦
        ∑ j ∈ Finset.range (M + 1), d (j + 1) * (if r ≤ j then s₀ ^ (j - r) else 0)
      have hc_vanish : ∀ s ∈ S', ∑ r ∈ Finset.range (M + 1), c r * s ^ r = 0 := fun s hs ↦ by
        have hprod : (∑ r ∈ Finset.range (M + 1), c r * s ^ r) * (s - s₀) = 0 := by
          rw [sum_geom_coeff_mul_sub_eq_sum_sub (hS_comm s hs.1 s₀ hs₀) d (M + 1),
            hd s hs.1, hd s₀ hs₀, sub_self]
        exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hs.2)
      have hdM : d (M + 1) = 0 := by
        have hcM : c M = 0 := ih hS'_inf hS'_comm hc_vanish (Nat.lt_succ_self M)
        have hprev : ∑ x ∈ Finset.range M, d (x + 1) * (if M ≤ x then s₀ ^ (x - M) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by simp [Nat.not_le_of_gt (Finset.mem_range.mp hx)]
        simp only [c, Finset.sum_range_succ, le_refl, ↓reduceIte, Nat.sub_self, pow_zero,
          mul_one] at hcM
        rwa [hprev, zero_add] at hcM
      have hd_red : ∀ s ∈ S, ∑ j ∈ Finset.range (M + 1), d j * s ^ j = 0 := fun s hs ↦ by
        simpa [Finset.sum_range_succ, hdM] using hd s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih hS_inf hS_comm hd_red hlt
      · exact hdM

/-- If the center `Subring.center D` of a division ring $D$ is finite and $x^k \in Z(D)$ for all
$x \in D$ ($k \ge 1$), then $D$ is multiplicatively commutative. -/
theorem isMulCommutative_of_pow_mem_center_of_finite_center [Finite (Subring.center D)] {k : ℕ}
    (hk : 1 ≤ k) (h : ∀ x : D, x ^ k ∈ Subring.center D) : IsMulCommutative D := by
  classical
  cases nonempty_fintype (Subring.center D)
  let q := Fintype.card (Subring.center D)
  have hq : 1 < q := Fintype.one_lt_card
  refine isMulCommutative_of_pow_eq_one (Nat.mul_pos hk (by omega : 0 < q - 1)) fun x hx ↦ ?_
  let z : Subring.center D := ⟨x ^ k, h x⟩
  have hz : z ≠ 0 := fun hz0 ↦ pow_ne_zero k hx (congrArg Subtype.val hz0)
  have hz1 : z ^ (q - 1) = 1 := FiniteField.pow_card_sub_one_eq_one z hz
  rw [pow_mul]
  exact congrArg Subtype.val hz1

variable (D) in
/-- In any division ring $D$ of exponential characteristic $p$, every $k \ge 1$ factors as
$k = p^r m$ where $(m : D) \ne 0$ and the $p^r$-th power map on `Subring.center D` is injective. -/
lemma exists_expChar_pow_mul_ne_zero_and_injective (p : ℕ) [ExpChar D p] {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ r m : ℕ, 1 ≤ m ∧ (m : D) ≠ 0 ∧ k = p ^ r * m ∧
      Function.Injective (fun z : Subring.center D ↦ (z : D) ^ p ^ r) := by
  rcases (inferInstance : ExpChar D p) with _ | ⟨hp_prime, _⟩
  · exact ⟨0, k, hk, Nat.cast_ne_zero.mpr (by omega), by simp,
      fun _ _ hz ↦ Subtype.ext (by simpa using hz)⟩
  · have : Fact p.Prime := ⟨hp_prime⟩
    rcases exists_prime_pow_mul_not_dvd hp_prime hk with ⟨r, m, hm1, hndvd, hkm⟩
    refine ⟨r, m, hm1, (CharP.cast_eq_zero_iff D p m).not.mpr hndvd, hkm, fun z₁ z₂ hz ↦ ?_⟩
    have hsub : (z₁ - z₂ : Subring.center D) ^ p ^ r = 0 := by
      rw [sub_pow_char_pow]
      exact Subtype.ext (by simpa using sub_eq_zero.mpr hz)
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)

/-- If $D$ is a division ring with infinite center, exponential characteristic $p$, and
$x^k \in Z(D)$ for every $x \in D$ ($k \ge 1$), then there exists $r \in \mathbb{N}$ such that
$y^{p^r} \in Z(D)$ for every $y \in D$. -/
theorem pow_expChar_pow_mem_center_of_pow_mem_center [Infinite (Subring.center D)] (p : ℕ)
    [ExpChar D p] {k : ℕ} (hk : 1 ≤ k) (h : ∀ x : D, x ^ k ∈ Subring.center D) :
    ∃ r : ℕ, ∀ y : D, y ^ p ^ r ∈ Subring.center D := by
  rcases exists_expChar_pow_mul_ne_zero_and_injective D p hk with ⟨r, m, hm1, hm0, hkm, hinj⟩
  refine ⟨r, fun y ↦ Subring.mem_center_iff.mpr fun b ↦ ?_⟩
  let v : D := y ^ p ^ r
  let S : Set D := Set.range (fun z : Subring.center D ↦ (z : D) ^ p ^ r)
  have hS_inf : S.Infinite := Set.infinite_range_of_injective hinj
  have hS_sub : S ⊆ Subring.center D := by
    rintro _ ⟨z, rfl⟩
    exact (Subring.center D).pow_mem z.2 (p ^ r)
  let d : ℕ → D := fun i ↦ (b * v ^ (m - i) - v ^ (m - i) * b) * (m.choose i : D)
  have hvanish : ∀ s ∈ S, ∑ i ∈ Finset.range (m + 1), d i * s ^ i = 0 := by
    rintro _ ⟨z, rfl⟩
    let s : D := (z : D) ^ p ^ r
    have hsZ : s ∈ Subring.center D := hS_sub ⟨z, rfl⟩
    have hsv : (s + v) ^ m ∈ Subring.center D := by
      have hfrob : ((z : D) + y) ^ p ^ r = s + v :=
        add_pow_expChar_pow_of_commute p r ((Subring.mem_center_iff.mp z.2 y).symm)
      rw [← hfrob, ← pow_mul, ← hkm]
      exact h ((z : D) + y)
    have hcomm_b := sub_eq_zero.mpr ((Subring.mem_center_iff.mp hsv) b)
    rw [(Commute.add_pow ((Subring.mem_center_iff.mp hsZ v).symm) m),
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib] at hcomm_b
    rw [← hcomm_b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsi : ∀ w : D, w * s ^ i = s ^ i * w :=
      Subring.mem_center_iff.mp ((Subring.center D).pow_mem hsZ i)
    have hnc : Commute (m.choose i : D) b := (Nat.commute_cast b (m.choose i)).symm
    simp only [d, sub_mul]
    congr 1
    · calc b * v ^ (m - i) * (m.choose i : D) * s ^ i
        _ = s ^ i * (b * v ^ (m - i) * (m.choose i : D)) := hsi _
        _ = b * (s ^ i * v ^ (m - i) * (m.choose i : D)) := by
          rw [← mul_assoc (s ^ i), ← mul_assoc (s ^ i), ← hsi b, mul_assoc b, mul_assoc b]
    · calc v ^ (m - i) * b * (m.choose i : D) * s ^ i
        _ = s ^ i * (v ^ (m - i) * (b * (m.choose i : D))) := by rw [hsi _, mul_assoc (v ^ _)]
        _ = s ^ i * v ^ (m - i) * (m.choose i : D) * b := by
          rw [← hnc.eq]
          simp only [mul_assoc]
  have hd1 := eq_zero_of_sum_mul_pow_eq_zero_of_infinite hS_inf
    (fun x hx w _ ↦ (Subring.mem_center_iff.mp (hS_sub hx) w).symm) hvanish
    (by omega : m - 1 < m + 1)
  have hchoose : m.choose (m - 1) = m := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
    simp
  simp only [d, hchoose, show m - (m - 1) = 1 by omega, pow_one] at hd1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_right hm0)

/-- If $D$ is a division ring of prime characteristic $p$ and $r \in \mathbb{N}$ is such that
$x^{p^r} \in Z(D)$ for every $x \in D$, then $D$ is multiplicatively commutative. -/
theorem isMulCommutative_of_pow_prime_pow_mem_center (p : ℕ) [CharP D p] [Fact p.Prime] (r : ℕ)
    (h : ∀ x : D, x ^ p ^ r ∈ Subring.center D) : IsMulCommutative D := by
  induction r with
  | zero =>
    exact Subring.center_eq_top_iff_isMulCommutative.mp
      ((Subring.eq_top_iff' _).mpr fun x ↦ by simpa using h x)
  | succ r ih =>
    by_contra hD
    obtain ⟨x₀, hx₀⟩ := not_forall.mp (mt ih hD)
    let a : D := x₀ ^ p ^ r
    have ha0 : a ≠ 0 := fun h0 ↦ hx₀ (by simp [a, h0])
    have hap : a ^ p ∈ Subring.center D := by
      rw [show a ^ p = x₀ ^ p ^ (r + 1) by rw [← pow_mul, ← pow_succ]]
      exact h x₀
    let δ : Module.End ℤ D := LinearMap.mulRight ℤ a - LinearMap.mulLeft ℤ a
    obtain ⟨b, hb⟩ : ∃ b : D, δ b ≠ 0 := by
      obtain ⟨b, hb⟩ := not_forall.mp (mt Subring.mem_center_iff.mpr hx₀)
      exact ⟨b, sub_ne_zero.mpr hb⟩
    have hp_zero : (δ ^ p) b = 0 := by
      have h1 := LinearMap.congr_fun (mulRight_sub_mulLeft_pow_expChar_pow p 1 a) b
      rw [pow_one, LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply] at h1
      exact h1.trans (sub_eq_zero.mpr ((Subring.mem_center_iff.mp hap) b))
    rcases exists_pow_apply_ne_zero_and_succ_eq_zero hb (Fact.out : p.Prime).pos
      hp_zero with ⟨t, ht1, hdt, hdt_succ⟩
    let d : D := (δ ^ t) b
    let c : D := (δ ^ (t - 1)) b
    have hca : c * a - a * c = d := by
      have hstep := congrArg (fun k ↦ (δ ^ k) b) (Nat.sub_add_cancel ht1)
      simpa only [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply,
        LinearMap.mulRight_apply, LinearMap.mulLeft_apply, δ, c, d] using hstep
    have hda : d * a = a * d := by
      rw [pow_succ', mul_apply_eq_comp] at hdt_succ
      exact sub_eq_zero.mp hdt_succ
    have hd_inv_a : d⁻¹ * a = a * d⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul₀ hdt, ← mul_assoc, hda, mul_inv_cancel_right₀ hdt]
    let u : D := c * d⁻¹
    have hua : u * a = a * u + 1 := by
      refine sub_eq_iff_eq_add'.mp ?_
      calc c * d⁻¹ * a - a * (c * d⁻¹)
        _ = c * (d⁻¹ * a) - a * c * d⁻¹ := by rw [mul_assoc c d⁻¹ a, mul_assoc a c d⁻¹]
        _ = (c * a - a * c) * d⁻¹ := by rw [hd_inv_a, ← mul_assoc c a d⁻¹, sub_mul]
        _ = 1 := by rw [hca, mul_inv_cancel₀ hdt]
    let w : D := a * u
    have hsemi : SemiconjBy a (w + 1) w := by
      rw [SemiconjBy, ← hua, ← mul_assoc]
    have hpow := (hsemi.pow_right (p ^ (r + 1))).eq
    rw [add_pow_expChar_pow_of_commute p (r + 1) (Commute.one_right w), one_pow, mul_add, mul_one,
      ← (Subring.mem_center_iff.mp (h w)) a] at hpow
    exact ha0 (add_eq_left.mp hpow)

/-- **Kaplansky's central-power theorem**: if $D$ is a division ring and $k \ge 1$ is such that
$x^k \in Z(D)$ for every $x \in D$, then $D$ is multiplicatively commutative. -/
theorem isMulCommutative_of_pow_mem_center {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ x : D, x ^ k ∈ Subring.center D) : IsMulCommutative D := by
  by_cases hfin : Finite (Subring.center D)
  · exact isMulCommutative_of_pow_mem_center_of_finite_center hk h
  · rw [← not_infinite_iff_finite, not_not] at hfin
    obtain ⟨p, hp⟩ := ExpChar.exists D
    obtain ⟨r, hr⟩ := pow_expChar_pow_mem_center_of_pow_mem_center p hk h
    rcases hp with _ | ⟨hp_prime, _⟩
    · exact Subring.center_eq_top_iff_isMulCommutative.mp
        ((Subring.eq_top_iff' _).mpr fun x ↦ by simpa using hr x)
    · have : Fact p.Prime := ⟨hp_prime⟩
      exact isMulCommutative_of_pow_prime_pow_mem_center p r hr

/-- On a division ring $D$, if $k \ge 1$ and $x^k \in Z(D)$ for every $x \in D$, then the center
subring of $D$ equals $\top$. -/
theorem center_eq_top_of_pow_mem_center {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ x : D, x ^ k ∈ Subring.center D) : Subring.center D = ⊤ :=
  Subring.center_eq_top_iff_isMulCommutative.mpr (isMulCommutative_of_pow_mem_center hk h)

/-- On a division ring $D$, if $k \ge 1$ and $x^k$ belongs to `Subfield.center` for every
$x \in D$, then $D$ is multiplicatively commutative. -/
theorem isMulCommutative_of_pow_mem_subfieldCenter {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ x : D, x ^ k ∈ Subfield.center D) : IsMulCommutative D :=
  isMulCommutative_of_pow_mem_center hk h

/-- On a division ring $D$, if $k \ge 1$ and $x^k$ belongs to `Subfield.center` for every
$x \in D$, then `Subfield.center` of $D$ equals $\top$. -/
theorem subfieldCenter_eq_top_of_pow_mem_subfieldCenter {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ x : D, x ^ k ∈ Subfield.center D) : Subfield.center D = ⊤ :=
  Subfield.center_eq_top_iff_isMulCommutative.mpr (isMulCommutative_of_pow_mem_subfieldCenter hk h)

/-- On a division ring $D$, if $k \ge 1$ and $x^k$ commutes with $y$ for all $x, y \in D$, then
$D$ is multiplicatively commutative. -/
theorem isMulCommutative_of_commute_pow {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ x y : D, Commute (x ^ k) y) : IsMulCommutative D :=
  isMulCommutative_of_pow_mem_center hk fun x ↦ Subring.mem_center_iff.mpr fun y ↦ (h x y).symm.eq

/-- For $k \ge 1$, every $k$-th power in a division ring $D$ belongs to `Subring.center D` if and
only if $D$ is multiplicatively commutative. -/
theorem forall_pow_mem_center_iff_isMulCommutative {k : ℕ} (hk : 1 ≤ k) :
    (∀ x : D, x ^ k ∈ Subring.center D) ↔ IsMulCommutative D :=
  ⟨isMulCommutative_of_pow_mem_center hk, fun h x ↦
    Subring.mem_center_iff.mpr fun y ↦ isMulCommutative_iff.mp h y (x ^ k)⟩

/-- Every $(n, m)$-Engel division ring of prime characteristic $p > 0$ with $m \ge 1$ — i.e., one
in which the $n$-th power of the right inner derivation $z \mapsto z b^m - b^m z$ vanishes on $D$
for all $b \in D$ — is multiplicatively commutative. -/
theorem isMulCommutative_of_mulRight_sub_mulLeft_pow_pow_apply_eq_zero (p : ℕ) [CharP D p]
    [Fact p.Prime] {n m : ℕ} (hm : 1 ≤ m)
    (h : ∀ a b : D,
      ((LinearMap.mulRight ℤ (b ^ m) - LinearMap.mulLeft ℤ (b ^ m)) ^ n) a = 0) :
    IsMulCommutative D := by
  have hp : p.Prime := Fact.out
  refine isMulCommutative_of_pow_mem_center (k := m * p ^ n)
    (Nat.mul_pos hm (Nat.pow_pos hp.pos)) fun b ↦
    Subring.mem_center_iff.mpr fun a ↦ sub_eq_zero.mp ?_
  have hle : n ≤ p ^ n := (Nat.lt_pow_self hp.one_lt).le
  have hpow : ((LinearMap.mulRight ℤ (b ^ m) - LinearMap.mulLeft ℤ (b ^ m)) ^ p ^ n) a = 0 := by
    rw [← Nat.sub_add_cancel hle, pow_add, mul_apply_eq_comp, h a b, map_zero]
  have hfrob := LinearMap.congr_fun (mulRight_sub_mulLeft_pow_expChar_pow p n (b ^ m)) a
  rw [← pow_mul, LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply] at hfrob
  exact hfrob.symm.trans hpow

/-- Every $n$-Engel division ring of prime characteristic $p > 0$ — i.e., one in which the $n$-th
power of the right inner derivation $z \mapsto z b - b z$ vanishes on $D$ for all $b \in D$ — is
multiplicatively commutative. -/
theorem isMulCommutative_of_mulRight_sub_mulLeft_pow_apply_eq_zero (p : ℕ) [CharP D p]
    [Fact p.Prime] {n : ℕ}
    (h : ∀ a b : D, ((LinearMap.mulRight ℤ b - LinearMap.mulLeft ℤ b) ^ n) a = 0) :
    IsMulCommutative D :=
  isMulCommutative_of_mulRight_sub_mulLeft_pow_pow_apply_eq_zero p le_rfl fun a b ↦ by
    simpa only [pow_one] using h a b

/-- Contrapositive of Kaplansky's central-power theorem: in any noncommutative division ring $D$
and for every $k \ge 1$, there exists $x \in D$ such that $x^k \notin \mathrm{Z}(D)$. -/
theorem exists_pow_notMem_center_of_not_isMulCommutative (hD : ¬ IsMulCommutative D) {k : ℕ}
    (hk : 1 ≤ k) : ∃ x : D, x ^ k ∉ Subring.center D := by
  by_contra hall
  push Not at hall
  exact hD (isMulCommutative_of_pow_mem_center hk hall)

/-- `Subfield.center` contrapositive of Kaplansky's central-power theorem: in any noncommutative
division ring $D$ and for every $k \ge 1$, there exists $x \in D$ with
$x^k \notin \mathrm{Z}(D)$. -/
theorem exists_pow_notMem_subfieldCenter_of_not_isMulCommutative (hD : ¬ IsMulCommutative D)
    {k : ℕ} (hk : 1 ≤ k) : ∃ x : D, x ^ k ∉ Subfield.center D :=
  exists_pow_notMem_center_of_not_isMulCommutative hD hk

/-- Elementwise contrapositive of Kaplansky's central-power theorem: in any noncommutative
division ring $D$ and for every $k \ge 1$, there exist $x, y \in D$ such that $x^k$ and $y$ do
not commute. -/
theorem exists_not_commute_pow_of_not_isMulCommutative (hD : ¬ IsMulCommutative D) {k : ℕ}
    (hk : 1 ≤ k) : ∃ x y : D, ¬ Commute (x ^ k) y := by
  by_contra hall
  push Not at hall
  exact hD (isMulCommutative_of_commute_pow hk hall)

end DivisionRing

end KaplanskyCentralPowerTheorem

section ExplicitDivisionRingWitnesses

namespace DivisionRing

/-- The real quaternion division ring `Quaternion ℝ` has characteristic zero. -/
theorem charZero_quaternion_real : CharZero (Quaternion ℝ) :=
  ⟨fun _ _ h ↦ Nat.cast_injective (R := ℝ) (by simpa using congrArg QuaternionAlgebra.re h)⟩

/-- The real quaternion division ring `Quaternion ℝ` is not multiplicatively commutative. -/
theorem not_isMulCommutative_quaternion_real : ¬ IsMulCommutative (Quaternion ℝ) := by
  intro h
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  have hij := congrArg QuaternionAlgebra.imK (isMulCommutative_iff.mp h qi qj)
  norm_num [qi, qj] at hij

/-- For every $k \ge 1$, not every $k$-th power in `Quaternion ℝ` lies in the center. -/
theorem not_forall_pow_mem_center_quaternion_real {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∀ x : Quaternion ℝ, x ^ k ∈ Subring.center (Quaternion ℝ) :=
  mt (isMulCommutative_of_pow_mem_center hk) not_isMulCommutative_quaternion_real

/-- For every $k \ge 1$, `Quaternion ℝ` admits a nonzero element $x$ with $x^k \ne 1$. -/
theorem exists_ne_zero_pow_ne_one_quaternion_real {k : ℕ} (hk : 1 ≤ k) :
    ∃ x : Quaternion ℝ, x ≠ 0 ∧ x ^ k ≠ 1 :=
  exists_ne_zero_pow_ne_one_of_not_isMulCommutative not_isMulCommutative_quaternion_real hk

/-- The division ring `ℚ` of rational numbers is multiplicatively commutative. -/
theorem isMulCommutative_rat : IsMulCommutative ℚ := inferInstance

/-- For every $k \in \mathbb{N}$ and $x \in \mathbb{Q}$, $x^k$ belongs to `Subring.center ℚ`. -/
theorem pow_mem_center_rat (k : ℕ) (x : ℚ) : x ^ k ∈ Subring.center ℚ :=
  Subring.mem_center_iff.mpr fun y ↦ mul_comm y (x ^ k)

/-- The finite division ring `ZMod 2` is multiplicatively commutative. -/
theorem isMulCommutative_zmod_two : IsMulCommutative (ZMod 2) := inferInstance

/-- Every nonzero element $x$ of the nontrivial division ring `ZMod 2` satisfies $x^1 = 1$,
witnessing non-vacuity of bounded-exponent hypotheses on division rings. -/
theorem pow_one_eq_one_zmod_two (x : ZMod 2) (hx : x ≠ 0) : x ^ 1 = 1 := by
  fin_cases x
  · exact False.elim (hx rfl)
  · rfl

end DivisionRing

end ExplicitDivisionRingWitnesses
