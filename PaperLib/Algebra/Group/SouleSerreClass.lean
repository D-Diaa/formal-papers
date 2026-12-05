module

public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.AlgebraicTopology.SerreClass.PowerTorsion

import PaperLib.Algebra.Group.ToddDenominator
import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Soulé's Bounded-Torsion Serre Subcategory and Base-Change Equivalences

This module develops Soulé's bounded-torsion Serre subcategories $\mathcal{S}_n$ of additive
commutative groups, bridges the low-index regime $n \le 3$ to
`AddCommGrpCat.isKilledBySomePower 2` from `TauCeti.AlgebraicTopology.SerreClass.PowerTorsion`, and
establishes Serre quotient localization and scalar-extension equivalences:

1. *Soulé's Bounded-Torsion Class $\mathcal{S}_n$*: `AddCommGroup.IsInSouleSerreClass`, positive
   annihilators, exactness/product closure, `AddCommGrpCat.souleSerreClass n =
   AddCommGrpCat.isKilledBySomePower 2` for $n \le 3$, and `IsSerreClass`.
2. *Morphisms and Zigzag Equivalences*: `AddCommGroup.IsModSouleSerreHom`,
   `AddCommGroup.IsModSouleSerreEquiv`, and Serre quotient localization characterizations.
3. *Scalar Extension and Witnesses*: $A$-linear equivalences $A \otimes_{\mathbb{Z}} G \simeq_A
   A \otimes_{\mathbb{Z}} H$ inverting $2$, $(n - 1)!$, or $(2d)!$, plus `ZMod 4`, `ZMod 3`,
   `ZMod 2`, `ℤ`, and `PUnit` witnesses.

## Main declarations

- `AddCommGroup.IsInSouleSerreClass`, `AddCommGroup.isInSouleSerreClass_iff_exists_pos_nat`,
  `AddCommGroup.isInSouleSerreClass_iff_exists_two_pow_of_le_three`,
  `AddCommGroup.isInSouleSerreClass_iff_of_shortExact`
- `AddCommGrpCat.souleSerreClass`,
  `AddCommGrpCat.souleSerreClass_eq_isKilledBySomePower_two_of_le_three`,
  `AddCommGrpCat.instIsSerreClassSouleSerreClass`,
  `AddCommGrpCat.isoModSerre_souleSerreClass_iff`
- `AddCommGroup.IsModSouleSerreHom`, `AddCommGroup.IsModSouleSerreEquiv`,
  `AddCommGroup.isModSouleSerreEquiv_iff_nonempty_iso_serreLocalization`
- `AddCommGroup.bijective_baseChange_of_annihilator_units`,
  `AddCommGroup.IsModSouleSerreHom.baseChangeEquivOfLeTwo`,
  `AddCommGroup.IsModSouleSerreHom.baseChangeEquivOfThreeLe`,
  `AddCommGroup.IsModSouleSerreHom.baseChangeEquivOfTwoMulFactorial`,
  `AddCommGroup.IsModSouleSerreEquiv.nonempty_baseChangeEquiv_away_two`,
  `AddCommGroup.IsModSouleSerreEquiv.nonempty_baseChangeEquiv_away_pred_factorial`,
  `AddCommGroup.IsModSouleSerreEquiv.nonempty_baseChangeEquiv_of_two_mul_factorial`
- `AddCommGroup.not_isModSouleSerreEquiv_int_zmod_two`,
  `AddCommGroup.not_isModSouleSerreEquiv_int_punit`
-/

@[expose] public section

universe u v

namespace AddCommGroup

section SouleSerreClass

/-- For $n \in \mathbb{N}$ and an additive commutative group $G$,
`AddCommGroup.IsInSouleSerreClass n G` holds if there exists an integer $m \in \mathbb{Z}$
annihilating $G$ ($m \cdot x = 0$ for all $x \in G$) every prime divisor $p \in \mathbb{N}$ of
which satisfies $p = 2$ or $p < n$. -/
def IsInSouleSerreClass (n : ℕ) (G : Type*) [AddCommGroup G] : Prop :=
  ∃ m : ℤ, (∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → p = 2 ∨ p < n) ∧ ∀ x : G, m • x = 0

/-- Definitional characterization of `AddCommGroup.IsInSouleSerreClass n G` via an annihilator
$m \in \mathbb{Z}$ whose prime divisors satisfy $p = 2$ or $p < n$. -/
@[grind =]
theorem isInSouleSerreClass_iff {n : ℕ} {G : Type*} [AddCommGroup G] :
    IsInSouleSerreClass n G ↔
      ∃ m : ℤ, (∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → p = 2 ∨ p < n) ∧ ∀ x : G, m • x = 0 :=
  Iff.rfl

private lemma int_ne_zero_of_prime_dvd_bound {n : ℕ} {m : ℤ}
    (hm : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → p = 2 ∨ p < n) : m ≠ 0 := by
  rintro rfl
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max 3 n)
  rcases hm p hp (dvd_zero (p : ℤ)) with rfl | hlt <;> omega

/-- Positive-natural-exponent characterization: `AddCommGroup.IsInSouleSerreClass n G` holds if and
only if there exists $m > 0$ in $\mathbb{N}$ annihilating $G$ whose prime divisors satisfy
$p = 2$ or $p < n$. -/
theorem isInSouleSerreClass_iff_exists_pos_nat {n : ℕ} {G : Type*} [AddCommGroup G] :
    IsInSouleSerreClass n G ↔
      ∃ m : ℕ, 0 < m ∧ (∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p < n) ∧ ∀ x : G, m • x = 0 := by
  constructor
  · rintro ⟨m, hpr, hann⟩
    have hm0 : m ≠ 0 := int_ne_zero_of_prime_dvd_bound hpr
    refine ⟨m.natAbs, Int.natAbs_pos.mpr hm0,
      fun p hp hdvd ↦ hpr p hp (Int.natCast_dvd.mpr hdvd), fun x ↦ ?_⟩
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq m with h | h
    · rw [show (m.natAbs : ℤ) = m from h.symm, hann x]
    · rw [show (m.natAbs : ℤ) = -m by omega, neg_zsmul, hann x, neg_zero]
  · rintro ⟨m, _, hpr, hann⟩
    refine ⟨(m : ℤ), fun p hp hdvd ↦ hpr p hp (Int.ofNat_dvd.mp hdvd), fun x ↦ ?_⟩
    rw [natCast_zsmul, hann x]

/-- Every subsingleton additive commutative group belongs to $\mathcal{S}_n$. -/
theorem isInSouleSerreClass_of_subsingleton (n : ℕ) (G : Type*) [AddCommGroup G]
    [Subsingleton G] : IsInSouleSerreClass n G :=
  ⟨1, fun _ hp hdvd ↦ False.elim (hp.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd))),
    fun _ ↦ Subsingleton.elim _ _⟩

/-- Monotonicity of $\mathcal{S}_n$ in the prime bound $n$. -/
theorem IsInSouleSerreClass.mono {n₁ n₂ : ℕ} {G : Type*} [AddCommGroup G] (h : n₁ ≤ n₂)
    (hG : IsInSouleSerreClass n₁ G) : IsInSouleSerreClass n₂ G := by
  rcases hG with ⟨m, hpr, hann⟩
  exact ⟨m, fun p hp hdvd ↦ (hpr p hp hdvd).imp id fun hlt ↦ lt_of_lt_of_le hlt h, hann⟩

/-- For $n \le 3$, $\mathcal{S}_n$ coincides with the class $\mathcal{S}_0$. -/
theorem isInSouleSerreClass_iff_zero_of_le_three {n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : n ≤ 3) : IsInSouleSerreClass n G ↔ IsInSouleSerreClass 0 G := by
  refine ⟨fun ⟨m, hpr, hann⟩ ↦ ⟨m, fun p hp hdvd ↦ ?_, hann⟩, fun h ↦ h.mono (Nat.zero_le n)⟩
  rcases hpr p hp hdvd with rfl | hlt
  · exact Or.inl rfl
  · have := hp.two_le; exact Or.inl (by omega)

private lemma exists_eq_two_pow_of_prime_dvd_eq_two :
    ∀ {m : ℕ}, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p = 2) → ∃ k : ℕ, m = 2 ^ k := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hpr
    by_cases hm1 : m = 1
    · exact ⟨0, by rw [hm1, pow_zero]⟩
    · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hm1
      rw [hpr p hp hdvd] at hdvd
      rcases hdvd with ⟨q, rfl⟩
      obtain ⟨k, rfl⟩ := ih q (by omega) (by omega) fun r hr hrdvd ↦
        hpr r hr (dvd_mul_of_dvd_right hrdvd 2)
      exact ⟨k + 1, by rw [pow_succ']⟩

/-- For $n \le 3$, an additive commutative group $G$ belongs to $\mathcal{S}_n$ if and only if $G$
is annihilated by $2^k$ for some $k \in \mathbb{N}$. -/
theorem isInSouleSerreClass_iff_exists_two_pow_of_le_three {n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : n ≤ 3) :
    IsInSouleSerreClass n G ↔ ∃ k : ℕ, ∀ x : G, ((2 : ℤ) ^ k) • x = 0 := by
  rw [isInSouleSerreClass_iff_exists_pos_nat]
  constructor
  · rintro ⟨m, hmpos, hpr, hann⟩
    have h2 : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 := fun p hp hdvd ↦ by
      rcases hpr p hp hdvd with rfl | hlt
      · rfl
      · have := hp.two_le; omega
    obtain ⟨k, rfl⟩ := exists_eq_two_pow_of_prime_dvd_eq_two hmpos h2
    refine ⟨k, fun x ↦ ?_⟩
    rw [show ((2 : ℤ) ^ k) = ((2 ^ k : ℕ) : ℤ) from (Nat.cast_pow 2 k).symm, natCast_zsmul, hann x]
  · rintro ⟨k, hk⟩
    refine ⟨2 ^ k, Nat.pos_of_ne_zero (pow_ne_zero k (by decide)), fun p hp hdvd ↦ ?_, fun x ↦ ?_⟩
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))
    · rw [← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat]
      exact hk x

/-- Closure of $\mathcal{S}_n$ under injective homomorphisms. -/
theorem IsInSouleSerreClass.of_injective {n : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (hf : Function.Injective f) (hH : IsInSouleSerreClass n H) :
    IsInSouleSerreClass n G := by
  rcases hH with ⟨m, hpr, hann⟩
  exact ⟨m, hpr, fun x ↦ hf (by rw [map_zsmul, hann (f x), map_zero])⟩

/-- Closure of $\mathcal{S}_n$ under surjective homomorphisms. -/
theorem IsInSouleSerreClass.of_surjective {n : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (hf : Function.Surjective f) (hG : IsInSouleSerreClass n G) :
    IsInSouleSerreClass n H := by
  rcases hG with ⟨m, hpr, hann⟩
  refine ⟨m, hpr, fun y ↦ ?_⟩
  rcases hf y with ⟨x, rfl⟩
  rw [← map_zsmul, hann x, map_zero]

/-- Closure of $\mathcal{S}_n$ under additive equivalences. -/
theorem IsInSouleSerreClass.congr {n : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) : IsInSouleSerreClass n G ↔ IsInSouleSerreClass n H :=
  ⟨IsInSouleSerreClass.of_surjective e.toAddMonoidHom e.surjective,
    IsInSouleSerreClass.of_injective e.toAddMonoidHom e.injective⟩

/-- Every additive subgroup of a group in $\mathcal{S}_n$ belongs to $\mathcal{S}_n$. -/
theorem IsInSouleSerreClass.subgroup {n : ℕ} {G : Type*} [AddCommGroup G]
    (hG : IsInSouleSerreClass n G) (K : AddSubgroup G) : IsInSouleSerreClass n K :=
  hG.of_injective K.subtype K.subtype_injective

/-- Every quotient additive group of a group in $\mathcal{S}_n$ belongs to $\mathcal{S}_n$. -/
theorem IsInSouleSerreClass.quotient {n : ℕ} {G : Type*} [AddCommGroup G]
    (hG : IsInSouleSerreClass n G) (K : AddSubgroup G) : IsInSouleSerreClass n (G ⧸ K) :=
  hG.of_surjective (QuotientAddGroup.mk' K) (QuotientAddGroup.mk'_surjective K)

/-- Closure of $\mathcal{S}_n$ under exact sequences $G_1 \xrightarrow{f} G_2 \xrightarrow{g} G_3$
with $G_1, G_3 \in \mathcal{S}_n$. -/
theorem IsInSouleSerreClass.of_exact {n : ℕ} {G₁ G₂ G₃ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
    {f : G₁ →+ G₂} {g : G₂ →+ G₃} (hex : Function.Exact f g)
    (h₁ : IsInSouleSerreClass n G₁) (h₃ : IsInSouleSerreClass n G₃) :
    IsInSouleSerreClass n G₂ := by
  rw [isInSouleSerreClass_iff_exists_pos_nat] at h₁ h₃ ⊢
  rcases h₁ with ⟨m₁, hm₁pos, hpr₁, hann₁⟩
  rcases h₃ with ⟨m₃, hm₃pos, hpr₃, hann₃⟩
  refine ⟨m₁ * m₃, Nat.mul_pos hm₁pos hm₃pos, fun p hp hdvd ↦ ?_, fun x ↦ ?_⟩
  · exact (hp.dvd_mul.mp hdvd).elim (hpr₁ p hp) (hpr₃ p hp)
  · rcases (hex (m₃ • x)).mp (by rw [map_nsmul, hann₃ (g x)]) with ⟨y, hy⟩
    rw [mul_nsmul', ← hy, ← map_nsmul, hann₁ y, map_zero]

/-- Closure of $\mathcal{S}_n$ under binary direct products. -/
theorem IsInSouleSerreClass.prod {n : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (hG : IsInSouleSerreClass n G) (hH : IsInSouleSerreClass n H) :
    IsInSouleSerreClass n (G × H) :=
  IsInSouleSerreClass.of_exact (f := AddMonoidHom.inl G H) (g := AddMonoidHom.snd G H)
    (fun ⟨_, _⟩ ↦ by simp [eq_comm]) hG hH

/-- Closure of $\mathcal{S}_n$ under finite indexed products. -/
theorem IsInSouleSerreClass.pi {n : ℕ} {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] (hG : ∀ i, IsInSouleSerreClass n (G i)) :
    IsInSouleSerreClass n (∀ i, G i) := by
  cases nonempty_fintype ι
  choose m hmpos hmpr hmann using fun i ↦ isInSouleSerreClass_iff_exists_pos_nat.mp (hG i)
  refine isInSouleSerreClass_iff_exists_pos_nat.mpr
    ⟨∏ i : ι, m i, Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hmpos i).ne'),
      fun p hp hdvd ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨i, _, hidvd⟩ := hp.prime.exists_mem_finset_dvd hdvd
    exact hmpr i p hp hidvd
  · ext i
    obtain ⟨k, hk⟩ : m i ∣ ∏ j : ι, m j := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [Pi.smul_apply, Pi.zero_apply, hk, mul_comm, mul_nsmul', hmann i (f i), smul_zero]

/-- Two-out-of-three short-exactness characterization for $\mathcal{S}_n$. -/
theorem isInSouleSerreClass_iff_of_shortExact {n : ℕ} {G₁ G₂ G₃ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
    {f : G₁ →+ G₂} {g : G₂ →+ G₃} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) :
    IsInSouleSerreClass n G₂ ↔ IsInSouleSerreClass n G₁ ∧ IsInSouleSerreClass n G₃ :=
  ⟨fun h₂ ↦ ⟨h₂.of_injective f hf, h₂.of_surjective g hg⟩,
    fun ⟨h₁, h₃⟩ ↦ IsInSouleSerreClass.of_exact hex h₁ h₃⟩
end SouleSerreClass
end AddCommGroup

namespace AddCommGrpCat

/-- Soulé's bounded-torsion Serre class $\mathcal{S}_n$ as an object property on `AddCommGrpCat`. -/
def souleSerreClass (n : ℕ) : CategoryTheory.ObjectProperty AddCommGrpCat.{u} :=
  fun M ↦ AddCommGroup.IsInSouleSerreClass n M

/-- Membership of an object `M` in `AddCommGrpCat.souleSerreClass n` unfolds to
`AddCommGroup.IsInSouleSerreClass n M`. -/
@[simp, grind =]
theorem souleSerreClass_iff (n : ℕ) (M : AddCommGrpCat.{u}) :
    souleSerreClass n M ↔ AddCommGroup.IsInSouleSerreClass n M :=
  Iff.rfl

/-- For $n \le 3$, an object $M$ of `AddCommGrpCat` belongs to `souleSerreClass n` if and only if
it belongs to `TauCeti`'s bounded $2$-primary torsion Serre class `isKilledBySomePower 2`. -/
@[grind =]
theorem souleSerreClass_iff_isKilledBySomePower_two_of_le_three {n : ℕ} (hn : n ≤ 3)
    (M : AddCommGrpCat.{u}) :
    souleSerreClass n M ↔ isKilledBySomePower 2 M := by
  rw [souleSerreClass_iff, AddCommGroup.isInSouleSerreClass_iff_exists_two_pow_of_le_three hn,
    prop_isKilledBySomePower_iff]
  simp only [Nat.cast_ofNat]

/-- Exact equality of object properties: for every $n \le 3$, Soulé's Serre class
`AddCommGrpCat.souleSerreClass n` coincides with `AddCommGrpCat.isKilledBySomePower 2`. -/
theorem souleSerreClass_eq_isKilledBySomePower_two_of_le_three {n : ℕ} (hn : n ≤ 3) :
    souleSerreClass.{u} n = isKilledBySomePower.{u} 2 := by
  ext M
  exact souleSerreClass_iff_isKilledBySomePower_two_of_le_three hn M

/-- At $n = 0$, `AddCommGrpCat.souleSerreClass 0` equals `AddCommGrpCat.isKilledBySomePower 2`. -/
theorem souleSerreClass_zero_eq_isKilledBySomePower_two :
    souleSerreClass.{u} 0 = isKilledBySomePower.{u} 2 :=
  souleSerreClass_eq_isKilledBySomePower_two_of_le_three (by decide)

/-- `AddCommGrpCat.souleSerreClass n` is a Serre class in the abelian category `AddCommGrpCat`. -/
instance instIsSerreClassSouleSerreClass (n : ℕ) :
    (souleSerreClass.{u} n).IsSerreClass where
  exists_zero := ⟨AddCommGrpCat.of PUnit, AddCommGrpCat.isZero_of_subsingleton _,
    AddCommGroup.isInSouleSerreClass_of_subsingleton n PUnit⟩
  prop_of_mono f hf hN :=
    AddCommGroup.IsInSouleSerreClass.of_injective f.hom ((AddCommGrpCat.mono_iff_injective f).1 hf)
      hN
  prop_of_epi f hf hM :=
    AddCommGroup.IsInSouleSerreClass.of_surjective f.hom ((AddCommGrpCat.epi_iff_surjective f).1 hf)
      hM
  prop_X₂_of_shortExact {S} hS h₁ h₃ :=
    AddCommGroup.IsInSouleSerreClass.of_exact (S.ab_exact_iff_function_exact.mp hS.exact) h₁ h₃

end AddCommGrpCat

namespace AddCommGroup

section ModuloSouleSerre

open CategoryTheory Limits TensorProduct

/-- A group homomorphism $f : G \to+ H$ between additive commutative groups is an isomorphism
modulo Soulé's Serre class $\mathcal{S}_n$ if both $\ker(f)$ and $H / \mathrm{im}(f)$ belong to
$\mathcal{S}_n$. -/
def IsModSouleSerreHom (n : ℕ) {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) : Prop :=
  IsInSouleSerreClass n f.ker ∧ IsInSouleSerreClass n (H ⧸ f.range)

/-- Definitional characterization of `AddCommGroup.IsModSouleSerreHom n f` via membership of
`f.ker` and `H ⧸ f.range` in `AddCommGroup.IsInSouleSerreClass n`. -/
@[grind =]
theorem isModSouleSerreHom_iff {n : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {f : G →+ H} :
    IsModSouleSerreHom n f ↔
      IsInSouleSerreClass n f.ker ∧ IsInSouleSerreClass n (H ⧸ f.range) :=
  Iff.rfl

/-- Two additive commutative groups $G$ and $H$ are equivalent modulo Soulé's Serre class
$\mathcal{S}_n$ if there exist an additive commutative group $K$ and group homomorphisms
$f : G \to+ K$, $g : H \to+ K$ that are both isomorphisms modulo $\mathcal{S}_n$. -/
def IsModSouleSerreEquiv (n : ℕ) (G : Type u) (H : Type v)
    [AddCommGroup G] [AddCommGroup H] : Prop :=
  ∃ (K : Type (max u v)) (_ : AddCommGroup K) (f : G →+ K) (g : H →+ K),
    IsModSouleSerreHom n f ∧ IsModSouleSerreHom n g

/-- Definitional characterization of `AddCommGroup.IsModSouleSerreEquiv n G H` as a cospan of
isomorphisms modulo Soulé's Serre class $\mathcal{S}_n$. -/
@[grind =]
theorem isModSouleSerreEquiv_iff {n : ℕ} {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] :
    IsModSouleSerreEquiv n G H ↔
      ∃ (K : Type (max u v)) (_ : AddCommGroup K) (f : G →+ K) (g : H →+ K),
        IsModSouleSerreHom n f ∧ IsModSouleSerreHom n g :=
  Iff.rfl

/-- Characterization of `CategoryTheory.ObjectProperty.isoModSerre` for
`AddCommGrpCat.souleSerreClass n` in terms of `AddCommGroup.IsModSouleSerreHom`. -/
theorem _root_.AddCommGrpCat.isoModSerre_souleSerreClass_iff {n : ℕ} {M N : AddCommGrpCat.{u}}
    (f : M ⟶ N) :
    (AddCommGrpCat.souleSerreClass.{u} n).isoModSerre f ↔ IsModSouleSerreHom n f.hom := by
  rw [ObjectProperty.isoModSerre_iff, ObjectProperty.monoModSerre_iff,
    ObjectProperty.epiModSerre_iff, isModSouleSerreHom_iff]
  have eKer : kernel f ≅ AddCommGrpCat.of f.hom.ker :=
    limit.isoLimitCone ⟨_, AddCommGrpCat.kernelIsLimit f⟩
  have eCoker : cokernel f ≅ AddCommGrpCat.of (N ⧸ f.hom.range) :=
    colimit.isoColimitCocone ⟨_, AddCommGrpCat.cokernelIsColimit f⟩
  exact and_congr
    ((AddCommGrpCat.souleSerreClass.{u} n).prop_iff_of_iso eKer)
    ((AddCommGrpCat.souleSerreClass.{u} n).prop_iff_of_iso eCoker)

/-- Two objects $M, N$ in `AddCommGrpCat` are isomorphic in a Serre quotient localization category
for $\mathcal{S}_n$ if and only if their underlying abelian groups satisfy
`AddCommGroup.IsModSouleSerreEquiv n M N`. -/
theorem isModSouleSerreEquiv_iff_nonempty_iso_serreLocalization {n : ℕ}
    {D : Type*} [Category* D]
    (L : AddCommGrpCat.{u} ⥤ D)
    [L.IsLocalization (AddCommGrpCat.souleSerreClass.{u} n).isoModSerre]
    (M N : AddCommGrpCat.{u}) :
    IsModSouleSerreEquiv n M N ↔ Nonempty (L.obj M ≅ L.obj N) := by
  let P := AddCommGrpCat.souleSerreClass.{u} n
  let := Localization.preadditive L P.isoModSerre
  have := Localization.functor_additive L P.isoModSerre
  constructor
  · rintro ⟨K, hK, f, g, hf, hg⟩
    let KObj : AddCommGrpCat.{u} := @AddCommGrpCat.of K hK
    let fHom : M ⟶ KObj := AddCommGrpCat.ofHom f
    let gHom : N ⟶ KObj := AddCommGrpCat.ofHom g
    have hfIso : IsIso (L.map fHom) :=
      (ObjectProperty.SerreClassLocalization.isIso_map_iff L P fHom).mpr
        ((AddCommGrpCat.isoModSerre_souleSerreClass_iff fHom).mpr hf)
    have hgIso : IsIso (L.map gHom) :=
      (ObjectProperty.SerreClassLocalization.isIso_map_iff L P gHom).mpr
        ((AddCommGrpCat.isoModSerre_souleSerreClass_iff gHom).mpr hg)
    exact ⟨asIso (L.map fHom) ≪≫ (asIso (L.map gHom)).symm⟩
  · rintro ⟨e⟩
    obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction L P.isoModSerre e.hom
    have hfIso : IsIso (L.map φ.f) := by
      rw [show L.map φ.f = e.hom ≫ L.map φ.s by
        rw [hφ, MorphismProperty.LeftFraction.map_comp_map_s]]
      infer_instance
    have hfP : P.isoModSerre φ.f :=
      (ObjectProperty.SerreClassLocalization.isIso_map_iff L P φ.f).mp hfIso
    exact ⟨φ.Y', inferInstance, φ.f.hom, φ.s.hom,
      (AddCommGrpCat.isoModSerre_souleSerreClass_iff φ.f).mp hfP,
      (AddCommGrpCat.isoModSerre_souleSerreClass_iff φ.s).mp φ.hs⟩

/-- If $f : G \to+ H$ has kernel annihilated by $m_1 \in \mathbb{Z}$ and cokernel annihilated by
$m_2 \in \mathbb{Z}$, and both $(m_1 : A)$ and $(m_2 : A)$ are units in a commutative ring $A$,
then the base-changed $A$-linear map $A \otimes_{\mathbb{Z}} G \to A \otimes_{\mathbb{Z}} H$ is
bijective. -/
theorem bijective_baseChange_of_annihilator_units
    {A : Type*} [CommRing A] {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    {m₁ m₂ : ℤ} (hm₁ : IsUnit (m₁ : A)) (hm₂ : IsUnit (m₂ : A))
    (hker : ∀ x : f.ker, m₁ • x = 0) (hcoker : ∀ y : H ⧸ f.range, m₂ • y = 0) :
    Function.Bijective (f.toIntLinearMap.baseChange A) := by
  classical
  obtain ⟨u₁, hu₁⟩ := hm₁
  obtain ⟨u₂, hu₂⟩ := hm₂
  have hex : ∀ y : H, ∃ x : G, f x = m₂ • y := fun y ↦
    (QuotientAddGroup.eq_zero_iff (N := f.range) (m₂ • y)).mp
      (show QuotientAddGroup.mk' f.range (m₂ • y) = 0 by
        rw [map_zsmul]; exact hcoker (QuotientAddGroup.mk' f.range y))
  choose s hs using hex
  let ψ : A →ₗ[ℤ] H →ₗ[ℤ] A ⊗[ℤ] G :=
    { toFun := fun a ↦
        { toFun := fun y ↦ (a * ↑(u₁ * u₂)⁻¹) ⊗ₜ[ℤ] (m₁ • s y)
          map_add' := fun y₁ y₂ ↦ by
            have hdiff : s (y₁ + y₂) - (s y₁ + s y₂) ∈ f.ker := by
              rw [AddMonoidHom.mem_ker, map_sub, map_add, hs, hs, hs, smul_add, sub_self]
            have h0 : m₁ • (s (y₁ + y₂) - (s y₁ + s y₂)) = 0 :=
              congr_arg Subtype.val (hker ⟨_, hdiff⟩)
            rw [smul_sub, sub_eq_zero] at h0
            rw [h0, smul_add, tmul_add]
          map_smul' := fun z y ↦ by
            have hdiff : s (z • y) - z • s y ∈ f.ker := by
              rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, hs, hs, smul_comm m₂ z y, sub_self]
            have h0 : m₁ • (s (z • y) - z • s y) = 0 :=
              congr_arg Subtype.val (hker ⟨_, hdiff⟩)
            rw [smul_sub, sub_eq_zero] at h0
            simp [h0, smul_comm m₁ z (s y), tmul_smul] }
      map_add' := fun a₁ a₂ ↦ by ext y; simp [add_mul, add_tmul]
      map_smul' := fun z a ↦ by
        ext y
        change ((z • a) * ↑(u₁ * u₂)⁻¹) ⊗ₜ[ℤ] (m₁ • s y) =
          z • ((a * ↑(u₁ * u₂)⁻¹) ⊗ₜ[ℤ] (m₁ • s y))
        rw [smul_mul_assoc, smul_tmul'] }
  refine Function.bijective_iff_has_inverse.mpr ⟨TensorProduct.lift ψ, fun w ↦ ?_, fun z ↦ ?_⟩
  · refine TensorProduct.inductionOn w (fun a x ↦ ?_) (fun u v hu hv ↦ by simp [hu, hv])
    have hdiff : s (f x) - m₂ • x ∈ f.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hs (f x), map_zsmul, sub_self]
    have h0 : m₁ • (s (f x) - m₂ • x) = 0 := congr_arg Subtype.val (hker ⟨_, hdiff⟩)
    rw [smul_sub, sub_eq_zero] at h0
    change (a * ↑(u₁ * u₂)⁻¹) ⊗ₜ[ℤ] (m₁ • s (f x)) = a ⊗ₜ[ℤ] x
    rw [h0, ← mul_smul]
    calc (a * ↑(u₁ * u₂)⁻¹) ⊗ₜ[ℤ] ((m₁ * m₂) • x)
        = ((a * ↑(u₁ * u₂)⁻¹) * ((m₁ * m₂ : ℤ) : A)) ⊗ₜ[ℤ] x := by
          rw [← smul_tmul, zsmul_eq_mul, mul_comm ((m₁ * m₂ : ℤ) : A)]
      _ = a ⊗ₜ[ℤ] x := by simp [Int.cast_mul, ← hu₁, ← hu₂, mul_assoc]
  · refine TensorProduct.inductionOn z (fun a y ↦ ?_) (fun u v hu hv ↦ by simp [hu, hv])
    change (a * ↑(u₁ * u₂)⁻¹) ⊗ₜ[ℤ] (f (m₁ • s y)) = a ⊗ₜ[ℤ] y
    rw [map_zsmul, hs y]
    calc (a * ↑(u₁ * u₂)⁻¹) ⊗ₜ[ℤ] (m₁ • (m₂ • y))
        = ((a * ↑(u₁ * u₂)⁻¹) * ((m₁ * m₂ : ℤ) : A)) ⊗ₜ[ℤ] y := by
          rw [← mul_smul, ← smul_tmul, zsmul_eq_mul, mul_comm ((m₁ * m₂ : ℤ) : A)]
      _ = a ⊗ₜ[ℤ] y := by simp [Int.cast_mul, ← hu₁, ← hu₂, mul_assoc]

private lemma isUnit_annihilator_of_le_two {A : Type*} [CommRing A] (h2 : IsUnit (2 : A))
    {n m : ℕ} (hn : n ≤ 2) (hm : 0 < m)
    (hpr : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p < n) : IsUnit ((m : ℤ) : A) := by
  rw [Int.cast_natCast]
  refine Nat.isUnit_cast_of_prime_dvd hm.ne' fun p hp hdvd ↦ ?_
  rcases hpr p hp hdvd with rfl | hlt
  · exact h2
  · have := hp.two_le; omega

private lemma isUnit_annihilator_of_three_le {A : Type*} [CommRing A] {n m : ℕ} (hn : 3 ≤ n)
    (hfac : IsUnit (((n - 1).factorial : ℕ) : A)) (hm : 0 < m)
    (hpr : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p < n) : IsUnit ((m : ℤ) : A) := by
  rw [Int.cast_natCast]
  refine Nat.isUnit_cast_of_prime_dvd hm.ne' fun p hp hdvd ↦ ?_
  have hle : p ≤ n - 1 := by rcases hpr p hp hdvd with rfl | hlt <;> omega
  exact Nat.isUnit_cast_of_dvd_unit (hp.dvd_factorial.mpr hle) hfac

/-- If $f : G \to+ H$ is an isomorphism modulo $\mathcal{S}_n$ with $n \le 2$ and $2$ is a unit in
a commutative ring $A$, then `f.toIntLinearMap.baseChange A` is bijective. -/
theorem IsModSouleSerreHom.bijective_baseChange_of_le_two {A : Type*} [CommRing A]
    (h2 : IsUnit (2 : A)) {n : ℕ} (hn : n ≤ 2)
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] {f : G →+ H} (hf : IsModSouleSerreHom n f) :
    Function.Bijective (f.toIntLinearMap.baseChange A) := by
  rcases isInSouleSerreClass_iff_exists_pos_nat.mp hf.1 with ⟨m₁, hm₁, hpr₁, hann₁⟩
  rcases isInSouleSerreClass_iff_exists_pos_nat.mp hf.2 with ⟨m₂, hm₂, hpr₂, hann₂⟩
  exact bijective_baseChange_of_annihilator_units f
    (isUnit_annihilator_of_le_two h2 hn hm₁ hpr₁) (isUnit_annihilator_of_le_two h2 hn hm₂ hpr₂)
    (fun x ↦ by rw [natCast_zsmul]; exact hann₁ x) (fun y ↦ by rw [natCast_zsmul]; exact hann₂ y)

/-- If $f : G \to+ H$ is an isomorphism modulo $\mathcal{S}_n$ with $3 \le n$ and $((n - 1)! : A)$
is a unit in a commutative ring $A$, then `f.toIntLinearMap.baseChange A` is bijective. -/
theorem IsModSouleSerreHom.bijective_baseChange_of_three_le {A : Type*} [CommRing A]
    {n : ℕ} (hn : 3 ≤ n) (hfac : IsUnit (((n - 1).factorial : ℕ) : A))
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] {f : G →+ H} (hf : IsModSouleSerreHom n f) :
    Function.Bijective (f.toIntLinearMap.baseChange A) := by
  rcases isInSouleSerreClass_iff_exists_pos_nat.mp hf.1 with ⟨m₁, hm₁, hpr₁, hann₁⟩
  rcases isInSouleSerreClass_iff_exists_pos_nat.mp hf.2 with ⟨m₂, hm₂, hpr₂, hann₂⟩
  exact bijective_baseChange_of_annihilator_units f
    (isUnit_annihilator_of_three_le hn hfac hm₁ hpr₁)
    (isUnit_annihilator_of_three_le hn hfac hm₂ hpr₂)
    (fun x ↦ by rw [natCast_zsmul]; exact hann₁ x) (fun y ↦ by rw [natCast_zsmul]; exact hann₂ y)

/-- If $d \ge 1$, $f : G \to+ H$ is an isomorphism modulo $\mathcal{S}_d$, and $((2d)! : A)$ is a
unit in a commutative ring $A$, then `f.toIntLinearMap.baseChange A` is bijective. -/
theorem IsModSouleSerreHom.bijective_baseChange_of_isUnit_two_mul_factorial
    {A : Type*} [CommRing A] {d : ℕ} (hd : 1 ≤ d) (hfac : IsUnit (((2 * d).factorial : ℕ) : A))
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] {f : G →+ H} (hf : IsModSouleSerreHom d f) :
    Function.Bijective (f.toIntLinearMap.baseChange A) := by
  by_cases hd2 : d ≤ 2
  · have h2 : IsUnit (2 : A) := by
      simpa using (Nat.isUnit_factorial_of_le (by omega : 2 ≤ 2 * d) hfac)
    exact hf.bijective_baseChange_of_le_two h2 hd2
  · exact hf.bijective_baseChange_of_three_le (by omega)
      (Nat.isUnit_factorial_of_le (by omega : d - 1 ≤ 2 * d) hfac)

/-- Canonical $A$-linear isomorphism
$A \otimes_{\mathbb{Z}} G \simeq_A A \otimes_{\mathbb{Z}} H$ induced by a morphism $f : G \to+ H$
modulo $\mathcal{S}_n$ ($n \le 2$) when $2$ is invertible in $A$. -/
noncomputable def IsModSouleSerreHom.baseChangeEquivOfLeTwo {A : Type*} [CommRing A]
    (h2 : IsUnit (2 : A)) {n : ℕ} (hn : n ≤ 2)
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] {f : G →+ H} (hf : IsModSouleSerreHom n f) :
    A ⊗[ℤ] G ≃ₗ[A] A ⊗[ℤ] H :=
  LinearEquiv.ofBijective (f.toIntLinearMap.baseChange A)
    (hf.bijective_baseChange_of_le_two h2 hn)

/-- Definitional formula for `IsModSouleSerreHom.baseChangeEquivOfLeTwo` via
`LinearEquiv.ofBijective`. -/
theorem IsModSouleSerreHom.baseChangeEquivOfLeTwo_def {A : Type*} [CommRing A]
    (h2 : IsUnit (2 : A)) {n : ℕ} (hn : n ≤ 2)
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] {f : G →+ H} (hf : IsModSouleSerreHom n f) :
    hf.baseChangeEquivOfLeTwo h2 hn =
      LinearEquiv.ofBijective (f.toIntLinearMap.baseChange A)
        (hf.bijective_baseChange_of_le_two h2 hn) :=
  rfl

/-- Evaluation of `IsModSouleSerreHom.baseChangeEquivOfLeTwo` on a pure tensor $a \otimes g$. -/
@[simp, grind =]
theorem IsModSouleSerreHom.baseChangeEquivOfLeTwo_tmul {A : Type*} [CommRing A]
    (h2 : IsUnit (2 : A)) {n : ℕ} (hn : n ≤ 2)
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] {f : G →+ H}
    (hf : IsModSouleSerreHom n f) (a : A) (g : G) :
    hf.baseChangeEquivOfLeTwo h2 hn (a ⊗ₜ[ℤ] g) = a ⊗ₜ[ℤ] f g :=
  rfl

/-- Canonical $A$-linear isomorphism
$A \otimes_{\mathbb{Z}} G \simeq_A A \otimes_{\mathbb{Z}} H$ induced by a morphism $f : G \to+ H$
modulo $\mathcal{S}_n$ ($n \ge 3$) when $(n - 1)!$ is invertible in $A$. -/
noncomputable def IsModSouleSerreHom.baseChangeEquivOfThreeLe {A : Type*} [CommRing A]
    {n : ℕ} (hn : 3 ≤ n) (hfac : IsUnit (((n - 1).factorial : ℕ) : A))
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] {f : G →+ H} (hf : IsModSouleSerreHom n f) :
    A ⊗[ℤ] G ≃ₗ[A] A ⊗[ℤ] H :=
  LinearEquiv.ofBijective (f.toIntLinearMap.baseChange A)
    (hf.bijective_baseChange_of_three_le hn hfac)

/-- Definitional formula for `IsModSouleSerreHom.baseChangeEquivOfThreeLe` via
`LinearEquiv.ofBijective`. -/
theorem IsModSouleSerreHom.baseChangeEquivOfThreeLe_def {A : Type*} [CommRing A]
    {n : ℕ} (hn : 3 ≤ n) (hfac : IsUnit (((n - 1).factorial : ℕ) : A))
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] {f : G →+ H} (hf : IsModSouleSerreHom n f) :
    hf.baseChangeEquivOfThreeLe hn hfac =
      LinearEquiv.ofBijective (f.toIntLinearMap.baseChange A)
        (hf.bijective_baseChange_of_three_le hn hfac) :=
  rfl

/-- Evaluation of `IsModSouleSerreHom.baseChangeEquivOfThreeLe` on a pure tensor $a \otimes g$. -/
@[simp, grind =]
theorem IsModSouleSerreHom.baseChangeEquivOfThreeLe_tmul {A : Type*} [CommRing A]
    {n : ℕ} (hn : 3 ≤ n) (hfac : IsUnit (((n - 1).factorial : ℕ) : A))
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] {f : G →+ H}
    (hf : IsModSouleSerreHom n f) (a : A) (g : G) :
    hf.baseChangeEquivOfThreeLe hn hfac (a ⊗ₜ[ℤ] g) = a ⊗ₜ[ℤ] f g :=
  rfl

/-- Canonical $A$-linear isomorphism
$A \otimes_{\mathbb{Z}} G \simeq_A A \otimes_{\mathbb{Z}} H$ induced by a morphism $f : G \to+ H$
modulo $\mathcal{S}_d$ ($d \ge 1$) when $(2d)!$ is invertible in $A$. -/
noncomputable def IsModSouleSerreHom.baseChangeEquivOfTwoMulFactorial {A : Type*} [CommRing A]
    {d : ℕ} (hd : 1 ≤ d) (hfac : IsUnit (((2 * d).factorial : ℕ) : A))
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] {f : G →+ H} (hf : IsModSouleSerreHom d f) :
    A ⊗[ℤ] G ≃ₗ[A] A ⊗[ℤ] H :=
  LinearEquiv.ofBijective (f.toIntLinearMap.baseChange A)
    (hf.bijective_baseChange_of_isUnit_two_mul_factorial hd hfac)

/-- Definitional formula for `IsModSouleSerreHom.baseChangeEquivOfTwoMulFactorial` via
`LinearEquiv.ofBijective`. -/
theorem IsModSouleSerreHom.baseChangeEquivOfTwoMulFactorial_def {A : Type*} [CommRing A]
    {d : ℕ} (hd : 1 ≤ d) (hfac : IsUnit (((2 * d).factorial : ℕ) : A))
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] {f : G →+ H} (hf : IsModSouleSerreHom d f) :
    hf.baseChangeEquivOfTwoMulFactorial hd hfac =
      LinearEquiv.ofBijective (f.toIntLinearMap.baseChange A)
        (hf.bijective_baseChange_of_isUnit_two_mul_factorial hd hfac) :=
  rfl

/-- Evaluation of `IsModSouleSerreHom.baseChangeEquivOfTwoMulFactorial` on a pure tensor
$a \otimes g$. -/
@[simp, grind =]
theorem IsModSouleSerreHom.baseChangeEquivOfTwoMulFactorial_tmul {A : Type*} [CommRing A]
    {d : ℕ} (hd : 1 ≤ d) (hfac : IsUnit (((2 * d).factorial : ℕ) : A))
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] {f : G →+ H}
    (hf : IsModSouleSerreHom d f) (a : A) (g : G) :
    hf.baseChangeEquivOfTwoMulFactorial hd hfac (a ⊗ₜ[ℤ] g) = a ⊗ₜ[ℤ] f g :=
  rfl

/-- If $G$ and $H$ are equivalent modulo $\mathcal{S}_n$ with $n \le 2$ and $A$ is any commutative
ring in which $2$ is a unit, then $A \otimes_{\mathbb{Z}} G$ and $A \otimes_{\mathbb{Z}} H$ are
isomorphic $A$-modules. -/
theorem IsModSouleSerreEquiv.nonempty_baseChangeEquiv_of_le_two {A : Type*} [CommRing A]
    (h2 : IsUnit (2 : A)) {n : ℕ} (hn : n ≤ 2)
    {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H]
    (heq : IsModSouleSerreEquiv n G H) :
    Nonempty (A ⊗[ℤ] G ≃ₗ[A] A ⊗[ℤ] H) := by
  rcases heq with ⟨K, hK, f, g, hf, hg⟩
  exact ⟨(hf.baseChangeEquivOfLeTwo h2 hn).trans (hg.baseChangeEquivOfLeTwo h2 hn).symm⟩

/-- If $G$ and $H$ are equivalent modulo $\mathcal{S}_n$ with $n \le 2$ and $A$ is any localization
of $\mathbb{Z}$ away from $2$, then $A \otimes_{\mathbb{Z}} G$ and $A \otimes_{\mathbb{Z}} H$ are
isomorphic $A$-modules. -/
theorem IsModSouleSerreEquiv.nonempty_baseChangeEquiv_away_two (A : Type*) [CommRing A]
    [IsLocalization.Away (2 : ℤ) A] {n : ℕ} (hn : n ≤ 2)
    {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H]
    (heq : IsModSouleSerreEquiv n G H) :
    Nonempty (A ⊗[ℤ] G ≃ₗ[A] A ⊗[ℤ] H) :=
  heq.nonempty_baseChangeEquiv_of_le_two
    (by simpa using IsLocalization.Away.algebraMap_isUnit (S := A) (2 : ℤ)) hn

/-- If $G$ and $H$ are equivalent modulo $\mathcal{S}_n$ with $n \ge 3$ and $A$ is any commutative
ring in which $((n - 1)! : A)$ is a unit, then $A \otimes_{\mathbb{Z}} G$ and
$A \otimes_{\mathbb{Z}} H$ are isomorphic $A$-modules. -/
theorem IsModSouleSerreEquiv.nonempty_baseChangeEquiv_of_three_le {A : Type*} [CommRing A]
    {n : ℕ} (hn : 3 ≤ n) (hfac : IsUnit (((n - 1).factorial : ℕ) : A))
    {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H]
    (heq : IsModSouleSerreEquiv n G H) :
    Nonempty (A ⊗[ℤ] G ≃ₗ[A] A ⊗[ℤ] H) := by
  rcases heq with ⟨K, hK, f, g, hf, hg⟩
  exact ⟨(hf.baseChangeEquivOfThreeLe hn hfac).trans (hg.baseChangeEquivOfThreeLe hn hfac).symm⟩

/-- If $G$ and $H$ are equivalent modulo $\mathcal{S}_n$ with $n \ge 3$ and $A$ is any localization
of $\mathbb{Z}$ away from $((n - 1)! : \mathbb{Z})$, then $A \otimes_{\mathbb{Z}} G$ and
$A \otimes_{\mathbb{Z}} H$ are isomorphic $A$-modules. -/
theorem IsModSouleSerreEquiv.nonempty_baseChangeEquiv_away_pred_factorial (A : Type*) [CommRing A]
    {n : ℕ} (hn : 3 ≤ n) [IsLocalization.Away (((n - 1).factorial : ℕ) : ℤ) A]
    {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H]
    (heq : IsModSouleSerreEquiv n G H) :
    Nonempty (A ⊗[ℤ] G ≃ₗ[A] A ⊗[ℤ] H) :=
  heq.nonempty_baseChangeEquiv_of_three_le hn
    (by simpa using IsLocalization.Away.algebraMap_isUnit (S := A) (((n - 1).factorial : ℕ) : ℤ))

/-- Unified base-change isomorphism: if $d \ge 1$, $G$ and $H$ are equivalent modulo
$\mathcal{S}_d$, and $((2d)! : A)$ is a unit in a commutative ring $A$, then
$A \otimes_{\mathbb{Z}} G$ and $A \otimes_{\mathbb{Z}} H$ are isomorphic $A$-modules. -/
theorem IsModSouleSerreEquiv.nonempty_baseChangeEquiv_of_two_mul_factorial {A : Type*} [CommRing A]
    {d : ℕ} (hd : 1 ≤ d) (hfac : IsUnit (((2 * d).factorial : ℕ) : A))
    {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H]
    (heq : IsModSouleSerreEquiv d G H) :
    Nonempty (A ⊗[ℤ] G ≃ₗ[A] A ⊗[ℤ] H) := by
  rcases heq with ⟨K, hK, f, g, hf, hg⟩
  exact ⟨(hf.baseChangeEquivOfTwoMulFactorial hd hfac).trans
    (hg.baseChangeEquivOfTwoMulFactorial hd hfac).symm⟩
end ModuloSouleSerre

section EquivalenceAndWitnesses

open TensorProduct

/-- Every bijective additive homomorphism $f : G \to+ H$ is an isomorphism modulo
$\mathcal{S}_n$. -/
theorem IsModSouleSerreHom.of_bijective (n : ℕ) {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {f : G →+ H} (hf : Function.Bijective f) : IsModSouleSerreHom n f := by
  have hker : Subsingleton f.ker := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (hf.1 (hx.trans hy.symm))⟩
  have hcoker : Subsingleton (H ⧸ f.range) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective f.range a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective f.range b
    obtain ⟨g₁, rfl⟩ := hf.2 x
    obtain ⟨g₂, rfl⟩ := hf.2 y
    exact ((QuotientAddGroup.eq_zero_iff (N := f.range) (f g₁)).mpr ⟨g₁, rfl⟩).trans
      ((QuotientAddGroup.eq_zero_iff (N := f.range) (f g₂)).mpr ⟨g₂, rfl⟩).symm
  exact ⟨isInSouleSerreClass_of_subsingleton n f.ker,
    isInSouleSerreClass_of_subsingleton n (H ⧸ f.range)⟩

/-- The identity homomorphism on any additive commutative group $G$ is an isomorphism modulo
$\mathcal{S}_n$. -/
@[simp]
theorem isModSouleSerreHom_id (n : ℕ) (G : Type*) [AddCommGroup G] :
    IsModSouleSerreHom n (AddMonoidHom.id G) :=
  IsModSouleSerreHom.of_bijective n Function.bijective_id

/-- Equivalence modulo $\mathcal{S}_n$ is reflexive. -/
theorem IsModSouleSerreEquiv.refl (n : ℕ) (G : Type u) [AddCommGroup G] :
    IsModSouleSerreEquiv n G G :=
  ⟨G, inferInstance, AddMonoidHom.id G, AddMonoidHom.id G,
    isModSouleSerreHom_id n G, isModSouleSerreHom_id n G⟩

private lemma isModSouleSerreHom_comp_addEquiv {n : ℕ} {X K K' : Type*}
    [AddCommGroup X] [AddCommGroup K] [AddCommGroup K']
    (e : K ≃+ K') {φ : X →+ K} (hφ : IsModSouleSerreHom n φ) :
    IsModSouleSerreHom n (e.toAddMonoidHom.comp φ) := by
  have hker : (e.toAddMonoidHom.comp φ).ker = φ.ker := by ext x; simp [AddMonoidHom.mem_ker]
  refine ⟨hker ▸ hφ.1, ?_⟩
  have eq_q : (K ⧸ φ.range) ≃+ (K' ⧸ (e.toAddMonoidHom.comp φ).range) :=
    (QuotientAddGroup.congr φ.range (AddSubgroup.map e.toAddMonoidHom φ.range) e rfl).trans
      (QuotientAddGroup.quotientAddEquivOfEq (by ext y; simp))
  exact (IsInSouleSerreClass.congr eq_q).mp hφ.2

/-- Equivalence modulo $\mathcal{S}_n$ is symmetric. -/
theorem IsModSouleSerreEquiv.symm {n : ℕ} {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (h : IsModSouleSerreEquiv n G H) :
    IsModSouleSerreEquiv n H G := by
  rcases h with ⟨K, hK, f, g, hf, hg⟩
  let _ : AddCommGroup K := hK
  let e : K ≃+ ULift.{max v u} K := AddEquiv.ulift.symm
  exact ⟨ULift.{max v u} K, inferInstance, e.toAddMonoidHom.comp g, e.toAddMonoidHom.comp f,
    isModSouleSerreHom_comp_addEquiv e hg, isModSouleSerreHom_comp_addEquiv e hf⟩

/-- Any homomorphism $f : G \to+ H$ that is an isomorphism modulo $\mathcal{S}_n$ induces
`AddCommGroup.IsModSouleSerreEquiv n G H` when $G$ and $H$ lie in the same universe. -/
theorem IsModSouleSerreHom.to_equiv {n : ℕ} {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {f : G →+ H} (hf : IsModSouleSerreHom n f) : IsModSouleSerreEquiv n G H :=
  ⟨H, inferInstance, f, AddMonoidHom.id H, hf, isModSouleSerreHom_id n H⟩

/-- Monotonicity of `AddCommGroup.IsModSouleSerreHom` in the prime bound $n$. -/
theorem IsModSouleSerreHom.mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] {f : G →+ H} (hf : IsModSouleSerreHom n₁ f) :
    IsModSouleSerreHom n₂ f :=
  ⟨hf.1.mono h, hf.2.mono h⟩

/-- Monotonicity of `AddCommGroup.IsModSouleSerreEquiv` in the prime bound $n$. -/
theorem IsModSouleSerreEquiv.mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (heq : IsModSouleSerreEquiv n₁ G H) :
    IsModSouleSerreEquiv n₂ G H := by
  rcases heq with ⟨K, hK, f, g, hf, hg⟩
  exact ⟨K, hK, f, g, hf.mono h, hg.mono h⟩

/-- Equivalence modulo $\mathcal{S}_n$ on objects in the same universe is transitive. -/
theorem IsModSouleSerreEquiv.trans {n : ℕ} {G₁ G₂ G₃ : Type u}
    [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
    (h₁₂ : IsModSouleSerreEquiv n G₁ G₂) (h₂₃ : IsModSouleSerreEquiv n G₂ G₃) :
    IsModSouleSerreEquiv n G₁ G₃ := by
  let L := (AddCommGrpCat.souleSerreClass.{u} n).isoModSerre.Q
  rw [isModSouleSerreEquiv_iff_nonempty_iso_serreLocalization L (AddCommGrpCat.of G₁)
    (AddCommGrpCat.of G₂)] at h₁₂
  rw [isModSouleSerreEquiv_iff_nonempty_iso_serreLocalization L (AddCommGrpCat.of G₂)
    (AddCommGrpCat.of G₃)] at h₂₃
  rw [isModSouleSerreEquiv_iff_nonempty_iso_serreLocalization L (AddCommGrpCat.of G₁)
    (AddCommGrpCat.of G₃)]
  rcases h₁₂ with ⟨e₁₂⟩
  rcases h₂₃ with ⟨e₂₃⟩
  exact ⟨e₁₂ ≪≫ e₂₃⟩

/-- Positive witness: `ZMod 4` belongs to $\mathcal{S}_n$ for every $n \in \mathbb{N}$. -/
@[simp]
theorem isInSouleSerreClass_zmod_four (n : ℕ) : IsInSouleSerreClass n (ZMod 4) := by
  refine isInSouleSerreClass_iff_exists_pos_nat.mpr ⟨4, by decide, fun p hp hdvd ↦ ?_, fun x ↦ ?_⟩
  · rw [show 4 = 2 ^ 2 by decide] at hdvd
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))
  · rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Negative witness: `ZMod 3` does not belong to $\mathcal{S}_3$. -/
theorem not_isInSouleSerreClass_three_zmod_three : ¬ IsInSouleSerreClass 3 (ZMod 3) := by
  intro h
  rcases isInSouleSerreClass_iff_exists_pos_nat.mp h with ⟨m, _, hpr, hann⟩
  have h1 : m • (1 : ZMod 3) = 0 := hann 1
  rw [nsmul_one, ZMod.natCast_eq_zero_iff] at h1
  rcases hpr 3 Nat.prime_three h1 with h2 | hlt <;> omega

/-- Positive witness at $n = 4$: `ZMod 3` belongs to $\mathcal{S}_4$. -/
theorem isInSouleSerreClass_four_zmod_three : IsInSouleSerreClass 4 (ZMod 3) := by
  refine isInSouleSerreClass_iff_exists_pos_nat.mpr ⟨3, by decide, fun p hp hdvd ↦ ?_, fun x ↦ ?_⟩
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd
    exact Or.inr (by omega)
  · rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Negative witness: the infinite cyclic group $\mathbb{Z}$ does not belong to $\mathcal{S}_n$ for
any $n \in \mathbb{N}$. -/
@[simp]
theorem not_isInSouleSerreClass_int (n : ℕ) : ¬ IsInSouleSerreClass n ℤ := by
  intro h
  rcases isInSouleSerreClass_iff_exists_pos_nat.mp h with ⟨m, hmpos, _, hann⟩
  have h1 : m • (1 : ℤ) = 0 := hann 1
  rw [nsmul_one] at h1
  exact hmpos.ne' (Int.ofNat_eq_zero.mp h1)

/-- Positive witness for `AddCommGroup.IsModSouleSerreHom`: multiplication by $2$ on $\mathbb{Z}$
is an isomorphism modulo $\mathcal{S}_n$ for every $n \in \mathbb{N}$. -/
theorem isModSouleSerreHom_mulTwo_int (n : ℕ) :
    IsModSouleSerreHom n (zsmulAddGroupHom (2 : ℤ) : ℤ →+ ℤ) := by
  let f : ℤ →+ ℤ := zsmulAddGroupHom (2 : ℤ)
  have hker : Subsingleton f.ker := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (by
    change (2 : ℤ) • x = 0 at hx
    change (2 : ℤ) • y = 0 at hy
    rw [zsmul_eq_mul, Int.cast_ofNat] at hx hy
    exact (mul_eq_zero.mp hx).resolve_left (by decide) |>.trans
      ((mul_eq_zero.mp hy).resolve_left (by decide)).symm)⟩
  refine ⟨isInSouleSerreClass_of_subsingleton n f.ker,
    isInSouleSerreClass_iff_exists_pos_nat.mpr ⟨2, by decide, fun p hp hdvd ↦ ?_, fun q ↦ ?_⟩⟩
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective f.range q
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff ((2 : ℕ) • z)).mpr ⟨z, by simp [f]⟩

/-- Negative witness for `AddCommGroup.IsModSouleSerreHom`: the zero homomorphism
$\mathbb{Z} \to+ \mathbb{Z}$ is not an isomorphism modulo $\mathcal{S}_n$ for any
$n \in \mathbb{N}$. -/
theorem not_isModSouleSerreHom_zero_int (n : ℕ) :
    ¬ IsModSouleSerreHom n (0 : ℤ →+ ℤ) := by
  intro h
  have e : ℤ ≃+ (0 : ℤ →+ ℤ).ker :=
    { toFun := fun z ↦ ⟨z, rfl⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  exact not_isInSouleSerreClass_int n ((IsInSouleSerreClass.congr e).mpr h.1)

/-- Positive witness for `AddCommGroup.IsModSouleSerreEquiv`:
$\mathrm{ZMod}\ 4 \times \mathbb{Z}$ and $\mathbb{Z}$ are equivalent modulo $\mathcal{S}_n$ for
every $n \in \mathbb{N}$. -/
theorem isModSouleSerreEquiv_prod_zmod_four_int (n : ℕ) :
    IsModSouleSerreEquiv n (ZMod 4 × ℤ) ℤ := by
  refine IsModSouleSerreHom.to_equiv (f := AddMonoidHom.snd (ZMod 4) ℤ) ⟨?_, ?_⟩
  · have e : ZMod 4 ≃+ (AddMonoidHom.snd (ZMod 4) ℤ).ker :=
      { toFun := fun a ↦ ⟨(a, 0), rfl⟩, invFun := fun x ↦ x.1.1, left_inv := fun _ ↦ rfl,
        right_inv := fun ⟨⟨_, _⟩, hz⟩ ↦ Subtype.ext (Prod.ext rfl hz.symm),
        map_add' := fun _ _ ↦ rfl }
    exact (IsInSouleSerreClass.congr e).mp (isInSouleSerreClass_zmod_four n)
  · have hcoker : Subsingleton (ℤ ⧸ (AddMonoidHom.snd (ZMod 4) ℤ).range) := ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ b
      exact ((QuotientAddGroup.eq_zero_iff (N := (AddMonoidHom.snd (ZMod 4) ℤ).range) x).mpr
          ⟨(0, x), rfl⟩).trans
        ((QuotientAddGroup.eq_zero_iff (N := (AddMonoidHom.snd (ZMod 4) ℤ).range) y).mpr
          ⟨(0, y), rfl⟩).symm⟩
    exact isInSouleSerreClass_of_subsingleton n _

private lemma not_isModSouleSerreEquiv_int_of_subsingleton_rat_tensor (n : ℕ)
    {H : Type u} [AddCommGroup H] (hsub : Subsingleton (ℚ ⊗[ℤ] H)) :
    ¬ IsModSouleSerreEquiv n ℤ H := by
  intro heq
  have h1 : 1 ≤ max 1 (n + 1) := le_max_left 1 (n + 1)
  have heq' : IsModSouleSerreEquiv (max 1 (n + 1)) ℤ H :=
    heq.mono (le_trans (Nat.le_succ n) (le_max_right 1 (n + 1)))
  have hfac : IsUnit (((2 * max 1 (n + 1)).factorial : ℕ) : ℚ) :=
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rcases heq'.nonempty_baseChangeEquiv_of_two_mul_factorial h1 hfac with ⟨e⟩
  have hsubZ : Subsingleton (ℚ ⊗[ℤ] ℤ) := e.toEquiv.subsingleton
  have hne : ((1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ) : ℚ ⊗[ℤ] ℤ) ≠ 0 := fun h0 ↦ by
    have hmul : TensorProduct.rid ℤ ℚ ((1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ)) = 0 := by rw [h0, map_zero]
    simp at hmul
  exact hne (Subsingleton.elim _ _)

/-- Non-tautology witness on nontrivial carriers: $\mathbb{Z}$ and $\mathrm{ZMod}\ 2$ are not
equivalent modulo $\mathcal{S}_n$ for any $n \in \mathbb{N}$. -/
theorem not_isModSouleSerreEquiv_int_zmod_two (n : ℕ) :
    ¬ IsModSouleSerreEquiv n ℤ (ZMod 2) := by
  refine not_isModSouleSerreEquiv_int_of_subsingleton_rat_tensor n ⟨fun x y ↦ ?_⟩
  have hzero : ∀ z : ℚ ⊗[ℤ] ZMod 2, z = 0 := fun z ↦
    TensorProduct.inductionOn z
      (fun q u ↦ by
        have h2u : (2 : ℤ) • u = 0 := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul, nsmul_eq_mul,
            ZMod.natCast_self, zero_mul]
        calc
          q ⊗ₜ[ℤ] u = ((q / 2) * (2 : ℚ)) ⊗ₜ[ℤ] u := by
            rw [div_mul_cancel₀ q (by norm_num : (2 : ℚ) ≠ 0)]
          _ = ((2 : ℤ) • (q / 2)) ⊗ₜ[ℤ] u := by rw [zsmul_eq_mul, mul_comm]; rfl
          _ = (q / 2) ⊗ₜ[ℤ] ((2 : ℤ) • u) := smul_tmul (2 : ℤ) (q / 2) u
          _ = 0 := by rw [h2u, tmul_zero])
      (fun a b ha hb ↦ by rw [ha, hb, add_zero])
  exact (hzero x).trans (hzero y).symm

/-- Negative witness for `AddCommGroup.IsModSouleSerreEquiv`: $\mathbb{Z}$ and `PUnit` are not
equivalent modulo $\mathcal{S}_n$ for any $n \in \mathbb{N}$. -/
theorem not_isModSouleSerreEquiv_int_punit (n : ℕ) :
    ¬ IsModSouleSerreEquiv n ℤ PUnit := by
  refine not_isModSouleSerreEquiv_int_of_subsingleton_rat_tensor n ⟨fun x y ↦ ?_⟩
  have hzero : ∀ z : ℚ ⊗[ℤ] PUnit, z = 0 := fun z ↦
    TensorProduct.inductionOn z
      (fun q u ↦ by rw [Subsingleton.elim u 0, tmul_zero])
      (fun a b ha hb ↦ by rw [ha, hb, add_zero])
  exact (hzero x).trans (hzero y).symm
end EquivalenceAndWitnesses
end AddCommGroup

