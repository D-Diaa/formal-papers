module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.QuillenPatching.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.RingTheory.Coprime.Basic

/-!
# Matrix Quillen Patching: Zariski Gluing on Two Principal Opens

Zariski sheaf gluing for elements, polynomials, and `GeneralLinearGroup` matrices across a
principal open cover `D(t₁) ∪ D(t₂) = Spec A` with `IsUnit (t₁ + t₂)`, combining
`Matrix.quillen_lemma1` with normalization at `X = 0` to prove the two-open patching step
`Matrix.patch_two_away`.

## Main declarations

- `Matrix.patch_two_away`: two-open Zariski patching theorem for conjugating a polynomial matrix
  `E ∈ M_m(A[X])` to `(constAtZero A).mapMatrix E` from local conjugations over
  `Localization.Away t₁` and `Localization.Away t₂` when `IsUnit (t₁ + t₂)`.
-/

public section

noncomputable section

universe u

namespace Matrix

section ZariskiGluingHelpers

private theorem mapRingHom_apply {R S : Type u} [Semiring R] [Semiring S] (f : R →+* S)
    (p : Polynomial R) :
    Polynomial.mapRingHom f p = Polynomial.map f p :=
  rfl

private theorem mapMatrix_mul {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (M N : Matrix (Fin m) (Fin m) R) :
    f.mapMatrix (M * N) = f.mapMatrix M * f.mapMatrix N :=
  map_mul f.mapMatrix M N

private theorem mapMatrix_one {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) :
    f.mapMatrix (1 : Matrix (Fin m) (Fin m) R) = 1 :=
  map_one f.mapMatrix

private theorem mapMatrix_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {m : ℕ} (g : S →+* T) (f : R →+* S) (M : Matrix (Fin m) (Fin m) R) :
    (g.comp f).mapMatrix M = g.mapMatrix (f.mapMatrix M) :=
  Matrix.ext fun _ _ ↦ rfl

private theorem mapMatrix_id {R : Type u} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) :
    (RingHom.id R).mapMatrix M = M :=
  Matrix.ext fun _ _ ↦ rfl

private theorem away_lift_comp {A B : Type u} [CommRing A] [CommRing B] (s : A)
    (g : A →+* B) (hg : IsUnit (g s)) :
    (IsLocalization.Away.lift s (g := g) hg).comp (algebraMap A (Localization.Away s)) = g :=
  RingHom.ext fun a ↦ IsLocalization.Away.lift_eq s hg a

private theorem away_mul_isUnit_left {A : Type u} [CommRing A] (a b : A) :
    IsUnit (algebraMap A (Localization.Away (a * b)) a) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (a * b)) (a * b)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private theorem away_mul_isUnit_right {A : Type u} [CommRing A] (a b : A) :
    IsUnit (algebraMap A (Localization.Away (a * b)) b) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (a * b)) (a * b)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_right h

private theorem exists_coprime_pow_of_isUnit_add {A : Type u} [CommRing A] {t₁ t₂ : A}
    (hu : IsUnit (t₁ + t₂)) (k₁ k₂ : ℕ) :
    ∃ a b : A, a * t₁ ^ k₁ + b * t₂ ^ k₂ = 1 := by
  obtain ⟨u, hu'⟩ := hu
  have hcop : IsCoprime t₁ t₂ := ⟨(u⁻¹ : Aˣ), (u⁻¹ : Aˣ), by
    calc (u⁻¹ : Aˣ) * t₁ + (u⁻¹ : Aˣ) * t₂ = (u⁻¹ : Aˣ) * (t₁ + t₂) := by ring
      _ = (u⁻¹ : Aˣ) * u := by rw [hu']
      _ = 1 := Units.inv_mul u⟩
  exact hcop.pow (m := k₁) (n := k₂)

private theorem away_mul_surj {A : Type u} [CommRing A] {s t₁ t₂ : A} (hst : s = t₁ * t₂)
    (φ : Localization.Away t₁ →+* Localization.Away s)
    (hφ : φ.comp (algebraMap A (Localization.Away t₁)) = algebraMap A (Localization.Away s))
    (x : Localization.Away s) :
    ∃ n : ℕ, ∃ y : Localization.Away t₁,
      (φ (algebraMap A (Localization.Away t₁) t₂)) ^ n * x = φ y := by
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hxs⟩ := IsLocalization.surj (Submonoid.powers s) x
  obtain ⟨u₁, hu₁⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t₁) t₁
  refine ⟨n, (u₁⁻¹ : (Localization.Away t₁)ˣ) ^ n * algebraMap A (Localization.Away t₁) a, ?_⟩
  have hcomp : ∀ r : A, φ (algebraMap A (Localization.Away t₁) r) =
      algebraMap A (Localization.Away s) r := fun r ↦ RingHom.congr_fun hφ r
  have hφinv : φ (u₁⁻¹ : (Localization.Away t₁)ˣ) * algebraMap A (Localization.Away s) t₁ = 1 := by
    rw [← hcomp, ← hu₁, ← map_mul, Units.inv_mul, map_one]
  have hmul_pow : (φ (u₁⁻¹ : (Localization.Away t₁)ˣ)) ^ n *
      (algebraMap A (Localization.Away s) t₁) ^ n = 1 := by
    rw [← mul_pow, hφinv, one_pow]
  have hspow : algebraMap A (Localization.Away s) (s ^ n) =
      (algebraMap A (Localization.Away s) t₁) ^ n *
        (algebraMap A (Localization.Away s) t₂) ^ n := by
    rw [map_pow, ← mul_pow, ← map_mul, ← hst]
  calc (φ (algebraMap A (Localization.Away t₁) t₂)) ^ n * x
      = ((φ (u₁⁻¹ : (Localization.Away t₁)ˣ)) ^ n *
          (algebraMap A (Localization.Away s) t₁) ^ n) *
          ((algebraMap A (Localization.Away s) t₂) ^ n * x) := by
            rw [hmul_pow, one_mul, hcomp]
    _ = (φ (u₁⁻¹ : (Localization.Away t₁)ˣ)) ^ n *
          (x * algebraMap A (Localization.Away s) (s ^ n)) := by
            rw [hspow]; ring
    _ = (φ (u₁⁻¹ : (Localization.Away t₁)ˣ)) ^ n * algebraMap A (Localization.Away s) a := by
          rw [hxs]
    _ = φ ((u₁⁻¹ : (Localization.Away t₁)ˣ) ^ n * algebraMap A (Localization.Away t₁) a) := by
          rw [map_mul, map_pow, hcomp]

private theorem away_mul_ker {A : Type u} [CommRing A] {s t₁ t₂ : A} (hst : s = t₁ * t₂)
    (φ : Localization.Away t₁ →+* Localization.Away s)
    (hφ : φ.comp (algebraMap A (Localization.Away t₁)) = algebraMap A (Localization.Away s))
    (y : Localization.Away t₁) (hy : φ y = 0) :
    ∃ n : ℕ, (algebraMap A (Localization.Away t₁) t₂) ^ n * y = 0 := by
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hys⟩ := IsLocalization.surj (Submonoid.powers t₁) y
  have hcomp : ∀ r : A, φ (algebraMap A (Localization.Away t₁) r) =
      algebraMap A (Localization.Away s) r := fun r ↦ RingHom.congr_fun hφ r
  have ha0 : algebraMap A (Localization.Away s) a = 0 := by
    have := congrArg φ hys
    rw [map_mul, hy, zero_mul, hcomp] at this
    exact this.symm
  obtain ⟨⟨_, n, rfl⟩, hca⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers s) (Localization.Away s) a).mp ha0
  refine ⟨n, ?_⟩
  obtain ⟨u₁, hu₁⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t₁) t₁
  have hys' : y * algebraMap A (Localization.Away t₁) (t₁ ^ k) =
      algebraMap A (Localization.Away t₁) a := hys
  have hmul0 : (algebraMap A (Localization.Away t₁) t₁) ^ (n + k) *
      ((algebraMap A (Localization.Away t₁) t₂) ^ n * y) = 0 := by
    calc (algebraMap A (Localization.Away t₁) t₁) ^ (n + k) *
            ((algebraMap A (Localization.Away t₁) t₂) ^ n * y)
        = (algebraMap A (Localization.Away t₁) t₁ * algebraMap A (Localization.Away t₁) t₂) ^ n *
            (y * (algebraMap A (Localization.Away t₁) t₁) ^ k) := by
              rw [pow_add, mul_pow]; ring
      _ = algebraMap A (Localization.Away t₁) (s ^ n) *
            (y * algebraMap A (Localization.Away t₁) (t₁ ^ k)) := by
              rw [← map_mul, ← hst, ← map_pow, ← map_pow]
      _ = algebraMap A (Localization.Away t₁) (s ^ n * a) := by rw [hys', ← map_mul]
      _ = 0 := by rw [hca, map_zero]
  calc (algebraMap A (Localization.Away t₁) t₂) ^ n * y
      = ((u₁⁻¹ : (Localization.Away t₁)ˣ) ^ (n + k) * (u₁ : Localization.Away t₁) ^ (n + k)) *
          ((algebraMap A (Localization.Away t₁) t₂) ^ n * y) := by
            rw [← mul_pow, Units.inv_mul, one_pow, one_mul]
    _ = (u₁⁻¹ : (Localization.Away t₁)ˣ) ^ (n + k) *
          ((algebraMap A (Localization.Away t₁) t₁) ^ (n + k) *
            ((algebraMap A (Localization.Away t₁) t₂) ^ n * y)) := by rw [hu₁, mul_assoc]
    _ = 0 := by rw [hmul0, mul_zero]

private theorem zariski_sep {A : Type u} [CommRing A] {t₁ t₂ : A}
    (hu : IsUnit (t₁ + t₂)) {x : A}
    (h₁ : algebraMap A (Localization.Away t₁) x = 0)
    (h₂ : algebraMap A (Localization.Away t₂) x = 0) : x = 0 := by
  obtain ⟨⟨_, n₁, rfl⟩, hn₁⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers t₁) (Localization.Away t₁) x).mp h₁
  obtain ⟨⟨_, n₂, rfl⟩, hn₂⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers t₂) (Localization.Away t₂) x).mp h₂
  obtain ⟨a, b, hab⟩ := exists_coprime_pow_of_isUnit_add hu n₁ n₂
  calc x = (a * t₁ ^ n₁ + b * t₂ ^ n₂) * x := by rw [hab, one_mul]
    _ = a * (t₁ ^ n₁ * x) + b * (t₂ ^ n₂ * x) := by ring
    _ = 0 := by rw [hn₁, hn₂, mul_zero, mul_zero, add_zero]

private theorem away_eq_of_mul_pow_eq {A : Type u} [CommRing A] (t : A) (N : ℕ)
    {x₁ x₂ : Localization.Away t}
    (hEq : x₁ * algebraMap A (Localization.Away t) (t ^ N) =
      x₂ * algebraMap A (Localization.Away t) (t ^ N)) : x₁ = x₂ := by
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t
  calc x₁ = (x₁ * algebraMap A (Localization.Away t) (t ^ N)) *
          (u⁻¹ : (Localization.Away t)ˣ) ^ N := by
            rw [map_pow, ← hu, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
    _ = (x₂ * algebraMap A (Localization.Away t) (t ^ N)) *
          (u⁻¹ : (Localization.Away t)ˣ) ^ N := by rw [hEq]
    _ = x₂ := by
          rw [map_pow, ← hu, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]

private theorem zariski_glue_elem {A : Type u} [CommRing A] {t₁ t₂ : A}
    (hu : IsUnit (t₁ + t₂))
    (φ₁ : Localization.Away t₁ →+* Localization.Away (t₁ * t₂))
    (hφ₁ : φ₁.comp (algebraMap A (Localization.Away t₁)) =
      algebraMap A (Localization.Away (t₁ * t₂)))
    (φ₂ : Localization.Away t₂ →+* Localization.Away (t₁ * t₂))
    (hφ₂ : φ₂.comp (algebraMap A (Localization.Away t₂)) =
      algebraMap A (Localization.Away (t₁ * t₂)))
    (x₁ : Localization.Away t₁) (x₂ : Localization.Away t₂)
    (hagree : φ₁ x₁ = φ₂ x₂) :
    ∃ x : A,
      algebraMap A (Localization.Away t₁) x = x₁ ∧
      algebraMap A (Localization.Away t₂) x = x₂ := by
  obtain ⟨⟨a₁, ⟨_, n₁, rfl⟩⟩, hx₁⟩ := IsLocalization.surj (Submonoid.powers t₁) x₁
  obtain ⟨⟨a₂, ⟨_, n₂, rfl⟩⟩, hx₂⟩ := IsLocalization.surj (Submonoid.powers t₂) x₂
  let n : ℕ := max n₁ n₂
  let b₁ : A := t₁ ^ (n - n₁) * a₁
  let b₂ : A := t₂ ^ (n - n₂) * a₂
  have hb₁ : x₁ * algebraMap A (Localization.Away t₁) (t₁ ^ n) =
      algebraMap A (Localization.Away t₁) b₁ := by
    calc x₁ * algebraMap A (Localization.Away t₁) (t₁ ^ n)
        = (x₁ * algebraMap A (Localization.Away t₁) (t₁ ^ n₁)) *
            algebraMap A (Localization.Away t₁) (t₁ ^ (n - n₁)) := by
              rw [mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le (le_max_left n₁ n₂)]
      _ = algebraMap A (Localization.Away t₁) b₁ := by
            rw [hx₁, ← map_mul, mul_comm]
  have hb₂ : x₂ * algebraMap A (Localization.Away t₂) (t₂ ^ n) =
      algebraMap A (Localization.Away t₂) b₂ := by
    calc x₂ * algebraMap A (Localization.Away t₂) (t₂ ^ n)
        = (x₂ * algebraMap A (Localization.Away t₂) (t₂ ^ n₂)) *
            algebraMap A (Localization.Away t₂) (t₂ ^ (n - n₂)) := by
              rw [mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le (le_max_right n₁ n₂)]
      _ = algebraMap A (Localization.Away t₂) b₂ := by
            rw [hx₂, ← map_mul, mul_comm]
  have hcomp₁ : ∀ r : A, φ₁ (algebraMap A (Localization.Away t₁) r) =
      algebraMap A (Localization.Away (t₁ * t₂)) r := fun r ↦ RingHom.congr_fun hφ₁ r
  have hcomp₂ : ∀ r : A, φ₂ (algebraMap A (Localization.Away t₂) r) =
      algebraMap A (Localization.Away (t₁ * t₂)) r := fun r ↦ RingHom.congr_fun hφ₂ r
  have hdiff0 : algebraMap A (Localization.Away (t₁ * t₂)) (t₂ ^ n * b₁ - t₁ ^ n * b₂) = 0 := by
    have h1 : φ₁ x₁ * algebraMap A (Localization.Away (t₁ * t₂)) (t₁ ^ n) =
        algebraMap A (Localization.Away (t₁ * t₂)) b₁ := by
      have := congrArg φ₁ hb₁
      rwa [map_mul, hcomp₁, hcomp₁] at this
    have h2 : φ₂ x₂ * algebraMap A (Localization.Away (t₁ * t₂)) (t₂ ^ n) =
        algebraMap A (Localization.Away (t₁ * t₂)) b₂ := by
      have := congrArg φ₂ hb₂
      rwa [map_mul, hcomp₂, hcomp₂] at this
    calc algebraMap A (Localization.Away (t₁ * t₂)) (t₂ ^ n * b₁ - t₁ ^ n * b₂)
        = algebraMap A (Localization.Away (t₁ * t₂)) (t₂ ^ n) *
            algebraMap A (Localization.Away (t₁ * t₂)) b₁ -
          algebraMap A (Localization.Away (t₁ * t₂)) (t₁ ^ n) *
            algebraMap A (Localization.Away (t₁ * t₂)) b₂ := by
              rw [map_sub, map_mul (algebraMap A _) (t₂ ^ n) b₁,
                map_mul (algebraMap A _) (t₁ ^ n) b₂]
      _ = algebraMap A (Localization.Away (t₁ * t₂)) (t₂ ^ n) *
            (φ₁ x₁ * algebraMap A (Localization.Away (t₁ * t₂)) (t₁ ^ n)) -
          algebraMap A (Localization.Away (t₁ * t₂)) (t₁ ^ n) *
            (φ₂ x₂ * algebraMap A (Localization.Away (t₁ * t₂)) (t₂ ^ n)) := by
              rw [← h1, ← h2]
      _ = 0 := by rw [hagree]; ring
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (t₁ * t₂))
    (Localization.Away (t₁ * t₂)) (t₂ ^ n * b₁ - t₁ ^ n * b₂)).mp hdiff0
  let N : ℕ := n + m
  let c₁ : A := t₁ ^ m * b₁
  let c₂ : A := t₂ ^ m * b₂
  have hcompat : t₂ ^ N * c₁ = t₁ ^ N * c₂ := by
    have hsub : t₂ ^ N * c₁ - t₁ ^ N * c₂ = (t₁ * t₂) ^ m * (t₂ ^ n * b₁ - t₁ ^ n * b₂) := by
      simp only [N, c₁, c₂, pow_add, mul_pow]
      ring
    exact sub_eq_zero.mp (hsub.trans hm)
  obtain ⟨p, q, hpq⟩ := exists_coprime_pow_of_isUnit_add hu N N
  let x : A := p * c₁ + q * c₂
  have hx_mul₁ : t₁ ^ N * x = c₁ := by
    calc t₁ ^ N * (p * c₁ + q * c₂)
        = p * t₁ ^ N * c₁ + q * (t₁ ^ N * c₂) := by ring
      _ = p * t₁ ^ N * c₁ + q * (t₂ ^ N * c₁) := by rw [hcompat]
      _ = (p * t₁ ^ N + q * t₂ ^ N) * c₁ := by ring
      _ = c₁ := by rw [hpq, one_mul]
  have hx_mul₂ : t₂ ^ N * x = c₂ := by
    calc t₂ ^ N * (p * c₁ + q * c₂)
        = p * (t₂ ^ N * c₁) + q * t₂ ^ N * c₂ := by ring
      _ = p * (t₁ ^ N * c₂) + q * t₂ ^ N * c₂ := by rw [hcompat]
      _ = (p * t₁ ^ N + q * t₂ ^ N) * c₂ := by ring
      _ = c₂ := by rw [hpq, one_mul]
  refine ⟨x, away_eq_of_mul_pow_eq t₁ N ?_, away_eq_of_mul_pow_eq t₂ N ?_⟩
  · rw [← map_mul, mul_comm x, hx_mul₁]
    calc algebraMap A (Localization.Away t₁) c₁
        = algebraMap A (Localization.Away t₁) b₁ *
            algebraMap A (Localization.Away t₁) (t₁ ^ m) := by simp only [c₁, map_mul, mul_comm]
      _ = (x₁ * algebraMap A (Localization.Away t₁) (t₁ ^ n)) *
            algebraMap A (Localization.Away t₁) (t₁ ^ m) := by rw [← hb₁]
      _ = x₁ * algebraMap A (Localization.Away t₁) (t₁ ^ N) := by
            rw [mul_assoc, ← map_mul, ← pow_add]
  · rw [← map_mul, mul_comm x, hx_mul₂]
    calc algebraMap A (Localization.Away t₂) c₂
        = algebraMap A (Localization.Away t₂) b₂ *
            algebraMap A (Localization.Away t₂) (t₂ ^ m) := by simp only [c₂, map_mul, mul_comm]
      _ = (x₂ * algebraMap A (Localization.Away t₂) (t₂ ^ n)) *
            algebraMap A (Localization.Away t₂) (t₂ ^ m) := by rw [← hb₂]
      _ = x₂ * algebraMap A (Localization.Away t₂) (t₂ ^ N) := by
            rw [mul_assoc, ← map_mul, ← pow_add]

private theorem poly_map_sum_range_eq {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (c : ℕ → A) (p : Polynomial B) (N : ℕ) (hN : p.natDegree < N)
    (hc : ∀ d : ℕ, f (c d) = p.coeff d) :
    Polynomial.mapRingHom f (∑ d ∈ Finset.range N, Polynomial.monomial d (c d)) = p := by
  ext d
  rw [mapRingHom_apply, Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  by_cases hlt : d < N
  · rw [Finset.sum_eq_single d]
    · rw [Polynomial.coeff_monomial_same]
      exact hc d
    · intro b _ hbd; simp [hbd]
    · intro h'; exact absurd (Finset.mem_range.mpr hlt) h'
  · rw [Finset.sum_eq_zero]
    · rw [map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro b hb
      have hbd : b ≠ d := Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hb)
        (Nat.le_of_not_lt hlt))
      simp [hbd]

private theorem zariski_glue_poly {A : Type u} [CommRing A] {t₁ t₂ : A}
    (hu : IsUnit (t₁ + t₂))
    (φ₁ : Localization.Away t₁ →+* Localization.Away (t₁ * t₂))
    (hφ₁ : φ₁.comp (algebraMap A (Localization.Away t₁)) =
      algebraMap A (Localization.Away (t₁ * t₂)))
    (φ₂ : Localization.Away t₂ →+* Localization.Away (t₁ * t₂))
    (hφ₂ : φ₂.comp (algebraMap A (Localization.Away t₂)) =
      algebraMap A (Localization.Away (t₁ * t₂)))
    (p₁ : Polynomial (Localization.Away t₁)) (p₂ : Polynomial (Localization.Away t₂))
    (hagree : Polynomial.mapRingHom φ₁ p₁ = Polynomial.mapRingHom φ₂ p₂) :
    ∃ p : Polynomial A,
      Polynomial.mapRingHom (algebraMap A (Localization.Away t₁)) p = p₁ ∧
      Polynomial.mapRingHom (algebraMap A (Localization.Away t₂)) p = p₂ := by
  have hcoeff : ∀ d : ℕ, ∃ c : A,
      algebraMap A (Localization.Away t₁) c = p₁.coeff d ∧
      algebraMap A (Localization.Away t₂) c = p₂.coeff d := fun d ↦ by
    apply zariski_glue_elem hu φ₁ hφ₁ φ₂ hφ₂
    have := congrArg (fun q : Polynomial (Localization.Away (t₁ * t₂)) ↦ q.coeff d) hagree
    simpa [Polynomial.coeff_map] using this
  choose c hc₁ hc₂ using hcoeff
  let N : ℕ := max p₁.natDegree p₂.natDegree + 1
  refine ⟨∑ d ∈ Finset.range N, Polynomial.monomial d (c d),
    poly_map_sum_range_eq _ c p₁ N (by omega) hc₁,
    poly_map_sum_range_eq _ c p₂ N (by omega) hc₂⟩

private theorem zariski_sep_poly {A : Type u} [CommRing A] {t₁ t₂ : A}
    (hu : IsUnit (t₁ + t₂)) {p q : Polynomial A}
    (h₁ : Polynomial.mapRingHom (algebraMap A (Localization.Away t₁)) p =
      Polynomial.mapRingHom (algebraMap A (Localization.Away t₁)) q)
    (h₂ : Polynomial.mapRingHom (algebraMap A (Localization.Away t₂)) p =
      Polynomial.mapRingHom (algebraMap A (Localization.Away t₂)) q) : p = q := by
  ext d
  apply sub_eq_zero.mp
  apply zariski_sep hu
  · rw [map_sub, sub_eq_zero]
    have := congrArg (fun r : Polynomial (Localization.Away t₁) ↦ r.coeff d) h₁
    simpa [Polynomial.coeff_map] using this
  · rw [map_sub, sub_eq_zero]
    have := congrArg (fun r : Polynomial (Localization.Away t₂) ↦ r.coeff d) h₂
    simpa [Polynomial.coeff_map] using this

private theorem normalize_gl_at_zero {B : Type u} [CommRing B] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (Polynomial B))
    (U : GeneralLinearGroup (Fin m) (Polynomial B))
    (hU : U.1 * M * (U⁻¹).1 = (constAtZero B).mapMatrix M) :
    let W : GeneralLinearGroup (Fin m) (Polynomial B) :=
      (GeneralLinearGroup.map (constAtZero B) U)⁻¹ * U
    GeneralLinearGroup.map (constAtZero B) W = 1 ∧
      W.1 * M * (W⁻¹).1 = (constAtZero B).mapMatrix M := by
  intro W
  have hidem := constAtZero_comp_constAtZero B
  refine ⟨?_, ?_⟩
  · rw [show W = (GeneralLinearGroup.map (constAtZero B) U)⁻¹ * U from rfl, map_mul, map_inv,
      ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp, hidem, inv_mul_cancel]
  · have h0 := congrArg (constAtZero B).mapMatrix hU
    rw [mapMatrix_mul, mapMatrix_mul, ← mapMatrix_comp, hidem] at h0
    have hWinv_u : W⁻¹ = U⁻¹ * GeneralLinearGroup.map (constAtZero B) U := by
      simp [W]
    have hWinv : (W⁻¹).1 = (U⁻¹).1 * (GeneralLinearGroup.map (constAtZero B) U).1 := by
      rw [hWinv_u, Units.val_mul]
    have hstep1 : W.1 * M * (W⁻¹).1 =
        ((GeneralLinearGroup.map (constAtZero B) U)⁻¹).1 * ((constAtZero B).mapMatrix M) *
          (GeneralLinearGroup.map (constAtZero B) U).1 := by
      calc W.1 * M * (W⁻¹).1
          = ((GeneralLinearGroup.map (constAtZero B) U)⁻¹).1 * (U.1 * M * (U⁻¹).1) *
              (GeneralLinearGroup.map (constAtZero B) U).1 := by
                rw [hWinv]
                change ((GeneralLinearGroup.map (constAtZero B) U)⁻¹).1 * U.1 * M *
                  ((U⁻¹).1 * (GeneralLinearGroup.map (constAtZero B) U).1) = _
                simp only [Matrix.mul_assoc]
        _ = ((GeneralLinearGroup.map (constAtZero B) U)⁻¹).1 * ((constAtZero B).mapMatrix M) *
              (GeneralLinearGroup.map (constAtZero B) U).1 := by rw [hU]
    rw [hstep1]
    have hstep2 : ((GeneralLinearGroup.map (constAtZero B) U)⁻¹).1 *
        ((constAtZero B).mapMatrix U.1 * (constAtZero B).mapMatrix M *
          (constAtZero B).mapMatrix (U⁻¹).1) * (GeneralLinearGroup.map (constAtZero B) U).1 =
        (constAtZero B).mapMatrix M := by
      have hinv_val : ((GeneralLinearGroup.map (constAtZero B) U)⁻¹).1 =
          (constAtZero B).mapMatrix (U⁻¹).1 := by
        rw [← map_inv]; rfl
      have hval : (GeneralLinearGroup.map (constAtZero B) U).1 =
          (constAtZero B).mapMatrix U.1 := rfl
      calc ((GeneralLinearGroup.map (constAtZero B) U)⁻¹).1 *
              ((constAtZero B).mapMatrix U.1 * (constAtZero B).mapMatrix M *
                (constAtZero B).mapMatrix (U⁻¹).1) *
                (GeneralLinearGroup.map (constAtZero B) U).1
          = ((constAtZero B).mapMatrix (U⁻¹).1 * (constAtZero B).mapMatrix U.1) *
              (constAtZero B).mapMatrix M *
              ((constAtZero B).mapMatrix (U⁻¹).1 * (constAtZero B).mapMatrix U.1) := by
                rw [hinv_val, hval]
                simp only [Matrix.mul_assoc]
        _ = (constAtZero B).mapMatrix M := by
              rw [← mapMatrix_mul, Units.inv_mul, mapMatrix_one, Matrix.one_mul, Matrix.mul_one]
    rwa [h0] at hstep2

private theorem glue_gl_conj {A : Type u} [CommRing A] {m : ℕ}
    (E : Matrix (Fin m) (Fin m) (Polynomial A))
    {t₁ t₂ : A} (hu : IsUnit (t₁ + t₂))
    (φ₁ : Localization.Away t₁ →+* Localization.Away (t₁ * t₂))
    (hφ₁ : φ₁.comp (algebraMap A (Localization.Away t₁)) =
      algebraMap A (Localization.Away (t₁ * t₂)))
    (φ₂ : Localization.Away t₂ →+* Localization.Away (t₁ * t₂))
    (hφ₂ : φ₂.comp (algebraMap A (Localization.Away t₂)) =
      algebraMap A (Localization.Away (t₁ * t₂)))
    (V₁ : GeneralLinearGroup (Fin m) (Polynomial (Localization.Away t₁)))
    (V₂ : GeneralLinearGroup (Fin m) (Polynomial (Localization.Away t₂)))
    (hV_gl : GeneralLinearGroup.map (Polynomial.mapRingHom φ₁) V₁ =
      GeneralLinearGroup.map (Polynomial.mapRingHom φ₂) V₂)
    (hV₁_conj : V₁.1 * (Polynomial.mapRingHom (algebraMap A (Localization.Away t₁))).mapMatrix E *
      (V₁⁻¹).1 = (constAtZero (Localization.Away t₁)).mapMatrix
        ((Polynomial.mapRingHom (algebraMap A (Localization.Away t₁))).mapMatrix E))
    (hV₂_conj : V₂.1 * (Polynomial.mapRingHom (algebraMap A (Localization.Away t₂))).mapMatrix E *
      (V₂⁻¹).1 = (constAtZero (Localization.Away t₂)).mapMatrix
        ((Polynomial.mapRingHom (algebraMap A (Localization.Away t₂))).mapMatrix E)) :
    ∃ V : GeneralLinearGroup (Fin m) (Polynomial A),
      V.1 * E * (V⁻¹).1 = (constAtZero A).mapMatrix E := by
  have hV_agree : (Polynomial.mapRingHom φ₁).mapMatrix V₁.1 =
      (Polynomial.mapRingHom φ₂).mapMatrix V₂.1 := congrArg Units.val hV_gl
  have hVinv_agree : (Polynomial.mapRingHom φ₁).mapMatrix (V₁⁻¹).1 =
      (Polynomial.mapRingHom φ₂).mapMatrix (V₂⁻¹).1 := congrArg (fun u ↦ (u⁻¹).1) hV_gl
  have hV_glue : ∀ i j : Fin m, ∃ p : Polynomial A,
      Polynomial.mapRingHom (algebraMap A (Localization.Away t₁)) p = V₁.1 i j ∧
      Polynomial.mapRingHom (algebraMap A (Localization.Away t₂)) p = V₂.1 i j := fun i j ↦
    zariski_glue_poly hu φ₁ hφ₁ φ₂ hφ₂ (V₁.1 i j) (V₂.1 i j) (congrFun (congrFun hV_agree i) j)
  have hVinv_glue : ∀ i j : Fin m, ∃ p : Polynomial A,
      Polynomial.mapRingHom (algebraMap A (Localization.Away t₁)) p = (V₁⁻¹).1 i j ∧
      Polynomial.mapRingHom (algebraMap A (Localization.Away t₂)) p = (V₂⁻¹).1 i j := fun i j ↦
    zariski_glue_poly hu φ₁ hφ₁ φ₂ hφ₂ ((V₁⁻¹).1 i j) ((V₂⁻¹).1 i j)
      (congrFun (congrFun hVinv_agree i) j)
  choose Vfun hVfun₁ hVfun₂ using hV_glue
  choose Vinvfun hVinvfun₁ hVinvfun₂ using hVinv_glue
  let V : Matrix (Fin m) (Fin m) (Polynomial A) := Matrix.of Vfun
  let Vinv : Matrix (Fin m) (Fin m) (Polynomial A) := Matrix.of Vinvfun
  have hV₁_eq : (Polynomial.mapRingHom (algebraMap A (Localization.Away t₁))).mapMatrix V = V₁.1 :=
    Matrix.ext fun i j ↦ hVfun₁ i j
  have hV₂_eq : (Polynomial.mapRingHom (algebraMap A (Localization.Away t₂))).mapMatrix V = V₂.1 :=
    Matrix.ext fun i j ↦ hVfun₂ i j
  have hVinv₁_eq :
      (Polynomial.mapRingHom (algebraMap A (Localization.Away t₁))).mapMatrix Vinv = (V₁⁻¹).1 :=
    Matrix.ext fun i j ↦ hVinvfun₁ i j
  have hVinv₂_eq :
      (Polynomial.mapRingHom (algebraMap A (Localization.Away t₂))).mapMatrix Vinv = (V₂⁻¹).1 :=
    Matrix.ext fun i j ↦ hVinvfun₂ i j
  have hsep : ∀ (P Q : Matrix (Fin m) (Fin m) (Polynomial A)),
      (Polynomial.mapRingHom (algebraMap A (Localization.Away t₁))).mapMatrix P =
        (Polynomial.mapRingHom (algebraMap A (Localization.Away t₁))).mapMatrix Q →
      (Polynomial.mapRingHom (algebraMap A (Localization.Away t₂))).mapMatrix P =
        (Polynomial.mapRingHom (algebraMap A (Localization.Away t₂))).mapMatrix Q →
      P = Q := fun P Q h₁ h₂ ↦
    Matrix.ext fun i j ↦ zariski_sep_poly hu (congrFun (congrFun h₁ i) j)
      (congrFun (congrFun h₂ i) j)
  have hVVinv : V * Vinv = 1 := hsep _ _
    (by rw [mapMatrix_mul, hV₁_eq, hVinv₁_eq, Units.mul_inv, mapMatrix_one])
    (by rw [mapMatrix_mul, hV₂_eq, hVinv₂_eq, Units.mul_inv, mapMatrix_one])
  have hVinvV : Vinv * V = 1 := hsep _ _
    (by rw [mapMatrix_mul, hVinv₁_eq, hV₁_eq, Units.inv_mul, mapMatrix_one])
    (by rw [mapMatrix_mul, hVinv₂_eq, hV₂_eq, Units.inv_mul, mapMatrix_one])
  refine ⟨⟨V, Vinv, hVVinv, hVinvV⟩, ?_⟩
  change V * E * Vinv = (constAtZero A).mapMatrix E
  refine hsep _ _ ?_ ?_
  · rw [mapMatrix_mul, mapMatrix_mul, hV₁_eq, hVinv₁_eq, hV₁_conj, ← mapMatrix_comp,
      ← mapRingHom_comp_constAtZero, mapMatrix_comp]
  · rw [mapMatrix_mul, mapMatrix_mul, hV₂_eq, hVinv₂_eq, hV₂_conj, ← mapMatrix_comp,
      ← mapRingHom_comp_constAtZero, mapMatrix_comp]

private theorem conj_left_mul_comm {R : Type u} [CommRing R] {m : ℕ}
    {M M₀ : Matrix (Fin m) (Fin m) R} {W ψ : GeneralLinearGroup (Fin m) R}
    (hW : W.1 * M * (W⁻¹).1 = M₀) (hψ : ψ.1 * M₀ = M₀ * ψ.1) :
    (ψ * W).1 * M * ((ψ * W)⁻¹).1 = M₀ := by
  have hinv : ((ψ * W)⁻¹).1 = (W⁻¹).1 * (ψ⁻¹).1 := by
    rw [_root_.mul_inv_rev, Units.val_mul]
  calc (ψ * W).1 * M * ((ψ * W)⁻¹).1
      = ψ.1 * (W.1 * M * (W⁻¹).1) * (ψ⁻¹).1 := by
          rw [hinv, Units.val_mul]; simp only [Matrix.mul_assoc]
    _ = (ψ.1 * M₀) * (ψ⁻¹).1 := by rw [hW]
    _ = M₀ * (ψ.1 * (ψ⁻¹).1) := by rw [hψ, Matrix.mul_assoc]
    _ = M₀ := by rw [Units.mul_inv, Matrix.mul_one]

end ZariskiGluingHelpers

/-- **Two-open Zariski Patching Theorem**: if `t₁, t₂ : A` satisfy `IsUnit (t₁ + t₂)` and
`E ∈ M_m(A[X])` is conjugate to its constant evaluation `(constAtZero _).mapMatrix E` over both
`Localization.Away t₁` and `Localization.Away t₂`, then `E` is conjugate in `GL_m(A[X])` to
`(constAtZero A).mapMatrix E`. -/
theorem patch_two_away {A : Type u} [CommRing A] {m : ℕ}
    (E : Matrix (Fin m) (Fin m) (Polynomial A))
    {t₁ t₂ : A} (hu : IsUnit (t₁ + t₂))
    (U₁ : GeneralLinearGroup (Fin m) (Polynomial (Localization.Away t₁)))
    (hU₁ : U₁.1 * (Polynomial.mapRingHom (algebraMap A (Localization.Away t₁))).mapMatrix E *
      (U₁⁻¹).1 = (constAtZero (Localization.Away t₁)).mapMatrix
        ((Polynomial.mapRingHom (algebraMap A (Localization.Away t₁))).mapMatrix E))
    (U₂ : GeneralLinearGroup (Fin m) (Polynomial (Localization.Away t₂)))
    (hU₂ : U₂.1 * (Polynomial.mapRingHom (algebraMap A (Localization.Away t₂))).mapMatrix E *
      (U₂⁻¹).1 = (constAtZero (Localization.Away t₂)).mapMatrix
        ((Polynomial.mapRingHom (algebraMap A (Localization.Away t₂))).mapMatrix E)) :
    ∃ U : GeneralLinearGroup (Fin m) (Polynomial A),
      U.1 * E * (U⁻¹).1 = (constAtZero A).mapMatrix E := by
  let A₁ := Localization.Away t₁
  let A₂ := Localization.Away t₂
  let A₁₂ := Localization.Away (t₁ * t₂)
  let E₁ := (Polynomial.mapRingHom (algebraMap A A₁)).mapMatrix E
  let E₂ := (Polynomial.mapRingHom (algebraMap A A₂)).mapMatrix E
  let E₁₂ := (Polynomial.mapRingHom (algebraMap A A₁₂)).mapMatrix E
  let W₁ := (GeneralLinearGroup.map (constAtZero A₁) U₁)⁻¹ * U₁
  let W₂ := (GeneralLinearGroup.map (constAtZero A₂) U₂)⁻¹ * U₂
  obtain ⟨hW₁_eval, hW₁⟩ := normalize_gl_at_zero E₁ U₁ hU₁
  obtain ⟨hW₂_eval, hW₂⟩ := normalize_gl_at_zero E₂ U₂ hU₂
  let φ₁ : A₁ →+* A₁₂ := IsLocalization.Away.lift t₁ (g := algebraMap A A₁₂)
    (away_mul_isUnit_left t₁ t₂)
  let φ₂ : A₂ →+* A₁₂ := IsLocalization.Away.lift t₂ (g := algebraMap A A₁₂)
    (away_mul_isUnit_right t₁ t₂)
  have hφ₁ : φ₁.comp (algebraMap A A₁) = algebraMap A A₁₂ :=
    away_lift_comp t₁ (algebraMap A A₁₂) (away_mul_isUnit_left t₁ t₂)
  have hφ₂ : φ₂.comp (algebraMap A A₂) = algebraMap A A₁₂ :=
    away_lift_comp t₂ (algebraMap A A₁₂) (away_mul_isUnit_right t₁ t₂)
  have hE₁₂_1 : (Polynomial.mapRingHom φ₁).mapMatrix E₁ = E₁₂ := by
    rw [show E₁ = _ from rfl, ← mapMatrix_comp, Polynomial.mapRingHom_comp, hφ₁]
  have hE₁₂_2 : (Polynomial.mapRingHom φ₂).mapMatrix E₂ = E₁₂ := by
    rw [show E₂ = _ from rfl, ← mapMatrix_comp, Polynomial.mapRingHom_comp, hφ₂]
  let W₁' := GeneralLinearGroup.map (Polynomial.mapRingHom φ₁) W₁
  let W₂' := GeneralLinearGroup.map (Polynomial.mapRingHom φ₂) W₂
  let θ : GeneralLinearGroup (Fin m) (Polynomial A₁₂) := W₁' * W₂'⁻¹
  have hW₁'_conj : W₁'.1 * E₁₂ * (W₁'⁻¹).1 = (constAtZero A₁₂).mapMatrix E₁₂ := by
    have h := conj_constAtZero_map φ₁ E₁ W₁ hW₁; rwa [hE₁₂_1] at h
  have hW₂'_conj : W₂'.1 * E₁₂ * (W₂'⁻¹).1 = (constAtZero A₁₂).mapMatrix E₁₂ := by
    have h := conj_constAtZero_map φ₂ E₂ W₂ hW₂; rwa [hE₁₂_2] at h
  have hθ_eval0 : GeneralLinearGroup.map (constAtZero A₁₂) θ = 1 := by
    have h1 : GeneralLinearGroup.map (constAtZero A₁₂) W₁' = 1 := by
      rw [show W₁' = GeneralLinearGroup.map (Polynomial.mapRingHom φ₁) W₁ from rfl,
        ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
        ← mapRingHom_comp_constAtZero, GeneralLinearGroup.map_comp,
        GeneralLinearGroup.map_comp_apply, hW₁_eval, map_one]
    have h2 : GeneralLinearGroup.map (constAtZero A₁₂) W₂' = 1 := by
      rw [show W₂' = GeneralLinearGroup.map (Polynomial.mapRingHom φ₂) W₂ from rfl,
        ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
        ← mapRingHom_comp_constAtZero, GeneralLinearGroup.map_comp,
        GeneralLinearGroup.map_comp_apply, hW₂_eval, map_one]
    rw [show θ = W₁' * W₂'⁻¹ from rfl, map_mul, map_inv, h1, h2, inv_one, mul_one]
  have hθ_comm : θ.1 * (constAtZero A₁₂).mapMatrix E₁₂ =
      (constAtZero A₁₂).mapMatrix E₁₂ * θ.1 := by
    have hW₂'_E : (W₂'⁻¹).1 * (constAtZero A₁₂).mapMatrix E₁₂ = E₁₂ * (W₂'⁻¹).1 := by
      calc (W₂'⁻¹).1 * (constAtZero A₁₂).mapMatrix E₁₂
          = (W₂'⁻¹).1 * (W₂'.1 * E₁₂ * (W₂'⁻¹).1) := by rw [← hW₂'_conj]
        _ = ((W₂'⁻¹).1 * W₂'.1) * E₁₂ * (W₂'⁻¹).1 := by simp only [Matrix.mul_assoc]
        _ = E₁₂ * (W₂'⁻¹).1 := by rw [Units.inv_mul, Matrix.one_mul]
    calc θ.1 * (constAtZero A₁₂).mapMatrix E₁₂
        = W₁'.1 * ((W₂'⁻¹).1 * (constAtZero A₁₂).mapMatrix E₁₂) := by
            simp only [θ, Units.val_mul, Matrix.mul_assoc]
      _ = W₁'.1 * (E₁₂ * (W₂'⁻¹).1) := by rw [hW₂'_E]
      _ = W₁'.1 * E₁₂ * ((W₁'⁻¹).1 * W₁'.1) * (W₂'⁻¹).1 := by
            rw [Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = (W₁'.1 * E₁₂ * (W₁'⁻¹).1) * (W₁'.1 * (W₂'⁻¹).1) := by simp only [Matrix.mul_assoc]
      _ = (constAtZero A₁₂).mapMatrix E₁₂ * θ.1 := by rw [hW₁'_conj]; rfl
  let E₁_0 : Matrix (Fin m) (Fin m) A₁ := (Polynomial.evalRingHom 0).mapMatrix E₁
  let E₂_0 : Matrix (Fin m) (Fin m) A₂ := (Polynomial.evalRingHom 0).mapMatrix E₂
  have hE₁_0_eq : (Polynomial.C.comp φ₁).mapMatrix E₁_0 = (constAtZero A₁₂).mapMatrix E₁₂ := by
    rw [← hE₁₂_1, show E₁_0 = (Polynomial.evalRingHom 0).mapMatrix E₁ from rfl,
      ← mapMatrix_comp (Polynomial.C.comp φ₁), ← mapMatrix_comp (constAtZero A₁₂)]
    exact congrArg (fun f : Polynomial A₁ →+* Polynomial A₁₂ ↦ f.mapMatrix E₁)
      (by apply Polynomial.ringHom_ext <;> simp [constAtZero_def])
  have hE₂_0_eq : (Polynomial.C.comp φ₂).mapMatrix E₂_0 = (constAtZero A₁₂).mapMatrix E₁₂ := by
    rw [← hE₁₂_2, show E₂_0 = (Polynomial.evalRingHom 0).mapMatrix E₂ from rfl,
      ← mapMatrix_comp (Polynomial.C.comp φ₂), ← mapMatrix_comp (constAtZero A₁₂)]
    exact congrArg (fun f : Polynomial A₂ →+* Polynomial A₁₂ ↦ f.mapMatrix E₂)
      (by apply Polynomial.ringHom_ext <;> simp [constAtZero_def])
  obtain ⟨k₁, hk₁⟩ := quillen_lemma1 φ₁ (algebraMap A A₁ t₂) (away_mul_surj rfl φ₁ hφ₁)
    (away_mul_ker rfl φ₁ hφ₁) E₁_0 θ (hE₁_0_eq.symm ▸ hθ_comm)
  obtain ⟨k₂, hk₂⟩ := quillen_lemma1 φ₂ (algebraMap A A₂ t₁) (away_mul_surj (mul_comm t₁ t₂) φ₂ hφ₂)
    (away_mul_ker (mul_comm t₁ t₂) φ₂ hφ₂) E₂_0 θ (hE₂_0_eq.symm ▸ hθ_comm)
  obtain ⟨a, b, hab⟩ := exists_coprime_pow_of_isUnit_add hu k₂ k₁
  obtain ⟨ψ₁, hψ₁_comm, hψ₁_map⟩ := hk₁ (algebraMap A A₁ (a * t₁ ^ k₂)) (algebraMap A A₁ b)
  obtain ⟨ψ₂, hψ₂_comm, hψ₂_map⟩ := hk₂ 0 (algebraMap A A₂ a)
  have hcomp₁ : ∀ r : A, φ₁ (algebraMap A A₁ r) = algebraMap A A₁₂ r := RingHom.congr_fun hφ₁
  have hcomp₂ : ∀ r : A, φ₂ (algebraMap A A₂ r) = algebraMap A A₁₂ r := RingHom.congr_fun hφ₂
  have hsum1 : φ₁ (algebraMap A A₁ (a * t₁ ^ k₂)) +
      (φ₁ (algebraMap A A₁ t₂)) ^ k₁ * φ₁ (algebraMap A A₁ b) = 1 := by
    rw [hcomp₁, hcomp₁, hcomp₁, ← map_pow, ← map_mul, ← map_add, mul_comm (t₂ ^ k₁) b, hab, map_one]
  have hsum2 : φ₂ 0 + (φ₂ (algebraMap A A₂ t₁)) ^ k₂ * φ₂ (algebraMap A A₂ a) =
      algebraMap A A₁₂ (a * t₁ ^ k₂) := by
    rw [map_zero, zero_add, hcomp₂, hcomp₂, ← map_pow, ← map_mul, mul_comm (t₁ ^ k₂) a]
  have hψ₁_val : (Polynomial.mapRingHom φ₁).mapMatrix ψ₁.1 =
      θ.1 * (scaleXHom (algebraMap A A₁₂ (a * t₁ ^ k₂))).mapMatrix (θ⁻¹).1 := by
    rw [hψ₁_map, hsum1, hcomp₁, scaleXHom_one, mapMatrix_id]
  have hψ₂_val : (Polynomial.mapRingHom φ₂).mapMatrix ψ₂.1 =
      (scaleXHom (algebraMap A A₁₂ (a * t₁ ^ k₂))).mapMatrix θ.1 := by
    rw [hψ₂_map, hsum2, map_zero, scaleXHom_zero]
    have h0 : (constAtZero A₁₂).mapMatrix (θ⁻¹).1 = 1 := by
      change (GeneralLinearGroup.map (constAtZero A₁₂) θ⁻¹).1 = 1
      rw [map_inv, hθ_eval0, inv_one]; rfl
    rw [h0, Matrix.mul_one]
  have hV_gl : GeneralLinearGroup.map (Polynomial.mapRingHom φ₁) (ψ₁⁻¹ * W₁) =
      GeneralLinearGroup.map (Polynomial.mapRingHom φ₂) (ψ₂ * W₂) := by
    have hψ₁_eq : GeneralLinearGroup.map (Polynomial.mapRingHom φ₁) ψ₁ =
        θ * GeneralLinearGroup.map (scaleXHom (algebraMap A A₁₂ (a * t₁ ^ k₂))) θ⁻¹ :=
      Units.ext hψ₁_val
    have hψ₂_eq : GeneralLinearGroup.map (Polynomial.mapRingHom φ₂) ψ₂ =
        GeneralLinearGroup.map (scaleXHom (algebraMap A A₁₂ (a * t₁ ^ k₂))) θ :=
      Units.ext hψ₂_val
    rw [map_mul _ ψ₁⁻¹ W₁, map_inv, map_mul _ ψ₂ W₂]
    change (GeneralLinearGroup.map (Polynomial.mapRingHom φ₁) ψ₁)⁻¹ * W₁' =
      GeneralLinearGroup.map (Polynomial.mapRingHom φ₂) ψ₂ * W₂'
    rw [hψ₁_eq, hψ₂_eq, _root_.mul_inv_rev, ← map_inv, inv_inv, mul_assoc]
    simp [θ]
  have hψ₁_inv_comm : (ψ₁⁻¹).1 * (constAtZero A₁).mapMatrix E₁ =
      (constAtZero A₁).mapMatrix E₁ * (ψ₁⁻¹).1 := by
    have hE₁_C : Polynomial.C.mapMatrix E₁_0 = (constAtZero A₁).mapMatrix E₁ := by
      rw [show E₁_0 = (Polynomial.evalRingHom 0).mapMatrix E₁ from rfl, ← mapMatrix_comp,
        constAtZero_def]
    rw [hE₁_C] at hψ₁_comm
    calc (ψ₁⁻¹).1 * (constAtZero A₁).mapMatrix E₁
        = (ψ₁⁻¹).1 * ((constAtZero A₁).mapMatrix E₁ * ψ₁.1) * (ψ₁⁻¹).1 := by
            simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = ((ψ₁⁻¹).1 * ψ₁.1) * (constAtZero A₁).mapMatrix E₁ * (ψ₁⁻¹).1 := by
            rw [← hψ₁_comm]; simp only [Matrix.mul_assoc]
      _ = (constAtZero A₁).mapMatrix E₁ * (ψ₁⁻¹).1 := by rw [Units.inv_mul, Matrix.one_mul]
  have hψ₂_comm' : ψ₂.1 * (constAtZero A₂).mapMatrix E₂ =
      (constAtZero A₂).mapMatrix E₂ * ψ₂.1 := by
    have hE₂_C : Polynomial.C.mapMatrix E₂_0 = (constAtZero A₂).mapMatrix E₂ := by
      rw [show E₂_0 = (Polynomial.evalRingHom 0).mapMatrix E₂ from rfl, ← mapMatrix_comp,
        constAtZero_def]
    rwa [hE₂_C] at hψ₂_comm
  exact glue_gl_conj E hu φ₁ hφ₁ φ₂ hφ₂ (ψ₁⁻¹ * W₁) (ψ₂ * W₂) hV_gl
    (conj_left_mul_comm hW₁ hψ₁_inv_comm) (conj_left_mul_comm hW₂ hψ₂_comm')

end Matrix

end
