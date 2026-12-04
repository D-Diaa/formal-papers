module

public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.ContentIdeal

import PaperLib.RingTheory.Ideal.FractionalIdeal.Divisorial

/-!
# Coefficient Submodules, Fractional Content Ideals, Dedekind–Mertens, and Gauss–Prague

For a commutative `A`-algebra `S`, a polynomial `f : S[X]` spans its finitely generated
`A`-coefficient submodule `f.coeffSubmodule A : Submodule A S` (recovering `f.contentIdeal` for
`S = A`, and forming `f.fractionalContent R : FractionalIdeal R⁰ K` over a fraction field `K` of an
integral domain `R`). Building on these invariants, we prove submodule and fractional-content
Dedekind–Mertens stabilization, Gauss–Prague pairwise coefficient integrality over arbitrary
commutative rings, and exact multiplicativity and factor invertibility of
`Polynomial.fractionalContent` over integrally closed domains.

## Main declarations

* `Polynomial.coeffSubmodule`, `Polynomial.fractionalContent`
* `Polynomial.coeffSubmodule_pow_succ_mul_of_degree_le`, `Polynomial.coeffSubmodule_pow_succ_mul`
* `Polynomial.isIntegral_coeff_mul_of_isIntegral_coeff`
* `Polynomial.fractionalContent_pow_succ_mul_of_degree_le`,
  `Polynomial.fractionalContent_pow_succ_mul`, `Polynomial.fractionalContent_mul_of_isUnit_left`,
  `Polynomial.fractionalContent_mul_of_isUnit_right`,
  `Polynomial.isUnit_and_fractionalContent_mul_of_isUnit_mul`
-/

public section

open scoped Polynomial nonZeroDivisors

/-! ### 1. Coefficient Submodules and Fractional Content Ideals -/

namespace Polynomial

section CoeffSubmodule

variable (A : Type*) {S : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-- For a commutative `A`-algebra `S` and `f : S[X]`, `f.coeffSubmodule A` is the finitely generated
`A`-submodule of `S` spanned by the coefficients of `f`. -/
noncomputable def coeffSubmodule (f : S[X]) : Submodule A S :=
  Submodule.span A (f.coeffs : Set S)

/-- Explicit definition of `Polynomial.coeffSubmodule`. -/
theorem coeffSubmodule_def (f : S[X]) :
    f.coeffSubmodule A = Submodule.span A (f.coeffs : Set S) := by rfl

variable {A}

/-- The zero polynomial has bottom coefficient submodule. -/
@[simp, grind =] theorem coeffSubmodule_zero : (0 : S[X]).coeffSubmodule A = ⊥ := by
  simp [coeffSubmodule_def]

/-- `f.coeffSubmodule A = ⊥` if and only if `f = 0`. -/
@[simp, grind =] theorem coeffSubmodule_eq_bot_iff {f : S[X]} : f.coeffSubmodule A = ⊥ ↔ f = 0 := by
  simp only [coeffSubmodule_def, Submodule.span_eq_bot]; refine ⟨?_, fun h ↦ by simp [h]⟩
  contrapose!; exact fun h ↦ ⟨f.leadingCoeff, coeff_mem_coeffs (leadingCoeff_ne_zero.mpr h),
    leadingCoeff_ne_zero.mpr h⟩

/-- Every coefficient `f.coeff n` belongs to `f.coeffSubmodule A`. -/
theorem coeff_mem_coeffSubmodule (f : S[X]) (n : ℕ) : f.coeff n ∈ f.coeffSubmodule A := by
  by_cases h : f.coeff n = 0
  · simp [h]
  · exact Submodule.subset_span (Finset.mem_coe.mpr (coeff_mem_coeffs h))

/-- `f.coeffSubmodule A` is finitely generated over `A`. -/
theorem fg_coeffSubmodule (f : S[X]) : (f.coeffSubmodule A).FG := ⟨f.coeffs, by rfl⟩

/-- When `S = A`, `f.coeffSubmodule A` coincides with `f.contentIdeal`. -/
@[simp, grind =] theorem coeffSubmodule_self (f : A[X]) : f.coeffSubmodule A = f.contentIdeal := by
  rw [coeffSubmodule_def, contentIdeal_def]

/-- The coefficient submodule of a monomial `monomial n s` is `Submodule.span A {s}`. -/
@[simp, grind =] theorem coeffSubmodule_monomial (n : ℕ) (s : S) :
    (monomial n s : S[X]).coeffSubmodule A = Submodule.span A {s} := by
  by_cases hs : s = 0 <;> simp [hs, Set.singleton_zero, coeffSubmodule_def, coeffs_monomial]

/-- The coefficient submodule of a constant polynomial `C s` is `Submodule.span A {s}`. -/
@[simp, grind =] theorem coeffSubmodule_C (s : S) :
    (C s : S[X]).coeffSubmodule A = Submodule.span A {s} := by
  rw [← monomial_zero_left]; exact coeffSubmodule_monomial 0 s

/-- The coefficient submodule of `1 : S[X]` is `1`. -/
@[simp, grind =] theorem coeffSubmodule_one : (1 : S[X]).coeffSubmodule A = 1 := by
  rw [← C_1, coeffSubmodule_C, Submodule.one_eq_span]

/-- Submultiplicativity of `Polynomial.coeffSubmodule` under polynomial multiplication. -/
theorem coeffSubmodule_mul_le (f g : S[X]) :
    (f * g).coeffSubmodule A ≤ f.coeffSubmodule A * g.coeffSubmodule A := by
  rw [coeffSubmodule_def, Submodule.span_le]; intro x hx
  obtain ⟨k, -, rfl⟩ := mem_coeffs_iff.mp (Finset.mem_coe.mp hx); rw [SetLike.mem_coe, coeff_mul]
  exact sum_mem fun ij _ ↦
    Submodule.mul_mem_mul (f.coeff_mem_coeffSubmodule ij.1) (g.coeff_mem_coeffSubmodule ij.2)

end CoeffSubmodule

section FractionalContent

variable (R : Type*) {K : Type*} [CommRing R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- For an integral domain `R` with fraction field `K` and `f : K[X]`, `f.fractionalContent R` is
the fractional ideal of `R` in `K` with underlying `R`-submodule `f.coeffSubmodule R`. -/
noncomputable def fractionalContent (f : K[X]) : FractionalIdeal R⁰ K :=
  ⟨f.coeffSubmodule R, FractionalIdeal.isFractional_of_fg f.fg_coeffSubmodule⟩

/-- Explicit definition of `Polynomial.fractionalContent`. -/
theorem fractionalContent_def (f : K[X]) : f.fractionalContent R =
    ⟨f.coeffSubmodule R, FractionalIdeal.isFractional_of_fg f.fg_coeffSubmodule⟩ := by rfl

variable {R}

/-- The underlying `R`-submodule of `f.fractionalContent R` is `f.coeffSubmodule R`. -/
@[simp, norm_cast, grind =] theorem coe_fractionalContent (f : K[X]) :
    (f.fractionalContent R : Submodule R K) = f.coeffSubmodule R := by rfl

/-- The zero polynomial has zero fractional content ideal. -/
@[simp, grind =] theorem fractionalContent_zero : (0 : K[X]).fractionalContent R = 0 :=
  FractionalIdeal.coeToSubmodule_injective <| by
    change ((0 : K[X]).fractionalContent R : Submodule R K) = (0 : FractionalIdeal R⁰ K)
    rw [coe_fractionalContent, coeffSubmodule_zero, FractionalIdeal.coeToSubmodule_zero]

/-- `f.fractionalContent R = 0` if and only if `f = 0`. -/
@[simp, grind =] theorem fractionalContent_eq_zero_iff {f : K[X]} :
    f.fractionalContent R = 0 ↔ f = 0 := by
  rw [← FractionalIdeal.coeToSubmodule_inj, coe_fractionalContent,
    FractionalIdeal.coeToSubmodule_zero,
    coeffSubmodule_eq_bot_iff]

/-- Every coefficient `f.coeff n` belongs to `f.fractionalContent R`. -/
theorem coeff_mem_fractionalContent (f : K[X]) (n : ℕ) : f.coeff n ∈ f.fractionalContent R :=
  f.coeff_mem_coeffSubmodule n

/-- The fractional content of `monomial n a` is `FractionalIdeal.spanSingleton R⁰ a`. -/
@[simp, grind =] theorem fractionalContent_monomial (n : ℕ) (a : K) :
    (monomial n a : K[X]).fractionalContent R = FractionalIdeal.spanSingleton R⁰ a :=
  FractionalIdeal.coeToSubmodule_injective <| by
    change ((monomial n a : K[X]).fractionalContent R : Submodule R K) =
      (FractionalIdeal.spanSingleton R⁰ a : Submodule R K)
    rw [coe_fractionalContent, coeffSubmodule_monomial,
      FractionalIdeal.coeToSubmodule_spanSingleton]

/-- The fractional content of `C a` is `FractionalIdeal.spanSingleton R⁰ a`. -/
@[simp, grind =] theorem fractionalContent_C (a : K) :
    (C a : K[X]).fractionalContent R = FractionalIdeal.spanSingleton R⁰ a := by
  rw [← monomial_zero_left]; exact fractionalContent_monomial 0 a

/-- The fractional content of `1 : K[X]` is `1`. -/
@[simp, grind =] theorem fractionalContent_one : (1 : K[X]).fractionalContent R = 1 :=
  FractionalIdeal.coeToSubmodule_injective <| by
    change ((1 : K[X]).fractionalContent R : Submodule R K) = (1 : FractionalIdeal R⁰ K)
    rw [coe_fractionalContent, coeffSubmodule_one, FractionalIdeal.coeToSubmodule_one]

/-- The underlying `R`-submodule of `f.fractionalContent R` is finitely generated. -/
theorem fg_fractionalContent (f : K[X]) : ((f.fractionalContent R : Submodule R K)).FG :=
  f.fg_coeffSubmodule

/-- Submultiplicativity of `Polynomial.fractionalContent` under polynomial multiplication. -/
theorem fractionalContent_mul_le (f g : K[X]) :
    (f * g).fractionalContent R ≤ f.fractionalContent R * g.fractionalContent R := by
  rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul,
    coe_fractionalContent,
    coe_fractionalContent, coe_fractionalContent]
  exact coeffSubmodule_mul_le f g

end FractionalContent

/-! ### 2. Dedekind–Mertens Stabilization and Gauss–Prague Integrality -/

section DedekindMertens

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

private lemma submodule_pow_mono {M N : Submodule A S} (h : M ≤ N) : ∀ k : ℕ, M ^ k ≤ N ^ k
  | 0 => by rw [pow_zero, pow_zero]
  | k + 1 => by rw [pow_succ, pow_succ]; exact mul_le_mul (submodule_pow_mono h k) h bot_le bot_le

private lemma span_singleton_add_pow_succ_le (a₀ : S) (M : Submodule A S) :
    ∀ m : ℕ, (Submodule.span A {a₀} + M) ^ (m + 1) ≤
      Submodule.span A {a₀} * (Submodule.span A {a₀} + M) ^ m + M ^ (m + 1)
  | 0 => by
    change (Submodule.span A {a₀} + M) ^ 1 ≤
      Submodule.span A {a₀} * (Submodule.span A {a₀} + M) ^ 0 + M ^ 1
    rw [pow_one, pow_zero, mul_one, pow_one]
  | m + 1 => by
    have ih := span_singleton_add_pow_succ_le a₀ M m
    set J := Submodule.span A {a₀}; set P := J + M
    calc P ^ (m + 2) = P ^ (m + 1) * P := pow_succ P (m + 1)
      _ ≤ (J * P ^ m + M ^ (m + 1)) * P := mul_le_mul_left ih P
      _ = J * P ^ (m + 1) + (M ^ (m + 1) * J + M ^ (m + 2)) := by
          rw [add_mul, mul_assoc J (P ^ m) P, ← pow_succ P m, mul_add (M ^ (m + 1)) J M,
            ← pow_succ M (m + 1)]
      _ ≤ J * P ^ (m + 1) + (J * P ^ (m + 1) + M ^ (m + 2)) :=
          add_le_add_right (add_le_add_left (mul_comm (M ^ (m + 1)) J ▸
            mul_le_mul_right (submodule_pow_mono le_add_self (m + 1)) J) _) _
      _ = J * P ^ (m + 1) + M ^ (m + 2) :=
          (add_assoc _ _ _).symm.trans (congr_arg (· + M ^ (m + 2)) (sup_idem _))

private lemma coeffSubmodule_eq_span_coeff_zero_add_divX (f : S[X]) :
    f.coeffSubmodule A = Submodule.span A {f.coeff 0} + f.divX.coeffSubmodule A := by
  refine le_antisymm ?_ (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (f.coeff_mem_coeffSubmodule 0))) ?_)
  · rw [coeffSubmodule_def, Submodule.span_le]; intro x hx
    obtain ⟨k, -, rfl⟩ := mem_coeffs_iff.mp (Finset.mem_coe.mp hx)
    cases k with
    | zero => exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    | succ k =>
      rw [SetLike.mem_coe, ← coeff_divX]; exact Submodule.mem_sup_right
        (f.divX.coeff_mem_coeffSubmodule k)
  · rw [coeffSubmodule_def, Submodule.span_le]; intro x hx
    obtain ⟨k, -, rfl⟩ := mem_coeffs_iff.mp (Finset.mem_coe.mp hx)
    rw [SetLike.mem_coe, coeff_divX]; exact f.coeff_mem_coeffSubmodule (k + 1)

private lemma coeffSubmodule_C_mul_le (a : S) (f : S[X]) :
    (C a * f).coeffSubmodule A ≤ Submodule.span A {a} * f.coeffSubmodule A := by
  rw [← coeffSubmodule_C (A := A) a]; exact coeffSubmodule_mul_le (C a) f

private lemma coeffSubmodule_sub_le (f g : S[X]) :
    (f - g).coeffSubmodule A ≤ f.coeffSubmodule A + g.coeffSubmodule A := by
  rw [coeffSubmodule_def, Submodule.span_le]; intro x hx
  obtain ⟨k, -, rfl⟩ := mem_coeffs_iff.mp (Finset.mem_coe.mp hx)
  rw [SetLike.mem_coe, coeff_sub, sub_eq_add_neg]
  exact Submodule.add_mem_sup (f.coeff_mem_coeffSubmodule k)
    (neg_mem (g.coeff_mem_coeffSubmodule k))

private lemma coeffSubmodule_mul_C (f : S[X]) (b : S) :
    (f * C b).coeffSubmodule A = f.coeffSubmodule A * Submodule.span A {b} := by
  refine le_antisymm (coeffSubmodule_C (A := A) b ▸ coeffSubmodule_mul_le f (C b)) ?_
  rw [coeffSubmodule_def, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨u, hu, v, hv, rfl⟩
  obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.mp (Finset.mem_coe.mp hu)
  rw [Set.mem_singleton_iff.mp hv]; change f.coeff i * b ∈ (f * C b).coeffSubmodule A
  rw [← coeff_mul_C]; exact (f * C b).coeff_mem_coeffSubmodule i

private lemma degree_divX_le_of_degree_le_succ {f : S[X]} {m : ℕ}
    (hf : f.degree ≤ ((m + 1 : ℕ) : WithBot ℕ)) : f.divX.degree ≤ m := by
  rw [degree_le_iff_coeff_zero] at hf ⊢; intro k hk; rw [coeff_divX]
  exact hf (k + 1) (WithBot.coe_lt_coe.mpr (Nat.add_lt_add_right (WithBot.coe_lt_coe.mp hk) 1))

private lemma coeffSubmodule_dedekind_mertens_aux :
    ∀ N : ℕ, ∀ {n m : ℕ}, n + m = N → ∀ {f g : S[X]}, f.degree ≤ n → g.degree ≤ m →
      f.coeffSubmodule A ^ (m + 1) * g.coeffSubmodule A ≤
        f.coeffSubmodule A ^ m * (f * g).coeffSubmodule A := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro n m hNM f g hf hg
    cases m with
    | zero =>
      rw [Nat.cast_zero] at hg
      rw [pow_one, pow_zero, one_mul, eq_C_of_degree_le_zero hg, coeffSubmodule_C,
        ← coeffSubmodule_mul_C]
    | succ m =>
      set a₀ := f.coeff 0; set b₀ := g.coeff 0; set f₁ := f.divX; set g₁ := g.divX
      set Ja := Submodule.span A {a₀}; set Jb := Submodule.span A {b₀}
      have hf_eq : f = C a₀ + X * f₁ := by rw [add_comm]; exact (X_mul_divX_add f).symm
      have hg_eq : g = C b₀ + X * g₁ := by rw [add_comm]; exact (X_mul_divX_add g).symm
      set h : S[X] := C a₀ * g₁ + C b₀ * f₁ + X * (f₁ * g₁)
      have hfg_eq : f * g = C (a₀ * b₀) + X * h := by rw [hf_eq, hg_eq, C_mul]; ring
      have ha₀b₀ : Ja * Jb ≤ (f * g).coeffSubmodule A := by
        rw [Submodule.span_mul_span, Set.singleton_mul_singleton, Submodule.span_le,
          Set.singleton_subset_iff, SetLike.mem_coe, ← mul_coeff_zero f g]
        exact (f * g).coeff_mem_coeffSubmodule 0
      have hh_le : h.coeffSubmodule A ≤ (f * g).coeffSubmodule A := by
        rw [coeffSubmodule_def, Submodule.span_le]; intro x hx
        obtain ⟨k, -, rfl⟩ := mem_coeffs_iff.mp (Finset.mem_coe.mp hx)
        have hcoeff : (f * g).coeff (k + 1) = h.coeff k := by
          rw [hfg_eq, coeff_add, coeff_C_succ, zero_add, coeff_X_mul]
        rw [SetLike.mem_coe, ← hcoeff]; exact (f * g).coeff_mem_coeffSubmodule (k + 1)
      have hf_sub : f.coeffSubmodule A = Ja + f₁.coeffSubmodule A :=
        coeffSubmodule_eq_span_coeff_zero_add_divX f
      have hg_sub : g.coeffSubmodule A = Jb + g₁.coeffSubmodule A :=
        coeffSubmodule_eq_span_coeff_zero_add_divX g
      have hJa_le : Ja ≤ f.coeffSubmodule A := hf_sub ▸ le_self_add
      have hf₁_le : f₁.coeffSubmodule A ≤ f.coeffSubmodule A := hf_sub ▸ le_add_self
      have ih_g := ih (n + m) (by omega) rfl hf (degree_divX_le_of_degree_le_succ hg)
      have hfg₁_le : (f * g₁).coeffSubmodule A ≤
          (f * g).coeffSubmodule A + Jb * f₁.coeffSubmodule A := by
        rw [show f * g₁ = h - C b₀ * f₁ by simp only [h, hf_eq]; ring]
        exact (coeffSubmodule_sub_le _ _).trans
          (add_le_add hh_le (coeffSubmodule_C_mul_le b₀ f₁))
      have hJa_g₁ : Ja * (f.coeffSubmodule A ^ (m + 1) * g₁.coeffSubmodule A) ≤
          f.coeffSubmodule A ^ (m + 1) * (f * g).coeffSubmodule A := by
        calc Ja * (f.coeffSubmodule A ^ (m + 1) * g₁.coeffSubmodule A)
            ≤ Ja * (f.coeffSubmodule A ^ m *
                ((f * g).coeffSubmodule A + Jb * f₁.coeffSubmodule A)) :=
              mul_le_mul_right (ih_g.trans (mul_le_mul_right hfg₁_le _)) Ja
          _ = (Ja * f.coeffSubmodule A ^ m) * (f * g).coeffSubmodule A +
                (Ja * Jb) * (f.coeffSubmodule A ^ m * f₁.coeffSubmodule A) := by
              rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc]; congr 1
              simp only [mul_assoc, mul_left_comm (f.coeffSubmodule A ^ m) Jb]
          _ ≤ f.coeffSubmodule A ^ (m + 1) * (f * g).coeffSubmodule A +
                (f * g).coeffSubmodule A * (f.coeffSubmodule A ^ m * f.coeffSubmodule A) := by
              refine add_le_add ?_ (mul_le_mul ha₀b₀ (mul_le_mul_right hf₁_le _) bot_le bot_le)
              rw [pow_succ']; exact mul_le_mul_left (mul_le_mul_left hJa_le _) _
          _ = f.coeffSubmodule A ^ (m + 1) * (f * g).coeffSubmodule A := by
              rw [← pow_succ, mul_comm ((f * g).coeffSubmodule A)]; exact sup_idem _
      have hpow : f.coeffSubmodule A ^ (m + 2) ≤
          Ja * f.coeffSubmodule A ^ (m + 1) + f₁.coeffSubmodule A ^ (m + 2) :=
        hf_sub ▸ span_singleton_add_pow_succ_le a₀ (f₁.coeffSubmodule A) (m + 1)
      refine (mul_le_mul_left hpow _).trans ((add_mul _ _ _).le.trans (sup_le ?_ ?_))
      · rw [hg_sub, mul_add]; refine sup_le ?_ (by rw [mul_assoc]; exact hJa_g₁)
        rw [mul_comm Ja, mul_assoc]; exact mul_le_mul_right ha₀b₀ _
      · cases n with
        | zero =>
          rw [Nat.cast_zero] at hf
          have hf₁0 : f₁ = 0 := by rw [show f₁ = f.divX from rfl, eq_C_of_degree_le_zero hf, divX_C]
          simp [hf₁0]
        | succ n =>
          have ih_f := ih (n + (m + 1)) (by omega) rfl (degree_divX_le_of_degree_le_succ hf) hg
          have hf₁g_le : (f₁ * g).coeffSubmodule A ≤
              (f * g).coeffSubmodule A + Ja * g₁.coeffSubmodule A := by
            rw [show f₁ * g = h - C a₀ * g₁ by simp only [h, hg_eq]; ring]
            exact (coeffSubmodule_sub_le _ _).trans
              (add_le_add hh_le (coeffSubmodule_C_mul_le a₀ g₁))
          calc f₁.coeffSubmodule A ^ (m + 2) * g.coeffSubmodule A
              ≤ f.coeffSubmodule A ^ (m + 1) *
                  ((f * g).coeffSubmodule A + Ja * g₁.coeffSubmodule A) :=
                ih_f.trans (mul_le_mul (submodule_pow_mono hf₁_le (m + 1)) hf₁g_le bot_le bot_le)
            _ = f.coeffSubmodule A ^ (m + 1) * (f * g).coeffSubmodule A +
                  Ja * (f.coeffSubmodule A ^ (m + 1) * g₁.coeffSubmodule A) := by
                rw [mul_add, ← mul_assoc, mul_comm (f.coeffSubmodule A ^ (m + 1)) Ja, mul_assoc]
            _ ≤ f.coeffSubmodule A ^ (m + 1) * (f * g).coeffSubmodule A := sup_le le_rfl hJa_g₁

/-- Submodule Dedekind–Mertens lemma at any degree bound `g.degree ≤ m`:
`f.coeffSubmodule A ^ (m + 1) * g.coeffSubmodule A = f.coeffSubmodule A ^ m *
(f * g).coeffSubmodule A`. -/
theorem coeffSubmodule_pow_succ_mul_of_degree_le (f : S[X]) {g : S[X]} {m : ℕ}
    (hg : g.degree ≤ m) :
    f.coeffSubmodule A ^ (m + 1) * g.coeffSubmodule A =
      f.coeffSubmodule A ^ m * (f * g).coeffSubmodule A := by
  refine le_antisymm
    (coeffSubmodule_dedekind_mertens_aux (Polynomial.natDegree f + m) rfl degree_le_natDegree hg) ?_
  rw [pow_succ, mul_assoc]; exact mul_le_mul_right (coeffSubmodule_mul_le f g) _

/-- Submodule Dedekind–Mertens lemma at `m = Polynomial.natDegree g` (including `g = 0`). -/
theorem coeffSubmodule_pow_succ_mul (f g : S[X]) :
    f.coeffSubmodule A ^ (Polynomial.natDegree g + 1) * g.coeffSubmodule A =
      f.coeffSubmodule A ^ Polynomial.natDegree g * (f * g).coeffSubmodule A :=
  coeffSubmodule_pow_succ_mul_of_degree_le f degree_le_natDegree

end DedekindMertens

section GaussPrague

private lemma isIntegral_of_mul_mem_submodule_containing_one {B S : Type*}
    [CommRing B] [CommRing S] [Algebra B S] (M : Submodule B S) (h1 : (1 : S) ∈ M) (hfg : M.FG)
    (x : S) (hx : ∀ m ∈ M, x * m ∈ M) : IsIntegral B x := by
  have : Module.Finite B M := Module.Finite.iff_fg.mpr hfg
  let L : M →ₗ[B] M :=
    { toFun := fun m ↦ ⟨x * m.1, hx m.1 m.2⟩
      map_add' := fun m₁ m₂ ↦ Subtype.ext (mul_add x m₁.1 m₂.1)
      map_smul' := fun b m ↦ Subtype.ext (mul_smul_comm b x m.1) }
  obtain ⟨p, hpm, hpL⟩ := LinearMap.exists_monic_and_aeval_eq_zero B L
  have hpow : ∀ n : ℕ, ((L ^ n) ⟨1, h1⟩).1 = x ^ n := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]; exact (congr_arg (x * ·) ih).trans (pow_succ' x n).symm
  have heval : ∀ q : B[X], ((aeval L q) ⟨1, h1⟩).1 = aeval x q := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, Submodule.coe_add, h₁, h₂, map_add]
    | monomial n b =>
      rw [aeval_monomial, aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
        Submodule.coe_smul_of_tower, hpow n, Algebra.smul_def]
  exact ⟨p, hpm, by rw [← aeval_def, ← heval p, hpL, LinearMap.zero_apply, ZeroMemClass.coe_zero]⟩

private lemma submodule_fg_pow {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
    {P : Submodule B S} (hP : P.FG) : ∀ r : ℕ, (P ^ r).FG
  | 0 => by rw [pow_zero, Submodule.one_eq_span]; exact ⟨{1}, by simp⟩
  | r + 1 => by rw [pow_succ]; exact (submodule_fg_pow hP r).mul hP

private lemma submodule_fg_sum_range {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
    (F : ℕ → Submodule B S) (hF : ∀ r, (F r).FG) : ∀ k : ℕ, (∑ r ∈ Finset.range k, F r).FG
  | 0 => by rw [Finset.range_zero, Finset.sum_empty]; exact Submodule.fg_bot
  | k + 1 => by rw [Finset.sum_range_succ]; exact (submodule_fg_sum_range F hF k).sup (hF k)

private lemma submodule_le_sum_range {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
    (F : ℕ → Submodule B S) : ∀ k : ℕ, ∀ s < k, F s ≤ ∑ r ∈ Finset.range k, F r
  | 0, s, hs => absurd hs (Nat.not_lt_zero s)
  | k + 1, s, hs => by
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hlt | rfl
    · exact (submodule_le_sum_range F k s hlt).trans le_self_add
    · exact le_add_self

private lemma submodule_mul_sum_range_le {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
    (P M : Submodule B S) (F : ℕ → Submodule B S) :
    ∀ k : ℕ, (∀ r < k, P * F r ≤ M) → P * (∑ r ∈ Finset.range k, F r) ≤ M
  | 0, _ => by
    rw [Finset.range_zero, Finset.sum_empty]; change P * (⊥ : Submodule B S) ≤ M
    rw [Submodule.mul_bot]; exact bot_le
  | k + 1, h => by
    rw [Finset.sum_range_succ, mul_add]
    exact sup_le (submodule_mul_sum_range_le P M F k fun r hr ↦ h r (Nat.lt_succ_of_lt hr))
      (h k (Nat.lt_succ_self k))

/-- Gauss–Prague coefficient integrality theorem: for any commutative ring `R`, commutative
`R`-algebra `S`, and polynomials `f, g : S[X]`, if every coefficient `(f * g).coeff k` is integral
over `R`, then for all `i, j : ℕ` the pairwise coefficient product `f.coeff i * g.coeff j` is
integral over `R`. -/
theorem isIntegral_coeff_mul_of_isIntegral_coeff {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {f g : S[X]} (hfg : ∀ k, IsIntegral R ((f * g).coeff k)) (i j : ℕ) :
    IsIntegral R (f.coeff i * g.coeff j) := by
  let B := integralClosure R S
  have hfgB : (f * g).coeffSubmodule B ≤ 1 := by
    rw [coeffSubmodule_def, Submodule.span_le]; intro x hx
    obtain ⟨k, -, rfl⟩ := mem_coeffs_iff.mp (Finset.mem_coe.mp hx)
    rw [SetLike.mem_coe, Submodule.mem_one]; exact ⟨⟨(f * g).coeff k, hfg k⟩, rfl⟩
  let m := Polynomial.natDegree g; let P : Submodule B S := f.coeffSubmodule B * g.coeffSubmodule B
  have hstab : P ^ (m + 1) ≤ P ^ m := by
    calc P ^ (m + 1)
        = (f.coeffSubmodule B ^ (m + 1) * g.coeffSubmodule B) * g.coeffSubmodule B ^ m := by
          rw [mul_pow, pow_succ (g.coeffSubmodule B) m, ← mul_assoc,
            mul_right_comm (f.coeffSubmodule B ^ (m + 1)) (g.coeffSubmodule B ^ m)]
      _ = (f.coeffSubmodule B ^ m * (f * g).coeffSubmodule B) * g.coeffSubmodule B ^ m := by
          rw [coeffSubmodule_pow_succ_mul_of_degree_le f (m := m) degree_le_natDegree]
      _ ≤ (f.coeffSubmodule B ^ m * 1) * g.coeffSubmodule B ^ m :=
          mul_le_mul_left (mul_le_mul_right hfgB _) _
      _ = P ^ m := by rw [mul_one, ← mul_pow]
  let M : Submodule B S := ∑ r ∈ Finset.range (m + 1), P ^ r
  have hle_M : ∀ r ≤ m, P ^ r ≤ M := fun r hr ↦
    submodule_le_sum_range (fun t ↦ P ^ t) (m + 1) r (Nat.lt_succ_of_le hr)
  have h1 : (1 : S) ∈ M :=
    hle_M 0 (Nat.zero_le m) (by rw [pow_zero]; exact Submodule.one_le.mp le_rfl)
  have hM_fg : M.FG := submodule_fg_sum_range (fun r ↦ P ^ r)
    (submodule_fg_pow (f.fg_coeffSubmodule.mul g.fg_coeffSubmodule)) (m + 1)
  have hPM : P * M ≤ M := submodule_mul_sum_range_le P M (fun r ↦ P ^ r) (m + 1) fun r hr ↦ by
    rw [← pow_succ']
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
    · exact hle_M (r + 1) hlt
    · exact hstab.trans (hle_M m le_rfl)
  have hij : f.coeff i * g.coeff j ∈ P :=
    Submodule.mul_mem_mul (f.coeff_mem_coeffSubmodule i) (g.coeff_mem_coeffSubmodule j)
  exact isIntegral_trans _ (isIntegral_of_mul_mem_submodule_containing_one M h1 hM_fg _
    fun y hy ↦ hPM (Submodule.mul_mem_mul hij hy))

end GaussPrague

section FractionalContentDedekindMertens

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Fractional content Dedekind–Mertens stabilization at any degree bound `g.degree ≤ m`. -/
theorem fractionalContent_pow_succ_mul_of_degree_le (f : K[X]) {g : K[X]} {m : ℕ}
    (hg : g.degree ≤ m) :
    f.fractionalContent R ^ (m + 1) * g.fractionalContent R =
      f.fractionalContent R ^ m * (f * g).fractionalContent R :=
  FractionalIdeal.coeToSubmodule_injective <| by
    change ((f.fractionalContent R ^ (m + 1) * g.fractionalContent R :
      FractionalIdeal R⁰ K) : Submodule R K) = _
    simp only [FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.coeToSubmodule_pow,
      coe_fractionalContent]
    exact coeffSubmodule_pow_succ_mul_of_degree_le f hg

/-- Fractional content Dedekind–Mertens stabilization at `Polynomial.natDegree g` (including
`g = 0`). -/
theorem fractionalContent_pow_succ_mul (f g : K[X]) :
    f.fractionalContent R ^ (Polynomial.natDegree g + 1) * g.fractionalContent R =
      f.fractionalContent R ^ Polynomial.natDegree g * (f * g).fractionalContent R :=
  fractionalContent_pow_succ_mul_of_degree_le f degree_le_natDegree

/-- Whenever `f.fractionalContent R` is an invertible fractional ideal, fractional content is
multiplicative on `f * g` for every `g : K[X]`. -/
theorem fractionalContent_mul_of_isUnit_left {f : K[X]} (hf : IsUnit (f.fractionalContent R))
    (g : K[X]) :
    (f * g).fractionalContent R = f.fractionalContent R * g.fractionalContent R := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ : IsUnit (f.fractionalContent R ^ Polynomial.natDegree g) := by
    rw [← hu]; exact (u ^ Polynomial.natDegree g).isUnit
  have hstab := fractionalContent_pow_succ_mul (R := R) f g
  rw [pow_succ, mul_assoc, ← hv] at hstab; exact v.mul_right_inj.mp hstab.symm

/-- Whenever `g.fractionalContent R` is an invertible fractional ideal, fractional content is
multiplicative on `f * g` for every `f : K[X]`. -/
theorem fractionalContent_mul_of_isUnit_right (f : K[X]) {g : K[X]}
    (hg : IsUnit (g.fractionalContent R)) :
    (f * g).fractionalContent R = f.fractionalContent R * g.fractionalContent R := by
  rw [mul_comm f g, fractionalContent_mul_of_isUnit_left hg f, mul_comm]

/-- Over an integrally closed domain `R` with fraction field `K`, if `(f * g).fractionalContent R`
is an invertible fractional ideal of `R`, then both `f.fractionalContent R` and
`g.fractionalContent R` are invertible fractional ideals satisfying
`f.fractionalContent R * g.fractionalContent R = (f * g).fractionalContent R`. -/
theorem isUnit_and_fractionalContent_mul_of_isUnit_mul [IsDomain R] [IsIntegrallyClosed R]
    {f g : K[X]}
    (hfg : IsUnit ((f * g).fractionalContent R)) :
    IsUnit (f.fractionalContent R) ∧ IsUnit (g.fractionalContent R) ∧
      f.fractionalContent R * g.fractionalContent R = (f * g).fractionalContent R := by
  have hinv_cancel : (f * g).fractionalContent R * ((f * g).fractionalContent R)⁻¹ = 1 :=
    (FractionalIdeal.mul_inv_cancel_iff_isUnit K).mpr hfg
  have hf_cnt_ne : f.fractionalContent R ≠ 0 := fractionalContent_eq_zero_iff.not.mpr fun hf0 ↦
    FractionalIdeal.ne_zero_of_mul_eq_one _ _ hinv_cancel (by simp [hf0])
  let m := Polynomial.natDegree g; let J : FractionalIdeal R⁰ K := f.fractionalContent R ^ m
  have hJ_ne : J ≠ 0 := by
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ f.fractionalContent R, x ≠ 0 := by
      by_contra! h; exact hf_cnt_ne (FractionalIdeal.eq_zero_iff.mpr h)
    have hpow_mem : ∀ k : ℕ, x ^ k ∈ f.fractionalContent R ^ k := fun k ↦ by
      induction k with
      | zero => rw [pow_zero, pow_zero]; exact FractionalIdeal.one_mem_one R⁰
      | succ k ih => rw [pow_succ, pow_succ]; exact FractionalIdeal.mul_mem_mul ih hx
    exact fun h0 ↦ pow_ne_zero m hx0 ((FractionalIdeal.mem_zero_iff R⁰).mp (h0 ▸ hpow_mem m))
  have hdiv_self : J / J = 1 := PaperLib.FractionalIdeal.div_self_eq_one_of_fg hJ_ne <| by
    rw [FractionalIdeal.coeToSubmodule_pow, coe_fractionalContent]
    exact submodule_fg_pow f.fg_coeffSubmodule m
  have hstab : J * (f.fractionalContent R * g.fractionalContent R *
      ((f * g).fractionalContent R)⁻¹) = J := by
    calc J * (f.fractionalContent R * g.fractionalContent R * ((f * g).fractionalContent R)⁻¹)
        = (f.fractionalContent R ^ (m + 1) * g.fractionalContent R) *
            ((f * g).fractionalContent R)⁻¹ := by simp only [J, pow_succ, mul_assoc]
      _ = J * ((f * g).fractionalContent R * ((f * g).fractionalContent R)⁻¹) := by
          rw [fractionalContent_pow_succ_mul_of_degree_le f (m := m) degree_le_natDegree, mul_assoc]
      _ = J := by rw [hinv_cancel, mul_one]
  have heq_one : f.fractionalContent R * g.fractionalContent R *
      ((f * g).fractionalContent R)⁻¹ = 1 :=
    le_antisymm (by rw [← hdiv_self, FractionalIdeal.le_div_iff_mul_le hJ_ne, mul_comm, hstab])
      (hinv_cancel ▸ mul_le_mul_left (fractionalContent_mul_le f g) _)
  have hf_unit : IsUnit (f.fractionalContent R) :=
    .of_mul_eq_one (g.fractionalContent R * ((f * g).fractionalContent R)⁻¹)
      (by rwa [← mul_assoc])
  have hg_unit : IsUnit (g.fractionalContent R) :=
    .of_mul_eq_one (((f * g).fractionalContent R)⁻¹ * f.fractionalContent R)
      (by rwa [← mul_assoc, mul_comm _ (f.fractionalContent R), ← mul_assoc])
  exact ⟨hf_unit, hg_unit, (fractionalContent_mul_of_isUnit_left hf_unit g).symm⟩

end FractionalContentDedekindMertens

end Polynomial

end
