module

public import PaperLib.NumberTheory.AlgebraicIntegers.RealWeil
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.RingTheory.Polynomial.Cyclotomic.Reflect

/-!
# Cosine Minimal Polynomials and Lehmer's $\Psi_d$ Factorization

This module develops the exact algebraic and trigonometric theory of the minimal polynomials of
$2 \cos(2\pi k / d)$ and $\cos(2\pi k / d)$ over $\mathbb{Z}$ and $\mathbb{Q}$, together with
Lehmer's integral polynomials $\Psi_d(X) \in R[X]$ and Gürtaş's Chebyshev factorization of
$U_{n-1}$.

Specifically, we formalize:
1. **Reduced cosine index sets (`PaperLib.Cyclotomic.cosHalfIndices`)**: the finite set
   $\{k \in \mathbb{N} : 1 \le k < d / 2,\, \gcd(k, d) = 1\}$ of cardinality $\varphi(d) / 2$ for
   $d > 2$, indexing the distinct roots $\cos(2\pi k / d)$ of $\Psi_d$.
2. **Integral minimal polynomials of $2\cos(2\pi k / d)$ (`PaperLib.Cyclotomic.twoCosMinpolyInt`)**:
   defined as $X - 2$ for $d = 1$, $X + 2$ for $d = 2$, and the Chebyshev--Joukowsky descent
   `Polynomial.realWeilDescentPoly 1 (d.totient / 2) (cyclotomic d ℤ)` for $d > 2$. We prove
   monicity, degree $\varphi(d)/2$, irreducibility over $\mathbb{Z}$, annihilation of
   $2\cos(2\pi k / d)$, and exact equality with the rational minimal polynomial of
   $2\cos(2\pi k / d)$.
3. **Lehmer's cosine minimal polynomials (`PaperLib.Cyclotomic.lehmerPsi`)**: the rescaled
   polynomials $\Psi_d(X) = P_d(2X) \in R[X]$ over arbitrary commutative rings $R$, their
   functoriality under ring homomorphisms and `aeval`, degrees and leading coefficients
   $2^{\varphi(d)/2}$, real root factorization
   $\Psi_d(X) = \prod_{k \in S_{d/2}} 2(X - \cos(2\pi k / d))$, rational minimal polynomial of
   $\cos(2\pi k / d)$, irreducibility over $\mathbb{Q}$ (with failure of irreducibility over
   $\mathbb{Z}$ at $d = 1, 4$), and injectivity up to association over $\mathbb{Q}$.
4. **Sign-flip symmetry and Gürtaş's Chebyshev factorization**: for odd $k \ge 1$,
   $\Psi_{2k}(X) = (-1)^{\deg \Psi_k} \Psi_k(-X)$, and for all $n \ge 1$,
   $U_{n-1}(X) = \prod_{d \mid 2n,\, d > 2} \Psi_d(X)$ over any commutative ring $R$.
5. **Low-degree witnesses**: explicit formulas for $\Psi_3, \Psi_4, \Psi_6, \Psi_8, \Psi_{12}$ over
   any commutative ring $R$.

## Main declarations

- `PaperLib.Cyclotomic.cosHalfIndices`, `PaperLib.Cyclotomic.cosHalfIndices_def`,
  `PaperLib.Cyclotomic.mem_cosHalfIndices`, `PaperLib.Cyclotomic.card_cosHalfIndices`: reduced
  half-interval coprime index set of cardinality $\varphi(d)/2$.
- `PaperLib.Cyclotomic.twoCosMinpolyInt`, `PaperLib.Cyclotomic.isQReciprocalPoly_cyclotomic`,
  `PaperLib.Cyclotomic.weilLiftPoly_twoCosMinpolyInt`,
  `PaperLib.Cyclotomic.twoCosMinpolyInt_eq_of_weilLiftPoly_eq`,
  `PaperLib.Cyclotomic.monic_twoCosMinpolyInt`, `PaperLib.Cyclotomic.natDegree_twoCosMinpolyInt`,
  `PaperLib.Cyclotomic.irreducible_twoCosMinpolyInt`,
  `PaperLib.Cyclotomic.aeval_twoCosMinpolyInt_two_mul_cos`,
  `PaperLib.Cyclotomic.minpoly_two_mul_cos_two_pi_div`: integral minimal polynomial of
  $2\cos(2\pi k/d)$.
- `PaperLib.Cyclotomic.lehmerPsi`, `PaperLib.Cyclotomic.lehmerPsi_def`,
  `PaperLib.Cyclotomic.map_lehmerPsi`, `PaperLib.Cyclotomic.aeval_lehmerPsi`,
  `PaperLib.Cyclotomic.algebraMap_eval_lehmerPsi`, `PaperLib.Cyclotomic.natDegree_lehmerPsi`,
  `PaperLib.Cyclotomic.leadingCoeff_lehmerPsi`,
  `PaperLib.Cyclotomic.lehmerPsi_eq_prod_cosHalfIndices`,
  `PaperLib.Cyclotomic.minpoly_cos_two_pi_div_mul`, `PaperLib.Cyclotomic.minpoly_cos_two_pi_div`,
  `PaperLib.Cyclotomic.irreducible_lehmerPsi_rat`,
  `PaperLib.Cyclotomic.associated_lehmerPsi_rat_iff`, `PaperLib.Cyclotomic.lehmerPsi_rat_injOn`:
  Lehmer's $\Psi_d$ polynomials and rational cosine minimal polynomials.
- `PaperLib.Cyclotomic.lehmerPsi_two_mul_of_odd`,
  `PaperLib.Cyclotomic.prod_lehmerPsi_eq_chebyshevU`,
  `PaperLib.Cyclotomic.prod_lehmerPsi_eq_chebyshevU_succ`: sign-flip symmetry and Gürtaş's
  factorization of $U_{n-1}$ and $U_n$.
- `PaperLib.Cyclotomic.lehmerPsi_three`, `PaperLib.Cyclotomic.lehmerPsi_four`,
  `PaperLib.Cyclotomic.lehmerPsi_six`, `PaperLib.Cyclotomic.lehmerPsi_eight`,
  `PaperLib.Cyclotomic.lehmerPsi_twelve`: concrete low-degree witnesses.
-/

public section

namespace PaperLib.Cyclotomic

open Polynomial
open scoped BigOperators

section CosHalfIndices

/-- The finite set of reduced positive integers $k$ with $1 \le k < d / 2$ and $\gcd(k, d) = 1$,
indexing the distinct roots $\cos(2\pi k / d)$ of $\Psi_d$. -/
def cosHalfIndices (d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((d - 1) / 2)).filter fun k ↦ Nat.Coprime k d

/-- Definitional unfolding of `PaperLib.Cyclotomic.cosHalfIndices`. -/
lemma cosHalfIndices_def (d : ℕ) :
    cosHalfIndices d = (Finset.Icc 1 ((d - 1) / 2)).filter fun k ↦ Nat.Coprime k d := by
  rfl

/-- Membership characterization for `PaperLib.Cyclotomic.cosHalfIndices`. -/
@[simp]
theorem mem_cosHalfIndices {d k : ℕ} :
    k ∈ cosHalfIndices d ↔ 1 ≤ k ∧ 2 * k < d ∧ Nat.Coprime k d := by
  rw [cosHalfIndices_def, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hk1, hkd⟩, hcop⟩
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)] at hkd
    exact ⟨hk1, by omega, hcop⟩
  · rintro ⟨hk1, hkd, hcop⟩
    refine ⟨⟨hk1, ?_⟩, hcop⟩
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    omega

/-- At $d = 0$, `PaperLib.Cyclotomic.cosHalfIndices 0` is empty. -/
@[simp]
theorem cosHalfIndices_zero : cosHalfIndices 0 = ∅ := by
  ext k
  simp

/-- At $d = 1$, `PaperLib.Cyclotomic.cosHalfIndices 1` is empty. -/
@[simp]
theorem cosHalfIndices_one : cosHalfIndices 1 = ∅ := by
  ext k
  simp only [mem_cosHalfIndices, Finset.notMem_empty, iff_false, not_and]
  intro hk1 h2k
  omega

/-- At $d = 2$, `PaperLib.Cyclotomic.cosHalfIndices 2` is empty. -/
@[simp]
theorem cosHalfIndices_two : cosHalfIndices 2 = ∅ := by
  ext k
  simp only [mem_cosHalfIndices, Finset.notMem_empty, iff_false, not_and]
  intro hk1 h2k
  omega

private lemma coprime_sub_self_iff {d k : ℕ} (hk : k ≤ d) :
    Nat.Coprime (d - k) d ↔ Nat.Coprime k d := by
  have h1 : ∀ a b : ℕ, a ≤ b → Nat.Coprime a b → Nat.Coprime (b - a) b := by
    intro a b hab hcop
    rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
    refine Nat.eq_one_of_dvd_one ?_
    rw [← hcop]
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (b - a) b)
    have hdiv : (b - a).gcd b ∣ b - (b - a) :=
      Nat.dvd_sub (Nat.gcd_dvd_right (b - a) b) (Nat.gcd_dvd_left (b - a) b)
    simpa [Nat.sub_sub_self hab] using hdiv
  exact ⟨fun h ↦ by simpa [Nat.sub_sub_self hk] using h1 (d - k) d (Nat.sub_le d k) h,
    h1 k d hk⟩

/-- For $d > 2$, the reduced half-interval index set `PaperLib.Cyclotomic.cosHalfIndices d` has
cardinality $\varphi(d) / 2$. -/
theorem card_cosHalfIndices {d : ℕ} (hd : 2 < d) :
    (cosHalfIndices d).card = d.totient / 2 := by
  set S : Finset ℕ := (Finset.range d).filter fun k ↦ Nat.Coprime k d
  have hS_card : S.card = d.totient := by
    rw [Nat.totient_eq_card_coprime]
    refine congrArg Finset.card (Finset.filter_congr fun k _ ↦ Nat.coprime_comm)
  set T : Finset ℕ := (cosHalfIndices d).image (d - ·)
  have hdisj : Disjoint (cosHalfIndices d) T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    rw [mem_cosHalfIndices] at hx
    rw [Finset.mem_image] at hxT
    rcases hxT with ⟨y, hy, rfl⟩
    rw [mem_cosHalfIndices] at hy
    omega
  have hunion : S = cosHalfIndices d ∪ T := by
    ext k
    simp only [S, T, Finset.mem_filter, Finset.mem_range, Finset.mem_union, mem_cosHalfIndices,
      Finset.mem_image]
    constructor
    · rintro ⟨hkd, hcop⟩
      have hk0 : 0 < k := by
        rcases eq_or_ne k 0 with rfl | hne
        · simp only [Nat.coprime_zero_left] at hcop
          omega
        · exact Nat.pos_of_ne_zero hne
      have hne_half : 2 * k ≠ d := by
        intro heq
        have hkdvd : k ∣ d := ⟨2, by linarith⟩
        have hk1 : k = 1 := Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hkdvd)
        omega
      rcases lt_or_gt_of_ne hne_half with hlt | hgt
      · exact Or.inl ⟨hk0, hlt, hcop⟩
      · refine Or.inr ⟨d - k, ⟨by omega, by omega, (coprime_sub_self_iff hkd.le).mpr hcop⟩,
          by omega⟩
    · rintro (⟨_, h2k, hcop⟩ | ⟨y, ⟨hy1, hy2, hcop⟩, rfl⟩)
      · exact ⟨by omega, hcop⟩
      · exact ⟨by omega, (coprime_sub_self_iff (by omega)).mpr hcop⟩
  have hT_card : T.card = (cosHalfIndices d).card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
    rw [Finset.mem_coe, mem_cosHalfIndices] at hx hy
    omega
  have htot : d.totient = 2 * (cosHalfIndices d).card := by
    rw [← hS_card, hunion, Finset.card_union_of_disjoint hdisj, hT_card, two_mul]
  omega

end CosHalfIndices

section TwoCosMinpolyInt

/-- The integral minimal polynomial $P_d \in \mathbb{Z}[X]$ of $2 \cos(2\pi k / d)$ ($\gcd(k, d) =
1$), defined as $X - 2$ for $d = 1$, $X + 2$ for $d = 2$, and the Chebyshev--Joukowsky descent of
$\Phi_d(X)$ for $d > 2$. -/
noncomputable def twoCosMinpolyInt (d : ℕ) : ℤ[X] :=
  if d = 1 then X - 2
  else if d = 2 then X + 2
  else realWeilDescentPoly 1 (d.totient / 2) (cyclotomic d ℤ)

/-- Definitional unfolding of `PaperLib.Cyclotomic.twoCosMinpolyInt`. -/
lemma twoCosMinpolyInt_def (d : ℕ) :
    twoCosMinpolyInt d =
      if d = 1 then X - 2
      else if d = 2 then X + 2
      else realWeilDescentPoly 1 (d.totient / 2) (cyclotomic d ℤ) := by
  rfl

private lemma twoCosMinpolyInt_of_two_lt {d : ℕ} (hd : 2 < d) :
    twoCosMinpolyInt d = realWeilDescentPoly 1 (d.totient / 2) (cyclotomic d ℤ) := by
  rw [twoCosMinpolyInt_def]
  split_ifs <;> first | omega | rfl

/-- At $d = 0$, `PaperLib.Cyclotomic.twoCosMinpolyInt 0 = 1`. -/
@[simp, grind =]
theorem twoCosMinpolyInt_zero : twoCosMinpolyInt 0 = 1 := by
  simp only [twoCosMinpolyInt_def, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
    ↓reduceIte, Nat.totient_zero, Nat.zero_div, cyclotomic_zero]
  exact eq_of_weilLiftPoly_eq 1 0 (natDegree_realWeilDescentPoly_le 1 0 1) (by simp)
    (by rw [weilLiftPoly_realWeilDescentPoly Nat.one_pos (isQReciprocalPoly_one 1),
      weilLiftPoly_one])

/-- At $d = 1$, `PaperLib.Cyclotomic.twoCosMinpolyInt 1 = X - 2`. -/
@[simp, grind =]
theorem twoCosMinpolyInt_one : twoCosMinpolyInt 1 = X - 2 := by
  simp [twoCosMinpolyInt_def]

/-- At $d = 2$, `PaperLib.Cyclotomic.twoCosMinpolyInt 2 = X + 2`. -/
@[simp, grind =]
theorem twoCosMinpolyInt_two : twoCosMinpolyInt 2 = X + 2 := by
  simp [twoCosMinpolyInt_def]

/-- For $d > 2$, the $d$-th cyclotomic polynomial $\Phi_d \in \mathbb{Z}[X]$ is monic
$1$-reciprocal of genus $\varphi(d) / 2$. -/
theorem isQReciprocalPoly_cyclotomic {d : ℕ} (hd : 2 < d) :
    (cyclotomic d ℤ).IsQReciprocalPoly 1 (d.totient / 2) := by
  have heven : Even d.totient := Nat.totient_even hd
  have htwo_mul : 2 * (d.totient / 2) = d.totient := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
  have hdeg : (cyclotomic d ℤ).natDegree = 2 * (d.totient / 2) := by
    rw [natDegree_cyclotomic, htwo_mul]
  rw [isQReciprocalPoly_iff]
  refine ⟨cyclotomic.monic d ℤ, hdeg, ?_⟩
  rw [one_pow, map_one, one_mul, ← reflect_two_mul_eq_reciprocalWeilPoly_one (d.totient / 2)
    hdeg.le, htwo_mul]
  exact reflect_cyclotomic (by omega)

/-- For $d > 2$, lifting `PaperLib.Cyclotomic.twoCosMinpolyInt d` via
`Polynomial.weilLiftPoly 1 (d.totient / 2)` recovers $\Phi_d \in \mathbb{Z}[X]$. -/
theorem weilLiftPoly_twoCosMinpolyInt {d : ℕ} (hd : 2 < d) :
    weilLiftPoly 1 (d.totient / 2) (twoCosMinpolyInt d) = cyclotomic d ℤ := by
  rw [twoCosMinpolyInt_of_two_lt hd]
  exact weilLiftPoly_realWeilDescentPoly Nat.one_pos (isQReciprocalPoly_cyclotomic hd)

/-- Uniqueness criterion for `PaperLib.Cyclotomic.twoCosMinpolyInt d` ($d > 2$): any integer
polynomial $h$ of degree at most $\varphi(d) / 2$ whose $1$-Weil lift equals $\Phi_d$ coincides
with `PaperLib.Cyclotomic.twoCosMinpolyInt d`. -/
theorem twoCosMinpolyInt_eq_of_weilLiftPoly_eq {d : ℕ} (hd : 2 < d) {h : ℤ[X]}
    (hdeg : h.natDegree ≤ d.totient / 2)
    (heq : weilLiftPoly 1 (d.totient / 2) h = cyclotomic d ℤ) :
    twoCosMinpolyInt d = h := by
  rw [twoCosMinpolyInt_of_two_lt hd]
  exact eq_of_weilLiftPoly_eq 1 (d.totient / 2) (natDegree_realWeilDescentPoly_le 1 _ _) hdeg
    ((weilLiftPoly_realWeilDescentPoly Nat.one_pos (isQReciprocalPoly_cyclotomic hd)).trans
      heq.symm)

/-- For every $d \ge 1$, `PaperLib.Cyclotomic.twoCosMinpolyInt d` is monic over $\mathbb{Z}$. -/
theorem monic_twoCosMinpolyInt {d : ℕ} (hd : 1 ≤ d) : (twoCosMinpolyInt d).Monic := by
  rcases lt_trichotomy d 2 with hd1 | rfl | hd2
  · obtain rfl : d = 1 := by omega
    rw [twoCosMinpolyInt_one]
    monicity!
  · rw [twoCosMinpolyInt_two]
    monicity!
  · rw [twoCosMinpolyInt_of_two_lt hd2]
    exact monic_realWeilDescentPoly Nat.one_pos (isQReciprocalPoly_cyclotomic hd2)

/-- For every $d > 2$, `PaperLib.Cyclotomic.twoCosMinpolyInt d` has degree $\varphi(d) / 2$. -/
theorem natDegree_twoCosMinpolyInt {d : ℕ} (hd : 2 < d) :
    (twoCosMinpolyInt d).natDegree = d.totient / 2 := by
  rw [twoCosMinpolyInt_of_two_lt hd]
  exact natDegree_realWeilDescentPoly Nat.one_pos (isQReciprocalPoly_cyclotomic hd)

private lemma weilLiftPoly_one_one (c : ℤ) :
    weilLiftPoly 1 1 (X + C c) = X ^ 2 + C c * X + 1 := by
  rw [weilLiftPoly_def]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, tsub_zero,
    pow_zero, mul_one, tsub_self, pow_one, coeff_add, coeff_X_zero, coeff_C, zero_add,
    coeff_X_one, one_ne_zero, ↓reduceIte]
  simp only [eq_intCast]
  push_cast
  ring

private lemma weilLiftPoly_one_two (c : ℤ) :
    weilLiftPoly 1 2 (X ^ 2 + C c) = X ^ 4 + C (2 + c) * X ^ 2 + 1 := by
  rw [weilLiftPoly_def]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, tsub_zero,
    pow_zero, mul_one, tsub_self, pow_one, coeff_add, coeff_X_pow, coeff_C]
  norm_num
  ring

private lemma weilLiftPoly_one_add_of_natDegree_eq {a b : ℤ[X]} {g₁ g₂ : ℕ}
    (ha : a.natDegree = g₁) (hb : b.natDegree = g₂) :
    weilLiftPoly 1 (g₁ + g₂) (a * b) = weilLiftPoly 1 g₁ a * weilLiftPoly 1 g₂ b :=
  weilLiftPoly_mul 1 ha.le hb.le

/-- For every $d \ge 1$, `PaperLib.Cyclotomic.twoCosMinpolyInt d` is irreducible in
$\mathbb{Z}[X]$. -/
theorem irreducible_twoCosMinpolyInt {d : ℕ} (hd : 1 ≤ d) :
    Irreducible (twoCosMinpolyInt d) := by
  rcases lt_trichotomy d 2 with hd1 | rfl | hd2
  · obtain rfl : d = 1 := by omega
    rw [twoCosMinpolyInt_one]
    have heq : (X - 2 : ℤ[X]) = X - C 2 := by simp
    rw [heq]
    exact irreducible_X_sub_C (2 : ℤ)
  · rw [twoCosMinpolyInt_two]
    have heq : (X + 2 : ℤ[X]) = X - C (-2) := by simp [sub_neg_eq_add]
    rw [heq]
    exact irreducible_X_sub_C (-2 : ℤ)
  · set P := twoCosMinpolyInt d
    have hP_mon : P.Monic := monic_twoCosMinpolyInt hd
    have hP_deg : P.natDegree = d.totient / 2 := natDegree_twoCosMinpolyInt hd2
    have htot_ge : 2 ≤ d.totient := by
      have heven := even_iff_two_dvd.mp (Nat.totient_even hd2)
      have hpos : 0 < d.totient := Nat.totient_pos.mpr (by omega)
      rcases heven with ⟨m, hm⟩
      omega
    have hP_deg_pos : 0 < P.natDegree := by
      rw [hP_deg]
      omega
    have hP_not_unit : ¬ IsUnit P := fun hu ↦ by
      have h0 : P.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      omega
    refine ⟨hP_not_unit, fun a b hab ↦ ?_⟩
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hab, hP_mon.leadingCoeff]
    have hua_unit : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlead⟩
    set u : ℤˣ := hua_unit.unit
    set uinv : ℤ := ((u⁻¹ : ℤˣ) : ℤ)
    set uval : ℤ := (u : ℤ)
    set a' : ℤ[X] := C uinv * a
    set b' : ℤ[X] := C uval * b
    have hua_eq : a.leadingCoeff = uval := hua_unit.unit_spec.symm
    have ha'_mon : a'.Monic := by
      rw [Monic, leadingCoeff_mul' (by
        rw [leadingCoeff_C, hua_eq]
        exact mul_ne_zero (u⁻¹).ne_zero u.ne_zero), leadingCoeff_C, hua_eq]
      exact u.inv_mul
    have hab' : a' * b' = P := by
      calc a' * b' = C (uinv * uval) * (a * b) := by
            rw [map_mul]
            ring
        _ = P := by
            rw [show uinv * uval = 1 from u.inv_mul, map_one, one_mul, hab]
    have hb'_mon : b'.Monic := ha'_mon.of_mul_monic_left (hab' ▸ hP_mon)
    have hdeg_sum : a'.natDegree + b'.natDegree = d.totient / 2 := by
      rw [← ha'_mon.natDegree_mul hb'_mon, hab', hP_deg]
    have hlift_mul :
        weilLiftPoly 1 a'.natDegree a' * weilLiftPoly 1 b'.natDegree b' = cyclotomic d ℤ := by
      rw [← weilLiftPoly_one_add_of_natDegree_eq rfl rfl, hdeg_sum, hab',
        weilLiftPoly_twoCosMinpolyInt hd2]
    have hirr : Irreducible (cyclotomic d ℤ) := cyclotomic.irreducible (by omega)
    rcases hirr.isUnit_or_isUnit hlift_mul.symm with hua_lift | hub_lift
    · left
      have hdeg0 : (weilLiftPoly 1 a'.natDegree a').natDegree = 0 :=
        natDegree_eq_zero_of_isUnit hua_lift
      rw [natDegree_weilLiftPoly 1 ha'_mon rfl] at hdeg0
      have ha'0 : a'.natDegree = 0 := by omega
      have ha'_eq1 : a' = 1 := eq_one_of_monic_natDegree_zero ha'_mon ha'0
      have ha_eq : a = C uval := by
        calc a = C uval * a' := by
              dsimp only [a']
              rw [← mul_assoc, ← map_mul, show uval * uinv = 1 from u.mul_inv, map_one, one_mul]
          _ = C uval := by rw [ha'_eq1, mul_one]
      rw [ha_eq]
      exact isUnit_C.mpr u.isUnit
    · right
      have hdeg0 : (weilLiftPoly 1 b'.natDegree b').natDegree = 0 :=
        natDegree_eq_zero_of_isUnit hub_lift
      rw [natDegree_weilLiftPoly 1 hb'_mon rfl] at hdeg0
      have hb'0 : b'.natDegree = 0 := by omega
      have hb'_eq1 : b' = 1 := eq_one_of_monic_natDegree_zero hb'_mon hb'0
      have hb_eq : b = C uinv := by
        calc b = C uinv * b' := by
              dsimp only [b']
              rw [← mul_assoc, ← map_mul, show uinv * uval = 1 from u.inv_mul, map_one, one_mul]
          _ = C uinv := by rw [hb'_eq1, mul_one]
      rw [hb_eq]
      exact isUnit_C.mpr (u⁻¹).isUnit

/-- For $d \ge 1$ and $\gcd(k, d) = 1$, $2 \cos(2\pi k / d)$ is a root of
`PaperLib.Cyclotomic.twoCosMinpolyInt d`. -/
theorem aeval_twoCosMinpolyInt_two_mul_cos {d k : ℕ} (hd : 1 ≤ d) (hk : Nat.Coprime k d) :
    aeval (2 * Real.cos (2 * Real.pi * k / d)) (twoCosMinpolyInt d) = 0 := by
  rcases lt_trichotomy d 2 with hd1 | rfl | hd2
  · obtain rfl : d = 1 := by omega
    rw [twoCosMinpolyInt_one, map_sub, aeval_X, map_ofNat]
    have hcos : Real.cos (2 * Real.pi * (k : ℝ) / ((1 : ℕ) : ℝ)) = 1 := by
      have harg : 2 * Real.pi * (k : ℝ) / ((1 : ℕ) : ℝ) = (k : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_int_mul_two_pi]
    rw [hcos]
    norm_num
  · rw [twoCosMinpolyInt_two, map_add, aeval_X, map_ofNat]
    have hk_odd : Odd k := by
      rw [Nat.odd_iff]
      by_contra hmod
      have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
      have h2d : 2 ∣ Nat.gcd k 2 := Nat.dvd_gcd h2k dvd_rfl
      rw [hk.gcd_eq_one] at h2d
      omega
    have hcos : Real.cos (2 * Real.pi * (k : ℝ) / ((2 : ℕ) : ℝ)) = -1 := by
      have harg : 2 * Real.pi * (k : ℝ) / ((2 : ℕ) : ℝ) = (k : ℝ) * Real.pi := by ring
      rw [harg, Real.cos_nat_mul_pi, hk_odd.neg_one_pow]
    rw [hcos]
    norm_num
  · set ζ0 : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
    have hζ0 : IsPrimitiveRoot ζ0 d := Complex.isPrimitiveRoot_exp d (by omega)
    set z : ℂ := ζ0 ^ k
    have hz_prim : IsPrimitiveRoot z d := hζ0.pow_of_coprime k hk
    have hz_ne : z ≠ 0 := hz_prim.ne_zero (by omega)
    have hz_root : aeval z (cyclotomic d ℤ) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def]
      exact hz_prim.isRoot_cyclotomic (by omega : 0 < d)
    rw [← weilLiftPoly_twoCosMinpolyInt hd2,
      aeval_weilLiftPoly 1 (d.totient / 2) (natDegree_twoCosMinpolyInt hd2).le hz_ne] at hz_root
    simp only [Nat.cast_one] at hz_root
    have hzw_zero : aeval (z + (1 : ℂ) / z) (twoCosMinpolyInt d) = 0 :=
      (mul_eq_zero.mp hz_root).resolve_left (pow_ne_zero _ hz_ne)
    have hz_eq : z = Complex.exp (2 * Real.pi * (k : ℂ) / (d : ℂ) * Complex.I) := by
      dsimp only [z, ζ0]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hz_inv : (1 : ℂ) / z = Complex.exp (-(2 * Real.pi * (k : ℂ) / (d : ℂ) * Complex.I)) := by
      rw [one_div, hz_eq, ← Complex.exp_neg]
    have hsum :
        z + (1 : ℂ) / z =
          algebraMap ℝ ℂ (2 * Real.cos (2 * Real.pi * (k : ℝ) / (d : ℝ))) := by
      rw [hz_inv, hz_eq, Complex.exp_mul_I, show -(2 * Real.pi * (k : ℂ) / (d : ℂ) * Complex.I) =
        (-(2 * Real.pi * (k : ℂ) / (d : ℂ))) * Complex.I by ring, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg]
      change _ = ((2 * Real.cos (2 * Real.pi * (k : ℝ) / (d : ℝ)) : ℝ) : ℂ)
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.ofReal_div,
        Complex.ofReal_natCast]
      ring
    rw [hsum, aeval_algebraMap_apply] at hzw_zero
    exact Complex.ofReal_injective (hzw_zero.trans (map_zero (algebraMap ℝ ℂ)).symm)

/-- For $d \ge 1$ and $\gcd(k, d) = 1$, the rational minimal polynomial of $2 \cos(2\pi k / d)$
is `(twoCosMinpolyInt d).map (algebraMap ℤ ℚ)`. -/
theorem minpoly_two_mul_cos_two_pi_div {d k : ℕ} (hd : 1 ≤ d) (hk : Nat.Coprime k d) :
    minpoly ℚ (2 * Real.cos (2 * Real.pi * k / d)) =
      (twoCosMinpolyInt d).map (algebraMap ℤ ℚ) := by
  have hirr_int : Irreducible (twoCosMinpolyInt d) := irreducible_twoCosMinpolyInt hd
  have hprim : (twoCosMinpolyInt d).IsPrimitive := (monic_twoCosMinpolyInt hd).isPrimitive
  have hirr_rat : Irreducible ((twoCosMinpolyInt d).map (algebraMap ℤ ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr_int
  have hmon : ((twoCosMinpolyInt d).map (algebraMap ℤ ℚ)).Monic :=
    (monic_twoCosMinpolyInt hd).map (algebraMap ℤ ℚ)
  have hroot : aeval (2 * Real.cos (2 * Real.pi * k / d))
      ((twoCosMinpolyInt d).map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap, aeval_twoCosMinpolyInt_two_mul_cos hd hk]
  exact (minpoly.eq_of_irreducible_of_monic hirr_rat hroot hmon).symm

end TwoCosMinpolyInt

section LehmerPsi

variable (R : Type*) [CommRing R]

/-- Lehmer's cosine minimal polynomial $\Psi_d(X) \in R[X]$, defined by rescaling
`PaperLib.Cyclotomic.twoCosMinpolyInt d` by $X \mapsto 2X$. -/
noncomputable def lehmerPsi (d : ℕ) : R[X] :=
  ((twoCosMinpolyInt d).map (algebraMap ℤ R)).comp (2 * X)

/-- Definitional unfolding of `PaperLib.Cyclotomic.lehmerPsi`. -/
lemma lehmerPsi_def (d : ℕ) :
    lehmerPsi R d = ((twoCosMinpolyInt d).map (algebraMap ℤ R)).comp (2 * X) := by
  rfl

/-- At $d = 0$, `PaperLib.Cyclotomic.lehmerPsi R 0 = 1`. -/
@[simp, grind =]
theorem lehmerPsi_zero : lehmerPsi R 0 = 1 := by
  rw [lehmerPsi_def, twoCosMinpolyInt_zero, Polynomial.map_one, one_comp]

/-- At $d = 1$, `PaperLib.Cyclotomic.lehmerPsi R 1 = 2 * (X - 1)`. -/
@[simp, grind =]
theorem lehmerPsi_one : lehmerPsi R 1 = 2 * (X - 1) := by
  rw [lehmerPsi_def, twoCosMinpolyInt_one, Polynomial.map_sub, map_X, Polynomial.map_ofNat,
    sub_comp, X_comp, ofNat_comp]
  ring

/-- At $d = 2$, `PaperLib.Cyclotomic.lehmerPsi R 2 = 2 * (X + 1)`. -/
@[simp, grind =]
theorem lehmerPsi_two : lehmerPsi R 2 = 2 * (X + 1) := by
  rw [lehmerPsi_def, twoCosMinpolyInt_two, Polynomial.map_add, map_X, Polynomial.map_ofNat,
    add_comp, X_comp, ofNat_comp]
  ring

/-- Ring homomorphisms commute with `PaperLib.Cyclotomic.lehmerPsi`. -/
@[simp]
theorem map_lehmerPsi {S : Type*} [CommRing S] (f : R →+* S) (d : ℕ) :
    (lehmerPsi R d).map f = lehmerPsi S d := by
  rw [lehmerPsi_def, lehmerPsi_def, map_comp, Polynomial.map_map, Polynomial.map_mul,
    Polynomial.map_ofNat, map_X, show f.comp (algebraMap ℤ R) = algebraMap ℤ S from
      RingHom.ext_int _ _]

/-- Algebra evaluation of `PaperLib.Cyclotomic.lehmerPsi R d` at `x : S`. -/
@[simp]
theorem aeval_lehmerPsi {S : Type*} [CommRing S] [Algebra R S] (x : S) (d : ℕ) :
    aeval x (lehmerPsi R d) = (lehmerPsi S d).eval x := by
  rw [aeval_def, eval₂_eq_eval_map, map_lehmerPsi]

/-- Mapping an evaluation of `PaperLib.Cyclotomic.lehmerPsi R d` along `algebraMap R S`. -/
@[simp]
theorem algebraMap_eval_lehmerPsi {S : Type*} [CommRing S] [Algebra R S] (x : R) (d : ℕ) :
    algebraMap R S ((lehmerPsi R d).eval x) = (lehmerPsi S d).eval (algebraMap R S x) := by
  rw [← aeval_algebraMap_apply_eq_algebraMap_eval, aeval_lehmerPsi]

/-- For $d > 2$ over an integral domain $R$ with $(2 : R) \neq 0$,
`PaperLib.Cyclotomic.lehmerPsi R d` has natural degree $\varphi(d) / 2$. -/
theorem natDegree_lehmerPsi [IsDomain R] [NeZero (2 : R)] {d : ℕ} (hd : 2 < d) :
    (lehmerPsi R d).natDegree = d.totient / 2 := by
  rw [lehmerPsi_def, natDegree_comp]
  have hdeg2X : (2 * X : R[X]).natDegree = 1 := by
    rw [← C_ofNat, natDegree_C_mul_X 2 (NeZero.ne (2 : R))]
  have hdegP : ((twoCosMinpolyInt d).map (algebraMap ℤ R)).natDegree = d.totient / 2 := by
    rw [(monic_twoCosMinpolyInt (by omega)).natDegree_map (algebraMap ℤ R),
      natDegree_twoCosMinpolyInt hd]
  rw [hdegP, hdeg2X, mul_one]

/-- For $d > 2$ over an integral domain $R$ with $(2 : R) \neq 0$,
`PaperLib.Cyclotomic.lehmerPsi R d` has leading coefficient $2^{\varphi(d)/2}$. -/
theorem leadingCoeff_lehmerPsi [IsDomain R] [NeZero (2 : R)] {d : ℕ} (hd : 2 < d) :
    (lehmerPsi R d).leadingCoeff = 2 ^ (d.totient / 2) := by
  rw [lehmerPsi_def, leadingCoeff_comp]
  · have hP_mon : ((twoCosMinpolyInt d).map (algebraMap ℤ R)).Monic :=
      (monic_twoCosMinpolyInt (by omega)).map (algebraMap ℤ R)
    have hlead2X : (2 * X : R[X]).leadingCoeff = 2 := by
      rw [← C_ofNat, leadingCoeff_C_mul_X]
    have hdegP : ((twoCosMinpolyInt d).map (algebraMap ℤ R)).natDegree = d.totient / 2 := by
      rw [(monic_twoCosMinpolyInt (by omega)).natDegree_map (algebraMap ℤ R),
        natDegree_twoCosMinpolyInt hd]
    rw [hP_mon.leadingCoeff, one_mul, hlead2X, hdegP]
  · rw [← C_ofNat, natDegree_C_mul_X 2 (NeZero.ne (2 : R))]
    exact one_ne_zero

/-- Over an integral domain $R$ with $(2 : R) \neq 0$, `(lehmerPsi R 1).natDegree = 1`. -/
theorem natDegree_lehmerPsi_one [IsDomain R] [NeZero (2 : R)] :
    (lehmerPsi R 1).natDegree = 1 := by
  rw [lehmerPsi_one, ← C_ofNat, natDegree_C_mul (NeZero.ne (2 : R)), ← C_1, natDegree_X_sub_C]

/-- Over an integral domain $R$ with $(2 : R) \neq 0$, `(lehmerPsi R 2).natDegree = 1`. -/
theorem natDegree_lehmerPsi_two [IsDomain R] [NeZero (2 : R)] :
    (lehmerPsi R 2).natDegree = 1 := by
  rw [lehmerPsi_two, ← C_ofNat, natDegree_C_mul (NeZero.ne (2 : R)), ← C_1, natDegree_X_add_C]

end LehmerPsi

section CosineMinpolyProperties

/-- Degeneracy boundary witness at $d = 1$: `(lehmerPsi ℚ 1).natDegree = 1 ≠ 0 = 1.totient / 2`.
-/
theorem natDegree_lehmerPsi_one_ne_half_totient :
    (lehmerPsi ℚ 1).natDegree ≠ (1 : ℕ).totient / 2 := by
  rw [natDegree_lehmerPsi_one ℚ]
  decide

/-- For $d \ge 1$ and $\gcd(k, d) = 1$, $\cos(2\pi k / d)$ is a root of
`PaperLib.Cyclotomic.lehmerPsi ℝ d`. -/
theorem isRoot_lehmerPsi_cos_two_pi_div {d k : ℕ} (hd : 1 ≤ d) (hk : Nat.Coprime k d) :
    (lehmerPsi ℝ d).IsRoot (Real.cos (2 * Real.pi * k / d)) := by
  rw [IsRoot.def, lehmerPsi_def, eval_comp, eval_mul, eval_ofNat, eval_X, eval_map_algebraMap]
  simpa only [aeval_def] using aeval_twoCosMinpolyInt_two_mul_cos hd hk

/-- For $d \ge 1$ and $\gcd(k, d) = 1$,
`(lehmerPsi ℝ d).eval (Real.cos (2 * Real.pi * k / d)) = 0`. -/
theorem eval_lehmerPsi_cos_two_pi_div {d k : ℕ} (hd : 1 ≤ d) (hk : Nat.Coprime k d) :
    (lehmerPsi ℝ d).eval (Real.cos (2 * Real.pi * k / d)) = 0 :=
  (isRoot_lehmerPsi_cos_two_pi_div hd hk).eq_zero

/-- Explicit real linear factorization of $\Psi_d(X)$ for $d > 2$:
$\Psi_d(X) = \prod_{k \in S_{d/2}} 2\bigl(X - \cos(2\pi k / d)\bigr)$. -/
theorem lehmerPsi_eq_prod_cosHalfIndices {d : ℕ} (hd : 2 < d) :
    lehmerPsi ℝ d =
      ∏ k ∈ cosHalfIndices d, 2 * (X - C (Real.cos (2 * Real.pi * k / d))) := by
  set n : ℕ := d.totient / 2
  set L : ℝ[X] := C ((2 : ℝ) ^ n)⁻¹ * lehmerPsi ℝ d
  set Rlin : ℝ[X] := ∏ k ∈ cosHalfIndices d, (X - C (Real.cos (2 * Real.pi * k / d)))
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hL_mon : L.Monic := by
    rw [Monic, leadingCoeff_mul' (by
      rw [leadingCoeff_C, leadingCoeff_lehmerPsi ℝ hd]
      exact mul_ne_zero (inv_ne_zero h2n_ne) h2n_ne), leadingCoeff_C,
      leadingCoeff_lehmerPsi ℝ hd]
    exact inv_mul_cancel₀ h2n_ne
  have hL_deg : L.natDegree = n := by
    rw [natDegree_C_mul (inv_ne_zero h2n_ne), natDegree_lehmerPsi ℝ hd]
  have hR_mon : Rlin.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hR_deg : Rlin.natDegree = n := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, card_cosHalfIndices hd]
    rfl
  have hinj : Set.InjOn (fun k : ℕ ↦ Real.cos (2 * Real.pi * k / d)) (cosHalfIndices d) := by
    intro k₁ hk₁ k₂ hk₂ hcos
    rw [Finset.mem_coe, mem_cosHalfIndices] at hk₁ hk₂
    have hmem₁ : 2 * Real.pi * (k₁ : ℝ) / (d : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hk1_lt : (2 * k₁ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk₁.2.1.le
      nlinarith [Real.pi_pos]
    have hmem₂ : 2 * Real.pi * (k₂ : ℝ) / (d : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hk2_lt : (2 * k₂ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk₂.2.1.le
      nlinarith [Real.pi_pos]
    have harg := Real.injOn_cos hmem₁ hmem₂ hcos
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hk_real : (k₁ : ℝ) = (k₂ : ℝ) := by
      field_simp [hd_pos.ne', hpi_ne] at harg
      linarith
    exact Nat.cast_injective hk_real
  have hdvd : Rlin ∣ L := by
    refine Finset.prod_dvd_of_coprime ?_ fun k hk ↦ ?_
    · intro k₁ hk₁ k₂ hk₂ hne
      exact pairwise_coprime_X_sub_C Function.injective_id (fun heq ↦ hne (hinj hk₁ hk₂ heq))
    · rw [dvd_iff_isRoot, IsRoot.def, eval_mul, eval_C]
      rw [mem_cosHalfIndices] at hk
      rw [eval_lehmerPsi_cos_two_pi_div (by omega) hk.2.2, mul_zero]
  have hEq : L = Rlin :=
    eq_of_monic_of_dvd_of_natDegree_le hR_mon hL_mon hdvd (by rw [hL_deg, hR_deg])
  have hprod2 :
      (∏ k ∈ cosHalfIndices d, 2 * (X - C (Real.cos (2 * Real.pi * k / d)))) =
        C ((2 : ℝ) ^ n) * Rlin := by
    calc (∏ k ∈ cosHalfIndices d, (C (2 : ℝ) * (X - C (Real.cos (2 * Real.pi * k / d)))))
        = (∏ _k ∈ cosHalfIndices d, C (2 : ℝ)) * Rlin := Finset.prod_mul_distrib
      _ = C ((2 : ℝ) ^ n) * Rlin := by
          rw [Finset.prod_const, card_cosHalfIndices hd, map_pow, map_ofNat]
  rw [hprod2, ← hEq]
  dsimp only [L]
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h2n_ne, map_one, one_mul]

private lemma monic_scaled_lehmerPsi_rat {d : ℕ} (hd : 1 ≤ d) :
    (C ((2 : ℚ) ^ (lehmerPsi ℚ d).natDegree)⁻¹ * lehmerPsi ℚ d).Monic := by
  rcases lt_trichotomy d 2 with hd1 | rfl | hd2
  · obtain rfl : d = 1 := by omega
    rw [natDegree_lehmerPsi_one ℚ, pow_one, lehmerPsi_one]
    have hEq : C (2 : ℚ)⁻¹ * (2 * (X - 1)) = X - 1 := by
      rw [← C_ofNat, ← mul_assoc, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul]
    rw [hEq]
    monicity!
  · rw [natDegree_lehmerPsi_two ℚ, pow_one, lehmerPsi_two]
    have hEq : C (2 : ℚ)⁻¹ * (2 * (X + 1)) = X + 1 := by
      rw [← C_ofNat, ← mul_assoc, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul]
    rw [hEq]
    monicity!
  · rw [Monic, leadingCoeff_mul' (by
      rw [leadingCoeff_C, leadingCoeff_lehmerPsi ℚ hd2, natDegree_lehmerPsi ℚ hd2]
      exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ two_ne_zero)) (pow_ne_zero _ two_ne_zero)),
      leadingCoeff_C, natDegree_lehmerPsi ℚ hd2, leadingCoeff_lehmerPsi ℚ hd2]
    exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)

private lemma lehmerPsi_rat_comp_half_X (d : ℕ) :
    (lehmerPsi ℚ d).comp (C (2 : ℚ)⁻¹ * X) = (twoCosMinpolyInt d).map (algebraMap ℤ ℚ) := by
  have h2X : (2 * X : ℚ[X]).comp (C (2 : ℚ)⁻¹ * X) = X := by
    rw [mul_comp, ← C_ofNat, C_comp, X_comp, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ two_ne_zero, map_one, one_mul]
  rw [lehmerPsi_def, comp_assoc, h2X, comp_X]

/-- Over $\mathbb{Q}$, `PaperLib.Cyclotomic.lehmerPsi ℚ d` is irreducible for every $d \ge 1$. -/
theorem irreducible_lehmerPsi_rat {d : ℕ} (hd : 1 ≤ d) : Irreducible (lehmerPsi ℚ d) := by
  set P : ℚ[X] := (twoCosMinpolyInt d).map (algebraMap ℤ ℚ)
  have hP_irr : Irreducible P :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (monic_twoCosMinpolyInt hd).isPrimitive).mp (irreducible_twoCosMinpolyInt hd)
  have hback : (lehmerPsi ℚ d).comp (C (2 : ℚ)⁻¹ * X) = P := lehmerPsi_rat_comp_half_X d
  have hnot_unit : ¬ IsUnit (lehmerPsi ℚ d) := by
    intro hu
    have h0 : (lehmerPsi ℚ d).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    rcases lt_trichotomy d 2 with hd1 | rfl | hd2
    · obtain rfl : d = 1 := by omega
      rw [natDegree_lehmerPsi_one ℚ] at h0
      omega
    · rw [natDegree_lehmerPsi_two ℚ] at h0
      omega
    · have htot : 2 ≤ d.totient := by
        have heven := even_iff_two_dvd.mp (Nat.totient_even hd2)
        have hpos : 0 < d.totient := Nat.totient_pos.mpr (by omega)
        rcases heven with ⟨m, hm⟩
        omega
      rw [natDegree_lehmerPsi ℚ hd2] at h0
      omega
  refine ⟨hnot_unit, fun a b hab ↦ ?_⟩
  have hP_mul : P = a.comp (C (2 : ℚ)⁻¹ * X) * b.comp (C (2 : ℚ)⁻¹ * X) := by
    rw [← hback, hab, mul_comp]
  have hcomp_unit : ∀ q : ℚ[X], IsUnit (q.comp (C (2 : ℚ)⁻¹ * X)) → IsUnit q := by
    intro q hqu
    have hdeg0 : (q.comp (C (2 : ℚ)⁻¹ * X)).natDegree = 0 := natDegree_eq_zero_of_isUnit hqu
    rw [natDegree_comp, natDegree_C_mul_X (2 : ℚ)⁻¹ (inv_ne_zero two_ne_zero), mul_one] at hdeg0
    have hq0 : q ≠ 0 := fun hz ↦ by
      rw [hz, zero_comp] at hqu
      exact not_isUnit_zero hqu
    have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    have hq0_coeff : q.coeff 0 ≠ 0 := fun hc ↦ hq0 (by rw [hqC, hc, map_zero])
    rw [hqC]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hq0_coeff)
  rcases hP_irr.isUnit_or_isUnit hP_mul with ha | hb
  · exact Or.inl (hcomp_unit a ha)
  · exact Or.inr (hcomp_unit b hb)

/-- For $d \ge 1$ and $\gcd(k, d) = 1$, the rational minimal polynomial of $\cos(2\pi k / d)$ is
$2^{-\deg \Psi_d} \Psi_d(X) \in \mathbb{Q}[X]$. -/
theorem minpoly_cos_two_pi_div_mul {d k : ℕ} (hd : 1 ≤ d) (hk : Nat.Coprime k d) :
    minpoly ℚ (Real.cos (2 * Real.pi * k / d)) =
      C ((2 : ℚ) ^ (lehmerPsi ℚ d).natDegree)⁻¹ * lehmerPsi ℚ d := by
  set M : ℚ[X] := C ((2 : ℚ) ^ (lehmerPsi ℚ d).natDegree)⁻¹ * lehmerPsi ℚ d
  have hM_mon : M.Monic := monic_scaled_lehmerPsi_rat hd
  have hM_irr : Irreducible M := by
    have hu : IsUnit (C ((2 : ℚ) ^ (lehmerPsi ℚ d).natDegree)⁻¹) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ two_ne_zero)))
    have hass : Associated (lehmerPsi ℚ d) M :=
      ⟨hu.unit, by dsimp only [M]; rw [mul_comm, hu.unit_spec]⟩
    exact hass.irreducible (irreducible_lehmerPsi_rat hd)
  have hM_root : aeval (Real.cos (2 * Real.pi * k / d)) M = 0 := by
    rw [map_mul, aeval_lehmerPsi, eval_lehmerPsi_cos_two_pi_div hd hk, mul_zero]
  exact (minpoly.eq_of_irreducible_of_monic hM_irr hM_root hM_mon).symm

/-- For every $d \ge 1$, the rational minimal polynomial of $\cos(2\pi / d)$ is
$2^{-\deg \Psi_d} \Psi_d(X) \in \mathbb{Q}[X]$. -/
theorem minpoly_cos_two_pi_div {d : ℕ} (hd : 1 ≤ d) :
    minpoly ℚ (Real.cos (2 * Real.pi / d)) =
      C ((2 : ℚ) ^ (lehmerPsi ℚ d).natDegree)⁻¹ * lehmerPsi ℚ d := by
  simpa only [Nat.cast_one, mul_one] using minpoly_cos_two_pi_div_mul hd (Nat.coprime_one_left d)

/-- Sharpness over $\mathbb{Z}$: $\Psi_1(X) = 2(X - 1)$ is reducible in $\mathbb{Z}[X]$ because
$2$ is not a unit in $\mathbb{Z}$. -/
theorem not_irreducible_lehmerPsi_int_one : ¬ Irreducible (lehmerPsi ℤ 1) := by
  intro hirr
  rw [lehmerPsi_one] at hirr
  rcases hirr.isUnit_or_isUnit rfl with h2 | hX
  · have h2C : IsUnit (C (2 : ℤ)) := by simpa only [map_ofNat] using h2
    exact absurd (isUnit_C.mp h2C) (by decide)
  · have hdeg : (X - 1 : ℤ[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit hX
    have hdeg1 : (X - 1 : ℤ[X]).natDegree = 1 := by compute_degree!
    omega

/-- Sharpness over $\mathbb{Z}$: $\Psi_4(X) = 2X$ is reducible in $\mathbb{Z}[X]$ because $2$ is
not a unit in $\mathbb{Z}$. -/
theorem not_irreducible_lehmerPsi_int_four : ¬ Irreducible (lehmerPsi ℤ 4) := by
  intro hirr
  have h4 : lehmerPsi ℤ 4 = 2 * X := by
    rw [lehmerPsi_def]
    have hcyc4 : cyclotomic 4 ℤ = X ^ 2 + 1 := by
      have h := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (p := 2) (n := 1) Nat.prime_two
      rw [show (2 : ℕ) ^ (1 + 1) = 4 by rfl, pow_one, Finset.sum_range_succ, Finset.range_one,
        Finset.sum_singleton, pow_zero, pow_one, add_comm] at h
      exact h
    have htw4 : twoCosMinpolyInt 4 = X := by
      refine twoCosMinpolyInt_eq_of_weilLiftPoly_eq (by decide)
        (by rw [show (4 : ℕ).totient / 2 = 1 by decide]; simp) ?_
      have htot : (4 : ℕ).totient / 2 = 1 := by decide
      rw [htot, hcyc4]
      conv_lhs => rw [show (X : ℤ[X]) = X + C 0 from by simp]
      rw [weilLiftPoly_one_one, map_zero, zero_mul, add_zero]
    rw [htw4, map_X, X_comp]
  rw [h4] at hirr
  rcases hirr.isUnit_or_isUnit rfl with h2 | hX
  · have h2C : IsUnit (C (2 : ℤ)) := by simpa only [map_ofNat] using h2
    exact absurd (isUnit_C.mp h2C) (by decide)
  · have hdeg : (X : ℤ[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit hX
    rw [natDegree_X] at hdeg
    omega

/-- Two polynomials `PaperLib.Cyclotomic.lehmerPsi ℚ d₁` and `PaperLib.Cyclotomic.lehmerPsi ℚ d₂`
($d_1, d_2 \ge 1$) are associated in $\mathbb{Q}[X]$ if and only if $d_1 = d_2$. -/
theorem associated_lehmerPsi_rat_iff {d₁ d₂ : ℕ} (h₁ : 1 ≤ d₁) (h₂ : 1 ≤ d₂) :
    Associated (lehmerPsi ℚ d₁) (lehmerPsi ℚ d₂) ↔ d₁ = d₂ := by
  refine ⟨fun hassoc ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hcomp_assoc :
      Associated ((twoCosMinpolyInt d₁).map (algebraMap ℤ ℚ))
        ((twoCosMinpolyInt d₂).map (algebraMap ℤ ℚ)) := by
    rcases hassoc with ⟨u, hu⟩
    refine ⟨Units.map (RingHom.toMonoidHom (compRingHom (C (2 : ℚ)⁻¹ * X))) u, ?_⟩
    have h1 := congrArg (fun p : ℚ[X] ↦ p.comp (C (2 : ℚ)⁻¹ * X)) hu
    simp only [mul_comp] at h1
    rw [lehmerPsi_rat_comp_half_X d₁, lehmerPsi_rat_comp_half_X d₂] at h1
    exact h1
  have hmap_eq :
      (twoCosMinpolyInt d₁).map (algebraMap ℤ ℚ) = (twoCosMinpolyInt d₂).map (algebraMap ℤ ℚ) :=
    eq_of_monic_of_associated ((monic_twoCosMinpolyInt h₁).map (algebraMap ℤ ℚ))
      ((monic_twoCosMinpolyInt h₂).map (algebraMap ℤ ℚ)) hcomp_assoc
  have hint_eq : twoCosMinpolyInt d₁ = twoCosMinpolyInt d₂ :=
    Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective hmap_eq
  have hnot_eq_one : ∀ {d : ℕ}, 2 < d → twoCosMinpolyInt d ≠ X - 2 := by
    intro d hd hEq
    have hdeg1 : d.totient / 2 = 1 := by
      have h := congrArg Polynomial.natDegree hEq
      rw [natDegree_twoCosMinpolyInt hd] at h
      have hdx : (X - 2 : ℤ[X]).natDegree = 1 := by compute_degree!
      omega
    have hcyc : cyclotomic d ℤ = (X - 1) ^ 2 := by
      rw [← weilLiftPoly_twoCosMinpolyInt hd, hEq, hdeg1]
      have hX2 : (X - 2 : ℤ[X]) = X + C (-2) := by
        rw [sub_eq_add_neg, eq_intCast]
        push_cast
        ring
      rw [hX2, weilLiftPoly_one_one (-2)]
      simp only [map_neg, map_ofNat]
      ring
    have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) d :=
      Complex.isPrimitiveRoot_exp d (by omega)
    have hroot : (cyclotomic d ℂ).IsRoot (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) :=
      hζ.isRoot_cyclotomic (by omega)
    rw [← map_cyclotomic_int, hcyc, IsRoot.def, Polynomial.map_pow, Polynomial.map_sub, map_X,
      Polynomial.map_one, eval_pow, eval_sub, eval_X, eval_one, sq_eq_zero_iff,
      sub_eq_zero] at hroot
    exact hζ.ne_one (by omega) hroot
  have hnot_eq_two : ∀ {d : ℕ}, 2 < d → twoCosMinpolyInt d ≠ X + 2 := by
    intro d hd hEq
    have hdeg1 : d.totient / 2 = 1 := by
      have h := congrArg Polynomial.natDegree hEq
      rw [natDegree_twoCosMinpolyInt hd] at h
      have hdx : (X + 2 : ℤ[X]).natDegree = 1 := by compute_degree!
      omega
    have hcyc : cyclotomic d ℤ = (X + 1) ^ 2 := by
      rw [← weilLiftPoly_twoCosMinpolyInt hd, hEq, hdeg1]
      have hX2 : (X + 2 : ℤ[X]) = X + C 2 := by rw [← C_ofNat]
      rw [hX2, weilLiftPoly_one_one 2, C_ofNat]
      ring
    have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) d :=
      Complex.isPrimitiveRoot_exp d (by omega)
    have hroot : (cyclotomic d ℂ).IsRoot (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) :=
      hζ.isRoot_cyclotomic (by omega)
    rw [← map_cyclotomic_int, hcyc, IsRoot.def, Polynomial.map_pow, Polynomial.map_add, map_X,
      Polynomial.map_one, eval_pow, eval_add, eval_X, eval_one, sq_eq_zero_iff,
      add_eq_zero_iff_eq_neg] at hroot
    have hpow2 : (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) ^ 2 = 1 := by
      rw [hroot]
      norm_num
    have hdvd2 : d ∣ 2 := hζ.dvd_of_pow_eq_one 2 hpow2
    have hdle : d ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    omega
  rcases lt_trichotomy d₁ 2 with hd1_1 | rfl | hd1_2
  · obtain rfl : d₁ = 1 := by omega
    rw [twoCosMinpolyInt_one] at hint_eq
    rcases lt_trichotomy d₂ 2 with hd2_1 | rfl | hd2_2
    · omega
    · rw [twoCosMinpolyInt_two] at hint_eq
      have hev := congrArg (Polynomial.eval (2 : ℤ)) hint_eq
      norm_num at hev
    · exact absurd hint_eq.symm (hnot_eq_one hd2_2)
  · rw [twoCosMinpolyInt_two] at hint_eq
    rcases lt_trichotomy d₂ 2 with hd2_1 | rfl | hd2_2
    · obtain rfl : d₂ = 1 := by omega
      rw [twoCosMinpolyInt_one] at hint_eq
      have hev := congrArg (Polynomial.eval (2 : ℤ)) hint_eq
      norm_num at hev
    · rfl
    · exact absurd hint_eq.symm (hnot_eq_two hd2_2)
  · rcases lt_trichotomy d₂ 2 with hd2_1 | rfl | hd2_2
    · obtain rfl : d₂ = 1 := by omega
      rw [twoCosMinpolyInt_one] at hint_eq
      exact absurd hint_eq (hnot_eq_one hd1_2)
    · rw [twoCosMinpolyInt_two] at hint_eq
      exact absurd hint_eq (hnot_eq_two hd1_2)
    · have hdeg_eq : d₁.totient / 2 = d₂.totient / 2 := by
        rw [← natDegree_twoCosMinpolyInt hd1_2, ← natDegree_twoCosMinpolyInt hd2_2, hint_eq]
      have hcyc_eq : cyclotomic d₁ ℤ = cyclotomic d₂ ℤ := by
        rw [← weilLiftPoly_twoCosMinpolyInt hd1_2, ← weilLiftPoly_twoCosMinpolyInt hd2_2,
          hdeg_eq, hint_eq]
      exact cyclotomic_injective hcyc_eq

/-- Injectivity of `PaperLib.Cyclotomic.lehmerPsi ℚ` on `Set.Ici 1`: distinct indices $d \ge 1$ give
distinct polynomials $\Psi_d \in \mathbb{Q}[X]$. -/
theorem lehmerPsi_rat_injOn : Set.InjOn (lehmerPsi ℚ) (Set.Ici 1) := by
  intro d₁ hd₁ d₂ hd₂ heq
  exact (associated_lehmerPsi_rat_iff hd₁ hd₂).mp (heq ▸ Associated.refl _)

end CosineMinpolyProperties

section SignFlipAndGurtasFactorization

private lemma cyclotomic_two_mul_of_odd {k : ℕ} (hk : Odd k) (hk_gt : 1 < k) :
    cyclotomic (2 * k) ℤ = (cyclotomic k ℤ).comp (-X) := by
  have hk_pos : 0 < k := by omega
  have h2k_pos : 0 < 2 * k := by omega
  have hk2 : 2 < k := by
    rcases hk with ⟨m, rfl⟩
    omega
  have heven_tot : Even k.totient := Nat.totient_even hk2
  have htot_eq : (2 * k).totient = k.totient := by
    have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
      rcases hk with ⟨m, rfl⟩
      omega
    rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
  have hcomp_mon : ((cyclotomic k ℤ).comp (-X)).Monic := by
    rw [Monic, leadingCoeff_comp (by rw [natDegree_neg, natDegree_X]; exact one_ne_zero),
      (cyclotomic.monic k ℤ).leadingCoeff, one_mul, leadingCoeff_neg, leadingCoeff_X,
      natDegree_cyclotomic, heven_tot.neg_one_pow]
  have hcomp_deg : ((cyclotomic k ℤ).comp (-X)).natDegree = (2 * k).totient := by
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, natDegree_cyclotomic, htot_eq]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 * k : ℕ) : ℂ))
  have hζ : IsPrimitiveRoot ζ (2 * k) := Complex.isPrimitiveRoot_exp (2 * k) h2k_pos.ne'
  have hnegζ : IsPrimitiveRoot (-ζ) k := by
    have hζk_sq : (ζ ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hζ.pow_eq_one]
    have hζk_ne1 : ζ ^ k ≠ 1 := fun h1 ↦ by
      have hdvd := hζ.dvd_of_pow_eq_one k h1
      have hle := Nat.le_of_dvd hk_pos hdvd
      omega
    have hζk : ζ ^ k = -1 := (sq_eq_one_iff.mp hζk_sq).resolve_left hζk_ne1
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by rw [neg_pow, hk.neg_one_pow, hζk]; norm_num, fun l hl ↦ ?_⟩
    have h2l : ζ ^ (2 * l) = 1 := by
      calc ζ ^ (2 * l) = (-ζ) ^ (2 * l) := by
            rw [neg_pow, (even_two_mul l).neg_one_pow, one_mul]
        _ = ((-ζ) ^ l) ^ 2 := by rw [mul_comm 2 l, pow_mul]
        _ = 1 := by rw [hl, one_pow]
    have hdvd := hζ.dvd_of_pow_eq_one (2 * l) h2l
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
  have hmin : cyclotomic (2 * k) ℤ = minpoly ℤ ζ := cyclotomic_eq_minpoly hζ h2k_pos
  have hdvd : cyclotomic (2 * k) ℤ ∣ (cyclotomic k ℤ).comp (-X) := by
    rw [hmin]
    refine minpoly.isIntegrallyClosed_dvd (hζ.isIntegral h2k_pos) ?_
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_comp, Polynomial.map_neg, map_X,
      eval_comp, eval_neg, eval_X, map_cyclotomic, ← IsRoot.def]
    exact hnegζ.isRoot_cyclotomic hk_pos
  exact (eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic (2 * k) ℤ) hcomp_mon hdvd
    (by rw [natDegree_cyclotomic, hcomp_deg])).symm

private lemma aeval_weilLiftPoly_sign_flip {g : ℕ} {h : ℤ[X]} (hdeg : h.natDegree ≤ g)
    {z : ℂ} (hz : z ≠ 0) :
    aeval z (weilLiftPoly 1 g (C ((-1 : ℤ) ^ g) * h.comp (-X))) =
      aeval (-z) (weilLiftPoly 1 g h) := by
  have hdeg' : (C ((-1 : ℤ) ^ g) * h.comp (-X)).natDegree ≤ g := by
    calc (C ((-1 : ℤ) ^ g) * h.comp (-X)).natDegree
        ≤ (h.comp (-X)).natDegree := natDegree_C_mul_le _ _
      _ ≤ g := by
        rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
        exact hdeg
  rw [aeval_weilLiftPoly 1 g hdeg' hz, aeval_weilLiftPoly 1 g hdeg (neg_ne_zero.mpr hz)]
  simp only [Nat.cast_one, map_mul, eq_intCast, Int.cast_pow, Int.cast_neg, Int.cast_one,
    aeval_comp, aeval_neg, aeval_X, neg_pow z g]
  have harg : -(z + z⁻¹) = -z + (-z)⁻¹ := by
    rw [inv_neg]
    ring
  rw [one_div, one_div, harg]
  have hone : (aeval (z + z⁻¹)) ((-1 : ℤ[X]) ^ g) = (-1 : ℂ) ^ g := by
    simp
  rw [hone]
  ring

/-- **Sign-flip symmetry of $\Psi_d$**: for any commutative ring $R$ and odd $k \ge 1$,
$\Psi_{2k}(X) = (-1)^{\deg_{\mathbb{Z}} \Psi_k} \Psi_k(-X)$. -/
theorem lehmerPsi_two_mul_of_odd (R : Type*) [CommRing R] {k : ℕ} (hk : Odd k) (hk_pos : 1 ≤ k) :
    lehmerPsi R (2 * k) =
      C ((-1 : R) ^ (lehmerPsi ℤ k).natDegree) * (lehmerPsi R k).comp (-X) := by
  suffices hint :
      lehmerPsi ℤ (2 * k) =
        C ((-1 : ℤ) ^ (lehmerPsi ℤ k).natDegree) * (lehmerPsi ℤ k).comp (-X) by
    have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hint
    simpa only [map_lehmerPsi, Polynomial.map_mul, map_C, Int.coe_castRingHom, Int.cast_pow,
      Int.cast_neg, Int.cast_one, map_comp, Polynomial.map_neg, map_X] using hmap
  rcases eq_or_lt_of_le hk_pos with rfl | hk_gt
  · rw [mul_one, natDegree_lehmerPsi_one ℤ, pow_one, lehmerPsi_two, lehmerPsi_one, mul_comp,
      ofNat_comp, sub_comp, X_comp, one_comp, map_neg, map_one]
    ring
  · have hk2 : 2 < k := by
      rcases hk with ⟨m, rfl⟩
      omega
    have h2k2 : 2 < 2 * k := by omega
    have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
      rcases hk with ⟨m, rfl⟩
      omega
    have htot_eq : (2 * k).totient = k.totient := by
      rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
    set g : ℕ := k.totient / 2
    have hg_eq : (lehmerPsi ℤ k).natDegree = g := natDegree_lehmerPsi ℤ hk2
    set cand : ℤ[X] := C ((-1 : ℤ) ^ g) * (twoCosMinpolyInt k).comp (-X)
    have hcand_deg : cand.natDegree ≤ (2 * k).totient / 2 := by
      rw [htot_eq]
      calc cand.natDegree ≤ ((twoCosMinpolyInt k).comp (-X)).natDegree := natDegree_C_mul_le _ _
        _ = (twoCosMinpolyInt k).natDegree := by
          rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
        _ = g := natDegree_twoCosMinpolyInt hk2
    have hlift_eq : weilLiftPoly 1 ((2 * k).totient / 2) cand = cyclotomic (2 * k) ℤ := by
      rw [htot_eq]
      refine eq_of_forall_ne_zero_complex_aeval_eq fun z hz ↦ ?_
      rw [aeval_weilLiftPoly_sign_flip (natDegree_twoCosMinpolyInt hk2).le hz,
        weilLiftPoly_twoCosMinpolyInt hk2, cyclotomic_two_mul_of_odd hk hk_gt, aeval_comp,
        aeval_neg, aeval_X]
    have htw : twoCosMinpolyInt (2 * k) = cand :=
      twoCosMinpolyInt_eq_of_weilLiftPoly_eq h2k2 hcand_deg hlift_eq
    have hswap : (-X : ℤ[X]).comp (2 * X) = (2 * X : ℤ[X]).comp (-X) := by
      rw [neg_comp, X_comp, mul_comp, ofNat_comp, X_comp]
      ring
    have hid : algebraMap ℤ ℤ = RingHom.id ℤ := RingHom.ext_int _ _
    rw [hg_eq, lehmerPsi_def, lehmerPsi_def, hid, Polynomial.map_id, htw]
    dsimp only [cand]
    rw [mul_comp, C_comp, comp_assoc, hswap, ← comp_assoc]
    simp only [Polynomial.map_id]

private lemma weilLiftPoly_prod {ι : Type*} (q : ℕ) (s : Finset ι) (g : ι → ℕ) (f : ι → ℤ[X])
    (hdeg : ∀ i ∈ s, (f i).natDegree ≤ g i) :
    weilLiftPoly q (∑ i ∈ s, g i) (∏ i ∈ s, f i) = ∏ i ∈ s, weilLiftPoly q (g i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : (f a).natDegree ≤ g a := hdeg a (Finset.mem_insert_self a s)
    have hprod_deg : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, g i := by
      calc (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, (f i).natDegree := natDegree_prod_le _ _
        _ ≤ ∑ i ∈ s, g i := Finset.sum_le_sum fun i hi ↦ hdeg i (Finset.mem_insert_of_mem hi)
    rw [weilLiftPoly_mul q hfa hprod_deg, ih fun i hi ↦ hdeg i (Finset.mem_insert_of_mem hi)]

private lemma natDegree_chebyshev_S_int (m : ℕ) :
    (Chebyshev.S ℤ (m : ℤ)).natDegree = m := by
  have hcomp := Chebyshev.S_comp_two_mul_X ℤ (m : ℤ)
  have hdegU : (Chebyshev.U ℤ (m : ℤ)).natDegree = m := Chebyshev.natDegree_U_natCast ℤ m
  have hdeg2X : (2 * X : ℤ[X]).natDegree = 1 := by compute_degree!
  rw [← hcomp, natDegree_comp, hdeg2X, mul_one] at hdegU
  exact hdegU

/-- **Gürtaş's Chebyshev Factorization**: for every commutative ring $R$ and $n \ge 1$,
$U_{n-1}(X) = \prod_{d \mid 2n,\, d > 2} \Psi_d(X)$. -/
theorem prod_lehmerPsi_eq_chebyshevU (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.Chebyshev.U R ((n - 1 : ℕ) : ℤ) =
      ∏ d ∈ (2 * n).divisors.filter (2 < ·), lehmerPsi R d := by
  suffices hint :
      Chebyshev.S ℤ ((n - 1 : ℕ) : ℤ) =
        ∏ d ∈ (2 * n).divisors.filter (2 < ·), twoCosMinpolyInt d by
    have hcomp := congrArg (fun p : ℤ[X] ↦ p.comp (2 * X)) hint
    rw [Chebyshev.S_comp_two_mul_X, prod_comp] at hcomp
    have hpsi : ∀ d : ℕ, (twoCosMinpolyInt d).comp (2 * X) = lehmerPsi ℤ d := fun d ↦ by
      rw [lehmerPsi_def, show algebraMap ℤ ℤ = RingHom.id ℤ from RingHom.ext_int _ _,
        Polynomial.map_id]
    simp_rw [hpsi] at hcomp
    have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hcomp
    simpa only [Chebyshev.map_U, Polynomial.map_prod, map_lehmerPsi] using hmap
  set S_div : Finset ℕ := (2 * n).divisors.filter (2 < ·)
  have hpart : (2 * n).divisors = insert 1 (insert 2 S_div) := by
    ext d
    simp only [S_div, Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hd_dvd, h2n0⟩
      rcases lt_trichotomy d 2 with hdlt | rfl | hdgt
      · have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
        exact Or.inl (by omega)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨⟨hd_dvd, h2n0⟩, hdgt⟩)
    · rintro (rfl | rfl | ⟨⟨hd_dvd, h2n0⟩, _⟩)
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨dvd_mul_right 2 n, by omega⟩
      · exact ⟨hd_dvd, h2n0⟩
  have h1_nmem : (1 : ℕ) ∉ insert 2 S_div := by
    simp only [S_div, Finset.mem_insert, Finset.mem_filter]
    omega
  have h2_nmem : (2 : ℕ) ∉ S_div := by
    simp only [S_div, Finset.mem_filter]
    omega
  have hsum_deg : ∑ d ∈ S_div, d.totient / 2 = n - 1 := by
    have hsum_tot := Nat.sum_totient (2 * n)
    rw [hpart, Finset.sum_insert h1_nmem, Finset.sum_insert h2_nmem, Nat.totient_one,
      Nat.totient_two] at hsum_tot
    have hsum_even : ∑ d ∈ S_div, d.totient = 2 * ∑ d ∈ S_div, (d.totient / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_filter] at hd
      exact (Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.totient_even hd.2))).symm
    omega
  have hlift_rhs :
      (X ^ 2 - 1) * weilLiftPoly 1 (n - 1) (∏ d ∈ S_div, twoCosMinpolyInt d) =
        X ^ (2 * n) - 1 := by
    rw [← hsum_deg, weilLiftPoly_prod 1 S_div (fun d ↦ d.totient / 2) twoCosMinpolyInt
      (fun d hd ↦ (natDegree_twoCosMinpolyInt (Finset.mem_filter.mp hd).2).le)]
    have hprod_cyc :
        ∏ d ∈ S_div, weilLiftPoly 1 (d.totient / 2) (twoCosMinpolyInt d) =
          ∏ d ∈ S_div, cyclotomic d ℤ :=
      Finset.prod_congr rfl fun d hd ↦
        weilLiftPoly_twoCosMinpolyInt (Finset.mem_filter.mp hd).2
    rw [hprod_cyc]
    have hcyc12 : (X ^ 2 - 1 : ℤ[X]) = cyclotomic 1 ℤ * cyclotomic 2 ℤ := by
      rw [cyclotomic_one, cyclotomic_two]
      ring
    have hprod_all :
        X ^ (2 * n) - 1 = cyclotomic 1 ℤ * (cyclotomic 2 ℤ * ∏ d ∈ S_div, cyclotomic d ℤ) := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 2 * n) ℤ, hpart,
        Finset.prod_insert h1_nmem, Finset.prod_insert h2_nmem]
    rw [hcyc12, mul_assoc, ← hprod_all]
  have hlift_lhs :
      (X ^ 2 - 1) * weilLiftPoly 1 (n - 1) (Chebyshev.S ℤ ((n - 1 : ℕ) : ℤ)) =
        X ^ (2 * n) - 1 := by
    have hS_deg : (Chebyshev.S ℤ ((n - 1 : ℕ) : ℤ)).natDegree ≤ n - 1 :=
      (natDegree_chebyshev_S_int (n - 1)).le
    have hinf : Set.Infinite { z : ℂ |
        aeval z ((X ^ 2 - 1 : ℤ[X]) *
            weilLiftPoly 1 (n - 1) (Chebyshev.S ℤ ((n - 1 : ℕ) : ℤ))) =
          aeval z (X ^ (2 * n) - 1 : ℤ[X]) } := by
      have hinj : Set.InjOn (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
          (Set.Ioo 0 Real.pi) := by
        intro θ₁ hθ₁ θ₂ hθ₂ heq
        have hre := congrArg Complex.re heq
        rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at hre
        exact Real.injOn_cos (Set.Ioo_subset_Icc_self hθ₁) (Set.Ioo_subset_Icc_self hθ₂) hre
      refine ((Set.Ioo_infinite Real.pi_pos).image hinj).mono fun z hz ↦ ?_
      rcases hz with ⟨θ, _, rfl⟩
      set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
      have hz_inv : (1 : ℂ) / z = Complex.exp (-((θ : ℂ) * Complex.I)) := by
        rw [one_div, Complex.exp_neg]
      have hsum : z + (1 : ℂ) / z = 2 * Complex.cos (θ : ℂ) := by
        rw [hz_inv, two_mul, Complex.cos]
        field_simp
        ring
      have hz_sq_sub : z ^ 2 - 1 = z * (2 * Complex.I * Complex.sin (θ : ℂ)) := by
        have hsub : z - (1 : ℂ) / z = 2 * Complex.I * Complex.sin (θ : ℂ) := by
          rw [hz_inv, Complex.sin]
          field_simp [Complex.I_ne_zero]
          ring_nf
          rw [Complex.I_sq]
          ring
        calc z ^ 2 - 1 = z * (z - (1 : ℂ) / z) := by field_simp [hz_ne]
          _ = z * (2 * Complex.I * Complex.sin (θ : ℂ)) := by rw [hsub]
      rw [Set.mem_ofPred_eq, map_mul, map_sub, map_pow, aeval_X, map_one,
        aeval_weilLiftPoly 1 (n - 1) hS_deg hz_ne]
      simp only [Nat.cast_one]
      rw [hsum, hz_sq_sub]
      have hSeval : aeval (2 * Complex.cos (θ : ℂ)) (Chebyshev.S ℤ ((n - 1 : ℕ) : ℤ)) =
          (Chebyshev.S ℂ ((n - 1 : ℕ) : ℤ)).eval (2 * Complex.cos (θ : ℂ)) := by
        rw [aeval_def, eval₂_eq_eval_map, Chebyshev.map_S]
      rw [hSeval]
      have hS_trig := Chebyshev.S_two_mul_complex_cos (θ : ℂ) ((n - 1 : ℕ) : ℤ)
      have hn_cast : (((n - 1 : ℕ) : ℤ) + 1 : ℂ) = (n : ℂ) := by
        have : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel hn
        exact_mod_cast this
      rw [hn_cast] at hS_trig
      calc z * (2 * Complex.I * Complex.sin (θ : ℂ)) *
            (z ^ (n - 1) * (Chebyshev.S ℂ ((n - 1 : ℕ) : ℤ)).eval (2 * Complex.cos (θ : ℂ)))
          = z ^ ((n - 1) + 1) * (2 * Complex.I) *
              ((Chebyshev.S ℂ ((n - 1 : ℕ) : ℤ)).eval (2 * Complex.cos (θ : ℂ)) *
                Complex.sin (θ : ℂ)) := by
            rw [pow_add, pow_one]
            ring
        _ = z ^ n * (2 * Complex.I * Complex.sin ((n : ℂ) * (θ : ℂ))) := by
            rw [Nat.sub_add_cancel hn, hS_trig]
            ring
        _ = z ^ n * (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) -
              Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) := by
            rw [Complex.sin]
            field_simp [Complex.I_ne_zero]
            ring_nf
            rw [Complex.I_sq]
            ring
        _ = z ^ n * (z ^ n - (1 : ℂ) / z ^ n) := by
            dsimp only [z]
            rw [mul_assoc, ← Complex.exp_nat_mul, one_div, ← Complex.exp_neg]
        _ = z ^ (2 * n) - 1 := by
            have hzn : z ^ n ≠ 0 := pow_ne_zero n hz_ne
            rw [mul_sub, ← pow_add, show n + n = 2 * n by omega, mul_one_div_cancel hzn]
        _ = aeval z (X ^ (2 * n) - 1 : ℤ[X]) := by
            simp only [map_sub, map_pow, aeval_X, map_one]
    have hmap_eq :
        ((X ^ 2 - 1) * weilLiftPoly 1 (n - 1) (Chebyshev.S ℤ ((n - 1 : ℕ) : ℤ))).map
            (algebraMap ℤ ℂ) =
          (X ^ (2 * n) - 1 : ℤ[X]).map (algebraMap ℤ ℂ) := by
      refine eq_of_infinite_eval_eq _ _ ?_
      simpa only [eval_map_algebraMap, aeval_def] using hinf
    exact Polynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective hmap_eq
  have hx2_ne : (X ^ 2 - 1 : ℤ[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    norm_num at hev
  have hlift_eq :
      weilLiftPoly 1 (n - 1) (Chebyshev.S ℤ ((n - 1 : ℕ) : ℤ)) =
        weilLiftPoly 1 (n - 1) (∏ d ∈ S_div, twoCosMinpolyInt d) :=
    mul_left_cancel₀ hx2_ne (hlift_lhs.trans hlift_rhs.symm)
  have hprod_deg : (∏ d ∈ S_div, twoCosMinpolyInt d).natDegree ≤ n - 1 := by
    calc (∏ d ∈ S_div, twoCosMinpolyInt d).natDegree
        ≤ ∑ d ∈ S_div, (twoCosMinpolyInt d).natDegree := natDegree_prod_le _ _
      _ = ∑ d ∈ S_div, d.totient / 2 :=
        Finset.sum_congr rfl fun d hd ↦ natDegree_twoCosMinpolyInt (Finset.mem_filter.mp hd).2
      _ = n - 1 := hsum_deg
  exact eq_of_weilLiftPoly_eq 1 (n - 1) (natDegree_chebyshev_S_int (n - 1)).le hprod_deg hlift_eq

/-- **Gürtaş's Chebyshev Factorization** (successor index form): for every commutative ring $R$
and $n \in \mathbb{N}$, $U_n(X) = \prod_{d \mid 2(n+1),\, d > 2} \Psi_d(X)$. -/
theorem prod_lehmerPsi_eq_chebyshevU_succ (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.Chebyshev.U R (n : ℤ) =
      ∏ d ∈ (2 * (n + 1)).divisors.filter (2 < ·), lehmerPsi R d := by
  simpa only [Nat.add_sub_cancel] using prod_lehmerPsi_eq_chebyshevU R (by omega : 1 ≤ n + 1)

end SignFlipAndGurtasFactorization

section LowDegreeWitnesses

variable (R : Type*) [CommRing R]

private lemma lehmerPsi_eq_of_weilLiftPoly {d : ℕ} (hd : 2 < d) {h : ℤ[X]}
    (hdeg : h.natDegree ≤ d.totient / 2)
    (heq : weilLiftPoly 1 (d.totient / 2) h = cyclotomic d ℤ) :
    lehmerPsi R d = (h.map (algebraMap ℤ R)).comp (2 * X) := by
  rw [lehmerPsi_def, twoCosMinpolyInt_eq_of_weilLiftPoly_eq hd hdeg heq]

/-- Concrete witness: `PaperLib.Cyclotomic.lehmerPsi R 3 = 2 * X + 1`. -/
theorem lehmerPsi_three : lehmerPsi R 3 = 2 * X + 1 := by
  have htot : (3 : ℕ).totient / 2 = 1 := by decide
  have hlift : weilLiftPoly 1 ((3 : ℕ).totient / 2) (X + C 1) = cyclotomic 3 ℤ := by
    rw [htot, cyclotomic_three, weilLiftPoly_one_one, map_one, one_mul]
  rw [lehmerPsi_eq_of_weilLiftPoly R (by decide : 2 < 3) (by rw [htot]; compute_degree!) hlift]
  simp [add_comp]

/-- Concrete witness: `PaperLib.Cyclotomic.lehmerPsi R 4 = 2 * X`. -/
theorem lehmerPsi_four : lehmerPsi R 4 = 2 * X := by
  have htot : (4 : ℕ).totient / 2 = 1 := by decide
  have hcyc : cyclotomic 4 ℤ = X ^ 2 + 1 := by
    have h := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (p := 2) (n := 1) Nat.prime_two
    rw [show (2 : ℕ) ^ (1 + 1) = 4 by rfl, pow_one, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, pow_zero, pow_one, add_comm] at h
    exact h
  have hlift : weilLiftPoly 1 ((4 : ℕ).totient / 2) (X + C 0) = cyclotomic 4 ℤ := by
    rw [htot, hcyc, weilLiftPoly_one_one, map_zero, zero_mul, add_zero]
  rw [lehmerPsi_eq_of_weilLiftPoly R (by decide : 2 < 4) (by rw [htot]; compute_degree!) hlift]
  simp

/-- Concrete witness: `PaperLib.Cyclotomic.lehmerPsi R 6 = 2 * X - 1`. -/
theorem lehmerPsi_six : lehmerPsi R 6 = 2 * X - 1 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, lehmerPsi_two_mul_of_odd R (by decide) (by decide),
    natDegree_lehmerPsi ℤ (by decide : 2 < 3), show (3 : ℕ).totient / 2 = 1 by decide, pow_one,
    lehmerPsi_three]
  simp only [add_comp, mul_comp, ofNat_comp, X_comp, one_comp, map_neg, map_one]
  ring

/-- Concrete witness: `PaperLib.Cyclotomic.lehmerPsi R 8 = 4 * X ^ 2 - 2`. -/
theorem lehmerPsi_eight : lehmerPsi R 8 = 4 * X ^ 2 - 2 := by
  have htot : (8 : ℕ).totient / 2 = 2 := by decide
  have hcyc : cyclotomic 8 ℤ = X ^ 4 + 1 := by
    have h := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (p := 2) (n := 2) Nat.prime_two
    rw [show (2 : ℕ) ^ (2 + 1) = 8 by rfl, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, pow_zero, pow_one, show (2 : ℕ) ^ 2 = 4 by rfl, add_comm] at h
    exact h
  have hlift : weilLiftPoly 1 ((8 : ℕ).totient / 2) (X ^ 2 + C (-2)) = cyclotomic 8 ℤ := by
    rw [htot, hcyc, weilLiftPoly_one_two]
    norm_num
  rw [lehmerPsi_eq_of_weilLiftPoly R (by decide : 2 < 8) (by rw [htot]; compute_degree!) hlift]
  simp [add_comp]
  ring

/-- Concrete witness: `PaperLib.Cyclotomic.lehmerPsi R 12 = 4 * X ^ 2 - 3`. -/
theorem lehmerPsi_twelve : lehmerPsi R 12 = 4 * X ^ 2 - 3 := by
  have htot : (12 : ℕ).totient / 2 = 2 := by decide
  have hcyc : cyclotomic 12 ℤ = X ^ 4 - X ^ 2 + 1 := by
    have hexp := cyclotomic_expand_eq_cyclotomic (p := 2) (n := 6) Nat.prime_two (by decide) ℤ
    rw [cyclotomic_six, expand_eq_comp_X_pow, add_comp, sub_comp, pow_comp, X_comp, one_comp]
      at hexp
    rw [show (6 : ℕ) * 2 = 12 by rfl] at hexp
    rw [← hexp]
    ring
  have hlift : weilLiftPoly 1 ((12 : ℕ).totient / 2) (X ^ 2 + C (-3)) = cyclotomic 12 ℤ := by
    rw [htot, hcyc, weilLiftPoly_one_two]
    norm_num
    ring
  rw [lehmerPsi_eq_of_weilLiftPoly R (by decide : 2 < 12) (by rw [htot]; compute_degree!) hlift]
  simp [add_comp]
  ring

end LowDegreeWitnesses

end PaperLib.Cyclotomic
