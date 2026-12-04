module

public import PaperLib.NumberTheory.Zsqrtd.ImaginaryOrder

import Mathlib.Data.Nat.Squarefree

/-!
# Integral Closure, Multiplicative Normsets, and Dedekind Ideal Factorizations

This module characterizes integral closure for imaginary quadratic orders, constructs the signed
and unsigned multiplicative normsets of $\mathbb{Z}[\sqrt{d}]$ with bridges to `𝓞 K`, establishes
small-norm bounds and a non-unique normset factorization counterexample, and proves prime-ideal
factor identification lemmas in Dedekind domains:
- **Integral closure**: `PaperLib.QuadraticAlgebra.isIntegrallyClosed_of_forall_dvd`, integral
  closure of `ImaginaryOrder 1 d`, `OmegaOrder 1 d`, and `ℤ√d` for squarefree $d < 0$,
  `PaperLib.QuadraticAlgebra.ImaginaryOrder.isIntegrallyClosed_iff_eq_one`, and
  `PaperLib.Zsqrtd.isDedekindDomain_of_neg_of_squarefree`.
- **Normsets and `𝓞 K` bridges**: `PaperLib.NumberField.RingOfIntegers.natNormset`,
  `PaperLib.Zsqrtd.normset`, `PaperLib.Zsqrtd.natNormset`, `PaperLib.Zsqrtd.basisInt`,
  `PaperLib.Zsqrtd.algebraNorm_eq_norm`, `PaperLib.Zsqrtd.normsetMulEquivNatNormset`, and
  `PaperLib.Zsqrtd.normsetMulEquivRingOfIntegersNatNormset`.
- **Small norms, non-unique normset factorization, and ideal factorizations**:
  `PaperLib.Zsqrtd.im_eq_zero_of_norm_lt_neg`, `PaperLib.Zsqrtd.norm_eq_re_sq_of_norm_lt_neg`,
  `PaperLib.Zsqrtd.isSquare_of_mem_normset_of_lt_neg`,
  `PaperLib.Zsqrtd.not_uniqueFactorizationMonoid_normset_neg_fourteen`,
  `PaperLib.Zsqrtd.span_singleton_mul_map_starRingAut`,
  `PaperLib.Ideal.eq_or_eq_of_mul_eq_mul_prime`,
  `PaperLib.Ideal.eq_or_eq_of_mul_eq_mul_mul_prime`, and
  `PaperLib.Ideal.eq_or_eq_of_mul_eq_mul_sq_prime`.

## Main declarations

- `PaperLib.Zsqrtd.not_isIntegrallyClosed_order`,
  `PaperLib.QuadraticAlgebra.starAlgEquiv_trans_self`,
  `PaperLib.QuadraticAlgebra.isIntegrallyClosed_of_forall_dvd`,
  `PaperLib.QuadraticAlgebra.ImaginaryOrder.isIntegrallyClosed_one_of_squarefree`,
  `PaperLib.QuadraticAlgebra.ImaginaryOrder.isIntegrallyClosed_iff_eq_one`,
  `PaperLib.Zsqrtd.isIntegrallyClosed_of_neg_of_squarefree`,
  `PaperLib.Zsqrtd.isDedekindDomain_of_neg_of_squarefree`.
- `PaperLib.NumberField.RingOfIntegers.natNormMonoidWithZeroHom`,
  `PaperLib.NumberField.RingOfIntegers.natNormset`,
  `PaperLib.Zsqrtd.normMonoidWithZeroHom`, `PaperLib.Zsqrtd.normset`,
  `PaperLib.Zsqrtd.natNormMonoidWithZeroHom`, `PaperLib.Zsqrtd.natNormset`,
  `PaperLib.Zsqrtd.normsetMulEquivNatNormset`,
  `PaperLib.Zsqrtd.normsetMulEquivRingOfIntegersNatNormset`.
- `PaperLib.Zsqrtd.basisInt`, `PaperLib.Zsqrtd.algebraNorm_eq_norm`,
  `PaperLib.Zsqrtd.natNormset_eq_of_ringEquiv`.
- `PaperLib.Zsqrtd.im_eq_zero_of_norm_lt_neg`, `PaperLib.Zsqrtd.norm_eq_re_sq_of_norm_lt_neg`,
  `PaperLib.Zsqrtd.isSquare_of_mem_normset_of_lt_neg`,
  `PaperLib.Zsqrtd.not_uniqueFactorizationMonoid_normset_neg_fourteen`,
  `PaperLib.Zsqrtd.span_singleton_mul_map_starRingAut`,
  `PaperLib.Ideal.eq_or_eq_of_mul_eq_mul_prime`,
  `PaperLib.Ideal.eq_or_eq_of_mul_eq_mul_mul_prime`,
  `PaperLib.Ideal.eq_or_eq_of_mul_eq_mul_sq_prime`.
-/

public section

open scoped NumberField

namespace PaperLib

/-! ### Integral closure characterization for imaginary quadratic orders -/

section IntegralClosure

private lemma not_isIntegrallyClosed_of_sq_rel {R : Type*} [CommRing R] [IsDomain R]
    (g : R) {n : ℤ} (b c : ℤ) (hn_ne : (n : R) ≠ 0)
    (hrel : g ^ 2 + (b : R) * (n : R) * g + (c : R) * (n : R) ^ 2 = 0)
    (hno_div : ∀ x : R, (n : R) * x ≠ g) : ¬ IsIntegrallyClosed R := by
  intro hIC
  let K := FractionRing R
  let f := algebraMap R K
  have hf_inj : Function.Injective f := IsFractionRing.injective R K
  have hfn_ne : f (n : R) ≠ 0 := map_zero f ▸ hf_inj.ne hn_ne
  let α : K := IsLocalization.mk' K g ⟨(n : R), mem_nonZeroDivisors_of_ne_zero hn_ne⟩
  have hα_mul : f (n : R) * α = f g :=
    IsLocalization.mk'_spec' K g ⟨(n : R), mem_nonZeroDivisors_of_ne_zero hn_ne⟩
  have hrel_K : f (n : R) ^ 2 * (α ^ 2 + f (b : R) * α + f (c : R)) = 0 := by
    have hmap := congr_arg f hrel
    simp only [map_add, map_mul, map_pow, map_zero, ← hα_mul] at hmap; linear_combination hmap
  have hα_root : α ^ 2 + f (b : R) * α + f (c : R) = 0 :=
    (mul_eq_zero.mp hrel_K).resolve_left (pow_ne_zero 2 hfn_ne)
  let P : Polynomial R := Polynomial.X ^ 2 + (Polynomial.C (b : R) * Polynomial.X +
    Polynomial.C (c : R))
  have hP_monic : P.Monic := Polynomial.monic_X_pow_add
    (lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le (b : R)) (by decide))
        (lt_of_le_of_lt Polynomial.degree_C_le (by decide))))
  have hα_int : IsIntegral R α := ⟨P, hP_monic, by
    have hval : Polynomial.eval₂ f α P = α ^ 2 + f (b : R) * α + f (c : R) := by
      simp only [P, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X]; ring
    exact hval.trans hα_root⟩
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hα_int
  exact hno_div x (hf_inj (by rw [map_mul, hx, hα_mul]))

private lemma dvd_of_sq_dvd_mul_sq {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] {d m a : R} (hd : Squarefree d)
    (h : m ^ 2 ∣ d * a ^ 2) : m ∣ a := by
  induction m using WfDvdMonoid.induction_on_irreducible generalizing a with
  | zero =>
    nontriviality R
    rcases (by simpa using h : d = 0 ∨ a = 0) with rfl | rfl
    · exact (not_squarefree_zero hd).elim
    · exact dvd_zero 0
  | unit u hu => exact hu.dvd
  | mul z p hz hp ih =>
    have hp2 : p ^ 2 ∣ d * a ^ 2 := (pow_dvd_pow_of_dvd (dvd_mul_right p z) 2).trans h
    obtain ⟨b, rfl⟩ : p ∣ a :=
      hp.prime.dvd_of_dvd_pow (hd.dvd_of_squarefree_of_mul_dvd_mul_right (by rwa [← sq]))
    refine mul_dvd_mul_left p (ih ((mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).mp ?_))
    simpa only [sq, mul_assoc, mul_left_comm] using h

private lemma dvd_of_isIntegral_of_mul_eq {K : Type*} [CommRing K] [Nontrivial K] [Algebra ℚ K]
    {z : K} {m n : ℤ} (hm : m ≠ 0) (hz : IsIntegral ℤ z) (heq : z * (m : K) = (n : K)) :
    m ∣ n := by
  let φ : ℚ →ₐ[ℤ] K := { algebraMap ℚ K with commutes' := fun _ ↦ by simp }
  let q : ℚ := (n : ℚ) / (m : ℚ)
  have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hqm : q * (m : ℚ) = (n : ℚ) := div_mul_cancel₀ (n : ℚ) hmQ
  have hq : φ q = z := ((IsUnit.mk0 (m : ℚ) hmQ).map (algebraMap ℚ K)).mul_right_cancel
    (by simpa [φ, map_mul, map_intCast, heq] using congrArg φ hqm)
  have hzQ : IsIntegral ℤ q := (isIntegral_algHom_iff φ (algebraMap ℚ K).injective).mp (hq ▸ hz)
  obtain ⟨k, hk⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hzQ
  exact ⟨k, by exact_mod_cast (by rw [← hqm, ← (by simpa using hk : (k : ℚ) = q), mul_comm] :
    (n : ℚ) = (m : ℚ) * (k : ℚ))⟩

private lemma exists_sq_eq_four_mul_add_emod_two (x : ℤ) : ∃ q : ℤ, x ^ 2 = 4 * q + x % 2 := by
  have hdiv : x = 2 * (x / 2) + x % 2 := by omega
  have hmod : (x % 2) ^ 2 = x % 2 := by
    rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h | h <;> simp [h]
  exact ⟨(x / 2) ^ 2 + (x / 2) * (x % 2),
    calc x ^ 2 = (2 * (x / 2) + x % 2) ^ 2 := by rw [← hdiv]
      _ = 4 * ((x / 2) ^ 2 + (x / 2) * (x % 2)) + x % 2 := by linear_combination hmod⟩

private lemma even_sub_of_sq_sub_mul_sq_eq_four_mul {t v d w : ℤ} (hd1 : d % 4 = 1)
    (h4w : t ^ 2 - d * v ^ 2 = 4 * w) : 2 ∣ t - v := by
  obtain ⟨qt, hqt⟩ := exists_sq_eq_four_mul_add_emod_two t
  obtain ⟨qv, hqv⟩ := exists_sq_eq_four_mul_add_emod_two v
  have hqd : d = 4 * (d / 4) + 1 := by omega
  have h1 : (4 * qt + t % 2) - (4 * (d / 4) + 1) * (4 * qv + v % 2) = 4 * w := by
    rwa [← hqt, ← hqv, ← hqd]
  have hmod : t % 2 - v % 2 = 4 * (w - qt + (d / 4) * (4 * qv + v % 2) + qv) := by linarith
  exact ⟨(t - v) / 2, by omega⟩

private lemma even_right_of_sq_sub_mul_sq_eq_four_mul {u v d w : ℤ} (hsq : Squarefree d)
    (hd1 : d % 4 ≠ 1) (h4w : u ^ 2 - d * v ^ 2 = 4 * w) : 2 ∣ v := by
  obtain ⟨qu, hqu⟩ := exists_sq_eq_four_mul_add_emod_two u
  obtain ⟨qv, hqv⟩ := exists_sq_eq_four_mul_add_emod_two v
  have hd0 : d % 4 ≠ 0 := fun h0 ↦ (by decide : ¬ IsUnit (2 : ℤ)) (hsq 2 ⟨d / 4, by omega⟩)
  have hqd : d = 4 * (d / 4) + d % 4 := by omega
  have h1 : (4 * qu + u % 2) - (4 * (d / 4) + d % 4) * (4 * qv + v % 2) = 4 * w := by
    rwa [← hqu, ← hqv, ← hqd]
  have hmod : u % 2 - (d % 4) * (v % 2) =
      4 * (w - qu + (d / 4) * (4 * qv + v % 2) + (d % 4) * qv) := by linarith
  rcases (by omega : v % 2 = 0 ∨ v % 2 = 1) with hv | hv <;>
    (rw [hv] at hmod; exact ⟨v / 2, by omega⟩)

private lemma even_left_of_sq_sub_mul_sq_eq_four_mul {u v d w : ℤ} (hsq : Squarefree d)
    (hd1 : d % 4 ≠ 1) (h4w : u ^ 2 - d * v ^ 2 = 4 * w) : 2 ∣ u := by
  obtain ⟨k, rfl⟩ := even_right_of_sq_sub_mul_sq_eq_four_mul hsq hd1 h4w
  obtain ⟨qu, hqu⟩ := exists_sq_eq_four_mul_add_emod_two u
  have hmod : u % 2 = 4 * (w + d * k ^ 2 - qu) := by linarith
  exact ⟨u / 2, by omega⟩

/-- For $d < 0$ and conductor $n \ge 2$, `ℤ√(n ^ 2 * d)` is not integrally closed. -/
theorem Zsqrtd.not_isIntegrallyClosed_order {n d : ℤ} (hd : d < 0) (hn : 2 ≤ n) :
    ¬ IsIntegrallyClosed (ℤ√(n ^ 2 * d)) := by
  have hn0 : n ≠ 0 := by omega
  have hnd_neg : n ^ 2 * d < 0 := by have := sq_pos_of_ne_zero hn0; nlinarith
  have : IsDomain (ℤ√(n ^ 2 * d)) := PaperLib.Zsqrtd.isDomain_of_lt_zero hnd_neg
  refine not_isIntegrallyClosed_of_sq_rel (_root_.Zsqrtd.sqrtd : ℤ√(n ^ 2 * d)) 0 (-d)
    (Int.cast_ne_zero.mpr hn0) (by ext <;> [ (simp [sq]; ring); simp [sq] ]) fun x hnx ↦ ?_
  have him : n * x.im = 1 := by simpa using congr_arg _root_.Zsqrtd.im hnx
  rcases Int.eq_one_or_neg_one_of_mul_eq_one him with h1 | h1 <;> omega

namespace QuadraticAlgebra

/-- Conjugation `QuadraticAlgebra.starAlgEquiv` on `QuadraticAlgebra R a b` is involutive. -/
theorem starAlgEquiv_trans_self {R : Type*} [CommRing R] (a b : R) :
    (_root_.QuadraticAlgebra.starAlgEquiv (R := R) (a := a) (b := b)).trans
      _root_.QuadraticAlgebra.starAlgEquiv = AlgEquiv.refl := by
  ext <;> simp

/-- General integral closure criterion for `QuadraticAlgebra ℤ a b` with negative discriminant: if
for every $y$ and nonzero $m \in \mathbb{Z}$, $m \mid \mathrm{tr}(y)$ and $m^2 \mid N(y)$ imply
$m \mid \mathrm{re}(y)$ and $m \mid \mathrm{im}(y)$, then `QuadraticAlgebra ℤ a b` is integrally
closed. -/
theorem isIntegrallyClosed_of_forall_dvd {a b : ℤ} (hdiscr : _root_.QuadraticAlgebra.discr a b < 0)
    (hdvd_re : ∀ (y : _root_.QuadraticAlgebra ℤ a b) {m : ℤ},
      m ≠ 0 → m ∣ y.trace → m ^ 2 ∣ y.norm → m ∣ y.re)
    (hdvd_im : ∀ (y : _root_.QuadraticAlgebra ℤ a b) {m : ℤ},
      m ≠ 0 → m ∣ y.trace → m ^ 2 ∣ y.norm → m ∣ y.im) :
    IsIntegrallyClosed (_root_.QuadraticAlgebra ℤ a b) := by
  let R := _root_.QuadraticAlgebra ℤ a b
  have : IsDomain R := PaperLib.QuadraticAlgebra.isDomain_of_discr_neg hdiscr
  have : Algebra.IsIntegral ℤ R := Algebra.IsIntegral.of_finite ℤ R
  have : CharZero (FractionRing R) := ⟨fun x y hxy ↦ Nat.cast_injective
    (IsFractionRing.injective R (FractionRing R) (by simpa using hxy))⟩
  rw [isIntegrallyClosed_iff (FractionRing R)]; intro x hx
  have hxZ : IsIntegral ℤ x := isIntegral_trans (A := R) x hx
  let σ : FractionRing R ≃ₐ[ℤ] FractionRing R :=
    IsFractionRing.algEquivOfAlgEquiv
      (_root_.QuadraticAlgebra.starAlgEquiv (R := ℤ) (a := a) (b := b))
  have hσx : IsIntegral ℤ (σ x) := hxZ.map σ
  obtain ⟨z, s, hs, hxs⟩ := IsFractionRing.div_surjective R x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  let y : R := z * star s; let m : ℤ := s.norm
  have hm0 : m ≠ 0 := (norm_eq_zero_iff_of_discr_neg hdiscr s).not.mpr hs0
  have hsK0 : algebraMap R (FractionRing R) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hs0
  have hxm : x * (m : FractionRing R) = algebraMap R _ y := by
    have hmK : (m : FractionRing R) = algebraMap R _ s * algebraMap R _ (star s) := by
      rw [← map_mul, ← _root_.QuadraticAlgebra.algebraMap_norm_eq_mul_star]; simp [m]
    rw [← hxs, hmK, ← mul_assoc, div_mul_cancel₀ _ hsK0, ← map_mul]
  have hσxm : σ x * (m : FractionRing R) = algebraMap R _ (star y) := by
    have h1 := congrArg σ hxm
    rwa [map_mul, map_intCast, IsFractionRing.algEquivOfAlgEquiv_algebraMap,
      _root_.QuadraticAlgebra.starAlgEquiv_apply] at h1
  have hadd : (x + σ x) * (m : FractionRing R) = (y.trace : FractionRing R) := by
    rw [add_mul, hxm, hσxm, ← map_add, ← _root_.QuadraticAlgebra.algebraMap_trace_eq_add_star]; simp
  have hmul : (x * σ x) * ((m ^ 2 : ℤ) : FractionRing R) = (y.norm : FractionRing R) := by
    have hp : (x * σ x) * ((m ^ 2 : ℤ) : FractionRing R) =
        algebraMap R _ y * algebraMap R _ (star y) := by rw [← hxm, ← hσxm]; push_cast; ring
    rw [hp, ← map_mul, ← _root_.QuadraticAlgebra.algebraMap_norm_eq_mul_star]; simp
  have halg : (inferInstance : Algebra ℤ (FractionRing R)) = Ring.toIntAlgebra _ :=
    Subsingleton.elim _ _
  have htr : m ∣ y.trace := dvd_of_isIntegral_of_mul_eq hm0 (halg ▸ hxZ.add hσx) hadd
  have hnm : m ^ 2 ∣ y.norm :=
    dvd_of_isIntegral_of_mul_eq (pow_ne_zero 2 hm0) (halg ▸ hxZ.mul hσx) hmul
  obtain ⟨u, hu⟩ := hdvd_re y hm0 htr hnm; obtain ⟨v, hv⟩ := hdvd_im y hm0 htr hnm
  refine ⟨⟨u, v⟩, mul_right_cancel₀ (Int.cast_ne_zero.mpr hm0) ?_⟩
  have hy_eq : y =
      (⟨u, v⟩ : _root_.QuadraticAlgebra ℤ a b) * (m : _root_.QuadraticAlgebra ℤ a b) := by
    ext <;> simp [hu, hv, mul_comm]
  rw [hxm, hy_eq, map_mul, map_intCast]

namespace ImaginaryOrder

variable {n d : ℤ}

private lemma exists_sq_sub_mul_sq_eq_four_mul_of_dvd {a b m k : ℤ} (hsq : Squarefree d)
    (hm0 : m ≠ 0) (ha : m ∣ a) (h4k : 4 * k = a ^ 2 - d * b ^ 2) (hkm : m ^ 2 ∣ k) :
    ∃ u v w : ℤ, a = m * u ∧ b = m * v ∧ u ^ 2 - d * v ^ 2 = 4 * w := by
  have h4km : m ^ 2 ∣ a ^ 2 - d * b ^ 2 := h4k ▸ dvd_mul_of_dvd_right hkm 4
  rcases ha with ⟨u, hu⟩
  rcases dvd_of_sq_dvd_mul_sq hsq
    (by simpa using dvd_sub (pow_dvd_pow_of_dvd ⟨u, hu⟩ 2) h4km) with ⟨v, hv⟩
  rcases hkm with ⟨w, hw⟩
  refine ⟨u, v, w, hu, hv, mul_left_cancel₀ (pow_ne_zero 2 hm0) ?_⟩
  calc m ^ 2 * (u ^ 2 - d * v ^ 2) = a ^ 2 - d * b ^ 2 := by rw [hu, hv]; ring
    _ = m ^ 2 * (4 * w) := by rw [← h4k, hw]; ring

/-- For squarefree $d$, if $y \in \mathrm{ImaginaryOrder}\,1\,d$ and $m \ne 0$ satisfy
$m \mid \mathrm{tr}(y)$ and $m^2 \mid N(y)$, then $m \mid \mathrm{im}(y)$. -/
theorem dvd_im_of_dvd_trace_of_sq_dvd_norm (hsq : Squarefree d)
    (y : PaperLib.QuadraticAlgebra.ImaginaryOrder 1 d)
    {m : ℤ} (hm0 : m ≠ 0) (htr : m ∣ y.trace) (hnm : m ^ 2 ∣ y.norm) : m ∣ y.im := by
  rw [_root_.QuadraticAlgebra.trace_def] at htr
  by_cases hd1 : d % 4 = 1
  · obtain ⟨_, v, _, _, hv, _⟩ := exists_sq_sub_mul_sq_eq_four_mul_of_dvd hsq hm0
      (by simpa [hd1] using htr)
      (PaperLib.QuadraticAlgebra.ImaginaryOrder.four_mul_norm_maximal_of_mod_four_eq_one hd1 y)
      hnm
    exact ⟨v, hv⟩
  · have h4y : 4 * y.norm = (2 * y.re) ^ 2 - d * (2 * y.im) ^ 2 := by
      simp [_root_.QuadraticAlgebra.norm_def, hd1]; ring
    obtain ⟨_, v, _, _, hv, h4w⟩ := exists_sq_sub_mul_sq_eq_four_mul_of_dvd hsq hm0
      (by simpa [hd1] using htr) h4y hnm
    obtain ⟨v', rfl⟩ := even_right_of_sq_sub_mul_sq_eq_four_mul hsq hd1 h4w
    exact ⟨v', by linarith⟩

/-- For squarefree $d$, if $y \in \mathrm{ImaginaryOrder}\,1\,d$ and $m \ne 0$ satisfy
$m \mid \mathrm{tr}(y)$ and $m^2 \mid N(y)$, then $m \mid \mathrm{re}(y)$. -/
theorem dvd_re_of_dvd_trace_of_sq_dvd_norm (hsq : Squarefree d)
    (y : PaperLib.QuadraticAlgebra.ImaginaryOrder 1 d)
    {m : ℤ} (hm0 : m ≠ 0) (htr : m ∣ y.trace) (hnm : m ^ 2 ∣ y.norm) : m ∣ y.re := by
  rw [_root_.QuadraticAlgebra.trace_def] at htr
  by_cases hd1 : d % 4 = 1
  · obtain ⟨t, v, _, ht, hv, h4w⟩ := exists_sq_sub_mul_sq_eq_four_mul_of_dvd hsq hm0
      (by simpa [hd1] using htr)
      (PaperLib.QuadraticAlgebra.ImaginaryOrder.four_mul_norm_maximal_of_mod_four_eq_one hd1 y)
      hnm
    obtain ⟨u, hu⟩ := even_sub_of_sq_sub_mul_sq_eq_four_mul hd1 h4w
    have h2re : 2 * y.re = 2 * (m * u) := by
      calc 2 * y.re = (2 * y.re + y.im) - y.im := by ring
        _ = 2 * (m * u) := by rw [ht, hv, ← mul_sub, hu]; ring
    exact ⟨u, by omega⟩
  · have h4y : 4 * y.norm = (2 * y.re) ^ 2 - d * (2 * y.im) ^ 2 := by
      simp [_root_.QuadraticAlgebra.norm_def, hd1]; ring
    obtain ⟨u, _, _, hu, _, h4w⟩ := exists_sq_sub_mul_sq_eq_four_mul_of_dvd hsq hm0
      (by simpa [hd1] using htr) h4y hnm
    obtain ⟨u', rfl⟩ := even_left_of_sq_sub_mul_sq_eq_four_mul hsq hd1 h4w
    exact ⟨u', by linarith⟩

/-- For negative squarefree $d < 0$, `ImaginaryOrder 1 d` is integrally closed. -/
theorem isIntegrallyClosed_one_of_squarefree (hd0 : d < 0) (hsq : Squarefree d) :
    IsIntegrallyClosed (PaperLib.QuadraticAlgebra.ImaginaryOrder 1 d) :=
  PaperLib.QuadraticAlgebra.isIntegrallyClosed_of_forall_dvd
    (PaperLib.QuadraticAlgebra.ImaginaryOrder.discr_neg one_ne_zero hd0)
    (dvd_re_of_dvd_trace_of_sq_dvd_norm hsq) (dvd_im_of_dvd_trace_of_sq_dvd_norm hsq)

end ImaginaryOrder

namespace OmegaOrder

variable {n d : ℤ}

/-- In `OmegaOrder n d`, the generator $\omega = n\omega_d$ satisfies
$\omega^2 - n\omega - \lfloor (d - 1)/4 \rfloor n^2 = 0$. -/
theorem omega_sq_sub_eq_zero (n d : ℤ) :
    (_root_.QuadraticAlgebra.omega : PaperLib.QuadraticAlgebra.OmegaOrder n d) ^ 2 -
      (↑n : PaperLib.QuadraticAlgebra.OmegaOrder n d) * _root_.QuadraticAlgebra.omega -
      (↑((d - 1) / 4) : PaperLib.QuadraticAlgebra.OmegaOrder n d) *
        (↑n : PaperLib.QuadraticAlgebra.OmegaOrder n d) ^ 2 = 0 := by
  ext <;> [ (simp [sq]; ring); simp [sq] ]

/-- For $d < 0$, $d \equiv 1 \pmod 4$, and $n \ge 2$, `OmegaOrder n d` is not integrally closed. -/
theorem not_isIntegrallyClosed_of_two_le (hd0 : d < 0) (hd : d % 4 = 1) (hn : 2 ≤ n) :
    ¬ IsIntegrallyClosed (PaperLib.QuadraticAlgebra.OmegaOrder n d) := by
  have hn0 : n ≠ 0 := by omega
  have : IsDomain (PaperLib.QuadraticAlgebra.OmegaOrder n d) :=
    PaperLib.QuadraticAlgebra.OmegaOrder.isDomain hn0 hd0 hd
  refine not_isIntegrallyClosed_of_sq_rel
    (_root_.QuadraticAlgebra.omega : PaperLib.QuadraticAlgebra.OmegaOrder n d) (-1)
    (-((d - 1) / 4)) (Int.cast_ne_zero.mpr hn0) ?_ fun x hnx ↦ ?_
  · have h := omega_sq_sub_eq_zero n d; push_cast; linear_combination h
  · have him : n * x.im = 1 := by simpa using congr_arg _root_.QuadraticAlgebra.im hnx
    rcases Int.eq_one_or_neg_one_of_mul_eq_one him with h1 | h1 <;> omega

/-- For squarefree $d < 0$ with $d \equiv 1 \pmod 4$, `OmegaOrder 1 d` is integrally closed. -/
theorem isIntegrallyClosed_one_of_neg_of_squarefree {d : ℤ}
    (hd0 : d < 0) (hd4 : d % 4 = 1) (hsq : Squarefree d) :
    IsIntegrallyClosed (PaperLib.QuadraticAlgebra.OmegaOrder 1 d) :=
  let _ := ImaginaryOrder.isIntegrallyClosed_one_of_squarefree hd0 hsq
  IsIntegrallyClosed.of_equiv
    (PaperLib.QuadraticAlgebra.ImaginaryOrder.equivOmega 1 hd4).toRingEquiv

end OmegaOrder

namespace ImaginaryOrder

variable {n d : ℤ}

/-- For any $d < 0$ and conductor $n \ge 2$, `ImaginaryOrder n d` is not integrally closed. -/
theorem not_isIntegrallyClosed_of_two_le (hd0 : d < 0) (hn : 2 ≤ n) :
    ¬ IsIntegrallyClosed (PaperLib.QuadraticAlgebra.ImaginaryOrder n d) := by
  intro hIC; by_cases hd : d % 4 = 1
  · exact OmegaOrder.not_isIntegrallyClosed_of_two_le hd0 hd hn
      (IsIntegrallyClosed.of_equiv
        (PaperLib.QuadraticAlgebra.ImaginaryOrder.equivOmega n hd).toRingEquiv)
  · exact PaperLib.Zsqrtd.not_isIntegrallyClosed_order hd0 hn
      (IsIntegrallyClosed.of_equiv (PaperLib.QuadraticAlgebra.ImaginaryOrder.equivZsqrtd n hd))

/-- For squarefree $d < 0$ and $n \ge 1$, `ImaginaryOrder n d` is integrally closed iff $n = 1$. -/
theorem isIntegrallyClosed_iff_eq_one (hd0 : d < 0) (hn : 1 ≤ n) (hsq : Squarefree d) :
    IsIntegrallyClosed (PaperLib.QuadraticAlgebra.ImaginaryOrder n d) ↔ n = 1 :=
  ⟨fun h ↦ by by_contra hne; exact not_isIntegrallyClosed_of_two_le hd0 (by omega) h,
    by rintro rfl; exact isIntegrallyClosed_one_of_squarefree hd0 hsq⟩

/-- The Eisenstein maximal order `ImaginaryOrder 1 (-3)` is integrally closed. -/
theorem isIntegrallyClosed_one_neg_three :
    IsIntegrallyClosed (PaperLib.QuadraticAlgebra.ImaginaryOrder 1 (-3)) :=
  isIntegrallyClosed_one_of_squarefree (by decide)
    (Int.squarefree_natAbs.mp Nat.prime_three.squarefree)

/-- At $d = -4$, `ImaginaryOrder 1 (-4)` ($\mathbb{Z}[2i]$) is not integrally closed. -/
theorem not_isIntegrallyClosed_one_neg_four :
    ¬ IsIntegrallyClosed (PaperLib.QuadraticAlgebra.ImaginaryOrder 1 (-4)) := by
  intro hIC
  have h1 : IsIntegrallyClosed (ℤ√(-4)) :=
    IsIntegrallyClosed.of_equiv
      (PaperLib.QuadraticAlgebra.ImaginaryOrder.equivMaximalZsqrtd
        (by decide : (-4 : ℤ) % 4 ≠ 1))
  have h2 : (-4 : ℤ) = (2 : ℤ) ^ 2 * (-1) := by ring
  exact PaperLib.Zsqrtd.not_isIntegrallyClosed_order (d := -1) (n := 2)
    (by decide) (by decide) (h2 ▸ h1)

end ImaginaryOrder

end QuadraticAlgebra

/-- For squarefree $d < 0$ with $d \not\equiv 1 \pmod 4$, `ℤ√d` is integrally closed. -/
theorem Zsqrtd.isIntegrallyClosed_of_neg_of_squarefree {d : ℤ} (hd0 : d < 0) (hd4 : d % 4 ≠ 1)
    (hsq : Squarefree d) : IsIntegrallyClosed (ℤ√d) :=
  let _ := PaperLib.QuadraticAlgebra.ImaginaryOrder.isIntegrallyClosed_one_of_squarefree hd0 hsq
  IsIntegrallyClosed.of_equiv (PaperLib.QuadraticAlgebra.ImaginaryOrder.equivMaximalZsqrtd hd4)

end IntegralClosure

/-! ### Unsigned normset of the ring of integers of a number field -/

namespace NumberField.RingOfIntegers

/-- Unsigned norm map $\alpha \mapsto |N_{\mathcal{O}_K / \mathbb{Z}}(\alpha)|$ on the ring of
integers $\mathcal{O}_K$ of a number field $K$, bundled as a `MonoidWithZeroHom`. -/
@[expose] noncomputable def natNormMonoidWithZeroHom (K : Type*) [Field K] [NumberField K] :
    𝓞 K →*₀ ℕ :=
  { toFun := fun α ↦ (Algebra.norm ℤ α).natAbs, map_zero' := by simp,
    map_one' := by simp, map_mul' := fun α β ↦ by rw [map_mul, Int.natAbs_mul] }

/-- Definitional formula for `PaperLib.NumberField.RingOfIntegers.natNormMonoidWithZeroHom`. -/
theorem natNormMonoidWithZeroHom_def (K : Type*) [Field K] [NumberField K] :
    natNormMonoidWithZeroHom K =
      { toFun := fun α ↦ (Algebra.norm ℤ α).natAbs, map_zero' := by simp,
        map_one' := by simp, map_mul' := fun α β ↦ by rw [map_mul, Int.natAbs_mul] } := rfl

/-- Evaluation of `PaperLib.NumberField.RingOfIntegers.natNormMonoidWithZeroHom`. -/
@[simp, grind =]
theorem natNormMonoidWithZeroHom_apply (K : Type*) [Field K] [NumberField K] (α : 𝓞 K) :
    natNormMonoidWithZeroHom K α = (Algebra.norm ℤ α).natAbs := rfl

/-- Unsigned normset $\mathcal{N}_+(K) = \{|N_{\mathcal{O}_K / \mathbb{Z}}(\alpha)| \mid
\alpha \in \mathcal{O}_K\}$ of the ring of integers of a number field $K$. -/
@[expose] noncomputable def natNormset (K : Type*) [Field K] [NumberField K] : Submonoid ℕ :=
  MonoidHom.mrange (natNormMonoidWithZeroHom K)

/-- Definitional formula for `PaperLib.NumberField.RingOfIntegers.natNormset`. -/
theorem natNormset_def (K : Type*) [Field K] [NumberField K] :
    natNormset K = MonoidHom.mrange (natNormMonoidWithZeroHom K) := rfl

/-- Membership characterization for `PaperLib.NumberField.RingOfIntegers.natNormset`. -/
theorem mem_natNormset_iff {K : Type*} [Field K] [NumberField K] {n : ℕ} :
    n ∈ natNormset K ↔ ∃ α : 𝓞 K, (Algebra.norm ℤ α).natAbs = n := by simp [natNormset_def]

end NumberField.RingOfIntegers

/-! ### Signed and unsigned normsets on `ℤ√d` and number-field bridges -/

namespace Zsqrtd

/-- Signed norm map $z \mapsto \mathrm{Nm}(z)$ on `ℤ√d` as a `MonoidWithZeroHom`. -/
@[expose] def normMonoidWithZeroHom (d : ℤ) : ℤ√d →*₀ ℤ :=
  { toMonoidHom := _root_.Zsqrtd.normMonoidHom, map_zero' := _root_.Zsqrtd.norm_zero }

/-- Definitional formula for `PaperLib.Zsqrtd.normMonoidWithZeroHom`. -/
theorem normMonoidWithZeroHom_def (d : ℤ) :
    normMonoidWithZeroHom d =
      { toMonoidHom := _root_.Zsqrtd.normMonoidHom, map_zero' := _root_.Zsqrtd.norm_zero } := rfl

/-- Evaluation of `PaperLib.Zsqrtd.normMonoidWithZeroHom` on $z \in \mathbb{Z}[\sqrt{d}]$. -/
@[simp, grind =] theorem normMonoidWithZeroHom_apply (d : ℤ) (z : ℤ√d) :
    normMonoidWithZeroHom d z = z.norm := rfl

/-- Signed normset $\mathcal{N}(\mathbb{Z}[\sqrt{d}])$ as a submonoid of $\mathbb{Z}$. -/
@[expose] def normset (d : ℤ) : Submonoid ℤ := MonoidHom.mrange (normMonoidWithZeroHom d)

/-- Definitional formula for `PaperLib.Zsqrtd.normset`. -/
theorem normset_def (d : ℤ) : normset d = MonoidHom.mrange (normMonoidWithZeroHom d) := rfl

/-- Membership characterization for `PaperLib.Zsqrtd.normset d`. -/
theorem mem_normset_iff {d n : ℤ} : n ∈ normset d ↔ ∃ z : ℤ√d, z.norm = n := Iff.rfl

/-- Zero belongs to `PaperLib.Zsqrtd.normset d` for every $d \in \mathbb{Z}$. -/
theorem zero_mem_normset (d : ℤ) : (0 : ℤ) ∈ normset d := ⟨0, _root_.Zsqrtd.norm_zero⟩

/-- `CommMonoidWithZero` structure on `PaperLib.Zsqrtd.normset d` inherited from
`MonoidHom.mrange`. -/
instance instCommMonoidWithZeroNormset (d : ℤ) : CommMonoidWithZero (normset d) :=
  inferInstanceAs (CommMonoidWithZero (MonoidHom.mrange (normMonoidWithZeroHom d)))

/-- `IsCancelMulZero` structure on `PaperLib.Zsqrtd.normset d` pulled back along `Subtype.val`. -/
instance instIsCancelMulZeroNormset (d : ℤ) : IsCancelMulZero (normset d) :=
  Subtype.coe_injective.isCancelMulZero Subtype.val rfl (fun _ _ ↦ rfl)

/-- Unsigned norm map $z \mapsto |\mathrm{Nm}(z)|$ on `ℤ√d` as a `MonoidWithZeroHom`. -/
@[expose] def natNormMonoidWithZeroHom (d : ℤ) : ℤ√d →*₀ ℕ :=
  { toFun := fun z ↦ z.norm.natAbs, map_zero' := by simp,
    map_one' := by simp,
    map_mul' := fun a b ↦ by rw [_root_.Zsqrtd.norm_mul, Int.natAbs_mul] }

/-- Definitional formula for `PaperLib.Zsqrtd.natNormMonoidWithZeroHom`. -/
theorem natNormMonoidWithZeroHom_def (d : ℤ) :
    natNormMonoidWithZeroHom d =
      { toFun := fun z ↦ z.norm.natAbs, map_zero' := by simp,
        map_one' := by simp,
        map_mul' := fun a b ↦ by rw [_root_.Zsqrtd.norm_mul, Int.natAbs_mul] } := rfl

/-- Evaluation of `PaperLib.Zsqrtd.natNormMonoidWithZeroHom` on $z \in \mathbb{Z}[\sqrt{d}]$. -/
@[simp, grind =] theorem natNormMonoidWithZeroHom_apply (d : ℤ) (z : ℤ√d) :
    natNormMonoidWithZeroHom d z = z.norm.natAbs := rfl

/-- Unsigned normset $\mathcal{N}_+(\mathbb{Z}[\sqrt{d}])$ as a submonoid of $\mathbb{N}$. -/
@[expose] def natNormset (d : ℤ) : Submonoid ℕ := MonoidHom.mrange (natNormMonoidWithZeroHom d)

/-- Definitional formula for `PaperLib.Zsqrtd.natNormset`. -/
theorem natNormset_def (d : ℤ) : natNormset d = MonoidHom.mrange (natNormMonoidWithZeroHom d) := rfl

/-- Membership characterization for `PaperLib.Zsqrtd.natNormset d`. -/
theorem mem_natNormset_iff {d : ℤ} {n : ℕ} :
    n ∈ natNormset d ↔ ∃ z : ℤ√d, z.norm.natAbs = n := by simp [natNormset_def]

/-- For $d < 0$, every integer in `PaperLib.Zsqrtd.normset d` is nonnegative. -/
theorem nonneg_of_mem_normset_of_neg {d : ℤ} (hd : d < 0) {n : ℤ} (hn : n ∈ normset d) : 0 ≤ n := by
  obtain ⟨z, rfl⟩ := mem_normset_iff.mp hn; exact _root_.Zsqrtd.norm_nonneg hd.le z

/-- For $d < 0$, any unit $x \in (\mathrm{normset}(d))^\times$ has underlying integer $1$. -/
theorem val_eq_one_of_isUnit_normset_of_neg {d : ℤ} (hd : d < 0) {x : normset d}
    (hx : IsUnit x) : x.1 = 1 := by
  obtain ⟨u, rfl⟩ := hx; have h1 : u.val.1 * u.inv.1 = 1 := congrArg Subtype.val u.val_inv
  exact Int.eq_one_of_dvd_one (nonneg_of_mem_normset_of_neg hd u.val.2) ⟨u.inv.1, h1.symm⟩

/-- For $d < 0$, $x \in \mathrm{normset}(d)$ is a unit iff $(x : \mathbb{Z}) = 1$. -/
theorem isUnit_normset_iff_of_neg {d : ℤ} (hd : d < 0) {x : normset d} :
    IsUnit x ↔ x.1 = 1 :=
  ⟨val_eq_one_of_isUnit_normset_of_neg hd, fun h ↦ (Subtype.ext h : x = 1) ▸ isUnit_one⟩

/-- For $d < 0$, two elements of `PaperLib.Zsqrtd.normset d` are associated if and only if they
are equal. -/
theorem associated_normset_iff_of_neg {d : ℤ} (hd : d < 0) {a b : normset d} :
    Associated a b ↔ a = b := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ h ▸ Associated.refl a⟩
  have hu1 : u.val = 1 := Subtype.ext (val_eq_one_of_isUnit_normset_of_neg hd u.isUnit)
  rw [← hu, hu1, mul_one]

/-- For $d < 0$, the signed normset `PaperLib.Zsqrtd.normset d ≤ ℤ` is multiplicatively isomorphic
to the unsigned normset `PaperLib.Zsqrtd.natNormset d ≤ ℕ` via `Int.natAbs` and `Nat.cast`. -/
@[expose] def normsetMulEquivNatNormset {d : ℤ} (hd : d < 0) : normset d ≃* natNormset d where
  toFun x := ⟨x.1.natAbs, by
    obtain ⟨z, hz⟩ := mem_normset_iff.mp x.2
    exact mem_natNormset_iff.mpr ⟨z, congrArg Int.natAbs hz⟩⟩
  invFun y := ⟨(y.1 : ℤ), by
    obtain ⟨z, hz⟩ := mem_natNormset_iff.mp y.2
    exact mem_normset_iff.mpr
      ⟨z, (Int.natAbs_of_nonneg (_root_.Zsqrtd.norm_nonneg hd.le z)).symm.trans
        (congrArg Nat.cast hz)⟩⟩
  left_inv x := Subtype.ext (Int.natAbs_of_nonneg (nonneg_of_mem_normset_of_neg hd x.2))
  right_inv y := Subtype.ext (Int.natAbs_natCast y.1)
  map_mul' a b := Subtype.ext (Int.natAbs_mul a.1 b.1)

/-- Underlying natural number of `PaperLib.Zsqrtd.normsetMulEquivNatNormset hd x`. -/
@[simp, grind =] theorem coe_normsetMulEquivNatNormset_apply {d : ℤ} (hd : d < 0) (x : normset d) :
    (normsetMulEquivNatNormset hd x).1 = x.1.natAbs := rfl

/-- Underlying integer of `(PaperLib.Zsqrtd.normsetMulEquivNatNormset hd).symm y`. -/
@[simp, grind =]
theorem coe_normsetMulEquivNatNormset_symm_apply {d : ℤ} (hd : d < 0) (y : natNormset d) :
    ((normsetMulEquivNatNormset hd).symm y).1 = y.1 := rfl

/-- Coordinate $\mathbb{Z}$-linear equivalence $\mathbb{Z}[\sqrt{d}] \simeq_{\mathbb{Z}}
(\mathrm{Fin}\,2 \to \mathbb{Z})$. -/
@[expose] def linearEquivFinTwo (d : ℤ) : ℤ√d ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  { toFun := fun z ↦ ![z.re, z.im], invFun := fun f ↦ ⟨f 0, f 1⟩,
    left_inv := fun z ↦ by cases z; rfl, right_inv := fun f ↦ by ext i; fin_cases i <;> rfl,
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl,
    map_smul' := fun _ z ↦ by ext i; fin_cases i <;> simp [zsmul_eq_mul] }

/-- Evaluation of `PaperLib.Zsqrtd.linearEquivFinTwo` on $z \in \mathbb{Z}[\sqrt{d}]$. -/
@[simp, grind =]
theorem linearEquivFinTwo_apply (d : ℤ) (z : ℤ√d) : linearEquivFinTwo d z = ![z.re, z.im] := rfl

/-- Evaluation of `(PaperLib.Zsqrtd.linearEquivFinTwo d).symm` on
$f : \mathrm{Fin}\,2 \to \mathbb{Z}$. -/
@[simp, grind =] theorem linearEquivFinTwo_symm_apply (d : ℤ) (f : Fin 2 → ℤ) :
    (linearEquivFinTwo d).symm f = ⟨f 0, f 1⟩ := rfl

/-- Canonical $\mathbb{Z}$-basis $(1, \sqrt{d})$ of $\mathbb{Z}[\sqrt{d}]$. -/
@[expose] noncomputable def basisInt (d : ℤ) : Module.Basis (Fin 2) ℤ (ℤ√d) :=
  Module.Basis.ofEquivFun (linearEquivFinTwo d)

/-- Definitional formula for `PaperLib.Zsqrtd.basisInt`. -/
theorem basisInt_def (d : ℤ) : basisInt d = Module.Basis.ofEquivFun (linearEquivFinTwo d) := rfl

/-- First basis vector of `PaperLib.Zsqrtd.basisInt d` is $1$. -/
@[simp, grind =] theorem basisInt_zero (d : ℤ) : basisInt d 0 = 1 := by ext <;> simp [basisInt_def]

/-- Second basis vector of `PaperLib.Zsqrtd.basisInt d` is $\sqrt{d} = \langle 0, 1 \rangle$. -/
@[simp, grind =] theorem basisInt_one (d : ℤ) : basisInt d 1 = ⟨0, 1⟩ := by
  ext <;> simp [basisInt_def]

/-- Coordinate representation of $z \in \mathbb{Z}[\sqrt{d}]$ in `PaperLib.Zsqrtd.basisInt d`. -/
@[simp, grind =] theorem basisInt_repr (d : ℤ) (z : ℤ√d) :
    (basisInt d).repr z = ![z.re, z.im] := by
  ext i; fin_cases i <;> simp [basisInt_def]

/-- On $\mathbb{Z}[\sqrt{d}]$, `Algebra.norm ℤ z` coincides with `z.norm`. -/
theorem algebraNorm_eq_norm {d : ℤ} (z : ℤ√d) : Algebra.norm ℤ z = z.norm := by
  rw [Algebra.norm_eq_matrix_det (basisInt d), Matrix.det_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, _root_.Zsqrtd.norm_def]

/-- Across any ring isomorphism $e : \mathbb{Z}[\sqrt{d}] \simeq^{+*} R$, `Algebra.norm ℤ (e z)`
equals `z.norm`. -/
theorem algebraNorm_eq_of_ringEquiv {d : ℤ} {R : Type*} [CommRing R]
    (e : ℤ√d ≃+* R) (z : ℤ√d) : Algebra.norm ℤ (e z) = z.norm := by
  let eAlg : ℤ√d ≃ₐ[ℤ] R := AlgEquiv.ofRingEquiv (f := e) (fun _ ↦ by simp)
  exact (Algebra.norm_eq_of_algEquiv eAlg z).trans (algebraNorm_eq_norm z)

/-- Whenever $\mathbb{Z}[\sqrt{d}] \simeq^{+*} \mathcal{O}_K$ for a number field $K$, the unsigned
normset `PaperLib.Zsqrtd.natNormset d` equals `PaperLib.NumberField.RingOfIntegers.natNormset K`. -/
theorem natNormset_eq_of_ringEquiv {d : ℤ} {K : Type*} [Field K] [NumberField K]
    (e : ℤ√d ≃+* 𝓞 K) : natNormset d = PaperLib.NumberField.RingOfIntegers.natNormset K := by
  ext n; simp only [mem_natNormset_iff, PaperLib.NumberField.RingOfIntegers.mem_natNormset_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨e z, by rw [algebraNorm_eq_of_ringEquiv e z, hz]⟩,
    fun ⟨x, hx⟩ ↦ ⟨e.symm x, ?_⟩⟩
  have h := algebraNorm_eq_of_ringEquiv e (e.symm x)
  rw [e.apply_symm_apply] at h; rw [← h, hx]

/-- For $d < 0$ and any ring isomorphism $e : \mathbb{Z}[\sqrt{d}] \simeq^{+*} \mathcal{O}_K$,
`PaperLib.Zsqrtd.normset d` is multiplicatively isomorphic to
`PaperLib.NumberField.RingOfIntegers.natNormset K`. -/
@[expose] noncomputable def normsetMulEquivRingOfIntegersNatNormset {d : ℤ} (hd : d < 0)
    {K : Type*} [Field K] [NumberField K] (e : ℤ√d ≃+* 𝓞 K) :
    normset d ≃* PaperLib.NumberField.RingOfIntegers.natNormset K :=
  (normsetMulEquivNatNormset hd).trans (MulEquiv.submonoidCongr (natNormset_eq_of_ringEquiv e))

/-- Definitional formula for `PaperLib.Zsqrtd.normsetMulEquivRingOfIntegersNatNormset`. -/
theorem normsetMulEquivRingOfIntegersNatNormset_def {d : ℤ} (hd : d < 0)
    {K : Type*} [Field K] [NumberField K] (e : ℤ√d ≃+* 𝓞 K) :
    normsetMulEquivRingOfIntegersNatNormset hd e =
      (normsetMulEquivNatNormset hd).trans
        (MulEquiv.submonoidCongr (natNormset_eq_of_ringEquiv e)) := rfl

/-- Underlying natural number of `normsetMulEquivRingOfIntegersNatNormset hd e x`. -/
@[simp, grind =]
theorem coe_normsetMulEquivRingOfIntegersNatNormset_apply {d : ℤ} (hd : d < 0)
    {K : Type*} [Field K] [NumberField K] (e : ℤ√d ≃+* 𝓞 K) (x : normset d) :
    (normsetMulEquivRingOfIntegersNatNormset hd e x).1 = x.1.natAbs := rfl

/-- Underlying integer of `(normsetMulEquivRingOfIntegersNatNormset hd e).symm y`. -/
@[simp, grind =]
theorem coe_normsetMulEquivRingOfIntegersNatNormset_symm_apply {d : ℤ} (hd : d < 0)
    {K : Type*} [Field K] [NumberField K] (e : ℤ√d ≃+* 𝓞 K)
    (y : PaperLib.NumberField.RingOfIntegers.natNormset K) :
    ((normsetMulEquivRingOfIntegersNatNormset hd e).symm y).1 = y.1 := rfl

/-- For squarefree $d < 0$ with $d \not\equiv 1 \pmod 4$, $\mathbb{Z}[\sqrt{d}]$ is a Dedekind
domain. -/
theorem isDedekindDomain_of_neg_of_squarefree {d : ℤ} (hd : d < 0) (hd1 : d % 4 ≠ 1)
    (hsq : Squarefree d) : IsDedekindDomain (ℤ√d) := by
  have : IsDomain (ℤ√d) := PaperLib.Zsqrtd.isDomain_of_lt_zero hd
  have : Module.Finite ℤ (ℤ√d) := Module.Finite.of_basis (basisInt d)
  have : IsNoetherianRing (ℤ√d) := IsNoetherianRing.of_finite ℤ (ℤ√d)
  have : Algebra.IsIntegral ℤ (ℤ√d) := Algebra.IsIntegral.of_finite ℤ (ℤ√d)
  have : Ring.DimensionLEOne (ℤ√d) := Ring.DimensionLEOne.of_isIntegral ℤ (ℤ√d)
  have : IsIntegrallyClosed (ℤ√d) := isIntegrallyClosed_of_neg_of_squarefree hd hd1 hsq
  exact (isDedekindDomain_iff (ℤ√d) (FractionRing (ℤ√d))).mpr
    ⟨inferInstance, inferInstance, inferInstance,
      fun hx ↦ (isIntegrallyClosed_iff (FractionRing (ℤ√d))).mp inferInstance hx⟩

/-! ### Small norms, non-unique normset factorization, and ideal conjugation -/

/-- For $d < 0$, any $z \in \mathbb{Z}[\sqrt{d}]$ with $\mathrm{Nm}(z) < -d$ has
$\mathrm{im}(z) = 0$. -/
theorem im_eq_zero_of_norm_lt_neg {d : ℤ} (hd : d < 0) {z : ℤ√d} (hlt : z.norm < -d) :
    z.im = 0 := by
  by_contra hy
  exact not_le_of_gt hlt (PaperLib.Zsqrtd.neg_le_norm_of_im_ne_zero hd hy)

/-- For $d < 0$, any $z \in \mathbb{Z}[\sqrt{d}]$ with $\mathrm{Nm}(z) < -d$ satisfies
$\mathrm{Nm}(z) = \mathrm{re}(z)^2$. -/
theorem norm_eq_re_sq_of_norm_lt_neg {d : ℤ} (hd : d < 0) {z : ℤ√d} (hlt : z.norm < -d) :
    z.norm = z.re ^ 2 := by
  rw [_root_.Zsqrtd.norm_def, im_eq_zero_of_norm_lt_neg hd hlt]; ring

/-- For $d < 0$, every $n \in \mathcal{N}(\mathbb{Z}[\sqrt{d}])$ with $n < -d$ is a perfect
square in $\mathbb{Z}$. -/
theorem isSquare_of_mem_normset_of_lt_neg {d n : ℤ} (hd : d < 0) (hn : n ∈ normset d)
    (hlt : n < -d) : IsSquare n := by
  obtain ⟨z, rfl⟩ := mem_normset_iff.mp hn
  exact ⟨z.re, by rw [norm_eq_re_sq_of_norm_lt_neg hd hlt, sq]⟩

private lemma not_mem_normset_neg_fourteen_of_lt {n : ℤ} (hlt : n < 14)
    (hnot : n ∉ ({0, 1, 4, 9} : Set ℤ)) : n ∉ normset (-14) := fun hn ↦ by
  obtain ⟨r, hr⟩ := isSquare_of_mem_normset_of_lt_neg (by decide : (-14 : ℤ) < 0) hn hlt
  have h1 : -4 < r := by nlinarith
  have h2 : r < 4 := by nlinarith
  subst hr
  interval_cases r <;> simp at hnot

private lemma irreducible_normset_neg_fourteen_of_forall {x : normset (-14)} {n : ℤ}
    (hx : x.1 = n) (hn : 1 < n)
    (hfac : ∀ a b : ℤ, 0 ≤ a → a ≤ n → a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 6 → b ≠ 2 ∧ b ≠ 3 ∧ b ≠ 6 →
      a * b = n → a = 1 ∨ b = 1) : Irreducible x := by
  have hd : (-14 : ℤ) < 0 := by decide
  have h236 : ∀ {k : ℤ}, k ∈ normset (-14) → k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 6 := fun hk ↦
    ⟨fun h ↦ not_mem_normset_neg_fourteen_of_lt (by decide) (by simp) (h ▸ hk),
     fun h ↦ not_mem_normset_neg_fourteen_of_lt (by decide) (by simp) (h ▸ hk),
     fun h ↦ not_mem_normset_neg_fourteen_of_lt (by decide) (by simp) (h ▸ hk)⟩
  rw [irreducible_iff, isUnit_normset_iff_of_neg hd]
  refine ⟨by omega, fun a b hab ↦ ?_⟩
  rw [isUnit_normset_iff_of_neg hd, isUnit_normset_iff_of_neg hd]
  have hval : a.1 * b.1 = n := (congrArg Subtype.val hab).symm.trans hx
  exact hfac a.1 b.1 (nonneg_of_mem_normset_of_neg hd a.2)
    (Int.le_of_dvd (by omega) ⟨b.1, hval.symm⟩) (h236 a.2) (h236 b.2) hval

/-- The signed normset $\mathcal{N}(\mathbb{Z}[\sqrt{-14}])$ is not a unique factorization monoid,
witnessed by the non-unique factorization $18^2 = 4 \cdot 9^2$ with $4, 9, 18$ irreducible. -/
theorem not_uniqueFactorizationMonoid_normset_neg_fourteen :
    ¬ UniqueFactorizationMonoid (normset (-14)) := by
  intro hufd
  let x4 : normset (-14) := ⟨4, ⟨⟨2, 0⟩, by decide⟩⟩
  let x9 : normset (-14) := ⟨9, ⟨⟨3, 0⟩, by decide⟩⟩
  let x18 : normset (-14) := ⟨18, ⟨⟨2, 1⟩, by decide⟩⟩
  have hirr9 : Irreducible x9 :=
    irreducible_normset_neg_fourteen_of_forall (n := 9) rfl (by decide)
      fun a _ _ _ _ _ _ ↦ by interval_cases a <;> omega
  have hprime9 : Prime x9 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr9
  have hdvd : x9 ∣ x18 ^ 2 := ⟨x4 * x9, by ext; decide⟩
  obtain ⟨c, hc⟩ := hprime9.dvd_of_dvd_pow hdvd
  have hval : (9 : ℤ) * c.1 = 18 := (congrArg Subtype.val hc).symm
  exact not_mem_normset_neg_fourteen_of_lt (by decide : (2 : ℤ) < 14) (by simp)
    ((by omega : c.1 = 2) ▸ c.2)

/-- Product of `Ideal.span {α}` with its conjugate ideal is `Ideal.span {(α.norm : ℤ√d)}`. -/
theorem span_singleton_mul_map_starRingAut {d : ℤ} (α : ℤ√d) :
    _root_.Ideal.span ({α} : Set (ℤ√d)) *
      _root_.Ideal.map starRingAut.toRingHom (_root_.Ideal.span ({α} : Set (ℤ√d))) =
      _root_.Ideal.span ({(α.norm : ℤ√d)} : Set (ℤ√d)) := by
  rw [_root_.Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    starRingAut_apply, _root_.Ideal.span_singleton_mul_span_singleton,
    ← _root_.Zsqrtd.norm_eq_mul_conj]

private example : IsDedekindDomain (ℤ√(-14)) :=
  isDedekindDomain_of_neg_of_squarefree (by decide) (by decide)
    (Int.squarefree_natAbs.mp (by decide +kernel))

end Zsqrtd

/-! ### Prime-ideal factor identifications in Dedekind domains -/

namespace Ideal

private lemma eq_and_eq_of_dvd_of_mul_eq_mul_prime {R : Type*} [CommRing R] [IsDedekindDomain R]
    {Q₁ Q₂ I₀ K : _root_.Ideal R} (hQ₁ : Prime Q₁) (hQ₂ : Prime Q₂) (hK : ¬ IsUnit K)
    (h : I₀ * K = Q₁ * Q₂) (hdvd : Q₁ ∣ I₀) : I₀ = Q₁ ∧ K = Q₂ := by
  rcases hdvd with ⟨A, rfl⟩
  have hAK : A * K = Q₂ := mul_left_cancel₀ hQ₁.ne_zero (by rw [← mul_assoc, h])
  have hA : A = ⊤ :=
    _root_.Ideal.isUnit_iff.mp ((hQ₂.irreducible.isUnit_or_isUnit hAK.symm).resolve_right hK)
  subst hA; exact ⟨_root_.Ideal.mul_top Q₁, by simpa using hAK⟩

/-- If non-unit ideals in a Dedekind domain satisfy $I_0 K = Q_1 Q_2$ for nonzero prime ideals
$Q_1, Q_2$ (`Prime` in `Ideal R`), then $(I_0 = Q_1 \land K = Q_2)$ or
$(I_0 = Q_2 \land K = Q_1)$. -/
theorem eq_or_eq_of_mul_eq_mul_prime {R : Type*} [CommRing R] [IsDedekindDomain R]
    {Q₁ Q₂ I₀ K : _root_.Ideal R} (hQ₁ : Prime Q₁) (hQ₂ : Prime Q₂)
    (hI₀ : ¬ IsUnit I₀) (hK : ¬ IsUnit K) (h : I₀ * K = Q₁ * Q₂) :
    (I₀ = Q₁ ∧ K = Q₂) ∨ (I₀ = Q₂ ∧ K = Q₁) :=
  (hQ₁.dvd_or_dvd ⟨Q₂, h⟩).imp
    (eq_and_eq_of_dvd_of_mul_eq_mul_prime hQ₁ hQ₂ hK h)
    (fun hK1 ↦ (eq_and_eq_of_dvd_of_mul_eq_mul_prime hQ₁ hQ₂ hI₀ (mul_comm I₀ K ▸ h) hK1).symm)

private lemma mem_or_mem_of_dvd_of_mul_eq_mul_mul_prime {R : Type*} [CommRing R]
    [IsDedekindDomain R] {Q₁ Q₂ Q₃ I₀ K : _root_.Ideal R} (hQ₁ : Prime Q₁) (hQ₂ : Prime Q₂)
    (hQ₃ : Prime Q₃) (hK : ¬ IsUnit K) (h : I₀ * K = Q₁ * Q₂ * Q₃) (hdvd : Q₃ ∣ I₀) :
    (I₀ = Q₁ ∨ I₀ = Q₂ ∨ I₀ = Q₃) ∨ (K = Q₁ ∨ K = Q₂ ∨ K = Q₃) := by
  rcases hdvd with ⟨A, rfl⟩
  have hAK : A * K = Q₁ * Q₂ :=
    mul_left_cancel₀ hQ₃.ne_zero (by rw [← mul_assoc, h, mul_comm])
  by_cases hA : IsUnit A
  · exact Or.inl (Or.inr (Or.inr (by rw [_root_.Ideal.isUnit_iff.mp hA, _root_.Ideal.mul_top])))
  · rcases eq_or_eq_of_mul_eq_mul_prime hQ₁ hQ₂ hA hK hAK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

/-- If non-unit ideals in a Dedekind domain satisfy $I_0 K = Q_1 Q_2 Q_3$ for nonzero prime ideals
$Q_1, Q_2, Q_3$ (`Prime` in `Ideal R`), then $I_0 \in \{Q_1, Q_2, Q_3\}$ or
$K \in \{Q_1, Q_2, Q_3\}$. -/
theorem eq_or_eq_of_mul_eq_mul_mul_prime {R : Type*} [CommRing R] [IsDedekindDomain R]
    {Q₁ Q₂ Q₃ I₀ K : _root_.Ideal R} (hQ₁ : Prime Q₁) (hQ₂ : Prime Q₂) (hQ₃ : Prime Q₃)
    (hI₀ : ¬ IsUnit I₀) (hK : ¬ IsUnit K) (h : I₀ * K = Q₁ * Q₂ * Q₃) :
    (I₀ = Q₁ ∨ I₀ = Q₂ ∨ I₀ = Q₃) ∨ (K = Q₁ ∨ K = Q₂ ∨ K = Q₃) :=
  (hQ₃.dvd_or_dvd ⟨Q₁ * Q₂, by rw [h, mul_comm]⟩).elim
    (mem_or_mem_of_dvd_of_mul_eq_mul_mul_prime hQ₁ hQ₂ hQ₃ hK h)
    (fun hK3 ↦ (mem_or_mem_of_dvd_of_mul_eq_mul_mul_prime hQ₁ hQ₂ hQ₃ hI₀
      (mul_comm I₀ K ▸ h) hK3).symm)

/-- If non-unit ideals in a Dedekind domain satisfy $I_0 K = Q_1 Q_2^2$ for nonzero prime ideals
$Q_1, Q_2$ (`Prime` in `Ideal R`), then $I_0 \in \{Q_1, Q_2\}$ or $K \in \{Q_1, Q_2\}$. -/
theorem eq_or_eq_of_mul_eq_mul_sq_prime {R : Type*} [CommRing R] [IsDedekindDomain R]
    {Q₁ Q₂ I₀ K : _root_.Ideal R} (hQ₁ : Prime Q₁) (hQ₂ : Prime Q₂)
    (hI₀ : ¬ IsUnit I₀) (hK : ¬ IsUnit K) (h : I₀ * K = Q₁ * Q₂ ^ 2) :
    (I₀ = Q₁ ∨ I₀ = Q₂) ∨ (K = Q₁ ∨ K = Q₂) := by
  have hmul : I₀ * K = Q₁ * Q₂ * Q₂ := by rw [h, sq, ← mul_assoc]
  rcases eq_or_eq_of_mul_eq_mul_mul_prime hQ₁ hQ₂ hQ₂ hI₀ hK hmul with
      (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp

end Ideal

end PaperLib
