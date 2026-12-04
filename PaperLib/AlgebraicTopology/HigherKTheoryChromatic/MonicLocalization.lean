module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Monic Localization of Polynomials over a PID

Let `R` be a principal ideal domain and let `Polynomial.monicSubmonoid R` be the submonoid of monic
polynomials in `Polynomial R`. This file proves that `Localization (Polynomial.monicSubmonoid R)` is
again a principal ideal domain (Quillen 1976; Lam, *Serre's Problem on Projective Modules*, Ch. IV),
used in the inductive step of the Quillen–Suslin theorem.

## Main declarations

- `Polynomial.monicSubmonoid`: the submonoid of monic polynomials in `Polynomial R`, with
  membership characterization `Polynomial.mem_monicSubmonoid`.
- `Polynomial.monicSubmonoid_le_nonZeroDivisors`: every monic polynomial is a non-zero-divisor.
- `Polynomial.isDomain_localization_monicSubmonoid`: `Localization (monicSubmonoid R)` is an
  integral domain when `R` is an integral domain.
- `Polynomial.isPrincipalIdealRing_localization_monicSubmonoid`: `Localization (monicSubmonoid R)`
  is a principal ideal ring when `R` is a principal ideal domain.
- `Polynomial.X_mem_monicSubmonoid`, `Polynomial.zero_notMem_monicSubmonoid`,
  `Polynomial.C_two_mul_X_notMem_monicSubmonoid_int`,
  `Polynomial.nontrivial_localization_monicSubmonoid`, and
  `Polynomial.isPrincipalIdealRing_localization_monicSubmonoid_int`: positive and negative
  membership and nontrivial-PID witnesses.
-/

public section

noncomputable section

universe u

namespace Polynomial

/-- The multiplicative submonoid of monic polynomials in `Polynomial R`. -/
def monicSubmonoid (R : Type u) [CommSemiring R] : Submonoid (Polynomial R) where
  carrier := {p : Polynomial R | p.Monic}
  one_mem' := Polynomial.monic_one
  mul_mem' hp hq := hp.mul hq

/-- A polynomial belongs to `Polynomial.monicSubmonoid R` if and only if it is monic. -/
@[simp, grind =]
theorem mem_monicSubmonoid {R : Type u} [CommSemiring R] {p : Polynomial R} :
    p ∈ monicSubmonoid R ↔ p.Monic :=
  Iff.rfl

/-- Every monic polynomial in `Polynomial R` is a non-zero-divisor. -/
theorem monicSubmonoid_le_nonZeroDivisors (R : Type u) [CommRing R] :
    monicSubmonoid R ≤ nonZeroDivisors (Polynomial R) := by
  intro p hp
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ (hp.mul_left_eq_zero_iff).mp hq⟩
  rw [mul_comm] at hq
  exact (hp.mul_left_eq_zero_iff).mp hq

/-- If `R` is an integral domain, then `Localization (monicSubmonoid R)` is an integral domain. -/
theorem isDomain_localization_monicSubmonoid (R : Type u) [CommRing R] [IsDomain R] :
    IsDomain (Localization (monicSubmonoid R)) :=
  IsLocalization.isDomain_localization (monicSubmonoid_le_nonZeroDivisors R)

section PIDMonicLocalization

private theorem coeff_finset_sum {R : Type u} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simp

private theorem ideal_map_comap_localization {A : Type u} [CommRing A]
    (S : Submonoid A) (J : Ideal (Localization S)) :
    Ideal.map (algebraMap A (Localization S))
      (Ideal.comap (algebraMap A (Localization S)) J) = J := by
  apply le_antisymm
  · exact Ideal.map_comap_le
  · intro x hx
    obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj S x
    have ha : algebraMap A (Localization S) a ∈ J := by
      rw [← hxs]
      exact J.mul_mem_right _ hx
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization S) s
    have hEq : x = (u⁻¹ : (Localization S)ˣ) * algebraMap A (Localization S) a := by
      calc x = (u⁻¹ : (Localization S)ˣ) * (u * x) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (u⁻¹ : (Localization S)ˣ) * (x * algebraMap A (Localization S) s.1) := by
              rw [hu]; ring
        _ = (u⁻¹ : (Localization S)ˣ) * algebraMap A (Localization S) a := by rw [hxs]
    rw [hEq]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ha)

private theorem dvd_C_iff_coeffs_mem {R : Type u} [CommRing R] {p : R} {f : Polynomial R} :
    C p ∣ f ↔ ∀ n : ℕ, f.coeff n ∈ Ideal.span ({p} : Set R) := by
  constructor
  · rintro ⟨q, rfl⟩ n
    rw [coeff_C_mul]
    exact Ideal.mem_span_singleton.mpr ⟨q.coeff n, rfl⟩
  · intro h
    have hdiv : ∀ n : ℕ, ∃ c : R, f.coeff n = p * c := fun n ↦
      Ideal.mem_span_singleton.mp (h n)
    choose c hc using hdiv
    refine ⟨∑ n ∈ f.support, monomial n (c n), ?_⟩
    ext n
    rw [coeff_C_mul, coeff_finset_sum]
    by_cases hn : n ∈ f.support
    · rw [Finset.sum_eq_single n]
      · simp [hc n]
      · intro b _ hbn; simp [coeff_monomial, hbn]
      · intro h'; exact absurd hn h'
    · have hf0 : f.coeff n = 0 := by simpa [mem_support_iff] using hn
      rw [Finset.sum_eq_zero]
      · rw [mul_zero, hf0]
      · intro b hb
        have hbn : b ≠ n := fun hEq ↦ hn (hEq ▸ hb)
        simp [coeff_monomial, hbn]

private theorem map_quotient_eq_zero_iff {R : Type u} [CommRing R] (p : R) (f : Polynomial R) :
    Polynomial.map (Ideal.Quotient.mk (Ideal.span ({p} : Set R))) f = 0 ↔ C p ∣ f := by
  rw [dvd_C_iff_coeffs_mem]
  constructor
  · intro h n
    have hn : (Polynomial.map (Ideal.Quotient.mk (Ideal.span ({p} : Set R))) f).coeff n = 0 := by
      rw [h, coeff_zero]
    rw [coeff_map] at hn
    exact Ideal.Quotient.eq_zero_iff_mem.mp hn
  · intro h
    ext n
    rw [coeff_map, coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h n)

private theorem exists_monic_lift {R : Type u} [CommRing R] {I : Ideal R}
    {q : Polynomial (R ⧸ I)} (hq : q.Monic) :
    ∃ h₀ : Polynomial R, h₀.Monic ∧ Polynomial.map (Ideal.Quotient.mk I) h₀ = q := by
  have hlift : ∀ n : ℕ, ∃ a : R, Ideal.Quotient.mk I a = q.coeff n := fun n ↦
    Ideal.Quotient.mk_surjective (q.coeff n)
  choose a ha using hlift
  let d := q.natDegree
  let h₀ : Polynomial R := X ^ d + ∑ i ∈ Finset.range d, monomial i (a i)
  have hcoeff_lt : ∀ n < d, h₀.coeff n = a n := fun n hlt ↦ by
    have hne : n ≠ d := Nat.ne_of_lt hlt
    simp only [h₀, coeff_add, coeff_X_pow, coeff_finset_sum, hne, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [coeff_monomial, hbn]
    · intro hn'; exact absurd (Finset.mem_range.mpr hlt) hn'
  have hcoeff_ge : ∀ n, d ≤ n → h₀.coeff n = if n = d then 1 else 0 := fun n hge ↦ by
    simp only [h₀, coeff_add, coeff_X_pow, coeff_finset_sum]
    have hsum0 : ∑ i ∈ Finset.range d, ((monomial i) (a i)).coeff n = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbn : b ≠ n := Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hb) hge)
      simp [coeff_monomial, hbn]
    rw [hsum0, add_zero]
  have hdeg_le : h₀.natDegree ≤ d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun n hgt ↦ ?_
    rw [hcoeff_ge n (Nat.le_of_lt hgt)]
    simp [Nat.ne_of_gt hgt]
  have hcoeff_d : h₀.coeff d = 1 := by simpa using hcoeff_ge d le_rfl
  have hmonic : h₀.Monic := by
    by_cases htriv : (1 : R) = 0
    · have _ : Subsingleton R := subsingleton_of_zero_eq_one htriv.symm
      rw [Polynomial.Monic, Subsingleton.elim h₀.leadingCoeff 1]
    · have hge : d ≤ h₀.natDegree := le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact htriv)
      have hdeg : h₀.natDegree = d := le_antisymm hdeg_le hge
      rw [Polynomial.Monic, leadingCoeff, hdeg, hcoeff_d]
  refine ⟨h₀, hmonic, ?_⟩
  ext n
  rw [coeff_map]
  by_cases hlt : n < d
  · rw [hcoeff_lt n hlt, ha n]
  · rw [hcoeff_ge n (Nat.le_of_not_lt hlt)]
    by_cases heq : n = d
    · subst heq
      simp only [ite_true, map_one]
      exact hq.coeff_natDegree.symm
    · simp only [heq, ↓reduceIte, map_zero]
      have hgt : q.natDegree < n := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
      exact (coeff_eq_zero_of_natDegree_lt hgt).symm

private theorem exists_primitive_factor {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (g₀ : Polynomial R) (hg₀ : g₀ ≠ 0) :
    ∃ (d : R) (g : Polynomial R),
      d ≠ 0 ∧ g₀ = C d * g ∧ Ideal.span (Set.range g.coeff) = ⊤ := by
  let J : Ideal R := Ideal.span (Set.range g₀.coeff)
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal J
  have hd0 : d ≠ 0 := by
    intro h0
    apply hg₀
    ext n
    have hmem : g₀.coeff n ∈ J := Ideal.subset_span ⟨n, rfl⟩
    rw [hd, h0, Ideal.submodule_span_eq, Ideal.span_singleton_zero] at hmem
    simpa using hmem
  have hdiv : C d ∣ g₀ := by
    rw [dvd_C_iff_coeffs_mem]
    intro n
    have hmem : g₀.coeff n ∈ J := Ideal.subset_span ⟨n, rfl⟩
    rw [hd, Ideal.submodule_span_eq] at hmem
    exact hmem
  obtain ⟨g, hg⟩ := hdiv
  refine ⟨d, g, hd0, hg, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hdJ : d ∈ J := by
    rw [hd, Ideal.submodule_span_eq]
    exact Ideal.subset_span (Set.mem_singleton d)
  have h1 : (1 : R) ∈ Ideal.span (Set.range g.coeff) := by
    have hspan : J = Ideal.span ({d} : Set R) * Ideal.span (Set.range g.coeff) := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨n, rfl⟩
        rw [hg, coeff_C_mul]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton d))
          (Ideal.subset_span ⟨n, rfl⟩)
      · rw [Ideal.mul_le]
        intro r hr s hs
        rcases Ideal.mem_span_singleton.mp hr with ⟨a, rfl⟩
        refine Submodule.span_induction
          (p := fun s _ ↦ d * a * s ∈ J) ?_ ?_ ?_ ?_ hs
        · rintro _ ⟨n, rfl⟩
          have hmem : g₀.coeff n ∈ J := Ideal.subset_span ⟨n, rfl⟩
          rw [hg, coeff_C_mul] at hmem
          have heq : d * a * g.coeff n = a * (d * g.coeff n) := by ring
          rw [heq]
          exact J.mul_mem_left a hmem
        · simp
        · intro y z _ _ hy hz
          rw [mul_add]
          exact J.add_mem hy hz
        · intro r' y _ hy
          rw [smul_eq_mul]
          have heq : d * a * (r' * y) = r' * (d * a * y) := by ring
          rw [heq]
          exact J.mul_mem_left r' hy
    rw [hspan] at hdJ
    have hsmul : Ideal.span ({d} : Set R) * Ideal.span (Set.range g.coeff) =
        Submodule.map (LinearMap.mulLeft R d) (Ideal.span (Set.range g.coeff)) := by
      apply le_antisymm
      · rw [Ideal.mul_le]
        intro r hr s hs
        rcases Ideal.mem_span_singleton.mp hr with ⟨a, rfl⟩
        exact ⟨a * s, Ideal.mul_mem_left _ a hs, by simp [LinearMap.mulLeft_apply]; ring⟩
      · rintro _ ⟨s, hs, rfl⟩
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton d)) hs
    rw [hsmul] at hdJ
    rcases hdJ with ⟨s, hs, hds⟩
    simp only [LinearMap.mulLeft_apply] at hds
    have hs1 : s = 1 := mul_left_cancel₀ hd0 (by rw [hds, mul_one])
    rwa [← hs1]
  simpa using Ideal.mul_mem_left _ x h1

private theorem primitive_dvd_of_C_mul_eq {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {g : Polynomial R} (hg : Ideal.span (Set.range g.coeff) = ⊤) :
    ∀ b : R, b ≠ 0 → ∀ (f q : Polynomial R), C b * f = g * q → C b ∣ q := by
  have _ : UniqueFactorizationMonoid R := PrincipalIdealRing.to_uniqueFactorizationMonoid
  intro b
  induction b using WfDvdMonoid.induction_on_irreducible with
  | zero => intro h0; exact absurd rfl h0
  | unit u hu =>
    intro _ f q _
    exact (hu.map C).dvd
  | mul b' p hb' hp ih =>
    intro hpb0 f q hEq
    have hmax : (Ideal.span ({p} : Set R)).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp
    let k := R ⧸ Ideal.span ({p} : Set R)
    have _ : Field k := Ideal.Quotient.field (Ideal.span ({p} : Set R))
    let π : R →+* k := Ideal.Quotient.mk (Ideal.span ({p} : Set R))
    have hg_ne : Polynomial.map π g ≠ 0 := by
      intro hg0
      have hdiv : C p ∣ g := (map_quotient_eq_zero_iff p g).mp hg0
      have hle : Ideal.span (Set.range g.coeff) ≤ Ideal.span ({p} : Set R) := by
        rw [Ideal.span_le]
        rintro _ ⟨n, rfl⟩
        exact (dvd_C_iff_coeffs_mem.mp hdiv) n
      rw [hg, top_le_iff] at hle
      exact hmax.ne_top hle
    have hprod0 : Polynomial.map π g * Polynomial.map π q = 0 := by
      rw [← Polynomial.map_mul, ← hEq, Polynomial.map_mul, map_C, map_mul]
      have hp0 : π p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton p))
      rw [hp0, zero_mul, map_zero, zero_mul]
    have hq0 : Polynomial.map π q = 0 := (mul_eq_zero.mp hprod0).resolve_left hg_ne
    obtain ⟨q', hq'⟩ := (map_quotient_eq_zero_iff p q).mp hq0
    have hp0 : p ≠ 0 := hp.ne_zero
    have hEq' : C b' * f = g * q' := by
      have hC : C p * (C b' * f) = C p * (g * q') := by
        calc C p * (C b' * f) = C (p * b') * f := by rw [map_mul, mul_assoc]
          _ = g * (C p * q') := by rw [hEq, hq']
          _ = C p * (g * q') := by ring
      exact mul_left_cancel₀ (by simpa using hp0) hC
    obtain ⟨q'', hq''⟩ := ih hb' f q' hEq'
    refine ⟨q'', ?_⟩
    rw [hq', hq'', map_mul, mul_assoc]

private theorem clear_denom_fraction_poly {R : Type u} [CommRing R] [IsDomain R]
    (p : Polynomial (FractionRing R)) :
    ∃ (d : R) (q : Polynomial R),
      d ≠ 0 ∧ Polynomial.map (algebraMap R (FractionRing R)) q =
        C (algebraMap R (FractionRing R) d) * p := by
  let ι := algebraMap R (FractionRing R)
  have hcoeff : ∀ n ∈ p.support, ∃ r : R, ∃ s : nonZeroDivisors R,
      p.coeff n * ι s.1 = ι r := fun n _ ↦ by
    obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R) (p.coeff n)
    exact ⟨r, s, hs⟩
  classical
  let sfun : ℕ → nonZeroDivisors R := fun n ↦
    if hn : n ∈ p.support then (hcoeff n hn).choose_spec.choose else 1
  let d : R := ∏ n ∈ p.support, (sfun n).1
  have hd0 : d ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun n hn ↦ ?_
    exact nonZeroDivisors.ne_zero (sfun n).2
  have hmul_in : ∀ n : ℕ, ∃ c : R, ι c = ι d * p.coeff n := by
    intro n
    by_cases hn : n ∈ p.support
    · have hsfun : sfun n = (hcoeff n hn).choose_spec.choose := by
        simp only [sfun, hn, ↓reduceDIte]
      have hspec : p.coeff n * ι (sfun n).1 = ι (hcoeff n hn).choose := by
        rw [hsfun]
        exact (hcoeff n hn).choose_spec.choose_spec
      have hdiv : (sfun n).1 ∣ d := Finset.dvd_prod_of_mem _ hn
      obtain ⟨e, he⟩ := hdiv
      refine ⟨e * (hcoeff n hn).choose, ?_⟩
      calc ι (e * (hcoeff n hn).choose)
          = ι e * (p.coeff n * ι (sfun n).1) := by rw [map_mul, ← hspec]
        _ = (ι (sfun n).1 * ι e) * p.coeff n := by ring
        _ = ι d * p.coeff n := by rw [← map_mul, ← he]
    · refine ⟨0, ?_⟩
      have h0 : p.coeff n = 0 := by simpa [mem_support_iff] using hn
      simp [h0]
  choose c hc using hmul_in
  refine ⟨d, ∑ n ∈ p.support, monomial n (c n), hd0, ?_⟩
  ext n
  rw [coeff_map, coeff_C_mul, coeff_finset_sum]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · rw [coeff_monomial_same]
      exact hc n
    · intro b _ hbn; simp [coeff_monomial, hbn]
    · intro h'; exact absurd hn h'
  · have h0 : p.coeff n = 0 := by simpa [mem_support_iff] using hn
    rw [Finset.sum_eq_zero]
    · simp [h0]
    · intro b hb
      have hbn : b ≠ n := fun hEq ↦ hn (hEq ▸ hb)
      simp [coeff_monomial, hbn]

private theorem exists_C_mul_mem_of_mem_map_fraction {R : Type u} [CommRing R] [IsDomain R]
    (I : Ideal (Polynomial R)) {g : Polynomial R}
    (hg : Polynomial.map (algebraMap R (FractionRing R)) g ∈
      Ideal.map (Polynomial.mapRingHom (algebraMap R (FractionRing R))) I) :
    ∃ c : R, c ≠ 0 ∧ C c * g ∈ I := by
  let ι := algebraMap R (FractionRing R)
  let φ : Polynomial R →+* Polynomial (FractionRing R) := Polynomial.mapRingHom ι
  have hmem : ∀ x ∈ Ideal.map φ I, ∃ c : R, c ≠ 0 ∧ ∃ f ∈ I, φ f = C (ι c) * x := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ ↦ ∃ c : R, c ≠ 0 ∧ ∃ f ∈ I, φ f = C (ι c) * x)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨f, hf, rfl⟩
      exact ⟨1, one_ne_zero, f, hf, by simp⟩
    · exact ⟨1, one_ne_zero, 0, I.zero_mem, by simp⟩
    · rintro y z _ _ ⟨c₁, hc₁, f₁, hf₁, h₁⟩ ⟨c₂, hc₂, f₂, hf₂, h₂⟩
      refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, C c₂ * f₁ + C c₁ * f₂,
        I.add_mem (I.mul_mem_left _ hf₁) (I.mul_mem_left _ hf₂), ?_⟩
      rw [map_add, map_mul, map_mul, h₁, h₂]
      simp only [φ, coe_mapRingHom, map_C, map_mul]
      ring
    · rintro p y _ ⟨c, hc, f, hf, hEq⟩
      obtain ⟨d, q, hd0, hq⟩ := clear_denom_fraction_poly p
      refine ⟨d * c, mul_ne_zero hd0 hc, q * f, I.mul_mem_left q hf, ?_⟩
      rw [map_mul, hEq, smul_eq_mul]
      have hq' : φ q = C (ι d) * p := hq
      rw [hq', map_mul, map_mul]
      ring
  obtain ⟨c, hc0, f, hfI, hEq⟩ := hmem (φ g) hg
  have hfinj : Function.Injective φ :=
    Polynomial.map_injective ι (IsFractionRing.injective R (FractionRing R))
  have hfg : f = C c * g := hfinj (by simpa [φ, coe_mapRingHom, map_mul, map_C] using hEq)
  exact ⟨c, hc0, hfg ▸ hfI⟩

private theorem ideal_map_principal_of_C_mem {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    ∀ c : R, c ≠ 0 → ∀ (I : Ideal (Polynomial R)), C c ∈ I →
      ∃ a : R, Ideal.map (algebraMap (Polynomial R) (Localization (monicSubmonoid R))) I =
        Ideal.span {algebraMap (Polynomial R) (Localization (monicSubmonoid R)) (C a)} := by
  have _ : UniqueFactorizationMonoid R := PrincipalIdealRing.to_uniqueFactorizationMonoid
  let loc := algebraMap (Polynomial R) (Localization (monicSubmonoid R))
  intro c
  induction c using WfDvdMonoid.induction_on_irreducible with
  | zero => intro h0; exact absurd rfl h0
  | unit u hu =>
    intro _ I hIu
    refine ⟨1, ?_⟩
    have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I hIu (hu.map C)
    rw [htop, Ideal.map_top, map_one, map_one, Ideal.span_singleton_one]
  | mul c' p hc' hp ih =>
    intro hpc0 I hIpc
    have hmax : (Ideal.span ({p} : Set R)).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp
    let k := R ⧸ Ideal.span ({p} : Set R)
    let _ : Field k := Ideal.Quotient.field (Ideal.span ({p} : Set R))
    let π : R →+* k := Ideal.Quotient.mk (Ideal.span ({p} : Set R))
    let πX : Polynomial R →+* Polynomial k := Polynomial.mapRingHom π
    by_cases hbar : Ideal.map πX I = ⊥
    · let I₂ : Ideal (Polynomial R) :=
        { carrier := {h : Polynomial R | C p * h ∈ I}
          add_mem' ha hb := by
            change C p * (_ + _) ∈ I
            rw [mul_add]; exact I.add_mem ha hb
          zero_mem' := by change C p * 0 ∈ I; simp
          smul_mem' r h hh := by
            change C p * (r * h) ∈ I
            have heq : C p * (r * h) = r * (C p * h) := by ring
            rw [heq]; exact I.mul_mem_left r hh }
      have hI₂c' : C c' ∈ I₂ := by
        change C p * C c' ∈ I
        rwa [← map_mul]
      obtain ⟨a', ha'⟩ := ih hc' I₂ hI₂c'
      refine ⟨p * a', ?_⟩
      have hIeq : I = Ideal.span {C p} * I₂ := by
        apply le_antisymm
        · intro f hf
          have hf0 : πX f = 0 := by
            have hmem : πX f ∈ Ideal.map πX I := Ideal.mem_map_of_mem πX hf
            rw [hbar] at hmem
            exact hmem
          obtain ⟨h, hh⟩ := (map_quotient_eq_zero_iff p f).mp hf0
          rw [hh]
          exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton (C p)))
            (show C p * h ∈ I from hh ▸ hf)
        · rw [Ideal.mul_le]
          intro r hr h hh
          rcases Ideal.mem_span_singleton.mp hr with ⟨q, rfl⟩
          have heq : C p * q * h = q * (C p * h) := by ring
          rw [heq]; exact I.mul_mem_left q hh
      rw [hIeq, Ideal.map_mul, Ideal.map_span, Set.image_singleton, ha',
        Ideal.span_singleton_mul_span_singleton, ← map_mul, ← map_mul]
    · have hne : ∃ q ∈ Ideal.map πX I, q ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hbar
        exact eq_bot_iff.mpr hall
      obtain ⟨q, hqI, hq0⟩ := hne
      let qm : Polynomial k := C q.leadingCoeff⁻¹ * q
      have hqm_monic : qm.Monic := by
        rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C,
          inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hq0)]
      have hqm_mem : qm ∈ Ideal.map πX I := Ideal.mul_mem_left _ _ hqI
      obtain ⟨h₀, hh₀_monic, hh₀_map⟩ := exists_monic_lift hqm_monic
      have hπX_surj : Function.Surjective πX :=
        Polynomial.map_surjective π Ideal.Quotient.mk_surjective
      have hlift_mem : ∃ h ∈ I, πX h = qm := by
        refine Submodule.span_induction (p := fun y _ ↦ ∃ h ∈ I, πX h = y) ?_ ?_ ?_ ?_ hqm_mem
        · rintro _ ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩
        · exact ⟨0, I.zero_mem, map_zero πX⟩
        · rintro _ _ _ _ ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, rfl⟩
          exact ⟨h₁ + h₂, I.add_mem hh₁ hh₂, map_add πX h₁ h₂⟩
        · rintro r _ _ ⟨h, hh, rfl⟩
          obtain ⟨r', rfl⟩ := hπX_surj r
          exact ⟨r' * h, I.mul_mem_left r' hh, map_mul πX r' h⟩
      obtain ⟨h, hhI, hh_map⟩ := hlift_mem
      have hdiff0 : πX (h - h₀) = 0 := by
        rw [map_sub, hh_map]
        have hh₀_map' : πX h₀ = qm := hh₀_map
        rw [hh₀_map', sub_self]
      obtain ⟨r, hr⟩ := (map_quotient_eq_zero_iff p (h - h₀)).mp hdiff0
      have hmul_mem : C c' * h₀ ∈ I := by
        have hEq : C c' * h₀ = C c' * h - C (p * c') * r := by
          have hh0 : h₀ = h - C p * r := by
            have := congrArg (fun x ↦ h - x) hr
            simpa using this
          rw [hh0, map_mul]
          ring
        rw [hEq]
        exact I.sub_mem (I.mul_mem_left _ hhI) (I.mul_mem_right r hIpc)
      let I₂ : Ideal (Polynomial R) := Ideal.comap loc (Ideal.map loc I)
      have hI₂c' : C c' ∈ I₂ := by
        change loc (C c') ∈ Ideal.map loc I
        have hmem : loc (C c' * h₀) ∈ Ideal.map loc I := Ideal.mem_map_of_mem loc hmul_mem
        rw [map_mul] at hmem
        obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization (monicSubmonoid R))
          (⟨h₀, hh₀_monic⟩ : monicSubmonoid R)
        have hEq : loc (C c') =
            (u⁻¹ : (Localization (monicSubmonoid R))ˣ) * (loc (C c') * loc h₀) := by
          have hu' : (u : Localization (monicSubmonoid R)) = loc h₀ := hu
          calc loc (C c') = (u⁻¹ : (Localization (monicSubmonoid R))ˣ) * (u * loc (C c')) := by
                rw [← mul_assoc, Units.inv_mul, one_mul]
            _ = (u⁻¹ : (Localization (monicSubmonoid R))ˣ) * (loc (C c') * loc h₀) := by
                rw [hu']; ring
        rw [hEq]
        exact Ideal.mul_mem_left _ _ hmem
      obtain ⟨a, ha⟩ := ih hc' I₂ hI₂c'
      refine ⟨a, ?_⟩
      rw [← ha]
      exact (ideal_map_comap_localization (monicSubmonoid R) (Ideal.map loc I)).symm

end PIDMonicLocalization

/-- **PID Monic Localization Theorem**: if `R` is a principal ideal domain and
`S = monicSubmonoid R` is the submonoid of monic polynomials in `Polynomial R`, then
`Localization S` is a principal ideal ring. -/
theorem isPrincipalIdealRing_localization_monicSubmonoid (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    IsPrincipalIdealRing (Localization (monicSubmonoid R)) := by
  let S := monicSubmonoid R
  let loc := algebraMap (Polynomial R) (Localization S)
  refine ⟨fun J ↦ ?_⟩
  let I : Ideal (Polynomial R) := Ideal.comap loc J
  have hJ : Ideal.map loc I = J := ideal_map_comap_localization S J
  by_cases hI : I = ⊥
  · rw [← hJ, hI, Ideal.map_bot]
    exact ⟨0, by simp⟩
  · let K := FractionRing R
    let ι : R →+* K := algebraMap R K
    let φ : Polynomial R →+* Polynomial K := Polynomial.mapRingHom ι
    let IK : Ideal (Polynomial K) := Ideal.map φ I
    obtain ⟨gK, hgK⟩ := IsPrincipalIdealRing.principal IK
    have hgK0 : gK ≠ 0 := by
      intro h0
      apply hI
      rw [eq_bot_iff]
      intro f hf
      have hmem : φ f ∈ IK := Ideal.mem_map_of_mem φ hf
      rw [hgK, h0, Ideal.submodule_span_eq, Ideal.span_singleton_zero] at hmem
      have hff : φ f = 0 := hmem
      have hinj : Function.Injective φ :=
        Polynomial.map_injective ι (IsFractionRing.injective R K)
      exact hinj (hff.trans (map_zero φ).symm)
    obtain ⟨d₀, g₀, hd₀, hg₀_eq⟩ := clear_denom_fraction_poly gK
    have hg₀_ne : g₀ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hg₀_eq
      have hd₀K : ι d₀ ≠ 0 := fun h ↦
        hd₀ (IsFractionRing.injective R K (h.trans (map_zero ι).symm))
      have hC0 : C (ι d₀) ≠ 0 := by simpa [C_eq_zero] using hd₀K
      exact (mul_eq_zero.mp hg₀_eq.symm).elim hC0 hgK0
    obtain ⟨d₁, g, hd₁, hg_eq, hg_prim⟩ := exists_primitive_factor g₀ hg₀_ne
    have hIK_eq : IK = Ideal.span {φ g} := by
      rw [hgK, Ideal.submodule_span_eq]
      have hrel : φ g₀ = C (ι d₀) * gK := hg₀_eq
      have hrel2 : φ g₀ = C (ι d₁) * φ g := by
        simp [φ, coe_mapRingHom, hg_eq, Polynomial.map_mul, map_C]
      have hu0 : IsUnit (C (ι d₀)) := by
        have hd₀K : ι d₀ ≠ 0 := fun h ↦
          hd₀ (IsFractionRing.injective R K (h.trans (map_zero ι).symm))
        exact (IsUnit.mk0 (ι d₀) hd₀K).map C
      have hu1 : IsUnit (C (ι d₁)) := by
        have hd₁K : ι d₁ ≠ 0 := fun h ↦
          hd₁ (IsFractionRing.injective R K (h.trans (map_zero ι).symm))
        exact (IsUnit.mk0 (ι d₁) hd₁K).map C
      apply le_antisymm
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        obtain ⟨u0, hu0'⟩ := hu0
        refine ⟨(u0⁻¹ : (Polynomial K)ˣ) * C (ι d₁), ?_⟩
        calc gK = (u0⁻¹ : (Polynomial K)ˣ) * (u0 * gK) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (u0⁻¹ : (Polynomial K)ˣ) * (C (ι d₁) * φ g) := by rw [hu0', ← hrel, hrel2]
          _ = φ g * ((u0⁻¹ : (Polynomial K)ˣ) * C (ι d₁)) := by ring
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        obtain ⟨u1, hu1'⟩ := hu1
        refine ⟨(u1⁻¹ : (Polynomial K)ˣ) * C (ι d₀), ?_⟩
        calc φ g = (u1⁻¹ : (Polynomial K)ˣ) * (u1 * φ g) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (u1⁻¹ : (Polynomial K)ˣ) * (C (ι d₀) * gK) := by rw [hu1', ← hrel2, hrel]
          _ = gK * ((u1⁻¹ : (Polynomial K)ˣ) * C (ι d₀)) := by ring
    have hg_mem_IK : φ g ∈ IK := by
      rw [hIK_eq]; exact Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc0, hcgI⟩ := exists_C_mul_mem_of_mem_map_fraction I hg_mem_IK
    let I₁ : Ideal (Polynomial R) :=
      { carrier := {q : Polynomial R | g * q ∈ I}
        add_mem' ha hb := by
          change g * (_ + _) ∈ I
          rw [mul_add]; exact I.add_mem ha hb
        zero_mem' := by change g * 0 ∈ I; simp
        smul_mem' r q hq := by
          change g * (r * q) ∈ I
          have heq : g * (r * q) = r * (g * q) := by ring
          rw [heq]; exact I.mul_mem_left r hq }
    have hI₁c : C c ∈ I₁ := by
      change g * C c ∈ I
      rwa [mul_comm]
    have hI_eq : I = Ideal.span {g} * I₁ := by
      apply le_antisymm
      · intro f hf
        have hfK : φ f ∈ Ideal.span {φ g} := hIK_eq ▸ Ideal.mem_map_of_mem φ hf
        obtain ⟨qK, hqK⟩ := Ideal.mem_span_singleton.mp hfK
        obtain ⟨b, q, hb0, hq⟩ := clear_denom_fraction_poly qK
        have hEqR : C b * f = g * q := by
          have hinj : Function.Injective φ :=
            Polynomial.map_injective ι (IsFractionRing.injective R K)
          apply hinj
          have hq' : φ q = C (ι b) * qK := hq
          rw [map_mul, map_mul, hqK, hq']
          simp only [φ, coe_mapRingHom, map_C]
          ring
        obtain ⟨q', hq'⟩ := primitive_dvd_of_C_mul_eq hg_prim b hb0 f q hEqR
        have hfg : f = g * q' := by
          have hC : C b * f = C b * (g * q') := by rw [hEqR, hq']; ring
          exact mul_left_cancel₀ (by simpa using hb0) hC
        rw [hfg]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton g))
          (show g * q' ∈ I from hfg ▸ hf)
      · rw [Ideal.mul_le]
        intro r hr q hq
        rcases Ideal.mem_span_singleton.mp hr with ⟨s, rfl⟩
        have heq : g * s * q = s * (g * q) := by ring
        rw [heq]; exact I.mul_mem_left s hq
    obtain ⟨a, ha⟩ := ideal_map_principal_of_C_mem c hc0 I₁ hI₁c
    refine ⟨loc (g * C a), ?_⟩
    rw [← hJ, hI_eq, Ideal.map_mul, Ideal.map_span, Set.image_singleton, ha,
      Ideal.span_singleton_mul_span_singleton, ← map_mul, Ideal.submodule_span_eq]

/-- Over any commutative semiring `R`, the indeterminate `X` belongs to `monicSubmonoid R`. -/
theorem X_mem_monicSubmonoid (R : Type u) [CommSemiring R] :
    (X : Polynomial R) ∈ monicSubmonoid R :=
  monic_X

/-- Over any nontrivial commutative semiring `R`, `0` does not belong to `monicSubmonoid R`. -/
theorem zero_notMem_monicSubmonoid (R : Type u) [CommSemiring R] [Nontrivial R] :
    (0 : Polynomial R) ∉ monicSubmonoid R := by
  rw [mem_monicSubmonoid]
  exact not_monic_zero

/-- Over `ℤ`, the non-monic linear polynomial `C 2 * X` does not belong to
`monicSubmonoid ℤ`. -/
theorem C_two_mul_X_notMem_monicSubmonoid_int :
    C (2 : ℤ) * X ∉ monicSubmonoid ℤ := by
  rw [mem_monicSubmonoid, Polynomial.Monic, leadingCoeff_mul_X, leadingCoeff_C]
  decide

/-- Over any nontrivial commutative ring `R`, `Localization (monicSubmonoid R)` is nontrivial. -/
theorem nontrivial_localization_monicSubmonoid (R : Type u) [CommRing R] [Nontrivial R] :
    Nontrivial (Localization (monicSubmonoid R)) :=
  (IsLocalization.injective (Localization (monicSubmonoid R))
    (monicSubmonoid_le_nonZeroDivisors R)).nontrivial

/-- Over `ℤ`, `Localization (monicSubmonoid ℤ)` is a nontrivial principal ideal domain, witnessing
non-vacuity of `isPrincipalIdealRing_localization_monicSubmonoid`. -/
theorem isPrincipalIdealRing_localization_monicSubmonoid_int :
    Nontrivial (Localization (monicSubmonoid ℤ)) ∧
      IsDomain (Localization (monicSubmonoid ℤ)) ∧
      IsPrincipalIdealRing (Localization (monicSubmonoid ℤ)) :=
  ⟨nontrivial_localization_monicSubmonoid ℤ,
    isDomain_localization_monicSubmonoid ℤ,
    isPrincipalIdealRing_localization_monicSubmonoid ℤ⟩

end Polynomial

end
