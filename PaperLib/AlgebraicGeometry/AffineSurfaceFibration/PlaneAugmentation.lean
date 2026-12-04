module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Global Augmentation for Locally Affine Plane Algebras over a PID

This module proves that every flat finite-type algebra `B` over a principal ideal domain `R` whose
localizations at all prime ideals of `R` are isomorphic to two-variable polynomial algebras admits
a global `R`-algebra augmentation `B →ₐ[R] R`.

The proof embeds `B` into `MvPolynomial (Fin 2) (FractionRing R)` via the generic fiber, clears the
denominators of a finite generating set by a single nonzero element `f ∈ R`, extracts local
augmentations at the finitely many prime factors of `f` to obtain `p`-adic centers `u_p ∈ K²`,
approximates them simultaneously via the Chinese Remainder Theorem, and checks integrality at all
primes of `R`.

## Main declarations

- `Polynomial.PlaneFibration.exists_augmentation_of_locally_plane_pid`: existence of a global
  augmentation `B →ₐ[R] R` for a locally `𝔸²` algebra of finite type over a PID `R`.
-/

open scoped TensorProduct

namespace Polynomial.PlaneFibration

universe u

section LocalRingHelpers

variable {R : Type u} [CommRing R] [IsDomain R]

/-- The local subring `R_{(p)} ⊆ FractionRing R` at a prime element `p : R`. -/
private def locAt {p : R} (hp : Prime p) : Subalgebra R (FractionRing R) where
  carrier := { x | ∃ a d : R, ¬ p ∣ d ∧
    x * algebraMap R (FractionRing R) d = algebraMap R (FractionRing R) a }
  mul_mem' := by
    rintro x y ⟨a₁, d₁, hd₁, hx⟩ ⟨a₂, d₂, hd₂, hy⟩
    refine ⟨a₁ * a₂, d₁ * d₂, fun h ↦ (hp.dvd_mul.mp h).elim hd₁ hd₂, ?_⟩
    rw [map_mul, map_mul]
    calc x * y * (algebraMap R (FractionRing R) d₁ * algebraMap R (FractionRing R) d₂)
        = (x * algebraMap R (FractionRing R) d₁) * (y * algebraMap R (FractionRing R) d₂) := by
          ring
      _ = algebraMap R (FractionRing R) a₁ * algebraMap R (FractionRing R) a₂ := by rw [hx, hy]
  add_mem' := by
    rintro x y ⟨a₁, d₁, hd₁, hx⟩ ⟨a₂, d₂, hd₂, hy⟩
    refine ⟨a₁ * d₂ + a₂ * d₁, d₁ * d₂, fun h ↦ (hp.dvd_mul.mp h).elim hd₁ hd₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul]
    calc (x + y) * (algebraMap R (FractionRing R) d₁ * algebraMap R (FractionRing R) d₂)
        = (x * algebraMap R (FractionRing R) d₁) * algebraMap R (FractionRing R) d₂ +
          (y * algebraMap R (FractionRing R) d₂) * algebraMap R (FractionRing R) d₁ := by ring
      _ = algebraMap R (FractionRing R) a₁ * algebraMap R (FractionRing R) d₂ +
          algebraMap R (FractionRing R) a₂ * algebraMap R (FractionRing R) d₁ := by rw [hx, hy]
  algebraMap_mem' r := ⟨r, 1, fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h), by simp⟩

omit [IsDomain R] in
private lemma locAt_eq_of_associated {p q : R} (hp : Prime p) (hq : Prime q)
    (h : Associated p q) : locAt hp = locAt hq := by
  ext x
  change (∃ a d : R, ¬ p ∣ d ∧ x * algebraMap R (FractionRing R) d = _) ↔
    (∃ a d : R, ¬ q ∣ d ∧ x * algebraMap R (FractionRing R) d = _)
  simp_rw [h.dvd_iff_dvd_left]

private lemma div_mem_locAt {p : R} (hp : Prime p) {a d : R} (hd : ¬ p ∣ d) :
    algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) d ∈ locAt hp := by
  have hd0 : d ≠ 0 := fun h0 ↦ hd (h0 ▸ dvd_zero p)
  have hdK : algebraMap R (FractionRing R) d ≠ 0 :=
    fun h ↦ hd0 (IsFractionRing.injective R (FractionRing R) (h.trans (map_zero _).symm))
  exact ⟨a, d, hd, div_mul_cancel₀ _ hdK⟩

private lemma locAt_div_mem {p : R} (hp : Prime p) {x : FractionRing R} (hx : x ∈ locAt hp)
    {d : R} (hd : ¬ p ∣ d) :
    x / algebraMap R (FractionRing R) d ∈ locAt hp := by
  have hd0 : d ≠ 0 := fun h0 ↦ hd (h0 ▸ dvd_zero p)
  have hdK : algebraMap R (FractionRing R) d ≠ 0 :=
    fun h ↦ hd0 (IsFractionRing.injective R (FractionRing R) (h.trans (map_zero _).symm))
  obtain ⟨a, b, hb, hxb⟩ := hx
  refine ⟨a, b * d, fun h ↦ (hp.dvd_mul.mp h).elim hb hd, ?_⟩
  rw [map_mul]
  calc x / algebraMap R (FractionRing R) d *
        (algebraMap R (FractionRing R) b * algebraMap R (FractionRing R) d)
      = (x / algebraMap R (FractionRing R) d * algebraMap R (FractionRing R) d) *
          algebraMap R (FractionRing R) b := by ring
    _ = x * algebraMap R (FractionRing R) b := by rw [div_mul_cancel₀ _ hdK]
    _ = algebraMap R (FractionRing R) a := hxb

omit [IsDomain R] in
private lemma prime_dvd_multiset_prod {p : R} (hp : Prime p) (M : Multiset R)
    (hd : p ∣ M.prod) : ∃ r ∈ M, p ∣ r := by
  induction M using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero] at hd
    exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | cons a s ih =>
    rw [Multiset.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hpa | hps
    · exact ⟨a, Multiset.mem_cons_self a s, hpa⟩
    · obtain ⟨r, hrs, hpr⟩ := ih hps
      exact ⟨r, Multiset.mem_cons_of_mem hrs, hpr⟩

omit [IsDomain R] in
private lemma prime_dvd_finset_prod {ι : Type*} {p : R} (hp : Prime p)
    (s : Finset ι) (f : ι → R) (hd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hd
    exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | insert a t ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hp.dvd_mul.mp hd with hpa | hpt
    · exact ⟨a, Finset.mem_insert_self a t, hpa⟩
    · obtain ⟨i, hit, hpi⟩ := ih hpt
      exact ⟨i, Finset.mem_insert_of_mem hit, hpi⟩

variable [IsPrincipalIdealRing R]

private lemma isCoprime_of_not_dvd {p d : R} (hp : Prime p) (hd : ¬ p ∣ d) : IsCoprime p d := by
  let I : Ideal R := Ideal.span {p, d}
  let g : R := Submodule.IsPrincipal.generator I
  have hg_span : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hgp : g ∣ p := Ideal.mem_span_singleton.mp (hg_span ▸ Ideal.subset_span (by simp))
  have hgd : g ∣ d := Ideal.mem_span_singleton.mp (hg_span ▸ Ideal.subset_span (by simp))
  rcases hp.irreducible.dvd_iff.mp hgp with hgU | hgp_ass
  · have h1 : (1 : R) ∈ I := by
      rw [hg_span, Ideal.mem_span_singleton]
      exact hgU.dvd
    exact Ideal.mem_span_pair.mp h1
  · exact (hd (hgp_ass.dvd.trans hgd)).elim

private lemma exists_factor_pow_mul_not_dvd {p : R} (hp : Prime p) {d : R} (hd0 : d ≠ 0) :
    ∃ (e : ℕ) (d₀ : R), ¬ p ∣ d₀ ∧ d = p ^ e * d₀ := by
  obtain ⟨F, hF_irr, hF_ass⟩ := WfDvdMonoid.exists_factors d hd0
  have hmult : ∀ M : Multiset R, (∀ r ∈ M, Irreducible r) →
      ∃ (e : ℕ) (m₀ : R), ¬ p ∣ m₀ ∧ Associated (p ^ e * m₀) M.prod := by
    intro M
    induction M using Multiset.induction_on with
    | empty =>
      intro _
      exact ⟨0, 1, fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h), by simp⟩
    | cons r s ih =>
      intro hM
      have hr_irr : Irreducible r := hM r (Multiset.mem_cons_self r s)
      obtain ⟨e, m₀, hm₀, hass⟩ := ih (fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx))
      rw [Multiset.prod_cons]
      by_cases hpr : p ∣ r
      · rcases hr_irr.dvd_iff.mp hpr with hpU | hpr_ass
        · exact (hp.not_isUnit hpU).elim
        · refine ⟨e + 1, m₀, hm₀, ?_⟩
          have h1 : Associated (p * (p ^ e * m₀)) (r * s.prod) := hpr_ass.symm.mul_mul hass
          simpa [pow_succ', mul_assoc] using h1
      · refine ⟨e, r * m₀, fun h ↦ (hp.dvd_mul.mp h).elim hpr hm₀, ?_⟩
        have h1 : Associated (r * (p ^ e * m₀)) (r * s.prod) :=
          Associated.rfl.mul_mul hass
        simpa [mul_left_comm] using h1
  obtain ⟨e, m₀, hm₀, hpm⟩ := hmult F hF_irr
  obtain ⟨u, hu⟩ := hpm.trans hF_ass
  refine ⟨e, m₀ * (u : R), fun h ↦ ?_, by rw [← hu]; ring⟩
  exact hm₀ ((hp.dvd_mul.mp h).resolve_right fun hpu ↦
    hp.not_isUnit (isUnit_of_dvd_unit hpu u.isUnit))

private lemma exists_pow_mul_mem_locAt {p : R} (hp : Prime p) (x : FractionRing R) :
    ∃ e : ℕ, algebraMap R (FractionRing R) (p ^ e) * x ∈ locAt hp := by
  obtain ⟨a, d, hd_nzd, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd_nzd
  obtain ⟨e, d₀, hd₀, rfl⟩ := exists_factor_pow_mul_not_dvd hp hd0
  have hpK : algebraMap R (FractionRing R) (p ^ e) ≠ 0 := by
    intro h0
    exact pow_ne_zero e hp.ne_zero
      (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm))
  refine ⟨e, a, d₀, hd₀, ?_⟩
  rw [map_mul]
  have hd₀K : algebraMap R (FractionRing R) d₀ ≠ 0 := by
    intro h0
    exact hd₀ ((IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm)) ▸
      dvd_zero p)
  field_simp [hpK, hd₀K]

private lemma mem_range_algebraMap_of_forall_prime (x : FractionRing R)
    (hx : ∀ (p : R) (hp : Prime p), x ∈ locAt hp) :
    x ∈ Set.range (algebraMap R (FractionRing R)) := by
  obtain ⟨a, d, hd_nzd, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd_nzd
  let I : Ideal R := Ideal.span {a, d}
  let g : R := Submodule.IsPrincipal.generator I
  have hg_span : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton.mp
    (hg_span ▸ Ideal.subset_span (by simp) : a ∈ Ideal.span {g})
  obtain ⟨d', hd'⟩ := Ideal.mem_span_singleton.mp
    (hg_span ▸ Ideal.subset_span (by simp) : d ∈ Ideal.span {g})
  have hg0 : g ≠ 0 := fun h0 ↦ hd0 (by rw [hd', h0, zero_mul])
  have hd'0 : d' ≠ 0 := fun h0 ↦ hd0 (by rw [hd', h0, mul_zero])
  obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.mp (Submodule.IsPrincipal.generator_mem I)
  have hcop : r * a' + s * d' = 1 := by
    apply mul_left_cancel₀ hg0
    calc g * (r * a' + s * d') = r * (g * a') + s * (g * d') := by ring
      _ = r * a + s * d := by rw [← ha', ← hd']
      _ = g * 1 := by rw [hrs, mul_one]
  have hx_eq : algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) d =
      algebraMap R (FractionRing R) a' / algebraMap R (FractionRing R) d' := by
    have hgK : algebraMap R (FractionRing R) g ≠ 0 :=
      fun h ↦ hg0 (IsFractionRing.injective R (FractionRing R) (h.trans (map_zero _).symm))
    rw [ha', hd', map_mul, map_mul, mul_div_mul_left _ _ hgK]
  by_cases hd'U : IsUnit d'
  · obtain ⟨u, rfl⟩ := hd'U
    refine ⟨a' * (u⁻¹ : Rˣ), ?_⟩
    rw [hx_eq, map_mul, eq_div_iff (fun h ↦ hd'0 (IsFractionRing.injective R (FractionRing R)
      (h.trans (map_zero _).symm))), mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]
  · obtain ⟨F, hF_irr, hF_ass⟩ := WfDvdMonoid.exists_factors d' hd'0
    have hF_ne : F ≠ 0 := fun h0 ↦ by
      rw [h0, Multiset.prod_zero] at hF_ass
      exact hd'U (associated_one_iff_isUnit.mp hF_ass.symm)
    obtain ⟨q, hqF⟩ := Multiset.exists_mem_of_ne_zero hF_ne
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hF_irr q hqF)
    have hqd' : q ∣ d' := (Multiset.dvd_prod hqF).trans hF_ass.dvd
    obtain ⟨a₀, d₀, hqd₀, hxq⟩ := hx q hq_prime
    rw [hx_eq] at hxq
    have hd'K : algebraMap R (FractionRing R) d' ≠ 0 :=
      fun h ↦ hd'0 (IsFractionRing.injective R (FractionRing R) (h.trans (map_zero _).symm))
    have heq : a' * d₀ = a₀ * d' := by
      apply IsFractionRing.injective R (FractionRing R)
      rw [map_mul, map_mul]
      have h1 := congr_arg (· * algebraMap R (FractionRing R) d') hxq
      calc algebraMap R (FractionRing R) a' * algebraMap R (FractionRing R) d₀
          = algebraMap R (FractionRing R) a' / algebraMap R (FractionRing R) d' *
              algebraMap R (FractionRing R) d₀ * algebraMap R (FractionRing R) d' := by
            field_simp [hd'K]
        _ = algebraMap R (FractionRing R) a₀ * algebraMap R (FractionRing R) d' := h1
    have hqa' : q ∣ a' :=
      (hq_prime.dvd_mul.mp (heq ▸ dvd_mul_of_dvd_right hqd' a₀)).resolve_right hqd₀
    have hq1 : q ∣ 1 := hcop ▸ dvd_add (dvd_mul_of_dvd_right hqa' r) (dvd_mul_of_dvd_right hqd' s)
    exact (hq_prime.not_isUnit (isUnit_of_dvd_one hq1)).elim

private lemma exists_pairwise_nonassoc_factors (f : R) (hf : f ≠ 0) :
    ∃ L : List R, (∀ p ∈ L, Prime p) ∧ (∀ p ∈ L, p ∣ f) ∧
      L.Pairwise (fun p q ↦ ¬ Associated p q) ∧
      (∀ q : R, Prime q → q ∣ f → ∃ p ∈ L, Associated q p) := by
  classical
  obtain ⟨F, hF_irr, hF_ass⟩ := WfDvdMonoid.exists_factors f hf
  have hdedup : ∀ l : List R, (∀ p ∈ l, Prime p) →
      ∃ L : List R, (∀ p ∈ L, p ∈ l) ∧ L.Pairwise (fun p q ↦ ¬ Associated p q) ∧
        (∀ x ∈ l, ∃ p ∈ L, Associated x p) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨[], by simp, List.Pairwise.nil, by simp⟩
    | cons a t ih =>
      intro hl
      obtain ⟨L, hLsub, hLpair, hLcov⟩ := ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
      by_cases hex : ∃ p ∈ L, Associated a p
      · refine ⟨L, fun p hp ↦ List.mem_cons_of_mem a (hLsub p hp), hLpair, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hex
        · exact hLcov x hxt
      · push Not at hex
        refine ⟨a :: L, ?_, List.Pairwise.cons hex hLpair, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hpL
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hLsub p hpL)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact ⟨x, List.mem_cons_self, Associated.rfl⟩
          · obtain ⟨p, hpL, hxp⟩ := hLcov x hxt
            exact ⟨p, List.mem_cons_of_mem a hpL, hxp⟩
  obtain ⟨L, hLsub, hLpair, hLcov⟩ := hdedup F.toList (fun p hp ↦
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (hF_irr p (Multiset.mem_toList.mp hp)))
  refine ⟨L, fun p hp ↦ UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (hF_irr p (Multiset.mem_toList.mp (hLsub p hp))),
    fun p hp ↦ (Multiset.dvd_prod (Multiset.mem_toList.mp (hLsub p hp))).trans hF_ass.dvd,
    hLpair, ?_⟩
  intro q hq hqf
  have hqprod : q ∣ F.prod := hqf.trans hF_ass.symm.dvd
  obtain ⟨r, hrF, hqr⟩ := prime_dvd_multiset_prod hq F hqprod
  have hr_irr : Irreducible r := hF_irr r hrF
  have hqr_ass : Associated q r := ((hr_irr.dvd_iff.mp hqr).resolve_left hq.not_isUnit).symm
  obtain ⟨p, hpL, hrp⟩ := hLcov r (Multiset.mem_toList.mpr hrF)
  exact ⟨p, hpL, hqr_ass.trans hrp⟩

end LocalRingHelpers

section TaylorAndAtPrime

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

private lemma exists_radius_eval_mem_locAt {p : R} (hp : Prime p)
    (u : Fin 2 → FractionRing R) (T : Finset (MvPolynomial (Fin 2) (FractionRing R)))
    (hu : ∀ P ∈ T, MvPolynomial.eval u P ∈ locAt hp) :
    ∃ N : ℕ, ∀ v : Fin 2 → FractionRing R,
      (∀ i, ∃ z ∈ locAt hp, v i - u i = algebraMap R (FractionRing R) (p ^ N) * z) →
      ∀ P ∈ T, MvPolynomial.eval v P ∈ locAt hp := by
  classical
  let K := FractionRing R
  let shift (P : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (u i)) P
  have hshift_eval : ∀ (P : MvPolynomial (Fin 2) K) (v : Fin 2 → K),
      MvPolynomial.eval (fun i ↦ v i - u i) (shift P) = MvPolynomial.eval v P := by
    intro P v
    change (MvPolynomial.eval (fun i ↦ v i - u i)).comp
      (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (u i))).toRingHom P =
        MvPolynomial.eval v P
    refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)) P
    · simp
    · simp
  have hshift_zero : ∀ P ∈ T, (shift P).coeff 0 ∈ locAt hp := by
    intro P hP
    have hc0 : (shift P).coeff 0 = MvPolynomial.eval 0 (shift P) := by
      rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    rw [hc0]
    have h0eq : (0 : Fin 2 → K) = fun i ↦ u i - u i := by ext i; simp
    rw [h0eq, hshift_eval]
    exact hu P hP
  have hcoeff_clear : ∀ (P : MvPolynomial (Fin 2) K) (m : Fin 2 →₀ ℕ),
      ∃ e : ℕ, algebraMap R K (p ^ e) * (shift P).coeff m ∈ locAt hp :=
    fun P m ↦ exists_pow_mul_mem_locAt hp ((shift P).coeff m)
  let eOf (P : MvPolynomial (Fin 2) K) (m : Fin 2 →₀ ℕ) : ℕ :=
    Classical.choose (hcoeff_clear P m)
  let N : ℕ := T.sup (fun P ↦ (shift P).support.sup (fun m ↦ eOf P m))
  refine ⟨N, fun v hv P hP ↦ ?_⟩
  rw [← hshift_eval P v, MvPolynomial.eval_eq']
  refine Subalgebra.sum_mem (locAt hp) fun m hm ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Finsupp.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    exact hshift_zero P hP
  · have hdeg_pos : 1 ≤ ∑ i : Fin 2, m i := by
      by_contra hlt
      have hsum0 : ∑ i : Fin 2, m i = 0 := by omega
      apply hm0
      ext i
      exact (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
    let zOf : Fin 2 → K := fun i ↦ Classical.choose (hv i)
    have hz_mem : ∀ i, zOf i ∈ locAt hp := fun i ↦ (Classical.choose_spec (hv i)).1
    have hz_eq : ∀ i, v i - u i = algebraMap R K (p ^ N) * zOf i :=
      fun i ↦ (Classical.choose_spec (hv i)).2
    have hprod : ∏ i : Fin 2, (v i - u i) ^ m i =
        algebraMap R K (p ^ (N * ∑ i : Fin 2, m i)) * ∏ i : Fin 2, (zOf i) ^ m i := by
      simp_rw [hz_eq, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← pow_mul, ← map_prod,
        Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    have he_le : eOf P m ≤ N * ∑ i : Fin 2, m i := by
      have heN : eOf P m ≤ N :=
        le_trans (Finset.le_sup (f := fun m' ↦ eOf P m') hm)
          (Finset.le_sup (f := fun P' ↦ (shift P').support.sup (fun m' ↦ eOf P' m')) hP)
      calc eOf P m ≤ N := heN
        _ = N * 1 := (mul_one N).symm
        _ ≤ N * ∑ i : Fin 2, m i := Nat.mul_le_mul_left N hdeg_pos
    rw [hprod]
    have hpow_split : p ^ (N * ∑ i : Fin 2, m i) =
        p ^ (N * ∑ i : Fin 2, m i - eOf P m) * p ^ eOf P m := by
      rw [← pow_add, Nat.sub_add_cancel he_le]
    have hterm : (shift P).coeff m *
        (algebraMap R K (p ^ (N * ∑ i : Fin 2, m i)) * ∏ i : Fin 2, zOf i ^ m i) =
        algebraMap R K (p ^ (N * ∑ i : Fin 2, m i - eOf P m)) *
          (algebraMap R K (p ^ eOf P m) * (shift P).coeff m) * ∏ i : Fin 2, zOf i ^ m i := by
      rw [hpow_split, map_mul]
      ring
    rw [hterm]
    exact mul_mem (mul_mem ((locAt hp).algebraMap_mem _)
      (Classical.choose_spec (hcoeff_clear P m)))
      (Subalgebra.prod_mem (locAt hp) fun i _ ↦ pow_mem (hz_mem i) _)

omit [IsPrincipalIdealRing R] in
private lemma exists_point_of_atPrime
    {B : Type u} [CommRing B] [Algebra R B]
    (eK : FractionRing R ⊗[R] B ≃ₐ[FractionRing R] MvPolynomial (Fin 2) (FractionRing R))
    {p : R} (hp : Prime p) [(Ideal.span {p}).IsPrime]
    (hloc_p : Nonempty ((Localization.AtPrime (Ideal.span {p}) ⊗[R] B)
      ≃ₐ[Localization.AtPrime (Ideal.span {p})]
        MvPolynomial (Fin 2) (Localization.AtPrime (Ideal.span {p})))) :
    ∃ u : Fin 2 → FractionRing R,
      ∀ b : B, MvPolynomial.eval u (eK (1 ⊗ₜ[R] b)) ∈ locAt hp := by
  let K := FractionRing R
  let 𝔪 : Ideal R := Ideal.span {p}
  obtain ⟨ep⟩ := hloc_p
  let j_p : Localization.AtPrime 𝔪 →ₐ[R] K :=
    IsLocalization.liftAlgHom (M := 𝔪.primeCompl) (f := Algebra.ofId R K) fun ⟨d, hd⟩ ↦ by
      have hd0 : d ≠ 0 := fun h0 ↦ hd (h0 ▸ 𝔪.zero_mem)
      exact IsLocalization.map_units K (⟨d, mem_nonZeroDivisors_of_ne_zero hd0⟩ : nonZeroDivisors R)
  have hjp_mem : ∀ y : Localization.AtPrime 𝔪, j_p y ∈ locAt hp := by
    intro y
    obtain ⟨⟨a, ⟨d, hd⟩⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl y
    have hpd : ¬ p ∣ d := fun h ↦ hd (Ideal.mem_span_singleton.mpr h)
    refine ⟨a, d, hpd, ?_⟩
    have hmul : IsLocalization.mk' (Localization.AtPrime 𝔪) a ⟨d, hd⟩ *
        algebraMap R (Localization.AtPrime 𝔪) d = algebraMap R (Localization.AtPrime 𝔪) a :=
      IsLocalization.mk'_spec (Localization.AtPrime 𝔪) a ⟨d, hd⟩
    have hmap := congr_arg j_p hmul
    simp only [map_mul, AlgHom.commutes] at hmap
    exact hmap
  let εp : B →ₐ[R] Localization.AtPrime 𝔪 :=
    ((MvPolynomial.aeval (0 : Fin 2 → Localization.AtPrime 𝔪)).restrictScalars R).comp
      ((ep.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight)
  let ηp : B →ₐ[R] K := j_p.comp εp
  let liftK : K ⊗[R] B →ₐ[K] K :=
    Algebra.TensorProduct.lift (Algebra.ofId K K) ηp (fun _ _ ↦ mul_comm _ _)
  let ψp : MvPolynomial (Fin 2) K →ₐ[K] K := liftK.comp eK.symm.toAlgHom
  let u : Fin 2 → K := fun i ↦ ψp (MvPolynomial.X i)
  have hψp_eval : ∀ P : MvPolynomial (Fin 2) K, ψp P = MvPolynomial.eval u P := by
    intro P
    change ψp P = MvPolynomial.aeval u P
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) P
    simp [u]
  refine ⟨u, fun b ↦ ?_⟩
  rw [← hψp_eval]
  have hval : ψp (eK (1 ⊗ₜ[R] b)) = j_p (εp b) := by
    change liftK (eK.symm (eK (1 ⊗ₜ[R] b))) = j_p (εp b)
    rw [AlgEquiv.symm_apply_apply]
    simp [liftK, ηp]
  rw [hval]
  exact hjp_mem (εp b)

end TaylorAndAtPrime

/-- **Global Augmentation Theorem**: over a principal ideal domain `R`, every finite-type algebra
`B` whose localizations at all prime ideals of `R` are isomorphic to two-variable polynomial
algebras admits a global `R`-algebra augmentation `B →ₐ[R] R`. -/
public theorem exists_augmentation_of_locally_plane_pid
    {R B : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B]
    (hloc : ∀ (p : Ideal R) [p.IsPrime],
      Nonempty ((Localization.AtPrime p ⊗[R] B) ≃ₐ[Localization.AtPrime p]
        MvPolynomial (Fin 2) (Localization.AtPrime p))) :
    Nonempty (B →ₐ[R] R) := by
  classical
  let K := FractionRing R
  -- Step 1: Obtain the generic fiber isomorphism `K ⊗[R] B ≃ₐ[K] MvPolynomial (Fin 2) K`.
  have hbot : (⊥ : Ideal R).primeCompl = nonZeroDivisors R := by
    ext x
    simp [Ideal.mem_primeCompl_iff, mem_nonZeroDivisors_iff_ne_zero]
  let jbot : Localization.AtPrime (⊥ : Ideal R) →ₐ[R] K :=
    IsLocalization.liftAlgHom (M := (⊥ : Ideal R).primeCompl) (f := Algebra.ofId R K)
      fun ⟨y, hy⟩ ↦ IsLocalization.map_units K (⟨y, hbot ▸ hy⟩ : nonZeroDivisors R)
  let jbotInv : K →ₐ[R] Localization.AtPrime (⊥ : Ideal R) :=
    IsLocalization.liftAlgHom (M := nonZeroDivisors R)
      (f := Algebra.ofId R (Localization.AtPrime (⊥ : Ideal R)))
      fun ⟨y, hy⟩ ↦ IsLocalization.map_units (Localization.AtPrime (⊥ : Ideal R))
        (⟨y, hbot.symm ▸ hy⟩ : (⊥ : Ideal R).primeCompl)
  let ebot : Localization.AtPrime (⊥ : Ideal R) ≃ₐ[R] K :=
    AlgEquiv.ofAlgHom jbot jbotInv
      (IsLocalization.algHom_ext (nonZeroDivisors R) (AlgHom.ext fun r ↦ by
        change jbot (jbotInv (algebraMap R K r)) = algebraMap R K r
        rw [jbotInv.commutes, jbot.commutes]))
      (IsLocalization.algHom_ext (⊥ : Ideal R).primeCompl (AlgHom.ext fun r ↦ by
        change jbotInv (jbot (algebraMap R (Localization.AtPrime (⊥ : Ideal R)) r)) =
          algebraMap R (Localization.AtPrime (⊥ : Ideal R)) r
        rw [jbot.commutes, jbotInv.commutes]))
  obtain ⟨eBot⟩ := hloc (⊥ : Ideal R)
  let fwdK : K ⊗[R] B →ₐ[K] MvPolynomial (Fin 2) K :=
    Algebra.TensorProduct.lift (Algebra.ofId K (MvPolynomial (Fin 2) K))
      ((MvPolynomial.mapAlgHom ebot.toAlgHom).comp
        ((eBot.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight))
      (fun _ _ ↦ Commute.all _ _)
  let bwdK : MvPolynomial (Fin 2) K →ₐ[K] K ⊗[R] B :=
    MvPolynomial.aeval fun i ↦
      (Algebra.TensorProduct.map ebot.toAlgHom (AlgHom.id R B))
        (eBot.symm (MvPolynomial.X i))
  have hfwd_tmul : ∀ (c : K) (b : B), fwdK (c ⊗ₜ[R] b) =
      MvPolynomial.C c * MvPolynomial.map ebot.toRingHom (eBot (1 ⊗ₜ[R] b)) := fun c b ↦ by
    change Algebra.TensorProduct.lift _ _ _ (c ⊗ₜ[R] b) = _
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  have hfb : ∀ P : MvPolynomial (Fin 2) K, fwdK (bwdK P) = P := by
    intro P
    change (fwdK.comp bwdK) P = AlgHom.id K (MvPolynomial (Fin 2) K) P
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) P
    simp only [AlgHom.comp_apply, AlgHom.id_apply, bwdK, MvPolynomial.aeval_X]
    have hcomp : ∀ w : Localization.AtPrime (⊥ : Ideal R) ⊗[R] B,
        fwdK (Algebra.TensorProduct.map ebot.toAlgHom (AlgHom.id R B) w) =
          MvPolynomial.map ebot.toRingHom (eBot w) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul c b =>
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        change fwdK (ebot c ⊗ₜ[R] b) = MvPolynomial.map ebot.toRingHom (eBot (c ⊗ₜ[R] b))
        rw [hfwd_tmul]
        have heq : c ⊗ₜ[R] b = c • ((1 : Localization.AtPrime (⊥ : Ideal R)) ⊗ₜ[R] b) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [heq, map_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
          MvPolynomial.map_C]
        rfl
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    rw [hcomp, AlgEquiv.apply_symm_apply, MvPolynomial.map_X]
  have hbf : ∀ z : K ⊗[R] B, bwdK (fwdK z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c b =>
      have hcomp2 : ∀ Q : MvPolynomial (Fin 2) (Localization.AtPrime (⊥ : Ideal R)),
          bwdK (MvPolynomial.map ebot.toRingHom Q) =
            Algebra.TensorProduct.map ebot.toAlgHom (AlgHom.id R B) (eBot.symm Q) := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C a =>
          rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, bwdK.commutes,
            ← MvPolynomial.algebraMap_eq, eBot.symm.commutes]
          simp [Algebra.TensorProduct.algebraMap_apply]
        | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, map_mul, MvPolynomial.map_X, hp, map_mul, map_mul]
          simp [bwdK]
      have h1 : bwdK (MvPolynomial.map ebot.toRingHom (eBot (1 ⊗ₜ[R] b))) = 1 ⊗ₜ[R] b := by
        rw [hcomp2, AlgEquiv.symm_apply_apply]
        simp
      rw [hfwd_tmul, map_mul, ← MvPolynomial.algebraMap_eq, bwdK.commutes, h1,
        Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.algebraMap_self, RingHom.id_apply, mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  let eK : K ⊗[R] B ≃ₐ[K] MvPolynomial (Fin 2) K :=
    AlgEquiv.ofAlgHom fwdK bwdK (AlgHom.ext hfb) (AlgHom.ext hbf)
  -- Step 2: Finite generating set `s` of `B` and common denominator `f ≠ 0`.
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType R B›.out
  let ι : B →ₐ[R] MvPolynomial (Fin 2) K :=
    (eK.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
  let T : Finset (MvPolynomial (Fin 2) K) := s.image ι
  have hden_coeff : ∀ (P : MvPolynomial (Fin 2) K) (m : Fin 2 →₀ ℕ),
      ∃ d : R, d ≠ 0 ∧ ∃ a : R, P.coeff m * algebraMap R K d = algebraMap R K a := by
    intro P m
    obtain ⟨a, d, hd_nzd, heq⟩ := IsFractionRing.div_surjective (A := R) (P.coeff m)
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd_nzd
    have hdK : algebraMap R K d ≠ 0 :=
      fun h ↦ hd0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
    exact ⟨d, hd0, a, by rw [← heq, div_mul_cancel₀ _ hdK]⟩
  let dOf (P : MvPolynomial (Fin 2) K) (m : Fin 2 →₀ ℕ) : R :=
    Classical.choose (hden_coeff P m)
  let f : R := ∏ P ∈ T, ∏ m ∈ P.support, dOf P m
  have hf0 : f ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun P _ ↦ Finset.prod_ne_zero_iff.mpr fun m _ ↦
      (Classical.choose_spec (hden_coeff P m)).1
  have hf_clear : ∀ P ∈ T, ∀ m, ∃ a : R, P.coeff m * algebraMap R K f = algebraMap R K a := by
    intro P hP m
    by_cases hm : m ∈ P.support
    · obtain ⟨a, ha⟩ := (Classical.choose_spec (hden_coeff P m)).2
      have hdvd : dOf P m ∣ f :=
        dvd_trans (Finset.dvd_prod_of_mem _ hm) (Finset.dvd_prod_of_mem _ hP)
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨a * c, ?_⟩
      rw [hc, map_mul, ← mul_assoc, ha, map_mul]
    · rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
      exact ⟨0, by simp⟩
  -- Step 3: Extract pairwise non-associated prime factors `L` of `f` and local centers `u_i`.
  obtain ⟨L, hL_prime, hL_dvd, hL_pair, hL_cov⟩ := exists_pairwise_nonassoc_factors f hf0
  let pAt (j : Fin L.length) : R := L[j]
  have hpAt_prime : ∀ j : Fin L.length, Prime (pAt j) :=
    fun j ↦ hL_prime (L[j]) (List.getElem_mem j.2)
  have hpAt_dvd : ∀ j : Fin L.length, pAt j ∣ f :=
    fun j ↦ hL_dvd (L[j]) (List.getElem_mem j.2)
  have hpAt_nonassoc : Pairwise (fun j₁ j₂ : Fin L.length ↦ ¬ Associated (pAt j₁) (pAt j₂)) := by
    intro j₁ j₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hL_pair j₁.1 j₂.1 j₁.2 j₂.2 hlt
    · exact fun hass ↦ List.pairwise_iff_getElem.mp hL_pair j₂.1 j₁.1 j₂.2 j₁.2 hgt hass.symm
  have hu_ex : ∀ j : Fin L.length, ∃ u : Fin 2 → K,
      ∀ b : B, MvPolynomial.eval u (eK (1 ⊗ₜ[R] b)) ∈ locAt (hpAt_prime j) := fun j ↦ by
    have hpr : (Ideal.span {pAt j}).IsPrime :=
      (Ideal.span_singleton_prime (hpAt_prime j).ne_zero).mpr (hpAt_prime j)
    exact @exists_point_of_atPrime R _ _ B _ _ eK (pAt j) (hpAt_prime j) hpr
      (@hloc (Ideal.span {pAt j}) hpr)
  let uAt (j : Fin L.length) : Fin 2 → K := Classical.choose (hu_ex j)
  have huAt_spec : ∀ (j : Fin L.length) (P : MvPolynomial (Fin 2) K),
      P ∈ T → MvPolynomial.eval (uAt j) P ∈ locAt (hpAt_prime j) := by
    intro j P hP
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hP
    exact Classical.choose_spec (hu_ex j) b
  have hN_ex : ∀ j : Fin L.length, ∃ N : ℕ, ∀ v : Fin 2 → K,
      (∀ i, ∃ z ∈ locAt (hpAt_prime j),
        v i - uAt j i = algebraMap R K (pAt j ^ N) * z) →
      ∀ P ∈ T, MvPolynomial.eval v P ∈ locAt (hpAt_prime j) :=
    fun j ↦ exists_radius_eval_mem_locAt (hpAt_prime j) (uAt j) T (huAt_spec j)
  let NAt (j : Fin L.length) : ℕ := Classical.choose (hN_ex j)
  have hNAt_spec := fun j ↦ Classical.choose_spec (hN_ex j)
  have hm_ex : ∀ j : Fin L.length, ∃ m : ℕ, ∀ i : Fin 2,
      algebraMap R K (pAt j ^ m) * uAt j i ∈ locAt (hpAt_prime j) := by
    intro j
    obtain ⟨e₀, he₀⟩ := exists_pow_mul_mem_locAt (hpAt_prime j) (uAt j 0)
    obtain ⟨e₁, he₁⟩ := exists_pow_mul_mem_locAt (hpAt_prime j) (uAt j 1)
    refine ⟨max e₀ e₁, fun i ↦ ?_⟩
    fin_cases i
    · have hpow : pAt j ^ max e₀ e₁ = pAt j ^ (max e₀ e₁ - e₀) * pAt j ^ e₀ := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_left e₀ e₁)]
      rw [hpow, map_mul, mul_assoc]
      exact mul_mem ((locAt (hpAt_prime j)).algebraMap_mem _) he₀
    · have hpow : pAt j ^ max e₀ e₁ = pAt j ^ (max e₀ e₁ - e₁) * pAt j ^ e₁ := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_right e₀ e₁)]
      rw [hpow, map_mul, mul_assoc]
      exact mul_mem ((locAt (hpAt_prime j)).algebraMap_mem _) he₁
  let mAt (j : Fin L.length) : ℕ := Classical.choose (hm_ex j)
  have hmAt_spec := fun j ↦ Classical.choose_spec (hm_ex j)
  -- Step 4: Global denominator `M = ∏ j, pAt j ^ mAt j` and local mod-power approximations.
  let M : R := ∏ j : Fin L.length, pAt j ^ mAt j
  have hM_split : ∀ j : Fin L.length, ∃ M' : R, ¬ pAt j ∣ M' ∧ M = pAt j ^ mAt j * M' := by
    intro j
    refine ⟨∏ k ∈ Finset.univ.erase j, pAt k ^ mAt k, ?_, ?_⟩
    · intro hdvd
      obtain ⟨k, hk, hpk⟩ := prime_dvd_finset_prod (hpAt_prime j) (Finset.univ.erase j)
        (fun k ↦ pAt k ^ mAt k) hdvd
      have hne : k ≠ j := Finset.ne_of_mem_erase hk
      have hp_dvd_pk : pAt j ∣ pAt k := (hpAt_prime j).dvd_of_dvd_pow hpk
      have hass : Associated (pAt j) (pAt k) :=
        (((hpAt_prime k).irreducible.dvd_iff.mp hp_dvd_pk).resolve_left
          (hpAt_prime j).not_isUnit).symm
      exact hpAt_nonassoc hne.symm hass
    · exact (Finset.mul_prod_erase Finset.univ (fun k ↦ pAt k ^ mAt k) (Finset.mem_univ j)).symm
  have hM0 : M ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hpAt_prime j).ne_zero
  have hw_ex : ∀ (j : Fin L.length) (i : Fin 2), ∃ w : R, ∃ z ∈ locAt (hpAt_prime j),
      algebraMap R K w - algebraMap R K M * uAt j i =
        algebraMap R K (pAt j ^ (mAt j + NAt j)) * z := by
    intro j i
    obtain ⟨M', _, hM'eq⟩ := hM_split j
    have hMu : algebraMap R K M * uAt j i ∈ locAt (hpAt_prime j) := by
      rw [hM'eq, map_mul, mul_comm (algebraMap R K _), mul_assoc]
      exact mul_mem ((locAt (hpAt_prime j)).algebraMap_mem M') (hmAt_spec j i)
    obtain ⟨a, d, hpd, hMu_eq⟩ := hMu
    have hcop : IsCoprime d (pAt j ^ (mAt j + NAt j)) :=
      (isCoprime_of_not_dvd (hpAt_prime j) hpd).symm.pow_right
    obtain ⟨c, e, hce⟩ := hcop
    refine ⟨a * c, -(algebraMap R K (a * e) / algebraMap R K d),
      neg_mem (div_mem_locAt (hpAt_prime j) hpd), ?_⟩
    have hd0 : d ≠ 0 := fun h0 ↦ hpd (h0 ▸ dvd_zero _)
    have hdK : algebraMap R K d ≠ 0 :=
      fun h ↦ hd0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
    apply mul_right_cancel₀ hdK
    have hceK : algebraMap R K c * algebraMap R K d +
        algebraMap R K e * algebraMap R K (pAt j ^ (mAt j + NAt j)) = 1 := by
      simpa only [map_add, map_mul, map_one] using congr_arg (algebraMap R K) hce
    rw [sub_mul, hMu_eq, map_mul, mul_neg, neg_mul, mul_div_assoc', div_mul_cancel₀ _ hdK, map_mul]
    linear_combination algebraMap R K a * hceK
  let wAt (j : Fin L.length) (i : Fin 2) : R := Classical.choose (hw_ex j i)
  have hwAt_spec := fun j i ↦ Classical.choose_spec (hw_ex j i)
  -- Step 5: Solve congruences via CRT to construct the global point `v : Fin 2 → K`.
  let IAt (j : Fin L.length) : Ideal R := Ideal.span {pAt j ^ (mAt j + NAt j)}
  have hI_pair : Pairwise (Function.onFun IsCoprime IAt) := by
    intro j₁ j₂ hne
    have hndvd : ¬ pAt j₁ ∣ pAt j₂ := fun h ↦ hpAt_nonassoc hne
      ((((hpAt_prime j₂).irreducible.dvd_iff.mp h).resolve_left (hpAt_prime j₁).not_isUnit).symm)
    have hcop : IsCoprime (pAt j₁ ^ (mAt j₁ + NAt j₁)) (pAt j₂ ^ (mAt j₂ + NAt j₂)) :=
      ((isCoprime_of_not_dvd (hpAt_prime j₁) hndvd).pow_left).pow_right
    obtain ⟨a, b, hab⟩ := hcop
    exact Ideal.isCoprime_iff_exists.mpr
      ⟨a * pAt j₁ ^ (mAt j₁ + NAt j₁), Ideal.mem_span_singleton.mpr ⟨a, mul_comm _ _⟩,
       b * pAt j₂ ^ (mAt j₂ + NAt j₂), Ideal.mem_span_singleton.mpr ⟨b, mul_comm _ _⟩, hab⟩
  let crt := Ideal.quotientInfRingEquivPiQuotient IAt hI_pair
  have hW_ex : ∀ i : Fin 2, ∃ W : R, ∀ j : Fin L.length,
      pAt j ^ (mAt j + NAt j) ∣ W - wAt j i := by
    intro i
    obtain ⟨qW, hqW⟩ := crt.surjective (fun j ↦ Ideal.Quotient.mk (IAt j) (wAt j i))
    obtain ⟨W, rfl⟩ := Ideal.Quotient.mk_surjective qW
    refine ⟨W, fun j ↦ ?_⟩
    have hj := congr_fun hqW j
    rw [Ideal.quotientInfRingEquivPiQuotient_mk_apply] at hj
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hj)
  let W : Fin 2 → R := fun i ↦ Classical.choose (hW_ex i)
  have hW_spec := fun i ↦ Classical.choose_spec (hW_ex i)
  let v : Fin 2 → K := fun i ↦ algebraMap R K (W i) / algebraMap R K M
  -- Step 6: Verify `MvPolynomial.eval v P ∈ locAt hq` for every prime `q : R` and `P ∈ T`.
  have heval_all_primes : ∀ (P : MvPolynomial (Fin 2) K), P ∈ T →
      ∀ (q : R) (hq : Prime q), MvPolynomial.eval v P ∈ locAt hq := by
    intro P hP q hq
    by_cases hqf : q ∣ f
    · obtain ⟨p, hpL, hqp⟩ := hL_cov q hq hqf
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpL
      let jF : Fin L.length := ⟨j, hj⟩
      rw [locAt_eq_of_associated hq (hpAt_prime jF) hqp]
      refine hNAt_spec jF v (fun i ↦ ?_) P hP
      obtain ⟨M', hM'ndvd, hM'eq⟩ := hM_split jF
      obtain ⟨z, hz_mem, hz_eq⟩ := hwAt_spec jF i
      obtain ⟨r, hr⟩ := hW_spec i jF
      have hMK : algebraMap R K M ≠ 0 :=
        fun h ↦ hM0 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
      have hpMK : algebraMap R K (pAt jF ^ mAt jF) ≠ 0 :=
        fun h ↦ pow_ne_zero _ (hpAt_prime jF).ne_zero
          (IsFractionRing.injective R K (h.trans (map_zero _).symm))
      have hM'K : algebraMap R K M' ≠ 0 :=
        fun h ↦ hM'ndvd ((IsFractionRing.injective R K (h.trans (map_zero _).symm)) ▸ dvd_zero _)
      refine ⟨(algebraMap R K r + z) / algebraMap R K M',
        locAt_div_mem (hpAt_prime jF) (add_mem ((locAt (hpAt_prime jF)).algebraMap_mem r) hz_mem)
          hM'ndvd, ?_⟩
      have hnum : algebraMap R K (W i) - algebraMap R K M * uAt jF i =
          algebraMap R K (pAt jF ^ (mAt jF + NAt jF)) * (algebraMap R K r + z) := by
        have hrK : algebraMap R K (W i) - algebraMap R K (wAt jF i) =
            algebraMap R K (pAt jF ^ (mAt jF + NAt jF)) * algebraMap R K r := by
          simpa only [map_sub, map_mul] using congr_arg (algebraMap R K) hr
        calc algebraMap R K (W i) - algebraMap R K M * uAt jF i
            = (algebraMap R K (W i) - algebraMap R K (wAt jF i)) +
              (algebraMap R K (wAt jF i) - algebraMap R K M * uAt jF i) := by ring
          _ = algebraMap R K (pAt jF ^ (mAt jF + NAt jF)) * (algebraMap R K r + z) := by
            rw [hrK, hz_eq]; ring
      change algebraMap R K (W i) / algebraMap R K M - uAt jF i = _
      rw [div_sub' hMK, hnum, hM'eq, pow_add, map_mul, map_mul]
      field_simp [hpMK, hM'K]
      exact mul_comm _ _
    · have hqM : ¬ q ∣ M := by
        intro hdiv
        obtain ⟨j, _, hqj⟩ := prime_dvd_finset_prod hq Finset.univ (fun k ↦ pAt k ^ mAt k) hdiv
        exact hqf ((hq.dvd_of_dvd_pow hqj).trans (hpAt_dvd j))
      have hv_mem : ∀ i : Fin 2, v i ∈ locAt hq :=
        fun i ↦ div_mem_locAt hq hqM
      rw [MvPolynomial.eval_eq']
      refine Subalgebra.sum_mem (locAt hq) fun m _ ↦ mul_mem ?_
        (Subalgebra.prod_mem (locAt hq) fun i _ ↦ pow_mem (hv_mem i) _)
      obtain ⟨a, ha⟩ := hf_clear P hP m
      exact ⟨a, f, hqf, ha⟩
  -- Step 7: Pull `MvPolynomial.eval v ∘ ι` back to a global augmentation `B →ₐ[R] R`.
  let evK : B →ₐ[R] K := ((MvPolynomial.aeval v).restrictScalars R).comp ι
  have hev_mem : ∀ b : B, evK b ∈ Set.range (algebraMap R K) := by
    intro b
    have hb_adj : b ∈ Algebra.adjoin R (s : Set B) := by rw [hs]; trivial
    refine Algebra.adjoin_induction ?_ (fun r ↦ ⟨r, by simp [evK]⟩)
      (fun x y _ _ ⟨rx, hrx⟩ ⟨ry, hry⟩ ↦ ⟨rx + ry, by simp [hrx, hry]⟩)
      (fun x y _ _ ⟨rx, hrx⟩ ⟨ry, hry⟩ ↦ ⟨rx * ry, by simp [hrx, hry]⟩) hb_adj
    intro x hx
    exact mem_range_algebraMap_of_forall_prime (evK x)
      (heval_all_primes (ι x) (Finset.mem_image_of_mem ι hx))
  let εFun : B → R := fun b ↦ Classical.choose (hev_mem b)
  have hε_spec : ∀ b : B, algebraMap R K (εFun b) = evK b :=
    fun b ↦ Classical.choose_spec (hev_mem b)
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  exact ⟨{
    toFun := εFun
    map_one' := hinj (by rw [hε_spec, map_one, map_one])
    map_mul' := fun x y ↦ hinj (by rw [hε_spec, map_mul, map_mul, hε_spec, hε_spec])
    map_zero' := hinj (by rw [hε_spec, map_zero, map_zero])
    map_add' := fun x y ↦ hinj (by rw [hε_spec, map_add, map_add, hε_spec, hε_spec])
    commutes' := fun r ↦ hinj (by rw [hε_spec, evK.commutes]; rfl)
  }⟩

end Polynomial.PlaneFibration
