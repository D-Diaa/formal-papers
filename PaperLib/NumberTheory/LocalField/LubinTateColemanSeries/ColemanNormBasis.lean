module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.PowerSeries.AdicComplete
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing

/-!
# Free Substitution Bases and Norm Congruences on DVR Power Series Rings

Given a complete discrete valuation ring `A` and a series `h ∈ A⟦T⟧` with `h(0) = 0` and
`h(T) ≡ T^q (mod 𝔪_A)` (`q ≥ 1`), this module establishes (proved under standard Lean axioms):

1. **Diagonal collapse**: specialization `A⟦S⟧⟦T'⟧ →+* A⟦T⟧` sending `(S, T') ↦ (h(T), T)`.
2. **Weierstrass-free basis**: `A⟦T⟧` is free of rank `q` over `A⟦h(T)⟧`, basis `{1, ..., T^{q-1}}`.
3. **Norm operator**: mod-`𝔪_A` Frobenius law for `N_h` when `q = p^r` (residue characteristic `p`).
4. **Trace vanishing and `ϖ`-adic contraction**: `Tr_{S_h}(δ) ≡ 0 (mod 𝔪_A)` and `N_h` contraction.

## Main definitions

* `PaperLib.LubinTate.evalDiag`: diagonal specialization `R⟦S⟧⟦T'⟧ →+* R⟦T⟧` sending `T' ↦ T`.
* `PaperLib.LubinTate.collapse`: specialization `R⟦S⟧⟦T'⟧ →+* R⟦T⟧` sending `(S, T') ↦ (h(T), T)`.
* `PaperLib.LubinTate.substSubalgebra`: the image `A`-subalgebra `A⟦h(T)⟧` inside `A⟦T⟧`.
* `PaperLib.LubinTate.substSubalgebraEquiv`: the `A`-algebra isomorphism `A⟦S⟧ ≃ₐ[A] A⟦h(T)⟧`.
* `PaperLib.LubinTate.substBasis`: the free `A⟦h(T)⟧`-module basis `{1, T, ..., T^{q-1}}` of `A⟦T⟧`.
* `PaperLib.LubinTate.substNorm`: the norm operator `N_h : A⟦T⟧ →* A⟦T⟧` over `A⟦h(T)⟧`.

## Main results

* `PaperLib.LubinTate.coeff_evalDiag`, `PaperLib.LubinTate.coeff_collapse`,
  `PaperLib.LubinTate.collapse_map_C`, `PaperLib.LubinTate.collapse_C`,
  `PaperLib.LubinTate.collapse_X`, `PaperLib.LubinTate.collapse_coe_polynomial`: coefficient and
  evaluation identities for `evalDiag` and `collapse`.
* `PaperLib.LubinTate.linearIndependent_substBasis`, `PaperLib.LubinTate.span_substBasis`,
  `PaperLib.LubinTate.substSubalgebraEquiv_apply`, `PaperLib.LubinTate.substBasis_apply`: linear
  independence, spanning, and evaluation laws for `substBasis`.
* `PaperLib.LubinTate.substNorm_subst`, `PaperLib.LubinTate.substNorm_subst_apply`,
  `PaperLib.LubinTate.substNorm_C`, `PaperLib.LubinTate.substNorm_map_residue`: basic laws and
  residue Frobenius congruence for `substNorm`.
* `PaperLib.LubinTate.trace_substBasis_map_residue`,
  `PaperLib.LubinTate.trace_substBasis_map_residue_val`, `PaperLib.LubinTate.substNorm_congr_succ`:
  trace vanishing modulo `𝔪_A` and higher `ϖ`-adic norm congruences.

## References

* J. Coates and A. Wiles, *On the conjecture of Birch and Swinnerton-Dyer*, Invent. Math. 39
  (1977), 223--251.
* R. F. Coleman, *Division values of local fields*, Invent. Math. 53 (1979), 91--116.
* S. Lang, *Cyclotomic Fields I and II*, GTM 121, Springer-Verlag, 1990, Ch. 13.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000, Appendix B.
-/

public section

open Polynomial IsLocalRing
open scoped Finset

namespace PaperLib.LubinTate

/-! ### 1. Diagonal specialization on nested power series -/

section Collapse

variable {R : Type*} [CommRing R]

private theorem coeff_trunc_eval_X_eq_of_le {G : PowerSeries (PowerSeries R)} {j k : ℕ}
    (hjk : j ≤ k) :
    PowerSeries.coeff j ((PowerSeries.trunc (k + 1) G).eval PowerSeries.X) =
      PowerSeries.coeff j ((PowerSeries.trunc (j + 1) G).eval PowerSeries.X) := by
  have hdiff : PowerSeries.trunc (k + 1) G - PowerSeries.trunc (j + 1) G =
      ∑ i ∈ Finset.Ico (j + 1) (k + 1), Polynomial.monomial i (PowerSeries.coeff i G) := by
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun i ↦ ?_)
    change (PowerSeries.trunc (k + 1) G - PowerSeries.trunc (j + 1) G).coeff i =
      (∑ x ∈ Finset.Ico (j + 1) (k + 1), Polynomial.monomial x (PowerSeries.coeff x G)).coeff i
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc,
      Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_Ico]
    split_ifs <;> first | omega | simp
  have hev : (PowerSeries.trunc (k + 1) G).eval PowerSeries.X -
      (PowerSeries.trunc (j + 1) G).eval PowerSeries.X =
      ∑ i ∈ Finset.Ico (j + 1) (k + 1),
        PowerSeries.coeff i G * (PowerSeries.X : PowerSeries R) ^ i := by
    rw [← Polynomial.eval_sub, hdiff, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Polynomial.eval_monomial]
  have hzero : PowerSeries.coeff j ((PowerSeries.trunc (k + 1) G).eval PowerSeries.X -
      (PowerSeries.trunc (j + 1) G).eval PowerSeries.X) = 0 := by
    rw [hev, map_sum, Finset.sum_eq_zero]
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [mul_comm, PowerSeries.coeff_X_pow_mul']
    split_ifs with hji
    · omega
    · rfl
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

private theorem coeff_eval_X_eq_coeff_trunc_eval_X (P : Polynomial (PowerSeries R)) (k : ℕ) :
    PowerSeries.coeff k (P.eval PowerSeries.X) =
      PowerSeries.coeff k
        ((PowerSeries.trunc (k + 1) (P : PowerSeries (PowerSeries R))).eval PowerSeries.X) := by
  have hdvd : Polynomial.X ^ (k + 1) ∣
      P - PowerSeries.trunc (k + 1) (P : PowerSeries (PowerSeries R)) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hd,
      Polynomial.coeff_coe, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  have hev := congrArg (Polynomial.eval (PowerSeries.X : PowerSeries R)) hQ
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hev
  have hzero : PowerSeries.coeff k ((PowerSeries.X : PowerSeries R) ^ (k + 1) *
      Q.eval PowerSeries.X) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hk
    · omega
    · rfl
  have hk := congrArg (PowerSeries.coeff k) hev
  rw [map_sub, hzero, sub_eq_zero] at hk
  exact hk

/-- Diagonal specialization `PowerSeries (PowerSeries R) →+* PowerSeries R` sending `T' ↦ T`. -/
noncomputable def evalDiag : PowerSeries (PowerSeries R) →+* PowerSeries R where
  toFun G := PowerSeries.mk fun k ↦
    PowerSeries.coeff k ((PowerSeries.trunc (k + 1) G).eval PowerSeries.X)
  map_one' := by
    ext k
    simp [PowerSeries.coeff_mk, PowerSeries.trunc_one]
  map_mul' G₁ G₂ := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    have htr : PowerSeries.trunc (k + 1) (G₁ * G₂) =
        PowerSeries.trunc (k + 1)
          ((PowerSeries.trunc (k + 1) G₁ : PowerSeries (PowerSeries R)) *
            (PowerSeries.trunc (k + 1) G₂ : PowerSeries (PowerSeries R))) :=
      (PowerSeries.trunc_trunc_mul_trunc G₁ G₂).symm
    have heq1 : PowerSeries.coeff k ((PowerSeries.trunc (k + 1) (G₁ * G₂)).eval PowerSeries.X) =
        PowerSeries.coeff k
          (((PowerSeries.trunc (k + 1) G₁) * (PowerSeries.trunc (k + 1) G₂)).eval
            PowerSeries.X) := by
      rw [htr, ← Polynomial.coe_mul]
      exact (coeff_eval_X_eq_coeff_trunc_eval_X
        (PowerSeries.trunc (k + 1) G₁ * PowerSeries.trunc (k + 1) G₂) k).symm
    rw [heq1, Polynomial.eval_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha1 : a.1 ≤ k := by have := Finset.mem_antidiagonal.1 ha; omega
    have ha2 : a.2 ≤ k := by have := Finset.mem_antidiagonal.1 ha; omega
    rw [coeff_trunc_eval_X_eq_of_le ha1, coeff_trunc_eval_X_eq_of_le ha2,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  map_zero' := by
    ext k
    simp [PowerSeries.coeff_mk]
  map_add' G₁ G₂ := by
    ext k
    simp [PowerSeries.coeff_mk, map_add]

/-- The `k`-th coefficient of `evalDiag G` is `∑ i ≤ k, coeff (k - i) (coeff i G)`. -/
theorem coeff_evalDiag (G : PowerSeries (PowerSeries R)) (k : ℕ) :
    PowerSeries.coeff k (evalDiag G) =
      ∑ i ∈ Finset.range (k + 1),
        PowerSeries.coeff (k - i) (PowerSeries.coeff i G) := by
  dsimp [evalDiag]
  rw [PowerSeries.coeff_mk]
  rw [Polynomial.eval_eq_sum_range' (PowerSeries.natDegree_trunc_lt G k), map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [PowerSeries.coeff_trunc, ite_eq_left hi, mul_comm,
    PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_of_lt_succ hi)]

/-- Specialization `PowerSeries (PowerSeries R) →+* PowerSeries R` sending `(S, T') ↦ (h(T), T)`
for any `h` with zero constant coefficient. -/
noncomputable def collapse {h : PowerSeries R} (hh0 : h.constantCoeff = 0) :
    PowerSeries (PowerSeries R) →+* PowerSeries R :=
  evalDiag.comp
    (PowerSeries.map (PowerSeries.substAlgHom (.of_constantCoeff_zero hh0)).toRingHom)

/-- Coefficient formula for `collapse hh0 G` in terms of `h`-substitutions of coefficients. -/
theorem coeff_collapse {h : PowerSeries R} (hh0 : h.constantCoeff = 0)
    (G : PowerSeries (PowerSeries R)) (k : ℕ) :
    PowerSeries.coeff k (collapse hh0 G) =
      ∑ i ∈ Finset.range (k + 1),
        PowerSeries.coeff (k - i) ((PowerSeries.coeff i G).subst h) := by
  change PowerSeries.coeff k (evalDiag _) = _
  rw [coeff_evalDiag]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_map]
  change PowerSeries.coeff (k - i)
      ((PowerSeries.substAlgHom (.of_constantCoeff_zero hh0)) (PowerSeries.coeff i G)) = _
  rw [PowerSeries.coe_substAlgHom]

/-- Collapsing the coefficientwise image of `g` under `C` recovers `g`. -/
@[simp]
theorem collapse_map_C {h : PowerSeries R} (hh0 : h.constantCoeff = 0) (g : PowerSeries R) :
    collapse hh0 (PowerSeries.map PowerSeries.C g) = g := by
  ext k
  rw [coeff_collapse]
  have hsum : ∀ i ∈ Finset.range (k + 1),
      PowerSeries.coeff (k - i)
        ((PowerSeries.coeff i (PowerSeries.map PowerSeries.C g)).subst h) =
      if i = k then PowerSeries.coeff k g else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [PowerSeries.coeff_map, PowerSeries.subst_C]
    change PowerSeries.coeff (k - i) (PowerSeries.C (PowerSeries.coeff i g)) = _
    split_ifs with hik
    · subst hik
      simp
    · rw [PowerSeries.coeff_C, ite_eq_right_iff]
      intro h0
      omega
  rw [Finset.sum_congr rfl hsum]
  simp

/-- Collapsing the constant series `C a` evaluates `a` at `h`. -/
@[simp]
theorem collapse_C {h : PowerSeries R} (hh0 : h.constantCoeff = 0) (a : PowerSeries R) :
    collapse hh0 (PowerSeries.C a) = a.subst h := by
  ext k
  rw [coeff_collapse, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0
    simp [PowerSeries.coeff_C, hi0]
  · intro hk
    simp at hk

/-- Collapsing the outer indeterminate `X` gives `PowerSeries.X`. -/
@[simp]
theorem collapse_X {h : PowerSeries R} (hh0 : h.constantCoeff = 0) :
    collapse hh0 (PowerSeries.X : PowerSeries (PowerSeries R)) = PowerSeries.X := by
  ext k
  rw [coeff_collapse]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      PowerSeries.coeff (k - i) ((PowerSeries.coeff i (PowerSeries.X :
        PowerSeries (PowerSeries R))).subst h) =
      if i = 1 then PowerSeries.coeff (k - 1) 1 else 0 := by
    intro i _
    rw [PowerSeries.coeff_X]
    split_ifs with hi1
    · subst hi1
      rw [PowerSeries.subst_one]
    · rw [PowerSeries.subst_zero, map_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : 1 ≤ k
  · have h1 : (1 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
    rw [Finset.sum_ite_eq', ite_eq_left h1, PowerSeries.coeff_one, PowerSeries.coeff_X]
    split_ifs <;> first | rfl | omega
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [PowerSeries.coeff_X]

/-- Collapsing a polynomial `P ∈ R⟦S⟧[T']` evaluates its coefficients at `h` and `T'` at `T`. -/
theorem collapse_coe_polynomial {h : PowerSeries R} (hh0 : h.constantCoeff = 0)
    (P : Polynomial (PowerSeries R)) :
    collapse hh0 (P : PowerSeries (PowerSeries R)) =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).subst h * PowerSeries.X ^ i := by
  conv_lhs => rw [P.as_sum_range, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow,
    collapse_C, collapse_X]

end Collapse

/-! ### 2. Substitution subalgebra and Weierstrass-free basis -/

section SubstBasis

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

private theorem residue_map_subst_X_pow (a : PowerSeries A) {q : ℕ} (_hq : 0 < q)
    {h : PowerSeries A} (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q) :
    PowerSeries.map (IsLocalRing.residue A) (a.subst h) =
      (PowerSeries.map (IsLocalRing.residue A) a).subst (PowerSeries.X ^ q) := by
  change (MvPowerSeries.map (IsLocalRing.residue A)) (a.subst h) = _
  rw [PowerSeries.map_subst (.of_constantCoeff_zero hh0)]
  have hmap : (MvPowerSeries.map (IsLocalRing.residue A)) h =
      (PowerSeries.X ^ q : PowerSeries (ResidueField A)) := hhmod
  rw [hmap]

private theorem coeff_subst_X_pow_mul_X_pow_mod {k : Type*} [CommRing k]
    (b : PowerSeries k) {q : ℕ} (hq : 0 < q) (i j : Fin q) (m : ℕ) :
    PowerSeries.coeff (q * m + i) (b.subst (PowerSeries.X ^ q) * PowerSeries.X ^ (j : ℕ)) =
      if i = j then PowerSeries.coeff m b else 0 := by
  have hdiv : ∀ (p : PowerSeries k) (d : ℕ),
      PowerSeries.coeff d (p.subst (PowerSeries.X ^ q)) =
        if q ∣ d then PowerSeries.coeff (d / q) p else 0 := by
    intro p d
    rw [PowerSeries.coeff_subst_eq_sum_range (f := p) (g := PowerSeries.X ^ q)
      (by simp [hq.ne']) d]
    have hpow : ∀ n : ℕ, (PowerSeries.X ^ q : PowerSeries k) ^ n = PowerSeries.X ^ (q * n) :=
      fun n ↦ by rw [← pow_mul]
    simp_rw [hpow, PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with hd
    · obtain ⟨t, rfl⟩ := hd
      have hqt : q * t / q = t := Nat.mul_div_right t hq
      have hle : t < q * t + 1 := by
        nlinarith [Nat.succ_le_of_lt hq]
      rw [hqt, Finset.sum_eq_single t]
      · simp
      · intro n _ hnt
        rw [ite_eq_right_iff]
        intro hqn
        exact False.elim (hnt (Nat.eq_of_mul_eq_mul_left hq hqn).symm)
      · intro ht
        exact False.elim (ht (Finset.mem_range.2 hle))
    · rw [Finset.sum_eq_zero]
      intro n _
      rw [ite_eq_right_iff]
      intro hqn
      exact False.elim (hd ⟨n, hqn⟩)
  by_cases hlt : (j : ℕ) ≤ q * m + i
  · rw [mul_comm _ (PowerSeries.X ^ (j : ℕ)), PowerSeries.coeff_X_pow_mul', ite_eq_left hlt]
    by_cases hij : i = j
    · subst hij
      have hsub : q * m + (i : ℕ) - (i : ℕ) = q * m := by omega
      rw [ite_eq_left rfl, hsub, hdiv, ite_eq_left (dvd_mul_right q m),
        Nat.mul_div_right m hq]
    · rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hij h)), hdiv, ite_eq_right_iff]
      intro hdvd
      exfalso
      have hdiff : ((q * m + (i : ℕ) - (j : ℕ) : ℕ) : ℤ) - (q * m : ℤ) = (i : ℤ) - (j : ℤ) := by
        rw [Int.natCast_sub hlt]
        omega
      have hqd : (q : ℤ) ∣ (i : ℤ) - (j : ℤ) := by
        rw [← hdiff]
        exact dvd_sub (Int.natCast_dvd_natCast.2 hdvd) (dvd_mul_right _ _)
      obtain ⟨c, hc⟩ := hqd
      have hlt_neg : -(q : ℤ) < (i : ℤ) - (j : ℤ) := by omega
      have hlt_pos : (i : ℤ) - (j : ℤ) < (q : ℤ) := by omega
      have hc0 : c = 0 := by
        rcases le_or_gt c 0 with hc_le | hc_gt
        · rcases eq_or_lt_of_le hc_le with rfl | hc_lt
          · rfl
          · have : c ≤ -1 := by omega
            nlinarith
        · have : 1 ≤ c := by omega
          nlinarith
      rw [hc0, mul_zero] at hc
      exact hij (Fin.ext (by omega))
  · have hij : i ≠ j := fun h ↦ hlt (by subst h; omega)
    rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hij h)),
      mul_comm _ (PowerSeries.X ^ (j : ℕ)), PowerSeries.coeff_X_pow_mul',
      ite_eq_right_iff]
    intro hle
    exact False.elim (hlt hle)

/-- The `A`-subalgebra `A⟦h(T)⟧` inside `A⟦T⟧`. -/
@[expose] noncomputable def substSubalgebra (h : PowerSeries A) (hh0 : h.constantCoeff = 0) :
    Subalgebra A (PowerSeries A) :=
  (PowerSeries.substAlgHom (.of_constantCoeff_zero hh0)).range

/-- Isomorphism `A⟦S⟧ ≃ₐ[A] A⟦h(T)⟧` when `h ≠ 0`. -/
noncomputable def substSubalgebraEquiv {q : ℕ} (_hq : 0 < q) {h : PowerSeries A}
    (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q) :
    PowerSeries A ≃ₐ[A] substSubalgebra h hh0 :=
  AlgEquiv.ofInjective (PowerSeries.substAlgHom (.of_constantCoeff_zero hh0)) <| by
    have hne : h ≠ 0 := by
      intro h0
      have hmap := congrArg (PowerSeries.map (IsLocalRing.residue A)) h0
      rw [hhmod, map_zero] at hmap
      have hcoeff : PowerSeries.coeff q (PowerSeries.X ^ q : PowerSeries (ResidueField A)) =
          0 := by
        rw [hmap, map_zero]
      simp at hcoeff
    exact PowerSeries.substAlgHom_injective (.of_constantCoeff_zero hh0) hne

/-- Coercion of `substSubalgebraEquiv hq hh0 hhmod a` back to `PowerSeries A` is `a.subst h`. -/
@[simp]
theorem substSubalgebraEquiv_apply {q : ℕ} (hq : 0 < q) {h : PowerSeries A}
    (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q)
    (a : PowerSeries A) :
    ((substSubalgebraEquiv hq hh0 hhmod a : substSubalgebra h hh0) : PowerSeries A) =
      a.subst h := by
  change ((AlgEquiv.ofInjective (PowerSeries.substAlgHom (.of_constantCoeff_zero hh0)) _ a :
    substSubalgebra h hh0) : PowerSeries A) = _
  rw [AlgEquiv.ofInjective_apply, PowerSeries.coe_substAlgHom]

/-- The monomials `{1, T, ..., T^{q-1}}` are linearly independent over `A⟦h(T)⟧`. -/
theorem linearIndependent_substBasis {q : ℕ} (hq : 0 < q) {h : PowerSeries A}
    (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q) :
    LinearIndependent (substSubalgebra h hh0)
      (fun i : Fin q ↦ (PowerSeries.X ^ (i : ℕ) : PowerSeries A)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have ha_ex : ∀ j : Fin q, ∃ a : PowerSeries A, a.subst h = (c j : PowerSeries A) := fun j ↦ by
    obtain ⟨a, ha⟩ := (c j).2
    refine ⟨a, ?_⟩
    simpa [PowerSeries.coe_substAlgHom] using ha
  choose a ha using ha_ex
  have hsum : ∑ j : Fin q, (a j).subst h * PowerSeries.X ^ (j : ℕ) = 0 := by
    simpa [← ha, Algebra.smul_def] using hc
  have hmod_zero : ∀ (b : Fin q → PowerSeries A),
      ∑ j : Fin q, (b j).subst h * PowerSeries.X ^ (j : ℕ) = 0 →
      ∀ j : Fin q, PowerSeries.map (IsLocalRing.residue A) (b j) = 0 := by
    intro b hb j
    ext m
    have hmap := congrArg (PowerSeries.coeff (q * m + j))
      (congrArg (PowerSeries.map (IsLocalRing.residue A)) hb)
    simp only [map_zero, map_sum, map_mul, map_pow, PowerSeries.map_X] at hmap
    have hterm : ∀ k ∈ Finset.univ, PowerSeries.coeff (q * m + j)
        ((PowerSeries.map (IsLocalRing.residue A)) ((b k).subst h) *
          PowerSeries.X ^ (k : ℕ)) =
        if j = k then PowerSeries.coeff m (PowerSeries.map (IsLocalRing.residue A) (b j))
        else 0 := by
      intro k _
      rw [residue_map_subst_X_pow (b k) hq hh0 hhmod]
      have := coeff_subst_X_pow_mul_X_pow_mod
        (PowerSeries.map (IsLocalRing.residue A) (b k)) hq j k m
      rw [this]
      split_ifs with hjk
      · subst hjk; rfl
      · rfl
    rw [Finset.sum_congr rfl hterm] at hmap
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hmap
    exact hmap
  by_contra hne
  have hnz : ∃ j : Fin q, a j ≠ 0 := by
    refine ⟨i, fun hai ↦ hne ?_⟩
    apply Subtype.ext
    rw [← ha i, hai, PowerSeries.subst_zero]
    rfl
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hex_nat : ∃ n : ℕ, ∃ j : Fin q, a j ≠ 0 ∧ (a j).muInvariant = n := by
    obtain ⟨j, hj⟩ := hnz
    obtain ⟨m, _, hm, _, _⟩ := PowerSeries.exists_eq_C_pow_mul hϖ hj
    exact ⟨m, j, hj, hm⟩
  classical
  let m₀ := Nat.find hex_nat
  obtain ⟨j₀, hj₀_ne, hj₀_mu⟩ := Nat.find_spec hex_nat
  have hle_mu : ∀ j : Fin q, (m₀ : ℕ∞) ≤ (a j).muInvariant := by
    intro j
    by_cases hj0 : a j = 0
    · simp [hj0]
    · obtain ⟨mj, _, hmj, _, _⟩ := PowerSeries.exists_eq_C_pow_mul hϖ hj0
      rw [hmj]
      exact Nat.cast_le.2 (Nat.find_min' hex_nat ⟨j, hj0, hmj⟩)
  have hdvd : ∀ j : Fin q, PowerSeries.C (ϖ ^ m₀) ∣ a j := fun j ↦
    (PowerSeries.C_pow_dvd_iff_le_muInvariant hϖ).2 (hle_mu j)
  choose b hb using hdvd
  have hsubst_b : ∀ j : Fin q, (a j).subst h = PowerSeries.C (ϖ ^ m₀) * (b j).subst h := by
    intro j
    rw [hb j, PowerSeries.subst_mul (.of_constantCoeff_zero hh0), PowerSeries.subst_C]
    rfl
  have hsum_b : PowerSeries.C (ϖ ^ m₀) * ∑ j : Fin q, (b j).subst h * PowerSeries.X ^ (j : ℕ) =
      0 := by
    rw [Finset.mul_sum]
    simpa only [← mul_assoc, ← hsubst_b] using hsum
  have hC_ne : (PowerSeries.C (ϖ ^ m₀) : PowerSeries A) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    simp only [PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_zero,
      pow_eq_zero_iff'] at this
    exact hϖ.ne_zero this.1
  have hsum_b0 : ∑ j : Fin q, (b j).subst h * PowerSeries.X ^ (j : ℕ) = 0 :=
    (mul_eq_zero.1 hsum_b).resolve_left hC_ne
  have hbmod := hmod_zero b hsum_b0 j₀
  have hmu0 : (b j₀).muInvariant = 0 := by
    have hmul_mu := PowerSeries.muInvariant_C_mul (ϖ ^ m₀) (b j₀)
    have hadd1 : IsDiscreteValuationRing.addVal A ϖ = 1 :=
      TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible.2 hϖ
    have haddp : IsDiscreteValuationRing.addVal A (ϖ ^ m₀) = (m₀ : ℕ∞) := by
      rw [IsDiscreteValuationRing.addVal_pow, hadd1, nsmul_one]
    have hne_top : (b j₀).muInvariant ≠ ⊤ := by
      intro htop
      rw [PowerSeries.muInvariant_eq_top_iff] at htop
      apply hj₀_ne
      rw [hb j₀, htop, mul_zero]
    lift (b j₀).muInvariant to ℕ using hne_top with k hk
    rw [← hb j₀, hj₀_mu, haddp, ← Nat.cast_add] at hmul_mu
    have hk0 : k = 0 := by
      have heq := Nat.cast_injective (R := ℕ∞) hmul_mu
      omega
    exact congrArg ((↑) : ℕ → ℕ∞) hk0
  have hmap_ne := (PowerSeries.muInvariant_eq_zero_iff (f := b j₀)).1 hmu0
  exact hmap_ne hbmod

end SubstBasis

section SubstSpan

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- The monomials `{1, T, ..., T^{q-1}}` span `A⟦T⟧` over `A⟦h(T)⟧` when `A` is complete. -/
theorem span_substBasis {q : ℕ} (_hq : 0 < q) {h : PowerSeries A}
    (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q) :
    Submodule.span (substSubalgebra h hh0)
      (Set.range fun i : Fin q ↦ (PowerSeries.X ^ (i : ℕ) : PowerSeries A)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  let R := PowerSeries A
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal R) R := PowerSeries.isAdicComplete_maximalIdeal
  let D : PowerSeries R := PowerSeries.map PowerSeries.C h - PowerSeries.C PowerSeries.X
  let ψ : A →+* IsLocalRing.ResidueField R := (IsLocalRing.residue R).comp PowerSeries.C
  have hker : ∀ a ∈ IsLocalRing.maximalIdeal A, ψ a = 0 := by
    intro a ha
    rw [IsLocalRing.mem_maximalIdeal] at ha
    have hnu : ¬IsUnit (PowerSeries.C a : R) := by
      intro hu
      rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C] at hu
      exact ha hu
    have hmem : (PowerSeries.C a : R) ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.mem_maximalIdeal _).2 hnu
    exact (IsLocalRing.residue_eq_zero_iff _).2 hmem
  let ι : IsLocalRing.ResidueField A →+* IsLocalRing.ResidueField R :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal A) ψ hker
  have hι_comp : ι.comp (IsLocalRing.residue A) = ψ :=
    Ideal.Quotient.lift_comp_mk _ _ _
  have hX_res : IsLocalRing.residue R (PowerSeries.X : R) = 0 := by
    refine (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 ?_)
    change ¬IsUnit (PowerSeries.X : R)
    intro hu
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X] at hu
    exact not_isUnit_zero hu
  have hD_res : PowerSeries.map (IsLocalRing.residue R) D =
      (PowerSeries.X ^ q : PowerSeries (IsLocalRing.ResidueField R)) := by
    ext k
    rw [PowerSeries.coeff_map, map_sub, PowerSeries.coeff_map]
    have hCk : PowerSeries.coeff k (PowerSeries.C (PowerSeries.X : R)) =
        if k = 0 then (PowerSeries.X : R) else 0 := PowerSeries.coeff_C k _
    rw [hCk]
    have hCres : IsLocalRing.residue R (if k = 0 then (PowerSeries.X : R) else 0) = 0 := by
      split_ifs <;> simp [hX_res]
    rw [map_sub, hCres, sub_zero]
    change ψ (PowerSeries.coeff k h) = _
    rw [← hι_comp, RingHom.comp_apply, ← PowerSeries.coeff_map, hhmod]
    simp [PowerSeries.coeff_X_pow]
  have hD_ne : PowerSeries.map (IsLocalRing.residue R) D ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff q) h0
    rw [hD_res, PowerSeries.coeff_X_pow, ite_eq_left rfl, map_zero] at hc
    exact one_ne_zero hc
  have hord : (PowerSeries.map (IsLocalRing.residue R) D).order.toNat = q := by
    rw [hD_res, PowerSeries.order_X_pow]
    simp
  have heq := PowerSeries.eq_mul_weierstrassDiv_add_weierstrassMod
    (PowerSeries.map PowerSeries.C g) hD_ne
  let P : Polynomial R := PowerSeries.map PowerSeries.C g %ʷ D
  have hdeg : P.degree < q := by
    have hlt := PowerSeries.degree_weierstrassMod_lt (PowerSeries.map PowerSeries.C g) D
    rw [hord] at hlt
    exact hlt
  have hcolD : collapse hh0 D = 0 := by
    dsimp [D]
    rw [map_sub, collapse_map_C, collapse_C, PowerSeries.subst_X (.of_constantCoeff_zero hh0),
      sub_self]
  have hg_col := congrArg (collapse hh0) heq
  rw [map_add, map_mul, collapse_map_C, hcolD, zero_mul, zero_add,
    collapse_coe_polynomial] at hg_col
  have hcoeff_zero : ∀ m : ℕ, q ≤ m → P.coeff m = 0 :=
    (Polynomial.degree_lt_iff_coeff_zero P q).1 hdeg
  let N := max (P.natDegree + 1) q
  have hsum1 : ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).subst h * PowerSeries.X ^ i =
      ∑ i ∈ Finset.range N, (P.coeff i).subst h * PowerSeries.X ^ i := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun m hm hnm ↦ ?_
    rw [Finset.mem_range, not_lt] at hnm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), PowerSeries.subst_zero, zero_mul]
  have hsum2 : ∑ i : Fin q, (P.coeff i).subst h * PowerSeries.X ^ (i : ℕ) =
      ∑ i ∈ Finset.range N, (P.coeff i).subst h * PowerSeries.X ^ i := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (P.coeff i).subst h * PowerSeries.X ^ i) q]
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun m hm hnm ↦ ?_
    rw [Finset.mem_range, not_lt] at hnm
    rw [hcoeff_zero m hnm, PowerSeries.subst_zero, zero_mul]
  have hg_eq : g = ∑ i : Fin q,
      (⟨(P.coeff i).subst h, (P.coeff i), by simp [PowerSeries.coe_substAlgHom]⟩ :
        substSubalgebra h hh0) • (PowerSeries.X ^ (i : ℕ) : PowerSeries A) := by
    rw [hg_col, hsum1, ← hsum2]
    rfl
  rw [hg_eq]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨i, rfl⟩

/-- Free `A⟦h(T)⟧`-module basis `{1, T, ..., T^{q-1}}` of `A⟦T⟧`. -/
@[expose] noncomputable def substBasis {q : ℕ} (hq : 0 < q) {h : PowerSeries A}
    (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q) :
    Module.Basis (Fin q) (substSubalgebra h hh0) (PowerSeries A) :=
  Module.Basis.mk (linearIndependent_substBasis hq hh0 hhmod)
    (le_of_eq (span_substBasis hq hh0 hhmod).symm)

/-- The `i`-th element of `substBasis` is `X ^ (i : ℕ)`. -/
@[simp]
theorem substBasis_apply {q : ℕ} (hq : 0 < q) {h : PowerSeries A}
    (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q) (i : Fin q) :
    substBasis hq hh0 hhmod i = (PowerSeries.X ^ (i : ℕ) : PowerSeries A) := by
  simp [substBasis]

end SubstSpan

/-! ### 3. Norm operator and residue Frobenius law -/

section SubstNorm

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- The norm operator `N_h : A⟦T⟧ →* A⟦S⟧` identified back inside `A⟦T⟧` along `S ↦ h(T)`. -/
@[expose] noncomputable def substNorm {q : ℕ} (hq : 0 < q) {h : PowerSeries A}
    (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q) :
    PowerSeries A →* PowerSeries A where
  toFun g :=
    let _ : Module.Finite (substSubalgebra h hh0) (PowerSeries A) :=
      Module.Finite.of_basis (substBasis hq hh0 hhmod)
    (substSubalgebraEquiv hq hh0 hhmod).symm
      (Algebra.norm (substSubalgebra h hh0) g)
  map_one' := by simp
  map_mul' g₁ g₂ := by simp [map_mul]

/-- Substituting `h` into `substNorm hq hh0 hhmod g` equals the `A⟦h(T)⟧`-algebra norm of `g`. -/
@[simp]
theorem substNorm_subst {q : ℕ} (hq : 0 < q) {h : PowerSeries A}
    (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q)
    (g : PowerSeries A) :
    (substNorm hq hh0 hhmod g).subst h =
      (Algebra.norm (substSubalgebra h hh0) g : PowerSeries A) := by
  rw [← substSubalgebraEquiv_apply hq hh0 hhmod]
  exact congrArg Subtype.val ((substSubalgebraEquiv hq hh0 hhmod).apply_symm_apply _)

/-- The norm operator satisfies `N_h(a(h(T))) = a(T)^q`. -/
@[simp]
theorem substNorm_subst_apply {q : ℕ} (hq : 0 < q) {h : PowerSeries A}
    (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q)
    (a : PowerSeries A) :
    substNorm hq hh0 hhmod (a.subst h) = a ^ q := by
  have heq : a.subst h = algebraMap (substSubalgebra h hh0) (PowerSeries A)
      (substSubalgebraEquiv hq hh0 hhmod a) :=
    (substSubalgebraEquiv_apply hq hh0 hhmod a).symm
  dsimp [substNorm]
  rw [heq, Algebra.norm_algebraMap_of_basis (substBasis hq hh0 hhmod), Fintype.card_fin,
    map_pow, AlgEquiv.symm_apply_apply]

/-- On constant series, `substNorm` raises the scalar to the `q`-th power. -/
@[simp]
theorem substNorm_C {q : ℕ} (hq : 0 < q) {h : PowerSeries A}
    (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q) (a : A) :
    substNorm hq hh0 hhmod (PowerSeries.C a) = PowerSeries.C (a ^ q) := by
  have hc : (PowerSeries.C a : PowerSeries A) = (PowerSeries.C a).subst h := by
    rw [PowerSeries.subst_C]
    rfl
  rw [hc, substNorm_subst_apply, ← map_pow]

private noncomputable def resSubstSubalgebra (k : Type*) [CommRing k] (q : ℕ) (hq : 0 < q) :
    Subalgebra k (PowerSeries k) :=
  (PowerSeries.substAlgHom (PowerSeries.HasSubst.X_pow hq.ne')).range

private noncomputable def resSubstSubalgebraEquiv (k : Type*) [CommRing k] [IsDomain k]
    (q : ℕ) (hq : 0 < q) : PowerSeries k ≃ₐ[k] resSubstSubalgebra k q hq :=
  AlgEquiv.ofInjective (PowerSeries.substAlgHom (PowerSeries.HasSubst.X_pow hq.ne')) <| by
    have hne : (PowerSeries.X ^ q : PowerSeries k) ≠ 0 := by
      intro h0
      have hc := congrArg (PowerSeries.coeff q) h0
      simp at hc
    exact PowerSeries.substAlgHom_injective _ hne

private theorem resSubstSubalgebraEquiv_apply (k : Type*) [CommRing k] [IsDomain k]
    (q : ℕ) (hq : 0 < q) (a : PowerSeries k) :
    ((resSubstSubalgebraEquiv k q hq a : resSubstSubalgebra k q hq) : PowerSeries k) =
      a.subst (PowerSeries.X ^ q) := by
  change ((AlgEquiv.ofInjective _ _ a : resSubstSubalgebra k q hq) : PowerSeries k) = _
  rw [AlgEquiv.ofInjective_apply, PowerSeries.coe_substAlgHom]

private noncomputable def resSubstBasis (k : Type*) [CommRing k]
    (q : ℕ) (hq : 0 < q) :
    Module.Basis (Fin q) (resSubstSubalgebra k q hq) (PowerSeries k) := by
  refine Module.Basis.mk (v := fun i : Fin q ↦ (PowerSeries.X ^ (i : ℕ) : PowerSeries k)) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have ha_ex : ∀ j : Fin q, ∃ a : PowerSeries k,
        a.subst (PowerSeries.X ^ q : PowerSeries k) = (c j : PowerSeries k) := fun j ↦ by
      obtain ⟨a, ha⟩ := (c j).2
      refine ⟨a, ?_⟩
      simpa [PowerSeries.coe_substAlgHom] using ha
    choose a ha using ha_ex
    have hsum : ∑ j : Fin q,
        (a j).subst (PowerSeries.X ^ q : PowerSeries k) *
          (PowerSeries.X ^ (j : ℕ) : PowerSeries k) = 0 := by
      rw [← hc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (a j).subst (PowerSeries.X ^ q : PowerSeries k) *
          (PowerSeries.X ^ (j : ℕ) : PowerSeries k) =
        (c j : PowerSeries k) * (PowerSeries.X ^ (j : ℕ) : PowerSeries k)
      rw [ha j]
    have hai : a i = 0 := by
      ext m
      have hmap := congrArg (PowerSeries.coeff (q * m + i)) hsum
      rw [map_zero, map_sum] at hmap
      have hterm : ∀ j ∈ Finset.univ, PowerSeries.coeff (q * m + i)
          ((a j).subst (PowerSeries.X ^ q : PowerSeries k) *
            (PowerSeries.X ^ (j : ℕ) : PowerSeries k)) =
          if i = j then PowerSeries.coeff m (a i) else 0 := by
        intro j _
        rw [coeff_subst_X_pow_mul_X_pow_mod (a j) hq i j m]
        split_ifs with hij
        · subst hij; rfl
        · rfl
      rw [Finset.sum_congr rfl hterm] at hmap
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hmap
      exact hmap
    apply Subtype.ext
    rw [← ha i, hai, PowerSeries.subst_zero]
    rfl
  · rw [top_le_iff]
    refine eq_top_iff.2 fun g _ ↦ ?_
    let c : Fin q → PowerSeries k := fun i ↦
      PowerSeries.mk fun m ↦ PowerSeries.coeff (q * m + i) g
    let sc : Fin q → resSubstSubalgebra k q hq := fun i ↦
      ⟨(c i).subst (PowerSeries.X ^ q : PowerSeries k), c i,
        by simp [PowerSeries.coe_substAlgHom]⟩
    have hdecomp : g = ∑ i : Fin q, sc i • (PowerSeries.X ^ (i : ℕ) : PowerSeries k) := by
      ext d
      rw [map_sum]
      have hdiv_d : d = q * (d / q) + d % q := (Nat.div_add_mod d q).symm
      let i₀ : Fin q := ⟨d % q, Nat.mod_lt d hq⟩
      have hterm : ∀ j ∈ Finset.univ, PowerSeries.coeff d
          (sc j • (PowerSeries.X ^ (j : ℕ) : PowerSeries k)) =
          if i₀ = j then PowerSeries.coeff d g else 0 := by
        intro j _
        rw [Algebra.smul_def]
        change PowerSeries.coeff d
          ((c j).subst (PowerSeries.X ^ q : PowerSeries k) * PowerSeries.X ^ (j : ℕ)) = _
        conv_lhs => rw [hdiv_d]
        change PowerSeries.coeff (q * (d / q) + (i₀ : ℕ))
          ((c j).subst (PowerSeries.X ^ q) * PowerSeries.X ^ (j : ℕ)) = _
        rw [coeff_subst_X_pow_mul_X_pow_mod (c j) hq i₀ j (d / q)]
        split_ifs with hij
        · subst hij
          simp only [c, PowerSeries.coeff_mk, i₀]
          rw [← hdiv_d]
        · rfl
      rw [Finset.sum_congr rfl hterm]
      simp
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (sc i) (Submodule.subset_span ⟨i, rfl⟩)

private theorem charP_powerSeries (k : Type*) [CommRing k] (p : ℕ) [CharP k p] :
    CharP (PowerSeries k) p := by
  refine ⟨fun n ↦ ?_⟩
  rw [← map_natCast (PowerSeries.C : k →+* PowerSeries k)]
  constructor
  · intro h
    have hc := congrArg PowerSeries.constantCoeff h
    rw [PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_zero] at hc
    exact (CharP.cast_eq_zero_iff k p n).1 hc
  · intro hd
    rw [(CharP.cast_eq_zero_iff k p n).2 hd, map_zero]

private theorem pow_prime_eq_subst_X_pow {k : Type*} [CommRing k] {p : ℕ}
    (hp : p.Prime) [CharP k p] (u : PowerSeries k) :
    u ^ p = (PowerSeries.mk fun n ↦ (PowerSeries.coeff n u) ^ p).subst (PowerSeries.X ^ p) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP (PowerSeries k) p := charP_powerSeries k p
  ext m
  let P : Polynomial k := PowerSeries.trunc (m + 1) u
  have hdvd : PowerSeries.X ^ (m + 1) ∣ u - (P : PowerSeries k) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hd, sub_self]
  obtain ⟨v, hv⟩ := hdvd
  have hu_eq : u = (P : PowerSeries k) + PowerSeries.X ^ (m + 1) * v := eq_add_of_sub_eq' hv
  have hup : u ^ p = (P : PowerSeries k) ^ p + PowerSeries.X ^ ((m + 1) * p) * v ^ p := by
    rw [hu_eq, add_pow_char, mul_pow, ← pow_mul]
  have hv_zero : PowerSeries.coeff m (PowerSeries.X ^ ((m + 1) * p) * v ^ p) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right_iff]
    intro hle
    exact absurd hle (by nlinarith [hp.pos])
  have hLHS : PowerSeries.coeff m (u ^ p) = (P ^ p).coeff m := by
    rw [hup, map_add, hv_zero, add_zero, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  have hP_sum : P ^ p = ∑ i ∈ Finset.range (P.natDegree + 1),
      Polynomial.C ((P.coeff i) ^ p) * Polynomial.X ^ (i * p) := by
    conv_lhs => rw [P.as_sum_range]
    have hsum_pow : ∀ (s : Finset ℕ) (f : ℕ → Polynomial k),
        (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [zero_pow hp.ne_zero]
      | @insert i s hi ih => rw [Finset.sum_insert hi, add_pow_char, ih, Finset.sum_insert hi]
    rw [hsum_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← Polynomial.C_pow, ← pow_mul]
  have hP_coeff : (P ^ p).coeff m =
      if p ∣ m then (PowerSeries.coeff (m / p) u) ^ p else 0 := by
    rw [hP_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (P.natDegree + 1),
        (Polynomial.C ((P.coeff i) ^ p) * Polynomial.X ^ (i * p)).coeff m =
        if m = i * p then (P.coeff i) ^ p else 0 := by
      intro i _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hd
    · obtain ⟨t, rfl⟩ := hd
      have htp : p * t = t * p := mul_comm p t
      have hdiv : p * t / p = t := Nat.mul_div_right t hp.pos
      have htm : t < p * t + 1 := by nlinarith [hp.pos]
      rw [hdiv]
      by_cases ht : t < P.natDegree + 1
      · have heq : Finset.sum (Finset.range (P.natDegree + 1))
            (fun i ↦ if p * t = i * p then (P.coeff i) ^ p else 0) =
            (P.coeff t) ^ p := by
          rw [Finset.sum_eq_single t]
          · simp [htp]
          · intro i _ hit
            rw [ite_eq_right_iff]
            intro heq
            exact absurd (Nat.eq_of_mul_eq_mul_right hp.pos (htp.symm.trans heq).symm) hit
          · intro hnt
            exact absurd (Finset.mem_range.2 ht) hnt
        rw [heq, PowerSeries.coeff_trunc, ite_eq_left htm]
      · have hc0 : P.coeff t = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hu0 : PowerSeries.coeff t u = 0 := by
          simpa [P, PowerSeries.coeff_trunc, htm] using hc0
        rw [hu0, zero_pow hp.ne_zero, Finset.sum_eq_zero]
        intro i hi
        rw [ite_eq_right_iff]
        intro heq
        have hit : t = i := Nat.eq_of_mul_eq_mul_right hp.pos (htp.symm.trans heq)
        subst hit
        exact absurd (Finset.mem_range.1 hi) ht
    · rw [Finset.sum_eq_zero]
      intro i _
      rw [ite_eq_right_iff]
      intro heq
      exact absurd ⟨i, heq.trans (mul_comm i p)⟩ hd
  have hRHS := coeff_subst_X_pow_mul_X_pow_mod
    (PowerSeries.mk fun n ↦ (PowerSeries.coeff n u) ^ p) hp.pos
    ⟨m % p, Nat.mod_lt m hp.pos⟩ 0 (m / p)
  have hdiv_m : p * (m / p) + m % p = m := Nat.div_add_mod m p
  have hm_eq : (if p ∣ m then (PowerSeries.coeff (m / p) u) ^ p else 0) =
      PowerSeries.coeff m
        ((PowerSeries.mk fun n ↦ (PowerSeries.coeff n u) ^ p).subst (PowerSeries.X ^ p)) := by
    conv_rhs => rw [← hdiv_m]
    simpa [PowerSeries.coeff_mk, Nat.dvd_iff_mod_eq_zero, Fin.ext_iff] using hRHS.symm
  rw [hLHS, hP_coeff, hm_eq]

private theorem pow_prime_pow_eq_subst_X_pow {k : Type*} [CommRing k] {p : ℕ}
    (hp : p.Prime) [CharP k p] (r : ℕ) (u : PowerSeries k) :
    u ^ (p ^ r) =
      (PowerSeries.mk fun n ↦ (PowerSeries.coeff n u) ^ (p ^ r)).subst
        (PowerSeries.X ^ (p ^ r)) := by
  induction r with
  | zero =>
    simp only [pow_zero, pow_one]
    have hmk : (PowerSeries.mk fun n ↦ PowerSeries.coeff n u) = u := by
      ext n
      simp
    rw [hmk]
    ext n
    rw [PowerSeries.coeff_subst_eq_sum_range (f := u) (g := PowerSeries.X)
      PowerSeries.constantCoeff_X n]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i u • PowerSeries.coeff n ((PowerSeries.X : PowerSeries k) ^ i) =
        if n = i then PowerSeries.coeff n u else 0 := by
      intro i _
      rw [PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs with hni
      · subst hni; rfl
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_self n))]
  | succ r ih =>
    rw [pow_succ, pow_mul, ih]
    let v : PowerSeries k := PowerSeries.mk fun n ↦ (PowerSeries.coeff n u) ^ (p ^ r)
    have hsub : PowerSeries.HasSubst (PowerSeries.X ^ (p ^ r) : PowerSeries k) :=
      PowerSeries.HasSubst.X_pow (pow_ne_zero r hp.ne_zero)
    have hv_pow : (v.subst (PowerSeries.X ^ (p ^ r) : PowerSeries k)) ^ p =
        (v ^ p).subst (PowerSeries.X ^ (p ^ r) : PowerSeries k) := by
      rw [← PowerSeries.coe_substAlgHom hsub, ← map_pow]
    rw [hv_pow, pow_prime_eq_subst_X_pow hp v]
    have hXp : PowerSeries.HasSubst (PowerSeries.X ^ p : PowerSeries k) :=
      PowerSeries.HasSubst.X_pow hp.ne_zero
    have hexp :
        (PowerSeries.X ^ p : PowerSeries k).subst (PowerSeries.X ^ (p ^ r) : PowerSeries k) =
          PowerSeries.X ^ (p ^ (r + 1)) := by
      rw [PowerSeries.subst_X_pow_X_pow p (pow_ne_zero r hp.ne_zero)]
      congr 1
      ring
    rw [PowerSeries.subst_comp_subst_apply hXp hsub, hexp]
    congr 1
    ext n
    simp [v, pow_mul]

private noncomputable def mapResidueSubalgebra {q : ℕ} (hq : 0 < q) {h : PowerSeries A}
    (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q) :
    substSubalgebra h hh0 →+* resSubstSubalgebra (IsLocalRing.ResidueField A) q hq :=
  (resSubstSubalgebraEquiv (IsLocalRing.ResidueField A) q hq).toRingHom.comp
    ((PowerSeries.map (IsLocalRing.residue A)).comp
      (substSubalgebraEquiv hq hh0 hhmod).symm.toRingHom)

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
private theorem coe_mapResidueSubalgebra {q : ℕ} (hq : 0 < q) {h : PowerSeries A}
    (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q)
    (x : substSubalgebra h hh0) :
    ((mapResidueSubalgebra hq hh0 hhmod x :
        resSubstSubalgebra (IsLocalRing.ResidueField A) q hq) :
        PowerSeries (IsLocalRing.ResidueField A)) =
      PowerSeries.map (IsLocalRing.residue A) (x : PowerSeries A) := by
  let y := (substSubalgebraEquiv hq hh0 hhmod).symm x
  have hy : (x : PowerSeries A) = y.subst h := by
    rw [← substSubalgebraEquiv_apply hq hh0 hhmod]
    exact congrArg Subtype.val ((substSubalgebraEquiv hq hh0 hhmod).apply_symm_apply x).symm
  rw [hy, residue_map_subst_X_pow y hq hh0 hhmod]
  exact resSubstSubalgebraEquiv_apply (IsLocalRing.ResidueField A) q hq _

private theorem leftMulMatrix_mapResidueSubalgebra {q : ℕ} (hq : 0 < q) {h : PowerSeries A}
    (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q)
    (g : PowerSeries A) :
    Algebra.leftMulMatrix (resSubstBasis (IsLocalRing.ResidueField A) q hq)
        (PowerSeries.map (IsLocalRing.residue A) g) =
      (mapResidueSubalgebra hq hh0 hhmod).mapMatrix
        (Algebra.leftMulMatrix (substBasis hq hh0 hhmod) g) := by
  let k := IsLocalRing.ResidueField A
  let b := substBasis hq hh0 hhmod
  let bbar := resSubstBasis k q hq
  let φ := mapResidueSubalgebra hq hh0 hhmod
  refine Matrix.ext fun i j ↦ ?_
  have hj_rep : g * (PowerSeries.X ^ (j : ℕ) : PowerSeries A) =
      ∑ r : Fin q, ((Algebra.leftMulMatrix b g r j : substSubalgebra h hh0) : PowerSeries A) *
        PowerSeries.X ^ (r : ℕ) := by
    have hsum : g * b j = ∑ r : Fin q,
        ((Algebra.leftMulMatrix b g r j : substSubalgebra h hh0) : PowerSeries A) * b r := by
      conv_lhs => rw [← b.sum_repr (g * b j)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcoeff : (b.repr (g * b j)) r = Algebra.leftMulMatrix b g r j := by
        rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
        rfl
      rw [← hcoeff]
      rfl
    simpa only [b, substBasis_apply] using hsum
  have hbar := congrArg (PowerSeries.map (IsLocalRing.residue A)) hj_rep
  simp only [map_mul, map_pow, PowerSeries.map_X, map_sum] at hbar
  have hbar_sum : PowerSeries.map (IsLocalRing.residue A) g * bbar j =
      ∑ r : Fin q, φ (Algebra.leftMulMatrix b g r j) • bbar r := by
    have hbbar_apply : ∀ idx : Fin q, bbar idx = (PowerSeries.X ^ (idx : ℕ) : PowerSeries k) :=
      fun idx ↦ by simp [bbar, resSubstBasis]
    rw [hbbar_apply j, hbar]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change PowerSeries.map (IsLocalRing.residue A)
        ((Algebra.leftMulMatrix b g r j : substSubalgebra h hh0) : PowerSeries A) *
        PowerSeries.X ^ (r : ℕ) =
      ((φ (Algebra.leftMulMatrix b g r j) :
          resSubstSubalgebra (IsLocalRing.ResidueField A) q hq) : PowerSeries k) *
        bbar r
    rw [hbbar_apply r, coe_mapResidueSubalgebra hq hh0 hhmod]
  have hlhs : Algebra.leftMulMatrix bbar (PowerSeries.map (IsLocalRing.residue A) g) i j =
      (bbar.repr (PowerSeries.map (IsLocalRing.residue A) g * bbar j)) i := by
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  rw [hlhs, hbar_sum, map_sum]
  have hsum_apply : ∀ (s : Finset (Fin q))
      (f : Fin q → (Fin q →₀ resSubstSubalgebra k q hq)),
      (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha _ => simp [Finset.sum_insert ha]
  rw [hsum_apply]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- Modulo `maximalIdeal A`, the norm operator `substNorm` raises each coefficient to `q = p^r`. -/
theorem substNorm_map_residue {p r : ℕ} [Fact p.Prime]
    (hchar : CharP (IsLocalRing.ResidueField A) p) {h : PowerSeries A}
    (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ (p ^ r))
    (g : PowerSeries A) :
    PowerSeries.map (IsLocalRing.residue A)
        (substNorm (pow_pos (Fact.out : p.Prime).pos r) hh0 hhmod g) =
      PowerSeries.mk fun n ↦
        (PowerSeries.coeff n (PowerSeries.map (IsLocalRing.residue A) g)) ^ (p ^ r) := by
  let hp : p.Prime := Fact.out
  let q := p ^ r
  have hq : 0 < q := pow_pos hp.pos r
  let k := IsLocalRing.ResidueField A
  let gbar : PowerSeries k := PowerSeries.map (IsLocalRing.residue A) g
  let b := substBasis hq hh0 hhmod
  let bbar := resSubstBasis k q hq
  let φ := mapResidueSubalgebra hq hh0 hhmod
  have hnorm_det : Algebra.norm (substSubalgebra h hh0) g =
      (Algebra.leftMulMatrix b g).det := by
    rw [Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix, Algebra.norm_apply]
  have hnormbar_det : Algebra.norm (resSubstSubalgebra k q hq) gbar =
      (Algebra.leftMulMatrix bbar gbar).det := by
    rw [Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix, Algebra.norm_apply]
  have hφ_norm : φ (Algebra.norm (substSubalgebra h hh0) g) =
      Algebra.norm (resSubstSubalgebra k q hq) gbar := by
    rw [hnorm_det, RingHom.map_det, ← leftMulMatrix_mapResidueSubalgebra hq hh0 hhmod g,
      ← hnormbar_det]
  let N : PowerSeries k := (resSubstSubalgebraEquiv k q hq).symm
    (Algebra.norm (resSubstSubalgebra k q hq) gbar)
  have hN_eq : PowerSeries.map (IsLocalRing.residue A) (substNorm hq hh0 hhmod g) = N := by
    have hmap_subst := congrArg (PowerSeries.map (IsLocalRing.residue A))
      (substNorm_subst hq hh0 hhmod g)
    rw [residue_map_subst_X_pow _ hq hh0 hhmod,
      ← coe_mapResidueSubalgebra hq hh0 hhmod _, hφ_norm] at hmap_subst
    have hN_subst : N.subst (PowerSeries.X ^ q) =
        (Algebra.norm (resSubstSubalgebra k q hq) gbar : PowerSeries k) := by
      rw [← resSubstSubalgebraEquiv_apply k q hq N]
      exact congrArg Subtype.val ((resSubstSubalgebraEquiv k q hq).apply_symm_apply _)
    rw [← hN_subst, ← resSubstSubalgebraEquiv_apply k q hq,
      ← resSubstSubalgebraEquiv_apply k q hq] at hmap_subst
    exact (resSubstSubalgebraEquiv k q hq).injective (Subtype.ext hmap_subst)
  let Fr : PowerSeries k := PowerSeries.mk fun n ↦ (PowerSeries.coeff n gbar) ^ q
  have hpow_Fr : gbar ^ q = Fr.subst (PowerSeries.X ^ q) :=
    pow_prime_pow_eq_subst_X_pow hp r gbar
  have hN_pow_sub : (resSubstSubalgebraEquiv k q hq (N ^ q) : resSubstSubalgebra k q hq) =
      (resSubstSubalgebraEquiv k q hq (Fr ^ q) : resSubstSubalgebra k q hq) := by
    have h1 : resSubstSubalgebraEquiv k q hq N = Algebra.norm (resSubstSubalgebra k q hq) gbar :=
      (resSubstSubalgebraEquiv k q hq).apply_symm_apply _
    rw [map_pow, h1, ← map_pow (Algebra.norm (resSubstSubalgebra k q hq)) gbar q, hpow_Fr]
    have halg : (Fr.subst (PowerSeries.X ^ q) : PowerSeries k) =
        algebraMap (resSubstSubalgebra k q hq) (PowerSeries k)
          (resSubstSubalgebraEquiv k q hq Fr) :=
      (resSubstSubalgebraEquiv_apply k q hq Fr).symm
    rw [halg, Algebra.norm_algebraMap_of_basis bbar, Fintype.card_fin, map_pow]
  have hN_pow : N ^ q = Fr ^ q := (resSubstSubalgebraEquiv k q hq).injective hN_pow_sub
  have _ : CharP (PowerSeries k) p := charP_powerSeries k p
  have hfrob_iter : ∀ m : ℕ, ∀ x y : PowerSeries k, x ^ (p ^ m) = y ^ (p ^ m) → x = y := by
    intro m
    induction m with
    | zero => intro x y hxy; simpa using hxy
    | succ m ih =>
      intro x y hxy
      rw [pow_succ, pow_mul, pow_mul] at hxy
      change frobenius (PowerSeries k) p (x ^ (p ^ m)) =
        frobenius (PowerSeries k) p (y ^ (p ^ m)) at hxy
      exact ih x y (frobenius_inj (PowerSeries k) p hxy)
  rw [hN_eq]
  exact hfrob_iter r N Fr hN_pow

end SubstNorm

/-! ### 4. Trace vanishing and higher `ϖ`-adic norm congruences -/

section TraceAndCongr

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

private theorem trace_resSubstBasis_eq_zero {k : Type*} [Field k] {p q : ℕ}
    (_hp : p.Prime) (hchar : CharP k p) (hq : 0 < q) (hpq : p ∣ q) (δ : PowerSeries k) :
    Algebra.trace (resSubstSubalgebra k q hq) (PowerSeries k) δ = 0 := by
  let b := resSubstBasis k q hq
  have hb_apply : ∀ i : Fin q, b i = (PowerSeries.X ^ (i : ℕ) : PowerSeries k) := fun i ↦ by
    simp [b, resSubstBasis]
  have hbasis_zero : ∀ j : Fin q,
      Algebra.trace (resSubstSubalgebra k q hq) (PowerSeries k) (b j) = 0 := by
    intro j
    by_cases hj0 : (j : ℕ) = 0
    · have hj_one : b j = 1 := by simp [hb_apply j, hj0]
      rw [hj_one, Algebra.trace_eq_matrix_trace b 1, map_one, Matrix.trace_one,
        Fintype.card_fin]
      apply Subtype.ext
      have hcoe : ∀ m : ℕ,
          ((m : resSubstSubalgebra k q hq) : PowerSeries k) = (m : PowerSeries k) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => simp [ih]
      change (((q : ℕ) : resSubstSubalgebra k q hq) : PowerSeries k) = 0
      rw [hcoe q, ← map_natCast (algebraMap k (PowerSeries k)),
        (CharP.cast_eq_zero_iff k p q).2 hpq, map_zero]
    · rw [Algebra.trace_eq_matrix_trace b (b j)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hdiag : Algebra.leftMulMatrix b (b j) i i = (b.repr (b j * b i)) i := by
        rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
        rfl
      rw [Matrix.diag_apply, hdiag, hb_apply j, hb_apply i, ← pow_add]
      by_cases hsum : (j : ℕ) + (i : ℕ) < q
      · let ij : Fin q := ⟨(j : ℕ) + (i : ℕ), hsum⟩
        have hij_val : (ij : ℕ) = (j : ℕ) + (i : ℕ) := rfl
        have hij_ne : ij ≠ i := by
          intro h
          have : (ij : ℕ) = (i : ℕ) := congrArg Fin.val h
          omega
        have hpow : (PowerSeries.X ^ ((j : ℕ) + (i : ℕ)) : PowerSeries k) = b ij :=
          (hb_apply ij).symm
        rw [hpow, b.repr_self, Finsupp.single_apply, ite_eq_right_iff]
        intro heq
        exact False.elim (hij_ne heq)
      · let ij : Fin q := ⟨(j : ℕ) + (i : ℕ) - q, by omega⟩
        have hij_val : (ij : ℕ) = (j : ℕ) + (i : ℕ) - q := rfl
        have hij_ne : ij ≠ i := by
          intro h
          have : (ij : ℕ) = (i : ℕ) := congrArg Fin.val h
          omega
        have hpow_eq : (j : ℕ) + (i : ℕ) = q + (ij : ℕ) := by omega
        have hX_mem : (PowerSeries.X ^ q : PowerSeries k) =
            ((resSubstSubalgebraEquiv k q hq PowerSeries.X :
              resSubstSubalgebra k q hq) : PowerSeries k) := by
          rw [resSubstSubalgebraEquiv_apply,
            PowerSeries.subst_X (PowerSeries.HasSubst.X_pow hq.ne')]
        have hpow : (PowerSeries.X ^ ((j : ℕ) + (i : ℕ)) : PowerSeries k) =
            (resSubstSubalgebraEquiv k q hq PowerSeries.X) • b ij := by
          change PowerSeries.X ^ ((j : ℕ) + (i : ℕ)) =
            ((resSubstSubalgebraEquiv k q hq PowerSeries.X :
              resSubstSubalgebra k q hq) : PowerSeries k) * b ij
          rw [hpow_eq, pow_add, hb_apply ij, ← hX_mem]
        rw [hpow, map_smul, b.repr_self, Finsupp.coe_smul, Pi.smul_apply,
          Finsupp.single_apply, ite_eq_right_iff.2 (fun h ↦ False.elim (hij_ne h)), smul_zero]
  have hrep := (b.sum_repr δ).symm
  conv_lhs => rw [hrep]
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, hbasis_zero j, mul_zero]

/-- For `p ∣ q` in residue characteristic `p`, every trace over `A⟦h(T)⟧` vanishes modulo
`maximalIdeal A`. -/
theorem trace_substBasis_map_residue {p q : ℕ} (hp : p.Prime)
    (hchar : CharP (IsLocalRing.ResidueField A) p) (hq : 0 < q) (hpq : p ∣ q)
    {h : PowerSeries A} (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q)
    (δ : PowerSeries A) :
    PowerSeries.map (IsLocalRing.residue A)
        ((substSubalgebraEquiv hq hh0 hhmod).symm
          (Algebra.trace (substSubalgebra h hh0) (PowerSeries A) δ)) = 0 := by
  let k := IsLocalRing.ResidueField A
  let b := substBasis hq hh0 hhmod
  let bbar := resSubstBasis k q hq
  let φ := mapResidueSubalgebra hq hh0 hhmod
  have htr : φ (Algebra.trace (substSubalgebra h hh0) (PowerSeries A) δ) =
      Algebra.trace (resSubstSubalgebra k q hq) (PowerSeries k)
        (PowerSeries.map (IsLocalRing.residue A) δ) := by
    rw [Algebra.trace_eq_matrix_trace b δ, Algebra.trace_eq_matrix_trace bbar _,
      leftMulMatrix_mapResidueSubalgebra hq hh0 hhmod δ]
    change φ (∑ i : Fin q, Algebra.leftMulMatrix b δ i i) =
      ∑ i : Fin q, φ (Algebra.leftMulMatrix b δ i i)
    exact map_sum φ _ _
  rw [trace_resSubstBasis_eq_zero hp hchar hq hpq] at htr
  have hsub := congrArg Subtype.val htr
  rw [coe_mapResidueSubalgebra hq hh0 hhmod, ZeroMemClass.coe_zero] at hsub
  have h1 : (Algebra.trace (substSubalgebra h hh0) (PowerSeries A) δ : PowerSeries A) =
      ((substSubalgebraEquiv hq hh0 hhmod).symm
        (Algebra.trace (substSubalgebra h hh0) (PowerSeries A) δ)).subst h := by
    rw [← substSubalgebraEquiv_apply hq hh0 hhmod]
    exact congrArg Subtype.val ((substSubalgebraEquiv hq hh0 hhmod).apply_symm_apply _).symm
  rw [h1, residue_map_subst_X_pow _ hq hh0 hhmod] at hsub
  exact (resSubstSubalgebraEquiv k q hq).injective
    (Subtype.ext (by simpa [resSubstSubalgebraEquiv_apply] using hsub))

/-- As an element of `A⟦T⟧`, the `A⟦h(T)⟧`-trace vanishes modulo `maximalIdeal A`. -/
theorem trace_substBasis_map_residue_val {p q : ℕ} (hp : p.Prime)
    (hchar : CharP (IsLocalRing.ResidueField A) p) (hq : 0 < q) (hpq : p ∣ q)
    {h : PowerSeries A} (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q)
    (δ : PowerSeries A) :
    PowerSeries.map (IsLocalRing.residue A)
        (Algebra.trace (substSubalgebra h hh0) (PowerSeries A) δ : PowerSeries A) = 0 := by
  have h1 : (Algebra.trace (substSubalgebra h hh0) (PowerSeries A) δ : PowerSeries A) =
      ((substSubalgebraEquiv hq hh0 hhmod).symm
        (Algebra.trace (substSubalgebra h hh0) (PowerSeries A) δ)).subst h := by
    rw [← substSubalgebraEquiv_apply hq hh0 hhmod]
    exact congrArg Subtype.val ((substSubalgebraEquiv hq hh0 hhmod).apply_symm_apply _).symm
  rw [h1, residue_map_subst_X_pow _ hq hh0 hhmod,
    trace_substBasis_map_residue hp hchar hq hpq hh0 hhmod δ, PowerSeries.subst_zero]

private theorem prod_add_sq_zero {n S : Type*} [DecidableEq n] [CommRing S]
    {ε : S} (hε : ε ^ 2 = 0) (s : Finset n) (u v : n → S) :
    ∏ i ∈ s, (u i + ε * v i) =
      (∏ i ∈ s, u i) + ε * ∑ i ∈ s, v i * ∏ j ∈ s.erase i, u j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih]
    have hmul : (u a + ε * v a) *
        ((∏ i ∈ s, u i) + ε * ∑ i ∈ s, v i * ∏ j ∈ s.erase i, u j) =
        u a * (∏ i ∈ s, u i) + ε * (v a * (∏ i ∈ s, u i) +
          ∑ i ∈ s, v i * (u a * ∏ j ∈ s.erase i, u j)) := by
      have hsq : ε * v a * (ε * ∑ i ∈ s, v i * ∏ j ∈ s.erase i, u j) = 0 := by
        calc ε * v a * (ε * ∑ i ∈ s, v i * ∏ j ∈ s.erase i, u j)
          = ε ^ 2 * (v a * ∑ i ∈ s, v i * ∏ j ∈ s.erase i, u j) := by ring
        _ = 0 := by rw [hε, zero_mul]
      calc (u a + ε * v a) * ((∏ i ∈ s, u i) + ε * ∑ i ∈ s, v i * ∏ j ∈ s.erase i, u j)
        = u a * (∏ i ∈ s, u i) + ε * (u a * ∑ i ∈ s, v i * ∏ j ∈ s.erase i, u j) +
            ε * (v a * (∏ i ∈ s, u i)) +
            ε * v a * (ε * ∑ i ∈ s, v i * ∏ j ∈ s.erase i, u j) := by ring
      _ = u a * (∏ i ∈ s, u i) +
            ε * (v a * (∏ i ∈ s, u i) + ∑ i ∈ s, v i * (u a * ∏ j ∈ s.erase i, u j)) := by
          rw [hsq, add_zero, Finset.mul_sum]
          ring_nf
    rw [hmul, Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ∉ s.erase i := fun hm ↦ ha (Finset.mem_of_mem_erase hm)
    have her : (insert a s).erase i = insert a (s.erase i) :=
      Finset.erase_insert_of_ne (fun heq ↦ ha (heq ▸ hi))
    rw [her, Finset.prod_insert hne]

private theorem det_add_smul_sq_zero {n S : Type*} [DecidableEq n] [Fintype n] [CommRing S]
    {ε : S} (hε : ε ^ 2 = 0) (M D : Matrix n n S) :
    (M + ε • D).det - M.det = ε * (M.adjugate * D).trace := by
  rw [Matrix.det_apply, Matrix.det_apply]
  have hperm : ∀ σ : Equiv.Perm n,
      Equiv.Perm.sign σ • ∏ i : n, (M + ε • D) (σ i) i =
      Equiv.Perm.sign σ • ∏ i : n, M (σ i) i +
        ε * (Equiv.Perm.sign σ • ∑ i : n,
          D (σ i) i * ∏ j ∈ Finset.univ.erase i, M (σ j) j) := by
    intro σ
    have hpi := prod_add_sq_zero hε Finset.univ (fun i ↦ M (σ i) i) (fun i ↦ D (σ i) i)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hpi ⊢
    rw [hpi, smul_add, ← mul_smul_comm]
  simp_rw [hperm, Finset.sum_add_distrib, add_sub_cancel_left, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdet_col : (M.updateCol i (fun r ↦ D r i)).det =
      ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ •
        (D (σ i) i * ∏ j ∈ Finset.univ.erase i, M (σ j) j) := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hcol : M.updateCol i (fun r ↦ D r i) (σ i) i = D (σ i) i := by simp
    rw [hcol]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    simp [hji]
  rw [← hdet_col, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

private theorem adjugate_leftMulMatrix_eq {q : ℕ} (hq : 0 < q) (hq2 : 2 ≤ q)
    {h : PowerSeries A} (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q)
    (g : PowerSeries A) :
    ∃ gstar : PowerSeries A,
      (Algebra.leftMulMatrix (substBasis hq hh0 hhmod) g).adjugate =
        Algebra.leftMulMatrix (substBasis hq hh0 hhmod) gstar := by
  let b := substBasis hq hh0 hhmod
  let M := Algebra.leftMulMatrix b g
  by_cases hg0 : g = 0
  · refine ⟨0, ?_⟩
    have _ : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.2 hq2
    rw [hg0, map_zero, Matrix.adjugate_zero]
  · have hnorm_ne : Algebra.norm (substSubalgebra h hh0) g ≠ 0 :=
      (Algebra.norm_ne_zero_iff_of_basis b).2 hg0
    have hdet_ne : M.det ≠ 0 := by
      dsimp [M]
      rwa [Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix, ← Algebra.norm_apply]
    have hreg : IsRegular M :=
      Matrix.isRegular_of_isLeftRegular_det fun x y hxy ↦ mul_left_cancel₀ hdet_ne hxy
    let P := M.charpoly
    have h0 : (Polynomial.evalRingHom 0) P = (-1) ^ q * M.det := by
      change (Polynomial.evalRingHom 0) M.charmatrix.det = _
      rw [RingHom.map_det]
      have hmat : (Polynomial.evalRingHom (0 : substSubalgebra h hh0)).mapMatrix M.charmatrix =
          -M := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hmat, Matrix.det_neg, Fintype.card_fin]
    have hcoeff0 : P.coeff 0 = (-1) ^ q * M.det := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact h0
    let Q : Polynomial (substSubalgebra h hh0) := ∑ i ∈ Finset.range P.natDegree,
      Polynomial.C (P.coeff (i + 1)) * Polynomial.X ^ i
    have hP_split : P = Polynomial.C (P.coeff 0) + Polynomial.X * Q := by
      refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun n ↦ ?_)
      change P.coeff n = (Polynomial.C (P.coeff 0) + Polynomial.X * Q).coeff n
      rw [Polynomial.coeff_add]
      cases n with
      | zero => simp
      | succ m =>
        rw [Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
        dsimp [Q]
        rw [Polynomial.finsetSum_coeff]
        have hterm : ∀ i ∈ Finset.range P.natDegree,
            (Polynomial.C (P.coeff (i + 1)) * Polynomial.X ^ i).coeff m =
            if m = i then P.coeff (i + 1) else 0 := by
          intro i _
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_congr rfl hterm]
        by_cases hm : m < P.natDegree
        · rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hm)]
        · rw [Finset.sum_ite_eq, ite_eq_right_iff.2 (fun hmem ↦ by
            exact absurd (Finset.mem_range.1 hmem) hm)]
          exact P.coeff_eq_zero_of_natDegree_lt (by omega)
    have haeval : Polynomial.aeval M P = 0 := Matrix.aeval_self_charpoly M
    rw [hP_split, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hcoeff0] at haeval
    let s : substSubalgebra h hh0 := (-1) ^ q
    have hs_sq : s * s = 1 := by
      dsimp [s]
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    let gstar : PowerSeries A := -(s • Polynomial.aeval g Q)
    refine ⟨gstar, ?_⟩
    have hgstar_mat : Algebra.leftMulMatrix b gstar = -(s • Polynomial.aeval M Q) := by
      dsimp [gstar, M]
      rw [map_neg, map_smul, Polynomial.aeval_algHom_apply]
    have hmul : M * Algebra.leftMulMatrix b gstar = M * M.adjugate := by
      rw [hgstar_mat, mul_neg, Algebra.mul_smul_comm]
      have hMQ : M * Polynomial.aeval M Q = -(algebraMap (substSubalgebra h hh0)
          (Matrix (Fin q) (Fin q) (substSubalgebra h hh0)) (s * M.det)) :=
        eq_neg_of_add_eq_zero_right haeval
      rw [hMQ, smul_neg, neg_neg, Algebra.smul_def, ← map_mul, ← mul_assoc, hs_sq, one_mul,
        Algebra.algebraMap_eq_smul_one, Matrix.mul_adjugate]
    exact (hreg.1 hmul).symm

/-- Higher `ϖ`-adic norm congruence: if `g₂ ≡ g₁ (mod ϖ^k)` (`k ≥ 1`), then
`N_h(g₂) ≡ N_h(g₁) (mod ϖ^{k+1})` provided `p ∣ q` and `2 ≤ q`. -/
theorem substNorm_congr_succ {ϖ : A} (hϖ : Irreducible ϖ) {p q : ℕ} (hp : p.Prime)
    (hchar : CharP (IsLocalRing.ResidueField A) p) (hq : 0 < q) (hq2 : 2 ≤ q) (hpq : p ∣ q)
    {h : PowerSeries A} (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (IsLocalRing.residue A) h = PowerSeries.X ^ q)
    {k : ℕ} (hk : 1 ≤ k) {g₁ g₂ : PowerSeries A}
    (hg : PowerSeries.C (ϖ ^ k) ∣ g₂ - g₁) :
    PowerSeries.C (ϖ ^ (k + 1)) ∣
      substNorm hq hh0 hhmod g₂ - substNorm hq hh0 hhmod g₁ := by
  obtain ⟨δ, hδ⟩ := hg
  have hg₂ : g₂ = g₁ + PowerSeries.C (ϖ ^ k) * δ := eq_add_of_sub_eq' hδ
  let B := A ⧸ Ideal.span {ϖ ^ (k + 1)}
  let qk : A →+* B := Ideal.Quotient.mk (Ideal.span {ϖ ^ (k + 1)})
  have hdvd_iff : ∀ F : PowerSeries A, PowerSeries.C (ϖ ^ (k + 1)) ∣ F ↔
      PowerSeries.map qk F = 0 := by
    intro F
    rw [PowerSeries.C_dvd_iff_dvd_coeff]
    constructor
    · intro hF
      ext n
      rw [PowerSeries.coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact hF n
    · intro hF n
      have hc := congrArg (PowerSeries.coeff n) hF
      rw [PowerSeries.coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton] at hc
      exact hc
  rw [hdvd_iff]
  let b := substBasis hq hh0 hhmod
  let c : substSubalgebra h hh0 := algebraMap A (substSubalgebra h hh0) (ϖ ^ k)
  let M := Algebra.leftMulMatrix b g₁
  let D := Algebra.leftMulMatrix b δ
  have hM₂ : Algebra.leftMulMatrix b g₂ = M + c • D := by
    have hcδ : PowerSeries.C (ϖ ^ k) * δ = c • δ := rfl
    rw [hg₂, hcδ, map_add, map_smul]
  let ψ : substSubalgebra h hh0 →+* PowerSeries B :=
    (PowerSeries.map qk).comp (substSubalgebraEquiv hq hh0 hhmod).symm.toRingHom
  have hψ_norm : ∀ x : PowerSeries A,
      ψ (Algebra.norm (substSubalgebra h hh0) x) = PowerSeries.map qk (substNorm hq hh0 hhmod x) :=
    fun _ ↦ rfl
  have hc_eq : ψ c = PowerSeries.C (qk (ϖ ^ k)) := by
    have hc0 : (substSubalgebraEquiv hq hh0 hhmod).symm c = PowerSeries.C (ϖ ^ k) := by
      apply (substSubalgebraEquiv hq hh0 hhmod).injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [substSubalgebraEquiv_apply, PowerSeries.subst_C]
      rfl
    change PowerSeries.map qk ((substSubalgebraEquiv hq hh0 hhmod).symm c) = _
    rw [hc0, PowerSeries.map_C]
  have hε : ψ c ^ 2 = 0 := by
    have hq0 : qk ((ϖ ^ k) ^ 2) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← pow_mul]
      exact pow_dvd_pow ϖ (by omega)
    rw [hc_eq, ← map_pow PowerSeries.C, ← map_pow qk, hq0, map_zero]
  have hdet_diff := det_add_smul_sq_zero hε (ψ.mapMatrix M) (ψ.mapMatrix D)
  have hnorm₁ : Algebra.norm (substSubalgebra h hh0) g₁ = M.det := by
    dsimp [M]
    rw [Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix, Algebra.norm_apply]
  have hnorm₂ : Algebra.norm (substSubalgebra h hh0) g₂ = (M + c • D).det := by
    dsimp [M, D]
    rw [← hM₂, Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix, Algebra.norm_apply]
  have hmap_sub : PowerSeries.map qk (substNorm hq hh0 hhmod g₂) -
      PowerSeries.map qk (substNorm hq hh0 hhmod g₁) =
      ψ c * ψ (M.adjugate * D).trace := by
    have hmat : ψ.mapMatrix (M + c • D) = ψ.mapMatrix M + ψ c • ψ.mapMatrix D := by
      ext i j
      simp [RingHom.mapMatrix_apply, smul_eq_mul]
    rw [← hψ_norm g₂, ← hψ_norm g₁, hnorm₂, hnorm₁, RingHom.map_det, RingHom.map_det,
      hmat, hdet_diff, ← RingHom.map_adjugate]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, RingHom.mapMatrix_apply, Matrix.mul_apply,
      Matrix.map_apply, map_sum, map_mul]
  rw [map_sub, hmap_sub]
  obtain ⟨gstar, hgstar⟩ := adjugate_leftMulMatrix_eq hq hq2 hh0 hhmod g₁
  have htr_eq : (M.adjugate * D).trace = Algebra.trace (substSubalgebra h hh0) (PowerSeries A)
      (gstar * δ) := by
    rw [hgstar, ← map_mul, Algebra.trace_eq_matrix_trace b]
  have hres0 := trace_substBasis_map_residue hp hchar hq hpq hh0 hhmod (gstar * δ)
  have hdvd_tr : PowerSeries.C ϖ ∣ (substSubalgebraEquiv hq hh0 hhmod).symm
      (M.adjugate * D).trace := by
    rw [htr_eq, PowerSeries.C_dvd_iff_dvd_coeff]
    intro n
    have hcoeff0 := congrArg (PowerSeries.coeff n) hres0
    rw [PowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff] at hcoeff0
    have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
    rw [hm, Ideal.mem_span_singleton] at hcoeff0
    exact hcoeff0
  obtain ⟨T, hT⟩ := hdvd_tr
  have hψ_tr : ψ (M.adjugate * D).trace = PowerSeries.C (qk ϖ) * PowerSeries.map qk T := by
    change PowerSeries.map qk ((substSubalgebraEquiv hq hh0 hhmod).symm (M.adjugate * D).trace) = _
    rw [hT, map_mul, PowerSeries.map_C]
  have hqk0 : qk (ϖ ^ k * ϖ) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← pow_succ]
  rw [hc_eq, hψ_tr, ← mul_assoc, ← map_mul PowerSeries.C, ← map_mul qk, hqk0, map_zero,
    zero_mul]

end TraceAndCongr

end PaperLib.LubinTate
