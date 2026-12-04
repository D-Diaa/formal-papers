module

public import PaperLib.Geometry.RealAlgebraic.AdditiveCoordPDE
public import Mathlib.Analysis.Complex.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.MvPolynomial.Sum
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Complexified Additive Coordinate Ratio PDE and Product-Fiber Vanishing

Complexified four-index additive coordinate ratio PDE `additiveRatioPDEComplex`,
coordinate-pair specializations `specHead` and `specTail`, pure algebraic product-fiber
vanishing on $Z(h) \times Z(g) \subseteq \mathbb{C}^4$, and bounded-degree resultant
extraction of exceptional-curve factors $U, V \in \mathbb{C}[X_0, X_1]$.
All theorems use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.RealAlgebraic.additiveRatioPDEComplex`: complexified four-index ratio PDE operator.
- `PaperLib.RealAlgebraic.specHead`, `PaperLib.RealAlgebraic.specTail`: coordinate-pair
  specializations of four-variable complex polynomials.

## Main results

- `PaperLib.RealAlgebraic.additiveRatioPDEComplex_map_ofReal`: base change `ℝ → ℂ` compatibility.
- `PaperLib.RealAlgebraic.totalDegree_additiveRatioPDEComplex_le`: total-degree bound `≤ 3 deg F`.
- `PaperLib.RealAlgebraic.eval_specHead`, `PaperLib.RealAlgebraic.eval_specTail`,
  `PaperLib.RealAlgebraic.totalDegree_specHead_le`,
  `PaperLib.RealAlgebraic.totalDegree_specTail_le`: evaluation and degree API for specializations.
- `PaperLib.RealAlgebraic.additiveRatioPDEComplex_eval_eq_zero_of_product_subset`: product-fiber
  vanishing of `additiveRatioPDEComplex 0 1 2 3 F` on $Z(h) \times Z(g)$.
- `PaperLib.RealAlgebraic.exists_exceptionalCurvePolys_of_not_dvd_additiveRatioPDE`:
  Sylvester resultant extraction of bounded-degree exceptional-curve factors `U, V`.

## References

* O. E. Raz, M. Sharir, and F. de Zeeuw, *The Elekes–Szabó Theorem in Four Dimensions*,
  Israel Journal of Mathematics **227**(2) (2018), 663–690.
-/

public section

open MvPolynomial Set

namespace PaperLib.RealAlgebraic

section ComplexPDE

/-- The complexified additive coordinate ratio PDE operator for four coordinate indices
$i_0, i_1, i_2, i_3 \in \mathrm{Fin}\,s$ applied to $F \in \mathbb{C}[X_0, \dots, X_{s-1}]$. -/
@[expose]
noncomputable def additiveRatioPDEComplex {s : ℕ} (i₀ i₁ i₂ i₃ : Fin s)
    (F : MvPolynomial (Fin s) ℂ) : MvPolynomial (Fin s) ℂ :=
  let F₀ := MvPolynomial.pderiv i₀ F; let F₁ := MvPolynomial.pderiv i₁ F
  let F₂ := MvPolynomial.pderiv i₂ F; let F₃ := MvPolynomial.pderiv i₃ F
  F₃ * (F₁ * MvPolynomial.pderiv i₂ F₀ - F₀ * MvPolynomial.pderiv i₂ F₁) -
    F₂ * (F₁ * MvPolynomial.pderiv i₃ F₀ - F₀ * MvPolynomial.pderiv i₃ F₁)

/-- Base change from `ℝ` to `ℂ` commutes with the additive coordinate ratio PDE operator. -/
theorem additiveRatioPDEComplex_map_ofReal {s : ℕ} (i₀ i₁ i₂ i₃ : Fin s)
    (F : MvPolynomial (Fin s) ℝ) :
    (additiveRatioPDE i₀ i₁ i₂ i₃ F).map (algebraMap ℝ ℂ) =
      additiveRatioPDEComplex i₀ i₁ i₂ i₃ (F.map (algebraMap ℝ ℂ)) := by
  rw [additiveRatioPDE_def]
  simp only [additiveRatioPDEComplex, map_sub, map_mul, MvPolynomial.pderiv_map]

/-- Total-degree bound for the complexified additive coordinate ratio PDE operator. -/
theorem totalDegree_additiveRatioPDEComplex_le {s : ℕ} (i₀ i₁ i₂ i₃ : Fin s)
    (F : MvPolynomial (Fin s) ℂ) :
    (additiveRatioPDEComplex i₀ i₁ i₂ i₃ F).totalDegree ≤ 3 * F.totalDegree := by
  have hp1 (r : Fin s) : (MvPolynomial.pderiv r F).totalDegree ≤ F.totalDegree :=
    (MvPolynomial.totalDegree_pderiv_le r F).trans (Nat.sub_le _ _)
  have hp2 (r t : Fin s) :
      (MvPolynomial.pderiv t (MvPolynomial.pderiv r F)).totalDegree ≤ F.totalDegree :=
    (MvPolynomial.totalDegree_pderiv_le t _).trans ((Nat.sub_le _ _).trans (hp1 r))
  have hterm (a b c d : Fin s) : (MvPolynomial.pderiv d F * (MvPolynomial.pderiv b F *
      MvPolynomial.pderiv c (MvPolynomial.pderiv a F) - MvPolynomial.pderiv a F *
        MvPolynomial.pderiv c (MvPolynomial.pderiv b F))).totalDegree ≤ 3 * F.totalDegree := by
    have hsub := (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp1 b) (hp2 a c)))
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp1 a) (hp2 b c))))
    exact (MvPolynomial.totalDegree_mul _ _).trans
      ((Nat.add_le_add (hp1 d) hsub).trans (by omega))
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hterm i₀ i₁ i₂ i₃) (hterm i₀ i₁ i₃ i₂))

/-- Specialization of the first two coordinates of `F : MvPolynomial (Fin 4) ℂ` to `(a, b)`. -/
@[expose]
noncomputable def specHead (a b : ℂ) (F : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval ![MvPolynomial.C a, MvPolynomial.C b, MvPolynomial.X 0, MvPolynomial.X 1] F

/-- Specialization of the last two coordinates of `F : MvPolynomial (Fin 4) ℂ` to `(c, d)`. -/
@[expose]
noncomputable def specTail (c d : ℂ) (F : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C c, MvPolynomial.C d] F

/-- Evaluation formula for `PaperLib.RealAlgebraic.specHead`. -/
@[simp]
theorem eval_specHead (a b c d : ℂ) (F : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial.eval ![c, d] (specHead a b F) = MvPolynomial.eval ![a, b, c, d] F := by
  have hcomp :
      (MvPolynomial.aeval ![c, d]).comp (MvPolynomial.aeval
          ![MvPolynomial.C a, MvPolynomial.C b, MvPolynomial.X 0, MvPolynomial.X 1] :
          MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) =
        MvPolynomial.aeval ![a, b, c, d] :=
    MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp
  simpa [specHead, MvPolynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hcomp F

/-- Evaluation formula for `PaperLib.RealAlgebraic.specTail`. -/
@[simp]
theorem eval_specTail (a b c d : ℂ) (F : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial.eval ![a, b] (specTail c d F) = MvPolynomial.eval ![a, b, c, d] F := by
  have hcomp :
      (MvPolynomial.aeval ![a, b]).comp (MvPolynomial.aeval
          ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C c, MvPolynomial.C d] :
          MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) =
        MvPolynomial.aeval ![a, b, c, d] :=
    MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp
  simpa [specTail, MvPolynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hcomp F

private lemma totalDegree_aeval_le_of_totalDegree_le_one {m n : ℕ}
    (v : Fin m → MvPolynomial (Fin n) ℂ) (hv : ∀ i, (v i).totalDegree ≤ 1)
    (F : MvPolynomial (Fin m) ℂ) :
    (MvPolynomial.aeval v F).totalDegree ≤ F.totalDegree := by
  classical
  rw [F.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left (s i) (hv i))).trans
        (by simpa [Finsupp.sum, mul_one] using MvPolynomial.le_totalDegree hs))

/-- Total-degree bound for `PaperLib.RealAlgebraic.specHead`. -/
theorem totalDegree_specHead_le (a b : ℂ) (F : MvPolynomial (Fin 4) ℂ) :
    (specHead a b F).totalDegree ≤ F.totalDegree :=
  totalDegree_aeval_le_of_totalDegree_le_one _ (fun i ↦ by fin_cases i <;> simp) F

/-- Total-degree bound for `PaperLib.RealAlgebraic.specTail`. -/
theorem totalDegree_specTail_le (c d : ℂ) (F : MvPolynomial (Fin 4) ℂ) :
    (specTail c d F).totalDegree ≤ F.totalDegree :=
  totalDegree_aeval_le_of_totalDegree_le_one _ (fun i ↦ by fin_cases i <;> simp) F

end ComplexPDE

section AlgebraicHelpers

private lemma vec2_eta (x : Fin 2 → ℂ) : ![x 0, x 1] = x :=
  funext fun k ↦ by fin_cases k <;> rfl

private lemma finSuccEquiv'_monomial {R : Type*} [CommSemiring R] {n : ℕ}
    (r : Fin (n + 1)) (s : Fin (n + 1) →₀ ℕ) (c : R) :
    MvPolynomial.finSuccEquiv' R r (monomial s c) = Polynomial.monomial (s r)
      (monomial (s.comapDomain r.succAbove Fin.succAbove_right_injective.injOn) c) := by
  classical
  have hL : monomial s c =
      C c * (X r ^ s r * ∏ j : Fin n, X (r.succAbove j) ^ s (r.succAbove j)) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_succAbove _ r]
  have hR : monomial (s.comapDomain r.succAbove Fin.succAbove_right_injective.injOn) c =
      C c * ∏ j : Fin n, X j ^ s (r.succAbove j) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]; simp [Finsupp.comapDomain_apply]
  have hprod : MvPolynomial.finSuccEquiv' R r
      (∏ j : Fin n, X (r.succAbove j) ^ s (r.succAbove j)) =
      Polynomial.C (∏ j : Fin n, X j ^ s (r.succAbove j)) := by
    simp [map_prod, MvPolynomial.finSuccEquiv'_X_succAbove]
  rw [hL, map_mul, map_mul, map_pow, MvPolynomial.finSuccEquiv'_C,
    MvPolynomial.finSuccEquiv'_X_self, hprod, mul_left_comm, ← Polynomial.C_mul, ← hR,
    mul_comm (Polynomial.X ^ s r), Polynomial.C_mul_X_pow_eq_monomial]

private lemma mapDomain_comapDomain_succAbove {n : ℕ} (r : Fin (n + 1)) (s : Fin (n + 1) →₀ ℕ) :
    (s.comapDomain r.succAbove Fin.succAbove_right_injective.injOn).mapDomain r.succAbove +
      Finsupp.single r (s r) = s := by
  ext i; obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove r i
  · simp [Finsupp.mapDomain_of_notMem_range]
  · simp [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective,
      Finsupp.comapDomain_apply]

private lemma coeff_coeff_finSuccEquiv' {R : Type*} [CommSemiring R] {n : ℕ}
    (r : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) R) (k : ℕ) (d : Fin n →₀ ℕ) :
    ((MvPolynomial.finSuccEquiv' R r f).coeff k).coeff d =
      f.coeff (d.mapDomain r.succAbove + Finsupp.single r k) := by
  classical
  induction f using MvPolynomial.induction_on' generalizing k d with
  | add p q hp hq => simp [hp, hq]
  | monomial s c =>
    rw [finSuccEquiv'_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with hsr
    · subst hsr; rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : s.comapDomain r.succAbove Fin.succAbove_right_injective.injOn = d ↔
          d.mapDomain r.succAbove + Finsupp.single r (s r) = s :=
        ⟨by rintro rfl; exact mapDomain_comapDomain_succAbove r s, fun heq ↦ by
          ext j; simpa [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective,
            Finsupp.comapDomain_apply] using
            (congrArg (fun g : Fin (n + 1) →₀ ℕ ↦ g (r.succAbove j)) heq).symm⟩
      simp [hiff, eq_comm]
    · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_monomial]
      symm; rw [ite_eq_right_iff]; intro heq; exfalso; apply hsr
      simpa [Finsupp.mapDomain_of_notMem_range] using
        congrArg (fun g : Fin (n + 1) →₀ ℕ ↦ g r) heq

private lemma mem_support_coeff_finSuccEquiv' {R : Type*} [CommSemiring R] {n : ℕ}
    (r : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) R) (k : ℕ) (d : Fin n →₀ ℕ) :
    d ∈ ((MvPolynomial.finSuccEquiv' R r f).coeff k).support ↔
      (d.mapDomain r.succAbove + Finsupp.single r k) ∈ f.support := by
  simp only [MvPolynomial.mem_support_iff, coeff_coeff_finSuccEquiv']

private lemma natDegree_finSuccEquiv' {R : Type*} [CommSemiring R] {n : ℕ}
    (r : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) R) :
    (MvPolynomial.finSuccEquiv' R r f).natDegree = f.degreeOf r := by
  classical
  refine le_antisymm ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      fun k hk ↦ MvPolynomial.ext _ _ fun d ↦ ?_
    rw [coeff_coeff_finSuccEquiv', AddMonoidAlgebra.coeff_zero]; by_contra hnz
    have hle := MvPolynomial.monomial_le_degreeOf r (MvPolynomial.mem_support_iff.mpr hnz)
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hle; omega
  · rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun s hs ↦ Polynomial.le_natDegree_of_ne_zero fun h0 ↦ ?_
    have hd_mem : s.comapDomain r.succAbove Fin.succAbove_right_injective.injOn ∈
        ((MvPolynomial.finSuccEquiv' R r f).coeff (s r)).support := by
      rw [mem_support_coeff_finSuccEquiv', mapDomain_comapDomain_succAbove]; exact hs
    simp [h0] at hd_mem

private lemma totalDegree_coeff_finSuccEquiv'_add_le {R : Type*} [CommSemiring R] {n : ℕ}
    (r : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) R) {k : ℕ}
    (hk : (MvPolynomial.finSuccEquiv' R r f).coeff k ≠ 0) :
    ((MvPolynomial.finSuccEquiv' R r f).coeff k).totalDegree + k ≤ f.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree, Finset.sup_add (MvPolynomial.support_nonempty.mpr hk)]
  refine Finset.sup_le fun d hd ↦ ?_; rw [mem_support_coeff_finSuccEquiv'] at hd
  have hsum : (d.mapDomain r.succAbove + Finsupp.single r k).sum (fun _ e ↦ e) =
      (d.sum fun _ e ↦ e) + k := by
    rw [Finsupp.sum_add_index' (by simp) (by simp),
      Finsupp.sum_mapDomain_index (by simp) (by simp), Finsupp.sum_single_index (by simp)]
  exact hsum ▸ MvPolynomial.le_totalDegree hd

private lemma totalDegree_coeff_finSuccEquiv'_le_sub {R : Type*} [CommSemiring R] {n : ℕ}
    (r : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) R) {k : ℕ} (hk : k ≤ f.totalDegree) :
    ((MvPolynomial.finSuccEquiv' R r f).coeff k).totalDegree ≤ f.totalDegree - k := by
  by_cases h0 : (MvPolynomial.finSuccEquiv' R r f).coeff k = 0
  · simp [h0]
  · have := totalDegree_coeff_finSuccEquiv'_add_le r f h0; omega

private lemma degreeOf_coeff_finSuccEquiv' {R : Type*} [CommSemiring R] {n : ℕ}
    (p : Fin (n + 1)) (q : MvPolynomial (Fin (n + 1)) R) (k : ℕ) (j : Fin n) :
    ((MvPolynomial.finSuccEquiv' R p q).coeff k).degreeOf j ≤ q.degreeOf (p.succAbove j) := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro d hd; rw [mem_support_coeff_finSuccEquiv'] at hd
  simpa [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective,
    (Fin.succAbove_ne p j).symm] using MvPolynomial.monomial_le_degreeOf (p.succAbove j) hd

private lemma exists_pderiv_ne_zero_of_irreducible {n : ℕ} {h : MvPolynomial (Fin n) ℂ}
    (hh : Irreducible h) : ∃ i : Fin n, pderiv i h ≠ 0 := by
  cases n with
  | zero =>
    exact (hh.not_isUnit ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hh.ne_zero).mpr
      ((MvPolynomial.totalDegree_eq_zero_iff (Fin 0) h).mpr fun _ _ r ↦ r.elim0))).elim
  | succ m =>
    have htd_ne : h.totalDegree ≠ 0 :=
      mt (MvPolynomial.isUnit_iff_totalDegree_eq_zero hh.ne_zero).mpr hh.not_isUnit
    have hex : ∃ i : Fin (m + 1), 0 < h.degreeOf i := by
      by_contra! hall
      exact htd_ne ((MvPolynomial.totalDegree_eq_zero_iff (Fin (m + 1)) h).mpr fun t ht i ↦
        Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf i ht).trans (hall i)))
    obtain ⟨i, hi⟩ := hex; refine ⟨i, fun h0 ↦ ?_⟩
    have hderiv : (MvPolynomial.finSuccEquiv' ℂ i h).derivative = 0 := by
      rw [← MvPolynomial.finSuccEquiv'_pderiv, h0, map_zero]
    have hdeg := Polynomial.derivative_eq_zero.mp hderiv
    rw [natDegree_finSuccEquiv'] at hdeg; omega

private lemma degreeOf_pos_of_pderiv_ne_zero {R : Type*} [CommSemiring R] {n : ℕ} {i : Fin n}
    {p : MvPolynomial (Fin n) R} (hi : pderiv i p ≠ 0) : 0 < p.degreeOf i :=
  Nat.pos_of_ne_zero fun h0 ↦ hi (pderiv_eq_zero_of_notMem_vars fun hv ↦
    (mem_vars_iff_degreeOf_ne_zero.mp hv) h0)

private lemma isRelPrime_pderiv_of_irreducible {n : ℕ} {h : MvPolynomial (Fin n) ℂ}
    (hh : Irreducible h) {i : Fin n} (hi : pderiv i h ≠ 0) :
    _root_.IsRelPrime h (pderiv i h) := by
  refine hh.dvd_or_isRelPrime.resolve_left ?_; rintro ⟨q, hq⟩
  have hdeg_le := MvPolynomial.totalDegree_pderiv_le i h
  have htot :=
    MvPolynomial.totalDegree_mul_of_isDomain hh.ne_zero (right_ne_zero_of_mul (hq ▸ hi))
  have htd_ne : h.totalDegree ≠ 0 :=
    mt (MvPolynomial.isUnit_iff_totalDegree_eq_zero hh.ne_zero).mpr hh.not_isUnit
  rw [← hq] at htot; omega

private lemma eval_fin_two_eq_eval_finSuccEquiv' (i : Fin 2) (p : MvPolynomial (Fin 2) ℂ)
    (u y : ℂ) :
    eval (Fin.insertNth i y (fun _ ↦ u)) p =
      ((MvPolynomial.finSuccEquiv' ℂ i p).map (eval (fun _ : Fin 1 ↦ u))).eval y :=
  (polynomial_eval_map_finSuccEquiv' (RingHom.id ℂ) i (fun _ ↦ u) y p).symm

private lemma infinite_simple_fibers_of_irreducible_pderiv {h : MvPolynomial (Fin 2) ℂ}
    (hh : Irreducible h) {i : Fin 2} (hi : pderiv i h ≠ 0) :
    Set.Infinite {u : ℂ |
      let pu := (MvPolynomial.finSuccEquiv' ℂ i h).map (eval (fun _ : Fin 1 ↦ u))
      pu.natDegree = h.degreeOf i ∧ ∀ y : ℂ, pu.IsRoot y → pu.derivative.eval y ≠ 0} := by
  let h_poly := MvPolynomial.finSuccEquiv' ℂ i h; let ℓ := h_poly.leadingCoeff
  have hℓ_ne : ℓ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
    ((MvPolynomial.finSuccEquiv' ℂ i).map_ne_zero_iff.mpr hh.ne_zero)
  let ℓ_uni := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) ℓ
  have hℓ_uni_ne : ℓ_uni ≠ 0 := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).map_ne_zero_iff.mpr hℓ_ne
  have hbad₁_fin : {u : ℂ | eval (fun _ : Fin 1 ↦ u) ℓ = 0}.Finite :=
    ℓ_uni.roots.toFinset.finite_toSet.subset fun u hu ↦ Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hℓ_uni_ne).mpr (by
        change ℓ_uni.eval₂ (RingHom.id ℂ) u = 0; rwa [MvPolynomial.eval₂_const_uniqueAlgEquiv]))
  let Sing : Set (Fin 2 → ℂ) := {x : Fin 2 → ℂ | eval x h = 0 ∧ eval x (pderiv i h) = 0}
  have hSing_fin : Sing.Finite := by
    simpa [Sing, MvPolynomial.coe_aeval_eq_eval] using
      MvPolynomial.IsRelPrime.finite_commonAffineZeros ℂ (isRelPrime_pderiv_of_irreducible hh hi)
  have hcompl_inf : ({u : ℂ | eval (fun _ : Fin 1 ↦ u) ℓ = 0} ∪
      (fun x : Fin 2 → ℂ ↦ x (i.succAbove 0)) '' Sing)ᶜ.Infinite := by
    rw [Set.compl_eq_univ_sdiff]
    exact Set.infinite_univ.sdiff (hbad₁_fin.union (hSing_fin.image _))
  refine hcompl_inf.mono fun u hu ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hu
  have hnat : h_poly.natDegree = h.degreeOf i := natDegree_finSuccEquiv' i h
  refine ⟨le_antisymm (Polynomial.natDegree_map_le.trans hnat.le)
    (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map, ← hnat]; exact hu.1)),
    fun y hy hdy ↦ hu.2 ⟨Fin.insertNth i y (fun _ ↦ u), ⟨?_, ?_⟩, by simp⟩⟩
  · rwa [eval_fin_two_eq_eval_finSuccEquiv']
  · rw [eval_fin_two_eq_eval_finSuccEquiv', finSuccEquiv'_pderiv, ← Polynomial.derivative_map]
    exact hdy

private lemma exists_infinite_roots_of_irreducible_pderiv {g : MvPolynomial (Fin 2) ℂ}
    (hg : Irreducible g) {j : Fin 2} (hj : pderiv j g ≠ 0) :
    Set.Infinite {t : ℂ | ∃ z : ℂ, eval (Fin.insertNth j z (fun _ ↦ t)) g = 0} := by
  have hd_pos : 0 < g.degreeOf j := degreeOf_pos_of_pderiv_ne_zero hj
  refine (infinite_simple_fibers_of_irreducible_pderiv hg hj).mono fun t ht ↦ ?_
  let pt := (MvPolynomial.finSuccEquiv' ℂ j g).map (eval (fun _ : Fin 1 ↦ t))
  have hdeg_pos : 0 < pt.degree := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt (ht.1 ▸ hd_pos))]
    exact_mod_cast (ht.1 ▸ hd_pos)
  obtain ⟨z, hz⟩ :=
    Complex.exists_root hdeg_pos; exact ⟨z, by rwa [eval_fin_two_eq_eval_finSuccEquiv']⟩

private lemma infinite_zeroLocus_of_irreducible {h : MvPolynomial (Fin 2) ℂ}
    (hh : Irreducible h) : Set.Infinite {x : Fin 2 → ℂ | eval x h = 0} := by
  obtain ⟨i, hi⟩ := exists_pderiv_ne_zero_of_irreducible hh
  let T := {t : ℂ | ∃ z : ℂ, eval (Fin.insertNth i z (fun _ ↦ t)) h = 0}
  have hT_inf : T.Infinite := exists_infinite_roots_of_irreducible_pderiv hh hi
  choose z hz using fun t : T ↦ t.2
  have hinj : Function.Injective
      fun t : T ↦ Fin.insertNth (α := fun _ ↦ ℂ) i (z t) (fun _ ↦ (t : ℂ)) := fun t₁ t₂ heq ↦ by
    have hval := congrFun heq (i.succAbove 0)
    simp only [Fin.insertNth_apply_succAbove] at hval; exact Subtype.ext hval
  have : Infinite T := hT_inf.to_subtype
  exact (Set.infinite_range_of_injective hinj).mono (by rintro x ⟨t, rfl⟩; exact hz t)

private lemma dvd_of_eval_eq_zero_on_irreducible_diff_finite
    {h q r : MvPolynomial (Fin 2) ℂ} (hh : Irreducible h) (hr : _root_.IsRelPrime h r)
    (hq : ∀ x : Fin 2 → ℂ, eval x h = 0 → eval x r ≠ 0 → eval x q = 0) : h ∣ q := by
  refine hh.dvd_or_isRelPrime.resolve_right fun hrel ↦ ?_
  have hfin1 : {x : Fin 2 → ℂ | eval x h = 0 ∧ eval x q = 0}.Finite := by
    simpa [MvPolynomial.coe_aeval_eq_eval] using
      MvPolynomial.IsRelPrime.finite_commonAffineZeros ℂ hrel
  have hfin2 : {x : Fin 2 → ℂ | eval x h = 0 ∧ eval x r = 0}.Finite := by
    simpa [MvPolynomial.coe_aeval_eq_eval] using
      MvPolynomial.IsRelPrime.finite_commonAffineZeros ℂ hr
  exact infinite_zeroLocus_of_irreducible hh ((hfin1.union hfin2).subset fun x hx ↦
    if hrx : eval x r = 0 then Or.inr ⟨hx, hrx⟩ else Or.inl ⟨hx, hq x hx hrx⟩)

private lemma eq_zero_of_eval_eq_zero_on_irreducible_of_degreeOf_lt
    {h q : MvPolynomial (Fin 2) ℂ} (hh : Irreducible h) {i : Fin 2}
    (hi : pderiv i h ≠ 0) (hq_deg : q.degreeOf i < h.degreeOf i)
    (hq_van : ∀ x : Fin 2 → ℂ, eval x h = 0 → eval x q = 0) : q = 0 := by
  have hfib := infinite_simple_fibers_of_irreducible_pderiv hh hi
  let S := {u : ℂ |
    let pu := (MvPolynomial.finSuccEquiv' ℂ i h).map (eval (fun _ : Fin 1 ↦ u))
    pu.natDegree = h.degreeOf i ∧ ∀ y : ℂ, pu.IsRoot y → pu.derivative.eval y ≠ 0}
  have hqu_zero : ∀ u ∈ S,
      (MvPolynomial.finSuccEquiv' ℂ i q).map (eval (fun _ : Fin 1 ↦ u)) = 0 := by
    intro u ⟨hpu_deg, hpu_deriv⟩
    let pu := (MvPolynomial.finSuccEquiv' ℂ i h).map (eval (fun _ : Fin 1 ↦ u))
    let qu := (MvPolynomial.finSuccEquiv' ℂ i q).map (eval (fun _ : Fin 1 ↦ u))
    have hpu_ne : pu ≠ 0 := Polynomial.ne_zero_of_natDegree_gt
      (by rw [hpu_deg]; exact degreeOf_pos_of_pderiv_ne_zero hi)
    have hnodup : pu.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun y ↦ by
      rw [Polynomial.count_roots]; by_contra! hgt
      obtain ⟨w, hw⟩ := (pow_dvd_pow _ hgt).trans (Polynomial.pow_rootMultiplicity_dvd pu y)
      refine hpu_deriv y (by change pu.IsRoot y; rw [Polynomial.IsRoot.def, hw]; simp) ?_
      change pu.derivative.eval y = 0
      rw [hw, Polynomial.derivative_mul, Polynomial.derivative_pow]
      simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hcard : pu.roots.toFinset.card = h.degreeOf i := by
      rw [Multiset.toFinset_card_of_nodup hnodup,
        (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits pu)).symm, hpu_deg]
    by_contra hqu_ne
    have hsub : pu.roots.toFinset ⊆ qu.roots.toFinset := fun y hy ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpu_ne] at hy
      have hqy : qu.IsRoot y := by
        rw [Polynomial.IsRoot.def, ← eval_fin_two_eq_eval_finSuccEquiv']
        exact hq_van _ (by rw [eval_fin_two_eq_eval_finSuccEquiv']; exact hy)
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqu_ne).mpr hqy)
    have hle := (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' qu))
    have hle3 : qu.natDegree ≤ q.degreeOf i :=
      Polynomial.natDegree_map_le.trans (natDegree_finSuccEquiv' i q).le
    omega
  apply (MvPolynomial.finSuccEquiv' ℂ i).injective; rw [map_zero]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  let c_uni := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) ((MvPolynomial.finSuccEquiv' ℂ i q).coeff k)
  suffices hc_uni : c_uni = 0 from
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).injective (by rw [map_zero]; exact hc_uni)
  by_contra hc_ne; refine hfib (c_uni.roots.toFinset.finite_toSet.subset fun u hu ↦ ?_)
  have h0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff k) (hqu_zero u hu)
  rw [Polynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hc_ne).mpr (by
    change c_uni.eval₂ (RingHom.id ℂ) u = 0; rwa [MvPolynomial.eval₂_const_uniqueAlgEquiv]))

private lemma exists_pseudo_div_eq_mul_add_aux {A : Type*} [CommRing A]
    (P : A → Prop) (hP0 : P 0) (hPsub : ∀ a b, P a → P b → P (a - b))
    (F : Polynomial A) (hF : 0 < F.natDegree) (hPmul : ∀ a j, P a → P (F.coeff j * a))
    (d : ℕ) :
    ∀ (Q : Polynomial A), Q.natDegree ≤ d → (∀ m, P (Q.coeff m)) →
      ∃ (k : ℕ) (U Rem : Polynomial A), Rem.natDegree < F.natDegree ∧
        (∀ m, P (Rem.coeff m)) ∧ Polynomial.C (F.leadingCoeff ^ k) * Q = U * F + Rem := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro Q hQd hQ
    by_cases hlt : Q.natDegree < F.natDegree
    · exact ⟨0, 0, Q, hlt, hQ, by simp⟩
    · have hle : F.natDegree ≤ Q.natDegree := not_lt.mp hlt
      let Q' := Polynomial.C F.leadingCoeff * Q -
        Polynomial.C Q.leadingCoeff * Polynomial.X ^ (Q.natDegree - F.natDegree) * F
      have hdeg_lt : Q'.natDegree < Q.natDegree := by
        by_cases hQ'0 : Q' = 0
        · rw [hQ'0, Polynomial.natDegree_zero]; exact lt_of_lt_of_le hF hle
        · refine (Polynomial.natDegree_lt_iff_degree_lt hQ'0).mpr ?_
          have h1 : (Polynomial.C F.leadingCoeff * Q).degree ≤ (Q.natDegree : WithBot ℕ) :=
            (Polynomial.degree_mul_le _ _).trans
              (by simpa using add_le_add Polynomial.degree_C_le Polynomial.degree_le_natDegree)
          have h2 : (Polynomial.C Q.leadingCoeff * Polynomial.X ^ (Q.natDegree - F.natDegree) *
              F).degree ≤ (Q.natDegree : WithBot ℕ) :=
            (Polynomial.degree_mul_le _ _).trans ((add_le_add
              (Polynomial.degree_C_mul_X_pow_le _ _) Polynomial.degree_le_natDegree).trans
                (by norm_cast; omega))
          have hcoeff0 : Q'.coeff Q.natDegree = 0 := by
            simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc,
              Polynomial.coeff_X_pow_mul', Nat.sub_le, ↓reduceIte,
              show Q.natDegree - (Q.natDegree - F.natDegree) = F.natDegree by omega,
              Polynomial.coeff_natDegree]
            ring
          exact lt_of_le_of_ne ((Polynomial.degree_sub_le _ _).trans (max_le h1 h2)) fun heq ↦
            hQ'0 (Polynomial.leadingCoeff_eq_zero.mp (by
              rw [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_degree_eq_some heq]
              exact hcoeff0))
      have hQ' : ∀ m, P (Q'.coeff m) := fun m ↦ by
        simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc,
          Polynomial.coeff_X_pow_mul']
        refine hPsub _ _ (hPmul _ F.natDegree (hQ m)) ?_
        split_ifs
        · rw [mul_comm Q.leadingCoeff]; exact hPmul _ _ (hQ Q.natDegree)
        · rw [mul_zero]; exact hP0
      obtain ⟨k, U, Rem, hRem_deg, hRem_P, hdiv⟩ :=
        ih Q'.natDegree (lt_of_lt_of_le hdeg_lt hQd) Q' le_rfl hQ'
      refine ⟨k + 1, U + Polynomial.C (F.leadingCoeff ^ k) * Polynomial.C Q.leadingCoeff *
        Polynomial.X ^ (Q.natDegree - F.natDegree), Rem, hRem_deg, hRem_P, ?_⟩
      calc Polynomial.C (F.leadingCoeff ^ (k + 1)) * Q
          = Polynomial.C (F.leadingCoeff ^ k) * (Polynomial.C F.leadingCoeff * Q) := by
            rw [pow_succ, map_mul, mul_assoc]
        _ = Polynomial.C (F.leadingCoeff ^ k) * (Q' + Polynomial.C Q.leadingCoeff *
              Polynomial.X ^ (Q.natDegree - F.natDegree) * F) := by simp only [Q', sub_add_cancel]
        _ = Polynomial.C (F.leadingCoeff ^ k) * Q' + Polynomial.C (F.leadingCoeff ^ k) *
              Polynomial.C Q.leadingCoeff * Polynomial.X ^ (Q.natDegree - F.natDegree) * F := by
            ring
        _ = _ := by rw [hdiv]; ring

end AlgebraicHelpers

section ProductVanishing

private lemma rename_finSuccEquiv'_leadingCoeff_emb {h : MvPolynomial (Fin 2) ℂ}
    (f : Fin 2 → Fin 4) (hf : Function.Injective f) (i_h : Fin 2) :
    let i₄ : Fin 4 := f i_h; let h₄ := MvPolynomial.rename f h
    MvPolynomial.rename i₄.succAbove (MvPolynomial.finSuccEquiv' ℂ i₄ h₄).leadingCoeff =
      MvPolynomial.rename f (MvPolynomial.rename i_h.succAbove
        (MvPolynomial.finSuccEquiv' ℂ i_h h).leadingCoeff) := by
  intro i₄ h₄
  have hne : f (i_h.succAbove 0) ≠ i₄ := fun heq ↦ Fin.succAbove_ne i_h 0 (hf heq)
  obtain ⟨w, hw⟩ := (Fin.eq_self_or_eq_succAbove i₄ (f (i_h.succAbove 0))).resolve_left hne
  let f13 : Fin 1 → Fin 3 := fun _ ↦ w
  have hf13_inj : Function.Injective f13 := fun a b _ ↦ Subsingleton.elim a b
  have hcomm : (MvPolynomial.finSuccEquiv' ℂ i₄).toAlgHom.comp (MvPolynomial.rename f) =
      (Polynomial.mapAlgHom (MvPolynomial.rename f13)).comp
        (MvPolynomial.finSuccEquiv' ℂ i_h).toAlgHom := by
    apply MvPolynomial.algHom_ext; intro t
    obtain rfl | ⟨u, rfl⟩ := Fin.eq_self_or_eq_succAbove i_h t
    · simp [i₄]
    · obtain rfl : u = 0 := Subsingleton.elim u 0; simp [i₄, hw, f13]
  have hpoly : MvPolynomial.finSuccEquiv' ℂ i₄ h₄ =
      (MvPolynomial.finSuccEquiv' ℂ i_h h).map (MvPolynomial.rename f13).toRingHom := by
    simpa [h₄, Polynomial.coe_mapAlgHom] using AlgHom.congr_fun hcomm h
  have hlead : (MvPolynomial.finSuccEquiv' ℂ i₄ h₄).leadingCoeff =
      MvPolynomial.rename f13 (MvPolynomial.finSuccEquiv' ℂ i_h h).leadingCoeff :=
    hpoly ▸ Polynomial.leadingCoeff_map_of_injective
      (MvPolynomial.rename_injective f13 hf13_inj) _
  rw [hlead, MvPolynomial.rename_rename, MvPolynomial.rename_rename,
    show i₄.succAbove ∘ f13 = f ∘ i_h.succAbove from funext fun u ↦ by
      obtain rfl : u = 0 := Subsingleton.elim u 0; exact hw.symm]

private lemma isRelPrime_leadingCoeff_finSuccEquiv' {h : MvPolynomial (Fin 2) ℂ}
    (hh : Irreducible h) {i : Fin 2} (hi : pderiv i h ≠ 0) :
    _root_.IsRelPrime h
      (MvPolynomial.rename i.succAbove (MvPolynomial.finSuccEquiv' ℂ i h).leadingCoeff) := by
  refine hh.dvd_or_isRelPrime.resolve_left fun hdvd ↦ ?_
  have hdvd' : MvPolynomial.finSuccEquiv' ℂ i h ∣
      Polynomial.C (MvPolynomial.finSuccEquiv' ℂ i h).leadingCoeff := by
    simpa using map_dvd (MvPolynomial.finSuccEquiv' ℂ i) hdvd
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd' (Polynomial.C_ne_zero.mpr
    (Polynomial.leadingCoeff_ne_zero.mpr ((MvPolynomial.finSuccEquiv' ℂ i).map_ne_zero_iff.mpr
      hh.ne_zero)))
  rw [Polynomial.natDegree_C, natDegree_finSuccEquiv'] at hdeg_le
  have := degreeOf_pos_of_pderiv_ne_zero hi; omega

private lemma degreeOf_specHead_le (a b : ℂ) (S : MvPolynomial (Fin 4) ℂ) (j : Fin 2) :
    (specHead a b S).degreeOf j ≤ S.degreeOf (Fin.natAdd 2 j) := by
  classical
  conv_lhs => rw [specHead, S.as_sum, map_sum]
  refine (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h0 : (C (S.coeff s) * C a ^ s 0 * C b ^ s 1 : MvPolynomial (Fin 2) ℂ).degreeOf j = 0 := by
    simp only [← map_pow, ← map_mul, MvPolynomial.degreeOf_C]
  have hterm : (C (S.coeff s) * (C a ^ s 0 * C b ^ s 1 *
      (X 0 : MvPolynomial (Fin 2) ℂ) ^ s 2 * X 1 ^ s 3)).degreeOf j ≤ s (Fin.natAdd 2 j) := by
    rw [show C (S.coeff s) * (C a ^ s 0 * C b ^ s 1 *
        (X 0 : MvPolynomial (Fin 2) ℂ) ^ s 2 * X 1 ^ s 3) =
        (C (S.coeff s) * C a ^ s 0 * C b ^ s 1) * (X 0 ^ s 2 * X 1 ^ s 3) by ring]
    refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_; rw [h0, zero_add]
    refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
    fin_cases j <;> simp [MvPolynomial.degreeOf_X_pow_of_ne]
  exact hterm.trans (MvPolynomial.monomial_le_degreeOf (Fin.natAdd 2 j) hs)

private noncomputable def splitTailOverHead :
    MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℂ) :=
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 := finSumFinEquiv.symm.trans (Equiv.sumComm (Fin 2) (Fin 2))
  (MvPolynomial.renameEquiv ℂ e).trans (MvPolynomial.sumAlgEquiv ℂ (Fin 2) (Fin 2))

private lemma splitTailOverHead_X (i : Fin 4) :
    splitTailOverHead (X i) = ![C (X 0), C (X 1), X 0, X 1] i := by
  have h0 : ((@finSumFinEquiv 2 2).symm 0).swap = Sum.inr 0 := rfl
  have h1 : ((@finSumFinEquiv 2 2).symm 1).swap = Sum.inr 1 := rfl
  have h2 : ((@finSumFinEquiv 2 2).symm 2).swap = Sum.inl 0 := rfl
  have h3 : ((@finSumFinEquiv 2 2).symm 3).swap = Sum.inl 1 := rfl
  fin_cases i <;> simp [splitTailOverHead, h0, h1, h2, h3]

private lemma splitTailOverHead_monomial (s : Fin 4 →₀ ℕ) (c : ℂ) :
    splitTailOverHead (monomial s c) =
      monomial (Finsupp.single 0 (s 2) + Finsupp.single 1 (s 3))
        (monomial (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)) c) := by
  have hC : splitTailOverHead (C c) = C (C c) := by simp [splitTailOverHead]
  have h0 : splitTailOverHead (X 0) = C (X 0) := by simpa using splitTailOverHead_X 0
  have h1 : splitTailOverHead (X 1) = C (X 1) := by simpa using splitTailOverHead_X 1
  have h2 : splitTailOverHead (X 2) = X 0 := by simpa using splitTailOverHead_X 2
  have h3 : splitTailOverHead (X 3) = X 1 := by simpa using splitTailOverHead_X 3
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
  simp only [map_mul, map_pow, hC, h0, h1, h2, h3]
  rw [monomial_eq, monomial_eq, Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
    Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
  simp only [map_mul, map_pow]; ring

private lemma mapAlgHom_eval_splitTailOverHead (a b : ℂ) (S : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial.mapAlgHom (MvPolynomial.aeval ![a, b]) (splitTailOverHead S) =
      specHead a b S := by
  have hcomp :
      (MvPolynomial.mapAlgHom (MvPolynomial.aeval ![a, b])).comp splitTailOverHead.toAlgHom =
        (MvPolynomial.aeval
          ![MvPolynomial.C a, MvPolynomial.C b, MvPolynomial.X 0, MvPolynomial.X 1] :
          MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
      MvPolynomial.mapAlgHom_apply, splitTailOverHead_X]
    fin_cases i <;> simp
  exact AlgHom.congr_fun hcomp S

private lemma degreeOf_coeff_splitTailOverHead (S : MvPolynomial (Fin 4) ℂ) (μ : Fin 2 →₀ ℕ)
    (i : Fin 2) :
    ((splitTailOverHead S).coeff μ).degreeOf i ≤ S.degreeOf (Fin.castAdd 2 i) := by
  classical
  conv_lhs => rw [S.as_sum, map_sum, MvPolynomial.coeff_sum]
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [splitTailOverHead_monomial, MvPolynomial.coeff_monomial]; split_ifs
  · by_cases hc : S.coeff s = 0
    · simp [hc]
    · rw [MvPolynomial.degreeOf_monomial_eq _ i hc]
      fin_cases i <;> simp [Finsupp.add_apply, MvPolynomial.monomial_le_degreeOf (0 : Fin 4) hs,
        MvPolynomial.monomial_le_degreeOf (1 : Fin 4) hs]
  · simp

private lemma additiveRatioPDEComplex_eval_mul_of_eval_zero {x : Fin 4 → ℂ}
    {u F : MvPolynomial (Fin 4) ℂ} (hF : eval x F = 0) :
    eval x (additiveRatioPDEComplex 0 1 2 3 (u * F)) =
      (eval x u) ^ 3 * eval x (additiveRatioPDEComplex 0 1 2 3 F) := by
  have hp1 (r : Fin 4) : eval x (pderiv r (u * F)) = eval x u * eval x (pderiv r F) := by
    simp only [pderiv_mul, map_add, map_mul, hF, mul_zero, zero_add]
  have hp2 (r t : Fin 4) : eval x (pderiv t (pderiv r (u * F))) =
      eval x u * eval x (pderiv t (pderiv r F)) +
        eval x (pderiv t u) * eval x (pderiv r F) + eval x (pderiv r u) * eval x (pderiv t F) := by
    simp only [pderiv_mul, map_add, map_mul, hF, mul_zero, zero_add]; ring
  simp only [additiveRatioPDEComplex, map_sub, map_mul, hp1, hp2]; ring

private lemma additiveRatioPDEComplex_eval_split_add_eq_zero {x : Fin 4 → ℂ}
    {h₄ g₄ A B : MvPolynomial (Fin 4) ℂ} (hh : eval x h₄ = 0) (hg : eval x g₄ = 0)
    (hh2 : pderiv 2 h₄ = 0) (hh3 : pderiv 3 h₄ = 0)
    (hg0 : pderiv 0 g₄ = 0) (hg1 : pderiv 1 g₄ = 0) :
    eval x (additiveRatioPDEComplex 0 1 2 3 (A * h₄ + B * g₄)) = 0 := by
  have hp_hi (i : Fin 4) (hgi : pderiv i g₄ = 0) :
      eval x (pderiv i (A * h₄ + B * g₄)) = eval x A * eval x (pderiv i h₄) := by
    simp [hgi, hh, hg]
  have hp_hj (j : Fin 4) (hhj : pderiv j h₄ = 0) :
      eval x (pderiv j (A * h₄ + B * g₄)) = eval x B * eval x (pderiv j g₄) := by
    simp [hhj, hh, hg]
  have hp2 (i j : Fin 4) (hhj : pderiv j h₄ = 0) (hgi : pderiv i g₄ = 0) :
      eval x (pderiv j (pderiv i (A * h₄ + B * g₄))) =
        eval x (pderiv j A) * eval x (pderiv i h₄) +
          eval x (pderiv i B) * eval x (pderiv j g₄) := by
    have hcomm : pderiv j (pderiv i h₄) = 0 := by rw [pderiv_comm, hhj, map_zero]
    simp [hhj, hcomm, hgi, hh, hg]; ring
  simp only [additiveRatioPDEComplex, map_sub, map_mul, hp_hi 0 hg0, hp_hi 1 hg1, hp_hj 2 hh2,
    hp_hj 3 hh3, hp2 0 2 hh2 hg0, hp2 1 2 hh2 hg1, hp2 0 3 hh3 hg0, hp2 1 3 hh3 hg1]
  ring

private lemma pderiv_rename_eq_zero_of_notMem_range {f : Fin 2 → Fin 4} {r : Fin 4}
    (hr : ∀ k : Fin 2, f k ≠ r) (p : MvPolynomial (Fin 2) ℂ) :
    pderiv r (MvPolynomial.rename f p) = 0 :=
  MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hm ↦ by
    obtain ⟨t, _, ht⟩ := MvPolynomial.mem_vars_rename f p hm; exact hr t ht

/-- **Purely algebraic product-fiber vanishing.** If $h, g \in \mathbb{C}[X_0, X_1]$ are
irreducible and $F \in \mathbb{C}[X_0, X_1, X_2, X_3]$ vanishes on $Z(h) \times Z(g)$, then
`additiveRatioPDEComplex 0 1 2 3 F` vanishes on $Z(h) \times Z(g)$. -/
theorem additiveRatioPDEComplex_eval_eq_zero_of_product_subset
    {F : MvPolynomial (Fin 4) ℂ} {h g : MvPolynomial (Fin 2) ℂ}
    (hh : Irreducible h) (hg : Irreducible g)
    (hsub : ∀ a b c d : ℂ, eval ![a, b] h = 0 → eval ![c, d] g = 0 → eval ![a, b, c, d] F = 0) :
    ∀ a b c d : ℂ, eval ![a, b] h = 0 → eval ![c, d] g = 0 →
      eval ![a, b, c, d] (additiveRatioPDEComplex 0 1 2 3 F) = 0 := by
  classical
  obtain ⟨i_h, hi_h⟩ := exists_pderiv_ne_zero_of_irreducible hh
  obtain ⟨j_g, hj_g⟩ := exists_pderiv_ne_zero_of_irreducible hg
  have hd_h : 0 < h.degreeOf i_h := degreeOf_pos_of_pderiv_ne_zero hi_h
  have hd_g : 0 < g.degreeOf j_g := degreeOf_pos_of_pderiv_ne_zero hj_g
  let h₄ := MvPolynomial.rename (Fin.castAdd 2) h; let g₄ := MvPolynomial.rename (Fin.natAdd 2) g
  let i₄ : Fin 4 := Fin.castAdd 2 i_h; let j₄ : Fin 4 := Fin.natAdd 2 j_g
  have hcast_inj : Function.Injective (Fin.castAdd 2 : Fin 2 → Fin 4) := Fin.castAdd_injective 2 2
  have hnat_inj : Function.Injective (Fin.natAdd 2 : Fin 2 → Fin 4) := Fin.natAdd_injective 2 2
  have hij : i₄ ≠ j₄ := fun heq ↦ by
    have := congrArg Fin.val heq
    simp only [i₄, j₄, Fin.val_castAdd, Fin.val_natAdd] at this; omega
  have hh₄_deg : 0 < (MvPolynomial.finSuccEquiv' ℂ i₄ h₄).natDegree := by
    rw [natDegree_finSuccEquiv', MvPolynomial.degreeOf_rename_of_injective hcast_inj]; exact hd_h
  have hg₄_deg : 0 < (MvPolynomial.finSuccEquiv' ℂ j₄ g₄).natDegree := by
    rw [natDegree_finSuccEquiv', MvPolynomial.degreeOf_rename_of_injective hnat_inj]; exact hd_g
  obtain ⟨N₁, U₁, R₁p, hR₁p_deg, _, hdiv₁⟩ := exists_pseudo_div_eq_mul_add_aux
    (fun _ : MvPolynomial (Fin 3) ℂ ↦ True) trivial (fun _ _ _ _ ↦ trivial)
    (MvPolynomial.finSuccEquiv' ℂ i₄ h₄) hh₄_deg (fun _ _ _ ↦ trivial)
    (MvPolynomial.finSuccEquiv' ℂ i₄ F).natDegree (MvPolynomial.finSuccEquiv' ℂ i₄ F) le_rfl
    (fun _ ↦ trivial)
  let L₂ := MvPolynomial.rename i_h.succAbove (MvPolynomial.finSuccEquiv' ℂ i_h h).leadingCoeff
  let L_h := MvPolynomial.rename (Fin.castAdd 2) L₂
  let Q₁ := (MvPolynomial.finSuccEquiv' ℂ i₄).symm U₁; let R₁ :=
    (MvPolynomial.finSuccEquiv' ℂ i₄).symm R₁p
  have hdiv₁_mv : L_h ^ N₁ * F = Q₁ * h₄ + R₁ := by
    have h1 := congrArg (MvPolynomial.finSuccEquiv' ℂ i₄).symm hdiv₁
    simp only [map_mul, map_pow, map_add, finSuccEquiv'_symm_C, AlgEquiv.symm_apply_apply] at h1
    rwa [rename_finSuccEquiv'_leadingCoeff_emb (Fin.castAdd 2) hcast_inj i_h] at h1
  have hR₁_deg : R₁.degreeOf i₄ < h.degreeOf i_h := by
    have hnat : R₁p.natDegree = R₁.degreeOf i₄ := by
      rw [← natDegree_finSuccEquiv' i₄ R₁, show MvPolynomial.finSuccEquiv' ℂ i₄ R₁ = R₁p from
        (MvPolynomial.finSuccEquiv' ℂ i₄).apply_symm_apply R₁p]
    rw [← hnat]
    rwa [natDegree_finSuccEquiv', MvPolynomial.degreeOf_rename_of_injective hcast_inj] at hR₁p_deg
  obtain ⟨w, hw⟩ := (Fin.eq_self_or_eq_succAbove j₄ i₄).resolve_left hij
  let P_pred : MvPolynomial (Fin 3) ℂ → Prop := fun a ↦ a.degreeOf w < h.degreeOf i_h
  have hPsub : ∀ a b, P_pred a → P_pred b → P_pred (a - b) := fun a b ha hb ↦ by
    change (a - b).degreeOf w < h.degreeOf i_h; rw [sub_eq_add_neg]
    refine (MvPolynomial.degreeOf_add_le w a (-b)).trans_lt (max_lt ha ?_)
    have hneg : (-b).degreeOf w = b.degreeOf w := by
      simp only [MvPolynomial.degreeOf_eq_sup, MvPolynomial.support_neg]
    exact hneg ▸ hb
  have hg₄_i₄ : g₄.degreeOf i₄ = 0 := Nat.eq_zero_of_le_zero <| by
    by_contra! hpos
    obtain ⟨t, _, ht⟩ := MvPolynomial.mem_vars_rename (Fin.natAdd 2) g
      (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hpos.ne')
    have hval := congrArg Fin.val ht
    change (Fin.natAdd 2 t : ℕ) = (Fin.castAdd 2 i_h : ℕ) at hval
    rw [Fin.val_natAdd, Fin.val_castAdd] at hval; omega
  have hg₄_coeff_deg : ∀ k, ((MvPolynomial.finSuccEquiv' ℂ j₄ g₄).coeff k).degreeOf w = 0 :=
    fun k ↦ Nat.eq_zero_of_le_zero <| (degreeOf_coeff_finSuccEquiv' j₄ g₄ k w).trans <| by
      rw [← hw]; exact hg₄_i₄.le
  obtain ⟨N₂, U₂, Sp, hSp_deg, hSp_P, hdiv₂⟩ := exists_pseudo_div_eq_mul_add_aux
    P_pred (by simpa [P_pred] using hd_h) hPsub (MvPolynomial.finSuccEquiv' ℂ j₄ g₄) hg₄_deg
    (fun a k ha ↦ (MvPolynomial.degreeOf_mul_le w _ _).trans_lt (by
      rw [hg₄_coeff_deg k, zero_add]; exact ha))
    (MvPolynomial.finSuccEquiv' ℂ j₄ R₁).natDegree (MvPolynomial.finSuccEquiv' ℂ j₄ R₁) le_rfl
    (fun m ↦ (degreeOf_coeff_finSuccEquiv' j₄ R₁ m w).trans_lt (by rwa [← hw]))
  let M₂ := MvPolynomial.rename j_g.succAbove (MvPolynomial.finSuccEquiv' ℂ j_g g).leadingCoeff
  let M_g := MvPolynomial.rename (Fin.natAdd 2) M₂
  let B₀ := (MvPolynomial.finSuccEquiv' ℂ j₄).symm U₂; let S :=
    (MvPolynomial.finSuccEquiv' ℂ j₄).symm Sp
  have hdiv₂_mv : M_g ^ N₂ * R₁ = B₀ * g₄ + S := by
    have h2 := congrArg (MvPolynomial.finSuccEquiv' ℂ j₄).symm hdiv₂
    simp only [map_mul, map_pow, map_add, finSuccEquiv'_symm_C, AlgEquiv.symm_apply_apply] at h2
    rwa [rename_finSuccEquiv'_leadingCoeff_emb (Fin.natAdd 2) hnat_inj j_g] at h2
  have hS_deg_j : S.degreeOf j₄ < g.degreeOf j_g := by
    have hnat : Sp.natDegree = S.degreeOf j₄ := by
      rw [← natDegree_finSuccEquiv' j₄ S, show MvPolynomial.finSuccEquiv' ℂ j₄ S = Sp from
        (MvPolynomial.finSuccEquiv' ℂ j₄).apply_symm_apply Sp]
    rw [← hnat]
    rwa [natDegree_finSuccEquiv', MvPolynomial.degreeOf_rename_of_injective hnat_inj] at hSp_deg
  have hS_deg_i : S.degreeOf i₄ < h.degreeOf i_h := by
    rw [show S = (Sp.map (MvPolynomial.rename j₄.succAbove).toRingHom).eval (X j₄) from by
      simpa [S] using finSuccEquiv'_symm_apply j₄ Sp, Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine (MvPolynomial.degreeOf_sum_le i₄ _ _).trans_lt
      ((Finset.sup_lt_iff hd_h).mpr fun m _ ↦ ?_)
    rw [Polynomial.coeff_map]; refine (MvPolynomial.degreeOf_mul_le i₄ _ _).trans_lt ?_
    rw [MvPolynomial.degreeOf_X_pow_of_ne m hij, hw]
    change (MvPolynomial.rename j₄.succAbove (Sp.coeff m)).degreeOf (j₄.succAbove w) + 0 <
      h.degreeOf i_h
    rw [MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective]
    simpa using hSp_P m
  have hcomp_cast (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) ∘ Fin.castAdd 2 = ![a, b] :=
    funext fun k ↦ by fin_cases k <;> rfl
  have hcomp_nat (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) ∘ Fin.natAdd 2 = ![c, d] :=
    funext fun k ↦ by fin_cases k <;> rfl
  have hS_van : ∀ a b c d : ℂ, eval ![a, b] h = 0 → eval ![c, d] g = 0 →
      eval ![a, b, c, d] S = 0 := fun a b c d hab hcd ↦ by
    have h1 := congrArg (eval ![a, b, c, d]) hdiv₁_mv
    have h2 := congrArg (eval ![a, b, c, d]) hdiv₂_mv
    simp only [map_mul, map_pow, map_add, h₄, g₄, MvPolynomial.eval_rename, hcomp_cast, hcomp_nat,
      hsub a b c d hab hcd, mul_zero, hab, hcd, zero_add] at h1 h2
    rw [← h1, mul_zero] at h2; exact h2.symm
  have hS_head : ∀ a b : ℂ, eval ![a, b] h = 0 → specHead a b S = 0 := fun a b hab ↦
    eq_zero_of_eval_eq_zero_on_irreducible_of_degreeOf_lt hg hj_g
      ((degreeOf_specHead_le a b S j_g).trans_lt hS_deg_j) fun y hy ↦ by
        rw [← vec2_eta y, eval_specHead]; exact hS_van a b (y 0) (y 1) hab (by rwa [vec2_eta])
  have hS_zero : S = 0 := by
    suffices hsplit : splitTailOverHead S = 0 from
      splitTailOverHead.injective (by simpa using hsplit)
    apply MvPolynomial.ext; intro μ; rw [AddMonoidAlgebra.coeff_zero]
    refine eq_zero_of_eval_eq_zero_on_irreducible_of_degreeOf_lt hh hi_h
      ((degreeOf_coeff_splitTailOverHead S μ i_h).trans_lt hS_deg_i) fun x hx ↦ ?_
    have hmap := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff μ)
      (mapAlgHom_eval_splitTailOverHead (x 0) (x 1) S)
    rw [MvPolynomial.mapAlgHom_apply, MvPolynomial.coeff_map, MvPolynomial.coe_aeval_eq_eval,
      hS_head (x 0) (x 1) (vec2_eta x ▸ hx), AddMonoidAlgebra.coeff_zero] at hmap
    simpa [vec2_eta] using hmap
  let A := M_g ^ N₂ * Q₁
  have hcomb : L_h ^ N₁ * M_g ^ N₂ * F = A * h₄ + B₀ * g₄ := by
    calc L_h ^ N₁ * M_g ^ N₂ * F = M_g ^ N₂ * (L_h ^ N₁ * F) := by ring
      _ = M_g ^ N₂ * (Q₁ * h₄ + R₁) := by rw [hdiv₁_mv]
      _ = A * h₄ + M_g ^ N₂ * R₁ := by simp only [A]; ring
      _ = A * h₄ + (B₀ * g₄ + S) := by rw [hdiv₂_mv]
      _ = A * h₄ + B₀ * g₄ := by rw [hS_zero, add_zero]
  have hL₂_rel := isRelPrime_leadingCoeff_finSuccEquiv' hh hi_h
  have hM₂_rel := isRelPrime_leadingCoeff_finSuccEquiv' hg hj_g
  have hvan_off : ∀ a b c d : ℂ, eval ![a, b] h = 0 → eval ![c, d] g = 0 →
      eval ![a, b] L₂ ≠ 0 → eval ![c, d] M₂ ≠ 0 →
      eval ![a, b, c, d] (additiveRatioPDEComplex 0 1 2 3 F) = 0 :=
        fun a b c d hab hcd hLnz hMnz ↦ by
    have hxh : eval ![a, b, c, d] h₄ = 0 := by
      simpa [h₄, MvPolynomial.eval_rename, hcomp_cast] using hab
    have hxg : eval ![a, b, c, d] g₄ = 0 := by
      simpa [g₄, MvPolynomial.eval_rename, hcomp_nat] using hcd
    have h_lhs := additiveRatioPDEComplex_eval_mul_of_eval_zero (u := L_h ^ N₁ * M_g ^ N₂)
      (hsub a b c d hab hcd)
    have h_rhs := additiveRatioPDEComplex_eval_split_add_eq_zero (A := A) (B := B₀) hxh hxg
      (pderiv_rename_eq_zero_of_notMem_range (fun k hk ↦ by fin_cases k <;> simp at hk) h)
      (pderiv_rename_eq_zero_of_notMem_range (fun k hk ↦ by fin_cases k <;> simp at hk) h)
      (pderiv_rename_eq_zero_of_notMem_range (fun k hk ↦ by fin_cases k <;> simp at hk) g)
      (pderiv_rename_eq_zero_of_notMem_range (fun k hk ↦ by fin_cases k <;> simp at hk) g)
    rw [← hcomb] at h_rhs; rw [h_rhs] at h_lhs
    refine (mul_eq_zero.mp h_lhs.symm).resolve_left (pow_ne_zero 3 ?_)
    simp only [map_mul, map_pow, L_h, M_g, MvPolynomial.eval_rename, hcomp_cast, hcomp_nat]
    exact mul_ne_zero (pow_ne_zero N₁ hLnz) (pow_ne_zero N₂ hMnz)
  have hvan_head_nz : ∀ a b : ℂ, eval ![a, b] h = 0 → eval ![a, b] L₂ ≠ 0 →
      ∀ c d : ℂ, eval ![c, d] g = 0 →
        eval ![a, b, c, d] (additiveRatioPDEComplex 0 1 2 3 F) = 0 := by
    intro a b hab hLnz c d hcd
    obtain ⟨q, hq⟩ := dvd_of_eval_eq_zero_on_irreducible_diff_finite
      (q := specHead a b (additiveRatioPDEComplex 0 1 2 3 F)) hg hM₂_rel fun y hy hMy ↦ by
        rw [← vec2_eta y, eval_specHead]
        exact hvan_off a b (y 0) (y 1) hab (by rwa [vec2_eta]) hLnz (by rwa [vec2_eta])
    have hev := congrArg (eval ![c, d]) hq
    rw [eval_specHead, map_mul, hcd, zero_mul] at hev; exact hev
  intro a b c d hab hcd
  obtain ⟨q, hq⟩ := dvd_of_eval_eq_zero_on_irreducible_diff_finite
    (q := specTail c d (additiveRatioPDEComplex 0 1 2 3 F)) hh hL₂_rel fun x hx hLx ↦ by
      rw [← vec2_eta x, eval_specTail]
      exact hvan_head_nz (x 0) (x 1) (by rwa [vec2_eta]) (by rwa [vec2_eta]) c d hcd
  have hev := congrArg (eval ![a, b]) hq
  rw [eval_specTail, map_mul, hab, zero_mul] at hev; exact hev

end ProductVanishing

section ExceptionalCurves

private lemma sum_sylvester_weight_eq_mul {m n : ℕ} (σ : Equiv.Perm (Fin (m + n)))
    (h_left : ∀ j : Fin m, (σ (Fin.castAdd n j) : ℕ) ≤ (j : ℕ) + n)
    (h_right : ∀ k : Fin n, (σ (Fin.natAdd m k) : ℕ) ≤ m + (k : ℕ)) :
    (∑ j : Fin m, (n + (j : ℕ) - (σ (Fin.castAdd n j) : ℕ))) +
      (∑ k : Fin n, (m + (k : ℕ) - (σ (Fin.natAdd m k) : ℕ))) = m * n := by
  have hperm := Equiv.sum_comp σ (fun x : Fin (m + n) ↦ (x : ℕ))
  rw [Fin.sum_univ_add, Fin.sum_univ_add] at hperm
  have hsum_left : ∑ j : Fin m,
      ((n + (j : ℕ) - (σ (Fin.castAdd n j) : ℕ)) + (σ (Fin.castAdd n j) : ℕ)) =
      ∑ j : Fin m, (n + (j : ℕ)) :=
    Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (by have := h_left j; omega)
  have hsum_right : ∑ k : Fin n,
      ((m + (k : ℕ) - (σ (Fin.natAdd m k) : ℕ)) + (σ (Fin.natAdd m k) : ℕ)) =
      ∑ k : Fin n, (m + (k : ℕ)) :=
    Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (h_right k)
  simp only [Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hperm hsum_left hsum_right
  have := Nat.mul_comm n m; omega

private lemma totalDegree_resultant_le_mul {R σ : Type*} [CommRing R]
    {m n dP dQ : ℕ} (hm : m ≤ dP) (hn : n ≤ dQ) {P Q : Polynomial (MvPolynomial σ R)}
    (hP : ∀ i ≤ m, (P.coeff i).totalDegree ≤ dP - i)
    (hQ : ∀ j ≤ n, (Q.coeff j).totalDegree ≤ dQ - j) :
    (P.resultant Q m n).totalDegree ≤ dP * dQ := by
  classical
  rw [Polynomial.resultant, Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun π _ ↦ ?_
  have hzsmul (u : ℤˣ) (x : MvPolynomial σ R) : (u • x).totalDegree ≤ x.totalDegree := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simp only [Units.neg_smul, one_smul, MvPolynomial.totalDegree, MvPolynomial.support_neg,
        le_rfl]
  refine (hzsmul (Equiv.Perm.sign π) _).trans ?_
  by_cases hprod : (∏ j : Fin (m + n), Polynomial.sylvester P Q m n (π j) j) = 0
  · simp [hprod]
  have hne (j : Fin (m + n)) : Polynomial.sylvester P Q m n (π j) j ≠ 0 :=
    fun hj ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  have h_left (j : Fin m) : (π (Fin.castAdd n j) : ℕ) ≤ (j : ℕ) + n ∧
      (Polynomial.sylvester P Q m n (π (Fin.castAdd n j)) (Fin.castAdd n j)).totalDegree ≤
        (dQ - n) + (n + (j : ℕ) - (π (Fin.castAdd n j) : ℕ)) := by
    have hj := hne (Fin.castAdd n j)
    rw [Polynomial.sylvester_apply_of_lt P Q _ _ (by simp)] at hj ⊢
    split_ifs at hj ⊢ with hcond
    · rw [Fin.val_castAdd] at hcond ⊢; exact ⟨hcond.2, (hQ _ (by omega)).trans (by omega)⟩
    · exact (hj rfl).elim
  have h_right (k : Fin n) : (π (Fin.natAdd m k) : ℕ) ≤ m + (k : ℕ) ∧
      (Polynomial.sylvester P Q m n (π (Fin.natAdd m k)) (Fin.natAdd m k)).totalDegree ≤
        (dP - m) + (m + (k : ℕ) - (π (Fin.natAdd m k) : ℕ)) := by
    have hk := hne (Fin.natAdd m k)
    rw [Polynomial.sylvester_apply_of_le P Q _ _ (by simp)] at hk ⊢
    split_ifs at hk ⊢ with hcond
    · rw [Fin.val_natAdd] at hcond ⊢; refine ⟨hcond.2, ?_⟩
      rw [show (π (Fin.natAdd m k) : ℕ) + m - (m + (k : ℕ)) =
          (π (Fin.natAdd m k) : ℕ) - (k : ℕ) by omega]
      exact (hP _ (by omega)).trans (by omega)
    · exact (hk rfl).elim
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_; rw [Fin.sum_univ_add]
  have hsum :
      (∑ j : Fin m, (Polynomial.sylvester P Q m n (π (Fin.castAdd n j))
        (Fin.castAdd n j)).totalDegree) +
        (∑ k : Fin n, (Polynomial.sylvester P Q m n (π (Fin.natAdd m k))
          (Fin.natAdd m k)).totalDegree) ≤
      (∑ j : Fin m, ((dQ - n) + (n + (j : ℕ) - (π (Fin.castAdd n j) : ℕ)))) +
        (∑ k : Fin n, ((dP - m) + (m + (k : ℕ) - (π (Fin.natAdd m k) : ℕ)))) :=
    Nat.add_le_add (Finset.sum_le_sum fun j _ ↦ (h_left j).2)
      (Finset.sum_le_sum fun k _ ↦ (h_right k).2)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul,
    smul_eq_mul] at hsum
  have hw := sum_sylvester_weight_eq_mul π (fun j ↦ (h_left j).1) (fun k ↦ (h_right k).1)
  refine hsum.trans ?_; zify [hm, hn]; nlinarith

private lemma exists_resultant_factor_Fin4 {F D : MvPolynomial (Fin 4) ℂ}
    (hF : Irreducible F) (hndvd : ¬ (F ∣ D)) (r : Fin 4) (hr : pderiv r F ≠ 0) (s : Fin 3) :
    ∃ w : MvPolynomial (Fin 2) ℂ, w ≠ 0 ∧ w.totalDegree ≤ F.totalDegree * D.totalDegree ∧
      ∀ u : Fin 2 → ℂ, Set.Infinite {t : ℂ | ∃ z : ℂ,
        eval (Fin.insertNth r z (Fin.insertNth s t u)) F = 0 ∧
        eval (Fin.insertNth r z (Fin.insertNth s t u)) D = 0} → eval u w = 0 := by
  classical
  let e_r := MvPolynomial.finSuccEquiv' ℂ r; let F_r := e_r F; let D_r := e_r D
  have hF_r_irr : Irreducible F_r := (MulEquiv.irreducible_iff e_r.toMulEquiv).mpr hF
  have hndvd_r : ¬ (F_r ∣ D_r) := fun h ↦ hndvd (by simpa [F_r, D_r] using map_dvd e_r.symm h)
  have hF_r_deg_pos : 0 < F_r.natDegree := by
    rw [show F_r = MvPolynomial.finSuccEquiv' ℂ r F from rfl, natDegree_finSuccEquiv']
    exact degreeOf_pos_of_pderiv_ne_zero hr
  have hF_r_prim : F_r.IsPrimitive := hF_r_irr.isPrimitive hF_r_deg_pos.ne'
  let R₃ := MvPolynomial (Fin 3) ℂ; let K := FractionRing R₃; let ι := algebraMap R₃ K
  have hF_K_irr : Irreducible (F_r.map ι) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := K) hF_r_prim).mp
      hF_r_irr
  have hndvd_K : ¬ (F_r.map ι ∣ D_r.map ι) := by
    rwa [← Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map K hF_r_prim]
  have hres_K_ne : (F_r.map ι).resultant (D_r.map ι) ≠ 0 :=
    Polynomial.resultant_ne_zero _ _ (hF_K_irr.coprime_iff_not_dvd.mpr hndvd_K)
  have hinj : Function.Injective ι := IsFractionRing.injective R₃ K
  have hres_ne : F_r.resultant D_r ≠ 0 := fun h0 ↦ hres_K_ne <| by
    change Polynomial.resultant (F_r.map ι) (D_r.map ι)
      (F_r.map ι).natDegree (D_r.map ι).natDegree = 0
    rw [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.resultant_map_map, show F_r.resultant D_r = 0 from h0, map_zero]
  let R_r : R₃ := F_r.resultant D_r
  have hR_deg : R_r.totalDegree ≤ F.totalDegree * D.totalDegree := totalDegree_resultant_le_mul
    ((natDegree_finSuccEquiv' r F).symm ▸ MvPolynomial.degreeOf_le_totalDegree F r)
    ((natDegree_finSuccEquiv' r D).symm ▸ MvPolynomial.degreeOf_le_totalDegree D r)
    (fun i hi ↦ totalDegree_coeff_finSuccEquiv'_le_sub r F
      (hi.trans ((natDegree_finSuccEquiv' r F).symm ▸ MvPolynomial.degreeOf_le_totalDegree F r)))
    (fun j hj ↦ totalDegree_coeff_finSuccEquiv'_le_sub r D
      (hj.trans ((natDegree_finSuccEquiv' r D).symm ▸ MvPolynomial.degreeOf_le_totalDegree D r)))
  let P := MvPolynomial.finSuccEquiv' ℂ s R_r
  have hP_ne : P ≠ 0 := (MvPolynomial.finSuccEquiv' ℂ s).map_ne_zero_iff.mpr hres_ne
  let k := P.natDegree
  obtain ⟨p, q, _, _, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant F_r D_r le_rfl le_rfl
    (Or.inl hF_r_deg_pos.ne')
  have hpq_mv : F * e_r.symm p + D * e_r.symm q = MvPolynomial.rename r.succAbove R_r := by
    have := congrArg e_r.symm hpq; simpa [F_r, D_r, R_r, e_r] using this
  have hcoeff_le : (P.coeff k).totalDegree ≤ R_r.totalDegree := by
    by_cases h0 : P.coeff k = 0
    · simp [h0]
    · have := totalDegree_coeff_finSuccEquiv'_add_le s R_r h0
      change (P.coeff k).totalDegree + k ≤ R_r.totalDegree at this; omega
  refine ⟨P.coeff k, Polynomial.leadingCoeff_ne_zero.mpr hP_ne, hcoeff_le.trans hR_deg,
    fun u hS_inf ↦ ?_⟩
  let Pu : Polynomial ℂ := P.map (eval u)
  have hPu_zero : Pu = 0 := by
    by_contra hPu_ne; refine hS_inf (Pu.roots.toFinset.finite_toSet.subset ?_)
    rintro t ⟨z, hzF, hzD⟩
    let x := Fin.insertNth (α := fun _ ↦ ℂ) r z (Fin.insertNth (α := fun _ ↦ ℂ) s t u)
    have hx := congrArg (eval x) hpq_mv
    simp only [x, map_add, map_mul, hzF, hzD, zero_mul, add_zero, MvPolynomial.eval_rename] at hx
    have hcomp : x ∘ r.succAbove = Fin.insertNth s t u := by ext a; simp [x]
    rw [hcomp] at hx
    have hPu_t : Pu.IsRoot t := by
      rw [Polynomial.IsRoot.def]
      have hev := polynomial_eval_map_finSuccEquiv' (RingHom.id ℂ) s u t R_r
      change (P.map (eval u)).eval t = eval (Fin.insertNth s t u) R_r at hev; rw [hev, ← hx]
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPu_ne).mpr hPu_t)
  simpa [Pu] using congrArg (fun p : Polynomial ℂ ↦ p.coeff k) hPu_zero

private lemma exists_nonzero_specHead_coeff {F : MvPolynomial (Fin 4) ℂ} (hF : F ≠ 0) :
    ∃ A₁ : MvPolynomial (Fin 2) ℂ, A₁ ≠ 0 ∧ A₁.totalDegree ≤ F.totalDegree ∧
      ∀ a b : ℂ, eval ![a, b] A₁ ≠ 0 → specHead a b F ≠ 0 := by
  let F_split := splitTailOverHead F
  have hF_split_ne : F_split ≠ 0 := splitTailOverHead.map_ne_zero_iff.mpr hF
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin 2 →₀ ℕ, F_split.coeff μ ≠ 0 := by
    by_contra! hnone; exact hF_split_ne (MvPolynomial.ext _ _ fun μ ↦ by simp [hnone μ])
  refine ⟨F_split.coeff μ, hμ, ?_, fun a b ha hspec ↦ ?_⟩
  · classical
    have hsum : F_split.coeff μ =
        (∑ s ∈ F.support, splitTailOverHead (monomial s (F.coeff s))).coeff μ := by
      change (splitTailOverHead F).coeff μ = _; conv_lhs => rw [F.as_sum, map_sum]
    rw [hsum, MvPolynomial.coeff_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    rw [splitTailOverHead_monomial, MvPolynomial.coeff_monomial]; split_ifs
    · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)]
      have hle : s 0 + s 1 + s 2 + s 3 ≤ F.totalDegree := by
        simpa [Finsupp.sum_fintype, Fin.sum_univ_four] using MvPolynomial.le_totalDegree hs
      dsimp; omega
    · simp
  · have hmap := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff μ)
      (mapAlgHom_eval_splitTailOverHead a b F)
    simp only [MvPolynomial.mapAlgHom_apply, MvPolynomial.coeff_map,
      MvPolynomial.coe_aeval_eq_eval, hspec, AddMonoidAlgebra.coeff_zero] at hmap
    exact ha hmap

private noncomputable def swapPairsPerm : Equiv.Perm (Fin 4) where
  toFun := ![2, 3, 0, 1]; invFun := ![2, 3, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma exists_nonzero_specTail_coeff {F : MvPolynomial (Fin 4) ℂ} (hF : F ≠ 0) :
    ∃ B₁ : MvPolynomial (Fin 2) ℂ, B₁ ≠ 0 ∧ B₁.totalDegree ≤ F.totalDegree ∧
      ∀ c d : ℂ, eval ![c, d] B₁ ≠ 0 → specTail c d F ≠ 0 := by
  let F' := MvPolynomial.rename swapPairsPerm F
  have hF' : F' ≠ 0 := (MvPolynomial.renameEquiv ℂ swapPairsPerm).map_ne_zero_iff.mpr hF
  obtain ⟨B₁, hB₁_ne, hB₁_deg, hB₁_spec⟩ := exists_nonzero_specHead_coeff hF'
  refine ⟨B₁, hB₁_ne, hB₁_deg.trans (MvPolynomial.totalDegree_rename_le _ _),
    fun c d hcd hspec ↦ hB₁_spec c d hcd ?_⟩
  have h1 : (MvPolynomial.aeval ![C c, C d, X 0, X 1] :
        MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ).comp
        (MvPolynomial.rename swapPairsPerm) = MvPolynomial.aeval ![X 0, X 1, C c, C d] :=
    MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [swapPairsPerm]
  exact (AlgHom.congr_fun h1 F).trans hspec

/-- **Resultant extraction of exceptional curves.** Given an irreducible polynomial
$F \in \mathbb{C}[X_0, X_1, X_2, X_3]$ with all first partial derivatives nonzero and
$F \nmid \mathrm{additiveRatioPDEComplex}(0, 1, 2, 3, F)$, there exist nonzero bivariate
polynomials $U, V \in \mathbb{C}[X_0, X_1]$ of total degree at most $12 d^2 + d$ ($d = \deg F$)
such that `specHead a b F ≠ 0` whenever $U(a, b) \ne 0$, `specTail c d F ≠ 0` whenever
$V(c, d) \ne 0$, and every irreducible product-fiber pair $(h, g)$ with
$Z(h) \times Z(g) \subseteq Z(F)$ satisfies $h \mid U$ and $g \mid V$. -/
theorem exists_exceptionalCurvePolys_of_not_dvd_additiveRatioPDE
    {F : MvPolynomial (Fin 4) ℂ} (hF : Irreducible F)
    (hderiv : ∀ r : Fin 4, MvPolynomial.pderiv r F ≠ 0)
    (hndvd : ¬ (F ∣ additiveRatioPDEComplex 0 1 2 3 F)) :
    ∃ U V : MvPolynomial (Fin 2) ℂ, U ≠ 0 ∧ V ≠ 0 ∧
      U.totalDegree ≤ 12 * F.totalDegree ^ 2 + F.totalDegree ∧
      V.totalDegree ≤ 12 * F.totalDegree ^ 2 + F.totalDegree ∧
      (∀ a b : ℂ, eval ![a, b] U ≠ 0 → specHead a b F ≠ 0) ∧
      (∀ c d : ℂ, eval ![c, d] V ≠ 0 → specTail c d F ≠ 0) ∧
      (∀ h g : MvPolynomial (Fin 2) ℂ, Irreducible h → Irreducible g →
        (∀ a b c d : ℂ, eval ![a, b] h = 0 → eval ![c, d] g = 0 → eval ![a, b, c, d] F = 0) →
        h ∣ U ∧ g ∣ V) := by
  let D := additiveRatioPDEComplex 0 1 2 3 F
  have hD_deg : D.totalDegree ≤ 3 * F.totalDegree :=
    totalDegree_additiveRatioPDEComplex_le 0 1 2 3 F
  obtain ⟨u₃, hu₃_ne, hu₃_deg, hu₃_van⟩ := exists_resultant_factor_Fin4 hF hndvd 3 (hderiv 3) 2
  obtain ⟨u₂, hu₂_ne, hu₂_deg, hu₂_van⟩ := exists_resultant_factor_Fin4 hF hndvd 2 (hderiv 2) 2
  obtain ⟨v₁, hv₁_ne, hv₁_deg, hv₁_van⟩ := exists_resultant_factor_Fin4 hF hndvd 1 (hderiv 1) 0
  obtain ⟨v₀, hv₀_ne, hv₀_deg, hv₀_van⟩ := exists_resultant_factor_Fin4 hF hndvd 0 (hderiv 0) 0
  obtain ⟨A₁, hA₁_ne, hA₁_deg, hA₁_spec⟩ := exists_nonzero_specHead_coeff hF.ne_zero
  obtain ⟨B₁, hB₁_ne, hB₁_deg, hB₁_spec⟩ := exists_nonzero_specTail_coeff hF.ne_zero
  let U := u₃ * u₂ * A₁; let V := v₁ * v₀ * B₁
  have hdeg_bound (x y z : MvPolynomial (Fin 2) ℂ)
      (hx : x.totalDegree ≤ F.totalDegree * D.totalDegree)
      (hy : y.totalDegree ≤ F.totalDegree * D.totalDegree) (hz : z.totalDegree ≤ F.totalDegree) :
      (x * y * z).totalDegree ≤ 12 * F.totalDegree ^ 2 + F.totalDegree := by
    have h1 := (MvPolynomial.totalDegree_mul (x * y) z).trans
      (Nat.add_le_add_right (MvPolynomial.totalDegree_mul x y) _)
    have hFD : F.totalDegree * D.totalDegree ≤ 3 * F.totalDegree ^ 2 :=
      (Nat.mul_le_mul_left _ hD_deg).trans_eq (by ring)
    nlinarith
  refine ⟨U, V, mul_ne_zero (mul_ne_zero hu₃_ne hu₂_ne) hA₁_ne,
    mul_ne_zero (mul_ne_zero hv₁_ne hv₀_ne) hB₁_ne,
    hdeg_bound u₃ u₂ A₁ hu₃_deg hu₂_deg hA₁_deg, hdeg_bound v₁ v₀ B₁ hv₁_deg hv₀_deg hB₁_deg,
    fun a b hab ↦ hA₁_spec a b (fun h0 ↦ hab (by simp [U, h0])),
    fun c d hcd ↦ hB₁_spec c d (fun h0 ↦ hcd (by simp [V, h0])),
    fun h g hh hg hsub ↦ ?_⟩
  have hsubD := additiveRatioPDEComplex_eval_eq_zero_of_product_subset hh hg hsub
  have hboth (a b c d : ℂ) (hab : eval ![a, b] h = 0) (hcd : eval ![c, d] g = 0) :
      eval ![a, b, c, d] F = 0 ∧ eval ![a, b, c, d] D = 0 :=
    ⟨hsub a b c d hab hcd, hsubD a b c d hab hcd⟩
  have extract_dvd (p w : MvPolynomial (Fin 2) ℂ) (hp : Irreducible p)
      (hp_van : ∀ x : Fin 2 → ℂ, eval x p = 0 → eval x w = 0) : p ∣ w :=
    dvd_of_eval_eq_zero_on_irreducible_diff_finite hp isRelPrime_one_right
      fun x hx _ ↦ hp_van x hx
  have hins0 (z t : ℂ) : Fin.insertNth (0 : Fin 2) z (fun _ ↦ t) = ![z, t] :=
    funext fun k ↦ by fin_cases k <;> rfl
  have hins1 (z t : ℂ) : Fin.insertNth (1 : Fin 2) z (fun _ ↦ t) = ![t, z] :=
    funext fun k ↦ by fin_cases k <;> rfl
  have hhU : h ∣ U := by
    obtain ⟨j_g, hj_g⟩ := exists_pderiv_ne_zero_of_irreducible hg
    have hinf_g := exists_infinite_roots_of_irreducible_pderiv hg hj_g
    fin_cases j_g
    · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (extract_dvd h u₂ hh fun x hx ↦
        hu₂_van x ?_) u₃) A₁
      refine hinf_g.mono (by
        rintro t ⟨z, hz⟩; refine ⟨z, ?_⟩
        rw [show Fin.insertNth 2 z (Fin.insertNth 2 t x) = ![x 0, x 1, z, t] from
          funext fun k ↦ by fin_cases k <;> rfl]
        exact hboth (x 0) (x 1) z t (vec2_eta x ▸ hx) (hins0 z t ▸ hz))
    · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (extract_dvd h u₃ hh fun x hx ↦
        hu₃_van x ?_) u₂) A₁
      refine hinf_g.mono (by
        rintro t ⟨z, hz⟩; refine ⟨z, ?_⟩
        rw [show Fin.insertNth 3 z (Fin.insertNth 2 t x) = ![x 0, x 1, t, z] from
          funext fun k ↦ by fin_cases k <;> rfl]
        exact hboth (x 0) (x 1) t z (vec2_eta x ▸ hx) (hins1 z t ▸ hz))
  have hgV : g ∣ V := by
    obtain ⟨i_h, hi_h⟩ := exists_pderiv_ne_zero_of_irreducible hh
    have hinf_h := exists_infinite_roots_of_irreducible_pderiv hh hi_h
    fin_cases i_h
    · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (extract_dvd g v₀ hg fun y hy ↦
        hv₀_van y ?_) v₁) B₁
      refine hinf_h.mono (by
        rintro t ⟨z, hz⟩; refine ⟨z, ?_⟩
        rw [show Fin.insertNth 0 z (Fin.insertNth 0 t y) = ![z, t, y 0, y 1] from
          funext fun k ↦ by fin_cases k <;> rfl]
        exact hboth z t (y 0) (y 1) (hins0 z t ▸ hz) (vec2_eta y ▸ hy))
    · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (extract_dvd g v₁ hg fun y hy ↦
        hv₁_van y ?_) v₀) B₁
      refine hinf_h.mono (by
        rintro t ⟨z, hz⟩; refine ⟨z, ?_⟩
        rw [show Fin.insertNth 1 z (Fin.insertNth 0 t y) = ![t, z, y 0, y 1] from
          funext fun k ↦ by fin_cases k <;> rfl]
        exact hboth t z (y 0) (y 1) (hins1 z t ▸ hz) (vec2_eta y ▸ hy))
  exact ⟨hhU, hgV⟩

end ExceptionalCurves

end PaperLib.RealAlgebraic
