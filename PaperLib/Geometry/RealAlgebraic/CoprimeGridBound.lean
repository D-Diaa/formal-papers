module

public import PaperLib.Geometry.RealAlgebraic.ElekesSzaboBase
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Algebra.MvPolynomial.Equiv

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Coprime Polynomial Cartesian Grid Bounds and Real-vs-Complex Dichotomy

Quantitative Cartesian grid intersection bounds under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for common zeros of coprime complex multivariate polynomials
and for real hypersurfaces in $\mathbb{R}^4$:

1. **Multivariate resultant bound**: if $A \in \mathbb{C}[X_0, \dots, X_k]$ is irreducible with
   $\partial_i A \ne 0$ and $A \nmid B$, the Sylvester resultant in $X_i$ is nonzero of total
   degree $\le 2 \deg(A)\deg(B)$ and vanishes on projections of common zeros.
2. **Schwartz–Zippel grid bound**: a nonzero $k$-variable polynomial ($k \ge 1$) over an infinite
   field has at most $\deg(p) n^{k-1}$ zeros in $\prod_i S_i$ with $|S_i| \le n$.
3. **Uniform $O_D(n^{k-2})$ coprime grid bound**: induction on $k \ge 2$ from affine Bézout at
   $k = 2$ yields `coprimeGridConst k D * n ^ (k - 2)`, giving
   `HasCartesianGridBound 4 _ ((4 : ℝ) - 4 / 3) (coprimeGridConst 4 D : ℝ)` (exponent
   $8/3 = 4 - 4/3$) at $k = 4$.
4. **Real-vs-complex dichotomy in $\mathbb{R}^4$**: a real irreducible polynomial failing
   complex irreducibility splits into conjugate coprime factors with the same real zeros, and
   an everywhere singular real zero locus obeys a $4 \cdot \mathrm{coprimeGridConst}(4, d)$ bound.

## Main definitions

- `PaperLib.RealAlgebraic.coprimeGridConst`

## Main results

- `PaperLib.RealAlgebraic.exists_mul_add_mul_eq_C_resultant_eval_finSuccEquiv'`
- `PaperLib.RealAlgebraic.resultant_finSuccEquiv'_ne_zero_of_irreducible_not_dvd`
- `PaperLib.RealAlgebraic.card_piFinset_eval_eq_zero_le`
- `PaperLib.RealAlgebraic.coprimeGridConst_two`, `_succ`, `_mono`
- `PaperLib.RealAlgebraic.card_piFinset_inter_common_le_of_not_dvd`
- `PaperLib.RealAlgebraic.hasSemialgebraicGridBound_of_eval_eq_zero_and_not_dvd`
- `PaperLib.RealAlgebraic.exists_coprime_real_of_not_irreducible_map`
- `PaperLib.RealAlgebraic.hasSemialgebraicGridBound_of_not_irreducible_map`
- `PaperLib.RealAlgebraic.hasSemialgebraicGridBound_singularLocus_of_irreducible`

## References

* J. T. Schwartz (1980), *Fast probabilistic algorithms for verification of polynomial
  identities*, J. ACM **27**(4), 701–717.
* R. Zippel (1979), *Probabilistic algorithms for sparse polynomials*, EUROSAM '79, LNCS 72,
  Springer, pp. 216–226.
* D. Cox, J. Little, and D. O'Shea (2015), *Ideals, Varieties, and Algorithms*, 4th ed.,
  Springer, ISBN 978-3-319-16720-6.
-/

public section

open MvPolynomial Set
open PaperLib.Geometry.RealAlgebraic

namespace PaperLib.RealAlgebraic

/-! ### 1. Multivariate Resultant Nonvanishing and Degree Bound -/

section ResultantBounds

private lemma coeff_coeff_finSuccEquiv' {k : ℕ} (i : Fin (k + 1))
    (p : MvPolynomial (Fin (k + 1)) ℂ) (j : ℕ) (u : Fin k →₀ ℕ) :
    ((MvPolynomial.finSuccEquiv' ℂ i p).coeff j).coeff u =
      p.coeff (u.embDomain ⟨i.succAbove, Fin.succAbove_right_injective⟩ +
        Finsupp.single i j) := by
  classical
  have hm_self : (u.embDomain ⟨i.succAbove, Fin.succAbove_right_injective⟩ +
      Finsupp.single i j) i = j := by simp [Finsupp.embDomain_of_notMem_range]
  have hm_succ (l : Fin k) : (u.embDomain ⟨i.succAbove, Fin.succAbove_right_injective⟩ +
      Finsupp.single i j) (i.succAbove l) = u l := by
    simp [Finsupp.embDomain_apply, Fin.succAbove_ne i l]
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial s r =>
    let s' : Fin k →₀ ℕ := s.comapDomain i.succAbove Fin.succAbove_right_injective.injOn
    have hprod_eq : MvPolynomial.C r * ∏ l : Fin k, MvPolynomial.X l ^ s (i.succAbove l) =
        MvPolynomial.monomial s' r := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; congr 2
    have hmul_eq : MvPolynomial.finSuccEquiv' ℂ i (MvPolynomial.monomial s r) =
        Polynomial.C (MvPolynomial.monomial s' r) * Polynomial.X ^ s i := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_mul,
        MvPolynomial.finSuccEquiv'_C, Fin.prod_univ_succAbove _ i]
      simp only [map_mul, map_pow, map_prod, MvPolynomial.finSuccEquiv'_X_self,
        MvPolynomial.finSuccEquiv'_X_succAbove]
      have hCprod : Polynomial.C (MvPolynomial.C r) *
          ∏ l : Fin k, Polynomial.C (MvPolynomial.X l) ^ s (i.succAbove l) =
          Polynomial.C (MvPolynomial.monomial s' r) := by
        rw [← hprod_eq, map_mul, map_prod]; congr 1
        exact Finset.prod_congr rfl fun l _ ↦ (map_pow Polynomial.C _ _).symm
      calc _ = (Polynomial.C (MvPolynomial.C r) *
              ∏ l : Fin k, Polynomial.C (MvPolynomial.X l) ^ s (i.succAbove l)) *
              Polynomial.X ^ s i := by ring
        _ = _ := by rw [hCprod]
    have hcoeff_poly : (Polynomial.C (MvPolynomial.monomial s' r) * Polynomial.X ^ s i).coeff j =
        if s i = j then MvPolynomial.monomial s' r else 0 := by
      rw [mul_comm, Polynomial.coeff_X_pow_mul']
      by_cases hle : s i ≤ j
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
        by_cases heq : s i = j
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h), heq, Nat.sub_self,
            Polynomial.coeff_C_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
            Polynomial.coeff_C_of_ne_zero (by omega)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    conv_lhs => rw [hmul_eq, hcoeff_poly]
    split_ifs with hij
    · rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have heq_iff : s' = u ↔ s = u.embDomain ⟨i.succAbove, Fin.succAbove_right_injective⟩ +
          Finsupp.single i j := by
        refine ⟨fun hsu ↦ ?_, fun hsm ↦ by ext l; rw [Finsupp.comapDomain_apply,
          DFunLike.congr_fun hsm _, hm_succ l]⟩
        ext a; obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove i a
        · rw [hij, hm_self]
        · rw [hm_succ l, ← DFunLike.congr_fun hsu l, Finsupp.comapDomain_apply]
      simp [heq_iff]
    · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
        MvPolynomial.coeff_monomial]
      simp [show s ≠ u.embDomain ⟨i.succAbove, Fin.succAbove_right_injective⟩ +
        Finsupp.single i j from fun hsm ↦ hij (by rw [hsm, hm_self])]

private lemma totalDegree_coeff_finSuccEquiv'_add_le {k : ℕ} (i : Fin (k + 1))
    (p : MvPolynomial (Fin (k + 1)) ℂ) (j : ℕ)
    (hj : (MvPolynomial.finSuccEquiv' ℂ i p).coeff j ≠ 0) :
    ((MvPolynomial.finSuccEquiv' ℂ i p).coeff j).totalDegree + j ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree, Finset.sup_add (MvPolynomial.support_nonempty.mpr hj),
    Finset.sup_le_iff]
  intro u hu
  have hm_deg := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (by
    rw [← coeff_coeff_finSuccEquiv']; exact MvPolynomial.mem_support_iff.mp hu))
  rwa [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_embDomain,
    Finsupp.sum_single_index rfl] at hm_deg

private lemma totalDegree_coeff_finSuccEquiv'_le {k : ℕ} (i : Fin (k + 1))
    (p : MvPolynomial (Fin (k + 1)) ℂ) (j : ℕ) :
    ((MvPolynomial.finSuccEquiv' ℂ i p).coeff j).totalDegree ≤ p.totalDegree := by
  by_cases hj : (MvPolynomial.finSuccEquiv' ℂ i p).coeff j = 0
  · simp [hj]
  · exact (Nat.le_add_right _ _).trans (totalDegree_coeff_finSuccEquiv'_add_le i p j hj)

private lemma natDegree_finSuccEquiv'_le {k : ℕ} (i : Fin (k + 1))
    (p : MvPolynomial (Fin (k + 1)) ℂ) :
    (MvPolynomial.finSuccEquiv' ℂ i p).natDegree ≤ p.totalDegree := by
  by_cases h0 : MvPolynomial.finSuccEquiv' ℂ i p = 0
  · simp [h0]
  · exact (Nat.le_add_left _ _).trans (totalDegree_coeff_finSuccEquiv'_add_le i p _
      (Polynomial.leadingCoeff_ne_zero.mpr h0))

private lemma eval_map_finSuccEquiv' {k : ℕ} (i : Fin (k + 1)) (x' : Fin k → ℂ) (t : ℂ)
    (p : MvPolynomial (Fin (k + 1)) ℂ) :
    ((MvPolynomial.finSuccEquiv' ℂ i p).map
      (MvPolynomial.eval x' : MvPolynomial (Fin k) ℂ →+* ℂ)).eval t =
      MvPolynomial.eval (i.insertNth t x') p := by
  rw [show (MvPolynomial.eval x' : MvPolynomial (Fin k) ℂ →+* ℂ) =
    MvPolynomial.eval₂Hom (RingHom.id ℂ) x' from by ext <;> simp]
  simpa using MvPolynomial.polynomial_eval_map_finSuccEquiv' (RingHom.id ℂ) i x' t p

/-- If the $i$-th resultant condition holds, any common zero `(x', t)` of `A` and `B` annihilates
the univariate Sylvester resultant of `A` and `B` along coordinate `i` at `x'`. -/
theorem exists_mul_add_mul_eq_C_resultant_eval_finSuccEquiv' {k : ℕ} (i : Fin (k + 1))
    {A B : MvPolynomial (Fin (k + 1)) ℂ}
    (hdeg : (MvPolynomial.finSuccEquiv' ℂ i A).natDegree ≠ 0 ∨
      (MvPolynomial.finSuccEquiv' ℂ i B).natDegree ≠ 0)
    (x' : Fin k → ℂ) (t : ℂ)
    (hA : MvPolynomial.eval (i.insertNth t x') A = 0)
    (hB : MvPolynomial.eval (i.insertNth t x') B = 0) :
    MvPolynomial.eval x'
      (Polynomial.resultant (MvPolynomial.finSuccEquiv' ℂ i A)
        (MvPolynomial.finSuccEquiv' ℂ i B)) = 0 := by
  set eA := MvPolynomial.finSuccEquiv' ℂ i A; set eB := MvPolynomial.finSuccEquiv' ℂ i B
  obtain ⟨P, Q, _, _, hPQ⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant eA eB le_rfl le_rfl hdeg
  let ev : MvPolynomial (Fin k) ℂ →+* ℂ := MvPolynomial.eval x'
  have hmap := congrArg (fun f : Polynomial (MvPolynomial (Fin k) ℂ) ↦ (f.map ev).eval t) hPQ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hmap
  rw [eval_map_finSuccEquiv', hA, eval_map_finSuccEquiv', hB, zero_mul, zero_mul, add_zero] at hmap
  exact hmap.symm

private lemma totalDegree_resultant_finSuccEquiv'_le {k : ℕ} (i : Fin (k + 1))
    (A B : MvPolynomial (Fin (k + 1)) ℂ) :
    (Polynomial.resultant (MvPolynomial.finSuccEquiv' ℂ i A)
      (MvPolynomial.finSuccEquiv' ℂ i B)).totalDegree ≤
      (MvPolynomial.finSuccEquiv' ℂ i A).natDegree * B.totalDegree +
        (MvPolynomial.finSuccEquiv' ℂ i B).natDegree * A.totalDegree := by
  classical
  set eA := MvPolynomial.finSuccEquiv' ℂ i A; set eB := MvPolynomial.finSuccEquiv' ℂ i B
  set m := eA.natDegree; set n := eB.natDegree
  rw [Polynomial.resultant, Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans
    ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  rw [Fin.sum_univ_add]
  refine Nat.add_le_add
    ((Finset.sum_le_sum fun j₁ _ ↦ by
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs; exacts [totalDegree_coeff_finSuccEquiv'_le i B _, by simp]).trans_eq (by simp))
    ((Finset.sum_le_sum fun j₂ _ ↦ by
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs; exacts [totalDegree_coeff_finSuccEquiv'_le i A _, by simp]).trans_eq (by simp))

/-- If $A \in \mathbb{C}[X_0, \dots, X_k]$ is irreducible with $\partial_i A \ne 0$ and $A \nmid B$,
then the Sylvester resultant of $A$ and $B$ with respect to $X_i$ is nonzero, has total degree at
most $2 \deg(A) \deg(B)$, and vanishes on the projection of every common zero of $A$ and $B$. -/
theorem resultant_finSuccEquiv'_ne_zero_of_irreducible_not_dvd {k : ℕ} (i : Fin (k + 1))
    {A B : MvPolynomial (Fin (k + 1)) ℂ} (hA : Irreducible A)
    (hp : MvPolynomial.pderiv i A ≠ 0) (hndvd : ¬ (A ∣ B)) :
    Polynomial.resultant (MvPolynomial.finSuccEquiv' ℂ i A)
        (MvPolynomial.finSuccEquiv' ℂ i B) ≠ 0 ∧
      (Polynomial.resultant (MvPolynomial.finSuccEquiv' ℂ i A)
        (MvPolynomial.finSuccEquiv' ℂ i B)).totalDegree ≤ 2 * A.totalDegree * B.totalDegree ∧
      ∀ (x' : Fin k → ℂ) (t : ℂ),
        MvPolynomial.eval (i.insertNth t x') A = 0 →
        MvPolynomial.eval (i.insertNth t x') B = 0 →
        MvPolynomial.eval x'
          (Polynomial.resultant (MvPolynomial.finSuccEquiv' ℂ i A)
            (MvPolynomial.finSuccEquiv' ℂ i B)) = 0 := by
  let e := MvPolynomial.finSuccEquiv' ℂ i
  let eA := e A; let eB := e B; let R := Polynomial.resultant eA eB
  have hAe_irr : Irreducible eA := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hA
  have hAe_deriv : eA.derivative ≠ 0 := fun h0 ↦
    hp (e.injective (by rw [map_zero]; exact (MvPolynomial.finSuccEquiv'_pderiv A i).trans h0))
  have hAe_deg : eA.natDegree ≠ 0 := fun h0 ↦
    hAe_deriv (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
  have hAe_prim : eA.IsPrimitive := hAe_irr.isPrimitive hAe_deg
  have hndvd_e : ¬ (eA ∣ eB) :=
    fun ⟨q, hq⟩ ↦ hndvd ⟨e.symm q, e.injective (by simpa [eA, eB] using hq)⟩
  let S := MvPolynomial (Fin k) ℂ; let K := FractionRing S; let ι : S →+* K := algebraMap S K
  have hAe_K_irr : Irreducible (eA.map ι) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := K)
      hAe_prim).mp hAe_irr
  have hndvd_K : ¬ (eA.map ι ∣ eB.map ι) := by
    rwa [← Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map K hAe_prim]
  have hR_ne : R ≠ 0 := fun hR0 ↦
    Polynomial.resultant_ne_zero _ _ (hAe_K_irr.coprime_iff_not_dvd.mpr hndvd_K) (by
      have hinj := IsFractionRing.injective S K
      change Polynomial.resultant (eA.map ι) (eB.map ι) (eA.map ι).natDegree
        (eB.map ι).natDegree = 0
      rw [Polynomial.natDegree_map_eq_of_injective hinj eA,
        Polynomial.natDegree_map_eq_of_injective hinj eB, Polynomial.resultant_map_map]
      dsimp only [R] at hR0; rw [hR0, map_zero])
  have hR_deg : R.totalDegree ≤ 2 * A.totalDegree * B.totalDegree := by
    calc R.totalDegree
        ≤ eA.natDegree * B.totalDegree + eB.natDegree * A.totalDegree :=
          totalDegree_resultant_finSuccEquiv'_le i A B
      _ ≤ A.totalDegree * B.totalDegree + B.totalDegree * A.totalDegree := by
          gcongr; exacts [natDegree_finSuccEquiv'_le i A, natDegree_finSuccEquiv'_le i B]
      _ = 2 * A.totalDegree * B.totalDegree := by ring
  exact ⟨hR_ne, hR_deg, fun x' t hAx hBx ↦
    exists_mul_add_mul_eq_C_resultant_eval_finSuccEquiv' i (Or.inl hAe_deg) x' t hAx hBx⟩

end ResultantBounds

/-! ### 2. Schwartz–Zippel Cartesian Grid Bound -/

section SchwartzZippelGrid

/-- Every finite subset of the zero locus of a nonzero $k$-variable polynomial ($k \ge 1$) inside a
Cartesian grid $\prod_{i=1}^k S_i$ with $|S_i| \le n$ over an infinite field has cardinality at
most $\deg(p) n^{k - 1}$. -/
theorem card_piFinset_eval_eq_zero_le {K : Type*} [Field K] [Infinite K] {k : ℕ}
    {p : MvPolynomial (Fin k) K} (hp : p ≠ 0) (hk : 1 ≤ k) (n : ℕ)
    (S : Fin k → Finset K) (hS : ∀ i, (S i).card ≤ n)
    (F : Finset (Fin k → K)) (hF : F ⊆ Fintype.piFinset S)
    (hFeval : ∀ x ∈ F, MvPolynomial.eval x p = 0) :
    F.card ≤ p.totalDegree * n ^ (k - 1) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hF_empty : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hxF ↦
      Finset.notMem_empty _ (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hS ⟨0, hk⟩)) ▸
        Fintype.mem_piFinset.mp (hF hxF) ⟨0, hk⟩)
    simp [hF_empty]
  · choose T hST hTcard using fun i : Fin k ↦ Infinite.exists_superset_card_eq (S i) n (hS i)
    have hFT : F ⊆ (Fintype.piFinset T).filter (fun x ↦ MvPolynomial.eval x p = 0) :=
      fun x hxF ↦ Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        hST i (Fintype.mem_piFinset.mp (hF hxF) i), hFeval x hxF⟩
    have hsz := MvPolynomial.schwartz_zippel_sup_sum hp T
    have hsup_le : (p.support.sup fun s ↦ ∑ i : Fin k, ((s i : ℚ≥0) / ((T i).card : ℚ≥0))) ≤
        (p.totalDegree : ℚ≥0) / (n : ℚ≥0) := by
      refine Finset.sup_le fun s hs ↦ ?_
      simp_rw [hTcard, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      norm_cast; simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hs
    have hbound := hsz.trans hsup_le
    rw [show (∏ i : Fin k, ((T i).card : ℚ≥0)) = (n : ℚ≥0) ^ k by simp [hTcard]] at hbound
    have hmul := (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn) k)).mp hbound
    have hpow : (n : ℚ≥0) ^ k = (n : ℚ≥0) ^ (k - 1) * (n : ℚ≥0) := by
      conv_lhs => rw [(Nat.sub_add_cancel hk).symm, pow_succ]
    have hrhs : ((p.totalDegree : ℚ≥0) / (n : ℚ≥0)) * (n : ℚ≥0) ^ k =
        ((p.totalDegree * n ^ (k - 1) : ℕ) : ℚ≥0) := by
      rw [hpow, mul_left_comm, div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']; push_cast; ring
    rw [hrhs] at hmul
    exact (Finset.card_le_card hFT).trans (by exact_mod_cast hmul)

end SchwartzZippelGrid

/-! ### 3. Uniform Grid Bound for Coprime Complex Polynomials -/

section CoprimeComplexGrid

/-- Explicit degree constant $(k - 1)(2 D^3 + D^2)$ bounding the Cartesian grid intersection of
two coprime complex polynomials in $k \ge 2$ variables of total degree at most $D$. -/
@[expose]
def coprimeGridConst (k D : ℕ) : ℕ :=
  (k - 1) * (2 * D ^ 3 + D ^ 2)

/-- Base value of `PaperLib.RealAlgebraic.coprimeGridConst` at $k = 2$. -/
theorem coprimeGridConst_two (D : ℕ) : coprimeGridConst 2 D = 2 * D ^ 3 + D ^ 2 := by
  simp [coprimeGridConst]

/-- Step recurrence for `PaperLib.RealAlgebraic.coprimeGridConst` at $k \ge 1$. -/
theorem coprimeGridConst_succ {k : ℕ} (hk : 1 ≤ k) (D : ℕ) :
    coprimeGridConst (k + 1) D = coprimeGridConst k D + (2 * D ^ 3 + D ^ 2) := by
  cases k with | zero => omega | succ k => simp [coprimeGridConst, Nat.add_mul]

/-- Monotonicity of `PaperLib.RealAlgebraic.coprimeGridConst` in both $k$ and $D$. -/
theorem coprimeGridConst_mono {k₁ k₂ D₁ D₂ : ℕ} (hk : k₁ ≤ k₂) (hD : D₁ ≤ D₂) :
    coprimeGridConst k₁ D₁ ≤ coprimeGridConst k₂ D₂ :=
  Nat.mul_le_mul (Nat.sub_le_sub_right hk 1) (by gcongr)

private lemma finset_card_le_image_castSucc_mul {k n : ℕ}
    (S : Fin (k + 1) → Finset ℂ) (hSn : (S (Fin.last k)).card ≤ n)
    (G : Finset (Fin (k + 1) → ℂ)) (hGS : G ⊆ Fintype.piFinset S) :
    G.card ≤ (G.image (fun x ↦ x ∘ Fin.castSucc)).card * n := by
  classical
  let H := G.image (fun x ↦ x ∘ Fin.castSucc)
  calc G.card ≤ (H ×ˢ S (Fin.last k)).card := by
        refine Finset.card_le_card_of_injOn (fun x ↦ (x ∘ Fin.castSucc, x (Fin.last k)))
          (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,
            Fintype.mem_piFinset.mp (hGS hx) (Fin.last k)⟩))
          (fun x _ y _ hxy ↦ funext (Fin.lastCases (congrArg Prod.snd hxy)
            (fun m ↦ congrFun (congrArg Prod.fst hxy) m)))
    _ = H.card * (S (Fin.last k)).card := Finset.card_product _ _
    _ ≤ H.card * n := Nat.mul_le_mul_left _ hSn

private lemma insertNth_last_comp_castSucc {k : ℕ} (x : Fin (k + 1) → ℂ) :
    (Fin.last k).insertNth (x (Fin.last k)) (x ∘ Fin.castSucc) = x := by
  ext j; refine Fin.lastCases (by simp) (fun m ↦ ?_) j
  rw [← Fin.succAbove_last_apply m]; simp [Fin.succAbove_last_apply]

private lemma image_castSucc_subset_piFinset {k : ℕ} {S : Fin (k + 1) → Finset ℂ}
    {F G : Finset (Fin (k + 1) → ℂ)} (hGF : G ⊆ F) (hF : F ⊆ Fintype.piFinset S) :
    G.image (fun x ↦ x ∘ Fin.castSucc) ⊆ Fintype.piFinset (fun m : Fin k ↦ S m.castSucc) :=
  fun _ hy ↦ by
    obtain ⟨_, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun m ↦ Fintype.mem_piFinset.mp (hF (hGF hx)) m.castSucc

private lemma finset_card_le_image_castSucc_mul_of_eval_eq_zero {k d : ℕ}
    (p : MvPolynomial (Fin (k + 1)) ℂ)
    (hpdeg : (MvPolynomial.finSuccEquiv' ℂ (Fin.last k) p).natDegree ≤ d)
    (G : Finset (Fin (k + 1) → ℂ))
    (hG : ∀ x ∈ G, MvPolynomial.eval x p = 0 ∧
      (MvPolynomial.finSuccEquiv' ℂ (Fin.last k) p).map
        (MvPolynomial.eval (x ∘ Fin.castSucc) : MvPolynomial (Fin k) ℂ →+* ℂ) ≠ 0) :
    G.card ≤ (G.image (fun x ↦ x ∘ Fin.castSucc)).card * d := by
  classical
  let ep := MvPolynomial.finSuccEquiv' ℂ (Fin.last k) p
  let H := G.image (fun x ↦ x ∘ Fin.castSucc)
  let Ffib (x' : Fin k → ℂ) : Finset (Fin (k + 1) → ℂ) :=
    (ep.map (MvPolynomial.eval x' : MvPolynomial (Fin k) ℂ →+* ℂ)).roots.toFinset.image
      (fun t ↦ (Fin.last k).insertNth t x')
  have hsub : G ⊆ H.biUnion Ffib := fun x hxG ↦
    Finset.mem_biUnion.mpr ⟨x ∘ Fin.castSucc, Finset.mem_image_of_mem _ hxG,
      Finset.mem_image.mpr ⟨x (Fin.last k), by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (hG x hxG).2, Polynomial.IsRoot,
          eval_map_finSuccEquiv', insertNth_last_comp_castSucc]
        exact (hG x hxG).1, insertNth_last_comp_castSucc x⟩⟩
  calc G.card ≤ (H.biUnion Ffib).card := Finset.card_le_card hsub
    _ ≤ ∑ x' ∈ H, (Ffib x').card := Finset.card_biUnion_le
    _ ≤ ∑ x' ∈ H, d := Finset.sum_le_sum fun x' _ ↦
      Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans ((Polynomial.natDegree_map_le).trans hpdeg)))
    _ = H.card * d := by rw [Finset.sum_const, smul_eq_mul]

private lemma irreducible_coeff_zero_of_pderiv_eq_zero {k : ℕ} (i : Fin (k + 1))
    {A : MvPolynomial (Fin (k + 1)) ℂ} (hA : Irreducible A) (hp : MvPolynomial.pderiv i A = 0) :
    MvPolynomial.finSuccEquiv' ℂ i A =
      Polynomial.C ((MvPolynomial.finSuccEquiv' ℂ i A).coeff 0) ∧
      Irreducible ((MvPolynomial.finSuccEquiv' ℂ i A).coeff 0) := by
  let e := MvPolynomial.finSuccEquiv' ℂ i
  have hderiv : (e A).derivative = 0 := by rw [← MvPolynomial.finSuccEquiv'_pderiv, hp, map_zero]
  have heq : e A = Polynomial.C ((e A).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hderiv)
  let A' := (e A).coeff 0
  have hA_ren : A = MvPolynomial.rename i.succAbove A' := by
    apply e.injective; rw [heq, MvPolynomial.finSuccEquiv'_rename_succAbove]
  let π : MvPolynomial (Fin (k + 1)) ℂ →+* MvPolynomial (Fin k) ℂ :=
    (Polynomial.evalRingHom 0).comp e.toRingHom
  have hπ_ren : ∀ u : MvPolynomial (Fin k) ℂ, π (MvPolynomial.rename i.succAbove u) = u :=
    fun u ↦ by simp [π, e]
  refine ⟨heq, ⟨fun hu ↦ hA.not_isUnit
    (hA_ren ▸ hu.map (MvPolynomial.rename i.succAbove).toRingHom), fun a b hab ↦ ?_⟩⟩
  change A' = a * b at hab
  have hmul : A = MvPolynomial.rename i.succAbove a * MvPolynomial.rename i.succAbove b := by
    rw [hA_ren, hab, map_mul]
  rcases hA.isUnit_or_isUnit hmul with hua | hub
  · left; simpa [hπ_ren a] using hua.map π
  · right; simpa [hπ_ren b] using hub.map π

private lemma totalDegree_multiset_prod_of_ne_zero {σ : Type*}
    (S : Multiset (MvPolynomial σ ℂ)) (hS : ∀ p ∈ S, p ≠ 0) :
    S.prod.totalDegree = (S.map MvPolynomial.totalDegree).sum := by
  induction S using Multiset.induction with
  | empty => simp
  | @cons p S ih =>
    have hp : p ≠ 0 := hS p (Multiset.mem_cons_self p S)
    have hS' : ∀ q ∈ S, q ≠ 0 := fun q hq ↦ hS q (Multiset.mem_cons_of_mem hq)
    rw [Multiset.prod_cons, MvPolynomial.totalDegree_mul_of_isDomain hp
        (Multiset.prod_ne_zero fun h0 ↦ hS' 0 h0 rfl),
      Multiset.map_cons, Multiset.sum_cons, ih hS']

private lemma card_piFinset_inter_step_pderiv_eq_zero {k : ℕ} (hk : 2 ≤ k) (D : ℕ)
    (ih : ∀ {A B : MvPolynomial (Fin k) ℂ}, Irreducible A → A.totalDegree ≤ D →
      B.totalDegree ≤ D → ¬ (A ∣ B) → ∀ (n : ℕ) (S : Fin k → Finset ℂ),
      (∀ i, (S i).card ≤ n) → ∀ F : Finset (Fin k → ℂ), F ⊆ Fintype.piFinset S →
      (∀ x ∈ F, MvPolynomial.eval x A = 0 ∧ MvPolynomial.eval x B = 0) →
      F.card ≤ A.totalDegree * ((k - 2) * (2 * D ^ 2) + D) * n ^ (k - 2))
    {A B : MvPolynomial (Fin (k + 1)) ℂ} (hA : Irreducible A)
    (hA_deg : A.totalDegree ≤ D) (hB_deg : B.totalDegree ≤ D) (hndvd : ¬ (A ∣ B))
    (hp : MvPolynomial.pderiv (Fin.last k) A = 0)
    (n : ℕ) (S : Fin (k + 1) → Finset ℂ) (hS : ∀ i, (S i).card ≤ n)
    (F : Finset (Fin (k + 1) → ℂ)) (hF : F ⊆ Fintype.piFinset S)
    (hFeval : ∀ x ∈ F, MvPolynomial.eval x A = 0 ∧ MvPolynomial.eval x B = 0) :
    F.card ≤ A.totalDegree * ((k + 1 - 2) * (2 * D ^ 2) + D) * n ^ (k + 1 - 2) := by
  classical
  let i := Fin.last k; let e := MvPolynomial.finSuccEquiv' ℂ i
  let S' : Fin k → Finset ℂ := fun m ↦ S m.castSucc
  have hS' : ∀ m, (S' m).card ≤ n := fun m ↦ hS m.castSucc
  have hD_pos : 1 ≤ D := by
    by_contra hlt
    exact hA.not_isUnit ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hA.ne_zero).mpr (by omega))
  obtain ⟨heA, hA'_irr⟩ := irreducible_coeff_zero_of_pderiv_eq_zero i hA hp
  let A' := (e A).coeff 0
  have hA'A : A'.totalDegree ≤ A.totalDegree := totalDegree_coeff_finSuccEquiv'_le i A 0
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, ¬ (A' ∣ (e B).coeff j₀) := by
    by_contra hall; push Not at hall; apply hndvd
    have hdvd : Polynomial.C A' ∣ e B := (Polynomial.C_dvd_iff_dvd_coeff A' (e B)).mpr hall
    rw [← heA] at hdvd; obtain ⟨q, hq⟩ := hdvd
    exact ⟨e.symm q, e.injective (by simpa [e] using hq)⟩
  let Bj₀ := (e B).coeff j₀
  let F₁ := F.filter (fun x ↦ MvPolynomial.eval (x ∘ Fin.castSucc) Bj₀ = 0)
  let F₂ := F.filter (fun x ↦ ¬ MvPolynomial.eval (x ∘ Fin.castSucc) Bj₀ = 0)
  have heval_A' : ∀ x ∈ F, MvPolynomial.eval (x ∘ Fin.castSucc) A' = 0 := fun x hx ↦ by
    have h1 := eval_map_finSuccEquiv' i (x ∘ Fin.castSucc) (x i) A
    rw [insertNth_last_comp_castSucc, (hFeval x hx).1] at h1
    change ((e A).map (MvPolynomial.eval (x ∘ Fin.castSucc) :
      MvPolynomial (Fin k) ℂ →+* ℂ)).eval (x i) = 0 at h1
    rwa [heA, Polynomial.map_C, Polynomial.eval_C] at h1
  have hn_pow : n ^ (k + 1 - 2) = n ^ (k - 2) * n := by
    rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
  have hF₁_ih := ih hA'_irr (hA'A.trans hA_deg)
    ((totalDegree_coeff_finSuccEquiv'_le i B j₀).trans hB_deg) hj₀ n S' hS'
    (F₁.image (fun x ↦ x ∘ Fin.castSucc))
    (image_castSucc_subset_piFinset (Finset.filter_subset _ _) hF) fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨heval_A' x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hF₁_le : F₁.card ≤ A.totalDegree * ((k - 2) * (2 * D ^ 2) + D) * n ^ (k + 1 - 2) := by
    calc F₁.card ≤ (F₁.image (fun x ↦ x ∘ Fin.castSucc)).card * n :=
          finset_card_le_image_castSucc_mul S (hS i) F₁ ((Finset.filter_subset _ _).trans hF)
      _ ≤ (A'.totalDegree * ((k - 2) * (2 * D ^ 2) + D) * n ^ (k - 2)) * n :=
          Nat.mul_le_mul_right n hF₁_ih
      _ ≤ (A.totalDegree * ((k - 2) * (2 * D ^ 2) + D) * n ^ (k - 2)) * n := by gcongr
      _ = A.totalDegree * ((k - 2) * (2 * D ^ 2) + D) * n ^ (k + 1 - 2) := by rw [hn_pow]; ring
  have hF₂_sz : (F₂.image (fun x ↦ x ∘ Fin.castSucc)).card ≤ A'.totalDegree * n ^ (k - 1) :=
    card_piFinset_eval_eq_zero_le hA'_irr.ne_zero (by omega) n S' hS'
      (F₂.image (fun x ↦ x ∘ Fin.castSucc))
      (image_castSucc_subset_piFinset (Finset.filter_subset _ _) hF) fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact heval_A' x (Finset.mem_filter.mp hx).1
  have hF₂_le : F₂.card ≤ A.totalDegree * (2 * D ^ 2) * n ^ (k + 1 - 2) := by
    have hroot : F₂.card ≤ (F₂.image (fun x ↦ x ∘ Fin.castSucc)).card * D :=
      finset_card_le_image_castSucc_mul_of_eval_eq_zero B
        ((natDegree_finSuccEquiv'_le i B).trans hB_deg) F₂ fun x hx ↦
          ⟨(hFeval x (Finset.mem_filter.mp hx).1).2, fun hmap0 ↦ (Finset.mem_filter.mp hx).2
            (by simpa [Bj₀, e] using congrArg (fun f : Polynomial ℂ ↦ f.coeff j₀) hmap0)⟩
    have hD_le : D ≤ 2 * D ^ 2 := by nlinarith
    calc F₂.card ≤ (F₂.image (fun x ↦ x ∘ Fin.castSucc)).card * D := hroot
      _ ≤ (A'.totalDegree * n ^ (k - 1)) * D := Nat.mul_le_mul_right D hF₂_sz
      _ ≤ (A.totalDegree * n ^ (k - 1)) * (2 * D ^ 2) := by gcongr
      _ = A.totalDegree * (2 * D ^ 2) * n ^ (k + 1 - 2) := by
          rw [show k + 1 - 2 = k - 1 by omega]; ring
  calc F.card = F₁.card + F₂.card := (Finset.card_filter_add_card_filter_not (s := F) _).symm
    _ ≤ A.totalDegree * ((k - 2) * (2 * D ^ 2) + D) * n ^ (k + 1 - 2) +
          A.totalDegree * (2 * D ^ 2) * n ^ (k + 1 - 2) := Nat.add_le_add hF₁_le hF₂_le
    _ = A.totalDegree * ((k + 1 - 2) * (2 * D ^ 2) + D) * n ^ (k + 1 - 2) := by
        rw [show k + 1 - 2 = (k - 2) + 1 by omega]; ring

private lemma card_piFinset_inter_step_pderiv_ne_zero {k : ℕ} (hk : 2 ≤ k) (D : ℕ)
    (ih : ∀ {A B : MvPolynomial (Fin k) ℂ}, Irreducible A → A.totalDegree ≤ D →
      B.totalDegree ≤ D → ¬ (A ∣ B) → ∀ (n : ℕ) (S : Fin k → Finset ℂ),
      (∀ i, (S i).card ≤ n) → ∀ F : Finset (Fin k → ℂ), F ⊆ Fintype.piFinset S →
      (∀ x ∈ F, MvPolynomial.eval x A = 0 ∧ MvPolynomial.eval x B = 0) →
      F.card ≤ A.totalDegree * ((k - 2) * (2 * D ^ 2) + D) * n ^ (k - 2))
    {A B : MvPolynomial (Fin (k + 1)) ℂ} (hA : Irreducible A)
    (hA_deg : A.totalDegree ≤ D) (hB_deg : B.totalDegree ≤ D) (hndvd : ¬ (A ∣ B))
    (hp : MvPolynomial.pderiv (Fin.last k) A ≠ 0)
    (n : ℕ) (S : Fin (k + 1) → Finset ℂ) (hS : ∀ i, (S i).card ≤ n)
    (F : Finset (Fin (k + 1) → ℂ)) (hF : F ⊆ Fintype.piFinset S)
    (hFeval : ∀ x ∈ F, MvPolynomial.eval x A = 0 ∧ MvPolynomial.eval x B = 0) :
    F.card ≤ A.totalDegree * ((k + 1 - 2) * (2 * D ^ 2) + D) * n ^ (k + 1 - 2) := by
  classical
  let i := Fin.last k; let e := MvPolynomial.finSuccEquiv' ℂ i
  let S' : Fin k → Finset ℂ := fun m ↦ S m.castSucc
  have hS' : ∀ m, (S' m).card ≤ n := fun m ↦ hS m.castSucc
  have hres := resultant_finSuccEquiv'_ne_zero_of_irreducible_not_dvd i hA hp hndvd
  let R := Polynomial.resultant (e A) (e B)
  have hR_deg : R.totalDegree ≤ 2 * A.totalDegree * D :=
    hres.2.1.trans (Nat.mul_le_mul_left _ hB_deg)
  have hAe_irr : Irreducible (e A) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hA
  have hAe_deriv : (e A).derivative ≠ 0 := fun h0 ↦
    hp (e.injective (by rw [map_zero]; exact (MvPolynomial.finSuccEquiv'_pderiv A i).trans h0))
  have hAe_prim : (e A).IsPrimitive := hAe_irr.isPrimitive fun h0 ↦
    hAe_deriv (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
  let F₁ := F.filter (fun x ↦ ∀ j : ℕ, MvPolynomial.eval (x ∘ Fin.castSucc) ((e A).coeff j) = 0)
  let F₂ := F.filter (fun x ↦ ¬ ∀ j : ℕ, MvPolynomial.eval (x ∘ Fin.castSucc) ((e A).coeff j) = 0)
  let L := (e A).leadingCoeff
  have hL_ne : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hAe_irr.ne_zero
  have hL_deg : L.totalDegree ≤ A.totalDegree :=
    totalDegree_coeff_finSuccEquiv'_le i A (e A).natDegree
  obtain ⟨w, hw_prime, u, hwu⟩ := UniqueFactorizationMonoid.exists_prime_factors L hL_ne
  have hw_nz : ∀ q ∈ w, q ≠ 0 := fun q hq ↦ (hw_prime q hq).ne_zero
  have hw_sum_deg : (w.map MvPolynomial.totalDegree).sum ≤ A.totalDegree := by
    rw [← totalDegree_multiset_prod_of_ne_zero w hw_nz]
    have hdeg_L : L.totalDegree =
        w.prod.totalDegree + (u : MvPolynomial (Fin k) ℂ).totalDegree := by
      rw [← hwu, MvPolynomial.totalDegree_mul_of_isDomain
        (Multiset.prod_ne_zero fun h0 ↦ hw_nz 0 h0 rfl) u.ne_zero]
    omega
  have hn_pow : n ^ (k + 1 - 2) = n ^ (k - 2) * n := by
    rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
  have hF₁_cover : F₁ ⊆ w.toFinset.biUnion
      (fun q ↦ F₁.filter (fun x ↦ MvPolynomial.eval (x ∘ Fin.castSucc) q = 0)) := fun x hxF₁ ↦ by
    have hxL : MvPolynomial.eval (x ∘ Fin.castSucc) L = 0 :=
      (Finset.mem_filter.mp hxF₁).2 (e A).natDegree
    rw [← hwu, map_mul] at hxL
    have hu_ne : MvPolynomial.eval (x ∘ Fin.castSucc) (u : MvPolynomial (Fin k) ℂ) ≠ 0 :=
      ((u.isUnit).map (MvPolynomial.eval (x ∘ Fin.castSucc) :
        MvPolynomial (Fin k) ℂ →+* ℂ)).ne_zero
    have hprod0 : (w.map (MvPolynomial.eval (x ∘ Fin.castSucc))).prod = 0 := by
      simpa [map_multiset_prod] using (mul_eq_zero.mp hxL).resolve_right hu_ne
    obtain ⟨q, hqw, hqx⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
    exact Finset.mem_biUnion.mpr
      ⟨q, Multiset.mem_toFinset.mpr hqw, Finset.mem_filter.mpr ⟨hxF₁, hqx⟩⟩
  have hF₁_q (q : MvPolynomial (Fin k) ℂ) (hq : q ∈ w.toFinset) :
      (F₁.filter (fun x ↦ MvPolynomial.eval (x ∘ Fin.castSucc) q = 0)).card ≤
        q.totalDegree * ((k - 2) * (2 * D ^ 2) + D) * n ^ (k + 1 - 2) := by
    have hqw : q ∈ w := Multiset.mem_toFinset.mp hq
    have hq_irr : Irreducible q := (hw_prime q hqw).irreducible
    have hq_deg_A : q.totalDegree ≤ A.totalDegree := by
      obtain ⟨r, hr⟩ := (Multiset.dvd_prod hqw).trans ⟨(u : MvPolynomial (Fin k) ℂ), hwu.symm⟩
      have hdeg : L.totalDegree = q.totalDegree + r.totalDegree := by
        rw [hr, MvPolynomial.totalDegree_mul_of_isDomain hq_irr.ne_zero
          (right_ne_zero_of_mul (hr ▸ hL_ne))]
      omega
    obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ℕ, ¬ (q ∣ (e A).coeff j₁) := by
      by_contra hall; push Not at hall
      exact hq_irr.not_isUnit (hAe_prim q ((Polynomial.C_dvd_iff_dvd_coeff q (e A)).mpr hall))
    let F₁q := F₁.filter (fun x ↦ MvPolynomial.eval (x ∘ Fin.castSucc) q = 0)
    have hF₁q_ih := ih hq_irr (hq_deg_A.trans hA_deg)
      ((totalDegree_coeff_finSuccEquiv'_le i A j₁).trans hA_deg) hj₁ n S' hS'
      (F₁q.image (fun x ↦ x ∘ Fin.castSucc))
      (image_castSucc_subset_piFinset
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hF) fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨(Finset.mem_filter.mp hx).2,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2 j₁⟩
    calc F₁q.card ≤ (F₁q.image (fun x ↦ x ∘ Fin.castSucc)).card * n :=
          finset_card_le_image_castSucc_mul S (hS i) F₁q
            ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hF))
      _ ≤ (q.totalDegree * ((k - 2) * (2 * D ^ 2) + D) * n ^ (k - 2)) * n :=
          Nat.mul_le_mul_right n hF₁q_ih
      _ = q.totalDegree * ((k - 2) * (2 * D ^ 2) + D) * n ^ (k + 1 - 2) := by rw [hn_pow]; ring
  have hsum_dedup : ∑ q ∈ w.toFinset, q.totalDegree ≤ (w.map MvPolynomial.totalDegree).sum := by
    obtain ⟨u_d, hu_d⟩ := le_iff_exists_add.mp (Multiset.dedup_le w)
    change (w.dedup.map MvPolynomial.totalDegree).sum ≤ (w.map MvPolynomial.totalDegree).sum
    conv_rhs => rw [hu_d, Multiset.map_add, Multiset.sum_add]
    exact Nat.le_add_right _ _
  have hF₁_le : F₁.card ≤ A.totalDegree * ((k - 2) * (2 * D ^ 2) + D) * n ^ (k + 1 - 2) :=
    calc F₁.card ≤ _ := Finset.card_le_card hF₁_cover
      _ ≤ ∑ q ∈ w.toFinset,
            (F₁.filter (fun x ↦ MvPolynomial.eval (x ∘ Fin.castSucc) q = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ q ∈ w.toFinset, q.totalDegree * ((k - 2) * (2 * D ^ 2) + D) * n ^ (k + 1 - 2) :=
          Finset.sum_le_sum hF₁_q
      _ = (∑ q ∈ w.toFinset, q.totalDegree) * (((k - 2) * (2 * D ^ 2) + D) * n ^ (k + 1 - 2)) :=
          by simp_rw [mul_assoc, ← Finset.sum_mul]
      _ ≤ A.totalDegree * (((k - 2) * (2 * D ^ 2) + D) * n ^ (k + 1 - 2)) :=
          Nat.mul_le_mul_right _ (hsum_dedup.trans hw_sum_deg)
      _ = A.totalDegree * ((k - 2) * (2 * D ^ 2) + D) * n ^ (k + 1 - 2) := by ring
  have hF₂_sz : (F₂.image (fun x ↦ x ∘ Fin.castSucc)).card ≤ R.totalDegree * n ^ (k - 1) :=
    card_piFinset_eval_eq_zero_le hres.1 (by omega) n S' hS'
      (F₂.image (fun x ↦ x ∘ Fin.castSucc))
      (image_castSucc_subset_piFinset (Finset.filter_subset _ _) hF) fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have hxF := (Finset.mem_filter.mp hx).1
        exact hres.2.2 (x ∘ Fin.castSucc) (x i)
          (by rw [insertNth_last_comp_castSucc]; exact (hFeval x hxF).1)
          (by rw [insertNth_last_comp_castSucc]; exact (hFeval x hxF).2)
  have hF₂_le : F₂.card ≤ A.totalDegree * (2 * D ^ 2) * n ^ (k + 1 - 2) := by
    have hroot : F₂.card ≤ (F₂.image (fun x ↦ x ∘ Fin.castSucc)).card * D :=
      finset_card_le_image_castSucc_mul_of_eval_eq_zero A
        ((natDegree_finSuccEquiv'_le i A).trans hA_deg) F₂ fun x hx ↦
          ⟨(hFeval x (Finset.mem_filter.mp hx).1).1, fun hmap0 ↦ (Finset.mem_filter.mp hx).2
            fun j ↦ by simpa [e] using congrArg (fun f : Polynomial ℂ ↦ f.coeff j) hmap0⟩
    calc F₂.card ≤ (F₂.image (fun x ↦ x ∘ Fin.castSucc)).card * D := hroot
      _ ≤ (R.totalDegree * n ^ (k - 1)) * D := Nat.mul_le_mul_right D hF₂_sz
      _ ≤ (2 * A.totalDegree * D * n ^ (k - 1)) * D := by gcongr
      _ = A.totalDegree * (2 * D ^ 2) * n ^ (k + 1 - 2) := by
          rw [show k + 1 - 2 = k - 1 by omega]; ring
  have hF_split : F.card = F₁.card + F₂.card :=
    (Finset.card_filter_add_card_filter_not
      (fun x ↦ ∀ j : ℕ, MvPolynomial.eval (x ∘ Fin.castSucc) ((e A).coeff j) = 0)
      (s := F)).symm
  calc F.card = F₁.card + F₂.card := hF_split
    _ ≤ A.totalDegree * ((k - 2) * (2 * D ^ 2) + D) * n ^ (k + 1 - 2) +
          A.totalDegree * (2 * D ^ 2) * n ^ (k + 1 - 2) := Nat.add_le_add hF₁_le hF₂_le
    _ = A.totalDegree * ((k + 1 - 2) * (2 * D ^ 2) + D) * n ^ (k + 1 - 2) := by
        rw [show k + 1 - 2 = (k - 2) + 1 by omega]; ring

private lemma card_piFinset_inter_common_aux {k : ℕ} (hk : 2 ≤ k) (D : ℕ) :
    ∀ {A B : MvPolynomial (Fin k) ℂ}, Irreducible A → A.totalDegree ≤ D → B.totalDegree ≤ D →
      ¬ (A ∣ B) → ∀ (n : ℕ) (S : Fin k → Finset ℂ), (∀ i, (S i).card ≤ n) →
      ∀ F : Finset (Fin k → ℂ), F ⊆ Fintype.piFinset S →
      (∀ x ∈ F, MvPolynomial.eval x A = 0 ∧ MvPolynomial.eval x B = 0) →
      F.card ≤ A.totalDegree * ((k - 2) * (2 * D ^ 2) + D) * n ^ (k - 2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro A B hA _ hB_deg hndvd n S _ F _ hFeval; classical
    have hrel : _root_.IsRelPrime A B := hA.dvd_or_isRelPrime.resolve_left hndvd
    have _ : Finite {x : Fin 2 → ℂ // MvPolynomial.aeval x A = 0 ∧ MvPolynomial.aeval x B = 0} :=
      (MvPolynomial.IsRelPrime.finite_commonAffineZeros ℂ hrel).to_subtype
    have hF_le : F.card ≤
        Nat.card {x : Fin 2 → ℂ // MvPolynomial.aeval x A = 0 ∧ MvPolynomial.aeval x B = 0} := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
        Nat.card_le_card_of_injective (fun x : F ↦
          (⟨x.1, by simpa [MvPolynomial.coe_aeval_eq_eval] using hFeval x.1 x.2⟩ :
            {x : Fin 2 → ℂ // MvPolynomial.aeval x A = 0 ∧ MvPolynomial.aeval x B = 0}))
          (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {x : Fin 2 → ℂ //
            MvPolynomial.aeval x A = 0 ∧ MvPolynomial.aeval x B = 0} → Fin 2 → ℂ) h))
    simpa only [Nat.sub_self, zero_mul, zero_add, pow_zero, mul_one] using
      hF_le.trans ((MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le ℂ hrel).trans
        (Nat.mul_le_mul_left _ hB_deg))
  | succ k hk ih =>
    intro A B hA hA_deg hB_deg hndvd n S hS F hF hFeval
    by_cases hp : MvPolynomial.pderiv (Fin.last k) A = 0
    · exact card_piFinset_inter_step_pderiv_eq_zero hk D (fun h₁ h₂ h₃ h₄ ↦ ih h₁ h₂ h₃ h₄)
        hA hA_deg hB_deg hndvd hp n S hS F hF hFeval
    · exact card_piFinset_inter_step_pderiv_ne_zero hk D (fun h₁ h₂ h₃ h₄ ↦ ih h₁ h₂ h₃ h₄)
        hA hA_deg hB_deg hndvd hp n S hS F hF hFeval

/-- **Uniform Cartesian grid bound for coprime complex polynomials.** If
$A, B \in \mathbb{C}[X_0, \dots, X_{k-1}]$ ($k \ge 2$) have total degree at most $D$, with $A$
irreducible and $A \nmid B$, then every finite set of common zeros of $A$ and $B$ inside a
Cartesian grid $\prod_{i=1}^k S_i$ with $|S_i| \le n$ has cardinality at most
`coprimeGridConst k D * n ^ (k - 2)`. -/
theorem card_piFinset_inter_common_le_of_not_dvd {k : ℕ} (hk : 2 ≤ k) (D : ℕ)
    {A B : MvPolynomial (Fin k) ℂ} (hA : Irreducible A)
    (hA_deg : A.totalDegree ≤ D) (hB_deg : B.totalDegree ≤ D) (hndvd : ¬ (A ∣ B))
    (n : ℕ) (S : Fin k → Finset ℂ) (hS : ∀ i, (S i).card ≤ n)
    (F : Finset (Fin k → ℂ)) (hF : F ⊆ Fintype.piFinset S)
    (hFeval : ∀ x ∈ F, MvPolynomial.eval x A = 0 ∧ MvPolynomial.eval x B = 0) :
    F.card ≤ coprimeGridConst k D * n ^ (k - 2) := by
  have haux := card_piFinset_inter_common_aux hk D hA hA_deg hB_deg hndvd n S hS F hF hFeval
  have hconst_le : A.totalDegree * ((k - 2) * (2 * D ^ 2) + D) ≤ coprimeGridConst k D := by
    calc A.totalDegree * ((k - 2) * (2 * D ^ 2) + D)
        ≤ D * ((k - 2) * (2 * D ^ 2) + D) := Nat.mul_le_mul_right _ hA_deg
      _ = (k - 2) * (2 * D ^ 3) + D ^ 2 := by ring
      _ ≤ (k - 1) * (2 * D ^ 3) + (k - 1) * D ^ 2 := Nat.add_le_add
          (Nat.mul_le_mul_right _ (by omega))
          (by simpa using Nat.mul_le_mul_right (D ^ 2) (show 1 ≤ k - 1 by omega))
      _ = coprimeGridConst k D := by rw [coprimeGridConst, mul_add]
  exact haux.trans (Nat.mul_le_mul_right _ hconst_le)

/-- Every common zero locus in $\mathbb{R}^4$ of an irreducible complex polynomial $A$ and a
non-multiple $B$ of total degree at most $D$ satisfies
`HasCartesianGridBound 4 _ ((4 : ℝ) - 4 / 3) (coprimeGridConst 4 D : ℝ)` (with exponent
$8/3 = 4 - 4/3$). -/
theorem hasSemialgebraicGridBound_of_eval_eq_zero_and_not_dvd (D : ℕ)
    {A B : MvPolynomial (Fin 4) ℂ} (hA : Irreducible A)
    (hA_deg : A.totalDegree ≤ D) (hB_deg : B.totalDegree ≤ D) (hndvd : ¬ (A ∣ B)) :
    HasCartesianGridBound 4
      {x : Fin 4 → ℝ |
        MvPolynomial.eval (fun i ↦ (x i : ℂ)) A = 0 ∧
        MvPolynomial.eval (fun i ↦ (x i : ℂ)) B = 0}
      ((4 : ℝ) - 4 / 3) (coprimeGridConst 4 D : ℝ) := by
  classical
  intro n S F hS hF hFQ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hF_empty : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hxF ↦
      Finset.notMem_empty _ (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hS 0)) ▸
        Fintype.mem_piFinset.mp (hF hxF) 0)
    simp only [hF_empty, Finset.card_empty, Nat.cast_zero]; positivity
  · let ι : (Fin 4 → ℝ) → (Fin 4 → ℂ) := fun x i ↦ (x i : ℂ)
    have hι_inj : Function.Injective ι := fun _ _ h ↦
      funext fun i ↦ Complex.ofReal_injective (congrFun h i)
    let SC : Fin 4 → Finset ℂ := fun i ↦ (S i).image Complex.ofReal
    have hFC_sub : F.image ι ⊆ Fintype.piFinset SC := fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mp (hF hx) i)
    have hFC_eval : ∀ y ∈ F.image ι, MvPolynomial.eval y A = 0 ∧ MvPolynomial.eval y B = 0 := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hFQ hx
    have hcard_le : F.card ≤ coprimeGridConst 4 D * n ^ 2 := by
      rw [← Finset.card_image_of_injective F hι_inj]
      exact card_piFinset_inter_common_le_of_not_dvd (by decide) D hA hA_deg hB_deg hndvd n SC
        (fun i ↦ Finset.card_image_le.trans (hS i)) (F.image ι) hFC_sub hFC_eval
    have hcast : (F.card : ℝ) ≤ (coprimeGridConst 4 D : ℝ) * (n : ℝ) ^ (2 : ℕ) := by
      exact_mod_cast hcard_le
    have hrpow : (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ ((4 : ℝ) - 4 / 3) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
    exact hcast.trans (by gcongr)

end CoprimeComplexGrid

/-! ### 4. Real-vs-Complex Irreducibility Dichotomy in Four Variables -/

section RealComplexDichotomy

private lemma totalDegree_map_le' {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) :
    (p.map φ).totalDegree ≤ p.totalDegree :=
  Finset.sup_le fun _ hm ↦ MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset φ p hm)

private noncomputable def conjPoly {σ : Type*} : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ :=
  MvPolynomial.map (starRingEnd ℂ)

private lemma conjPoly_conjPoly {σ : Type*} (p : MvPolynomial σ ℂ) :
    conjPoly (conjPoly p) = p := by
  simp only [conjPoly, MvPolynomial.map_map]
  rw [show (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ from by ext z; simp,
    MvPolynomial.map_id]

private lemma conjPoly_map_ofReal {σ : Type*} (F : MvPolynomial σ ℝ) :
    conjPoly (F.map (algebraMap ℝ ℂ)) = F.map (algebraMap ℝ ℂ) := by
  simp only [conjPoly, MvPolynomial.map_map]
  rw [show (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ from by ext r; simp]

private lemma eval_ofReal_conjPoly {σ : Type*} (x : σ → ℝ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval (fun i ↦ (x i : ℂ)) (conjPoly p) =
      starRingEnd ℂ (MvPolynomial.eval (fun i ↦ (x i : ℂ)) p) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp [conjPoly]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, show conjPoly (MvPolynomial.X i) = MvPolynomial.X i from MvPolynomial.map_X _ _,
      map_mul, MvPolynomial.eval_X, hp, map_mul, MvPolynomial.eval_X, map_mul]
    simp [Complex.conj_ofReal]

private lemma eval_ofReal_map_ofReal {σ : Type*} (x : σ → ℝ) (F : MvPolynomial σ ℝ) :
    MvPolynomial.eval (fun i ↦ (x i : ℂ)) (F.map (algebraMap ℝ ℂ)) =
      ((MvPolynomial.eval x F : ℝ) : ℂ) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma totalDegree_conjPoly {σ : Type*} (p : MvPolynomial σ ℂ) :
    (conjPoly p).totalDegree = p.totalDegree := by
  refine le_antisymm (totalDegree_map_le' (starRingEnd ℂ) p) ?_
  conv_lhs => rw [← conjPoly_conjPoly p]
  exact totalDegree_map_le' (starRingEnd ℂ) (conjPoly p)

private lemma exists_real_eq_map_of_conjPoly_eq {σ : Type*} {p : MvPolynomial σ ℂ}
    (hp : conjPoly p = p) :
    ∃ p_re : MvPolynomial σ ℝ, p_re.map (algebraMap ℝ ℂ) = p := by
  classical
  refine ⟨∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m).re, ?_⟩
  ext m
  have hre : ((p.coeff m).re : ℂ) = p.coeff m := Complex.conj_eq_iff_re.mp (by
    simpa [conjPoly, MvPolynomial.coeff_map] using
      congrArg (fun q : MvPolynomial σ ℂ ↦ q.coeff m) hp)
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
    MvPolynomial.mem_support_iff, ne_eq, Complex.coe_algebraMap]
  split_ifs with hm
  · rw [hm]; simp
  · exact hre

/-- If an irreducible real polynomial $F \in \mathbb{R}[X_0, X_1, X_2, X_3]$ fails to remain
irreducible over $\mathbb{C}$, then $F_{\mathbb{C}}$ factors (up to a scalar unit) as $g \cdot
\bar{g}$ for an irreducible complex polynomial $g$ not dividing $\bar{g}$; in particular $A = g$
and $B = \bar{g}$ share the exact same real zero locus as $F$. -/
theorem exists_coprime_real_of_not_irreducible_map {F : MvPolynomial (Fin 4) ℝ}
    (hF : Irreducible F) (hnot : ¬ Irreducible (F.map (algebraMap ℝ ℂ))) :
    ∃ A B : MvPolynomial (Fin 4) ℂ,
      Irreducible A ∧ A.totalDegree ≤ F.totalDegree ∧ B.totalDegree ≤ F.totalDegree ∧
      ¬ (A ∣ B) ∧
      ∀ x : Fin 4 → ℝ,
        MvPolynomial.eval x F = 0 ↔
          MvPolynomial.eval (fun i ↦ (x i : ℂ)) A = 0 ∧
          MvPolynomial.eval (fun i ↦ (x i : ℂ)) B = 0 := by
  let ι : ℝ →+* ℂ := algebraMap ℝ ℂ; let FC := F.map ι
  have hFC_ne : FC ≠ 0 := fun h0 ↦ hF.ne_zero
    (MvPolynomial.map_injective ι (RingHom.injective ι) (by simpa [FC] using h0))
  obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu ↦ hF.not_isUnit (isUnit_of_map_unit _ _ hu)) hFC_ne
  change g ∣ FC at hg_dvd
  let conjEquiv : MvPolynomial (Fin 4) ℂ ≃+* MvPolynomial (Fin 4) ℂ :=
    { toFun := conjPoly, invFun := conjPoly, left_inv := conjPoly_conjPoly,
      right_inv := conjPoly_conjPoly, map_mul' := map_mul conjPoly,
      map_add' := map_add conjPoly }
  let gbar := conjPoly g
  have hgbar_irr : Irreducible gbar := (MulEquiv.irreducible_iff conjEquiv.toMulEquiv).mpr hg_irr
  have hgbar_dvd : gbar ∣ FC := by
    obtain ⟨q, hq⟩ := hg_dvd; refine ⟨conjPoly q, ?_⟩
    have h1 := congrArg conjPoly hq; rwa [conjPoly_map_ofReal, map_mul] at h1
  have hnot_ass : ¬ Associated g gbar := by
    rintro ⟨u, hu⟩
    have hu_eq : (u : MvPolynomial (Fin 4) ℂ) =
        MvPolynomial.C ((u : MvPolynomial (Fin 4) ℂ).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        ((MvPolynomial.isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit)
    set c : ℂ := (u : MvPolynomial (Fin 4) ℂ).coeff 0
    have hgbar_eq : gbar = MvPolynomial.C c * g := by rw [← hu, hu_eq, mul_comm]
    have hconj_c : starRingEnd ℂ c * c = 1 := by
      have hg_eq : g = MvPolynomial.C (starRingEnd ℂ c * c) * g := by
        calc g = conjPoly gbar := (conjPoly_conjPoly g).symm
          _ = conjPoly (MvPolynomial.C c * g) := by rw [hgbar_eq]
          _ = MvPolynomial.C (starRingEnd ℂ c) * gbar := by
              rw [map_mul]; exact congrArg (· * gbar) (MvPolynomial.map_C _ _)
          _ = MvPolynomial.C (starRingEnd ℂ c * c) * g := by rw [hgbar_eq, ← mul_assoc, ← map_mul]
      simpa using congrArg (fun p : MvPolynomial (Fin 4) ℂ ↦ p.coeff 0)
        (mul_right_cancel₀ hg_irr.ne_zero (hg_eq.symm.trans (one_mul g).symm))
    let μ : ℂ := if c = -1 then Complex.I else 1 + c
    have hμ_ne : μ ≠ 0 := by
      by_cases hc1 : c = -1
      · simp [μ, hc1, Complex.I_ne_zero]
      · simp only [μ, hc1, ↓reduceIte, ne_eq]; intro h0; apply hc1; linear_combination h0
    have hμ_conj : starRingEnd ℂ μ * c = μ := by
      by_cases hc1 : c = -1
      · simp [μ, hc1]
      · simp only [μ, hc1, ↓reduceIte, map_add, map_one, add_mul, one_mul, hconj_c, add_comm]
    let g' := MvPolynomial.C μ * g
    have hg'_conj : conjPoly g' = g' := by
      calc conjPoly (MvPolynomial.C μ * g)
          = MvPolynomial.C (starRingEnd ℂ μ) * gbar := by
              rw [map_mul]; exact congrArg (· * gbar) (MvPolynomial.map_C _ _)
        _ = MvPolynomial.C (starRingEnd ℂ μ * c) * g := by rw [hgbar_eq, ← mul_assoc, ← map_mul]
        _ = g' := by rw [hμ_conj]
    obtain ⟨h, hq⟩ : g' ∣ FC := by
      obtain ⟨q, hq⟩ := hg_dvd; refine ⟨MvPolynomial.C μ⁻¹ * q, ?_⟩
      calc FC = g * q := hq
        _ = g' * (MvPolynomial.C μ⁻¹ * q) := by
            rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ hμ_ne, map_one, one_mul]
    have hh_conj : conjPoly h = h :=
      mul_left_cancel₀ (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hμ_ne) hg_irr.ne_zero) (by
        calc g' * conjPoly h = conjPoly (g' * h) := by rw [map_mul, hg'_conj]
          _ = g' * h := by rw [← hq, conjPoly_map_ofReal])
    obtain ⟨g_re, hg_re⟩ := exists_real_eq_map_of_conjPoly_eq hg'_conj
    obtain ⟨h_re, hh_re⟩ := exists_real_eq_map_of_conjPoly_eq hh_conj
    have hF_fac : F = g_re * h_re := MvPolynomial.map_injective ι (RingHom.injective ι)
      (by rw [map_mul, hg_re, hh_re]; exact hq)
    rcases hF.isUnit_or_isUnit hF_fac with hgu | hhu
    · exact hg_irr.not_isUnit (IsUnit.mul_iff.mp (hg_re ▸ hgu.map (MvPolynomial.map ι))).2
    · have hu_h : IsUnit h := hh_re ▸ hhu.map (MvPolynomial.map ι)
      have hu_μ : IsUnit (MvPolynomial.C μ : MvPolynomial (Fin 4) ℂ) :=
        (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 4) ℂ).isUnit_map hμ_ne.isUnit
      exact hnot ((Associated.irreducible_iff ⟨hu_μ.unit * hu_h.unit, by
        change g * ↑(hu_μ.unit * hu_h.unit) = FC
        rw [hq]; simp only [Units.val_mul, IsUnit.unit_spec, g']; ring⟩).mp hg_irr)
  have hndvd : ¬ (g ∣ gbar) := fun hdvd ↦ hnot_ass (hg_irr.associated_of_dvd hgbar_irr hdvd)
  have hgbar_prime : Prime gbar := UniqueFactorizationMonoid.irreducible_iff_prime.mp hgbar_irr
  obtain ⟨H, hH⟩ : g * gbar ∣ FC := by
    obtain ⟨K, hK⟩ := hg_dvd
    rcases hgbar_prime.dvd_or_dvd (hK ▸ hgbar_dvd) with hba | ⟨H, hH⟩
    · exact absurd (hgbar_irr.associated_of_dvd hg_irr hba).symm hnot_ass
    · exact ⟨H, by rw [hK, hH]; ring⟩
  have hggbar_conj : conjPoly (g * gbar) = g * gbar := by rw [map_mul, conjPoly_conjPoly, mul_comm]
  have hH_conj : conjPoly H = H :=
    mul_left_cancel₀ (mul_ne_zero hg_irr.ne_zero hgbar_irr.ne_zero) (by
      calc (g * gbar) * conjPoly H = conjPoly ((g * gbar) * H) := by rw [map_mul, hggbar_conj]
        _ = (g * gbar) * H := by rw [← hH, conjPoly_map_ofReal])
  obtain ⟨Q_re, hQ_re⟩ := exists_real_eq_map_of_conjPoly_eq hggbar_conj
  obtain ⟨H_re, hH_re⟩ := exists_real_eq_map_of_conjPoly_eq hH_conj
  have hF_QH : F = Q_re * H_re := MvPolynomial.map_injective ι (RingHom.injective ι)
    (by rw [map_mul, hQ_re, hH_re]; exact hH)
  have hH_unit : IsUnit H := hH_re ▸ ((hF.isUnit_or_isUnit hF_QH).resolve_left fun hu ↦
    hg_irr.not_isUnit (isUnit_of_dvd_unit (dvd_mul_right g gbar)
      (hQ_re ▸ hu.map (MvPolynomial.map ι)))).map (MvPolynomial.map ι)
  have hg_deg : g.totalDegree ≤ F.totalDegree := by
    obtain ⟨q, hq⟩ := hg_dvd
    have hdeg_FC : FC.totalDegree = g.totalDegree + q.totalDegree := by
      rw [hq, MvPolynomial.totalDegree_mul_of_isDomain hg_irr.ne_zero
        (right_ne_zero_of_mul (hq ▸ hFC_ne))]
    exact (by omega : g.totalDegree ≤ FC.totalDegree).trans (totalDegree_map_le' _ _)
  refine ⟨g, gbar, hg_irr, hg_deg, (totalDegree_conjPoly g).symm ▸ hg_deg, hndvd, fun x ↦ ?_⟩
  have hev_prod : ((MvPolynomial.eval x F : ℝ) : ℂ) =
      MvPolynomial.eval (fun i ↦ (x i : ℂ)) g * MvPolynomial.eval (fun i ↦ (x i : ℂ)) gbar *
        MvPolynomial.eval (fun i ↦ (x i : ℂ)) H := by
    rw [← eval_ofReal_map_ofReal x F]
    change MvPolynomial.eval (fun i ↦ (x i : ℂ)) FC = _; rw [hH, map_mul, map_mul]
  have hH_ev_ne : MvPolynomial.eval (fun i ↦ (x i : ℂ)) H ≠ 0 :=
    (hH_unit.map (MvPolynomial.eval (fun i ↦ (x i : ℂ)) :
      MvPolynomial (Fin 4) ℂ →+* ℂ)).ne_zero
  have hev_conj : MvPolynomial.eval (fun i ↦ (x i : ℂ)) gbar =
      starRingEnd ℂ (MvPolynomial.eval (fun i ↦ (x i : ℂ)) g) := eval_ofReal_conjPoly x g
  constructor
  · intro hxF
    rw [hxF, Complex.ofReal_zero] at hev_prod
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hev_prod.symm).resolve_right hH_ev_ne) with hg0 | hgb0
    · exact ⟨hg0, by rw [hev_conj, hg0, map_zero]⟩
    · exact ⟨by simpa [hev_conj] using hgb0, hgb0⟩
  · rintro ⟨hg0, _⟩
    exact Complex.ofReal_eq_zero.mp (by rw [hev_prod, hg0, zero_mul, zero_mul])

/-- Every real irreducible polynomial $F \in \mathbb{R}[X_0, X_1, X_2, X_3]$ of total degree at
most $d$ whose complexification is reducible satisfies
`HasCartesianGridBound 4 {x | eval x F = 0} ((4 : ℝ) - 4 / 3) (coprimeGridConst 4 d : ℝ)`
(with exponent $8/3 = 4 - 4/3$). -/
theorem hasSemialgebraicGridBound_of_not_irreducible_map (d : ℕ)
    {F : MvPolynomial (Fin 4) ℝ} (hdeg : F.totalDegree ≤ d) (hF : Irreducible F)
    (hnot : ¬ Irreducible (F.map (algebraMap ℝ ℂ))) :
    HasCartesianGridBound 4 {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0}
      ((4 : ℝ) - 4 / 3) (coprimeGridConst 4 d : ℝ) := by
  obtain ⟨A, B, hA, hA_deg, hB_deg, hndvd, hiff⟩ :=
    exists_coprime_real_of_not_irreducible_map hF hnot
  rw [show {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0} =
      {x : Fin 4 → ℝ | MvPolynomial.eval (fun i ↦ (x i : ℂ)) A = 0 ∧
        MvPolynomial.eval (fun i ↦ (x i : ℂ)) B = 0} from Set.ext fun x ↦ hiff x]
  exact hasSemialgebraicGridBound_of_eval_eq_zero_and_not_dvd d hA (hA_deg.trans hdeg)
    (hB_deg.trans hdeg) hndvd

/-- If an irreducible real polynomial $F \in \mathbb{R}[X_0, X_1, X_2, X_3]$ of total degree at
most $d$ has all partial derivatives nonzero and every real zero of $F$ is singular, then
`HasCartesianGridBound 4 {x | eval x F = 0} ((4 : ℝ) - 4 / 3) (4 * (coprimeGridConst 4 d : ℝ))`
(with exponent $8/3 = 4 - 4/3$). -/
theorem hasSemialgebraicGridBound_singularLocus_of_irreducible (d : ℕ)
    {F : MvPolynomial (Fin 4) ℝ} (hdeg : F.totalDegree ≤ d) (hF : Irreducible F)
    (hderiv : ∀ r : Fin 4, MvPolynomial.pderiv r F ≠ 0)
    (hsing : ∀ x : Fin 4 → ℝ, MvPolynomial.eval x F = 0 →
      ∃ r : Fin 4, MvPolynomial.eval x (MvPolynomial.pderiv r F) = 0) :
    HasCartesianGridBound 4 {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0}
      ((4 : ℝ) - 4 / 3) (4 * (coprimeGridConst 4 d : ℝ)) := by
  by_cases hFC : Irreducible (F.map (algebraMap ℝ ℂ))
  · let ι : ℝ →+* ℂ := algebraMap ℝ ℂ; let FC := F.map ι
    have hFC_deg : FC.totalDegree ≤ d := (totalDegree_map_le' _ _).trans hdeg
    have hQ : ∀ r : Fin 4, HasCartesianGridBound 4
        {x : Fin 4 → ℝ | MvPolynomial.eval (fun i ↦ (x i : ℂ)) FC = 0 ∧
          MvPolynomial.eval (fun i ↦ (x i : ℂ)) ((MvPolynomial.pderiv r F).map ι) = 0}
        ((4 : ℝ) - 4 / 3) (coprimeGridConst 4 d : ℝ) := by
      intro r; let Pr := (MvPolynomial.pderiv r F).map ι
      have hPr_ne : Pr ≠ 0 := fun h0 ↦ hderiv r
        (MvPolynomial.map_injective ι (RingHom.injective ι) (by simpa [Pr] using h0))
      have hPr_deg_lt : (MvPolynomial.pderiv r F).totalDegree < F.totalDegree := by
        have hF_pos : 0 < F.totalDegree := by
          by_contra hlt
          exact hF.not_isUnit
            ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hF.ne_zero).mpr (by omega))
        exact (MvPolynomial.totalDegree_pderiv_le r F).trans_lt (Nat.sub_lt hF_pos Nat.one_pos)
      have hndvd : ¬ (FC ∣ Pr) := by
        rintro ⟨q, hq⟩
        have hFC_eq : FC.totalDegree = F.totalDegree :=
          le_antisymm (totalDegree_map_le' _ _) (Finset.sup_le fun m hm ↦
            MvPolynomial.le_totalDegree (by
              rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
              exact fun h0 ↦ (MvPolynomial.mem_support_iff.mp hm)
                ((RingHom.injective ι) (by simpa using h0))))
        have hmul : Pr.totalDegree = FC.totalDegree + q.totalDegree := by
          change Pr.totalDegree = (F.map ι).totalDegree + q.totalDegree
          rw [← MvPolynomial.totalDegree_mul_of_isDomain hFC.ne_zero
            (right_ne_zero_of_mul (hq ▸ hPr_ne)), ← hq]
        have hlt : FC.totalDegree < F.totalDegree :=
          (by omega : FC.totalDegree ≤ Pr.totalDegree).trans_lt
            ((totalDegree_map_le' _ _).trans_lt hPr_deg_lt)
        omega
      exact hasSemialgebraicGridBound_of_eval_eq_zero_and_not_dvd d hFC hFC_deg
        ((totalDegree_map_le' _ _).trans (hPr_deg_lt.le.trans hdeg)) hndvd
    let Q : Fin 4 → Set (Fin 4 → ℝ) := fun r ↦
      {x : Fin 4 → ℝ | MvPolynomial.eval (fun i ↦ (x i : ℂ)) FC = 0 ∧
        MvPolynomial.eval (fun i ↦ (x i : ℂ)) ((MvPolynomial.pderiv r F).map ι) = 0}
    have hsub : {x : Fin 4 → ℝ | MvPolynomial.eval x F = 0} ⊆ (Q 0 ∪ Q 1) ∪ (Q 2 ∪ Q 3) := by
      intro x hx; obtain ⟨r, hr⟩ := hsing x hx
      have hev_FC : MvPolynomial.eval (fun i ↦ (x i : ℂ)) FC = 0 := by
        rw [eval_ofReal_map_ofReal x F, hx, Complex.ofReal_zero]
      have hev_Pr :
          MvPolynomial.eval (fun i ↦ (x i : ℂ)) ((MvPolynomial.pderiv r F).map ι) = 0 := by
        rw [eval_ofReal_map_ofReal x (MvPolynomial.pderiv r F), hr, Complex.ofReal_zero]
      fin_cases r <;> [exact Or.inl (Or.inl ⟨hev_FC, hev_Pr⟩);
        exact Or.inl (Or.inr ⟨hev_FC, hev_Pr⟩);
        exact Or.inr (Or.inl ⟨hev_FC, hev_Pr⟩);
        exact Or.inr (Or.inr ⟨hev_FC, hev_Pr⟩)]
    exact (by convert ((hQ 0).union (hQ 1)).union ((hQ 2).union (hQ 3)) using 1; ring :
      HasCartesianGridBound 4 ((Q 0 ∪ Q 1) ∪ (Q 2 ∪ Q 3))
        ((4 : ℝ) - 4 / 3) (4 * (coprimeGridConst 4 d : ℝ))).subset hsub
  · exact (hasSemialgebraicGridBound_of_not_irreducible_map d hdeg hF hFC).mono
      (by linarith [show (0 : ℝ) ≤ coprimeGridConst 4 d by positivity])

end RealComplexDichotomy

end PaperLib.RealAlgebraic
