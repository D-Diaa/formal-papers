module

public import PaperLib.Combinatorics.SimpleGraph.PlanarIncidence.HananiTutteParity
public import PaperLib.Combinatorics.SimpleGraph.PlanarIncidence.RealRootContinuation
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.RingTheory.Nullstellensatz

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Real Algebraic Plane-Curve Arc Decomposition

Decomposes every non-vertical irreducible real algebraic plane curve of degree at most $d$ into
$O(d^3)$ continuous monotone-in-$x$ arcs using `RealRootContinuation`, defines piecewise-linear
mesh-interpolated arc chains, and establishes consecutive-arc disjointness and incidence
double-counting bounds on each branch.

## Main results

- `PaperLib.PlanarIncidence.CurveDecomp` / `PaperLib.PlanarIncidence.exists_curveDecomp`:
  decomposition of a non-vertical irreducible real algebraic plane curve of degree at most $d$
  into continuous branches over at most $d^2 + d + 1$ open $x$-intervals.
- `PaperLib.PlanarIncidence.exists_eq_of_inter_arcChain`: two piecewise-linear mesh-interpolated
  chains of continuous functions over a common sorted $x$-mesh meet only where the underlying
  functions share a common point on an open mesh cell.
- `PaperLib.PlanarIncidence.card_branchPoints_le_consec_add_one`: points on a branch are bounded
  by consecutive branch pairs plus one.

## References

- J. Pach and M. Sharir, *Repeated angles in the plane and related problems*, J. Combin. Theory
  Ser. A **59** (1992), 12–22.
- J. Pach and M. Sharir, *On the number of incidences between points and curves*, Combin. Probab.
  Comput. **7** (1998), 121–127.
-/

public section

namespace PaperLib.PlanarIncidence

open Polynomial

/-! ### 1. Bivariate Polynomial Dictionary -/

section BivariateDictionary

/-- View a bivariate real polynomial $g \in \mathbb{R}[X_0, X_1]$ as a polynomial in $Y = X_1$ with
coefficients in $\mathbb{R}[X_0]$. -/
noncomputable def toBiv (g : MvPolynomial (Fin 2) ℝ) : Polynomial (Polynomial ℝ) :=
  (Polynomial.Bivariate.equivMvPolynomial ℝ).symm g

/-- `toBiv` maps zero to zero. -/
@[simp]
theorem toBiv_zero : toBiv 0 = 0 := map_zero _

private lemma toBiv_C (a : ℝ) : toBiv (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
  unfold toBiv
  simp

private lemma toBiv_X0 : toBiv (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  unfold toBiv
  simp

private lemma toBiv_X1 : toBiv (MvPolynomial.X 1) = Polynomial.X := by
  unfold toBiv
  simp

private lemma toBiv_add (f g : MvPolynomial (Fin 2) ℝ) : toBiv (f + g) = toBiv f + toBiv g :=
  map_add _ f g

private lemma toBiv_mul (f g : MvPolynomial (Fin 2) ℝ) : toBiv (f * g) = toBiv f * toBiv g :=
  map_mul _ f g

private lemma eval_eq_polySlice_eval (g : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] g = (polySlice (toBiv g) x).eval y := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp [toBiv_C]
  | add p q hp hq =>
    simp [toBiv_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · simp [toBiv_mul, toBiv_X0, hp]
    · simp [toBiv_mul, toBiv_X1, hp]

private lemma toBiv_pderiv1 (g : MvPolynomial (Fin 2) ℝ) :
    toBiv (MvPolynomial.pderiv 1 g) = (toBiv g).derivative := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp [toBiv]
  | add p q hp hq =>
    simp [toBiv_add, map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · change toBiv (MvPolynomial.pderiv 1 (p * MvPolynomial.X 0)) =
        (toBiv (p * MvPolynomial.X 0)).derivative
      rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      simp [toBiv_mul, toBiv_X0, hp, mul_comm]
    · change toBiv (MvPolynomial.pderiv 1 (p * MvPolynomial.X 1)) =
        (toBiv (p * MvPolynomial.X 1)).derivative
      rw [Derivation.leibniz, MvPolynomial.pderiv_X_self]
      simp [toBiv_add, toBiv_mul, toBiv_X1, hp, mul_comm]

private lemma eval_pderiv1_eq_polySlice_deriv_eval (g : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 g) =
      (polySlice (toBiv g) x).derivative.eval y := by
  rw [eval_eq_polySlice_eval, toBiv_pderiv1, polySlice_derivative]

private lemma coeff_coeff_toBiv (g : MvPolynomial (Fin 2) ℝ) (j k : ℕ) :
    ((toBiv g).coeff j).coeff k =
      g.coeff (Finsupp.single 0 k + Finsupp.single 1 j) := by
  induction g using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp [toBiv_add, hp, hq]
  | monomial s a =>
    have hmon : MvPolynomial.monomial s a =
        MvPolynomial.C a * MvPolynomial.X 0 ^ (s 0) * MvPolynomial.X 1 ^ (s 1) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, ← mul_assoc]
    have htb : toBiv (MvPolynomial.monomial s a) =
        Polynomial.monomial (s 1) (Polynomial.monomial (s 0) a) := by
      have hpow : ∀ (q : MvPolynomial (Fin 2) ℝ) (n : ℕ), toBiv (q ^ n) = (toBiv q) ^ n :=
        fun q n ↦ map_pow _ q n
      rw [hmon, toBiv_mul, toBiv_mul, toBiv_C, hpow, toBiv_X0, hpow, toBiv_X1]
      rw [← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.C_mul_X_pow_eq_monomial]
    rw [htb, Polynomial.coeff_monomial]
    have heq : (Finsupp.single 0 k + Finsupp.single 1 j = s) ↔ (s 1 = j ∧ s 0 = k) := by
      constructor
      · intro h
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
        simp only [Finsupp.add_apply, Finsupp.single_apply] at h0 h1
        exact ⟨by simpa using h1.symm, by simpa using h0.symm⟩
      · rintro ⟨h1, h0⟩
        ext i
        fin_cases i <;> simp [h0, h1]
    rw [MvPolynomial.coeff_monomial]
    by_cases hj : s 1 = j
    · subst hj
      by_cases hk : s 0 = k
      · subst hk
        have hs : Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) = s := heq.mpr ⟨rfl, rfl⟩
        rw [hs]
        simp
      · have hne : s ≠ Finsupp.single 0 k + Finsupp.single 1 (s 1) := fun h ↦
          hk (heq.mp h.symm).2
        simp [hk, hne]
    · have hne : s ≠ Finsupp.single 0 k + Finsupp.single 1 j := fun h ↦
        hj (heq.mp h.symm).1
      simp [hj, hne]

private lemma add_le_totalDegree_of_coeff_coeff_toBiv_ne_zero {g : MvPolynomial (Fin 2) ℝ}
    {j k : ℕ} (h : ((toBiv g).coeff j).coeff k ≠ 0) : j + k ≤ g.totalDegree := by
  rw [coeff_coeff_toBiv] at h
  have hmem : Finsupp.single 0 k + Finsupp.single 1 j ∈ g.support :=
    MvPolynomial.mem_support_iff.mpr h
  have hle := MvPolynomial.le_totalDegree hmem
  have hsum : (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 j).sum (fun _ n ↦ n) = k + j := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    simp
  omega

private lemma toBiv_natDegree_le_totalDegree (g : MvPolynomial (Fin 2) ℝ) :
    (toBiv g).natDegree ≤ g.totalDegree := by
  rcases eq_or_ne (toBiv g) 0 with h0 | hne
  · simp [h0]
  · have hlc : (toBiv g).coeff (toBiv g).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    have hcoeff : ((toBiv g).coeff (toBiv g).natDegree).coeff
        ((toBiv g).coeff (toBiv g).natDegree).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hlc
    have := add_le_totalDegree_of_coeff_coeff_toBiv_ne_zero hcoeff
    omega

private lemma toBiv_coeff_natDegree_le_totalDegree (g : MvPolynomial (Fin 2) ℝ) (j : ℕ) :
    ((toBiv g).coeff j).natDegree ≤ g.totalDegree := by
  rcases eq_or_ne ((toBiv g).coeff j) 0 with h0 | hne
  · simp [h0]
  · have hcoeff : ((toBiv g).coeff j).coeff ((toBiv g).coeff j).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hne
    have := add_le_totalDegree_of_coeff_coeff_toBiv_ne_zero hcoeff
    omega

private lemma pderiv1_ne_zero_of_one_le_toBiv_natDegree {g : MvPolynomial (Fin 2) ℝ}
    (hdeg : 1 ≤ (toBiv g).natDegree) : MvPolynomial.pderiv 1 g ≠ 0 := by
  intro h0
  have hderiv0 : (toBiv g).derivative = 0 := by rw [← toBiv_pderiv1, h0]; simp [toBiv]
  have hne : toBiv g ≠ 0 := by intro hg0; simp [hg0] at hdeg
  have hlc : (toBiv g).coeff (toBiv g).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hcoeff := congrArg (fun q : Polynomial (Polynomial ℝ) ↦ q.coeff ((toBiv g).natDegree - 1))
    hderiv0
  have hsub : (toBiv g).natDegree - 1 + 1 = (toBiv g).natDegree := Nat.sub_add_cancel hdeg
  rw [Polynomial.coeff_derivative, hsub, ← Nat.cast_add_one, hsub,
    Polynomial.coeff_zero] at hcoeff
  have hcast : (((toBiv g).natDegree : ℕ) : Polynomial ℝ) ≠ 0 := by
    rw [show (((toBiv g).natDegree : ℕ) : Polynomial ℝ) =
      Polynomial.C ((toBiv g).natDegree : ℝ) by simp]
    exact Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  exact (mul_ne_zero hlc hcast) hcoeff

private lemma totalDegree_pderiv1_lt {g : MvPolynomial (Fin 2) ℝ}
    (hdeg : 1 ≤ (toBiv g).natDegree) :
    (MvPolynomial.pderiv 1 g).totalDegree < g.totalDegree := by
  have hg_pos : 1 ≤ g.totalDegree := hdeg.trans (toBiv_natDegree_le_totalDegree g)
  have hle : (MvPolynomial.pderiv 1 g).totalDegree ≤ g.totalDegree - 1 := by
    refine Finset.sup_le fun s hs ↦ ?_
    have hcoeff : (MvPolynomial.pderiv 1 g).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
      ext i; fin_cases i <;> simp
    rw [hs_eq, ← coeff_coeff_toBiv, toBiv_pderiv1, Polynomial.coeff_derivative] at hcoeff
    have hne : ((toBiv g).coeff (s 1 + 1)).coeff (s 0) ≠ 0 := by
      intro h0
      apply hcoeff
      have hmul : ((toBiv g).coeff (s 1 + 1) * ((s 1 : Polynomial ℝ) + 1)).coeff (s 0) =
          ((toBiv g).coeff (s 1 + 1)).coeff (s 0) * ((s 1 : ℝ) + 1) := by
        rw [show ((s 1 : Polynomial ℝ) + 1) = Polynomial.C ((s 1 : ℝ) + 1) by simp,
          Polynomial.coeff_mul_C]
      rw [hmul, h0, zero_mul]
    have hbd := add_le_totalDegree_of_coeff_coeff_toBiv_ne_zero hne
    have hsum : s.sum (fun _ n ↦ n) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  omega

private lemma isRelPrime_pderiv1_of_irreducible {g : MvPolynomial (Fin 2) ℝ}
    (hg : Irreducible g) (hdeg : 1 ≤ (toBiv g).natDegree) :
    IsRelPrime g (MvPolynomial.pderiv 1 g) := by
  intro u hug hud
  obtain ⟨b, hb⟩ := hug
  rcases hg.isUnit_or_isUnit hb with hu | hbu
  · exact hu
  · exfalso
    obtain ⟨q, hq⟩ := hud
    have hgd : g ∣ MvPolynomial.pderiv 1 g := by
      obtain ⟨v, hv⟩ := hbu.exists_right_inv
      refine ⟨v * q, ?_⟩
      calc MvPolynomial.pderiv 1 g = u * q := hq
        _ = (u * (b * v)) * q := by rw [hv, mul_one]
        _ = g * (v * q) := by rw [hb]; ring
    obtain ⟨r, hr⟩ := hgd
    have hd0 : MvPolynomial.pderiv 1 g ≠ 0 := pderiv1_ne_zero_of_one_le_toBiv_natDegree hdeg
    have hr0 : r ≠ 0 := fun h0 ↦ hd0 (by simp [hr, h0])
    have hg0 : g ≠ 0 := hg.ne_zero
    have htot := MvPolynomial.totalDegree_mul_of_isDomain hg0 hr0
    have hlt := totalDegree_pderiv1_lt hdeg
    rw [← hr] at htot
    omega

private lemma polySlice_ne_zero_of_irreducible_nonvert {g : MvPolynomial (Fin 2) ℝ}
    (hg : Irreducible g) (hdeg : 1 ≤ (toBiv g).natDegree) (x : ℝ) :
    polySlice (toBiv g) x ≠ 0 := by
  intro h0
  have hdvd_coeff : ∀ j : ℕ, (Polynomial.X - Polynomial.C x) ∣ (toBiv g).coeff j := by
    intro j
    have hev : ((toBiv g).coeff j).eval x = 0 := by
      have := congrArg (fun q : Polynomial ℝ ↦ q.coeff j) h0
      simpa [polySlice_coeff] using this
    exact Polynomial.dvd_iff_isRoot.mpr hev
  have hdvd_biv : Polynomial.C (Polynomial.X - Polynomial.C x) ∣ toBiv g := by
    choose q hq using hdvd_coeff
    let Q : Polynomial (Polynomial ℝ) :=
      ∑ j ∈ (toBiv g).support, Polynomial.monomial j (q j)
    refine ⟨Q, ?_⟩
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
    rw [Polynomial.coeff_C_mul]
    have hQ : Q.coeff j = ∑ k ∈ (toBiv g).support, (Polynomial.monomial k (q k)).coeff j := by
      simp [Q]
    rw [hQ]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
      Polynomial.mem_support_iff]
    split_ifs with hne
    · exact hq j
    · push Not at hne; rw [hne, mul_zero]
  have hdvd_mv : (MvPolynomial.X 0 - MvPolynomial.C x) ∣ g := by
    obtain ⟨Q, hQ⟩ := hdvd_biv
    refine ⟨Polynomial.Bivariate.equivMvPolynomial ℝ Q, ?_⟩
    have h1 := congrArg (Polynomial.Bivariate.equivMvPolynomial ℝ) hQ
    simp only [toBiv, AlgEquiv.apply_symm_apply, map_mul] at h1
    have hlin : Polynomial.Bivariate.equivMvPolynomial ℝ
        (Polynomial.C (Polynomial.X - Polynomial.C x)) =
        MvPolynomial.X 0 - MvPolynomial.C x := by
      simp [map_sub]
    rwa [hlin] at h1
  have hlin_not_unit : ¬ IsUnit (MvPolynomial.X 0 - MvPolynomial.C x : MvPolynomial (Fin 2) ℝ) := by
    intro hu
    have hne : (MvPolynomial.X 0 - MvPolynomial.C x : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.eval ![x + 1, 0]) h0
      simp at this
    have h0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hne).mp hu
    have h1 : (MvPolynomial.X 0 - MvPolynomial.C x : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := by
      have hge :
          1 ≤ (MvPolynomial.X 0 - MvPolynomial.C x : MvPolynomial (Fin 2) ℝ).totalDegree := by
        have hmem : Finsupp.single (0 : Fin 2) 1 ∈
            (MvPolynomial.X 0 - MvPolynomial.C x : MvPolynomial (Fin 2) ℝ).support := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
            MvPolynomial.coeff_C]
          have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := by
            intro h
            have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
            simp at this
          simp [hne0]
        have := MvPolynomial.le_totalDegree hmem
        simpa using this
      have hle : (MvPolynomial.X 0 - MvPolynomial.C x : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_sub _ _).trans
          (max_le (by simp [MvPolynomial.totalDegree_X]) (by simp [MvPolynomial.totalDegree_C]))
      omega
    omega
  obtain ⟨r, hr⟩ := hdvd_mv
  rcases hg.isUnit_or_isUnit hr with hlu | hru
  · exact hlin_not_unit hlu
  · have hr0 : r ≠ 0 := hru.ne_zero
    have hr_deg0 : r.totalDegree = 0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hr0).mp hru
    have hto : toBiv g =
        Polynomial.C (Polynomial.X - Polynomial.C x) *
          Polynomial.C (Polynomial.C (r.coeff 0)) := by
      have hrC : r = MvPolynomial.C (r.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hr_deg0
      rw [hr, toBiv_mul, hrC, toBiv_C]
      simp [toBiv, map_sub]
    rw [hto, ← map_mul, Polynomial.natDegree_C] at hdeg
    omega

lemma isRelPrime_of_distinct_irr_zeroLocus {g₁ g₂ : MvPolynomial (Fin 2) ℝ}
    (h₁ : Irreducible g₁) (h₂ : Irreducible g₂)
    (hne : MvPolynomial.zeroLocus ℝ (Ideal.span {g₁}) ≠
      MvPolynomial.zeroLocus ℝ (Ideal.span {g₂})) :
    IsRelPrime g₁ g₂ := by
  intro u hu₁ hu₂
  obtain ⟨b₁, hb₁⟩ := hu₁
  rcases h₁.isUnit_or_isUnit hb₁ with hu | hb₁u
  · exact hu
  · obtain ⟨b₂, hb₂⟩ := hu₂
    rcases h₂.isUnit_or_isUnit hb₂ with hu | hb₂u
    · exact hu
    · exfalso
      have ha₁ : Associated u g₁ := ⟨hb₁u.unit, hb₁.symm⟩
      have ha₂ : Associated u g₂ := ⟨hb₂u.unit, hb₂.symm⟩
      have hassoc : Associated g₁ g₂ := ha₁.symm.trans ha₂
      obtain ⟨v, hv⟩ := hassoc
      have hspan : Ideal.span ({g₁} : Set (MvPolynomial (Fin 2) ℝ)) = Ideal.span {g₂} := by
        rw [← hv, Ideal.span_singleton_mul_right_unit v.isUnit]
      exact hne (by rw [hspan])

private lemma aeval_eq_eval_real (z : Fin 2 → ℝ) (g : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.aeval z g = MvPolynomial.eval z g := rfl

lemma disjoint_vertical_irr_curves {g₁ g₂ : MvPolynomial (Fin 2) ℝ}
    (h₁ : Irreducible g₁) (h₂ : Irreducible g₂)
    (hv₁ : (toBiv g₁).natDegree = 0) (hv₂ : (toBiv g₂).natDegree = 0)
    (hne : MvPolynomial.zeroLocus ℝ (Ideal.span {g₁}) ≠
      MvPolynomial.zeroLocus ℝ (Ideal.span {g₂})) :
    Disjoint (MvPolynomial.zeroLocus ℝ (Ideal.span {g₁}))
      (MvPolynomial.zeroLocus ℝ (Ideal.span {g₂})) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have hrel := isRelPrime_of_distinct_irr_zeroLocus h₁ h₂ hne
  have hev₁ : MvPolynomial.eval p g₁ = 0 := by
    rw [← aeval_eq_eval_real]
    exact hp₁ g₁ (Ideal.subset_span (Set.mem_singleton g₁))
  have hev₂ : MvPolynomial.eval p g₂ = 0 := by
    rw [← aeval_eq_eval_real]
    exact hp₂ g₂ (Ideal.subset_span (Set.mem_singleton g₂))
  have hp_eq : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  have hq₁ : ((toBiv g₁).coeff 0).eval (p 0) = 0 := by
    rw [hp_eq, eval_eq_polySlice_eval, Polynomial.eq_C_of_natDegree_eq_zero hv₁] at hev₁
    simpa using hev₁
  have hq₂ : ((toBiv g₂).coeff 0).eval (p 0) = 0 := by
    rw [hp_eq, eval_eq_polySlice_eval, Polynomial.eq_C_of_natDegree_eq_zero hv₂] at hev₂
    simpa using hev₂
  have hdvd₁ : (MvPolynomial.X 0 - MvPolynomial.C (p 0)) ∣ g₁ := by
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq₁
    have htb : toBiv g₁ =
        Polynomial.C (Polynomial.X - Polynomial.C (p 0)) * Polynomial.C r := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hv₁, hr, map_mul]
    refine ⟨Polynomial.Bivariate.equivMvPolynomial ℝ (Polynomial.C r), ?_⟩
    have hmap := congrArg (Polynomial.Bivariate.equivMvPolynomial ℝ) htb
    simp only [toBiv, AlgEquiv.apply_symm_apply, map_mul, map_sub] at hmap
    simpa using hmap
  have hdvd₂ : (MvPolynomial.X 0 - MvPolynomial.C (p 0)) ∣ g₂ := by
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq₂
    have htb : toBiv g₂ =
        Polynomial.C (Polynomial.X - Polynomial.C (p 0)) * Polynomial.C r := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hv₂, hr, map_mul]
    refine ⟨Polynomial.Bivariate.equivMvPolynomial ℝ (Polynomial.C r), ?_⟩
    have hmap := congrArg (Polynomial.Bivariate.equivMvPolynomial ℝ) htb
    simp only [toBiv, AlgEquiv.apply_symm_apply, map_mul, map_sub] at hmap
    simpa using hmap
  have hu := hrel hdvd₁ hdvd₂
  have hne0 : (MvPolynomial.X 0 - MvPolynomial.C (p 0) : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval ![p 0 + 1, 0]) h0
    simp at this
  have hdeg0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hne0).mp hu
  have hmem : Finsupp.single (0 : Fin 2) 1 ∈
      (MvPolynomial.X 0 - MvPolynomial.C (p 0) : MvPolynomial (Fin 2) ℝ).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
      MvPolynomial.coeff_C]
    have hne0' : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := by
      intro h
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      simp at this
    simp [hne0']
  have hge1 := MvPolynomial.le_totalDegree hmem
  simp at hge1
  omega

end BivariateDictionary

/-! ### 2. Common x-Mesh Polygonal Chains and Intersection-to-Crossing Lemma -/

section MeshArcChains

private noncomputable def subXs (xs : List ℝ) (a b : ℝ) : List ℝ :=
  xs.filter fun x ↦ decide (a ≤ x ∧ x ≤ b)

private lemma pairwise_lt_filter {l : List ℝ} (hp : l.Pairwise (· < ·)) (p : ℝ → Bool) :
    (l.filter p).Pairwise (· < ·) :=
  hp.sublist (List.filter_sublist)

private lemma mem_subXs_iff {xs : List ℝ} {a b x : ℝ} :
    x ∈ subXs xs a b ↔ x ∈ xs ∧ a ≤ x ∧ x ≤ b := by
  simp [subXs]

private lemma subXs_head_eq {xs : List ℝ} (hp : xs.Pairwise (· < ·))
    {a b : ℝ} (ha : a ∈ xs) (hab : a ≤ b) : (subXs xs a b).head? = some a := by
  have hsub : (subXs xs a b).Pairwise (· < ·) :=
    pairwise_lt_filter hp (fun x ↦ decide (a ≤ x ∧ x ≤ b))
  have ha_mem : a ∈ subXs xs a b := mem_subXs_iff.mpr ⟨ha, le_rfl, hab⟩
  cases h : subXs xs a b with
  | nil => simp [h] at ha_mem
  | cons x t =>
    simp only [List.head?_cons, Option.some.injEq]
    have hx_mem : x ∈ subXs xs a b := by rw [h]; exact List.mem_cons_self ..
    have hax : a ≤ x := (mem_subXs_iff.mp hx_mem).2.1
    rw [h] at ha_mem hsub
    rcases List.mem_cons.mp ha_mem with rfl | hat
    · rfl
    · have hxa : x < a := (List.pairwise_cons.mp hsub).1 a hat
      linarith

private lemma subXs_getLast_eq {xs : List ℝ} (hp : xs.Pairwise (· < ·))
    {a b : ℝ} (hb : b ∈ xs) (hab : a ≤ b) : (subXs xs a b).getLast? = some b := by
  have hsub : (subXs xs a b).Pairwise (· < ·) :=
    pairwise_lt_filter hp (fun x ↦ decide (a ≤ x ∧ x ≤ b))
  have hb_mem : b ∈ subXs xs a b := mem_subXs_iff.mpr ⟨hb, hab, le_rfl⟩
  have hne : subXs xs a b ≠ [] := fun h0 ↦ by simp [h0] at hb_mem
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq]
  set z := (subXs xs a b).getLast hne
  have hz_mem : z ∈ subXs xs a b := List.getLast_mem hne
  have hzb : z ≤ b := (mem_subXs_iff.mp hz_mem).2.2
  obtain ⟨k, hk, hkb⟩ := List.getElem_of_mem hb_mem
  have hlast : z = (subXs xs a b)[(subXs xs a b).length - 1]'(Nat.sub_lt (by omega) one_pos) :=
    List.getLast_eq_getElem hne
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with hEq | hlt
  · have hget : (subXs xs a b)[(subXs xs a b).length - 1]'(Nat.sub_lt (by omega) one_pos) =
        (subXs xs a b)[k]'hk := by congr 1; exact hEq.symm
    rw [hlast, hget, hkb]
  · have hbz : b < z := by
      rw [← hkb, hlast]
      exact List.pairwise_iff_getElem.mp hsub k _ hk _ hlt
    linarith

private lemma subXs_length_ge_two {xs : List ℝ} (hp : xs.Pairwise (· < ·))
    {a b : ℝ} (ha : a ∈ xs) (hb : b ∈ xs) (hab : a < b) :
    2 ≤ (subXs xs a b).length := by
  have hhead := subXs_head_eq hp ha hab.le
  have hlast := subXs_getLast_eq hp hb hab.le
  cases h : subXs xs a b with
  | nil => simp [h] at hhead
  | cons x t =>
    cases t with
    | nil =>
      rw [h] at hhead hlast
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
      linarith
    | cons y t' => simp

private lemma plSegs_map_mem {l : List ℝ} {g : ℝ → Fin 2 → ℝ} {s : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hs : s ∈ plSegs (l.map g)) :
    ∃ (i : ℕ) (hi : i + 1 < l.length),
      s = (g (l[i]'(by omega)), g (l[i + 1]'hi)) := by
  induction l generalizing s with
  | nil => simp at hs
  | cons x t ih =>
    cases t with
    | nil => simp at hs
    | cons y t' =>
      simp only [List.map_cons, plSegs_cons_cons, List.mem_cons] at hs
      rcases hs with rfl | htail
      · exact ⟨0, by simp, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := ih htail
        exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi, rfl⟩

private lemma subXs_consecutive_no_between {xs : List ℝ} (hp : xs.Pairwise (· < ·))
    {a b : ℝ} {i : ℕ} (hi : i + 1 < (subXs xs a b).length) :
    let u := (subXs xs a b)[i]'(by omega)
    let v := (subXs xs a b)[i + 1]'hi
    u < v ∧ a ≤ u ∧ v ≤ b ∧ u ∈ xs ∧ v ∈ xs ∧ ∀ w ∈ xs, ¬ (u < w ∧ w < v) := by
  intro u v
  have hsub : (subXs xs a b).Pairwise (· < ·) :=
    pairwise_lt_filter hp (fun x ↦ decide (a ≤ x ∧ x ≤ b))
  have huv : u < v := List.pairwise_iff_getElem.mp hsub i (i + 1) (by omega) hi (by omega)
  have hu_mem := mem_subXs_iff.mp (List.getElem_mem (show i < (subXs xs a b).length by omega))
  have hv_mem := mem_subXs_iff.mp (List.getElem_mem hi)
  refine ⟨huv, hu_mem.2.1, hv_mem.2.2, hu_mem.1, hv_mem.1, ?_⟩
  intro w hw ⟨huw, hwv⟩
  have hw_sub : w ∈ subXs xs a b := mem_subXs_iff.mpr ⟨hw, by linarith, by linarith⟩
  obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hw_sub
  rcases lt_trichotomy k i with hki | rfl | hik
  · have := List.pairwise_iff_getElem.mp hsub k i hk (by omega) hki
    linarith
  · linarith
  · rcases eq_or_lt_of_le (show i + 1 ≤ k by omega) with rfl | hlt
    · linarith
    · have := List.pairwise_iff_getElem.mp hsub (i + 1) k hi hk hlt
      linarith

/-- Piecewise-linear polygonal chain sampling the graph of $f$ over mesh points of `xs` in
$[a, b]$. -/
noncomputable def arcChain (xs : List ℝ) (f : ℝ → ℝ) (a b : ℝ) : List (Fin 2 → ℝ) :=
  (subXs xs a b).map fun x ↦ ![x, f x]

lemma arcChain_length {xs : List ℝ} (hp : xs.Pairwise (· < ·))
    (f : ℝ → ℝ) {a b : ℝ} (ha : a ∈ xs) (hb : b ∈ xs) (hab : a < b) :
    2 ≤ (arcChain xs f a b).length := by
  simpa [arcChain] using subXs_length_ge_two hp ha hb hab

lemma arcChain_head {xs : List ℝ} (hp : xs.Pairwise (· < ·))
    (f : ℝ → ℝ) {a b : ℝ} (ha : a ∈ xs) (hab : a ≤ b) :
    (arcChain xs f a b).head? = some ![a, f a] := by
  rw [arcChain, List.head?_map, subXs_head_eq hp ha hab]; rfl

lemma arcChain_last {xs : List ℝ} (hp : xs.Pairwise (· < ·))
    (f : ℝ → ℝ) {a b : ℝ} (hb : b ∈ xs) (hab : a ≤ b) :
    (arcChain xs f a b).getLast? = some ![b, f b] := by
  rw [arcChain, List.getLast?_map, subXs_getLast_eq hp hb hab]; rfl

private lemma segment_x_param {u v y₁ y₂ : ℝ} {z : Fin 2 → ℝ} (_huv : u < v)
    (hz : z ∈ segment ℝ ![u, y₁] ![v, y₂]) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z 0 = (1 - t) * u + t * v ∧ z 1 = (1 - t) * y₁ + t * y₂ := by
  rcases hz with ⟨a, b, ha, hb, hab, hcomb⟩
  have ha_eq : a = 1 - b := by linarith
  refine ⟨b, hb, by linarith, ?_, ?_⟩
  · have h0 := congrArg (fun p : Fin 2 → ℝ ↦ p 0) hcomb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
    rw [ha_eq] at h0
    exact h0.symm
  · have h1 := congrArg (fun p : Fin 2 → ℝ ↦ p 1) hcomb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1
    rw [ha_eq] at h1
    exact h1.symm

/-- If two mesh-sampled polygonal arcs over `xs` have intersecting closed traces, then their
underlying continuous graphs intersect at some `x* ∈ [a₁, b₁] ∩ [a₂, b₂]`. -/
lemma exists_eq_of_inter_arcChain {xs : List ℝ} (hp : xs.Pairwise (· < ·))
    {J₁ J₂ : Set ℝ} (hJ₁ : Convex ℝ J₁) (hJ₂ : Convex ℝ J₂)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContinuousOn f₁ J₁) (hf₂ : ContinuousOn f₂ J₂)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ∈ J₁) (hb₁ : b₁ ∈ J₁) (ha₂ : a₂ ∈ J₂) (hb₂ : b₂ ∈ J₂)
    (hnd : ¬ Disjoint (plTrace (arcChain xs f₁ a₁ b₁)) (plTrace (arcChain xs f₂ a₂ b₂))) :
    ∃ x : ℝ, x ∈ Set.Icc a₁ b₁ ∧ x ∈ Set.Icc a₂ b₂ ∧ f₁ x = f₂ x := by
  rw [Set.not_disjoint_iff] at hnd
  obtain ⟨z, hz₁, hz₂⟩ := hnd
  rw [mem_plTrace_iff_exists_plSegs] at hz₁ hz₂
  obtain ⟨s₁, hs₁, hzs₁⟩ := hz₁
  obtain ⟨s₂, hs₂, hzs₂⟩ := hz₂
  obtain ⟨i₁, hi₁, rfl⟩ := plSegs_map_mem hs₁
  obtain ⟨i₂, hi₂, rfl⟩ := plSegs_map_mem hs₂
  obtain ⟨huv₁, hau₁, hvb₁, hu₁xs, hv₁xs, hno₁⟩ := subXs_consecutive_no_between hp hi₁
  obtain ⟨huv₂, hau₂, hvb₂, hu₂xs, hv₂xs, hno₂⟩ := subXs_consecutive_no_between hp hi₂
  set u₁ := (subXs xs a₁ b₁)[i₁]'(by omega)
  set v₁ := (subXs xs a₁ b₁)[i₁ + 1]'hi₁
  set u₂ := (subXs xs a₂ b₂)[i₂]'(by omega)
  set v₂ := (subXs xs a₂ b₂)[i₂ + 1]'hi₂
  obtain ⟨t₁, ht₁0, ht₁1, hzx₁, hzy₁⟩ := segment_x_param huv₁ hzs₁
  obtain ⟨t₂, ht₂0, ht₂1, hzx₂, hzy₂⟩ := segment_x_param huv₂ hzs₂
  have hzu₁ : u₁ ≤ z 0 := by nlinarith
  have hzv₁ : z 0 ≤ v₁ := by nlinarith
  have hzu₂ : u₂ ≤ z 0 := by nlinarith
  have hzv₂ : z 0 ≤ v₂ := by nlinarith
  -- Consecutive intervals in `xs` with overlapping closures either share an endpoint or coincide
  have hcases : (u₁ = u₂ ∧ v₁ = v₂) ∨ v₁ = u₂ ∨ v₂ = u₁ := by
    by_cases h1 : v₁ ≤ u₂
    · exact Or.inr (Or.inl (le_antisymm h1 (le_trans hzu₂ hzv₁)))
    · by_cases h2 : v₂ ≤ u₁
      · exact Or.inr (Or.inr (le_antisymm h2 (le_trans hzu₁ hzv₂)))
      · push Not at h1 h2
        have hu_eq : u₁ = u₂ := by
          rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
          · exact (hno₁ u₂ hu₂xs ⟨hlt, h1⟩).elim
          · exact heq
          · exact (hno₂ u₁ hu₁xs ⟨hgt, h2⟩).elim
        have hv_eq : v₁ = v₂ := by
          rcases lt_trichotomy v₁ v₂ with hlt | heq | hgt
          · exact (hno₂ v₁ hv₁xs ⟨by linarith, hlt⟩).elim
          · exact heq
          · exact (hno₁ v₂ hv₂xs ⟨by linarith, hgt⟩).elim
        exact Or.inl ⟨hu_eq, hv_eq⟩
  rcases hcases with ⟨hu_eq, hv_eq⟩ | hvu | huv
  · rw [← hu_eq] at hzx₂ hzy₂ hau₂
    rw [← hv_eq] at hzx₂ hzy₂ hvb₂
    have ht_eq : t₁ = t₂ := by
      have hsub : (t₁ - t₂) * (v₁ - u₁) = 0 := by linarith
      have hne : v₁ - u₁ ≠ 0 := sub_ne_zero.mpr huv₁.ne'
      linarith [(mul_eq_zero.mp hsub).resolve_right hne]
    subst ht_eq
    have hdiff0 : (1 - t₁) * (f₁ u₁ - f₂ u₁) + t₁ * (f₁ v₁ - f₂ v₁) = 0 := by linarith
    have hsub₁ : Set.Icc u₁ v₁ ⊆ J₁ := by
      intro x hx
      have h1 : x ∈ Set.Icc a₁ b₁ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (hJ₁.ordConnected.out ha₁ hb₁) h1
    have hsub₂ : Set.Icc u₁ v₁ ⊆ J₂ := by
      intro x hx
      have h2 : x ∈ Set.Icc a₂ b₂ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (hJ₂.ordConnected.out ha₂ hb₂) h2
    have hcont : ContinuousOn (fun x ↦ f₁ x - f₂ x) (Set.Icc u₁ v₁) :=
      (hf₁.mono hsub₁).sub (hf₂.mono hsub₂)
    by_cases hsign : f₁ u₁ - f₂ u₁ ≤ f₁ v₁ - f₂ v₁
    · have h0mem : (0 : ℝ) ∈ Set.Icc (f₁ u₁ - f₂ u₁) (f₁ v₁ - f₂ v₁) := by
        constructor <;> nlinarith
      obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc huv₁.le hcont h0mem
      exact ⟨x, ⟨by linarith [hxIcc.1], by linarith [hxIcc.2]⟩,
        ⟨by linarith [hxIcc.1], by linarith [hxIcc.2]⟩, sub_eq_zero.mp hx0⟩
    · push Not at hsign
      have h0mem : (0 : ℝ) ∈ Set.Icc (f₁ v₁ - f₂ v₁) (f₁ u₁ - f₂ u₁) := by
        constructor <;> nlinarith
      obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc' huv₁.le hcont h0mem
      exact ⟨x, ⟨by linarith [hxIcc.1], by linarith [hxIcc.2]⟩,
        ⟨by linarith [hxIcc.1], by linarith [hxIcc.2]⟩, sub_eq_zero.mp hx0⟩
  · have hz0 : z 0 = v₁ := le_antisymm hzv₁ (by linarith)
    have ht1 : t₁ = 1 := by
      have : (1 - t₁) * (v₁ - u₁) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr huv₁.ne')]
    have ht2 : t₂ = 0 := by
      have : t₂ * (v₂ - u₂) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr huv₂.ne')]
    refine ⟨v₁, ⟨by linarith, hvb₁⟩, ⟨by linarith, by linarith⟩, ?_⟩
    rw [ht1] at hzy₁; rw [ht2] at hzy₂; rw [hvu] at hzy₁; rw [hvu]; linarith
  · have hz0 : z 0 = u₁ := le_antisymm (by linarith) hzu₁
    have ht1 : t₁ = 0 := by
      have : t₁ * (v₁ - u₁) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr huv₁.ne')]
    have ht2 : t₂ = 1 := by
      have : (1 - t₂) * (v₂ - u₂) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr huv₂.ne')]
    refine ⟨u₁, ⟨hau₁, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
    rw [ht1] at hzy₁; rw [ht2] at hzy₂; rw [← huv] at hzy₁; rw [← huv]; linarith

end MeshArcChains

/-! ### 3. Non-Vertical Curve Branch Decomposition -/

section CurveBranches

/-- Decomposition of a non-vertical degree-`≤ d` irreducible real algebraic plane curve `γ` into
strictly ordered continuous $x$-monotone branches over the open gaps between a finite bad
$x$-set of size at most $d^2 + d$. -/
structure CurveDecomp (d : ℕ) (γ : Set (Fin 2 → ℝ)) where
  /-- Finite set of bad $x$-coordinates (leading-coefficient zeros and vertical-tangent
  projections). -/
  badX : Finset ℝ
  badX_card : badX.card ≤ d ^ 2 + d
  vert_card_le : ∀ x : ℝ, {y : ℝ | ![x, y] ∈ γ}.Finite ∧
    Nat.card {y : ℝ // ![x, y] ∈ γ} ≤ d
  /-- Number of real root branches over the `j`-th open gap interval of `badX`. -/
  branchCount : Fin (badX.card + 1) → ℕ
  branchCount_le : ∀ j, branchCount j ≤ d
  /-- Continuous $x$-monotone branch functions over each open gap interval of `badX`. -/
  branchFn : ∀ j, Fin (branchCount j) → ℝ → ℝ
  branchFn_cont : ∀ j i, ContinuousOn (branchFn j i) (gapInterval badX j)
  branchFn_strict : ∀ j, ∀ x ∈ gapInterval badX j, StrictMono fun i ↦ branchFn j i x
  branchFn_iff : ∀ j, ∀ x ∈ gapInterval badX j, ∀ y : ℝ,
    ![x, y] ∈ γ ↔ ∃ i, branchFn j i x = y

lemma exists_curveDecomp {d : ℕ} {g : MvPolynomial (Fin 2) ℝ}
    (hg : Irreducible g) (hgdeg : g.totalDegree ≤ d) (hdeg1 : 1 ≤ (toBiv g).natDegree) :
    Nonempty (CurveDecomp d (MvPolynomial.zeroLocus ℝ (Ideal.span {g}))) := by
  classical
  let Pg := toBiv g
  have hPg_ne : Pg ≠ 0 := by intro h0; simp [Pg, h0] at hdeg1
  have hPg_deg : Pg.natDegree ≤ d := (toBiv_natDegree_le_totalDegree g).trans hgdeg
  have hlc_ne : Pg.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPg_ne
  let lcRoots : Finset ℝ := Pg.leadingCoeff.roots.toFinset
  have hlc_card : lcRoots.card ≤ d := by
    calc lcRoots.card ≤ Pg.leadingCoeff.roots.card := Multiset.toFinset_card_le _
      _ ≤ Pg.leadingCoeff.natDegree := Polynomial.card_roots' _
      _ ≤ g.totalDegree := toBiv_coeff_natDegree_le_totalDegree g Pg.natDegree
      _ ≤ d := hgdeg
  have hrel : IsRelPrime g (MvPolynomial.pderiv 1 g) :=
    isRelPrime_pderiv1_of_irreducible hg hdeg1
  let critSet : Set (Fin 2 → ℝ) :=
    {z : Fin 2 → ℝ | MvPolynomial.aeval z g = 0 ∧
      MvPolynomial.aeval z (MvPolynomial.pderiv 1 g) = 0}
  have hcrit_fin : critSet.Finite := MvPolynomial.IsRelPrime.finite_commonAffineZeros ℝ hrel
  have hcrit_card : hcrit_fin.toFinset.card ≤ d ^ 2 := by
    have h1 : hcrit_fin.toFinset.card = Nat.card critSet := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      rfl
    have h2 : Nat.card critSet ≤ g.totalDegree * (MvPolynomial.pderiv 1 g).totalDegree :=
      MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le ℝ hrel
    have h3 : (MvPolynomial.pderiv 1 g).totalDegree ≤ d :=
      (totalDegree_pderiv1_lt hdeg1).le.trans hgdeg
    have h4 : g.totalDegree * (MvPolynomial.pderiv 1 g).totalDegree ≤ d * d :=
      Nat.mul_le_mul hgdeg h3
    rw [sq]
    omega
  let badX : Finset ℝ := lcRoots ∪ hcrit_fin.toFinset.image (fun z ↦ z 0)
  have hbad_card : badX.card ≤ d ^ 2 + d := by
    calc badX.card ≤ lcRoots.card + (hcrit_fin.toFinset.image (fun z ↦ z 0)).card :=
          Finset.card_union_le _ _
      _ ≤ lcRoots.card + hcrit_fin.toFinset.card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ ≤ d + d ^ 2 := Nat.add_le_add hlc_card hcrit_card
      _ = d ^ 2 + d := Nat.add_comm _ _
  have hmem_zeroLocus : ∀ x y : ℝ,
      ![x, y] ∈ MvPolynomial.zeroLocus ℝ (Ideal.span {g}) ↔ (polySlice Pg x).eval y = 0 := by
    intro x y
    rw [← eval_eq_polySlice_eval g x y]
    constructor
    · intro h
      rw [← aeval_eq_eval_real]
      exact h g (Ideal.subset_span (Set.mem_singleton g))
    · intro h f hf
      rw [Ideal.mem_span_singleton] at hf
      rcases hf with ⟨q, rfl⟩
      rw [map_mul, aeval_eq_eval_real, h, zero_mul]
  have hvert : ∀ x : ℝ, {y : ℝ | ![x, y] ∈ MvPolynomial.zeroLocus ℝ (Ideal.span {g})}.Finite ∧
      Nat.card {y : ℝ // ![x, y] ∈ MvPolynomial.zeroLocus ℝ (Ideal.span {g})} ≤ d := by
    intro x
    have hnex : polySlice Pg x ≠ 0 := polySlice_ne_zero_of_irreducible_nonvert hg hdeg1 x
    have hset : {y : ℝ | ![x, y] ∈ MvPolynomial.zeroLocus ℝ (Ideal.span {g})} =
        ((polySlice Pg x).roots.toFinset : Set ℝ) := by
      ext y
      simp only [Set.mem_ofPred, hmem_zeroLocus, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots hnex, Polynomial.IsRoot.def]
    refine ⟨hset ▸ Finset.finite_toSet _, ?_⟩
    have hnc : Nat.card {y : ℝ // ![x, y] ∈ MvPolynomial.zeroLocus ℝ (Ideal.span {g})} =
        ((polySlice Pg x).roots.toFinset).card := by
      rw [← Set.ncard_coe_finset ((polySlice Pg x).roots.toFinset), ← hset]
      rfl
    rw [hnc]
    calc ((polySlice Pg x).roots.toFinset).card ≤ (polySlice Pg x).roots.card :=
          Multiset.toFinset_card_le _
      _ ≤ (polySlice Pg x).natDegree := Polynomial.card_roots' _
      _ ≤ Pg.natDegree := Polynomial.natDegree_map_le
      _ ≤ d := hPg_deg
  have hbranch : ∀ j : Fin (badX.card + 1),
      ∃ (k : ℕ) (r : Fin k → ℝ → ℝ),
        k ≤ d ∧
        (∀ i : Fin k, ContinuousOn (r i) (gapInterval badX j)) ∧
        (∀ x ∈ gapInterval badX j, StrictMono fun i : Fin k ↦ r i x) ∧
        (∀ x ∈ gapInterval badX j, ∀ y : ℝ,
          ![x, y] ∈ MvPolynomial.zeroLocus ℝ (Ideal.span {g}) ↔ ∃ i : Fin k, r i x = y) := by
    intro j
    have hlc_j : ∀ x ∈ gapInterval badX j, Pg.leadingCoeff.eval x ≠ 0 := by
      intro x hx h0
      have hxnot : x ∉ badX := notMem_of_mem_gapInterval hx
      have hxlc : x ∈ lcRoots :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlc_ne).mpr h0)
      exact hxnot (Finset.mem_union_left _ hxlc)
    have hsimple_j : ∀ x ∈ gapInterval badX j, ∀ y : ℝ,
        (polySlice Pg x).eval y = 0 → (polySlice Pg x).derivative.eval y ≠ 0 := by
      intro x hx y hy0 hd0
      have hxnot : x ∉ badX := notMem_of_mem_gapInterval hx
      have hcrit : ![x, y] ∈ critSet := by
        refine ⟨?_, ?_⟩
        · rw [aeval_eq_eval_real, eval_eq_polySlice_eval]; exact hy0
        · rw [aeval_eq_eval_real, eval_pderiv1_eq_polySlice_deriv_eval]; exact hd0
      have hmem_im : x ∈ hcrit_fin.toFinset.image (fun z ↦ z 0) :=
        Finset.mem_image.mpr ⟨![x, y], hcrit_fin.mem_toFinset.mpr hcrit, rfl⟩
      exact hxnot (Finset.mem_union_right _ hmem_im)
    obtain ⟨k, r, hk, hcont, hstr, hiff⟩ := exists_continuous_realRootBranches Pg
      (isOpen_gapInterval badX j) (isPreconnected_gapInterval badX j) hdeg1 hlc_j hsimple_j
    exact ⟨k, r, hk.trans hPg_deg, hcont, hstr,
      fun x hx y ↦ (hmem_zeroLocus x y).trans (hiff x hx y)⟩
  choose k r hk hcont hstr hiff using hbranch
  exact ⟨⟨badX, hbad_card, hvert, k, hk, r, hcont, hstr, hiff⟩⟩

/-- Unique branch index `(j, i)` containing a point `p ∈ γ` with `p 0 ∉ D.badX`. -/
lemma CurveDecomp.existsUnique_branch {d : ℕ} {γ : Set (Fin 2 → ℝ)}
    (D : CurveDecomp d γ) {p : Fin 2 → ℝ} (hpγ : p ∈ γ) (hpnot : p 0 ∉ D.badX) :
    ∃! b : Σ j : Fin (D.badX.card + 1), Fin (D.branchCount j),
      p 0 ∈ gapInterval D.badX b.1 ∧ D.branchFn b.1 b.2 (p 0) = p 1 := by
  obtain ⟨j, hj⟩ := exists_mem_gapInterval_of_notMem hpnot
  have hp_eq : ![p 0, p 1] = p := by ext i; fin_cases i <;> rfl
  obtain ⟨i, hi⟩ := (D.branchFn_iff j (p 0) hj (p 1)).mp (hp_eq.symm ▸ hpγ)
  refine ⟨⟨j, i⟩, ⟨hj, hi⟩, ?_⟩
  rintro ⟨j', i'⟩ ⟨hj', hi'⟩
  have hjeq : j' = j := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_gapInterval D.badX hne) hj' hj
  subst hjeq
  have hieq : i' = i := (D.branchFn_strict j' (p 0) hj').injective (hi'.trans hi.symm)
  subst hieq
  rfl

end CurveBranches

/-! ### 4. Consecutive Points on an Arc Branch and the PL Arc Graph -/

section ArcGraph

/-- Subset of points of `P` lying on the `b`-th continuous branch of the decomposition `D`. -/
noncomputable def branchPoints {d : ℕ} {γ : Set (Fin 2 → ℝ)}
    (D : CurveDecomp d γ) (P : Finset (Fin 2 → ℝ))
    (b : Σ j : Fin (D.badX.card + 1), Fin (D.branchCount j)) : Finset (Fin 2 → ℝ) :=
  let _ := Classical.decPred fun p : Fin 2 → ℝ ↦
    p 0 ∈ gapInterval D.badX b.1 ∧ D.branchFn b.1 b.2 (p 0) = p 1
  P.filter fun p ↦ p 0 ∈ gapInterval D.badX b.1 ∧ D.branchFn b.1 b.2 (p 0) = p 1

/-- Two points `p, q ∈ P` are consecutive along branch `b` of `D`. -/
@[expose] def IsConsecOnBranch {d : ℕ} {γ : Set (Fin 2 → ℝ)}
    (D : CurveDecomp d γ) (P : Finset (Fin 2 → ℝ))
    (b : Σ j : Fin (D.badX.card + 1), Fin (D.branchCount j))
    (p q : Fin 2 → ℝ) : Prop :=
  p ∈ branchPoints D P b ∧ q ∈ branchPoints D P b ∧ p 0 < q 0 ∧
    ∀ r ∈ branchPoints D P b, ¬ (p 0 < r 0 ∧ r 0 < q 0)

lemma mem_branchPoints_iff {d : ℕ} {γ : Set (Fin 2 → ℝ)}
    (D : CurveDecomp d γ) (P : Finset (Fin 2 → ℝ))
    (b : Σ j : Fin (D.badX.card + 1), Fin (D.branchCount j)) (p : Fin 2 → ℝ) :
    p ∈ branchPoints D P b ↔
      p ∈ P ∧ p 0 ∈ gapInterval D.badX b.1 ∧ D.branchFn b.1 b.2 (p 0) = p 1 := by
  simp [branchPoints]

lemma mem_curve_of_mem_branchPoints {d : ℕ} {γ : Set (Fin 2 → ℝ)}
    (D : CurveDecomp d γ) {P : Finset (Fin 2 → ℝ)}
    {b : Σ j : Fin (D.badX.card + 1), Fin (D.branchCount j)} {p : Fin 2 → ℝ}
    (hp : p ∈ branchPoints D P b) : p ∈ γ := by
  obtain ⟨-, hdom, hfn⟩ := (mem_branchPoints_iff D P b p).mp hp
  have hp_eq : ![p 0, p 1] = p := by ext i; fin_cases i <;> rfl
  rw [← hp_eq]
  exact (D.branchFn_iff b.1 (p 0) hdom (p 1)).mpr ⟨b.2, hfn⟩

lemma branchPoints_eq_of_x_eq {d : ℕ} {γ : Set (Fin 2 → ℝ)}
    (D : CurveDecomp d γ) {P : Finset (Fin 2 → ℝ)}
    {b : Σ j : Fin (D.badX.card + 1), Fin (D.branchCount j)} {p q : Fin 2 → ℝ}
    (hp : p ∈ branchPoints D P b) (hq : q ∈ branchPoints D P b) (hx : p 0 = q 0) : p = q := by
  obtain ⟨-, -, hfp⟩ := (mem_branchPoints_iff D P b p).mp hp
  obtain ⟨-, -, hfq⟩ := (mem_branchPoints_iff D P b q).mp hq
  ext i
  fin_cases i
  · exact hx
  · dsimp; rw [← hfp, ← hfq, hx]

/-- On any branch `b`, the consecutive pairs have cardinality `(branchPoints D P b).card - 1`,
and each unordered consecutive pair `s(p, q)` determines `(p, q)` uniquely by `x`-order. -/
lemma card_branchPoints_le_consec_add_one {d : ℕ} {γ : Set (Fin 2 → ℝ)}
    (D : CurveDecomp d γ) (P : Finset (Fin 2 → ℝ))
    (b : Σ j : Fin (D.badX.card + 1), Fin (D.branchCount j)) :
    let _ := Classical.decPred fun e : Sym2 {p // p ∈ P} ↦
      ∃ (u v : {p // p ∈ P}), s(u, v) = e ∧ IsConsecOnBranch D P b u.1 v.1
    (branchPoints D P b).card ≤
      ((Finset.univ : Finset (Sym2 {p // p ∈ P})).filter fun e ↦
        ∃ (u v : {p // p ∈ P}), s(u, v) = e ∧ IsConsecOnBranch D P b u.1 v.1).card + 1 := by
  classical
  set B := branchPoints D P b
  set X : Finset ℝ := B.image (fun p ↦ p 0)
  have hXcard : X.card = B.card :=
    Finset.card_image_of_injOn fun p hp q hq h ↦ branchPoints_eq_of_x_eq D hp hq h
  set l := X.sort (· ≤ ·)
  have hllen : l.length = B.card := by rw [Finset.length_sort, hXcard]
  have hl_strict : l.Pairwise (· < ·) := by
    have hle := X.pairwise_sort (· ≤ ·)
    have hnd := X.sort_nodup (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (fun hEq ↦ hij.ne ((List.Nodup.getElem_inj_iff hnd).mp hEq))
  rcases Nat.eq_zero_or_pos B.card with h0 | hpos
  · omega
  · have hpt : ∀ k : Fin l.length, ∃ p : {p // p ∈ P}, p.1 ∈ B ∧ p.1 0 = l[k.1]'k.2 := by
      intro k
      have hx : l[k.1]'k.2 ∈ X := (X.mem_sort (· ≤ ·)).mp (List.getElem_mem k.2)
      obtain ⟨p, hpB, hpx⟩ := Finset.mem_image.mp hx
      exact ⟨⟨p, ((mem_branchPoints_iff D P b p).mp hpB).1⟩, hpB, hpx⟩
    choose pf hpfB hpf0 using hpt
    let Eset := (Finset.univ : Finset (Sym2 {p // p ∈ P})).filter fun e ↦
      ∃ (u v : {p // p ∈ P}), s(u, v) = e ∧ IsConsecOnBranch D P b u.1 v.1
    let emb : Fin (l.length - 1) → Sym2 {p // p ∈ P} := fun k ↦
      s(pf ⟨k.1, by omega⟩, pf ⟨k.1 + 1, by omega⟩)
    have hemb_mem : ∀ k : Fin (l.length - 1), emb k ∈ Eset := by
      intro k
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, pf ⟨k.1, by omega⟩, pf ⟨k.1 + 1, by omega⟩,
        rfl, hpfB _, hpfB _, ?_, ?_⟩
      · rw [hpf0, hpf0]
        exact List.pairwise_iff_getElem.mp hl_strict k.1 (k.1 + 1) (by omega) (by omega) (by omega)
      · intro r hr ⟨hlo, hhi⟩
        rw [hpf0] at hlo hhi
        have hrX : r 0 ∈ X := Finset.mem_image.mpr ⟨r, hr, rfl⟩
        obtain ⟨m, hm, hmr⟩ := List.getElem_of_mem ((X.mem_sort (· ≤ ·)).mpr hrX)
        rcases lt_trichotomy m k.1 with hlt | rfl | hgt
        · have := List.pairwise_iff_getElem.mp hl_strict m k.1 hm (by omega) hlt; linarith
        · linarith
        · rcases eq_or_lt_of_le (show k.1 + 1 ≤ m by omega) with rfl | hgt'
          · linarith
          · have := List.pairwise_iff_getElem.mp hl_strict (k.1 + 1) m (by omega) hm hgt'
            linarith
    have hemb_inj : Function.Injective emb := by
      intro k₁ k₂ hEq
      have h1 : l[k₁.1]'(by omega) < l[k₁.1 + 1]'(by omega) :=
        List.pairwise_iff_getElem.mp hl_strict k₁.1 (k₁.1 + 1) (by omega) (by omega) (by omega)
      have h2 : l[k₂.1]'(by omega) < l[k₂.1 + 1]'(by omega) :=
        List.pairwise_iff_getElem.mp hl_strict k₂.1 (k₂.1 + 1) (by omega) (by omega) (by omega)
      rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨ha, hb⟩
      · have hx : l[k₁.1]'(by omega) = l[k₂.1]'(by omega) := by
          rw [← hpf0 ⟨k₁.1, by omega⟩, ← hpf0 ⟨k₂.1, by omega⟩, ha]
        exact Fin.ext ((List.Nodup.getElem_inj_iff (X.sort_nodup (· ≤ ·))).mp hx)
      · have hxa : l[k₁.1]'(by omega) = l[k₂.1 + 1]'(by omega) := by
          rw [← hpf0 ⟨k₁.1, by omega⟩, ← hpf0 ⟨k₂.1 + 1, by omega⟩, ha]
        have hxb : l[k₁.1 + 1]'(by omega) = l[k₂.1]'(by omega) := by
          rw [← hpf0 ⟨k₁.1 + 1, by omega⟩, ← hpf0 ⟨k₂.1, by omega⟩, hb]
        linarith
    have hcard_le : l.length - 1 ≤ Eset.card := by
      calc l.length - 1 = (Finset.univ : Finset (Fin (l.length - 1))).card := by simp
        _ = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hemb_inj).symm
        _ ≤ Eset.card := Finset.card_le_card fun e he ↦ by
            obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp he; exact hemb_mem k
    dsimp only
    have hEeq : Eset = @Finset.filter _ (fun e ↦
        ∃ (u v : {p // p ∈ P}), s(u, v) = e ∧ IsConsecOnBranch D P b u.1 v.1)
        (Classical.decPred _) Finset.univ := by
      ext e; simp [Eset]
    rw [← hEeq]
    omega

/-- Open intervals `(p 0, q 0)` of consecutive pairs on a branch are disjoint unless equal. -/
lemma eq_of_isConsecOnBranch_inter_Ioo {d : ℕ} {γ : Set (Fin 2 → ℝ)}
    (D : CurveDecomp d γ) {P : Finset (Fin 2 → ℝ)}
    {b : Σ j : Fin (D.badX.card + 1), Fin (D.branchCount j)}
    {p₁ q₁ p₂ q₂ : Fin 2 → ℝ}
    (h₁ : IsConsecOnBranch D P b p₁ q₁) (h₂ : IsConsecOnBranch D P b p₂ q₂)
    {x : ℝ} (hx₁ : x ∈ Set.Ioo (p₁ 0) (q₁ 0)) (hx₂ : x ∈ Set.Ioo (p₂ 0) (q₂ 0)) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hp_eq : p₁ 0 = p₂ 0 := by
    rcases lt_trichotomy (p₁ 0) (p₂ 0) with hlt | heq | hgt
    · exact (h₁.2.2.2 p₂ h₂.1 ⟨hlt, lt_trans hx₂.1 hx₁.2⟩).elim
    · exact heq
    · exact (h₂.2.2.2 p₁ h₁.1 ⟨hgt, lt_trans hx₁.1 hx₂.2⟩).elim
  have hq_eq : q₁ 0 = q₂ 0 := by
    rcases lt_trichotomy (q₁ 0) (q₂ 0) with hlt | heq | hgt
    · exact (h₂.2.2.2 q₁ h₁.2.1 ⟨lt_trans hx₂.1 hx₁.2, hlt⟩).elim
    · exact heq
    · exact (h₁.2.2.2 q₂ h₂.2.1 ⟨lt_trans hx₁.1 hx₂.2, hgt⟩).elim
  exact ⟨branchPoints_eq_of_x_eq D h₁.1 h₂.1 hp_eq,
    branchPoints_eq_of_x_eq D h₁.2.1 h₂.2.1 hq_eq⟩

end ArcGraph


end PaperLib.PlanarIncidence
