/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Set.Card
public import PaperLib.RingTheory.MvPolynomial.CompositePolynomial

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Algebraic.Integral
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.EffectiveBertini
import PaperLib.RingTheory.MvPolynomial.RuppertCriterion
import PaperLib.RingTheory.MvPolynomial.SteinGenericFiber
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Stein--Bodin Reducibility Theorem for Multivariate Polynomial Pencils

This module establishes the quantitative Stein--Bodin bound for affine pencils
$F - a \in K[X_0, \dots, X_{n-1}]$ of non-composite multivariate polynomials over an algebraically
closed field $K$ of characteristic $0$, building on
`PaperLib.RingTheory.MvPolynomial.CompositePolynomial` and
`PaperLib.RingTheory.MvPolynomial.SteinGenericFiber`:

1. **Stein--Bodin reducibility bound (`MvPolynomial.ncard_not_irreducible_sub_C_le`)**:
   over an algebraically closed field $K$ of characteristic $0$, for every non-composite polynomial
   $F \in K[X_0, \dots, X_{n-1}]$ of total degree $d$, the set of parameters $a \in K$ for which
   $F - a$ is reducible is finite of cardinality at most $d^2 + d - 1 \le 2 d^2$.
2. **Sharpness and non-vacuity witnesses**: $X_0 X_1 \in K[X_0, X_1]$ (and in particular over
   $\mathbb{C}$) is non-composite with exact reducibility locus $\{0\}$, whereas
   $X_0^2 \in K[X_0, X_1]$ is composite and $X_0^2 - a$ is reducible for every $a \in K$ when $K$
   is algebraically closed.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `MvPolynomial.finite_not_irreducible_sub_C`: finiteness of the reducible fiber locus
  `{a : K | ¬ Irreducible (F - C a)}` for non-composite `F`.
* `MvPolynomial.ncard_not_irreducible_sub_C_le_sq_add_sub_one`: the quantitative bound
  `d ^ 2 + d - 1` on the number of reducible fibers.
* `MvPolynomial.ncard_not_irreducible_sub_C_le`: the quadratic bound `2 * d ^ 2`.
* `MvPolynomial.not_isComposite_X_zero_mul_X_one`,
  `MvPolynomial.not_irreducible_X_zero_mul_X_one_sub_C_eq`,
  `MvPolynomial.not_isComposite_X_zero_mul_X_one_complex`,
  `MvPolynomial.not_irreducible_X_zero_mul_X_one_sub_C_complex_eq`: non-vacuity witnesses via
  `X 0 * X 1`.
* `MvPolynomial.isComposite_X_zero_sq`,
  `MvPolynomial.not_irreducible_X_zero_sq_sub_C_eq_univ`,
  `MvPolynomial.isComposite_X_zero_sq_complex`,
  `MvPolynomial.not_irreducible_X_zero_sq_sub_C_complex_eq_univ`: sharpness witnesses showing that
  non-compositeness cannot be dropped.

## References

* Y. Stein, *The total reducibility order of a polynomial in two variables*, Israel J. Math. 68
  (1989), 109–122, doi:10.1007/bf02764973.
* A. Bodin, *Reducibility of rational functions in several variables*, Israel J. Math. 164 (2008),
  333–347, doi:10.1007/s11856-008-0033-2.
* S. Lang, *Algebra*, Graduate Texts in Mathematics 211, Springer, 2002,
  doi:10.1007/978-1-4613-0041-0.
* D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, Undergraduate Texts in
  Mathematics, Springer, 2007, doi:10.1007/978-0-387-35651-8.
-/

public section

open scoped Polynomial IntermediateField

namespace MvPolynomial

/-! ### 1. Stein--Bodin quantitative reducibility bound -/

section SteinBodin

private lemma exists_eval_map_ne_zero {K L : Type*} [Field K] [Infinite K] [Field L]
    [Algebra K L] :
    ∀ {m : ℕ} {Φ : MvPolynomial (Fin m) L}, Φ ≠ 0 →
      ∃ u : Fin m → K, eval (fun i ↦ algebraMap K L (u i)) Φ ≠ 0
  | 0, Φ, hΦ => by
    have hC : Φ = C (Φ.coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.mp (by
        classical
        rw [totalDegree]
        exact Finset.sup_eq_zero.mpr fun s _ ↦ by rw [Subsingleton.elim s 0]; simp)
    refine ⟨Fin.elim0, fun h0 ↦ hΦ ?_⟩
    rw [hC, eval_C] at h0; rw [hC, h0, map_zero]
  | m + 1, Φ, hΦ => by
    classical
    let P : Polynomial (MvPolynomial (Fin m) L) := finSuccEquiv L m Φ
    have hP : P ≠ 0 := fun h0 ↦ hΦ ((finSuccEquiv L m).injective (by simp [P, h0]))
    have hp_lead : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    obtain ⟨u_tail, hu_tail⟩ := exists_eval_map_ne_zero (K := K) (L := L) hp_lead
    let evTail : MvPolynomial (Fin m) L →+* L := eval (fun i ↦ algebraMap K L (u_tail i))
    let Q : Polynomial L := P.map evTail
    have hQ_lc : Q.coeff P.natDegree ≠ 0 := by rw [Polynomial.coeff_map]; exact hu_tail
    have hQ : Q ≠ 0 := fun h0 ↦ hQ_lc (by simp [h0])
    have h_ex : ∃ x₀ : K, algebraMap K L x₀ ∉ Q.roots.toFinset := by
      by_contra hall; push Not at hall
      have hinj : Function.Injective (algebraMap K L) := (algebraMap K L).injective
      have hfin : (Set.univ : Set K).Finite :=
        Set.Finite.of_finite_image (Q.roots.toFinset.finite_toSet.subset
          (by rintro _ ⟨x, -, rfl⟩; exact hall x)) hinj.injOn
      exact Set.infinite_univ hfin
    obtain ⟨x₀, hx₀⟩ := h_ex
    refine ⟨Fin.cons (α := fun _ ↦ K) x₀ u_tail, fun h0 ↦ hx₀ ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ, Polynomial.IsRoot.def]
    have h_ev : Q.eval (algebraMap K L x₀) =
        eval (fun i ↦ algebraMap K L ((Fin.cons (α := fun _ ↦ K) x₀ u_tail) i)) Φ := by
      have h_sub : ∀ H : MvPolynomial (Fin (m + 1)) L,
          (eval₂Hom (Polynomial.C.comp MvPolynomial.C)
            (Fin.cases Polynomial.X (fun k ↦ Polynomial.C (X k))) H).map evTail =
          eval₂ (Polynomial.C.comp (RingHom.id L))
            (Fin.cases Polynomial.X (fun k ↦ Polynomial.C (algebraMap K L (u_tail k)))) H := by
        intro H; induction H using MvPolynomial.induction_on with
        | C c => simp [evTail]
        | add p q hp hq =>
          rw [map_add, Polynomial.map_add, hp, hq, eval₂_add]
        | mul_X p i hp =>
          simp only [map_mul, eval₂Hom_X', Polynomial.map_mul, hp]
          cases i using Fin.cases <;> simp [evTail]
      change ((finSuccEquiv L m Φ).map evTail).eval _ = _
      rw [finSuccEquiv_apply, h_sub Φ]
      suffices ∀ H : MvPolynomial (Fin (m + 1)) L,
          (eval₂ (Polynomial.C.comp (RingHom.id L))
            (Fin.cases Polynomial.X (fun k ↦ Polynomial.C (algebraMap K L (u_tail k)))) H).eval
              (algebraMap K L x₀) =
          eval (fun i ↦ algebraMap K L ((Fin.cons (α := fun _ ↦ K) x₀ u_tail) i)) H from this Φ
      intro H; induction H using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq =>
        rw [eval₂_add, Polynomial.eval_add, hp, hq, map_add]
      | mul_X p i hp =>
        simp only [map_mul, eval₂_mul, Polynomial.eval_mul, eval_X, hp]
        cases i using Fin.cases <;> simp [eval₂_X]
    exact h_ev.trans h0

private lemma separable_fiberPoly_zero_algClosure {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {m d : ℕ} (hd : 2 ≤ d) {F : MvPolynomial (Fin (m + 1)) K}
    (hdeg : F.totalDegree = d) (hlead : F.coeff (Finsupp.single 0 d) = 1) :
    (fiberPoly (A := AlgebraicClosure (RatFunc K))
      (F.map (algebraMap K (RatFunc K)) - C RatFunc.X) 0).Separable := by
  let KT := RatFunc K
  let L := AlgebraicClosure KT
  let f₀ : Polynomial K := fiberPoly F (0 : Fin m → K)
  have hf₀_deg : f₀.natDegree = d := fiberPoly_natDegree hdeg.le hlead (0 : Fin m → K)
  have hf₀'_ne : f₀.derivative ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : Polynomial K ↦ p.coeff (d - 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative,
      show d - 1 + 1 = d by omega, show f₀.coeff d = f₀.leadingCoeff from hf₀_deg ▸ rfl,
      (fiberPoly_monic hdeg.le hlead (0 : Fin m → K)).leadingCoeff, one_mul,
      show ((d - 1 : ℕ) : K) + 1 = (d : K) by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ d)] at hc
    exact Nat.cast_ne_zero.mpr (by omega) hc
  have hfib_eq : fiberPoly (A := L) (F.map (algebraMap K KT) - C RatFunc.X) 0 =
      f₀.map (algebraMap K L) - Polynomial.C (algebraMap KT L RatFunc.X) := by
    dsimp only [f₀]
    rw [fiberPoly_eq_eval₂, fiberPoly_eq_eval₂]
    suffices ∀ H : MvPolynomial (Fin (m + 1)) K,
        eval₂ (Polynomial.C.comp (algebraMap KT L))
          (Fin.cases Polynomial.X (fun _ : Fin m ↦ Polynomial.C (0 : L)))
          (H.map (algebraMap K KT)) =
          (eval₂ (Polynomial.C.comp (algebraMap K K))
            (Fin.cases Polynomial.X (fun _ : Fin m ↦ Polynomial.C (0 : K))) H).map
            (algebraMap K L) by
      simp only [Pi.zero_apply, eval₂_sub, eval₂_C]
      rw [this F]; rfl
    intro H; induction H using MvPolynomial.induction_on with
    | C c =>
      rw [map_C, eval₂_C, eval₂_C]
      simp [IsScalarTower.algebraMap_apply K KT L]
    | add p q hp hq => rw [map_add, eval₂_add, eval₂_add, Polynomial.map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_X, eval₂_mul, eval₂_mul, Polynomial.map_mul, hp]
      cases i using Fin.cases with | zero => simp | succ j => simp
  rw [hfib_eq, Polynomial.separable_def, Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L]
  intro α; by_contra hboth; push Not at hboth; obtain ⟨h1, h2⟩ := hboth
  rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_map,
    Polynomial.aeval_def, Polynomial.eval₂_map] at h2
  have h2' : Polynomial.eval₂ (algebraMap K L) α f₀.derivative = 0 := by
    simpa [IsScalarTower.algebraMap_apply K KT L] using h2
  have hα_alg : IsAlgebraic K α := ⟨f₀.derivative, hf₀'_ne, by rw [Polynomial.aeval_def]; exact h2'⟩
  have : FiniteDimensional K K⟮α⟯ :=
    IntermediateField.adjoin.finiteDimensional hα_alg.isIntegral
  have : Algebra.IsAlgebraic K K⟮α⟯ := Algebra.IsAlgebraic.of_finite K K⟮α⟯
  have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic K⟮α⟯
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp
    (hbot ▸ IntermediateField.mem_adjoin_simple_self K α)
  rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_map,
    Polynomial.eval₂_C, Algebra.algebraMap_self, RingHom.id_comp, RingHom.id_apply,
    ← hc, Polynomial.eval₂_at_apply, sub_eq_zero,
    IsScalarTower.algebraMap_apply K KT L (f₀.eval c)] at h1
  exact RatFunc.transcendental_X (K := K)
    (((algebraMap KT L).injective h1.symm) ▸ isAlgebraic_algebraMap (f₀.eval c))

private lemma card_factors_le_totalDegree {K : Type*} [Field K] {σ : Type*}
    {P : MvPolynomial σ K} (hP : P ≠ 0) :
    (UniqueFactorizationMonoid.factors P).card ≤ P.totalDegree := by
  obtain ⟨Q, hQ⟩ := (UniqueFactorizationMonoid.factors_prod hP).dvd
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hP (by rw [hQ, h0, mul_zero])
  have hprod_ne : (UniqueFactorizationMonoid.factors P).prod ≠ 0 :=
    fun h0 ↦ hP (by rw [hQ, h0, zero_mul])
  have hle_sum : (UniqueFactorizationMonoid.factors P).card ≤
      ((UniqueFactorizationMonoid.factors P).map totalDegree).sum := by
    have hge1 : ∀ p ∈ UniqueFactorizationMonoid.factors P, 1 ≤ p.totalDegree := fun p hp ↦ by
      have hirr := UniqueFactorizationMonoid.irreducible_of_factor p hp
      by_contra h0
      exact hirr.not_isUnit ((isUnit_iff_totalDegree_eq_zero_of_field hirr.ne_zero).mpr (by omega))
    have hsum_ge : ∀ m : Multiset (MvPolynomial σ K),
        (∀ p ∈ m, 1 ≤ p.totalDegree) → m.card ≤ (m.map totalDegree).sum := by
      intro m
      induction m using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hs
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
        have h1 := hs a (Multiset.mem_cons_self a s)
        have h2 := ih fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp)
        omega
    exact hsum_ge _ hge1
  have hprod_deg : ∀ m : Multiset (MvPolynomial σ K), m.prod ≠ 0 →
      m.prod.totalDegree = (m.map totalDegree).sum := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hm
      have ha_ne : a ≠ 0 := fun h0 ↦ hm (by rw [Multiset.prod_cons, h0, zero_mul])
      have hs_ne : s.prod ≠ 0 := fun h0 ↦ hm (by rw [Multiset.prod_cons, h0, mul_zero])
      rw [Multiset.prod_cons, totalDegree_mul_of_isDomain ha_ne hs_ne,
        Multiset.map_cons, Multiset.sum_cons, ih hs_ne]
  have hP_deg : P.totalDegree =
      (UniqueFactorizationMonoid.factors P).prod.totalDegree + Q.totalDegree := by
    conv_lhs => rw [hQ]
    exact totalDegree_mul_of_isDomain hprod_ne hQ_ne
  rw [hP_deg, hprod_deg _ hprod_ne]
  omega

private lemma finite_and_ncard_not_squarefree_sub_C {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 2 ≤ d) {f : MvPolynomial (Fin 2) K} (hf_deg : f.totalDegree ≤ d)
    (hf_lead : f.coeff (Finsupp.single 0 d) = 1) :
    {a : K | ¬ Squarefree (f - C a)}.Finite ∧
      {a : K | ¬ Squarefree (f - C a)}.ncard ≤ d - 1 := by
  classical
  -- Step 1: Bound the total degree of `∂f/∂X₀` and show it is nonzero.
  have hpd_ne : pderiv 0 f ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : MvPolynomial (Fin 2) K ↦ q.coeff (Finsupp.single 0 (d - 1))) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_pderiv,
      show Finsupp.single (0 : Fin 2) (d - 1) + Finsupp.single 0 1 = Finsupp.single 0 d by
        rw [← Finsupp.single_add]; congr 1; omega,
      hf_lead, one_mul, Finsupp.single_eq_same,
      show ((d - 1 : ℕ) : K) + 1 = (d : K) by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ d)] at hc
    exact Nat.cast_ne_zero.mpr (by omega) hc
  have hpd_deg : (pderiv 0 f).totalDegree ≤ d - 1 := by
    rw [totalDegree]
    refine Finset.sup_le fun s hs ↦ ?_
    have hne : (pderiv 0 f).coeff s ≠ 0 := mem_support_iff.mp hs
    rw [coeff_pderiv] at hne
    have hle := (le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hne))).trans hf_deg
    have hadd : ((s + Finsupp.single (0 : Fin 2) 1).sum fun _ k ↦ k) =
        (s.sum fun _ k ↦ k) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    omega
  -- Step 2: Map each non-squarefree `a` to an irreducible factor of `∂f/∂X₀` dividing `f - C a`.
  let facFin := (UniqueFactorizationMonoid.factors (pderiv 0 f)).toFinset
  have hmap_ex : ∀ a ∈ {a : K | ¬ Squarefree (f - C a)},
      ∃ q ∈ facFin, ¬ IsUnit q ∧ q ∣ f - C a := by
    intro a ha
    have hfa_ne : f - C a ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (Finsupp.single 0 d)) h0
      rw [coeff_sub, hf_lead, coeff_C, ite_eq_right_iff.mpr (fun heq ↦ by
        have := congrArg (fun s : Fin 2 →₀ ℕ ↦ s 0) heq; simp at this; omega),
        sub_zero, AddMonoidAlgebra.coeff_zero] at h1
      exact one_ne_zero h1
    rw [Set.mem_ofPred_eq, squarefree_iff_no_irreducibles hfa_ne] at ha
    push Not at ha
    obtain ⟨h, hh_irr, hh_sq⟩ := ha
    have hh_pd : h ∣ pderiv 0 f := by
      obtain ⟨Q, hQ⟩ := hh_sq
      have hdiff := congrArg (pderiv 0) hQ
      rw [map_sub, pderiv_C, sub_zero, pderiv_mul, pderiv_mul] at hdiff
      rw [hdiff]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_right (dvd_refl h) _)
        (dvd_mul_of_dvd_left (dvd_refl h) _)) Q) (dvd_mul_of_dvd_left (dvd_mul_right h h) _)
    obtain ⟨q, hq_mem, hq_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_factors_of_dvd hpd_ne hh_irr hh_pd
    exact ⟨q, Multiset.mem_toFinset.mpr hq_mem,
      (UniqueFactorizationMonoid.irreducible_of_factor q hq_mem).not_isUnit,
      hq_assoc.symm.dvd.trans (dvd_trans (dvd_mul_left h h) hh_sq)⟩
  -- Step 3: Show the assignment is injective and count factors of `∂f/∂X₀`.
  choose g hg_mem hg_nu hg_dvd using hmap_ex
  let φ : K → MvPolynomial (Fin 2) K :=
    fun a ↦ if h : a ∈ {a : K | ¬ Squarefree (f - C a)} then g a h else 0
  have hφ_mem : ∀ a ∈ {a : K | ¬ Squarefree (f - C a)},
      φ a ∈ (facFin : Set (MvPolynomial (Fin 2) K)) := fun a ha ↦ by
    simp only [φ, dite_eq_left ha, Finset.mem_coe]; exact hg_mem a ha
  have hφ_inj : Set.InjOn φ {a : K | ¬ Squarefree (f - C a)} := by
    intro a₁ ha₁ a₂ ha₂ heq
    by_contra hne
    have hq_eq : g a₁ ha₁ = g a₂ ha₂ := by
      simpa only [φ, dite_eq_left ha₁, dite_eq_left ha₂] using heq
    have hC_dvd : g a₁ ha₁ ∣ C (a₂ - a₁) := by
      rw [C_sub, show C a₂ - C a₁ = (f - C a₁) - (f - C a₂) by ring]
      exact dvd_sub (hg_dvd a₁ ha₁) (hq_eq ▸ hg_dvd a₂ ha₂)
    exact hg_nu a₁ ha₁
      (isUnit_of_dvd_unit hC_dvd ((Ne.isUnit (sub_ne_zero.mpr (Ne.symm hne))).map C))
  refine ⟨Set.Finite.of_finite_image (facFin.finite_toSet.subset ?_) hφ_inj, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact hφ_mem a ha
  · calc {a : K | ¬ Squarefree (f - C a)}.ncard
        ≤ (facFin : Set (MvPolynomial (Fin 2) K)).ncard :=
          Set.ncard_le_ncard_of_injOn φ hφ_mem hφ_inj facFin.finite_toSet
      _ = facFin.card := Set.ncard_coe_finset facFin
      _ ≤ (UniqueFactorizationMonoid.factors (pderiv 0 f)).card := Multiset.toFinset_card_le _
      _ ≤ (pderiv 0 f).totalDegree := card_factors_le_totalDegree hpd_ne
      _ ≤ d - 1 := hpd_deg

private lemma ruppertMatrix_sub_X_natDegree_le {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K) :
    let m₀ := f.degreeOf 0
    let m₁ := f.degreeOf 1
    ∀ (ab : RuppertRow m₀ m₁) (c : RuppertCol m₀ m₁),
      (ruppertMatrix (f.map Polynomial.C - C Polynomial.X) m₀ m₁ ab c).natDegree ≤
        if ab.1.val < m₀ ∧ ab.2.val < m₁ then 1 else 0 := by
  classical
  intro m₀ m₁ ab c
  rw [ruppertMatrix_def]
  let fX : MvPolynomial (Fin 2) (Polynomial K) := f.map Polynomial.C - C Polynomial.X
  have hdeg_of_le (g h : MvPolynomial (Fin 2) K)
      (hg0 : ∀ s ∈ g.support, s 0 < m₀ ∧ s 1 ≤ m₁)
      (hh0 : ∀ s ∈ h.support, s 0 ≤ m₀ ∧ s 1 < m₁) :
      ((ruppertPDE fX (g.map Polynomial.C) (h.map Polynomial.C)).coeff
        (bidegExp ab.1 ab.2)).natDegree ≤
          if ab.1.val < m₀ ∧ ab.2.val < m₁ then 1 else 0 := by
    let p_const := f * (pderiv 0 h - pderiv 1 g) - pderiv 0 f * h + pderiv 1 f * g
    have hpde_eq : ruppertPDE fX (g.map Polynomial.C) (h.map Polynomial.C) =
        p_const.map Polynomial.C -
          C Polynomial.X * ((pderiv 0 h - pderiv 1 g).map Polynomial.C) := by
      rw [ruppertPDE_def]
      dsimp only [fX, p_const]
      rw [map_sub, pderiv_C, sub_zero, map_sub, pderiv_C, sub_zero, pderiv_map, pderiv_map,
        pderiv_map, pderiv_map]
      simp [map_add, map_sub, map_mul]
      ring
    rw [hpde_eq, coeff_sub, coeff_C_mul, coeff_map, coeff_map]
    split_ifs with hlt
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    · have hzero : (pderiv 0 h - pderiv 1 g).coeff (bidegExp ab.1 ab.2) = 0 := by
        rw [coeff_sub]
        have h1 : (pderiv 0 h).coeff (bidegExp ab.1 ab.2) = 0 := by
          by_contra hne
          rw [coeff_pderiv] at hne
          have := hh0 _ (mem_support_iff.mpr (left_ne_zero_of_mul hne))
          simp only [Finsupp.add_apply, bidegExp_apply_zero, bidegExp_apply_one,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            add_zero] at this
          omega
        have h2 : (pderiv 1 g).coeff (bidegExp ab.1 ab.2) = 0 := by
          by_contra hne
          rw [coeff_pderiv] at hne
          have := hg0 _ (mem_support_iff.mpr (left_ne_zero_of_mul hne))
          simp only [Finsupp.add_apply, bidegExp_apply_zero, bidegExp_apply_one,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            add_zero] at this
          omega
        rw [h1, h2, sub_zero]
      rw [hzero, map_zero, mul_zero, sub_zero, Polynomial.natDegree_C]
  have hzero_map : (0 : MvPolynomial (Fin 2) (Polynomial K)) =
      (0 : MvPolynomial (Fin 2) K).map Polynomial.C := by simp
  have hmon_map (i j : ℕ) :
      (monomial (bidegExp i j) (1 : Polynomial K) : MvPolynomial (Fin 2) (Polynomial K)) =
        (monomial (bidegExp i j) (1 : K)).map Polynomial.C := by simp
  have hmem_mon {i j : ℕ} {s : Fin 2 →₀ ℕ}
      (hs : s ∈ (monomial (bidegExp i j) (1 : K)).support) : s = bidegExp i j := by
    rw [support_monomial] at hs
    split_ifs at hs
    · simp at hs
    · exact Finset.mem_singleton.mp hs
  rcases c with ij | ij
  · dsimp only
    rw [hzero_map, hmon_map]
    refine hdeg_of_le _ _ (fun s hs ↦ ?_) (fun s hs ↦ by simp at hs)
    rw [hmem_mon hs]
    simp [ij.1.2, Nat.le_of_lt_succ ij.2.2]
  · dsimp only
    rw [hzero_map, hmon_map]
    refine hdeg_of_le _ _ (fun s hs ↦ by simp at hs) (fun s hs ↦ ?_)
    rw [hmem_mon hs]
    simp [ij.2.2, Nat.le_of_lt_succ ij.1.2]

private lemma finrank_ruppertSpace_le_one_of_submatrix {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} {m₀ m₁ : ℕ} (hm₀ : f.degreeOf 0 = m₀) (hm₁ : f.degreeOf 1 = m₁)
    {c : ℕ} (hc : c = Fintype.card (RuppertCol m₀ m₁) - 1)
    (rowIdx : Fin c → RuppertRow m₀ m₁) (colIdx : Fin c → RuppertCol m₀ m₁)
    (hdet : ((ruppertMatrix f m₀ m₁).submatrix rowIdx colIdx).det ≠ 0) :
    Module.finrank K (RuppertSpace f) ≤ 1 := by
  classical
  let A := ruppertMatrix f m₀ m₁
  let injCol : (Fin c → K) →ₗ[K] (RuppertCol m₀ m₁ → K) :=
    { toFun := fun v j ↦ ∑ a : Fin c, if colIdx a = j then v a else 0
      map_add' := fun u v ↦ by ext j; simp [← Finset.sum_add_distrib, ite_add_zero]
      map_smul' := fun r v ↦ by ext j; simp [Finset.mul_sum, apply_ite (r * ·)] }
  let projRow : (RuppertRow m₀ m₁ → K) →ₗ[K] (Fin c → K) :=
    { toFun := fun w a ↦ w (rowIdx a), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcomp : projRow.comp (A.mulVecLin.comp injCol) = (A.submatrix rowIdx colIdx).mulVecLin := by
    apply LinearMap.ext; intro v; ext a
    simp only [LinearMap.comp_apply, projRow, injCol, Matrix.mulVecLin_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    trans ∑ j : RuppertCol m₀ m₁, ∑ b : Fin c, if colIdx b = j then A (rowIdx a) j * v b else 0
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ by simp
  have hinj_sub : Function.Injective (A.submatrix rowIdx colIdx).mulVecLin := by
    intro u v huv
    have h0 : (A.submatrix rowIdx colIdx).mulVec (u - v) = 0 := by
      simpa [Matrix.mulVec_sub] using sub_eq_zero.mpr huv
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet h0)
  have hinj_mid : Function.Injective (A.mulVecLin.comp injCol) := fun u v h ↦
    hinj_sub (by
      calc (A.submatrix rowIdx colIdx).mulVecLin u
          = projRow ((A.mulVecLin.comp injCol) u) := by rw [← hcomp]; rfl
        _ = projRow ((A.mulVecLin.comp injCol) v) := by rw [h]
        _ = (A.submatrix rowIdx colIdx).mulVecLin v := by rw [← hcomp]; rfl)
  have hinj_col : Function.Injective injCol := fun u v h ↦
    hinj_mid (by simp only [LinearMap.comp_apply, h])
  have hker_disj : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.range injCol) := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro _ ⟨hker, y, rfl⟩
    have hy : y = 0 := hinj_mid (hker.trans (LinearMap.map_zero _).symm)
    rw [hy, map_zero]
  have hrange_dim : Module.finrank K (LinearMap.range injCol) = c := by
    rw [LinearMap.finrank_range_of_inj hinj_col, Module.finrank_fin_fun]
  have hsum_le : Module.finrank K (LinearMap.ker A.mulVecLin) +
      Module.finrank K (LinearMap.range injCol) ≤
      Module.finrank K (RuppertCol m₀ m₁ → K) := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq, hker_disj.eq_bot, finrank_bot, add_zero]
    exact Submodule.finrank_le _
  rw [hrange_dim, Module.finrank_pi, hc] at hsum_le
  have hker_le : Module.finrank K (LinearMap.ker A.mulVecLin) ≤ 1 := by omega
  subst hm₀; subst hm₁
  exact (ruppertSpaceEquivKer f).finrank_eq.trans_le hker_le

private lemma not_isUnit_X_sub_C {σ K : Type*} [Field K] (i : σ) (c : K) :
    ¬ IsUnit (X i - C c : MvPolynomial σ K) := fun hu ↦ by
  have htd := totalDegree_eq_zero_of_isUnit hu
  have hX : (X i - C c : MvPolynomial σ K).totalDegree = 1 := by
    rw [sub_eq_add_neg, ← map_neg C c]
    exact (totalDegree_add_eq_left_of_totalDegree_lt
      (by rw [totalDegree_C, totalDegree_X]; omega)).trans (totalDegree_X i)
  omega

private lemma degreeOf_map_sub_C {σ K E : Type*} [Field K] [Field E] [Algebra K E]
    (f : MvPolynomial σ K) (i : σ) (c : E) :
    (f.map (algebraMap K E) - C c).degreeOf i = f.degreeOf i := by
  classical
  apply le_antisymm
  · rw [degreeOf_eq_sup]
    refine Finset.sup_le fun s hs ↦ ?_
    rcases Finset.mem_union.mp (support_sub σ _ _ hs) with h1 | h2
    · rw [support_map_of_injective f (algebraMap K E).injective] at h1
      exact monomial_le_degreeOf i h1
    · rw [support_C] at h2; split_ifs at h2
      · simp at h2
      · rw [Finset.mem_singleton.mp h2]; simp
  · rw [degreeOf_eq_sup, degreeOf_eq_sup]
    refine Finset.sup_le fun s hs ↦ ?_
    by_cases hs0 : s = 0
    · rw [hs0]; simp
    · refine Finset.le_sup (f := fun t : σ →₀ ℕ ↦ t i) ?_
      rw [mem_support_iff, coeff_sub, coeff_map, coeff_C,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hs0), sub_zero]
      exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr (mem_support_iff.mp hs)

private lemma exists_det_submatrix_ruppertMatrix_poly {K : Type*} [Field K]
    [CharZero K] {d : ℕ} (hd : 2 ≤ d) {f : MvPolynomial (Fin 2) K} (hf_deg : f.totalDegree = d)
    (hf_lead : f.coeff (Finsupp.single 0 d) = 1)
    (hf_abs : (f.map (algebraMap K (RatFunc K)) - C RatFunc.X).IsAbsolutelyIrreducible) :
    ∃ (Δ : Polynomial K), Δ ≠ 0 ∧ Δ.natDegree ≤ d ^ 2 ∧
      ∀ a : K, Δ.eval a ≠ 0 → Irreducible (f - C a) ∨ ¬ Squarefree (f - C a) := by
  classical
  -- Step 1: Identify bidegree `(m₀, m₁)` of `f` and `f - T`, and compute the Ruppert matrix rank.
  let KT := RatFunc K
  let f_KT : MvPolynomial (Fin 2) KT := f.map (algebraMap K KT) - C RatFunc.X
  have hm₀_K : f.degreeOf 0 = d := by
    apply le_antisymm ((degreeOf_le_totalDegree f 0).trans hf_deg.le)
    rw [degreeOf_eq_sup]
    have hsup : (Finsupp.single (0 : Fin 2) d) 0 ≤
        f.support.sup (fun s : Fin 2 →₀ ℕ ↦ s 0) :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s 0)
        (mem_support_iff.mpr (by rw [hf_lead]; exact one_ne_zero))
    simpa [Finsupp.single_eq_same] using hsup
  set m₀ := f.degreeOf 0
  set m₁ := f.degreeOf 1
  have hm₀_KT : f_KT.degreeOf 0 = m₀ := degreeOf_map_sub_C f 0 RatFunc.X
  have hm₁_KT : f_KT.degreeOf 1 = m₁ := degreeOf_map_sub_C f 1 RatFunc.X
  have hfin1 : Module.finrank KT (RuppertSpace f_KT) = 1 :=
    finrank_ruppertSpace_eq_one_of_isAbsolutelyIrreducible hf_abs
  let A_KT := ruppertMatrix f_KT m₀ m₁
  have hker1 : Module.finrank KT (LinearMap.ker A_KT.mulVecLin) = 1 := by
    have heqv : RuppertSpace f_KT ≃ₗ[KT] LinearMap.ker A_KT.mulVecLin := by
      have h := ruppertSpaceEquivKer f_KT
      rwa [hm₀_KT, hm₁_KT] at h
    rw [← heqv.finrank_eq, hfin1]
  have hrank : A_KT.rank = Fintype.card (RuppertCol m₀ m₁) - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A_KT.mulVecLin
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, hker1,
      Module.finrank_pi] at hrn
    omega
  -- Step 2: Lift a nonzero `(N - 1) × (N - 1)` minor of `A_KT` to a polynomial `Δ ∈ K[T]`.
  set c := Fintype.card (RuppertCol m₀ m₁) - 1
  obtain ⟨rowIdx, colIdx, hdet_KT⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrank.ge
  let A_poly : Matrix (RuppertRow m₀ m₁) (RuppertCol m₀ m₁) (Polynomial K) :=
    ruppertMatrix (f.map Polynomial.C - C Polynomial.X) m₀ m₁
  let Δ : Polynomial K := (A_poly.submatrix rowIdx colIdx).det
  have hA_poly_KT : A_poly.map (algebraMap (Polynomial K) KT) = A_KT := by
    dsimp only [A_poly, A_KT, f_KT]
    rw [ruppertMatrix_map]
    congr 1
    rw [map_sub, MvPolynomial.map_map, map_C, RatFunc.algebraMap_X]
    congr 1
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hdet_KT <| by
    have hmap := RingHom.map_det_submatrix (algebraMap (Polynomial K) KT) A_poly rowIdx colIdx
    rw [show (A_poly.submatrix rowIdx colIdx).det = Δ from rfl, h0, map_zero, hA_poly_KT] at hmap
    exact hmap.symm
  -- Step 3: Bound `Δ.natDegree ≤ m₀ * m₁ ≤ d ^ 2` via the row-degree structure of `A_poly`.
  have hΔ_deg : Δ.natDegree ≤ d ^ 2 := by
    dsimp only [Δ]
    rw [Matrix.det_apply']
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    change (∏ i : Fin c, A_poly (rowIdx (σ i)) (colIdx i)).natDegree ≤ d ^ 2
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    let S_good : Finset (Fin c) :=
      Finset.univ.filter fun i ↦ (rowIdx (σ i)).1.val < m₀ ∧ (rowIdx (σ i)).2.val < m₁
    calc ∑ i : Fin c, (A_poly (rowIdx (σ i)) (colIdx i)).natDegree
        ≤ ∑ i : Fin c, if (rowIdx (σ i)).1.val < m₀ ∧ (rowIdx (σ i)).2.val < m₁ then 1 else 0 :=
          Finset.sum_le_sum fun i _ ↦ ruppertMatrix_sub_X_natDegree_le f _ _
      _ = S_good.card := by simp [S_good]
      _ ≤ Fintype.card (Fin m₀ × Fin m₁) := by
          let emb : Fin c → Fin (2 * m₀ + 1) × Fin (2 * m₁ + 1) :=
            fun i ↦ ((rowIdx (σ i)).1, (rowIdx (σ i)).2)
          have hemb_inj : Function.Injective emb := fun i j hij ↦ by
            apply σ.injective; apply rowIdx.injective
            exact Prod.ext
              (congrArg (fun p : Fin (2 * m₀ + 1) × Fin (2 * m₁ + 1) ↦ p.1) hij)
              (congrArg (fun p : Fin (2 * m₀ + 1) × Fin (2 * m₁ + 1) ↦ p.2) hij)
          let goodRows : Finset (Fin (2 * m₀ + 1) × Fin (2 * m₁ + 1)) :=
            Finset.univ.filter fun ab ↦ ab.1.val < m₀ ∧ ab.2.val < m₁
          have hcard_le : S_good.card ≤ goodRows.card :=
            Finset.card_le_card_of_injOn emb
              (fun i hi ↦ by
                rw [Finset.mem_coe, Finset.mem_filter] at hi ⊢
                exact ⟨Finset.mem_univ _, hi.2⟩)
              (fun i _ j _ hij ↦ hemb_inj hij)
          have hcard_eq : goodRows.card = Fintype.card (Fin m₀ × Fin m₁) := by
            refine Finset.card_bij (fun ab hab ↦
              (⟨ab.1.val, (Finset.mem_filter.mp hab).2.1⟩,
                ⟨ab.2.val, (Finset.mem_filter.mp hab).2.2⟩))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a _ b _ h ↦ Prod.ext
                (Fin.ext (congrArg (fun x : Fin m₀ × Fin m₁ ↦ x.1.val) h))
                (Fin.ext (congrArg (fun x : Fin m₀ × Fin m₁ ↦ x.2.val) h)))
              (fun xy _ ↦ ⟨(⟨xy.1.val, by omega⟩, ⟨xy.2.val, by omega⟩),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, xy.1.2, xy.2.2⟩, rfl⟩)
          exact hcard_le.trans_eq hcard_eq
      _ = m₀ * m₁ := by simp
      _ ≤ d * d := Nat.mul_le_mul hm₀_K.le ((degreeOf_le_totalDegree f 1).trans hf_deg.le)
      _ = d ^ 2 := (sq d).symm
  -- Step 4: Specialize `Δ` at `a ∈ K` and invoke the Ruppert--Gao criterion.
  refine ⟨Δ, hΔ_ne, hΔ_deg, fun a ha ↦ ?_⟩
  have hm_a : ∀ i : Fin 2, (f - C a).degreeOf i = f.degreeOf i := fun i ↦ by
    have h := degreeOf_map_sub_C f i a
    rwa [Algebra.algebraMap_self, MvPolynomial.map_id] at h
  have hA_a : A_poly.map (Polynomial.evalRingHom a) = ruppertMatrix (f - C a) m₀ m₁ := by
    dsimp only [A_poly]
    rw [ruppertMatrix_map]; congr 1
    rw [map_sub, map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    congr 1; ext s; rw [coeff_map, Polynomial.coe_evalRingHom]
    exact Polynomial.eval_C
  have hdet_a : ((ruppertMatrix (f - C a) m₀ m₁).submatrix rowIdx colIdx).det ≠ 0 := by
    have hmap := RingHom.map_det_submatrix (Polynomial.evalRingHom a) A_poly rowIdx colIdx
    rw [show (A_poly.submatrix rowIdx colIdx).det = Δ from rfl, hA_a] at hmap
    rw [← hmap]; exact ha
  have hfin_le :=
    finrank_ruppertSpace_le_one_of_submatrix (hm_a 0) (hm_a 1) rfl rowIdx colIdx hdet_a
  by_cases hsq : Squarefree (f - C a)
  · left; by_contra hred
    have hdeg_pos : 1 ≤ (f - C a).totalDegree := by
      have h := totalDegree_map_sub_C_eq (by omega : 1 ≤ f.totalDegree) a
      rw [Algebra.algebraMap_self, map_id] at h; omega
    have h2 := two_le_finrank_ruppertSpace_of_not_irreducible hdeg_pos hsq hred
      (Or.inl (ringChar.eq_zero (R := K)))
    omega
  · exact Or.inr hsq

private lemma steinBodin_monic_fin2 {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (hd : 2 ≤ d) {f : MvPolynomial (Fin 2) K} (hf_deg : f.totalDegree = d)
    (hf_lead : f.coeff (Finsupp.single 0 d) = 1)
    (hf_abs : (f.map (algebraMap K (RatFunc K)) - C RatFunc.X).IsAbsolutelyIrreducible) :
    {a : K | ¬ Irreducible (f - C a)}.Finite ∧
      {a : K | ¬ Irreducible (f - C a)}.ncard ≤ d ^ 2 + d - 1 := by
  classical
  obtain ⟨Δ, hΔ_ne, hΔ_deg, hΔ_spec⟩ :=
    exists_det_submatrix_ruppertMatrix_poly hd hf_deg hf_lead hf_abs
  obtain ⟨hsq_fin, hsq_card⟩ := finite_and_ncard_not_squarefree_sub_C hd hf_deg.le hf_lead
  have hsub : {a : K | ¬ Irreducible (f - C a)} ⊆
      (Δ.roots.toFinset : Set K) ∪ {a : K | ¬ Squarefree (f - C a)} := by
    intro a ha
    rw [Set.mem_union, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hΔ_ne,
      Polynomial.IsRoot.def, Set.mem_ofPred_eq]
    by_cases hrt : Δ.eval a = 0
    · exact Or.inl hrt
    · exact Or.inr ((hΔ_spec a hrt).resolve_left ha)
  have hunion_fin : ((Δ.roots.toFinset : Set K) ∪ {a : K | ¬ Squarefree (f - C a)}).Finite :=
    Δ.roots.toFinset.finite_toSet.union hsq_fin
  refine ⟨hunion_fin.subset hsub, ?_⟩
  calc {a : K | ¬ Irreducible (f - C a)}.ncard
      ≤ ((Δ.roots.toFinset : Set K) ∪ {a : K | ¬ Squarefree (f - C a)}).ncard :=
        Set.ncard_le_ncard hsub hunion_fin
    _ ≤ (Δ.roots.toFinset : Set K).ncard + {a : K | ¬ Squarefree (f - C a)}.ncard :=
        Set.ncard_union_le _ _
    _ ≤ Δ.roots.toFinset.card + (d - 1) := by
        rw [Set.ncard_coe_finset]; exact Nat.add_le_add_left hsq_card _
    _ ≤ Δ.natDegree + (d - 1) :=
        Nat.add_le_add_right ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Δ)) _
    _ ≤ d ^ 2 + (d - 1) := Nat.add_le_add_right hΔ_deg _
    _ = d ^ 2 + d - 1 := by omega

private lemma steins_reduction_fin2 {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} {F : MvPolynomial (Fin n) K} (hF : ¬ F.IsComposite) (hd : 2 ≤ F.totalDegree) :
    ∃ (e : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K) (f : MvPolynomial (Fin 2) K),
      f.totalDegree = F.totalDegree ∧
      f.coeff (Finsupp.single 0 F.totalDegree) = 1 ∧
      (f.map (algebraMap K (RatFunc K)) - C RatFunc.X).IsAbsolutelyIrreducible ∧
      ∀ a : K, Irreducible (f - C a) → Irreducible (e F - C a) := by
  classical
  -- Step 1: Rule out `n ≤ 1` and normalize `F` to `G = e F` monic of degree `d` in `X 0`.
  rcases n with _ | m
  · exfalso
    have h0 : F.totalDegree = 0 := by
      rw [totalDegree]; exact Finset.sup_eq_zero.mpr fun s _ ↦ by rw [Subsingleton.elim s 0]; simp
    omega
  · rcases m with _ | m
    · exfalso; exact hF (isComposite_fin_one_of_two_le_totalDegree hd)
    · set d := F.totalDegree
      obtain ⟨e, he_deg, he_lead⟩ :=
        exists_algEquiv_coeff_single_zero_eq_one (by omega : 1 ≤ d) (rfl : F.totalDegree = d)
      let G := e F
      have hG_nc : ¬ G.IsComposite := fun hc ↦ hF ((isComposite_algEquiv_iff e).mp hc)
      -- Step 2: Apply generic-fiber irreducibility and effective Bertini to slice `G` to `Fin 2`.
      have hG_abs := isAbsolutelyIrreducible_sub_C_X_of_not_isComposite hG_nc
      let KT := RatFunc K
      let L := AlgebraicClosure KT
      have hG_L_irr : Irreducible (G.map (algebraMap K L) - C (algebraMap KT L RatFunc.X)) := by
        have h := (isAbsolutelyIrreducible_iff_of_isAlgClosed L).mp hG_abs
        rwa [map_sub, MvPolynomial.map_map, map_C, ← IsScalarTower.algebraMap_eq K KT L] at h
      let G_L : MvPolynomial (Fin (m + 1 + 1)) L :=
        G.map (algebraMap K L) - C (algebraMap KT L RatFunc.X)
      have hG_L_deg : G_L.totalDegree ≤ d := by
        dsimp only [G_L]
        have hG1 : 1 ≤ G.totalDegree := by dsimp only [G]; omega
        exact ((totalDegree_map_sub_C_eq hG1 _).trans he_deg).le
      have hG_L_lead : G_L.coeff (Finsupp.single 0 d) = 1 := by
        dsimp only [G_L]
        rw [coeff_sub, coeff_map, coeff_C, ite_eq_right_iff.mpr (fun heq ↦ by
          have := congrArg (fun s : Fin (m + 1 + 1) →₀ ℕ ↦ s 0) heq; simp at this; omega),
          sub_zero, he_lead, map_one]
      have hsep : (fiberPoly (A := L) (G.map (algebraMap K KT) - C RatFunc.X) 0).Separable :=
        separable_fiberPoly_zero_algClosure hd he_deg he_lead
      have hfib_L : fiberPoly G_L (0 : Fin (m + 1) → L) =
          fiberPoly (A := L) (G.map (algebraMap K KT) - C RatFunc.X) 0 := by
        rw [fiberPoly_eq_eval₂, fiberPoly_eq_eval₂]
        simp only [G_L, eval₂_sub, eval₂_C, RingHom.comp_apply, eval₂_map]
        congr 1
      obtain ⟨Φ, hΦ_ne, _, hΦ_spec⟩ :=
        exists_bertini_irreducible_poly hd hG_L_irr hG_L_deg hG_L_lead (hfib_L ▸ hsep)
      obtain ⟨u₀, hu₀⟩ := exists_eval_map_ne_zero (K := K) (L := L) hΦ_ne
      let f : MvPolynomial (Fin 2) K := sliceMv G 0 u₀
      have hf_deg : f.totalDegree = d := sliceMv_totalDegree_eq he_deg.le he_lead 0 u₀
      have hf_lead : f.coeff (Finsupp.single 0 d) = 1 := by
        have h := congrArg (fun p : Polynomial K ↦ p.coeff 0)
          (sliceXY_coeff_eq_one_of_monic he_deg.le he_lead (0 : Fin (m + 1) → K) u₀)
        rw [← mvToBivX_sliceMv] at h
        change ((mvToBivX K (sliceMv G 0 u₀)).coeff d).coeff 0 = (1 : Polynomial K).coeff 0 at h
        rw [coeff_coeff_mvToBivX, Finsupp.single_zero, add_zero] at h
        simpa using h
      have hf_abs : (f.map (algebraMap K KT) - C RatFunc.X).IsAbsolutelyIrreducible := by
        rw [isAbsolutelyIrreducible_iff_of_isAlgClosed L, map_sub, MvPolynomial.map_map, map_C,
          ← IsScalarTower.algebraMap_eq K KT L]
        have heq_slice : f.map (algebraMap K L) - C (algebraMap KT L RatFunc.X) =
            sliceMv G_L 0 (fun i ↦ algebraMap K L (u₀ i)) := by
          have hs : f.map (algebraMap K L) =
              sliceMv G (0 : Fin (m + 1) → L) (fun i ↦ algebraMap K L (u₀ i)) := by
            have hs0 := sliceMv_map (Algebra.ofId K L) G 0 u₀
            have hz : (⇑(Algebra.ofId K L) ∘ (0 : Fin (m + 1) → K)) = 0 := by ext i; simp
            rw [hz] at hs0
            exact hs0
          rw [hs]
          apply (mvToBivX L).injective
          rw [map_sub, mvToBivX_sliceMv, mvToBivX_sliceMv, mvToBivX_C, sliceXY_eq_eval₂,
            sliceXY_eq_eval₂]
          dsimp only [G_L]
          rw [eval₂_sub, eval₂_C, RingHom.comp_apply, RingHom.comp_apply, Algebra.algebraMap_self,
            RingHom.id_apply, eval₂_map]
          congr 1
        rw [heq_slice]
        exact hΦ_spec (fun i ↦ algebraMap K L (u₀ i)) hu₀
      -- Step 3: Pull back irreducibility from `f - C a` to `G - C a` using degree preservation.
      refine ⟨e, f, hf_deg, hf_lead, hf_abs, fun a hirr ↦ ?_⟩
      let Ga := G - C a
      have hG1 : 1 ≤ G.totalDegree := by dsimp only [G]; omega
      have hGa_deg : Ga.totalDegree = d := by
        have h := totalDegree_map_sub_C_eq hG1 a
        rw [Algebra.algebraMap_self, map_id] at h
        exact h.trans he_deg
      have hGa_nu : ¬ IsUnit Ga := fun hu ↦ by
        have h0 := totalDegree_eq_zero_of_isUnit hu; omega
      refine ⟨hGa_nu, fun P Q hPQ ↦ ?_⟩
      let sl : MvPolynomial (Fin (m + 1 + 1)) K →ₐ[K] MvPolynomial (Fin 2) K :=
        aeval (Fin.cases (X 0) (fun j ↦ C (u₀ j) * X 1))
      have hsl_eq (H : MvPolynomial (Fin (m + 1 + 1)) K) : sl H = sliceMv H 0 u₀ := by
        apply (mvToBivX K).injective
        rw [mvToBivX_sliceMv, sliceXY_eq_eval₂]
        change (mvToBivX K).toRingHom (aeval _ H) = _
        rw [aeval_def, hom_eval₂]
        congr 1
        · ext c; simp [algebraMap_eq]
        · ext i; cases i using Fin.cases <;> simp
      have hsl_deg (H : MvPolynomial (Fin (m + 1 + 1)) K) :
          (sl H).totalDegree ≤ H.totalDegree := by
        refine totalDegree_aeval_le_of_le_one (fun i ↦ ?_) H
        cases i using Fin.cases with
        | zero => exact (totalDegree_X 0).le
        | succ j =>
          exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add, totalDegree_X])
      have hfa_eq : f - C a = sl P * sl Q := by
        rw [← map_mul, ← hPQ]; dsimp only [Ga, f]
        rw [map_sub, aeval_C, algebraMap_eq, hsl_eq G]
      have hfa_deg : (f - C a).totalDegree = d := by
        have h := totalDegree_map_sub_C_eq (by omega : 1 ≤ f.totalDegree) a
        rw [Algebra.algebraMap_self, map_id] at h
        exact h.trans hf_deg
      have hslP_ne : sl P ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hfa_eq; rw [hfa_eq, totalDegree_zero] at hfa_deg; omega
      have hslQ_ne : sl Q ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hfa_eq; rw [hfa_eq, totalDegree_zero] at hfa_deg; omega
      have hP_ne : P ≠ 0 := fun h0 ↦ hslP_ne (by rw [h0, map_zero])
      have hQ_ne : Q ≠ 0 := fun h0 ↦ hslQ_ne (by rw [h0, map_zero])
      have hsum_sl : (sl P).totalDegree + (sl Q).totalDegree = d := by
        rw [← totalDegree_mul_of_isDomain hslP_ne hslQ_ne, ← hfa_eq, hfa_deg]
      have hsum_PQ : P.totalDegree + Q.totalDegree = d := by
        rw [← totalDegree_mul_of_isDomain hP_ne hQ_ne, ← hPQ, hGa_deg]
      have h1 := hsl_deg P
      have h2 := hsl_deg Q
      rcases hirr.isUnit_or_isUnit hfa_eq with hu | hu
      · exact Or.inl ((isUnit_iff_totalDegree_eq_zero_of_field hP_ne).mpr
          (by have := totalDegree_eq_zero_of_isUnit hu; omega))
      · exact Or.inr ((isUnit_iff_totalDegree_eq_zero_of_field hQ_ne).mpr
          (by have := totalDegree_eq_zero_of_isUnit hu; omega))

private lemma finite_and_ncard_not_irreducible_sub_C
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {F : MvPolynomial (Fin n) K} (hF : ¬ F.IsComposite) :
    {a : K | ¬ Irreducible (F - C a)}.Finite ∧
      {a : K | ¬ Irreducible (F - C a)}.ncard ≤ F.totalDegree ^ 2 + F.totalDegree - 1 := by
  have hd_pos : 1 ≤ F.totalDegree := totalDegree_pos_of_not_isComposite hF
  rcases eq_or_ne F.totalDegree 1 with hd1 | hd_ne1
  · have hemp : {a : K | ¬ Irreducible (F - C a)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun a ↦ by
        rw [Set.mem_ofPred_eq, not_not]
        have h := totalDegree_map_sub_C_eq hd_pos a
        rw [Algebra.algebraMap_self, map_id] at h
        exact irreducible_of_totalDegree_eq_one_of_field (h.trans hd1)
    rw [hemp, Set.ncard_empty]
    exact ⟨Set.finite_empty, Nat.zero_le _⟩
  · obtain ⟨e, f, hf_deg, hf_lead, hf_abs, hred⟩ := steins_reduction_fin2 hF (by omega)
    obtain ⟨hfin, hcard⟩ := steinBodin_monic_fin2 (by omega) hf_deg hf_lead hf_abs
    have hsub : {a : K | ¬ Irreducible (F - C a)} ⊆ {a : K | ¬ Irreducible (f - C a)} :=
      fun a ha hirr ↦ ha <| by
        have he_eq : e (F - C a) = e F - C a := by
          rw [map_sub, ← algebraMap_eq, e.commutes, algebraMap_eq]
        exact (MulEquiv.irreducible_iff e.toRingEquiv).mp (he_eq ▸ hred a hirr)
    exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hcard⟩

/-- **Stein--Bodin finiteness theorem**: over an algebraically closed field `K` of
characteristic `0`, for every non-composite multivariate polynomial `F ∈ K[X₀, …, X_{n-1}]`, the
set of parameters `a : K` for which `F - C a` is reducible is finite. -/
theorem finite_not_irreducible_sub_C
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {F : MvPolynomial (Fin n) K} (hF : ¬ F.IsComposite) :
    {a : K | ¬ Irreducible (F - C a)}.Finite :=
  (finite_and_ncard_not_irreducible_sub_C hF).1

/-- **Stein--Bodin bound (`d^2 + d - 1`)**: over an algebraically closed field `K` of
characteristic `0`, for every non-composite multivariate polynomial `F ∈ K[X₀, …, X_{n-1}]` of
total degree `d`, the number of parameters `a : K` such that `F - C a` is reducible is at most
`d ^ 2 + d - 1`. -/
theorem ncard_not_irreducible_sub_C_le_sq_add_sub_one
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {F : MvPolynomial (Fin n) K} (hF : ¬ F.IsComposite) :
    {a : K | ¬ Irreducible (F - C a)}.ncard ≤ F.totalDegree ^ 2 + F.totalDegree - 1 :=
  (finite_and_ncard_not_irreducible_sub_C hF).2

/-- **Stein--Bodin quadratic bound (`2 * d^2`)**: over an algebraically closed field `K` of
characteristic `0`, for every non-composite multivariate polynomial `F ∈ K[X₀, …, X_{n-1}]` of
total degree `d`, the number of parameters `a : K` such that `F - C a` is reducible is at most
`2 * d ^ 2`. -/
theorem ncard_not_irreducible_sub_C_le
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {F : MvPolynomial (Fin n) K} (hF : ¬ F.IsComposite) :
    {a : K | ¬ Irreducible (F - C a)}.ncard ≤ 2 * F.totalDegree ^ 2 := by
  have h := ncard_not_irreducible_sub_C_le_sq_add_sub_one hF
  have hd : 1 ≤ F.totalDegree := totalDegree_pos_of_not_isComposite hF
  have hle : F.totalDegree ^ 2 + F.totalDegree - 1 ≤ 2 * F.totalDegree ^ 2 := by
    have hsq : F.totalDegree ≤ F.totalDegree ^ 2 := by nlinarith
    omega
  exact h.trans hle

end SteinBodin

/-! ### 2. Non-vacuity and sharpness witnesses -/

section SharpnessWitnesses

private lemma eq_linear_of_totalDegree_le_one {K : Type*} [Field K]
    {P : MvPolynomial (Fin 2) K} (hP : P.totalDegree ≤ 1) :
    P = C (P.coeff 0) + C (P.coeff (Finsupp.single 0 1)) * X 0 +
      C (P.coeff (Finsupp.single 1 1)) * X 1 := by
  classical
  ext s
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
    coeff_C, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
  by_cases hs : s ∈ P.support
  · have hle : s 0 + s 1 ≤ 1 := by
      have h1 := (le_totalDegree hs).trans hP
      have hsum : s.sum (fun _ k ↦ k) = s 0 + s 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      omega
    have hs_le : s 0 ≤ 1 ∧ s 1 ≤ 1 := ⟨by omega, by omega⟩
    have h01 : s = 0 ∨ s = Finsupp.single 0 1 ∨ s = Finsupp.single 1 1 := by
      rcases Nat.eq_zero_or_pos (s 0) with h0 | h0
      · rcases Nat.eq_zero_or_pos (s 1) with h1 | h1
        · left; ext i; fin_cases i <;> simp [h0, h1]
        · right; right; have hs1 : s 1 = 1 := by omega
          ext i; fin_cases i <;> simp [h0, hs1]
      · right; left
        have hs0 : s 0 = 1 := by omega
        have hs1 : s 1 = 0 := by omega
        ext i; fin_cases i <;> simp [hs0, hs1]
    rcases h01 with rfl | rfl | rfl <;>
      simp [Finsupp.ext_iff, Fin.forall_fin_two]
  · rw [notMem_support_iff.mp hs]
    have hc0 : P.coeff 0 = 0 ∨ (0 : Fin 2 →₀ ℕ) ≠ s := by
      by_cases h : (0 : Fin 2 →₀ ℕ) = s
      · left; rw [h, notMem_support_iff.mp hs]
      · exact Or.inr h
    have hc1 : P.coeff (Finsupp.single 0 1) = 0 ∨ Finsupp.single (0 : Fin 2) 1 ≠ s := by
      by_cases h : Finsupp.single (0 : Fin 2) 1 = s
      · left; rw [h, notMem_support_iff.mp hs]
      · exact Or.inr h
    have hc2 : P.coeff (Finsupp.single 1 1) = 0 ∨ Finsupp.single (1 : Fin 2) 1 ≠ s := by
      by_cases h : Finsupp.single (1 : Fin 2) 1 = s
      · left; rw [h, notMem_support_iff.mp hs]
      · exact Or.inr h
    rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;>
      simp [h0, h1, h2, eq_comm]

private lemma coeff_quad_linear {K : Type*} [Field K] (a₂₀ a₀₂ a₁₁ a₁₀ a₀₁ a₀₀ : K) :
    let Q : MvPolynomial (Fin 2) K := C a₂₀ * X 0 ^ 2 + C a₀₂ * X 1 ^ 2 + C a₁₁ * (X 0 * X 1) +
      C a₁₀ * X 0 + C a₀₁ * X 1 + C a₀₀
    Q.coeff (Finsupp.single 0 2) = a₂₀ ∧
    Q.coeff (Finsupp.single 1 2) = a₀₂ ∧
    Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = a₁₁ ∧
    Q.coeff (Finsupp.single 0 1) = a₁₀ ∧
    Q.coeff (Finsupp.single 1 1) = a₀₁ ∧
    Q.coeff 0 = a₀₀ := by
  intro Q
  have hX01 : (X 0 * X 1 : MvPolynomial (Fin 2) K) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [X, monomial_mul_monomial]
  dsimp only [Q]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hX01, X_pow_eq_monomial, coeff_C_mul, coeff_C, coeff_X, Finsupp.ext_iff,
      Fin.forall_fin_two]

/-- Over any field `K`, the hyperbolic polynomial `X₀ * X₁ ∈ K[X₀, X₁]` is non-composite. -/
theorem not_isComposite_X_zero_mul_X_one {K : Type*} [Field K] :
    ¬ ((X 0 * X 1 : MvPolynomial (Fin 2) K)).IsComposite := by
  intro hcomp
  obtain ⟨φ, ψ, hφ_deg, hEq⟩ := isComposite_iff.mp hcomp
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hφ_deg; omega
  have hψ_pos : 1 ≤ ψ.totalDegree := by
    by_contra h0
    have hC := totalDegree_eq_zero_iff_eq_C.mp (by omega : ψ.totalDegree = 0)
    have hEq' : (X 0 * X 1 : MvPolynomial (Fin 2) K) = C (φ.eval (ψ.coeff 0)) := by
      rw [hEq]; conv_lhs => rw [hC]
      rw [Polynomial.aeval_def, ← algebraMap_eq, Polynomial.eval₂_at_apply, algebraMap_eq]
    have htd := congrArg totalDegree hEq'
    rw [totalDegree_mul_of_isDomain (X_ne_zero 0) (X_ne_zero 1), totalDegree_X, totalDegree_X,
      totalDegree_C] at htd
    omega
  have hdeg_prod := totalDegree_aeval_eq hψ_pos hφ_ne
  rw [← hEq, totalDegree_mul_of_isDomain (X_ne_zero 0) (X_ne_zero 1), totalDegree_X,
    totalDegree_X] at hdeg_prod
  have hφ_2 : φ.natDegree = 2 := by nlinarith
  have hψ_1 : ψ.totalDegree = 1 := by nlinarith
  have hφ_eq : φ = Polynomial.C (φ.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (φ.coeff 1) * Polynomial.X + Polynomial.C (φ.coeff 0) := by
    ext k; rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp
    · rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), mul_zero, mul_zero,
        add_zero, zero_add, Polynomial.coeff_C_succ]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  let c₀ := ψ.coeff 0
  let c₁ := ψ.coeff (Finsupp.single 0 1)
  let c₂ := ψ.coeff (Finsupp.single 1 1)
  have hexp : (X 0 * X 1 : MvPolynomial (Fin 2) K) =
      C (φ.coeff 2 * c₁ ^ 2) * X 0 ^ 2 + C (φ.coeff 2 * c₂ ^ 2) * X 1 ^ 2 +
        C (2 * φ.coeff 2 * c₁ * c₂) * (X 0 * X 1) +
        C ((2 * φ.coeff 2 * c₀ + φ.coeff 1) * c₁) * X 0 +
        C ((2 * φ.coeff 2 * c₀ + φ.coeff 1) * c₂) * X 1 +
        C (φ.coeff 2 * c₀ ^ 2 + φ.coeff 1 * c₀ + φ.coeff 0) := by
    conv_lhs =>
      rw [hEq, hφ_eq, map_add, map_add, map_mul, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
        eq_linear_of_totalDegree_le_one hψ_1.le]
    simp only [algebraMap_eq, C_add, C_mul, map_pow, map_ofNat]; ring
  obtain ⟨hc20_r, hc02_r, _⟩ := coeff_quad_linear (φ.coeff 2 * c₁ ^ 2) (φ.coeff 2 * c₂ ^ 2)
    (2 * φ.coeff 2 * c₁ * c₂) ((2 * φ.coeff 2 * c₀ + φ.coeff 1) * c₁)
    ((2 * φ.coeff 2 * c₀ + φ.coeff 1) * c₂) (φ.coeff 2 * c₀ ^ 2 + φ.coeff 1 * c₀ + φ.coeff 0)
  have hc20_l : (X 0 * X 1 : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 2) = 0 := by
    rw [show (X 0 * X 1 : MvPolynomial (Fin 2) K) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by simp [X, monomial_mul_monomial],
      coeff_monomial, ite_eq_right_iff.mpr fun h ↦ by
        simpa using congrArg (fun t : Fin 2 →₀ ℕ ↦ t 1) h]
  have hc02_l : (X 0 * X 1 : MvPolynomial (Fin 2) K).coeff (Finsupp.single 1 2) = 0 := by
    rw [show (X 0 * X 1 : MvPolynomial (Fin 2) K) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by simp [X, monomial_mul_monomial],
      coeff_monomial, ite_eq_right_iff.mpr fun h ↦ by
        simpa using congrArg (fun t : Fin 2 →₀ ℕ ↦ t 0) h]
  have hc1_0 : c₁ = 0 := by
    have h0 := hc20_l.symm.trans
      ((congrArg (fun p ↦ p.coeff (Finsupp.single 0 2)) hexp).trans hc20_r)
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0.symm).resolve_left
      (hφ_2 ▸ Polynomial.leadingCoeff_ne_zero.mpr hφ_ne))
  have hc2_0 : c₂ = 0 := by
    have h0 := hc02_l.symm.trans
      ((congrArg (fun p ↦ p.coeff (Finsupp.single 1 2)) hexp).trans hc02_r)
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0.symm).resolve_left
      (hφ_2 ▸ Polynomial.leadingCoeff_ne_zero.mpr hφ_ne))
  have hψ_C : ψ = C c₀ := by
    rw [eq_linear_of_totalDegree_le_one hψ_1.le,
      show ψ.coeff (Finsupp.single 0 1) = 0 from hc1_0,
      show ψ.coeff (Finsupp.single 1 1) = 0 from hc2_0]
    simp [c₀]
  have htd : ψ.totalDegree = 0 := by rw [hψ_C, totalDegree_C]
  omega

/-- Over any field `K`, `X₀ * X₁ - C a` is reducible if and only if `a = 0`. -/
theorem not_irreducible_X_zero_mul_X_one_sub_C_eq {K : Type*} [Field K] :
    {a : K | ¬ Irreducible ((X 0 * X 1 : MvPolynomial (Fin 2) K) - C a)} = {0} := by
  ext a
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hred; by_contra ha0; apply hred
    have htd : ((X 0 * X 1 : MvPolynomial (Fin 2) K) - C a).totalDegree = 2 := by
      have hxy : (X 0 * X 1 : MvPolynomial (Fin 2) K).totalDegree = 2 := by
        rw [totalDegree_mul_of_isDomain (X_ne_zero 0) (X_ne_zero 1), totalDegree_X, totalDegree_X]
      rw [sub_eq_add_neg, ← map_neg C a]
      exact (totalDegree_add_eq_left_of_totalDegree_lt
        (by rw [totalDegree_C, hxy]; omega)).trans hxy
    have hne : (X 0 * X 1 : MvPolynomial (Fin 2) K) - C a ≠ 0 := fun h0 ↦ by
      rw [h0, totalDegree_zero] at htd; omega
    refine ⟨fun hu ↦ by have := totalDegree_eq_zero_of_isUnit hu; omega, fun P Q hPQ ↦ ?_⟩
    by_contra hboth; push Not at hboth; obtain ⟨hP_nu, hQ_nu⟩ := hboth
    have hP_ne : P ≠ 0 := fun h0 ↦ hne (by rw [hPQ, h0, zero_mul])
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hne (by rw [hPQ, h0, mul_zero])
    have hP_pos := Nat.pos_of_ne_zero ((isUnit_iff_totalDegree_eq_zero_of_field hP_ne).not.mp hP_nu)
    have hQ_pos := Nat.pos_of_ne_zero ((isUnit_iff_totalDegree_eq_zero_of_field hQ_ne).not.mp hQ_nu)
    have hsum : P.totalDegree + Q.totalDegree = 2 := by
      rw [← totalDegree_mul_of_isDomain hP_ne hQ_ne, ← hPQ, htd]
    have hP1 : P.totalDegree = 1 := by omega
    have hQ1 : Q.totalDegree = 1 := by omega
    let p₀ := P.coeff 0
    let p₁ := P.coeff (Finsupp.single 0 1)
    let p₂ := P.coeff (Finsupp.single 1 1)
    let q₀ := Q.coeff 0
    let q₁ := Q.coeff (Finsupp.single 0 1)
    let q₂ := Q.coeff (Finsupp.single 1 1)
    have hP_eq : P = C p₀ + C p₁ * X 0 + C p₂ * X 1 := eq_linear_of_totalDegree_le_one hP1.le
    have hQ_eq : Q = C q₀ + C q₁ * X 0 + C q₂ * X 1 := eq_linear_of_totalDegree_le_one hQ1.le
    have hexp : (X 0 * X 1 : MvPolynomial (Fin 2) K) - C a =
        C (p₁ * q₁) * X 0 ^ 2 + C (p₂ * q₂) * X 1 ^ 2 +
          C (p₁ * q₂ + p₂ * q₁) * (X 0 * X 1) +
          C (p₀ * q₁ + p₁ * q₀) * X 0 + C (p₀ * q₂ + p₂ * q₀) * X 1 + C (p₀ * q₀) := by
      rw [hPQ, hP_eq, hQ_eq]; simp only [C_add, C_mul]; ring
    have hLHS : (X 0 * X 1 : MvPolynomial (Fin 2) K) - C a =
        C (0 : K) * X 0 ^ 2 + C (0 : K) * X 1 ^ 2 + C (1 : K) * (X 0 * X 1) +
          C (0 : K) * X 0 + C (0 : K) * X 1 + C (-a) := by
      simp [sub_eq_add_neg]
    have hEq := hLHS.symm.trans hexp
    obtain ⟨hl20, hl02, hl11, hl10, _, hl00⟩ :=
      coeff_quad_linear (0 : K) 0 1 0 0 (-a)
    obtain ⟨hr20, hr02, hr11, hr10, _, hr00⟩ :=
      coeff_quad_linear (p₁ * q₁) (p₂ * q₂) (p₁ * q₂ + p₂ * q₁)
        (p₀ * q₁ + p₁ * q₀) (p₀ * q₂ + p₂ * q₀) (p₀ * q₀)
    have hcoeff {s : Fin 2 →₀ ℕ} {l r : K}
        (hl : _ = l) (hr : _ = r) : r = l :=
      (hl.symm.trans ((congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff s) hEq).trans hr)).symm
    have he20 : p₁ * q₁ = 0 := hcoeff hl20 hr20
    have he02 : p₂ * q₂ = 0 := hcoeff hl02 hr02
    have he11 : p₁ * q₂ + p₂ * q₁ = 1 := hcoeff hl11 hr11
    have he10 : p₀ * q₁ + p₁ * q₀ = 0 := hcoeff hl10 hr10
    have he00 : p₀ * q₀ = -a := hcoeff hl00 hr00
    have hp0_ne : p₀ ≠ 0 := fun h ↦ ha0 (by
      rw [h, zero_mul] at he00; exact neg_eq_zero.mp he00.symm)
    have hq0_ne : q₀ ≠ 0 := fun h ↦ ha0 (by
      rw [h, mul_zero] at he00; exact neg_eq_zero.mp he00.symm)
    rcases mul_eq_zero.mp he20 with hp1 | hq1 <;> rcases mul_eq_zero.mp he02 with hp2 | hq2
    · rw [hp1, hp2, zero_mul, zero_mul, add_zero] at he11; exact zero_ne_one he11
    · rw [hp1, zero_mul, zero_add] at he11
      rw [hp1, zero_mul, add_zero] at he10
      have hq1_0 : q₁ = 0 := (mul_eq_zero.mp he10).resolve_left hp0_ne
      rw [hq1_0, mul_zero] at he11; exact zero_ne_one he11
    · rw [hq1, mul_zero, add_zero] at he11
      rw [hq1, mul_zero, zero_add] at he10
      have hp1_0 : p₁ = 0 := (mul_eq_zero.mp he10).resolve_right hq0_ne
      rw [hp1_0, zero_mul] at he11; exact zero_ne_one he11
    · rw [hq1, hq2, mul_zero, mul_zero, add_zero] at he11; exact zero_ne_one he11
  · rintro rfl
    rw [map_zero, sub_zero]
    intro hirr
    have hX0_nu : ¬ IsUnit (X 0 : MvPolynomial (Fin 2) K) := fun hu ↦ by
      have h0 := totalDegree_eq_zero_of_isUnit hu; rw [totalDegree_X] at h0; omega
    have hX1_nu : ¬ IsUnit (X 1 : MvPolynomial (Fin 2) K) := fun hu ↦ by
      have h0 := totalDegree_eq_zero_of_isUnit hu; rw [totalDegree_X] at h0; omega
    rcases hirr.isUnit_or_isUnit rfl with h | h <;> [exact hX0_nu h; exact hX1_nu h]

/-- Over `ℂ`, the hyperbolic polynomial `X₀ * X₁ ∈ ℂ[X₀, X₁]` is non-composite. -/
theorem not_isComposite_X_zero_mul_X_one_complex :
    ¬ ((X 0 * X 1 : MvPolynomial (Fin 2) ℂ)).IsComposite :=
  not_isComposite_X_zero_mul_X_one

/-- Over `ℂ`, `X₀ * X₁ - C a` is reducible if and only if `a = 0`. -/
theorem not_irreducible_X_zero_mul_X_one_sub_C_complex_eq :
    {a : ℂ | ¬ Irreducible ((X 0 * X 1 : MvPolynomial (Fin 2) ℂ) - C a)} = {0} :=
  not_irreducible_X_zero_mul_X_one_sub_C_eq

/-- Over any nontrivial commutative semiring `R`, `X_i ^ 2 ∈ R[σ]` is composite. -/
theorem isComposite_X_zero_sq {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {i : σ} : ((X i : MvPolynomial σ R) ^ 2).IsComposite :=
  isComposite_iff.mpr ⟨Polynomial.X ^ 2, X i, by rw [Polynomial.natDegree_X_pow], by simp⟩

/-- Over any algebraically closed field `K`, every fiber `X₀ ^ 2 - C a` is reducible. -/
theorem not_irreducible_X_zero_sq_sub_C_eq_univ {K : Type*} [Field K] [IsAlgClosed K] :
    {a : K | ¬ Irreducible ((X 0 ^ 2 : MvPolynomial (Fin 2) K) - C a)} = Set.univ := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro hirr
  obtain ⟨b, hb⟩ := IsAlgClosed.isSquare a
  have hfac : (X 0 ^ 2 : MvPolynomial (Fin 2) K) - C a = (X 0 - C b) * (X 0 + C b) := by
    rw [hb, map_mul]; ring
  rcases hirr.isUnit_or_isUnit hfac with hu | hu
  · exact not_isUnit_X_sub_C (0 : Fin 2) b hu
  · exact not_isUnit_X_sub_C (0 : Fin 2) (-b) (by simpa [map_neg, sub_neg_eq_add] using hu)

/-- Over `ℂ`, the polynomial `X₀ ^ 2 ∈ ℂ[X₀, X₁]` is composite. -/
theorem isComposite_X_zero_sq_complex :
    ((X 0 ^ 2 : MvPolynomial (Fin 2) ℂ)).IsComposite :=
  isComposite_X_zero_sq

/-- Over `ℂ`, every fiber `X₀ ^ 2 - C a` is reducible. -/
theorem not_irreducible_X_zero_sq_sub_C_complex_eq_univ :
    {a : ℂ | ¬ Irreducible ((X 0 ^ 2 : MvPolynomial (Fin 2) ℂ) - C a)} = Set.univ :=
  not_irreducible_X_zero_sq_sub_C_eq_univ

end SharpnessWitnesses

end MvPolynomial
