module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import PaperLib.NumberTheory.ExponentialSum.MonicEuler

import Mathlib.LinearAlgebra.Lagrange

/-!
# Signed Shift Polynomial Characters, Degree-Sum Collapse, and Frobenius Trace Lift

This module constructs the multiplicative signed shift polynomial character
`Λ_S(g) = ∏_{a ∈ S} η((-1)^{deg g} g(a))` on monic polynomials over a finite field `F` of odd
characteristic, proves exact vanishing `A_m = 0` of its degree-`m` character sums for all
`m ≥ S.card` via Euclidean division by `∏_{a ∈ S} (X - C a)` and Lagrange interpolation, and
establishes the irreducible Frobenius trace-lift identity over arbitrary finite extensions `E / F`.

## Main definitions

* `PaperLib.FiniteField.shiftQuadPolyChar`: signed shift polynomial character on `F[X]`.
* `PaperLib.FiniteField.shiftQuadDegSum`: degree-`m` character sum of `shiftQuadPolyChar`.

## Main results

* `PaperLib.FiniteField.sum_quadraticChar_sub_eq_zero`: singleton shift character-sum vanishing.
* `PaperLib.FiniteField.shiftQuadPolyChar_one`, `PaperLib.FiniteField.shiftQuadPolyChar_mul`,
  `PaperLib.FiniteField.shiftQuadPolyChar_pow`, `PaperLib.FiniteField.shiftQuadPolyChar_X_sub_C`:
  multiplicativity and linear-factor evaluation of the signed shift polynomial character.
* `PaperLib.FiniteField.shiftQuadDegSum_zero`, `PaperLib.FiniteField.shiftQuadDegSum_one`,
  `PaperLib.FiniteField.shiftQuadDegSum_eq_zero_of_card_le`: degree-sum evaluation at `0` and `1`
  and vanishing for `m ≥ S.card`.
* `PaperLib.FiniteField.quadraticChar_prod_sub_minpoly`,
  `PaperLib.FiniteField.sum_quadraticChar_extension_eq_irred`: Frobenius conjugate norm-lift and
  extension sum decomposition over monic irreducibles.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, Cambridge University Press, 1996.
  DOI: 10.1017/cbo9780511525926.
* S. A. Stepanov, *On the number of points of a hyperelliptic curve over a finite prime field*,
  Mathematics of the USSR-Izvestiya 3 (1969), no. 5, 1103–1114.
  DOI: 10.1070/im1969v003n05abeh000834.
-/

public section

noncomputable section

open Polynomial

namespace PaperLib.FiniteField

open _root_.FiniteField

/-- Over a finite field `F` with `ringChar F ≠ 2`, `∑ x : F, quadraticChar F (x - a) = 0`. -/
theorem sum_quadraticChar_sub_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (a : F) :
    ∑ x : F, quadraticChar F (x - a) = 0 := by
  have hcomp := Equiv.sum_comp (Equiv.subRight a) (fun y : F ↦ quadraticChar F y)
  simpa using hcomp.trans (quadraticChar_sum_zero hchar)

/-- Signed shift quadratic polynomial character `∏ a ∈ S, η_F((-1)^{deg g} g(a))` in `ℂ`. -/
def shiftQuadPolyChar {F : Type*} [Field F] [Fintype F] (S : Finset F) (g : F[X]) : ℂ :=
  let _ := Classical.decEq F
  ∏ a ∈ S, ((quadraticChar F ((-1 : F) ^ g.natDegree * g.eval a) : ℤ) : ℂ)

/-- Explicit product formula for `shiftQuadPolyChar S g`. -/
theorem shiftQuadPolyChar_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset F) (g : F[X]) :
    shiftQuadPolyChar S g =
      ∏ a ∈ S, ((quadraticChar F ((-1 : F) ^ g.natDegree * g.eval a) : ℤ) : ℂ) := by
  dsimp [shiftQuadPolyChar]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  congr 1
  rw [quadraticChar_apply, quadraticChar_apply]
  simp only [quadraticCharFun]
  split_ifs <;> rfl

/-- Multiplicative identity law `shiftQuadPolyChar S 1 = 1`. -/
@[simp]
theorem shiftQuadPolyChar_one {F : Type*} [Field F] [Fintype F] (S : Finset F) :
    shiftQuadPolyChar S (1 : F[X]) = 1 := by
  classical
  rw [shiftQuadPolyChar_def]
  simp

/-- Multiplicativity `shiftQuadPolyChar S (g * h) = shiftQuadPolyChar S g * shiftQuadPolyChar S h`
on monic polynomials. -/
theorem shiftQuadPolyChar_mul {F : Type*} [Field F] [Fintype F] (S : Finset F)
    {g h : F[X]} (hg : g.Monic) (hh : h.Monic) :
    shiftQuadPolyChar S (g * h) = shiftQuadPolyChar S g * shiftQuadPolyChar S h := by
  classical
  rw [shiftQuadPolyChar_def, shiftQuadPolyChar_def, shiftQuadPolyChar_def,
    ← Finset.prod_mul_distrib, hg.natDegree_mul hh]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hmul : (-1 : F) ^ (g.natDegree + h.natDegree) * (g * h).eval a =
      ((-1 : F) ^ g.natDegree * g.eval a) * ((-1 : F) ^ h.natDegree * h.eval a) := by
    rw [pow_add, Polynomial.eval_mul]; ring
  rw [hmul, map_mul (quadraticChar F), Int.cast_mul]

/-- Power law `shiftQuadPolyChar S (g ^ n) = shiftQuadPolyChar S g ^ n` for monic `g`. -/
theorem shiftQuadPolyChar_pow {F : Type*} [Field F] [Fintype F] (S : Finset F)
    {g : F[X]} (hg : g.Monic) (n : ℕ) :
    shiftQuadPolyChar S (g ^ n) = shiftQuadPolyChar S g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, shiftQuadPolyChar_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, shiftQuadPolyChar_mul S (hg.pow n) hg, ih]

/-- Linear-factor evaluation
`shiftQuadPolyChar S (X - C x) = quadraticChar F (∏ a ∈ S, (x - a))`. -/
theorem shiftQuadPolyChar_X_sub_C {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset F) (x : F) :
    shiftQuadPolyChar S (X - C x) =
      ((quadraticChar F (∏ a ∈ S, (x - a)) : ℤ) : ℂ) := by
  rw [shiftQuadPolyChar_def, map_prod (quadraticChar F), Int.cast_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  congr 2
  rw [Polynomial.natDegree_X_sub_C, pow_one, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

/-- Degree-`m` character sum `∑ g ∈ ExponentialSum.monicPolys F m, shiftQuadPolyChar S g`. -/
def shiftQuadDegSum {F : Type*} [Field F] [Fintype F] (S : Finset F) (m : ℕ) : ℂ :=
  ∑ g ∈ ExponentialSum.monicPolys F m, shiftQuadPolyChar S g

/-- Defining sum
`shiftQuadDegSum S m = ∑ g ∈ ExponentialSum.monicPolys F m, shiftQuadPolyChar S g`. -/
theorem shiftQuadDegSum_def {F : Type*} [Field F] [Fintype F] (S : Finset F) (m : ℕ) :
    shiftQuadDegSum S m = ∑ g ∈ ExponentialSum.monicPolys F m, shiftQuadPolyChar S g := (rfl)

/-- Degree-zero sum `shiftQuadDegSum S 0 = 1`. -/
@[simp]
theorem shiftQuadDegSum_zero {F : Type*} [Field F] [Fintype F] (S : Finset F) :
    shiftQuadDegSum S 0 = 1 := by
  rw [shiftQuadDegSum_def, ExponentialSum.monicPolys_zero, Finset.sum_singleton,
    shiftQuadPolyChar_one]

/-- Degree-one sum `shiftQuadDegSum S 1 = ∑ x : F, quadraticChar F (∏ a ∈ S, (x - a))`. -/
theorem shiftQuadDegSum_one {F : Type*} [Field F] [Fintype F] [DecidableEq F] (S : Finset F) :
    shiftQuadDegSum S 1 =
      ∑ x : F, ((quadraticChar F (∏ a ∈ S, (x - a)) : ℤ) : ℂ) := by
  rw [shiftQuadDegSum_def]
  refine (Finset.sum_bij (fun x _ ↦ X - C x)
    (fun x _ ↦ ExponentialSum.mem_monicPolys.mpr ⟨monic_X_sub_C x, natDegree_X_sub_C x⟩)
    (fun x₁ _ x₂ _ heq ↦ by
      have hc := congrArg (fun p : F[X] ↦ -p.coeff 0) heq
      simpa using hc)
    (fun g hg ↦ ?_)
    (fun x _ ↦ (shiftQuadPolyChar_X_sub_C S x).symm)).symm
  obtain ⟨hmon, hdeg⟩ := ExponentialSum.mem_monicPolys.mp hg
  refine ⟨-g.coeff 0, Finset.mem_univ _, ?_⟩
  rw [C_neg, sub_neg_eq_add]
  exact (hmon.eq_X_add_C hdeg).symm

private lemma sum_degreeLT_prod_quadraticChar_eq_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) {S : Finset F} (hS : S.Nonempty)
    [Fintype (Polynomial.degreeLT F S.card)] (m : ℕ) :
    ∑ R : Polynomial.degreeLT F S.card,
      (∏ a ∈ S, ((quadraticChar F ((-1 : F) ^ m * R.1.eval a) : ℤ) : ℂ)) = 0 := by
  let ev : Polynomial.degreeLT F S.card → (S → F) := fun R a ↦ R.1.eval a.1
  have hev_inj : Function.Injective ev := by
    intro R₁ R₂ heq
    apply Subtype.ext
    rw [← sub_eq_zero]
    have hdeg_lt : (R₁.1 - R₂.1).degree < ↑S.card :=
      Polynomial.mem_degreeLT.mp ((Polynomial.degreeLT F S.card).sub_mem R₁.2 R₂.2)
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero S Function.injective_id.injOn
      hdeg_lt fun a ha ↦ ?_
    have h1 := congrFun heq ⟨a, ha⟩
    simp only [ev] at h1
    simp [h1]
  have hev_card : Fintype.card (Polynomial.degreeLT F S.card) = Fintype.card (S → F) := by
    rw [Fintype.card_congr (Polynomial.degreeLTEquiv F S.card).toEquiv, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  let eLag : Polynomial.degreeLT F S.card ≃ (S → F) :=
    Equiv.ofBijective ev ((Fintype.bijective_iff_injective_and_card ev).mpr ⟨hev_inj, hev_card⟩)
  have hrew :
      ∑ R : Polynomial.degreeLT F S.card,
          (∏ a ∈ S, ((quadraticChar F ((-1 : F) ^ m * R.1.eval a) : ℤ) : ℂ)) =
        ∑ v : S → F, ∏ a : S, ((quadraticChar F ((-1 : F) ^ m * v a) : ℤ) : ℂ) := by
    refine Equiv.sum_comp eLag
      (fun v : S → F ↦ ∏ a : S, ((quadraticChar F ((-1 : F) ^ m * v a) : ℤ) : ℂ)) ▸ ?_
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    exact (Finset.prod_coe_sort S
      (fun a ↦ ((quadraticChar F ((-1 : F) ^ m * R.1.eval a) : ℤ) : ℂ))).symm
  rw [hrew, ← Fintype.prod_sum (fun _ y ↦ ((quadraticChar F ((-1 : F) ^ m * y) : ℤ) : ℂ))]
  obtain ⟨a₀, ha₀⟩ := hS
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨a₀, ha₀⟩ : S)) ?_
  have hunit : (-1 : F) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
  have hcomp := Equiv.sum_comp (Equiv.mulLeft₀ ((-1 : F) ^ m) hunit)
    (fun y : F ↦ ((quadraticChar F y : ℤ) : ℂ))
  simp only [Equiv.mulLeft₀_apply] at hcomp
  rw [hcomp, ← Int.cast_sum, quadraticChar_sum_zero hchar, Int.cast_zero]

/-- Exact vanishing `shiftQuadDegSum S m = 0` for all `m ≥ S.card` when `S` is nonempty and
`ringChar F ≠ 2`. -/
theorem shiftQuadDegSum_eq_zero_of_card_le {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {S : Finset F} (hS : S.Nonempty) {m : ℕ} (hm : S.card ≤ m) :
    shiftQuadDegSum S m = 0 := by
  classical
  set d := S.card
  let fS : F[X] := ∏ a ∈ S, (X - C a)
  have hfS_mon : fS.Monic := monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  have hfS_deg : fS.natDegree = d := by
    rw [natDegree_prod_of_monic _ _ (fun a _ ↦ monic_X_sub_C a)]
    simp [d]
  have hfS_eval : ∀ a ∈ S, fS.eval a = 0 := fun a ha ↦ by
    rw [eval_prod]
    exact Finset.prod_eq_zero ha (by simp)
  let _ : Fintype (Polynomial.degreeLT F d) :=
    Fintype.ofEquiv (Fin d → F) (Polynomial.degreeLTEquiv F d).symm.toEquiv
  let Qset : Finset F[X] := ExponentialSum.monicPolys F (m - d)
  let Rset : Finset (Polynomial.degreeLT F d) := Finset.univ
  have hbij :
      shiftQuadDegSum S m =
        ∑ qr ∈ Qset ×ˢ Rset, shiftQuadPolyChar S (fS * qr.1 + qr.2.1) := by
    rw [shiftQuadDegSum_def]
    refine (Finset.sum_bij (fun qr _ ↦ fS * qr.1 + qr.2.1)
      (fun qr hqr ↦ ?_) (fun qr₁ _ qr₂ _ heq ↦ ?_) (fun g hg ↦ ?_) (fun _ _ ↦ rfl)).symm
    · obtain ⟨hQmon, hQdeg⟩ := ExponentialSum.mem_monicPolys.mp (Finset.mem_product.mp hqr).1
      have hprod_mon : (fS * qr.1).Monic := hfS_mon.mul hQmon
      have hprod_deg : (fS * qr.1).natDegree = m := by
        rw [hfS_mon.natDegree_mul hQmon, hfS_deg, hQdeg]; omega
      have hR_lt : qr.2.1.degree < (fS * qr.1).degree := by
        rw [Polynomial.degree_eq_natDegree hprod_mon.ne_zero, hprod_deg]
        exact (Polynomial.mem_degreeLT.mp qr.2.2).trans_le (Nat.cast_le.mpr hm)
      exact ExponentialSum.mem_monicPolys.mpr
        ⟨hprod_mon.add_of_left hR_lt,
          (Polynomial.natDegree_add_eq_left_of_degree_lt hR_lt).trans hprod_deg⟩
    · have hdiff : fS * (qr₁.1 - qr₂.1) = qr₂.2.1 - qr₁.2.1 := by linear_combination heq
      have hQeq : qr₁.1 = qr₂.1 := by
        by_contra hne
        have hsub0 : qr₁.1 - qr₂.1 ≠ 0 := sub_ne_zero.mpr hne
        have hdeg_lhs : d ≤ (fS * (qr₁.1 - qr₂.1)).natDegree := by
          rw [hfS_mon.natDegree_mul' hsub0, hfS_deg]; omega
        have hRsub_mem : qr₂.2.1 - qr₁.2.1 ∈ Polynomial.degreeLT F d :=
          (Polynomial.degreeLT F d).sub_mem qr₂.2.2 qr₁.2.2
        have hR0 : qr₂.2.1 - qr₁.2.1 ≠ 0 := by
          rw [← hdiff]; exact mul_ne_zero hfS_mon.ne_zero hsub0
        have hdeg_rhs : (qr₂.2.1 - qr₁.2.1).natDegree < d :=
          (Polynomial.natDegree_lt_iff_degree_lt hR0).mpr (Polynomial.mem_degreeLT.mp hRsub_mem)
        rw [hdiff] at hdeg_lhs
        omega
      have hReq : qr₁.2 = qr₂.2 := Subtype.ext (by
        have h0 : qr₂.2.1 - qr₁.2.1 = 0 := by rw [← hdiff, hQeq, sub_self, mul_zero]
        exact (sub_eq_zero.mp h0).symm)
      exact Prod.ext hQeq hReq
    · obtain ⟨hg_mon, hg_deg⟩ := ExponentialSum.mem_monicPolys.mp hg
      let Q : F[X] := g /ₘ fS
      let R : F[X] := g %ₘ fS
      have hR_deg : R ∈ Polynomial.degreeLT F d := by
        rw [Polynomial.mem_degreeLT, ← hfS_deg, ← Polynomial.degree_eq_natDegree hfS_mon.ne_zero]
        exact Polynomial.degree_modByMonic_lt g hfS_mon
      have hdiv : R + fS * Q = g := Polynomial.modByMonic_add_div g fS
      have hQ0 : Q ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at hdiv
        have hlt := Polynomial.mem_degreeLT.mp hR_deg
        have hle : (d : WithBot ℕ) ≤ (m : WithBot ℕ) := Nat.cast_le.mpr hm
        have hdeg_le : (m : WithBot ℕ) ≤ R.degree := by
          rw [hdiv, ← hg_deg, Polynomial.degree_eq_natDegree hg_mon.ne_zero]
        exact (hlt.trans_le hle).not_ge hdeg_le
      have hR_lt_fSQ : R.degree < (fS * Q).degree := by
        rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hfS_mon.ne_zero, hfS_deg,
          Polynomial.degree_eq_natDegree hQ0]
        exact (Polynomial.mem_degreeLT.mp hR_deg).trans_le
          ((Nat.cast_le.mpr (Nat.le_add_right d Q.natDegree)).trans_eq
            (Nat.cast_add d Q.natDegree))
      have hfSQ_mon : (fS * Q).Monic := by
        have hlead := Polynomial.leadingCoeff_add_of_degree_lt hR_lt_fSQ
        rw [hdiv, hg_mon.leadingCoeff] at hlead
        exact hlead.symm
      have hQ_mon : Q.Monic := by
        have hlead : (fS * Q).leadingCoeff = Q.leadingCoeff := by
          rw [Polynomial.leadingCoeff_mul, hfS_mon.leadingCoeff, one_mul]
        rw [Polynomial.Monic, ← hlead]; exact hfSQ_mon
      have hQ_deg : Q.natDegree = m - d := by
        have hd_add : (fS * Q).natDegree = m := by
          have := Polynomial.natDegree_add_eq_right_of_degree_lt hR_lt_fSQ
          rw [hdiv, hg_deg] at this
          exact this.symm
        rw [hfS_mon.natDegree_mul hQ_mon, hfS_deg] at hd_add
        omega
      exact ⟨(Q, ⟨R, hR_deg⟩),
        Finset.mem_product.mpr ⟨ExponentialSum.mem_monicPolys.mpr ⟨hQ_mon, hQ_deg⟩,
          Finset.mem_univ (⟨R, hR_deg⟩ : Polynomial.degreeLT F d)⟩,
        by rw [add_comm, hdiv]⟩
  have hval : ∀ qr ∈ Qset ×ˢ Rset,
      shiftQuadPolyChar S (fS * qr.1 + qr.2.1) =
        ∏ a ∈ S, ((quadraticChar F ((-1 : F) ^ m * qr.2.1.eval a) : ℤ) : ℂ) := by
    intro qr hqr
    obtain ⟨hQmon, hQdeg⟩ := ExponentialSum.mem_monicPolys.mp (Finset.mem_product.mp hqr).1
    have hprod_mon : (fS * qr.1).Monic := hfS_mon.mul hQmon
    have hprod_deg : (fS * qr.1).natDegree = m := by
      rw [hfS_mon.natDegree_mul hQmon, hfS_deg, hQdeg]; omega
    have hR_lt : qr.2.1.degree < (fS * qr.1).degree := by
      rw [Polynomial.degree_eq_natDegree hprod_mon.ne_zero, hprod_deg]
      exact (Polynomial.mem_degreeLT.mp qr.2.2).trans_le (Nat.cast_le.mpr hm)
    have hdeg_eq : (fS * qr.1 + qr.2.1).natDegree = m :=
      (Polynomial.natDegree_add_eq_left_of_degree_lt hR_lt).trans hprod_deg
    rw [shiftQuadPolyChar_def, hdeg_eq]
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    rw [Polynomial.eval_add, Polynomial.eval_mul, hfS_eval a ha, zero_mul, zero_add]
  rw [hbij, Finset.sum_congr rfl hval, Finset.sum_product]
  exact Finset.sum_eq_zero fun _ _ ↦ sum_degreeLT_prod_quadraticChar_eq_zero hchar hS m

private lemma minpoly_map_eq_prod_frobenius_conj {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (β : E) :
    (minpoly F β).map (algebraMap F E) =
      ∏ j : Fin (minpoly F β).natDegree,
        (X - C (β ^ (Fintype.card F ^ (j : ℕ)))) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  set P := minpoly F β
  set k := P.natDegree
  set q := Fintype.card F
  have hint : IsIntegral F β := .of_finite F β
  have hPmon : P.Monic := minpoly.monic hint
  have hq1 : 1 < q := Fintype.one_lt_card
  let p := ringChar F
  have hp_fact : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  let φ : E →+* E := iterateFrobenius E p ((_root_.FiniteField.card F p).choose : ℕ)
  have hφ_apply : ∀ x : E, φ x = x ^ q := fun x ↦ by
    dsimp [φ]
    rw [iterateFrobenius_def, ← (_root_.FiniteField.card F p).choose_spec.2]
  have hφ_iter : ∀ (j : ℕ) (x : E), (φ^[j]) x = x ^ (q ^ j) := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [Function.iterate_succ_apply', hφ_apply, ih, ← pow_mul, ← pow_succ]
  have hφ_alg : ∀ (j : ℕ) (c : F), (φ^[j]) (algebraMap F E c) = algebraMap F E c := by
    intro j
    induction j with
    | zero => intro c; simp
    | succ j ih =>
      intro c
      rw [Function.iterate_succ_apply', hφ_apply, ih, ← map_pow, _root_.FiniteField.pow_card]
  let conj : Fin k → E := fun j ↦ β ^ (q ^ (j : ℕ))
  have hconj_root : ∀ j : Fin k, (P.map (algebraMap F E)).eval (conj j) = 0 := by
    intro j
    let ψj : E →ₐ[F] E :=
      { (φ ^ (j : ℕ) : E →+* E) with
        commutes' := fun c ↦ hφ_alg (j : ℕ) c }
    have hψj_β : ψj β = conj j := hφ_iter (j : ℕ) β
    rw [Polynomial.eval_map_algebraMap, ← hψj_β, Polynomial.aeval_algHom_apply ψj β P,
      minpoly.aeval F β, map_zero]
  have hconj_inj : Function.Injective conj := by
    intro j₁ j₂ heq
    by_contra hne
    wlog hlt : (j₁ : ℕ) < (j₂ : ℕ) generalizing j₁ j₂
    · exact this heq.symm (Ne.symm hne) (by omega)
    set d := (j₂ : ℕ) - (j₁ : ℕ)
    have hd_pos : 1 ≤ d := by omega
    have hd_lt : d < k := by have := j₂.isLt; omega
    have hiter_eq : (φ^[j₁]) β = (φ^[j₁]) ((φ^[d]) β) := by
      rw [hφ_iter, hφ_iter, hφ_iter, ← pow_mul, ← pow_add, show d + (j₁ : ℕ) = (j₂ : ℕ) by omega]
      exact heq
    have hfix_β : β ^ (q ^ d) = β :=
      (hφ_iter d β).symm.trans ((φ.injective.iterate (j₁ : ℕ)) hiter_eq).symm
    let ψd : E →ₐ[F] E :=
      { (φ ^ d : E →+* E) with
        commutes' := fun c ↦ hφ_alg d c }
    have hψd_β : ψd β = β := (hφ_iter d β).trans hfix_β
    let evk : Polynomial.degreeLT F k → E := fun g ↦ Polynomial.aeval β g.1
    have hevk_inj : Function.Injective evk := by
      intro g₁ g₂ hg
      apply Subtype.ext
      by_contra hsub_ne
      have hdvd : P ∣ g₁.1 - g₂.1 := minpoly.dvd F β (by simp [evk, map_sub, hg])
      have hdeg_le : k ≤ (g₁.1 - g₂.1).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd (sub_ne_zero.mpr hsub_ne)
      have hmem : g₁.1 - g₂.1 ∈ Polynomial.degreeLT F k :=
        (Polynomial.degreeLT F k).sub_mem g₁.2 g₂.2
      have hdeg_lt : (g₁.1 - g₂.1).natDegree < k :=
        (Polynomial.natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hsub_ne)).mpr
          (Polynomial.mem_degreeLT.mp hmem)
      omega
    let Qd : E[X] := X ^ (q ^ d) - X
    let _ : Fintype (Polynomial.degreeLT F k) :=
      Fintype.ofEquiv (Fin k → F) (Polynomial.degreeLTEquiv F k).symm.toEquiv
    have hqd1 : 1 < q ^ d := one_lt_pow₀ hq1 (by omega)
    have hQd0 : Qd ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hqd1
    have himg_sub : (Finset.univ.image evk) ⊆ Qd.roots.toFinset := by
      intro z hz
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hz
      have hfix_g := Polynomial.aeval_algHom_apply ψd β g.1
      rw [hψd_β] at hfix_g
      have hpow_g : (evk g) ^ (q ^ d) = evk g := (hφ_iter d (evk g)).symm.trans hfix_g.symm
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQd0, Polynomial.IsRoot.def]
      simp [Qd, hpow_g]
    have hcard_img : (Finset.univ.image evk).card = q ^ k := by
      rw [Finset.card_image_of_injective _ hevk_inj, Finset.card_univ,
        Fintype.card_congr (Polynomial.degreeLTEquiv F k).toEquiv, Fintype.card_fun,
        Fintype.card_fin]
    have hcard_roots : Qd.roots.toFinset.card ≤ q ^ d := by
      calc Qd.roots.toFinset.card ≤ Qd.roots.card := Multiset.toFinset_card_le _
        _ ≤ Qd.natDegree := Polynomial.card_roots' Qd
        _ = q ^ d := Polynomial.natDegree_X_pow_sub_X hqd1
    have hpow_le : q ^ k ≤ q ^ d := by
      rw [← hcard_img]
      exact (Finset.card_le_card himg_sub).trans hcard_roots
    exact (Nat.pow_lt_pow_right hq1 hd_lt).not_ge hpow_le
  set L : E[X] := P.map (algebraMap F E)
  set R : E[X] := ∏ j : Fin k, (X - C (conj j))
  have hmonL : L.Monic := hPmon.map (algebraMap F E)
  have hmonR : R.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hdegL : L.natDegree = k := hPmon.natDegree_map (algebraMap F E)
  have hdegR : R.natDegree = k := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
    simp
  by_contra hne
  set D : E[X] := L - R
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
  have hDdeg : D.natDegree < k := by
    refine (Polynomial.natDegree_lt_iff_degree_lt hD0).mpr ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro i hi
    rw [coeff_sub]
    rcases eq_or_lt_of_le hi with rfl | hgt
    · have hcL : L.coeff k = 1 := by rw [← hdegL]; exact hmonL.leadingCoeff
      have hcR : R.coeff k = 1 := by rw [← hdegR]; exact hmonR.leadingCoeff
      rw [hcL, hcR, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdegL ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdegR ▸ hgt), sub_self]
  have hroots : (Finset.univ.image conj) ⊆ D.roots.toFinset := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hD0, Polynomial.IsRoot.def, eval_sub,
      hconj_root j]
    have hRj : R.eval (conj j) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [hRj, sub_self]
  have hle : k ≤ D.natDegree := by
    calc k = (Finset.univ.image conj).card := by
          rw [Finset.card_image_of_injective _ hconj_inj, Finset.card_univ, Fintype.card_fin]
      _ ≤ D.roots.toFinset.card := Finset.card_le_card hroots
      _ ≤ D.roots.card := Multiset.toFinset_card_le _
      _ ≤ D.natDegree := Polynomial.card_roots' D
  exact hDdeg.not_ge hle

private lemma algebraMap_prod_neg_eval_minpoly_eq {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (S : Finset F) (β : E) :
    algebraMap F E (∏ a ∈ S, ((-1 : F) ^ (minpoly F β).natDegree * (minpoly F β).eval a)) =
      (∏ a ∈ S, (β - algebraMap F E a)) ^
        (∑ j ∈ Finset.range (minpoly F β).natDegree, Fintype.card F ^ j) := by
  set P := minpoly F β
  set k := P.natDegree
  set q := Fintype.card F
  let p := ringChar F
  have hp_fact : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  let φ : E →+* E := iterateFrobenius E p ((_root_.FiniteField.card F p).choose : ℕ)
  have hφ_apply : ∀ x : E, φ x = x ^ q := fun x ↦ by
    dsimp [φ]
    rw [iterateFrobenius_def, ← (_root_.FiniteField.card F p).choose_spec.2]
  have hφ_iter : ∀ (j : ℕ) (x : E), (φ^[j]) x = x ^ (q ^ j) := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [Function.iterate_succ_apply', hφ_apply, ih, ← pow_mul, ← pow_succ]
  have hφ_alg : ∀ (j : ℕ) (c : F), (φ^[j]) (algebraMap F E c) = algebraMap F E c := by
    intro j
    induction j with
    | zero => intro c; simp
    | succ j ih =>
      intro c
      rw [Function.iterate_succ_apply', hφ_apply, ih, ← map_pow, _root_.FiniteField.pow_card]
  let conj : Fin k → E := fun j ↦ β ^ (q ^ (j : ℕ))
  have hP_fact : P.map (algebraMap F E) = ∏ j : Fin k, (X - C (conj j)) :=
    minpoly_map_eq_prod_frobenius_conj β
  set Sk : ℕ := ∑ j ∈ Finset.range k, q ^ j
  have hper_a : ∀ a : F,
      algebraMap F E ((-1 : F) ^ k * P.eval a) = (β - algebraMap F E a) ^ Sk := by
    intro a
    have hev := congrArg (Polynomial.eval (algebraMap F E a)) hP_fact
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.eval_prod] at hev
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
    rw [map_mul, map_pow, map_neg, map_one, hev]
    have hneg_prod :
        (-1 : E) ^ k * ∏ j : Fin k, (algebraMap F E a - conj j) =
          ∏ j : Fin k, (conj j - algebraMap F E a) := by
      have h1 : ∏ j : Fin k, (conj j - algebraMap F E a) =
          ∏ j : Fin k, ((-1 : E) * (algebraMap F E a - conj j)) :=
        Finset.prod_congr rfl fun j _ ↦ by ring
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hneg_prod]
    have hconj_sub : ∀ j : Fin k,
        conj j - algebraMap F E a = (β - algebraMap F E a) ^ (q ^ (j : ℕ)) := by
      intro j
      rw [← hφ_iter (j : ℕ) (β - algebraMap F E a),
        show (φ^[(j : ℕ)]) (β - algebraMap F E a) =
          (φ^[(j : ℕ)]) β - (φ^[(j : ℕ)]) (algebraMap F E a) from
          map_sub (φ ^ (j : ℕ)) β (algebraMap F E a),
        hφ_iter (j : ℕ) β, hφ_alg (j : ℕ) a]
    simp_rw [hconj_sub]
    rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun j ↦ q ^ j) k]
  rw [map_prod, Finset.prod_congr rfl fun a _ ↦ hper_a a, ← Finset.prod_pow]

/-- Frobenius conjugate norm-lift identity: for any finite extension `E / F` (`ringChar F ≠ 2`)
and any `β : E` with minimal polynomial `P = minpoly F β`,
`quadraticChar E (∏ a ∈ S, (β - a)) = shiftQuadPolyChar S P ^ ([E : F] / deg P)`. -/
theorem quadraticChar_prod_sub_minpoly {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (hchar : ringChar F ≠ 2) (S : Finset F) (β : E) :
    ((quadraticChar E (∏ a ∈ S, (β - algebraMap F E a)) : ℤ) : ℂ) =
      shiftQuadPolyChar S (minpoly F β) ^ (Module.finrank F E / (minpoly F β).natDegree) := by
  classical
  set P := minpoly F β
  set r := Module.finrank F E
  set k := P.natDegree
  set q := Fintype.card F
  have hr_pos : 0 < r := Module.finrank_pos
  have hint : IsIntegral F β := .of_finite F β
  have hk_dvd : k ∣ r := by
    have h1 := Module.finrank_mul_finrank F (IntermediateField.adjoin F {β}) E
    rw [IntermediateField.adjoin.finrank hint] at h1
    exact ⟨_, h1.symm⟩
  set m := r / k
  have hkm : k * m = r := Nat.mul_div_cancel' hk_dvd
  have hm_pos : 0 < m := by
    by_contra! hm0
    rw [Nat.eq_zero_of_le_zero hm0, mul_zero] at hkm
    omega
  have hq1 : 1 < q := Fintype.one_lt_card
  have hcard_E : Fintype.card E = q ^ r := by
    have h := Module.natCard_eq_pow_finrank (K := F) (V := E)
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  let p := ringChar F
  have hp_fact : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  have hcharE_ne2 : ringChar E ≠ 2 := by
    rw [ringChar.eq E p]
    exact hchar
  set Sk : ℕ := ∑ j ∈ Finset.range k, q ^ j
  set Sm : ℕ := ∑ i ∈ Finset.range m, (q ^ k) ^ i
  set u : F := ∏ a ∈ S, ((-1 : F) ^ k * P.eval a)
  set w : E := ∏ a ∈ S, (β - algebraMap F E a)
  have hu_eq_w : algebraMap F E u = w ^ Sk := algebraMap_prod_neg_eval_minpoly_eq S β
  have hodd_q : Odd q := Nat.odd_iff.mpr (_root_.FiniteField.odd_card_of_char_ne_two hchar)
  obtain ⟨e, hqe⟩ := hodd_q
  have hdiv_F : q / 2 = e := by omega
  have hSk_eq : Sk * (q - 1) = q ^ k - 1 := by
    have h := geom_sum_mul (q : ℤ) k
    have hq_ge1 : 1 ≤ q := by omega
    have hqk_ge1 : 1 ≤ q ^ k := Nat.one_le_pow k q hq_ge1
    zify [hq_ge1, hqk_ge1]; dsimp [Sk]; push_cast; linarith
  have hSm_eq : Sm * (q ^ k - 1) = q ^ r - 1 := by
    have h := geom_sum_mul ((q ^ k : ℕ) : ℤ) m
    have hqk_ge1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    have hqr_ge1 : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
    rw [← hkm, pow_mul] at hqr_ge1 ⊢
    zify [hqk_ge1, hqr_ge1]; dsimp [Sm]; push_cast at h ⊢
    linarith
  have hdiv_E : Fintype.card E / 2 = (q / 2) * Sk * Sm := by
    rw [hcard_E, hdiv_F]
    have hqr_sub : q ^ r - 1 = 2 * (e * Sk * Sm) := by
      calc q ^ r - 1 = Sm * (Sk * (q - 1)) := by rw [hSk_eq, hSm_eq]
        _ = Sm * (Sk * (2 * e)) := by rw [show q - 1 = 2 * e by omega]
        _ = 2 * (e * Sk * Sm) := by ring
    have hqr_pos : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
    omega
  set ε : ℤ := quadraticChar F u
  have hcast_eq : (quadraticChar E w : E) = ((ε ^ m : ℤ) : E) := by
    rw [quadraticChar_eq_pow_of_char_ne_two' hcharE_ne2 w, hdiv_E, mul_comm (q / 2) Sk,
      pow_mul, pow_mul, ← hu_eq_w, ← map_pow,
      ← quadraticChar_eq_pow_of_char_ne_two' hchar u]
    have hε_val : ε = 0 ∨ ε = 1 ∨ ε = -1 := by
      by_cases hu0 : u = 0
      · exact Or.inl (by simp [ε, hu0])
      · rcases quadraticChar_dichotomy hu0 with h1 | hm1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr hm1)
    have hSm_pow : ε ^ Sm = ε ^ m := by
      rcases hε_val with h0 | h1 | hm1
      · have hSm_pos : 0 < Sm := by
          rw [Finset.sum_pos_iff]
          exact ⟨0, Finset.mem_range.mpr hm_pos, by simp⟩
        rw [h0, zero_pow hSm_pos.ne', zero_pow hm_pos.ne']
      · rw [h1, one_pow, one_pow]
      · rw [hm1]
        have h1 : ((-1 : ℤ) ^ Sm) = ∏ i ∈ Finset.range m, (-1 : ℤ) ^ ((q ^ k) ^ i) :=
          (Finset.prod_pow_eq_pow_sum _ _ _).symm
        have hodd_pow : ∀ i : ℕ, Odd ((q ^ k) ^ i) := fun _ ↦
          ((Nat.odd_iff.mpr (_root_.FiniteField.odd_card_of_char_ne_two hchar)).pow).pow
        rw [h1, Finset.prod_congr rfl fun i _ ↦ (hodd_pow i).neg_one_pow,
          Finset.prod_const, Finset.card_range]
    rw [map_intCast, ← Int.cast_pow, hSm_pow]
  have hint_eq : quadraticChar E w = ε ^ m := by
    set aℤ : ℤ := quadraticChar E w
    set bℤ : ℤ := ε ^ m
    have ha_bd : -1 ≤ aℤ ∧ aℤ ≤ 1 := by
      by_cases hw0 : w = 0
      · simp [aℤ, hw0]
      · rcases quadraticChar_dichotomy hw0 with h1 | hm1 <;> omega
    have hb_bd : -1 ≤ bℤ ∧ bℤ ≤ 1 := by
      have hε_bd : ε = 0 ∨ ε = 1 ∨ ε = -1 := by
        by_cases hu0 : u = 0
        · exact Or.inl (by simp [ε, hu0])
        · rcases quadraticChar_dichotomy hu0 with h1 | hm1
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr hm1)
      rcases hε_bd with h0 | h1 | hm1
      · rw [show bℤ = 0 ^ m by simp [bℤ, h0], zero_pow hm_pos.ne']; omega
      · rw [show bℤ = 1 ^ m by simp [bℤ, h1], one_pow]; omega
      · rcases Nat.even_or_odd m with hev | hod
        · rw [show bℤ = (-1) ^ m by simp [bℤ, hm1], hev.neg_one_pow]; omega
        · rw [show bℤ = (-1) ^ m by simp [bℤ, hm1], hod.neg_one_pow]; omega
    have hdvd_p : (p : ℤ) ∣ aℤ - bℤ :=
      (CharP.intCast_eq_intCast E p).mp hcast_eq |>.symm.dvd
    have hp_ge3 : 3 ≤ p := by
      have hp2 := hp_fact.out.two_le
      omega
    by_contra hne_ab
    have hpos_abs : 0 < (aℤ - bℤ).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne_ab)
    have hdvd_nat : p ∣ (aℤ - bℤ).natAbs := Int.natCast_dvd.mp hdvd_p
    have hle_abs : p ≤ (aℤ - bℤ).natAbs := Nat.le_of_dvd hpos_abs hdvd_nat
    omega
  rw [hint_eq]
  have hε_prod : ((ε : ℂ)) = shiftQuadPolyChar S P := by
    rw [shiftQuadPolyChar_def]
    dsimp [ε, u, k]
    rw [map_prod (quadraticChar F), Int.cast_prod]
  rw [Int.cast_pow, hε_prod]

/-- Irreducible-polynomial decomposition of extension quadratic shift character sums. -/
theorem sum_quadraticChar_extension_eq_irred {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (hchar : ringChar F ≠ 2) (S : Finset F) :
    ∑ β : E, ((quadraticChar E (∏ a ∈ S, (β - algebraMap F E a)) : ℤ) : ℂ) =
      ∑ P ∈ ExponentialSum.monicIrredsLe F (Module.finrank F E),
        if P.natDegree ∣ Module.finrank F E then
          (P.natDegree : ℂ) * shiftQuadPolyChar S P ^ (Module.finrank F E / P.natDegree)
        else 0 := by
  classical
  set r := Module.finrank F E
  have hmem_min (β : E) :
      minpoly F β ∈ ExponentialSum.monicIrredsLe F r ∧ (minpoly F β).natDegree ∣ r := by
    have hint : IsIntegral F β := .of_finite F β
    have hdvd : (minpoly F β).natDegree ∣ r := by
      have h1 := Module.finrank_mul_finrank F (IntermediateField.adjoin F {β}) E
      rw [IntermediateField.adjoin.finrank hint] at h1
      exact ⟨_, h1.symm⟩
    exact ⟨ExponentialSum.mem_monicIrredsLe.mpr ⟨minpoly.monic hint, minpoly.irreducible hint,
      Nat.le_of_dvd Module.finrank_pos hdvd⟩, hdvd⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun β : E ↦ minpoly F β)
    (t := ExponentialSum.monicIrredsLe F r) (fun β _ ↦ (hmem_min β).1)]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  obtain ⟨hPmon, hPirr, _⟩ := ExponentialSum.mem_monicIrredsLe.mp hP
  by_cases hdvd : P.natDegree ∣ r
  · rw [ite_eq_left hdvd]
    have hval : ∀ β ∈ Finset.univ.filter (fun β : E ↦ minpoly F β = P),
        ((quadraticChar E (∏ a ∈ S, (β - algebraMap F E a)) : ℤ) : ℂ) =
          shiftQuadPolyChar S P ^ (r / P.natDegree) := by
      intro β hβ
      have hmin := (Finset.mem_filter.mp hβ).2
      simpa [hmin] using quadraticChar_prod_sub_minpoly hchar S β
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard_E : Fintype.card E = Nat.card F ^ r := by
      rw [← Nat.card_eq_fintype_card]; exact Module.natCard_eq_pow_finrank
    have hPdvd : P ∣ X ^ Fintype.card E - X := by
      rw [hcard_E]; exact hPirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hdvd
    let p := ringChar F
    have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    obtain ⟨d, _, hq_pow⟩ := _root_.FiniteField.card F p
    have hp_dvd : p ∣ Fintype.card E := by
      rw [hcard_E, Nat.card_eq_fintype_card, hq_pow, ← pow_mul]
      exact dvd_pow_self p (Nat.mul_ne_zero d.pos.ne' (Module.finrank_pos (R := F) (M := E)).ne')
    have hsep : (P.map (algebraMap F E)).Separable :=
      ((galois_poly_separable p (Fintype.card E) hp_dvd).of_dvd hPdvd).map
    have hsplits : (P.map (algebraMap F E)).Splits :=
      (IsSplittingField.splits E (X ^ Fintype.card E - X : F[X])).of_dvd
        (Polynomial.map_ne_zero (Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card))
        (Polynomial.map_dvd _ hPdvd)
    have hcard_roots : (P.map (algebraMap F E)).roots.card = P.natDegree := by
      rw [← Polynomial.natDegree_map (algebraMap F E),
        ← Polynomial.splits_iff_card_roots.mp hsplits]
    have hcard_eq : (Finset.univ.filter fun β : E ↦ minpoly F β = P).card = P.natDegree := by
      rw [← hcard_roots, ← Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep)]
      refine Finset.card_bij (fun β _ ↦ β) (fun β hβ ↦ ?_) (fun _ _ _ _ h ↦ h) (fun β hβ ↦ ?_)
      · rw [Finset.mem_filter] at hβ
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_monic_ne_zero hPmon),
          Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, ← hβ.2,
          minpoly.aeval]
      · rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_monic_ne_zero hPmon),
          Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hβ
        exact ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (minpoly.eq_of_irreducible_of_monic hPirr hβ hPmon).symm⟩, rfl⟩
    exact_mod_cast hcard_eq
  · rw [ite_eq_right hdvd]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    have hmin := (Finset.mem_filter.mp hβ).2
    exact (hdvd (hmin ▸ (hmem_min β).2)).elim

end PaperLib.FiniteField
