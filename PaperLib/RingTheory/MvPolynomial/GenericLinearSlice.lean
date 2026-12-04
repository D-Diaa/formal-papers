/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Generic Transverse Linear Slices of Irreducible Hypersurfaces

This module proves a characteristic-zero generic linear-slice theorem for irreducible multivariate
polynomials `F ∈ K[(X_i)_{i ∈ σ}]` over an algebraically closed field `K` of characteristic zero,
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Degree positivity & coordinate-wise nonvanishing avoidance**:
   `totalDegree_pos_of_irreducible` shows `1 ≤ F.totalDegree` for any irreducible polynomial `F`
   over a field, and `exists_eval_ne_zero_notMem` produces evaluation points avoiding arbitrary
   coordinate-wise finite subsets for any nonzero polynomial over an infinite integral domain.
2. **Top homogeneous slice polynomial & axis lines**:
   `leadingSlicePoly F k₀` substitutes `X k₀ ↦ 1` into `F.homogeneousComponent F.totalDegree`,
   proven nonzero whenever `F ≠ 0` (`leadingSlicePoly_ne_zero`), and `axisLine k₀ a c t`
   parametrizes the affine line `X k₀ = t`, `X j = a j * t + c j` (`j ≠ k₀`).
3. **Generic transverse linear slices**:
   - `exists_linear_slice_of_homogeneousComponent_ne_zero`: for any direction `v : σ → K` avoiding
     the asymptotic cone (`eval v (F.homogeneousComponent F.totalDegree) ≠ 0`) and any `H` with
     `¬ F ∣ H`, there exists a nonzero polynomial `Δ : MvPolynomial σ K` such that whenever
     `eval w Δ ≠ 0`, the line `t ↦ fun j ↦ v j * t + w j` meets `V(F)` transversely in precisely
     `F.totalDegree` distinct smooth points avoiding `V(H)`.
   - `exists_linear_slice_along_axis` and `exists_linear_slice_along_axis_notMem`: axis-normalized
     versions producing a nonzero slope-intercept discriminant `Δ : MvPolynomial {j // j ≠ k₀} K`
     for any slope `a` with `eval a (leadingSlicePoly F k₀) ≠ 0`, or avoiding arbitrary finite sets
     `bad : {j // j ≠ k₀} → Finset K`.
   - `exists_linear_slice`: purely existential coordinate-free version producing `(v, Δ)`.

## Main definitions

* `PaperLib.RingTheory.MvPolynomial.leadingSlicePoly`: top homogeneous component restricted to
  `{j : σ // j ≠ k₀}` via `X k₀ ↦ 1`.
* `PaperLib.RingTheory.MvPolynomial.axisLine`: affine line `t ↦ (t at k₀, a j * t + c j elsewhere)`.

## Main results

* `PaperLib.RingTheory.MvPolynomial.totalDegree_pos_of_irreducible`
* `PaperLib.RingTheory.MvPolynomial.exists_eval_ne_zero_notMem`
* `PaperLib.RingTheory.MvPolynomial.leadingSlicePoly_ne_zero`
* `PaperLib.RingTheory.MvPolynomial.exists_linear_slice_of_homogeneousComponent_ne_zero`
* `PaperLib.RingTheory.MvPolynomial.exists_linear_slice_along_axis`
* `PaperLib.RingTheory.MvPolynomial.exists_linear_slice_along_axis_notMem`
* `PaperLib.RingTheory.MvPolynomial.exists_linear_slice`

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  New York, 1977, `doi:10.1007/978-1-4757-3849-0`, `ISBN 0-387-90244-9`.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics **150**, Springer, 1995, `doi:10.1007/978-1-4612-5350-1`,
  `ISBN 978-0-387-94268-1`.
* S. L. Kleiman, *The transversality of a general translate*, Compositio Math. **28** (1974),
  287–297.
-/

namespace PaperLib.RingTheory.MvPolynomial

public section

universe u v

/-! ### 1. Degree positivity and coordinate-wise nonvanishing avoidance -/

section Nonvanishing

/-- Every irreducible multivariate polynomial over a field has positive total degree. -/
theorem totalDegree_pos_of_irreducible {K : Type u} {σ : Type v} [Field K]
    {F : MvPolynomial σ K} (hF : Irreducible F) :
    1 ≤ F.totalDegree := by
  by_contra hlt
  have h0 : F.totalDegree = 0 := by omega
  have hC : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  have hc0 : F.coeff 0 ≠ 0 := by
    intro hc
    apply hF.ne_zero
    rw [hC, hc, map_zero]
  exact hF.not_isUnit (hC ▸ (Ne.isUnit hc0).map MvPolynomial.C)

private lemma exists_eval_fin_ne_zero_notMem {R : Type*} [CommRing R] [IsDomain R] [Infinite R] :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) R), P ≠ 0 →
      ∀ bad : Fin n → Finset R,
        ∃ a : Fin n → R, (∀ i : Fin n, a i ∉ bad i) ∧ MvPolynomial.eval a P ≠ 0
  | 0, P, hP, _ => by
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    let e0 := MvPolynomial.isEmptyRingEquiv R (Fin 0)
    have hP0 : e0 P ≠ 0 := fun h ↦ hP (e0.injective (by simpa using h))
    have hval : MvPolynomial.eval (Fin.elim0 : Fin 0 → R) P = e0 P := by
      have hhom : MvPolynomial.eval₂Hom (RingHom.id R) (Fin.elim0 : Fin 0 → R) = e0.toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [e0]
        · intro i; exact Fin.elim0 i
      exact RingHom.congr_fun hhom P
    rwa [hval]
  | n + 1, P, hP, bad => by
    classical
    let e := MvPolynomial.finSuccEquiv R n
    let Q : Polynomial (MvPolynomial (Fin n) R) := e P
    have hQ_ne : Q ≠ 0 := fun h ↦ hP (e.injective (by simpa [Q] using h))
    have hL_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    obtain ⟨a', ha'_bad, ha'_eval⟩ :=
      exists_eval_fin_ne_zero_notMem Q.leadingCoeff hL_ne (fun i ↦ bad i.succ)
    let ev' : MvPolynomial (Fin n) R →+* R := MvPolynomial.eval₂Hom (RingHom.id R) a'
    let q : Polynomial R := Q.map ev'
    have hq_ne : q ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial R ↦ p.coeff Q.natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact ha'_eval hc
    obtain ⟨a₀, ha₀⟩ := Infinite.exists_notMem_finset (bad 0 ∪ q.roots.toFinset)
    have ha₀_bad : a₀ ∉ bad 0 := fun h ↦ ha₀ (Finset.mem_union_left _ h)
    have hq_eval : q.eval a₀ ≠ 0 := fun h0 ↦
      ha₀ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hq_ne).mpr h0)))
    refine ⟨Fin.cons a₀ a', fun i ↦ Fin.cases ha₀_bad ha'_bad i, ?_⟩
    have hcompat :
        (Polynomial.evalRingHom a₀).comp
            ((Polynomial.mapRingHom ev').comp e.toAlgHom.toRingHom) =
          MvPolynomial.eval₂Hom (RingHom.id R) (Fin.cons a₀ a') := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change Polynomial.eval a₀ (Polynomial.map ev' (e (MvPolynomial.C r))) =
          MvPolynomial.eval₂Hom (RingHom.id R) (Fin.cons a₀ a') (MvPolynomial.C r)
        have hC : e (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := e.commutes r
        rw [hC, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
        simp
      · intro i
        refine Fin.cases ?_ ?_ i
        · change Polynomial.eval a₀ (Polynomial.map ev' (e (MvPolynomial.X 0))) =
            MvPolynomial.eval₂Hom (RingHom.id R) (Fin.cons a₀ a') (MvPolynomial.X 0)
          simp only [e, MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X,
            MvPolynomial.eval₂Hom_X', Fin.cons_zero]
        · intro j
          change Polynomial.eval a₀ (Polynomial.map ev' (e (MvPolynomial.X j.succ))) =
            MvPolynomial.eval₂Hom (RingHom.id R) (Fin.cons a₀ a') (MvPolynomial.X j.succ)
          simp only [e, MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C,
            MvPolynomial.eval₂Hom_X', Fin.cons_succ, ev']
    have hev : q.eval a₀ = MvPolynomial.eval (Fin.cons a₀ a') P :=
      RingHom.congr_fun hcompat P
    rwa [← hev]

/-- Over an infinite integral domain `R` and a finite index type `ι`, every nonzero polynomial
`P : MvPolynomial ι R` takes a nonzero value at a point `a : ι → R` avoiding arbitrary finite
coordinate-wise sets `bad i`. -/
theorem exists_eval_ne_zero_notMem {R : Type u} {ι : Type v}
    [CommRing R] [IsDomain R] [Infinite R] [Finite ι]
    (P : MvPolynomial ι R) (hP : P ≠ 0) (bad : ι → Finset R) :
    ∃ a : ι → R, (∀ i : ι, a i ∉ bad i) ∧ MvPolynomial.eval a P ≠ 0 := by
  let _ := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let P' : MvPolynomial (Fin (Fintype.card ι)) R := MvPolynomial.rename e P
  have hP' : P' ≠ 0 := fun h ↦
    hP ((MvPolynomial.renameEquiv R e).injective (by simpa [P'] using h))
  obtain ⟨a', ha'_bad, ha'_eval⟩ :=
    exists_eval_fin_ne_zero_notMem P' hP' (fun j ↦ bad (e.symm j))
  refine ⟨a' ∘ e, fun i ↦ ?_, ?_⟩
  · simpa [e.symm_apply_apply] using ha'_bad (e i)
  · simpa [P', MvPolynomial.eval_rename] using ha'_eval

end Nonvanishing

/-! ### 2. Top homogeneous slice polynomial and axis-parameterized lines -/

section SliceAndLine

private def optionSubtypeEquiv {σ : Type*} [DecidableEq σ] (k₀ : σ) :
    Option {j : σ // j ≠ k₀} ≃ σ where
  toFun x := match x with | none => k₀ | some j => j.val
  invFun j := if hj : j = k₀ then none else some ⟨j, hj⟩
  left_inv x := by
    cases x with
    | none => simp
    | some j => simp [j.property]
  right_inv j := by
    by_cases hj : j = k₀ <;> simp [hj]

private lemma homogeneousComponent_totalDegree_ne_zero {R σ : Type*} [CommSemiring R]
    {F : MvPolynomial σ R} (hF : F ≠ 0) :
    F.homogeneousComponent F.totalDegree ≠ 0 := by
  classical
  intro h0
  have hsup : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image F.support (fun d ↦ d.degree) hsup
  have hdeg_eq : m.degree = F.totalDegree := by
    apply le_antisymm
    · exact MvPolynomial.le_totalDegree hm
    · exact Finset.sup_le fun d hd ↦ hmax d hd
  have hcm := congrArg (fun p : MvPolynomial σ R ↦ p.coeff m) h0
  rw [MvPolynomial.coeff_homogeneousComponent] at hcm
  simp only [hdeg_eq, ↓reduceIte] at hcm
  have hzero : (0 : MvPolynomial σ R).coeff m = 0 := by simp
  exact MvPolynomial.mem_support_iff.mp hm (hcm.trans hzero)

private lemma eval_zero_homogeneousComponent_eq_zero {K σ : Type*} [Field K] [Finite σ]
    {F : MvPolynomial σ K} (hpos : 0 < F.totalDegree) :
    MvPolynomial.eval (0 : σ → K) (F.homogeneousComponent F.totalDegree) = 0 := by
  classical
  let _ := Fintype.ofFinite σ
  have hsum : F.homogeneousComponent F.totalDegree =
      ∑ m ∈ (F.homogeneousComponent F.totalDegree).support,
        MvPolynomial.monomial m ((F.homogeneousComponent F.totalDegree).coeff m) :=
    (F.homogeneousComponent F.totalDegree).as_sum
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm_deg : m.degree = F.totalDegree := by
    have hcm := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_homogeneousComponent] at hcm
    split_ifs at hcm with h
    · exact h
    · exact absurd rfl hcm
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0] at hm_deg
    change (0 : σ →₀ ℕ).sum (fun _ k ↦ k) = F.totalDegree at hm_deg
    rw [Finsupp.sum_zero_index] at hm_deg
    omega
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
  have hk_pos : m k ≠ 0 := Finsupp.mem_support_iff.mp hk
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finset.prod_eq_zero (Finset.mem_univ k) (by simp [zero_pow hk_pos]), mul_zero]

/-- Top homogeneous slice polynomial of `F` along coordinate `k₀`: obtained by substituting
`X k₀ ↦ 1` into `F.homogeneousComponent F.totalDegree`. -/
@[expose] noncomputable def leadingSlicePoly {R : Type u} {σ : Type v}
    [CommSemiring R] [DecidableEq σ]
    (F : MvPolynomial σ R) (k₀ : σ) : MvPolynomial {j : σ // j ≠ k₀} R :=
  MvPolynomial.aeval
    (fun j : σ ↦ if hj : j = k₀ then (1 : MvPolynomial {j : σ // j ≠ k₀} R)
      else MvPolynomial.X ⟨j, hj⟩)
    (F.homogeneousComponent F.totalDegree)

/-- Evaluating `leadingSlicePoly F k₀` at `a` evaluates the top homogeneous component of `F` at
the point with `k₀`-coordinate `1` and remaining coordinates given by `a`. -/
@[simp]
theorem eval_leadingSlicePoly {R : Type u} {σ : Type v} [CommSemiring R] [DecidableEq σ]
    (F : MvPolynomial σ R) (k₀ : σ) (a : {j : σ // j ≠ k₀} → R) :
    MvPolynomial.eval a (leadingSlicePoly F k₀) =
      MvPolynomial.eval (fun j ↦ if hj : j = k₀ then 1 else a ⟨j, hj⟩)
        (F.homogeneousComponent F.totalDegree) := by
  have hhom :
      (MvPolynomial.eval₂Hom (RingHom.id R) a).comp
          (MvPolynomial.aeval
            (fun j : σ ↦ if hj : j = k₀ then (1 : MvPolynomial {j : σ // j ≠ k₀} R)
              else MvPolynomial.X ⟨j, hj⟩)).toRingHom =
        MvPolynomial.eval₂Hom (RingHom.id R)
          (fun j ↦ if hj : j = k₀ then 1 else a ⟨j, hj⟩) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro j
      by_cases hj : j = k₀ <;> simp [hj]
  exact RingHom.congr_fun hhom (F.homogeneousComponent F.totalDegree)

/-- For every nonzero polynomial `F` over a commutative semiring `R` and any coordinate `k₀`,
`leadingSlicePoly F k₀` is nonzero. -/
theorem leadingSlicePoly_ne_zero {R : Type u} {σ : Type v} [CommSemiring R] [Finite σ]
    [DecidableEq σ] {F : MvPolynomial σ R} (hF : F ≠ 0) (k₀ : σ) :
    leadingSlicePoly F k₀ ≠ 0 := by
  classical
  let _ := Fintype.ofFinite σ
  let e := F.totalDegree
  let F_top := F.homogeneousComponent e
  have hF_top_ne : F_top ≠ 0 := homogeneousComponent_totalDegree_ne_zero hF
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hF_top_ne
  let d₀ : {j : σ // j ≠ k₀} →₀ ℕ := m₀.comapDomain Subtype.val Subtype.coe_injective.injOn
  have hexp : leadingSlicePoly F k₀ =
      ∑ m ∈ F_top.support, MvPolynomial.C (F_top.coeff m) *
        MvPolynomial.monomial (m.comapDomain Subtype.val Subtype.coe_injective.injOn) (1 : R) := by
    dsimp only [leadingSlicePoly, F_top, e]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hsplit : (∏ j : σ, (if hj : j = k₀ then (1 : MvPolynomial {j : σ // j ≠ k₀} R)
          else MvPolynomial.X ⟨j, hj⟩) ^ m j) =
        ∏ j : {j : σ // j ≠ k₀}, MvPolynomial.X j ^ m j.val := by
      rw [← Fintype.prod_equiv (optionSubtypeEquiv k₀)
        (fun x ↦ match x with
          | none => (1 : MvPolynomial {j : σ // j ≠ k₀} R) ^ m k₀
          | some j => MvPolynomial.X j ^ m j.val)
        (fun j ↦ (if hj : j = k₀ then (1 : MvPolynomial {j : σ // j ≠ k₀} R)
          else MvPolynomial.X ⟨j, hj⟩) ^ m j)]
      · simp [Fintype.prod_option]
      · intro x
        cases x with
        | none => simp [optionSubtypeEquiv]
        | some j => simp [optionSubtypeEquiv, j.property]
    rw [hsplit]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  have hcoeff : (leadingSlicePoly F k₀).coeff d₀ = F_top.coeff m₀ := by
    rw [hexp, MvPolynomial.coeff_sum, Finset.sum_eq_single m₀]
    · simp [d₀]
    · intro m hm hne
      have hdm_ne : m.comapDomain Subtype.val Subtype.coe_injective.injOn ≠ d₀ := by
        intro heq
        apply hne
        have hval : ∀ j : {j : σ // j ≠ k₀}, m j.val = m₀ j.val := fun j ↦ by
          have h1 := congrArg (fun f : {j : σ // j ≠ k₀} →₀ ℕ ↦ f j) heq
          simpa [d₀] using h1
        have hsum_eq :
            ∑ j : {j : σ // j ≠ k₀}, m j.val = ∑ j : {j : σ // j ≠ k₀}, m₀ j.val :=
          Finset.sum_congr rfl fun j _ ↦ hval j
        have hdeg_split : ∀ f : σ →₀ ℕ,
            f.degree = f k₀ + ∑ j : {j : σ // j ≠ k₀}, f j.val := fun f ↦ by
          change (f.sum fun _ k ↦ k) = _
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          rw [← Fintype.sum_equiv (optionSubtypeEquiv k₀)
            (fun x ↦ match x with | none => f k₀ | some j => f j.val)
            (fun i ↦ f i) (fun x ↦ by cases x <;> rfl)]
          simp [Fintype.sum_option]
        have hk₀ : m k₀ = m₀ k₀ := by
          have h1 := hdeg_split m
          have h2 := hdeg_split m₀
          have hm_deg : m.degree = e := by
            have hcm := MvPolynomial.mem_support_iff.mp hm
            rw [MvPolynomial.coeff_homogeneousComponent] at hcm
            split_ifs at hcm with h
            · exact h
            · exact absurd rfl hcm
          have hm₀_deg : m₀.degree = e := by
            have hcm := MvPolynomial.mem_support_iff.mp hm₀
            rw [MvPolynomial.coeff_homogeneousComponent] at hcm
            split_ifs at hcm with h
            · exact h
            · exact absurd rfl hcm
          omega
        ext i
        by_cases hi : i = k₀
        · subst hi; exact hk₀
        · exact hval ⟨i, hi⟩
      rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      simp only [hdm_ne, ↓reduceIte]
    · intro hnot; exact absurd hm₀ hnot
  intro h0
  rw [h0] at hcoeff
  have hc0 : (0 : MvPolynomial {j : σ // j ≠ k₀} R).coeff d₀ = 0 := by simp
  exact MvPolynomial.mem_support_iff.mp hm₀ (hcoeff.symm.trans hc0)

/-- Affine line parameterized along coordinate `k₀` with slope vector `a` and intercept vector
`c` on the remaining coordinates `{j : σ // j ≠ k₀}`. -/
@[expose] def axisLine {R : Type u} {σ : Type v} [CommSemiring R] [DecidableEq σ]
    (k₀ : σ) (a c : {j : σ // j ≠ k₀} → R) (t : R) : σ → R :=
  fun j ↦ if hj : j = k₀ then t else a ⟨j, hj⟩ * t + c ⟨j, hj⟩

/-- At the parameterizing coordinate `k₀`, `axisLine k₀ a c t` evaluates to `t`. -/
@[simp]
theorem axisLine_self {R : Type u} {σ : Type v} [CommSemiring R] [DecidableEq σ]
    (k₀ : σ) (a c : {j : σ // j ≠ k₀} → R) (t : R) :
    axisLine k₀ a c t k₀ = t := by
  simp only [axisLine, ↓reduceDIte]

/-- At any coordinate `j ≠ k₀`, `axisLine k₀ a c t` evaluates to `a ⟨j, hj⟩ * t + c ⟨j, hj⟩`. -/
@[simp]
theorem axisLine_of_ne {R : Type u} {σ : Type v} [CommSemiring R] [DecidableEq σ]
    {k₀ j : σ} (hj : j ≠ k₀) (a c : {i : σ // i ≠ k₀} → R) (t : R) :
    axisLine k₀ a c t j = a ⟨j, hj⟩ * t + c ⟨j, hj⟩ := by
  simp only [axisLine, hj, ↓reduceDIte]

end SliceAndLine

/-! ### 3. Generic transverse linear slices of irreducible hypersurfaces -/

section GenericLinearSlice

/-- Clearing denominators in a Bézout identity over `FractionRing R` produces a nonzero scalar
`Δ ∈ R` and polynomials `U, V ∈ R[X]` with `U * f + V * g = C Δ`. -/
private lemma clear_bezout_denom {R : Type*} [CommRing R] [IsDomain R]
    {f g : Polynomial R}
    (hcop : IsCoprime (f.map (algebraMap R (FractionRing R)))
      (g.map (algebraMap R (FractionRing R)))) :
    ∃ (Δ : R) (U V : Polynomial R), Δ ≠ 0 ∧ U * f + V * g = Polynomial.C Δ := by
  classical
  let K := FractionRing R
  rcases hcop with ⟨u, v, huv⟩
  obtain ⟨du, hdu, hdu_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) u
  obtain ⟨dv, hdv, hdv_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) v
  let U0 : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) u
  let V0 : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) v
  let U : Polynomial R := Polynomial.C dv * U0
  let V : Polynomial R := Polynomial.C du * V0
  let Δ : R := du * dv
  have hdu0 : du ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hdu
  have hdv0 : dv ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hdv
  refine ⟨Δ, U, V, mul_ne_zero hdu0 hdv0, ?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  have hU0 : U0.map (algebraMap R K) = Polynomial.C (algebraMap R K du) * u := by
    rw [← Polynomial.smul_eq_C_mul, IsScalarTower.algebraMap_smul]
    exact hdu_eq
  have hV0 : V0.map (algebraMap R K) = Polynomial.C (algebraMap R K dv) * v := by
    rw [← Polynomial.smul_eq_C_mul, IsScalarTower.algebraMap_smul]
    exact hdv_eq
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, U, V, Δ, hU0, hV0]
  calc
    Polynomial.C (algebraMap R K dv) * (Polynomial.C (algebraMap R K du) * u) *
        f.map (algebraMap R K) +
      Polynomial.C (algebraMap R K du) * (Polynomial.C (algebraMap R K dv) * v) *
        g.map (algebraMap R K)
      = Polynomial.C (algebraMap R K (du * dv)) *
          (u * f.map (algebraMap R K) + v * g.map (algebraMap R K)) := by
        rw [map_mul, Polynomial.C_mul]; ring
    _ = Polynomial.C (algebraMap R K (du * dv)) := by rw [huv, mul_one]

private lemma linear_pow_natDegree_and_coeff {R : Type*} [CommSemiring R]
    (p : Polynomial R) (n : ℕ) (hp : p.natDegree ≤ 1) :
    (p ^ n).natDegree ≤ n ∧ (p ^ n).coeff n = p.coeff 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine ⟨(Polynomial.natDegree_mul_le).trans (by omega), ?_⟩
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_eq_single n]
    · simp [ih.2, pow_succ]
    · intro j hj _
      have hj_le : j ≤ n + 1 := Finset.mem_range_succ_iff.mp hj
      by_cases hlt : j < n
      · have hgt : 1 < n + 1 - j := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt), mul_zero]
      · have hgt : n < j := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih.1 hgt), zero_mul]
    · intro hn; exact absurd (Finset.mem_range_succ_iff.mpr (Nat.le_succ n)) hn

private lemma prod_natDegree_and_coeff {R α : Type*} [CommSemiring R]
    (s : Finset α) (f : α → Polynomial R) (d : α → ℕ) (c : α → R)
    (hf : ∀ j ∈ s, (f j).natDegree ≤ d j ∧ (f j).coeff (d j) = c j) :
    (∏ j ∈ s, f j).natDegree ≤ ∑ j ∈ s, d j ∧
      (∏ j ∈ s, f j).coeff (∑ j ∈ s, d j) = ∏ j ∈ s, c j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hdeg_s, hcoeff_s⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    obtain ⟨hdeg_a, hcoeff_a⟩ := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    refine ⟨(Polynomial.natDegree_mul_le).trans (by omega), ?_⟩
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_eq_single (d a)]
    · rw [add_tsub_cancel_left, hcoeff_a, hcoeff_s]
    · intro k hk _
      have hk_le : k ≤ d a + ∑ j ∈ s, d j := Finset.mem_range_succ_iff.mp hk
      by_cases hlt : k < d a
      · have hgt : ∑ j ∈ s, d j < d a + ∑ j ∈ s, d j - k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_s hgt), mul_zero]
      · have hgt : d a < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_a hgt), zero_mul]
    · intro had
      exact absurd (Finset.mem_range_succ_iff.mpr (Nat.le_add_right _ _)) had

private lemma derivative_aeval_polynomial {R σ : Type*} [CommRing R] [Fintype σ]
    (u : σ → Polynomial R) (F : MvPolynomial σ R) :
    (MvPolynomial.aeval u F).derivative =
      ∑ i : σ, (u i).derivative * MvPolynomial.aeval u (MvPolynomial.pderiv i F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, mul_add, Finset.sum_add_distrib]
  | mul_X p k ihp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul, ihp, Derivation.leibniz,
      MvPolynomial.pderiv_X, smul_eq_mul, map_add, mul_add, Finset.sum_add_distrib]
    rw [add_comm _ ((MvPolynomial.aeval u) p * (u k).derivative)]
    congr 1
    · rw [Finset.sum_eq_single k]
      · simp [mul_comm]
      · intro i _ hne
        rw [Pi.single_eq_of_ne hne.symm, map_zero, mul_zero, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring

private lemma exists_axis_slice_core
    {K : Type*} {σ : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [Fintype σ] [DecidableEq σ]
    {F H : MvPolynomial σ K} (hF : Irreducible F) (hndvd : ¬ F ∣ H)
    (k₀ : σ) {v : σ → K} (hv_k0 : v k₀ ≠ 0)
    (hv_top : MvPolynomial.eval v (F.homogeneousComponent F.totalDegree) ≠ 0) :
    ∃ Δ₀ : MvPolynomial {j : σ // j ≠ k₀} K, Δ₀ ≠ 0 ∧
      ∀ w' : {j : σ // j ≠ k₀} → K, MvPolynomial.eval w' Δ₀ ≠ 0 →
        ∃ R₀ : Finset K, R₀.card = F.totalDegree ∧
          (∀ s : K,
            MvPolynomial.eval
              (fun i ↦ if hi : i = k₀ then v k₀ * s else v i * s + w' ⟨i, hi⟩) F = 0 ↔
                s ∈ R₀) ∧
          (∀ s ∈ R₀,
            MvPolynomial.eval
              (fun i ↦ if hi : i = k₀ then v k₀ * s else v i * s + w' ⟨i, hi⟩) H ≠ 0 ∧
            (∑ i : σ, v i * MvPolynomial.eval
              (fun l ↦ if hl : l = k₀ then v k₀ * s else v l * s + w' ⟨l, hl⟩)
              (MvPolynomial.pderiv i F)) ≠ 0) := by
  classical
  let e := F.totalDegree
  have he : 1 ≤ e := totalDegree_pos_of_irreducible hF
  let σ' := {j : σ // j ≠ k₀}
  let R' := MvPolynomial σ' K
  let fwd : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
    MvPolynomial.aeval fun i : σ ↦
      if i = k₀ then MvPolynomial.C (v k₀) * MvPolynomial.X k₀
      else MvPolynomial.C (v i) * MvPolynomial.X k₀ + MvPolynomial.X i
  let bwd : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
    MvPolynomial.aeval fun i : σ ↦
      if i = k₀ then MvPolynomial.C (v k₀)⁻¹ * MvPolynomial.X k₀
      else MvPolynomial.X i - MvPolynomial.C (v i * (v k₀)⁻¹) * MvPolynomial.X k₀
  have hinv₁ : MvPolynomial.C (R := K) (σ := σ) (v k₀) * MvPolynomial.C (v k₀)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hv_k0, map_one]
  have hinv₂ : MvPolynomial.C (R := K) (σ := σ) (v k₀)⁻¹ * MvPolynomial.C (v k₀) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hv_k0, map_one]
  let τ : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
    AlgEquiv.ofAlgHom fwd bwd
      (MvPolynomial.algHom_ext fun i ↦ by
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, fwd, bwd]
        by_cases hi : i = k₀
        · subst hi
          simp only [MvPolynomial.aeval_X, ↓reduceIte, map_mul, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq]
          rw [← mul_assoc, hinv₂, one_mul]
        · simp only [MvPolynomial.aeval_X, hi, ↓reduceIte, map_sub, map_mul, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq]
          linear_combination -(MvPolynomial.C (v i) * MvPolynomial.X k₀) * hinv₂)
      (MvPolynomial.algHom_ext fun i ↦ by
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, fwd, bwd]
        by_cases hi : i = k₀
        · subst hi
          simp only [MvPolynomial.aeval_X, ↓reduceIte, map_mul, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq]
          rw [← mul_assoc, hinv₁, one_mul]
        · simp only [MvPolynomial.aeval_X, hi, ↓reduceIte, map_add, map_mul, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq]
          rw [← mul_assoc, ← map_mul MvPolynomial.C (v i) (v k₀)⁻¹]
          ring)
  let splitEquiv : MvPolynomial σ K ≃ₐ[K] Polynomial R' :=
    (MvPolynomial.renameEquiv K (optionSubtypeEquiv k₀).symm).trans
      (MvPolynomial.optionEquivLeft K σ')
  have hsplit_C : ∀ r : K, splitEquiv (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) :=
    fun r ↦ splitEquiv.commutes r
  have hsplit_Xk0 : splitEquiv (MvPolynomial.X k₀) = Polynomial.X := by
    change MvPolynomial.optionEquivLeft K σ'
      (MvPolynomial.rename (optionSubtypeEquiv k₀).symm (MvPolynomial.X k₀)) = Polynomial.X
    rw [MvPolynomial.rename_X]
    have hnone : (optionSubtypeEquiv k₀).symm k₀ = none := by
      simp [optionSubtypeEquiv]
    rw [hnone, MvPolynomial.optionEquivLeft_X_none]
  have hsplit_Xne : ∀ {j : σ} (hj : j ≠ k₀),
      splitEquiv (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X ⟨j, hj⟩) := by
    intro j hj
    change MvPolynomial.optionEquivLeft K σ'
      (MvPolynomial.rename (optionSubtypeEquiv k₀).symm (MvPolynomial.X j)) =
        Polynomial.C (MvPolynomial.X ⟨j, hj⟩)
    rw [MvPolynomial.rename_X]
    have hsome : (optionSubtypeEquiv k₀).symm j = some ⟨j, hj⟩ := by
      simp [optionSubtypeEquiv, hj]
    rw [hsome, MvPolynomial.optionEquivLeft_X_some]
  let G_T : Polynomial R' := splitEquiv (τ F)
  let H'_T : Polynomial R' := splitEquiv (τ H)
  have hGT_irred : Irreducible G_T :=
    (hF.map τ.toMulEquiv).map splitEquiv.toMulEquiv
  have hGT_ndvd : ¬ G_T ∣ H'_T := by
    rintro ⟨q, hq⟩
    apply hndvd
    refine ⟨τ.symm (splitEquiv.symm q), ?_⟩
    apply τ.injective
    apply splitEquiv.injective
    simpa [G_T, H'_T, map_mul] using hq
  let F_top : MvPolynomial σ K := F.homogeneousComponent e
  have hGT_sum : G_T = ∑ m ∈ F.support,
      Polynomial.C (MvPolynomial.C (F.coeff m)) *
        ∏ i : σ, (if hi : i = k₀ then Polynomial.C (MvPolynomial.C (v k₀)) * Polynomial.X
          else Polynomial.C (MvPolynomial.C (v i)) * Polynomial.X +
            Polynomial.C (MvPolynomial.X ⟨i, hi⟩)) ^ m i := by
    have hF_exp : F = ∑ m ∈ F.support, MvPolynomial.C (F.coeff m) *
        ∏ i : σ, MvPolynomial.X i ^ m i := by
      conv_lhs => rw [F.as_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    conv_lhs =>
      simp only [G_T]
      rw [hF_exp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [map_mul, map_prod, map_pow]
    have hC_m : splitEquiv (τ (MvPolynomial.C (F.coeff m))) =
        Polynomial.C (MvPolynomial.C (F.coeff m)) := by
      rw [← MvPolynomial.algebraMap_eq, τ.commutes (F.coeff m), MvPolynomial.algebraMap_eq,
        hsplit_C]
    rw [hC_m]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    by_cases hi : i = k₀
    · subst hi
      have hτ : τ (MvPolynomial.X i) = MvPolynomial.C (v i) * MvPolynomial.X i := by
        simp [τ, fwd]
      rw [hτ, map_mul, hsplit_Xk0, hsplit_C]
      simp only [↓reduceDIte]
    · have hτ' : τ (MvPolynomial.X i) =
          MvPolynomial.C (v i) * MvPolynomial.X k₀ + MvPolynomial.X i := by
        simp [τ, fwd, hi]
      rw [hτ', map_add, map_mul, hsplit_C, hsplit_Xk0, hsplit_Xne hi]
      simp only [hi, ↓reduceDIte]
  have hmon_deg : ∀ m : σ →₀ ℕ,
      let p_m : Polynomial R' :=
        ∏ i : σ, (if hi : i = k₀ then Polynomial.C (MvPolynomial.C (v k₀)) * Polynomial.X
          else Polynomial.C (MvPolynomial.C (v i)) * Polynomial.X +
            Polynomial.C (MvPolynomial.X ⟨i, hi⟩)) ^ m i
      p_m.natDegree ≤ m.degree ∧
        p_m.coeff m.degree = MvPolynomial.C (∏ i : σ, v i ^ m i) := fun m ↦ by
    have hfac : ∀ i ∈ (Finset.univ : Finset σ),
        ((if hi : i = k₀ then Polynomial.C (MvPolynomial.C (v k₀)) * Polynomial.X
          else Polynomial.C (MvPolynomial.C (v i)) * Polynomial.X +
            Polynomial.C (MvPolynomial.X (R := K) (⟨i, hi⟩ : σ'))) ^ m i).natDegree ≤ m i ∧
        ((if hi : i = k₀ then Polynomial.C (MvPolynomial.C (v k₀)) * Polynomial.X
          else Polynomial.C (MvPolynomial.C (v i)) * Polynomial.X +
            Polynomial.C (MvPolynomial.X (R := K) (⟨i, hi⟩ : σ'))) ^ m i).coeff (m i) =
          MvPolynomial.C (v i ^ m i) := by
      intro i _
      by_cases hi : i = k₀
      · subst hi
        simp only [↓reduceDIte]
        have hlin :
            (Polynomial.C (MvPolynomial.C (v i) : R') * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
        obtain ⟨hd, hc⟩ := linear_pow_natDegree_and_coeff _ (m i) hlin
        refine ⟨hd, ?_⟩
        rw [hc, Polynomial.coeff_C_mul_X]
        simp only [↓reduceIte]
        rw [← map_pow]
      · simp only [hi, ↓reduceDIte]
        have hlin : (Polynomial.C (MvPolynomial.C (v i)) * Polynomial.X +
            Polynomial.C (MvPolynomial.X (R := K) (⟨i, hi⟩ : σ'))).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
          · simp
        obtain ⟨hd, hc⟩ := linear_pow_natDegree_and_coeff _ (m i) hlin
        refine ⟨hd, ?_⟩
        rw [hc, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_succ, add_zero]
        simp only [↓reduceIte]
        rw [← map_pow]
    obtain ⟨hd, hc⟩ := prod_natDegree_and_coeff Finset.univ _ (fun i ↦ m i)
      (fun i ↦ MvPolynomial.C (v i ^ m i)) hfac
    have hdeg_sum : (∑ i : σ, m i) = m.degree := by
      change _ = m.sum fun _ k ↦ k
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    rw [hdeg_sum] at hd hc
    refine ⟨hd, hc.trans ?_⟩
    rw [map_prod]
  have hGT_coeff : ∀ k : ℕ, e ≤ k →
      G_T.coeff k = if k = e then MvPolynomial.C (MvPolynomial.eval v F_top) else 0 := by
    intro k hk
    rw [hGT_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    split_ifs with hke
    · subst hke
      have hFtop_eval : MvPolynomial.eval v F_top =
          ∑ m ∈ F.support,
            if m.degree = e then F.coeff m * ∏ i : σ, v i ^ m i else 0 := by
        have h1 : MvPolynomial.eval v (∑ m ∈ F.support, MvPolynomial.monomial m (F_top.coeff m)) =
            ∑ m ∈ F.support, F_top.coeff m * ∏ i : σ, v i ^ m i := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        have h2 : ∑ m ∈ F_top.support, MvPolynomial.monomial m (F_top.coeff m) =
            ∑ m ∈ F.support, MvPolynomial.monomial m (F_top.coeff m) :=
          Finset.sum_subset (fun m hm ↦ by
            have hcm := MvPolynomial.mem_support_iff.mp hm
            rw [MvPolynomial.coeff_homogeneousComponent] at hcm
            split_ifs at hcm with h
            · exact MvPolynomial.mem_support_iff.mpr hcm
            · exact absurd rfl hcm)
            (fun m _ hnot ↦ by rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero])
        rw [← h2, ← F_top.as_sum] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [MvPolynomial.coeff_homogeneousComponent]
        split_ifs <;> simp
      rw [hFtop_eval, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Polynomial.coeff_C_mul]
      have hm_le : m.degree ≤ e := MvPolynomial.le_totalDegree hm
      obtain ⟨hdeg, htop⟩ := hmon_deg m
      split_ifs with hme
      · rw [← hme, htop, ← map_mul]
      · rw [MvPolynomial.C_0,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)), mul_zero]
    · refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Polynomial.coeff_C_mul]
      have hm_le : m.degree ≤ e := MvPolynomial.le_totalDegree hm
      obtain ⟨hdeg, _⟩ := hmon_deg m
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)), mul_zero]
  have hGT_deg : G_T.natDegree = e := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hGT_coeff k (le_of_lt hk)]
      simp [ne_of_gt hk]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hGT_coeff e le_rfl]
      simp only [↓reduceIte]
      exact fun h0 ↦ hv_top (MvPolynomial.C_injective σ' K (h0.trans (map_zero _).symm))
  have hGT_lead : G_T.leadingCoeff = MvPolynomial.C (MvPolynomial.eval v F_top) := by
    rw [Polynomial.leadingCoeff, hGT_deg, hGT_coeff e le_rfl]
    simp
  have hGT_prim : G_T.IsPrimitive := by
    intro r hr
    rcases hr with ⟨q, hq⟩
    have h1 : r ∣ G_T.leadingCoeff := ⟨q.coeff G_T.natDegree, by
      rw [Polynomial.leadingCoeff, hq, Polynomial.coeff_C_mul]⟩
    rw [hGT_lead] at h1
    exact isUnit_of_dvd_unit h1 (IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hv_top))
  let K2 := FractionRing R'
  let GT_K : Polynomial K2 := G_T.map (algebraMap R' K2)
  let HT_K : Polynomial K2 := H'_T.map (algebraMap R' K2)
  have hGTK_irred : Irreducible GT_K :=
    (hGT_prim.irreducible_iff_irreducible_map_fraction_map (K := K2)).mp hGT_irred
  have hGTK_deg : GT_K.natDegree = e := by
    rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R' K2), hGT_deg]
  have hGTK_der_ne : GT_K.derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial K2 ↦ p.coeff (e - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, ← Nat.cast_add_one,
      show e - 1 + 1 = e by omega, ← hGTK_deg] at hc
    have hlead_ne : GT_K.coeff GT_K.natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hGTK_irred.ne_zero
    have he_ne : ((GT_K.natDegree : ℕ) : K2) ≠ 0 := by
      rw [hGTK_deg]; exact Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hlead_ne he_ne hc
  have hcop_der : IsCoprime GT_K GT_K.derivative := by
    rcases hGTK_irred.isCoprime_or_dvd GT_K.derivative with hcop | hdvd
    · exact hcop
    · have hle := Polynomial.natDegree_le_of_dvd hdvd hGTK_der_ne
      have hlt : GT_K.derivative.natDegree < GT_K.natDegree :=
        Polynomial.natDegree_derivative_lt (by rw [hGTK_deg]; omega)
      omega
  have hcop_H : IsCoprime GT_K HT_K := by
    rcases hGTK_irred.isCoprime_or_dvd HT_K with hcop | hdvd
    · exact hcop
    · exact absurd ((hGT_prim.dvd_iff_fraction_map_dvd_fraction_map (K := K2)).mpr hdvd) hGT_ndvd
  have hder_map : G_T.derivative.map (algebraMap R' K2) = GT_K.derivative :=
    (Polynomial.derivative_map G_T (algebraMap R' K2)).symm
  obtain ⟨Δ₁, U₁, V₁, hΔ₁_ne, hBez₁⟩ := clear_bezout_denom (hder_map.symm ▸ hcop_der)
  obtain ⟨Δ₂, U₂, V₂, hΔ₂_ne, hBez₂⟩ := clear_bezout_denom hcop_H
  refine ⟨Δ₁ * Δ₂, mul_ne_zero hΔ₁_ne hΔ₂_ne, fun w' hΔ_ne ↦ ?_⟩
  rw [map_mul] at hΔ_ne
  have hΔ₁_w : MvPolynomial.eval w' Δ₁ ≠ 0 := left_ne_zero_of_mul hΔ_ne
  have hΔ₂_w : MvPolynomial.eval w' Δ₂ ≠ 0 := right_ne_zero_of_mul hΔ_ne
  let ev_w : R' →+* K := MvPolynomial.eval₂Hom (RingHom.id K) w'
  let g_T : Polynomial K := G_T.map ev_w
  let h'_T : Polynomial K := H'_T.map ev_w
  have hgT_deg : g_T.natDegree = e := by
    dsimp only [g_T]
    rw [(Polynomial.natDegree_map_eq_iff (f := ev_w) (p := G_T)).mpr
      (Or.inl (by
        rw [hGT_lead]
        change MvPolynomial.eval₂Hom (RingHom.id K) w'
          (MvPolynomial.C (MvPolynomial.eval v F_top)) ≠ 0
        rw [MvPolynomial.eval₂Hom_C]
        exact hv_top)), hGT_deg]
  have hgT_sep : g_T.Separable := by
    have hm := congrArg (Polynomial.map ev_w) hBez₁
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hm
    rw [← Polynomial.derivative_map] at hm
    have hΔ₁_ev : ev_w Δ₁ ≠ 0 := hΔ₁_w
    refine ⟨Polynomial.C (ev_w Δ₁)⁻¹ * U₁.map ev_w,
      Polynomial.C (ev_w Δ₁)⁻¹ * V₁.map ev_w, ?_⟩
    calc
      Polynomial.C (ev_w Δ₁)⁻¹ * U₁.map ev_w * g_T +
        Polynomial.C (ev_w Δ₁)⁻¹ * V₁.map ev_w * g_T.derivative
        = Polynomial.C (ev_w Δ₁)⁻¹ *
            (U₁.map ev_w * g_T + V₁.map ev_w * g_T.derivative) := by ring
      _ = Polynomial.C (ev_w Δ₁)⁻¹ * Polynomial.C (ev_w Δ₁) := by rw [hm]
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hΔ₁_ev, Polynomial.C_1]
  have heval_compat : ∀ (P : MvPolynomial σ K) (s : K),
      ((splitEquiv (τ P)).map ev_w).eval s =
        MvPolynomial.eval
          (fun i ↦ if hi : i = k₀ then v k₀ * s else v i * s + w' ⟨i, hi⟩) P := by
    intro P s
    have hev_C : ∀ r : K, ev_w (MvPolynomial.C r) = r := fun r ↦ by
      change (MvPolynomial.eval₂Hom (RingHom.id K) w') (MvPolynomial.C r) = r
      rw [MvPolynomial.eval₂Hom_C, RingHom.id_apply]
    have hev_X : ∀ j : σ', ev_w (MvPolynomial.X j) = w' j := fun j ↦ by
      change (MvPolynomial.eval₂Hom (RingHom.id K) w') (MvPolynomial.X j) = w' j
      rw [MvPolynomial.eval₂Hom_X']
    let lhs : MvPolynomial σ K →+* K :=
      (Polynomial.evalRingHom s).comp
        ((Polynomial.mapRingHom ev_w).comp
          ((splitEquiv.toAlgHom.comp τ.toAlgHom).toRingHom))
    have hhom : lhs = MvPolynomial.eval₂Hom (RingHom.id K)
        (fun i ↦ if hi : i = k₀ then v k₀ * s else v i * s + w' ⟨i, hi⟩) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [lhs, RingHom.comp_apply, Polynomial.coe_evalRingHom,
          Polynomial.coe_mapRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
          MvPolynomial.eval₂Hom_C, RingHom.id_apply]
        have hτC : τ (MvPolynomial.C r) = MvPolynomial.C r := τ.commutes r
        rw [hτC, hsplit_C, Polynomial.map_C, Polynomial.eval_C,
          MvPolynomial.eval₂Hom_C, RingHom.id_apply]
      · intro i
        simp only [lhs, RingHom.comp_apply, Polynomial.coe_evalRingHom,
          Polynomial.coe_mapRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
          MvPolynomial.eval₂Hom_X']
        by_cases hi : i = k₀
        · subst hi
          have hτ : τ (MvPolynomial.X i) = MvPolynomial.C (v i) * MvPolynomial.X i := by
            simp [τ, fwd]
          rw [hτ, map_mul, hsplit_C, hsplit_Xk0, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hev_C]
          simp only [↓reduceDIte]
        · have hτ : τ (MvPolynomial.X i) =
              MvPolynomial.C (v i) * MvPolynomial.X k₀ + MvPolynomial.X i := by
            simp [τ, fwd, hi]
          rw [hτ, map_add, map_mul, hsplit_C, hsplit_Xk0, hsplit_Xne hi,
            Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
            Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_C, hev_C, hev_X]
          simp only [hi, ↓reduceDIte]
    exact RingHom.congr_fun hhom P
  have hgT_ne : g_T ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hgT_deg
    omega
  refine ⟨g_T.roots.toFinset, ?_, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hgT_sep),
      IsAlgClosed.card_roots_eq_natDegree, hgT_deg]
  · rw [← heval_compat F s, Multiset.mem_toFinset, Polynomial.mem_roots hgT_ne,
      Polynomial.IsRoot.def]
  · have hgs0 : g_T.eval s = 0 :=
      (Polynomial.mem_roots hgT_ne).mp (Multiset.mem_toFinset.mp hs)
    refine ⟨?_, ?_⟩
    · rw [← heval_compat H s]
      intro hh0
      have hm := congrArg (fun p ↦ (Polynomial.map ev_w p).eval s) hBez₂
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C] at hm
      change (U₂.map ev_w).eval s * g_T.eval s +
        (V₂.map ev_w).eval s * h'_T.eval s = ev_w Δ₂ at hm
      rw [hgs0, hh0, mul_zero, mul_zero, add_zero] at hm
      exact hΔ₂_w hm.symm
    · have hder_ne : g_T.derivative.eval s ≠ 0 := by
        intro hder0
        have hcop_s : IsCoprime g_T g_T.derivative := hgT_sep
        rcases hcop_s with ⟨a, b, hab⟩
        have hev := congrArg (fun p : Polynomial K ↦ p.eval s) hab
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
          hgs0, hder0, mul_zero, add_zero] at hev
        exact zero_ne_one hev
      let u : σ → Polynomial K := fun i ↦
        if hi : i = k₀ then Polynomial.C (v k₀) * Polynomial.X
        else Polynomial.C (v i) * Polynomial.X + Polynomial.C (w' ⟨i, hi⟩)
      have hg_aeval : g_T = MvPolynomial.aeval u F := by
        apply Polynomial.funext
        intro x
        rw [heval_compat F x]
        have hev_u : (MvPolynomial.aeval u F).eval x =
            MvPolynomial.eval
              (fun i ↦ if hi : i = k₀ then v k₀ * x else v i * x + w' ⟨i, hi⟩) F := by
          have hhom : (Polynomial.evalRingHom x).comp (MvPolynomial.aeval u).toRingHom =
              MvPolynomial.eval₂Hom (RingHom.id K)
                (fun i ↦ if hi : i = k₀ then v k₀ * x else v i * x + w' ⟨i, hi⟩) := by
            apply MvPolynomial.ringHom_ext
            · intro r; simp
            · intro i
              by_cases hi : i = k₀ <;> simp [u, hi]
          exact RingHom.congr_fun hhom F
        exact hev_u.symm
      rw [hg_aeval, derivative_aeval_polynomial, ← Polynomial.coe_evalRingHom, map_sum] at hder_ne
      simp only [Polynomial.coe_evalRingHom] at hder_ne
      have hsum_eq :
          ∑ i : σ, ((u i).derivative * MvPolynomial.aeval u (MvPolynomial.pderiv i F)).eval s =
          ∑ i : σ, v i * MvPolynomial.eval
            (fun l ↦ if hl : l = k₀ then v k₀ * s else v l * s + w' ⟨l, hl⟩)
            (MvPolynomial.pderiv i F) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.eval_mul]
        congr 1
        · by_cases hi : i = k₀
          · subst hi; simp [u]
          · simp [u, hi]
        · have hhom : (Polynomial.evalRingHom s).comp (MvPolynomial.aeval u).toRingHom =
              MvPolynomial.eval₂Hom (RingHom.id K)
                (fun l ↦ if hl : l = k₀ then v k₀ * s else v l * s + w' ⟨l, hl⟩) := by
            apply MvPolynomial.ringHom_ext
            · intro r; simp
            · intro l
              by_cases hl : l = k₀ <;> simp [u, hl]
          exact RingHom.congr_fun hhom (MvPolynomial.pderiv i F)
      rwa [← hsum_eq]

/-- **Generic transverse linear slice for a non-asymptotic direction**: over an algebraically
closed field `K` of characteristic zero and a finite index type `σ`, given an irreducible
polynomial `F`, a polynomial `H` not divisible by `F`, and a direction `v : σ → K` avoiding the
asymptotic cone (`eval v (F.homogeneousComponent F.totalDegree) ≠ 0`), there exists a nonzero
polynomial `Δ : MvPolynomial σ K` such that for every basepoint `w` with `eval w Δ ≠ 0`, the line
`t ↦ fun j ↦ v j * t + w j` meets `V(F)` transversely at `F.totalDegree` distinct smooth points
avoiding `V(H)`. -/
theorem exists_linear_slice_of_homogeneousComponent_ne_zero
    {K : Type u} {σ : Type v} [Field K] [IsAlgClosed K] [CharZero K]
    [Fintype σ]
    {F H : MvPolynomial σ K} (hF : Irreducible F) (hndvd : ¬ F ∣ H)
    {v : σ → K} (hv : MvPolynomial.eval v (F.homogeneousComponent F.totalDegree) ≠ 0) :
    ∃ Δ : MvPolynomial σ K, Δ ≠ 0 ∧
      ∀ w : σ → K, MvPolynomial.eval w Δ ≠ 0 →
        ∃ R : Finset K, R.card = F.totalDegree ∧
          (∀ t : K, MvPolynomial.eval (fun j ↦ v j * t + w j) F = 0 ↔ t ∈ R) ∧
          (∀ t ∈ R,
            MvPolynomial.eval (fun j ↦ v j * t + w j) H ≠ 0 ∧
            (∑ j : σ, v j * MvPolynomial.eval (fun i ↦ v i * t + w i)
              (MvPolynomial.pderiv j F)) ≠ 0) := by
  classical
  have he : 1 ≤ F.totalDegree := totalDegree_pos_of_irreducible hF
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hv
    rw [h0]
    exact eval_zero_homogeneousComponent_eq_zero (by omega)
  obtain ⟨k₀, hv_k0⟩ : ∃ k₀ : σ, v k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  obtain ⟨Δ₀, hΔ₀_ne, hΔ₀_slice⟩ := exists_axis_slice_core hF hndvd k₀ hv_k0 hv
  let σ' := {j : σ // j ≠ k₀}
  let bwd : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
    MvPolynomial.aeval fun i : σ ↦
      if i = k₀ then MvPolynomial.C (v k₀)⁻¹ * MvPolynomial.X k₀
      else MvPolynomial.X i - MvPolynomial.C (v i * (v k₀)⁻¹) * MvPolynomial.X k₀
  let fwd : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
    MvPolynomial.aeval fun i : σ ↦
      if i = k₀ then MvPolynomial.C (v k₀) * MvPolynomial.X k₀
      else MvPolynomial.C (v i) * MvPolynomial.X k₀ + MvPolynomial.X i
  have hinv₁ : MvPolynomial.C (R := K) (σ := σ) (v k₀) * MvPolynomial.C (v k₀)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hv_k0, map_one]
  have hinv₂ : MvPolynomial.C (R := K) (σ := σ) (v k₀)⁻¹ * MvPolynomial.C (v k₀) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hv_k0, map_one]
  let τinv : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
    AlgEquiv.ofAlgHom bwd fwd
      (MvPolynomial.algHom_ext fun i ↦ by
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, fwd, bwd]
        by_cases hi : i = k₀
        · subst hi
          simp only [MvPolynomial.aeval_X, ↓reduceIte, map_mul, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq]
          rw [← mul_assoc, hinv₁, one_mul]
        · simp only [MvPolynomial.aeval_X, hi, ↓reduceIte, map_add, map_mul, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq]
          rw [← mul_assoc, ← map_mul MvPolynomial.C (v i) (v k₀)⁻¹]
          ring)
      (MvPolynomial.algHom_ext fun i ↦ by
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, fwd, bwd]
        by_cases hi : i = k₀
        · subst hi
          simp only [MvPolynomial.aeval_X, ↓reduceIte, map_mul, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq]
          rw [← mul_assoc, hinv₂, one_mul]
        · simp only [MvPolynomial.aeval_X, hi, ↓reduceIte, map_sub, map_mul, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq]
          linear_combination -(MvPolynomial.C (v i) * MvPolynomial.X k₀) * hinv₂)
  let Δ : MvPolynomial σ K := τinv (MvPolynomial.rename Subtype.val Δ₀)
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    apply hΔ₀_ne
    apply MvPolynomial.rename_injective Subtype.val Subtype.coe_injective
    exact τinv.injective (by simpa [Δ] using h0)
  refine ⟨Δ, hΔ_ne, fun w hΔ_w ↦ ?_⟩
  let cShift : K := w k₀ * (v k₀)⁻¹
  let w' : σ' → K := fun j ↦ w j.val - cShift * v j.val
  have hΔ_eval : MvPolynomial.eval w Δ = MvPolynomial.eval w' Δ₀ := by
    have hhom :
        (MvPolynomial.eval₂Hom (RingHom.id K) w).comp
            ((τinv.toAlgHom.comp (MvPolynomial.rename (R := K) Subtype.val)).toRingHom) =
          MvPolynomial.eval₂Hom (RingHom.id K) w' := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
          MvPolynomial.eval₂Hom_C, RingHom.id_apply]
        have hren : MvPolynomial.rename (R := K) (Subtype.val : σ' → σ) (MvPolynomial.C r) =
            (MvPolynomial.C r : MvPolynomial σ K) := MvPolynomial.rename_C _ r
        rw [hren, ← MvPolynomial.algebraMap_eq, τinv.commutes r, MvPolynomial.algebraMap_eq,
          MvPolynomial.eval₂Hom_C, RingHom.id_apply]
      · intro j
        have hj : j.val ≠ k₀ := j.property
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
          MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']
        have hτ : τinv (MvPolynomial.X j.val) =
            MvPolynomial.X j.val - MvPolynomial.C (v j.val * (v k₀)⁻¹) * MvPolynomial.X k₀ := by
          simp [τinv, bwd, hj]
        rw [hτ]
        simp only [map_sub, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
          RingHom.id_apply]
        dsimp only [w', cShift]
        ring
    exact RingHom.congr_fun hhom Δ₀
  have hΔ₀_w : MvPolynomial.eval w' Δ₀ ≠ 0 := hΔ_eval ▸ hΔ_w
  obtain ⟨R₀, hR₀_card, hR₀_iff, hR₀_spec⟩ := hΔ₀_slice w' hΔ₀_w
  have hline_eq : ∀ (t : K) (i : σ),
      (if hi : i = k₀ then v k₀ * (t + cShift) else v i * (t + cShift) + w' ⟨i, hi⟩) =
        v i * t + w i := fun t i ↦ by
    by_cases hi : i = k₀
    · subst hi
      simp only [↓reduceDIte, cShift]
      field_simp
    · simp only [hi, ↓reduceDIte, w', cShift]
      ring
  have hline_fun : ∀ t : K,
      (fun i : σ ↦ if hi : i = k₀ then v k₀ * (t + cShift)
        else v i * (t + cShift) + w' ⟨i, hi⟩) =
        fun i : σ ↦ v i * t + w i := fun t ↦ funext (hline_eq t)
  refine ⟨R₀.image (fun s ↦ s - cShift), ?_, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b hab ↦ by linear_combination hab), hR₀_card]
  · rw [← hline_fun t, hR₀_iff (t + cShift), Finset.mem_image]
    constructor
    · intro ht_mem
      exact ⟨t + cShift, ht_mem, add_sub_cancel_right t cShift⟩
    · rintro ⟨s, hs, rfl⟩
      simpa [sub_add_cancel] using hs
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    have hsp := hR₀_spec s hs
    have hshift : s - cShift + cShift = s := sub_add_cancel s cShift
    simpa only [← hline_fun (s - cShift), hshift] using hsp

/-- **Axis-parameterized generic linear slice**: given `F, H : MvPolynomial σ K` over an
algebraically closed characteristic-zero field `K` (`Irreducible F`, `¬ F ∣ H`), a coordinate
`k₀ : σ`, and a slope tuple `a : {j : σ // j ≠ k₀} → K` with
`eval a (leadingSlicePoly F k₀) ≠ 0`, there exists a nonzero intercept discriminant
`Δ : MvPolynomial {j : σ // j ≠ k₀} K` such that whenever `eval c Δ ≠ 0`, `axisLine k₀ a c`
meets `V(F)` transversely at `F.totalDegree` distinct smooth points avoiding `V(H)`. -/
theorem exists_linear_slice_along_axis
    {K : Type u} {σ : Type v} [Field K] [IsAlgClosed K] [CharZero K]
    [Fintype σ] [DecidableEq σ]
    {F H : MvPolynomial σ K} (hF : Irreducible F) (hndvd : ¬ F ∣ H)
    (k₀ : σ) {a : {j : σ // j ≠ k₀} → K}
    (ha : MvPolynomial.eval a (leadingSlicePoly F k₀) ≠ 0) :
    ∃ Δ : MvPolynomial {j : σ // j ≠ k₀} K, Δ ≠ 0 ∧
      ∀ c : {j : σ // j ≠ k₀} → K, MvPolynomial.eval c Δ ≠ 0 →
        ∃ R : Finset K, R.card = F.totalDegree ∧
          (∀ t : K, MvPolynomial.eval (axisLine k₀ a c t) F = 0 ↔ t ∈ R) ∧
          (∀ t ∈ R,
            MvPolynomial.eval (axisLine k₀ a c t) H ≠ 0 ∧
            (MvPolynomial.eval (axisLine k₀ a c t) (MvPolynomial.pderiv k₀ F) +
              ∑ j : {j : σ // j ≠ k₀}, a j *
                MvPolynomial.eval (axisLine k₀ a c t) (MvPolynomial.pderiv j.val F)) ≠ 0) := by
  classical
  let v : σ → K := fun j ↦ if hj : j = k₀ then 1 else a ⟨j, hj⟩
  have hv_k0 : v k₀ ≠ 0 := by simp [v]
  have hv_top : MvPolynomial.eval v (F.homogeneousComponent F.totalDegree) ≠ 0 := by
    simpa [v, eval_leadingSlicePoly] using ha
  obtain ⟨Δ, hΔ_ne, hΔ_slice⟩ := exists_axis_slice_core hF hndvd k₀ hv_k0 hv_top
  refine ⟨Δ, hΔ_ne, fun c hc ↦ ?_⟩
  obtain ⟨R, hR_card, hR_iff, hR_spec⟩ := hΔ_slice c hc
  have hline : ∀ t : K,
      (fun i : σ ↦ if hi : i = k₀ then v k₀ * t else v i * t + c ⟨i, hi⟩) =
        axisLine k₀ a c t := fun t ↦ by
    ext i
    by_cases hi : i = k₀
    · subst hi; simp [v, axisLine]
    · simp [v, hi, axisLine]
  refine ⟨R, hR_card, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [← hline t]; exact hR_iff t
  · obtain ⟨hH, hder⟩ := hR_spec t ht
    refine ⟨by rwa [← hline t], ?_⟩
    rw [← hline t]
    have hsum_split :
        (∑ i : σ, v i * MvPolynomial.eval
          (fun l ↦ if hl : l = k₀ then v k₀ * t else v l * t + c ⟨l, hl⟩)
          (MvPolynomial.pderiv i F)) =
        MvPolynomial.eval
          (fun l ↦ if hl : l = k₀ then v k₀ * t else v l * t + c ⟨l, hl⟩)
          (MvPolynomial.pderiv k₀ F) +
        ∑ j : {j : σ // j ≠ k₀}, a j *
          MvPolynomial.eval
            (fun l ↦ if hl : l = k₀ then v k₀ * t else v l * t + c ⟨l, hl⟩)
            (MvPolynomial.pderiv j.val F) := by
      rw [← Fintype.sum_equiv (optionSubtypeEquiv k₀)
        (fun x ↦ match x with
          | none => MvPolynomial.eval
              (fun l ↦ if hl : l = k₀ then v k₀ * t else v l * t + c ⟨l, hl⟩)
              (MvPolynomial.pderiv k₀ F)
          | some j => a j * MvPolynomial.eval
              (fun l ↦ if hl : l = k₀ then v k₀ * t else v l * t + c ⟨l, hl⟩)
              (MvPolynomial.pderiv j.val F))
        (fun i ↦ v i * MvPolynomial.eval
          (fun l ↦ if hl : l = k₀ then v k₀ * t else v l * t + c ⟨l, hl⟩)
          (MvPolynomial.pderiv i F))]
      · simp [Fintype.sum_option]
      · intro x
        cases x with
        | none =>
          have hk : (optionSubtypeEquiv k₀) none = k₀ := rfl
          change MvPolynomial.eval _ (MvPolynomial.pderiv k₀ F) =
            v ((optionSubtypeEquiv k₀) none) *
              MvPolynomial.eval _ (MvPolynomial.pderiv ((optionSubtypeEquiv k₀) none) F)
          rw [hk]
          simp [v]
        | some j =>
          have hj : (optionSubtypeEquiv k₀) (some j) = j.val := rfl
          change a j * MvPolynomial.eval _ (MvPolynomial.pderiv j.val F) =
            v ((optionSubtypeEquiv k₀) (some j)) *
              MvPolynomial.eval _ (MvPolynomial.pderiv ((optionSubtypeEquiv k₀) (some j)) F)
          rw [hj]
          simp [v, j.property]
    rwa [← hsum_split]

/-- **Axis-parameterized generic linear slice with slope avoidance**: given irreducible `F`,
`¬ F ∣ H`, a coordinate `k₀ : σ`, and finite coordinate-wise slope avoidance sets
`bad : {j : σ // j ≠ k₀} → Finset K`, there exist a slope vector `a` avoiding `bad` everywhere
and a nonzero intercept polynomial `Δ` satisfying the conclusion of
`exists_linear_slice_along_axis`. -/
theorem exists_linear_slice_along_axis_notMem
    {K : Type u} {σ : Type v} [Field K] [IsAlgClosed K] [CharZero K]
    [Fintype σ] [DecidableEq σ]
    (F H : MvPolynomial σ K) (hF : Irreducible F) (hndvd : ¬ F ∣ H)
    (k₀ : σ) (bad : {j : σ // j ≠ k₀} → Finset K) :
    ∃ (a : {j : σ // j ≠ k₀} → K) (Δ : MvPolynomial {j : σ // j ≠ k₀} K),
      (∀ j, a j ∉ bad j) ∧ Δ ≠ 0 ∧
      ∀ c : {j : σ // j ≠ k₀} → K, MvPolynomial.eval c Δ ≠ 0 →
        ∃ R : Finset K, R.card = F.totalDegree ∧
          (∀ t : K, MvPolynomial.eval (axisLine k₀ a c t) F = 0 ↔ t ∈ R) ∧
          (∀ t ∈ R,
            MvPolynomial.eval (axisLine k₀ a c t) H ≠ 0 ∧
            (MvPolynomial.eval (axisLine k₀ a c t) (MvPolynomial.pderiv k₀ F) +
              ∑ j : {j : σ // j ≠ k₀}, a j *
                MvPolynomial.eval (axisLine k₀ a c t) (MvPolynomial.pderiv j.val F)) ≠ 0) := by
  have hP_ne : leadingSlicePoly F k₀ ≠ 0 := leadingSlicePoly_ne_zero hF.ne_zero k₀
  obtain ⟨a, ha_bad, ha_eval⟩ := exists_eval_ne_zero_notMem (leadingSlicePoly F k₀) hP_ne bad
  obtain ⟨Δ, hΔ_ne, hΔ_slice⟩ := exists_linear_slice_along_axis hF hndvd k₀ ha_eval
  exact ⟨a, Δ, ha_bad, hΔ_ne, hΔ_slice⟩

/-- **Existence of a transverse generic linear slice**: over an algebraically closed field `K` of
characteristic zero, given irreducible `F : MvPolynomial σ K` and `H` not divisible by `F`, there
exist a nonzero direction `v : σ → K` and a nonzero polynomial `Δ : MvPolynomial σ K` such that for
every `w : σ → K` with `eval w Δ ≠ 0`, the line `t ↦ fun j ↦ v j * t + w j` meets `V(F)`
transversely in `F.totalDegree` distinct smooth points avoiding `V(H)`. -/
theorem exists_linear_slice
    {K : Type u} {σ : Type v} [Field K] [IsAlgClosed K] [CharZero K]
    [Fintype σ]
    (F H : MvPolynomial σ K) (hF : Irreducible F) (hndvd : ¬ F ∣ H) :
    ∃ (v : σ → K) (Δ : MvPolynomial σ K),
      v ≠ 0 ∧ Δ ≠ 0 ∧
      ∀ w : σ → K, MvPolynomial.eval w Δ ≠ 0 →
        ∃ R : Finset K, R.card = F.totalDegree ∧
          (∀ t : K, MvPolynomial.eval (fun j ↦ v j * t + w j) F = 0 ↔ t ∈ R) ∧
          (∀ t ∈ R,
            MvPolynomial.eval (fun j ↦ v j * t + w j) H ≠ 0 ∧
            (∑ j : σ, v j * MvPolynomial.eval (fun i ↦ v i * t + w i)
              (MvPolynomial.pderiv j F)) ≠ 0 ∧
            (∃ j : σ, MvPolynomial.eval (fun i ↦ v i * t + w i)
              (MvPolynomial.pderiv j F) ≠ 0)) := by
  classical
  have hF_top_ne : F.homogeneousComponent F.totalDegree ≠ 0 :=
    homogeneousComponent_totalDegree_ne_zero hF.ne_zero
  obtain ⟨v, _, hv⟩ :=
    exists_eval_ne_zero_notMem (F.homogeneousComponent F.totalDegree) hF_top_ne (fun _ ↦ ∅)
  have he : 1 ≤ F.totalDegree := totalDegree_pos_of_irreducible hF
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hv
    rw [h0]
    exact eval_zero_homogeneousComponent_eq_zero (by omega)
  obtain ⟨Δ, hΔ_ne, hΔ_slice⟩ :=
    exists_linear_slice_of_homogeneousComponent_ne_zero hF hndvd hv
  refine ⟨v, Δ, hv_ne, hΔ_ne, fun w hw ↦ ?_⟩
  obtain ⟨R, hR_card, hR_iff, hR_spec⟩ := hΔ_slice w hw
  refine ⟨R, hR_card, hR_iff, fun t ht ↦ ?_⟩
  obtain ⟨hH, hder⟩ := hR_spec t ht
  refine ⟨hH, hder, ?_⟩
  by_contra hall
  push Not at hall
  apply hder
  exact Finset.sum_eq_zero fun j _ ↦ by simp [hall j]

/-! ### 4. Non-vacuity and sharpness sanity checks -/

section Witnesses

/-- Non-vacuity witness: the irreducible quadratic `X₀² - X₁` avoids `X₀` and admits a transverse
line slice of cardinality `F.totalDegree` over any algebraically closed field of characteristic
zero. -/
example {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] :
    ∃ (v : Fin 2 → K) (Δ : MvPolynomial (Fin 2) K),
      v ≠ 0 ∧ Δ ≠ 0 ∧
      ∀ w : Fin 2 → K, MvPolynomial.eval w Δ ≠ 0 →
        ∃ R : Finset K,
          R.card = (MvPolynomial.X 0 ^ 2 - MvPolynomial.X (1 : Fin 2) :
            MvPolynomial (Fin 2) K).totalDegree ∧
          (∀ t : K, MvPolynomial.eval (fun j ↦ v j * t + w j)
            (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) = 0 ↔ t ∈ R) ∧
          (∀ t ∈ R,
            MvPolynomial.eval (fun j ↦ v j * t + w j) (MvPolynomial.X 0) ≠ 0 ∧
            (∑ j : Fin 2, v j * MvPolynomial.eval (fun i ↦ v i * t + w i)
              (MvPolynomial.pderiv j (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1))) ≠ 0 ∧
            (∃ j : Fin 2, MvPolynomial.eval (fun i ↦ v i * t + w i)
              (MvPolynomial.pderiv j (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1)) ≠ 0)) := by
  let F : MvPolynomial (Fin 2) K := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1
  let e : MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 1) K) :=
    (MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)).trans (MvPolynomial.finSuccEquiv K 1)
  let c₀ : MvPolynomial (Fin 1) K := MvPolynomial.X 0 ^ 2
  have heF : e F = -(Polynomial.X - Polynomial.C c₀) := by
    have hX0 : e (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
      change MvPolynomial.finSuccEquiv K 1
        (MvPolynomial.rename (Equiv.swap 0 1) (MvPolynomial.X 0)) = _
      rw [MvPolynomial.rename_X, show Equiv.swap (0 : Fin 2) 1 0 = Fin.succ 0 by decide,
        MvPolynomial.finSuccEquiv_X_succ]
    have hX1 : e (MvPolynomial.X 1) = Polynomial.X := by
      change MvPolynomial.finSuccEquiv K 1
        (MvPolynomial.rename (Equiv.swap 0 1) (MvPolynomial.X 1)) = _
      rw [MvPolynomial.rename_X, show Equiv.swap (0 : Fin 2) 1 1 = 0 by decide,
        MvPolynomial.finSuccEquiv_X_zero]
    change e (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) = _
    rw [map_sub, map_pow, hX0, hX1, ← map_pow]
    ring
  have hirr_lin : Irreducible (Polynomial.X - Polynomial.C c₀) := by
    have hmon : (Polynomial.X - Polynomial.C c₀).Monic := Polynomial.monic_X_sub_C c₀
    have hdeg1 : (Polynomial.X - Polynomial.C c₀).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C c₀
    refine ⟨by intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
    intro p q hpq
    have hp0 : p ≠ 0 := fun h ↦ by
      rw [h, zero_mul] at hpq
      exact hmon.ne_zero hpq
    have hq0 : q ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hpq
      exact hmon.ne_zero hpq
    have hdeg : p.natDegree + q.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg1]
    have hlead : p.leadingCoeff * q.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hpq, hmon.leadingCoeff]
    rcases Nat.eq_zero_or_pos p.natDegree with hpz | hpp
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hpz]
      have hu : IsUnit (p.coeff 0) := by
        change p.coeff p.natDegree * q.leadingCoeff = 1 at hlead
        rw [hpz] at hlead
        exact isUnit_iff_exists_inv.mpr ⟨q.leadingCoeff, hlead⟩
      exact hu.map Polynomial.C
    · right
      have hqz : q.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hqz]
      have hu : IsUnit (q.coeff 0) := by
        change p.leadingCoeff * q.coeff q.natDegree = 1 at hlead
        rw [hqz, mul_comm] at hlead
        exact isUnit_iff_exists_inv.mpr ⟨p.leadingCoeff, hlead⟩
      exact hu.map Polynomial.C
  have hF_irred : Irreducible F := by
    have hirr_neg : Irreducible (-(Polynomial.X - Polynomial.C c₀)) := by
      refine ⟨fun hu ↦ hirr_lin.not_isUnit (by simpa using hu.neg), fun a b hab ↦ ?_⟩
      have hab' : Polynomial.X - Polynomial.C c₀ = (-a) * b := by
        rw [← neg_neg (Polynomial.X - Polynomial.C c₀), hab]
        ring
      rcases hirr_lin.isUnit_or_isUnit hab' with ha | hb
      · exact Or.inl (by simpa using ha.neg)
      · exact Or.inr hb
    rw [← heF] at hirr_neg
    have hmapped : Irreducible (e.symm (e F)) := hirr_neg.map e.symm.toMulEquiv
    rwa [e.symm_apply_apply F] at hmapped
  have hndvd : ¬ F ∣ MvPolynomial.X 0 := by
    rintro ⟨q, hq⟩
    have hev := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → K)) hq
    simp [F] at hev
  exact exists_linear_slice F (MvPolynomial.X 0) hF_irred hndvd

/-- Sharpness witness: for `F = X₀² - X₁`, the asymptotic direction `v = ![0, 1]` vanishes on the
top homogeneous component `F_{(2)} = X₀²`, and for every basepoint `w` the line `t ↦ v * t + w`
meets `V(F)` in only `1 < F.totalDegree = 2` point. -/
example {K : Type*} [Field K] (w : Fin 2 → K) :
    let F : MvPolynomial (Fin 2) K := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1
    let v : Fin 2 → K := ![0, 1]
    MvPolynomial.eval v (F.homogeneousComponent 2) = 0 ∧
      ∃ R : Finset K, R.card = 1 ∧
        (∀ t : K, MvPolynomial.eval (fun j ↦ v j * t + w j) F = 0 ↔ t ∈ R) := by
  intro F v
  constructor
  · have hhom2 : F.homogeneousComponent 2 = MvPolynomial.X 0 ^ 2 := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hm : m.degree = 2
      · simp only [hm, ↓reduceIte]
        dsimp only [F]
        rw [← MvPolynomial.lcoeff_apply, map_sub, MvPolynomial.lcoeff_apply,
          MvPolynomial.lcoeff_apply]
        have h1 : (MvPolynomial.X (R := K) (1 : Fin 2)).coeff m = 0 := by
          rw [MvPolynomial.coeff_X]
          split_ifs with h
          · subst h; simp at hm
          · rfl
        rw [h1, sub_zero]
      · simp only [hm, ↓reduceIte]
        have hne : m ≠ Finsupp.single 0 2 := by
          intro h0; subst h0; simp at hm
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        simp only [hne.symm, ↓reduceIte]
    rw [hhom2]
    simp [v]
  · refine ⟨{w 0 ^ 2 - w 1}, Finset.card_singleton _, fun t ↦ ?_⟩
    simp only [F, v, map_sub, map_pow, MvPolynomial.eval_X, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, zero_add, one_mul, Finset.mem_singleton]
    rw [sub_eq_zero, eq_comm]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

end Witnesses

end GenericLinearSlice

end

end PaperLib.RingTheory.MvPolynomial
