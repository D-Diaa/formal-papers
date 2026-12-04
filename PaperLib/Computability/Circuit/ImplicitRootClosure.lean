/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import PaperLib.Computability.Circuit.SigmaPiCombinators
public import PaperLib.RingTheory.PowerSeries.MultivariateImplicitRoot

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Border Interpolation and Constant-Depth Closure for Implicit Power-Series Roots

This module formalizes univariate and bivariate border interpolation, constant-mapping functors for
unbounded-fan-in formulas and circuits, and constant-depth polynomial-size closure for
degree-truncated implicit power-series roots in zero, large, and positive characteristic inside
`namespace PaperLib.Computability.Circuit`.

## Main definitions

* `PaperLib.Computability.Circuit.borderInterpWeight`,
  `PaperLib.Computability.Circuit.bivarLastCoeff`,
  `PaperLib.Computability.Circuit.evalLaurentLastTwo`: border interpolation weights and Laurent
  specializations.
* `PaperLib.Computability.Circuit.mapSPFormula`,
  `PaperLib.Computability.Circuit.sigmaPiMapOp`,
  `PaperLib.Computability.Circuit.mapSPCircuit`: coefficient-field change for `SPFormula` and
  `SPCircuit`.
* `PaperLib.Computability.Circuit.implicitSeriesNodesFormula`,
  `PaperLib.Computability.Circuit.implicitSeriesNodesCircuit`: unified constant-depth constructors
  for truncated implicit power-series roots.

## Main results

* `PaperLib.Computability.Circuit.exists_powerSeries_borderInterp`,
  `PaperLib.Computability.Circuit.approximates_bivarBorderInterp`: univariate and bivariate border
  interpolation.
* `PaperLib.Computability.Circuit.exists_spFormula_implicit_root`,
  `PaperLib.Computability.Circuit.exists_spCircuit_implicit_root`: constant-depth closure of
  truncated implicit power-series roots in zero or large characteristic.
* `PaperLib.Computability.Circuit.exists_spFormula_implicit_root_charP`,
  `PaperLib.Computability.Circuit.exists_spCircuit_implicit_root_charP`: positive-characteristic
  constant-depth closure of $\varphi^{p^\ell}$ over any infinite field extension (such as
  $\overline{\mathbb{F}}$).

## References

* P. Bürgisser, *The complexity of factors of multivariate polynomials*, Foundations of
  Computational Mathematics **4** (2004), 369--396. `doi:10.1007/s10208-002-0059-5`.
* C.-N. Chou, M. Kumar, and N. Solomon, *Closure results for polynomial factorization*, 59th Annual
  IEEE Symposium on Foundations of Computer Science (FOCS 2018), pp. 313--324, 2018.
-/

public section

namespace PaperLib.Computability.Circuit

open Finset MvPolynomial PaperLib.PowerSeries Cslib.Circuits Cslib.Circuits.Arithmetic
open scoped _root_.PowerSeries LaurentSeries

/-! ### Border interpolation for formal power series and Laurent approximations -/

section BorderInterpolation

/-- Lagrange interpolation weights extracting the `d`-th coefficient in the border limit from
evaluations at `ε * nodes j` (`j : Fin (d + 1)`). -/
noncomputable def borderInterpWeight {F : Type*} [Field F] {d : ℕ}
    (nodes : Fin (d + 1) ↪ F) (j : Fin (d + 1)) : F :=
  (Lagrange.basis univ nodes j).coeff d

/-- Orthogonality of `borderInterpWeight` against low-degree monomials `nodes j ^ k` (`k ≤ d`). -/
theorem sum_borderInterpWeight_mul_pow {F : Type*} [Field F] {d : ℕ}
    (nodes : Fin (d + 1) ↪ F) {k : ℕ} (hk : k ≤ d) :
    ∑ j : Fin (d + 1), borderInterpWeight nodes j * nodes j ^ k =
      if k = d then 1 else 0 := by
  have hdeg : (Polynomial.X ^ k : Polynomial F).natDegree < #(univ : Finset (Fin (d + 1))) := by
    rw [card_univ, Fintype.card_fin]
    exact (Polynomial.natDegree_X_pow_le k).trans_lt (Nat.lt_succ_of_le hk)
  have hlag := Lagrange.coeff_eq_sum_coeff_basis_smul_eval nodes.injective.injOn hdeg d
  rw [Polynomial.coeff_X_pow] at hlag
  symm
  refine (if_congr eq_comm rfl rfl).trans (hlag.trans ?_)
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
  rfl

private theorem coeff_subst_C_mul_X {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (f.subst (PowerSeries.C c * PowerSeries.X)) =
      c ^ k * PowerSeries.coeff k f := by
  have hb : _root_.PowerSeries.HasSubst (PowerSeries.C c * PowerSeries.X) :=
    _root_.PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [_root_.PowerSeries.coeff_subst' hb f k, finsum_eq_single _ k]
  · rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self,
      mul_one, smul_eq_mul, mul_comm]
  · intro m hm
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      ite_eq_right hm.symm, mul_zero, smul_zero]

/-- Low-degree coefficients (`k ≤ d`) of `∑ j, borderInterpWeight nodes j • f(ε * nodes j)` vanish
for `k < d` and equal `coeff d f` at `k = d`. -/
theorem coeff_sum_borderInterp_subst {F R : Type*} [Field F] [CommRing R] [Algebra F R] {d : ℕ}
    (nodes : Fin (d + 1) ↪ F) (f : R⟦X⟧) {k : ℕ} (hk : k ≤ d) :
    PowerSeries.coeff k
      (∑ j : Fin (d + 1), borderInterpWeight nodes j •
        f.subst (PowerSeries.C (algebraMap F R (nodes j)) * PowerSeries.X)) =
      if k = d then PowerSeries.coeff d f else 0 := by
  rw [map_sum]
  have hterm (j : Fin (d + 1)) :
      PowerSeries.coeff k
        (borderInterpWeight nodes j •
          f.subst (PowerSeries.C (algebraMap F R (nodes j)) * PowerSeries.X)) =
        (borderInterpWeight nodes j * nodes j ^ k) • PowerSeries.coeff k f := by
    rw [PowerSeries.coeff_smul, coeff_subst_C_mul_X, ← map_pow, ← Algebra.smul_def, smul_smul]
  simp_rw [hterm, ← sum_smul, sum_borderInterpWeight_mul_pow nodes hk]
  split_ifs with hkd
  · subst hkd
    simp
  · simp

/-- **Univariate border interpolation for formal power series.**
Given `d + 1` distinct scalars `nodes : Fin (d + 1) ↪ F` and any formal power series `f ∈ R⟦X⟧` over
a commutative `F`-algebra `R`, there exists a remainder series `rem ∈ R⟦X⟧` such that
`∑ j, β_j • f(X * α_j) = C (coeff d f) * X ^ d + X ^ (d + 1) * rem`. -/
theorem exists_powerSeries_borderInterp {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {d : ℕ} (nodes : Fin (d + 1) ↪ F) (f : R⟦X⟧) :
    ∃ rem : R⟦X⟧,
      (∑ j : Fin (d + 1), borderInterpWeight nodes j •
        f.subst (PowerSeries.C (algebraMap F R (nodes j)) * PowerSeries.X)) =
      PowerSeries.C (PowerSeries.coeff d f) * PowerSeries.X ^ d +
        PowerSeries.X ^ (d + 1) * rem := by
  set S : R⟦X⟧ := ∑ j : Fin (d + 1), borderInterpWeight nodes j •
    f.subst (PowerSeries.C (algebraMap F R (nodes j)) * PowerSeries.X)
  have hdvd : PowerSeries.X ^ (d + 1) ∣ S - PowerSeries.C (PowerSeries.coeff d f) *
      PowerSeries.X ^ d := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, coeff_sum_borderInterp_subst nodes f (Nat.le_of_lt_succ hk),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero, sub_self]
  obtain ⟨rem, hrem⟩ := hdvd
  exact ⟨rem, by linear_combination hrem⟩

/-- Extract the coefficient of `t ^ a * y ^ b` (`t = X (Fin.last n).castSucc`,
`y = X (Fin.last (n + 1))`) from `H : MvPolynomial (Fin (n + 2)) R`. -/
@[expose] noncomputable def bivarLastCoeff {R : Type*} [CommSemiring R] {n : ℕ} (a b : ℕ)
    (H : MvPolynomial (Fin (n + 2)) R) : MvPolynomial (Fin n) R :=
  (lastVariableEquiv R n ((lastVariableEquiv R (n + 1) H).coeff b)).coeff a

theorem coeff_bivarLastCoeff {R : Type*} [CommRing R] {n : ℕ} (a b : ℕ)
    (H : MvPolynomial (Fin (n + 2)) R) (s : Fin n →₀ ℕ) :
    (bivarLastCoeff a b H).coeff s =
      H.coeff (Finsupp.equivFunOnFinite.symm
        (Fin.lastCases b (Fin.lastCases a fun i => s i))) := by
  have hlv {m : ℕ} (P : MvPolynomial (Fin (m + 1)) R) (k : ℕ) (t : Fin m →₀ ℕ) :
      ((lastVariableEquiv R m P).coeff k).coeff t =
        P.coeff (Finsupp.equivFunOnFinite.symm (Fin.lastCases k fun i => t i)) := by
    classical
    let e : Fin (m + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.lastCases k fun i => t i)
    have he_last : e (Fin.last m) = k := by simp [e]
    have he_cast (i : Fin m) : e i.castSucc = t i := by simp [e]
    have hren (q : MvPolynomial (Fin m) R) :
        lastVariableEquiv R m (MvPolynomial.rename Fin.castSucc q) = Polynomial.C q := by
      have hhom : (lastVariableEquiv R m).toRingHom.comp
          (MvPolynomial.rename Fin.castSucc : MvPolynomial (Fin m) R →ₐ[R] _).toRingHom =
          Polynomial.C :=
        MvPolynomial.ringHom_ext (fun r => by simp [lastVariableEquiv_C])
          (fun i => by simp [lastVariableEquiv_X_castSucc])
      exact RingHom.congr_fun hhom q
    have hmon (d : Fin (m + 1) →₀ ℕ) (c : R) :
        lastVariableEquiv R m (monomial d c) =
          Polynomial.C (monomial (Finsupp.equivFunOnFinite.symm fun i : Fin m => d i.castSucc) c) *
            Polynomial.X ^ (d (Fin.last m)) := by
      have hdecomp : monomial d c =
          MvPolynomial.rename Fin.castSucc
            (monomial (Finsupp.equivFunOnFinite.symm fun i : Fin m => d i.castSucc) c) *
            X (Fin.last m) ^ (d (Fin.last m)) := by
        rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
        refine congrArg (fun u => monomial u c) ?_
        ext j; refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range,
            zero_add]
          rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
        · rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m),
            Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero]
          simp
      rw [hdecomp, map_mul, map_pow, hren, lastVariableEquiv_X_last]
    conv_lhs => rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    by_cases he : e ∈ P.support
    · rw [Finset.sum_eq_single e]
      · rw [hmon, Polynomial.coeff_C_mul_X_pow, ite_eq_left he_last.symm, coeff_monomial,
          ite_eq_left]
        ext i; simp [he_cast]
      · intro d _ hde
        rw [hmon, Polynomial.coeff_C_mul_X_pow]
        split_ifs with hdk
        · rw [coeff_monomial, ite_eq_right]
          intro hs; apply hde; ext j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · exact hdk.symm.trans he_last.symm
          · have hi := DFunLike.congr_fun hs i; simpa [he_cast] using hi
        · simp
      · intro hnot; exact False.elim (hnot he)
    · rw [notMem_support_iff.mp he]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [hmon, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hdk
      · rw [coeff_monomial, ite_eq_right]
        intro hs; apply he
        have hde : d = e := by
          ext j; refine Fin.lastCases ?_ (fun i => ?_) j
          · exact hdk.symm.trans he_last.symm
          · have hi := DFunLike.congr_fun hs i; simpa [he_cast] using hi
        exact hde ▸ hd
      · simp
  rw [bivarLastCoeff, hlv, hlv]
  refine congrArg H.coeff ?_
  ext k
  refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) k <;> simp

/-- Specialize the last two variables `(t, y)` of `H : MvPolynomial (Fin (n + 2)) K` to the Laurent
monomials `(ε * α, ε * β)` in `MvPolynomial (Fin n) K⸨X⸩`. -/
@[expose] noncomputable def evalLaurentLastTwo {K : Type*} [CommRing K] {n : ℕ} (α β : K) :
    MvPolynomial (Fin (n + 2)) K →+* MvPolynomial (Fin n) K⸨X⸩ :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp HahnSeries.C)
    (Fin.lastCases (MvPolynomial.C (HahnSeries.single 1 β))
      (Fin.lastCases (MvPolynomial.C (HahnSeries.single 1 α)) MvPolynomial.X))

@[simp] theorem evalLaurentLastTwo_C {K : Type*} [CommRing K] {n : ℕ} (α β c : K) :
    evalLaurentLastTwo (n := n) α β (C c) = C (HahnSeries.C c) := by
  simp [evalLaurentLastTwo]

@[simp] theorem evalLaurentLastTwo_X_last {K : Type*} [CommRing K] {n : ℕ} (α β : K) :
    evalLaurentLastTwo (n := n) α β (X (Fin.last (n + 1))) = C (HahnSeries.single 1 β) := by
  simp [evalLaurentLastTwo]

@[simp] theorem evalLaurentLastTwo_X_castSucc_last {K : Type*} [CommRing K] {n : ℕ} (α β : K) :
    evalLaurentLastTwo (n := n) α β (X (Fin.last n).castSucc) = C (HahnSeries.single 1 α) := by
  simp [evalLaurentLastTwo]

@[simp] theorem evalLaurentLastTwo_X_castSucc_castSucc {K : Type*} [CommRing K] {n : ℕ}
    (α β : K) (i : Fin n) :
    evalLaurentLastTwo (n := n) α β (X i.castSucc.castSucc) = X i := by
  simp [evalLaurentLastTwo]

private theorem bivar_decomp_lastTwo {K : Type*} [CommRing K] {n : ℕ}
    (H : MvPolynomial (Fin (n + 2)) K) (r : ℕ) :
    ∃ A B : ℕ, r ≤ A ∧ r ≤ B ∧ H = ∑ b ∈ range (B + 1), ∑ a ∈ range (A + 1),
      MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) (bivarLastCoeff a b H) *
        MvPolynomial.X (Fin.last n).castSucc ^ a *
        MvPolynomial.X (Fin.last (n + 1)) ^ b := by
  set Q := lastVariableEquiv K (n + 1) H
  let B := max Q.natDegree r
  let A := max ((range (B + 1)).sup fun b => (lastVariableEquiv K n (Q.coeff b)).natDegree) r
  refine ⟨A, B, le_max_right _ r, le_max_right _ r, ?_⟩
  apply (lastVariableEquiv K (n + 1)).injective
  rw [map_sum]
  have hQdeg : Q.natDegree < B + 1 := Nat.lt_succ_of_le (le_max_left _ r)
  have hQ : Q = ∑ b ∈ range (B + 1), Polynomial.C (Q.coeff b) * Polynomial.X ^ b :=
    Polynomial.as_sum_range_C_mul_X_pow' Q hQdeg
  conv_lhs => rw [show lastVariableEquiv K (n + 1) H = Q from rfl, hQ]
  refine sum_congr rfl fun b hb => ?_
  rw [map_sum]
  have hQb : Q.coeff b = ∑ a ∈ range (A + 1),
      MvPolynomial.rename Fin.castSucc (bivarLastCoeff a b H) *
        MvPolynomial.X (Fin.last n) ^ a := by
    apply (lastVariableEquiv K n).injective
    rw [map_sum]
    have hdeg : (lastVariableEquiv K n (Q.coeff b)).natDegree < A + 1 :=
      Nat.lt_succ_of_le ((Finset.le_sup (f := fun b =>
        (lastVariableEquiv K n (Q.coeff b)).natDegree) hb).trans (le_max_left _ r))
    have hp := Polynomial.as_sum_range_C_mul_X_pow' (lastVariableEquiv K n (Q.coeff b)) hdeg
    rw [hp]
    refine sum_congr rfl fun a _ => ?_
    have hren : lastVariableEquiv K n (MvPolynomial.rename Fin.castSucc (bivarLastCoeff a b H)) =
        Polynomial.C (bivarLastCoeff a b H) := by
      have hhom : (lastVariableEquiv K n).toRingHom.comp
          (MvPolynomial.rename Fin.castSucc : MvPolynomial (Fin n) K →ₐ[K] _).toRingHom =
          Polynomial.C :=
        MvPolynomial.ringHom_ext (fun c => by simp)
          (fun k => by simp [lastVariableEquiv_X_castSucc])
      exact RingHom.congr_fun hhom (bivarLastCoeff a b H)
    rw [map_mul, map_pow, hren, lastVariableEquiv_X_last]
    rfl
  rw [hQb, map_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have hren2 : lastVariableEquiv K (n + 1)
      (MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) (bivarLastCoeff a b H)) =
      Polynomial.C (MvPolynomial.rename Fin.castSucc (bivarLastCoeff a b H)) := by
    have hhom : (lastVariableEquiv K (n + 1)).toRingHom.comp
        (MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) :
          MvPolynomial (Fin n) K →ₐ[K] _).toRingHom =
        Polynomial.C.comp (MvPolynomial.rename Fin.castSucc :
          MvPolynomial (Fin n) K →ₐ[K] _).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp)
        (fun k => by simp [Function.comp_apply, lastVariableEquiv_X_castSucc])
    exact RingHom.congr_fun hhom (bivarLastCoeff a b H)
  simp [map_mul, map_pow, hren2, lastVariableEquiv_X_castSucc, lastVariableEquiv_X_last, mul_assoc]

/-- **Bivariate border interpolation (`Approximates`).**
Evaluating `H(x, t, y)` at `(t, y) = (ε * nodes₁ i, ε * nodes₂ j)` and taking the weighted double
sum with `ε ^ (-2 * r) * w₁ i * w₂ j` approximates `[t ^ r y ^ r] H` in
`MvPolynomial (Fin n) K⸨X⸩`. -/
theorem approximates_bivarBorderInterp {K : Type*} [Field K] {n r : ℕ}
    (nodes₁ nodes₂ : Fin (r + 1) ↪ K) (H : MvPolynomial (Fin (n + 2)) K) :
    Approximates
      (∑ ij : Fin (r + 1) × Fin (r + 1),
        MvPolynomial.C (HahnSeries.single (-(2 * r : ℤ))
          (borderInterpWeight nodes₁ ij.1 * borderInterpWeight nodes₂ ij.2)) *
        evalLaurentLastTwo (nodes₁ ij.1) (nodes₂ ij.2) H)
      (bivarLastCoeff r r H) := by
  obtain ⟨A', B', hrA, hrB, hH'⟩ := bivar_decomp_lastTwo H r
  have heval_term (α β : K) (a b : ℕ) (p : MvPolynomial (Fin n) K) :
      evalLaurentLastTwo α β
        (MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) p *
          MvPolynomial.X (Fin.last n).castSucc ^ a *
          MvPolynomial.X (Fin.last (n + 1)) ^ b) =
      MvPolynomial.C (HahnSeries.single ((a : ℤ) + (b : ℤ)) (α ^ a * β ^ b)) *
        MvPolynomial.map HahnSeries.C p := by
    have hren : evalLaurentLastTwo α β (MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) p) =
        MvPolynomial.map HahnSeries.C p := by
      induction p using MvPolynomial.induction_on with
      | C c => simp [evalLaurentLastTwo]
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X p₁ k ih =>
        rw [map_mul, map_mul, ih]
        simp [evalLaurentLastTwo, Function.comp_apply]
    have hpow_single (z : K) (m : ℕ) :
        (HahnSeries.single (1 : ℤ) z) ^ m = HahnSeries.single (m : ℤ) (z ^ m) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ, ih, HahnSeries.single_mul_single]
        exact congrArg (fun k => HahnSeries.single k (z ^ m * z)) (by push_cast; ring)
    rw [map_mul, map_mul, hren, map_pow, map_pow]
    have ht : evalLaurentLastTwo α β (MvPolynomial.X (Fin.last n).castSucc) =
        MvPolynomial.C (HahnSeries.single 1 α) := by
      simp [evalLaurentLastTwo]
    have hy : evalLaurentLastTwo α β (MvPolynomial.X (Fin.last (n + 1))) =
        MvPolynomial.C (HahnSeries.single 1 β) := by
      simp [evalLaurentLastTwo]
    rw [ht, hy, ← C_pow, ← C_pow, hpow_single α a, hpow_single β b]
    rw [show MvPolynomial.map HahnSeries.C p *
          MvPolynomial.C (HahnSeries.single (a : ℤ) (α ^ a)) *
          MvPolynomial.C (HahnSeries.single (b : ℤ) (β ^ b)) =
        (MvPolynomial.C (HahnSeries.single (a : ℤ) (α ^ a)) *
          MvPolynomial.C (HahnSeries.single (b : ℤ) (β ^ b))) *
          MvPolynomial.map HahnSeries.C p by ring]
    rw [← map_mul, HahnSeries.single_mul_single]
  intro d i_ord hi_ord
  conv_lhs => rw [hH']
  simp_rw [map_sum, Finset.mul_sum, heval_term]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := univ) (t := range (A' + 1))]
  have hsingle_sum (m : ℤ) (g : Fin (r + 1) × Fin (r + 1) → K) :
      (∑ x : Fin (r + 1) × Fin (r + 1), HahnSeries.single m (g x)) =
        HahnSeries.single m (∑ x : Fin (r + 1) × Fin (r + 1), g x) := by
    ext k
    rw [HahnSeries.coeff_sum, HahnSeries.coeff_single]
    simp_rw [HahnSeries.coeff_single]
    split_ifs <;> simp
  have hsingle_ab (b a : ℕ) :
      ((∑ x : Fin (r + 1) × Fin (r + 1),
        (MvPolynomial.C (HahnSeries.single (-(2 * r : ℤ))
            (borderInterpWeight nodes₁ x.1 * borderInterpWeight nodes₂ x.2)) *
          (MvPolynomial.C (HahnSeries.single ((a : ℤ) + (b : ℤ))
              (nodes₁ x.1 ^ a * nodes₂ x.2 ^ b)) *
            MvPolynomial.map HahnSeries.C (bivarLastCoeff a b H)))).coeff d).coeff i_ord =
      if b = r ∧ a = r then (if i_ord = 0 then (bivarLastCoeff r r H).coeff d else 0) else 0 := by
    have hsimp (x : Fin (r + 1) × Fin (r + 1)) :
        (MvPolynomial.C (HahnSeries.single (-(2 * r : ℤ))
            (borderInterpWeight nodes₁ x.1 * borderInterpWeight nodes₂ x.2)) *
          (MvPolynomial.C (HahnSeries.single ((a : ℤ) + (b : ℤ))
              (nodes₁ x.1 ^ a * nodes₂ x.2 ^ b)) *
            MvPolynomial.map HahnSeries.C (bivarLastCoeff a b H))).coeff d =
        HahnSeries.single ((a : ℤ) + (b : ℤ) - 2 * r)
          ((borderInterpWeight nodes₁ x.1 * nodes₁ x.1 ^ a) *
            (borderInterpWeight nodes₂ x.2 * nodes₂ x.2 ^ b) *
            (bivarLastCoeff a b H).coeff d) := by
      rw [← mul_assoc, ← map_mul, HahnSeries.single_mul_single, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_map, HahnSeries.C_apply, HahnSeries.single_mul_single]
      congr 2
      · ring
      · ring
    rw [MvPolynomial.coeff_sum]
    simp_rw [hsimp]
    rw [hsingle_sum]
    have hprod_sum :
        (∑ x : Fin (r + 1) × Fin (r + 1),
          (borderInterpWeight nodes₁ x.1 * nodes₁ x.1 ^ a) *
            (borderInterpWeight nodes₂ x.2 * nodes₂ x.2 ^ b) *
            (bivarLastCoeff a b H).coeff d) =
        (∑ i : Fin (r + 1), borderInterpWeight nodes₁ i * nodes₁ i ^ a) *
          (∑ j : Fin (r + 1), borderInterpWeight nodes₂ j * nodes₂ j ^ b) *
          (bivarLastCoeff a b H).coeff d := by
      rw [← Finset.sum_mul, Fintype.sum_prod_type]
      congr 1
      rw [Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hprod_sum]
    by_cases ha_lt : a < r
    · rw [sum_borderInterpWeight_mul_pow nodes₁ ha_lt.le, ite_eq_right ha_lt.ne,
        zero_mul, zero_mul, HahnSeries.coeff_single]
      simp [ha_lt.ne]
    · by_cases hb_lt : b < r
      · rw [sum_borderInterpWeight_mul_pow nodes₂ hb_lt.le, ite_eq_right hb_lt.ne,
          mul_zero, zero_mul, HahnSeries.coeff_single]
        simp [hb_lt.ne]
      · by_cases hboth : b = r ∧ a = r
        · obtain ⟨hb_eq, ha_eq⟩ := hboth
          rw [hb_eq, ha_eq, ite_eq_left ⟨rfl, rfl⟩, sum_borderInterpWeight_mul_pow nodes₁ le_rfl,
            sum_borderInterpWeight_mul_pow nodes₂ le_rfl,
            show (r : ℤ) + (r : ℤ) - 2 * r = 0 by ring, HahnSeries.coeff_single]
          simp only [↓reduceIte, one_mul]
        · rw [ite_eq_right hboth, HahnSeries.coeff_single, ite_eq_right]
          omega
  have hpush :
      ((∑ b ∈ range (B' + 1), ∑ a ∈ range (A' + 1), ∑ x : Fin (r + 1) × Fin (r + 1),
        (MvPolynomial.C (HahnSeries.single (-(2 * r : ℤ))
            (borderInterpWeight nodes₁ x.1 * borderInterpWeight nodes₂ x.2)) *
          (MvPolynomial.C (HahnSeries.single ((a : ℤ) + (b : ℤ))
              (nodes₁ x.1 ^ a * nodes₂ x.2 ^ b)) *
            MvPolynomial.map HahnSeries.C (bivarLastCoeff a b H)))).coeff d).coeff i_ord =
      ∑ b ∈ range (B' + 1), ∑ a ∈ range (A' + 1),
        ((∑ x : Fin (r + 1) × Fin (r + 1),
          (MvPolynomial.C (HahnSeries.single (-(2 * r : ℤ))
              (borderInterpWeight nodes₁ x.1 * borderInterpWeight nodes₂ x.2)) *
            (MvPolynomial.C (HahnSeries.single ((a : ℤ) + (b : ℤ))
                (nodes₁ x.1 ^ a * nodes₂ x.2 ^ b)) *
              MvPolynomial.map HahnSeries.C (bivarLastCoeff a b H)))).coeff d).coeff i_ord := by
    rw [MvPolynomial.coeff_sum, HahnSeries.coeff_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [MvPolynomial.coeff_sum, HahnSeries.coeff_sum]
  rw [hpush]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single r]
    · rw [hsingle_ab r r, ite_eq_left ⟨rfl, rfl⟩]
    · intro a _ har
      rw [hsingle_ab r a, ite_eq_right (fun h => har h.2)]
    · intro hrA'
      exact False.elim (hrA' (mem_range_succ_iff.mpr hrA))
  · intro b _ hbr
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hsingle_ab b a, ite_eq_right (fun h => hbr h.1)]
  · intro hrB'
    exact False.elim (hrB' (mem_range_succ_iff.mpr hrB))

end BorderInterpolation

/-! ### Scalar-ring change for `SPFormula` and `SPCircuit` -/

section MapField

/-- Map the scalar constants of an `SPFormula` along `f : K → L`. -/
def mapSPFormula {K L : Type*} {n : ℕ} (f : K → L) : SPFormula K n → SPFormula L n
  | .input i => .input i
  | .gate (.const a) _ => .gate (.const (f a)) Fin.elim0
  | .gate (.add r c) args => .gate (.add r (f ∘ c)) fun j => mapSPFormula f (args j)
  | .gate (.mul r) args => .gate (.mul r) fun j => mapSPFormula f (args j)

theorem polynomial_mapSPFormula {K L : Type*} [CommSemiring K] [CommSemiring L] {n : ℕ}
    (φ : K →+* L) (F : SPFormula K n) :
    (mapSPFormula φ F).polynomial = MvPolynomial.map φ F.polynomial := by
  induction F with
  | input i => simp [mapSPFormula, SPFormula.polynomial]
  | gate op args ih =>
    simp_rw [SPFormula.polynomial] at ih ⊢
    cases op with
    | const a => simp [mapSPFormula]
    | add r c => simp [mapSPFormula, map_sum, map_mul, ih]
    | mul r => simp [mapSPFormula, map_prod, ih]

@[simp]
theorem nodeCount_mapSPFormula {K L : Type*} {n : ℕ} (f : K → L) (F : SPFormula K n) :
    (mapSPFormula f F).nodeCount = F.nodeCount := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    cases op <;> simp [mapSPFormula, Formula.nodeCount_gate, ih]

@[simp]
theorem productDepth_mapSPFormula {K L : Type*} {n : ℕ} (f : K → L) (F : SPFormula K n) :
    (mapSPFormula f F).productDepth = F.productDepth := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    simp_rw [SPFormula.productDepth] at ih ⊢
    cases op <;> simp [mapSPFormula, Formula.depthWith_gate, ih]

@[simp]
theorem depth_mapSPFormula {K L : Type*} {n : ℕ} (f : K → L) (F : SPFormula K n) :
    (mapSPFormula f F).depth = F.depth := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    cases op <;> simp [mapSPFormula, Formula.depth_gate, ih]

/-- Signature homomorphism on `sigmaPiSignature` induced by `f : K → L`. -/
def sigmaPiMapOp {K L : Type*} (f : K → L) :
    (sigmaPiSignature K).Hom (sigmaPiSignature L) where
  toFun
    | .const a => .const (f a)
    | .add r c => .add r (f ∘ c)
    | .mul r => .mul r
  arity_eq op := by cases op <;> rfl

/-- Map the scalar constants of an `SPCircuit` along `f : K → L`. -/
def mapSPCircuit {K L : Type*} {n : ℕ} (f : K → L) (C : SPCircuit K n) : SPCircuit L n :=
  C.mapOp (sigmaPiMapOp f)

theorem polynomial_mapSPCircuit {K L : Type*} [CommSemiring K] [CommSemiring L] {n : ℕ}
    (φ : K →+* L) (C : SPCircuit K n) :
    (mapSPCircuit φ C).polynomial = MvPolynomial.map φ C.polynomial := by
  have : (sigmaPiMapOp φ).Preserves
      (sigmaPiInterpretationWith K (MvPolynomial.C ∘ φ : K → MvPolynomial (Fin n) L))
      (sigmaPiInterpretationWith L MvPolynomial.C) :=
    ⟨fun op x => by cases op <;> rfl⟩
  let h : Homomorphism
      (sigmaPiInterpretationWith K (MvPolynomial.C : K → MvPolynomial (Fin n) K))
      (sigmaPiInterpretationWith K (MvPolynomial.C ∘ φ : K → MvPolynomial (Fin n) L)) :=
    ⟨MvPolynomial.map φ, fun op args => by
      cases op <;> simp [sigmaPiInterpretationWith, map_sum, map_mul, map_prod]⟩
  rw [mapSPCircuit, SPCircuit.polynomial,
    Circuit.eval_mapOp (I := sigmaPiInterpretationWith K (MvPolynomial.C ∘ φ)),
    SPCircuit.polynomial]
  exact ((congrFun (C.map_eval h X) 0).trans
    (congrArg (fun y => C.eval _ y 0) (funext fun i => map_X φ i))).symm

@[simp]
theorem size_mapSPCircuit {K L : Type*} {n : ℕ} (f : K → L) (C : SPCircuit K n) :
    (mapSPCircuit f C).size = C.size :=
  Circuit.size_mapOp C

@[simp]
theorem depth_mapSPCircuit {K L : Type*} {n : ℕ} (f : K → L) (C : SPCircuit K n) :
    (mapSPCircuit f C).depth = C.depth :=
  Circuit.depth_mapOp C

@[simp]
theorem productDepth_mapSPCircuit {K L : Type*} {n : ℕ} (f : K → L) (C : SPCircuit K n) :
    (mapSPCircuit f C).productDepth = C.productDepth := by
  unfold mapSPCircuit SPCircuit.productDepth
  rw [Circuit.depthWith_mapOp]
  congr 1
  ext op
  cases op <;> rfl

@[simp]
theorem wireSize_mapSPCircuit {K L : Type*} {n : ℕ} (f : K → L) (C : SPCircuit K n) :
    wireSize (mapSPCircuit f C) = wireSize C := by
  have h1 : (mapSPCircuit f C).size = C.size := Circuit.size_mapOp C
  have h2 : (mapSPCircuit f C).program.cost SigmaPiOp.arity =
      C.program.cost SigmaPiOp.arity := by
    change (Program.mapOp (sigmaPiMapOp f) C.program).cost SigmaPiOp.arity =
      C.program.cost SigmaPiOp.arity
    rw [Program.cost_mapOp]
    congr 1
    ext op
    cases op <;> rfl
  exact congrArg (· + n) (congrArg₂ (· + ·) h1 h2)

end MapField

/-! ### Constant-depth formula and circuit closure for truncated implicit roots -/

section ImplicitRootCircuits

private theorem le_nodes_bound (D q e M_max : ℕ) :
    D + 1 ≤ (D + q * e + 1) * (M_max + 1) + 1 := by
  have h1 : D + q * e + 1 ≤ (D + q * e + 1) * (M_max + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos M_max)
  omega

private theorem totalDegree_map_le {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [map_monomial]
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hs)

/-- Unified `SPFormula` realizing the truncated Hasse/Flajolet--Soria root sum using a supplied
embedding of `(D + q * e + 1) * (M_max + 1) + 1` evaluation nodes in `K`. -/
noncomputable def implicitSeriesNodesFormula {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (F_in : SPFormula K (n + 1)) : SPFormula K n :=
  let nodesD : Fin (D + 1) ↪ K :=
    (Fin.castLEEmb (le_nodes_bound D q e M_max)).trans nodes
  let Dy : SPFormula K (n + 1) := hasseDerivLastNodesFormula nodesD q F_in
  let yPow : SPFormula K (n + 1) :=
    SPFormula.prodOn (range (q * e)) fun _ => .input (Fin.last n)
  let A : SPFormula K (n + 1) := SPFormula.add ![α, -1] ![yPow, F_in]
  let rawSum : SPFormula K n :=
    SPFormula.sumOn (range (M_max + 1)) c fun m =>
      let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
      if z < 0 then SPFormula.zero
      else
        coeffLastNodesFormula nodes z.toNat
          (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A])
  subsetLowPartNodesFormula nodes univ d rawSum

/-- Unified `SPCircuit` realizing the truncated Hasse/Flajolet--Soria root sum using a supplied
embedding of `(D + q * e + 1) * (M_max + 1) + 1` evaluation nodes in `K`. -/
noncomputable def implicitSeriesNodesCircuit {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (C_in : SPCircuit K (n + 1)) : SPCircuit K n :=
  let nodesD : Fin (D + 1) ↪ K :=
    (Fin.castLEEmb (le_nodes_bound D q e M_max)).trans nodes
  let Dy : SPCircuit K (n + 1) := hasseDerivLastNodesCircuit nodesD q C_in
  let yPow : SPCircuit K (n + 1) :=
    prodOnCircuit (range (q * e)) fun _ => inputCircuit (Fin.last n)
  let A : SPCircuit K (n + 1) := addCircuit ![α, -1] ![yPow, C_in]
  let rawSum : SPCircuit K n :=
    sumOnCircuit (range (M_max + 1)) c fun m =>
      let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
      if z < 0 then constCircuit 0
      else
        coeffLastNodesCircuit nodes z.toNat
          (mulCircuit ![Dy, prodOnCircuit (range m) fun _ => A])
  subsetLowPartNodesCircuit nodes univ d rawSum

/-- Correctness of `implicitSeriesNodesFormula`. -/
theorem polynomial_implicitSeriesNodesFormula {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    {F_in : SPFormula K (n + 1)} (hD : F_in.polynomial.totalDegree ≤ D) :
    (implicitSeriesNodesFormula q e M_max d D c α nodes F_in).polynomial =
      truncateTotalDegree d (∑ m ∈ range (M_max + 1),
        let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then 0
        else MvPolynomial.C (c m) *
          (lastVariableEquiv K n
            (polyHasseDerivLast q F_in.polynomial *
              (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) -
                F_in.polynomial) ^ m)).coeff z.toNat) := by
  set nodesD : Fin (D + 1) ↪ K :=
    (Fin.castLEEmb (le_nodes_bound D q e M_max)).trans nodes
  set Dy : SPFormula K (n + 1) := hasseDerivLastNodesFormula nodesD q F_in
  set yPow : SPFormula K (n + 1) :=
    SPFormula.prodOn (range (q * e)) fun _ => .input (Fin.last n)
  set A : SPFormula K (n + 1) := SPFormula.add ![α, -1] ![yPow, F_in]
  have hDy_poly : Dy.polynomial = polyHasseDerivLast q F_in.polynomial := by
    apply (lastVariableEquiv K n).injective
    rw [lastVariableEquiv_hasseDerivLastNodesFormula nodesD q hD,
      lastVariableEquiv_polyHasseDerivLast]
  have hyPow_poly : yPow.polynomial = MvPolynomial.X (Fin.last n) ^ (q * e) := by
    simp [yPow, SPFormula.polynomial_prodOn]
  have hA_poly : A.polynomial =
      MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) - F_in.polynomial := by
    simp [A, hyPow_poly, Fin.sum_univ_two, sub_eq_add_neg]
  have hA_deg : A.polynomial.totalDegree ≤ D + q * e := by
    rw [hA_poly, sub_eq_add_neg]
    refine (totalDegree_add _ _).trans
      (max_le ?_ ((totalDegree_neg _).trans_le hD |>.trans (by omega)))
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, MvPolynomial.X_pow_eq_monomial]
    exact ((totalDegree_monomial_le _ _).trans_eq (Finsupp.degree_single _ _)).trans (by omega)
  have hDy_deg : Dy.polynomial.totalDegree ≤ D := by
    rw [hDy_poly]
    exact (totalDegree_polyHasseDerivLast_le q F_in.polynomial).trans hD
  have hterm_poly (m : ℕ) (hm : m ∈ range (M_max + 1)) :
      (let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then (SPFormula.zero : SPFormula K n)
        else coeffLastNodesFormula nodes z.toNat
          (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A])).polynomial =
      (let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then 0
        else (lastVariableEquiv K n
          (polyHasseDerivLast q F_in.polynomial *
            (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) -
              F_in.polynomial) ^ m)).coeff z.toNat) := by
    have hm_le : m ≤ M_max := mem_range_succ_iff.mp hm
    dsimp only
    split_ifs with hz
    · simp
    · have hprod_poly : (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A]).polynomial =
          Dy.polynomial * A.polynomial ^ m := by
        simp [Fin.prod_univ_two, SPFormula.polynomial_prodOn]
      have hprod_deg :
          (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A]).polynomial.totalDegree ≤
          (D + q * e + 1) * (M_max + 1) := by
        rw [hprod_poly]
        refine (totalDegree_mul _ _).trans ?_
        have hpow_deg : (A.polynomial ^ m).totalDegree ≤ m * (D + q * e) :=
          (totalDegree_pow _ _).trans (Nat.mul_le_mul_left m hA_deg)
        have hmul_le : m * (D + q * e) ≤ M_max * (D + q * e) :=
          Nat.mul_le_mul_right _ hm_le
        calc Dy.polynomial.totalDegree + (A.polynomial ^ m).totalDegree
            ≤ D + M_max * (D + q * e) := Nat.add_le_add hDy_deg (hpow_deg.trans hmul_le)
          _ ≤ (D + q * e + 1) * (M_max + 1) := by
              have : (D + q * e + 1) * (M_max + 1) =
                  M_max * (D + q * e) + M_max + D + q * e + 1 := by ring
              omega
      rw [polynomial_coeffLastNodesFormula nodes
        ((degreeOf_le_totalDegree _ _).trans hprod_deg), hprod_poly, hDy_poly, hA_poly]
  have hraw_deg : ∀ s ∈ (SPFormula.sumOn (range (M_max + 1)) c fun m =>
      let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
      if z < 0 then SPFormula.zero
      else coeffLastNodesFormula nodes z.toNat
        (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A])).polynomial.support,
      subsetDegree univ s ≤ (D + q * e + 1) * (M_max + 1) := by
    intro s hs
    rw [subsetDegree_univ]
    refine (le_totalDegree hs).trans ?_
    rw [SPFormula.polynomial_sumOn]
    refine totalDegree_finsetSum_le fun m hm => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, hterm_poly m hm]
    dsimp only
    split_ifs with hz
    · simp
    · refine (totalDegree_coeff_lastVariableEquiv_le _ _).trans ?_
      rw [← hDy_poly, ← hA_poly]
      refine (totalDegree_mul _ _).trans ?_
      have hpow_deg : (A.polynomial ^ m).totalDegree ≤ m * (D + q * e) :=
        (totalDegree_pow _ _).trans (Nat.mul_le_mul_left m hA_deg)
      have hm_le : m ≤ M_max := mem_range_succ_iff.mp hm
      have hmul_le : m * (D + q * e) ≤ M_max * (D + q * e) :=
        Nat.mul_le_mul_right _ hm_le
      calc Dy.polynomial.totalDegree + (A.polynomial ^ m).totalDegree
          ≤ D + M_max * (D + q * e) := Nat.add_le_add hDy_deg (hpow_deg.trans hmul_le)
        _ ≤ (D + q * e + 1) * (M_max + 1) := by
            have : (D + q * e + 1) * (M_max + 1) =
                M_max * (D + q * e) + M_max + D + q * e + 1 := by ring
            omega
  unfold implicitSeriesNodesFormula
  rw [polynomial_subsetLowPartNodesFormula nodes univ hraw_deg d, subsetLowPart_univ]
  congr 1
  rw [SPFormula.polynomial_sumOn]
  refine sum_congr rfl fun m hm => ?_
  rw [hterm_poly m hm]
  dsimp only
  split_ifs <;> simp

/-- Correctness of `implicitSeriesNodesCircuit`. -/
theorem polynomial_implicitSeriesNodesCircuit {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    {C_in : SPCircuit K (n + 1)} (hD : C_in.polynomial.totalDegree ≤ D) :
    (implicitSeriesNodesCircuit q e M_max d D c α nodes C_in).polynomial =
      truncateTotalDegree d (∑ m ∈ range (M_max + 1),
        let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then 0
        else MvPolynomial.C (c m) *
          (lastVariableEquiv K n
            (polyHasseDerivLast q C_in.polynomial *
              (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) -
                C_in.polynomial) ^ m)).coeff z.toNat) := by
  set nodesD : Fin (D + 1) ↪ K :=
    (Fin.castLEEmb (le_nodes_bound D q e M_max)).trans nodes
  set Dy : SPCircuit K (n + 1) := hasseDerivLastNodesCircuit nodesD q C_in
  set yPow : SPCircuit K (n + 1) :=
    prodOnCircuit (range (q * e)) fun _ => inputCircuit (Fin.last n)
  set A : SPCircuit K (n + 1) := addCircuit ![α, -1] ![yPow, C_in]
  have hDy_poly : Dy.polynomial = polyHasseDerivLast q C_in.polynomial := by
    apply (lastVariableEquiv K n).injective
    rw [lastVariableEquiv_hasseDerivLastNodesCircuit nodesD q hD,
      lastVariableEquiv_polyHasseDerivLast]
  have hyPow_poly : yPow.polynomial = MvPolynomial.X (Fin.last n) ^ (q * e) := by
    simp [yPow, polynomial_prodOnCircuit]
  have hA_poly : A.polynomial =
      MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) - C_in.polynomial := by
    simp [A, hyPow_poly, Fin.sum_univ_two, sub_eq_add_neg]
  have hA_deg : A.polynomial.totalDegree ≤ D + q * e := by
    rw [hA_poly, sub_eq_add_neg]
    refine (totalDegree_add _ _).trans
      (max_le ?_ ((totalDegree_neg _).trans_le hD |>.trans (by omega)))
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, MvPolynomial.X_pow_eq_monomial]
    exact ((totalDegree_monomial_le _ _).trans_eq (Finsupp.degree_single _ _)).trans (by omega)
  have hDy_deg : Dy.polynomial.totalDegree ≤ D := by
    rw [hDy_poly]
    exact (totalDegree_polyHasseDerivLast_le q C_in.polynomial).trans hD
  have hterm_poly (m : ℕ) (hm : m ∈ range (M_max + 1)) :
      (let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then (constCircuit 0 : SPCircuit K n)
        else coeffLastNodesCircuit nodes z.toNat
          (mulCircuit ![Dy, prodOnCircuit (range m) fun _ => A])).polynomial =
      (let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then 0
        else (lastVariableEquiv K n
          (polyHasseDerivLast q C_in.polynomial *
            (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) -
              C_in.polynomial) ^ m)).coeff z.toNat) := by
    have hm_le : m ≤ M_max := mem_range_succ_iff.mp hm
    dsimp only
    split_ifs with hz
    · simp
    · have hprod_poly : (mulCircuit ![Dy, prodOnCircuit (range m) fun _ => A]).polynomial =
          Dy.polynomial * A.polynomial ^ m := by
        simp [Fin.prod_univ_two, polynomial_prodOnCircuit]
      have hprod_deg :
          (mulCircuit ![Dy, prodOnCircuit (range m) fun _ => A]).polynomial.totalDegree ≤
          (D + q * e + 1) * (M_max + 1) := by
        rw [hprod_poly]
        refine (totalDegree_mul _ _).trans ?_
        have hpow_deg : (A.polynomial ^ m).totalDegree ≤ m * (D + q * e) :=
          (totalDegree_pow _ _).trans (Nat.mul_le_mul_left m hA_deg)
        have hmul_le : m * (D + q * e) ≤ M_max * (D + q * e) :=
          Nat.mul_le_mul_right _ hm_le
        calc Dy.polynomial.totalDegree + (A.polynomial ^ m).totalDegree
            ≤ D + M_max * (D + q * e) := Nat.add_le_add hDy_deg (hpow_deg.trans hmul_le)
          _ ≤ (D + q * e + 1) * (M_max + 1) := by
              have : (D + q * e + 1) * (M_max + 1) =
                  M_max * (D + q * e) + M_max + D + q * e + 1 := by ring
              omega
      rw [polynomial_coeffLastNodesCircuit nodes
        ((degreeOf_le_totalDegree _ _).trans hprod_deg), hprod_poly, hDy_poly, hA_poly]
  have hraw_deg : ∀ s ∈ (sumOnCircuit (range (M_max + 1)) c fun m =>
      let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
      if z < 0 then constCircuit 0
      else coeffLastNodesCircuit nodes z.toNat
        (mulCircuit ![Dy, prodOnCircuit (range m) fun _ => A])).polynomial.support,
      subsetDegree univ s ≤ (D + q * e + 1) * (M_max + 1) := by
    intro s hs
    rw [subsetDegree_univ]
    refine (le_totalDegree hs).trans ?_
    rw [polynomial_sumOnCircuit]
    refine totalDegree_finsetSum_le fun m hm => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, hterm_poly m hm]
    dsimp only
    split_ifs with hz
    · simp
    · refine (totalDegree_coeff_lastVariableEquiv_le _ _).trans ?_
      rw [← hDy_poly, ← hA_poly]
      refine (totalDegree_mul _ _).trans ?_
      have hpow_deg : (A.polynomial ^ m).totalDegree ≤ m * (D + q * e) :=
        (totalDegree_pow _ _).trans (Nat.mul_le_mul_left m hA_deg)
      have hm_le : m ≤ M_max := mem_range_succ_iff.mp hm
      have hmul_le : m * (D + q * e) ≤ M_max * (D + q * e) :=
        Nat.mul_le_mul_right _ hm_le
      calc Dy.polynomial.totalDegree + (A.polynomial ^ m).totalDegree
          ≤ D + M_max * (D + q * e) := Nat.add_le_add hDy_deg (hpow_deg.trans hmul_le)
        _ ≤ (D + q * e + 1) * (M_max + 1) := by
            have : (D + q * e + 1) * (M_max + 1) =
                M_max * (D + q * e) + M_max + D + q * e + 1 := by ring
            omega
  unfold implicitSeriesNodesCircuit
  rw [polynomial_subsetLowPartNodesCircuit nodes univ hraw_deg d, subsetLowPart_univ]
  congr 1
  rw [polynomial_sumOnCircuit]
  refine sum_congr rfl fun m hm => ?_
  rw [hterm_poly m hm]
  dsimp only
  split_ifs <;> simp

/-- Product-depth bound for `implicitSeriesNodesFormula`. -/
theorem productDepth_implicitSeriesNodesFormula_le {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (F_in : SPFormula K (n + 1)) :
    (implicitSeriesNodesFormula q e M_max d D c α nodes F_in).productDepth ≤
      F_in.productDepth + 3 := by
  unfold implicitSeriesNodesFormula
  refine (productDepth_subsetLowPartNodesFormula_le _ _ _ _).trans ?_
  refine SPFormula.productDepth_sumOn_le _ fun m _ => ?_
  dsimp only
  split_ifs
  · simp
  · refine (productDepth_coeffLastNodesFormula_le _ _ _).trans ?_
    rw [SPFormula.productDepth_mul]
    refine Nat.add_le_add_right ?_ 1
    refine Finset.sup_le (Fin.forall_fin_two.mpr ⟨fun _ => ?_, fun _ => ?_⟩)
    · dsimp only [Matrix.cons_val_zero]
      exact (productDepth_hasseDerivLastNodesFormula_le _ _ _).trans (by omega)
    · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      refine SPFormula.productDepth_prodOn_le (p := F_in.productDepth + 1) fun _ _ => ?_
      rw [SPFormula.productDepth_add]
      refine Finset.sup_le (Fin.forall_fin_two.mpr ⟨fun _ => ?_, fun _ => ?_⟩)
      · dsimp only [Matrix.cons_val_zero]
        exact (SPFormula.productDepth_prodOn_le (p := 0) fun _ _ => le_rfl).trans (by omega)
      · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        omega

/-- Node-count bound for `implicitSeriesNodesFormula`. -/
theorem nodeCount_implicitSeriesNodesFormula_le {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (F_in : SPFormula K (n + 1)) :
    (implicitSeriesNodesFormula q e M_max d D c α nodes F_in).nodeCount ≤
      24 * ((D + q * e + 1) * (M_max + 1) + 2) ^ 5 * F_in.nodeCount := by
  have h1_mul : D + q * e + 1 ≤ (D + q * e + 1) * (M_max + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos M_max)
  have h2_mul : M_max + 1 ≤ (D + q * e + 1) * (M_max + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  let R0 := (D + q * e + 1) * (M_max + 1) + 2
  have hF1 : 1 ≤ F_in.nodeCount := Formula.nodeCount_pos F_in
  have hDR : D + 2 ≤ R0 := by omega
  have hqeR : q * e + 1 ≤ R0 := by omega
  have hMR : M_max + 1 ≤ R0 := by omega
  have hnodes_le : (D + q * e + 1) * (M_max + 1) + 1 ≤ R0 := by omega
  have hR3 : 3 ≤ R0 := by omega
  change (implicitSeriesNodesFormula q e M_max d D c α nodes F_in).nodeCount ≤
    24 * R0 ^ 5 * F_in.nodeCount
  generalize (R0 : ℕ) = R at hDR hqeR hMR hnodes_le hR3 ⊢
  set nodesD : Fin (D + 1) ↪ K :=
    (Fin.castLEEmb (le_nodes_bound D q e M_max)).trans nodes
  set Dy : SPFormula K (n + 1) := hasseDerivLastNodesFormula nodesD q F_in
  set yPow : SPFormula K (n + 1) :=
    SPFormula.prodOn (range (q * e)) fun _ => .input (Fin.last n)
  set A : SPFormula K (n + 1) := SPFormula.add ![α, -1] ![yPow, F_in]
  have hDy : Dy.nodeCount ≤ 3 * R * F_in.nodeCount := by
    refine (nodeCount_hasseDerivLastNodesFormula_le nodesD q F_in).trans ?_
    calc 3 * (D + 1) * F_in.nodeCount + 1
        ≤ 3 * (D + 1) * F_in.nodeCount + F_in.nodeCount := Nat.add_le_add_left hF1 _
      _ = (3 * (D + 1) + 1) * F_in.nodeCount := by ring
      _ ≤ (3 * R) * F_in.nodeCount := Nat.mul_le_mul_right _ (by omega)
  have hyPow : yPow.nodeCount ≤ R := by
    simp only [yPow, SPFormula.nodeCount_prodOn, Formula.nodeCount_input, sum_const,
      card_range, smul_eq_mul, mul_one]
    omega
  have hA : A.nodeCount ≤ 2 * R * F_in.nodeCount := by
    have ha_eq : A.nodeCount = yPow.nodeCount + F_in.nodeCount + 1 := by
      simp [A, SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_two]
    rw [ha_eq]
    nlinarith
  have hterm : ∀ m ∈ range (M_max + 1),
      (let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then (SPFormula.zero : SPFormula K n)
        else coeffLastNodesFormula nodes z.toNat
          (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A])).nodeCount ≤
      6 * R ^ 3 * F_in.nodeCount := by
    intro m hm
    have hm_le : m ≤ M_max := mem_range_succ_iff.mp hm
    have hmR : m ≤ R := by omega
    dsimp only
    split_ifs
    · simp only [SPFormula.zero, Formula.nodeCount_gate, univ_eq_empty, sum_empty, zero_add]
      nlinarith [Nat.one_le_pow 3 R (by omega)]
    · refine (nodeCount_coeffLastNodesFormula_le _ _ _).trans ?_
      have hmul_nc : (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A]).nodeCount ≤
          5 * R ^ 2 * F_in.nodeCount := by
        rw [SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_two]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [SPFormula.nodeCount_prodOn, sum_const, card_range, smul_eq_mul]
        have h1 : m * A.nodeCount ≤ R * (2 * R * F_in.nodeCount) := Nat.mul_le_mul hmR hA
        nlinarith
      refine (Nat.add_le_add (Nat.mul_le_mul hnodes_le hmul_nc) ?_).trans_eq
        (show R * (5 * R ^ 2 * F_in.nodeCount) + R ^ 3 * F_in.nodeCount =
          6 * R ^ 3 * F_in.nodeCount by ring)
      nlinarith [Nat.one_le_pow 3 R (by omega)]
  unfold implicitSeriesNodesFormula
  refine (nodeCount_subsetLowPartNodesFormula_le _ _ _ _).trans ?_
  rw [SPFormula.nodeCount_sumOn]
  have hsum : (∑ m ∈ range (M_max + 1),
      (let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then (SPFormula.zero : SPFormula K n)
        else coeffLastNodesFormula nodes z.toNat
          (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A])).nodeCount) + 1 ≤
      7 * R ^ 4 * F_in.nodeCount := by
    have hs1 : ∑ m ∈ range (M_max + 1),
        (let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
          if z < 0 then (SPFormula.zero : SPFormula K n)
          else coeffLastNodesFormula nodes z.toNat
            (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A])).nodeCount ≤
        (M_max + 1) * (6 * R ^ 3 * F_in.nodeCount) := by
      calc _ ≤ ∑ _m ∈ range (M_max + 1), (6 * R ^ 3 * F_in.nodeCount) := sum_le_sum hterm
        _ = (M_max + 1) * (6 * R ^ 3 * F_in.nodeCount) := by
          rw [sum_const, card_range, smul_eq_mul]
    have hs2 : (M_max + 1) * (6 * R ^ 3 * F_in.nodeCount) ≤ 6 * R ^ 4 * F_in.nodeCount := by
      calc (M_max + 1) * (6 * R ^ 3 * F_in.nodeCount)
          ≤ R * (6 * R ^ 3 * F_in.nodeCount) := Nat.mul_le_mul_right _ hMR
        _ = 6 * R ^ 4 * F_in.nodeCount := by ring
    exact (Nat.add_le_add (hs1.trans hs2)
      (by nlinarith [Nat.one_le_pow 4 R (by omega)] : 1 ≤ R ^ 4 * F_in.nodeCount)).trans_eq
      (by ring)
  have h3R : 3 * ((D + q * e + 1) * (M_max + 1) + 1) ≤ 3 * R :=
    Nat.mul_le_mul_left 3 hnodes_le
  refine (Nat.add_le_add (Nat.mul_le_mul h3R hsum) ?_).trans_eq
    (show (3 * R) * (7 * R ^ 4 * F_in.nodeCount) + 3 * R ^ 5 * F_in.nodeCount =
      24 * R ^ 5 * F_in.nodeCount by ring)
  nlinarith [Nat.one_le_pow 5 R (by omega)]

/-- Product-depth bound for `implicitSeriesNodesCircuit`. -/
theorem productDepth_implicitSeriesNodesCircuit_le {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (C_in : SPCircuit K (n + 1)) :
    (implicitSeriesNodesCircuit q e M_max d D c α nodes C_in).productDepth ≤
      C_in.productDepth + 3 := by
  unfold implicitSeriesNodesCircuit
  refine (productDepth_subsetLowPartNodesCircuit_le _ _ _ _).trans ?_
  refine productDepth_sumOnCircuit_le _ fun m _ => ?_
  dsimp only
  split_ifs
  · simp
  · refine (productDepth_coeffLastNodesCircuit_le _ _ _).trans ?_
    refine productDepth_mulCircuit_le _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · dsimp only [Matrix.cons_val_zero]
      exact (productDepth_hasseDerivLastNodesCircuit_le _ _ _).trans (by omega)
    · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      refine productDepth_prodOnCircuit_le (Δ := C_in.productDepth + 1) fun _ _ => ?_
      refine productDepth_addCircuit_le _ _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · dsimp only [Matrix.cons_val_zero]
        exact (productDepth_prodOnCircuit_le (Δ := 0)
          fun _ _ => (productDepth_inputCircuit _).le).trans (by omega)
      · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        omega

/-- Total-depth bound for `implicitSeriesNodesCircuit`. -/
theorem depth_implicitSeriesNodesCircuit_le {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (C_in : SPCircuit K (n + 1)) :
    (implicitSeriesNodesCircuit q e M_max d D c α nodes C_in).depth ≤
      C_in.depth + 11 := by
  unfold implicitSeriesNodesCircuit
  refine (depth_subsetLowPartNodesCircuit_le _ _ _ _).trans ?_
  refine (Nat.add_le_add_right (m := C_in.depth + 8) ?_ 3).trans (by omega)
  refine depth_sumOnCircuit_le (D := C_in.depth + 7) _ fun m _ => ?_
  dsimp only
  split_ifs
  · rw [depth_constCircuit]; omega
  · refine (depth_coeffLastNodesCircuit_le _ _ _).trans ?_
    refine (Nat.add_le_add_right (m := C_in.depth + 5) ?_ 2).trans (by omega)
    refine depth_mulCircuit_le (D := C_in.depth + 4) _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · dsimp only [Matrix.cons_val_zero]
      exact (depth_hasseDerivLastNodesCircuit_le _ _ _).trans (by omega)
    · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      refine depth_prodOnCircuit_le (D := C_in.depth + 3) fun _ _ => ?_
      refine depth_addCircuit_le (D := C_in.depth + 2) _ _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · dsimp only [Matrix.cons_val_zero]
        refine (depth_prodOnCircuit_le (D := 0) fun _ _ => ?_).trans (by omega)
        rw [depth_inputCircuit]
      · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        omega

/-- Wire-size bound for `implicitSeriesNodesCircuit`. -/
theorem wireSize_implicitSeriesNodesCircuit_le {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (C_in : SPCircuit K (n + 1)) :
    wireSize (implicitSeriesNodesCircuit q e M_max d D c α nodes C_in) ≤
      24 * ((D + q * e + 1) * (M_max + 1) + n + 3) ^ 6 * wireSize C_in := by
  have h1_mul : D + q * e + 1 ≤ (D + q * e + 1) * (M_max + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos M_max)
  have h2_mul : M_max + 1 ≤ (D + q * e + 1) * (M_max + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  let R0 := (D + q * e + 1) * (M_max + 1) + n + 3
  have hW1 : 1 ≤ wireSize C_in := wireSize_pos C_in
  have hnR : n + 2 ≤ R0 := by omega
  have hR3 : 3 ≤ R0 := by omega
  have hDR : D + 1 ≤ R0 := by omega
  have hqeR : q * e ≤ R0 := by omega
  have hMR : M_max + 1 ≤ R0 := by omega
  have hnodes_le : (D + q * e + 1) * (M_max + 1) + 1 ≤ R0 := by omega
  change wireSize (implicitSeriesNodesCircuit q e M_max d D c α nodes C_in) ≤
    24 * R0 ^ 6 * wireSize C_in
  generalize (R0 : ℕ) = R at hnR hR3 hDR hqeR hMR hnodes_le ⊢
  unfold implicitSeriesNodesCircuit
  dsimp only
  generalize hDy_def :
    hasseDerivLastNodesCircuit ((Fin.castLEEmb (le_nodes_bound D q e M_max)).trans nodes) q C_in =
      Dy
  generalize hyPow_def :
    (prodOnCircuit (range (q * e)) fun _ => inputCircuit (K := K) (Fin.last n)) = yPow
  generalize hA_def : addCircuit ![α, -1] ![yPow, C_in] = A
  have hDy : wireSize Dy ≤ 8 * R ^ 3 * wireSize C_in := by
    rw [← hDy_def]
    have h1 := wireSize_hasseDerivLastNodesCircuit_le
      ((Fin.castLEEmb (le_nodes_bound D q e M_max)).trans nodes) q C_in
    have hn2 : 6 * (n + 2) ^ 2 ≤ 6 * R ^ 2 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hnR 2)
    have hstep : wireSize C_in + 6 * (n + 2) ^ 2 ≤ 7 * R ^ 2 * wireSize C_in := by
      have : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R (by omega)
      nlinarith
    have hmul := Nat.mul_le_mul hDR hstep
    have hR2_le3 : 2 * R ≤ R ^ 3 := by
      have : 3 * R ≤ R ^ 2 * R := Nat.mul_le_mul_right R (by nlinarith)
      nlinarith [show R ^ 2 * R = R ^ 3 by ring]
    nlinarith
  have hyPow : wireSize yPow ≤ 2 * R ^ 2 := by
    rw [← hyPow_def]
    have h1 := wireSize_prodOnCircuit_le (range (q * e))
      (fun _ => (inputCircuit (Fin.last n) : SPCircuit K (n + 1)))
    simp only [wireSize_inputCircuit, sum_const, card_range, smul_eq_mul] at h1
    have := Nat.mul_le_mul hqeR (by omega : n + 1 ≤ R)
    nlinarith
  have hA : wireSize A ≤ 4 * R ^ 2 * wireSize C_in := by
    rw [← hA_def]
    have h1 := wireSize_addCircuit_le ![α, -1] ![yPow, C_in]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R (by omega)
    nlinarith
  clear hDy_def hyPow_def hA_def
  have hterm : ∀ m ∈ range (M_max + 1),
      wireSize (let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then (constCircuit 0 : SPCircuit K n)
        else coeffLastNodesCircuit nodes z.toNat
          (mulCircuit ![Dy, prodOnCircuit (range m) fun _ => A])) ≤
      16 * R ^ 4 * wireSize C_in := by
    intro m hm
    have hm_le : m ≤ M_max := mem_range_succ_iff.mp hm
    have hmR : m ≤ R := by omega
    dsimp only
    split_ifs
    · rw [wireSize_constCircuit]
      have hpow : R ≤ R ^ 4 := by
        calc R = R * 1 := (mul_one R).symm
          _ ≤ R * R ^ 3 := Nat.mul_le_mul_left R (Nat.one_le_pow 3 R (by omega))
          _ = R ^ 4 := by ring
      calc n + 1 ≤ R * 1 := by omega
        _ ≤ R ^ 4 * wireSize C_in := Nat.mul_le_mul hpow hW1
        _ ≤ 16 * R ^ 4 * wireSize C_in := by
            rw [show 16 * R ^ 4 * wireSize C_in = 16 * (R ^ 4 * wireSize C_in) by ring]
            exact Nat.le_mul_of_pos_left _ (by omega)
    · refine (wireSize_coeffLastNodesCircuit_le _ _ _).trans ?_
      have hprodA : wireSize (prodOnCircuit (range m) fun _ => A) ≤ 5 * R ^ 3 * wireSize C_in := by
        refine (wireSize_prodOnCircuit_le _ _).trans ?_
        have hsA : ∑ _i ∈ range m, wireSize A ≤ m * (4 * R ^ 2 * wireSize C_in) := by
          calc _ ≤ ∑ _i ∈ range m, (4 * R ^ 2 * wireSize C_in) := sum_le_sum fun _ _ => hA
            _ = m * (4 * R ^ 2 * wireSize C_in) := by rw [sum_const, card_range, smul_eq_mul]
        have hmA : m * (4 * R ^ 2 * wireSize C_in) ≤ 4 * R ^ 3 * wireSize C_in := by
          calc m * (4 * R ^ 2 * wireSize C_in)
              ≤ R * (4 * R ^ 2 * wireSize C_in) := Nat.mul_le_mul_right _ hmR
            _ = 4 * R ^ 3 * wireSize C_in := by ring
        rw [card_range]
        have hR_le3 : 3 * R ≤ R ^ 3 := by
          have : 3 ≤ R ^ 2 := by nlinarith
          calc 3 * R ≤ R ^ 2 * R := Nat.mul_le_mul_right R this
            _ = R ^ 3 := by ring
        nlinarith
      generalize hMC_def : mulCircuit ![Dy, prodOnCircuit (range m) fun _ => A] = MC
      have hmulC : wireSize MC ≤ 14 * R ^ 3 * wireSize C_in := by
        rw [← hMC_def]
        have h1 := wireSize_mulCircuit_le ![Dy, prodOnCircuit (range m) fun _ => A]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
        have hR_le3 : 3 * R ≤ R ^ 3 * wireSize C_in := by
          have : 3 ≤ R ^ 2 := by nlinarith
          calc 3 * R ≤ R ^ 2 * R := Nat.mul_le_mul_right R this
            _ = R ^ 3 * 1 := by ring
            _ ≤ R ^ 3 * wireSize C_in := Nat.mul_le_mul_left _ hW1
        nlinarith
      clear hMC_def
      have hinner : wireSize MC + (n + 1) ^ 2 + n ≤ 15 * R ^ 3 * wireSize C_in := by
        have hn1_sq : (n + 1) ^ 2 + n ≤ R ^ 3 * wireSize C_in := by
          have h1 : (n + 1) ^ 2 + n ≤ 2 * R ^ 2 := by
            have : (n + 1) ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left (by omega) 2
            nlinarith
          calc (n + 1) ^ 2 + n ≤ 2 * R ^ 2 := h1
            _ ≤ R * R ^ 2 := Nat.mul_le_mul_right _ (by omega)
            _ = R ^ 3 * 1 := by ring
            _ ≤ R ^ 3 * wireSize C_in := Nat.mul_le_mul_left _ hW1
        linarith
      have hmul_out := Nat.mul_le_mul hnodes_le hinner
      have hR_le4 : 2 * R ≤ R ^ 4 * wireSize C_in := by
        have hpow : 2 ≤ R ^ 3 := by
          calc 2 ≤ 3 * 1 := by omega
            _ ≤ R * R ^ 2 := Nat.mul_le_mul hR3 (Nat.one_le_pow 2 R (by omega))
            _ = R ^ 3 := by ring
        calc 2 * R ≤ R ^ 3 * R := Nat.mul_le_mul_right R hpow
          _ = R ^ 4 * 1 := by ring
          _ ≤ R ^ 4 * wireSize C_in := Nat.mul_le_mul_left _ hW1
      have htail : ((D + q * e + 1) * (M_max + 1) + 1) + n + 1 ≤ 2 * R := by omega
      exact ((show _ + _ + n + 1 = _ + (((D + q * e + 1) * (M_max + 1) + 1) + n + 1) by
        omega).le.trans (Nat.add_le_add hmul_out (htail.trans hR_le4))).trans_eq (by ring)
  refine (wireSize_subsetLowPartNodesCircuit_le _ _ _ _).trans ?_
  generalize hRS_def : (sumOnCircuit (range (M_max + 1)) c fun m =>
      let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
      if z < 0 then constCircuit 0
      else coeffLastNodesCircuit nodes z.toNat
        (mulCircuit ![Dy, prodOnCircuit (range m) fun _ => A])) = RS
  have hraw : wireSize RS ≤ 17 * R ^ 5 * wireSize C_in := by
    rw [← hRS_def]
    refine (wireSize_sumOnCircuit_le _ _ _).trans ?_
    have hs1 : ∑ m ∈ range (M_max + 1),
        wireSize (let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
          if z < 0 then (constCircuit 0 : SPCircuit K n)
          else coeffLastNodesCircuit nodes z.toNat
            (mulCircuit ![Dy, prodOnCircuit (range m) fun _ => A])) ≤
        (M_max + 1) * (16 * R ^ 4 * wireSize C_in) := by
      calc _ ≤ ∑ _m ∈ range (M_max + 1), (16 * R ^ 4 * wireSize C_in) := sum_le_sum hterm
        _ = (M_max + 1) * (16 * R ^ 4 * wireSize C_in) := by
          rw [sum_const, card_range, smul_eq_mul]
    have hs2 : (M_max + 1) * (16 * R ^ 4 * wireSize C_in) ≤ 16 * R ^ 5 * wireSize C_in := by
      calc (M_max + 1) * (16 * R ^ 4 * wireSize C_in)
          ≤ R * (16 * R ^ 4 * wireSize C_in) := Nat.mul_le_mul_right _ hMR
        _ = 16 * R ^ 5 * wireSize C_in := by ring
    rw [card_range]
    have hR_le5 : (M_max + 1) + n + 1 ≤ R ^ 5 * wireSize C_in := by
      have h1 : (M_max + 1) + n + 1 ≤ 3 * R := by omega
      have hpow : 3 ≤ R ^ 4 := by
        calc 3 = 3 * 1 := (mul_one 3).symm
          _ ≤ R * R ^ 3 := Nat.mul_le_mul hR3 (Nat.one_le_pow 3 R (by omega))
          _ = R ^ 4 := by ring
      calc (M_max + 1) + n + 1 ≤ 3 * R := h1
        _ ≤ R ^ 4 * R := Nat.mul_le_mul_right R hpow
        _ = R ^ 5 * 1 := by ring
        _ ≤ R ^ 5 * wireSize C_in := Nat.mul_le_mul_left _ hW1
    exact ((show _ + (M_max + 1) + n + 1 = _ + ((M_max + 1) + n + 1) by ring).le.trans
      (Nat.add_le_add (hs1.trans hs2) hR_le5)).trans_eq (by ring)
  clear hRS_def
  have hinner : wireSize RS + 4 * (n + 1) ^ 2 ≤ 21 * R ^ 5 * wireSize C_in := by
    have hn2 : 4 * (n + 1) ^ 2 ≤ 4 * R ^ 2 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
    have hR2_le5 : 4 * R ^ 2 ≤ 4 * R ^ 5 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) (by omega))
    have h4 : 4 * (n + 1) ^ 2 ≤ 4 * R ^ 5 * wireSize C_in :=
      (hn2.trans hR2_le5).trans ((mul_one _).symm.le.trans (Nat.mul_le_mul_left _ hW1))
    exact (Nat.add_le_add hraw h4).trans_eq (by ring)
  have hmul_out := Nat.mul_le_mul hnodes_le hinner
  have hR_le6 : ((D + q * e + 1) * (M_max + 1) + 1) + n + 1 ≤ R ^ 6 * wireSize C_in := by
    have h1 : ((D + q * e + 1) * (M_max + 1) + 1) + n + 1 ≤ 2 * R := by omega
    have hpow : 2 ≤ R ^ 5 := by
      calc 2 ≤ 3 * 1 := by omega
        _ ≤ R * R ^ 4 := Nat.mul_le_mul hR3 (Nat.one_le_pow 4 R (by omega))
        _ = R ^ 5 := by ring
    calc ((D + q * e + 1) * (M_max + 1) + 1) + n + 1 ≤ 2 * R := h1
      _ ≤ R ^ 5 * R := Nat.mul_le_mul_right R hpow
      _ = R ^ 6 * 1 := by ring
      _ ≤ R ^ 6 * wireSize C_in := Nat.mul_le_mul_left _ hW1
  exact ((show _ + ((D + q * e + 1) * (M_max + 1) + 1) + n + 1 =
      _ + (((D + q * e + 1) * (M_max + 1) + 1) + n + 1) by ring).le.trans
    (Nat.add_le_add hmul_out hR_le6)).trans
    (by
      rw [show R * (21 * R ^ 5 * wireSize C_in) + R ^ 6 * wireSize C_in =
          22 * (R ^ 6 * wireSize C_in) by ring,
        show 24 * R ^ 6 * wireSize C_in = 24 * (R ^ 6 * wireSize C_in) by ring]
      exact Nat.mul_le_mul_right _ (by omega))

/-- **Constant-depth `SPFormula` closure for simple implicit power-series roots** in zero or large
characteristic. -/
theorem exists_spFormula_implicit_root {F : Type*} [Field F] {n d D : ℕ}
    (hchar : CharZeroOrGt F ((D + 2) * (2 * d + 1)))
    (F_in : SPFormula F (n + 1)) (hD : F_in.polynomial.totalDegree ≤ D)
    {φ : MvPowerSeries (Fin n) F} {α : F}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hroot : MvPolynomial.aeval (Fin.lastCases φ MvPowerSeries.X) F_in.polynomial = 0)
    (hα_eq : MvPolynomial.constantCoeff (MvPolynomial.pderiv (Fin.last n) F_in.polynomial) = α)
    (hα : α ≠ 0) :
    ∃ F_out : SPFormula F n,
      F_out.polynomial = MvPowerSeries.truncTotal (d + 1) φ ∧
      F_out.productDepth ≤ F_in.productDepth + 3 ∧
      F_out.nodeCount ≤ 24 * ((D + 2) * (2 * d + 1) + 2) ^ 5 * F_in.nodeCount := by
  have nodes : Fin ((D + 1 * 1 + 1) * (2 * d + 1) + 1) ↪ F :=
    hchar.natNodes (by simp)
  let c : ℕ → F := fun m => (α ^ (m + 1))⁻¹
  refine ⟨implicitSeriesNodesFormula 1 1 (2 * d) d D c α nodes F_in, ?_,
    productDepth_implicitSeriesNodesFormula_le 1 1 (2 * d) d D c α nodes F_in,
    by simpa using nodeCount_implicitSeriesNodesFormula_le 1 1 (2 * d) d D c α nodes F_in⟩
  rw [polynomial_implicitSeriesNodesFormula 1 1 (2 * d) d D c α nodes hD,
    truncTotal_implicit_root_eq_sum hφ0 hroot hα_eq hα d, polyHasseDerivLast_one]
  congr 1
  have hrange : range (2 * d + 1) = insert 0 (Icc 1 (2 * d)) := by
    ext m; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  refine (add_eq_right.mpr (by norm_num)).trans ?_
  refine sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  have hz_nn : ¬ (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) * ((m : ℤ) + 1) - 2) < 0) := by omega
  have hz_nat : (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) * ((m : ℤ) + 1) - 2)).toNat = m - 1 := by omega
  dsimp only [c]
  rw [ite_eq_right hz_nn, hz_nat, mul_one, pow_one]

/-- **Constant-depth `SPCircuit` closure for simple implicit power-series roots** in zero or large
characteristic. -/
theorem exists_spCircuit_implicit_root {F : Type*} [Field F] {n d D : ℕ}
    (hchar : CharZeroOrGt F ((D + 2) * (2 * d + 1)))
    (C_in : SPCircuit F (n + 1)) (hD : C_in.polynomial.totalDegree ≤ D)
    {φ : MvPowerSeries (Fin n) F} {α : F}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hroot : MvPolynomial.aeval (Fin.lastCases φ MvPowerSeries.X) C_in.polynomial = 0)
    (hα_eq : MvPolynomial.constantCoeff (MvPolynomial.pderiv (Fin.last n) C_in.polynomial) = α)
    (hα : α ≠ 0) :
    ∃ C_out : SPCircuit F n,
      C_out.polynomial = MvPowerSeries.truncTotal (d + 1) φ ∧
      C_out.productDepth ≤ C_in.productDepth + 3 ∧
      C_out.depth ≤ C_in.depth + 11 ∧
      wireSize C_out ≤ 24 * ((D + 2) * (2 * d + 1) + n + 3) ^ 6 * wireSize C_in := by
  have nodes : Fin ((D + 1 * 1 + 1) * (2 * d + 1) + 1) ↪ F :=
    hchar.natNodes (by simp)
  let c : ℕ → F := fun m => (α ^ (m + 1))⁻¹
  refine ⟨implicitSeriesNodesCircuit 1 1 (2 * d) d D c α nodes C_in, ?_,
    productDepth_implicitSeriesNodesCircuit_le 1 1 (2 * d) d D c α nodes C_in,
    depth_implicitSeriesNodesCircuit_le 1 1 (2 * d) d D c α nodes C_in,
    by simpa using wireSize_implicitSeriesNodesCircuit_le 1 1 (2 * d) d D c α nodes C_in⟩
  rw [polynomial_implicitSeriesNodesCircuit 1 1 (2 * d) d D c α nodes hD,
    truncTotal_implicit_root_eq_sum hφ0 hroot hα_eq hα d, polyHasseDerivLast_one]
  congr 1
  have hrange : range (2 * d + 1) = insert 0 (Icc 1 (2 * d)) := by
    ext m; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  refine (add_eq_right.mpr (by norm_num)).trans ?_
  refine sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  have hz_nn : ¬ (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) * ((m : ℤ) + 1) - 2) < 0) := by omega
  have hz_nat : (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) * ((m : ℤ) + 1) - 2)).toNat = m - 1 := by omega
  dsimp only [c]
  rw [ite_eq_right hz_nn, hz_nat, mul_one, pow_one]

/-- **Positive-characteristic constant-depth `SPFormula` closure for implicit roots with
multiplicity** over any infinite extension `L / F` (e.g. `AlgebraicClosure F`). -/
theorem exists_spFormula_implicit_root_charP {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) [Field L] [Infinite L] [Algebra F L] {n d D ℓ e : ℕ}
    (he1 : 1 ≤ e) (hpe : Nat.Coprime p e)
    (F_in : SPFormula F (n + 1)) (hD : F_in.polynomial.totalDegree ≤ D)
    {Q : MvPowerSeries (Fin (n + 1)) L} {φ : MvPowerSeries (Fin n) L} {α : L}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q = α) (hα : α ≠ 0)
    (hfac : ((MvPolynomial.map (algebraMap F L) F_in.polynomial) : MvPowerSeries (Fin (n + 1)) L) =
      (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc φ) ^ (p ^ ℓ * e) * Q) :
    ∃ F_out : SPFormula L n,
      F_out.polynomial = MvPowerSeries.truncTotal (d + 1) (φ ^ (p ^ ℓ)) ∧
      F_out.productDepth ≤ F_in.productDepth + 3 ∧
      F_out.nodeCount ≤
        24 * ((D + p ^ ℓ * e + 1) * (2 * e * (d + p ^ ℓ) + 1) + 2) ^ 5 * F_in.nodeCount := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  let F_L : SPFormula L (n + 1) := mapSPFormula (algebraMap F L) F_in
  have hFL_poly : F_L.polynomial = MvPolynomial.map (algebraMap F L) F_in.polynomial :=
    polynomial_mapSPFormula (algebraMap F L) F_in
  have hFL_deg : F_L.polynomial.totalDegree ≤ D := by
    rw [hFL_poly]
    exact (totalDegree_map_le _ _).trans hD
  let M_max := 2 * e * (d + p ^ ℓ)
  let nodes : Fin ((D + p ^ ℓ * e + 1) * (M_max + 1) + 1) ↪ L :=
    Fin.valEmbedding.trans (Infinite.natEmbedding L)
  let c : ℕ → L := fun m => (e : L)⁻¹ * (α ^ (m + 1))⁻¹
  refine ⟨implicitSeriesNodesFormula (p ^ ℓ) e M_max d D c α nodes F_L, ?_,
    (productDepth_implicitSeriesNodesFormula_le _ _ _ _ _ _ _ _ _).trans
      (by simp [F_L]),
    (nodeCount_implicitSeriesNodesFormula_le _ _ _ _ _ _ _ _ _).trans
      (by simp [F_L, M_max])⟩
  rw [polynomial_implicitSeriesNodesFormula (p ^ ℓ) e M_max d D c α nodes hFL_deg, hFL_poly]
  exact (truncTotal_implicit_root_charP_eq_sum hp he1 hpe hφ0 hQ0 hα hfac d).symm

/-- **Positive-characteristic constant-depth `SPCircuit` closure for implicit roots with
multiplicity** over any infinite extension `L / F` (e.g. `AlgebraicClosure F`). -/
theorem exists_spCircuit_implicit_root_charP {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) [Field L] [Infinite L] [Algebra F L] {n d D ℓ e : ℕ}
    (he1 : 1 ≤ e) (hpe : Nat.Coprime p e)
    (C_in : SPCircuit F (n + 1)) (hD : C_in.polynomial.totalDegree ≤ D)
    {Q : MvPowerSeries (Fin (n + 1)) L} {φ : MvPowerSeries (Fin n) L} {α : L}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q = α) (hα : α ≠ 0)
    (hfac : ((MvPolynomial.map (algebraMap F L) C_in.polynomial) : MvPowerSeries (Fin (n + 1)) L) =
      (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc φ) ^ (p ^ ℓ * e) * Q) :
    ∃ C_out : SPCircuit L n,
      C_out.polynomial = MvPowerSeries.truncTotal (d + 1) (φ ^ (p ^ ℓ)) ∧
      C_out.productDepth ≤ C_in.productDepth + 3 ∧
      C_out.depth ≤ C_in.depth + 11 ∧
      wireSize C_out ≤
        24 * ((D + p ^ ℓ * e + 1) * (2 * e * (d + p ^ ℓ) + 1) + n + 3) ^ 6 * wireSize C_in := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  let C_L : SPCircuit L (n + 1) := mapSPCircuit (algebraMap F L) C_in
  have hCL_poly : C_L.polynomial = MvPolynomial.map (algebraMap F L) C_in.polynomial :=
    polynomial_mapSPCircuit (algebraMap F L) C_in
  have hCL_deg : C_L.polynomial.totalDegree ≤ D := by
    rw [hCL_poly]
    exact (totalDegree_map_le _ _).trans hD
  let M_max := 2 * e * (d + p ^ ℓ)
  let nodes : Fin ((D + p ^ ℓ * e + 1) * (M_max + 1) + 1) ↪ L :=
    Fin.valEmbedding.trans (Infinite.natEmbedding L)
  let c : ℕ → L := fun m => (e : L)⁻¹ * (α ^ (m + 1))⁻¹
  refine ⟨implicitSeriesNodesCircuit (p ^ ℓ) e M_max d D c α nodes C_L, ?_,
    (productDepth_implicitSeriesNodesCircuit_le _ _ _ _ _ _ _ _ _).trans (by simp [C_L]),
    (depth_implicitSeriesNodesCircuit_le _ _ _ _ _ _ _ _ _).trans (by simp [C_L]),
    (wireSize_implicitSeriesNodesCircuit_le _ _ _ _ _ _ _ _ _).trans (by simp [C_L, M_max])⟩
  rw [polynomial_implicitSeriesNodesCircuit (p ^ ℓ) e M_max d D c α nodes hCL_deg, hCL_poly]
  exact (truncTotal_implicit_root_charP_eq_sum hp he1 hpe hφ0 hQ0 hα hfac d).symm

end ImplicitRootCircuits

end PaperLib.Computability.Circuit
