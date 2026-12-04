/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# `p`-adic Zeros of Cubic Forms (Lewis's Theorem)

This module proves D. J. Lewis's theorem (1952) that every homogeneous cubic polynomial in at least
`10` variables over `ℚ_[p]` (or `ℤ_[p]` / `ℤ`) admits a nontrivial `p`-adic zero for every prime
`p` (including `p = 2` and `p = 3`), together with the classical `9`-variable `2`-adic
counterexample built from the `𝔽₈ / 𝔽₂` norm form demonstrating that `10` variables is sharp.

## Main definitions

* `PaperLib.MvPolynomial.succShift`: iterated `Fin.succ` index shift `Fin m → Fin (m + k)` sending
  `i` to `i + k`.
* `PaperLib.CubicForm.normFormF8`: integral lift of the `𝔽₈ / 𝔽₂` norm form in `3` variables,
  anisotropic modulo `2`.
* `PaperLib.CubicForm.lewisCounterexample9`: explicit `9`-variable integral cubic form
  `N(x₀,x₁,x₂) + 2 N(x₃,x₄,x₅) + 4 N(x₆,x₇,x₈)` with no nontrivial zero in `ℚ_[2]⁹`.

## Main results

* `PaperLib.MvPolynomial.exists_padic_norm_eval_ge_of_forall_ne_zero`: uniform lower bound
  `(p : ℝ) ^ (-M)` for `‖eval v C‖` on the `p`-adic unit sphere when `C` has no nontrivial zero in
  `σ → ℤ_[p]`.
* `PaperLib.MvPolynomial.exists_unit_eval_padicInt_eq_zero_of_eval_toZMod_pderiv_ne_zero`:
  multivariate Hensel lifting of a nonzero mod-`p` non-singular zero to a unit `p`-adic integer
  zero.
* `PaperLib.MvPolynomial.succShift_zero`, `PaperLib.MvPolynomial.succShift_succ`,
  `PaperLib.MvPolynomial.val_succShift`,
  `PaperLib.MvPolynomial.exists_isUnit_det_aeval_eq_rename_succShift`: over `ZMod p`, any
  homogeneous cubic form in `m + k` variables (`3 ≤ m`) whose zeros are all singular transforms by
  `GL (Fin (m + k)) (ZMod p)` into a cubic form in the last `m` variables.
* `PaperLib.MvPolynomial.exists_unit_eval_padicInt_eq_zero_of_isHomogeneous_three`: Lewis's theorem
  over `ℤ_[p]` when `10 ≤ Fintype.card σ`.
* `PaperLib.MvPolynomial.exists_ne_zero_eval_padic_eq_zero_of_isHomogeneous_three`: Lewis's theorem
  over `ℚ_[p]` when `10 ≤ Fintype.card σ`.
* `PaperLib.MvPolynomial.exists_ne_zero_eval₂_padic_eq_zero_of_isHomogeneous_three`: Lewis's
  theorem for integral cubic forms `MvPolynomial σ ℤ` evaluated in `ℚ_[p]` when
  `10 ≤ Fintype.card σ`.
* `PaperLib.CubicForm.normFormF8_def`, `PaperLib.CubicForm.eval₂_normFormF8`,
  `PaperLib.CubicForm.eval_normFormF8`, `PaperLib.CubicForm.isHomogeneous_normFormF8`,
  `PaperLib.CubicForm.eval₂_zmod_two_normFormF8_eq_zero_iff`: definitional identity, evaluation,
  homogeneity, and mod-`2` anisotropy of `PaperLib.CubicForm.normFormF8`.
* `PaperLib.CubicForm.lewisCounterexample9_def`, `PaperLib.CubicForm.eval₂_lewisCounterexample9`,
  `PaperLib.CubicForm.isHomogeneous_lewisCounterexample9`,
  `PaperLib.CubicForm.eval₂_padic_lewisCounterexample9_ne_zero`: definitional identity, block
  evaluation, homogeneity, and `2`-adic anisotropy of `PaperLib.CubicForm.lewisCounterexample9`.

## References

* D. R. Heath-Brown, *Cubic Forms in Ten Variables*, Proceedings of the London Mathematical
  Society, 1983. DOI `10.1112/plms/s3-47.2.225`.
* H. Davenport, *Cubic forms in sixteen variables*, Proceedings of the Royal Society of London A,
  1963. DOI `10.1098/rspa.1963.0054`.
* J.-P. Serre, *A Course in Arithmetic*, Springer, 1973. DOI `10.1007/978-1-4684-9884-4`.
* H. Davenport and T. D. Browning, *Analytic Methods for Diophantine Equations and Diophantine
  Inequalities*, Cambridge University Press, 2005. DOI `10.1017/cbo9780511542893`.
-/

public section

private lemma finsupp_degree_of_weight_one {σ : Type*} {m : σ →₀ ℕ} {d : ℕ}
    (hm : (Finsupp.weight 1) m = d) : m.degree = d := by
  rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]; exact hm

private lemma mvPoly_map_eval {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (x : σ → R) (P : MvPolynomial σ R) :
    φ (MvPolynomial.eval x P) = MvPolynomial.eval (fun j ↦ φ (x j)) (P.map φ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P j hP => simp [map_mul, hP]

private lemma mvPoly_eval_smul {R σ : Type*} [CommSemiring R]
    (c : R) (y : σ → R) (F : MvPolynomial σ R) :
    MvPolynomial.eval y (c • F) = c * MvPolynomial.eval y F := by
  rw [← MvPolynomial.C_mul', map_mul, MvPolynomial.eval_C]

private lemma mvPoly_eval_smul_vec {R σ : Type*} [CommSemiring R] {d : ℕ}
    {C : MvPolynomial σ R} (hC : C.IsHomogeneous d) (c : R) (v : σ → R) :
    MvPolynomial.eval (c • v) C = c ^ d * MvPolynomial.eval v C := by
  induction hC using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add P Q _ _ hP hQ => simp [map_add, hP, hQ, mul_add]
  | monomial m r hm =>
    have hmd := finsupp_degree_of_weight_one hm
    simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [Finsupp.prod_mul, ← mul_assoc, mul_comm r, mul_assoc]
    congr 1
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hmd]

private lemma exists_unit_padicInt_smul_of_ne_zero {p : ℕ} [Fact p.Prime] {σ : Type*} [Finite σ]
    {v : σ → ℚ_[p]} (hv : v ≠ 0) :
    ∃ (c : ℚ_[p]) (w : σ → ℤ_[p]), c ≠ 0 ∧ (∃ i : σ, ‖w i‖ = 1) ∧
      v = fun j ↦ c * (w j : ℚ_[p]) := by
  let _ := Fintype.ofFinite σ
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hv
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : σ ↦ ‖v i‖)
    ⟨i₁, Finset.mem_univ i₁⟩
  have hvi₀_ne : v i₀ ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (norm_pos_iff.mpr hi₁) (hi₀_max i₁ (Finset.mem_univ i₁)))
  have hle : ∀ j : σ, ‖v j / v i₀‖ ≤ 1 := fun j ↦ by
    rw [norm_div]; exact div_le_one_of_le₀ (hi₀_max j (Finset.mem_univ j)) (norm_nonneg _)
  let w : σ → ℤ_[p] := fun j ↦ Padic.lift (v j / v i₀) (hle j)
  have hwi₀ : ‖w i₀‖ = 1 := by
    rw [PadicInt.norm_lift, div_self hvi₀_ne, norm_one]
  refine ⟨v i₀, w, hvi₀_ne, ⟨i₀, hwi₀⟩, ?_⟩
  ext j; simp [w, mul_div_cancel₀ _ hvi₀_ne]

namespace PaperLib.MvPolynomial

/-! ### Uniform lower bound on the `p`-adic unit sphere -/

private lemma continuous_eval_of_isHomogeneous {p : ℕ} [Fact p.Prime] {σ : Type*} {d : ℕ}
    {C : MvPolynomial σ ℤ_[p]} (hC : C.IsHomogeneous d) :
    Continuous fun v : σ → ℤ_[p] ↦ MvPolynomial.eval v C := by
  induction hC using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simpa only [map_zero] using continuous_const
  | add P Q _ _ hP hQ =>
    have hadd : (fun v : σ → ℤ_[p] ↦ MvPolynomial.eval v (P + Q)) =
        fun v ↦ MvPolynomial.eval v P + MvPolynomial.eval v Q := by ext v; simp
    rw [hadd]; exact hP.add hQ
  | monomial m r _ =>
    have hfn : (fun v : σ → ℤ_[p] ↦ MvPolynomial.eval v (MvPolynomial.monomial m r)) =
        fun v ↦ r * ∏ i ∈ m.support, v i ^ m i := by
      ext v; simp [MvPolynomial.eval_monomial, Finsupp.prod]
    rw [hfn]
    have hprod : ∀ s : Finset σ, Continuous fun v : σ → ℤ_[p] ↦ ∏ i ∈ s, v i ^ m i := by
      classical
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert i s his ih =>
        have hins : (fun v : σ → ℤ_[p] ↦ ∏ j ∈ insert i s, v j ^ m j) =
            fun v ↦ v i ^ m i * ∏ j ∈ s, v j ^ m j := by ext v; simp [Finset.prod_insert his]
        rw [hins]; exact ((continuous_apply i).pow (m i)).mul ih
    exact continuous_const.mul (hprod m.support)

/-- If a homogeneous polynomial `C : MvPolynomial σ ℤ_[p]` has no nonzero zero in `σ → ℤ_[p]`,
then `‖MvPolynomial.eval v C‖` is bounded below on `{v | ∃ i, ‖v i‖ = 1}` by `(p : ℝ) ^ (-(M : ℤ))`
for some `M : ℕ`. -/
theorem exists_padic_norm_eval_ge_of_forall_ne_zero
    {p : ℕ} [Fact p.Prime] {σ : Type*} [Finite σ] {d : ℕ}
    {C : MvPolynomial σ ℤ_[p]} (hC : C.IsHomogeneous d)
    (haniso : ∀ v : σ → ℤ_[p], v ≠ 0 → MvPolynomial.eval v C ≠ 0) :
    ∃ M : ℕ, ∀ v : σ → ℤ_[p], (∃ i : σ, ‖v i‖ = 1) →
      (p : ℝ) ^ (-(M : ℤ)) ≤ ‖MvPolynomial.eval v C‖ := by
  let S : Set (σ → ℤ_[p]) := {v | ∃ i : σ, ‖v i‖ = 1}
  by_cases hS : S.Nonempty
  · have hS_eq : S = ⋃ i : σ, {v : σ → ℤ_[p] | ‖v i‖ = 1} := by ext v; simp [S]
    have hS_closed : IsClosed S := hS_eq ▸ isClosed_iUnion_of_finite fun i ↦
      isClosed_eq (continuous_norm.comp (continuous_apply i)) continuous_const
    have hcont : Continuous fun v : σ → ℤ_[p] ↦ ‖MvPolynomial.eval v C‖ :=
      continuous_norm.comp (continuous_eval_of_isHomogeneous hC)
    obtain ⟨v₀, hv₀S, hv₀min⟩ := hS_closed.isCompact.exists_isMinOn hS hcont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := by
      obtain ⟨i, hi⟩ := hv₀S
      exact fun h0 ↦ by simp [h0] at hi
    obtain ⟨M, hM⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr (haniso v₀ hv₀_ne))
    exact ⟨M, fun v hv ↦ hM.le.trans (hv₀min hv)⟩
  · exact ⟨0, fun v hv ↦ False.elim (hS ⟨v, hv⟩)⟩

/-! ### Multivariate Hensel lifting of non-singular mod-`p` zeros -/

private lemma padicInt_toZMod_eq_zero_iff_norm_lt_one {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

private lemma padicInt_norm_eq_one_of_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : PadicInt.toZMod x ≠ 0) : ‖x‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one x)
    (not_lt.mp (mt (padicInt_toZMod_eq_zero_iff_norm_lt_one x).mpr hx))

private lemma derivative_aeval_update_X {R σ : Type*} [CommRing R] [DecidableEq σ]
    (y₀ : σ → R) (i : σ) (F : MvPolynomial σ R) :
    (MvPolynomial.aeval (Function.update (fun j ↦ Polynomial.C (y₀ j)) i Polynomial.X) F).derivative
      = MvPolynomial.aeval (Function.update (fun j ↦ Polynomial.C (y₀ j)) i Polynomial.X)
          (MvPolynomial.pderiv i F) := by
  let g : σ → Polynomial R := Function.update (fun j ↦ Polynomial.C (y₀ j)) i Polynomial.X
  change (MvPolynomial.aeval g F).derivative = MvPolynomial.aeval g (MvPolynomial.pderiv i F)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP =>
    rw [map_mul, Polynomial.derivative_mul, hP, MvPolynomial.pderiv_mul, map_add, map_mul,
      MvPolynomial.aeval_X]
    congr 2
    by_cases hji : j = i
    · subst hji; simp [g]
    · simp [g, hji, MvPolynomial.pderiv_X_of_ne hji]

private lemma aeval_aeval_update_X {R σ : Type*} [CommRing R] [DecidableEq σ]
    (y₀ : σ → R) (i : σ) (z : R) (F : MvPolynomial σ R) :
    Polynomial.aeval z
      (MvPolynomial.aeval (Function.update (fun j ↦ Polynomial.C (y₀ j)) i Polynomial.X) F) =
      MvPolynomial.eval (Function.update y₀ i z) F := by
  rw [← MvPolynomial.coe_aeval_eq_eval]
  change ((Polynomial.aeval z).comp
    (MvPolynomial.aeval (Function.update (fun j ↦ Polynomial.C (y₀ j)) i Polynomial.X))) F =
    MvPolynomial.aeval (Function.update y₀ i z) F
  congr 1; apply MvPolynomial.algHom_ext; intro j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- **Multivariate Hensel lift of a non-singular mod-`p` zero.** If `F : MvPolynomial σ ℤ_[p]` has
a nonzero mod-`p` zero `ybar : σ → ZMod p` at which some partial derivative
`pderiv i (F.map PadicInt.toZMod)` does not vanish, then `F` admits a unit zero `y : σ → ℤ_[p]`
(`∃ j, ‖y j‖ = 1`). -/
theorem exists_unit_eval_padicInt_eq_zero_of_eval_toZMod_pderiv_ne_zero
    {p : ℕ} [Fact p.Prime] {σ : Type*} {F : MvPolynomial σ ℤ_[p]}
    {ybar : σ → ZMod p} (hybar : ybar ≠ 0) {i : σ}
    (hzero : MvPolynomial.eval ybar (F.map PadicInt.toZMod) = 0)
    (hderiv : MvPolynomial.eval ybar (MvPolynomial.pderiv i (F.map PadicInt.toZMod)) ≠ 0) :
    ∃ y : σ → ℤ_[p], (∃ j : σ, ‖y j‖ = 1) ∧ MvPolynomial.eval y F = 0 := by
  classical
  let y₀ : σ → ℤ_[p] := fun j ↦ ((ybar j).val : ℤ_[p])
  have hy₀_mod : (fun j ↦ PadicInt.toZMod (y₀ j)) = ybar := by ext j; simp [y₀]
  let f : Polynomial ℤ_[p] :=
    MvPolynomial.aeval (Function.update (fun j ↦ Polynomial.C (y₀ j)) i Polynomial.X) F
  have hf_val : Polynomial.aeval (y₀ i) f = MvPolynomial.eval y₀ F := by
    rw [aeval_aeval_update_X, Function.update_eq_self]
  have hf_deriv : Polynomial.aeval (y₀ i) f.derivative =
      MvPolynomial.eval y₀ (MvPolynomial.pderiv i F) := by
    rw [show f.derivative =
        (MvPolynomial.aeval (Function.update (fun j ↦ Polynomial.C (y₀ j)) i Polynomial.X)
          F).derivative from rfl,
      derivative_aeval_update_X, aeval_aeval_update_X, Function.update_eq_self]
  have hf_lt : ‖Polynomial.aeval (y₀ i) f‖ < 1 := by
    rw [← padicInt_toZMod_eq_zero_iff_norm_lt_one, hf_val, mvPoly_map_eval, hy₀_mod]
    exact hzero
  have hdf_one : ‖Polynomial.aeval (y₀ i) f.derivative‖ = 1 := by
    apply padicInt_norm_eq_one_of_toZMod_ne_zero
    rw [hf_deriv, mvPoly_map_eval, hy₀_mod, ← MvPolynomial.pderiv_map]; exact hderiv
  have hhensel : ‖Polynomial.aeval (y₀ i) f‖ < ‖Polynomial.aeval (y₀ i) f.derivative‖ ^ 2 := by
    rw [hdf_one, one_pow]; exact hf_lt
  obtain ⟨z, hz_zero, hz_dist, -, -⟩ := hensels_lemma hhensel
  let y : σ → ℤ_[p] := Function.update y₀ i z
  have hy_eval : MvPolynomial.eval y F = 0 := by rw [← aeval_aeval_update_X]; exact hz_zero
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hybar
  have hy_j₀ : PadicInt.toZMod (y j₀) ≠ 0 := by
    by_cases hji : j₀ = i
    · subst hji
      have hdist1 : ‖z - y₀ j₀‖ < 1 := by rwa [hdf_one] at hz_dist
      have hsub_mod : PadicInt.toZMod (z - y₀ j₀) = 0 :=
        (padicInt_toZMod_eq_zero_iff_norm_lt_one _).mpr hdist1
      have hz_mod : PadicInt.toZMod z = ybar j₀ := by
        rw [map_sub, sub_eq_zero] at hsub_mod; exact hsub_mod.trans (congrFun hy₀_mod j₀)
      simpa [y, hz_mod] using hj₀
    · simpa [y, hji, congrFun hy₀_mod j₀] using hj₀
  exact ⟨y, ⟨j₀, padicInt_norm_eq_one_of_toZMod_ne_zero hy_j₀⟩, hy_eval⟩

/-! ### Mod-`p` singular cubic variable elimination -/

/-- Iterated `Fin.succ` index shift `Fin m → Fin (m + k)` sending `i` to `i + k`. -/
@[expose]
def succShift : (k : ℕ) → {m : ℕ} → Fin m → Fin (m + k)
  | 0, _, i => i
  | k + 1, _, i => (succShift k i).succ

/-- Base case `succShift 0 i = i`. -/
@[simp, grind =] theorem succShift_zero {m : ℕ} (i : Fin m) : succShift 0 i = i := by rfl

/-- Recursive step `succShift (k + 1) i = (succShift k i).succ`. -/
@[simp, grind =] theorem succShift_succ (k : ℕ) {m : ℕ} (i : Fin m) :
    succShift (k + 1) i = (succShift k i).succ := by rfl

/-- Underlying natural number value `(succShift k i : ℕ) = (i : ℕ) + k`. -/
@[simp, grind =] theorem val_succShift (k : ℕ) {m : ℕ} (i : Fin m) :
    (succShift k i : ℕ) = (i : ℕ) + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [succShift_succ, ih, Nat.add_assoc]

private lemma succShift_injective (k : ℕ) {m : ℕ} :
    Function.Injective (succShift k (m := m)) := fun i j hij ↦ by
  have hval := congrArg Fin.val hij
  rw [val_succShift, val_succShift] at hval
  exact Fin.ext (Nat.add_right_cancel hval)

private noncomputable def linSub {R τ : Type*} [CommSemiring R] [Fintype τ]
    (T : Matrix τ τ R) : MvPolynomial τ R →ₐ[R] MvPolynomial τ R :=
  MvPolynomial.aeval (fun i ↦ ∑ j : τ, T i j • MvPolynomial.X j)

private lemma linSub_one {R τ : Type*} [CommSemiring R] [Fintype τ] [DecidableEq τ]
    (G : MvPolynomial τ R) : linSub (1 : Matrix τ τ R) G = G := by
  have h : linSub (1 : Matrix τ τ R) = AlgHom.id R (MvPolynomial τ R) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [linSub, Matrix.one_apply]
  exact DFunLike.congr_fun h G

private lemma linSub_mul {R τ : Type*} [CommSemiring R] [Fintype τ]
    (M N : Matrix τ τ R) (G : MvPolynomial τ R) :
    linSub N (linSub M G) = linSub (M * N) G := by
  have h : (linSub N).comp (linSub M) = linSub (M * N) := MvPolynomial.algHom_ext fun i ↦ by
    simp only [AlgHom.comp_apply, linSub, MvPolynomial.aeval_X, map_sum, map_smul,
      Finset.smul_sum, smul_smul, Matrix.mul_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_smul ..).symm
  exact DFunLike.congr_fun h G

private lemma eval_linSub {R τ : Type*} [CommSemiring R] [Fintype τ]
    (T : Matrix τ τ R) (v : τ → R) (G : MvPolynomial τ R) :
    MvPolynomial.eval v (linSub T G) = MvPolynomial.eval (Matrix.mulVec T v) G := by
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  have h : (MvPolynomial.aeval v).comp (linSub T) = MvPolynomial.aeval (Matrix.mulVec T v) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [linSub, Matrix.mulVec, dotProduct]
  exact DFunLike.congr_fun h G

private lemma isHomogeneous_linSub {R τ : Type*} [CommSemiring R] [Fintype τ]
    (T : Matrix τ τ R) {G : MvPolynomial τ R} {d : ℕ} (hG : G.IsHomogeneous d) :
    (linSub T G).IsHomogeneous d := by
  have hg : ∀ i : τ, (∑ j : τ, T i j • MvPolynomial.X (R := R) j).IsHomogeneous 1 := fun i ↦
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun j _ ↦ by
      rw [← MvPolynomial.C_mul']; exact MvPolynomial.isHomogeneous_C_mul_X (T i j) j
  simpa [linSub] using hG.aeval _ hg

private lemma pderiv_linSub {R τ : Type*} [CommRing R] [Fintype τ]
    (T : Matrix τ τ R) (G : MvPolynomial τ R) (k : τ) :
    MvPolynomial.pderiv k (linSub T G) =
      ∑ i : τ, T i k • linSub T (MvPolynomial.pderiv i G) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [linSub]
  | add P Q hP hQ => simp [map_add, hP, hQ, Finset.sum_add_distrib]
  | mul_X P r hP =>
    have hXr : MvPolynomial.pderiv k (linSub T (MvPolynomial.X r)) = MvPolynomial.C (T r k) := by
      simp [linSub, MvPolynomial.pderiv_X, Pi.single_apply, MvPolynomial.C_eq_smul_one]
    rw [map_mul, MvPolynomial.pderiv_mul, hP, hXr]
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, smul_add, Finset.sum_add_distrib,
      Finset.sum_mul, smul_mul_assoc]
    congr 1; symm; rw [Finset.sum_eq_single r]
    · simp [MvPolynomial.C_mul', mul_comm]
    · intro x _ hxr; simp [MvPolynomial.pderiv_X_of_ne hxr.symm]
    · intro hr; exact False.elim (hr (Finset.mem_univ r))

private lemma isHomogeneous_pderiv {R σ : Type*} [CommSemiring R] {F : MvPolynomial σ R}
    {d : ℕ} (hF : F.IsHomogeneous (d + 1)) (i : σ) :
    (MvPolynomial.pderiv i F).IsHomogeneous d := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hdeg := finsupp_degree_of_weight_one (hF (left_ne_zero_of_mul hm))
  rw [map_add, Finsupp.degree_single] at hdeg
  have hm_deg : m.degree = d := by omega
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
  exact hm_deg

private lemma eval_zero_of_isHomogeneous_ne_zero {R σ : Type*} [CommSemiring R]
    {F : MvPolynomial σ R} {d : ℕ} (hF : F.IsHomogeneous d) (hd : d ≠ 0) :
    MvPolynomial.eval 0 F = 0 := by
  rw [MvPolynomial.eval_zero]; exact hF.coeff_eq_zero (by simp [hd.symm])

private lemma exists_isUnit_det_mulVec_single_zero {K : Type*} [Field K] {n : ℕ}
    {u : Fin (n + 1) → K} (hu : u ≠ 0) :
    ∃ T : Matrix (Fin (n + 1)) (Fin (n + 1)) K,
      IsUnit T.det ∧ Matrix.mulVec T (Pi.single 0 1) = u := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
  let u' : Fin (n + 1) → K := u ∘ σ
  have hu'0 : u' 0 ≠ 0 := by simpa [u', σ] using hi₀
  let M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j ↦ if j = 0 then u' i else if i = j then 1 else 0
  let N₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j ↦
      if j = 0 then (if i = 0 then (u' 0)⁻¹ else -u' i * (u' 0)⁻¹)
      else if i = j then 1 else 0
  have hMN : M₀ * N₀ = 1 := by
    ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hk0 : k = 0
    · subst hk0; rw [Fin.sum_univ_succ]
      by_cases hi0 : i = 0
      · subst hi0; simp [M₀, N₀, (Fin.succ_ne_zero _).symm, mul_inv_cancel₀ hu'0]
      · obtain ⟨r, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
        rw [Finset.sum_eq_single r]
        · simp only [M₀, N₀, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]; ring
        · intro t _ htr
          simp [M₀, show r.succ ≠ t.succ from fun h ↦ htr (Fin.succ_inj.mp h).symm]
        · intro hr; exact False.elim (hr (Finset.mem_univ r))
    · rw [Finset.sum_eq_single k]
      · simp [M₀, N₀, hk0]
      · intro t _ htk; simp [N₀, hk0, htk]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hM₀_unit : IsUnit M₀.det := Matrix.isUnit_det_of_right_inverse hMN
  have hM₀_vec : Matrix.mulVec M₀ (Pi.single 0 1) = u' := by
    ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
    · simp [M₀]
    · intro j _ hj0; simp [Pi.single_eq_of_ne hj0]
    · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
  refine ⟨M₀.submatrix σ id, ?_, ?_⟩
  · rw [Matrix.det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;>
      simp [hsign, hM₀_unit.ne_zero]
  · ext i; simpa [u', σ, Matrix.mulVec, dotProduct] using congrFun hM₀_vec (σ i)

private lemma finSuccEquiv_rename_succ {R : Type*} [CommSemiring R] {n : ℕ}
    (Q : MvPolynomial (Fin n) R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ Q) = Polynomial.C Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add P S hP hS => simp [map_add, hP, hS]
  | mul_X P j hP => simp [map_mul, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ, hP]

private lemma pderiv_zero_rename_succ {R : Type*} [CommSemiring R] {n : ℕ}
    (Q : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv 0 (MvPolynomial.rename Fin.succ Q) = 0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P S hP hS => simp [map_add, hP, hS]
  | mul_X P j hP =>
    simp [map_mul, hP, MvPolynomial.rename_X, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j)]

private lemma eq_zero_of_isHomogeneous_one_of_coeff_single {R : Type*} [CommSemiring R] {n : ℕ}
    {L : MvPolynomial (Fin n) R} (hL : L.IsHomogeneous 1)
    (hsingle : ∀ j : Fin n, L.coeff (Finsupp.single j 1) = 0) : L = 0 := by
  ext m; change L.coeff m = 0
  by_contra hm_ne
  have hm_deg : m.degree = 1 := finsupp_degree_of_weight_one (hL hm_ne)
  have hsupp_ne : m.support.Nonempty := by
    by_contra hempty
    simp [Finset.not_nonempty_iff_eq_empty.mp hempty, Finsupp.degree_apply] at hm_deg
  obtain ⟨j, hj⟩ := hsupp_ne
  have hmj_pos : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
  have hm_eq : m = Finsupp.single j 1 := by
    ext k
    by_cases hkj : k = j
    · subst hkj
      have hle : m k ≤ 1 := hm_deg ▸ Finsupp.degree_apply m ▸
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
      simp [Nat.le_antisymm hle hmj_pos]
    · simp only [Finsupp.single_apply, show j ≠ k from Ne.symm hkj, ↓reduceIte]
      by_contra hmk
      have hsum_ge : 2 ≤ m.degree := by
        rw [Finsupp.degree_apply]
        calc 2 ≤ m k + m j := Nat.add_le_add (Nat.one_le_iff_ne_zero.mpr hmk) hmj_pos
          _ = ∑ x ∈ ({k, j} : Finset (Fin n)), m x := (Finset.sum_pair hkj).symm
          _ ≤ ∑ x ∈ m.support, m x := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.insert_subset (Finsupp.mem_support_iff.mpr hmk)
                (Finset.singleton_subset_iff.mpr hj)) (fun _ _ _ ↦ Nat.zero_le _)
      omega
  exact hm_ne (hm_eq ▸ hsingle j)

private lemma eq_rename_succ_of_isHomogeneous_three_of_singular {K : Type*} [Field K] {n : ℕ}
    {H : MvPolynomial (Fin (n + 1)) K} (hH : H.IsHomogeneous 3)
    (hzero_e0 : MvPolynomial.eval (Pi.single 0 1) H = 0)
    (hsing : ∀ x : Fin (n + 1) → K, MvPolynomial.eval x H = 0 →
      ∀ i : Fin (n + 1), MvPolynomial.eval x (MvPolynomial.pderiv i H) = 0) :
    ∃ R₀ : MvPolynomial (Fin n) K,
      R₀.IsHomogeneous 3 ∧ H = MvPolynomial.rename Fin.succ R₀ := by
  let P := MvPolynomial.finSuccEquiv K n H
  let R₀ := P.coeff 0; let Q := P.coeff 1; let L := P.coeff 2; let C₃ := P.coeff 3
  have hR₀ : R₀.IsHomogeneous 3 := hH.finSuccEquiv_coeff_isHomogeneous 0 3 rfl
  have hQ : Q.IsHomogeneous 2 := hH.finSuccEquiv_coeff_isHomogeneous 1 2 rfl
  have hL : L.IsHomogeneous 1 := hH.finSuccEquiv_coeff_isHomogeneous 2 1 rfl
  have hC₃ : C₃.IsHomogeneous 0 := hH.finSuccEquiv_coeff_isHomogeneous 3 0 rfl
  have hH_decomp :
      H = MvPolynomial.rename Fin.succ R₀ + MvPolynomial.X 0 * MvPolynomial.rename Fin.succ Q +
        MvPolynomial.X 0 ^ 2 * MvPolynomial.rename Fin.succ L +
        MvPolynomial.X 0 ^ 3 * MvPolynomial.rename Fin.succ C₃ := by
    apply (MvPolynomial.finSuccEquiv K n).injective
    simp only [map_add, map_mul, map_pow, finSuccEquiv_rename_succ,
      MvPolynomial.finSuccEquiv_X_zero]
    ext k d
    have hdeg_le : P.natDegree ≤ 3 :=
      (MvPolynomial.natDegree_finSuccEquiv H).le.trans
        ((MvPolynomial.degreeOf_le_totalDegree H 0).trans hH.totalDegree_le)
    rcases k with _ | _ | _ | _ | k
    · simp [P, R₀, Q, L, C₃]
    · simp [P, R₀, Q, L, C₃]
    · simp [P, R₀, Q, L, C₃]
    · simp [P, R₀, Q, L, C₃]
    · have hPk : P.coeff (k + 4) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 4)
      simp [P, R₀, Q, L, C₃, hPk]
  have he0_eq : (Pi.single 0 (1 : K) : Fin (n + 1) → K) = Fin.cons 1 0 := by
    ext i; refine Fin.cases (by simp) (fun _ ↦ by simp) i
  have hC₃_eq : C₃ = MvPolynomial.C (C₃.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin n)).mpr hC₃)
  have hC₃_zero : C₃ = 0 := by
    have hev := hzero_e0
    rw [he0_eq, hH_decomp, hC₃_eq] at hev
    simp only [map_add, map_mul, map_pow, MvPolynomial.eval_X, Fin.cons_zero,
      MvPolynomial.eval_rename, Function.comp_def, Fin.cons_succ, MvPolynomial.rename_C,
      MvPolynomial.eval_C, one_pow, one_mul,
      eval_zero_of_isHomogeneous_ne_zero hR₀ (by decide),
      eval_zero_of_isHomogeneous_ne_zero hQ (by decide),
      eval_zero_of_isHomogeneous_ne_zero hL (by decide), add_zero, zero_add] at hev
    rw [hC₃_eq, hev, map_zero]
  have hH_red2 : H = MvPolynomial.rename Fin.succ R₀ +
      MvPolynomial.X 0 * MvPolynomial.rename Fin.succ Q +
      MvPolynomial.X 0 ^ 2 * MvPolynomial.rename Fin.succ L := by simpa [hC₃_zero] using hH_decomp
  have hL_zero : L = 0 := eq_zero_of_isHomogeneous_one_of_coeff_single hL fun j ↦ by
    have hpj := hsing (Pi.single 0 1) hzero_e0 j.succ
    rw [he0_eq, hH_red2] at hpj
    simp only [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j).symm, mul_zero, zero_mul, add_zero,
      zero_add, MvPolynomial.pderiv_rename (Fin.succ_injective n), map_mul, map_pow,
      MvPolynomial.eval_X, Fin.cons_zero, MvPolynomial.eval_rename, Function.comp_def,
      Fin.cons_succ, one_pow, one_mul,
      eval_zero_of_isHomogeneous_ne_zero (isHomogeneous_pderiv hR₀ j) (by decide),
      eval_zero_of_isHomogeneous_ne_zero (isHomogeneous_pderiv hQ j) (by decide)] at hpj
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv] at hpj
    simpa using hpj
  have hH_red1 : H = MvPolynomial.rename Fin.succ R₀ +
      MvPolynomial.X 0 * MvPolynomial.rename Fin.succ Q := by simpa [hL_zero] using hH_red2
  have hp0 : MvPolynomial.pderiv 0 H = MvPolynomial.rename Fin.succ Q := by
    rw [hH_red1, map_add, pderiv_zero_rename_succ, zero_add, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_self, one_mul, pderiv_zero_rename_succ, mul_zero, add_zero]
  have hQ_eval : ∀ z : Fin n → K, MvPolynomial.eval z Q = 0 := fun z ↦ by
    by_contra hQz
    let y : Fin (n + 1) → K := Fin.cons (-MvPolynomial.eval z R₀ / MvPolynomial.eval z Q) z
    have hy_zero : MvPolynomial.eval y H = 0 := by
      rw [hH_red1]
      simp only [y, map_add, map_mul, MvPolynomial.eval_X, Fin.cons_zero,
        MvPolynomial.eval_rename, Function.comp_def, Fin.cons_succ]
      rw [div_mul_cancel₀ _ hQz, add_neg_cancel]
    have hy_p0 := hsing y hy_zero 0
    rw [hp0] at hy_p0
    simp only [y, MvPolynomial.eval_rename, Function.comp_def, Fin.cons_succ] at hy_p0
    exact hQz hy_p0
  have hQ_zero : Q = 0 := hQ.eq_zero_of_forall_eval_eq_zero_of_le_card hQ_eval
    (Cardinal.two_le_iff.mpr ⟨0, 1, zero_ne_one⟩)
  exact ⟨R₀, hR₀, by simpa [hQ_zero] using hH_red1⟩

private def liftSuccMatrix {R : Type*} [Zero R] [One R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ A i' j') j) i

private lemma liftSuccMatrix_one {R : Type*} [Zero R] [One R] {n : ℕ} :
    liftSuccMatrix (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j; refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;>
    simp [liftSuccMatrix, Matrix.one_apply, (Fin.succ_ne_zero _).symm]

private lemma liftSuccMatrix_mul {R : Type*} [Semiring R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    liftSuccMatrix (A * B) = liftSuccMatrix A * liftSuccMatrix B := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;> simp [liftSuccMatrix, Matrix.mul_apply]

private lemma isUnit_det_liftSuccMatrix {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A.det) :
    IsUnit (liftSuccMatrix A).det :=
  Matrix.isUnit_det_of_right_inverse <| by
    rw [← liftSuccMatrix_mul, Matrix.mul_nonsing_inv A hA, liftSuccMatrix_one]

private lemma linSub_liftSuccMatrix_rename_succ {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (Q : MvPolynomial (Fin n) R) :
    linSub (liftSuccMatrix A) (MvPolynomial.rename Fin.succ Q) =
      MvPolynomial.rename Fin.succ (linSub A Q) := by
  have h : (linSub (liftSuccMatrix A)).comp (MvPolynomial.rename Fin.succ) =
      (MvPolynomial.rename Fin.succ).comp (linSub A) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [linSub, liftSuccMatrix, Fin.sum_univ_succ]
  exact DFunLike.congr_fun h Q

private lemma exists_isUnit_det_aeval_eq_rename_succ_step
    {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 3 ≤ n)
    {G : MvPolynomial (Fin (n + 1)) (ZMod p)} (hG : G.IsHomogeneous 3)
    (hsing : ∀ x : Fin (n + 1) → ZMod p, MvPolynomial.eval x G = 0 →
      ∀ i : Fin (n + 1), MvPolynomial.eval x (MvPolynomial.pderiv i G) = 0) :
    ∃ (T : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) (R₀ : MvPolynomial (Fin n) (ZMod p)),
      IsUnit T.det ∧ R₀.IsHomogeneous 3 ∧
      (∀ z : Fin n → ZMod p, MvPolynomial.eval z R₀ = 0 →
        ∀ j : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv j R₀) = 0) ∧
      linSub T G = MvPolynomial.rename Fin.succ R₀ := by
  by_cases hG0 : G = 0
  · exact ⟨1, 0, by simp, MvPolynomial.isHomogeneous_zero _ _ 3, fun _ _ _ ↦ by simp,
      by simp [hG0]⟩
  · have hdeg_lt : G.totalDegree < Fintype.card (Fin (n + 1)) := by
      have hle := hG.totalDegree_le; rw [Fintype.card_fin]; omega
    have hdvd := char_dvd_card_solutions p hdeg_lt
    let z0 : { x : Fin (n + 1) → ZMod p // MvPolynomial.eval x G = 0 } :=
      ⟨0, eval_zero_of_isHomogeneous_ne_zero hG (by decide)⟩
    have hp_le : p ≤ Fintype.card { x : Fin (n + 1) → ZMod p // MvPolynomial.eval x G = 0 } :=
      Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨z0⟩) hdvd
    have : Nontrivial { x : Fin (n + 1) → ZMod p // MvPolynomial.eval x G = 0 } :=
      Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (Fact.out : p.Prime).one_lt hp_le)
    obtain ⟨u_sub, hu_ne_z0⟩ := exists_ne z0
    obtain ⟨T, hT_unit, hT_vec⟩ :=
      exists_isUnit_det_mulVec_single_zero (fun h : u_sub.1 = 0 ↦ hu_ne_z0 (Subtype.ext h))
    let H := linSub T G
    have hH_e0 : MvPolynomial.eval (Pi.single 0 1) H = 0 := by
      rw [eval_linSub, hT_vec]; exact u_sub.2
    have hH_sing : ∀ x : Fin (n + 1) → ZMod p, MvPolynomial.eval x H = 0 →
        ∀ k : Fin (n + 1), MvPolynomial.eval x (MvPolynomial.pderiv k H) = 0 := fun x hx k ↦ by
      rw [eval_linSub] at hx; rw [pderiv_linSub, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [mvPoly_eval_smul, eval_linSub, hsing (Matrix.mulVec T x) hx i, mul_zero]
    obtain ⟨R₀, hR₀_hom, hHR₀⟩ :=
      eq_rename_succ_of_isHomogeneous_three_of_singular (isHomogeneous_linSub T hG) hH_e0 hH_sing
    have hHR₀' : H = MvPolynomial.rename Fin.succ R₀ := hHR₀
    refine ⟨T, R₀, hT_unit, hR₀_hom, fun z hz j ↦ ?_, hHR₀⟩
    have hx0 : MvPolynomial.eval (Fin.cons 0 z) H = 0 := by
      rw [hHR₀', MvPolynomial.eval_rename]; exact hz
    have hp := hH_sing (Fin.cons 0 z) hx0 j.succ
    rwa [hHR₀', MvPolynomial.pderiv_rename (Fin.succ_injective n), MvPolynomial.eval_rename] at hp

/-- **Iterated mod-`p` singular cubic variable elimination.** Over `ZMod p`, if a homogeneous cubic
polynomial `G` in `m + k` variables (`3 ≤ m`) has only singular zeros in `Fin (m + k) → ZMod p`,
then there exist an invertible matrix `B` over `ZMod p` and a homogeneous cubic polynomial `H` in
`m` variables such that `G` transformed along `B` equals `rename (succShift k) H`. -/
theorem exists_isUnit_det_aeval_eq_rename_succShift
    {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 3 ≤ m) (k : ℕ)
    {G : MvPolynomial (Fin (m + k)) (ZMod p)} (hG : G.IsHomogeneous 3)
    (hsing : ∀ x : Fin (m + k) → ZMod p, MvPolynomial.eval x G = 0 →
      ∀ i : Fin (m + k), MvPolynomial.eval x (MvPolynomial.pderiv i G) = 0) :
    ∃ (B : Matrix (Fin (m + k)) (Fin (m + k)) (ZMod p)) (H : MvPolynomial (Fin m) (ZMod p)),
      IsUnit B.det ∧ H.IsHomogeneous 3 ∧
      MvPolynomial.aeval (fun i ↦ ∑ j : Fin (m + k), B i j • MvPolynomial.X j) G =
        MvPolynomial.rename (succShift k) H := by
  induction k with
  | zero =>
    refine ⟨1, G, by simp, hG, ?_⟩
    rw [show succShift 0 = (id : Fin m → Fin m) from rfl, MvPolynomial.rename_id_apply]
    exact linSub_one G
  | succ k ih =>
    obtain ⟨T₁, G₁, hT₁_unit, hG₁_hom, hG₁_sing, hTG₁⟩ :=
      exists_isUnit_det_aeval_eq_rename_succ_step (Nat.le_add_right_of_le hm) hG hsing
    obtain ⟨B', H, hB'_unit, hH_hom, hB'H⟩ := ih hG₁_hom hG₁_sing
    change linSub B' G₁ = MvPolynomial.rename (succShift k) H at hB'H
    refine ⟨T₁ * liftSuccMatrix B', H, ?_, hH_hom, ?_⟩
    · rw [Matrix.det_mul]; exact IsUnit.mul hT₁_unit (isUnit_det_liftSuccMatrix hB'_unit)
    · change linSub (T₁ * liftSuccMatrix B') G = MvPolynomial.rename (succShift (k + 1)) H
      rw [← linSub_mul, hTG₁, linSub_liftSuccMatrix_rename_succ, hB'H, MvPolynomial.rename_rename]
      rfl

/-! ### Proof of Lewis's theorem in `≥ 10` variables -/

private lemma forall_ne_zero_eval_ne_zero_of_not_exists_unit
    {p : ℕ} [Fact p.Prime] {σ : Type*} [Finite σ] {d : ℕ}
    {C : MvPolynomial σ ℤ_[p]} (hC : C.IsHomogeneous d)
    (hno : ¬∃ v : σ → ℤ_[p], (∃ i : σ, ‖v i‖ = 1) ∧ MvPolynomial.eval v C = 0) :
    ∀ v : σ → ℤ_[p], v ≠ 0 → MvPolynomial.eval v C ≠ 0 := by
  intro v hv hval
  let φ : ℤ_[p] →+* ℚ_[p] := algebraMap ℤ_[p] ℚ_[p]
  have hv_coe : (fun j ↦ φ (v j)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact fun h0 ↦ hi (PadicInt.coe_eq_zero.mp (congrFun h0 i))
  obtain ⟨c, w, hc_ne, hw_unit, hvw⟩ := exists_unit_padicInt_smul_of_ne_zero hv_coe
  have hmap : MvPolynomial.eval (fun j ↦ φ (v j)) (C.map φ) = 0 := by
    rw [← mvPoly_map_eval, hval, map_zero]
  have hw_eq : (fun j ↦ φ (v j)) = c • fun j ↦ φ (w j) := hvw
  rw [hw_eq, mvPoly_eval_smul_vec (hC.map φ)] at hmap
  have hw0 : MvPolynomial.eval (fun j ↦ φ (w j)) (C.map φ) = 0 :=
    (mul_eq_zero.mp hmap).resolve_left (pow_ne_zero d hc_ne)
  rw [← mvPoly_map_eval] at hw0
  exact hno ⟨w, hw_unit, PadicInt.coe_eq_zero.mp hw0⟩

private lemma valuation_intCast_eq_zero_of_not_dvd {p : ℕ} [Fact p.Prime] {b : ℤ}
    (hb_ne : b ≠ 0) (hnot_dvd : ¬(p : ℤ) ∣ b) : ((b : ℤ_[p])).valuation = 0 := by
  have hnorm1 : ‖(b : ℤ_[p])‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _)
      (not_lt.mp (mt PadicInt.norm_intCast_lt_one_iff.mp hnot_dvd))
  have hv := PadicInt.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hb_ne : (b : ℤ_[p]) ≠ 0)
  rw [hnorm1, ← zpow_zero (p : ℝ)] at hv
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hinj := zpow_right_injective₀ hp_pos hp1.ne' hv.symm
  omega

private lemma valuation_intCast_unit {p : ℕ} [Fact p.Prime] {u : ℤ} (hu : IsUnit u) :
    ((u : ℤ_[p])).valuation = 0 :=
  valuation_intCast_eq_zero_of_not_dvd hu.ne_zero fun hdvd ↦
    (Fact.out : p.Prime).not_dvd_one (Int.ofNat_dvd.mp (dvd_trans hdvd (isUnit_iff_dvd_one.mp hu)))

private lemma lewis_upper_bound_fin_ten
    {p : ℕ} [Fact p.Prime] {C₀ F : MvPolynomial (Fin 10) ℤ_[p]}
    {M a : ℕ} {g : Matrix (Fin 10) (Fin 10) ℤ} (hC₀ : C₀.IsHomogeneous 3)
    (hM : ∀ w : Fin 10 → ℤ_[p], (∃ i : Fin 10, ‖w i‖ = 1) →
      (p : ℝ) ^ (-(M : ℤ)) ≤ ‖MvPolynomial.eval w C₀‖)
    (hg_det : g.det ≠ 0)
    (heq : (p : ℤ_[p]) ^ a • F = linSub (g.map (Int.castRingHom ℤ_[p])) C₀) :
    10 * (a : ℤ) - 3 * (((g.det : ℤ_[p])).valuation : ℤ) ≤ 10 * (M : ℤ) := by
  obtain ⟨U, V, d, hd_pos, hd_dvd, hSNF⟩ :=
    Matrix.exists_smith_normal_form_of_det_ne_zero g hg_det
  let Uinv : Matrix (Fin 10) (Fin 10) ℤ := ↑(U⁻¹)
  let Vmat : Matrix (Fin 10) (Fin 10) ℤ := V
  have hgV : g * Vmat = Uinv * Matrix.diagonal d := by
    dsimp [Uinv, Vmat]; rw [← hSNF]; simp [Matrix.mul_assoc]
  let e₀ : Fin 10 → ℤ := Pi.single 0 1
  let y_int : Fin 10 → ℤ := Matrix.mulVec Vmat e₀
  let w_int : Fin 10 → ℤ := Matrix.mulVec Uinv e₀
  have hgy_int : Matrix.mulVec g y_int = d 0 • w_int := by
    have hdiag_e0 : Matrix.mulVec (Matrix.diagonal d) e₀ = d 0 • e₀ := by
      ext i; by_cases hi0 : i = 0
      · subst hi0; simp [e₀]
      · simp [e₀, Pi.single_eq_of_ne hi0]
    calc Matrix.mulVec g y_int
        = Matrix.mulVec (g * Vmat) e₀ := Matrix.mulVec_mulVec e₀ g Vmat
      _ = Matrix.mulVec Uinv (Matrix.mulVec (Matrix.diagonal d) e₀) := by
            rw [hgV, ← Matrix.mulVec_mulVec]
      _ = d 0 • w_int := by rw [hdiag_e0, Matrix.mulVec_smul]
  let y : Fin 10 → ℤ_[p] := fun j ↦ (y_int j : ℤ_[p])
  let w : Fin 10 → ℤ_[p] := fun j ↦ (w_int j : ℤ_[p])
  have hw_unit : ∃ i : Fin 10, ‖w i‖ = 1 := by
    by_contra hno; push Not at hno
    have hdvd_all : ∀ i : Fin 10, (p : ℤ) ∣ w_int i := fun i ↦
      (PadicInt.norm_intCast_lt_one_iff (p := p)).mp
        (lt_of_le_of_ne (PadicInt.norm_le_one (w i)) (hno i))
    have hw_col : ∀ i : Fin 10, w_int i = Uinv i 0 := fun i ↦ by
      change (∑ j : Fin 10, Uinv i j * e₀ j) = _
      rw [Finset.sum_eq_single 0]
      · simp [e₀]
      · intro j _ hj0; simp [e₀, Pi.single_eq_of_ne hj0]
      · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
    have hone_eq : (1 : ℤ) = ∑ i : Fin 10, (U : Matrix (Fin 10) (Fin 10) ℤ) 0 i * w_int i := by
      have hUU : ((U : Matrix (Fin 10) (Fin 10) ℤ) * Uinv) 0 0 = 1 := by
        dsimp [Uinv]; rw [Units.mul_inv]; rfl
      rw [Matrix.mul_apply] at hUU; simpa [hw_col] using hUU.symm
    have hp_dvd_one : (p : ℤ) ∣ 1 := by
      rw [hone_eq]; exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hdvd_all i) _
    exact (Fact.out : p.Prime).not_dvd_one (Int.ofNat_dvd.mp hp_dvd_one)
  have hgy_padic : Matrix.mulVec (g.map (Int.castRingHom ℤ_[p])) y = (d 0 : ℤ_[p]) • w := by
    funext i
    simp only [y, w, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
      Pi.smul_apply, smul_eq_mul, ← Int.cast_mul, ← Int.cast_sum]
    exact congrArg (Int.cast (R := ℤ_[p])) (congrFun hgy_int i)
  have heval_eq : (p : ℤ_[p]) ^ a * MvPolynomial.eval y F =
      (d 0 : ℤ_[p]) ^ 3 * MvPolynomial.eval w C₀ := by
    have h1 := congrArg (MvPolynomial.eval y) heq
    rwa [mvPoly_eval_smul, eval_linSub, hgy_padic, mvPoly_eval_smul_vec hC₀] at h1
  let k₀ : ℕ := ((d 0 : ℤ_[p])).valuation
  have hd0_ne : (d 0 : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr (hd_pos 0).ne'
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hnorm_ineq : (p : ℝ) ^ (-(3 * (k₀ : ℤ) + (M : ℤ))) ≤ (p : ℝ) ^ (-(a : ℤ)) := by
    calc (p : ℝ) ^ (-(3 * (k₀ : ℤ) + (M : ℤ)))
        = ((p : ℝ) ^ (-(k₀ : ℤ))) ^ 3 * (p : ℝ) ^ (-(M : ℤ)) := by
            rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hp_pos.ne']; ring_nf
      _ ≤ ‖(d 0 : ℤ_[p])‖ ^ 3 * ‖MvPolynomial.eval w C₀‖ := by
            rw [PadicInt.norm_eq_zpow_neg_valuation hd0_ne]
            exact mul_le_mul_of_nonneg_left (hM w hw_unit) (pow_nonneg (zpow_nonneg hp_pos.le _) 3)
      _ = ‖(p : ℤ_[p]) ^ a * MvPolynomial.eval y F‖ := by rw [← norm_pow, ← norm_mul, heval_eq]
      _ = (p : ℝ) ^ (-(a : ℤ)) * ‖MvPolynomial.eval y F‖ := by rw [norm_mul, PadicInt.norm_p_pow]
      _ ≤ (p : ℝ) ^ (-(a : ℤ)) * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (zpow_nonneg hp_pos.le _)
      _ = (p : ℝ) ^ (-(a : ℤ)) := mul_one _
  have ha_le : (a : ℤ) ≤ 3 * (k₀ : ℤ) + (M : ℤ) := by
    have hle := (zpow_le_zpow_iff_right₀ hp_gt1).mp hnorm_ineq; omega
  have hU_unit : IsUnit U.val.det := (Matrix.isUnit_iff_isUnit_det _).mp U.isUnit
  have hV_unit : IsUnit V.val.det := (Matrix.isUnit_iff_isUnit_det _).mp V.isUnit
  have hg_ne_p : (g.det : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hg_det
  have hU_ne_p : (U.val.det : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hU_unit.ne_zero
  have hV_ne_p : (V.val.det : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hV_unit.ne_zero
  have hval_prod : ((∏ i : Fin 10, (d i : ℤ_[p]))).valuation = ((g.det : ℤ_[p])).valuation := by
    have hdet_eq : U.val.det * g.det * V.val.det = ∏ i : Fin 10, d i := by
      rw [← Matrix.det_mul, ← Matrix.det_mul, hSNF, Matrix.det_diagonal]
    have hcast : (U.val.det : ℤ_[p]) * (g.det : ℤ_[p]) * (V.val.det : ℤ_[p]) =
        ∏ i : Fin 10, (d i : ℤ_[p]) := by
      simpa only [Int.cast_mul, Int.cast_prod] using congrArg (Int.cast (R := ℤ_[p])) hdet_eq
    rw [← hcast, PadicInt.valuation_mul (mul_ne_zero hU_ne_p hg_ne_p) hV_ne_p,
      PadicInt.valuation_mul hU_ne_p hg_ne_p,
      valuation_intCast_unit hU_unit, valuation_intCast_unit hV_unit]; omega
  have hk₀_le_each : ∀ i : Fin 10, k₀ ≤ ((d i : ℤ_[p])).valuation := fun i ↦ by
    obtain ⟨q, hq⟩ := hd_dvd (Fin.zero_le i)
    have hq_ne : (q : ℤ_[p]) ≠ 0 := fun h0 ↦
      (hd_pos i).ne' (by rw [Int.cast_eq_zero.mp h0, mul_zero] at hq; exact hq)
    have hcast : (d i : ℤ_[p]) = (d 0 : ℤ_[p]) * (q : ℤ_[p]) := by exact_mod_cast hq
    rw [hcast, PadicInt.valuation_mul hd0_ne hq_ne]; exact Nat.le_add_right k₀ _
  have hprod_val_eq : ((∏ i : Fin 10, (d i : ℤ_[p]))).valuation =
      ∑ i : Fin 10, ((d i : ℤ_[p])).valuation := by
    suffices ∀ s : Finset (Fin 10), (∏ i ∈ s, (d i : ℤ_[p])) ≠ 0 ∧
        ((∏ i ∈ s, (d i : ℤ_[p]))).valuation = ∑ i ∈ s, ((d i : ℤ_[p])).valuation from
      (this Finset.univ).2
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      have hdi_ne : (d i : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr (hd_pos i).ne'
      rw [Finset.prod_insert his, Finset.sum_insert his]
      exact ⟨mul_ne_zero hdi_ne ih.1, by rw [PadicInt.valuation_mul hdi_ne ih.1, ih.2]⟩
  have h10k₀_le : 10 * k₀ ≤ ((g.det : ℤ_[p])).valuation := by
    rw [← hval_prod, hprod_val_eq]
    exact (by simp : 10 * k₀ = ∑ _i : Fin 10, k₀).trans_le
      (Finset.sum_le_sum fun i _ ↦ hk₀_le_each i)
  omega

private lemma coeff_linSub_diagonal {R : Type*} [CommSemiring R] {n : ℕ}
    (s : Fin n → R) (F : MvPolynomial (Fin n) R) (m : Fin n →₀ ℕ) :
    (linSub (Matrix.diagonal s) F).coeff m = F.coeff m * ∏ i ∈ m.support, s i ^ m i := by
  have hlin : linSub (Matrix.diagonal s) =
      MvPolynomial.aeval (fun i : Fin n ↦ s i • MvPolynomial.X i) := by
    apply MvPolynomial.algHom_ext; intro i
    rw [linSub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.diagonal_apply_ne _ hji.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hlin]
  induction F using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [map_add, hP, hQ, add_mul]
  | monomial d r =>
    have hmon : MvPolynomial.aeval (fun i : Fin n ↦ s i • MvPolynomial.X i)
        (MvPolynomial.monomial d r) =
        MvPolynomial.monomial d (r * ∏ i ∈ d.support, s i ^ d i) := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      have hprod : (d.prod fun i k ↦ (s i • MvPolynomial.X (R := R) i) ^ k) =
          MvPolynomial.C (∏ i ∈ d.support, s i ^ d i) *
            (d.prod fun i k ↦ MvPolynomial.X i ^ k) := by
        simp only [Finsupp.prod, ← MvPolynomial.C_mul', mul_pow, ← map_pow]
        rw [Finset.prod_mul_distrib, map_prod]
      rw [hprod, ← mul_assoc, ← map_mul, ← MvPolynomial.monomial_eq]
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with hdm
    · subst hdm; rfl
    · simp

private lemma lewis_step_fin_ten
    {p : ℕ} [Fact p.Prime] {C₀ F : MvPolynomial (Fin 10) ℤ_[p]}
    (haniso : ∀ v : Fin 10 → ℤ_[p], v ≠ 0 → MvPolynomial.eval v C₀ ≠ 0)
    {a : ℕ} {g : Matrix (Fin 10) (Fin 10) ℤ}
    (hg_det : g.det ≠ 0) (hF : F.IsHomogeneous 3)
    (heq : (p : ℤ_[p]) ^ a • F = linSub (g.map (Int.castRingHom ℤ_[p])) C₀) :
    ∃ (g' : Matrix (Fin 10) (Fin 10) ℤ) (F' : MvPolynomial (Fin 10) ℤ_[p]),
      g'.det ≠ 0 ∧ F'.IsHomogeneous 3 ∧
      ((g'.det : ℤ_[p])).valuation = ((g.det : ℤ_[p])).valuation + 3 ∧
      (p : ℤ_[p]) ^ (a + 1) • F' = linSub (g'.map (Int.castRingHom ℤ_[p])) C₀ := by
  let Fbar := F.map PadicInt.toZMod
  have hFbar_hom : Fbar.IsHomogeneous 3 := hF.map PadicInt.toZMod
  have hFbar_sing : ∀ ybar : Fin 10 → ZMod p, MvPolynomial.eval ybar Fbar = 0 →
      ∀ i : Fin 10, MvPolynomial.eval ybar (MvPolynomial.pderiv i Fbar) = 0 := by
    intro ybar hzero i; by_contra hderiv
    have hybar_ne : ybar ≠ 0 := fun h0 ↦ hderiv <| by
      rw [h0]
      exact eval_zero_of_isHomogeneous_ne_zero (isHomogeneous_pderiv hFbar_hom i) (by decide)
    obtain ⟨y, ⟨j₀, hj₀⟩, hy_eval⟩ :=
      exists_unit_eval_padicInt_eq_zero_of_eval_toZMod_pderiv_ne_zero hybar_ne hzero hderiv
    have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hj₀
    let g_padic := g.map (Int.castRingHom ℤ_[p])
    have hg_padic_det : g_padic.det ≠ 0 := by
      rw [show g_padic.det = (g.det : ℤ_[p]) from
        (RingHom.map_det (Int.castRingHom ℤ_[p]) g).symm]
      exact Int.cast_ne_zero.mpr hg_det
    have hgy_ne : Matrix.mulVec g_padic y ≠ 0 := fun hgy0 ↦ by
      have hadj : Matrix.mulVec g_padic.adjugate (Matrix.mulVec g_padic y) = g_padic.det • y := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
        ext k; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
      rw [hgy0, Matrix.mulVec_zero] at hadj
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hy_ne
      exact hg_padic_det ((mul_eq_zero.mp (congrFun hadj.symm k)).resolve_right hk)
    have h1 := congrArg (MvPolynomial.eval y) heq
    rw [mvPoly_eval_smul, hy_eval, mul_zero, eval_linSub] at h1
    exact haniso _ hgy_ne h1.symm
  obtain ⟨B, H, hB_unit, hH_hom, hBH⟩ :=
    exists_isUnit_det_aeval_eq_rename_succShift (m := 3) (by decide) 7 hFbar_hom hFbar_sing
  let B_int : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j ↦ ((B i j).val : ℤ)
  have hB_det_mod : (B_int.det : ZMod p) = B.det := by
    have hmap : RingHom.mapMatrix (Int.castRingHom (ZMod p)) B_int = B := by ext i j; simp [B_int]
    rw [← hmap, ← RingHom.map_det]
    rfl
  have hB_det_mod_ne : (B_int.det : ZMod p) ≠ 0 := hB_det_mod ▸ hB_unit.ne_zero
  have hB_det_ne : B_int.det ≠ 0 := fun h0 ↦ hB_det_mod_ne (by simp [h0])
  have hB_val_zero : ((B_int.det : ℤ_[p])).valuation = 0 :=
    valuation_intCast_eq_zero_of_not_dvd hB_det_ne
      (by rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd])
  let d_scale : Fin 10 → ℤ := fun j ↦ if 7 ≤ (j : ℕ) then (p : ℤ) else 1
  let D : Matrix (Fin 10) (Fin 10) ℤ := Matrix.diagonal d_scale
  have hD_det : D.det = (p : ℤ) ^ 3 := by
    rw [Matrix.det_diagonal]
    simp only [d_scale, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hcard : ({x : Fin 10 | 7 ≤ (x : ℕ)} : Finset (Fin 10)).card = 3 := by decide
    rw [hcard]
  have hD_det_ne : D.det ≠ 0 :=
    hD_det ▸ pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let g' : Matrix (Fin 10) (Fin 10) ℤ := g * B_int * D
  have hg'_det : g'.det ≠ 0 := by
    simp only [g', Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero hg_det hB_det_ne) hD_det_ne
  have hg'_val : ((g'.det : ℤ_[p])).valuation = ((g.det : ℤ_[p])).valuation + 3 := by
    have h1 : (g.det : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hg_det
    have h2 : (B_int.det : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hB_det_ne
    have h3 : (D.det : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hD_det_ne
    have hD_val : ((D.det : ℤ_[p])).valuation = 3 := by
      rw [hD_det]; push_cast; rw [PadicInt.valuation_pow, PadicInt.valuation_p, mul_one]
    have hcast : (g'.det : ℤ_[p]) = (g.det : ℤ_[p]) * (B_int.det : ℤ_[p]) * (D.det : ℤ_[p]) := by
      simp [g', Matrix.det_mul]
    rw [hcast, PadicInt.valuation_mul (mul_ne_zero h1 h2) h3,
      PadicInt.valuation_mul h1 h2, hB_val_zero, hD_val, add_zero]
  let B_padic := B_int.map (Int.castRingHom ℤ_[p])
  let s_padic : Fin 10 → ℤ_[p] := fun j ↦ (d_scale j : ℤ_[p])
  let D_padic := Matrix.diagonal s_padic
  have hD_map : D.map (Int.castRingHom ℤ_[p]) = D_padic := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [D, D_padic, s_padic]
    · simp [D, D_padic, hij]
  let F₁ := linSub B_padic F
  let F₂ := linSub D_padic F₁
  have hF₂_hom : F₂.IsHomogeneous 3 :=
    isHomogeneous_linSub D_padic (isHomogeneous_linSub B_padic hF)
  have hF₁_mod : F₁.map PadicInt.toZMod = MvPolynomial.rename (succShift 7) H := by
    rw [← hBH]
    have hhom : (MvPolynomial.map PadicInt.toZMod).comp (linSub B_padic).toRingHom =
        (linSub B).toRingHom.comp (MvPolynomial.map PadicInt.toZMod) :=
      MvPolynomial.ringHom_ext (fun r ↦ by simp [linSub]) fun i ↦ by
        simp [linSub, B_padic, B_int, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact RingHom.congr_fun hhom F
  have hdvd_coeff : ∀ m : Fin 10 →₀ ℕ, (p : ℤ_[p]) ∣ F₂.coeff m := fun m ↦ by
    rw [show F₂.coeff m = F₁.coeff m * ∏ i ∈ m.support, s_padic i ^ m i from
      coeff_linSub_diagonal s_padic F₁ m]
    by_cases hm_mod : PadicInt.toZMod (F₁.coeff m) = 0
    · have hmem : F₁.coeff m ∈ Ideal.span {(p : ℤ_[p])} := by
        rwa [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
      exact dvd_mul_of_dvd_left (Ideal.mem_span_singleton.mp hmem) _
    · have hm_supp : m ∈ (MvPolynomial.rename (succShift 7) H).support := by
        rw [← hF₁_mod, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]; exact hm_mod
      rw [MvPolynomial.support_rename_of_injective (succShift_injective 7),
        Finset.mem_image] at hm_supp
      obtain ⟨d, hd_supp, rfl⟩ := hm_supp
      have hd_deg : d.degree = 3 :=
        finsupp_degree_of_weight_one (hH_hom (MvPolynomial.mem_support_iff.mp hd_supp))
      have hd_ne : d.support.Nonempty := by
        by_contra hempty
        simp [Finset.not_nonempty_iff_eq_empty.mp hempty, Finsupp.degree_apply] at hd_deg
      obtain ⟨j, hj⟩ := hd_ne
      let i₀ : Fin 10 := succShift 7 j
      have hmi₀ : (d.mapDomain (succShift 7)) i₀ = d j :=
        Finsupp.mapDomain_apply_of_injective (succShift_injective 7) d j
      have hdj_ne : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have hi₀_mem : i₀ ∈ (d.mapDomain (succShift 7)).support :=
        Finsupp.mem_support_iff.mpr (hmi₀ ▸ hdj_ne)
      have hs_i₀ : s_padic i₀ = (p : ℤ_[p]) := by simp [s_padic, d_scale, i₀]
      have hp_dvd : (p : ℤ_[p]) ∣ s_padic i₀ ^ (d.mapDomain (succShift 7)) i₀ := by
        rw [hs_i₀, hmi₀]; exact dvd_pow_self _ hdj_ne
      exact dvd_mul_of_dvd_right
        (dvd_trans hp_dvd (Finset.dvd_prod_of_mem
          (fun i ↦ s_padic i ^ (d.mapDomain (succShift 7)) i) hi₀_mem)) _
  let F' : MvPolynomial (Fin 10) ℤ_[p] :=
    ∑ m ∈ F₂.support, MvPolynomial.monomial m (hdvd_coeff m).choose
  have hF'_hom : F'.IsHomogeneous 3 :=
    MvPolynomial.IsHomogeneous.sum F₂.support _ 3 fun m hm ↦
      MvPolynomial.isHomogeneous_monomial _
        (finsupp_degree_of_weight_one (hF₂_hom (MvPolynomial.mem_support_iff.mp hm)))
  have hpF' : (p : ℤ_[p]) • F' = F₂ := by
    dsimp [F']; rw [Finset.smul_sum]; conv_rhs => rw [F₂.as_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, ← (hdvd_coeff m).choose_spec]
  refine ⟨g', F', hg'_det, hF'_hom, hg'_val, ?_⟩
  calc (p : ℤ_[p]) ^ (a + 1) • F'
      = linSub D_padic (linSub B_padic ((p : ℤ_[p]) ^ a • F)) := by
          rw [pow_succ, mul_smul, hpF', map_smul, map_smul]
    _ = linSub (g'.map (Int.castRingHom ℤ_[p])) C₀ := by
          rw [heq, linSub_mul, linSub_mul, ← hD_map]
          have hmat : g.map (Int.castRingHom ℤ_[p]) *
              (B_padic * D.map (Int.castRingHom ℤ_[p])) =
              g'.map (Int.castRingHom ℤ_[p]) := by
            rw [← Matrix.mul_assoc]
            change RingHom.mapMatrix (Int.castRingHom ℤ_[p]) g *
                RingHom.mapMatrix (Int.castRingHom ℤ_[p]) B_int *
                RingHom.mapMatrix (Int.castRingHom ℤ_[p]) D =
              RingHom.mapMatrix (Int.castRingHom ℤ_[p]) (g * B_int * D)
            rw [← map_mul, ← map_mul]
          rw [hmat]

private lemma exists_unit_eval_padicInt_fin_ten
    {p : ℕ} [Fact p.Prime] {C₀ : MvPolynomial (Fin 10) ℤ_[p]} (hC₀ : C₀.IsHomogeneous 3) :
    ∃ v : Fin 10 → ℤ_[p], (∃ i : Fin 10, ‖v i‖ = 1) ∧ MvPolynomial.eval v C₀ = 0 := by
  by_contra hno
  have haniso := forall_ne_zero_eval_ne_zero_of_not_exists_unit hC₀ hno
  obtain ⟨M, hM⟩ := exists_padic_norm_eval_ge_of_forall_ne_zero hC₀ haniso
  have hiter : ∀ k : ℕ, ∃ (g : Matrix (Fin 10) (Fin 10) ℤ) (F : MvPolynomial (Fin 10) ℤ_[p]),
      g.det ≠ 0 ∧ F.IsHomogeneous 3 ∧ ((g.det : ℤ_[p])).valuation = 3 * k ∧
      (p : ℤ_[p]) ^ k • F = linSub (g.map (Int.castRingHom ℤ_[p])) C₀ := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨1, C₀, by simp, hC₀, by simp, ?_⟩
      have hmap1 : (1 : Matrix (Fin 10) (Fin 10) ℤ).map (Int.castRingHom ℤ_[p]) = 1 := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      rw [pow_zero, one_smul, hmap1, linSub_one]
    | succ k ih =>
      obtain ⟨g, F, hg_det, hF_hom, hg_val, heq⟩ := ih
      obtain ⟨g', F', hg'_det, hF'_hom, hg'_val, heq'⟩ :=
        lewis_step_fin_ten haniso hg_det hF_hom heq
      exact ⟨g', F', hg'_det, hF'_hom, by omega, heq'⟩
  obtain ⟨g, F, hg_det, _, hg_val, heq⟩ := hiter (10 * M + 1)
  have hub := lewis_upper_bound_fin_ten hC₀ hM hg_det heq
  rw [hg_val] at hub; omega

/-- **Lewis's theorem (1952) over `ℤ_[p]`.** Every homogeneous cubic polynomial in at least `10`
variables over `ℤ_[p]` has a primitive zero `v : σ → ℤ_[p]` (`∃ i, ‖v i‖ = 1`). -/
theorem exists_unit_eval_padicInt_eq_zero_of_isHomogeneous_three
    {p : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ]
    (hσ : 10 ≤ Fintype.card σ) {C : MvPolynomial σ ℤ_[p]} (hC : C.IsHomogeneous 3) :
    ∃ v : σ → ℤ_[p], (∃ i : σ, ‖v i‖ = 1) ∧ MvPolynomial.eval v C = 0 := by
  classical
  let e_fin : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let e : Fin 10 → σ := fun j ↦ e_fin (Fin.castLE hσ j)
  have he_inj : Function.Injective e := e_fin.injective.comp (Fin.castLE_injective hσ)
  let g : σ → MvPolynomial (Fin 10) ℤ_[p] := fun s ↦
    if hs : ∃ j : Fin 10, e j = s then MvPolynomial.X hs.choose else 0
  have hg_hom : ∀ s : σ, (g s).IsHomogeneous 1 := fun s ↦ by
    by_cases hs : ∃ j : Fin 10, e j = s
    · simp only [g, hs, ↓reduceDIte]; exact MvPolynomial.isHomogeneous_X ℤ_[p] hs.choose
    · simp only [g, hs, ↓reduceDIte]; exact MvPolynomial.isHomogeneous_zero (Fin 10) ℤ_[p] 1
  obtain ⟨w, ⟨j₀, hj₀⟩, hw_eval⟩ :=
    exists_unit_eval_padicInt_fin_ten (by simpa using hC.aeval g hg_hom)
  let v : σ → ℤ_[p] := fun s ↦ if hs : ∃ j : Fin 10, e j = s then w hs.choose else 0
  have hv_j₀ : ‖v (e j₀)‖ = 1 := by
    have hs : ∃ j : Fin 10, e j = e j₀ := ⟨j₀, rfl⟩
    simpa [v, hs, he_inj hs.choose_spec] using hj₀
  have hv_eval : MvPolynomial.eval v C = 0 := by
    have hcomp : MvPolynomial.aeval v = (MvPolynomial.aeval w).comp (MvPolynomial.aeval g) :=
      MvPolynomial.algHom_ext fun s ↦ by by_cases hs : ∃ j : Fin 10, e j = s <;> simp [v, g, hs]
    have happ := DFunLike.congr_fun hcomp C
    rw [AlgHom.comp_apply] at happ
    exact (DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval v) C).symm.trans
      (happ.trans ((DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval w) _).trans hw_eval))
  exact ⟨v, ⟨e j₀, hv_j₀⟩, hv_eval⟩

/-- **Lewis's theorem (1952) over `ℚ_[p]`.** Every homogeneous cubic polynomial in at least `10`
variables over `ℚ_[p]` has a nonzero zero `v : σ → ℚ_[p]`. -/
theorem exists_ne_zero_eval_padic_eq_zero_of_isHomogeneous_three
    {p : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ]
    (hσ : 10 ≤ Fintype.card σ) {C : MvPolynomial σ ℚ_[p]} (hC : C.IsHomogeneous 3) :
    ∃ v : σ → ℚ_[p], v ≠ 0 ∧ MvPolynomial.eval v C = 0 := by
  have hex_bound : ∀ x : ℚ_[p], ∃ n : ℕ, ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1 := fun x ↦ by
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p (inv_pos.mpr (by positivity : 0 < 1 + ‖x‖))
    refine ⟨n, ?_⟩
    rw [norm_mul, Padic.norm_p_pow]
    exact (mul_le_mul hn.le (by linarith) (norm_nonneg _) (by positivity)).trans_eq
      (inv_mul_cancel₀ (by positivity))
  let n_of : (σ →₀ ℕ) → ℕ := fun m ↦ (hex_bound (C.coeff m)).choose
  let N : ℕ := C.support.sup n_of
  have hN_le : ∀ m ∈ C.support, ‖(p : ℚ_[p]) ^ N * C.coeff m‖ ≤ 1 := fun m hm ↦ by
    have hnm : n_of m ≤ N := Finset.le_sup hm
    have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
    have hzpow : (p : ℝ) ^ (-(N : ℤ)) ≤ (p : ℝ) ^ (-(n_of m : ℤ)) :=
      (zpow_le_zpow_iff_right₀ hp1).mpr (by omega)
    calc ‖(p : ℚ_[p]) ^ N * C.coeff m‖
        = (p : ℝ) ^ (-(N : ℤ)) * ‖C.coeff m‖ := by rw [norm_mul, Padic.norm_p_pow]
      _ ≤ (p : ℝ) ^ (-(n_of m : ℤ)) * ‖C.coeff m‖ := by gcongr
      _ = ‖(p : ℚ_[p]) ^ (n_of m) * C.coeff m‖ := by rw [norm_mul, Padic.norm_p_pow]
      _ ≤ 1 := (hex_bound (C.coeff m)).choose_spec
  let C_int : MvPolynomial σ ℤ_[p] :=
    ∑ m ∈ C.support.attach,
      MvPolynomial.monomial m.1 (Padic.lift ((p : ℚ_[p]) ^ N * C.coeff m.1) (hN_le m.1 m.2))
  have hC_int_hom : C_int.IsHomogeneous 3 :=
    MvPolynomial.IsHomogeneous.sum C.support.attach _ 3 fun m _ ↦
      MvPolynomial.isHomogeneous_monomial _
        (finsupp_degree_of_weight_one (hC (MvPolynomial.mem_support_iff.mp m.2)))
  let φ : ℤ_[p] →+* ℚ_[p] := algebraMap ℤ_[p] ℚ_[p]
  have hC_map : C_int.map φ = (p : ℚ_[p]) ^ N • C := by
    dsimp [C_int, φ]; rw [map_sum]
    simp only [MvPolynomial.map_monomial, PadicInt.algebraMap_apply, PadicInt.coe_lift]
    rw [Finset.sum_attach C.support fun m ↦ MvPolynomial.monomial m ((p : ℚ_[p]) ^ N * C.coeff m)]
    conv_rhs => rw [C.as_sum]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [MvPolynomial.smul_monomial, smul_eq_mul]
  obtain ⟨w, ⟨i₀, hi₀⟩, hw_eval⟩ :=
    exists_unit_eval_padicInt_eq_zero_of_isHomogeneous_three hσ hC_int_hom
  let v : σ → ℚ_[p] := fun i ↦ φ (w i)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hvi₀ : v i₀ = 0 := congrFun h0 i₀
    have hn0 : ‖w i₀‖ = 0 := by
      rw [PadicInt.norm_def, show (w i₀ : ℚ_[p]) = v i₀ from rfl, hvi₀, norm_zero]
    exact one_ne_zero (hi₀.symm.trans hn0)
  have h0 : MvPolynomial.eval v (C_int.map φ) = 0 := by
    rw [← mvPoly_map_eval, hw_eval, map_zero]
  rw [hC_map, mvPoly_eval_smul] at h0
  exact ⟨v, hv_ne, (mul_eq_zero.mp h0).resolve_left
    (pow_ne_zero N (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))⟩

/-- **Lewis's theorem (1952) for integral cubic forms.** Every homogeneous cubic polynomial in at
least `10` variables over `ℤ` admits a nonzero zero in `σ → ℚ_[p]` for every prime `p`. -/
theorem exists_ne_zero_eval₂_padic_eq_zero_of_isHomogeneous_three
    {p : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ]
    (hσ : 10 ≤ Fintype.card σ) {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3) :
    ∃ v : σ → ℚ_[p], v ≠ 0 ∧ MvPolynomial.eval₂ (Int.castRingHom ℚ_[p]) v C = 0 := by
  obtain ⟨v, hv_ne, hv_eval⟩ :=
    exists_ne_zero_eval_padic_eq_zero_of_isHomogeneous_three hσ (hC.map (Int.castRingHom ℚ_[p]))
  rw [MvPolynomial.eval_map] at hv_eval
  exact ⟨v, hv_ne, hv_eval⟩

end PaperLib.MvPolynomial

namespace PaperLib.CubicForm

/-! ### Sharpness counterexample in `9` variables over `ℚ_[2]` -/

/-- Integral lift `X₀³ + X₁³ + X₂³ + X₀ X₁² + X₁ X₂² + X₀² X₂ + X₀ X₁ X₂` of the norm form of
`𝔽₈ / 𝔽₂` in a normal basis, anisotropic modulo `2`. -/
noncomputable def normFormF8 : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 +
    MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 +
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2

/-- Definitional formula for `PaperLib.CubicForm.normFormF8`. -/
theorem normFormF8_def :
    normFormF8 =
      MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 +
        MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 +
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
  rfl

/-- Evaluation of `PaperLib.CubicForm.normFormF8` along any ring homomorphism `ℤ →+* R`. -/
@[simp, grind =]
theorem eval₂_normFormF8 {R : Type*} [CommRing R] (f : ℤ →+* R) (v : Fin 3 → R) :
    MvPolynomial.eval₂ f v normFormF8 =
      v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 + v 0 * v 1 ^ 2 + v 1 * v 2 ^ 2 + v 0 ^ 2 * v 2 +
        v 0 * v 1 * v 2 := by
  simp [normFormF8_def]

/-- Integer evaluation of `PaperLib.CubicForm.normFormF8`. -/
@[simp, grind =]
theorem eval_normFormF8 (v : Fin 3 → ℤ) :
    MvPolynomial.eval v normFormF8 =
      v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 + v 0 * v 1 ^ 2 + v 1 * v 2 ^ 2 + v 0 ^ 2 * v 2 +
        v 0 * v 1 * v 2 := by
  simp [normFormF8_def]

/-- The ternary polynomial `PaperLib.CubicForm.normFormF8` is homogeneous of degree `3`. -/
theorem isHomogeneous_normFormF8 : normFormF8.IsHomogeneous 3 := by
  rw [normFormF8_def]
  have hX0 := MvPolynomial.isHomogeneous_X ℤ (0 : Fin 3)
  have hX1 := MvPolynomial.isHomogeneous_X ℤ (1 : Fin 3)
  have hX2 := MvPolynomial.isHomogeneous_X ℤ (2 : Fin 3)
  exact ((((((MvPolynomial.isHomogeneous_X_pow 0 3).add
    (MvPolynomial.isHomogeneous_X_pow 1 3)).add
    (MvPolynomial.isHomogeneous_X_pow 2 3)).add
    (hX0.mul (MvPolynomial.isHomogeneous_X_pow 1 2))).add
    (hX1.mul (MvPolynomial.isHomogeneous_X_pow 2 2))).add
    ((MvPolynomial.isHomogeneous_X_pow 0 2).mul hX2)).add
    ((hX0.mul hX1).mul hX2)

private lemma normFormF8_zmod_two_tuple (x₀ x₁ x₂ : ZMod 2) :
    x₀ ^ 3 + x₁ ^ 3 + x₂ ^ 3 + x₀ * x₁ ^ 2 + x₁ * x₂ ^ 2 + x₀ ^ 2 * x₂ + x₀ * x₁ * x₂ = 0 ↔
      x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 := by
  revert x₀ x₁ x₂
  decide

/-- Modulo `2`, `PaperLib.CubicForm.normFormF8` vanishes on `Fin 3 → ZMod 2` if and only if the
input vector is zero. -/
theorem eval₂_zmod_two_normFormF8_eq_zero_iff (x : Fin 3 → ZMod 2) :
    MvPolynomial.eval₂ (Int.castRingHom (ZMod 2)) x normFormF8 = 0 ↔ x = 0 := by
  rw [eval₂_normFormF8, normFormF8_zmod_two_tuple]
  constructor
  · rintro ⟨h0, h1, h2⟩
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro hx; simp [hx]

/-- The `9`-variable integral cubic form
`normFormF8(X₀,X₁,X₂) + 2 normFormF8(X₃,X₄,X₅) + 4 normFormF8(X₆,X₇,X₈)`, which has no nontrivial
`2`-adic zero and witnesses the sharpness of `10` variables in Lewis's theorem. -/
noncomputable def lewisCounterexample9 : MvPolynomial (Fin 9) ℤ :=
  MvPolynomial.rename (fun i : Fin 3 ↦ (⟨i.1, by omega⟩ : Fin 9)) normFormF8 +
    2 * MvPolynomial.rename (fun i : Fin 3 ↦ (⟨i.1 + 3, by omega⟩ : Fin 9)) normFormF8 +
    4 * MvPolynomial.rename (fun i : Fin 3 ↦ (⟨i.1 + 6, by omega⟩ : Fin 9)) normFormF8

/-- Definitional formula for `PaperLib.CubicForm.lewisCounterexample9`. -/
theorem lewisCounterexample9_def :
    lewisCounterexample9 =
      MvPolynomial.rename (fun i : Fin 3 ↦ (⟨i.1, by omega⟩ : Fin 9)) normFormF8 +
        2 * MvPolynomial.rename (fun i : Fin 3 ↦ (⟨i.1 + 3, by omega⟩ : Fin 9)) normFormF8 +
        4 * MvPolynomial.rename (fun i : Fin 3 ↦ (⟨i.1 + 6, by omega⟩ : Fin 9)) normFormF8 := by
  rfl

/-- Block evaluation formula for `PaperLib.CubicForm.lewisCounterexample9` along any `ℤ →+* R`. -/
theorem eval₂_lewisCounterexample9 {R : Type*} [CommRing R] (f : ℤ →+* R) (v : Fin 9 → R) :
    MvPolynomial.eval₂ f v lewisCounterexample9 =
      MvPolynomial.eval₂ f (fun i : Fin 3 ↦ v ⟨i.1, by omega⟩) normFormF8 +
        2 * MvPolynomial.eval₂ f (fun i : Fin 3 ↦ v ⟨i.1 + 3, by omega⟩) normFormF8 +
        4 * MvPolynomial.eval₂ f (fun i : Fin 3 ↦ v ⟨i.1 + 6, by omega⟩) normFormF8 := by
  rw [lewisCounterexample9_def]
  simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_rename]
  have h2 : MvPolynomial.eval₂ f v (2 : MvPolynomial (Fin 9) ℤ) = 2 := by
    rw [show (2 : MvPolynomial (Fin 9) ℤ) = MvPolynomial.C 2 by simp, MvPolynomial.eval₂_C,
      map_ofNat]
  have h4 : MvPolynomial.eval₂ f v (4 : MvPolynomial (Fin 9) ℤ) = 4 := by
    rw [show (4 : MvPolynomial (Fin 9) ℤ) = MvPolynomial.C 4 by simp, MvPolynomial.eval₂_C,
      map_ofNat]
  rw [h2, h4]; rfl

/-- The `9`-variable counterexample `PaperLib.CubicForm.lewisCounterexample9` is homogeneous of
degree `3`. -/
theorem isHomogeneous_lewisCounterexample9 : lewisCounterexample9.IsHomogeneous 3 := by
  rw [lewisCounterexample9_def]
  have h0 := isHomogeneous_normFormF8.rename_isHomogeneous
    (f := fun i : Fin 3 ↦ (⟨i.1, by omega⟩ : Fin 9))
  have h1 := isHomogeneous_normFormF8.rename_isHomogeneous
    (f := fun i : Fin 3 ↦ (⟨i.1 + 3, by omega⟩ : Fin 9))
  have h2 := isHomogeneous_normFormF8.rename_isHomogeneous
    (f := fun i : Fin 3 ↦ (⟨i.1 + 6, by omega⟩ : Fin 9))
  exact (h0.add (by simpa using h1.C_mul 2)).add (by simpa using h2.C_mul 4)

private lemma eval₂_smul_of_isHomogeneous {R σ : Type*} [CommRing R] {d : ℕ}
    {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous d) (c : R) (v : σ → R) :
    MvPolynomial.eval₂ (Int.castRingHom R) (c • v) C =
      c ^ d * MvPolynomial.eval₂ (Int.castRingHom R) v C := by
  rw [← MvPolynomial.eval_map, ← MvPolynomial.eval_map]
  exact mvPoly_eval_smul_vec (hC.map (Int.castRingHom R)) c v

private lemma padicInt_two_dvd_normFormF8 (u : Fin 3 → ℤ_[2])
    (h : (2 : ℤ_[2]) ∣ MvPolynomial.eval₂ (Int.castRingHom ℤ_[2]) u normFormF8) :
    (∀ k : Fin 3, (2 : ℤ_[2]) ∣ u k) ∧
      (8 : ℤ_[2]) ∣ MvPolynomial.eval₂ (Int.castRingHom ℤ_[2]) u normFormF8 := by
  have hmod : MvPolynomial.eval₂ (Int.castRingHom (ZMod 2))
      (fun k ↦ PadicInt.toZMod (u k)) normFormF8 = 0 := by
    rw [← RingHom.ext_int (PadicInt.toZMod.comp (Int.castRingHom ℤ_[2])) (Int.castRingHom (ZMod 2)),
      ← MvPolynomial.hom_eval₂]
    obtain ⟨c, hc⟩ := h
    have h20 : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by
      rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, map_natCast, ZMod.natCast_self]
    rw [hc, map_mul, h20, zero_mul]
  have hu_mod0 : (fun k ↦ PadicInt.toZMod (u k)) = 0 :=
    (eval₂_zmod_two_normFormF8_eq_zero_iff _).mp hmod
  have hu_dvd : ∀ k : Fin 3, (2 : ℤ_[2]) ∣ u k := fun k ↦ by
    have hmem : u k ∈ Ideal.span {(2 : ℤ_[2])} := by
      rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker]
      exact congrFun hu_mod0 k
    exact Ideal.mem_span_singleton.mp hmem
  let u' : Fin 3 → ℤ_[2] := fun k ↦ (hu_dvd k).choose
  have hu_eq : u = (2 : ℤ_[2]) • u' := funext fun k ↦ (hu_dvd k).choose_spec
  refine ⟨hu_dvd, MvPolynomial.eval₂ (Int.castRingHom ℤ_[2]) u' normFormF8, ?_⟩
  rw [hu_eq, eval₂_smul_of_isHomogeneous isHomogeneous_normFormF8]
  norm_num

/-- **Sharpness of Lewis's theorem (`n = 9`).** The `9`-variable homogeneous cubic form
`PaperLib.CubicForm.lewisCounterexample9` has no nonzero zero in `Fin 9 → ℚ_[2]`. -/
theorem eval₂_padic_lewisCounterexample9_ne_zero
    (v : Fin 9 → ℚ_[2]) (hv : v ≠ 0) :
    MvPolynomial.eval₂ (Int.castRingHom ℚ_[2]) v lewisCounterexample9 ≠ 0 := by
  intro heval0
  obtain ⟨c, w, hc_ne, ⟨i₀, hwi₀_norm⟩, hvw⟩ := exists_unit_padicInt_smul_of_ne_zero hv
  have hv_eq : v = c • fun j ↦ (w j : ℚ_[2]) := hvw
  rw [hv_eq, eval₂_smul_of_isHomogeneous isHomogeneous_lewisCounterexample9] at heval0
  have hw_coe : MvPolynomial.eval₂ (Int.castRingHom ℚ_[2]) (fun j ↦ (w j : ℚ_[2]))
      lewisCounterexample9 = 0 :=
    (mul_eq_zero.mp heval0).resolve_left (pow_ne_zero 3 hc_ne)
  have hw_eval0 : MvPolynomial.eval₂ (Int.castRingHom ℤ_[2]) w lewisCounterexample9 = 0 := by
    apply PadicInt.ext
    rw [PadicInt.coe_zero, ← PadicInt.Coe.ringHom_apply, MvPolynomial.hom_eval₂]
    rwa [RingHom.ext_int (PadicInt.Coe.ringHom.comp (Int.castRingHom ℤ_[2]))
      (Int.castRingHom ℚ_[2])]
  let u₀ : Fin 3 → ℤ_[2] := fun k ↦ w ⟨k.1, by omega⟩
  let u₁ : Fin 3 → ℤ_[2] := fun k ↦ w ⟨k.1 + 3, by omega⟩
  let u₂ : Fin 3 → ℤ_[2] := fun k ↦ w ⟨k.1 + 6, by omega⟩
  rw [eval₂_lewisCounterexample9] at hw_eval0
  change MvPolynomial.eval₂ (Int.castRingHom ℤ_[2]) u₀ normFormF8 +
    2 * MvPolynomial.eval₂ (Int.castRingHom ℤ_[2]) u₁ normFormF8 +
    4 * MvPolynomial.eval₂ (Int.castRingHom ℤ_[2]) u₂ normFormF8 = 0 at hw_eval0
  obtain ⟨hu₀_dvd, a₀, ha₀⟩ := padicInt_two_dvd_normFormF8 u₀
    ⟨-(MvPolynomial.eval₂ (Int.castRingHom ℤ_[2]) u₁ normFormF8 +
        2 * MvPolynomial.eval₂ (Int.castRingHom ℤ_[2]) u₂ normFormF8),
      by linear_combination hw_eval0⟩
  have hmul1 : (2 : ℤ_[2]) * (4 * a₀ + MvPolynomial.eval₂ (Int.castRingHom ℤ_[2]) u₁ normFormF8 +
      2 * MvPolynomial.eval₂ (Int.castRingHom ℤ_[2]) u₂ normFormF8) = 0 := by
    linear_combination hw_eval0 - ha₀
  have heq1 := (mul_eq_zero.mp hmul1).resolve_left (by norm_num)
  obtain ⟨hu₁_dvd, a₁, ha₁⟩ := padicInt_two_dvd_normFormF8 u₁
    ⟨-(2 * a₀ + MvPolynomial.eval₂ (Int.castRingHom ℤ_[2]) u₂ normFormF8),
      by linear_combination heq1⟩
  have hmul2 : (2 : ℤ_[2]) *
      (2 * a₀ + 4 * a₁ + MvPolynomial.eval₂ (Int.castRingHom ℤ_[2]) u₂ normFormF8) = 0 := by
    linear_combination heq1 - ha₁
  have heq2 := (mul_eq_zero.mp hmul2).resolve_left (by norm_num)
  obtain ⟨hu₂_dvd, -⟩ := padicInt_two_dvd_normFormF8 u₂ ⟨-(a₀ + 2 * a₁), by linear_combination heq2⟩
  have hw_dvd_i₀ : ((2 : ℕ) : ℤ_[2]) ∣ w i₀ := by
    rw [show ((2 : ℕ) : ℤ_[2]) = 2 by norm_num]
    by_cases h3 : i₀.1 < 3
    · simpa [u₀] using hu₀_dvd ⟨i₀.1, h3⟩
    · by_cases h6 : i₀.1 < 6
      · have hidx : (⟨(i₀.1 - 3) + 3, by omega⟩ : Fin 9) = i₀ := Fin.ext (by dsimp; omega)
        simpa [u₁, hidx] using hu₁_dvd ⟨i₀.1 - 3, by omega⟩
      · have hidx : (⟨(i₀.1 - 6) + 6, by omega⟩ : Fin 9) = i₀ := Fin.ext (by dsimp; omega)
        simpa [u₂, hidx] using hu₂_dvd ⟨i₀.1 - 6, by omega⟩
  exact lt_irrefl 1 (hwi₀_norm ▸ (PadicInt.norm_lt_one_iff_dvd (w i₀)).mpr hw_dvd_i₀)

end PaperLib.CubicForm
