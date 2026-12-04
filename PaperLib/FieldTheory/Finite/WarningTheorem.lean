/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Warning's Second Theorem on Polynomial Zero Loci over Finite Fields

This module proves Ewald Warning's second theorem on the cardinality of common zero loci of
multivariate polynomial systems over finite fields, unconditionally under standard Lean axioms.

If `(f i)_{i ∈ s}` is a finite family of multivariate polynomials in `n` variables over a finite
field `K` of cardinality `q` whose total degrees satisfy `d := ∑ i ∈ s, (f i).totalDegree < n`, and
if the system admits at least one common zero in `σ → K`, then it admits at least `q ^ (n - d)`
common zeros. From this we deduce single-polynomial, binary, and zero-constant-term corollaries, a
uniform `zpow` lower bound `q ^ ((n : ℤ) - d)` valid in any strict linearly ordered semifield
without requiring `d < n`, sharpness for coordinate hyperplane systems of total degree sum `d ≤ n`,
and explicit quadratic zero-locus counts over `ZMod 3`.

## Main results

* `MvPolynomial.totalDegree_aeval_le_of_forall_le_one`: pulling back a multivariate polynomial
  along a family of polynomials of total degree at most `1` does not increase `totalDegree`.
* `MvPolynomial.pow_sub_le_natCard_solutions_of_sum_lt`,
  `MvPolynomial.pow_sub_le_card_solutions_of_sum_lt`: Warning's second theorem for finite
  families indexed by `s : Finset ι` (`Nat.card` and `Fintype.card` formulations).
* `MvPolynomial.pow_sub_le_card_solutions_of_fintype_sum_lt`,
  `MvPolynomial.pow_sub_le_natCard_solutions_of_fintype_sum_lt`,
  `MvPolynomial.pow_sub_le_card_solutions_of_constantCoeff_eq_zero`,
  `MvPolynomial.pow_sub_le_natCard_solutions_of_constantCoeff_eq_zero`,
  `MvPolynomial.pow_sub_le_card_solutions`, `MvPolynomial.pow_sub_le_natCard_solutions`,
  `MvPolynomial.pow_sub_le_card_solutions_of_add_lt`,
  `MvPolynomial.pow_sub_le_natCard_solutions_of_add_lt`: `Fintype`-indexed, zero-constant-term,
  unary, and binary specializations.
* `MvPolynomial.zpow_sub_le_card_solutions_of_sum_le`,
  `MvPolynomial.zpow_sub_le_card_solutions_of_totalDegree_le`,
  `MvPolynomial.zpow_sub_le_fintypeCard_solutions_of_totalDegree_le`,
  `MvPolynomial.zpow_sub_le_card_solutions_of_constantCoeff_eq_zero`: uniform `zpow` lower bounds
  `(Nat.card K : R) ^ ((Nat.card σ : ℤ) - (d : ℤ))` in a strict linearly ordered semifield `R`
  (such as `ℚ` or `ℝ`) for arbitrary degree bounds `d : ℕ`.
* `MvPolynomial.sum_totalDegree_X_castLE`, `MvPolynomial.natCard_solutions_X_castLE`,
  `MvPolynomial.card_solutions_X_castLE`,
  `MvPolynomial.card_solutions_sum_sq_fin_three_zmod_three`,
  `MvPolynomial.card_solutions_indef_quad_fin_three_zmod_three`,
  `MvPolynomial.card_solutions_sum_sq_fin_two_zmod_three`: coordinate-hyperplane sharpness for all
  `d ≤ n` and concrete quadratic witnesses over `ZMod 3`.

## References

* E. Warning, *Bemerkung zur vorstehenden Arbeit von Herrn Chevalley*, Abh. Math. Sem. Univ.
  Hamburg 11 (1935), 76--83, Satz 3, doi:10.1007/BF02940715.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Theorem 6.11,
  doi:10.1017/CBO9780511525926.

## Tags

finite field, Chevalley-Warning, Warning theorem, multivariate polynomial, zero locus
-/

public section

namespace MvPolynomial

section DegreePullback

private lemma totalDegree_X_le_one {R σ : Type*} [CommSemiring R] (i : σ) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (X i : MvPolynomial σ R) 0, totalDegree_zero]
    exact Nat.zero_le 1
  · exact (totalDegree_X i).le

private lemma totalDegree_C_mul_X_le_one {R σ : Type*} [CommSemiring R] (a : R) (i : σ) :
    (C a * X i : MvPolynomial σ R).totalDegree ≤ 1 :=
  ((totalDegree_mul _ _).trans
    (add_le_add (by rw [totalDegree_C]) (totalDegree_X_le_one i))).trans_eq (zero_add 1)

private lemma eval_aeval_eq {R σ τ : Type*} [CommSemiring R]
    (ψ : σ → MvPolynomial τ R) (u : τ → R) (p : MvPolynomial σ R) :
    eval u (aeval ψ p) = eval (fun j ↦ eval u (ψ j)) p := by
  rw [aeval_def, algebraMap_eq, ← eval_assoc]
  rfl

/-- Substituting a family of multivariate polynomials `ψ j` of total degree at most `1` into any
multivariate polynomial `P` does not increase `totalDegree`. -/
theorem totalDegree_aeval_le_of_forall_le_one {R σ τ : Type*} [CommSemiring R]
    (ψ : σ → MvPolynomial τ R) (P : MvPolynomial σ R)
    (hψ : ∀ j : σ, (ψ j).totalDegree ≤ 1) :
    (aeval ψ P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [aeval_monomial, Finsupp.prod]
  calc
    (algebraMap R (MvPolynomial τ R) (P.coeff m) * ∏ j ∈ m.support, ψ j ^ m j).totalDegree
      ≤ (C (P.coeff m) : MvPolynomial τ R).totalDegree +
          (∏ j ∈ m.support, ψ j ^ m j).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + ∑ j ∈ m.support, (ψ j ^ m j).totalDegree := by
      gcongr
      · rw [totalDegree_C]
      · exact totalDegree_finsetProd _ _
    _ ≤ ∑ j ∈ m.support, m j * (ψ j).totalDegree := by
      rw [zero_add]
      exact Finset.sum_le_sum fun j _ ↦ totalDegree_pow _ _
    _ ≤ ∑ j ∈ m.support, m j * 1 :=
      Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (hψ j)
    _ = m.sum fun _ e ↦ e := by
      simp [Finsupp.sum]
    _ ≤ P.totalDegree := le_totalDegree hm

private lemma totalDegree_toMvPolynomial_le {R σ : Type*} [CommSemiring R] (i : σ)
    (p : Polynomial R) : (p.toMvPolynomial i).totalDegree ≤ p.natDegree := by
  classical
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  simp only [map_mul, map_pow, Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X]
  calc
    (C (p.coeff m) * (X i : MvPolynomial σ R) ^ m).totalDegree
      ≤ (C (p.coeff m) : MvPolynomial σ R).totalDegree +
          ((X i : MvPolynomial σ R) ^ m).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + m * (X i : MvPolynomial σ R).totalDegree := by
      gcongr
      · rw [totalDegree_C]
      · exact totalDegree_pow _ _
    _ ≤ m := by
      rw [zero_add]
      exact (Nat.mul_le_mul_left m (totalDegree_X_le_one i)).trans (Nat.mul_one m).le
    _ ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp m hm

private lemma natDegree_X_sub_one_pow_sub_X_pow_le {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m) :
    ((Polynomial.X - 1 : Polynomial K) ^ m - Polynomial.X ^ m).natDegree ≤ m - 1 := by
  have hc1_eq : (Polynomial.X - 1 : Polynomial K) = Polynomial.X - Polynomial.C 1 := by
    rw [Polynomial.C_1]
  have hm1 : ((Polynomial.X - 1 : Polynomial K) ^ m).Monic := by
    rw [hc1_eq]
    exact (Polynomial.monic_X_sub_C (1 : K)).pow m
  have hd1 : ((Polynomial.X - 1 : Polynomial K) ^ m).natDegree = m := by
    rw [hc1_eq, (Polynomial.monic_X_sub_C (1 : K)).natDegree_pow, Polynomial.natDegree_X_sub_C,
      mul_one]
  have hm2 : ((Polynomial.X : Polynomial K) ^ m).Monic := Polynomial.monic_X_pow m
  have hd2 : ((Polynomial.X : Polynomial K) ^ m).natDegree = m := Polynomial.natDegree_X_pow m
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [Polynomial.coeff_sub]
  rcases eq_or_lt_of_le (show m ≤ k by omega) with hmk | hmk
  · subst hmk
    have hc1 : ((Polynomial.X - 1 : Polynomial K) ^ m).coeff m = 1 := by
      have hlc := hm1.leadingCoeff
      rwa [Polynomial.leadingCoeff, hd1] at hlc
    have hc2 : ((Polynomial.X : Polynomial K) ^ m).coeff m = 1 := by
      have hlc := hm2.leadingCoeff
      rwa [Polynomial.leadingCoeff, hd2] at hlc
    rw [hc1, hc2, sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd1.trans_lt hmk),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hd2.trans_lt hmk), sub_self]

end DegreePullback

section WarningPrivate

private noncomputable def cosetBasisSubtypeEquiv {K σ : Type*} [Field K]
    {W : Submodule K (σ → K)} {k : ℕ} (b : Module.Basis (Fin k) K W)
    (P : (σ → K) → Prop) (x₀ : σ → K) :
    {u : Fin k → K // P (x₀ + (b.equivFun.symm u : σ → K))} ≃
      {x : σ → K // P x ∧ x - x₀ ∈ W} where
  toFun u := ⟨x₀ + (b.equivFun.symm u.1 : σ → K),
    ⟨u.2, by rw [add_sub_cancel_left]; exact (b.equivFun.symm u.1).2⟩⟩
  invFun x := ⟨b.equivFun ⟨x.1 - x₀, x.2.2⟩, by
    have hsub : x₀ + ((b.equivFun.symm (b.equivFun ⟨x.1 - x₀, x.2.2⟩) : W) : σ → K) = x.1 := by
      rw [LinearEquiv.symm_apply_apply]
      simp
    rw [hsub]
    exact x.2.1⟩
  left_inv u := by
    apply Subtype.ext
    dsimp only
    simp only [add_sub_cancel_left, Subtype.coe_eta]
    exact b.equivFun.apply_symm_apply u.1
  right_inv x := by
    apply Subtype.ext
    dsimp only
    rw [LinearEquiv.symm_apply_apply]
    simp

private lemma finrank_le_sum_totalDegree_of_not_dvd {K σ ι : Type*} [Field K] [Finite K]
    [Finite σ] {s : Finset ι} {f : ι → MvPolynomial σ K} (x₀ : σ → K)
    (W : Submodule K (σ → K))
    (hndvd : ¬ ringChar K ∣ Nat.card {x : σ → K // (∀ i ∈ s, eval x (f i) = 0) ∧ x - x₀ ∈ W}) :
    Module.finrank K W ≤ ∑ i ∈ s, (f i).totalDegree := by
  cases nonempty_fintype K
  let instDecEqK : DecidableEq K := Classical.decEq K
  set k := Module.finrank K W
  by_contra! hlt
  let b : Module.Basis (Fin k) K W := Module.finBasisOfFinrankEq K W rfl
  let ψ : σ → MvPolynomial (Fin k) K := fun j ↦
    C (x₀ j) + ∑ m : Fin k, C ((b m : σ → K) j) * X m
  have hψ_deg : ∀ j : σ, (ψ j).totalDegree ≤ 1 := fun j ↦
    (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; exact Nat.zero_le 1)
      ((totalDegree_finsetSum _ _).trans
        (Finset.sup_le fun m _ ↦ totalDegree_C_mul_X_le_one _ _)))
  have hψ_eval : ∀ u : Fin k → K, (fun j ↦ eval u (ψ j)) = x₀ + (b.equivFun.symm u : σ → K) := by
    intro u
    ext j
    simp only [ψ, eval_add, eval_C, eval_sum, eval_mul, eval_X, Pi.add_apply,
      Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  let g : ι → MvPolynomial (Fin k) K := fun i ↦ aeval ψ (f i)
  have hg_sum : (∑ i ∈ s, (g i).totalDegree) < Fintype.card (Fin k) := by
    rw [Fintype.card_fin]
    exact (Finset.sum_le_sum fun i _ ↦
      totalDegree_aeval_le_of_forall_le_one ψ (f i) hψ_deg).trans_lt hlt
  have hdvd : ringChar K ∣ Nat.card {u : Fin k → K // ∀ i ∈ s, eval u (g i) = 0} := by
    rw [Nat.card_eq_fintype_card]
    exact char_dvd_card_solutions_of_sum_lt (ringChar K) hg_sum
  let P_sol : (σ → K) → Prop := fun x ↦ ∀ i ∈ s, eval x (f i) = 0
  have heq_pred : ∀ u : Fin k → K,
      (∀ i ∈ s, eval u (g i) = 0) ↔ P_sol (x₀ + (b.equivFun.symm u : σ → K)) := by
    intro u
    simp only [g, eval_aeval_eq, hψ_eval u, P_sol]
  have hcard : Nat.card {u : Fin k → K // ∀ i ∈ s, eval u (g i) = 0} =
      Nat.card {x : σ → K // P_sol x ∧ x - x₀ ∈ W} :=
    Nat.card_congr
      ((Equiv.subtypeEquivRight heq_pred).trans (cosetBasisSubtypeEquiv b P_sol x₀))
  exact hndvd (hcard ▸ hdvd)

private noncomputable def extendSubspaceMap {K σ : Type*} [Field K]
    {W : Submodule K (σ → K)} {k : ℕ} (b : Module.Basis (Fin k) K W) (v : σ → K) :
    (Option (Fin k) → K) →ₗ[K] (σ → K) where
  toFun u := (b.equivFun.symm (fun m ↦ u (some m)) : σ → K) + u none • v
  map_add' u₁ u₂ := by
    have hfun : (fun m ↦ (u₁ + u₂) (some m)) = (fun m ↦ u₁ (some m)) + (fun m ↦ u₂ (some m)) := rfl
    rw [hfun, map_add, Submodule.coe_add, Pi.add_apply, add_smul]
    abel
  map_smul' c u := by
    have hfun : (fun m ↦ (c • u) (some m)) = c • (fun m ↦ u (some m)) := rfl
    rw [hfun, map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, RingHom.id_apply, smul_add,
      smul_eq_mul, smul_smul]

private lemma extendSubspaceMap_injective {K σ : Type*} [Field K]
    {W : Submodule K (σ → K)} {k : ℕ} (b : Module.Basis (Fin k) K W) {v : σ → K} (hv : v ∉ W) :
    Function.Injective (extendSubspaceMap b v) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have hnone : u none = 0 := by
    by_contra h0
    have hvmem : v ∈ W := by
      have heq : v = -(u none)⁻¹ • (b.equivFun.symm (fun m ↦ u (some m)) : σ → K) := by
        have h1 : u none • v = -(b.equivFun.symm (fun m ↦ u (some m)) : σ → K) :=
          eq_neg_of_add_eq_zero_right hu
        rw [neg_smul, ← smul_neg, ← h1, inv_smul_smul₀ h0]
      rw [heq]
      exact W.smul_mem (-(u none)⁻¹) (b.equivFun.symm _).2
    exact hv hvmem
  have hsome_zero : (b.equivFun.symm (fun m ↦ u (some m)) : σ → K) = 0 := by
    simpa [extendSubspaceMap, hnone] using hu
  have hfun_zero : (fun m ↦ u (some m)) = 0 := by
    apply b.equivFun.symm.injective
    ext j
    simpa using congr_fun hsome_zero j
  ext (_ | m)
  · exact hnone
  · exact congr_fun hfun_zero m

private lemma finrank_range_extendSubspaceMap {K σ : Type*} [Field K]
    {W : Submodule K (σ → K)} {k : ℕ} (b : Module.Basis (Fin k) K W) {v : σ → K} (hv : v ∉ W) :
    Module.finrank K (LinearMap.range (extendSubspaceMap b v)) = k + 1 := by
  have hinj := extendSubspaceMap_injective b hv
  have heq := (LinearEquiv.ofInjective (extendSubspaceMap b v) hinj).finrank_eq
  rw [← heq, Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_fin]

private lemma le_range_extendSubspaceMap {K σ : Type*} [Field K]
    {W : Submodule K (σ → K)} {k : ℕ} (b : Module.Basis (Fin k) K W) (v : σ → K) :
    W ≤ LinearMap.range (extendSubspaceMap b v) := by
  intro w hw
  refine ⟨fun o ↦ Option.elim o 0 (b.equivFun ⟨w, hw⟩), ?_⟩
  change ((b.equivFun.symm (b.equivFun ⟨w, hw⟩) : W) : σ → K) + (0 : K) • v = w
  rw [LinearEquiv.symm_apply_apply, zero_smul, add_zero]

private lemma step_lt_bound {K σ : Type*} [Field K] [Finite K] [Finite σ]
    (P : (σ → K) → Prop) (x₀ : σ → K) (W : Submodule K (σ → K)) {k d : ℕ}
    (hW : Module.finrank K W = k) (hkd : k < d) (hdn : d < Nat.card σ)
    (hndvd : ¬ ringChar K ∣ Nat.card {x : σ → K // P x ∧ x - x₀ ∈ W})
    (hmax : ∀ W' : Submodule K (σ → K), k < Module.finrank K W' →
      ringChar K ∣ Nat.card {x : σ → K // P x ∧ x - x₀ ∈ W'}) :
    Nat.card K ^ (Nat.card σ - d) ≤ Nat.card {x : σ → K // P x} := by
  classical
  -- Step 1: Construct a surjective map from `W × Kˣ × S_out` onto `(σ → K) \ W`.
  let b : Module.Basis (Fin k) K W := Module.finBasisOfFinrankEq K W hW
  let Ψ : W × Kˣ × {x : σ → K // P x ∧ x - x₀ ∉ W} → {v : σ → K // v ∉ W} := fun ⟨w, t, x⟩ ↦
    ⟨(w : σ → K) + (t : K) • (x.1 - x₀), fun hmem ↦ by
      have hxmem : (x.1 - x₀) ∈ W := by
        have h1 : (t : K) • (x.1 - x₀) ∈ W := by
          simpa using W.sub_mem hmem w.2
        simpa [Units.smul_def] using W.smul_mem (↑t⁻¹ : K) h1
      exact x.2.2 hxmem⟩
  have hΨ_surj : Function.Surjective Ψ := by
    rintro ⟨v, hv⟩
    let W' := LinearMap.range (extendSubspaceMap b v)
    have hW'_rank : Module.finrank K W' = k + 1 := finrank_range_extendSubspaceMap b hv
    have hdvdW' : ringChar K ∣ Nat.card {x : σ → K // P x ∧ x - x₀ ∈ W'} := hmax W' (by omega)
    have hex : ∃ x : σ → K, P x ∧ x - x₀ ∈ W' ∧ x - x₀ ∉ W := by
      by_contra! hall
      have heq_card : Nat.card {x : σ → K // P x ∧ x - x₀ ∈ W'} =
          Nat.card {x : σ → K // P x ∧ x - x₀ ∈ W} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun x ↦
          ⟨fun ⟨hPx, hxW'⟩ ↦ ⟨hPx, hall x hPx hxW'⟩,
           fun ⟨hPx, hxW⟩ ↦ ⟨hPx, le_range_extendSubspaceMap b v hxW⟩⟩)
      exact hndvd (heq_card ▸ hdvdW')
    obtain ⟨x, hPx, ⟨u, hu⟩, hxnotW⟩ := hex
    let w₀ : W := b.equivFun.symm (fun m ↦ u (some m))
    have hc0 : u none ≠ 0 := by
      intro h0
      apply hxnotW
      have hxw : x - x₀ = (w₀ : σ → K) := by
        simpa [extendSubspaceMap, w₀, h0] using hu.symm
      rw [hxw]
      exact w₀.2
    let t : Kˣ := Units.mk0 (u none)⁻¹ (inv_ne_zero hc0)
    refine ⟨⟨-((u none)⁻¹ • w₀), ⟨t, ⟨x, hPx, hxnotW⟩⟩⟩, ?_⟩
    apply Subtype.ext
    have hu' : (w₀ : σ → K) + u none • v = x - x₀ := hu
    calc
      ((-((u none)⁻¹ • w₀) : W) : σ → K) + (t : K) • (x - x₀)
        = -(u none)⁻¹ • (w₀ : σ → K) + (u none)⁻¹ • ((w₀ : σ → K) + u none • v) := by
          simp [t, hu']
      _ = v := by
          rw [smul_add, neg_smul, neg_add_cancel_left, inv_smul_smul₀ hc0]
  -- Step 2: Compare cardinalities and cancel `q ^ k * (q - 1) > 0`.
  have hcard_le := Nat.card_le_card_of_surjective Ψ hΨ_surj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_units] at hcard_le
  have hcard_W : Nat.card W = Nat.card K ^ k := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := W), hW]
  have hcard_compl : Nat.card {v : σ → K // v ∉ W} =
      Nat.card K ^ Nat.card σ - Nat.card K ^ k := by
    have hsum := (Nat.card_congr (Equiv.sumCompl (fun v : σ → K ↦ v ∈ W))).symm
    rw [Nat.card_sum, Nat.card_fun] at hsum
    have hmem_eq : Nat.card {v : σ → K // v ∈ W} = Nat.card W :=
      Nat.card_congr (Equiv.refl W)
    rw [hmem_eq, hcard_W] at hsum
    omega
  rw [hcard_W, hcard_compl] at hcard_le
  set q := Nat.card K
  set n := Nat.card σ
  set N_out := Nat.card {x : σ → K // P x ∧ x - x₀ ∉ W}
  have hq_gt : 1 < q := Finite.one_lt_card
  have hkn : k ≤ n - 1 := by omega
  have hqk_le : q ^ k ≤ q ^ (n - 1) := Nat.pow_le_pow_right (by omega) hkn
  have hmul_le : (q ^ k * (q - 1)) * q ^ (n - k - 1) ≤ (q ^ k * (q - 1)) * N_out := by
    have hpow_split : q ^ k * q ^ (n - k - 1) = q ^ (n - 1) := by
      rw [← pow_add, show k + (n - k - 1) = n - 1 by omega]
    have hqn : q * q ^ (n - 1) = q ^ n := by
      rw [← pow_succ', show n - 1 + 1 = n by omega]
    calc
      (q ^ k * (q - 1)) * q ^ (n - k - 1)
        = (q - 1) * (q ^ k * q ^ (n - k - 1)) := by ring
      _ = (q - 1) * q ^ (n - 1) := by rw [hpow_split]
      _ = q * q ^ (n - 1) - 1 * q ^ (n - 1) := Nat.sub_mul q 1 (q ^ (n - 1))
      _ = q ^ n - q ^ (n - 1) := by rw [hqn, one_mul]
      _ ≤ q ^ n - q ^ k := Nat.sub_le_sub_left hqk_le (q ^ n)
      _ ≤ q ^ k * ((q - 1) * N_out) := hcard_le
      _ = (q ^ k * (q - 1)) * N_out := (mul_assoc _ _ _).symm
  have hpos : 0 < q ^ k * (q - 1) := Nat.mul_pos (pow_pos (by omega) k) (by omega)
  have hSout_ge : q ^ (n - k - 1) ≤ N_out := Nat.le_of_mul_le_mul_left hmul_le hpos
  have hSout_le_V : N_out ≤ Nat.card {x : σ → K // P x} :=
    Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, x.2.1⟩)
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  exact (Nat.pow_le_pow_right (by omega) (show n - d ≤ n - k - 1 by omega)).trans
    (hSout_ge.trans hSout_le_V)

private lemma sum_boole_coset_eq_natCard_cast {K σ : Type*} [Field K] [Fintype K]
    {W : Submodule K (σ → K)} {d : ℕ} (b : Module.Basis (Fin d) K W)
    (P_sol : (σ → K) → Prop) [DecidablePred P_sol] (z : σ → K) :
    (∑ u' : Fin d → K, if P_sol (z + (b.equivFun.symm u' : σ → K)) then (1 : K) else 0) =
      (Nat.card {x : σ → K // P_sol x ∧ x - z ∈ W} : K) := by
  have hsum_card :
      (∑ u' : Fin d → K, if P_sol (z + (b.equivFun.symm u' : σ → K)) then (1 : K) else 0) =
        (Fintype.card {u' : Fin d → K // P_sol (z + (b.equivFun.symm u' : σ → K))} : K) := by
    rw [Fintype.card_subtype]
    simp [Finset.sum_boole]
  rw [hsum_card, ← Nat.card_eq_fintype_card]
  congr 1
  exact Nat.card_congr (cosetBasisSubtypeEquiv b P_sol z)

private lemma coset_card_cast_eq {K σ ι : Type*} [Field K] [Finite K] [Finite σ]
    {s : Finset ι} {f : ι → MvPolynomial σ K} (x₀ y : σ → K) (W : Submodule K (σ → K))
    (hW : Module.finrank K W = ∑ i ∈ s, (f i).totalDegree) :
    (Nat.card {x : σ → K // (∀ i ∈ s, eval x (f i) = 0) ∧ x - y ∈ W} : K) =
      (Nat.card {x : σ → K // (∀ i ∈ s, eval x (f i) = 0) ∧ x - x₀ ∈ W} : K) := by
  by_cases hyx : y - x₀ ∈ W
  · congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ and_congr_right fun _ ↦ by
      have hsplit : x - y = (x - x₀) - (y - x₀) := by abel
      rw [hsplit, W.sub_mem_iff_left hyx])
  · classical
    -- Step 1: Parameterize `(x₀ + W) ⊕ K • (y - x₀)` by `Option (Fin d)` coordinates.
    cases nonempty_fintype K
    set d := ∑ i ∈ s, (f i).totalDegree
    set q := Fintype.card K
    have hq_gt : 1 < q := Fintype.one_lt_card
    have hq1 : 1 ≤ q - 1 := by omega
    let b : Module.Basis (Fin d) K W := Module.finBasisOfFinrankEq K W hW
    let v : σ → K := y - x₀
    let ψ : σ → MvPolynomial (Option (Fin d)) K := fun j ↦
      C (x₀ j) + (∑ m : Fin d, C ((b m : σ → K) j) * X (some m)) + C (v j) * X none
    have hψ_deg : ∀ j : σ, (ψ j).totalDegree ≤ 1 := fun j ↦
      (totalDegree_add _ _).trans (max_le
        ((totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; exact Nat.zero_le 1)
          ((totalDegree_finsetSum _ _).trans
            (Finset.sup_le fun m _ ↦ totalDegree_C_mul_X_le_one _ _))))
        (totalDegree_C_mul_X_le_one _ _))
    have hψ_eval : ∀ (t : K) (u' : Fin d → K),
        (fun j ↦ eval (fun o ↦ Option.elim o t u') (ψ j)) =
          x₀ + (b.equivFun.symm u' : σ → K) + t • v := fun t u' ↦ by
      ext j
      simp only [ψ, eval_add, eval_C, eval_sum, eval_mul, eval_X, Option.elim_some,
        Option.elim_none, Pi.add_apply, Module.Basis.equivFun_symm_apply, Submodule.coe_sum,
        Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    -- Step 2: Build `Q = L * F` of total degree `< (q - 1) * (d + 1)` so its sum vanishes.
    let h : ι → MvPolynomial (Option (Fin d)) K := fun i ↦ aeval ψ (f i)
    let P₀ : Polynomial K := (Polynomial.X - 1) ^ (q - 1) - Polynomial.X ^ (q - 1)
    let L : MvPolynomial (Option (Fin d)) K := P₀.toMvPolynomial none
    let F : MvPolynomial (Option (Fin d)) K := ∏ i ∈ s, (1 - h i ^ (q - 1))
    let Q : MvPolynomial (Option (Fin d)) K := L * F
    have hL_deg : L.totalDegree ≤ q - 2 :=
      (totalDegree_toMvPolynomial_le none P₀).trans
        ((natDegree_X_sub_one_pow_sub_X_pow_le hq1).trans (by omega))
    have hF_deg : F.totalDegree ≤ (q - 1) * d := by
      calc
        F.totalDegree ≤ ∑ i ∈ s, (1 - h i ^ (q - 1)).totalDegree := totalDegree_finsetProd s _
        _ ≤ ∑ i ∈ s, (q - 1) * (h i).totalDegree := Finset.sum_le_sum fun i _ ↦
          ((totalDegree_sub _ _).trans (by simp)).trans (totalDegree_pow _ _)
        _ = (q - 1) * ∑ i ∈ s, (h i).totalDegree := (Finset.mul_sum _ _ _).symm
        _ ≤ (q - 1) * d := Nat.mul_le_mul_left (q - 1)
          (Finset.sum_le_sum fun i _ ↦ totalDegree_aeval_le_of_forall_le_one ψ (f i) hψ_deg)
    have hQ_deg : Q.totalDegree < (q - 1) * Fintype.card (Option (Fin d)) := by
      rw [Fintype.card_option, Fintype.card_fin]
      calc
        Q.totalDegree ≤ L.totalDegree + F.totalDegree := totalDegree_mul L F
        _ ≤ (q - 2) + (q - 1) * d := add_le_add hL_deg hF_deg
        _ < (q - 1) + (q - 1) * d := Nat.add_lt_add_right (by omega) _
        _ = (q - 1) * (d + 1) := by ring
    have hsum_zero : ∑ u : Option (Fin d) → K, eval u Q = 0 :=
      MvPolynomial.sum_eval_eq_zero Q hQ_deg
    -- Step 3: Evaluate `∑ Q` fiberwise over `t : K` to isolate `t = 0` (`x₀ + W`) and
    -- `t = 1` (`y + W`).
    let P_sol : (σ → K) → Prop := fun x ↦ ∀ i ∈ s, eval x (f i) = 0
    have hF_eval : ∀ (t : K) (u' : Fin d → K),
        eval (fun o ↦ Option.elim o t u') F =
          if P_sol (x₀ + (b.equivFun.symm u' : σ → K) + t • v) then 1 else 0 := by
      intro t u'
      rw [eval_prod]
      have hpt : ∀ i ∈ s, eval (fun o ↦ Option.elim o t u') (h i) =
          eval (x₀ + (b.equivFun.symm u' : σ → K) + t • v) (f i) := fun i _ ↦ by
        rw [eval_aeval_eq, hψ_eval t u']
      simp only [map_sub, map_one, map_pow]
      split_ifs with hxV
      · exact Finset.prod_eq_one fun i hi ↦ by
          rw [hpt i hi, hxV i hi, zero_pow (by omega), sub_zero]
      · dsimp only [P_sol] at hxV; push Not at hxV
        obtain ⟨i, hi, hne⟩ := hxV
        exact Finset.prod_eq_zero hi (by rw [hpt i hi, FiniteField.pow_card_sub_one_eq_one _ hne,
          sub_self])
    let δ : K → K := fun a ↦ 1 - a ^ (q - 1)
    have hδ : ∀ a : K, δ a = if a = 0 then 1 else 0 := fun a ↦ by
      split_ifs with ha
      · simp [δ, ha, zero_pow (show q - 1 ≠ 0 by omega)]
      · dsimp only [δ]; rw [FiniteField.pow_card_sub_one_eq_one a ha, sub_self]
    have hL_eval : ∀ (t : K) (u' : Fin d → K),
        eval (fun o ↦ Option.elim o t u') L = δ t - δ (t - 1) := fun t u' ↦ by
      simp only [L, P₀, δ, eval_toMvPolynomial, Option.elim_none, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      ring
    let e_opt : K × (Fin d → K) ≃ (Option (Fin d) → K) :=
      { toFun := fun p o ↦ Option.elim o p.1 p.2
        invFun := fun u ↦ (u none, fun m ↦ u (some m))
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun u ↦ by ext (_ | m) <;> rfl }
    let G : K → K := fun t ↦
      ∑ u' : Fin d → K, if P_sol (x₀ + (b.equivFun.symm u' : σ → K) + t • v) then (1 : K) else 0
    have hsum_eq : (∑ u : Option (Fin d) → K, eval u Q) = G 0 - G 1 := by
      rw [← e_opt.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ t : K, (∑ u' : Fin d → K, eval (e_opt (t, u')) Q) =
          (δ t - δ (t - 1)) * G t := fun t ↦ by
        simp only [e_opt, Equiv.coe_fn_mk, Q, eval_mul, hL_eval, hF_eval, G, Finset.mul_sum]
      simp_rw [hterm, sub_mul, Finset.sum_sub_distrib, hδ, ite_mul, one_mul, zero_mul]
      have hs0 : (∑ t : K, if t = 0 then G t else 0) = G 0 := by simp
      have hs1 : (∑ t : K, if t - 1 = 0 then G t else 0) = G 1 := by
        simp [show ∀ t : K, t - 1 = 0 ↔ t = 1 from fun _ ↦ sub_eq_zero]
      rw [hs0, hs1]
    have hG0 : G 0 = (Nat.card {x : σ → K // P_sol x ∧ x - x₀ ∈ W} : K) := by
      dsimp only [G]; simp_rw [zero_smul, add_zero]
      exact sum_boole_coset_eq_natCard_cast b P_sol x₀
    have hG1 : G 1 = (Nat.card {x : σ → K // P_sol x ∧ x - y ∈ W} : K) := by
      have hy_eq : ∀ u' : Fin d → K,
          x₀ + (b.equivFun.symm u' : σ → K) + (1 : K) • v =
            y + (b.equivFun.symm u' : σ → K) := fun _ ↦ by simp only [v, one_smul]; abel
      dsimp only [G]; simp_rw [hy_eq]
      exact sum_boole_coset_eq_natCard_cast b P_sol y
    rw [hsum_eq, hG0, hG1, sub_eq_zero] at hsum_zero
    exact hsum_zero.symm

private lemma step_eq_bound {K σ ι : Type*} [Field K] [Finite K] [Finite σ]
    {s : Finset ι} {f : ι → MvPolynomial σ K} (x₀ : σ → K) (W : Submodule K (σ → K))
    (hW : Module.finrank K W = ∑ i ∈ s, (f i).totalDegree)
    (hdn : (∑ i ∈ s, (f i).totalDegree) < Nat.card σ)
    (hndvd : ¬ ringChar K ∣ Nat.card {x : σ → K // (∀ i ∈ s, eval x (f i) = 0) ∧ x - x₀ ∈ W}) :
    Nat.card K ^ (Nat.card σ - ∑ i ∈ s, (f i).totalDegree) ≤
      Nat.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} := by
  have hcast_ne : (Nat.card {x : σ → K // (∀ i ∈ s, eval x (f i) = 0) ∧ x - x₀ ∈ W} : K) ≠ 0 := by
    rwa [Ne, ringChar.spec]
  have hcoset_nonempty : ∀ y : σ → K, ∃ x : σ → K, (∀ i ∈ s, eval x (f i) = 0) ∧ x - y ∈ W := by
    intro y
    have hy_ne : (Nat.card {x : σ → K // (∀ i ∈ s, eval x (f i) = 0) ∧ x - y ∈ W} : K) ≠ 0 := by
      rwa [coset_card_cast_eq x₀ y W hW]
    have hcard_ne : Nat.card {x : σ → K // (∀ i ∈ s, eval x (f i) = 0) ∧ x - y ∈ W} ≠ 0 := by
      intro h0
      exact hy_ne (by simp [h0])
    obtain ⟨⟨x, hx⟩⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hcard_ne)
    exact ⟨x, hx⟩
  let Φ : W × {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} → (σ → K) := fun ⟨w, x⟩ ↦ x.1 - (w : σ → K)
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    obtain ⟨x, hxV, hxyW⟩ := hcoset_nonempty y
    refine ⟨⟨⟨x - y, hxyW⟩, ⟨x, hxV⟩⟩, ?_⟩
    simp [Φ]
  have hcard_le := Nat.card_le_card_of_surjective Φ hΦ_surj
  rw [Nat.card_prod, Nat.card_fun, Module.natCard_eq_pow_finrank (K := K) (V := W), hW] at hcard_le
  set q := Nat.card K
  set d := ∑ i ∈ s, (f i).totalDegree
  set n := Nat.card σ
  have hpow_split : q ^ d * q ^ (n - d) = q ^ n := by
    rw [← pow_add, show d + (n - d) = n by omega]
  have hpos : 0 < q ^ d := pow_pos Nat.card_pos d
  exact Nat.le_of_mul_le_mul_left (hpow_split.symm ▸ hcard_le) hpos

end WarningPrivate

section MainTheorems

/-- **Warning's second theorem** (`Nat.card` formulation): over a finite field `K` and a finite
variable index type `σ`, if `(∑ i ∈ s, (f i).totalDegree) < Nat.card σ` and `(f i)_{i ∈ s}` admits
at least one common zero in `σ → K`, then the solution locus has cardinality at least
`Nat.card K ^ (Nat.card σ - ∑ i ∈ s, (f i).totalDegree)`. -/
theorem pow_sub_le_natCard_solutions_of_sum_lt {K σ ι : Type*} [Field K] [Finite K] [Finite σ]
    {s : Finset ι} {f : ι → MvPolynomial σ K}
    (h : (∑ i ∈ s, (f i).totalDegree) < Nat.card σ)
    (hsol : ∃ x : σ → K, ∀ i ∈ s, eval x (f i) = 0) :
    Nat.card K ^ (Nat.card σ - ∑ i ∈ s, (f i).totalDegree) ≤
      Nat.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} := by
  classical
  -- Step 1: Choose a maximum-dimension subspace `W` with `ringChar K ∤ |V ∩ (x₀ + W)|`.
  obtain ⟨x_init, hx_init⟩ := hsol
  have hp_prime : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
  let P_sol : (σ → K) → Prop := fun x ↦ ∀ i ∈ s, eval x (f i) = 0
  let dims : Finset ℕ :=
    (Finset.range (Nat.card σ + 1)).filter fun r ↦
      ∃ (x₀ : σ → K) (W : Submodule K (σ → K)),
        Module.finrank K W = r ∧
          ¬ ringChar K ∣ Nat.card {x : σ → K // P_sol x ∧ x - x₀ ∈ W}
  have h0_mem : 0 ∈ dims := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), x_init, ⊥, finrank_bot K (σ → K), ?_⟩
    have hbot_card : Nat.card {x : σ → K // P_sol x ∧ x - x_init ∈ (⊥ : Submodule K (σ → K))} =
        1 := by
      let instBotUniq : Unique {x : σ → K // P_sol x ∧ x - x_init ∈ (⊥ : Submodule K (σ → K))} :=
        { default := ⟨x_init, hx_init, by simp⟩
          uniq := fun ⟨x, _, hx⟩ ↦ Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot K).mp hx)) }
      exact Nat.card_unique
    rw [hbot_card]
    exact hp_prime.not_dvd_one
  let k : ℕ := dims.max' ⟨0, h0_mem⟩
  have hk_mem : k ∈ dims := Finset.max'_mem dims ⟨0, h0_mem⟩
  obtain ⟨_, x₀, W, hW_rank, hndvd⟩ := Finset.mem_filter.mp hk_mem
  -- Step 2: Deduce `k ≤ ∑ i ∈ s, (f i).totalDegree` via Chevalley-Warning on `x₀ + W`.
  have hkd_le : k ≤ ∑ i ∈ s, (f i).totalDegree :=
    hW_rank ▸ finrank_le_sum_totalDegree_of_not_dvd x₀ W hndvd
  -- Step 3: Split into `k < d` (`step_lt_bound`) and `k = d` (`step_eq_bound`).
  rcases lt_or_eq_of_le hkd_le with hkd_lt | hkd_eq
  · refine step_lt_bound P_sol x₀ W hW_rank hkd_lt h hndvd ?_
    intro W' hkW'
    by_contra hndvd'
    have hW'_le : Module.finrank K W' ≤ Nat.card σ := by
      cases nonempty_fintype σ
      rw [Nat.card_eq_fintype_card (α := σ)]
      simpa [Module.finrank_fintype_fun_eq_card] using W'.finrank_le
    have hmem' : Module.finrank K W' ∈ dims := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hW'_le), x₀, W', rfl, hndvd'⟩
    exact Nat.not_le_of_lt hkW' (Finset.le_max' dims _ hmem')
  · exact step_eq_bound x₀ W (hW_rank.trans hkd_eq) h hndvd

/-- **Warning's second theorem** (`Fintype.card` formulation): if `(f i)_{i ∈ s}` is a finite family
of multivariate polynomials over a finite field `K` whose total degrees sum to strictly less than
`Fintype.card σ`, and if they admit at least one common zero in `σ → K`, then the number of common
zeros is at least `Fintype.card K ^ (Fintype.card σ - ∑ i ∈ s, (f i).totalDegree)`. -/
theorem pow_sub_le_card_solutions_of_sum_lt {K σ ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype σ] [DecidableEq σ] {s : Finset ι} {f : ι → MvPolynomial σ K}
    (h : (∑ i ∈ s, (f i).totalDegree) < Fintype.card σ)
    (hsol : ∃ x : σ → K, ∀ i ∈ s, eval x (f i) = 0) :
    Fintype.card K ^ (Fintype.card σ - ∑ i ∈ s, (f i).totalDegree) ≤
      Fintype.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} := by
  rw [← Nat.card_eq_fintype_card (α := K), ← Nat.card_eq_fintype_card (α := σ),
    ← Nat.card_eq_fintype_card (α := {x : σ → K // ∀ i ∈ s, eval x (f i) = 0})]
  rw [← Nat.card_eq_fintype_card (α := σ)] at h
  exact pow_sub_le_natCard_solutions_of_sum_lt h hsol

end MainTheorems

section Specializations

/-- **Warning's second theorem** for a `Fintype`-indexed family (`Nat.card` formulation). -/
theorem pow_sub_le_natCard_solutions_of_fintype_sum_lt {K σ ι : Type*} [Field K] [Finite K]
    [Finite σ] [Fintype ι] {f : ι → MvPolynomial σ K}
    (h : (∑ i : ι, (f i).totalDegree) < Nat.card σ)
    (hsol : ∃ x : σ → K, ∀ i : ι, eval x (f i) = 0) :
    Nat.card K ^ (Nat.card σ - ∑ i : ι, (f i).totalDegree) ≤
      Nat.card {x : σ → K // ∀ i : ι, eval x (f i) = 0} := by
  have hsol' : ∃ x : σ → K, ∀ i ∈ (Finset.univ : Finset ι), eval x (f i) = 0 :=
    let ⟨x, hx⟩ := hsol; ⟨x, fun i _ ↦ hx i⟩
  simpa using pow_sub_le_natCard_solutions_of_sum_lt h hsol'

/-- **Warning's second theorem** for a `Fintype`-indexed family (`Fintype.card` formulation). -/
theorem pow_sub_le_card_solutions_of_fintype_sum_lt {K σ ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype σ] [DecidableEq σ] [Fintype ι] {f : ι → MvPolynomial σ K}
    (h : (∑ i : ι, (f i).totalDegree) < Fintype.card σ)
    (hsol : ∃ x : σ → K, ∀ i : ι, eval x (f i) = 0) :
    Fintype.card K ^ (Fintype.card σ - ∑ i : ι, (f i).totalDegree) ≤
      Fintype.card {x : σ → K // ∀ i : ι, eval x (f i) = 0} := by
  have hsol' : ∃ x : σ → K, ∀ i ∈ (Finset.univ : Finset ι), eval x (f i) = 0 :=
    let ⟨x, hx⟩ := hsol; ⟨x, fun i _ ↦ hx i⟩
  simpa using pow_sub_le_card_solutions_of_sum_lt h hsol'

/-- **Warning's second theorem** for polynomial systems with vanishing constant terms (`Nat.card`
formulation): since the origin `0` is a common zero, no separate existence witness is needed. -/
theorem pow_sub_le_natCard_solutions_of_constantCoeff_eq_zero {K σ ι : Type*} [Field K] [Finite K]
    [Finite σ] {s : Finset ι} {f : ι → MvPolynomial σ K}
    (h : (∑ i ∈ s, (f i).totalDegree) < Nat.card σ)
    (h0 : ∀ i ∈ s, constantCoeff (f i) = 0) :
    Nat.card K ^ (Nat.card σ - ∑ i ∈ s, (f i).totalDegree) ≤
      Nat.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} :=
  pow_sub_le_natCard_solutions_of_sum_lt h ⟨0, fun i hi ↦ by rw [eval_zero, h0 i hi]⟩

/-- **Warning's second theorem** for polynomial systems with vanishing constant terms
(`Fintype.card` formulation). -/
theorem pow_sub_le_card_solutions_of_constantCoeff_eq_zero {K σ ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype σ] [DecidableEq σ] {s : Finset ι} {f : ι → MvPolynomial σ K}
    (h : (∑ i ∈ s, (f i).totalDegree) < Fintype.card σ)
    (h0 : ∀ i ∈ s, constantCoeff (f i) = 0) :
    Fintype.card K ^ (Fintype.card σ - ∑ i ∈ s, (f i).totalDegree) ≤
      Fintype.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} :=
  pow_sub_le_card_solutions_of_sum_lt h ⟨0, fun i hi ↦ by rw [eval_zero, h0 i hi]⟩

/-- **Warning's second theorem**, single-polynomial `Nat.card` formulation. -/
theorem pow_sub_le_natCard_solutions {K σ : Type*} [Field K] [Finite K] [Finite σ]
    {f : MvPolynomial σ K} (h : f.totalDegree < Nat.card σ)
    (hsol : ∃ x : σ → K, eval x f = 0) :
    Nat.card K ^ (Nat.card σ - f.totalDegree) ≤ Nat.card {x : σ → K // eval x f = 0} := by
  have h1 := pow_sub_le_natCard_solutions_of_fintype_sum_lt (f := fun _ : Unit ↦ f)
    (by simpa using h) (let ⟨x, hx⟩ := hsol; ⟨x, fun _ ↦ hx⟩)
  simpa [Nat.card_congr (Equiv.subtypeEquivRight fun (x : σ → K) ↦
    ⟨fun (hu : ∀ _ : Unit, eval x f = 0) ↦ hu (), fun hx _ ↦ hx⟩)] using h1

/-- **Warning's second theorem**, single-polynomial `Fintype.card` formulation. -/
theorem pow_sub_le_card_solutions {K σ : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype σ] [DecidableEq σ] {f : MvPolynomial σ K}
    (h : f.totalDegree < Fintype.card σ) (hsol : ∃ x : σ → K, eval x f = 0) :
    Fintype.card K ^ (Fintype.card σ - f.totalDegree) ≤
      Fintype.card {x : σ → K // eval x f = 0} := by
  rw [← Nat.card_eq_fintype_card (α := K), ← Nat.card_eq_fintype_card (α := σ),
    ← Nat.card_eq_fintype_card (α := {x : σ → K // eval x f = 0})]
  rw [← Nat.card_eq_fintype_card (α := σ)] at h
  exact pow_sub_le_natCard_solutions h hsol

/-- **Warning's second theorem**, binary `Nat.card` formulation. -/
theorem pow_sub_le_natCard_solutions_of_add_lt {K σ : Type*} [Field K] [Finite K] [Finite σ]
    {f₁ f₂ : MvPolynomial σ K} (h : f₁.totalDegree + f₂.totalDegree < Nat.card σ)
    (hsol : ∃ x : σ → K, eval x f₁ = 0 ∧ eval x f₂ = 0) :
    Nat.card K ^ (Nat.card σ - (f₁.totalDegree + f₂.totalDegree)) ≤
      Nat.card {x : σ → K // eval x f₁ = 0 ∧ eval x f₂ = 0} := by
  let F : Bool → MvPolynomial σ K := fun b ↦ cond b f₂ f₁
  have hsum : ∑ b : Bool, (F b).totalDegree = f₁.totalDegree + f₂.totalDegree := by
    simp [F, add_comm]
  have h1 := pow_sub_le_natCard_solutions_of_fintype_sum_lt (f := F) (hsum.trans_lt h)
    (let ⟨x, hx⟩ := hsol; ⟨x, Bool.forall_bool.mpr hx⟩)
  rw [hsum] at h1
  exact h1.trans_eq (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Bool.forall_bool))

/-- **Warning's second theorem**, binary `Fintype.card` formulation. -/
theorem pow_sub_le_card_solutions_of_add_lt {K σ : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype σ] [DecidableEq σ] {f₁ f₂ : MvPolynomial σ K}
    (h : f₁.totalDegree + f₂.totalDegree < Fintype.card σ)
    (hsol : ∃ x : σ → K, eval x f₁ = 0 ∧ eval x f₂ = 0) :
    Fintype.card K ^ (Fintype.card σ - (f₁.totalDegree + f₂.totalDegree)) ≤
      Fintype.card {x : σ → K // eval x f₁ = 0 ∧ eval x f₂ = 0} := by
  rw [← Nat.card_eq_fintype_card (α := K), ← Nat.card_eq_fintype_card (α := σ),
    ← Nat.card_eq_fintype_card (α := {x : σ → K // eval x f₁ = 0 ∧ eval x f₂ = 0})]
  rw [← Nat.card_eq_fintype_card (α := σ)] at h
  exact pow_sub_le_natCard_solutions_of_add_lt h hsol

end Specializations

section ZPowBounds

/-- Uniform `zpow` lower bound for a finite polynomial system over a finite field `K` in any strict
linearly ordered semifield `R` (such as `ℚ` or `ℝ`): for any upper bound `d` on
`∑ i ∈ s, (f i).totalDegree` (without requiring `d < Nat.card σ`), if a common zero exists then the
common zero locus has cardinality at least `(Nat.card K : R) ^ ((Nat.card σ : ℤ) - (d : ℤ))`. -/
theorem zpow_sub_le_card_solutions_of_sum_le {K σ ι R : Type*} [Field K] [Finite K] [Finite σ]
    [Semifield R] [LinearOrder R] [IsStrictOrderedRing R] {s : Finset ι}
    {f : ι → MvPolynomial σ K} {d : ℕ} (hd : (∑ i ∈ s, (f i).totalDegree) ≤ d)
    (hsol : ∃ x : σ → K, ∀ i ∈ s, eval x (f i) = 0) :
    (Nat.card K : R) ^ ((Nat.card σ : ℤ) - (d : ℤ)) ≤
      (Nat.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} : R) := by
  have hq1 : (1 : R) ≤ (Nat.card K : R) := by
    exact_mod_cast Nat.one_le_of_lt Finite.one_lt_card
  set D := ∑ i ∈ s, (f i).totalDegree
  by_cases hDn : D < Nat.card σ
  · have hnat := pow_sub_le_natCard_solutions_of_sum_lt hDn hsol
    have hcast : ((Nat.card K : R) ^ (Nat.card σ - D)) ≤
        (Nat.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} : R) := by
      exact_mod_cast hnat
    refine le_trans ?_ hcast
    rw [← zpow_natCast (Nat.card K : R) (Nat.card σ - D)]
    exact zpow_le_zpow_right₀ hq1 (by omega)
  · have hexp_nonpos : (Nat.card σ : ℤ) - (d : ℤ) ≤ 0 := by omega
    have hzpow_le_one : (Nat.card K : R) ^ ((Nat.card σ : ℤ) - (d : ℤ)) ≤ 1 := by
      simpa using zpow_le_zpow_right₀ hq1 hexp_nonpos
    obtain ⟨x₀, hx₀⟩ := hsol
    let instNonempty : Nonempty {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} := ⟨⟨x₀, hx₀⟩⟩
    have hcard_pos : 1 ≤ Nat.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} := Nat.card_pos
    exact hzpow_le_one.trans (by exact_mod_cast hcard_pos)

/-- Uniform single-polynomial `zpow` lower bound in any strict linearly ordered semifield `R`
(such as `ℚ` or `ℝ`): for any `d : ℕ` (without requiring `d < Nat.card σ`) and any
`f : MvPolynomial σ K` with `f.totalDegree ≤ d` and `∃ x, eval x f = 0`, the zero locus of `f` has
cardinality at least `(Nat.card K : R) ^ ((Nat.card σ : ℤ) - (d : ℤ))`. -/
theorem zpow_sub_le_card_solutions_of_totalDegree_le {K σ R : Type*} [Field K] [Finite K]
    [Finite σ] [Semifield R] [LinearOrder R] [IsStrictOrderedRing R] {f : MvPolynomial σ K}
    {d : ℕ} (hd : f.totalDegree ≤ d) (hsol : ∃ x : σ → K, eval x f = 0) :
    (Nat.card K : R) ^ ((Nat.card σ : ℤ) - (d : ℤ)) ≤
      (Nat.card {x : σ → K // eval x f = 0} : R) := by
  have h1 := zpow_sub_le_card_solutions_of_sum_le (R := R) (s := ({()} : Finset Unit))
    (f := fun _ : Unit ↦ f) (by simpa using hd) (let ⟨x, hx⟩ := hsol; ⟨x, fun _ _ ↦ hx⟩)
  refine h1.trans_eq ?_
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun (x : σ → K) ↦
    ⟨fun h ↦ h () (Finset.mem_singleton_self ()), fun hx _ _ ↦ hx⟩)

/-- `Fintype.card` version of `zpow_sub_le_card_solutions_of_totalDegree_le`. -/
theorem zpow_sub_le_fintypeCard_solutions_of_totalDegree_le {K σ R : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype σ] [DecidableEq σ] [Semifield R] [LinearOrder R]
    [IsStrictOrderedRing R] {f : MvPolynomial σ K} {d : ℕ} (hd : f.totalDegree ≤ d)
    (hsol : ∃ x : σ → K, eval x f = 0) :
    (Fintype.card K : R) ^ ((Fintype.card σ : ℤ) - (d : ℤ)) ≤
      (Fintype.card {x : σ → K // eval x f = 0} : R) := by
  rw [← Nat.card_eq_fintype_card (α := K), ← Nat.card_eq_fintype_card (α := σ),
    ← Nat.card_eq_fintype_card (α := {x : σ → K // eval x f = 0})]
  exact zpow_sub_le_card_solutions_of_totalDegree_le hd hsol

/-- Uniform `zpow` lower bound for a polynomial `f` with `constantCoeff f = 0` and
`f.totalDegree ≤ d` (covering both `f = 0` and homogeneous polynomials of positive degree at most
`d`). -/
theorem zpow_sub_le_card_solutions_of_constantCoeff_eq_zero {K σ R : Type*} [Field K] [Finite K]
    [Finite σ] [Semifield R] [LinearOrder R] [IsStrictOrderedRing R] {f : MvPolynomial σ K}
    {d : ℕ} (hd : f.totalDegree ≤ d) (h0 : constantCoeff f = 0) :
    (Nat.card K : R) ^ ((Nat.card σ : ℤ) - (d : ℤ)) ≤
      (Nat.card {x : σ → K // eval x f = 0} : R) :=
  zpow_sub_le_card_solutions_of_totalDegree_le hd ⟨0, by rw [eval_zero, h0]⟩

end ZPowBounds

section SharpnessAndWitnesses

/-- Over a nontrivial commutative semiring `K`, the coordinate linear forms `X 0, ..., X (d - 1)` in
`n` variables (`d ≤ n`) have total degree sum equal to `d`. -/
theorem sum_totalDegree_X_castLE (K : Type*) [CommSemiring K] [Nontrivial K] {d n : ℕ}
    (hd : d ≤ n) :
    (∑ i : Fin d, (X (Fin.castLE hd i) : MvPolynomial (Fin n) K).totalDegree) = d := by
  simp [totalDegree_X]

/-- Sharpness of Warning's second theorem (`Nat.card` formulation): for `d ≤ n`, the common zero
locus of the `d` coordinate hyperplanes `X 0 = 0, ..., X (d - 1) = 0` in `Fin n → K` has cardinality
exactly `Nat.card K ^ (n - d)`. -/
theorem natCard_solutions_X_castLE (K : Type*) [CommSemiring K] {d n : ℕ}
    (hd : d ≤ n) :
    Nat.card {x : Fin n → K // ∀ i : Fin d, eval x (X (Fin.castLE hd i)) = 0} =
      Nat.card K ^ (n - d) := by
  let e : {x : Fin n → K // ∀ i : Fin d, eval x (X (Fin.castLE hd i)) = 0} ≃ (Fin (n - d) → K) :=
    { toFun := fun x j ↦ x.1 ⟨d + j.1, by omega⟩
      invFun := fun y ↦
        ⟨fun k ↦ if hk : k.1 < d then 0 else y ⟨k.1 - d, by omega⟩, fun i ↦ by
          simp [eval_X, Fin.castLE, i.isLt]⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        funext k
        dsimp only
        split_ifs with hk
        · have hx := x.2 ⟨k.1, hk⟩
          simpa [eval_X, Fin.castLE] using hx.symm
        · exact congr_arg x.1 (Fin.ext (by dsimp; omega))
      right_inv := fun y ↦ by
        funext j
        have hnot : ¬ d + j.1 < d := by omega
        dsimp only
        split_ifs
        exact congr_arg y (Fin.ext (by dsimp; omega)) }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

/-- Sharpness of Warning's second theorem (`Fintype.card` formulation): for `d ≤ n`, the common
zero locus of `X 0 = 0, ..., X (d - 1) = 0` in `Fin n → K` has cardinality
`Fintype.card K ^ (n - d)`. -/
theorem card_solutions_X_castLE (K : Type*) [CommSemiring K] [Fintype K] [DecidableEq K] {d n : ℕ}
    (hd : d ≤ n) :
    Fintype.card {x : Fin n → K // ∀ i : Fin d, eval x (X (Fin.castLE hd i)) = 0} =
      Fintype.card K ^ (n - d) := by
  rw [← Nat.card_eq_fintype_card
      (α := {x : Fin n → K // ∀ i : Fin d, eval x (X (Fin.castLE hd i)) = 0}),
    ← Nat.card_eq_fintype_card (α := K)]
  exact natCard_solutions_X_castLE K hd

/-- Single-polynomial sharpness over `ZMod 3`: the quadratic form `X 0 ^ 2 + X 1 ^ 2` in `3`
variables has total degree `2 < 3` and exactly `3 = 3 ^ (3 - 2)` zeros in `Fin 3 → ZMod 3`. -/
theorem card_solutions_sum_sq_fin_three_zmod_three :
    Fintype.card {x : Fin 3 → ZMod 3 //
      eval x ((X 0 : MvPolynomial (Fin 3) (ZMod 3)) ^ 2 + X 1 ^ 2) = 0} = 3 := by
  have heq : ∀ x : Fin 3 → ZMod 3,
      eval x ((X 0 : MvPolynomial (Fin 3) (ZMod 3)) ^ 2 + X 1 ^ 2) = x 0 ^ 2 + x 1 ^ 2 := by
    intro x
    simp
  simp_rw [heq]
  decide

/-- Concrete ternary quadratic cone witness over `ZMod 3`: the non-degenerate form
`X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2` in `3` variables has `9 ≥ 3 ^ (3 - 2)` zeros in `Fin 3 → ZMod 3`. -/
theorem card_solutions_indef_quad_fin_three_zmod_three :
    Fintype.card {x : Fin 3 → ZMod 3 //
      eval x ((X 0 : MvPolynomial (Fin 3) (ZMod 3)) ^ 2 + X 1 ^ 2 - X 2 ^ 2) = 0} = 9 := by
  have heq : ∀ x : Fin 3 → ZMod 3,
      eval x ((X 0 : MvPolynomial (Fin 3) (ZMod 3)) ^ 2 + X 1 ^ 2 - X 2 ^ 2) =
        x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 := by
    intro x
    simp
  simp_rw [heq]
  decide

/-- Boundary witness at `d = n = 2` over `ZMod 3`: the anisotropic form
`X 0 ^ 2 + X 1 ^ 2` in `2` variables has only `1` zero `(0, 0)` in `Fin 2 → ZMod 3`, showing that
the strict inequality `d < n` cannot be weakened to `d ≤ n` in a `q ^ 1` lower bound while
attaining equality in `zpow_sub_le_card_solutions_of_totalDegree_le` (`3 ^ (2 - 2) = 1`). -/
theorem card_solutions_sum_sq_fin_two_zmod_three :
    Fintype.card {x : Fin 2 → ZMod 3 //
      eval x ((X 0 : MvPolynomial (Fin 2) (ZMod 3)) ^ 2 + X 1 ^ 2) = 0} = 1 := by
  have heq : ∀ x : Fin 2 → ZMod 3,
      eval x ((X 0 : MvPolynomial (Fin 2) (ZMod 3)) ^ 2 + X 1 ^ 2) = x 0 ^ 2 + x 1 ^ 2 := by
    intro x
    simp
  simp_rw [heq]
  decide

end SharpnessAndWitnesses

end MvPolynomial
