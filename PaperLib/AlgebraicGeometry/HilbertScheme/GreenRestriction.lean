/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.HilbertScheme.GenericInitial
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Green's Hyperplane Restriction Theorem and Dual-Lower Bounds

This module proves Green's hyperplane restriction theorem (1989) under standard Lean axioms and
derives its
dual-lower and topological density consequences:

1. **Hyperplane restriction of homogeneous subspaces (`MvPolynomial`)**:
   the quotient ring $K[X_0, \dots, X_n] / (\sum_i a_i X_i)$
   (`MvPolynomial.hyperplaneRestrictQuot`), ambient degree-$d$ homogeneous space
   (`MvPolynomial.hyperplaneAmbientHomogeneous`), subspace restriction image
   (`MvPolynomial.hyperplaneRestrictImage`), hyperplane codimension
   (`MvPolynomial.hyperplaneRestrictCodim`), and explicit coordinate-elimination isomorphism
   `MvPolynomial.hyperplaneSubst` identifying `hyperplaneAmbientHomogeneous K a d` with
   `homogeneousSubmodule (Fin n) K d` whenever $a_j \neq 0$.
2. **Green's Hyperplane Restriction Theorem and corollaries**:
   the theorem under standard Lean axioms `MvPolynomial.green_hyperplane_restriction` (Green 1989)
   in
   characteristic zero—proved via
   `MonomialOrder.exists_poly_adjugate_initialIdeal_eq_genericInitialIdeal`,
   `MonomialOrder.finrank_homogeneousPiece_quot_span_X_zero_eq`,
   `MvPolynomial.isStronglyStableExpFinset_rev_leadingExponentsOfDeg`, and
   `MvPolynomial.card_sdiff_last_zero_le_macaulayLowerGreen`—together with its dual-lower Zariski
   open bound (`MvPolynomial.exists_eval_ne_zero_hyperplaneRestrict_finrank_ge`) and dense open
   consequences (`MvPolynomial.dense_setOf_hyperplaneRestrict_finrank_ge`,
   `MvPolynomial.exists_dense_hyperplaneRestrict_finrank_ge`) over perfect $T_1$ topological fields.
3. **Base cases and sharpness counterexamples**:
   unconditional proofs for `W = ⊤` and $\mathbb{P}^1$ (`n = 1`, arbitrary fields), and sharpness
   counterexamples showing failure when the genericity condition `eval a P ≠ 0` or the
   positive-degree hypothesis `1 ≤ d` is dropped.

## Main declarations

* `MvPolynomial.hyperplaneRestrictQuot`, `MvPolynomial.hyperplaneAmbientHomogeneous`,
  `MvPolynomial.hyperplaneRestrictImage`, `MvPolynomial.hyperplaneRestrictCodim`,
  `MvPolynomial.hyperplaneSubst`, `MvPolynomial.hyperplaneAmbientHomogeneousEquiv`,
  `MvPolynomial.finrank_hyperplaneAmbientHomogeneous`
* `MvPolynomial.green_hyperplane_restriction`,
  `MvPolynomial.exists_eval_ne_zero_hyperplaneRestrict_finrank_ge`,
  `MvPolynomial.dense_setOf_hyperplaneRestrict_finrank_ge`,
  `MvPolynomial.exists_dense_hyperplaneRestrict_finrank_ge`
* `MvPolynomial.hyperplaneRestrictCodim_top_le_macaulayLowerGreen`,
  `MvPolynomial.green_hyperplane_restriction_fin_two`,
  `MvPolynomial.exists_hyperplaneRestrictCodim_gt_macaulayLowerGreen_of_eval_eq_zero`,
  `MvPolynomial.exists_hyperplaneRestrictCodim_gt_macaulayLowerGreen_degree_zero`
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Hyperplane restriction of homogeneous polynomial subspaces -/

section HyperplaneQuotient

variable {σ K : Type*} [CommRing K] [Fintype σ]

/-- The quotient `K`-algebra map
`MvPolynomial σ K →ₐ[K] MvPolynomial σ K ⧸ Ideal.span {linearForm a}` representing restriction to
the hyperplane `∑ i, a i * X i = 0`. -/
noncomputable def hyperplaneRestrictQuot (a : σ → K) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K ⧸ Ideal.span {linearForm a} :=
  Ideal.Quotient.mkₐ K (Ideal.span {linearForm a})

/-- Definitional expansion of `MvPolynomial.hyperplaneRestrictQuot`. -/
theorem hyperplaneRestrictQuot_def (a : σ → K) :
    hyperplaneRestrictQuot a = Ideal.Quotient.mkₐ K (Ideal.span {linearForm a}) := rfl

/-- Evaluation of `hyperplaneRestrictQuot a` on a polynomial `p`. -/
@[grind =]
theorem hyperplaneRestrictQuot_apply (a : σ → K) (p : MvPolynomial σ K) :
    hyperplaneRestrictQuot a p = Ideal.Quotient.mk (Ideal.span {linearForm a}) p := rfl

/-- The defining linear form `linearForm a` vanishes under `hyperplaneRestrictQuot a`. -/
@[simp, grind =]
theorem hyperplaneRestrictQuot_linearForm (a : σ → K) :
    hyperplaneRestrictQuot a (linearForm a) = 0 := by
  rw [hyperplaneRestrictQuot_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- `hyperplaneRestrictQuot a` is surjective. -/
theorem hyperplaneRestrictQuot_surjective (a : σ → K) :
    Function.Surjective (hyperplaneRestrictQuot a) :=
  Ideal.Quotient.mkₐ_surjective K _

/-- The kernel of `hyperplaneRestrictQuot a` is `Ideal.span {linearForm a}`. -/
theorem ker_hyperplaneRestrictQuot (a : σ → K) :
    RingHom.ker (hyperplaneRestrictQuot a) = Ideal.span {linearForm a} :=
  Ideal.mk_ker

end HyperplaneQuotient

section HyperplaneAmbient

variable {σ : Type*} [Fintype σ]

/-- The ambient degree-`d` homogeneous piece restricted to the hyperplane `linearForm a = 0`,
as a `K`-submodule of `MvPolynomial σ K ⧸ Ideal.span {linearForm a}`. -/
noncomputable def hyperplaneAmbientHomogeneous (K : Type*) [CommRing K]
    (a : σ → K) (d : ℕ) :
    Submodule K (MvPolynomial σ K ⧸ Ideal.span {linearForm a}) :=
  (homogeneousSubmodule σ K d).map (hyperplaneRestrictQuot a).toLinearMap

/-- Definitional expansion of `MvPolynomial.hyperplaneAmbientHomogeneous`. -/
theorem hyperplaneAmbientHomogeneous_def (K : Type*) [CommRing K] (a : σ → K) (d : ℕ) :
    hyperplaneAmbientHomogeneous K a d =
      (homogeneousSubmodule σ K d).map (hyperplaneRestrictQuot a).toLinearMap := rfl

end HyperplaneAmbient

section HyperplaneQuotient

variable {σ K : Type*} [CommRing K] [Fintype σ]

/-- Membership characterization for `hyperplaneAmbientHomogeneous K a d`. -/
@[simp, grind =]
theorem mem_hyperplaneAmbientHomogeneous_iff (a : σ → K) (d : ℕ)
    (q : MvPolynomial σ K ⧸ Ideal.span {linearForm a}) :
    q ∈ hyperplaneAmbientHomogeneous K a d ↔
      ∃ p : MvPolynomial σ K, p.IsHomogeneous d ∧ hyperplaneRestrictQuot a p = q := by
  simp [hyperplaneAmbientHomogeneous]

/-- The image of a homogeneous degree-`d` subspace `W ⊆ K[X]_d` under restriction to the
hyperplane `linearForm a = 0`. -/
noncomputable def hyperplaneRestrictImage (a : σ → K) {d : ℕ}
    (W : Submodule K (homogeneousSubmodule σ K d)) :
    Submodule K (MvPolynomial σ K ⧸ Ideal.span {linearForm a}) :=
  W.map ((hyperplaneRestrictQuot a).toLinearMap.comp (homogeneousSubmodule σ K d).subtype)

/-- Definitional expansion of `MvPolynomial.hyperplaneRestrictImage`. -/
theorem hyperplaneRestrictImage_def (a : σ → K) {d : ℕ}
    (W : Submodule K (homogeneousSubmodule σ K d)) :
    hyperplaneRestrictImage a W =
      W.map ((hyperplaneRestrictQuot a).toLinearMap.comp (homogeneousSubmodule σ K d).subtype) :=
  rfl

/-- Membership characterization for `hyperplaneRestrictImage a W`. -/
@[simp, grind =]
theorem mem_hyperplaneRestrictImage_iff (a : σ → K) {d : ℕ}
    (W : Submodule K (homogeneousSubmodule σ K d))
    (q : MvPolynomial σ K ⧸ Ideal.span {linearForm a}) :
    q ∈ hyperplaneRestrictImage a W ↔
      ∃ p ∈ W, hyperplaneRestrictQuot a p.1 = q := by
  simp [hyperplaneRestrictImage]

/-- Every restricted subspace `hyperplaneRestrictImage a W` is contained in
`hyperplaneAmbientHomogeneous K a d`. -/
theorem hyperplaneRestrictImage_le_ambient (a : σ → K) {d : ℕ}
    (W : Submodule K (homogeneousSubmodule σ K d)) :
    hyperplaneRestrictImage a W ≤ hyperplaneAmbientHomogeneous K a d := by
  intro q hq
  obtain ⟨p, _, rfl⟩ := (mem_hyperplaneRestrictImage_iff a W q).mp hq
  exact (mem_hyperplaneAmbientHomogeneous_iff a d _).mpr
    ⟨p.1, (mem_homogeneousSubmodule d p.1).mp p.2, rfl⟩

/-- Restricting the full degree-`d` homogeneous space `⊤` yields
`hyperplaneAmbientHomogeneous K a d`. -/
@[simp, grind =]
theorem hyperplaneRestrictImage_top (a : σ → K) (d : ℕ) :
    hyperplaneRestrictImage a (⊤ : Submodule K (homogeneousSubmodule σ K d)) =
      hyperplaneAmbientHomogeneous K a d := by
  ext q
  simp only [mem_hyperplaneRestrictImage_iff, Submodule.mem_top, true_and,
    mem_hyperplaneAmbientHomogeneous_iff]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, (mem_homogeneousSubmodule d p.1).mp p.2, hp⟩,
    fun ⟨p, hp, hq⟩ ↦ ⟨⟨p, (mem_homogeneousSubmodule d p).mpr hp⟩, hq⟩⟩

/-- Restricting the zero subspace `⊥` yields `⊥`. -/
@[simp, grind =]
theorem hyperplaneRestrictImage_bot (a : σ → K) (d : ℕ) :
    hyperplaneRestrictImage a (⊥ : Submodule K (homogeneousSubmodule σ K d)) = ⊥ := by
  simp [hyperplaneRestrictImage]

/-- `hyperplaneRestrictImage a` is monotone in `W`. -/
theorem hyperplaneRestrictImage_mono (a : σ → K) (d : ℕ) :
    Monotone (hyperplaneRestrictImage a (d := d)) := fun _ _ h ↦ Submodule.map_mono h

/-- The codimension of the hyperplane restriction `hyperplaneRestrictImage a W` inside
`hyperplaneAmbientHomogeneous K a d`. -/
noncomputable def hyperplaneRestrictCodim (a : σ → K) {d : ℕ}
    (W : Submodule K (homogeneousSubmodule σ K d)) : ℕ :=
  Module.finrank K (hyperplaneAmbientHomogeneous K a d) -
    Module.finrank K (hyperplaneRestrictImage a W)

/-- Definitional expansion of `MvPolynomial.hyperplaneRestrictCodim`. -/
theorem hyperplaneRestrictCodim_def (a : σ → K) {d : ℕ}
    (W : Submodule K (homogeneousSubmodule σ K d)) :
    hyperplaneRestrictCodim a W =
      Module.finrank K (hyperplaneAmbientHomogeneous K a d) -
        Module.finrank K (hyperplaneRestrictImage a W) := rfl

/-- The hyperplane restriction codimension of the full subspace `⊤` is `0`. -/
@[simp, grind =]
theorem hyperplaneRestrictCodim_top (a : σ → K) (d : ℕ) :
    hyperplaneRestrictCodim a (⊤ : Submodule K (homogeneousSubmodule σ K d)) = 0 := by
  rw [hyperplaneRestrictCodim_def, hyperplaneRestrictImage_top, Nat.sub_self]

/-- `hyperplaneAmbientHomogeneous K a d` is finite over `K`. -/
instance hyperplaneAmbientHomogeneous_moduleFinite (a : σ → K) (d : ℕ) :
    Module.Finite K (hyperplaneAmbientHomogeneous K a d) :=
  Module.Finite.map _ _

/-- `hyperplaneRestrictImage a W` is finite over `K`. -/
instance hyperplaneRestrictImage_moduleFinite {F : Type*} [Field F] (a : σ → F) {d : ℕ}
    (W : Submodule F (homogeneousSubmodule σ F d)) :
    Module.Finite F (hyperplaneRestrictImage a W) :=
  Module.Finite.of_injective (Submodule.inclusion (hyperplaneRestrictImage_le_ambient a W))
    (Submodule.inclusion_injective _)

end HyperplaneQuotient

section HyperplaneSubst

variable {n : ℕ} {K : Type*} [Field K]

/-- Coordinate-elimination `K`-algebra homomorphism `K[X_0, ..., X_n] →ₐ[K] K[X_0, ..., X_{n-1}]`
substituting `X j ↦ -(a j)⁻¹ * ∑ k, a (j.succAbove k) * X k` and `X (j.succAbove k) ↦ X k`. -/
noncomputable def hyperplaneSubst (a : Fin (n + 1) → K) (j : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (Fin.succAboveCases j (- C (a j)⁻¹ * ∑ k : Fin n, C (a (j.succAbove k)) * X k) X)

/-- Definitional expansion of `MvPolynomial.hyperplaneSubst`. -/
theorem hyperplaneSubst_def (a : Fin (n + 1) → K) (j : Fin (n + 1)) :
    hyperplaneSubst a j =
      aeval (Fin.succAboveCases j (- C (a j)⁻¹ * ∑ k : Fin n, C (a (j.succAbove k)) * X k) X) :=
  rfl

/-- `hyperplaneSubst a j` sends `X j` to `-C (a j)⁻¹ * ∑ k, C (a (j.succAbove k)) * X k`. -/
@[simp, grind =]
theorem hyperplaneSubst_X_self (a : Fin (n + 1) → K) (j : Fin (n + 1)) :
    hyperplaneSubst a j (X j) = - C (a j)⁻¹ * ∑ k : Fin n, C (a (j.succAbove k)) * X k := by
  simp [hyperplaneSubst]

/-- `hyperplaneSubst a j` sends `X (j.succAbove k)` to `X k`. -/
@[simp, grind =]
theorem hyperplaneSubst_X_succAbove (a : Fin (n + 1) → K) (j : Fin (n + 1)) (k : Fin n) :
    hyperplaneSubst a j (X (j.succAbove k)) = X k := by
  simp [hyperplaneSubst]

/-- When `a j ≠ 0`, `hyperplaneSubst a j` annihilates `linearForm a`. -/
@[simp, grind =]
theorem hyperplaneSubst_linearForm {a : Fin (n + 1) → K} {j : Fin (n + 1)} (haj : a j ≠ 0) :
    hyperplaneSubst a j (linearForm a) = 0 := by
  rw [linearForm_def, Fin.sum_univ_succAbove _ j, map_add, map_mul, hyperplaneSubst_X_self,
    map_sum]
  have hC : hyperplaneSubst a j (C (a j)) = C (a j) := by simp [hyperplaneSubst]
  have hsum : ∑ x : Fin n, hyperplaneSubst a j (C (a (j.succAbove x)) * X (j.succAbove x)) =
      ∑ x : Fin n, C (a (j.succAbove x)) * X x :=
    Finset.sum_congr rfl fun k _ ↦ by simp [hyperplaneSubst]
  rw [hC, hsum]
  calc
    C (a j) * (-C (a j)⁻¹ * ∑ x : Fin n, C (a (j.succAbove x)) * X x) +
        ∑ x : Fin n, C (a (j.succAbove x)) * X x
      = (-(C (a j) * C (a j)⁻¹) + 1) * ∑ x : Fin n, C (a (j.succAbove x)) * X x := by ring
    _ = 0 := by rw [← map_mul, mul_inv_cancel₀ haj, map_one, neg_add_cancel, zero_mul]

/-- `hyperplaneSubst a j` preserves homogeneity of degree `d`. -/
theorem isHomogeneous_hyperplaneSubst (a : Fin (n + 1) → K) (j : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (hyperplaneSubst a j p).IsHomogeneous d := by
  have hgen : ∀ i : Fin (n + 1),
      (Fin.succAboveCases j (-C (a j)⁻¹ * ∑ k : Fin n, C (a (j.succAbove k)) * X k) X i :
        MvPolynomial (Fin n) K).IsHomogeneous 1 := fun i ↦ by
    by_cases hij : i = j
    · subst hij
      have h1 : (C (-(a i)⁻¹) * ∑ k : Fin n, C (a (i.succAbove k)) * X k).IsHomogeneous 1 :=
        (IsHomogeneous.sum _ _ _ fun k _ ↦
          isHomogeneous_C_mul_X (a (i.succAbove k)) k).C_mul (-(a i)⁻¹)
      simpa [Fin.succAboveCases, map_neg, neg_mul] using h1
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      simpa using isHomogeneous_X K k
  simpa [hyperplaneSubst] using hp.aeval _ hgen

/-- `hyperplaneSubst a j` restricted as a `K`-linear map between degree-`d` homogeneous
components. -/
noncomputable def hyperplaneSubstHomogeneous (a : Fin (n + 1) → K) (j : Fin (n + 1)) (d : ℕ) :
    homogeneousSubmodule (Fin (n + 1)) K d →ₗ[K] homogeneousSubmodule (Fin n) K d where
  toFun p := ⟨hyperplaneSubst a j p.1,
    (mem_homogeneousSubmodule d _).mpr
      (isHomogeneous_hyperplaneSubst a j ((mem_homogeneousSubmodule d p.1).mp p.2))⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Definitional expansion of `MvPolynomial.hyperplaneSubstHomogeneous`. -/
theorem hyperplaneSubstHomogeneous_def (a : Fin (n + 1) → K) (j : Fin (n + 1)) (d : ℕ) :
    hyperplaneSubstHomogeneous a j d =
      { toFun := fun p ↦ ⟨hyperplaneSubst a j p.1,
          (mem_homogeneousSubmodule d _).mpr
            (isHomogeneous_hyperplaneSubst a j ((mem_homogeneousSubmodule d p.1).mp p.2))⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) } := rfl

/-- Evaluation of `hyperplaneSubstHomogeneous` on underlying polynomials. -/
@[simp, grind =]
theorem coe_hyperplaneSubstHomogeneous (a : Fin (n + 1) → K) (j : Fin (n + 1)) (d : ℕ)
    (p : homogeneousSubmodule (Fin (n + 1)) K d) :
    (hyperplaneSubstHomogeneous a j d p : MvPolynomial (Fin n) K) = hyperplaneSubst a j p.1 := rfl

private lemma hyperplaneSubst_comp_rename (a : Fin (n + 1) → K) (j : Fin (n + 1)) :
    (hyperplaneSubst a j).comp (rename j.succAbove) = AlgHom.id K (MvPolynomial (Fin n) K) := by
  ext k; simp

private lemma hyperplaneRestrictQuot_comp_rename_subst {a : Fin (n + 1) → K} {j : Fin (n + 1)}
    (haj : a j ≠ 0) (p : MvPolynomial (Fin (n + 1)) K) :
    hyperplaneRestrictQuot a (rename j.succAbove (hyperplaneSubst a j p)) =
      hyperplaneRestrictQuot a p := by
  have hcomp : ((hyperplaneRestrictQuot a).comp (rename j.succAbove)).comp (hyperplaneSubst a j) =
      hyperplaneRestrictQuot a := by
    ext i
    refine Fin.succAboveCases j ?_ (fun k ↦ ?_) i
    · dsimp only [AlgHom.coe_comp, Function.comp_apply]
      rw [hyperplaneSubst_X_self]
      have hren : rename j.succAbove (-C (a j)⁻¹ * ∑ k : Fin n, C (a (j.succAbove k)) * X k) =
          -C (a j)⁻¹ * ∑ k : Fin n, C (a (j.succAbove k)) * X (j.succAbove k) := by
        simp
      rw [hren, eq_comm, ← sub_eq_zero, ← map_sub, hyperplaneRestrictQuot_apply,
        Ideal.Quotient.eq_zero_iff_mem]
      have hdiff : X j - -C (a j)⁻¹ * ∑ k : Fin n, C (a (j.succAbove k)) * X (j.succAbove k) =
          C (a j)⁻¹ * linearForm a := by
        rw [linearForm_def, Fin.sum_univ_succAbove _ j, mul_add, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ haj, map_one, one_mul]
        simp only [Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
      rw [hdiff]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · simp
  exact AlgHom.congr_fun hcomp p

/-- When `a j ≠ 0`, `hyperplaneSubst a j` descends to a `K`-algebra isomorphism
`(MvPolynomial (Fin (n + 1)) K ⧸ Ideal.span {linearForm a}) ≃ₐ[K] MvPolynomial (Fin n) K`. -/
noncomputable def hyperplaneSubstQuotEquiv (a : Fin (n + 1) → K) {j : Fin (n + 1)}
    (haj : a j ≠ 0) :
    (MvPolynomial (Fin (n + 1)) K ⧸ Ideal.span {linearForm a}) ≃ₐ[K] MvPolynomial (Fin n) K :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (Ideal.span {linearForm a}) (hyperplaneSubst a j)
      (fun _ hp ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
        simp [hyperplaneSubst_linearForm haj]))
    ((hyperplaneRestrictQuot a).comp (rename j.succAbove))
    (by
      refine algHom_ext fun k ↦ ?_
      change hyperplaneSubst a j (rename j.succAbove (X k)) = X k
      simp)
    (by
      refine Ideal.Quotient.algHom_ext K (algHom_ext fun i ↦ ?_)
      exact hyperplaneRestrictQuot_comp_rename_subst haj (X i))

/-- Definitional expansion of `MvPolynomial.hyperplaneSubstQuotEquiv`. -/
theorem hyperplaneSubstQuotEquiv_def (a : Fin (n + 1) → K) {j : Fin (n + 1)} (haj : a j ≠ 0) :
    hyperplaneSubstQuotEquiv a haj =
      AlgEquiv.ofAlgHom
        (Ideal.Quotient.liftₐ (Ideal.span {linearForm a}) (hyperplaneSubst a j)
          (fun _ hp ↦ by
            obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
            simp [hyperplaneSubst_linearForm haj]))
        ((hyperplaneRestrictQuot a).comp (rename j.succAbove))
        (by
          refine algHom_ext fun k ↦ ?_
          change hyperplaneSubst a j (rename j.succAbove (X k)) = X k
          simp)
        (by
          refine Ideal.Quotient.algHom_ext K (algHom_ext fun i ↦ ?_)
          exact hyperplaneRestrictQuot_comp_rename_subst haj (X i)) := rfl

/-- Forward application of `hyperplaneSubstQuotEquiv` on a quotient class. -/
@[simp, grind =]
theorem hyperplaneSubstQuotEquiv_apply (a : Fin (n + 1) → K) {j : Fin (n + 1)} (haj : a j ≠ 0)
    (p : MvPolynomial (Fin (n + 1)) K) :
    hyperplaneSubstQuotEquiv a haj (hyperplaneRestrictQuot a p) = hyperplaneSubst a j p := by
  change (hyperplaneSubstQuotEquiv a haj).toAlgHom (hyperplaneRestrictQuot a p) =
    hyperplaneSubst a j p
  rw [hyperplaneSubstQuotEquiv, AlgEquiv.toAlgHom_ofAlgHom]
  unfold hyperplaneRestrictQuot
  rw [← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

/-- Inverse application of `hyperplaneSubstQuotEquiv`. -/
@[simp, grind =]
theorem hyperplaneSubstQuotEquiv_symm_apply (a : Fin (n + 1) → K) {j : Fin (n + 1)}
    (haj : a j ≠ 0) (r : MvPolynomial (Fin n) K) :
    (hyperplaneSubstQuotEquiv a haj).symm r = hyperplaneRestrictQuot a (rename j.succAbove r) :=
  rfl

/-- Under `hyperplaneSubstQuotEquiv a haj`, `hyperplaneAmbientHomogeneous K a d` maps onto
`homogeneousSubmodule (Fin n) K d`. -/
theorem map_hyperplaneAmbientHomogeneous_hyperplaneSubstQuotEquiv (a : Fin (n + 1) → K)
    {j : Fin (n + 1)} (haj : a j ≠ 0) (d : ℕ) :
    (hyperplaneAmbientHomogeneous K a d).map (hyperplaneSubstQuotEquiv a haj).toLinearMap =
      homogeneousSubmodule (Fin n) K d := by
  ext r
  simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply,
    mem_hyperplaneAmbientHomogeneous_iff, mem_homogeneousSubmodule]
  refine ⟨?_, fun hr ↦ ?_⟩
  · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
    rw [hyperplaneSubstQuotEquiv_apply]
    exact isHomogeneous_hyperplaneSubst a j hp
  · refine ⟨hyperplaneRestrictQuot a (rename j.succAbove r),
      ⟨rename j.succAbove r, hr.rename_isHomogeneous, rfl⟩, ?_⟩
    rw [hyperplaneSubstQuotEquiv_apply]
    exact AlgHom.congr_fun (hyperplaneSubst_comp_rename a j) r

/-- Under `hyperplaneSubstQuotEquiv a haj`, `hyperplaneRestrictImage a W` maps onto
`(W.map (hyperplaneSubstHomogeneous a j d)).map (homogeneousSubmodule (Fin n) K d).subtype`. -/
theorem map_hyperplaneRestrictImage_hyperplaneSubstQuotEquiv (a : Fin (n + 1) → K)
    {j : Fin (n + 1)} (haj : a j ≠ 0) {d : ℕ}
    (W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)) :
    (hyperplaneRestrictImage a W).map (hyperplaneSubstQuotEquiv a haj).toLinearMap =
      (W.map (hyperplaneSubstHomogeneous a j d)).map
        (homogeneousSubmodule (Fin n) K d).subtype := by
  ext r
  simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply, mem_hyperplaneRestrictImage_iff,
    Submodule.coe_subtype]
  constructor
  · rintro ⟨q, ⟨p, hpW, rfl⟩, rfl⟩
    exact ⟨hyperplaneSubstHomogeneous a j d p, ⟨p, hpW, rfl⟩,
      (hyperplaneSubstQuotEquiv_apply a haj p.1).symm⟩
  · rintro ⟨s, ⟨p, hpW, rfl⟩, rfl⟩
    exact ⟨hyperplaneRestrictQuot a p.1, ⟨p, hpW, rfl⟩,
      hyperplaneSubstQuotEquiv_apply a haj p.1⟩

/-- When `a j ≠ 0`, `hyperplaneSubstQuotEquiv` restricts to a `K`-linear equivalence between
`hyperplaneAmbientHomogeneous K a d` and `homogeneousSubmodule (Fin n) K d`. -/
noncomputable def hyperplaneAmbientHomogeneousEquiv (a : Fin (n + 1) → K) {j : Fin (n + 1)}
    (haj : a j ≠ 0) (d : ℕ) :
    hyperplaneAmbientHomogeneous K a d ≃ₗ[K] homogeneousSubmodule (Fin n) K d :=
  ((hyperplaneSubstQuotEquiv a haj).toLinearEquiv.submoduleMap
    (hyperplaneAmbientHomogeneous K a d)).trans
    (LinearEquiv.ofEq _ _ (map_hyperplaneAmbientHomogeneous_hyperplaneSubstQuotEquiv a haj d))

/-- Definitional expansion of `MvPolynomial.hyperplaneAmbientHomogeneousEquiv`. -/
theorem hyperplaneAmbientHomogeneousEquiv_def (a : Fin (n + 1) → K) {j : Fin (n + 1)}
    (haj : a j ≠ 0) (d : ℕ) :
    hyperplaneAmbientHomogeneousEquiv a haj d =
      ((hyperplaneSubstQuotEquiv a haj).toLinearEquiv.submoduleMap
        (hyperplaneAmbientHomogeneous K a d)).trans
        (LinearEquiv.ofEq _ _
          (map_hyperplaneAmbientHomogeneous_hyperplaneSubstQuotEquiv a haj d)) := rfl

/-- Forward application of `hyperplaneAmbientHomogeneousEquiv`. -/
@[simp, grind =]
theorem coe_hyperplaneAmbientHomogeneousEquiv_apply (a : Fin (n + 1) → K) {j : Fin (n + 1)}
    (haj : a j ≠ 0) (d : ℕ) (q : hyperplaneAmbientHomogeneous K a d) :
    (hyperplaneAmbientHomogeneousEquiv a haj d q : MvPolynomial (Fin n) K) =
      hyperplaneSubstQuotEquiv a haj q.1 := rfl

/-- When `a j ≠ 0`, the dimension of `hyperplaneRestrictImage a W` equals the dimension of
`W.map (hyperplaneSubstHomogeneous a j d)`. -/
theorem finrank_hyperplaneRestrictImage_eq_finrank_map (a : Fin (n + 1) → K) {j : Fin (n + 1)}
    (haj : a j ≠ 0) {d : ℕ} (W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)) :
    Module.finrank K (hyperplaneRestrictImage a W) =
      Module.finrank K (W.map (hyperplaneSubstHomogeneous a j d)) := by
  have h1 : Module.finrank K (hyperplaneRestrictImage a W) =
      Module.finrank K ((hyperplaneRestrictImage a W).map
        (hyperplaneSubstQuotEquiv a haj).toLinearMap) :=
    (Submodule.equivMapOfInjective (hyperplaneSubstQuotEquiv a haj).toLinearMap
      (hyperplaneSubstQuotEquiv a haj).injective (hyperplaneRestrictImage a W)).finrank_eq
  have h2 : Module.finrank K (W.map (hyperplaneSubstHomogeneous a j d)) =
      Module.finrank K ((W.map (hyperplaneSubstHomogeneous a j d)).map
        (homogeneousSubmodule (Fin n) K d).subtype) :=
    (Submodule.equivMapOfInjective (homogeneousSubmodule (Fin n) K d).subtype
      Subtype.coe_injective (W.map (hyperplaneSubstHomogeneous a j d))).finrank_eq
  rw [h1, map_hyperplaneRestrictImage_hyperplaneSubstQuotEquiv a haj W, h2]

/-- For any nonzero `a : Fin (n + 1) → K`, `Module.finrank K (hyperplaneAmbientHomogeneous K a d) =
n.multichoose d`. -/
theorem finrank_hyperplaneAmbientHomogeneous_of_ne_zero {a : Fin (n + 1) → K} (ha : a ≠ 0)
    (d : ℕ) :
    Module.finrank K (hyperplaneAmbientHomogeneous K a d) = n.multichoose d := by
  obtain ⟨j, haj⟩ := Function.ne_iff.mp ha
  rw [(hyperplaneAmbientHomogeneousEquiv a haj d).finrank_eq,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]

/-- For `1 ≤ n` and nonzero `a : Fin (n + 1) → K`,
`Module.finrank K (hyperplaneAmbientHomogeneous K a d) = (n - 1 + d).choose d`. -/
theorem finrank_hyperplaneAmbientHomogeneous (hn : 1 ≤ n) {a : Fin (n + 1) → K} (ha : a ≠ 0)
    (d : ℕ) :
    Module.finrank K (hyperplaneAmbientHomogeneous K a d) = (n - 1 + d).choose d := by
  rw [finrank_hyperplaneAmbientHomogeneous_of_ne_zero ha d, Nat.multichoose_eq]
  congr 1; omega

end HyperplaneSubst

/-! ### 2. Green's Hyperplane Restriction Theorem and Corollaries -/

private lemma finrank_hyperplaneRestrictImage_eq_quot_X_zero {K : Type*} [Field K] {n d : ℕ}
    {a : Fin (n + 1) → K} {G : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hGdet : G.det ≠ 0) (hGrow : ∀ j, G 0 j = a j)
    (W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)) :
    Module.finrank K (hyperplaneRestrictImage a W) =
      Module.finrank K ((W.map (linearSubstRep (Fin (n + 1)) K d (MulOpposite.op G.adjugate))).map
        ((Ideal.Quotient.mkₐ K
          (Ideal.span
            ({X (0 : Fin (n + 1))} : Set (MvPolynomial (Fin (n + 1)) K)))).toLinearMap.comp
          (homogeneousSubmodule (Fin (n + 1)) K d).subtype)) := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) K := G.adjugate
  have hBdet : B.det ≠ 0 := by
    rw [Matrix.det_adjugate, Fintype.card_fin, Nat.add_sub_cancel]
    exact pow_ne_zero _ hGdet
  have hGB : G * B = G.det • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
    Matrix.mul_adjugate G
  have haB : Matrix.vecMul a B = G.det • Pi.single (0 : Fin (n + 1)) (1 : K) := by
    ext j
    have hmul := congrFun (congrFun hGB 0) j
    simp only [Matrix.mul_apply, hGrow, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hmul
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hj : j = 0
    · subst hj; simpa using hmul
    · simp only [hj, ↓reduceIte, mul_zero, Ne.symm hj] at hmul ⊢
      exact hmul
  have hlinB_form : linearSubst B (linearForm a) = C G.det * X (0 : Fin (n + 1)) := by
    rw [linearSubst_linearForm, haB, linearForm_def]
    refine (Finset.sum_eq_single (0 : Fin (n + 1)) (fun j _ hj ↦ by simp [hj])
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
    simp
  have hB_inv_mul : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hBdet)
  have hB_mul_inv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hBdet)
  let I_a : Ideal (MvPolynomial (Fin (n + 1)) K) := Ideal.span {linearForm a}
  let I_zero : Ideal (MvPolynomial (Fin (n + 1)) K) := Ideal.span {X (0 : Fin (n + 1))}
  have hmap_Ia : ∀ p ∈ I_a, ((Ideal.Quotient.mkₐ K I_zero).comp (linearSubst B)) p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [AlgHom.coe_comp, Function.comp_apply, map_mul, hlinB_form]
    change Ideal.Quotient.mk I_zero (C G.det * X 0 * linearSubst B q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mul_assoc, mul_comm (X 0)]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))
  have hlinB_inv_form : linearSubst B⁻¹ (X (0 : Fin (n + 1))) = C (G.det)⁻¹ * linearForm a := by
    have h1 := congrArg (linearSubst B⁻¹) hlinB_form
    rw [← AlgHom.comp_apply, ← linearSubst_mul, hB_mul_inv, linearSubst_one, AlgHom.id_apply,
      map_mul, algHom_C, algebraMap_eq] at h1
    calc
      linearSubst B⁻¹ (X 0) = C (G.det)⁻¹ * (C G.det * linearSubst B⁻¹ (X 0)) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hGdet, map_one, one_mul]
      _ = C (G.det)⁻¹ * linearForm a := by rw [← h1]
  have hmap_Izero : ∀ p ∈ I_zero, ((Ideal.Quotient.mkₐ K I_a).comp (linearSubst B⁻¹)) p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [AlgHom.coe_comp, Function.comp_apply, map_mul, hlinB_inv_form]
    change Ideal.Quotient.mk I_a (C (G.det)⁻¹ * linearForm a * linearSubst B⁻¹ q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mul_assoc, mul_comm (linearForm a)]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))
  let φ_fwd : (MvPolynomial (Fin (n + 1)) K ⧸ I_a) →ₐ[K]
      (MvPolynomial (Fin (n + 1)) K ⧸ I_zero) :=
    Ideal.Quotient.liftₐ I_a ((Ideal.Quotient.mkₐ K I_zero).comp (linearSubst B)) hmap_Ia
  let φ_bwd : (MvPolynomial (Fin (n + 1)) K ⧸ I_zero) →ₐ[K]
      (MvPolynomial (Fin (n + 1)) K ⧸ I_a) :=
    Ideal.Quotient.liftₐ I_zero ((Ideal.Quotient.mkₐ K I_a).comp (linearSubst B⁻¹)) hmap_Izero
  let eQ : (MvPolynomial (Fin (n + 1)) K ⧸ I_a) ≃ₐ[K]
      (MvPolynomial (Fin (n + 1)) K ⧸ I_zero) :=
    AlgEquiv.ofAlgHom φ_fwd φ_bwd
      (Ideal.Quotient.algHom_ext K <| by
        ext i
        have h12 : ((φ_fwd.comp φ_bwd).comp (Ideal.Quotient.mkₐ K I_zero)) (X i) =
            Ideal.Quotient.mkₐ K I_zero (((linearSubst B).comp (linearSubst B⁻¹)) (X i)) := rfl
        rw [h12, ← linearSubst_mul, hB_inv_mul, linearSubst_one]; rfl)
      (Ideal.Quotient.algHom_ext K <| by
        ext i
        have h12 : ((φ_bwd.comp φ_fwd).comp (Ideal.Quotient.mkₐ K I_a)) (X i) =
            Ideal.Quotient.mkₐ K I_a (((linearSubst B⁻¹).comp (linearSubst B)) (X i)) := rfl
        rw [h12, ← linearSubst_mul, hB_mul_inv, linearSubst_one]; rfl)
  have heQ_apply : ∀ p : MvPolynomial (Fin (n + 1)) K,
      eQ (hyperplaneRestrictQuot a p) = Ideal.Quotient.mkₐ K I_zero (linearSubst B p) := fun _ ↦ rfl
  let repB := linearSubstRep (Fin (n + 1)) K d (MulOpposite.op B)
  let V := W.map repB
  let qZero := ((Ideal.Quotient.mkₐ K I_zero).toLinearMap.comp
    (homogeneousSubmodule (Fin (n + 1)) K d).subtype)
  have hqZero : ∀ p : homogeneousSubmodule (Fin (n + 1)) K d,
      qZero (repB p) = Ideal.Quotient.mkₐ K I_zero (linearSubst B p.1) := fun p ↦
    congrArg (Ideal.Quotient.mkₐ K I_zero) (coe_linearSubstRep_apply (MulOpposite.op B) p)
  have himg_eq : (hyperplaneRestrictImage a W).map eQ.toLinearMap = V.map qZero := by
    ext y
    simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hpW, rfl⟩ := (mem_hyperplaneRestrictImage_iff a W q).mp hq
      exact ⟨repB p, ⟨p, hpW, rfl⟩, (hqZero p).trans (heQ_apply p.1).symm⟩
    · rintro ⟨s, ⟨p, hpW, rfl⟩, rfl⟩
      exact ⟨hyperplaneRestrictQuot a p.1,
        (mem_hyperplaneRestrictImage_iff a W _).mpr ⟨p, hpW, rfl⟩,
        (heQ_apply p.1).trans (hqZero p).symm⟩
  rw [(Submodule.equivMapOfInjective eQ.toLinearMap eQ.injective
    (hyperplaneRestrictImage a W)).finrank_eq, himg_eq]

private lemma card_filter_revPerm_last_zero {n : ℕ} (E : Finset (Fin (n + 1) →₀ ℕ)) :
    Finset.card {u ∈ E.image (Finsupp.domCongr Fin.revPerm) | u (Fin.last n) = 0} =
      Finset.card {α ∈ E | α 0 = 0} := by
  classical
  have hrev_last : ∀ α : Fin (n + 1) →₀ ℕ,
      (Finsupp.domCongr Fin.revPerm α) (Fin.last n) = α 0 := fun α ↦ by
    simp [Finsupp.domCongr_apply, Fin.revPerm]
  have hset : {u ∈ E.image (Finsupp.domCongr Fin.revPerm) | u (Fin.last n) = 0} =
      ({α ∈ E | α 0 = 0}).image (Finsupp.domCongr Fin.revPerm) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨α, hα, rfl⟩, hu⟩
      exact ⟨α, ⟨hα, by rwa [← hrev_last α]⟩, rfl⟩
    · rintro ⟨α, ⟨hα, h0⟩, rfl⟩
      exact ⟨⟨α, hα, rfl⟩, by rw [hrev_last α, h0]⟩
  rw [hset, Finset.card_image_of_injective _ (Finsupp.domCongr Fin.revPerm).injective]

private lemma card_filter_sdiff_last_zero {n d : ℕ} {M : Finset (Fin (n + 1) →₀ ℕ)}
    (hsub : M ⊆ monomialExpFinset n d) :
    Finset.card {u ∈ monomialExpFinset n d | u (Fin.last n) = 0} -
        Finset.card {u ∈ M | u (Fin.last n) = 0} =
      Finset.card {u ∈ monomialExpFinset n d \ M | u (Fin.last n) = 0} := by
  classical
  have hsub' : {u ∈ M | u (Fin.last n) = 0} ⊆
      {u ∈ monomialExpFinset n d | u (Fin.last n) = 0} :=
    Finset.filter_subset_filter _ hsub
  rw [← Finset.card_sdiff_of_subset hsub']
  congr 1; ext u; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto

private lemma green_comb_step {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {M : Finset (Fin (n + 1) →₀ ℕ)} (hss : IsStronglyStableExpFinset n d M) :
    Finset.card {u ∈ monomialExpFinset n d | u (Fin.last n) = 0} -
        Finset.card {u ∈ M | u (Fin.last n) = 0} ≤
      Nat.macaulayLowerGreen d ((monomialExpFinset n d).card - M.card) := by
  classical
  have hfilter_sdiff := card_filter_sdiff_last_zero hss.1
  have hsdiff : (monomialExpFinset n d).card - M.card = (monomialExpFinset n d \ M).card :=
    (Finset.card_sdiff_of_subset hss.1).symm
  rw [hfilter_sdiff, hsdiff]
  convert card_sdiff_last_zero_le_macaulayLowerGreen hn hd hss

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Green's Hyperplane Restriction Theorem** (Green 1989): over a field `K` of characteristic
zero, for `1 ≤ n`, `1 ≤ d`, and any subspace `W ⊆ K[X_0, ..., X_n]_d`, there exists a nonzero
polynomial `P ∈ K[X_0, ..., X_n]` such that for every nonzero `a : Fin (n + 1) → K` with
`eval a P ≠ 0`, the codimension of the restriction of `W` to the hyperplane `∑ i, a i * X i = 0`
is bounded above by `Nat.macaulayLowerGreen d (finrank K K[X_0,...,X_n]_d - finrank K W)`. -/
theorem green_hyperplane_restriction {K : Type*} [Field K] [CharZero K]
    (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)) :
    ∃ P : MvPolynomial (Fin (n + 1)) K, P ≠ 0 ∧
      ∀ a : Fin (n + 1) → K, a ≠ 0 → eval a P ≠ 0 →
        hyperplaneRestrictCodim a W ≤
          Nat.macaulayLowerGreen d
            (Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K d) - Module.finrank K W) := by
  classical
  have : Infinite K := CharZero.infinite K
  let m := MonomialOrder.ascDegRevLex (n + 1)
  let I := idealOfHomogeneousSubmodule W
  have hI_hom := isHomogeneous_idealOfHomogeneousSubmodule W
  obtain ⟨P, hP, hgin⟩ :=
    MonomialOrder.exists_poly_adjugate_initialIdeal_eq_genericInitialIdeal hn m hI_hom
  refine ⟨P, hP, fun a ha hPa ↦ ?_⟩
  obtain ⟨G, hGdet, hGrow, hgin_eq⟩ := hgin a hPa
  let B := G.adjugate
  have hBdet : B.det ≠ 0 := by
    rw [Matrix.det_adjugate, Fintype.card_fin, Nat.add_sub_cancel]
    exact pow_ne_zero _ hGdet
  have hBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet
  let J := I.linearSubstMap B
  have hJ_hom := hI_hom.linearSubstMap (A := B)
  let E_gin := m.leadingExponentsOfDeg (m.genericInitialIdeal I) d
  have hlead_J : m.leadingExponentsOfDeg J d = E_gin := by
    dsimp only [E_gin, J, I, B]
    ext α
    simp only [MonomialOrder.mem_leadingExponentsOfDeg]
    rw [hgin_eq, MonomialOrder.initialIdeal_eq_self_of_isMonomialIdeal
      (MonomialOrder.isMonomialIdeal_genericInitialIdeal m (idealOfHomogeneousSubmodule W)) m]
  let M : Finset (Fin (n + 1) →₀ ℕ) := E_gin.image (Finsupp.domCongr Fin.revPerm)
  have hss : IsStronglyStableExpFinset n d M :=
    isStronglyStableExpFinset_rev_leadingExponentsOfDeg m
      (isStronglyStable_genericInitialIdeal_ascDegRevLex hI_hom)
  have hrev_last : ∀ α : Fin (n + 1) →₀ ℕ,
      (Finsupp.domCongr Fin.revPerm α) (Fin.last n) = α 0 := fun α ↦ by
    simp [Finsupp.domCongr_apply, Fin.revPerm]
  have hM_card_eq : M.card = E_gin.card :=
    Finset.card_image_of_injective _ (Finsupp.domCongr Fin.revPerm).injective
  have hM_zero_card_symm :
      Finset.card {α ∈ E_gin | α 0 = 0} = Finset.card {u ∈ M | u (Fin.last n) = 0} :=
    (card_filter_revPerm_last_zero E_gin).symm
  let π := (Ideal.Quotient.mkₐ K
    (Ideal.span ({X (0 : Fin (n + 1))} : Set (MvPolynomial (Fin (n + 1)) K)))).toLinearMap
  have hB_inv_mul : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hBunit
  have himg_card : Module.finrank K (hyperplaneRestrictImage a W) =
      Finset.card {u ∈ M | u (Fin.last n) = 0} := by
    have hsub : Submodule.map (π.comp (homogeneousSubmodule (Fin (n + 1)) K d).subtype)
        (W.map (linearSubstRep (Fin (n + 1)) K d (MulOpposite.op B))) =
        (J.homogeneousPiece d).map π := by
      have hJ_piece : Submodule.map (homogeneousSubmodule (Fin (n + 1)) K d).subtype
          (W.map (linearSubstRep (Fin (n + 1)) K d (MulOpposite.op B))) =
          J.homogeneousPiece d :=
        (homogeneousPiece_linearSubstMap_idealOfHomogeneousSubmodule hBunit W).symm
      rw [← hJ_piece, Submodule.map_comp]
    rw [finrank_hyperplaneRestrictImage_eq_quot_X_zero hGdet hGrow W]
    change Module.finrank K
      (Submodule.map (π.comp (homogeneousSubmodule (Fin (n + 1)) K d).subtype)
        (W.map (linearSubstRep (Fin (n + 1)) K d (MulOpposite.op B)))) = _
    rw [hsub]
    dsimp only [π]
    rw [MonomialOrder.finrank_homogeneousPiece_quot_span_X_zero_eq hJ_hom, hlead_J,
      hM_zero_card_symm]
  let I_top := idealOfHomogeneousSubmodule
    (⊤ : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d))
  have hI_top_hom := isHomogeneous_idealOfHomogeneousSubmodule
    (⊤ : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d))
  have hlead_top : m.leadingExponentsOfDeg I_top d = degreeMonomials (n + 1) d := by
    ext α
    simp only [MonomialOrder.mem_leadingExponentsOfDeg, mem_degreeMonomials,
      and_iff_left_iff_imp]
    intro hα
    have hmon_mem : monomial α (1 : K) ∈ I_top :=
      Ideal.subset_span ⟨⟨monomial α 1,
        (mem_homogeneousSubmodule d _).mpr (isHomogeneous_monomial 1 hα)⟩,
        Submodule.mem_top, rfl⟩
    have hlt := MonomialOrder.monomial_degree_mem_initialIdeal (m := m) hmon_mem (by simp)
    simpa [m.degree_monomial] using hlt
  have htop_map : (⊤ : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)).map
      (linearSubstRep (Fin (n + 1)) K d (MulOpposite.op B)) = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    refine ⟨linearSubstRep (Fin (n + 1)) K d (MulOpposite.op B⁻¹) y, Submodule.mem_top, ?_⟩
    ext1
    simp [coe_linearSubstRep_apply, ← linearSubst_mul_apply, hB_inv_mul]
  have hH_card : Module.finrank K (hyperplaneAmbientHomogeneous K a d) =
      Finset.card {u ∈ monomialExpFinset n d | u (Fin.last n) = 0} := by
    have hG1 := finrank_hyperplaneRestrictImage_eq_quot_X_zero (K := K) (n := n) (d := d)
      (a := a) hGdet hGrow ⊤
    have hsub_top : Submodule.map (π.comp (homogeneousSubmodule (Fin (n + 1)) K d).subtype)
        (⊤ : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)) =
        (I_top.homogeneousPiece d).map π := by
      have htop_piece : Submodule.map (homogeneousSubmodule (Fin (n + 1)) K d).subtype
          (⊤ : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)) =
          I_top.homogeneousPiece d :=
        (homogeneousPiece_idealOfHomogeneousSubmodule ⊤).symm
      rw [← htop_piece, Submodule.map_comp]
    rw [hyperplaneRestrictImage_top, htop_map] at hG1
    change Module.finrank K (hyperplaneAmbientHomogeneous K a d) =
      Module.finrank K (Submodule.map (π.comp (homogeneousSubmodule (Fin (n + 1)) K d).subtype)
        (⊤ : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d))) at hG1
    rw [hsub_top] at hG1
    dsimp only [π] at hG1
    rw [MonomialOrder.finrank_homogeneousPiece_quot_span_X_zero_eq hI_top_hom, hlead_top] at hG1
    rw [hG1, ← card_filter_revPerm_last_zero (degreeMonomials (n + 1) d)]
    have himg_deg : (degreeMonomials (n + 1) d).image (Finsupp.domCongr Fin.revPerm) =
        monomialExpFinset n d := by
      ext u
      simp only [Finset.mem_image, mem_degreeMonomials, mem_monomialExpFinset]
      constructor
      · rintro ⟨α, hα, rfl⟩
        rw [Finsupp.degree_eq_sum] at hα ⊢
        exact (Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by simp).trans hα
      · intro hu
        refine ⟨Finsupp.domCongr Fin.revPerm u, ?_,
          by ext k; simp [Finsupp.domCongr_apply, Fin.revPerm]⟩
        rw [Finsupp.degree_eq_sum] at hu ⊢
        exact (Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by simp).trans hu
    rw [himg_deg]
  have hV_card : Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K d) =
      (monomialExpFinset n d).card := by
    have hdeg_eq : (degreeMonomials (n + 1) d).card = (monomialExpFinset n d).card := by
      refine Finset.card_bij (fun α _ ↦ α) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro α hα; exact mem_monomialExpFinset.mpr (mem_degreeMonomials.mp hα)
      · intro u hu; exact ⟨u, mem_degreeMonomials.mpr (mem_monomialExpFinset.mp hu), rfl⟩
    have hfin_top : Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K d) =
        Module.finrank K (I_top.homogeneousPiece d) := by
      rw [finrank_homogeneousPiece_idealOfHomogeneousSubmodule
        (⊤ : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)), finrank_top]
    rw [hfin_top, ← MonomialOrder.card_leadingExponentsOfDeg m hI_top_hom d, hlead_top, hdeg_eq]
  have hW_card : Module.finrank K W = M.card := by
    rw [hM_card_eq, ← finrank_homogeneousPiece_idealOfHomogeneousSubmodule W,
      ← Ideal.finrank_homogeneous_linearSubstMap hBunit I d,
      ← MonomialOrder.card_leadingExponentsOfDeg m hJ_hom d, hlead_J]
  rw [hyperplaneRestrictCodim_def, hH_card, himg_card, hV_card, hW_card]
  exact green_comb_step hn hd hss

/-- **Dual-lower hyperplane restriction bound (Zariski open locus)**: over a characteristic-zero
field `K`, if `1 ≤ n`, `1 ≤ d`, and `N + 1 ≤ Module.finrank K W`, then there exists a nonzero
polynomial `P` such that for every nonzero `a` with `eval a P ≠ 0`,
`Nat.macaulayLowerDual n N + 1 ≤ Module.finrank K (hyperplaneRestrictImage a W)`. -/
theorem exists_eval_ne_zero_hyperplaneRestrict_finrank_ge {K : Type*} [Field K] [CharZero K]
    {n d N : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (hW : N + 1 ≤ Module.finrank K W) :
    ∃ P : MvPolynomial (Fin (n + 1)) K, P ≠ 0 ∧
      ∀ a : Fin (n + 1) → K, a ≠ 0 → eval a P ≠ 0 →
        Nat.macaulayLowerDual n N + 1 ≤ Module.finrank K (hyperplaneRestrictImage a W) := by
  obtain ⟨P, hP, hgreen⟩ := green_hyperplane_restriction n d hn hd W
  refine ⟨P, hP, fun a ha hPa ↦ ?_⟩
  have hambient_V : Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K d) =
      (n + d).choose d := by
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
    congr 1; omega
  have hW_le : Module.finrank K W ≤ (n + d).choose d :=
    hambient_V ▸ Submodule.finrank_le W
  let B := (n + d).choose d - (N + 1)
  have hAB : N + B = (n + d).choose d - 1 := by omega
  have hcodim_V_le : Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K d) -
      Module.finrank K W ≤ B := by
    rw [hambient_V]; omega
  have hgreen_a := (hgreen a ha hPa).trans (Nat.macaulayLowerGreen_mono d hcodim_V_le)
  have hbinom := Nat.macaulayLowerDual_add_macaulayLowerGreen hn hd hAB
  have hambient_H : Module.finrank K (hyperplaneAmbientHomogeneous K a d) =
      (n + d - 1).choose d := by
    rw [finrank_hyperplaneAmbientHomogeneous hn ha d]
    congr 1; omega
  have hle_H : Module.finrank K (hyperplaneRestrictImage a W) ≤ (n + d - 1).choose d :=
    hambient_H ▸ Submodule.finrank_mono (hyperplaneRestrictImage_le_ambient a W)
  have hpos_H : 1 ≤ (n + d - 1).choose d := Nat.choose_pos (by omega)
  rw [hyperplaneRestrictCodim_def, hambient_H] at hgreen_a
  omega

/-- Over a characteristic-zero field `K` equipped with a perfect `T1Space` topology, the set of
nonzero directions `a : Fin (n + 1) → K` satisfying `Nat.macaulayLowerDual n N + 1 ≤
Module.finrank K (hyperplaneRestrictImage a W)` is dense whenever `N + 1 ≤ Module.finrank K W`. -/
theorem dense_setOf_hyperplaneRestrict_finrank_ge {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [T1Space K] [PerfectSpace K]
    {n d N : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (hW : N + 1 ≤ Module.finrank K W) :
    Dense {a : Fin (n + 1) → K |
      a ≠ 0 ∧ Nat.macaulayLowerDual n N + 1 ≤ Module.finrank K (hyperplaneRestrictImage a W)} := by
  obtain ⟨P, hP, hgen⟩ := exists_eval_ne_zero_hyperplaneRestrict_finrank_ge hn hd hW
  refine dense_iff_inter_open.mpr fun U hU hUne ↦ ?_
  have hU0_open : IsOpen (U \ {0}) := hU.sdiff isClosed_singleton
  have hU0_ne : (U \ {0}).Nonempty := by
    obtain ⟨x, hx⟩ := hUne
    by_cases hx0 : x = 0
    · subst hx0
      obtain ⟨I, s, hs, hsU⟩ := isOpen_pi_iff.mp hU 0 hx
      by_cases h0I : (0 : Fin (n + 1)) ∈ I
      · have hs0_open : IsOpen (s 0) := (hs 0 h0I).1
        have hs0_mem : (0 : K) ∈ s 0 := (hs 0 h0I).2
        have hnb : Filter.NeBot (nhdsWithin (0 : K) ({0}ᶜ : Set K)) :=
          perfectSpace_iff_forall_not_isolated.mp inferInstance 0
        obtain ⟨c, hc_mem, hc0⟩ := @Filter.nonempty_of_mem K (nhdsWithin 0 {0}ᶜ) hnb _
          (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hs0_open.mem_nhds hs0_mem))
            self_mem_nhdsWithin)
        have hc_ne : c ≠ 0 := Set.mem_compl_singleton_iff.mp hc0
        refine ⟨Function.update 0 0 c, hsU fun i hi ↦ ?_, fun hfun ↦ hc_ne (by
          have hc0' : Function.update (0 : Fin (n + 1) → K) 0 c 0 = c :=
            Function.update_self _ _ _
          exact hc0' ▸ congrFun hfun (0 : Fin (n + 1)))⟩
        by_cases hi0 : i = 0
        · subst hi0; simpa using hc_mem
        · simp only [Function.update_of_ne hi0]
          exact (hs i hi).2
      · refine ⟨Pi.single 0 (1 : K), hsU fun i hi ↦ ?_, fun hfun ↦ (one_ne_zero : (1 : K) ≠ 0) (by
          have := congrFun hfun (0 : Fin (n + 1))
          simp at this)⟩
        have hi0 : i ≠ 0 := fun heq ↦ h0I (heq ▸ hi)
        rw [Pi.single_eq_of_ne hi0]
        exact (hs i hi).2
    · exact ⟨x, hx, hx0⟩
  obtain ⟨a, ⟨haU, ha0⟩, hPa⟩ :=
    (dense_setOf_eval_ne_zero P hP).inter_open_nonempty (U \ {0}) hU0_open hU0_ne
  exact ⟨a, haU, ha0, hgen a ha0 hPa⟩

/-- In any nonempty open set `U ⊆ (Fin (n + 1) → K)` over a characteristic-zero perfect `T1Space`
field `K`, there exists a nonzero `a ∈ U` with
`Nat.macaulayLowerDual n N + 1 ≤ Module.finrank K (hyperplaneRestrictImage a W)`. -/
theorem exists_dense_hyperplaneRestrict_finrank_ge {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [T1Space K] [PerfectSpace K]
    {n d N : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (hW : N + 1 ≤ Module.finrank K W)
    {U : Set (Fin (n + 1) → K)} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ a ∈ U, a ≠ 0 ∧
      Nat.macaulayLowerDual n N + 1 ≤ Module.finrank K (hyperplaneRestrictImage a W) :=
  dense_iff_inter_open.mp (dense_setOf_hyperplaneRestrict_finrank_ge hn hd hW) U hU hUne

/-! ### 3. Base cases and sharpness counterexamples -/

/-- **Base case (`W = ⊤`)**: for every field `K`, `n, d : ℕ`, and `a : Fin (n + 1) → K`,
Green's hyperplane restriction bound holds unconditionally for the full degree-`d` subspace `⊤`. -/
theorem hyperplaneRestrictCodim_top_le_macaulayLowerGreen {K : Type*} [Field K]
    (n d : ℕ) (a : Fin (n + 1) → K) :
    hyperplaneRestrictCodim a (⊤ : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)) ≤
      Nat.macaulayLowerGreen d
        (Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K d) -
          Module.finrank K (⊤ : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d))) := by
  simp

/-- **Base case (`n = 1`, projective line $\mathbb{P}^1_K$)**: over every field `K` and
for every `1 ≤ d`, Green's hyperplane restriction bound holds unconditionally in two homogeneous
variables. -/
theorem green_hyperplane_restriction_fin_two {K : Type*} [Field K] (d : ℕ) (hd : 1 ≤ d)
    (W : Submodule K (homogeneousSubmodule (Fin 2) K d)) :
    ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧
      ∀ a : Fin 2 → K, a ≠ 0 → eval a P ≠ 0 →
        hyperplaneRestrictCodim a W ≤
          Nat.macaulayLowerGreen d
            (Module.finrank K (homogeneousSubmodule (Fin 2) K d) - Module.finrank K W) := by
  by_cases hW : W = ⊥
  · subst hW
    refine ⟨1, one_ne_zero, fun a ha _ ↦ ?_⟩
    have hambient_H : Module.finrank K (hyperplaneAmbientHomogeneous K a d) = 1 := by
      rw [finrank_hyperplaneAmbientHomogeneous le_rfl ha d]
      simp
    have hambient_V : Module.finrank K (homogeneousSubmodule (Fin 2) K d) = d + 1 :=
      TauCeti.finrank_homogeneousSubmodule_fin_two K d
    have hgreen : Nat.macaulayLowerGreen d (d + 1) = 1 := by
      rw [show d + 1 = (d + 1).choose d by rw [Nat.choose_succ_self_right],
        Nat.macaulayLowerGreen_choose hd (by omega)]
      simp
    rw [hyperplaneRestrictCodim_def, hyperplaneRestrictImage_bot, finrank_bot, hambient_H,
      hambient_V, finrank_bot, Nat.sub_zero, Nat.sub_zero, hgreen]
  · obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    let rot : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
      aeval ![X 1, -X 0]
    let rotInv : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
      aeval ![-X 1, X 0]
    have hrot_inv : rotInv.comp rot = AlgHom.id K (MvPolynomial (Fin 2) K) := by
      ext i; fin_cases i <;> simp [rot, rotInv]
    let P : MvPolynomial (Fin 2) K := rot f.1
    have hP0 : P ≠ 0 := by
      intro h0
      have hf1 : f.1 = 0 := by
        calc
          f.1 = rotInv (rot f.1) := (AlgHom.congr_fun hrot_inv f.1).symm
          _ = rotInv P := rfl
          _ = rotInv 0 := by rw [h0]
          _ = 0 := map_zero _
      exact hf0 (Subtype.ext hf1)
    refine ⟨P, hP0, fun a ha hPa ↦ ?_⟩
    have hambient_H : Module.finrank K (hyperplaneAmbientHomogeneous K a d) = 1 := by
      rw [finrank_hyperplaneAmbientHomogeneous le_rfl ha d]
      simp
    have heval_P : eval a P = eval ![a 1, -a 0] f.1 := by
      have hcomp : (eval a).comp rot.toRingHom =
          (eval ![a 1, -a 0] : MvPolynomial (Fin 2) K →+* K) := by
        ext i
        · simp [rot]
        · fin_cases i <;> simp [rot]
      exact RingHom.congr_fun hcomp f.1
    have hker_lin : Ideal.span {linearForm a} ≤ RingHom.ker (eval ![a 1, -a 0]) := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, eval_linearForm, Fin.sum_univ_two]
      simp [mul_comm, add_neg_cancel]
    have himg_ne : hyperplaneRestrictQuot a f.1 ≠ 0 := by
      intro h0
      rw [hyperplaneRestrictQuot_apply, Ideal.Quotient.eq_zero_iff_mem] at h0
      exact hPa (heval_P.trans (hker_lin h0))
    have hne_bot : hyperplaneRestrictImage a W ≠ ⊥ := by
      intro hbot
      have hmem : hyperplaneRestrictQuot a f.1 ∈ hyperplaneRestrictImage a W :=
        (mem_hyperplaneRestrictImage_iff a W _).mpr ⟨f, hfW, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact himg_ne hmem
    have hpos : 1 ≤ Module.finrank K (hyperplaneRestrictImage a W) :=
      Submodule.one_le_finrank_iff.mpr hne_bot
    rw [hyperplaneRestrictCodim_def, hambient_H,
      show 1 - Module.finrank K (hyperplaneRestrictImage a W) = 0 by omega]
    exact Nat.zero_le _

/-- **Sharpness counterexample (genericity hypothesis `eval a P ≠ 0`)**: dropping the genericity
condition allows Green's hyperplane restriction bound to fail. Explicitly, over `ℚ` in `Fin 3`
and degree `1`, `W = span {X 0}` has codimension `2` (`2_{<1>} = 1`), yet restricting to `a =
![1, 0, 0]` (`linearForm a = X 0`) yields hyperplane codimension `2 > 1`. -/
theorem exists_hyperplaneRestrictCodim_gt_macaulayLowerGreen_of_eval_eq_zero :
    ∃ (W : Submodule ℚ (homogeneousSubmodule (Fin 3) ℚ 1)) (a : Fin 3 → ℚ),
      a ≠ 0 ∧
        Nat.macaulayLowerGreen 1
            (Module.finrank ℚ (homogeneousSubmodule (Fin 3) ℚ 1) - Module.finrank ℚ W) <
          hyperplaneRestrictCodim a W := by
  let x0 : homogeneousSubmodule (Fin 3) ℚ 1 := ⟨X 0, isHomogeneous_X ℚ 0⟩
  let W : Submodule ℚ (homogeneousSubmodule (Fin 3) ℚ 1) := ℚ ∙ x0
  let a : Fin 3 → ℚ := ![1, 0, 0]
  have ha : a ≠ 0 := fun h ↦ by
    have h0 : a (0 : Fin 3) = 0 := congrFun h 0
    simp [a] at h0
  have hx0_ne : x0 ≠ 0 := fun h ↦ X_ne_zero (0 : Fin 3) (congrArg Subtype.val h)
  have hW_finrank : Module.finrank ℚ W = 1 := finrank_span_singleton hx0_ne
  have hV_finrank : Module.finrank ℚ (homogeneousSubmodule (Fin 3) ℚ 1) = 3 := by
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
    decide
  have hlin : linearForm a = X 0 := by
    rw [linearForm_def, Fin.sum_univ_three]
    simp [a]
  have himg_bot : hyperplaneRestrictImage a W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨p, hpW, rfl⟩ := (mem_hyperplaneRestrictImage_iff a W q).mp hq
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hpW
    change hyperplaneRestrictQuot a (c • X 0) = 0
    rw [map_smul, ← hlin, hyperplaneRestrictQuot_linearForm, smul_zero]
  have hH_finrank : Module.finrank ℚ (hyperplaneAmbientHomogeneous ℚ a 1) = 2 := by
    rw [finrank_hyperplaneAmbientHomogeneous (by decide : 1 ≤ 2) ha 1]
    decide
  refine ⟨W, a, ha, ?_⟩
  rw [hyperplaneRestrictCodim_def, himg_bot, finrank_bot, hH_finrank, hV_finrank, hW_finrank]
  decide

/-- **Sharpness counterexample (positive-degree hypothesis `1 ≤ d`)**: at `d = 0`, Green's bound
fails even for general hyperplanes because `macaulayLowerGreen 0 _ = 0` whereas `W = ⊥` in
`Fin 2` has hyperplane codimension `1` on every `a ≠ 0`. -/
theorem exists_hyperplaneRestrictCodim_gt_macaulayLowerGreen_degree_zero :
    ∃ (W : Submodule ℚ (homogeneousSubmodule (Fin 2) ℚ 0)) (a : Fin 2 → ℚ),
      a ≠ 0 ∧
        Nat.macaulayLowerGreen 0
            (Module.finrank ℚ (homogeneousSubmodule (Fin 2) ℚ 0) - Module.finrank ℚ W) <
          hyperplaneRestrictCodim a W := by
  let W : Submodule ℚ (homogeneousSubmodule (Fin 2) ℚ 0) := ⊥
  let a : Fin 2 → ℚ := ![1, 0]
  have ha : a ≠ 0 := fun h ↦ by
    have h0 : a (0 : Fin 2) = 0 := congrFun h 0
    simp [a] at h0
  have hH_finrank : Module.finrank ℚ (hyperplaneAmbientHomogeneous ℚ a 0) = 1 := by
    rw [finrank_hyperplaneAmbientHomogeneous (by decide : 1 ≤ 1) ha 0]
    decide
  refine ⟨W, a, ha, ?_⟩
  rw [hyperplaneRestrictCodim_def, hyperplaneRestrictImage_bot, finrank_bot, hH_finrank,
    Nat.macaulayLowerGreen_zero_left]
  simp only [finrank_bot]
  decide

end MvPolynomial
