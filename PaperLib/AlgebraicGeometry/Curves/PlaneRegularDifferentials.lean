module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.FieldTheory.FunctionField.Differential.Comparison
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Differential.ConstantExtension
import TauCeti.FieldTheory.FunctionField.Differential.Independence
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Basic
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Genus
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Projective
import TauCeti.FieldTheory.FunctionField.PlaneCurve.RegularDifferential
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
import TauCeti.RingTheory.MvPolynomial.CommonZero
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Regular Differentials of Smooth Projective Plane Curves

This module develops the global description of the space $\Omega_F(0)$ of regular Weil
differentials on any smooth projective plane curve $G(X_0, X_1, X_2) = 0$ of degree $d$ over an
arbitrary base field $k$, including curves passing through $(0 : 1 : 0)$ and curves over small
finite fields.

Given affine generators $x, y \in F$ satisfying $G(x, y, 1) = 0$ with $x$ separating, we prove:

1. The partial derivative $g_Y(x, y) = (\partial_1 \mathrm{dehom}_2 G)(x, y)$ is nonzero
   (`pderiv_one_dehomogenize_aeval_ne_zero`).
2. The Weil differential $\mathrm{d}x / g_Y(x, y)$ has divisor
   $(d - 3)\bigl((x)_\infty \sqcup (y)_\infty\bigr)$
   (`weilDifferentialDivisor_inv_pderiv_one_of_isHomogeneous` and its unit-coordinate form
   `weilDifferentialDivisor_inv_pderiv_one_of_isHomogeneous_units`).
3. The differentials $x^i y^j \, \mathrm{d}x / g_Y(x, y)$ with $i + j + 3 \le d$ span and form a
   $k$-basis of $\Omega_F(0)$ (`weilDifferentialFiltration_zero_eq_span_of_isHomogeneous`,
   `regularDifferentialBasisOfIsHomogeneous`, `weilDifferentialFiltration_zero_eq_bot_of_lt_three`,
   `mem_weilDifferentialFiltration_zero_iff_exists_totalDegree_le_of_isHomogeneous`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace AlgebraicGeometry.PlaneCurve

open TauCeti MvPolynomial Module
open scoped IntermediateField Polynomial

section SmoothProjective

private lemma insertNth_two {A : Type*} (u v w : A) :
    (2 : Fin 3).insertNth w ![u, v] = ![u, v, w] := by
  ext i; fin_cases i <;> rfl

private lemma insert_range_fin_two {A : Type*} (p : Fin 2 → A) (q : A) :
    insert q (Set.range p) = {q, p 0, p 1} := by
  ext r
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
  tauto

private lemma span_dehomogenize_two_pderiv_eq_top {k K : Type*} [Field k] [Field K]
    [IsAlgClosed K] [Algebra k K] {G : MvPolynomial (Fin 3) k} {d : ℕ}
    (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0) :
    Ideal.span {dehomogenize 2 G, pderiv 0 (dehomogenize 2 G),
      pderiv 1 (dehomogenize 2 G)} = ⊤ := by
  have h := span_insert_range_pderiv_dehomogenize_eq_top hG 2
    fun a ↦ hsm _ fun h ↦ by simpa using congrFun h 2
  rwa [insert_range_fin_two] at h

private lemma span_inftyChart_pderiv_eq_top {k K : Type*} [Field k] [Field K]
    [IsAlgClosed K] [Algebra k K] {G : MvPolynomial (Fin 3) k} {d : ℕ}
    (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0) :
    Ideal.span {(dehomogenize 2 G).inftyChart d, pderiv 0 ((dehomogenize 2 G).inftyChart d),
      pderiv 1 ((dehomogenize 2 G).inftyChart d)} = ⊤ := by
  rw [inftyChart_dehomogenize hG]
  have h0 := span_insert_range_pderiv_dehomogenize_eq_top hG 0
    fun a ↦ hsm _ fun h ↦ by simpa using congrFun h 0
  rw [insert_range_fin_two] at h0
  set h₀ := dehomogenize 0 G
  have hsw : ∀ j : Fin 2, pderiv j (rename (Equiv.swap 0 1) h₀) =
      rename (Equiv.swap 0 1) (pderiv (Equiv.swap 0 1 j) h₀) := fun j ↦ by
    simpa using pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective (Equiv.swap 0 1 j) h₀
  have hmap := congrArg (Ideal.map (rename (R := k) (Equiv.swap (0 : Fin 2) 1))) h0
  rw [Ideal.map_span, Ideal.map_top] at hmap
  rw [hsw 0, hsw 1, Equiv.swap_apply_left, Equiv.swap_apply_right, ← hmap, Set.image_insert_eq,
    Set.image_insert_eq, Set.image_singleton, Set.pair_comm (rename _ (pderiv 0 h₀))]

private lemma derivation_aeval {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]
    (D : Derivation k F F) {n : ℕ} (v : Fin n → F) (p : MvPolynomial (Fin n) k) :
    D (aeval v p) = ∑ i : Fin n, aeval v (pderiv i p) * D (v i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [D.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, D.leibniz, hp, pderiv_mul, pderiv_X, smul_eq_mul, Finset.mul_sum]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, map_add, apply_ite (aeval v),
      map_zero, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [add_comm]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma irreducible_map_dehomogenize_two {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [IsAlgClosed K] [Algebra k K] {G : MvPolynomial (Fin 3) k} {d : ℕ}
    (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (h : aeval ![x, y, 1] G = 0) :
    Irreducible ((dehomogenize 2 G).map (algebraMap k K)) := by
  refine irreducible_map_dehomogenize le_rfl hG hsm 2 fun hu ↦ ?_
  obtain ⟨c, hc, hcG⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  have hxy := congrArg (aeval ![x, y]) hcG
  rw [aeval_dehomogenize, insertNth_two, h, aeval_C] at hxy
  exact hc.ne_zero ((map_eq_zero_iff _ (algebraMap k F).injective).mp hxy.symm)

private lemma pos_totalDegree_of_smooth {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [Algebra k K] {G : MvPolynomial (Fin 3) k} {d : ℕ}
    (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (h : aeval ![x, y, 1] G = 0) : 0 < d := by
  by_contra! hd
  have hd0 : d = 0 := by omega
  subst hd0
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hG)
  have h0 : G.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap k F).injective).mp <| by
    simpa using (congrArg (aeval ![x, y, 1]) hc).symm.trans h
  obtain ⟨l, hl⟩ := hsm ![1, 0, 0] (fun h1 ↦ one_ne_zero (congrFun h1 0))
    (by rw [hc, h0, map_zero, map_zero])
  rw [hc, h0, map_zero, map_zero, map_zero] at hl
  exact hl rfl

private lemma two_mul_genus_eq_of_isHomogeneous {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [IsAlgClosed K] [Algebra k K] {G : MvPolynomial (Fin 3) k} {d : ℕ}
    (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (hx : Transcendental k x) (hgen : k⟮x, y⟯ = ⊤) (h : aeval ![x, y, 1] G = 0) :
    2 * (genus k F : ℤ) = ((d : ℤ) - 1) * ((d : ℤ) - 2) := by
  have hd : 0 < d := pos_totalDegree_of_smooth hG hsm h
  have h2 : 2 * genus k F = (d - 1) * (d - 2) := by
    rw [genus_eq_of_isHomogeneous hG hsm hx hgen h]
    exact Nat.two_mul_div_two_of_even (by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using Nat.even_mul_pred_self (d - 1))
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · obtain rfl : d = 1 := by omega
    norm_num at h2 ⊢; exact_mod_cast h2
  · zify [hd2, hd] at h2; exact h2

/-- On a smooth projective plane curve `G = 0` over `k` with affine point `(x, y)` where `x` is
separating, the partial derivative `(∂g/∂Y)(x, y)` of the dehomogenized polynomial
`g = dehomogenize 2 G` does not vanish. -/
theorem pderiv_one_dehomogenize_aeval_ne_zero {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [IsAlgClosed K] [Algebra k K] {G : MvPolynomial (Fin 3) k} {d : ℕ}
    (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (h : aeval ![x, y, 1] G = 0) :
    aeval ![x, y] (pderiv 1 (dehomogenize 2 G)) ≠ 0 := by
  set g := dehomogenize 2 G
  have hgxy : aeval ![x, y] g = 0 := by rw [aeval_dehomogenize, insertNth_two, h]
  have hder := congrArg (derivativeOfSeparating hx) hgxy
  rw [map_zero, derivation_aeval, Fin.sum_univ_two] at hder
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, derivativeOfSeparating_self,
    mul_one] at hder
  intro h1
  have h0 : aeval ![x, y] (pderiv 0 g) = 0 := by simpa [h1] using hder
  have hle : Ideal.span {g, pderiv 0 g, pderiv 1 g} ≤
      RingHom.ker (aeval ![x, y] : MvPolynomial (Fin 2) k →ₐ[k] F) := by
    rw [Ideal.span_le]
    rintro q (rfl | rfl | rfl) <;> simp [RingHom.mem_ker, hgxy, h0, h1]
  rw [span_dehomogenize_two_pderiv_eq_top hG hsm] at hle
  simpa using RingHom.mem_ker.mp (hle (Submodule.mem_top : (1 : MvPolynomial (Fin 2) k) ∈ ⊤))

private lemma aeval_pderiv_zero_add_mul_derivativeOfSeparating {k F : Type*} [Field k] [Field F]
    [Algebra k F] {g : MvPolynomial (Fin 2) k} {x y : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (hg : aeval ![x, y] g = 0) :
    aeval ![x, y] (pderiv 0 g) +
      aeval ![x, y] (pderiv 1 g) * derivativeOfSeparating hx y = 0 := by
  have hder := congrArg (derivativeOfSeparating hx) hg
  rw [map_zero, derivation_aeval, Fin.sum_univ_two] at hder
  simpa [derivativeOfSeparating_self] using hder

private def shear {k : Type*} [CommRing k] (c : k) : Matrix (Fin 3) (Fin 3) k :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then c
    else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 2 then 1 else 0

private lemma det_shear {k : Type*} [CommRing k] (c : k) : (shear c).det = 1 := by
  simp [shear, Matrix.det_fin_three]

private lemma aeval_linearSubst_shear {k A : Type*} [CommRing k] [CommSemiring A] [Algebra k A]
    (c : k) (v : Fin 3 → A) (p : MvPolynomial (Fin 3) k) :
    aeval v (linearSubst (shear c) p) =
      aeval ![v 0 + algebraMap k A c * v 1, v 1, v 2] p := by
  rw [aeval_linearSubst]; congr 2; ext i
  fin_cases i <;> simp [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

private lemma dehomogenize_linearSubst_shear {k : Type*} [Field k] (c : k)
    (p : MvPolynomial (Fin 3) k) :
    dehomogenize 2 (linearSubst (shear c) p) =
      (aeval ![X 0 + C c * X 1, X 1] : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k)
        (dehomogenize 2 p) := by
  have h : (dehomogenize 2).comp (linearSubst (shear c)) =
      (aeval ![X 0 + C c * X 1, X 1] :
        MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k).comp (dehomogenize 2) := by
    refine algHom_ext fun i ↦ ?_
    have h0 : dehomogenize (R := k) (2 : Fin 3) (X 0) = X 0 := by simp; rfl
    have h1 : dehomogenize (R := k) (2 : Fin 3) (X 1) = X 1 := by simp; rfl
    have h2 : dehomogenize (R := k) (2 : Fin 3) (X 2) = 1 := by simp
    fin_cases i <;> simp [shear, Fin.sum_univ_three, h0, h1, h2]
  exact AlgHom.congr_fun h p

private lemma adjoin_simple_eq_top_of_algebraMap_X_eq {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] {x y : F} {c : k}
    (hX : algebraMap (RatFunc k) F RatFunc.X = x - algebraMap k F c * y) (hgen : k⟮x, y⟯ = ⊤) :
    (RatFunc k)⟮y⟯ = ⊤ := by
  have hyK : y ∈ (RatFunc k)⟮y⟯ := IntermediateField.mem_adjoin_simple_self (RatFunc k) y
  have hxK : x ∈ (RatFunc k)⟮y⟯ := by
    have hx : x = algebraMap (RatFunc k) F RatFunc.X +
        algebraMap (RatFunc k) F (algebraMap k (RatFunc k) c) * y := by
      rw [hX, ← IsScalarTower.algebraMap_apply]; ring
    rw [hx]
    exact add_mem (IntermediateField.algebraMap_mem _ _)
      (mul_mem (IntermediateField.algebraMap_mem _ _) hyK)
  have hle : k⟮x, y⟯ ≤ ((RatFunc k)⟮y⟯).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨(IntermediateField.mem_restrictScalars k).mpr hxK,
      (IntermediateField.mem_restrictScalars k).mpr hyK⟩
  rw [hgen] at hle
  exact eq_top_iff.mpr fun z _ ↦
    (IntermediateField.mem_restrictScalars k).mp (hle IntermediateField.mem_top)

private lemma divisor_poles_sup_zero {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (u : Fˣ) :
    Divisor.poles hF u ⊔ 0 = Divisor.poles hF u :=
  sup_eq_left.mpr (AlgebraicGeometry.WeilDivisor.le_iff.mpr fun P ↦ by simp [Divisor.coeff_poles])

private lemma weilDifferentialDivisor_inv_pderiv_one_of_lt_card {k F K : Type*} [Field k]
    [Field F] [Algebra k F] [Field K] [IsAlgClosed K] [Algebra k K] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {G : MvPolynomial (Fin 3) k} {d : ℕ}
    (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    (hcard : ((d + 1 : ℕ) : ℕ∞) < ENat.card k) {x y : F} [Decidable (y = 0)]
    (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (hgen : k⟮x, y⟯ = ⊤)
    (h : aeval ![x, y, 1] G = 0) :
    weilDifferentialDivisor hF hex
        (repartitionDualMul_mem_weilDifferentialSpace hF
          (aeval ![x, y] (pderiv 1 (dehomogenize 2 G)))⁻¹
          (weilDifferentialOfSeparating hF hx).2)
        (repartitionDualMul_ne_zero hF
          (inv_ne_zero (pderiv_one_dehomogenize_aeval_ne_zero hG hsm hx h))
          (coe_weilDifferentialOfSeparating_ne_zero hF hx)) =
      ((d : ℤ) - 3) • (Divisor.poles hF (Units.mk0 x hx.ne_zero) ⊔
        if hy : y = 0 then 0 else Divisor.poles hF (Units.mk0 y hy)) := by
  classical
  obtain ⟨c, hc, hu, _, _, -⟩ :=
    exists_isSeparable_finrank_eq_of_isHomogeneous_of_lt_card hG hsm hcard hx hgen h
  set u := x - algebraMap k F c * y with hu_def
  have hxu : u + algebraMap k F c * y = x := by rw [hu_def]; ring
  set μ := (eval ![c, 1, 0] G)⁻¹ with hμ
  have hμ0 : μ ≠ 0 := inv_ne_zero hc
  set G' := C μ * linearSubst (shear c) G with hG'_def
  have hG' : G'.IsHomogeneous d := by
    simpa using (isHomogeneous_C (Fin 3) μ).mul (hG.linearSubst (shear c))
  have hsm' : ∀ v : Fin 3 → K, v ≠ 0 → aeval v G' = 0 → ∃ l, aeval v (pderiv l G') ≠ 0 := by
    intro v hv hv0
    rw [hG'_def, map_mul, aeval_C, mul_eq_zero, map_eq_zero, or_iff_right hμ0] at hv0
    obtain ⟨l, hl⟩ := exists_aeval_pderiv_linearSubst_ne_zero
      (by rw [det_shear]; exact one_ne_zero) hsm hv hv0
    exact ⟨l, by
      rw [hG'_def, pderiv_C_mul, map_mul, aeval_C]
      exact mul_ne_zero ((map_ne_zero (algebraMap k K)).mpr hμ0) hl⟩
  set g' := dehomogenize 2 G' with hg'_def
  have hroot' : aeval ![u, y] g' = 0 := by
    rw [hg'_def, aeval_dehomogenize, insertNth_two, hG'_def, map_mul, aeval_C,
      aeval_linearSubst_shear]; simp [hxu, h]
  have hirr' : Irreducible g' := by
    let eSh : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k :=
      AlgEquiv.ofAlgHom (aeval ![X 0 + C c * X 1, X 1]) (aeval ![X 0 - C c * X 1, X 1])
        (algHom_ext fun i ↦ by fin_cases i <;> simp)
        (algHom_ext fun i ↦ by fin_cases i <;> simp)
    have hg'eq : g' = C μ * eSh (dehomogenize 2 G) := by
      rw [hg'_def, hG'_def, map_mul, dehomogenize_linearSubst_shear, algHom_C, algebraMap_eq]; rfl
    rw [hg'eq, irreducible_isUnit_mul ((IsUnit.mk0 _ hμ0).map C)]
    exact (MulEquiv.irreducible_iff eSh.toMulEquiv).mpr
      (irreducible_map_dehomogenize_two hG hsm h).of_map
  have h21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  have h20 : (2 : Fin 3).succAbove 0 = 0 := rfl
  have hlead1 : g'.coeff (Finsupp.single 1 d) = 1 := by
    have hv : (shear c).mulVec (Pi.single 1 1) = ![c, 1, 0] := by
      ext i; fin_cases i <;> simp [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hg'_def, coeff_dehomogenize_single hG' 2 1, h21, hG'.coeff_single_eq_eval, hG'_def,
      map_mul, eval_C, eval_linearSubst, hv, hμ, inv_mul_cancel₀ hc]
  have hmem_deg : Finsupp.single 1 d ∈ g'.support :=
    (MvPolynomial.mem_support_iff (p := g')).mpr (by rw [hlead1]; exact one_ne_zero)
  have hdeg' : g'.totalDegree = d := le_antisymm
    ((totalDegree_dehomogenize_le 2 G').trans hG'.totalDegree_le)
    (by simpa using le_totalDegree hmem_deg)
  have hlead' : g'.coeff (Finsupp.single 1 g'.totalDegree) = 1 := by rw [hdeg', hlead1]
  have hsmA := span_dehomogenize_two_pderiv_eq_top hG' hsm'
  have hsmI := span_inftyChart_pderiv_eq_top hG' hsm'
  rw [← hg'_def] at hsmA hsmI; rw [← hdeg'] at hsmI
  have hgxy : aeval ![x, y] (dehomogenize 2 G) = 0 := by rw [aeval_dehomogenize, insertNth_two, h]
  have hpd_rel : aeval ![u, y] (pderiv 1 g') = algebraMap k F μ *
      (aeval ![x, y] (pderiv 1 (dehomogenize 2 G)) * derivativeOfSeparating hx u) := by
    have hpd1 : aeval ![u, y] (pderiv 1 g') = algebraMap k F μ *
        (algebraMap k F c * aeval ![x, y] (pderiv 0 (dehomogenize 2 G)) +
          aeval ![x, y] (pderiv 1 (dehomogenize 2 G))) := by
      rw [hg'_def, pderiv_dehomogenize, h21, aeval_dehomogenize, insertNth_two, hG'_def,
        pderiv_C_mul, pderiv_linearSubst, Fin.sum_univ_three]
      simp only [map_mul, map_add, aeval_C]
      rw [aeval_linearSubst_shear, aeval_linearSubst_shear, aeval_linearSubst_shear]
      simp [shear, hxu, pderiv_dehomogenize, h20, h21, aeval_dehomogenize, insertNth_two]
    have hdu : derivativeOfSeparating hx u =
        1 - algebraMap k F c * derivativeOfSeparating hx y := by
      rw [hu_def, map_sub, derivativeOfSeparating_self, ← Algebra.smul_def,
        Derivation.map_smul, Algebra.smul_def]
    have hlin := aeval_pderiv_zero_add_mul_derivativeOfSeparating hx hgxy
    rw [hpd1, hdu]; linear_combination (algebraMap k F μ * algebraMap k F c) * hlin
  have hbne := pderiv_one_dehomogenize_aeval_ne_zero hG hsm hx h
  have hdune := derivativeOfSeparating_ne_zero (y := u) hx
  have hb'ne : aeval ![u, y] (pderiv 1 g') ≠ 0 :=
    hpd_rel ▸ mul_ne_zero ((map_ne_zero _).mpr hμ0) (mul_ne_zero hbne hdune)
  let _ := ratFuncAlgebraOfTranscendental hu
  have := isScalarTower_ratFuncAlgebraOfTranscendental hu
  have := isFunctionField_iff_functionField.mp hF
  have := isSeparable_ratFuncAlgebraOfTranscendental hu
  have := finiteDimensional_ratFuncAlgebraOfTranscendental hu
  have hX : algebraMap (RatFunc k) F RatFunc.X = u :=
    algebraMap_ratFuncAlgebraOfTranscendental_X hu
  have hgen' := adjoin_simple_eq_top_of_algebraMap_X_eq hX hgen
  have hchain : (weilDifferentialOfSeparating hF hu).1 =
      repartitionDualMul hF (derivativeOfSeparating hx u)
        (weilDifferentialOfSeparating hF hx).1 := by
    let _ := weilDifferentialSpaceModule hF
    have hc := congrArg Subtype.val
      (weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul hF hex hx hu)
    rwa [coe_weilDifferentialSpaceModule_smul] at hc
  have hdiff_eq : repartitionDualMul hF (aeval ![x, y] (pderiv 1 (dehomogenize 2 G)))⁻¹
        (weilDifferentialOfSeparating hF hx).1 =
      repartitionDualMul hF (algebraMap k F μ)
        (repartitionDualMul hF (aeval ![u, y] (pderiv 1 g'))⁻¹
          (weilDifferentialOfSeparating hF hu).1) := by
    rw [hchain, repartitionDualMul_repartitionDualMul, repartitionDualMul_repartitionDualMul,
      hpd_rel]
    congr 1; field_simp [(map_ne_zero _).mpr hμ0, hbne, hdune]
  have hdiv_u :=
    weilDifferentialDivisor_repartitionDualMul_inv_weilDifferentialCotrace_of_aeval_eq_zero hF hex
      hirr' hlead' hsmA hsmI hgen' (hX ▸ hroot') (z := Units.mk0 _ hb'ne)
      (by rw [Units.val_mk0, hX])
  have hX_units : Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero) = Units.mk0 u hu.ne_zero := Units.ext hX
  rw [hX_units, hdeg'] at hdiv_u
  have hcongr_u : weilDifferentialDivisor hF hex
        (repartitionDualMul_mem_weilDifferentialSpace hF (aeval ![u, y] (pderiv 1 g'))⁻¹
          (weilDifferentialOfSeparating hF hu).2)
        (repartitionDualMul_ne_zero hF (inv_ne_zero hb'ne)
          (coe_weilDifferentialOfSeparating_ne_zero hF hu)) =
      ((d : ℤ) - 3) • Divisor.poles hF (Units.mk0 u hu.ne_zero) :=
    (weilDifferentialDivisor_congr hF hex
      (by simp [congrArg Subtype.val (weilDifferentialOfSeparating_def hF hu)]) _ _ _ _).trans
      hdiv_u
  have hdiv_lhs := weilDifferentialDivisor_congr hF hex hdiff_eq
    (repartitionDualMul_mem_weilDifferentialSpace hF _ (weilDifferentialOfSeparating hF hx).2)
    (repartitionDualMul_ne_zero hF (inv_ne_zero hbne)
      (coe_weilDifferentialOfSeparating_ne_zero hF hx))
    (repartitionDualMul_mem_weilDifferentialSpace hF (algebraMap k F μ)
      (repartitionDualMul_mem_weilDifferentialSpace hF _ (weilDifferentialOfSeparating hF hu).2))
    (repartitionDualMul_ne_zero hF ((map_ne_zero _).mpr hμ0)
      (repartitionDualMul_ne_zero hF (inv_ne_zero hb'ne)
        (coe_weilDifferentialOfSeparating_ne_zero hF hu)))
  rw [hdiv_lhs]
  have hmul_div := weilDifferentialDivisor_repartitionDualMul hF hex
    (repartitionDualMul_mem_weilDifferentialSpace hF (aeval ![u, y] (pderiv 1 g'))⁻¹
      (weilDifferentialOfSeparating hF hu).2)
    (repartitionDualMul_ne_zero hF (inv_ne_zero hb'ne)
      (coe_weilDifferentialOfSeparating_ne_zero hF hu))
    (Units.mk0 (algebraMap k F μ) ((map_ne_zero _).mpr hμ0))
  have hdiv_final :
      weilDifferentialDivisor hF hex
          (repartitionDualMul_mem_weilDifferentialSpace hF (algebraMap k F μ)
            (repartitionDualMul_mem_weilDifferentialSpace hF _
              (weilDifferentialOfSeparating hF hu).2))
          (repartitionDualMul_ne_zero hF ((map_ne_zero _).mpr hμ0)
            (repartitionDualMul_ne_zero hF (inv_ne_zero hb'ne)
              (coe_weilDifferentialOfSeparating_ne_zero hF hu))) =
        ((d : ℤ) - 3) • Divisor.poles hF (Units.mk0 u hu.ne_zero) := by
    refine hmul_div.trans ?_
    rw [Divisor.principal_eq_zero_of_isAlgebraic hF (isAlgebraic_algebraMap μ), zero_add,
      hcongr_u]
  rw [hdiv_final]
  congr 1
  by_cases hy0 : y = 0
  · simp [hy0, u]
  · rw [dite_eq_right hy0]
    have hy_mem := mem_riemannRochSpace_poles_of_aeval_eq_zero hF hlead' (hX ▸ hroot')
    rw [hX_units] at hy_mem
    exact poles_eq_sup_poles_of_mem_riemannRochSpace hF (x := Units.mk0 x hx.ne_zero)
      (y := Units.mk0 y hy0) (u := Units.mk0 u hu.ne_zero) (c := c)
      (by simp [hu_def, Algebra.smul_def]) hy_mem

private lemma weilDifferentialCotrace_repartitionDualMul {k k' F F' : Type*} [Field k] [Field k']
    [Field F] [Field F'] [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F']
    [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional F F']
    [Algebra.IsSeparable F F'] [FiniteDimensional k k'] [Algebra.IsSeparable k k']
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    (f : F) (ω : ↥(weilDifferentialSpace k F)) :
    (weilDifferentialCotrace k' F' hF hF'
      ⟨repartitionDualMul hF f ω.1, repartitionDualMul_mem_weilDifferentialSpace hF f ω.2⟩).1 =
      repartitionDualMul hF' (algebraMap F F' f) (weilDifferentialCotrace k' F' hF hF' ω).1 := by
  let _ := weilDifferentialSpaceModule hF
  let _ := weilDifferentialSpaceModule hF'
  have h : (⟨repartitionDualMul hF f ω.1,
      repartitionDualMul_mem_weilDifferentialSpace hF f ω.2⟩ :
      ↥(weilDifferentialSpace k F)) = f • ω :=
    Subtype.ext (coe_weilDifferentialSpaceModule_smul hF f ω).symm
  rw [h, weilDifferentialCotrace_smul, coe_weilDifferentialSpaceModule_smul]

private lemma weilDifferentialDivisor_descent_of_constantCompositum {k k' F F' : Type*}
    [Field k] [Field k'] [Field F] [Field F'] [Algebra k k'] [Algebra k F] [Algebra k F']
    [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] [FiniteDimensional k k']
    [Algebra.IsSeparable k k'] (hc : constantCompositum F k' F' = ⊤)
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    (hex : IsIntegrallyClosedIn k F) (hex' : IsIntegrallyClosedIn k' F')
    {d : ℕ} {x y b : F} [Decidable (y = 0)] [Decidable (algebraMap F F' y = 0)]
    (hx : Transcendental k x) (hx' : Transcendental k' (algebraMap F F' x))
    [Algebra.IsSeparable k⟮x⟯ F] [Algebra.IsSeparable k'⟮algebraMap F F' x⟯ F']
    (hb : b ≠ 0)
    (hup : weilDifferentialDivisor hF' hex'
        (repartitionDualMul_mem_weilDifferentialSpace hF' (algebraMap F F' b)⁻¹
          (weilDifferentialOfSeparating hF' hx').2)
        (repartitionDualMul_ne_zero hF' (inv_ne_zero ((map_ne_zero _).mpr hb))
          (coe_weilDifferentialOfSeparating_ne_zero hF' hx')) =
      ((d : ℤ) - 3) • (Divisor.poles hF' (Units.mk0 (algebraMap F F' x) hx'.ne_zero) ⊔
        if hy' : algebraMap F F' y = 0 then 0
        else Divisor.poles hF' (Units.mk0 (algebraMap F F' y) hy'))) :
    weilDifferentialDivisor hF hex
        (repartitionDualMul_mem_weilDifferentialSpace hF b⁻¹
          (weilDifferentialOfSeparating hF hx).2)
        (repartitionDualMul_ne_zero hF (inv_ne_zero hb)
          (coe_weilDifferentialOfSeparating_ne_zero hF hx)) =
      ((d : ℤ) - 3) • (Divisor.poles hF (Units.mk0 x hx.ne_zero) ⊔
        if hy : y = 0 then 0 else Divisor.poles hF (Units.mk0 y hy)) := by
  set x' := algebraMap F F' x
  set y' := algebraMap F F' y
  let ω : ↥(weilDifferentialSpace k F) :=
    ⟨repartitionDualMul hF b⁻¹ (weilDifferentialOfSeparating hF hx).1,
      repartitionDualMul_mem_weilDifferentialSpace hF _ (weilDifferentialOfSeparating hF hx).2⟩
  have hω_ne : ω ≠ 0 := fun h0 ↦ repartitionDualMul_ne_zero hF (inv_ne_zero hb)
    (coe_weilDifferentialOfSeparating_ne_zero hF hx) (congrArg Subtype.val h0)
  have hcotr_eq : (weilDifferentialCotrace k' F' hF hF' ω).1 =
      repartitionDualMul hF' (algebraMap F F' b)⁻¹ (weilDifferentialOfSeparating hF' hx').1 := by
    rw [weilDifferentialCotrace_repartitionDualMul hF hF',
      weilDifferentialCotrace_weilDifferentialOfSeparating hc hF hx, map_inv₀]
  have hdiv_cotr := weilDifferentialDivisor_weilDifferentialCotrace hF hF' hex hex' ω hω_ne
  have hdiff0 : Divisor.different k' F' hF = 0 := (Divisor.different_eq_zero_iff k' F' hF).mpr
    (Place.differentExponent_eq_zero_of_constantCompositum_eq_top hc)
  rw [hdiff0, add_zero] at hdiv_cotr
  have hcongr_up := weilDifferentialDivisor_congr hF' hex' hcotr_eq
    (weilDifferentialCotrace k' F' hF hF' ω).2
    (by simpa [ZeroMemClass.coe_eq_zero] using hω_ne)
    (repartitionDualMul_mem_weilDifferentialSpace hF' (algebraMap F F' b)⁻¹
      (weilDifferentialOfSeparating hF' hx').2)
    (repartitionDualMul_ne_zero hF' (inv_ne_zero ((map_ne_zero _).mpr hb))
      (coe_weilDifferentialOfSeparating_ne_zero hF' hx'))
  rw [hdiv_cotr, hup] at hcongr_up
  have hcon_rhs : Divisor.conorm k' F' (Divisor.poles hF (Units.mk0 x hx.ne_zero) ⊔
        if hy : y = 0 then 0 else Divisor.poles hF (Units.mk0 y hy)) =
      Divisor.poles hF' (Units.mk0 x' hx'.ne_zero) ⊔
        if hy' : y' = 0 then 0 else Divisor.poles hF' (Units.mk0 y' hy') := by
    have hxU : Units.map (algebraMap F F' : F →* F') (Units.mk0 x hx.ne_zero) =
        Units.mk0 x' hx'.ne_zero := Units.ext rfl
    by_cases hy0 : y = 0
    · have hy'0 : y' = 0 := by simp [y', hy0]
      simp only [hy0, hy'0, ↓reduceDIte, divisor_poles_sup_zero]
      exact (Divisor.conorm_poles k' F' hF hF' (Units.mk0 x hx.ne_zero)).trans (by rw [hxU])
    · have hy'0 : y' ≠ 0 := by simpa [y'] using (map_ne_zero (algebraMap F F')).mpr hy0
      have hyU : Units.map (algebraMap F F' : F →* F') (Units.mk0 y hy0) =
          Units.mk0 y' hy'0 := Units.ext rfl
      rw [dite_eq_right hy0, dite_eq_right hy'0]
      have hcon_x := (Divisor.conorm_poles k' F' hF hF' (Units.mk0 x hx.ne_zero)).trans
        (by rw [hxU])
      have hcon_y := (Divisor.conorm_poles k' F' hF hF' (Units.mk0 y hy0)).trans (by rw [hyU])
      rw [← hcon_x, ← hcon_y]
      refine AlgebraicGeometry.WeilDivisor.ext fun P' ↦ ?_
      simp only [Divisor.coeff_conorm, AlgebraicGeometry.WeilDivisor.coeff_sup,
        Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) hc P',
        Nat.cast_one, one_mul]
  have hcongr_up' : Divisor.conorm k' F'
        (weilDifferentialDivisor hF hex
          (repartitionDualMul_mem_weilDifferentialSpace hF b⁻¹
            (weilDifferentialOfSeparating hF hx).2)
          (repartitionDualMul_ne_zero hF (inv_ne_zero hb)
            (coe_weilDifferentialOfSeparating_ne_zero hF hx))) =
      ((d : ℤ) - 3) • (Divisor.poles hF' (Units.mk0 x' hx'.ne_zero) ⊔
        if hy' : y' = 0 then 0 else Divisor.poles hF' (Units.mk0 y' hy')) := by
    convert hcongr_up
  rw [← hcon_rhs, ← map_zsmul] at hcongr_up'
  exact Divisor.conorm_injective k' F' hF' hcongr_up'

/-- **Divisor of the canonical coordinate differential on a smooth projective plane curve**:
for any smooth projective plane curve `G = 0` of degree `d` over any field `k` with affine
generators `(x, y)` (`G(x, y, 1) = 0`, `x` separating), the Weil differential
`dx / (∂g/∂Y)(x, y)` has divisor `(d - 3) ((x)_∞ ⊔ (y)_∞)`, including when `(0 : 1 : 0)` lies
on the curve and over arbitrary finite fields. -/
theorem weilDifferentialDivisor_inv_pderiv_one_of_isHomogeneous {k F K : Type*} [Field k] [Field F]
    [Algebra k F] [Field K] [IsAlgClosed K] [Algebra k K] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {G : MvPolynomial (Fin 3) k} {d : ℕ}
    (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} [Decidable (y = 0)] (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (hgen : k⟮x, y⟯ = ⊤) (h : aeval ![x, y, 1] G = 0) :
    weilDifferentialDivisor hF hex
        (repartitionDualMul_mem_weilDifferentialSpace hF
          (aeval ![x, y] (pderiv 1 (dehomogenize 2 G)))⁻¹
          (weilDifferentialOfSeparating hF hx).2)
        (repartitionDualMul_ne_zero hF
          (inv_ne_zero (pderiv_one_dehomogenize_aeval_ne_zero hG hsm hx h))
          (coe_weilDifferentialOfSeparating_ne_zero hF hx)) =
      ((d : ℤ) - 3) • (Divisor.poles hF (Units.mk0 x hx.ne_zero) ⊔
        if hy : y = 0 then 0 else Divisor.poles hF (Units.mk0 y hy)) := by
  classical
  rcases finite_or_infinite k with hk | hk
  · obtain ⟨F', k', hk', hcard, hc⟩ :=
      exists_finiteDimensional_lt_card_constantCompositum_eq_top k F (d + 1)
    have : FiniteDimensional F F' := finiteDimensional_of_constantCompositum_eq_top (k := k) hc
    have : Algebra.IsSeparable k k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
    have : Algebra.IsSeparable F F' := isSeparable_of_constantCompositum_eq_top (k := k) hc
    have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hc
    have hex' : IsIntegrallyClosedIn k' F' := hex.of_constantCompositum_eq_top hc
    let _ : Algebra k' K := (IsAlgClosed.lift : k' →ₐ[k] K).toRingHom.toAlgebra
    have : IsScalarTower k k' K :=
      .of_algebraMap_eq fun c ↦ ((IsAlgClosed.lift : k' →ₐ[k] K).commutes c).symm
    set x' := algebraMap F F' x
    set y' := algebraMap F F' y
    have hsm' : ∀ b : Fin 3 → K, b ≠ 0 → aeval b (G.map (algebraMap k k')) = 0 →
        ∃ l, aeval b (pderiv l (G.map (algebraMap k k'))) ≠ 0 := fun b hb hb0 ↦ by
      rw [aeval_map_algebraMap] at hb0
      obtain ⟨l, hl⟩ := hsm b hb hb0
      exact ⟨l, by rwa [pderiv_map, aeval_map_algebraMap]⟩
    have hx' : Transcendental k' x' :=
      ((transcendental_algebraMap_iff (algebraMap F F').injective).mpr hx).extendScalars k'
    have : Algebra.IsSeparable k'⟮x'⟯ F' := by
      have hsep := isSeparable_adjoin_image_of_constantCompositum_eq_top (k := k) (S := {x}) hc
      rwa [Set.image_singleton] at hsep
    have hgen' : k'⟮x', y'⟯ = ⊤ := by
      have := adjoin_image_eq_top_of_constantCompositum_eq_top hgen hc
      rwa [Set.image_pair] at this
    have h' : aeval ![x', y', 1] (G.map (algebraMap k k')) = 0 := by
      have hcomp : ![x', y', 1] = fun i ↦ IsScalarTower.toAlgHom k F F' (![x, y, 1] i) := by
        ext i; fin_cases i <;> simp [x', y']
      rw [aeval_map_algebraMap, hcomp, ← comp_aeval_apply, h, map_zero]
    have hup := weilDifferentialDivisor_inv_pderiv_one_of_lt_card (K := K) hF' hex'
      (hG.map (algebraMap k k')) hsm' hcard hx' hgen' h'
    have hpd_map : aeval ![x', y'] (pderiv 1 (dehomogenize 2 (G.map (algebraMap k k')))) =
        algebraMap F F' (aeval ![x, y] (pderiv 1 (dehomogenize 2 G))) := by
      have hcomp : ![x', y'] = fun i ↦ IsScalarTower.toAlgHom k F F' (![x, y] i) := by
        ext i; fin_cases i <;> simp [x', y']
      rw [← map_dehomogenize, pderiv_map, aeval_map_algebraMap, hcomp, ← comp_aeval_apply]; rfl
    have hbne := pderiv_one_dehomogenize_aeval_ne_zero hG hsm hx h
    have hbne' : algebraMap F F' (aeval ![x, y] (pderiv 1 (dehomogenize 2 G))) ≠ 0 :=
      (map_ne_zero (algebraMap F F')).mpr hbne
    have hpd_map' :=
      congrArg (fun z ↦ repartitionDualMul hF' z⁻¹ (weilDifferentialOfSeparating hF' hx').1)
        hpd_map.symm
    have hup' := (weilDifferentialDivisor_congr hF' hex' hpd_map'
      (repartitionDualMul_mem_weilDifferentialSpace hF' _
        (weilDifferentialOfSeparating hF' hx').2)
      (repartitionDualMul_ne_zero hF' (inv_ne_zero hbne')
        (coe_weilDifferentialOfSeparating_ne_zero hF' hx'))
      (repartitionDualMul_mem_weilDifferentialSpace hF' _
        (weilDifferentialOfSeparating hF' hx').2)
      (repartitionDualMul_ne_zero hF'
        (inv_ne_zero (pderiv_one_dehomogenize_aeval_ne_zero
          (hG.map (algebraMap k k')) hsm' hx' h'))
        (coe_weilDifferentialOfSeparating_ne_zero hF' hx'))).trans hup
    exact weilDifferentialDivisor_descent_of_constantCompositum hc hF hF' hex hex' hx hx' hbne hup'
  · exact weilDifferentialDivisor_inv_pderiv_one_of_lt_card hF hex hG hsm (by simp) hx hgen h

/-- Unit-coordinate form of `weilDifferentialDivisor_inv_pderiv_one_of_isHomogeneous`:
when `x, y : Fˣ`, `dx / (∂g/∂Y)(x, y)` has divisor `(d - 3) ((x)_∞ ⊔ (y)_∞)`. -/
theorem weilDifferentialDivisor_inv_pderiv_one_of_isHomogeneous_units {k F K : Type*} [Field k]
    [Field F] [Algebra k F] [Field K] [IsAlgClosed K] [Algebra k K] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {G : MvPolynomial (Fin 3) k} {d : ℕ}
    (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : Fˣ} (hx : Transcendental k (x : F)) [Algebra.IsSeparable k⟮(x : F)⟯ F]
    (hgen : k⟮(x : F), (y : F)⟯ = ⊤) (h : aeval ![(x : F), y, 1] G = 0) :
    weilDifferentialDivisor hF hex
        (repartitionDualMul_mem_weilDifferentialSpace hF
          (aeval ![(x : F), y] (pderiv 1 (dehomogenize 2 G)))⁻¹
          (weilDifferentialOfSeparating hF hx).2)
        (repartitionDualMul_ne_zero hF
          (inv_ne_zero (pderiv_one_dehomogenize_aeval_ne_zero hG hsm hx h))
          (coe_weilDifferentialOfSeparating_ne_zero hF hx)) =
      ((d : ℤ) - 3) • (Divisor.poles hF x ⊔ Divisor.poles hF y) := by
  classical
  have hdiv := weilDifferentialDivisor_inv_pderiv_one_of_isHomogeneous hF hex hG hsm hx hgen h
  simpa [y.ne_zero, Units.mk0_val] using hdiv

private lemma riemannRochSpace_canonical_eq_span_of_isHomogeneous {k F K : Type*} [Field k]
    [Field F] [Algebra k F] [Field K] [IsAlgClosed K] [Algebra k K] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {G : MvPolynomial (Fin 3) k} {d : ℕ}
    (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} [Decidable (y = 0)] (hx : Transcendental k x) (hgen : k⟮x, y⟯ = ⊤)
    (h : aeval ![x, y, 1] G = 0) :
    riemannRochSpace (((d : ℤ) - 3) • (Divisor.poles hF (Units.mk0 x hx.ne_zero) ⊔
        if hy : y = 0 then 0 else Divisor.poles hF (Units.mk0 y hy))) =
      Submodule.span k ((fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2) '' {p | p.1 + p.2 + 3 ≤ d}) := by
  by_cases hy0 : y = 0
  · subst hy0
    simp only [↓reduceDIte, divisor_poles_sup_zero]
    have hhd := pos_totalDegree_of_smooth hG hsm h
    have hg := two_mul_genus_eq_of_isHomogeneous hG hsm hx hgen h
    have hli : LinearIndepOn k (fun p : ℕ × ℕ ↦ x ^ p.1 * (0 : F) ^ p.2)
        {p | p.1 + p.2 + 3 ≤ d} :=
      (linearIndepOn_pow_mul_pow_of_isHomogeneous hG hsm hx h).mono fun p hp ↦ by
        simp only [Set.mem_ofPred_eq] at hp ⊢; omega
    have hclass : (Place.orderSystem hF).divisorClass
        (((d : ℤ) - 3) • Divisor.poles hF (Units.mk0 x hx.ne_zero)) = canonicalClass hF hex := by
      have htop : k⟮x⟯ = ⊤ := eq_top_iff.mpr <| hgen ▸ IntermediateField.adjoin_le_iff.mpr <| by
        rintro z (rfl | rfl)
        · exact IntermediateField.mem_adjoin_simple_self _ _
        · exact zero_mem _
      have : Algebra.IsSeparable k⟮x⟯ F := ⟨fun a ↦ by
        have ha : a = algebraMap k⟮x⟯ F ⟨a, htop ▸ IntermediateField.mem_top⟩ := rfl
        rw [ha]; exact isSeparable_algebraMap (⟨a, htop ▸ IntermediateField.mem_top⟩ : k⟮x⟯)⟩
      have hdiv := weilDifferentialDivisor_inv_pderiv_one_of_isHomogeneous hF hex hG hsm hx hgen h
      simp only [↓reduceDIte, divisor_poles_sup_zero] at hdiv
      rw [← hdiv]; exact divisorClass_weilDifferentialDivisor hF hex _ _
    refine riemannRochSpace_eq_span_pow_mul_pow_of_divisorClass_eq_canonicalClass hF hex hclass
      hli hhd hg (Submodule.span_le.mpr ?_)
    rintro _ ⟨p, hp, rfl⟩
    simp only [Set.mem_ofPred_eq] at hp
    rcases Nat.eq_zero_or_pos p.2 with hp2 | hp2
    · change x ^ p.1 * (0 : F) ^ p.2 ∈ riemannRochSpace _
      rw [hp2, pow_zero, mul_one]
      exact pow_mem_riemannRochSpace_zsmul_poles_of_le hF _ (by omega)
    · change x ^ p.1 * (0 : F) ^ p.2 ∈ riemannRochSpace _
      rw [zero_pow hp2.ne', mul_zero]; exact zero_mem _
  · rw [dite_eq_right_of_eq_false (eq_false hy0)]
    exact riemannRochSpace_sub_three_zsmul_sup_poles_eq_span_of_isHomogeneous hF hG hsm
      (x := Units.mk0 x hx.ne_zero) (y := Units.mk0 y hy0) hx hgen h

/-- **Regular Weil differentials of a smooth projective plane curve**: for any smooth projective
plane curve `G = 0` of degree `d` over any field `k` with affine generators `(x, y)`
(`G(x, y, 1) = 0`, `x` separating), the global regular differentials `Ω_F(0)` are spanned over
`k` by `x^i y^j dx / (∂g/∂Y)(x, y)` for `i + j + 3 ≤ d`. -/
theorem weilDifferentialFiltration_zero_eq_span_of_isHomogeneous {k F K : Type*} [Field k] [Field F]
    [Algebra k F] [Field K] [IsAlgClosed K] [Algebra k K] (hF : IsFunctionField k F)
    {G : MvPolynomial (Fin 3) k} {d : ℕ} (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (hgen : k⟮x, y⟯ = ⊤)
    (h : aeval ![x, y, 1] G = 0) :
    weilDifferentialFiltration (0 : Divisor k F) =
      Submodule.span k ((fun p : ℕ × ℕ ↦ repartitionDualMul hF
          (x ^ p.1 * y ^ p.2 / aeval ![x, y] (pderiv 1 (dehomogenize 2 G)))
          (weilDifferentialOfSeparating hF hx).1) '' {p | p.1 + p.2 + 3 ≤ d}) := by
  classical
  have hex := isIntegrallyClosedIn_of_isHomogeneous hG hsm hx hgen h
  have hbne := pderiv_one_dehomogenize_aeval_ne_zero hG hsm hx h
  have hω_ne := repartitionDualMul_ne_zero hF (inv_ne_zero hbne)
    (coe_weilDifferentialOfSeparating_ne_zero hF hx)
  have hW := isGreatest_weilDifferentialDivisor hF hex
    (repartitionDualMul_mem_weilDifferentialSpace hF _ (weilDifferentialOfSeparating hF hx).2)
    hω_ne
  rw [weilDifferentialDivisor_inv_pderiv_one_of_isHomogeneous hF hex hG hsm hx hgen h] at hW
  rw [← map_riemannRochSpace_repartitionDualMulRight hF hex hW 0, sub_zero,
    riemannRochSpace_canonical_eq_span_of_isHomogeneous hF hex hG hsm hx hgen h,
    Submodule.map_span, Set.image_image]
  simp_rw [repartitionDualMulRight_apply, repartitionDualMul_repartitionDualMul, div_eq_mul_inv]

/-- For a smooth projective plane curve of degree `d < 3` (a line or conic), there are no
nonzero global regular differentials (`Ω_F(0) = ⊥`). -/
theorem weilDifferentialFiltration_zero_eq_bot_of_lt_three {k F K : Type*} [Field k] [Field F]
    [Algebra k F] [Field K] [IsAlgClosed K] [Algebra k K] (hF : IsFunctionField k F)
    {G : MvPolynomial (Fin 3) k} {d : ℕ} (hG : G.IsHomogeneous d) (hd : d < 3)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (hgen : k⟮x, y⟯ = ⊤)
    (h : aeval ![x, y, 1] G = 0) :
    weilDifferentialFiltration (0 : Divisor k F) = ⊥ := by
  rw [weilDifferentialFiltration_zero_eq_span_of_isHomogeneous hF hG hsm hx hgen h]
  have hempty : {p : ℕ × ℕ | p.1 + p.2 + 3 ≤ d} = ∅ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
  rw [hempty, Set.image_empty, Submodule.span_empty]

private lemma regularDifferential_mem_filtration {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [IsAlgClosed K] [Algebra k K] (hF : IsFunctionField k F)
    {G : MvPolynomial (Fin 3) k} {d : ℕ} (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (hgen : k⟮x, y⟯ = ⊤)
    (h : aeval ![x, y, 1] G = 0) (p : { p : ℕ × ℕ // p.1 + p.2 + 3 ≤ d }) :
    repartitionDualMul hF
        (x ^ p.1.1 * y ^ p.1.2 / aeval ![x, y] (pderiv 1 (dehomogenize 2 G)))
        (weilDifferentialOfSeparating hF hx).1 ∈
      weilDifferentialFiltration (0 : Divisor k F) := by
  rw [weilDifferentialFiltration_zero_eq_span_of_isHomogeneous hF hG hsm hx hgen h]
  exact Submodule.subset_span ⟨p.1, p.2, rfl⟩

private lemma regularDifferential_linearIndependent {k F K : Type*} [Field k] [Field F]
    [Algebra k F] [Field K] [IsAlgClosed K] [Algebra k K] (hF : IsFunctionField k F)
    {G : MvPolynomial (Fin 3) k} {d : ℕ} (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (hgen : k⟮x, y⟯ = ⊤)
    (h : aeval ![x, y, 1] G = 0) :
    LinearIndependent k (fun p : { p : ℕ × ℕ // p.1 + p.2 + 3 ≤ d } ↦
      (⟨_, regularDifferential_mem_filtration hF hG hsm hx hgen h p⟩ :
        ↥(weilDifferentialFiltration (0 : Divisor k F)))) := by
  have hbne := pderiv_one_dehomogenize_aeval_ne_zero hG hsm hx h
  have hω₀_ne := repartitionDualMul_ne_zero hF (inv_ne_zero hbne)
    (coe_weilDifferentialOfSeparating_ne_zero hF hx)
  have hli_on : LinearIndepOn k (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2) {p | p.1 + p.2 + 3 ≤ d} :=
    (linearIndepOn_pow_mul_pow_of_isHomogeneous hG hsm hx h).mono fun p hp ↦ by
      simp only [Set.mem_ofPred_eq] at hp ⊢; omega
  have hli_map := (hli_on.comp (fun p : { p : ℕ × ℕ // p.1 + p.2 + 3 ≤ d } ↦ ⟨p.1, p.2⟩)
      (fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h))).map'
    (repartitionDualMulRight hF (repartitionDualMul hF
      (aeval ![x, y] (pderiv 1 (dehomogenize 2 G)))⁻¹ (weilDifferentialOfSeparating hF hx).1))
    (LinearMap.ker_eq_bot.mpr (repartitionDualMulRight_injective hF hω₀_ne))
  have hfun : (repartitionDualMulRight hF (repartitionDualMul hF
        (aeval ![x, y] (pderiv 1 (dehomogenize 2 G)))⁻¹ (weilDifferentialOfSeparating hF hx).1)) ∘
      (fun p : { p : ℕ × ℕ // p.1 + p.2 + 3 ≤ d } ↦ x ^ p.1.1 * y ^ p.1.2) =
      (weilDifferentialFiltration (0 : Divisor k F)).subtype ∘
        (fun p : { p : ℕ × ℕ // p.1 + p.2 + 3 ≤ d } ↦
          (⟨_, regularDifferential_mem_filtration hF hG hsm hx hgen h p⟩ :
            ↥(weilDifferentialFiltration (0 : Divisor k F)))) := by
    ext p; simp [div_eq_mul_inv]
  change LinearIndependent k
    ((repartitionDualMulRight hF (repartitionDualMul hF
      (aeval ![x, y] (pderiv 1 (dehomogenize 2 G)))⁻¹ (weilDifferentialOfSeparating hF hx).1)) ∘
      (fun p : { p : ℕ × ℕ // p.1 + p.2 + 3 ≤ d } ↦ x ^ p.1.1 * y ^ p.1.2)) at hli_map
  rw [hfun] at hli_map
  exact LinearIndependent.of_comp (weilDifferentialFiltration (0 : Divisor k F)).subtype hli_map

private lemma regularDifferential_span_eq_top {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [IsAlgClosed K] [Algebra k K] (hF : IsFunctionField k F)
    {G : MvPolynomial (Fin 3) k} {d : ℕ} (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (hgen : k⟮x, y⟯ = ⊤)
    (h : aeval ![x, y, 1] G = 0) :
    ⊤ ≤ Submodule.span k (Set.range fun p : { p : ℕ × ℕ // p.1 + p.2 + 3 ≤ d } ↦
      (⟨_, regularDifferential_mem_filtration hF hG hsm hx hgen h p⟩ :
        ↥(weilDifferentialFiltration (0 : Divisor k F)))) := by
  intro ω _
  have hω : (ω : Module.Dual k ↥(repartitionSpace k F)) ∈
      Submodule.span k ((fun p : ℕ × ℕ ↦ repartitionDualMul hF
          (x ^ p.1 * y ^ p.2 / aeval ![x, y] (pderiv 1 (dehomogenize 2 G)))
          (weilDifferentialOfSeparating hF hx).1) '' {p | p.1 + p.2 + 3 ≤ d}) := by
    rw [← weilDifferentialFiltration_zero_eq_span_of_isHomogeneous hF hG hsm hx hgen h]; exact ω.2
  have hmem : (ω : Module.Dual k ↥(repartitionSpace k F)) ∈
      (Submodule.span k (Set.range fun p : { p : ℕ × ℕ // p.1 + p.2 + 3 ≤ d } ↦
        (⟨_, regularDifferential_mem_filtration hF hG hsm hx hgen h p⟩ :
          ↥(weilDifferentialFiltration (0 : Divisor k F))))).map
        (weilDifferentialFiltration (0 : Divisor k F)).subtype := by
    rw [Submodule.map_span, ← Set.range_comp]; convert hω using 2; ext η; simp
  obtain ⟨η, hη, hηeq⟩ := Submodule.mem_map.mp hmem
  rwa [← Subtype.ext hηeq]

/-- **Canonical `k`-basis of regular differentials of a smooth projective plane curve**:
for a smooth projective plane curve `G = 0` of degree `d` over any field `k` with affine
generators `(x, y)` (`G(x, y, 1) = 0`, `x` separating), the differentials
`x^i y^j dx / (∂g/∂Y)(x, y)` (`i + j + 3 ≤ d`) form a `k`-basis of `Ω_F(0)`. -/
def regularDifferentialBasisOfIsHomogeneous {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [IsAlgClosed K] [Algebra k K] (hF : IsFunctionField k F)
    {G : MvPolynomial (Fin 3) k} {d : ℕ} (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (hgen : k⟮x, y⟯ = ⊤)
    (h : aeval ![x, y, 1] G = 0) :
    Basis { p : ℕ × ℕ // p.1 + p.2 + 3 ≤ d } k ↥(weilDifferentialFiltration (0 : Divisor k F)) :=
  Basis.mk (regularDifferential_linearIndependent hF hG hsm hx hgen h)
    (regularDifferential_span_eq_top hF hG hsm hx hgen h)

/-- Evaluation formula for the canonical basis `regularDifferentialBasisOfIsHomogeneous`. -/
@[simp]
theorem regularDifferentialBasisOfIsHomogeneous_apply {k F K : Type*} [Field k] [Field F]
    [Algebra k F] [Field K] [IsAlgClosed K] [Algebra k K] (hF : IsFunctionField k F)
    {G : MvPolynomial (Fin 3) k} {d : ℕ} (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (hgen : k⟮x, y⟯ = ⊤)
    (h : aeval ![x, y, 1] G = 0) (p : { p : ℕ × ℕ // p.1 + p.2 + 3 ≤ d }) :
    (regularDifferentialBasisOfIsHomogeneous hF hG hsm hx hgen h p :
        Module.Dual k ↥(repartitionSpace k F)) =
      repartitionDualMul hF
        (x ^ p.1.1 * y ^ p.1.2 / aeval ![x, y] (pderiv 1 (dehomogenize 2 G)))
        (weilDifferentialOfSeparating hF hx).1 :=
  congrArg Subtype.val (Basis.mk_apply _ _ p)

/-- **Adjoint polynomial description of regular differentials on a smooth projective plane
curve**: for `3 ≤ d`, a linear form on repartitions belongs to `Ω_F(0)` if and only if it equals
`h(x, y) dx / (∂g/∂Y)(x, y)` for some bivariate polynomial `h ∈ k[X, Y]` of total degree at most
`d - 3`. -/
theorem mem_weilDifferentialFiltration_zero_iff_exists_totalDegree_le_of_isHomogeneous
    {k F K : Type*} [Field k] [Field F] [Algebra k F] [Field K] [IsAlgClosed K] [Algebra k K]
    (hF : IsFunctionField k F) {G : MvPolynomial (Fin 3) k} {d : ℕ} (hG : G.IsHomogeneous d)
    (hd : 3 ≤ d)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (hgen : k⟮x, y⟯ = ⊤)
    (h : aeval ![x, y, 1] G = 0) (ω : Module.Dual k ↥(repartitionSpace k F)) :
    ω ∈ weilDifferentialFiltration (0 : Divisor k F) ↔
      ∃ h₀ : MvPolynomial (Fin 2) k, h₀.totalDegree + 3 ≤ d ∧
        ω = repartitionDualMul hF
          (aeval ![x, y] h₀ / aeval ![x, y] (pderiv 1 (dehomogenize 2 G)))
          (weilDifferentialOfSeparating hF hx).1 := by
  classical
  rw [weilDifferentialFiltration_zero_eq_span_of_isHomogeneous hF hG hsm hx hgen h]
  constructor
  · intro hω
    induction hω using Submodule.span_induction with
    | mem _ hp =>
      obtain ⟨p, hp, rfl⟩ := hp
      refine ⟨X 0 ^ p.1 * X 1 ^ p.2, ?_, by simp⟩
      have hdeg : (X 0 ^ p.1 * X 1 ^ p.2 : MvPolynomial (Fin 2) k).totalDegree ≤ p.1 + p.2 :=
        (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow])
      simp only [Set.mem_ofPred_eq] at hp; omega
    | zero => exact ⟨0, by simpa using hd, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨h₁, hd₁, rfl⟩ := ih₁
      obtain ⟨h₂, hd₂, rfl⟩ := ih₂
      refine ⟨h₁ + h₂, by have := MvPolynomial.totalDegree_add h₁ h₂; omega, ?_⟩
      simp [map_add, add_div]
    | smul c _ _ ih =>
      obtain ⟨h₁, hd₁, rfl⟩ := ih
      refine ⟨C c * h₁, ?_, ?_⟩
      · have hdeg := MvPolynomial.totalDegree_mul (C c) h₁
        rw [MvPolynomial.totalDegree_C, zero_add] at hdeg; omega
      · simp only [map_mul, aeval_C, ← Algebra.smul_def, smul_div_assoc, map_smul,
          LinearMap.smul_apply]
  · rintro ⟨h₀, hd₀, rfl⟩
    rw [MvPolynomial.aeval_fin_two_eq_sum h₀, div_eq_mul_inv]
    have hsum : (∑ s ∈ h₀.support, algebraMap k F (h₀.coeff s) * (x ^ s 0 * y ^ s 1)) *
          (aeval ![x, y] (pderiv 1 (dehomogenize 2 G)))⁻¹ =
        ∑ s ∈ h₀.support, algebraMap k F (h₀.coeff s) * (x ^ s 0 * y ^ s 1) *
          (aeval ![x, y] (pderiv 1 (dehomogenize 2 G)))⁻¹ :=
      Finset.sum_mul h₀.support
        (fun s ↦ algebraMap k F (h₀.coeff s) * (x ^ s 0 * y ^ s 1))
        (aeval ![x, y] (pderiv 1 (dehomogenize 2 G)))⁻¹
    rw [hsum, ← repartitionDualMulRight_apply, map_sum]
    simp_rw [repartitionDualMulRight_apply]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hsdeg : s 0 + s 1 + 3 ≤ d := by
      have hle := MvPolynomial.add_le_totalDegree_of_mem_support hs; omega
    have heq : repartitionDualMul hF
          (algebraMap k F (h₀.coeff s) * (x ^ s 0 * y ^ s 1) *
            (aeval ![x, y] (pderiv 1 (dehomogenize 2 G)))⁻¹)
          (weilDifferentialOfSeparating hF hx).1 =
        h₀.coeff s • repartitionDualMul hF
          (x ^ s 0 * y ^ s 1 * (aeval ![x, y] (pderiv 1 (dehomogenize 2 G)))⁻¹)
          (weilDifferentialOfSeparating hF hx).1 := by
      rw [← Algebra.smul_def, smul_mul_assoc, map_smul, LinearMap.smul_apply]
    rw [heq]
    exact Submodule.smul_mem _ (h₀.coeff s)
      (Submodule.subset_span ⟨(s 0, s 1), hsdeg, by simp [div_eq_mul_inv]⟩)

end SmoothProjective

end AlgebraicGeometry.PlaneCurve
