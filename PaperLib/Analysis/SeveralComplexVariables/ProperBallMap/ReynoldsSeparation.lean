/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.ProperBallMap.Basic
public import Mathlib.Topology.Maps.Proper.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Polynomial Orbit Separation and Maximum-Principle Proper Ball Map Assembly

For any finite unitary subgroup `G₀ ≤ Matrix.unitaryGroup (Fin n) ℂ`, this module proves:

1. **Finite-subspace avoidance for unitary ball orbits**
   (`PaperLib.ProperBallMap.mem_of_forall_ball_exists_unitaryLinearIsometryEquiv_eq`): if `U`
   agrees at each point `z ∈ Metric.ball 0 1` with some element `V_z ∈ G₀`, then `U ∈ G₀` (via
   affine-line pigeonhole over `ℂ`).
2. **Vandermonde–orbit polynomial separation**
   (`PaperLib.ProperBallMap.exists_reynolds_orbit_separating_polyMap`): there exist `K ≥ 1`,
   polynomials `q : Fin K → MvPolynomial (Fin n) ℂ`, and the associated polynomial map
   `P : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin K)` with `P 0 = 0`, `Differentiable ℂ P`,
   `‖P z‖ ≤ 1 / 2` on `Metric.closedBall 0 1`, and exact orbit fibers
   `P z = P w ↔ ∃ U ∈ G₀, w = unitaryLinearIsometryEquiv U z`.
3. **Orthogonal direct-sum proper ball map assembly**
   (`PaperLib.ProperBallMap.euclideanDirectSum`,
   `PaperLib.ProperBallMap.properBallMap_of_orbitSeparating_and_boundaryModulus`): combining an
   orbit-separating map `P` with a `G₀`-invariant ball-algebra map `h` attaining boundary modulus
   `√(1 - ‖P ζ‖²)` on `Metric.sphere 0 1` produces a proper holomorphic ball map `f = P ⊕ h`
   continuous on `Metric.closedBall 0 1` whose exact unitary invariant subgroup is `G₀`.

## Main definitions

* `PaperLib.ProperBallMap.euclideanDirectSum`: orthogonal `L²` direct sum
  `EuclideanSpace ℂ (Fin K) → EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin (K + M))`.

## Main results

* `PaperLib.ProperBallMap.mem_of_forall_ball_exists_unitaryLinearIsometryEquiv_eq`:
  finite-subspace pigeonhole faithfulness of finite unitary orbits on `Metric.ball 0 1`.
* `PaperLib.ProperBallMap.exists_reynolds_orbit_separating_polyMap`: explicit Vandermonde–orbit
  polynomial map separating `G₀`-orbits on `EuclideanSpace ℂ (Fin n)` with closed-ball norm at
  most `1 / 2`.
* `PaperLib.ProperBallMap.properBallMap_of_orbitSeparating_and_boundaryModulus`: maximum-principle
  and properness assembly for `f(z) = euclideanDirectSum (P z) (h z)`.
-/

public section

open Filter Function Metric Set
open scoped Matrix

namespace PaperLib.ProperBallMap

/-! ### 1. Finite-subspace avoidance and ball faithfulness of unitary orbits -/

section FiniteSubspacePigeonhole

private lemma exists_mem_eq_top_of_iUnion_eq_univ {E : Type*} [AddCommGroup E] [Module ℂ E]
    {S : Finset (Submodule ℂ E)} (hne : S.Nonempty) (hcov : ∀ v : E, ∃ W ∈ S, v ∈ W) :
    ∃ W ∈ S, W = ⊤ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | @insert W₀ T hW₀ ih =>
    by_cases hT : T.Nonempty
    · by_cases hW₀_top : W₀ = ⊤
      · exact ⟨W₀, Finset.mem_insert_self W₀ T, hW₀_top⟩
      · by_cases hcovT : ∀ v : E, ∃ W ∈ T, v ∈ W
        · obtain ⟨W, hWT, hW_top⟩ := ih hT hcovT
          exact ⟨W, Finset.mem_insert_of_mem hWT, hW_top⟩
        · push Not at hcovT
          obtain ⟨y, hy⟩ := hcovT
          have hx_ex : ∃ x : E, x ∉ W₀ := by
            by_contra! hall
            exact hW₀_top (Submodule.eq_top_iff'.mpr hall)
          obtain ⟨x, hx⟩ := hx_ex
          let linePt : Fin (T.card + 2) → E := fun k ↦ y + (k.1 : ℂ) • x
          have hmem : ∀ k : Fin (T.card + 2), ∃ W : ↥(insert W₀ T), linePt k ∈ W.1 := fun k ↦ by
            obtain ⟨W, hW, hkW⟩ := hcov (linePt k)
            exact ⟨⟨W, hW⟩, hkW⟩
          choose g hg using hmem
          have hcard : Fintype.card ↥(insert W₀ T) < Fintype.card (Fin (T.card + 2)) := by
            rw [Fintype.card_coe, Finset.card_insert_of_notMem hW₀, Fintype.card_fin]
            omega
          obtain ⟨k₁, k₂, hne_k, hgk⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
          let W : Submodule ℂ E := (g k₁).1
          have hW_mem : W ∈ insert W₀ T := (g k₁).2
          have hk₁W : y + (k₁.1 : ℂ) • x ∈ W := hg k₁
          have hk₂W : y + (k₂.1 : ℂ) • x ∈ W := by
            have hW₂ : (g k₂).1 = W := congrArg Subtype.val hgk.symm
            rw [← hW₂]
            exact hg k₂
          have hdiff : ((k₁.1 : ℂ) - (k₂.1 : ℂ)) • x ∈ W := by
            have hsub := W.sub_mem hk₁W hk₂W
            have heq : (y + (k₁.1 : ℂ) • x) - (y + (k₂.1 : ℂ) • x) =
                ((k₁.1 : ℂ) - (k₂.1 : ℂ)) • x := by
              rw [sub_smul]
              abel
            rwa [heq] at hsub
          have hscalar_ne : (k₁.1 : ℂ) - (k₂.1 : ℂ) ≠ 0 := by
            intro h0
            apply hne_k
            exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp h0))
          have hxW : x ∈ W := by
            simpa [smul_smul, inv_mul_cancel₀ hscalar_ne] using
              W.smul_mem ((k₁.1 : ℂ) - (k₂.1 : ℂ))⁻¹ hdiff
          rcases Finset.mem_insert.mp hW_mem with hWW₀ | hWT
          · rw [hWW₀] at hxW
            exact False.elim (hx hxW)
          · have hyW : y ∈ W := by
              have hsub := W.sub_mem hk₁W (W.smul_mem (k₁.1 : ℂ) hxW)
              simpa using hsub
            exact False.elim (hy W hWT hyW)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT] at hcov ⊢
      refine ⟨W₀, Finset.mem_singleton_self W₀, Submodule.eq_top_iff'.mpr fun v ↦ ?_⟩
      obtain ⟨W, hW, hvW⟩ := hcov v
      rwa [Finset.mem_singleton.mp hW] at hvW

/-- If `G₀ ≤ Matrix.unitaryGroup (Fin n) ℂ` is finite and `U` agrees at every point of
`Metric.ball 0 1` with some element of `G₀`, then `U ∈ G₀`. -/
theorem mem_of_forall_ball_exists_unitaryLinearIsometryEquiv_eq {n : ℕ}
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    (hG₀ : (G₀ : Set (Matrix.unitaryGroup (Fin n) ℂ)).Finite)
    {U : Matrix.unitaryGroup (Fin n) ℂ}
    (hU : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∃ V ∈ G₀, unitaryLinearIsometryEquiv U z = unitaryLinearIsometryEquiv V z) :
    U ∈ G₀ := by
  classical
  have hall : ∀ z : EuclideanSpace ℂ (Fin n),
      ∃ V ∈ G₀, unitaryLinearIsometryEquiv U z = unitaryLinearIsometryEquiv V z := fun z ↦ by
    let r : ℝ := ‖z‖ + 1
    have hr_pos : 0 < r := by positivity
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    let w : EuclideanSpace ℂ (Fin n) := ((r : ℂ)⁻¹) • z
    have hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        inv_mul_lt_iff₀ hr_pos, mul_one]
      linarith
    obtain ⟨V, hV, hVw⟩ := hU w hw
    refine ⟨V, hV, ?_⟩
    have hsmul := congrArg ((r : ℂ) • ·) hVw
    simpa [w, map_smul, smul_smul, mul_inv_cancel₀ hr_ne] using hsmul
  let F : Finset (Matrix.unitaryGroup (Fin n) ℂ) := hG₀.toFinset
  have hF_nonempty : F.Nonempty := ⟨1, hG₀.mem_toFinset.mpr G₀.one_mem⟩
  let kerOf : Matrix.unitaryGroup (Fin n) ℂ → Submodule ℂ (EuclideanSpace ℂ (Fin n)) := fun V ↦
    LinearMap.ker ((unitaryLinearIsometryEquiv U).toLinearMap -
      (unitaryLinearIsometryEquiv V).toLinearMap)
  have hS_nonempty : (F.image kerOf).Nonempty := hF_nonempty.image kerOf
  have hcov : ∀ z : EuclideanSpace ℂ (Fin n), ∃ W ∈ F.image kerOf, z ∈ W := fun z ↦ by
    obtain ⟨V, hV, hUVz⟩ := hall z
    refine ⟨kerOf V, Finset.mem_image_of_mem kerOf (hG₀.mem_toFinset.mpr hV), ?_⟩
    simp [kerOf, LinearMap.mem_ker, hUVz]
  obtain ⟨_, hW_mem, hW_top⟩ := exists_mem_eq_top_of_iUnion_eq_univ hS_nonempty hcov
  obtain ⟨V, hVF, hker_eq⟩ := Finset.mem_image.mp hW_mem
  have hUV : U = V := by
    apply unitaryLinearIsometryEquiv_injective
    ext z i
    have hz : z ∈ kerOf V := by
      rw [hker_eq, hW_top]
      trivial
    have heq : unitaryLinearIsometryEquiv U z = unitaryLinearIsometryEquiv V z := by
      simpa [kerOf, LinearMap.mem_ker, sub_eq_zero] using hz
    exact congrArg (fun w ↦ w i) heq
  exact hUV ▸ hG₀.mem_toFinset.mp hVF

end FiniteSubspacePigeonhole

/-! ### 2. Vandermonde–orbit polynomial separation -/

section OrbitSeparatingPolynomials

private def vandermondeForm {n : ℕ} (r : ℕ) (x : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑ i : Fin n, ((r : ℂ) ^ (i : ℕ)) * x i

private lemma vandermondeForm_zero {n : ℕ} (r : ℕ) :
    vandermondeForm r (0 : EuclideanSpace ℂ (Fin n)) = 0 := by
  simp [vandermondeForm]

private lemma vandermondeForm_sub {n : ℕ} (r : ℕ) (x y : EuclideanSpace ℂ (Fin n)) :
    vandermondeForm r (x - y) = vandermondeForm r x - vandermondeForm r y := by
  simp [vandermondeForm, mul_sub, Finset.sum_sub_distrib]

/-- **Vandermonde–orbit polynomial separation**: for any `n : ℕ` and any finite unitary subgroup
`G₀ ≤ Matrix.unitaryGroup (Fin n) ℂ`, there exist `K ≥ 1`, multivariate polynomials
`q : Fin K → MvPolynomial (Fin n) ℂ`, and the associated polynomial map
`P : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin K)` such that `P 0 = 0`,
`Differentiable ℂ P`, `‖P z‖ ≤ 1 / 2` on `Metric.closedBall 0 1`, and `P z = P w` if and only if
`w` lies in the `G₀`-orbit of `z`. -/
theorem exists_reynolds_orbit_separating_polyMap (n : ℕ)
    (G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hG₀ : (G₀ : Set (Matrix.unitaryGroup (Fin n) ℂ)).Finite) :
    ∃ (K : ℕ) (q : Fin K → MvPolynomial (Fin n) ℂ)
      (P : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin K)),
      1 ≤ K ∧
      (∀ z j, P z j = MvPolynomial.eval (fun i ↦ z i) (q j)) ∧
      P 0 = 0 ∧
      Differentiable ℂ P ∧
      (∀ z ∈ Metric.closedBall 0 1, ‖P z‖ ≤ 1 / 2) ∧
      (∀ z w : EuclideanSpace ℂ (Fin n),
        P z = P w ↔ ∃ U ∈ G₀, w = unitaryLinearIsometryEquiv U z) := by
  classical
  let F : Finset (Matrix.unitaryGroup (Fin n) ℂ) := hG₀.toFinset
  have h1F : (1 : Matrix.unitaryGroup (Fin n) ℂ) ∈ F := hG₀.mem_toFinset.mpr G₀.one_mem
  have hF_nonempty : F.Nonempty := ⟨1, h1F⟩
  let m : ℕ := F.card
  have hm : 1 ≤ m := Finset.card_pos.mpr hF_nonempty
  let R : ℕ := n * m + 1
  have hR : 1 ≤ R := Nat.le_add_left 1 (n * m)
  let K : ℕ := R * m
  have hK : 1 ≤ K := Nat.mul_le_mul hR hm
  let eIdx : Fin K ≃ Fin R × Fin m := finProdFinEquiv.symm
  let linPoly : Fin R → Matrix.unitaryGroup (Fin n) ℂ → MvPolynomial (Fin n) ℂ := fun r U ↦
    ∑ i : Fin n, MvPolynomial.C ((r.1 : ℂ) ^ (i : ℕ)) *
      (∑ s : Fin n, MvPolynomial.C (U.1 i s) * MvPolynomial.X s)
  have heval_linPoly : ∀ (r : Fin R) (U : Matrix.unitaryGroup (Fin n) ℂ)
      (z : EuclideanSpace ℂ (Fin n)),
      MvPolynomial.eval (fun s ↦ z s) (linPoly r U) =
        vandermondeForm r.1 (unitaryLinearIsometryEquiv U z) := fun r U z ↦ by
    simp [linPoly, vandermondeForm, unitaryLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct]
  let orbitUniPoly : Fin R → Polynomial (MvPolynomial (Fin n) ℂ) := fun r ↦
    ∏ U ∈ F, (Polynomial.X - Polynomial.C (linPoly r U))
  let orbitEvalPoly : Fin R → EuclideanSpace ℂ (Fin n) → Polynomial ℂ := fun r z ↦
    ∏ U ∈ F, (Polynomial.X - Polynomial.C (vandermondeForm r.1 (unitaryLinearIsometryEquiv U z)))
  let q₀ : Fin K → MvPolynomial (Fin n) ℂ := fun j ↦
    (orbitUniPoly (eIdx j).1).coeff (eIdx j).2.1
  have heval_q₀ : ∀ (z : EuclideanSpace ℂ (Fin n)) (j : Fin K),
      MvPolynomial.eval (fun s ↦ z s) (q₀ j) =
        (orbitEvalPoly (eIdx j).1 z).coeff (eIdx j).2.1 := fun z j ↦ by
    have hmap : (orbitUniPoly (eIdx j).1).map (MvPolynomial.eval (fun s ↦ z s)) =
        orbitEvalPoly (eIdx j).1 z := by
      simp [orbitUniPoly, orbitEvalPoly, Polynomial.map_prod, heval_linPoly]
    rw [← hmap, Polynomial.coeff_map]
  have hmonic : ∀ (r : Fin R) (z : EuclideanSpace ℂ (Fin n)), (orbitEvalPoly r z).Monic :=
    fun r z ↦ Polynomial.monic_prod_of_monic F _ fun U _ ↦ Polynomial.monic_X_sub_C _
  have hdeg : ∀ (r : Fin R) (z : EuclideanSpace ℂ (Fin n)),
      (orbitEvalPoly r z).natDegree = m := fun r z ↦ by
    rw [Polynomial.natDegree_prod_of_monic F _ (fun U _ ↦ Polynomial.monic_X_sub_C _)]
    simp [m]
  let P₀ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin K) := fun z ↦
    WithLp.toLp 2 (fun j ↦ MvPolynomial.eval (fun s ↦ z s) (q₀ j))
  have hP₀_zero : P₀ 0 = 0 := by
    ext j
    change MvPolynomial.eval _ (q₀ j) = 0
    rw [heval_q₀]
    have h0poly : orbitEvalPoly (eIdx j).1 0 = Polynomial.X ^ m := by
      simp [orbitEvalPoly, vandermondeForm_zero, m]
    rw [h0poly]
    simp [Polynomial.coeff_X_pow, ne_of_lt (eIdx j).2.2]
  have hP₀_diff : Differentiable ℂ P₀ :=
    (differentiable_piLp 2).mpr fun j ↦ differentiable_eval_mvPolynomial (q₀ j)
  have hP₀_sep : ∀ z w : EuclideanSpace ℂ (Fin n),
      P₀ z = P₀ w ↔ ∃ U ∈ G₀, w = unitaryLinearIsometryEquiv U z := by
    intro z w
    constructor
    · intro hPzw
      by_contra! hnotOrb
      have hcoeff_eq : ∀ (r : Fin R) (k : Fin m),
          (orbitEvalPoly r z).coeff k.1 = (orbitEvalPoly r w).coeff k.1 := fun r k ↦ by
        let j : Fin K := eIdx.symm (r, k)
        have hj : eIdx j = (r, k) := eIdx.apply_symm_apply (r, k)
        have h := congrArg (fun v : EuclideanSpace ℂ (Fin K) ↦ v j) hPzw
        change MvPolynomial.eval _ (q₀ j) = MvPolynomial.eval _ (q₀ j) at h
        rw [heval_q₀ z j, heval_q₀ w j, hj] at h
        exact h
      have hpoly_eq : ∀ r : Fin R, orbitEvalPoly r z = orbitEvalPoly r w := fun r ↦ by
        ext d
        rcases lt_trichotomy d m with hlt | hdm | hgt
        · exact hcoeff_eq r ⟨d, hlt⟩
        · have hz1 : (orbitEvalPoly r z).coeff d = 1 := by
            rw [hdm, ← hdeg r z]
            exact (hmonic r z).coeff_natDegree
          have hw1 : (orbitEvalPoly r w).coeff d = 1 := by
            rw [hdm, ← hdeg r w]
            exact (hmonic r w).coeff_natDegree
          exact hz1.trans hw1.symm
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg r z).symm ▸ hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg r w).symm ▸ hgt)]
      let diffPoly : Matrix.unitaryGroup (Fin n) ℂ → Polynomial ℂ := fun U ↦
        ∑ i : Fin n, Polynomial.C ((w - unitaryLinearIsometryEquiv U z) i) *
          Polynomial.X ^ (i : ℕ)
      have hdiffPoly_eval : ∀ (U : Matrix.unitaryGroup (Fin n) ℂ) (r : Fin R),
          Polynomial.eval (r.1 : ℂ) (diffPoly U) =
            vandermondeForm r.1 w - vandermondeForm r.1 (unitaryLinearIsometryEquiv U z) :=
        fun U r ↦ by
          rw [← vandermondeForm_sub]
          change (Polynomial.evalRingHom (r.1 : ℂ)) (diffPoly U) = _
          simp [diffPoly, vandermondeForm, map_sum, mul_comm]
      have hdiffPoly_coeff : ∀ (U : Matrix.unitaryGroup (Fin n) ℂ) (d : ℕ),
          (diffPoly U).coeff d =
            if hd : d < n then (w - unitaryLinearIsometryEquiv U z) ⟨d, hd⟩ else 0 := by
        intro U d
        change (Polynomial.lcoeff ℂ d) (diffPoly U) = _
        rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        split_ifs with hd
        · rw [Finset.sum_eq_single ⟨d, hd⟩]
          · simp
          · intro i _ hi
            have hval : d ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
            simp [hval]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        · refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hval : d ≠ (i : ℕ) := by omega
          simp [hval]
      let badSet : Matrix.unitaryGroup (Fin n) ℂ → Finset (Fin R) := fun U ↦
        Finset.univ.filter fun r : Fin R ↦ Polynomial.eval (r.1 : ℂ) (diffPoly U) = 0
      have hbad_lt : ∀ U ∈ F, (badSet U).card < n := by
        intro U hUF
        have hU_mem : U ∈ G₀ := hG₀.mem_toFinset.mp hUF
        have hv_ne : w - unitaryLinearIsometryEquiv U z ≠ 0 :=
          sub_ne_zero.mpr (hnotOrb U hU_mem)
        have hex_i : ∃ i : Fin n, (w - unitaryLinearIsometryEquiv U z) i ≠ 0 := by
          by_contra! hall0
          apply hv_ne
          ext i
          exact hall0 i
        obtain ⟨i₀, hi₀⟩ := hex_i
        have hg_ne : diffPoly U ≠ 0 := by
          intro hg0
          have hc0 : (diffPoly U).coeff i₀.1 = 0 := by simp [hg0]
          rw [hdiffPoly_coeff U i₀.1] at hc0
          simp only [i₀.2, ↓reduceDIte] at hc0
          exact hi₀ hc0
        have hdeg_lt : (diffPoly U).natDegree < n := by
          by_contra! hge
          have hlead : (diffPoly U).coeff (diffPoly U).natDegree = 0 := by
            rw [hdiffPoly_coeff U (diffPoly U).natDegree]
            have hnotlt : ¬ ((diffPoly U).natDegree < n) := not_lt.mpr hge
            simp [hnotlt]
          exact Polynomial.leadingCoeff_ne_zero.mpr hg_ne hlead
        let castC : Fin R → ℂ := fun r ↦ (r.1 : ℂ)
        have hcast_inj : Function.Injective castC :=
          Nat.cast_injective.comp Fin.val_injective
        have himg_sub : (badSet U).image castC ⊆ (diffPoly U).roots.toFinset := by
          intro c hc
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
          have hev : Polynomial.eval (r.1 : ℂ) (diffPoly U) = 0 :=
            (Finset.mem_filter.mp hr).2
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg_ne).mpr hev)
        calc
          (badSet U).card = ((badSet U).image castC).card :=
            (Finset.card_image_of_injective _ hcast_inj).symm
          _ ≤ (diffPoly U).roots.toFinset.card := Finset.card_le_card himg_sub
          _ ≤ (diffPoly U).roots.card := Multiset.toFinset_card_le _
          _ ≤ (diffPoly U).natDegree := Polynomial.card_roots' _
          _ < n := hdeg_lt
      have hbiUnion_lt : (F.biUnion badSet).card < (Finset.univ : Finset (Fin R)).card := by
        have hsum_lt : ∑ U ∈ F, (badSet U).card < ∑ _U ∈ F, n :=
          Finset.sum_lt_sum_of_nonempty hF_nonempty hbad_lt
        calc
          (F.biUnion badSet).card ≤ ∑ U ∈ F, (badSet U).card := Finset.card_biUnion_le
          _ < ∑ _U ∈ F, n := hsum_lt
          _ = m * n := by simp [m]
          _ < R := by
            dsimp [R]
            linarith
          _ = (Finset.univ : Finset (Fin R)).card := by simp
      have hex_good : ∃ r : Fin R, r ∉ F.biUnion badSet := by
        by_contra! hall_bad
        have heq_univ : F.biUnion badSet = Finset.univ :=
          Finset.eq_univ_of_forall hall_bad
        rw [heq_univ] at hbiUnion_lt
        exact lt_irrefl _ hbiUnion_lt
      obtain ⟨r₀, hr₀⟩ := hex_good
      have hne_zero_z : Polynomial.eval (vandermondeForm r₀.1 w) (orbitEvalPoly r₀ z) ≠ 0 := by
        simp only [orbitEvalPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        refine Finset.prod_ne_zero_iff.mpr fun U hUF ↦ ?_
        rw [← hdiffPoly_eval U r₀]
        intro hev0
        exact hr₀ (Finset.mem_biUnion.mpr ⟨U, hUF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev0⟩⟩)
      have heq_zero_w : Polynomial.eval (vandermondeForm r₀.1 w) (orbitEvalPoly r₀ w) = 0 := by
        simp only [orbitEvalPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        refine Finset.prod_eq_zero h1F ?_
        simp
      rw [hpoly_eq r₀] at hne_zero_z
      exact hne_zero_z heq_zero_w
    · rintro ⟨U₀, hU₀, rfl⟩
      have hpoly_inv : ∀ r : Fin R,
          orbitEvalPoly r (unitaryLinearIsometryEquiv U₀ z) = orbitEvalPoly r z := fun r ↦ by
        dsimp only [orbitEvalPoly]
        refine Finset.prod_bij (fun U _ ↦ U * U₀) ?_ ?_ ?_ ?_
        · intro U hUF
          exact hG₀.mem_toFinset.mpr (G₀.mul_mem (hG₀.mem_toFinset.mp hUF) hU₀)
        · intro U₁ _ U₂ _ hmul
          exact mul_right_cancel hmul
        · intro V hVF
          refine ⟨V * U₀⁻¹,
            hG₀.mem_toFinset.mpr (G₀.mul_mem (hG₀.mem_toFinset.mp hVF) (G₀.inv_mem hU₀)), ?_⟩
          group
        · intro U _
          rw [unitaryLinearIsometryEquiv_mul_apply]
      ext j
      change MvPolynomial.eval _ (q₀ j) = MvPolynomial.eval _ (q₀ j)
      rw [heval_q₀ z j, heval_q₀ (unitaryLinearIsometryEquiv U₀ z) j, hpoly_inv (eIdx j).1]
  have hcb_ne : (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).Nonempty :=
    ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨zMax, _, hzMax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).exists_isMaxOn
    hcb_ne hP₀_diff.continuous.continuousOn.norm
  let M₀ : ℝ := ‖P₀ zMax‖
  have _hM₀_nonneg : 0 ≤ M₀ := norm_nonneg _
  let C : ℝ := 2 * (M₀ + 1)
  have hC_pos : 0 < C := by positivity
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hC_pos)
  have _hC_inv_ne : (C : ℂ)⁻¹ ≠ 0 := inv_ne_zero hC_ne
  let q : Fin K → MvPolynomial (Fin n) ℂ := fun j ↦ MvPolynomial.C ((C : ℂ)⁻¹) * q₀ j
  let P : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin K) := fun z ↦ ((C : ℂ)⁻¹) • P₀ z
  refine ⟨K, q, P, hK, ?_, ?_, ?_, ?_, ?_⟩
  · intro z j
    simp [P, P₀, q]
  · simp [P, hP₀_zero]
  · exact hP₀_diff.const_smul ((C : ℂ)⁻¹)
  · intro z hz
    have hle : ‖P₀ z‖ ≤ M₀ := hzMax hz
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC_pos.le]
    calc
      C⁻¹ * ‖P₀ z‖ ≤ C⁻¹ * M₀ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hC_pos.le)
      _ = M₀ / (2 * (M₀ + 1)) := by
        dsimp [C]
        ring
      _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hC_pos two_pos]
        dsimp [C]
        linarith
  · intro z w
    have hsmul_eq : P z = P w ↔ P₀ z = P₀ w := by
      constructor
      · intro h
        have h' := congrArg ((C : ℂ) • ·) h
        simpa [P, smul_smul, mul_inv_cancel₀ hC_ne] using h'
      · intro h
        simp [P, h]
    exact hsmul_eq.trans (hP₀_sep z w)

end OrbitSeparatingPolynomials

/-! ### 3. Orthogonal direct-sum assembly of proper holomorphic ball maps -/

section DirectSumAssembly

/-- The orthogonal `L²` direct sum of `u : EuclideanSpace ℂ (Fin K)` and
`v : EuclideanSpace ℂ (Fin M)` in `EuclideanSpace ℂ (Fin (K + M))`. -/
def euclideanDirectSum {K M : ℕ} (u : EuclideanSpace ℂ (Fin K))
    (v : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin (K + M)) :=
  WithLp.toLp 2 (Fin.addCases u.ofLp v.ofLp)

@[simp]
theorem euclideanDirectSum_castAdd {K M : ℕ} (u : EuclideanSpace ℂ (Fin K))
    (v : EuclideanSpace ℂ (Fin M)) (i : Fin K) :
    euclideanDirectSum u v (Fin.castAdd M i) = u i := by
  change Fin.addCases u.ofLp v.ofLp (Fin.castAdd M i) = u i
  exact Fin.addCases_left i

@[simp]
theorem euclideanDirectSum_natAdd {K M : ℕ} (u : EuclideanSpace ℂ (Fin K))
    (v : EuclideanSpace ℂ (Fin M)) (j : Fin M) :
    euclideanDirectSum u v (Fin.natAdd K j) = v j := by
  change Fin.addCases u.ofLp v.ofLp (Fin.natAdd K j) = v j
  exact Fin.addCases_right j

@[simp]
theorem euclideanDirectSum_eq_iff {K M : ℕ} (u₁ u₂ : EuclideanSpace ℂ (Fin K))
    (v₁ v₂ : EuclideanSpace ℂ (Fin M)) :
    euclideanDirectSum u₁ v₁ = euclideanDirectSum u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      simpa using congrArg (fun w ↦ w (Fin.castAdd M i)) h
    · ext j
      simpa using congrArg (fun w ↦ w (Fin.natAdd K j)) h
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Pythagorean `L²`-norm identity for `PaperLib.ProperBallMap.euclideanDirectSum`. -/
theorem norm_sq_euclideanDirectSum {K M : ℕ} (u : EuclideanSpace ℂ (Fin K))
    (v : EuclideanSpace ℂ (Fin M)) :
    ‖euclideanDirectSum u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq u, EuclideanSpace.norm_sq_eq v,
    Fin.sum_univ_add]
  simp

/-- **Orthogonal direct-sum proper ball map assembly**: for `1 ≤ n` and a finite unitary subgroup
`G₀ ≤ Matrix.unitaryGroup (Fin n) ℂ`, combining an orbit-separating ball-algebra map `P` of norm at
most `1 / 2` on `Metric.closedBall 0 1` with a `G₀`-invariant ball-algebra map `h` satisfying
`‖h ζ‖ = √(1 - ‖P ζ‖²)` on `Metric.sphere 0 1` produces a map
`f z = euclideanDirectSum (P z) (h z)` that is continuous on `Metric.closedBall 0 1`, complex
differentiable on `Metric.ball 0 1`, of unit norm on `Metric.sphere 0 1`, maps `Metric.ball 0 1`
properly into `Metric.ball 0 1`, has `unitaryInvariantSubgroup f = G₀`, and satisfies
`f z = f 0 → z = 0` on `Metric.ball 0 1`. -/
theorem properBallMap_of_orbitSeparating_and_boundaryModulus {n K M : ℕ} (hn : 1 ≤ n)
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    (hG₀ : (G₀ : Set (Matrix.unitaryGroup (Fin n) ℂ)).Finite)
    {P : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin K)}
    (hP_cont : ContinuousOn P (Metric.closedBall 0 1))
    (hP_holo : DifferentiableOn ℂ P (Metric.ball 0 1))
    (hP_norm : ∀ z ∈ Metric.closedBall 0 1, ‖P z‖ ≤ 1 / 2)
    (hP_sep : ∀ z ∈ Metric.closedBall 0 1, ∀ w ∈ Metric.closedBall 0 1,
      P z = P w ↔ ∃ U ∈ G₀, w = unitaryLinearIsometryEquiv U z)
    {h : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M)}
    (hh_cont : ContinuousOn h (Metric.closedBall 0 1))
    (hh_holo : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hh_inv : ∀ U ∈ G₀, ∀ z ∈ Metric.closedBall 0 1, h (unitaryLinearIsometryEquiv U z) = h z)
    (hh_sphere : ∀ ζ ∈ Metric.sphere 0 1, ‖h ζ‖ = Real.sqrt (1 - ‖P ζ‖ ^ 2)) :
    let f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin (K + M)) :=
      fun z ↦ euclideanDirectSum (P z) (h z)
    ContinuousOn f (Metric.closedBall 0 1) ∧
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ ζ ∈ Metric.sphere 0 1, ‖f ζ‖ = 1) ∧
      ∃ hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1),
        IsProperMap (hf.restrict f (Metric.ball 0 1) (Metric.ball 0 1)) ∧
          unitaryInvariantSubgroup f = G₀ ∧
          ∀ z ∈ Metric.ball 0 1, f z = f 0 → z = 0 := by
  intro f
  have hf_cont : ContinuousOn f (Metric.closedBall 0 1) := by
    rw [← (PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : Fin (K + M) ↦ ℂ)).toHomeomorph.comp_continuousOn_iff, continuousOn_pi]
    intro idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · exact ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin K) →L[ℂ] ℂ).continuous.comp_continuousOn
        hP_cont).congr fun z _ ↦ by simp [f]
    · exact ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin M) →L[ℂ] ℂ).continuous.comp_continuousOn
        hh_cont).congr fun z _ ↦ by simp [f]
  have hf_holo : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    refine (differentiableOn_piLp 2).mpr fun idx ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simpa [f] using (differentiableOn_piLp 2).mp hP_holo i
    · simpa [f] using (differentiableOn_piLp 2).mp hh_holo j
  have hf_sphere : ∀ ζ ∈ Metric.sphere 0 1, ‖f ζ‖ = 1 := by
    intro ζ hζ
    have hζ_cb : ζ ∈ Metric.closedBall 0 1 := sphere_subset_closedBall hζ
    have hPζ : ‖P ζ‖ ≤ 1 / 2 := hP_norm ζ hζ_cb
    have hPζ_nn : 0 ≤ ‖P ζ‖ := norm_nonneg _
    have hrad_nn : 0 ≤ 1 - ‖P ζ‖ ^ 2 := by nlinarith
    have hsq : ‖f ζ‖ ^ 2 = 1 := by
      rw [norm_sq_euclideanDirectSum, hh_sphere ζ hζ, Real.sq_sqrt hrad_nn]
      ring
    nlinarith [norm_nonneg (f ζ)]
  let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hE_nontriv : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
    ⟨e₀, 0, fun h0 ↦ by simp [h0] at he₀_norm⟩
  have hf_diffCont : DiffContOnCl ℂ f (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    ⟨hf_holo, by rwa [closure_ball (0 : EuclideanSpace ℂ (Fin n)) one_ne_zero]⟩
  have hf_le_one : ∀ z ∈ Metric.closedBall 0 1, ‖f z‖ ≤ 1 := by
    intro z hz
    have hz_cl : z ∈ closure (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
      rwa [closure_ball (0 : EuclideanSpace ℂ (Fin n)) one_ne_zero]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf_diffCont
      (fun ζ hζ ↦ ?_) hz_cl
    rw [frontier_ball (0 : EuclideanSpace ℂ (Fin n)) one_ne_zero] at hζ
    exact (hf_sphere ζ hζ).le
  have hf_mapsTo : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z₀ hz₀
    rw [mem_ball_zero_iff]
    have hz₀_le : ‖f z₀‖ ≤ 1 := hf_le_one z₀ (ball_subset_closedBall hz₀)
    rcases lt_or_eq_of_le hz₀_le with hlt | heq_one
    · exact hlt
    · exfalso
      let g : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ inner ℂ (f z₀) (f z)
      have hg_holo : DifferentiableOn ℂ g (Metric.ball 0 1) :=
        (innerSL ℂ (f z₀)).differentiable.comp_differentiableOn hf_holo
      have hg_z₀ : g z₀ = 1 := by
        simp [g, inner_self_eq_norm_sq_to_K, heq_one]
      have hg_max : IsMaxOn (norm ∘ g) (Metric.ball 0 1) z₀ := by
        intro z hz
        simp only [Function.comp_apply, g, hg_z₀, norm_one]
        calc
          ‖inner ℂ (f z₀) (f z)‖ ≤ ‖f z₀‖ * ‖f z‖ := norm_inner_le_norm _ _
          _ ≤ 1 * 1 := mul_le_mul hz₀_le (hf_le_one z (ball_subset_closedBall hz))
            (norm_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      have hg_const : Set.EqOn g (Function.const _ (g z₀)) (Metric.ball 0 1) :=
        Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
          (convex_ball (0 : EuclideanSpace ℂ (Fin n)) 1).isPreconnected isOpen_ball hg_holo hz₀
          hg_max
      have hf_const : ∀ z ∈ Metric.ball 0 1, f z = f z₀ := by
        intro z hz
        have hgz : inner ℂ (f z₀) (f z) = 1 := (hg_const hz).trans hg_z₀
        have hre : RCLike.re (inner ℂ (f z) (f z₀)) = 1 := by
          have hconj : inner ℂ (f z) (f z₀) = starRingEnd ℂ (inner ℂ (f z₀) (f z)) :=
            (inner_conj_symm (f z) (f z₀)).symm
          rw [hconj, hgz, map_one, RCLike.one_re]
        have hfz_le : ‖f z‖ ≤ 1 := hf_le_one z (ball_subset_closedBall hz)
        have hsub_sq : ‖f z - f z₀‖ ^ 2 ≤ 0 := by
          rw [norm_sub_sq (𝕜 := ℂ), hre, heq_one]
          nlinarith [norm_nonneg (f z)]
        have hnorm0 : ‖f z - f z₀‖ = 0 := by
          nlinarith [norm_nonneg (f z - f z₀)]
        exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
      let z₁ : EuclideanSpace ℂ (Fin n) := (1 / 2 : ℂ) • e₀
      have hz₁_norm : ‖z₁‖ = 1 / 2 := by
        rw [norm_smul, he₀_norm]
        norm_num
      have hz₁_ball : z₁ ∈ Metric.ball 0 1 := by
        rw [mem_ball_zero_iff, hz₁_norm]
        norm_num
      have h0_ball : (0 : EuclideanSpace ℂ (Fin n)) ∈ Metric.ball 0 1 :=
        mem_ball_self zero_lt_one
      have hf_eq : f 0 = f z₁ := (hf_const 0 h0_ball).trans (hf_const z₁ hz₁_ball).symm
      have hP_eq : P 0 = P z₁ := ((euclideanDirectSum_eq_iff _ _ _ _).mp hf_eq).1
      obtain ⟨U, _, hz₁_eq⟩ :=
        (hP_sep 0 (ball_subset_closedBall h0_ball) z₁ (ball_subset_closedBall hz₁_ball)).mp hP_eq
      rw [map_zero] at hz₁_eq
      rw [hz₁_eq, norm_zero] at hz₁_norm
      norm_num at hz₁_norm
  have hf_proper : IsProperMap (hf_mapsTo.restrict f (Metric.ball 0 1) (Metric.ball 0 1)) := by
    let F := hf_mapsTo.restrict f (Metric.ball 0 1) (Metric.ball 0 1)
    have hF_cont : Continuous F :=
      (hf_cont.mono ball_subset_closedBall).mapsToRestrict hf_mapsTo
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hF_cont, fun L hL ↦ ?_⟩
    let L' : Set (EuclideanSpace ℂ (Fin (K + M))) := Subtype.val '' L
    have hL'_compact : IsCompact L' := hL.image continuous_subtype_val
    have hL'_sub : L' ⊆ Metric.ball 0 1 := by
      rintro _ ⟨y, _, rfl⟩
      exact y.2
    let A : Set (EuclideanSpace ℂ (Fin n)) := Metric.closedBall 0 1 ∩ f ⁻¹' L'
    have hA_closed : IsClosed A :=
      hf_cont.preimage_isClosed_of_isClosed isClosed_closedBall hL'_compact.isClosed
    have hA_compact : IsCompact A :=
      (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).of_isClosed_subset
        hA_closed inter_subset_left
    have hA_sub_ball : A ⊆ Metric.ball 0 1 := by
      rintro z ⟨hz_cb, hz_L'⟩
      rw [mem_closedBall_zero_iff] at hz_cb
      rw [mem_ball_zero_iff]
      rcases lt_or_eq_of_le hz_cb with hlt | heq_one
      · exact hlt
      · exfalso
        have hz_sp : z ∈ Metric.sphere 0 1 := by rwa [mem_sphere_zero_iff_norm]
        have hfz_lt : ‖f z‖ < 1 := mem_ball_zero_iff.mp (hL'_sub hz_L')
        rw [hf_sphere z hz_sp] at hfz_lt
        exact lt_irrefl _ hfz_lt
    have himg_eq : Subtype.val '' (F ⁻¹' L) = A := by
      ext z
      constructor
      · rintro ⟨x, hxL, rfl⟩
        exact ⟨ball_subset_closedBall x.2, ⟨F x, hxL, rfl⟩⟩
      · intro hzA
        have hzB : z ∈ Metric.ball 0 1 := hA_sub_ball hzA
        obtain ⟨y, hyL, hy_eq⟩ := hzA.2
        refine ⟨⟨z, hzB⟩, ?_, rfl⟩
        have hFy : F ⟨z, hzB⟩ = y := Subtype.ext hy_eq.symm
        simpa [hFy] using hyL
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (himg_eq ▸ hA_compact)
  have hf_group : unitaryInvariantSubgroup f = G₀ := by
    ext U
    rw [mem_unitaryInvariantSubgroup_iff]
    constructor
    · intro hUf
      refine mem_of_forall_ball_exists_unitaryLinearIsometryEquiv_eq hG₀ fun z hz ↦ ?_
      have hUz : unitaryLinearIsometryEquiv U z ∈ Metric.ball 0 1 :=
        mapsTo_unitaryLinearIsometryEquiv_ball U hz
      have hP_eq : P z = P (unitaryLinearIsometryEquiv U z) :=
        ((euclideanDirectSum_eq_iff _ _ _ _).mp (hUf z hz).symm).1
      obtain ⟨V, hV, hUVz⟩ :=
        (hP_sep z (ball_subset_closedBall hz)
          (unitaryLinearIsometryEquiv U z) (ball_subset_closedBall hUz)).mp hP_eq
      exact ⟨V, hV, hUVz⟩
    · intro hU z hz
      have hz_cb : z ∈ Metric.closedBall 0 1 := ball_subset_closedBall hz
      have hUz_cb : unitaryLinearIsometryEquiv U z ∈ Metric.closedBall 0 1 :=
        mapsTo_unitaryLinearIsometryEquiv_closedBall U hz_cb
      have hPU : P (unitaryLinearIsometryEquiv U z) = P z :=
        ((hP_sep z hz_cb (unitaryLinearIsometryEquiv U z) hUz_cb).mpr ⟨U, hU, rfl⟩).symm
      have hhU : h (unitaryLinearIsometryEquiv U z) = h z := hh_inv U hU z hz_cb
      exact (euclideanDirectSum_eq_iff _ _ _ _).mpr ⟨hPU, hhU⟩
  have hf_zero : ∀ z ∈ Metric.ball 0 1, f z = f 0 → z = 0 := by
    intro z hz hfz
    have hP_eq : P 0 = P z := ((euclideanDirectSum_eq_iff _ _ _ _).mp hfz.symm).1
    obtain ⟨U, _, hz_eq⟩ :=
      (hP_sep 0 (mem_closedBall_self zero_le_one) z (ball_subset_closedBall hz)).mp hP_eq
    simpa using hz_eq
  exact ⟨hf_cont, hf_holo, hf_sphere, hf_mapsTo, hf_proper, hf_group, hf_zero⟩

end DirectSumAssembly

end PaperLib.ProperBallMap
