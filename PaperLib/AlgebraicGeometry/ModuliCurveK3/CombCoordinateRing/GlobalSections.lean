module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombCoordinateRing.CombRing
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CurvePicardCone.TautologicalKhosla

import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange

/-!
# Global Section Dimensions and Hilbert Function of Rational Combs

Given an aligned nodal rational comb `C : RationalComb k r s` in `ℙʳ_k`, this module identifies
`combSections C n = H⁰(C₀, 𝒪_{C₀}(n))` with the kernel of the node-gluing linear map on tuples of
polynomials of degree `≤ n * r`, proves finite-dimensionality for every `n : ℕ`, computes
`finrank k (combSections C 0) = 1`, shows that `combSections C 1` has basis `combCoord C` of
dimension `r + 1`, and proves the exact Riemann–Roch Hilbert function
`finrank k (combSections C n) = n * khoslaDegree r s + 1 - khoslaGenus r s` for all `2 ≤ r` and
`2 ≤ n` via Lagrange interpolation on each tooth.

## Main declarations

* `AlgebraicGeometry.finiteDimensional_combSections`: finite-dimensionality of
  `combSections C n` over an algebraically closed field.
* `AlgebraicGeometry.finrank_combSections_zero`: `finrank k (combSections C 0) = 1`.
* `AlgebraicGeometry.linearIndependent_combCoord`: linear independence of the `r + 1` coordinate
  sections `combCoord C`.
* `AlgebraicGeometry.combSections_one_eq_span`: `combSections C 1` is spanned by `combCoord C`.
* `AlgebraicGeometry.finrank_combSections_one`: `finrank k (combSections C 1) = r + 1`.
* `AlgebraicGeometry.finrank_combSections_ge_two`: exact Hilbert function
  `finrank k (combSections C n) = n * khoslaDegree r s + 1 - khoslaGenus r s` for `2 ≤ r` and
  `2 ≤ n`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section CombGlobalSectionDimensions

variable {k : Type*} [Field k] {r s : ℕ}

private theorem finset_sum_coeff {ι R : Type*} [Semiring R] (t : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ t, f i).coeff n = ∑ i ∈ t, (f i).coeff n := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha _ => simp [Finset.sum_insert ha]

/-- Convert a coefficient vector `c : Fin (d + 1) → k` into a polynomial of degree `≤ d`. -/
private noncomputable def vecToPoly {d : ℕ} : (Fin (d + 1) → k) →ₗ[k] k[X] where
  toFun c := ∑ j : Fin (d + 1), Polynomial.C (c j) * Polynomial.X ^ j.val
  map_add' u v := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a u := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum,
      RingHom.id_apply, Polynomial.smul_eq_C_mul]

private theorem vecToPoly_coeff {d : ℕ} (c : Fin (d + 1) → k) (m : ℕ) :
    (vecToPoly c).coeff m = if h : m < d + 1 then c ⟨m, h⟩ else 0 := by
  simp only [vecToPoly, LinearMap.coe_mk, AddHom.coe_mk, finset_sum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro l _ hl
      have hne : m ≠ l.val := fun heq ↦ hl (Fin.ext heq.symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : m ≠ l.val := fun heq ↦ h (heq ▸ l.isLt)
    simp [hne]

private theorem natDegree_vecToPoly_le {d : ℕ} (c : Fin (d + 1) → k) :
    (vecToPoly c).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
  rw [vecToPoly_coeff]
  split_ifs <;> first | omega | rfl

private theorem vecToPoly_of_natDegree_le {d : ℕ} {P : k[X]} (hP : P.natDegree ≤ d) :
    vecToPoly (fun j : Fin (d + 1) ↦ P.coeff j.val) = P := by
  ext m
  rw [vecToPoly_coeff]
  split_ifs with h
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private theorem vecToPoly_injective {d : ℕ} : Function.Injective (vecToPoly (k := k) (d := d)) := by
  intro u v huv
  ext j
  have h := congrArg (fun P : k[X] ↦ P.coeff j.val) huv
  simpa [vecToPoly_coeff, j.isLt] using h

/-- The node-gluing linear map on degree-`≤ n * r` polynomial tuples across all `s + 1`
components: its kernel is canonically isomorphic to `combSections C n`. -/
private noncomputable def combGlueMap (C : RationalComb k r s) (n : ℕ) :
    (Fin (s + 1) → Fin (n * r + 1) → k) →ₗ[k] (Fin s × Fin (r + 2) → k) where
  toFun v p :=
    (vecToPoly (v p.1.succ)).eval (C.toothPt p.1 p.2) -
      (nodeRatio C p.1 p.2) ^ n * (vecToPoly (v 0)).eval (C.spinePt p.1 p.2)
  map_add' u v := by
    ext p
    simp only [Pi.add_apply, map_add, Polynomial.eval_add]
    ring
  map_smul' a u := by
    ext p
    simp only [Pi.smul_apply, map_smul, Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- Linear equivalence identifying `LinearMap.ker (combGlueMap C n)` with `combSections C n`. -/
private noncomputable def combGlueKerEquiv [IsAlgClosed k] (C : RationalComb k r s) (n : ℕ) :
    LinearMap.ker (combGlueMap C n) ≃ₗ[k] combSections C n := by
  let toFun : LinearMap.ker (combGlueMap C n) → combSections C n := fun v ↦
    ⟨fun α ↦ algebraMap k[X] (RatFunc k) (vecToPoly (v.1 α)) /
        (algebraMap k[X] (RatFunc k) (compF C α)) ^ n, by
      rw [mem_combSections_iff]
      have hcomp : ∀ α, (algebraMap k[X] (RatFunc k) (vecToPoly (v.1 α)) /
          (algebraMap k[X] (RatFunc k) (compF C α)) ^ n) ∈ compChart0 C α ∧
          (algebraMap k[X] (RatFunc k) (compF C α) /
            algebraMap k[X] (RatFunc k) (compG C α)) ^ n *
          (algebraMap k[X] (RatFunc k) (vecToPoly (v.1 α)) /
            (algebraMap k[X] (RatFunc k) (compF C α)) ^ n) ∈ compChart1 C α := fun α ↦
        (mem_compSections_iff C α n _).mpr ⟨vecToPoly (v.1 α), natDegree_vecToPoly_le _, rfl⟩
      have hglue0 : ∀ (i : Fin s) (m : Fin (r + 2)),
          (vecToPoly (v.1 i.succ)).eval (C.toothPt i m) =
            (nodeRatio C i m) ^ n * (vecToPoly (v.1 0)).eval (C.spinePt i m) := fun i m ↦
        sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp v.2) (i, m))
      have hFrel : ∀ (i : Fin s) (m : Fin (r + 2)),
          (compF C i.succ).eval (C.toothPt i m) =
            nodeRatio C i m * (compF C 0).eval (C.spinePt i m) := fun i m ↦
        compPoly_tooth_eq_nodeRatio_mul_spine C i m 0
      have hGrel : ∀ (i : Fin s) (m : Fin (r + 2)),
          (compG C i.succ).eval (C.toothPt i m) =
            nodeRatio C i m * (compG C 0).eval (C.spinePt i m) := fun i m ↦
        compPoly_tooth_eq_nodeRatio_mul_spine C i m (Fin.last r)
      refine ⟨⟨fun α ↦ (hcomp α).1, fun h i m ↦ ?_⟩,
        ⟨fun α ↦ (hcomp α).2, fun h i m ↦ ?_⟩⟩
      · rw [evalCompChart0_eq C i.succ _ _ ⟨_, h _⟩ n (vecToPoly (v.1 i.succ)) rfl,
          evalCompChart0_eq C 0 _ _ ⟨_, h 0⟩ n (vecToPoly (v.1 0)) rfl,
          hglue0 i m, hFrel i m, mul_pow]
        have hc := nodeRatio_ne_zero C i m
        have hFs := compF_eval_spine_ne_zero C i m
        field_simp [hc, hFs]
      · have h1form : ∀ α, (combTInv C ^ n * fun α ↦
            algebraMap k[X] (RatFunc k) (vecToPoly (v.1 α)) /
              (algebraMap k[X] (RatFunc k) (compF C α)) ^ n) α =
            algebraMap k[X] (RatFunc k) (vecToPoly (v.1 α)) /
              (algebraMap k[X] (RatFunc k) (compG C α)) ^ n := fun α ↦ by
          simp only [Pi.mul_apply, Pi.pow_apply, combTInv_def, combCoord1_apply, ← compF_def,
            div_pow]
          have hF0 := RatFunc.algebraMap_ne_zero (compF_ne_zero C α)
          field_simp [hF0]
        rw [evalCompChart1_eq C i.succ _ _ ⟨_, h _⟩ n (vecToPoly (v.1 i.succ)) (h1form i.succ),
          evalCompChart1_eq C 0 _ _ ⟨_, h 0⟩ n (vecToPoly (v.1 0)) (h1form 0),
          hglue0 i m, hGrel i m, mul_pow]
        have hc := nodeRatio_ne_zero C i m
        have hGs := compG_eval_spine_ne_zero C i m
        field_simp [hc, hGs]⟩
  have hlin : IsLinearMap k (fun v : LinearMap.ker (combGlueMap C n) ↦ (toFun v).1) :=
    { map_add := fun u v ↦ by
        ext α
        simp only [toFun, Pi.add_apply, Submodule.coe_add, map_add, add_div]
      map_smul := fun c u ↦ by
        ext α
        simp only [toFun, Pi.smul_apply, Submodule.coe_smul]
        rw [map_smul, Polynomial.smul_eq_C_mul, map_mul, mul_div_assoc, Algebra.smul_def]
        rfl }
  let φ : LinearMap.ker (combGlueMap C n) →ₗ[k] combSections C n :=
    { toFun := toFun
      map_add' := fun u v ↦ Subtype.ext (hlin.map_add u v)
      map_smul' := fun c u ↦ Subtype.ext (hlin.map_smul c u) }
  have hinj : Function.Injective φ := by
    intro u v huv
    apply Subtype.ext
    ext α j
    have hα := congrFun (congrArg Subtype.val huv) α
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, toFun] at hα
    have hF0 := pow_ne_zero n (RatFunc.algebraMap_ne_zero (compF_ne_zero C α))
    have hpoly := RatFunc.algebraMap_injective k ((div_left_inj₀ hF0).mp hα)
    exact congrFun (vecToPoly_injective hpoly) j
  have hsurj : Function.Surjective φ := by
    intro f
    have hcomp : ∀ α, ∃ P : k[X], P.natDegree ≤ n * r ∧
        f.1 α = algebraMap k[X] (RatFunc k) P /
          (algebraMap k[X] (RatFunc k) (compF C α)) ^ n := fun α ↦
      (mem_compSections_iff C α n (f.1 α)).mp ⟨f.2.1.1 α, by
        simpa [combTInv_def, combCoord1_apply, ← compF_def] using f.2.2.1 α⟩
    choose P hPdeg hPf using hcomp
    let v : Fin (s + 1) → Fin (n * r + 1) → k := fun α j ↦ (P α).coeff j.val
    have hvP : ∀ α, vecToPoly (v α) = P α := fun α ↦ vecToPoly_of_natDegree_le (hPdeg α)
    have hvker : v ∈ LinearMap.ker (combGlueMap C n) := by
      rw [LinearMap.mem_ker]
      ext ⟨i, m⟩
      simp only [combGlueMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hvP]
      have hglue := f.2.1.2 f.2.1.1 i m
      rw [evalCompChart0_eq C i.succ _ _ ⟨_, f.2.1.1 _⟩ n (P i.succ) (hPf i.succ),
        evalCompChart0_eq C 0 _ _ ⟨_, f.2.1.1 0⟩ n (P 0) (hPf 0)] at hglue
      have hFrel : (compF C i.succ).eval (C.toothPt i m) =
          nodeRatio C i m * (compF C 0).eval (C.spinePt i m) :=
        compPoly_tooth_eq_nodeRatio_mul_spine C i m 0
      rw [hFrel, mul_pow] at hglue
      have hc := pow_ne_zero n (nodeRatio_ne_zero C i m)
      have hFs := pow_ne_zero n (compF_eval_spine_ne_zero C i m)
      have h1 : (P i.succ).eval (C.toothPt i m) =
          (nodeRatio C i m) ^ n * (P 0).eval (C.spinePt i m) := by
        have hcross := (div_eq_div_iff (mul_ne_zero hc hFs) hFs).mp hglue
        apply mul_right_cancel₀ hFs
        linear_combination hcross
      exact sub_eq_zero.mpr h1
    refine ⟨⟨v, hvker⟩, Subtype.ext ?_⟩
    ext α
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, toFun, hvP, hPf α]
  exact LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- Over an algebraically closed field `k`, the global section space `combSections C n` is
finite-dimensional for every `n : ℕ`. -/
theorem finiteDimensional_combSections [IsAlgClosed k] (C : RationalComb k r s) (n : ℕ) :
    FiniteDimensional k (combSections C n) :=
  (combGlueKerEquiv C n).finiteDimensional

/-- Over an algebraically closed field `k`, the space of degree-`0` global sections
`combSections C 0` is `1`-dimensional. -/
theorem finrank_combSections_zero [IsAlgClosed k] (C : RationalComb k r s) :
    Module.finrank k (combSections C 0) = 1 := by
  rw [← (combGlueKerEquiv C 0).finrank_eq]
  have hvec0 : ∀ c : Fin (0 * r + 1) → k, vecToPoly c = Polynomial.C (c 0) := fun c ↦ by
    ext m
    rw [vecToPoly_coeff, Polynomial.coeff_C]
    by_cases hm : m = 0
    · subst hm; simp
    · simp [hm]
  let e : k ≃ₗ[k] LinearMap.ker (combGlueMap C 0) :=
    LinearEquiv.ofBijective
      { toFun := fun c ↦ ⟨fun _ _ ↦ c, by
          rw [LinearMap.mem_ker]
          ext ⟨i, m⟩
          simp [combGlueMap, hvec0]⟩
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl }
      ⟨fun a b hab ↦ by
        have h := congrFun (congrFun (congrArg Subtype.val hab) 0) 0
        simpa using h,
       fun v ↦ ⟨v.1 0 0, Subtype.ext <| by
        ext α j
        have hj : j = 0 := Fin.ext (by omega)
        subst hj
        cases α using Fin.cases with
        | zero => rfl
        | succ i =>
          have h := congrFun (LinearMap.mem_ker.mp v.2) (i, 0)
          simp only [combGlueMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, pow_zero,
            one_mul, hvec0, Polynomial.eval_C] at h
          exact (sub_eq_zero.mp h).symm⟩⟩
  rw [← e.finrank_eq, Module.finrank_self]

/-- The `r + 1` coordinate sections `combCoord C 0, ..., combCoord C (Fin.last r)` are linearly
independent. -/
theorem linearIndependent_combCoord (C : RationalComb k r s) :
    LinearIndependent k (combCoord C) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h0 : ∑ j : Fin (r + 1), a j • compPoly C 0 j = 0 := by
    have hα := congrFun ha 0
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, combCoord_apply] at hα
    have hF0 := RatFunc.algebraMap_ne_zero (compF_ne_zero C 0)
    have hnum : algebraMap k[X] (RatFunc k) (∑ j : Fin (r + 1), a j • compPoly C 0 j) = 0 := by
      rw [map_sum]
      have hsum : (∑ j : Fin (r + 1),
          algebraMap k[X] (RatFunc k) (a j • compPoly C 0 j)) /
            algebraMap k[X] (RatFunc k) (compF C 0) = 0 := by
        rw [Finset.sum_div]
        convert hα using 2 with j
        rw [Polynomial.smul_eq_C_mul, map_mul, mul_div_assoc, Algebra.smul_def]
        rfl
      exact (div_eq_zero_iff.mp hsum).resolve_right hF0
    exact RatFunc.algebraMap_injective k (by simpa using hnum)
  have hmulVec : (C.comp 0).transpose.mulVec a = 0 := by
    ext l
    have hcoeff := congrArg (fun P : k[X] ↦ P.coeff l.val) h0
    simp only [finset_sum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      compPoly_coeff, l.isLt, ↓reduceDIte, Polynomial.coeff_zero] at hcoeff
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simp only [Matrix.transpose_apply]
    rw [← hcoeff]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hdet : (C.comp 0).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact C.comp_det_ne_zero 0
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmulVec)

/-- Over an algebraically closed field `k`, `combSections C 1` is spanned by the `r + 1`
coordinate sections `combCoord C`. -/
theorem combSections_one_eq_span [IsAlgClosed k] (C : RationalComb k r s) :
    combSections C 1 = Submodule.span k (Set.range (combCoord C)) := by
  classical
  refine le_antisymm ?_ ?_
  · intro f hf
    obtain ⟨v, hv⟩ := (combGlueKerEquiv C 1).surjective ⟨f, hf⟩
    have hdet : (C.comp 0).transpose.det ≠ 0 := by
      rw [Matrix.det_transpose]; exact C.comp_det_ne_zero 0
    let a : Fin (r + 1) → k := (C.comp 0).transpose⁻¹.mulVec (fun l ↦ v.1 0 (Fin.cast (by ring) l))
    have hspine : ∑ j : Fin (r + 1), a j • compPoly C 0 j = vecToPoly (v.1 0) := by
      ext m
      simp only [finset_sum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        compPoly_coeff, vecToPoly_coeff]
      by_cases hm : m < r + 1
      · have hm1 : m < 1 * r + 1 := by omega
        simp only [hm, hm1, ↓reduceDIte]
        have hmul : (C.comp 0).transpose.mulVec a = fun l ↦ v.1 0 (Fin.cast (by ring) l) := by
          simp only [a, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
        have hl := congrFun hmul ⟨m, hm⟩
        rw [Matrix.mulVec, dotProduct] at hl
        simp only [Matrix.transpose_apply] at hl
        have hcast : Fin.cast (by ring) (⟨m, hm⟩ : Fin (r + 1)) =
            (⟨m, hm1⟩ : Fin (1 * r + 1)) := rfl
        rw [hcast] at hl
        rw [← hl]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      · have hm1 : ¬(m < 1 * r + 1) := by omega
        simp only [hm, hm1, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
    have htooth : ∀ i : Fin s,
        ∑ j : Fin (r + 1), a j • compPoly C i.succ j = vecToPoly (v.1 i.succ) := fun i ↦ by
      let P₁ : k[X] := ∑ j : Fin (r + 1), a j • compPoly C i.succ j
      let P₂ : k[X] := vecToPoly (v.1 i.succ)
      have hdeg1 : P₁.natDegree ≤ r := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
        rw [Polynomial.smul_eq_C_mul]
        exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_compPoly_le C i.succ j)
      have hdeg2 : P₂.natDegree ≤ r := by
        simpa using natDegree_vecToPoly_le (v.1 i.succ)
      have hdiff_deg : (P₁ - P₂).natDegree ≤ r :=
        Polynomial.natDegree_sub_le_iff_left hdeg2 |>.mpr hdeg1
      by_contra hne
      have hsub_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
      have hroots : ∀ m : Fin (r + 2), (P₁ - P₂).eval (C.toothPt i m) = 0 := fun m ↦ by
        rw [Polynomial.eval_sub, sub_eq_zero]
        have h1 : P₁.eval (C.toothPt i m) =
            nodeRatio C i m * (vecToPoly (v.1 0)).eval (C.spinePt i m) := by
          rw [← hspine]
          change (Polynomial.evalRingHom (C.toothPt i m)) P₁ =
            nodeRatio C i m * (Polynomial.evalRingHom (C.spinePt i m)) _
          simp only [P₁, map_sum, Polynomial.smul_eq_C_mul, map_mul, Polynomial.coe_evalRingHom,
            Polynomial.eval_C, compPoly_tooth_eq_nodeRatio_mul_spine, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have h2 : P₂.eval (C.toothPt i m) =
            nodeRatio C i m * (vecToPoly (v.1 0)).eval (C.spinePt i m) := by
          have h := congrFun (LinearMap.mem_ker.mp v.2) (i, m)
          simp only [combGlueMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, pow_one] at h
          exact sub_eq_zero.mp h
        rw [h1, h2]
      have hsub : (Finset.univ.image (C.toothPt i)).val ⊆ (P₁ - P₂).roots := by
        intro x hx
        rw [Finset.mem_val, Finset.mem_image] at hx
        obtain ⟨m, _, rfl⟩ := hx
        exact (Polynomial.mem_roots hsub_ne).mpr (Polynomial.IsRoot.def.mpr (hroots m))
      have hcard : (Finset.univ.image (C.toothPt i)).card ≤ (P₁ - P₂).roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ.image _).nodup).mpr hsub)
      rw [Finset.card_image_of_injective _ (C.toothPt_injective i), Finset.card_fin] at hcard
      have := Polynomial.card_roots' (P₁ - P₂)
      omega
    have hfeq : f = ∑ j : Fin (r + 1), a j • combCoord C j := by
      have hv' : ((combGlueKerEquiv C 1) v).1 = f := congrArg Subtype.val hv
      rw [← hv']
      ext α
      simp only [combGlueKerEquiv, LinearEquiv.ofBijective_apply, LinearMap.coe_mk,
        AddHom.coe_mk, pow_one, Finset.sum_apply, Pi.smul_apply, combCoord_apply]
      have hpoly : vecToPoly (v.1 α) = ∑ j : Fin (r + 1), a j • compPoly C α j := by
        cases α using Fin.cases with
        | zero => exact hspine.symm
        | succ i => exact (htooth i).symm
      rw [hpoly, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.smul_eq_C_mul, map_mul, mul_div_assoc, Algebra.smul_def]
      rfl
    rw [hfeq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact combCoord_mem_combSections_one C j

/-- Over an algebraically closed field `k`, the space of degree-`1` global sections
`combSections C 1` has dimension `r + 1`. -/
theorem finrank_combSections_one [IsAlgClosed k] (C : RationalComb k r s) :
    Module.finrank k (combSections C 1) = r + 1 := by
  rw [combSections_one_eq_span, finrank_span_eq_card (linearIndependent_combCoord C),
    Fintype.card_fin]

/-- Over an algebraically closed field `k`, gives the exact Hilbert function of `𝒪_{C₀}(n)` for
all `n ≥ 2` and `r ≥ 2`: `dim H⁰(C₀, 𝒪(n)) = n * d + 1 - g`. -/
theorem finrank_combSections_ge_two [IsAlgClosed k] (C : RationalComb k r s) {n : ℕ}
    (hr : 2 ≤ r) (hn : 2 ≤ n) :
    Module.finrank k (combSections C n) = n * khoslaDegree r s + 1 - khoslaGenus r s := by
  rw [← (combGlueKerEquiv C n).finrank_eq]
  have hsurj : Function.Surjective (combGlueMap C n) := by
    intro w
    let P : Fin s → k[X] := fun i ↦
      Lagrange.interpolate Finset.univ (C.toothPt i) (fun m ↦ w (i, m))
    have hPdeg : ∀ i : Fin s, (P i).natDegree ≤ n * r := fun i ↦ by
      have hdeg := Lagrange.degree_interpolate_lt (s := Finset.univ) (r := fun m ↦ w (i, m))
        (C.toothPt_injective i).injOn
      rw [Finset.card_univ, Fintype.card_fin] at hdeg
      by_cases h0 : P i = 0
      · simp [h0]
      · have hlt : (P i).natDegree < r + 2 := by
          rw [Polynomial.degree_eq_natDegree h0] at hdeg
          exact_mod_cast hdeg
        have : r + 2 ≤ n * r + 1 := by nlinarith
        omega
    let v : Fin (s + 1) → Fin (n * r + 1) → k :=
      Fin.cons 0 fun i j ↦ (P i).coeff j.val
    refine ⟨v, ?_⟩
    ext ⟨i, m⟩
    simp only [combGlueMap, LinearMap.coe_mk, AddHom.coe_mk, v, Fin.cons_zero, Fin.cons_succ,
      map_zero, Polynomial.eval_zero, mul_zero, sub_zero]
    rw [vecToPoly_of_natDegree_le (hPdeg i)]
    exact Lagrange.eval_interpolate_at_node (fun m ↦ w (i, m))
      (C.toothPt_injective i).injOn (Finset.mem_univ m)
  have hrank := LinearMap.finrank_range_add_finrank_ker (combGlueMap C n)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrank
  have hcod : Module.finrank k (Fin s × Fin (r + 2) → k) = s * (r + 2) := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hdom : Module.finrank k (Fin (s + 1) → Fin (n * r + 1) → k) = (s + 1) * (n * r + 1) := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [hcod, hdom] at hrank
  simp only [khoslaDegree_def, khoslaGenus_def]
  have hnr : 1 ≤ n * r := by nlinarith
  have hmul : (s + 1) * (n * r + 1) = n * (r * s + r) + 1 + s * (r + 2) - (r * s + s) := by
    have hle : r * s + s ≤ n * (r * s + r) + 1 + s * (r + 2) := by nlinarith
    zify [hle]
    ring
  have hge : s * (r + 2) ≤ (s + 1) * (n * r + 1) := by nlinarith
  have hge2 : r * s + s ≤ n * (r * s + r) + 1 := by nlinarith
  omega

end CombGlobalSectionDimensions

end AlgebraicGeometry
