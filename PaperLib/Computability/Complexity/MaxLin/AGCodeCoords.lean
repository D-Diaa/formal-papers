module

public import PaperLib.Computability.Complexity.MaxLin.GSRoundTwo

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
import TauCeti.FieldTheory.RatFunc.Automorphism

/-!
# Riemann–Roch Integral Coordinates and Trace-Cramer Degree Bounds on the GS Tower

This module characterizes the Riemann–Roch space `ℒ(r · P_∞)` of the level-`m` second
Garcia–Stichtenoth tower `IsGSTower E Q m x` in terms of `𝒪 = integralClosure E[X] K`
and establishes an explicit polynomial coordinate degree bound for every `f ∈ ℒ(r · P_∞)` relative
to any maximal `E[X]`-order basis `v` of `𝒪`.

## Main results

* `PaperLib.Computability.mem_integralClosure_poly_iff_adjoin`: identification of
  `integralClosure E[X] K` (via `X ↦ x_0`) with `integralClosure (Algebra.adjoin E {x_0}) K`.
* `PaperLib.Computability.mem_riemannRochSpace_iff_mem_integralClosure_and_ord`: characterization
  of `ℒ(r · P_∞)` as `𝒪` intersected with the pole bound at `P_∞`.
* `PaperLib.Computability.trace_natDegree_le_of_ord_ge`: degree bound `deg q ≤ k` for polynomial
  traces `q(x_0) = Tr_{K / E(x_0)}(y)` of elements `y ∈ 𝒪` with `-ord_{P_∞}(y) ≤ k`.
* `PaperLib.Computability.exists_poly_coords_of_mem_riemannRochSpace`: trace-Cramer coordinate
  degree bound `deg p_i ≤ 2 * D * B_pot + L_pole + r` for every `f ∈ ℒ(r · P_∞)`.

## References

* Arnaldo Garcia and Henning Stichtenoth, *On the asymptotic behaviour of some towers of function
  fields over finite fields*, J. Number Theory 61 (1996), no. 2, 248–273,
  `doi:10.1006/jnth.1996.0147`.
* Henning Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections 2.2 and 7.4.
-/

public section

open Polynomial Matrix TauCeti TauCeti.AlgebraicGeometry PaperLib.FieldTheory PaperLib.RingTheory
open scoped IntermediateField BigOperators

namespace PaperLib.Computability

section RiemannRochCoords

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- Membership in `integralClosure E[X] K` (via `X ↦ x 0`) is equivalent to membership in
`integralClosure (Algebra.adjoin E {x 0}) K`. -/
theorem mem_integralClosure_poly_iff_adjoin {Q m : ℕ} {x : Fin (m + 1) → K}
    (h : IsGSTower E Q m x) (f : K) :
    let _ := gsPolyAlgebra h
    f ∈ integralClosure E[X] K ↔ f ∈ integralClosure (Algebra.adjoin E {x 0}) K := by
  let _ := gsPolyAlgebra h
  have hinj : Function.Injective (gsPolyAlgHom h) := by
    have heq : gsPolyAlgHom h = aeval (x 0) := Polynomial.algHom_ext (by simp [gsPolyAlgHom_X])
    rw [heq]
    exact transcendental_iff_injective.mp h.transcendental_zero
  have hrange : (gsPolyAlgHom h).range = Algebra.adjoin E {x 0} := by
    ext z
    simp only [AlgHom.mem_range, gsPolyAlgHom_eq_aeval, Algebra.adjoin_singleton_eq_range_aeval]
  let e : E[X] ≃ₐ[E] Algebra.adjoin E {x 0} :=
    (AlgEquiv.ofInjective (gsPolyAlgHom h) hinj).trans (Subalgebra.equivOfEq _ _ hrange)
  have he_val : ∀ p : E[X], ((e p : Algebra.adjoin E {x 0}) : K) = gsPolyAlgHom h p := fun _ => rfl
  have he_symm_val : ∀ a : Algebra.adjoin E {x 0}, gsPolyAlgHom h (e.symm a) = (a : K) :=
    fun a => by
    rw [← he_val (e.symm a), AlgEquiv.apply_symm_apply]
  constructor
  · rintro ⟨P, hPmon, hPeval⟩
    refine ⟨P.map e.toRingHom, hPmon.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (Algebra.adjoin E {x 0}) K).comp e.toRingHom =
        algebraMap E[X] K := RingHom.ext fun p => by
      rw [RingHom.comp_apply, gsPolyAlgebra_algebraMap h]
      exact he_val p
    rw [hcomp]
    exact hPeval
  · rintro ⟨P, hPmon, hPeval⟩
    refine ⟨P.map e.symm.toRingHom, hPmon.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap E[X] K).comp e.symm.toRingHom =
        algebraMap (Algebra.adjoin E {x 0}) K := RingHom.ext fun a => by
      rw [RingHom.comp_apply, gsPolyAlgebra_algebraMap h]
      exact he_symm_val a
    rw [hcomp]
    exact hPeval

/-- **Riemann–Roch characterization at `P_∞`:** `f ∈ ℒ(r · P_∞)` if and only if
`f ∈ integralClosure E[X] K` and either `f = 0` or `-(r : ℤ) ≤ P_∞.ord f`. -/
theorem mem_riemannRochSpace_iff_mem_integralClosure_and_ord [Fintype E] {Q m : ℕ} (hQ : 1 < Q)
    (hcard : Fintype.card E = Q ^ 2) {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (r : ℕ)
    (f : K) :
    let _ := gsPolyAlgebra h
    let Pinf := h.inftyPlace hQ hcard
    f ∈ TauCeti.riemannRochSpace ((r : ℤ) • WeilDivisor.ofPoint Pinf) ↔
      f ∈ integralClosure E[X] K ∧ (f = 0 ∨ -(r : ℤ) ≤ Pinf.ord f) := by
  intro _ Pinf
  have hFF : IsFunctionField E K := h.isFunctionField hQ hcard
  have hord_inf : Pinf.ord (x 0) < 0 := by
    have h0 := h.ord_inftyPlace hQ hcard 0
    simp only [Fin.val_zero, Nat.sub_zero] at h0
    have hpos : (0 : ℤ) < ((Q ^ m : ℕ) : ℤ) := Int.natCast_pos.mpr (pow_pos (by omega) m)
    change Pinf.ord (x 0) = -((Q ^ m : ℕ) : ℤ) at h0
    omega
  have hpoly := mem_integralClosure_poly_iff_adjoin h f
  dsimp only at hpoly
  rw [TauCeti.mem_riemannRochSpace_iff, hpoly, TauCeti.mem_integralClosure_adjoin_iff hFF]
  constructor
  · intro hf
    refine ⟨fun P hPx => ?_, ?_⟩
    · have hne : P ≠ Pinf := by
        rintro rfl
        have hnn := Pinf.mem_integers_iff_ord_nonneg.mp hPx
        omega
      have hval := hf P
      have hcoeff : ((r : ℤ) • WeilDivisor.ofPoint Pinf).coeff P = 0 := by simp [hne]
      rw [hcoeff, WithZero.exp_zero] at hval
      exact P.mem_integers_iff.mpr hval
    · by_cases hf0 : f = 0
      · exact Or.inl hf0
      · refine Or.inr ?_
        have hval := hf Pinf
        have hcoeff : ((r : ℤ) • WeilDivisor.ofPoint Pinf).coeff Pinf = (r : ℤ) := by simp
        rw [hcoeff, ← neg_neg (r : ℤ), ← Pinf.mem_filtration_iff,
          Pinf.mem_filtration_iff_le_ord hf0] at hval
        exact hval
  · rintro ⟨hint, hord⟩ P
    by_cases hP : P = Pinf
    · subst hP
      have hcoeff : ((r : ℤ) • WeilDivisor.ofPoint Pinf).coeff Pinf = (r : ℤ) := by simp
      rw [hcoeff]
      rcases hord with rfl | hle
      · simp
      · by_cases hf0 : f = 0
        · subst hf0; simp
        · rw [← neg_neg (r : ℤ), ← Pinf.mem_filtration_iff, Pinf.mem_filtration_iff_le_ord hf0]
          exact hle
    · have hcoeff : ((r : ℤ) • WeilDivisor.ofPoint Pinf).coeff P = 0 := by simp [hP]
      rw [hcoeff, WithZero.exp_zero, ← P.mem_integers_iff]
      have hx0 : x 0 ∈ P.integers := by
        rw [P.mem_integers_iff_ord_nonneg]
        by_contra hneg
        exact hP (h.eq_inftyPlace_of_ord_zero_neg hQ hcard (not_le.mp hneg))
      exact hint P hx0

end RiemannRochCoords

/-- The inversion automorphism `X ↦ X⁻¹` of `RatFunc E` over `E`. -/
private noncomputable def ratFuncInvEquiv (E : Type*) [Field E] : RatFunc E ≃ₐ[E] RatFunc E :=
  RatFunc.algEquivOfAdjoinEqTop (K := E) (L := RatFunc E) (f := (RatFunc.X : RatFunc E)⁻¹) <| by
    rw [eq_top_iff, ← RatFunc.adjoin_X, IntermediateField.adjoin_le_iff]
    rintro _ rfl
    have hmem : (RatFunc.X : RatFunc E)⁻¹ ∈ E⟮(RatFunc.X : RatFunc E)⁻¹⟯ :=
      IntermediateField.mem_adjoin_simple_self E _
    simpa using inv_mem hmem

private theorem ratFuncInvEquiv_X (E : Type*) [Field E] :
    ratFuncInvEquiv E RatFunc.X = (RatFunc.X : RatFunc E)⁻¹ :=
  RatFunc.algEquivOfAdjoinEqTop_X _

private theorem ratFuncInvEquiv_inv_X (E : Type*) [Field E] :
    ratFuncInvEquiv E (RatFunc.X : RatFunc E)⁻¹ = RatFunc.X := by
  rw [map_inv₀, ratFuncInvEquiv_X, inv_inv]

private theorem ratFuncInvEquiv_symm (E : Type*) [Field E] :
    (ratFuncInvEquiv E).symm = ratFuncInvEquiv E := by
  ext
  apply (ratFuncInvEquiv E).injective
  simp [ratFuncInvEquiv_X]

private theorem ratFuncInvEquiv_mul_X_pow_natDegree {E : Type*} [Field E] (p : E[X]) :
    ratFuncInvEquiv E (algebraMap E[X] (RatFunc E) p) * (RatFunc.X : RatFunc E) ^ p.natDegree =
      algebraMap E[X] (RatFunc E) p.reverse := by
  have hX0 : (RatFunc.X : RatFunc E) ≠ 0 := RatFunc.X_ne_zero
  have hp_sum : p = ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff i) * X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow p
  have hrev : p.reverse = ∑ i ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (p.coeff i) * X ^ (p.natDegree - i) := by
    ext k
    rw [← Polynomial.lcoeff_apply (R := E) k (∑ i ∈ _, _), map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hk : k ≤ p.natDegree
    · rw [Polynomial.coeff_reverse, Polynomial.revAt_le hk]
      rw [Finset.sum_eq_single (p.natDegree - k)]
      · rw [Polynomial.coeff_C_mul_X_pow]
        have hsub : p.natDegree - (p.natDegree - k) = k := by omega
        simp [hsub]
      · intro i hi hne
        rw [Finset.mem_range] at hi
        rw [Polynomial.coeff_C_mul_X_pow]
        have hne' : k ≠ p.natDegree - i := by omega
        simp [hne']
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega : p.natDegree - k < p.natDegree + 1)) hnot
    · rw [Polynomial.coeff_reverse,
        show Polynomial.revAt p.natDegree k = k from by
          change (if k ≤ p.natDegree then p.natDegree - k else k) = k
          simp [hk],
        Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [Polynomial.coeff_C_mul_X_pow]
      have hne' : k ≠ p.natDegree - i := by omega
      simp [hne']
  have hmap_lhs : ratFuncInvEquiv E (algebraMap E[X] (RatFunc E) p) *
      (RatFunc.X : RatFunc E) ^ p.natDegree =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        ratFuncInvEquiv E (algebraMap E[X] (RatFunc E) (Polynomial.C (p.coeff i) * X ^ i)) *
          (RatFunc.X : RatFunc E) ^ p.natDegree := by
    have h1 := congrArg (fun q => ratFuncInvEquiv E (algebraMap E[X] (RatFunc E) q) *
      (RatFunc.X : RatFunc E) ^ p.natDegree) hp_sum
    simpa only [map_sum, Finset.sum_mul] using h1
  rw [hmap_lhs, hrev, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp only [map_mul, map_pow, RatFunc.algebraMap_X, ratFuncInvEquiv_X,
    ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E E[X] (RatFunc E),
    AlgEquiv.commutes]
  rw [mul_assoc, inv_pow]
  congr 1
  have hsplit : (RatFunc.X : RatFunc E) ^ p.natDegree =
      (RatFunc.X : RatFunc E) ^ i * (RatFunc.X : RatFunc E) ^ (p.natDegree - i) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero i hX0), one_mul]

section RiemannRochCoords

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- **Trace degree bound at `P_∞`:** if `y ∈ integralClosure E[X] K` has `-ord_{P_∞}(y) ≤ k` and
`algebraMap E[X] (RatFunc E) q = Tr_{K/E(x_0)}(y)`, then `q.natDegree ≤ k`. -/
theorem trace_natDegree_le_of_ord_ge [Fintype E] {Q m : ℕ} (hQ : 1 < Q)
    (hcard : Fintype.card E = Q ^ 2) {x : Fin (m + 1) → K} (h : IsGSTower E Q m x)
    {D : ℕ} (hD : D = Q ^ m) {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (hbas : let _ := gsRatFuncAlgebra h; let _ := gsPolyAlgebra h; IsOrderBasis (E := E) v T)
    {y : K} {k : ℕ}
    (hy_int : let _ := gsPolyAlgebra h; y ∈ integralClosure E[X] K)
    (hy_ord : y = 0 ∨ -(k : ℤ) ≤ (h.inftyPlace hQ hcard).ord y)
    {q : E[X]}
    (hq : let _ := gsRatFuncAlgebra h;
      algebraMap E[X] (RatFunc E) q = Algebra.trace (RatFunc E) K y) :
    q.natDegree ≤ k := by
  by_cases hq0 : q = 0
  · rw [hq0, natDegree_zero]; exact Nat.zero_le _
  have hy0 : y ≠ 0 := by
    rintro rfl
    let _ := gsRatFuncAlgebra h
    dsimp only at hq
    rw [map_zero] at hq
    exact hq0 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective E[X] (RatFunc E))).mp hq)
  have hy_ord' : -(k : ℤ) ≤ (h.inftyPlace hQ hcard).ord y := hy_ord.resolve_left hy0
  let Pinf := h.inftyPlace hQ hcard
  have hFF : IsFunctionField E K := h.isFunctionField hQ hcard
  have hx0_ne : x 0 ≠ 0 := h.coord_ne_zero hQ 0
  have hord_x0 : Pinf.ord (x 0) = -(D : ℤ) := by
    have h0 := h.ord_inftyPlace hQ hcard 0
    simpa [Pinf, hD] using h0
  -- Step 1: `z = (x 0)⁻¹ ^ k * y` is integral over `E[(x 0)⁻¹]`.
  let z : K := (x 0)⁻¹ ^ k * y
  have hz_adjoin : z ∈ integralClosure (Algebra.adjoin E {(x 0)⁻¹}) K := by
    rw [TauCeti.mem_integralClosure_adjoin_iff hFF]
    intro P hPinv
    by_cases hP : P = Pinf
    · subst hP
      rw [Pinf.mem_integers_iff_ord_nonneg]
      rw [Pinf.ord_mul (pow_ne_zero k (inv_ne_zero hx0_ne)) hy0, Pinf.ord_pow, Pinf.ord_inv,
        hord_x0, neg_neg]
      have hD_pos : (1 : ℤ) ≤ (D : ℤ) := by
        have : 1 ≤ Q ^ m := Nat.one_le_pow m Q (by omega)
        omega
      nlinarith
    · have hx0_int : x 0 ∈ P.integers := by
        rw [P.mem_integers_iff_ord_nonneg]
        by_contra hneg
        exact hP (h.eq_inftyPlace_of_ord_zero_neg hQ hcard (not_le.mp hneg))
      have hy_adj : y ∈ integralClosure (Algebra.adjoin E {x 0}) K :=
        (mem_integralClosure_poly_iff_adjoin h y).mp hy_int
      have hy_P : y ∈ P.integers :=
        (TauCeti.mem_integralClosure_adjoin_iff hFF).mp hy_adj P hx0_int
      exact mul_mem (pow_mem hPinv k) hy_P
  -- Step 2: put the inverted `RatFunc E`- and `E[X]`-algebra structures on `K` via `X ↦ (x 0)⁻¹`.
  let σ := ratFuncInvEquiv E
  have hσ2 : ∀ a : RatFunc E, σ (σ a) = a := fun a => by
    have := congrArg (fun e : RatFunc E ≃ₐ[E] RatFunc E => e (σ a)) (ratFuncInvEquiv_symm E)
    simpa [σ] using this.symm
  let invRFHom : RatFunc E →ₐ[E] K := (gsRatFuncAlgHom h).comp σ.toAlgHom
  let invPolyHom : E[X] →ₐ[E] K := invRFHom.comp (IsScalarTower.toAlgHom E E[X] (RatFunc E))
  have hinvPoly_X : invPolyHom X = (x 0)⁻¹ := by
    change gsRatFuncAlgHom h (σ (algebraMap E[X] (RatFunc E) X)) = (x 0)⁻¹
    rw [RatFunc.algebraMap_X, ratFuncInvEquiv_X, map_inv₀, gsRatFuncAlgHom_X]
  have hinvPoly_eq_aeval : ∀ p : E[X], invPolyHom p = aeval (x 0)⁻¹ p := by
    have heq : invPolyHom = aeval (x 0)⁻¹ := Polynomial.algHom_ext (by simp [hinvPoly_X])
    exact fun p => congrArg (fun φ => φ p) heq
  have hinv_inj : Function.Injective invPolyHom :=
    invRFHom.injective.comp (FaithfulSMul.algebraMap_injective E[X] (RatFunc E))
  have hinv_range : invPolyHom.range = Algebra.adjoin E {(x 0)⁻¹} := by
    ext w; simp only [AlgHom.mem_range, hinvPoly_eq_aeval, Algebra.adjoin_singleton_eq_range_aeval]
  let algInvRF : Algebra (RatFunc E) K := invRFHom.toAlgebra
  let algInvPoly : Algebra E[X] K := invPolyHom.toAlgebra
  -- Transfer `hz_adjoin` to `IsIntegral E[X] z` under `algInvPoly`.
  have hz_int : @IsIntegral E[X] K _ _ algInvPoly z := by
    let _ := algInvPoly
    let e : E[X] ≃ₐ[E] Algebra.adjoin E {(x 0)⁻¹} :=
      (AlgEquiv.ofInjective invPolyHom hinv_inj).trans (Subalgebra.equivOfEq _ _ hinv_range)
    have he_symm_val : ∀ a : Algebra.adjoin E {(x 0)⁻¹},
        invPolyHom (e.symm a) = (a : K) := fun a => by
      have h1 : ((e (e.symm a) : Algebra.adjoin E {(x 0)⁻¹}) : K) = invPolyHom (e.symm a) := rfl
      rw [AlgEquiv.apply_symm_apply] at h1
      exact h1.symm
    obtain ⟨P, hPmon, hPeval⟩ := hz_adjoin
    refine ⟨P.map e.symm.toRingHom, hPmon.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap E[X] K).comp e.symm.toRingHom =
        algebraMap (Algebra.adjoin E {(x 0)⁻¹}) K := RingHom.ext fun a => he_symm_val a
    rw [hcomp]
    exact hPeval
  -- Extract coordinates `cStd` of `z * v j` in `v` under `gsRatFuncAlgebra h`.
  have hex_cStd : ∀ j : Fin D, ∃ c : Fin D → RatFunc E,
      z * v j = ∑ l : Fin D, gsRatFuncAlgHom h (c l) * v l ∧
      ∀ l : Fin D,
        c l = (let _ := gsRatFuncAlgebra h; let _ := gsPolyAlgebra h;
          Algebra.leftMulMatrix hbas.ratFuncBasis z l j) := by
    intro j
    let _ := gsRatFuncAlgebra h
    let _ := gsPolyAlgebra h
    let b := hbas.ratFuncBasis
    refine ⟨fun l => Algebra.leftMulMatrix b z l j, ?_, fun _ => rfl⟩
    have h1 := (b.sum_repr (z * v j)).symm
    refine h1.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [Algebra.smul_def, gsRatFuncAlgebra_algebraMap, hbas.ratFuncBasis_apply l]
    congr 2
    dsimp only
    rw [Algebra.leftMulMatrix_eq_repr_mul, hbas.ratFuncBasis_apply j]
  choose cStd hcStd_eq hcStd_mat using hex_cStd
  -- Relate `trace_inv z` to `σ (trace_std z)` and get `r : E[X]` with `algebraMap r = trace_inv z`.
  have htr_inv_exists : ∃ r : E[X],
      algebraMap E[X] (RatFunc E) r =
        σ (@Algebra.trace (RatFunc E) K _ _ (gsRatFuncAlgebra h) z) := by
    let _ : Algebra (RatFunc E) K := algInvRF
    let _ : Algebra E[X] K := algInvPoly
    have _ : IsScalarTower E[X] (RatFunc E) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hlinInv : LinearIndependent (RatFunc E) v := by
      refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
      have hg_std : (∑ i : Fin D, gsRatFuncAlgHom h (σ (g i)) * v i) = 0 := by
        convert hg using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def]; rfl
      have h0 := (let _ := gsRatFuncAlgebra h; let _ := gsPolyAlgebra h;
        Fintype.linearIndependent_iff.mp hbas.linearIndependent) (fun i => σ (g i)) (by
          let _ := gsRatFuncAlgebra h
          simpa [Algebra.smul_def, gsRatFuncAlgebra_algebraMap] using hg_std)
      intro i; exact σ.injective (by simpa using h0 i)
    have hspanInv : Submodule.span (RatFunc E) (Set.range v) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hw : ∃ c : Fin D → RatFunc E, ∑ i : Fin D, gsRatFuncAlgHom h (c i) * v i = w := by
        let _ := gsRatFuncAlgebra h; let _ := gsPolyAlgebra h
        have hmem : w ∈ Submodule.span (RatFunc E) (Set.range v) :=
          hbas.span_eq_top.symm ▸ Submodule.mem_top
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨c, hc⟩ := hmem
        exact ⟨c, by simpa [Algebra.smul_def, gsRatFuncAlgebra_algebraMap] using hc⟩
      obtain ⟨c, hc⟩ := hw
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i => σ (c i), ?_⟩
      convert hc using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      change gsRatFuncAlgHom h (σ (σ (c i))) * v i = _
      rw [hσ2]
    let bInv : Module.Basis (Fin D) (RatFunc E) K := Module.Basis.mk hlinInv hspanInv.ge
    have hbInv_apply : ∀ i : Fin D, bInv i = v i := fun i => by simp [bInv]
    have _ : FiniteDimensional (RatFunc E) K := Module.Finite.of_basis bInv
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (Algebra.isIntegral_trace (R := E[X]) (L := RatFunc E) (F := K) hz_int)
    refine ⟨r, hr.trans ?_⟩
    have htr_inv : Algebra.trace (RatFunc E) K z = ∑ i : Fin D, σ (cStd i i) := by
      rw [Algebra.trace_eq_matrix_trace bInv, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hbInv_apply i, hcStd_eq i]
      have hdecomp : (∑ l : Fin D, gsRatFuncAlgHom h (cStd i l) * v l) =
          ∑ l : Fin D, σ (cStd i l) • bInv l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hbInv_apply l, Algebra.smul_def]
        change gsRatFuncAlgHom h (cStd i l) * v l = gsRatFuncAlgHom h (σ (σ (cStd i l))) * v l
        rw [hσ2]
      rw [hdecomp, map_sum, Finset.sum_apply']
      simp [bInv.repr_self, Finsupp.single_apply]
    have htr_std : @Algebra.trace (RatFunc E) K _ _ (gsRatFuncAlgebra h) z =
        ∑ i : Fin D, cStd i i := by
      let _ := gsRatFuncAlgebra h; let _ := gsPolyAlgebra h
      rw [Algebra.trace_eq_matrix_trace hbas.ratFuncBasis, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => (hcStd_mat i i).symm
    rw [htr_inv, htr_std, map_sum]
  obtain ⟨r, hr⟩ := htr_inv_exists
  -- Step 3: compute `trace_std z = X⁻¹ ^ k * q` and compare `rootMultiplicity 0`.
  have htr_std_z : @Algebra.trace (RatFunc E) K _ _ (gsRatFuncAlgebra h) z =
      (RatFunc.X : RatFunc E)⁻¹ ^ k * algebraMap E[X] (RatFunc E) q := by
    let _ := gsRatFuncAlgebra h
    have hz_smul : z = ((RatFunc.X : RatFunc E)⁻¹ ^ k) • y := by
      rw [Algebra.smul_def, gsRatFuncAlgebra_algebraMap, map_pow, map_inv₀, gsRatFuncAlgHom_X]
    rw [hz_smul, map_smul, smul_eq_mul, hq]
  have hrf_eq : algebraMap E[X] (RatFunc E) (r * X ^ q.natDegree) =
      algebraMap E[X] (RatFunc E) (X ^ k * q.reverse) := by
    rw [map_mul, map_pow, RatFunc.algebraMap_X, hr, htr_std_z, map_mul, map_pow,
      ratFuncInvEquiv_inv_X, mul_assoc, ratFuncInvEquiv_mul_X_pow_natDegree q,
      map_mul, map_pow, RatFunc.algebraMap_X]
  have hpoly_eq : r * X ^ q.natDegree = X ^ k * q.reverse :=
    FaithfulSMul.algebraMap_injective E[X] (RatFunc E) hrf_eq
  have hrev_eval0 : q.reverse.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reverse,
      Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq0
  have hrev_ne0 : q.reverse ≠ 0 := fun h0 => hrev_eval0 (by simp [h0])
  have hrhs_ne0 : (X : E[X]) ^ k * q.reverse ≠ 0 :=
    mul_ne_zero (pow_ne_zero k Polynomial.X_ne_zero) hrev_ne0
  have hlhs_ne0 : r * (X : E[X]) ^ q.natDegree ≠ 0 := hpoly_eq.symm ▸ hrhs_ne0
  have hrm := congrArg (Polynomial.rootMultiplicity (0 : E)) hpoly_eq
  rw [Polynomial.rootMultiplicity_mul hlhs_ne0, Polynomial.rootMultiplicity_mul hrhs_ne0] at hrm
  have hXpow : ∀ n : ℕ, Polynomial.rootMultiplicity (0 : E) ((X : E[X]) ^ n) = n := fun n => by
    have : (X : E[X]) ^ n = (X - Polynomial.C (0 : E)) ^ n := by simp
    rw [this, Polynomial.rootMultiplicity_X_sub_C_pow]
  have hrev_rm : Polynomial.rootMultiplicity (0 : E) q.reverse = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hrev_eval0)
  rw [hXpow q.natDegree, hXpow k, hrev_rm, add_zero] at hrm
  omega

/-- **Trace-Cramer coordinate degree bound:** for any maximal `E[X]`-order basis `v` of rank
`D = Q ^ m` with tensor degree bound `B_pot` and pole bound `L_pole`, every function
`f ∈ ℒ(r · P_∞)` has coordinates `p : Fin D → E[X]` with `deg(p_i) ≤ 2 * D * B_pot + L_pole + r`. -/
theorem exists_poly_coords_of_mem_riemannRochSpace [Fintype E] {Q m D B_pot L_pole r : ℕ}
    (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) (hD : D = Q ^ m) {x : Fin (m + 1) → K}
    (h : IsGSTower E Q m x) {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (hbas : let _ := gsRatFuncAlgebra h; let _ := gsPolyAlgebra h; IsOrderBasis (E := E) v T)
    (hmax : let _ := gsRatFuncAlgebra h; let _ := gsPolyAlgebra h;
      hbas.orderSubalgebra = integralClosure E[X] K)
    (hdegT : ∀ i j k : Fin D, (T i j k).natDegree ≤ B_pot)
    (hpole : ∀ i : Fin D, -(L_pole : ℤ) ≤ (h.inftyPlace hQ hcard).ord (v i))
    {f : K}
    (hf : f ∈ TauCeti.riemannRochSpace ((r : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hQ hcard))) :
    let _ := gsPolyAlgebra h
    ∃ p : Fin D → E[X],
      f = ∑ i : Fin D, algebraMap E[X] K (p i) * v i ∧
      ∀ i : Fin D, (p i).natDegree ≤ 2 * D * B_pot + L_pole + r := by
  let _ := gsRatFuncAlgebra h
  let _ := gsPolyAlgebra h
  have _ := (gsIsScalarTower_poly_ratFunc h).1
  have _ := (gsIsScalarTower_poly_ratFunc h).2.1
  have _ := (gsIsScalarTower_poly_ratFunc h).2.2
  have _ := (gsTower_finiteDimensional_and_separable hQ hcard h).2.2
  obtain ⟨hf_int, hf_ord⟩ :=
    (mem_riemannRochSpace_iff_mem_integralClosure_and_ord hQ hcard h r f).mp hf
  have hf_ordA : f ∈ hbas.orderSubalgebra := hmax.symm ▸ hf_int
  obtain ⟨p, hp_eq⟩ := hbas.mem_orderSubalgebra_iff_exists_poly.mp hf_ordA
  refine ⟨p, hp_eq, fun i => ?_⟩
  by_cases hpi : p i = 0
  · rw [hpi, natDegree_zero]; exact Nat.zero_le _
  have htr_mem : ∀ j : Fin D, ∃ q : E[X],
      algebraMap E[X] (RatFunc E) q = Algebra.trace (RatFunc E) K (v j * f) := fun j =>
    hbas.exists_algebraMap_eq_trace_of_mem_integralClosure
      (mul_mem (hbas.mem_integralClosure j) hf_int)
  choose q hq using htr_mem
  have hq_deg : ∀ j : Fin D, (q j).natDegree ≤ L_pole + r := by
    intro j
    have hy_ord : v j * f = 0 ∨
        -((L_pole + r : ℕ) : ℤ) ≤ (h.inftyPlace hQ hcard).ord (v j * f) := by
      by_cases hvj : v j = 0
      · exact Or.inl (by simp [hvj])
      · by_cases hf0 : f = 0
        · exact Or.inl (by simp [hf0])
        · right
          rw [(h.inftyPlace hQ hcard).ord_mul hvj hf0]
          have h1 := hpole j
          have h2 := hf_ord.resolve_left hf0
          omega
    exact trace_natDegree_le_of_ord_ge hQ hcard h hD hbas
      (mul_mem (hbas.mem_integralClosure j) hf_int) hy_ord (hq j)
  let G : Matrix (Fin D) (Fin D) E[X] := Matrix.of (gramPoly T)
  have hGp : G *ᵥ p = q := by
    funext j
    apply FaithfulSMul.algebraMap_injective E[X] (RatFunc E)
    rw [hq j, Matrix.mulVec, dotProduct, map_sum, hp_eq, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_rhs =>
      rw [mul_left_comm, IsScalarTower.algebraMap_apply E[X] (RatFunc E) K,
        ← Algebra.smul_def, map_smul, smul_eq_mul, hbas.trace_mul_eq_gramPoly j l, mul_comm]
    rw [map_mul]; rfl
  have hcramer : discPoly T * p i = ∑ j : Fin D, G.adjugate i j * q j := by
    have h1 := congrFun (by rw [← hGp, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec] : G.adjugate *ᵥ q = G.det • p) i
    rw [discPoly_eq_det]
    simpa [G, Matrix.mulVec, dotProduct] using h1.symm
  have hG_deg : ∀ a b : Fin D, (G a b).natDegree ≤ 2 * B_pot := by
    intro a b
    change (∑ k : Fin D, T a b k * tracePoly T k).natDegree ≤ 2 * B_pot
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k _ => ?_⟩
    have htr_deg : (tracePoly T k).natDegree ≤ B_pot := by
      change (∑ l : Fin D, T k l l).natDegree ≤ B_pot
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun l _ => hdegT k l l⟩
    exact (Polynomial.natDegree_mul_le).trans (by have := hdegT a b k; omega)
  have hadj_deg : ∀ a b : Fin D, (G.adjugate a b).natDegree ≤ 2 * D * B_pot := by
    classical
    intro a b
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
    have hzsmul : ∀ (s : ℤ) (P : E[X]), (s • P).natDegree ≤ P.natDegree := fun s P => by
      rw [zsmul_eq_mul]
      exact (Polynomial.natDegree_mul_le).trans (by
        have h0 : ((s : E[X])).natDegree = 0 := by
          rw [show (s : E[X]) = Polynomial.C (s : E) by simp, Polynomial.natDegree_C]
        omega)
    refine (hzsmul _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    calc ∑ l : Fin D, ((G.updateRow b (Pi.single a 1)) (σ l) l).natDegree
        ≤ ∑ _l : Fin D, (2 * B_pot) := Finset.sum_le_sum fun l _ => by
            by_cases hσ : σ l = b
            · rw [hσ, Matrix.updateRow_self]
              by_cases hla : l = a
              · subst hla; simp
              · simp [hla]
            · rw [Matrix.updateRow_ne hσ]
              exact hG_deg (σ l) l
      _ = D * (2 * B_pot) := by simp
      _ = 2 * D * B_pot := by ring
  have hprod_deg : (discPoly T * p i).natDegree ≤ 2 * D * B_pot + L_pole + r := by
    rw [hcramer]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ => (Polynomial.natDegree_mul_le).trans ?_⟩
    have h1 := hadj_deg i j
    have h2 := hq_deg j
    omega
  have hdisc_ne : discPoly T ≠ 0 := hbas.discPoly_ne_zero
  rw [Polynomial.natDegree_mul hdisc_ne hpi] at hprod_deg
  omega

end RiemannRochCoords

end PaperLib.Computability
