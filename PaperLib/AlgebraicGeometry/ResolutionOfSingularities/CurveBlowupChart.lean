/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.HypersurfaceChart
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.Ideal.AffineBlowup

/-!
# Regular Curve Blowup Affine Charts for 3D Hypersurfaces

This module develops the affine-chart regularity, fiber polynomial map, strict-transform
multiplicity non-increase (`ordMax_curveBlowup_le`), and `τ = 1` (`initialForm = c · Z^m`) fiber
localization for blowing up a 3-dimensional regular local ring `(S, 𝔪)` along a regular curve
`Ideal.span {u, z} ⊂ 𝔪 = Ideal.span {u, v, z}`.
-/

public section

universe u

open IsLocalRing MvPolynomial
open TauCeti TauCeti.Localization

namespace AlgebraicGeometry

section CurveBlowupChart

/-- Pattern-matching regular parameter tuple placing the regular curve `(u, z)` first so that
`curveTuple u v z 0 = u` and `curveTuple u v z 1 = z` hold definitionally. -/
private def curveTuple {S : Type u} (u v z : S) : Fin 3 → S
  | 0 => u
  | 1 => z
  | 2 => v

private lemma range_curveTuple {S : Type u} (u v z : S) :
    Set.range (curveTuple u v z) = {u, v, z} := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  change (u = x ∨ z = x ∨ v = x) ↔ (x = u ∨ x = v ∨ x = z)
  tauto

private lemma span_curveTuple_lt_two {S : Type u} [CommRing S] (u v z : S) :
    Ideal.span {u, z} = Ideal.span (curveTuple u v z '' {j : Fin 3 | (j : ℕ) < 2}) := by
  congr 1; ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp at hj

variable {S : Type u} [CommRing S] [IsRegularLocalRing S]

/-- Regularity of the `u`-chart of the blowup of a 3D regular local ring along `(u, z)`. -/
theorem isRegularRing_curveBlowup_u (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    IsRegularRing ((Ideal.span {u, z}).affineBlowup u (Localization.Away u)) :=
  IsRegularLocalRing.isRegularRing_affineBlowup_of_regularSystem (by omega : 2 ≤ 3)
    (by rw [range_curveTuple, hspan]) (spanFinrank_maximalIdeal_eq_three hdim)
    (span_curveTuple_lt_two u v z) (0 : Fin 2)

/-- Regularity of the `z`-chart of the blowup of a 3D regular local ring along `(u, z)`. -/
theorem isRegularRing_curveBlowup_z (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    IsRegularRing ((Ideal.span {u, z}).affineBlowup z (Localization.Away z)) :=
  IsRegularLocalRing.isRegularRing_affineBlowup_of_regularSystem (by omega : 2 ≤ 3)
    (by rw [range_curveTuple, hspan]) (spanFinrank_maximalIdeal_eq_three hdim)
    (span_curveTuple_lt_two u v z) (1 : Fin 2)

/-- Ring isomorphism identifying the fiber `B ⧸ (u_B)` of the `u`-chart of the blowup along
`Ideal.span {u, z}` with `(S ⧸ (u, z))[T]`. -/
noncomputable def curveBlowupQuotEquiv (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    let B := (Ideal.span {u, z}).affineBlowup u (Localization.Away u)
    (B ⧸ Ideal.span {algebraMap S B u}) ≃+*
      MvPolynomial {j : Fin 2 // j ≠ 0} (S ⧸ Ideal.span {u, z}) :=
  let a : S := curveTuple u v z (Fin.castLE (Nat.le_succ 2) (0 : Fin 2))
  let B := (Ideal.span {u, z}).affineBlowup a (Localization.Away a)
  have ha : a ∈ Ideal.span {u, z} := Ideal.subset_span (by simp [a, curveTuple])
  let _ : Algebra (S ⧸ Ideal.span {u, z}) (B ⧸ Ideal.span {algebraMap S B a}) :=
    IsRegularLocalRing.affineBlowupQuotientAlgebra ha
  let e1 := IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient (Nat.le_succ 2)
    (by rw [range_curveTuple, hspan]) (spanFinrank_maximalIdeal_eq_three hdim)
    (span_curveTuple_lt_two u v z) (0 : Fin 2)
  e1.symm.toRingEquiv

theorem curveBlowupQuotEquiv_algebraMap (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (r : S) :
    let B := (Ideal.span {u, z}).affineBlowup u (Localization.Away u)
    curveBlowupQuotEquiv hdim hspan
        (Ideal.Quotient.mk (Ideal.span {algebraMap S B u}) (algebraMap S B r)) =
      C (Ideal.Quotient.mk (Ideal.span {u, z}) r) := by
  let a : S := curveTuple u v z (Fin.castLE (Nat.le_succ 2) (0 : Fin 2))
  let B := (Ideal.span {u, z}).affineBlowup a (Localization.Away a)
  have ha : a ∈ Ideal.span {u, z} := Ideal.subset_span (by simp [a, curveTuple])
  let _ : Algebra (S ⧸ Ideal.span {u, z}) (B ⧸ Ideal.span {algebraMap S B a}) :=
    IsRegularLocalRing.affineBlowupQuotientAlgebra ha
  let e1 := IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient (Nat.le_succ 2)
    (by rw [range_curveTuple, hspan]) (spanFinrank_maximalIdeal_eq_three hdim)
    (span_curveTuple_lt_two u v z) (0 : Fin 2)
  have hmk : Ideal.Quotient.mk (Ideal.span {algebraMap S B a}) (algebraMap S B r) =
      algebraMap (S ⧸ Ideal.span {u, z}) (B ⧸ Ideal.span {algebraMap S B a})
        (Ideal.Quotient.mk (Ideal.span {u, z}) r) := rfl
  change e1.symm (Ideal.Quotient.mk (Ideal.span {algebraMap S B a}) (algebraMap S B r)) = _
  rw [hmk, e1.symm.commutes]; rfl

@[simp]
theorem curveBlowupQuotEquiv_divBy_z (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    let B := (Ideal.span {u, z}).affineBlowup u (Localization.Away u)
    have hz : z ∈ Ideal.span {u, z} := Ideal.subset_span (by simp)
    curveBlowupQuotEquiv hdim hspan
        (Ideal.Quotient.mk (Ideal.span {algebraMap S B u})
          ⟨divBy z u, Ideal.divBy_mem_affineBlowup hz⟩) =
      X ⟨1, by decide⟩ := by
  intro B hz
  let a : S := curveTuple u v z (Fin.castLE (Nat.le_succ 2) (0 : Fin 2))
  let B' := (Ideal.span {u, z}).affineBlowup a (Localization.Away a)
  have ha : a ∈ Ideal.span {u, z} := Ideal.subset_span (by simp [a, curveTuple])
  let _ : Algebra (S ⧸ Ideal.span {u, z}) (B' ⧸ Ideal.span {algebraMap S B' a}) :=
    IsRegularLocalRing.affineBlowupQuotientAlgebra ha
  exact IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient_symm_mk (Nat.le_succ 2)
    (by rw [range_curveTuple, hspan]) (spanFinrank_maximalIdeal_eq_three hdim)
    (span_curveTuple_lt_two u v z) (0 : Fin 2) ⟨1, by decide⟩

/-- Surjective ring homomorphism from the `u`-chart `B = (u, z).affineBlowup u` onto `k[T]`
killing `(u_B, v_B)` and sending `z / u ↦ T`. -/
noncomputable def curveBlowupFiberHom (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    let B := (Ideal.span {u, z}).affineBlowup u (Localization.Away u)
    B →+* Polynomial (ResidueField S) :=
  let I : Ideal S := Ideal.span {u, z}
  let B := I.affineBlowup u (Localization.Away u)
  let toRes : (S ⧸ I) →+* ResidueField S :=
    Ideal.Quotient.factor (Ideal.span_le.mpr fun x hx ↦ by
      rcases hx with rfl | rfl <;> exact hspan ▸ Ideal.subset_span (by simp))
  let toPoly : MvPolynomial {j : Fin 2 // j ≠ 0} (S ⧸ I) →+* Polynomial (ResidueField S) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp toRes) (fun _ ↦ Polynomial.X)
  toPoly.comp ((curveBlowupQuotEquiv hdim hspan).toRingHom.comp
    (Ideal.Quotient.mk (Ideal.span {algebraMap S B u})))

theorem curveBlowupFiberHom_algebraMap (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (r : S) :
    curveBlowupFiberHom hdim hspan (algebraMap S _ r) = Polynomial.C (residue S r) := by
  change MvPolynomial.eval₂Hom _ _ (curveBlowupQuotEquiv hdim hspan _) = _
  rw [curveBlowupQuotEquiv_algebraMap, eval₂Hom_C]; rfl

theorem curveBlowupFiberHom_divBy_z (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    have hz : z ∈ Ideal.span {u, z} := Ideal.subset_span (by simp)
    curveBlowupFiberHom hdim hspan ⟨divBy z u, Ideal.divBy_mem_affineBlowup hz⟩ =
      Polynomial.X := by
  intro hz
  change MvPolynomial.eval₂Hom _ _ (curveBlowupQuotEquiv hdim hspan _) = Polynomial.X
  rw [curveBlowupQuotEquiv_divBy_z, eval₂Hom_X']

theorem curveBlowupFiberHom_surjective (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    Function.Surjective (curveBlowupFiberHom hdim hspan) := by
  intro p
  induction p using Polynomial.induction_on with
  | C c =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨algebraMap S _ r, curveBlowupFiberHom_algebraMap hdim hspan r⟩
  | add p q hp hq =>
    obtain ⟨bp, rfl⟩ := hp; obtain ⟨bq, rfl⟩ := hq
    exact ⟨bp + bq, map_add _ _ _⟩
  | monomial n c _ =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hz : z ∈ Ideal.span {u, z} := Ideal.subset_span (by simp)
    refine ⟨algebraMap S _ r * ⟨divBy z u, Ideal.divBy_mem_affineBlowup hz⟩ ^ (n + 1), ?_⟩
    rw [map_mul, map_pow, curveBlowupFiberHom_algebraMap, curveBlowupFiberHom_divBy_z]; rfl

theorem curveBlowupFiberHom_ker_le (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (Q : Ideal ((Ideal.span {u, z}).affineBlowup u (Localization.Away u)))
    (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S) :
    RingHom.ker (curveBlowupFiberHom hdim hspan) ≤ Q := by
  let I : Ideal S := Ideal.span {u, z}
  let B := I.affineBlowup u (Localization.Away u)
  have huI : u ∈ I := Ideal.subset_span (by simp)
  have hzI : z ∈ I := Ideal.subset_span (by simp)
  have huQ : algebraMap S B u ∈ Q := by
    rw [← Ideal.mem_comap, hQ_over]; exact hspan ▸ Ideal.subset_span (by simp)
  have hvQ : algebraMap S B v ∈ Q := by
    rw [← Ideal.mem_comap, hQ_over]; exact hspan ▸ Ideal.subset_span (by simp)
  let e : (B ⧸ Ideal.span {algebraMap S B u}) ≃+*
      MvPolynomial {j : Fin 2 // j ≠ 0} (S ⧸ I) := curveBlowupQuotEquiv hdim hspan
  intro b hb
  let q := e (Ideal.Quotient.mk (Ideal.span {algebraMap S B u}) b)
  let toRes : (S ⧸ I) →+* ResidueField S :=
    Ideal.Quotient.factor (Ideal.span_le.mpr fun x hx ↦ by
      rcases hx with rfl | rfl <;> exact hspan ▸ Ideal.subset_span (by simp))
  have hker_toRes : ∀ y : S ⧸ I, toRes y = 0 →
      ∃ r : S, y = Ideal.Quotient.mk I (v * r) := by
    intro y hy
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hs_m : s ∈ maximalIdeal S := Ideal.Quotient.eq_zero_iff_mem.mp (hy : residue S s = 0)
    rw [← hspan, Ideal.mem_span_insert] at hs_m
    obtain ⟨a1, t1, ht1, rfl⟩ := hs_m
    obtain ⟨a2, a3, rfl⟩ := Ideal.mem_span_pair.mp ht1
    refine ⟨a2, ?_⟩
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    have hdiff : a1 * u + (a2 * v + a3 * z) - v * a2 = a1 * u + a3 * z := by ring
    rw [hdiff]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ huI) (Ideal.mul_mem_left _ _ hzI)
  let j1 : {j : Fin 2 // j ≠ 0} := ⟨1, by decide⟩
  have hj_eq : ∀ j : {j : Fin 2 // j ≠ 0}, j = j1 := fun ⟨j, hj⟩ ↦ by
    fin_cases j
    · exact absurd rfl hj
    · rfl
  have hcoeff0 : ∀ s : {j : Fin 2 // j ≠ 0} →₀ ℕ, toRes (q.coeff s) = 0 := by
    intro s
    have hev0 : MvPolynomial.eval₂Hom (Polynomial.C.comp toRes) (fun _ ↦ Polynomial.X) q = 0 := hb
    have hcoeff_ev : (MvPolynomial.eval₂Hom (Polynomial.C.comp toRes)
        (fun _ ↦ Polynomial.X) q).coeff (s j1) = toRes (q.coeff s) := by
      conv_lhs => rw [q.as_sum, map_sum]
      have hcsum : (∑ x ∈ q.support, MvPolynomial.eval₂Hom (Polynomial.C.comp toRes)
            (fun _ ↦ Polynomial.X) (monomial x (q.coeff x))).coeff (s j1) =
          ∑ x ∈ q.support, (MvPolynomial.eval₂Hom (Polynomial.C.comp toRes)
            (fun _ ↦ Polynomial.X) (monomial x (q.coeff x))).coeff (s j1) :=
        map_sum (Polynomial.lcoeff (ResidueField S) (s j1)) _ _
      rw [hcsum]
      have hterm_coeff (t : {j : Fin 2 // j ≠ 0} →₀ ℕ) :
          (MvPolynomial.eval₂Hom (Polynomial.C.comp toRes) (fun _ ↦ Polynomial.X)
            (monomial t (q.coeff t))).coeff (s j1) =
            if t = s then toRes (q.coeff t) else 0 := by
        rw [eval₂Hom_monomial, RingHom.coe_comp, Function.comp_apply,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fintype.prod_eq_single j1 fun i hi ↦ absurd (hj_eq i) hi, Polynomial.coeff_C_mul_X_pow]
        by_cases hts : t = s
        · subst hts; simp
        · have hne : s j1 ≠ t j1 := fun h ↦ hts (by ext i; rw [hj_eq i]; exact h.symm)
          simp [hts, hne]
      simp_rw [hterm_coeff]
      by_cases hs : s ∈ q.support
      · rw [Finset.sum_ite_eq' q.support s _, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
      · rw [Finset.sum_ite_eq' q.support s _, ite_eq_right_iff.mpr fun h ↦ absurd h hs,
          notMem_support_iff.mp hs, map_zero]
    rw [← hcoeff_ev, hev0, Polynomial.coeff_zero]
  have hlift : ∃ b' ∈ Q, e (Ideal.Quotient.mk (Ideal.span {algebraMap S B u}) b') = q := by
    have hterm : ∀ s ∈ q.support, ∃ b' ∈ Q,
        e (Ideal.Quotient.mk (Ideal.span {algebraMap S B u}) b') = monomial s (q.coeff s) := by
      intro s _
      obtain ⟨r, hr⟩ := hker_toRes (q.coeff s) (hcoeff0 s)
      let t_B : B := ⟨divBy z u, Ideal.divBy_mem_affineBlowup hzI⟩
      refine ⟨algebraMap S B (v * r) * t_B ^ (s j1),
        Ideal.mul_mem_right _ Q (by rw [map_mul]; exact Ideal.mul_mem_right _ Q hvQ), ?_⟩
      rw [map_mul, map_mul, map_pow, map_pow, monomial_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fintype.prod_eq_single j1 fun i hi ↦ absurd (hj_eq i) hi]
      rw [curveBlowupQuotEquiv_algebraMap, curveBlowupQuotEquiv_divBy_z, hr]
    choose g hgQ hgeq using fun s : {s // s ∈ q.support} ↦ hterm s.1 s.2
    refine ⟨∑ s ∈ q.support.attach, g s, Ideal.sum_mem Q fun s _ ↦ hgQ s, ?_⟩
    have hsum_e : ∀ T : Finset {s // s ∈ q.support},
        e (Ideal.Quotient.mk (Ideal.span {algebraMap S B u}) (∑ s ∈ T, g s)) =
          ∑ s ∈ T, e (Ideal.Quotient.mk (Ideal.span {algebraMap S B u}) (g s)) := by
      classical
      intro T
      induction T using Finset.induction with
      | empty => simp [e.map_zero]
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, RingHom.map_add, e.map_add, ih]
    rw [hsum_e]
    conv_rhs => rw [q.as_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun s _ ↦ hgeq s
  obtain ⟨b', hb'Q, hb'eq⟩ := hlift
  have hmk_eq : Ideal.Quotient.mk (Ideal.span {algebraMap S B u}) (b - b') = 0 := by
    apply e.injective
    rw [map_sub, e.map_sub, e.map_zero, hb'eq, sub_self]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk_eq)
  have hdiff : b - b' ∈ Q := hc ▸ Ideal.mul_mem_right c Q huQ
  simpa using add_mem hdiff hb'Q

/-- Homogeneous expansion of an element of `(Ideal.span {u, z}) ^ n`. -/
theorem exists_homog_expansion_pair {R : Type*} [CommRing R] {u z : R} (n : ℕ) {g : R}
    (hg : g ∈ Ideal.span {u, z} ^ n) :
    ∃ c : Fin (n + 1) → R, g = ∑ k : Fin (n + 1), c k * u ^ (n - k.1) * z ^ k.1 := by
  classical
  induction n generalizing g with
  | zero => exact ⟨fun _ ↦ g, by simp⟩
  | succ n ih =>
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
    · obtain ⟨c, rfl⟩ := ih ha
      obtain ⟨ru, rz, rfl⟩ := Ideal.mem_span_pair.mp hb
      refine ⟨fun k ↦ (if h : k.1 < n + 1 then c ⟨k.1, h⟩ * ru else 0) +
          (if h : 0 < k.1 then c ⟨k.1 - 1, by omega⟩ * rz else 0), ?_⟩
      have h1 : (∑ k : Fin (n + 1), c k * u ^ (n - k.1) * z ^ k.1) * (ru * u) =
          ∑ k : Fin (n + 2),
            (if h : k.1 < n + 1 then c ⟨k.1, h⟩ * ru else 0) * u ^ (n + 1 - k.1) * z ^ k.1 := by
        conv_rhs => rw [Fin.sum_univ_castSucc]
        rw [Finset.sum_mul]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Fin.val_castSucc, k.2, ↓reduceDIte, Fin.eta]
        rw [show n + 1 - k.1 = (n - k.1) + 1 by omega, pow_succ]; ring
      have h2 : (∑ k : Fin (n + 1), c k * u ^ (n - k.1) * z ^ k.1) * (rz * z) =
          ∑ k : Fin (n + 2),
            (if h : 0 < k.1 then c ⟨k.1 - 1, by omega⟩ * rz else 0) *
              u ^ (n + 1 - k.1) * z ^ k.1 := by
        conv_rhs => rw [Fin.sum_univ_succ]
        rw [Finset.sum_mul]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
        rw [show n + 1 - (k.1 + 1) = n - k.1 by omega, pow_succ]; ring
      rw [mul_add, h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · obtain ⟨cx, rfl⟩ := hx; obtain ⟨cy, rfl⟩ := hy
      refine ⟨fun k ↦ cx k + cy k, ?_⟩
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Strict transform & multiplicity non-increase under a permissible curve blowup**:
if `ordMax f = m`, `f ∈ (Ideal.span {u, z}) ^ m`, and `algebraMap S B f = algebraMap S B u ^ m *
f_B` on the `u`-chart `B = (u, z).affineBlowup u`, then for EVERY prime `Q ⊂ B` lying over `𝔪`,
`ordMax (algebraMap B (Localization.AtPrime Q) f_B) ≤ m`. -/
theorem ordMax_curveBlowup_le (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {f : S} (hf0 : f ≠ 0)
    (hf_curve : f ∈ Ideal.span {u, z} ^ ordMax f)
    {f_B : (Ideal.span {u, z}).affineBlowup u (Localization.Away u)}
    (hf_eq : algebraMap S _ f = algebraMap S _ u ^ ordMax f * f_B)
    (Q : Ideal ((Ideal.span {u, z}).affineBlowup u (Localization.Away u)))
    [Q.IsPrime] (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S) :
    ordMax (algebraMap _ (Localization.AtPrime Q) f_B) ≤ ordMax f := by
  classical
  let I : Ideal S := Ideal.span {u, z}
  let B := I.affineBlowup u (Localization.Away u)
  let m := ordMax f
  have hzI : z ∈ I := Ideal.subset_span (by simp)
  have hf_not : f ∉ maximalIdeal S ^ (m + 1) := notMem_maximalIdeal_pow_ordMax_succ hf0
  obtain ⟨c, hc_eq⟩ := exists_homog_expansion_pair m hf_curve
  let z_B : B := ⟨divBy z u, Ideal.divBy_mem_affineBlowup hzI⟩
  have hzB_mul : algebraMap S B u * z_B = algebraMap S B z := Subtype.ext (algebraMap_mul_divBy z u)
  have hfB_sum : f_B = ∑ k : Fin (m + 1), algebraMap S B (c k) * z_B ^ k.1 := by
    apply ((Ideal.isRegular_algebraMap_affineBlowup (I := I) (a := u)).pow m).left
    dsimp only
    rw [← hf_eq, hc_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← hzB_mul, mul_pow]
    rw [show algebraMap S B u ^ m = algebraMap S B u ^ (m - k.1) * algebraMap S B u ^ k.1 by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]]
    ring
  let ψ := curveBlowupFiberHom hdim hspan
  have hψ_fB : ψ f_B = ∑ k : Fin (m + 1), Polynomial.C (residue S (c k)) * Polynomial.X ^ k.1 := by
    rw [hfB_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, curveBlowupFiberHom_algebraMap, curveBlowupFiberHom_divBy_z]
  have hψ_ne : ψ f_B ≠ 0 := by
    intro h0; apply hf_not; rw [hc_eq]
    refine Ideal.sum_mem _ fun k _ ↦ ?_
    have hck_res : residue S (c k) = 0 := by
      have hcoeff :=
        congrArg (fun p : Polynomial (ResidueField S) ↦ p.coeff k.1) (hψ_fB.symm.trans h0)
      have hcsum : (∑ x : Fin (m + 1), Polynomial.C (residue S (c x)) *
            Polynomial.X ^ x.1).coeff k.1 =
          ∑ x : Fin (m + 1), (Polynomial.C (residue S (c x)) * Polynomial.X ^ x.1).coeff k.1 :=
        map_sum (Polynomial.lcoeff (ResidueField S) k.1) _ _
      rw [Polynomial.coeff_zero, hcsum] at hcoeff
      rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
        rw [Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hlk (Fin.ext h.symm)))
        (fun h ↦ absurd (Finset.mem_univ k) h),
        Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoeff
      exact hcoeff
    have hck_m : c k ∈ maximalIdeal S := Ideal.Quotient.eq_zero_iff_mem.mp hck_res
    have hu_m : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
    have hz_m : z ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
    have hmem_add : c k * u ^ (m - k.1) * z ^ k.1 ∈ maximalIdeal S ^ (1 + (m - k.1) + k.1) := by
      rw [pow_add, pow_add, pow_one]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hck_m (Ideal.pow_mem_pow hu_m _))
        (Ideal.pow_mem_pow hz_m _)
    have hpow_eq : maximalIdeal S ^ (1 + (m - k.1) + k.1) = maximalIdeal S ^ (m + 1) :=
      congrArg (maximalIdeal S ^ ·) (by omega)
    exact hpow_eq ▸ hmem_add
  have hψ_deg : (ψ f_B).natDegree ≤ m := by
    rw [hψ_fB]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.2)
  by_cases h0 : algebraMap B (Localization.AtPrime Q) f_B = 0
  · rw [h0, ordMax_zero]; exact Nat.zero_le m
  have _ : IsRegularRing B := isRegularRing_curveBlowup_u hdim hspan
  have _ : IsRegularLocalRing (Localization.AtPrime Q) := inferInstance
  by_contra hgt
  change ¬ ordMax (algebraMap B (Localization.AtPrime Q) f_B) ≤ m at hgt
  obtain ⟨r, hrQ, hrg⟩ := exists_notMem_mul_mem_pow_of_mem_loc_pow Q
    ((le_ordMax_iff h0 (m + 1)).mp (by omega))
  have hψ_surj := curveBlowupFiberHom_surjective hdim hspan
  have hker := curveBlowupFiberHom_ker_le hdim hspan Q hQ_over
  have h𝔫_comap := comap_map_of_surjective_ker_le hψ_surj hker
  have h𝔫_prime := isPrime_map_of_surjective_ker_le hψ_surj hker
  have hψrg : ψ r * ψ f_B ∈ (Q.map ψ) ^ (m + 1) := by
    rw [← map_mul, ← Ideal.map_pow ψ Q (m + 1)]
    exact Ideal.mem_map_of_mem ψ hrg
  have hψr_not : ψ r ∉ Q.map ψ := fun h ↦ hrQ (h𝔫_comap ▸ h)
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (Q.map ψ)
  have hg' : Q.map ψ = Ideal.span {g} := hg
  rw [hg', Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hψrg
  by_cases hg0 : g = 0
  · rw [hg0, zero_pow (Nat.succ_ne_zero m), zero_dvd_iff, mul_eq_zero] at hψrg
    exact hψrg.elim (fun hr0 ↦ hψr_not (by rw [hr0]; exact (Q.map ψ).zero_mem)) hψ_ne
  · have hspan_prime : (Ideal.span {g}).IsPrime := hg' ▸ h𝔫_prime
    have hg_prime : Prime g := (Ideal.span_singleton_prime hg0).mp hspan_prime
    have hnot_dvd : ¬ g ∣ ψ r := fun h ↦ hψr_not (by rw [hg', Ideal.mem_span_singleton]; exact h)
    have hdvd_pow : g ^ (m + 1) ∣ ψ f_B :=
      ((hg_prime.irreducible.coprime_iff_not_dvd.mpr hnot_dvd).pow_left).dvd_of_dvd_mul_left hψrg
    have hg_deg : 1 ≤ g.natDegree := by
      by_contra hlt
      obtain ⟨c0, rfl⟩ := Polynomial.natDegree_eq_zero.mp (by omega : g.natDegree = 0)
      exact hg_prime.not_isUnit
        ((isUnit_iff_ne_zero.mpr (fun h ↦ hg0 (by simp [h]))).map Polynomial.C)
    have hdeg_le : (g ^ (m + 1)).natDegree ≤ (ψ f_B).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_pow hψ_ne
    rw [Polynomial.natDegree_pow] at hdeg_le
    have : m + 1 ≤ (m + 1) * g.natDegree := Nat.le_mul_of_pos_right _ hg_deg
    omega

omit [IsRegularLocalRing S] in
/-- Existence and uniqueness of the strict transform `f_B` on the `u`-chart of the blowup along
`Ideal.span {u, z}` for any `f ∈ (Ideal.span {u, z}) ^ m`. -/
theorem existsUnique_strictTransform_curveBlowup_u {u z f : S} {m : ℕ}
    (hf : f ∈ Ideal.span {u, z} ^ m) :
    ∃! f_B : (Ideal.span {u, z}).affineBlowup u (Localization.Away u),
      algebraMap S _ f = algebraMap S _ u ^ m * f_B := by
  let I : Ideal S := Ideal.span {u, z}
  let B := I.affineBlowup u (Localization.Away u)
  have hzI : z ∈ I := Ideal.subset_span (by simp)
  obtain ⟨c, hc⟩ := exists_homog_expansion_pair m hf
  let z_B : B := ⟨divBy z u, Ideal.divBy_mem_affineBlowup hzI⟩
  have hzB : algebraMap S B u * z_B = algebraMap S B z := Subtype.ext (algebraMap_mul_divBy z u)
  refine ⟨∑ k : Fin (m + 1), algebraMap S B (c k) * z_B ^ k.1, ?_, fun g hg ↦ ?_⟩
  · dsimp only
    rw [hc, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← hzB, mul_pow,
      show algebraMap S B u ^ m = algebraMap S B u ^ (m - k.1) * algebraMap S B u ^ k.1 by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]]
    ring
  · apply ((Ideal.isRegular_algebraMap_affineBlowup (I := I) (a := u)).pow m).left
    dsimp only
    rw [← hg, hc, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← hzB, mul_pow,
      show algebraMap S B u ^ m = algebraMap S B u ^ (m - k.1) * algebraMap S B u ^ k.1 by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]]
    ring

omit [IsRegularLocalRing S] in
/-- Existence and uniqueness of the strict transform `f_B` on the `z`-chart of the blowup along
`Ideal.span {u, z}` for any `f ∈ (Ideal.span {u, z}) ^ m`. -/
theorem existsUnique_strictTransform_curveBlowup_z {u z f : S} {m : ℕ}
    (hf : f ∈ Ideal.span {u, z} ^ m) :
    ∃! f_B : (Ideal.span {u, z}).affineBlowup z (Localization.Away z),
      algebraMap S _ f = algebraMap S _ z ^ m * f_B := by
  let I : Ideal S := Ideal.span {u, z}
  let B := I.affineBlowup z (Localization.Away z)
  have huI : u ∈ I := Ideal.subset_span (by simp)
  obtain ⟨c, hc⟩ := exists_homog_expansion_pair m hf
  let u_B : B := ⟨divBy u z, Ideal.divBy_mem_affineBlowup huI⟩
  have huB : algebraMap S B z * u_B = algebraMap S B u := Subtype.ext (algebraMap_mul_divBy u z)
  refine ⟨∑ k : Fin (m + 1), algebraMap S B (c k) * u_B ^ (m - k.1), ?_, fun g hg ↦ ?_⟩
  · dsimp only
    rw [hc, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← huB, mul_pow,
      show algebraMap S B z ^ m = algebraMap S B z ^ (m - k.1) * algebraMap S B z ^ k.1 by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]]
    ring
  · apply ((Ideal.isRegular_algebraMap_affineBlowup (I := I) (a := z)).pow m).left
    dsimp only
    rw [← hg, hc, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← huB, mul_pow,
      show algebraMap S B z ^ m = algebraMap S B z ^ (m - k.1) * algebraMap S B z ^ k.1 by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]]
    ring

private lemma coeff_pair_of_initialForm_X2 (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {f : S} {m : ℕ}
    (hf_mem : f ∈ maximalIdeal S ^ m) {c0 : ResidueField S}
    (hF : initialForm hdim hspan m hf_mem = C c0 * X 2 ^ m)
    {c : Fin (m + 1) → S} (hc : f = ∑ k : Fin (m + 1), c k * u ^ (m - k.1) * z ^ k.1) :
    (∀ k : Fin (m + 1), k.1 < m → c k ∈ maximalIdeal S) ∧
      residue S (c (Fin.last m)) = c0 := by
  let P : MvPolynomial (Fin 3) S :=
    ∑ k : Fin (m + 1), C (c k) * X 0 ^ (m - k.1) * X 2 ^ k.1
  have hP_hom : P.IsHomogeneous m := by
    refine IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
    have h1 : (C (c k) * X (0 : Fin 3) ^ (m - k.1)).IsHomogeneous (m - k.1) := by
      simpa using (isHomogeneous_C (Fin 3) (c k)).mul
        ((isHomogeneous_X S (0 : Fin 3)).pow (m - k.1))
    have h2 : ((X (2 : Fin 3) : MvPolynomial (Fin 3) S) ^ k.1).IsHomogeneous k.1 := by
      simpa using (isHomogeneous_X S (2 : Fin 3)).pow k.1
    have hm_eq : (m - k.1) + k.1 = m := Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)
    simpa [hm_eq] using (h1.mul h2)
  have hP_eval : MvPolynomial.eval (paramTuple u v z) P = f := by
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [paramTuple_zero, paramTuple_two]
  have hinit : initialForm hdim hspan m hf_mem = MvPolynomial.map (residue S) P :=
    initialForm_eq_of_sub_eval_mem hdim hspan hf_mem hP_hom
      (by rw [hP_eval, sub_self]; exact (maximalIdeal S ^ (m + 1)).zero_mem)
  have hpoly_eq : ∑ k : Fin (m + 1),
      C (residue S (c k)) * (X (0 : Fin 3) : MvPolynomial (Fin 3) (ResidueField S)) ^ (m - k.1) *
        X 2 ^ k.1 = C c0 * X 2 ^ m := by
    rw [← hF, hinit]; simp [P, map_sum]
  have hcoeff_k (k : Fin (m + 1)) :
      residue S (c k) = if k.1 = m then c0 else 0 := by
    let s : Fin 3 →₀ ℕ := Finsupp.single 0 (m - k.1) + Finsupp.single 2 k.1
    have hterm (l : Fin (m + 1)) :
        (C (residue S (c l)) *
          (X (0 : Fin 3) : MvPolynomial (Fin 3) (ResidueField S)) ^ (m - l.1) *
          X 2 ^ l.1).coeff s = if l = k then residue S (c l) else 0 := by
      have hmon : C (residue S (c l)) *
          (X (0 : Fin 3) : MvPolynomial (Fin 3) (ResidueField S)) ^ (m - l.1) * X 2 ^ l.1 =
          monomial (Finsupp.single 0 (m - l.1) + Finsupp.single 2 l.1) (residue S (c l)) := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
        simp [Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), mul_assoc]
      rw [hmon, coeff_monomial]
      by_cases hlk : l = k
      · subst hlk; simp [s]
      · have hne : Finsupp.single (0 : Fin 3) (m - l.1) + Finsupp.single 2 l.1 ≠ s := fun heq ↦
          hlk (Fin.ext (by
            simpa [s, Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2)] using
              congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          ite_eq_right_iff.mpr fun h ↦ absurd h hlk]
    have hL := congrArg (fun q : MvPolynomial (Fin 3) (ResidueField S) ↦ q.coeff s) hpoly_eq
    rw [coeff_sum] at hL
    simp_rw [hterm] at hL
    rw [Finset.sum_ite_eq' Finset.univ k _,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ k) h] at hL
    have hR : (C c0 * (X (2 : Fin 3) : MvPolynomial (Fin 3) (ResidueField S)) ^ m).coeff s =
        if k.1 = m then c0 else 0 := by
      have hmon : C c0 * (X (2 : Fin 3) : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
          monomial (Finsupp.single 2 m) c0 := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
        simp
      rw [hmon, coeff_monomial]
      by_cases hkm : k.1 = m
      · have hs_eq : Finsupp.single (2 : Fin 3) m = s := by
          ext i; fin_cases i <;> simp [s, hkm]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_eq h,
          ite_eq_left_iff.mpr fun h ↦ absurd hkm h]
      · have hs_ne : Finsupp.single (2 : Fin 3) m ≠ s := fun heq ↦ hkm <| by
          simpa [s, Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2)] using
            (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq).symm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs_ne,
          ite_eq_right_iff.mpr fun h ↦ absurd h hkm]
    exact hL.trans hR
  refine ⟨fun k hk ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_, ?_⟩
  · change residue S (c k) = 0
    rw [hcoeff_k k, ite_eq_right_iff.mpr fun h ↦ by omega]
  · simpa using hcoeff_k (Fin.last m)

/-- **`τ = 1` (`initialForm f = c · Z^m`) curve-blowup `z`-chart unit theorem**: on the `z`-chart
of the blowup along `Ideal.span {u, z}`, the strict transform `f_B` is a UNIT in `B_Q` for every
prime `Q` lying over `𝔪`. -/
theorem curveBlowup_zChart_isUnit_of_initialForm_X2 (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {f : S} (hf0 : f ≠ 0)
    (hf_curve : f ∈ Ideal.span {u, z} ^ ordMax f)
    {c0 : ResidueField S} (hc0 : c0 ≠ 0)
    (hF : initialForm hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0) =
      C c0 * X 2 ^ ordMax f)
    {f_B : (Ideal.span {u, z}).affineBlowup z (Localization.Away z)}
    (hf_eq : algebraMap S _ f = algebraMap S _ z ^ ordMax f * f_B)
    (Q : Ideal ((Ideal.span {u, z}).affineBlowup z (Localization.Away z)))
    [Q.IsPrime] (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S) :
    IsUnit (algebraMap _ (Localization.AtPrime Q) f_B) := by
  let I : Ideal S := Ideal.span {u, z}
  let B := I.affineBlowup z (Localization.Away z)
  let m := ordMax f
  have huI : u ∈ I := Ideal.subset_span (by simp)
  obtain ⟨c, hc_eq⟩ := exists_homog_expansion_pair m hf_curve
  obtain ⟨hck_m, hcm_res⟩ := coeff_pair_of_initialForm_X2 hdim hspan
    (mem_maximalIdeal_pow_ordMax hf0) hF hc_eq
  let u_B : B := ⟨divBy u z, Ideal.divBy_mem_affineBlowup huI⟩
  have huB : algebraMap S B z * u_B = algebraMap S B u := Subtype.ext (algebraMap_mul_divBy u z)
  have hfB_sum : f_B = ∑ k : Fin (m + 1), algebraMap S B (c k) * u_B ^ (m - k.1) := by
    apply ((Ideal.isRegular_algebraMap_affineBlowup (I := I) (a := z)).pow m).left
    dsimp only
    rw [← hf_eq, hc_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← huB, mul_pow,
      show algebraMap S B z ^ m = algebraMap S B z ^ (m - k.1) * algebraMap S B z ^ k.1 by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]]
    ring
  rw [Fin.sum_univ_castSucc] at hfB_sum
  simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one] at hfB_sum
  have hsum_Q : ∑ k : Fin m, algebraMap S B (c k.castSucc) * u_B ^ (m - k.castSucc.1) ∈ Q := by
    refine Ideal.sum_mem Q fun k _ ↦ Ideal.mul_mem_right _ Q ?_
    rw [← Ideal.mem_comap, hQ_over]
    exact hck_m k.castSucc k.2
  have hcm_notQ : algebraMap S B (c (Fin.last m)) ∉ Q := by
    rw [← Ideal.mem_comap, hQ_over]
    intro hmem
    exact hc0 (hcm_res ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  have hfB_notQ : f_B ∉ Q := fun hfQ ↦ hcm_notQ <| by
    have := sub_mem (hfB_sum ▸ hfQ) hsum_Q
    simpa using this
  exact IsLocalization.map_units (Localization.AtPrime Q) (⟨f_B, hfB_notQ⟩ : Q.primeCompl)

/-- **`τ = 1` (`initialForm f = c · Z^m`) curve-blowup `u`-chart unique fiber point**: on the
`u`-chart of the blowup along `Ideal.span {u, z}`, if `f_B ∈ Q` for a prime `Q` lying over `𝔪`,
then `z / u ∈ Q`. -/
theorem curveBlowup_uChart_divBy_z_mem_of_initialForm_X2 (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {f : S} (hf0 : f ≠ 0)
    (hf_curve : f ∈ Ideal.span {u, z} ^ ordMax f)
    {c0 : ResidueField S} (hc0 : c0 ≠ 0)
    (hF : initialForm hdim hspan (ordMax f) (mem_maximalIdeal_pow_ordMax hf0) =
      C c0 * X 2 ^ ordMax f)
    {f_B : (Ideal.span {u, z}).affineBlowup u (Localization.Away u)}
    (hf_eq : algebraMap S _ f = algebraMap S _ u ^ ordMax f * f_B)
    (Q : Ideal ((Ideal.span {u, z}).affineBlowup u (Localization.Away u)))
    [Q.IsPrime] (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S) (hfB_Q : f_B ∈ Q) :
    have hz : z ∈ Ideal.span {u, z} := Ideal.subset_span (by simp)
    (⟨divBy z u, Ideal.divBy_mem_affineBlowup hz⟩ :
      (Ideal.span {u, z}).affineBlowup u (Localization.Away u)) ∈ Q := by
  intro hz
  let I : Ideal S := Ideal.span {u, z}
  let B := I.affineBlowup u (Localization.Away u)
  let m := ordMax f
  obtain ⟨c, hc_eq⟩ := exists_homog_expansion_pair m hf_curve
  obtain ⟨hck_m, hcm_res⟩ := coeff_pair_of_initialForm_X2 hdim hspan
    (mem_maximalIdeal_pow_ordMax hf0) hF hc_eq
  let z_B : B := ⟨divBy z u, Ideal.divBy_mem_affineBlowup hz⟩
  have hzB : algebraMap S B u * z_B = algebraMap S B z := Subtype.ext (algebraMap_mul_divBy z u)
  have hfB_sum : f_B = ∑ k : Fin (m + 1), algebraMap S B (c k) * z_B ^ k.1 := by
    apply ((Ideal.isRegular_algebraMap_affineBlowup (I := I) (a := u)).pow m).left
    dsimp only
    rw [← hf_eq, hc_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← hzB, mul_pow,
      show algebraMap S B u ^ m = algebraMap S B u ^ (m - k.1) * algebraMap S B u ^ k.1 by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]]
    ring
  rw [Fin.sum_univ_castSucc] at hfB_sum
  simp only [Fin.val_last] at hfB_sum
  have hsum_Q : ∑ k : Fin m, algebraMap S B (c k.castSucc) * z_B ^ k.castSucc.1 ∈ Q := by
    refine Ideal.sum_mem Q fun k _ ↦ Ideal.mul_mem_right _ Q ?_
    rw [← Ideal.mem_comap, hQ_over]
    exact hck_m k.castSucc k.2
  have hcm_notQ : algebraMap S B (c (Fin.last m)) ∉ Q := by
    rw [← Ideal.mem_comap, hQ_over]
    intro hmem
    exact hc0 (hcm_res ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  have hlast_Q : algebraMap S B (c (Fin.last m)) * z_B ^ m ∈ Q := by
    have := sub_mem (hfB_sum ▸ hfB_Q) hsum_Q
    simpa using this
  have hz_pow_Q : z_B ^ m ∈ Q := (‹Q.IsPrime›.mem_or_mem hlast_Q).resolve_left hcm_notQ
  exact ‹Q.IsPrime›.mem_of_pow_mem m hz_pow_Q

end CurveBlowupChart

end AlgebraicGeometry
