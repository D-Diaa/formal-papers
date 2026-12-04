/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular

import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Roots
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Multiplicative
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Exhaustive
import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm
import TauCeti.RingTheory.FormalGroup.Logarithm.Basic

/-!
# Valuation-Ring Root Lifting, Supersingular Finiteness, and Ordinary Torsion Reduction

This module establishes the foundational ingredients for elliptic curve isogeny reduction at every
prime `ℓ` (including `ℓ = 2, 3`), under standard Lean axioms:

1. **Root lifting over valuation subrings (`exists_factor_valuationSubring`,
   `exists_root_lift_of_valuationSubring`, `exists_point_lift_of_valuationSubring`)**: for any
   valuation `v` on an algebraically closed field `K` with valuation subring
   `O = v.valuationSubring` and residue map `π : O →+* ResidueField O`, any polynomial `f : O[X]`
   with nonzero reduction `f.map π ≠ 0` lifts every root of `f.map π` in `ResidueField O` to a
   root of `f` in `O` (without requiring `f` to be monic or `v` to be discrete).
2. **Finiteness of supersingular `j`-invariants (`finite_supersingular_jInvariant`)**: over any
   algebraically closed field `k` of prime characteristic `ℓ`, only finitely many `j`-invariants
   arise from supersingular elliptic curves, proved uniformly at every prime `ℓ` via the Tate
   normal form family `tateNormalForm 1 T` and the height-`1` formal group of the nodal cubic
   `y² + xy = x³`.
3. **Ordinary `ℓ^r`-torsion reduction and subgroup classification
   (`natCard_torsionBy_pow_of_isOrdinary`, `reductionHom_torsionBy_surjective`,
   `canonical_and_noncanonical_ell_subgroups`)**: for an integral elliptic curve `W_O` over `O`
   whose reduction `W_k` is ordinary, `reductionHom v` maps `W[n]` surjectively onto `W_k[n]` for
   every `n ≠ 0`. At `n = ℓ`, `W[ℓ]` has cardinality `ℓ²` and `ℓ + 1` order-`ℓ` subgroups: a
   unique canonical subgroup `C₀ = ker(red|_{W[ℓ]})` of order `ℓ` and `ℓ` non-canonical subgroups
   each mapping bijectively onto `W_k[ℓ]`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  **106**, Springer (2009), Chapters III, V, and VII.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton University Press (1985), Chapters 2 and 12.
-/

public section

open IsLocalRing Polynomial TauCeti WeierstrassCurve
open scoped BigOperators WeierstrassCurve

namespace PaperLib.GaloisRepresentation.ModularNewform.OrdinaryTorsionReduction

/-! ### 1. Root Lifting Over Valuation Subrings of Algebraically Closed Fields -/

section RootLifting

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

private lemma map_prod_X_sub_C {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s : Multiset R) :
    ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).map φ =
      (s.map fun r ↦ Polynomial.X - Polynomial.C (φ r)).prod := by
  rw [Polynomial.map_multiset_prod, Multiset.map_map]
  congr 1; exact Multiset.map_congr rfl fun r _ ↦ by simp

private lemma map_prod_one_sub_C_mul_X {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s : Multiset R) :
    ((s.map fun r ↦ 1 - Polynomial.C r * Polynomial.X).prod).map φ =
      (s.map fun r ↦ 1 - Polynomial.C (φ r) * Polynomial.X).prod := by
  rw [Polynomial.map_multiset_prod, Multiset.map_map]
  congr 1; exact Multiset.map_congr rfl fun r _ ↦ by simp

private lemma monic_prod_X_sub_C {R : Type*} [CommRing R] (s : Multiset R) :
    (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.Monic :=
  Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

private lemma natDegree_prod_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] (s : Multiset R) :
    (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
      Polynomial.Monic.natDegree_mul (Polynomial.monic_X_sub_C a) (monic_prod_X_sub_C t),
      Polynomial.natDegree_X_sub_C, ih, add_comm]

/-- A monic quadratic `X² + b X - c` over any commutative ring is monic and (when nontrivial) has
`natDegree = 2`. -/
theorem monic_and_natDegree_quadratic {R : Type*} [CommRing R] (b c : R) :
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C c).Monic ∧
      (Nontrivial R →
        (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C c).natDegree = 2) := by
  have hlt : (Polynomial.C b * Polynomial.X - Polynomial.C c).degree <
      (Polynomial.X ^ 2 : R[X]).degree ∨ Subsingleton R := by
    by_cases hnt : Nontrivial R
    · left
      rw [Polynomial.degree_X_pow]
      have h1 : (Polynomial.C b * Polynomial.X).degree ≤ (1 : WithBot ℕ) :=
        (Polynomial.degree_mul_le _ _).trans
          (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)
      have h2 : (Polynomial.C c).degree ≤ (1 : WithBot ℕ) :=
        Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le 1))
      exact (Polynomial.degree_sub_le _ _).trans_lt
        ((max_le h1 h2).trans_lt (WithBot.coe_lt_coe.mpr Nat.one_lt_two))
    · right; exact not_nontrivial_iff_subsingleton.mp hnt
  have heq : Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C c =
      Polynomial.X ^ 2 + (Polynomial.C b * Polynomial.X - Polynomial.C c) := by ring
  refine ⟨?_, fun hnt ↦ ?_⟩
  · rcases hlt with hdeg | _
    · rw [heq]; exact (Polynomial.monic_X_pow 2).add_of_left hdeg
    · exact Polynomial.monic_of_subsingleton _
  · rcases hlt with hdeg | hsub
    · rw [heq, Polynomial.natDegree_eq_of_degree_eq_some
        ((Polynomial.degree_add_eq_left_of_degree_lt hdeg).trans (Polynomial.degree_X_pow 2))]
    · exact absurd hnt (not_nontrivial_iff_subsingleton.mpr hsub)

/-- **Factorization of a polynomial with nonzero reduction over a valuation subring**: if
`v : Valuation K Γ₀` is a valuation on an algebraically closed field `K`, `O = v.valuationSubring`,
and `f : O[X]` has nonzero reduction `f.map (residue O) ≠ 0`, then `f.map (residue O)` factors
into a nonzero constant times `∏_{r ∈ S_int} (X - C (residue O r))`, where every `r ∈ S_int` is a
root of `f` in `O`. -/
theorem exists_factor_valuationSubring [IsAlgClosed K] (v : Valuation K Γ₀)
    {f : Polynomial v.valuationSubring}
    (hf : f.map (residue v.valuationSubring) ≠ 0) :
    ∃ (u : v.valuationSubring) (S : Multiset v.valuationSubring),
      residue v.valuationSubring u ≠ 0 ∧
      (∀ r ∈ S, f.eval r = 0) ∧
      f.map (residue v.valuationSubring) =
        Polynomial.C (residue v.valuationSubring u) *
          (S.map fun r ↦ Polynomial.X - Polynomial.C (residue v.valuationSubring r)).prod := by
  classical
  let O := v.valuationSubring
  let π := residue O
  let ι := algebraMap O K
  have hι_inj : Function.Injective ι := Subtype.val_injective
  have hf0 : f ≠ 0 := fun h ↦ hf (h ▸ Polynomial.map_zero _)
  let fK : K[X] := f.map ι
  have hfK0 : fK ≠ 0 := fun h ↦
    hf0 (Polynomial.map_injective ι hι_inj (by simpa [fK] using h))
  have hsplit : fK = Polynomial.C fK.leadingCoeff *
      (fK.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.splits fK).natDegree_eq_card_roots.symm).symm
  let R_int : Multiset K := fK.roots.filter fun α ↦ v α ≤ 1
  let R_pole : Multiset K := fK.roots.filter fun α ↦ ¬ v α ≤ 1
  have hroots_eq : fK.roots = R_pole + R_int := by
    rw [add_comm]
    exact (Multiset.filter_add_not (fun α ↦ v α ≤ 1) fK.roots).symm
  let S_int : Multiset O := R_int.pmap
    (fun α (h : α ∈ R_int) ↦ ⟨α, (v.mem_valuationSubring_iff α).mpr (Multiset.mem_filter.mp h).2⟩)
    (fun _ h ↦ h)
  have hS_int_map : S_int.map ι = R_int := by
    have h1 := Multiset.map_pmap
      (g := ⇑ι)
      (f := fun α (h : α ∈ R_int) ↦
        (⟨α, (v.mem_valuationSubring_iff α).mpr (Multiset.mem_filter.mp h).2⟩ : O))
      R_int (fun _ h ↦ h)
    simpa [S_int, ι, Multiset.pmap_eq_map] using h1
  have hpole_inv : ∀ α ∈ R_pole, v α⁻¹ < 1 ∧ α ≠ 0 := fun α hα ↦ by
    have hgt : 1 < v α := lt_of_not_ge (Multiset.mem_filter.mp hα).2
    have hα0 : α ≠ 0 := by
      rintro rfl
      rw [map_zero] at hgt
      exact not_lt_of_ge zero_le hgt
    have hvpos : 0 < v α := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hα0)
    refine ⟨?_, hα0⟩
    rw [map_inv₀]
    exact (inv_lt_one₀ hvpos).mpr hgt
  let S_pole : Multiset O := R_pole.pmap
    (fun α (h : α ∈ R_pole) ↦ ⟨α⁻¹, (v.mem_valuationSubring_iff α⁻¹).mpr (hpole_inv α h).1.le⟩)
    (fun _ h ↦ h)
  have hS_pole_zero : ∀ s ∈ S_pole, π s = 0 := fun s hs ↦ by
    rcases Multiset.mem_pmap.mp hs with ⟨α, hα, rfl⟩
    exact (residue_eq_zero_iff _).mpr ((Valuation.mem_maximalIdeal_iff (v := v)).mpr
      (hpole_inv α hα).1)
  let g_int : O[X] := (S_int.map fun r ↦ Polynomial.X - Polynomial.C r).prod
  let g_pole : O[X] := (S_pole.map fun s ↦ 1 - Polynomial.C s * Polynomial.X).prod
  let h : O[X] := g_pole * g_int
  have hg_pole_π : g_pole.map π = 1 := by
    rw [map_prod_one_sub_C_mul_X]
    refine Multiset.prod_eq_one fun p hp ↦ ?_
    rcases Multiset.mem_map.mp hp with ⟨s, hs, rfl⟩
    rw [hS_pole_zero s hs, map_zero, zero_mul, sub_zero]
  have hh_π : h.map π = (S_int.map fun r ↦ Polynomial.X - Polynomial.C (π r)).prod := by
    rw [Polynomial.map_mul, hg_pole_π, one_mul, map_prod_X_sub_C]
  let d : ℕ := S_int.card
  have hhd_π : π (h.coeff d) = 1 := by
    rw [← Polynomial.coeff_map, hh_π]
    have hmap_eq : (S_int.map fun r ↦ Polynomial.X - Polynomial.C (π r)) =
        (S_int.map π).map (fun c ↦ Polynomial.X - Polynomial.C c) := by
      rw [Multiset.map_map]; rfl
    have hmon : (S_int.map fun r ↦ Polynomial.X - Polynomial.C (π r)).prod.Monic := by
      rw [hmap_eq]; exact monic_prod_X_sub_C (S_int.map π)
    have hdeg : (S_int.map fun r ↦ Polynomial.X - Polynomial.C (π r)).prod.natDegree = d := by
      rw [hmap_eq, natDegree_prod_X_sub_C, Multiset.card_map]
    rw [← hdeg]
    exact hmon.leadingCoeff
  have hhd_unit : IsUnit (h.coeff d) := by
    rw [← notMem_maximalIdeal]
    intro hmem
    exact one_ne_zero (hhd_π.symm.trans ((residue_eq_zero_iff _).mpr hmem))
  have hgpole_K : g_pole.map ι =
      Polynomial.C (R_pole.map fun α ↦ -α⁻¹).prod *
        (R_pole.map fun α ↦ Polynomial.X - Polynomial.C α).prod := by
    rw [map_prod_one_sub_C_mul_X, map_multiset_prod Polynomial.C, Multiset.map_map]
    have hpmap : (S_pole.map fun s ↦ 1 - Polynomial.C (ι s) * Polynomial.X) =
        R_pole.pmap (fun α (_ : α ∈ R_pole) ↦ 1 - Polynomial.C α⁻¹ * Polynomial.X)
          (fun _ h ↦ h) := by
      simpa [S_pole, ι] using Multiset.map_pmap
        (f := fun α (h : α ∈ R_pole) ↦
          (⟨α⁻¹, (v.mem_valuationSubring_iff α⁻¹).mpr (hpole_inv α h).1.le⟩ : O))
        (g := fun s : O ↦ 1 - Polynomial.C (ι s) * Polynomial.X) R_pole (fun _ h ↦ h)
    rw [hpmap, Multiset.pmap_eq_map, ← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun α hα ↦ ?_
    have hα0 : α ≠ 0 := (hpole_inv α hα).2
    simp only [Function.comp_apply]
    rw [mul_sub, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ hα0]
    simp only [Polynomial.C_neg, map_one]
    ring
  have hgint_K : g_int.map ι = (R_int.map fun α ↦ Polynomial.X - Polynomial.C α).prod := by
    rw [map_prod_X_sub_C]
    have hmap_eq : (S_int.map fun r ↦ Polynomial.X - Polynomial.C (ι r)) =
        (S_int.map ι).map (fun α ↦ Polynomial.X - Polynomial.C α) := by
      rw [Multiset.map_map]; rfl
    rw [hmap_eq, hS_int_map]
  let c : K := (R_pole.map fun α ↦ -α⁻¹).prod
  have hc0 : c ≠ 0 := by
    intro h0
    rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨α, hα, hαeq⟩
    exact neg_ne_zero.mpr (inv_ne_zero (hpole_inv α hα).2) hαeq
  have hh_K : h.map ι = Polynomial.C c *
      (fK.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod := by
    rw [Polynomial.map_mul, hgpole_K, hgint_K, mul_assoc, hroots_eq, Multiset.map_add,
      Multiset.prod_add]
  let uK : K := fK.leadingCoeff * c⁻¹
  have hfK_eq : fK = Polynomial.C uK * h.map ι := by
    rw [hsplit, hh_K, ← mul_assoc, ← Polynomial.C_mul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
  let u : O := f.coeff d * ((hhd_unit.unit⁻¹ : Oˣ) : O)
  have hu_K : ι u = uK := by
    have hcoeff := congrArg (fun p : K[X] ↦ p.coeff d) hfK_eq
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map] at hcoeff
    have hhd_K0 : ι (h.coeff d) ≠ 0 := (hhd_unit.map ι).ne_zero
    apply mul_right_cancel₀ hhd_K0
    calc ι u * ι (h.coeff d) = ι (f.coeff d * (h.coeff d * ((hhd_unit.unit⁻¹ : Oˣ) : O))) := by
          simp only [u, map_mul]
          ring
      _ = ι (f.coeff d) := by rw [hhd_unit.mul_val_inv, mul_one]
      _ = uK * ι (h.coeff d) := hcoeff
  have hf_eq : f = Polynomial.C u * h := by
    apply Polynomial.map_injective ι hι_inj
    rw [Polynomial.map_mul, Polynomial.map_C, hu_K]
    exact hfK_eq
  have hf_π : f.map π = Polynomial.C (π u) *
      (S_int.map fun r ↦ Polynomial.X - Polynomial.C (π r)).prod := by
    rw [hf_eq, Polynomial.map_mul, Polynomial.map_C, hh_π]
  have hu_π : π u ≠ 0 := by
    intro h0
    have h0' : f.map π = 0 := by rw [hf_π, h0, map_zero, zero_mul]
    exact hf h0'
  refine ⟨u, S_int, hu_π, fun r hr ↦ ?_, hf_π⟩
  apply hι_inj
  rw [map_zero, ← Polynomial.eval_map_apply]
  have hmem : ι r ∈ R_int := hS_int_map ▸ Multiset.mem_map_of_mem ι hr
  exact Polynomial.IsRoot.def.mp ((Polynomial.mem_roots hfK0).mp (Multiset.mem_filter.mp hmem).1)

/-- **Root lifting over valuation subrings**: for any valuation `v` on an algebraically closed
field `K`, every root of the nonzero reduction `f.map (residue v.valuationSubring)` lifts to a
root of `f` in `v.valuationSubring`. -/
theorem exists_root_lift_of_valuationSubring [IsAlgClosed K] (v : Valuation K Γ₀)
    {f : Polynomial v.valuationSubring}
    (hf : f.map (residue v.valuationSubring) ≠ 0)
    {xbar : ResidueField v.valuationSubring}
    (hxbar : (f.map (residue v.valuationSubring)).eval xbar = 0) :
    ∃ x : v.valuationSubring, f.eval x = 0 ∧ residue v.valuationSubring x = xbar := by
  obtain ⟨u, S, hu, hSroot, hfac⟩ := exists_factor_valuationSubring v hf
  rw [hfac, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hxbar
  have hprod0 := hxbar.resolve_left hu
  rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hprod0
  rcases Multiset.mem_map.mp hprod0 with ⟨p, hp, hpeval⟩
  rcases Multiset.mem_map.mp hp with ⟨r, hr, rfl⟩
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hpeval
  exact ⟨r, hSroot r hr, hpeval.symm⟩

/-- Lifting an affine point of the reduced curve `W_k` to an integral affine point of `W_O` over
the valuation subring `v.valuationSubring` of an algebraically closed field `K`. -/
theorem exists_point_lift_of_valuationSubring [IsAlgClosed K] (v : Valuation K Γ₀)
    (W_O : WeierstrassCurve v.valuationSubring) {xbar ybar : ResidueField v.valuationSubring}
    (heq : (W_O.map (residue v.valuationSubring)).toAffine.Equation xbar ybar) :
    ∃ x y : v.valuationSubring,
      W_O.toAffine.Equation x y ∧
      residue v.valuationSubring x = xbar ∧
      residue v.valuationSubring y = ybar := by
  let O := v.valuationSubring
  let π := residue O
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (R := O) xbar
  let g : O[X] := Polynomial.X ^ 2 +
    Polynomial.C (W_O.a₁ * x + W_O.a₃) * Polynomial.X -
    Polynomial.C (x ^ 3 + W_O.a₂ * x ^ 2 + W_O.a₄ * x + W_O.a₆)
  have hg_mon : g.Monic := (monic_and_natDegree_quadratic _ _).1
  have hg_eval : (g.map π).eval ybar = 0 := by
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    have hx' : π x = xbar := hx
    simp only [g, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      map_add, map_mul, map_pow, hx']
    simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at heq
    change ybar ^ 2 + π W_O.a₁ * xbar * ybar + π W_O.a₃ * ybar =
      xbar ^ 3 + π W_O.a₂ * xbar ^ 2 + π W_O.a₄ * xbar + π W_O.a₆ at heq
    linear_combination heq
  obtain ⟨y, hy0, hyπ⟩ := exists_root_lift_of_valuationSubring v (hg_mon.map π).ne_zero hg_eval
  refine ⟨x, y, ?_, hx, hyπ⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [g, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] at hy0
  linear_combination hy0

end RootLifting

/-! ### 2. Finiteness of Supersingular `j`-Invariants at Every Prime -/

section SupersingularFinite

private lemma tateNormalForm_one_invariants {R : Type*} [CommRing R] (b : R) :
    (WeierstrassCurve.tateNormalForm (1 : R) b).c₄ = 1 - 16 * b + 16 * b ^ 2 ∧
    (WeierstrassCurve.tateNormalForm (1 : R) b).Δ = b ^ 4 * (1 - 16 * b) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.tateNormalForm_a₁,
    WeierstrassCurve.tateNormalForm_a₂, WeierstrassCurve.tateNormalForm_a₃,
    WeierstrassCurve.tateNormalForm_a₄, WeierstrassCurve.tateNormalForm_a₆]
  constructor <;> ring

private lemma exists_tateNormalForm_one_j_eq {k : Type*} [Field k] [IsAlgClosed k]
    {j₀ : k} (hj₀ : j₀ ≠ 0) :
    ∃ (t : k) (he : (WeierstrassCurve.tateNormalForm (1 : k) t).IsElliptic),
      @WeierstrassCurve.j k _ (WeierstrassCurve.tateNormalForm (1 : k) t) he = j₀ := by
  let P : k[X] := (1 - 16 * Polynomial.X + 16 * Polynomial.X ^ 2) ^ 3 -
    Polynomial.C j₀ * Polynomial.X ^ 4 * (1 - 16 * Polynomial.X)
  have hP_nonconst : 0 < P.degree := by
    by_cases h16 : (16 : k) = 0
    · have hPeq : P = Polynomial.C (-j₀) * Polynomial.X ^ 4 + 1 := by
        have h16p : (16 : k[X]) = 0 := by
          rw [show (16 : k[X]) = Polynomial.C (16 : k) from rfl, h16, map_zero]
        dsimp only [P]; rw [h16p, map_neg]; ring
      rw [hPeq]
      have hdeg : (Polynomial.C (-j₀) * Polynomial.X ^ 4).degree = (4 : WithBot ℕ) :=
        Polynomial.degree_C_mul_X_pow 4 (neg_ne_zero.mpr hj₀)
      have hdeg1 : (1 : k[X]).degree < (Polynomial.C (-j₀) * Polynomial.X ^ 4).degree := by
        rw [hdeg, Polynomial.degree_one]; norm_num
      rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg1, hdeg]; norm_num
    · have hP6 : P.coeff 6 = (16 : k) ^ 3 := by
        have hexp : P = Polynomial.C (1 : k) + Polynomial.C (-48 : k) * Polynomial.X +
            Polynomial.C (816 : k) * Polynomial.X ^ 2 +
            Polynomial.C (-5632 : k) * Polynomial.X ^ 3 +
            Polynomial.C (13056 - j₀) * Polynomial.X ^ 4 +
            Polynomial.C (-12288 + 16 * j₀) * Polynomial.X ^ 5 +
            Polynomial.C (4096 : k) * Polynomial.X ^ 6 := by
          dsimp only [P]
          simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_one]
          ring
        rw [hexp]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C]
        norm_num
      have hne0 : P.coeff 6 ≠ 0 := by rw [hP6]; exact pow_ne_zero 3 h16
      exact lt_of_lt_of_le (by norm_num : (0 : WithBot ℕ) < (6 : ℕ))
        (Polynomial.le_degree_of_ne_zero hne0)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P (ne_of_gt hP_nonconst)
  rw [Polynomial.IsRoot.def] at ht
  have hP_eval : (1 - 16 * t + 16 * t ^ 2) ^ 3 - j₀ * t ^ 4 * (1 - 16 * t) = 0 := by
    simpa [P] using ht
  have hΔ_ne : t ^ 4 * (1 - 16 * t) ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with ht0 | h16t
    · have ht' : t = 0 := eq_zero_of_pow_eq_zero ht0
      rw [ht'] at hP_eval
      norm_num at hP_eval
    · have h16t' : 16 * t = 1 := (sub_eq_zero.mp h16t).symm
      have hval : 1 - 16 * t + 16 * t ^ 2 = t := by
        linear_combination t * h16t' - h16t'
      rw [hval, h16t, mul_zero, sub_zero] at hP_eval
      have ht0 : t = 0 := eq_zero_of_pow_eq_zero hP_eval
      rw [ht0, mul_zero] at h16t'
      exact zero_ne_one h16t'
  have hinv := tateNormalForm_one_invariants t
  have hΔ : (WeierstrassCurve.tateNormalForm (1 : k) t).Δ ≠ 0 := hinv.2.symm ▸ hΔ_ne
  let he : (WeierstrassCurve.tateNormalForm (1 : k) t).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  refine ⟨t, he, ?_⟩
  change (((WeierstrassCurve.tateNormalForm (1 : k) t).Δ'⁻¹ : kˣ) : k) *
    (WeierstrassCurve.tateNormalForm (1 : k) t).c₄ ^ 3 = j₀
  have hΔ' :
      (((WeierstrassCurve.tateNormalForm (1 : k) t).Δ' : kˣ) : k) = t ^ 4 * (1 - 16 * t) := by
    rw [WeierstrassCurve.coe_Δ']; exact hinv.2
  rw [hinv.1, mul_comm, Units.val_inv_eq_inv_val, ← div_eq_mul_inv, hΔ', div_eq_iff hΔ_ne]
  linear_combination hP_eval

/-- **Finiteness of supersingular `j`-invariants at every prime `ℓ`**: over an algebraically closed
field `k` of prime characteristic `ℓ` (including `ℓ = 2, 3`), only finitely many `j`-invariants in
`k` arise from supersingular elliptic curves. -/
theorem finite_supersingular_jInvariant (k : Type*) [Field k] [IsAlgClosed k]
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [CharP k ℓ] :
    {j : k | ∃ (W : WeierstrassCurve k) (_ : W.IsElliptic),
      W.IsSupersingular ℓ ∧ W.j = j}.Finite := by
  classical
  let W_poly : WeierstrassCurve k[X] := WeierstrassCurve.tateNormalForm 1 Polynomial.X
  let H : k[X] := PowerSeries.coeff (ℓ - 1)
    (WeierstrassCurve.formalGroup W_poly).invariantDifferential
  have hH_eval (t : k) : H.eval t = PowerSeries.coeff (ℓ - 1)
      (WeierstrassCurve.formalGroup
        (WeierstrassCurve.tateNormalForm (1 : k) t)).invariantDifferential := by
    have hmap : W_poly.map (Polynomial.evalRingHom t) =
        WeierstrassCurve.tateNormalForm (1 : k) t := by
      ext <;> simp [W_poly]
    change (Polynomial.evalRingHom t) (PowerSeries.coeff (ℓ - 1)
        (WeierstrassCurve.formalGroup W_poly).invariantDifferential) = _
    rw [← PowerSeries.coeff_map, FormalGroup.map_invariantDifferential,
      ← WeierstrassCurve.map_formalGroup, hmap]
  have hH0 : H.eval 0 ≠ 0 := by
    rw [hH_eval 0]
    have hht :
        (WeierstrassCurve.formalGroup (WeierstrassCurve.tateNormalForm (1 : k) 0)).height ℓ = 1 :=
      WeierstrassCurve.height_formalGroup_eq_one (by simp) (by simp) (by simp) (by simp) (by simp)
    exact (WeierstrassCurve.height_formalGroup_eq_one_iff
      (W := WeierstrassCurve.tateNormalForm (1 : k) 0)).mp hht
  have hH_ne : H ≠ 0 := fun h ↦ hH0 (by rw [h, Polynomial.eval_zero])
  let S : Finset k := insert 0 (H.roots.toFinset.image fun t ↦
    if h : (WeierstrassCurve.tateNormalForm (1 : k) t).IsElliptic then
      @WeierstrassCurve.j k _ (WeierstrassCurve.tateNormalForm (1 : k) t) h
    else 0)
  refine S.finite_toSet.subset ?_
  rintro j ⟨W, hW, hss, rfl⟩
  rw [Finset.mem_coe]
  by_cases hj0 : W.j = 0
  · rw [hj0]; exact Finset.mem_insert_self 0 _
  · apply Finset.mem_insert_of_mem
    obtain ⟨t, he, hjt⟩ := exists_tateNormalForm_one_j_eq hj0
    obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq
      (E := WeierstrassCurve.tateNormalForm (1 : k) t) (E' := W) hjt
    have hss_t : (WeierstrassCurve.tateNormalForm (1 : k) t).IsSupersingular ℓ := by
      rwa [← hC, WeierstrassCurve.isSupersingular_variableChange_iff] at hss
    have hHt : H.eval t = 0 := by
      rw [hH_eval t]
      exact (WeierstrassCurve.isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero
        (W := WeierstrassCurve.tateNormalForm (1 : k) t)).mp hss_t
    refine Finset.mem_image.mpr ⟨t, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hH_ne).mpr hHt), ?_⟩
    simp [he, hjt]

end SupersingularFinite

/-! ### 3. Ordinary `ℓ^r`-Torsion Reduction and Subgroup Classification -/

section TorsionReduction

variable {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ₀]

/-- Over an algebraically closed field `k` of prime characteristic `ℓ`, an ordinary elliptic curve
`W_k` has `Nat.card (W_k[ℓ^r]) = ℓ^r` for every `r ≥ 1`. -/
theorem natCard_torsionBy_pow_of_isOrdinary {k : Type*} [Field k] [IsAlgClosed k] [DecidableEq k]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [CharP k ℓ] (W_k : WeierstrassCurve k) [W_k.IsElliptic]
    (hord : W_k.IsOrdinary ℓ) {r : ℕ} (hr : r ≠ 0) :
    Nat.card (AddSubgroup.torsionBy W_k.toAffine.Point ((ℓ ^ r : ℕ) : ℤ)) = ℓ ^ r := by
  have _ : ExpChar k ℓ := .prime hℓ.out
  have hne : ((ℓ ^ r : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero r hℓ.out.ne_zero
  let φ := TauCeti.Isogeny.mulByIntIsogenyOfNeZero W_k.toAffine hne
  have hsep : φ.separableDegree = ℓ ^ r := by
    have := (W_k.isOrdinary_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq ℓ hℓ.out hr).mp hord
    simpa [φ] using this
  let Wa := W_k.toAffine
  obtain ⟨m, Φ, hfinΦ, C, hC, _, hcardΦ, hfac⟩ :=
    Wa.exists_variableChangeIsogeny_comp_veluIsogeny_comp_iterateRelativeFrobeniusIsogeny_eq ℓ φ
  let W_m_wc : WeierstrassCurve k := W_k.map (iterateFrobenius k ℓ m)
  let W_m := W_m_wc.toAffine
  have hσm_aux : ∀ n : ℕ, (((frobeniusEquiv k ℓ) ^ n : k ≃+* k) : k →+* k) =
      iterateFrobenius k ℓ n := fun n ↦ by
    induction n with
    | zero => ext x; simp
    | succ j ih =>
      ext x
      change ((frobeniusEquiv k ℓ ^ j) ((frobeniusEquiv k ℓ) x)) = iterateFrobenius k ℓ (j + 1) x
      rw [show (frobeniusEquiv k ℓ ^ j) ((frobeniusEquiv k ℓ) x) =
          iterateFrobenius k ℓ j (x ^ ℓ) from by
        simpa [frobeniusEquiv_def, frobenius_def] using RingHom.congr_fun ih (x ^ ℓ)]
      simp only [iterateFrobenius_def, ← pow_mul, pow_succ']
  let σm : k ≃+* k := (frobeniusEquiv k ℓ) ^ m
  have hσm : (σm : k →+* k) = iterateFrobenius k ℓ m := hσm_aux m
  have hW_inv_wc : W_m_wc.map (σm.symm : k →+* k) = W_k := by
    rw [WeierstrassCurve.map_map]
    have hcomp : (σm.symm : k →+* k).comp (iterateFrobenius k ℓ m) = RingHom.id k := by
      rw [← hσm]; exact RingEquiv.symm_comp σm
    rw [hcomp, WeierstrassCurve.map_id]
  let σm_inv : k →+* k := (σm.symm : k →+* k)
  let eMap : W_k.toAffine.Point ≃+ W_m.Point :=
    { toFun := WeierstrassCurve.Affine.Point.mapAlong (iterateFrobenius k ℓ m)
        (iterateFrobenius k ℓ m).injective
      invFun := fun Q ↦ cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point) hW_inv_wc)
        (WeierstrassCurve.Affine.Point.mapAlong σm_inv σm_inv.injective Q)
      left_inv := fun P ↦ by
        dsimp only
        cases P with
        | zero =>
          rw [← WeierstrassCurve.Affine.Point.zero_def,
            WeierstrassCurve.Affine.Point.mapAlong_zero,
            WeierstrassCurve.Affine.Point.mapAlong_zero,
            WeierstrassCurve.Affine.Point.cast_zero hW_inv_wc]
        | some x y h =>
          have h1 : σm_inv (iterateFrobenius k ℓ m x) = x := by
            change σm.symm (iterateFrobenius k ℓ m x) = x
            rw [← hσm]; exact σm.symm_apply_apply x
          have h2 : σm_inv (iterateFrobenius k ℓ m y) = y := by
            change σm.symm (iterateFrobenius k ℓ m y) = y
            rw [← hσm]; exact σm.symm_apply_apply y
          rw [WeierstrassCurve.Affine.Point.mapAlong_some,
            WeierstrassCurve.Affine.Point.mapAlong_some,
            WeierstrassCurve.Affine.Point.cast_some hW_inv_wc]
          simp only [h1, h2]
      right_inv := fun Q ↦ by
        dsimp only
        cases Q with
        | zero =>
          rw [← WeierstrassCurve.Affine.Point.zero_def,
            WeierstrassCurve.Affine.Point.mapAlong_zero,
            WeierstrassCurve.Affine.Point.cast_zero hW_inv_wc,
            WeierstrassCurve.Affine.Point.mapAlong_zero]
        | some x y h =>
          have h1 : iterateFrobenius k ℓ m (σm_inv x) = x := by
            change iterateFrobenius k ℓ m (σm.symm x) = x
            rw [← hσm]; exact σm.apply_symm_apply x
          have h2 : iterateFrobenius k ℓ m (σm_inv y) = y := by
            change iterateFrobenius k ℓ m (σm.symm y) = y
            rw [← hσm]; exact σm.apply_symm_apply y
          rw [WeierstrassCurve.Affine.Point.mapAlong_some,
            WeierstrassCurve.Affine.Point.cast_some hW_inv_wc,
            WeierstrassCurve.Affine.Point.mapAlong_some]
          simp only [h1, h2]
      map_add' := WeierstrassCurve.Affine.Point.mapAlong_add _ _ }
  let eFr : W_k.toAffine.Point ≃+ (W_m⁄k).toAffine.Point :=
    eMap.trans (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_m)
  have hmem_iff : ∀ P : W_k.toAffine.Point,
      P ∈ AddSubgroup.torsionBy W_k.toAffine.Point ((ℓ ^ r : ℕ) : ℤ) ↔ eFr P ∈ Φ := fun P ↦ by
    have hmul : (TauCeti.Isogeny.Hom.ofIsogeny φ).pointMap P = ((ℓ ^ r : ℕ) : ℤ) • P := by
      change (TauCeti.Isogeny.Hom.ofIsogeny
        (TauCeti.Isogeny.mulByIntIsogeny W_k.toAffine _)).pointMap P = _
      rw [TauCeti.Isogeny.ofIsogeny_mulByIntIsogeny, TauCeti.Isogeny.Hom.zsmul_pointMap,
        TauCeti.Isogeny.Hom.id_pointMap]
    rw [AddSubgroup.torsionBy.nsmul_iff, ← natCast_zsmul, ← hmul, ← hfac,
      ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
      ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
      TauCeti.Isogeny.Hom.comp_pointMap, TauCeti.Isogeny.Hom.comp_pointMap,
      TauCeti.Isogeny.pointMap_iterateRelativeFrobeniusIsogeny]
    have hCinv : C⁻¹ • W_k.toAffine = (W_m.veluCurve Φ).toAffine := by
      rw [← hC, inv_smul_smul]
    have hvc_inj : Function.Injective
        (TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.variableChangeIsogeny C hC)).pointMap := by
      intro A B hAB
      have hcomp := congrArg
        (TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.variableChangeIsogeny C⁻¹ hCinv)).pointMap
        hAB
      simp only [← TauCeti.Isogeny.Hom.comp_pointMap,
        TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
        TauCeti.Isogeny.variableChangeIsogeny_inv_comp C hC hCinv,
        ← TauCeti.Isogeny.Hom.id_def, TauCeti.Isogeny.Hom.id_pointMap] at hcomp
      exact hcomp
    rw [← TauCeti.Isogeny.Hom.pointMap_zero
        (TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.variableChangeIsogeny C hC)),
      hvc_inj.eq_iff, TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
      ← TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero,
      WeierstrassCurve.Affine.ker_veluIsogeny]
    rfl
  let eTor : AddSubgroup.torsionBy W_k.toAffine.Point ((ℓ ^ r : ℕ) : ℤ) ≃ Φ :=
    { toFun := fun P ↦ ⟨eFr P.1, (hmem_iff P.1).mp P.2⟩
      invFun := fun Q ↦ ⟨eFr.symm Q.1, (hmem_iff _).mpr (by simp [Q.2])⟩
      left_inv := fun P ↦ Subtype.ext (eFr.symm_apply_apply P.1)
      right_inv := fun Q ↦ Subtype.ext (eFr.apply_symm_apply Q.1) }
  rw [Nat.card_congr eTor, hcardΦ, hsep]

/-- **Surjectivity of `n`-torsion reduction**: if `W_O` is an elliptic curve over
`v.valuationSubring` (`K` algebraically closed) reducing to an elliptic curve `W_k`, then every
`n`-torsion point (`n ≠ 0`) of `W_k` lifts to an `n`-torsion point of `W(K)`. -/
theorem reductionHom_torsionBy_surjective [DecidableEq K] (v : Valuation K Γ₀)
    [DecidableEq (ResidueField v.valuationSubring)]
    (W_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic]
    (n : ℕ) (hn : n ≠ 0) :
    let W := (W_O.baseChange K).toAffine
    have _ : WeierstrassCurve.IsIntegral v.valuationSubring W := ⟨W_O, rfl⟩
    have hmod : integralModel v.valuationSubring (W_O.baseChange K) = W_O :=
      integralModel_baseChange_self (R := v.valuationSubring) W_O
    have _ : (integralModel v.valuationSubring W).IsElliptic := hmod.symm ▸ ‹W_O.IsElliptic›
    ∀ Q : ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toAffine.Point,
      n • Q = 0 →
      ∃ P : W.Point, n • P = 0 ∧ WeierstrassCurve.Affine.Point.reductionHom v P = Q := by
  intro W _ hmod _ Q hQn
  let O := v.valuationSubring
  let π := residue O
  let W_k := (integralModel O W).map π
  have hWk_ell : W_k.IsElliptic := inferInstance
  have hWk_O : W_k = W_O.map π := congrArg (fun E ↦ E.map π) hmod
  cases Q with
  | zero => exact ⟨0, nsmul_zero n, map_zero _⟩
  | some xbar ybar hQ =>
    have hΨ_eval : (W_k.ΨSq (n : ℤ)).eval xbar = 0 := by
      have hz : (n : ℤ) • (WeierstrassCurve.Affine.Point.some xbar ybar hQ : W_k.toAffine.Point) =
          0 := by simpa [natCast_zsmul] using hQn
      exact (W_k.eval_ΨSq_eq_zero_iff_zsmul_eq_zero hQ (n : ℤ)).mpr
        (by rw [WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero]; exact hz)
    have hΨ_ne : W_k.ΨSq (n : ℤ) ≠ 0 :=
      W_k.ΨSq_ne_zero_of_Δ_ne_zero hWk_ell.isUnit.ne_zero (by exact_mod_cast hn)
    have hΨ_map : (W_O.ΨSq (n : ℤ)).map π = W_k.ΨSq (n : ℤ) := by
      rw [hWk_O, WeierstrassCurve.map_ΨSq]
    obtain ⟨x, hxΨ, hxπ⟩ := exists_root_lift_of_valuationSubring v (hΨ_map.symm ▸ hΨ_ne)
      (hΨ_map.symm ▸ hΨ_eval)
    let g : O[X] := Polynomial.X ^ 2 +
      Polynomial.C (W_O.a₁ * x + W_O.a₃) * Polynomial.X -
      Polynomial.C (x ^ 3 + W_O.a₂ * x ^ 2 + W_O.a₄ * x + W_O.a₆)
    have hg_mon : g.Monic := (monic_and_natDegree_quadratic _ _).1
    have hg_eval : (g.map π).eval ybar = 0 := by
      have heq : W_k.toAffine.Equation xbar ybar := hQ.1
      have hxπ' : π x = xbar := hxπ
      rw [hWk_O, WeierstrassCurve.Affine.equation_iff] at heq
      simp only [g, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        map_add, map_mul, map_pow, hxπ']
      simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at heq
      linear_combination heq
    obtain ⟨y, hy0, hyπ⟩ := exists_root_lift_of_valuationSubring v (hg_mon.map π).ne_zero hg_eval
    have hxy_O : W_O.toAffine.Equation x y := by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [g, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hy0
      linear_combination hy0
    have hxy_K : W.Equation (x : K) (y : K) := by
      simpa [W, WeierstrassCurve.baseChange] using hxy_O.map (algebraMap O K)
    have hP_ns : W.Nonsingular (x : K) (y : K) :=
      (W.equation_iff_nonsingular_of_Δ_ne_zero (W_O.baseChange K).isUnit_Δ.ne_zero).mp hxy_K
    have hPn : n • (WeierstrassCurve.Affine.Point.some (x : K) (y : K) hP_ns : W.Point) = 0 := by
      have hΨK : ((W_O.baseChange K).ΨSq (n : ℤ)).eval (x : K) = 0 := by
        rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq]
        change ((W_O.ΨSq (n : ℤ)).map (algebraMap O K)).eval (algebraMap O K x) = 0
        rw [Polynomial.eval_map_apply, hxΨ, map_zero]
      have hz := ((W_O.baseChange K).eval_ΨSq_eq_zero_iff_zsmul_eq_zero hP_ns (n : ℤ)).mp hΨK
      rw [WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul] at hz
      exact hz
    refine ⟨WeierstrassCurve.Affine.Point.some (x : K) (y : K) hP_ns, hPn, ?_⟩
    have hvx : v (x : K) ≤ 1 := (v.mem_valuationSubring_iff _).mp x.2
    have hvy : v (y : K) ≤ 1 :=
      WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one v hP_ns.1 hvx
    have hvy_eq : (⟨(y : K), (v.mem_valuationSubring_iff _).mpr hvy⟩ : O) = y := Subtype.ext rfl
    have hvx_eq : (⟨(x : K), (v.mem_valuationSubring_iff _).mpr hvx⟩ : O) = x := Subtype.ext rfl
    have h1 : π ⟨(x : K), (v.mem_valuationSubring_iff _).mpr hvx⟩ = xbar := by
      rw [hvx_eq]; exact hxπ
    have h2 : π ⟨(y : K), (v.mem_valuationSubring_iff _).mpr hvy⟩ = ybar := by
      rw [hvy_eq]; exact hyπ
    have hQ' : W_k.toAffine.Nonsingular (π ⟨(x : K), (v.mem_valuationSubring_iff _).mpr hvx⟩)
        (π ⟨(y : K), (v.mem_valuationSubring_iff _).mpr hvy⟩) := by
      rw [h1, h2]; exact hQ
    rw [WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v hP_ns hvx hQ']
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨h1, h2⟩

private lemma eq_of_le_of_natCard_eq {G : Type*} [AddCommGroup G]
    {H₁ H₂ : AddSubgroup G} [Finite H₂] (hle : H₁ ≤ H₂) (hcard : Nat.card H₁ = Nat.card H₂) :
    H₁ = H₂ := by
  let _ := Fintype.ofFinite H₂
  let inc : H₁ → H₂ := fun x ↦ ⟨x.1, hle x.2⟩
  have hinc_inj : Function.Injective inc := fun _ _ h ↦
    Subtype.ext (congrArg (fun a : H₂ ↦ (a : G)) h)
  have _ : Finite H₁ := Finite.of_injective inc hinc_inj
  let _ := Fintype.ofFinite H₁
  have hbij : Function.Bijective inc :=
    (Fintype.bijective_iff_injective_and_card inc).mpr
      ⟨hinc_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]⟩
  ext y
  exact ⟨fun hy ↦ hle hy, fun hy ↦ by
    obtain ⟨z, hz⟩ := hbij.2 ⟨y, hy⟩
    have hzy : (z : G) = y := congrArg (fun a : H₂ ↦ (a : G)) hz
    exact hzy ▸ z.2⟩

/-- Counting order-`ℓ` subgroups of an elementary abelian group `T ≃+ ZMod ℓ × ZMod ℓ`: there are
exactly `ℓ + 1` subgroups of cardinality `ℓ`. -/
private theorem natCard_order_prime_subgroups_of_equiv_prod {G : Type*} [AddCommGroup G]
    {T : AddSubgroup G} {ℓ : ℕ} (hℓ : ℓ.Prime) (e : T ≃+ ZMod ℓ × ZMod ℓ) :
    Nat.card {C : AddSubgroup G // C ≤ T ∧ Nat.card C = ℓ} = ℓ + 1 := by
  classical
  have _ : Fact ℓ.Prime := ⟨hℓ⟩
  have _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have _ : Finite T := Finite.of_equiv _ e.symm.toEquiv
  have hcardT : Nat.card T = ℓ ^ 2 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, sq]
  have hT_ord : ∀ x : T, x ≠ 0 → addOrderOf x.1 = ℓ := fun x hx ↦ by
    have hℓx : ℓ • x.1 = 0 := by
      have h0 : ℓ • e x = 0 := by
        ext <;> simp
      have h1 : ℓ • x = 0 := e.injective (by rw [map_nsmul, h0, map_zero])
      exact congrArg (fun a : T ↦ (a : G)) h1
    exact addOrderOf_eq_prime hℓx (fun h0 ↦ hx (Subtype.ext h0))
  let F_sub := {C : AddSubgroup G // C ≤ T ∧ Nat.card C = ℓ}
  let φ : {x : T // x ≠ 0} → F_sub := fun x ↦
    ⟨AddSubgroup.zmultiples x.1.1,
      AddSubgroup.zmultiples_le.mpr x.1.2,
      by rw [Nat.card_zmultiples, hT_ord x.1 x.2]⟩
  have hφ_surj : Function.Surjective φ := fun ⟨C, hCT, hCcard⟩ ↦ by
    have hCne : C ≠ ⊥ := fun hbot ↦ by
      rw [hbot, Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨0⟩⟩] at hCcard
      exact hℓ.ne_one hCcard.symm
    obtain ⟨g, hgC, hg0⟩ : ∃ g ∈ C, g ≠ 0 := by
      by_contra h
      push Not at h
      exact hCne (eq_bot_iff.mpr fun x hx ↦ h x hx)
    refine ⟨⟨⟨g, hCT hgC⟩, fun h0 ↦ hg0 (congrArg (fun a : T ↦ (a : G)) h0)⟩, Subtype.ext ?_⟩
    have _ : Finite C := Nat.finite_of_card_ne_zero (by rw [hCcard]; exact hℓ.ne_zero)
    exact eq_of_le_of_natCard_eq (AddSubgroup.zmultiples_le.mpr hgC) <| by
      rw [Nat.card_zmultiples,
        hT_ord ⟨g, hCT hgC⟩ (fun h0 ↦ hg0 (congrArg (fun a : T ↦ (a : G)) h0)), hCcard]
  have _ : Finite F_sub := Finite.of_surjective φ hφ_surj
  have hfib : ∀ C : F_sub, Nat.card {x : {y : T // y ≠ 0} // φ x = C} = ℓ - 1 := fun C ↦ by
    have _ : Finite C.1 := Nat.finite_of_card_ne_zero (by rw [C.2.2]; exact hℓ.ne_zero)
    let eC : {x : {y : T // y ≠ 0} // φ x = C} ≃ {g : C.1 // g ≠ 0} :=
      { toFun := fun x ↦ ⟨⟨x.1.1.1, by
            have hmem : x.1.1.1 ∈ (φ x.1).1 := AddSubgroup.mem_zmultiples x.1.1.1
            rwa [x.2] at hmem⟩,
          fun h0 ↦ x.1.2 (Subtype.ext (congrArg (fun a : C.1 ↦ (a : G)) h0))⟩
        invFun := fun g ↦
          ⟨⟨⟨g.1.1, C.2.1 g.1.2⟩,
            fun h0 ↦ g.2 (Subtype.ext (congrArg (fun a : T ↦ (a : G)) h0))⟩,
            Subtype.ext <| eq_of_le_of_natCard_eq (AddSubgroup.zmultiples_le.mpr g.1.2) <| by
              rw [Nat.card_zmultiples,
                hT_ord ⟨g.1.1, C.2.1 g.1.2⟩
                  (fun h0 ↦ g.2 (Subtype.ext (congrArg (fun a : T ↦ (a : G)) h0))),
                C.2.2]⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl))
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    rw [Nat.card_congr eC]
    let _ := Fintype.ofFinite C.1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq (0 : C.1), ← Nat.card_eq_fintype_card, C.2.2]
  have hsum : Nat.card {x : T // x ≠ 0} = Nat.card F_sub * (ℓ - 1) := by
    let _ := Fintype.ofFinite {x : T // x ≠ 0}
    let _ := Fintype.ofFinite F_sub
    have heqv := Equiv.sigmaFiberEquiv φ
    have hsum_eq : ∑ C : F_sub, Fintype.card {x : {y : T // y ≠ 0} // φ x = C} =
        ∑ _C : F_sub, (ℓ - 1) :=
      Finset.sum_congr rfl fun C _ ↦ by rw [← Nat.card_eq_fintype_card, hfib C]
    rw [Nat.card_congr heqv.symm, Nat.card_eq_fintype_card, Fintype.card_sigma, hsum_eq,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hlhs : Nat.card {x : T // x ≠ 0} = ℓ ^ 2 - 1 := by
    let _ := Fintype.ofFinite T
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq (0 : T), ← Nat.card_eq_fintype_card, hcardT]
  rw [hlhs] at hsum
  have hfact : ℓ ^ 2 - 1 = (ℓ + 1) * (ℓ - 1) := by
    have h1 : 1 ≤ ℓ := hℓ.one_le
    zify [h1, Nat.one_le_pow 2 ℓ hℓ.pos]; ring
  rw [hfact] at hsum
  exact (Nat.mul_right_cancel (Nat.sub_pos_of_lt hℓ.one_lt) hsum).symm

/-- **Classification of the `ℓ + 1` order-`ℓ` subgroups of an ordinary curve's lift**:
for an elliptic curve `W_O` over `v.valuationSubring` (`CharZero K`, `IsAlgClosed K`,
`CharP (ResidueField O) ℓ`) reducing to an ordinary elliptic curve `W_k`, the `ℓ`-torsion
`W[ℓ]` has cardinality `ℓ²`, the kernel `C₀ = ker(red|_{W[ℓ]})` (the canonical subgroup) has
exact cardinality `ℓ`, and there are `ℓ + 1` order-`ℓ` subgroups of `W[ℓ]`: `C₀` together with
`ℓ` non-canonical subgroups `C ≠ C₀`, each mapping bijectively onto `W_k[ℓ]`. -/
theorem canonical_and_noncanonical_ell_subgroups [CharZero K] [DecidableEq K]
    (v : Valuation K Γ₀) [DecidableEq (ResidueField v.valuationSubring)]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [CharP (ResidueField v.valuationSubring) ℓ]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    (W_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic]
    (hord : (W_O.map (residue v.valuationSubring)).IsOrdinary ℓ) :
    let W := (W_O.baseChange K).toAffine
    have _ : WeierstrassCurve.IsIntegral v.valuationSubring W := ⟨W_O, rfl⟩
    have hmod : integralModel v.valuationSubring (W_O.baseChange K) = W_O :=
      integralModel_baseChange_self (R := v.valuationSubring) W_O
    have _ : (integralModel v.valuationSubring W).IsElliptic := hmod.symm ▸ ‹W_O.IsElliptic›
    let W_k := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
    let T := AddSubgroup.torsionBy W.Point (ℓ : ℤ)
    let C₀ : AddSubgroup W.Point :=
      T ⊓ (WeierstrassCurve.Affine.Point.reductionHom v (W := W)).ker
    Nat.card T = ℓ ^ 2 ∧
    Nat.card C₀ = ℓ ∧
    (∀ C : AddSubgroup W.Point, C ≤ T → Nat.card C = ℓ → C ≠ C₀ →
      Set.BijOn (WeierstrassCurve.Affine.Point.reductionHom v (W := W)) (C : Set W.Point)
        (AddSubgroup.torsionBy W_k.Point (ℓ : ℤ) : Set W_k.Point)) ∧
    Nat.card {C : AddSubgroup W.Point // C ≤ T ∧ Nat.card C = ℓ} = ℓ + 1 := by
  classical
  intro W _ hmod _ W_k T C₀
  have hℓ0 : ℓ ≠ 0 := hℓ.out.ne_zero
  have _ : NeZero ℓ := ⟨hℓ0⟩
  have hWk_ord : ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).IsOrdinary ℓ := by
    rwa [show integralModel v.valuationSubring W = W_O from hmod]
  obtain ⟨eT⟩ : Nonempty (T ≃+ ZMod ℓ × ZMod ℓ) := by
    have h := (W_O.baseChange K).torsion_addEquiv_prod ℓ (Nat.cast_ne_zero.mpr hℓ0)
    convert h
  have hcardT : Nat.card T = ℓ ^ 2 := by
    rw [Nat.card_congr eT.toEquiv, Nat.card_prod, Nat.card_zmod, sq]
  have _ : Finite T := Finite.of_equiv _ eT.symm.toEquiv
  let T_k := AddSubgroup.torsionBy W_k.Point (ℓ : ℤ)
  have hcardTk : Nat.card T_k = ℓ := by
    have h := natCard_torsionBy_pow_of_isOrdinary
      ((integralModel v.valuationSubring W).map (residue v.valuationSubring)) hWk_ord
      (r := 1) one_ne_zero
    simpa [T_k, W_k, pow_one] using h
  have _ : Finite T_k := Nat.finite_of_card_ne_zero (hcardTk ▸ hℓ0)
  let red := WeierstrassCurve.Affine.Point.reductionHom v (W := W)
  let f : T →+ T_k :=
    { toFun := fun P ↦ ⟨red P.1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero red)
      map_add' := fun _ _ ↦ Subtype.ext (map_add red _ _) }
  have hf_surj : Function.Surjective f := fun ⟨Q, hQ⟩ ↦ by
    obtain ⟨P, hPℓ, hPred⟩ := reductionHom_torsionBy_surjective v W_O ℓ hℓ0 Q
      (AddSubgroup.torsionBy.nsmul_iff.mp hQ)
    exact ⟨⟨P, AddSubgroup.torsionBy.nsmul_iff.mpr hPℓ⟩, Subtype.ext hPred⟩
  have hcard_fker : Nat.card f.ker = ℓ := by
    have hq := QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj
    have hmul := AddSubgroup.index_mul_card f.ker
    rw [AddSubgroup.index, Nat.card_congr hq.toEquiv, hcardTk, hcardT, sq] at hmul
    exact Nat.mul_left_cancel hℓ.out.pos hmul
  let eC₀ : f.ker ≃ C₀ :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, AddMonoidHom.mem_ker.mpr (congrArg Subtype.val x.2)⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, Subtype.ext (AddMonoidHom.mem_ker.mp x.2.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcardC₀ : Nat.card C₀ = ℓ := (Nat.card_congr eC₀).symm.trans hcard_fker
  refine ⟨hcardT, hcardC₀, fun C hCT hCcard hCne ↦ ?_,
    natCard_order_prime_subgroups_of_equiv_prod hℓ.out eT⟩
  have _ : Finite C := Nat.finite_of_card_ne_zero (hCcard ▸ hℓ0)
  have _ : Finite C₀ := Nat.finite_of_card_ne_zero (hcardC₀ ▸ hℓ0)
  have hmaps : Set.MapsTo red (C : Set W.Point) (T_k : Set W_k.Point) := fun x hx ↦
    AddSubgroup.torsionBy.nsmul_iff.mpr <| by
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp (hCT hx), map_zero]
  have hinj : Set.InjOn red (C : Set W.Point) := fun x hx y hy hxy ↦ by
    have hker : x - y ∈ red.ker := AddMonoidHom.mem_ker.mpr (by rw [map_sub, hxy, sub_self])
    have hsub : x - y ∈ C ⊓ C₀ := ⟨C.sub_mem hx hy, hCT (C.sub_mem hx hy), hker⟩
    have hinf_bot : C ⊓ C₀ = ⊥ := by
      by_contra hne
      obtain ⟨z, hz, hz0⟩ : ∃ z ∈ C ⊓ C₀, z ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (eq_bot_iff.mpr fun a ha ↦ hall a ha)
      have hordz : addOrderOf z = ℓ := addOrderOf_eq_prime
        (AddSubgroup.torsionBy.nsmul_iff.mp (hCT hz.1)) hz0
      have hzm_le : AddSubgroup.zmultiples z ≤ C ⊓ C₀ := AddSubgroup.zmultiples_le.mpr hz
      have hzm_card : Nat.card (AddSubgroup.zmultiples z) = ℓ := by
        rw [Nat.card_zmultiples, hordz]
      exact hCne ((eq_of_le_of_natCard_eq (hzm_le.trans inf_le_left)
          (hzm_card.trans hCcard.symm)).symm.trans
        (eq_of_le_of_natCard_eq (hzm_le.trans inf_le_right) (hzm_card.trans hcardC₀.symm)))
    rw [hinf_bot, AddSubgroup.mem_bot] at hsub
    exact sub_eq_zero.mp hsub
  let _ := Fintype.ofFinite C
  let _ := Fintype.ofFinite T_k
  let g : C → T_k := fun x ↦ ⟨red x.1, hmaps x.2⟩
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun a b hab ↦ Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab)), by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hCcard, hcardTk]⟩
  refine ⟨hmaps, hinj, fun y hy ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, hgx⟩ := hg_bij.2 ⟨y, hy⟩
  exact ⟨x, hx, congrArg Subtype.val hgx⟩

end TorsionReduction

end PaperLib.GaloisRepresentation.ModularNewform.OrdinaryTorsionReduction
