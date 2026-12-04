module

public import PaperLib.AlgebraicGeometry.Cohomology.CartierMap

import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# The Cartier Isomorphism for Polynomial Algebras

Over a perfect field `κ` of prime characteristic `p`, this module proves that the inverse Cartier
homomorphism `invCartier κ p (MvPolynomial (Fin d) κ) i` is bijective for every `d` and every
degree `i`.

The proof decomposes the algebraic de Rham complex of `MvPolynomial (Fin d) κ` into homogeneous
summands indexed by multidegrees `w : Fin d →₀ ℕ` (where `X^m • dX_s` has weight `m + ind(s)`).
On each summand, the Cartan contraction `K_j = X_j • (∂_j ⌋ ·)` satisfies the homotopy identity
`d ∘ K_j + K_j ∘ d = (w j : κ) • id`, so summands with `¬ p ∣ w j` for some `j` are acyclic,
while on `p`-divisible weights the exterior differential vanishes identically and `invCartier`
matches the surviving cohomology basis bijectively.

## Main declarations

* `AlgebraicGeometry.Cohomology.CartierIsomorphism.bijective_invCartier_mvPolynomial`: bijectivity
  of `invCartier κ p (MvPolynomial (Fin d) κ) i` for all `d i : ℕ` over a perfect field `κ` of
  prime characteristic `p`.
-/

@[expose] public section

noncomputable section

open KaehlerDifferential AlgebraicGeometry.Cohomology.CartierMap
open scoped Finset

universe u

namespace AlgebraicGeometry.Cohomology.CartierIsomorphism

/-! ### Cartier isomorphism for polynomial algebras `MvPolynomial (Fin d) κ` -/

section MvPolynomial

variable (κ : Type u) [Field κ] (d : ℕ)

private abbrev Poly := MvPolynomial (Fin d) κ

private abbrev polyKaehlerBasis : Module.Basis (Fin d) (Poly κ d) Ω[Poly κ d⁄κ] :=
  KaehlerDifferential.mvPolynomialBasis κ (Fin d)

private abbrev polyExtBasis :
    Module.Basis (Finset (Fin d)) (Poly κ d) (ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ]) :=
  (polyKaehlerBasis κ d).ExteriorAlgebra

private lemma deRhamCohomologyMk_eq_of_val_eq {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {i : ℕ} {z₁ z₂ : ↥(deRhamCocycle R S i)} (h : z₁.1.1 = z₂.1.1) :
    deRhamCohomologyMk R S i z₁ = deRhamCohomologyMk R S i z₂ :=
  congrArg _ (Subtype.ext (Subtype.ext h))

private lemma deRhamDiff_prod_map_ι_D (l : List (Fin d)) :
    deRhamDiff κ (Poly κ d)
      ((l.map (fun j ↦ ExteriorAlgebra.ι (Poly κ d) (polyKaehlerBasis κ d j))).prod) = 0 := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact deRhamDiff_one
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [deRhamDiff_mul, ih, mul_zero, add_zero]
    rw [KaehlerDifferential.mvPolynomialBasis_apply, deRhamDiff_ι_D, zero_mul]

private lemma deRhamDiff_polyExtBasis (s : Finset (Fin d)) :
    deRhamDiff κ (Poly κ d) (polyExtBasis κ d s) = 0 := by
  rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort, List.map_map]
  exact deRhamDiff_prod_map_ι_D κ d s.sort

private lemma deRhamDiff_poly_smul_basis (f : Poly κ d) (s : Finset (Fin d)) :
    deRhamDiff κ (Poly κ d) (f • polyExtBasis κ d s) =
      ∑ j : Fin d, MvPolynomial.pderiv j f •
        (ExteriorAlgebra.ι (Poly κ d) (polyKaehlerBasis κ d j) * polyExtBasis κ d s) := by
  rw [deRhamDiff_smul, deRhamDiff_polyExtBasis, smul_zero, add_zero]
  have hD : D κ (Poly κ d) f =
      ∑ j : Fin d, MvPolynomial.pderiv j f • polyKaehlerBasis κ d j := by
    have hrepr := ((polyKaehlerBasis κ d).sum_repr (D κ (Poly κ d) f)).symm
    refine hrepr.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [KaehlerDifferential.mvPolynomialBasis_repr_apply]
  rw [hD, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.map_smul, smul_mul_assoc]

/-- Cartan contraction operator `x ↦ X_j • (∂_j ⌋ x)` on the de Rham algebra of
`κ[X₀, …, X_{d-1}]`. -/
private def cartanK (j : Fin d) :
    ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ] →ₗ[κ]
      ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ] where
  toFun x := (MvPolynomial.X j : Poly κ d) •
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm (Poly κ d) Ω[Poly κ d⁄κ]))
      ((polyKaehlerBasis κ d).coord j) x
  map_add' x y := by
    rw [map_add, smul_add]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [LinearMap.map_smul_of_tower, smul_comm]

private lemma cartanK_smul_poly (j : Fin d) (f : Poly κ d)
    (x : ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ]) :
    cartanK κ d j (f • x) = ((MvPolynomial.X j : Poly κ d) * f) •
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm (Poly κ d) Ω[Poly κ d⁄κ]))
        ((polyKaehlerBasis κ d).coord j) x := by
  dsimp only [cartanK, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearMap.map_smul, smul_smul]

private lemma cartanK_mem_exteriorPower (j : Fin d) {i : ℕ}
    {x : ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ]}
    (hx : x ∈ ⋀[Poly κ d]^(i + 1) Ω[Poly κ d⁄κ]) :
    cartanK κ d j x ∈ ⋀[Poly κ d]^i Ω[Poly κ d⁄κ] := by
  dsimp only [cartanK, LinearMap.coe_mk, AddHom.coe_mk]
  exact Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _ hx)

private lemma cartanK_eq_zero_of_mem_exteriorPower_zero (j : Fin d)
    {x : ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ]}
    (hx : x ∈ ⋀[Poly κ d]^0 Ω[Poly κ d⁄κ]) :
    cartanK κ d j x = 0 := by
  dsimp only [cartanK, LinearMap.coe_mk, AddHom.coe_mk]
  rw [TauCeti.ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero _ hx, smul_zero]

private lemma deRhamDiff_cartanK_smul_basis (j : Fin d) (f : Poly κ d) (s : Finset (Fin d)) :
    deRhamDiff κ (Poly κ d) (cartanK κ d j (f • polyExtBasis κ d s)) =
      ∑ k : Fin d, MvPolynomial.pderiv k ((MvPolynomial.X j : Poly κ d) * f) •
        (ExteriorAlgebra.ι (Poly κ d) (polyKaehlerBasis κ d k) *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm (Poly κ d) Ω[Poly κ d⁄κ]))
            ((polyKaehlerBasis κ d).coord j) (polyExtBasis κ d s)) := by
  rw [cartanK_smul_poly, TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  split_ifs with hj
  · rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign j s) with hsign | hsign
    · rw [hsign, one_smul, deRhamDiff_poly_smul_basis]
    · rw [hsign, Units.neg_smul, one_smul, smul_neg, map_neg, deRhamDiff_poly_smul_basis,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_neg, smul_neg]
  · simp only [smul_zero, map_zero, mul_zero, Finset.sum_const_zero]

private lemma cartan_homotopy_smul_basis (j : Fin d) (f : Poly κ d) (s : Finset (Fin d)) :
    deRhamDiff κ (Poly κ d) (cartanK κ d j (f • polyExtBasis κ d s)) +
      cartanK κ d j (deRhamDiff κ (Poly κ d) (f • polyExtBasis κ d s)) =
      ((MvPolynomial.X j : Poly κ d) * MvPolynomial.pderiv j f + if j ∈ s then f else 0) •
        polyExtBasis κ d s := by
  rw [deRhamDiff_cartanK_smul_basis, deRhamDiff_poly_smul_basis, map_sum]
  have hterm : ∀ k : Fin d,
      cartanK κ d j (MvPolynomial.pderiv k f •
        (ExteriorAlgebra.ι (Poly κ d) (polyKaehlerBasis κ d k) * polyExtBasis κ d s)) =
      ((MvPolynomial.X j : Poly κ d) * MvPolynomial.pderiv k f) •
        ((if k = j then polyExtBasis κ d s else 0) -
          ExteriorAlgebra.ι (Poly κ d) (polyKaehlerBasis κ d k) *
            CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm (Poly κ d) Ω[Poly κ d⁄κ]))
              ((polyKaehlerBasis κ d).coord j) (polyExtBasis κ d s)) := by
    intro k
    rw [cartanK_smul_poly, CliffordAlgebra.contractLeft_ι_mul]
    congr 1
    have hcoord : (polyKaehlerBasis κ d).coord j (polyKaehlerBasis κ d k) =
        if k = j then 1 else 0 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [hcoord]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_add_distrib]
  have hcomb : ∀ k : Fin d,
      MvPolynomial.pderiv k ((MvPolynomial.X j : Poly κ d) * f) •
          (ExteriorAlgebra.ι (Poly κ d) (polyKaehlerBasis κ d k) *
            CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm (Poly κ d) Ω[Poly κ d⁄κ]))
              ((polyKaehlerBasis κ d).coord j) (polyExtBasis κ d s)) +
        ((MvPolynomial.X j : Poly κ d) * MvPolynomial.pderiv k f) •
          ((if k = j then polyExtBasis κ d s else 0) -
            ExteriorAlgebra.ι (Poly κ d) (polyKaehlerBasis κ d k) *
              CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm (Poly κ d) Ω[Poly κ d⁄κ]))
                ((polyKaehlerBasis κ d).coord j) (polyExtBasis κ d s)) =
      if k = j then
        ((MvPolynomial.X j : Poly κ d) * MvPolynomial.pderiv j f + if j ∈ s then f else 0) •
          polyExtBasis κ d s
      else 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left rfl, ite_eq_left rfl, Derivation.leibniz, MvPolynomial.pderiv_X_self,
        smul_eq_mul, smul_eq_mul, mul_one, add_smul, smul_sub,
        TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis]
      have hsub : f • (if k ∈ s then polyExtBasis κ d s else 0) =
          (if k ∈ s then f else 0) • polyExtBasis κ d s := by
        split_ifs <;> simp
      rw [hsub, add_smul]
      abel
    · rw [ite_eq_right hkj, ite_eq_right hkj, Derivation.leibniz,
        MvPolynomial.pderiv_X_of_ne (Ne.symm hkj), smul_eq_mul, smul_eq_mul, mul_zero,
        add_zero, zero_sub, smul_neg, add_neg_cancel]
  rw [Finset.sum_congr rfl fun k _ ↦ hcomb k, Finset.sum_ite_eq' Finset.univ j,
    ite_eq_left (Finset.mem_univ j)]

/-- Indicator multidegree `∑ j ∈ s, e_j` of a finite subset `s ⊆ Fin d`. -/
private def indFinset (s : Finset (Fin d)) : Fin d →₀ ℕ :=
  ∑ j ∈ s, Finsupp.single j 1

private lemma indFinset_apply (s : Finset (Fin d)) (j : Fin d) :
    indFinset d s j = if j ∈ s then 1 else 0 := by
  classical
  rw [indFinset, Finset.sum_apply']
  have h : ∀ k ∈ s, (Finsupp.single k (1 : ℕ)) j = if k = j then 1 else 0 := fun k _ ↦
    Finsupp.single_apply
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' s j]

private lemma indFinset_insert {j : Fin d} {s : Finset (Fin d)} (hj : j ∉ s) :
    indFinset d (insert j s) = indFinset d s + Finsupp.single j 1 := by
  rw [indFinset, Finset.sum_insert hj, indFinset, add_comm]

/-- Weight-`w` projection on `ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ]`, extracting the
coefficient of `X^(w - ind(s)) • e_s` for each `s` with `ind(s) ≤ w`. -/
private def projWeight (w : Fin d →₀ ℕ) :
    ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ] →ₗ[κ]
      ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ] where
  toFun x := ∑ s : Finset (Fin d),
    if indFinset d s ≤ w then
      MvPolynomial.monomial (w - indFinset d s)
        (((polyExtBasis κ d).repr x s).coeff (w - indFinset d s)) • polyExtBasis κ d s
    else 0
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with h
    · have hcoeff :
          (((polyExtBasis κ d).repr (x + y) s)).coeff (w - indFinset d s) =
            ((polyExtBasis κ d).repr x s).coeff (w - indFinset d s) +
              ((polyExtBasis κ d).repr y s).coeff (w - indFinset d s) := by
        rw [map_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      rw [hcoeff, map_add, add_smul]
    · rw [add_zero]
  map_smul' c x := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with h
    · have hrepr : (polyExtBasis κ d).repr (c • x) s = c • (polyExtBasis κ d).repr x s := by
        have h1 := ((polyExtBasis κ d).repr.toLinearMap).map_smul_of_tower c x
        exact congrArg (fun g ↦ g s) h1
      rw [hrepr, MvPolynomial.coeff_smul, smul_eq_mul, ← MvPolynomial.C_mul_monomial,
        MvPolynomial.C_mul', smul_assoc]
    · rw [smul_zero]

private lemma projWeight_monomial_smul_basis (w m : Fin d →₀ ℕ) (c : κ)
    (s : Finset (Fin d)) :
    projWeight κ d w (MvPolynomial.monomial m c • polyExtBasis κ d s) =
      if m + indFinset d s = w then MvPolynomial.monomial m c • polyExtBasis κ d s else 0 := by
  classical
  change (∑ t : Finset (Fin d), _) = _
  have hsingle : ∀ t ∈ (Finset.univ : Finset (Finset (Fin d))),
      t ≠ s →
      (if indFinset d t ≤ w then
        MvPolynomial.monomial (w - indFinset d t)
          (((polyExtBasis κ d).repr (MvPolynomial.monomial m c • polyExtBasis κ d s) t).coeff
            (w - indFinset d t)) • polyExtBasis κ d t
      else 0) = 0 := by
    intro t _ hts
    rw [LinearEquiv.map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hts, smul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      map_zero, zero_smul, ite_self]
  rw [Finset.sum_eq_single s hsingle (fun hs ↦ absurd (Finset.mem_univ s) hs)]
  rw [LinearEquiv.map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one, MvPolynomial.coeff_monomial]
  by_cases hmw : m + indFinset d s = w
  · have hle : indFinset d s ≤ w := by rw [← hmw]; exact le_add_self
    have hsub : w - indFinset d s = m := by rw [← hmw]; exact add_tsub_cancel_right m _
    rw [ite_eq_left hle, ite_eq_left hmw, hsub, ite_eq_left rfl]
  · rw [ite_eq_right hmw]
    split_ifs with hle hsub
    · exfalso
      apply hmw
      rw [hsub]
      exact tsub_add_cancel_of_le hle
    · simp only [map_zero, zero_smul]
    · rfl

private lemma mvPoly_ext_span_monomial_basis
    {P : ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ] → Prop}
    (x : ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ])
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hgen : ∀ (m : Fin d →₀ ℕ) (c : κ) (s : Finset (Fin d)),
      P (MvPolynomial.monomial m c • polyExtBasis κ d s)) : P x := by
  rw [← (polyExtBasis κ d).sum_repr x]
  refine Finset.sum_induction _ P hadd h0 fun s _ ↦ ?_
  have hpoly : (polyExtBasis κ d).repr x s =
      ∑ m ∈ ((polyExtBasis κ d).repr x s).support,
        MvPolynomial.monomial m (((polyExtBasis κ d).repr x s).coeff m) :=
    ((polyExtBasis κ d).repr x s).as_sum
  rw [hpoly, Finset.sum_smul]
  exact Finset.sum_induction _ P hadd h0 fun m _ ↦ hgen m _ s

private lemma projWeight_mem_exteriorPower (w : Fin d →₀ ℕ) {i : ℕ}
    {x : ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ]}
    (hx : x ∈ ⋀[Poly κ d]^i Ω[Poly κ d⁄κ]) :
    projWeight κ d w x ∈ ⋀[Poly κ d]^i Ω[Poly κ d⁄κ] := by
  let b_i := (polyKaehlerBasis κ d).exteriorPower i
  have hsum : x = ∑ s : Set.powersetCard (Fin d) i,
      b_i.repr ⟨x, hx⟩ s • polyExtBasis κ d s.1 := by
    have h1 := congrArg Subtype.val (b_i.sum_repr ⟨x, hx⟩).symm
    refine h1.trans ?_
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [SetLike.val_smul, ← ExteriorAlgebra.basis_eq_coe_basis]
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  have hpoly := (b_i.repr ⟨x, hx⟩ s).as_sum
  rw [hpoly, Finset.sum_smul, map_sum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  rw [projWeight_monomial_smul_basis]
  split_ifs
  · rw [ExteriorAlgebra.basis_eq_coe_basis (b := polyKaehlerBasis κ d) s]
    exact Submodule.smul_mem _ _ (b_i s).2
  · exact zero_mem _

private lemma projWeight_deRhamDiff (w : Fin d →₀ ℕ)
    (x : ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ]) :
    projWeight κ d w (deRhamDiff κ (Poly κ d) x) =
      deRhamDiff κ (Poly κ d) (projWeight κ d w x) := by
  apply mvPoly_ext_span_monomial_basis κ d x
  · simp
  · intro a b ha hb
    rw [map_add, map_add, map_add, map_add, ha, hb]
  intro m c s
  rw [projWeight_monomial_smul_basis, deRhamDiff_poly_smul_basis, map_sum]
  have hterm : ∀ j : Fin d,
      projWeight κ d w (MvPolynomial.pderiv j (MvPolynomial.monomial m c) •
          (ExteriorAlgebra.ι (Poly κ d) (polyKaehlerBasis κ d j) * polyExtBasis κ d s)) =
      if m + indFinset d s = w then
        MvPolynomial.pderiv j (MvPolynomial.monomial m c) •
          (ExteriorAlgebra.ι (Poly κ d) (polyKaehlerBasis κ d j) * polyExtBasis κ d s)
      else 0 := by
    intro j
    rw [MvPolynomial.pderiv_monomial, TauCeti.ExteriorAlgebra.ι_mul_basis]
    by_cases hjs : j ∈ s
    · rw [ite_eq_left hjs, smul_zero, map_zero, ite_self]
    · rw [ite_eq_right hjs]
      by_cases hmj : m j = 0
      · simp only [hmj, Nat.cast_zero, mul_zero, map_zero, zero_smul, ite_self]
      · have hw_eq : (m - Finsupp.single j 1) + indFinset d (insert j s) = m + indFinset d s := by
          rw [indFinset_insert d hjs]
          ext k
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hjk : j = k
          · subst hjk
            simp only [ite_true]
            omega
          · simp [hjk]
        rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign j (insert j s)) with
          hsign | hsign
        · rw [hsign, one_smul, projWeight_monomial_smul_basis, hw_eq]
        · rw [hsign, Units.neg_smul, one_smul, smul_neg, map_neg,
            projWeight_monomial_smul_basis, hw_eq]
          split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  split_ifs with hmw
  · rw [deRhamDiff_poly_smul_basis]
  · simp only [Finset.sum_const_zero, map_zero]

private lemma cartan_homotopy_projWeight (w : Fin d →₀ ℕ) (j : Fin d)
    (x : ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ]) :
    deRhamDiff κ (Poly κ d) (cartanK κ d j (projWeight κ d w x)) +
      cartanK κ d j (deRhamDiff κ (Poly κ d) (projWeight κ d w x)) =
      (w j : κ) • projWeight κ d w x := by
  apply mvPoly_ext_span_monomial_basis κ d x
  · simp
  · intro a b ha hb
    simp only [map_add, smul_add]
    calc _ = (deRhamDiff κ (Poly κ d) (cartanK κ d j (projWeight κ d w a)) +
              cartanK κ d j (deRhamDiff κ (Poly κ d) (projWeight κ d w a))) +
            (deRhamDiff κ (Poly κ d) (cartanK κ d j (projWeight κ d w b)) +
              cartanK κ d j (deRhamDiff κ (Poly κ d) (projWeight κ d w b))) := by abel
      _ = _ := by rw [ha, hb]
  intro m c s
  rw [projWeight_monomial_smul_basis]
  split_ifs with hmw
  · rw [cartan_homotopy_smul_basis, MvPolynomial.X_mul_pderiv_monomial]
    have hcoeff : m j • MvPolynomial.monomial m c +
        (if j ∈ s then MvPolynomial.monomial m c else 0) =
        MvPolynomial.C (w j : κ) * MvPolynomial.monomial m c := by
      have hwj : w j = m j + if j ∈ s then 1 else 0 := by
        rw [← hmw, Finsupp.add_apply, indFinset_apply]
      rw [hwj, Nat.cast_add, map_add, add_mul, MvPolynomial.C_mul_monomial]
      rw [← Nat.cast_smul_eq_nsmul κ, MvPolynomial.smul_monomial, smul_eq_mul]
      congr 1
      split_ifs <;> simp
    rw [hcoeff, MvPolynomial.C_mul', smul_assoc]
  · simp only [map_zero, add_zero, smul_zero]

private lemma exists_finset_sum_projWeight (x : ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ]) :
    ∃ W : Finset (Fin d →₀ ℕ), ∑ w ∈ W, projWeight κ d w x = x := by
  classical
  refine ⟨Finset.univ.biUnion fun s : Finset (Fin d) ↦
    ((polyExtBasis κ d).repr x s).support.image (· + indFinset d s), ?_⟩
  have hsum_all : ∀ W : Finset (Fin d →₀ ℕ),
      (∀ s : Finset (Fin d), ∀ m ∈ ((polyExtBasis κ d).repr x s).support,
        m + indFinset d s ∈ W) →
      ∑ w ∈ W, projWeight κ d w x = x := by
    intro W hW
    conv_lhs => rw [← (polyExtBasis κ d).sum_repr x]
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [← (polyExtBasis κ d).sum_repr x]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hpoly := ((polyExtBasis κ d).repr x s).as_sum
    conv_lhs => rw [hpoly]
    simp_rw [Finset.sum_smul, map_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [hpoly, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp_rw [projWeight_monomial_smul_basis]
    rw [Finset.sum_ite_eq W (m + indFinset d s), ite_eq_left (hW s m hm)]
  refine hsum_all _ fun s m hm ↦ ?_
  exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
    Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩

private lemma deRhamDiff_projWeight_of_dvd {p : ℕ} [CharP κ p] (w : Fin d →₀ ℕ)
    (hw : ∀ j : Fin d, p ∣ w j) (x : ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ]) :
    deRhamDiff κ (Poly κ d) (projWeight κ d w x) = 0 := by
  apply mvPoly_ext_span_monomial_basis κ d x
  · simp
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, add_zero]
  intro m c s
  rw [projWeight_monomial_smul_basis]
  split_ifs with hmw
  · rw [deRhamDiff_poly_smul_basis]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjs : j ∈ s
    · rw [TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_left hjs, smul_zero]
    · have hmj : m j = w j := by
        have := congrArg (fun f : Fin d →₀ ℕ ↦ f j) hmw
        simp only [Finsupp.add_apply, indFinset_apply, ite_eq_right hjs, add_zero] at this
        exact this
      have hcast : (m j : κ) = 0 := by
        rw [hmj, CharP.cast_eq_zero_iff κ p]
        exact hw j
      rw [MvPolynomial.pderiv_monomial, hcast, mul_zero, map_zero, zero_smul]
  · exact map_zero _

private lemma projWeight_eq_zero_of_mem_coboundary {p : ℕ} [CharP κ p] (w : Fin d →₀ ℕ)
    (hw : ∀ j : Fin d, p ∣ w j) {i : ℕ} {x : ↥(⋀[Poly κ d]^i Ω[Poly κ d⁄κ])}
    (hx : x ∈ deRhamCoboundary κ (Poly κ d) i) :
    projWeight κ d w x.1 = 0 := by
  cases i with
  | zero =>
    rw [deRhamCoboundary_zero, Submodule.mem_bot] at hx
    rw [hx, ZeroMemClass.coe_zero, map_zero]
  | succ n =>
    obtain ⟨y, rfl⟩ := hx
    change projWeight κ d w (deRhamDiff κ (Poly κ d) y.1) = 0
    rw [projWeight_deRhamDiff, deRhamDiff_projWeight_of_dvd κ d w hw]

private lemma projWeight_mem_coboundary_of_not_dvd {p : ℕ} [CharP κ p] (w : Fin d →₀ ℕ)
    (hw : ∃ j : Fin d, ¬ p ∣ w j) {i : ℕ} (z : ↥(deRhamCocycle κ (Poly κ d) i)) :
    (⟨projWeight κ d w z.1.1, projWeight_mem_exteriorPower κ d w z.1.2⟩ :
      ↥(⋀[Poly κ d]^i Ω[Poly κ d⁄κ])) ∈ deRhamCoboundary κ (Poly κ d) i := by
  obtain ⟨j, hj⟩ := hw
  have hne : (w j : κ) ≠ 0 := by
    intro h0
    exact hj ((CharP.cast_eq_zero_iff κ p (w j)).mp h0)
  have hdz : deRhamDiff κ (Poly κ d) (projWeight κ d w z.1.1) = 0 := by
    rw [← projWeight_deRhamDiff, (mem_deRhamCocycle_iff).mp z.2, map_zero]
  have hhom := cartan_homotopy_projWeight κ d w j z.1.1
  rw [hdz, map_zero, add_zero] at hhom
  cases i with
  | zero =>
    rw [deRhamCoboundary_zero, Submodule.mem_bot]
    apply Subtype.ext
    change projWeight κ d w z.1.1 = 0
    have hk0 := cartanK_eq_zero_of_mem_exteriorPower_zero κ d j
      (projWeight_mem_exteriorPower κ d w z.1.2)
    rw [hk0, map_zero] at hhom
    have hsmul : (w j : κ)⁻¹ • ((w j : κ) • projWeight κ d w z.1.1) = 0 := by
      rw [← hhom, smul_zero]
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul
  | succ n =>
    refine ⟨⟨(w j : κ)⁻¹ • cartanK κ d j (projWeight κ d w z.1.1),
      Submodule.smul_mem _ _ (cartanK_mem_exteriorPower κ d j
        (projWeight_mem_exteriorPower κ d w z.1.2))⟩, ?_⟩
    apply Subtype.ext
    change deRhamDiff κ (Poly κ d)
        ((w j : κ)⁻¹ • cartanK κ d j (projWeight κ d w z.1.1)) =
      projWeight κ d w z.1.1
    rw [LinearMap.map_smul, hhom, smul_smul, inv_mul_cancel₀ hne, one_smul]

private lemma prod_X_pow_eq_monomial {p : ℕ} (s : Finset (Fin d)) :
    (∏ j ∈ s, (MvPolynomial.X j : Poly κ d) ^ (p - 1)) =
      MvPolynomial.monomial ((p - 1) • indFinset d s) (1 : κ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [indFinset, MvPolynomial.monomial_zero']
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, ih, indFinset_insert d ha, smul_add,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      Finsupp.smul_single, smul_eq_mul, mul_one, add_comm]

private lemma polyKaehlerBasis_exteriorPower_apply {i : ℕ}
    (s : Set.powersetCard (Fin d) i) :
    (polyKaehlerBasis κ d).exteriorPower i s =
      exteriorPower.ιMulti (Poly κ d) i
        (fun k ↦ D κ (Poly κ d) (MvPolynomial.X (s.1.orderEmbOfFin s.2 k))) := by
  rw [exteriorPower.basis_apply]
  change exteriorPower.ιMulti (Poly κ d) i _ = _
  congr 1
  ext k
  simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
    KaehlerDifferential.mvPolynomialBasis_apply]

private lemma ιMulti_pow_pred_D_X_eq (p : ℕ) {i : ℕ}
    (s : Set.powersetCard (Fin d) i) :
    exteriorPower.ιMulti (Poly κ d) i
        (fun k ↦ (MvPolynomial.X (s.1.orderEmbOfFin s.2 k) : Poly κ d) ^ (p - 1) •
          D κ (Poly κ d) (MvPolynomial.X (s.1.orderEmbOfFin s.2 k))) =
      (∏ j ∈ s.1, (MvPolynomial.X j : Poly κ d) ^ (p - 1)) •
        (polyKaehlerBasis κ d).exteriorPower i s := by
  let e : Fin i ↪o Fin d := s.1.orderEmbOfFin s.2
  rw [polyKaehlerBasis_exteriorPower_apply, AlternatingMap.map_smul_univ]
  congr 1
  refine Finset.prod_nbij (fun k : Fin i ↦ e k)
    (fun k _ ↦ Finset.orderEmbOfFin_mem s.1 s.2 k)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  exact ⟨(s.1.orderIsoOfFin s.2).symm ⟨j, hj⟩, Finset.mem_univ _,
    congrArg Subtype.val ((s.1.orderIsoOfFin s.2).apply_symm_apply ⟨j, hj⟩)⟩

private lemma exteriorPowerFrobTwistEquiv_symm_smul_polyBasis {p : ℕ} [Fact p.Prime] [CharP κ p]
    [PerfectRing κ p] {i : ℕ} (s : Set.powersetCard (Fin d) i) (f : Poly κ d) :
    (exteriorPowerFrobTwistEquiv κ p (Poly κ d) i).symm
        (f • (polyKaehlerBasis κ d).exteriorPower i s) =
      (⟨f⟩ : FrobTwist κ p (Poly κ d)) •
        exteriorPower.ιMulti (FrobTwist κ p (Poly κ d)) i
          (fun k ↦ D κ (FrobTwist κ p (Poly κ d))
            ⟨MvPolynomial.X (s.1.orderEmbOfFin s.2 k)⟩) := by
  rw [LinearEquiv.map_smulₛₗ, polyKaehlerBasis_exteriorPower_apply,
    exteriorPowerFrobTwistEquiv_symm_ιMulti]
  congr 1
  congr 1
  ext k
  exact kaehlerFrobTwistEquiv_symm_D κ p (MvPolynomial.X (s.1.orderEmbOfFin s.2 k))

private lemma invCartier_poly_basis_apply {p : ℕ} [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    {i : ℕ} (s : Set.powersetCard (Fin d) i) (f : Poly κ d) :
    ∃ hz : (f ^ p * ∏ j ∈ s.1, (MvPolynomial.X j : Poly κ d) ^ (p - 1)) •
          (polyKaehlerBasis κ d).exteriorPower i s ∈ deRhamCocycle κ (Poly κ d) i,
      invCartier κ p (Poly κ d) i
          ((exteriorPowerFrobTwistEquiv κ p (Poly κ d) i).symm
            (f • (polyKaehlerBasis κ d).exteriorPower i s)) =
        deRhamCohomologyMk κ (Poly κ d) i ⟨_, hz⟩ := by
  rw [exteriorPowerFrobTwistEquiv_symm_smul_polyBasis, map_smul]
  obtain ⟨hz0, hinv0⟩ :=
    invCartier_ιMulti_D κ p
      (fun k : Fin i ↦ (MvPolynomial.X (s.1.orderEmbOfFin s.2 k) : Poly κ d))
  rw [hinv0, frobTwist_smul_deRhamCohomologyMk]
  let z0 : ↥(deRhamCocycle κ (Poly κ d) i) := ⟨_, hz0⟩
  have hval_eq : ((⟨f⟩ : FrobTwist κ p (Poly κ d)) • z0).1 =
      (f ^ p * ∏ j ∈ s.1, (MvPolynomial.X j : Poly κ d) ^ (p - 1)) •
        (polyKaehlerBasis κ d).exteriorPower i s := by
    calc ((⟨f⟩ : FrobTwist κ p (Poly κ d)) • z0).1
        = f ^ p • z0.1 := rfl
      _ = f ^ p • ((∏ j ∈ s.1, (MvPolynomial.X j : Poly κ d) ^ (p - 1)) •
            (polyKaehlerBasis κ d).exteriorPower i s) :=
        congrArg (f ^ p • ·) (ιMulti_pow_pred_D_X_eq κ d p s)
      _ = (f ^ p * ∏ j ∈ s.1, (MvPolynomial.X j : Poly κ d) ^ (p - 1)) •
            (polyKaehlerBasis κ d).exteriorPower i s :=
        smul_smul (f ^ p) _ _
  have hz : (f ^ p * ∏ j ∈ s.1, (MvPolynomial.X j : Poly κ d) ^ (p - 1)) •
      (polyKaehlerBasis κ d).exteriorPower i s ∈ deRhamCocycle κ (Poly κ d) i := by
    rw [← hval_eq]
    exact ((⟨f⟩ : FrobTwist κ p (Poly κ d)) • z0).2
  exact ⟨hz, congrArg (deRhamCohomologyMk κ (Poly κ d) i) (Subtype.ext hval_eq)⟩

private lemma poly_pow_prime_eq_sum {p : ℕ} [Fact p.Prime] [CharP κ p] (f : Poly κ d) :
    f ^ p = ∑ m ∈ f.support, MvPolynomial.monomial (p • m) ((f.coeff m) ^ p) := by
  have hp : (p : Poly κ d) = 0 := by
    rw [← map_natCast (algebraMap κ (Poly κ d)), CharP.cast_eq_zero, map_zero]
  have hpow := map_sum (TauCeti.powRingHom (Poly κ d) p hp)
    (fun m ↦ MvPolynomial.monomial m (f.coeff m)) f.support
  simp only [TauCeti.powRingHom_apply] at hpow
  conv_lhs => rw [f.as_sum]
  rw [hpow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.monomial_pow]

private lemma projWeight_eq_zero_of_not_dvd_of_invCartier_rep {p : ℕ} [Fact p.Prime] [CharP κ p]
    {i : ℕ} (s : Set.powersetCard (Fin d) i) (f : Poly κ d) (w : Fin d →₀ ℕ)
    (hw : ∃ j : Fin d, ¬ p ∣ w j) :
    projWeight κ d w
      ((f ^ p * ∏ j ∈ s.1, (MvPolynomial.X j : Poly κ d) ^ (p - 1)) •
        polyExtBasis κ d s.1) = 0 := by
  have hp : p.Prime := Fact.out
  rw [poly_pow_prime_eq_sum κ d (p := p), prod_X_pow_eq_monomial, Finset.sum_mul, Finset.sum_smul,
    map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [MvPolynomial.monomial_mul_monomial, mul_one, projWeight_monomial_smul_basis]
  split_ifs with hmw
  · exfalso
    obtain ⟨j, hj⟩ := hw
    apply hj
    have hwj := congrArg (fun g : Fin d →₀ ℕ ↦ g j) hmw
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hwj
    have hsum : p * m j + (p - 1) * indFinset d s.1 j + indFinset d s.1 j =
        p * (m j + indFinset d s.1 j) := by
      have hp1 : 1 ≤ p := hp.one_lt.le
      calc p * m j + (p - 1) * indFinset d s.1 j + indFinset d s.1 j
          = p * m j + ((p - 1) + 1) * indFinset d s.1 j := by ring
        _ = p * m j + p * indFinset d s.1 j := by rw [Nat.sub_add_cancel hp1]
        _ = p * (m j + indFinset d s.1 j) := by ring
    rw [← hwj, hsum]
    exact dvd_mul_right p _
  · rfl

private lemma injective_invCartier_mvPolynomial (p : ℕ) [Fact p.Prime]
    [CharP κ p] [PerfectRing κ p] (i : ℕ) :
    Function.Injective (invCartier κ p (MvPolynomial (Fin d) κ) i) := by
  classical
  let b_i := (polyKaehlerBasis κ d).exteriorPower i
  rw [injective_iff_map_eq_zero]
  intro x hx
  let x' : ↥(⋀[Poly κ d]^i Ω[Poly κ d⁄κ]) :=
    exteriorPowerFrobTwistEquiv κ p (Poly κ d) i x
  have hx_eq : x = ∑ s : Set.powersetCard (Fin d) i,
      (exteriorPowerFrobTwistEquiv κ p (Poly κ d) i).symm (b_i.repr x' s • b_i s) := by
    have h1 : x' = ∑ s : Set.powersetCard (Fin d) i, b_i.repr x' s • b_i s :=
      (b_i.sum_repr x').symm
    have h2 := congrArg (exteriorPowerFrobTwistEquiv κ p (Poly κ d) i).symm h1
    rw [LinearEquiv.symm_apply_apply, map_sum] at h2
    exact h2
  choose hz hinv using fun s : Set.powersetCard (Fin d) i ↦
    invCartier_poly_basis_apply κ d s (b_i.repr x' s)
  let y : ↥(⋀[Poly κ d]^i Ω[Poly κ d⁄κ]) :=
    ∑ s : Set.powersetCard (Fin d) i,
      ((b_i.repr x' s) ^ p * ∏ j ∈ s.1, (MvPolynomial.X j : Poly κ d) ^ (p - 1)) • b_i s
  have hy_mem : y ∈ deRhamCocycle κ (Poly κ d) i :=
    Submodule.sum_mem _ fun s _ ↦ hz s
  have hy_cob : y ∈ deRhamCoboundary κ (Poly κ d) i := by
    rw [← deRhamCohomologyMk_eq_zero_iff (z := ⟨y, hy_mem⟩)]
    have hmk : deRhamCohomologyMk κ (Poly κ d) i ⟨y, hy_mem⟩ =
        ∑ s : Set.powersetCard (Fin d) i,
          deRhamCohomologyMk κ (Poly κ d) i ⟨_, hz s⟩ := by
      rw [← map_sum]
      refine deRhamCohomologyMk_eq_of_val_eq ?_
      simp only [y, Submodule.coe_sum]
      rfl
    rw [hmk]
    have hsum : ∑ s : Set.powersetCard (Fin d) i,
          deRhamCohomologyMk κ (Poly κ d) i ⟨_, hz s⟩ =
        invCartier κ p (Poly κ d) i x := by
      conv_rhs => rw [hx_eq, map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ (hinv s).symm
    rw [hsum, hx]
  have hy_proj : ∀ w : Fin d →₀ ℕ, projWeight κ d w y.1 = 0 := by
    intro w
    by_cases hdiv : ∀ j : Fin d, p ∣ w j
    · exact projWeight_eq_zero_of_mem_coboundary κ d w hdiv hy_cob
    · push Not at hdiv
      have hy_coe : y.1 = ∑ s : Set.powersetCard (Fin d) i,
          ((b_i.repr x' s) ^ p * ∏ j ∈ s.1, (MvPolynomial.X j : Poly κ d) ^ (p - 1)) •
            polyExtBasis κ d s.1 := by
        simp only [y, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [SetLike.val_smul, ← ExteriorAlgebra.basis_eq_coe_basis]
      rw [hy_coe, map_sum]
      exact Finset.sum_eq_zero fun s _ ↦
        projWeight_eq_zero_of_not_dvd_of_invCartier_rep κ d s (b_i.repr x' s) w hdiv
  obtain ⟨W, hW⟩ := exists_finset_sum_projWeight κ d y.1
  have hy0 : y = 0 := Subtype.ext (by
    rw [← hW]
    exact Finset.sum_eq_zero fun w _ ↦ hy_proj w)
  have hcoeff0 : ∀ s : Set.powersetCard (Fin d) i, b_i.repr x' s = 0 := by
    intro s
    have hs0 := congrArg (fun u ↦ b_i.repr u s) hy0
    simp only [y, map_sum, LinearEquiv.map_smul, Module.Basis.repr_self, map_zero,
      Finsupp.zero_apply] at hs0
    rw [Finset.sum_apply'] at hs0
    rw [Finset.sum_eq_single s
      (fun t _ hts ↦ by
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hts.symm, smul_zero])
      (fun hs ↦ absurd (Finset.mem_univ s) hs),
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hs0
    have hprod_ne : (∏ j ∈ s.1, (MvPolynomial.X j : Poly κ d) ^ (p - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (MvPolynomial.X_ne_zero j)
    have hpow0 : (b_i.repr x' s) ^ p = 0 := (mul_eq_zero.mp hs0).resolve_right hprod_ne
    exact eq_zero_of_pow_eq_zero hpow0
  have hx'0 : x' = 0 := b_i.repr.injective (by rw [map_zero]; exact Finsupp.ext hcoeff0)
  exact (exteriorPowerFrobTwistEquiv κ p (Poly κ d) i).injective (by rw [map_zero]; exact hx'0)

private lemma exists_preimage_projWeight_of_dvd (p : ℕ) [Fact p.Prime]
    [CharP κ p] [PerfectRing κ p] {i : ℕ} (z : ↥(deRhamCocycle κ (Poly κ d) i))
    (w : Fin d →₀ ℕ) (hdiv : ∀ j : Fin d, p ∣ w j) :
    ∃ u : ↥(⋀[FrobTwist κ p (Poly κ d)]^i Ω[FrobTwist κ p (Poly κ d)⁄κ]),
      ∃ hz_w : (⟨projWeight κ d w z.1.1, projWeight_mem_exteriorPower κ d w z.1.2⟩ :
          ↥(⋀[Poly κ d]^i Ω[Poly κ d⁄κ])) ∈ deRhamCocycle κ (Poly κ d) i,
        invCartier κ p (Poly κ d) i u =
          deRhamCohomologyMk κ (Poly κ d) i ⟨_, hz_w⟩ := by
  classical
  have hp : p.Prime := Fact.out
  let b_i := (polyKaehlerBasis κ d).exteriorPower i
  let γ : Fin d →₀ ℕ := w.mapRange (· / p) (Nat.zero_div p)
  have hγ : p • γ = w := by
    ext j
    simp only [γ, Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
    exact Nat.mul_div_cancel' (hdiv j)
  let f_of : Set.powersetCard (Fin d) i → Poly κ d := fun s ↦
    if indFinset d s.1 ≤ w then
      MvPolynomial.monomial (γ - indFinset d s.1)
        ((frobeniusEquiv κ p).symm
          (((polyExtBasis κ d).repr z.1.1 s.1).coeff (w - indFinset d s.1)))
    else 0
  let u : ↥(⋀[FrobTwist κ p (Poly κ d)]^i Ω[FrobTwist κ p (Poly κ d)⁄κ]) :=
    ∑ s : Set.powersetCard (Fin d) i,
      (exteriorPowerFrobTwistEquiv κ p (Poly κ d) i).symm (f_of s • b_i s)
  choose hz_s hinv_s using fun s : Set.powersetCard (Fin d) i ↦
    invCartier_poly_basis_apply κ d s (f_of s)
  have hterm_eq : ∀ s : Set.powersetCard (Fin d) i,
      (f_of s ^ p * ∏ j ∈ s.1, (MvPolynomial.X j : Poly κ d) ^ (p - 1)) • (b_i s).1 =
        if indFinset d s.1 ≤ w then
          MvPolynomial.monomial (w - indFinset d s.1)
            (((polyExtBasis κ d).repr z.1.1 s.1).coeff (w - indFinset d s.1)) •
            polyExtBasis κ d s.1
        else 0 := by
    intro s
    rw [← ExteriorAlgebra.basis_eq_coe_basis]
    dsimp only [f_of]
    split_ifs with hle
    · have hfrob :
          ((frobeniusEquiv κ p).symm
            (((polyExtBasis κ d).repr z.1.1 s.1).coeff (w - indFinset d s.1))) ^ p =
          ((polyExtBasis κ d).repr z.1.1 s.1).coeff (w - indFinset d s.1) :=
        (frobeniusEquiv κ p).apply_symm_apply _
      rw [MvPolynomial.monomial_pow, prod_X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, hfrob]
      have hexp : p • (γ - indFinset d s.1) + (p - 1) • indFinset d s.1 =
          w - indFinset d s.1 := by
        ext j
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul]
        have hwj : w j = p * γ j := by
          have h1 := congrArg (fun g : Fin d →₀ ℕ ↦ g j) hγ.symm
          rw [Finsupp.smul_apply, smul_eq_mul] at h1
          exact h1
        have hlej : indFinset d s.1 j ≤ w j := hle j
        have hleγ : indFinset d s.1 j ≤ γ j := by
          rw [indFinset_apply] at hlej ⊢
          split_ifs at hlej ⊢
          · by_contra hlt
            push Not at hlt
            have hγ0 : γ j = 0 := by omega
            rw [hγ0, mul_zero] at hwj
            omega
          · exact Nat.zero_le _
        have hp1 : 1 ≤ p := hp.one_lt.le
        rw [hwj]
        zify [hleγ, hp1, hlej, show indFinset d s.1 j ≤ p * γ j from hwj ▸ hlej]
        ring
      rw [hexp]
    · rw [zero_pow hp.ne_zero, zero_mul, zero_smul]
  have hsum_val :
      (∑ s : Set.powersetCard (Fin d) i,
        (f_of s ^ p * ∏ j ∈ s.1, (MvPolynomial.X j : Poly κ d) ^ (p - 1)) • b_i s).1 =
      projWeight κ d w z.1.1 := by
    rw [Submodule.coe_sum]
    simp_rw [SetLike.val_smul, hterm_eq]
    have hz_repr_zero : ∀ s : Finset (Fin d), s.card ≠ i →
        (polyExtBasis κ d).repr z.1.1 s = 0 := by
      intro s hcard
      have hsum_z : z.1.1 = ∑ t : Set.powersetCard (Fin d) i,
          b_i.repr z.1 t • polyExtBasis κ d t.1 := by
        have h1 := congrArg Subtype.val (b_i.sum_repr z.1).symm
        refine h1.trans ?_
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [SetLike.val_smul, ← ExteriorAlgebra.basis_eq_coe_basis]
      rw [hsum_z, map_sum, Finset.sum_apply']
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [LinearEquiv.map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (by rintro rfl; exact hcard t.2), smul_zero]
    let F : Finset (Fin d) → ExteriorAlgebra (Poly κ d) Ω[Poly κ d⁄κ] := fun s ↦
      if indFinset d s ≤ w then
        MvPolynomial.monomial (w - indFinset d s)
          (((polyExtBasis κ d).repr z.1.1 s).coeff (w - indFinset d s)) • polyExtBasis κ d s
      else 0
    change ∑ s : Set.powersetCard (Fin d) i, F s.1 = ∑ s : Finset (Fin d), F s
    rw [← Finset.sum_filter_of_ne (p := fun s : Finset (Fin d) ↦ s.card = i)]
    · refine Finset.sum_bij (fun s _ ↦ s.1)
        (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun s hs ↦ ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    · intro s _ hs
      by_contra hcard
      exact hs (by simp [F, hz_repr_zero s hcard])
  have hz_w : (⟨projWeight κ d w z.1.1, projWeight_mem_exteriorPower κ d w z.1.2⟩ :
      ↥(⋀[Poly κ d]^i Ω[Poly κ d⁄κ])) ∈ deRhamCocycle κ (Poly κ d) i := by
    rw [mem_deRhamCocycle_iff, ← projWeight_deRhamDiff, (mem_deRhamCocycle_iff).mp z.2,
      map_zero]
  refine ⟨u, hz_w, ?_⟩
  rw [map_sum]
  have h1 := Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) ↦ hinv_s s
  rw [h1, ← map_sum]
  refine deRhamCohomologyMk_eq_of_val_eq ?_
  simpa only [Submodule.coe_sum] using hsum_val

private lemma surjective_invCartier_mvPolynomial (p : ℕ) [Fact p.Prime]
    [CharP κ p] [PerfectRing κ p] (i : ℕ) :
    Function.Surjective (invCartier κ p (MvPolynomial (Fin d) κ) i) := by
  classical
  intro q
  obtain ⟨z, rfl⟩ := deRhamCohomologyMk_surjective (R := κ) (S := Poly κ d) i q
  obtain ⟨W, hW⟩ := exists_finset_sum_projWeight κ d z.1.1
  let W_div := W.filter fun w ↦ ∀ j : Fin d, p ∣ w j
  let W_ndiv := W.filter fun w ↦ ¬ ∀ j : Fin d, p ∣ w j
  have hsplit : z.1.1 = (∑ w ∈ W_div, projWeight κ d w z.1.1) +
      (∑ w ∈ W_ndiv, projWeight κ d w z.1.1) := by
    conv_lhs => rw [← hW]
    exact (Finset.sum_filter_add_sum_filter_not W (fun w ↦ ∀ j : Fin d, p ∣ w j)
      (fun w ↦ projWeight κ d w z.1.1)).symm
  have hndiv_cob :
      (⟨∑ w ∈ W_ndiv, projWeight κ d w z.1.1,
        Submodule.sum_mem _ fun w _ ↦ projWeight_mem_exteriorPower κ d w z.1.2⟩ :
        ↥(⋀[Poly κ d]^i Ω[Poly κ d⁄κ])) ∈ deRhamCoboundary κ (Poly κ d) i := by
    have heq : (⟨∑ w ∈ W_ndiv, projWeight κ d w z.1.1,
        Submodule.sum_mem _ fun w _ ↦ projWeight_mem_exteriorPower κ d w z.1.2⟩ :
        ↥(⋀[Poly κ d]^i Ω[Poly κ d⁄κ])) =
        ∑ w ∈ W_ndiv,
          ⟨projWeight κ d w z.1.1, projWeight_mem_exteriorPower κ d w z.1.2⟩ :=
      Subtype.ext (by simp)
    rw [heq]
    refine Submodule.sum_mem _ fun w hw ↦ ?_
    have hnot : ∃ j : Fin d, ¬ p ∣ w j := by
      have h := (Finset.mem_filter.mp hw).2
      push Not at h
      exact h
    exact projWeight_mem_coboundary_of_not_dvd κ d w hnot z
  choose u_w hz_w hinv_w using fun w (hw : w ∈ W_div) ↦
    exists_preimage_projWeight_of_dvd κ d p z w (Finset.mem_filter.mp hw).2
  refine ⟨∑ w ∈ W_div.attach, u_w w.1 w.2, ?_⟩
  rw [map_sum]
  have hdiv_coc :
      (⟨∑ w ∈ W_div, projWeight κ d w z.1.1,
        Submodule.sum_mem _ fun w _ ↦ projWeight_mem_exteriorPower κ d w z.1.2⟩ :
        ↥(⋀[Poly κ d]^i Ω[Poly κ d⁄κ])) ∈ deRhamCocycle κ (Poly κ d) i := by
    rw [mem_deRhamCocycle_iff, map_sum]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [← projWeight_deRhamDiff, (mem_deRhamCocycle_iff).mp z.2, map_zero]
  have hsum_im : ∑ w ∈ W_div.attach, invCartier κ p (Poly κ d) i (u_w w.1 w.2) =
      deRhamCohomologyMk κ (Poly κ d) i ⟨_, hdiv_coc⟩ := by
    have h1 : ∀ w ∈ W_div.attach,
        invCartier κ p (Poly κ d) i (u_w w.1 w.2) =
          deRhamCohomologyMk κ (Poly κ d) i ⟨_, hz_w w.1 w.2⟩ := fun w _ ↦ hinv_w w.1 w.2
    rw [Finset.sum_congr rfl h1, ← map_sum]
    refine deRhamCohomologyMk_eq_of_val_eq ?_
    simp only [Submodule.coe_sum]
    exact Finset.sum_attach W_div (fun w ↦ projWeight κ d w z.1.1)
  rw [hsum_im, ← sub_eq_zero, ← map_sub, deRhamCohomologyMk_eq_zero_iff]
  let z_div : ↥(⋀[Poly κ d]^i Ω[Poly κ d⁄κ]) :=
    ⟨∑ w ∈ W_div, projWeight κ d w z.1.1,
      Submodule.sum_mem _ fun w _ ↦ projWeight_mem_exteriorPower κ d w z.1.2⟩
  let z_ndiv : ↥(⋀[Poly κ d]^i Ω[Poly κ d⁄κ]) :=
    ⟨∑ w ∈ W_ndiv, projWeight κ d w z.1.1,
      Submodule.sum_mem _ fun w _ ↦ projWeight_mem_exteriorPower κ d w z.1.2⟩
  have hdiff : z_div - z.1 = -z_ndiv := by
    apply Subtype.ext
    change (∑ w ∈ W_div, projWeight κ d w z.1.1) - z.1.1 =
      -(∑ w ∈ W_ndiv, projWeight κ d w z.1.1)
    calc (∑ w ∈ W_div, projWeight κ d w z.1.1) - z.1.1
        = (∑ w ∈ W_div, projWeight κ d w z.1.1) -
            ((∑ w ∈ W_div, projWeight κ d w z.1.1) +
              (∑ w ∈ W_ndiv, projWeight κ d w z.1.1)) := congrArg (_ - ·) hsplit
      _ = -(∑ w ∈ W_ndiv, projWeight κ d w z.1.1) := by abel
  change z_div - z.1 ∈ deRhamCoboundary κ (Poly κ d) i
  rw [hdiff]
  exact neg_mem hndiv_cob

end MvPolynomial

/-- **Cartier isomorphism for polynomial algebras**: over a perfect field `κ` of prime
characteristic `p`, the inverse Cartier homomorphism `invCartier κ p (MvPolynomial (Fin d) κ) i`
is bijective for every number of variables `d` and every degree `i`. -/
theorem bijective_invCartier_mvPolynomial (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime]
    [CharP κ p] [PerfectRing κ p] (d i : ℕ) :
    Function.Bijective (invCartier κ p (MvPolynomial (Fin d) κ) i) :=
  ⟨injective_invCartier_mvPolynomial κ d p i, surjective_invCartier_mvPolynomial κ d p i⟩

end AlgebraicGeometry.Cohomology.CartierIsomorphism

end
