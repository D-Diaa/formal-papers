/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PoincareDuality.ConjugateDual
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Ambiguity
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Homology

/-!
# Group-Ring Norm Quotients, Boundary Torsion Duality, and Linking Metabolizers

Algebraic and homological infrastructure for equivariant Reidemeister–Turaev torsions, manifold
boundary torsion duality, Casson–Gordon split `2`-complex acyclicity, and finite linking
metabolizers. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

1. **Group-ring norm quotients and Franz–Milnor symmetry**: over a commutative ring `R` and finite
   commutative group `G`, the norm element `PaperLib.MonoidAlgebra.normElement R G = ∑ g : G,
   single g 1`, its invariance under translation and `MonoidAlgebra.twistedInvolution 1`, the
   involutive ring equivalence `PaperLib.MonoidAlgebra.involutionRingEquiv`, the norm ideal
   `PaperLib.MonoidAlgebra.normIdeal R G` and norm quotient
   `PaperLib.MonoidAlgebra.NormQuotient R G`, the descended involution
   `PaperLib.MonoidAlgebra.NormQuotient.involution`, coefficient-difference additive functionals
   `PaperLib.MonoidAlgebra.NormQuotient.coeffDiff`,
   `PaperLib.MonoidAlgebra.NormQuotient.deckMonomialHom`, and
   `PaperLib.MonoidAlgebra.NormQuotient.IsFranzMilnorSymmetric` via `TauCeti.TorsionClass`, with
   closure laws and `[Nontrivial]` witnesses over `ℤ[Multiplicative (ZMod 3)]` and
   `ℤ[Multiplicative (ZMod 4)]`.
2. **Milnor and Kirk–Livingston boundary torsion duality**: in any commutative group `U` with
   `bar : U →* U`, the Poincaré–Lefschetz boundary formulas `τ_bdry = τ_X * (bar τ_X) ^ ((-1)^d)`
   and `bar τ_bdry = bar τ_X * τ_X ^ ((-1)^d)`, even-dimensional norm factorization (`Even d` and
   `d = 4`), odd-dimensional reciprocity (`Odd d` and `d = 3`), based homology torsion reduction
   (`HomologicalComplex.reidemeisterTorsionWithHomology`), and `3 × 3`-block upper-unitriangular
   lift-shear matrices (`PaperLib.Matrix.blockLiftShear`, `PaperLib.Matrix.blockLiftShearGL`).
3. **Split `2`-complex acyclicity, Seifert matrix invertibility, and linking metabolizers**: the
   product general linear isomorphism `PaperLib.Matrix.glPiEquiv`, unit-determinant criterion over
   `∀ k : I, R k`, acyclicity of split based `2`-complexes `R^n → R^n × R^m → R^m` iff
   `IsUnit d₂.det`, componentwise invertibility of twisted Seifert matrices `t_k V - Vᵀ` (including
   `t = 1` when `IsUnit (V - Vᵀ).det`), finite linking metabolizers
   `PaperLib.AddSubgroup.IsLinkingMetabolizer`, character descent
   `PaperLib.AddSubgroup.quotientCharacter`, product slice norm factorization under
   `-n i - n i = -2 * n₀`, and `[Nontrivial]` witnesses on `ZMod 2 × ZMod 2`.

## Main definitions

* `PaperLib.MonoidAlgebra.involutionRingEquiv`, `PaperLib.MonoidAlgebra.normElement`,
  `PaperLib.MonoidAlgebra.coeffDiff`, `PaperLib.MonoidAlgebra.normIdeal`,
  `PaperLib.MonoidAlgebra.NormQuotient`
* `PaperLib.MonoidAlgebra.NormQuotient.mk`, `PaperLib.MonoidAlgebra.NormQuotient.involution`,
  `PaperLib.MonoidAlgebra.NormQuotient.coeffDiff`,
  `PaperLib.MonoidAlgebra.NormQuotient.deckMonomialHom`,
  `PaperLib.MonoidAlgebra.NormQuotient.IsFranzMilnorSymmetric`,
  `PaperLib.MonoidAlgebra.NormQuotient.zmod3SymmetricWitness`,
  `PaperLib.MonoidAlgebra.NormQuotient.zmod4AsymmetricWitness`
* `PaperLib.Matrix.blockLiftShear`, `PaperLib.Matrix.blockLiftShearGL`,
  `PaperLib.Matrix.glPiEquiv`
* `PaperLib.Matrix.splitTwoPartial2`, `PaperLib.Matrix.splitTwoPartial1`,
  `PaperLib.Matrix.splitTwoSection`, `PaperLib.Matrix.twistedSeifertMatrix`,
  `PaperLib.Matrix.piTwistedSeifertMatrix`
* `PaperLib.AddSubgroup.IsLinkingMetabolizer`, `PaperLib.AddSubgroup.quotientCharacter`

## Main results

* `PaperLib.MonoidAlgebra.single_mul_normElement`,
  `PaperLib.MonoidAlgebra.twistedInvolution_one_normElement`,
  `PaperLib.MonoidAlgebra.involutionRingEquiv_normElement`,
  `PaperLib.MonoidAlgebra.NormQuotient.involution_involutive`,
  `PaperLib.MonoidAlgebra.NormQuotient.isFranzMilnorSymmetric_zero`,
  `PaperLib.MonoidAlgebra.NormQuotient.isFranzMilnorSymmetric_one`,
  `PaperLib.MonoidAlgebra.NormQuotient.IsFranzMilnorSymmetric.neg`,
  `PaperLib.MonoidAlgebra.NormQuotient.IsFranzMilnorSymmetric.mul`,
  `PaperLib.MonoidAlgebra.NormQuotient.IsFranzMilnorSymmetric.pow`,
  `PaperLib.MonoidAlgebra.NormQuotient.isFranzMilnorSymmetric_zmod3SymmetricWitness`,
  `PaperLib.MonoidAlgebra.NormQuotient.not_exists_signed_monomial_two_zmod3`,
  `PaperLib.MonoidAlgebra.NormQuotient.not_isFranzMilnorSymmetric_zmod4AsymmetricWitness`
* `PaperLib.ReidemeisterTorsion.boundaryTorsion_eq_of_poincareDuality`,
  `PaperLib.ReidemeisterTorsion.bar_boundaryTorsion_eq_of_poincareDuality`,
  `PaperLib.ReidemeisterTorsion.boundaryTorsion_eq_mul_bar_of_even`,
  `PaperLib.ReidemeisterTorsion.bar_boundaryTorsion_eq_self_of_even`,
  `PaperLib.ReidemeisterTorsion.torsion_eq_bar_of_odd_of_boundary_eq_one`,
  `PaperLib.HomologicalComplex.reidemeisterTorsionWithHomology_boundary_eq_of_poincareDuality`,
  `PaperLib.Matrix.det_blockLiftShear`, `PaperLib.Matrix.det_blockLiftShearGL`
* `PaperLib.Matrix.isUnit_det_pi_iff`,
  `PaperLib.Matrix.isAcyclic_splitTwoComplex_iff_isUnit_det`,
  `PaperLib.Matrix.isUnit_det_piTwistedSeifertMatrix_iff`,
  `PaperLib.Matrix.isUnit_det_piTwistedSeifertMatrix_one`
* `PaperLib.AddSubgroup.IsLinkingMetabolizer.card_quotient_eq_card`,
  `PaperLib.AddSubgroup.IsLinkingMetabolizer.card_quotient_sq_eq`,
  `PaperLib.AddSubgroup.IsLinkingMetabolizer.isotropic_comap`,
  `PaperLib.AddSubgroup.IsLinkingMetabolizer.index_comap_eq_card`,
  `PaperLib.AddSubgroup.IsLinkingMetabolizer.comap_of_surjective`,
  `PaperLib.AddSubgroup.comp_eq_of_comp_kerLift_eq_quotientCharacter`,
  `PaperLib.AddSubgroup.exists_nontrivial_isLinkingMetabolizer`,
  `PaperLib.AddSubgroup.exists_nontrivial_not_isLinkingMetabolizer`,
  `PaperLib.ReidemeisterTorsion.degreeShift_eq_of_reciprocity`,
  `PaperLib.ReidemeisterTorsion.sliceNormFactorization_of_reciprocity`,
  `PaperLib.ReidemeisterTorsion.map_sliceNormFactorization_of_reciprocity`

## References

* V. Turaev, *Introduction to Combinatorial Torsions*, Lectures in Mathematics ETH Zürich,
  Birkhäuser, Basel (2001), Chapters I–II, ISBN 3-7643-6403-3.
* J. F. Davis and P. Kirk, *Lecture Notes in Algebraic Topology*, Graduate Studies in Mathematics
  35, American Mathematical Society, Providence, RI (2001), Chapters 5 and 7,
  doi:10.1090/gsm/035, ISBN 0-8218-2160-1, MR1841974.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics 175,
  Springer-Verlag, New York (1997), Chapters 6 and 8, ISBN 0-387-98254-X.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Chapter I, Sections 2–5; Chapter XIII, doi:10.1007/978-1-4613-0041-0,
  ISBN 978-0-387-95385-4.
* J. Milnor, *A duality theorem for Reidemeister torsion*, Ann. of Math. **76** (1962), 137–147.
* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. **72** (1966), 358–426, §3.
* P. Kirk and C. Livingston, *Twisted Alexander invariants, Reidemeister torsion, and Casson–Gordon
  invariants*, Topology **38** (1999), no. 3, 635–661.
* A. J. Casson and C. McA. Gordon, *Cobordism of classical knots*, in *À la Recherche de la
  Topologie Perdue*, Progress in Mathematics **62**, Birkhäuser, Boston (1986), 181–199.

## Tags

reidemeister torsion, group ring, norm quotient, franz-milnor symmetry, poincare duality,
seifert matrix, linking metabolizer
-/

public section

namespace PaperLib

open TauCeti

/-! ### 1. Group-ring norm quotients and Franz–Milnor symmetry -/

noncomputable section NormQuotientAndFranzMilnor

namespace MonoidAlgebra

open _root_.MonoidAlgebra

section NormElementSemiring

/-- The norm element `N_G = ∑ g : G, single g 1` in `_root_.MonoidAlgebra R G` for a finite
type `G`. -/
def normElement (R G : Type*) [Semiring R] [Fintype G] : _root_.MonoidAlgebra R G :=
  ∑ g : G, single g 1

/-- Definitional unfolding of `PaperLib.MonoidAlgebra.normElement`. -/
theorem normElement_def (R G : Type*) [Semiring R] [Fintype G] :
    normElement R G = ∑ g : G, single g 1 := by rfl

/-- Every coefficient of `PaperLib.MonoidAlgebra.normElement R G` is `1`. -/
@[simp, grind =]
theorem coeff_normElement (R : Type*) [Semiring R] {G : Type*} [Fintype G] (g : G) :
    (normElement R G).coeff g = 1 := by
  classical
  simp [normElement_def, coeff_sum, coeff_single]

/-- Left multiplication by `single h 1` fixes `PaperLib.MonoidAlgebra.normElement R G`. -/
@[simp, grind =]
theorem single_mul_normElement (R : Type*) [Semiring R] {G : Type*} [Group G] [Fintype G]
    (h : G) : single h 1 * normElement R G = normElement R G := by
  rw [normElement_def, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun g _ ↦ by rw [single_mul_single, one_mul]; rfl).trans
    (Equiv.sum_comp (Equiv.mulLeft h) fun g : G ↦ single g (1 : R))

/-- Right multiplication by `single h 1` fixes `PaperLib.MonoidAlgebra.normElement R G`. -/
@[simp, grind =]
theorem normElement_mul_single (R : Type*) [Semiring R] {G : Type*} [Group G] [Fintype G]
    (h : G) : normElement R G * single h 1 = normElement R G := by
  rw [normElement_def, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun g _ ↦ by rw [single_mul_single, one_mul]; rfl).trans
    (Equiv.sum_comp (Equiv.mulRight h) fun g : G ↦ single g (1 : R))

end NormElementSemiring

section InvolutionAndCoeffDiff

variable {R G : Type*} [CommRing R]

/-- Untwisted group-inversion ring equivalence
`_root_.MonoidAlgebra R G ≃+* _root_.MonoidAlgebra R G` over a commutative group `G`, sending
`single g r ↦ single g⁻¹ r`. -/
def involutionRingEquiv [CommGroup G] :
    _root_.MonoidAlgebra R G ≃+* _root_.MonoidAlgebra R G where
  toFun := twistedInvolution (1 : G →* Rˣ)
  invFun := twistedInvolution (1 : G →* Rˣ)
  left_inv := twistedInvolution_twistedInvolution (1 : G →* Rˣ)
  right_inv := twistedInvolution_twistedInvolution (1 : G →* Rˣ)
  map_mul' x y := by rw [twistedInvolution_mul, mul_comm]
  map_add' := map_add (twistedInvolution (1 : G →* Rˣ))

/-- `PaperLib.MonoidAlgebra.involutionRingEquiv` agrees with
`_root_.MonoidAlgebra.twistedInvolution 1`. -/
theorem involutionRingEquiv_def [CommGroup G] (x : _root_.MonoidAlgebra R G) :
    involutionRingEquiv x = twistedInvolution (1 : G →* Rˣ) x := by rfl

/-- Evaluation of `PaperLib.MonoidAlgebra.involutionRingEquiv` on a monomial `single g r`. -/
@[simp, grind =]
theorem involutionRingEquiv_single [CommGroup G] (g : G) (r : R) :
    involutionRingEquiv (single g r) = single g⁻¹ r := by
  simp [involutionRingEquiv_def]

/-- `PaperLib.MonoidAlgebra.involutionRingEquiv` is an involution. -/
@[simp, grind =]
theorem involutionRingEquiv_involutive [CommGroup G] (x : _root_.MonoidAlgebra R G) :
    involutionRingEquiv (involutionRingEquiv x) = x :=
  twistedInvolution_twistedInvolution (1 : G →* Rˣ) x

/-- `PaperLib.MonoidAlgebra.involutionRingEquiv` is its own ring-equivalence inverse. -/
@[simp]
theorem involutionRingEquiv_symm [CommGroup G] :
    (involutionRingEquiv : _root_.MonoidAlgebra R G ≃+* _root_.MonoidAlgebra R G).symm =
      involutionRingEquiv := by
  rfl

/-- Untwisted `_root_.MonoidAlgebra.twistedInvolution 1` fixes
`PaperLib.MonoidAlgebra.normElement R G`. -/
@[simp, grind =]
theorem twistedInvolution_one_normElement [Group G] [Fintype G] :
    twistedInvolution (1 : G →* Rˣ) (normElement R G) = normElement R G := by
  rw [normElement_def, map_sum]
  exact (Finset.sum_congr rfl fun g _ ↦ by simp).trans
    (Equiv.sum_comp (Equiv.inv G) fun g : G ↦ single g (1 : R))

/-- `PaperLib.MonoidAlgebra.involutionRingEquiv` fixes
`PaperLib.MonoidAlgebra.normElement R G`. -/
@[simp, grind =]
theorem involutionRingEquiv_normElement [CommGroup G] [Fintype G] :
    involutionRingEquiv (normElement R G) = normElement R G :=
  twistedInvolution_one_normElement

/-- Additive coefficient-difference map `x ↦ x.coeff g₁ - x.coeff g₂` on
`_root_.MonoidAlgebra R G`. -/
def coeffDiff (g₁ g₂ : G) : _root_.MonoidAlgebra R G →+ R where
  toFun x := x.coeff g₁ - x.coeff g₂
  map_zero' := sub_self 0
  map_add' x y := by simp only [coeff_add, Finsupp.add_apply]; ring

/-- Evaluation of `PaperLib.MonoidAlgebra.coeffDiff g₁ g₂` at `x`. -/
@[simp, grind =]
theorem coeffDiff_apply (g₁ g₂ : G) (x : _root_.MonoidAlgebra R G) :
    coeffDiff g₁ g₂ x = x.coeff g₁ - x.coeff g₂ := by rfl

/-- Evaluation of `PaperLib.MonoidAlgebra.coeffDiff g₁ g₂` on a monomial `single g r`. -/
theorem coeffDiff_single [DecidableEq G] (g₁ g₂ g : G) (r : R) :
    coeffDiff g₁ g₂ (single g r) = (if g = g₁ then r else 0) - (if g = g₂ then r else 0) := by
  rw [coeffDiff_apply, coeff_single, Finsupp.single_apply, Finsupp.single_apply]

/-- Every coefficient-difference functional vanishes on
`PaperLib.MonoidAlgebra.normElement R G`. -/
@[grind =]
theorem coeffDiff_normElement [Fintype G] (g₁ g₂ : G) :
    coeffDiff g₁ g₂ (normElement R G) = 0 := by
  simp

end InvolutionAndCoeffDiff

section NormQuotientRing

variable (R G : Type*) [CommRing R] [CommGroup G] [Fintype G]

/-- The principal norm ideal `(N_G) = Ideal.span {normElement R G}` in
`_root_.MonoidAlgebra R G`. -/
def normIdeal : Ideal (_root_.MonoidAlgebra R G) := Ideal.span {normElement R G}

/-- Definitional unfolding of `PaperLib.MonoidAlgebra.normIdeal`. -/
theorem normIdeal_def : normIdeal R G = Ideal.span {normElement R G} := by rfl

/-- `PaperLib.MonoidAlgebra.normElement R G` belongs to `PaperLib.MonoidAlgebra.normIdeal R G`. -/
theorem normElement_mem_normIdeal : normElement R G ∈ normIdeal R G :=
  Ideal.subset_span (Set.mem_singleton _)

/-- The group-ring norm quotient `R[G] / (N_G)` of `_root_.MonoidAlgebra R G` by
`normIdeal R G`. -/
abbrev NormQuotient : Type _ := _root_.MonoidAlgebra R G ⧸ normIdeal R G

namespace NormQuotient

/-- Canonical quotient ring homomorphism `π_N : R[G] →+* R[G] / (N_G)`. -/
def mk : _root_.MonoidAlgebra R G →+* NormQuotient R G := Ideal.Quotient.mk (normIdeal R G)

/-- Definitional unfolding of `PaperLib.MonoidAlgebra.NormQuotient.mk`. -/
theorem mk_def : mk R G = Ideal.Quotient.mk (normIdeal R G) := by rfl

/-- The quotient homomorphism `PaperLib.MonoidAlgebra.NormQuotient.mk R G` is surjective. -/
theorem mk_surjective : Function.Surjective (mk R G) := Ideal.Quotient.mk_surjective

/-- The norm element `PaperLib.MonoidAlgebra.normElement R G` vanishes in `NormQuotient R G`. -/
@[simp, grind =]
theorem mk_normElement : mk R G (normElement R G) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (normElement_mem_normIdeal R G)

variable {R G}

/-- Descended group-inversion involutive ring automorphism on `NormQuotient R G`. -/
def involution : NormQuotient R G ≃+* NormQuotient R G :=
  let f : NormQuotient R G →+* NormQuotient R G :=
    Ideal.Quotient.lift (normIdeal R G)
      ((mk R G).comp
        (involutionRingEquiv : _root_.MonoidAlgebra R G ≃+* _root_.MonoidAlgebra R G).toRingHom)
      fun _ hx ↦ by
        rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, mk_def,
          Ideal.Quotient.eq_zero_iff_mem]
        rw [normIdeal_def, Ideal.mem_span_singleton] at hx ⊢
        obtain ⟨y, rfl⟩ := hx
        exact ⟨involutionRingEquiv y, by rw [map_mul, involutionRingEquiv_normElement]⟩
  have hf : ∀ z, f (f z) = z := fun z ↦ by
    obtain ⟨x, rfl⟩ := mk_surjective R G z
    exact congrArg (mk R G) (involutionRingEquiv_involutive x)
  { toFun := f, invFun := f, left_inv := hf, right_inv := hf,
    map_mul' := map_mul f, map_add' := map_add f }

/-- Compatibility of `PaperLib.MonoidAlgebra.NormQuotient.involution` with `NormQuotient.mk`
and `PaperLib.MonoidAlgebra.involutionRingEquiv`. -/
@[simp, grind =]
theorem involution_mk (x : _root_.MonoidAlgebra R G) :
    involution (mk R G x) = mk R G (involutionRingEquiv x) := by rfl

/-- The descended involution on `NormQuotient R G` is involutive. -/
@[simp, grind =]
theorem involution_involutive (z : NormQuotient R G) : involution (involution z) = z :=
  involution.left_inv z

/-- `PaperLib.MonoidAlgebra.NormQuotient.involution` is its own ring-equivalence inverse. -/
@[simp]
theorem involution_symm :
    (involution : NormQuotient R G ≃+* NormQuotient R G).symm = involution := by rfl

/-- Descended coefficient-difference additive homomorphism `NormQuotient R G →+ R` sending
`mk R G x` to `x.coeff g₁ - x.coeff g₂`. -/
def coeffDiff (g₁ g₂ : G) : NormQuotient R G →+ R :=
  QuotientAddGroup.lift (normIdeal R G).toAddSubgroup
    (PaperLib.MonoidAlgebra.coeffDiff g₁ g₂) fun x hx ↦ by
      change x ∈ normIdeal R G at hx
      rw [normIdeal_def, Ideal.mem_span_singleton] at hx
      obtain ⟨y, rfl⟩ := hx
      rw [mul_comm, AddMonoidHom.mem_ker]
      induction y using _root_.MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b iha ihb => rw [add_mul, map_add, iha, ihb, add_zero]
      | single h r =>
        have hsr : single h r * normElement R G = r • (single h 1 * normElement R G) := by
          rw [← smul_mul_assoc, smul_single, smul_eq_mul, mul_one]
        rw [hsr, single_mul_normElement, coeffDiff_apply, coeff_smul, Finsupp.smul_apply,
          Finsupp.smul_apply, coeff_normElement, coeff_normElement, sub_self]

/-- Evaluation of `PaperLib.MonoidAlgebra.NormQuotient.coeffDiff g₁ g₂` on a quotient class
`mk R G x`. -/
@[simp, grind =]
theorem coeffDiff_mk (g₁ g₂ : G) (x : _root_.MonoidAlgebra R G) :
    coeffDiff g₁ g₂ (mk R G x) = x.coeff g₁ - x.coeff g₂ := by rfl

private lemma coeffDiff_mk_eq (g₁ g₂ : G) (x : _root_.MonoidAlgebra R G) :
    coeffDiff g₁ g₂ (mk R G x) = PaperLib.MonoidAlgebra.coeffDiff g₁ g₂ x := rfl

variable (R G) in
/-- Canonical deck-monomial homomorphism `G →* (NormQuotient R G)ˣ` sending `g` to the unit
`mk R G (single g 1)` with inverse `mk R G (single g⁻¹ 1)`. -/
def deckMonomialHom : G →* (NormQuotient R G)ˣ where
  toFun g :=
    { val := mk R G (single g 1), inv := mk R G (single g⁻¹ 1)
      val_inv := by rw [← map_mul, single_mul_single, mul_inv_cancel, one_mul, ← one_def, map_one]
      inv_val := by rw [← map_mul, single_mul_single, inv_mul_cancel, one_mul, ← one_def, map_one] }
  map_one' := by ext; simp [← one_def]
  map_mul' g h := Units.ext <| by
    change mk R G (single (g * h) 1) = mk R G (single g 1) * mk R G (single h 1)
    rw [← map_mul, single_mul_single, one_mul]

/-- Coercion of the unit `deckMonomialHom R G g` to `NormQuotient R G`. -/
@[simp, grind =]
theorem coe_deckMonomialHom (g : G) :
    (deckMonomialHom R G g : NormQuotient R G) = mk R G (single g 1) := by rfl

/-- Coercion of the inverse unit `(deckMonomialHom R G g)⁻¹` to `NormQuotient R G`. -/
@[simp, grind =]
theorem coe_deckMonomialHom_inv (g : G) :
    (((deckMonomialHom R G g)⁻¹ : (NormQuotient R G)ˣ) : NormQuotient R G) =
      mk R G (single g⁻¹ 1) := by rfl

/-- An element `Δ : NormQuotient R G` is **Franz–Milnor symmetric** if `involution Δ` and `Δ`
represent the same `TauCeti.TorsionClass` modulo signed deck monomials `± mk R G (single g 1)`. -/
@[expose]
def IsFranzMilnorSymmetric (Δ : NormQuotient R G) : Prop :=
  TorsionClass.mk (deckMonomialHom R G) (involution Δ) = TorsionClass.mk (deckMonomialHom R G) Δ

/-- Definitional unfolding of `PaperLib.MonoidAlgebra.NormQuotient.IsFranzMilnorSymmetric`. -/
theorem isFranzMilnorSymmetric_def (Δ : NormQuotient R G) :
    IsFranzMilnorSymmetric Δ ↔
      TorsionClass.mk (deckMonomialHom R G) (involution Δ) =
        TorsionClass.mk (deckMonomialHom R G) Δ := Iff.rfl

/-- `Δ : NormQuotient R G` is Franz–Milnor symmetric iff `involution Δ = ± g · Δ` for some `g`. -/
@[grind =]
theorem isFranzMilnorSymmetric_iff (Δ : NormQuotient R G) :
    IsFranzMilnorSymmetric Δ ↔
      ∃ g : G, involution Δ = mk R G (single g 1) * Δ ∨
        involution Δ = -(mk R G (single g 1)) * Δ := by
  rw [isFranzMilnorSymmetric_def, TorsionClass.mk_eq_mk_iff]
  simp only [coe_deckMonomialHom]

/-- Zero is Franz–Milnor symmetric in `NormQuotient R G`. -/
theorem isFranzMilnorSymmetric_zero : IsFranzMilnorSymmetric (0 : NormQuotient R G) := by
  rw [isFranzMilnorSymmetric_def, map_zero]

/-- One is Franz–Milnor symmetric in `NormQuotient R G`. -/
theorem isFranzMilnorSymmetric_one : IsFranzMilnorSymmetric (1 : NormQuotient R G) := by
  rw [isFranzMilnorSymmetric_def, map_one]

/-- Franz–Milnor symmetry is closed under negation. -/
theorem IsFranzMilnorSymmetric.neg {Δ : NormQuotient R G} (hΔ : IsFranzMilnorSymmetric Δ) :
    IsFranzMilnorSymmetric (-Δ) := by
  rw [isFranzMilnorSymmetric_def] at hΔ ⊢
  rw [map_neg, TorsionClass.mk_neg, TorsionClass.mk_neg, hΔ]

/-- Franz–Milnor symmetry is closed under multiplication. -/
theorem IsFranzMilnorSymmetric.mul {Δ₁ Δ₂ : NormQuotient R G}
    (h₁ : IsFranzMilnorSymmetric Δ₁) (h₂ : IsFranzMilnorSymmetric Δ₂) :
    IsFranzMilnorSymmetric (Δ₁ * Δ₂) := by
  rw [isFranzMilnorSymmetric_def] at h₁ h₂ ⊢
  rw [map_mul, map_mul, map_mul, h₁, h₂]

/-- Franz–Milnor symmetry is closed under natural-number powers. -/
theorem IsFranzMilnorSymmetric.pow {Δ : NormQuotient R G} (hΔ : IsFranzMilnorSymmetric Δ)
    (n : ℕ) : IsFranzMilnorSymmetric (Δ ^ n) := by
  rw [isFranzMilnorSymmetric_def] at hΔ ⊢
  rw [map_pow, map_pow, map_pow, hΔ]

/-- Franz–Milnor symmetry is invariant under `NormQuotient.involution`. -/
@[grind =]
theorem isFranzMilnorSymmetric_involution_iff (Δ : NormQuotient R G) :
    IsFranzMilnorSymmetric (involution Δ) ↔ IsFranzMilnorSymmetric Δ := by
  rw [isFranzMilnorSymmetric_def, isFranzMilnorSymmetric_def, involution_involutive, eq_comm]

/-! #### Concrete `[Nontrivial]` witnesses over `ℤ` -/

/-- Nonzero Franz–Milnor symmetric witness `π_N(1 - g₁)` in
`NormQuotient ℤ (Multiplicative (ZMod 3))`. -/
def zmod3SymmetricWitness : NormQuotient ℤ (Multiplicative (ZMod 3)) :=
  mk ℤ (Multiplicative (ZMod 3)) (1 - single (Multiplicative.ofAdd (1 : ZMod 3)) 1)

/-- Definitional unfolding of `PaperLib.MonoidAlgebra.NormQuotient.zmod3SymmetricWitness`. -/
theorem zmod3SymmetricWitness_def :
    zmod3SymmetricWitness =
      mk ℤ (Multiplicative (ZMod 3)) (1 - single (Multiplicative.ofAdd (1 : ZMod 3)) 1) := by rfl

/-- `zmod3SymmetricWitness` is nonzero in `NormQuotient ℤ (Multiplicative (ZMod 3))`. -/
theorem zmod3SymmetricWitness_ne_zero : zmod3SymmetricWitness ≠ 0 := by
  intro h
  have hc := congrArg (coeffDiff (1 : Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)) h
  rw [zmod3SymmetricWitness_def, coeffDiff_mk_eq, map_zero, map_sub, one_def,
    coeffDiff_single, coeffDiff_single] at hc
  revert hc; decide

/-- `NormQuotient ℤ (Multiplicative (ZMod 3))` is nontrivial. -/
scoped instance instNontrivialIntZMod3 : Nontrivial (NormQuotient ℤ (Multiplicative (ZMod 3))) :=
  ⟨⟨zmod3SymmetricWitness, 0, zmod3SymmetricWitness_ne_zero⟩⟩

/-- `zmod3SymmetricWitness` satisfies `IsFranzMilnorSymmetric` with multiplier `-g₁⁻¹`. -/
theorem isFranzMilnorSymmetric_zmod3SymmetricWitness :
    IsFranzMilnorSymmetric zmod3SymmetricWitness := by
  rw [isFranzMilnorSymmetric_iff]
  refine ⟨Multiplicative.ofAdd (2 : ZMod 3), Or.inr ?_⟩
  rw [zmod3SymmetricWitness_def, involution_mk, one_def, map_sub involutionRingEquiv,
    involutionRingEquiv_single, involutionRingEquiv_single, ← one_def, ← map_neg, ← map_mul,
    one_def]
  congr 1
  have h1 : (1 : Multiplicative (ZMod 3))⁻¹ = 1 := rfl
  have h2 : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 2 := by decide
  have h3 : Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd 1 = 1 := by decide
  rw [neg_mul, mul_sub, single_mul_single, single_mul_single, mul_one, mul_one, h1, h2, h3, neg_sub]

/-- In `NormQuotient ℤ (Multiplicative (ZMod 3))`, the scalar `2` is nonzero and is not a signed
group element `± mk (single g 1)`. -/
theorem not_exists_signed_monomial_two_zmod3 :
    (mk ℤ (Multiplicative (ZMod 3)) 2 ≠ 0) ∧
      ¬ ∃ g : Multiplicative (ZMod 3),
          mk ℤ (Multiplicative (ZMod 3)) 2 = mk ℤ (Multiplicative (ZMod 3)) (single g 1) ∨
            mk ℤ (Multiplicative (ZMod 3)) 2 = -mk ℤ (Multiplicative (ZMod 3)) (single g 1) := by
  have h2 : (2 : _root_.MonoidAlgebra ℤ (Multiplicative (ZMod 3))) = single 1 2 := by
    rw [← Nat.cast_two, natCast_def, Nat.cast_two]
  have hc2 : coeffDiff (1 : Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)
      (mk ℤ (Multiplicative (ZMod 3)) 2) = 2 := by
    rw [h2, coeffDiff_mk_eq, coeffDiff_single]; decide
  refine ⟨fun h0 ↦ by rw [h0, map_zero] at hc2; omega, ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨k, rfl⟩ : ∃ k : ZMod 3, Multiplicative.ofAdd k = g := ⟨g.toAdd, rfl⟩
  rcases hg with hg | hg
  · rw [hg, coeffDiff_mk_eq, coeffDiff_single] at hc2; clear hg; revert k hc2; decide
  · rw [hg, map_neg, coeffDiff_mk_eq, coeffDiff_single] at hc2; clear hg; revert k hc2; decide

/-- Nonzero asymmetric witness `π_N(2 + h₁)` in `NormQuotient ℤ (Multiplicative (ZMod 4))`. -/
def zmod4AsymmetricWitness : NormQuotient ℤ (Multiplicative (ZMod 4)) :=
  mk ℤ (Multiplicative (ZMod 4)) (single 1 2 + single (Multiplicative.ofAdd (1 : ZMod 4)) 1)

/-- Definitional unfolding of `PaperLib.MonoidAlgebra.NormQuotient.zmod4AsymmetricWitness`. -/
theorem zmod4AsymmetricWitness_def :
    zmod4AsymmetricWitness =
      mk ℤ (Multiplicative (ZMod 4))
        (single 1 2 + single (Multiplicative.ofAdd (1 : ZMod 4)) 1) := by rfl

/-- `zmod4AsymmetricWitness` is nonzero in `NormQuotient ℤ (Multiplicative (ZMod 4))`. -/
theorem zmod4AsymmetricWitness_ne_zero : zmod4AsymmetricWitness ≠ 0 := by
  intro h
  have hc := congrArg (coeffDiff (1 : Multiplicative (ZMod 4)) (Multiplicative.ofAdd 1)) h
  rw [zmod4AsymmetricWitness_def, coeffDiff_mk_eq, map_zero, map_add, coeffDiff_single,
    coeffDiff_single] at hc
  revert hc; decide

/-- `NormQuotient ℤ (Multiplicative (ZMod 4))` is nontrivial. -/
scoped instance instNontrivialIntZMod4 : Nontrivial (NormQuotient ℤ (Multiplicative (ZMod 4))) :=
  ⟨⟨zmod4AsymmetricWitness, 0, zmod4AsymmetricWitness_ne_zero⟩⟩

private lemma coeffDiff_zmod4_asymm (g a : Multiplicative (ZMod 4)) :
    coeffDiff 1 a (mk ℤ (Multiplicative (ZMod 4)) (single g 1 *
      (single 1 2 + single (Multiplicative.ofAdd (1 : ZMod 4)) 1))) =
      ((if g * 1 = 1 then (2 : ℤ) else 0) - if g * 1 = a then 2 else 0) +
        ((if g * Multiplicative.ofAdd 1 = 1 then 1 else 0) -
          if g * Multiplicative.ofAdd 1 = a then 1 else 0) := by
  rw [mul_add, single_mul_single, single_mul_single, one_mul, one_mul, coeffDiff_mk_eq, map_add,
    coeffDiff_single, coeffDiff_single]

/-- `zmod4AsymmetricWitness` is not Franz–Milnor symmetric in
`NormQuotient ℤ (Multiplicative (ZMod 4))`. -/
theorem not_isFranzMilnorSymmetric_zmod4AsymmetricWitness :
    ¬ IsFranzMilnorSymmetric zmod4AsymmetricWitness := by
  rw [isFranzMilnorSymmetric_iff]
  rintro ⟨g, hg⟩
  obtain ⟨k, rfl⟩ : ∃ k : ZMod 4, Multiplicative.ofAdd k = g := ⟨g.toAdd, rfl⟩
  rcases hg with hg | hg
  · rw [zmod4AsymmetricWitness_def, involution_mk, ← map_mul, map_add involutionRingEquiv,
      involutionRingEquiv_single, involutionRingEquiv_single] at hg
    have d₁ := congrArg (coeffDiff 1 (Multiplicative.ofAdd (1 : ZMod 4))) hg
    have d₂ := congrArg (coeffDiff 1 (Multiplicative.ofAdd (3 : ZMod 4))) hg
    clear hg
    rw [coeffDiff_mk_eq, map_add, coeffDiff_single, coeffDiff_single,
      coeffDiff_zmod4_asymm] at d₁ d₂
    revert k d₁ d₂; decide
  · rw [zmod4AsymmetricWitness_def, involution_mk, ← map_neg, ← map_mul, neg_mul,
      map_add involutionRingEquiv, involutionRingEquiv_single, involutionRingEquiv_single,
      map_neg] at hg
    have d₁ := congrArg (coeffDiff 1 (Multiplicative.ofAdd (1 : ZMod 4))) hg
    have d₂ := congrArg (coeffDiff 1 (Multiplicative.ofAdd (3 : ZMod 4))) hg
    clear hg
    rw [coeffDiff_mk_eq, map_add, coeffDiff_single, coeffDiff_single, map_neg,
      coeffDiff_zmod4_asymm] at d₁ d₂
    revert k d₁ d₂; decide

end NormQuotient

end NormQuotientRing

end MonoidAlgebra

end NormQuotientAndFranzMilnor

/-! ### 2. Milnor and Kirk–Livingston boundary torsion duality and lift shears -/

namespace ReidemeisterTorsion

section CommGroupDuality

variable {U : Type*} [CommGroup U]

/-- **Milnor and Kirk–Livingston boundary torsion formula**: in a commutative group `U` with
`bar : U →* U`, if `τ_X = τ_bdry * τ_rel` and `τ_rel = (bar τ_X) ^ (-((-1 : ℤ) ^ d))`, then
`τ_bdry = τ_X * (bar τ_X) ^ ((-1 : ℤ) ^ d)`. -/
theorem boundaryTorsion_eq_of_poincareDuality {d : ℕ} {bar : U →* U} {τ_X τ_rel τ_bdry : U}
    (hmult : τ_X = τ_bdry * τ_rel) (hrel : τ_rel = bar τ_X ^ (-((-1 : ℤ) ^ d))) :
    τ_bdry = τ_X * bar τ_X ^ ((-1 : ℤ) ^ d) :=
  calc τ_bdry
      = τ_bdry * (bar τ_X ^ (-((-1 : ℤ) ^ d)) * bar τ_X ^ ((-1 : ℤ) ^ d)) := by
        rw [← _root_.zpow_add, neg_add_cancel, _root_.zpow_zero, mul_one]
    _ = τ_X * bar τ_X ^ ((-1 : ℤ) ^ d) := by rw [← mul_assoc, ← hrel, ← hmult]

/-- Conjugate boundary torsion formula under an involutive homomorphism `bar : U →* U`:
`bar τ_bdry = bar τ_X * τ_X ^ ((-1 : ℤ) ^ d)`. -/
theorem bar_boundaryTorsion_eq_of_poincareDuality {d : ℕ} {bar : U →* U}
    (hbar : ∀ u, bar (bar u) = u) {τ_X τ_rel τ_bdry : U}
    (hmult : τ_X = τ_bdry * τ_rel) (hrel : τ_rel = bar τ_X ^ (-((-1 : ℤ) ^ d))) :
    bar τ_bdry = bar τ_X * τ_X ^ ((-1 : ℤ) ^ d) := by
  rw [boundaryTorsion_eq_of_poincareDuality hmult hrel, map_mul, map_zpow, hbar]

/-- Even-dimensional norm factorization: when `Even d`, `τ_bdry = τ_X * bar τ_X`. -/
theorem boundaryTorsion_eq_mul_bar_of_even {d : ℕ} {bar : U →* U} {τ_X τ_rel τ_bdry : U}
    (heven : Even d) (hmult : τ_X = τ_bdry * τ_rel)
    (hrel : τ_rel = bar τ_X ^ (-((-1 : ℤ) ^ d))) : τ_bdry = τ_X * bar τ_X := by
  rw [boundaryTorsion_eq_of_poincareDuality hmult hrel, heven.neg_one_pow, _root_.zpow_one]

/-- Even-dimensional involution invariance: when `Even d` and `bar` is involutive,
`bar τ_bdry = τ_bdry`. -/
theorem bar_boundaryTorsion_eq_self_of_even {d : ℕ} {bar : U →* U} (hbar : ∀ u, bar (bar u) = u)
    {τ_X τ_rel τ_bdry : U} (heven : Even d) (hmult : τ_X = τ_bdry * τ_rel)
    (hrel : τ_rel = bar τ_X ^ (-((-1 : ℤ) ^ d))) : bar τ_bdry = τ_bdry := by
  rw [bar_boundaryTorsion_eq_of_poincareDuality hbar hmult hrel,
    boundaryTorsion_eq_mul_bar_of_even heven hmult hrel, heven.neg_one_pow, _root_.zpow_one,
    mul_comm]

/-- Four-manifold boundary norm factorization (`d = 4`): `τ_bdry = τ_X * bar τ_X`. -/
theorem boundaryTorsion_eq_mul_bar_dim_four {bar : U →* U} {τ_X τ_rel τ_bdry : U}
    (hmult : τ_X = τ_bdry * τ_rel) (hrel : τ_rel = bar τ_X ^ (-((-1 : ℤ) ^ (4 : ℕ)))) :
    τ_bdry = τ_X * bar τ_X :=
  boundaryTorsion_eq_mul_bar_of_even ⟨2, rfl⟩ hmult hrel

/-- Four-manifold boundary involution invariance (`d = 4`): `bar τ_bdry = τ_bdry`. -/
theorem bar_boundaryTorsion_eq_self_dim_four {bar : U →* U} (hbar : ∀ u, bar (bar u) = u)
    {τ_X τ_rel τ_bdry : U} (hmult : τ_X = τ_bdry * τ_rel)
    (hrel : τ_rel = bar τ_X ^ (-((-1 : ℤ) ^ (4 : ℕ)))) : bar τ_bdry = τ_bdry :=
  bar_boundaryTorsion_eq_self_of_even hbar ⟨2, rfl⟩ hmult hrel

/-- Odd-dimensional reciprocity: when `Odd d` and `τ_bdry = 1`, `τ_X = bar τ_X`. -/
theorem torsion_eq_bar_of_odd_of_boundary_eq_one {d : ℕ} {bar : U →* U} {τ_X τ_rel τ_bdry : U}
    (hodd : Odd d) (hbdry : τ_bdry = 1) (hmult : τ_X = τ_bdry * τ_rel)
    (hrel : τ_rel = bar τ_X ^ (-((-1 : ℤ) ^ d))) : τ_X = bar τ_X := by
  have h := boundaryTorsion_eq_of_poincareDuality hmult hrel
  rw [hbdry, hodd.neg_one_pow, _root_.zpow_neg_one] at h
  exact mul_inv_eq_one.mp h.symm

/-- Three-manifold reciprocity (`d = 3`) with `τ_bdry = 1`: `τ_X = bar τ_X`. -/
theorem torsion_eq_bar_dim_three_of_boundary_eq_one {bar : U →* U} {τ_X τ_rel τ_bdry : U}
    (hbdry : τ_bdry = 1) (hmult : τ_X = τ_bdry * τ_rel)
    (hrel : τ_rel = bar τ_X ^ (-((-1 : ℤ) ^ (3 : ℕ)))) : τ_X = bar τ_X :=
  torsion_eq_bar_of_odd_of_boundary_eq_one ⟨1, by ring⟩ hbdry hmult hrel

end CommGroupDuality

end ReidemeisterTorsion

namespace HomologicalComplex

section BasedHomologyBridge

open CategoryTheory _root_.Module ReidemeisterTorsion

/-- Bridge to `HomologicalComplex.reidemeisterTorsionWithHomology` over a field `F`: if bounded
complexes `C_X`, `C_rel`, `C_bdry` with acyclic `C_bdry` satisfy Milnor multiplicativity and
Poincaré–Lefschetz duality in `Fˣ` with respect to `bar : F ≃+* F`, then
`τ(C_bdry) = τ(C_X, h_X) * bar (τ(C_X, h_X)) ^ ((-1 : ℤ) ^ d)`. -/
theorem reidemeisterTorsionWithHomology_boundary_eq_of_poincareDuality
    {F : Type*} [Field F] (bar : F ≃+* F) (d : ℕ)
    {C_X C_rel C_bdry : ChainComplex (ModuleCat F) ℤ} {n_X n_rel n_bdry m_X m_rel : ℤ → ℕ}
    (c_X : ∀ i, Basis (Fin (n_X i)) F (C_X.X i)) (h_X : ∀ i, Basis (Fin (m_X i)) F (C_X.homology i))
    (c_rel : ∀ i, Basis (Fin (n_rel i)) F (C_rel.X i))
    (h_rel : ∀ i, Basis (Fin (m_rel i)) F (C_rel.homology i))
    (c_bdry : ∀ i, Basis (Fin (n_bdry i)) F (C_bdry.X i)) (hn_X : {i | n_X i ≠ 0}.Finite)
    (hmult : C_X.reidemeisterTorsionWithHomology c_X h_X =
      C_bdry.reidemeisterTorsion c_bdry * C_rel.reidemeisterTorsionWithHomology c_rel h_rel)
    (hrel : C_rel.reidemeisterTorsionWithHomology c_rel h_rel =
      bar (C_X.reidemeisterTorsionWithHomology c_X h_X) ^ (-((-1 : ℤ) ^ d))) :
    C_bdry.reidemeisterTorsion c_bdry =
      C_X.reidemeisterTorsionWithHomology c_X h_X *
        bar (C_X.reidemeisterTorsionWithHomology c_X h_X) ^ ((-1 : ℤ) ^ d) := by
  have hX0 : C_X.reidemeisterTorsionWithHomology c_X h_X ≠ 0 :=
    _root_.HomologicalComplex.reidemeisterTorsionWithHomology_ne_zero hn_X
  have hbarX0 : bar (C_X.reidemeisterTorsionWithHomology c_X h_X) ≠ 0 := (map_ne_zero bar).mpr hX0
  have hrel0 : C_rel.reidemeisterTorsionWithHomology c_rel h_rel ≠ 0 :=
    hrel ▸ zpow_ne_zero _ hbarX0
  have hbdry0 : C_bdry.reidemeisterTorsion c_bdry ≠ 0 := fun hb ↦
    hX0 (by rw [hb, zero_mul] at hmult; exact hmult)
  let uX : Fˣ := Units.mk0 _ hX0
  let uRel : Fˣ := Units.mk0 _ hrel0
  let uBdry : Fˣ := Units.mk0 _ hbdry0
  let barU : Fˣ →* Fˣ := Units.map bar.toRingHom.toMonoidHom
  have hu := boundaryTorsion_eq_of_poincareDuality (d := d) (bar := barU)
    (τ_X := uX) (τ_rel := uRel) (τ_bdry := uBdry)
    (Units.ext (by simpa [uX, uRel, uBdry] using hmult))
    (Units.ext (by
      change (uRel : F) = ((barU uX ^ (-((-1 : ℤ) ^ d)) : Fˣ) : F)
      rw [Units.val_zpow_eq_zpow_val]; exact hrel))
  simpa [uX, uBdry, barU, Units.val_zpow_eq_zpow_val] using congrArg Units.val hu

end BasedHomologyBridge

end HomologicalComplex

namespace Matrix

open _root_.Matrix

/-- The `3 × 3`-block upper-unitriangular lift-shear matrix on `(nB ⊕ nH) ⊕ nB'` induced by adding
`sBH` to cycle lifts and `(sBB', sHB')` to boundary preimage lifts. -/
def blockLiftShear {nB nH nB' R : Type*} [DecidableEq nB] [DecidableEq nH] [DecidableEq nB']
    [Zero R] [One R] (sBH : _root_.Matrix nB nH R) (sBB' : _root_.Matrix nB nB' R)
    (sHB' : _root_.Matrix nH nB' R) :
    _root_.Matrix ((nB ⊕ nH) ⊕ nB') ((nB ⊕ nH) ⊕ nB') R :=
  fromBlocks (fromBlocks 1 sBH 0 1) (of (Sum.elim sBB' sHB')) 0 1

/-- Definitional unfolding of `PaperLib.Matrix.blockLiftShear`. -/
theorem blockLiftShear_def {nB nH nB' R : Type*} [DecidableEq nB] [DecidableEq nH]
    [DecidableEq nB'] [Zero R] [One R] (sBH : _root_.Matrix nB nH R)
    (sBB' : _root_.Matrix nB nB' R) (sHB' : _root_.Matrix nH nB' R) :
    blockLiftShear sBH sBB' sHB' =
      fromBlocks (fromBlocks 1 sBH 0 1) (of (Sum.elim sBB' sHB')) 0 1 := by rfl

/-- Every `3 × 3`-block upper-unitriangular lift-shear matrix has determinant `1`. -/
@[simp, grind =]
theorem det_blockLiftShear {nB nH nB' R : Type*} [DecidableEq nB] [Fintype nB] [DecidableEq nH]
    [Fintype nH] [DecidableEq nB'] [Fintype nB'] [CommRing R]
    (sBH : _root_.Matrix nB nH R) (sBB' : _root_.Matrix nB nB' R)
    (sHB' : _root_.Matrix nH nB' R) :
    (blockLiftShear sBH sBB' sHB').det = 1 := by
  rw [blockLiftShear_def, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, det_one,
    det_one, mul_one, mul_one]

/-- The `3 × 3`-block upper-unitriangular lift-shear matrix in `GL ((nB ⊕ nH) ⊕ nB') R`. -/
noncomputable def blockLiftShearGL {nB nH nB' R : Type*} [DecidableEq nB] [Fintype nB]
    [DecidableEq nH] [Fintype nH] [DecidableEq nB'] [Fintype nB'] [CommRing R]
    (sBH : _root_.Matrix nB nH R) (sBB' : _root_.Matrix nB nB' R)
    (sHB' : _root_.Matrix nH nB' R) :
    GL ((nB ⊕ nH) ⊕ nB') R :=
  GeneralLinearGroup.mk' (blockLiftShear sBH sBB' sHB')
    (det_blockLiftShear sBH sBB' sHB' ▸ (invertibleOne : Invertible (1 : R)))

/-- The underlying matrix of `PaperLib.Matrix.blockLiftShearGL` is
`PaperLib.Matrix.blockLiftShear`. -/
@[simp, grind =]
theorem coe_blockLiftShearGL {nB nH nB' R : Type*} [DecidableEq nB] [Fintype nB] [DecidableEq nH]
    [Fintype nH] [DecidableEq nB'] [Fintype nB'] [CommRing R]
    (sBH : _root_.Matrix nB nH R) (sBB' : _root_.Matrix nB nB' R)
    (sHB' : _root_.Matrix nH nB' R) :
    (blockLiftShearGL sBH sBB' sHB' : _root_.Matrix ((nB ⊕ nH) ⊕ nB') ((nB ⊕ nH) ⊕ nB') R) =
      blockLiftShear sBH sBB' sHB' := by rfl

/-- The `GeneralLinearGroup.det` of `PaperLib.Matrix.blockLiftShearGL` equals `1`. -/
@[simp, grind =]
theorem det_blockLiftShearGL {nB nH nB' R : Type*} [DecidableEq nB] [Fintype nB] [DecidableEq nH]
    [Fintype nH] [DecidableEq nB'] [Fintype nB'] [CommRing R]
    (sBH : _root_.Matrix nB nH R) (sBB' : _root_.Matrix nB nB' R)
    (sHB' : _root_.Matrix nH nB' R) :
    GeneralLinearGroup.det (blockLiftShearGL sBH sBB' sHB') = 1 :=
  Units.ext (det_blockLiftShear sBH sBB' sHB')

/-! ### 3. Split `2`-complex acyclicity, Seifert matrix invertibility, and linking metabolizers -/

/-- Coordinatewise projection identifies `GL n (∀ k : I, R k)` with `∀ k : I, GL n (R k)`. -/
def glPiEquiv {n I : Type*} [DecidableEq n] [Fintype n] (R : I → Type*) [∀ k, Ring (R k)] :
    GL n (∀ k, R k) ≃* ∀ k, GL n (R k) :=
  (Units.mapEquiv (piRingEquiv (n := n) (β := R)).toMulEquiv).trans MulEquiv.piUnits

/-- Definitional unfolding of `PaperLib.Matrix.glPiEquiv`. -/
theorem glPiEquiv_def {n I : Type*} [DecidableEq n] [Fintype n] (R : I → Type*)
    [∀ k, Ring (R k)] :
    glPiEquiv (n := n) R =
      (Units.mapEquiv (piRingEquiv (n := n) (β := R)).toMulEquiv).trans MulEquiv.piUnits := by rfl

/-- Entrywise forward evaluation of `PaperLib.Matrix.glPiEquiv R`. -/
@[simp, grind =]
theorem coe_glPiEquiv_apply {n I : Type*} [DecidableEq n] [Fintype n] (R : I → Type*)
    [∀ k, Ring (R k)] (g : GL n (∀ k, R k)) (k : I) (i j : n) :
    (glPiEquiv R g k : _root_.Matrix n n (R k)) i j =
      (g : _root_.Matrix n n (∀ k, R k)) i j k := by rfl

/-- Entrywise inverse evaluation of `PaperLib.Matrix.glPiEquiv R`. -/
@[simp, grind =]
theorem coe_glPiEquiv_symm_apply {n I : Type*} [DecidableEq n] [Fintype n] (R : I → Type*)
    [∀ k, Ring (R k)] (f : ∀ k, GL n (R k)) (i j : n) (k : I) :
    ((glPiEquiv R).symm f : _root_.Matrix n n (∀ k, R k)) i j k =
      (f k : _root_.Matrix n n (R k)) i j := by rfl

/-- Over an indexed product of commutative rings `∀ k : I, R k`, a square matrix `M` has unit
determinant iff each coordinate matrix `(Pi.evalRingHom R k).mapMatrix M` has unit determinant. -/
theorem isUnit_det_pi_iff {n I : Type*} [DecidableEq n] [Fintype n] {R : I → Type*}
    [∀ k, CommRing (R k)] (M : _root_.Matrix n n (∀ k, R k)) :
    IsUnit M.det ↔ ∀ k, IsUnit ((Pi.evalRingHom R k).mapMatrix M).det := by
  rw [← isUnit_iff_isUnit_det]
  refine ⟨fun ⟨u, hu⟩ k ↦ ?_, fun h ↦ ?_⟩
  · subst hu; exact (isUnit_iff_isUnit_det _).mp ⟨glPiEquiv R u k, rfl⟩
  · classical
    choose u hu using fun k ↦ (isUnit_iff_isUnit_det _).mpr (h k)
    exact ⟨(glPiEquiv R).symm u, by ext i j k; exact congr_fun (congr_fun (hu k) i) j⟩

section SplitTwoComplex

variable {n m R : Type*} [CommRing R]

/-- Second differential `∂₂ : (n → R) →ₗ[R] (n → R) × (m → R)` of a split based `2`-complex,
given by `z ↦ (d₂.mulVec z, d₂Base.mulVec z)`. -/
def splitTwoPartial2 [Fintype n] (d₂ : _root_.Matrix n n R) (d₂Base : _root_.Matrix m n R) :
    (n → R) →ₗ[R] (n → R) × (m → R) := LinearMap.prod d₂.mulVecLin d₂Base.mulVecLin

/-- Definitional unfolding of `PaperLib.Matrix.splitTwoPartial2`. -/
theorem splitTwoPartial2_def [Fintype n] (d₂ : _root_.Matrix n n R)
    (d₂Base : _root_.Matrix m n R) :
    splitTwoPartial2 d₂ d₂Base = LinearMap.prod d₂.mulVecLin d₂Base.mulVecLin := by rfl

/-- Evaluation of `PaperLib.Matrix.splitTwoPartial2 d₂ d₂Base` at `z : n → R`. -/
@[simp, grind =]
theorem splitTwoPartial2_apply [Fintype n] (d₂ : _root_.Matrix n n R)
    (d₂Base : _root_.Matrix m n R) (z : n → R) :
    splitTwoPartial2 d₂ d₂Base z = (d₂.mulVec z, d₂Base.mulVec z) := by rfl

/-- First differential `∂₁ : (n → R) × (m → R) →ₗ[R] (m → R)` in split coordinates, given by
`(x, y) ↦ d₁.mulVec y`. -/
def splitTwoPartial1 [Fintype m] (d₁ : _root_.Matrix m m R) :
    ((n → R) × (m → R)) →ₗ[R] (m → R) :=
  d₁.mulVecLin.comp (LinearMap.snd R (n → R) (m → R))

/-- Definitional unfolding of `PaperLib.Matrix.splitTwoPartial1`. -/
theorem splitTwoPartial1_def [Fintype m] (d₁ : _root_.Matrix m m R) :
    splitTwoPartial1 (n := n) d₁ = d₁.mulVecLin.comp (LinearMap.snd R (n → R) (m → R)) := by rfl

/-- Evaluation of `PaperLib.Matrix.splitTwoPartial1 d₁` at `p : (n → R) × (m → R)`. -/
@[simp, grind =]
theorem splitTwoPartial1_apply [Fintype m] (d₁ : _root_.Matrix m m R)
    (p : (n → R) × (m → R)) :
    splitTwoPartial1 d₁ p = d₁.mulVec p.2 := by rfl

/-- Right-splitting section `s : (m → R) →ₗ[R] (n → R) × (m → R)`, `w ↦ (0, sMat.mulVec w)`. -/
def splitTwoSection [Fintype m] (sMat : _root_.Matrix m m R) :
    (m → R) →ₗ[R] (n → R) × (m → R) :=
  (LinearMap.inr R (n → R) (m → R)).comp sMat.mulVecLin

/-- Definitional unfolding of `PaperLib.Matrix.splitTwoSection`. -/
theorem splitTwoSection_def [Fintype m] (sMat : _root_.Matrix m m R) :
    splitTwoSection (n := n) sMat = (LinearMap.inr R (n → R) (m → R)).comp sMat.mulVecLin := by rfl

/-- Evaluation of `PaperLib.Matrix.splitTwoSection sMat` at `w : m → R`. -/
@[simp, grind =]
theorem splitTwoSection_apply [Fintype m] (sMat : _root_.Matrix m m R) (w : m → R) :
    splitTwoSection (n := n) sMat w = (0, sMat.mulVec w) := by rfl

/-- **Split `2`-complex acyclicity criterion**: for a based `2`-complex
`(n → R) →[∂₂] (n → R) × (m → R) →[∂₁] (m → R)` with `d₁ * sMat = 1` and `d₁ * d₂Base = 0`, the
complex is acyclic (`∂₁` surjective, `range ∂₂ = ker ∂₁`, `∂₂` injective) iff `IsUnit d₂.det`. -/
theorem isAcyclic_splitTwoComplex_iff_isUnit_det [DecidableEq n] [Fintype n] [DecidableEq m]
    [Fintype m] (d₂ : _root_.Matrix n n R) {d₂Base : _root_.Matrix m n R}
    {d₁ sMat : _root_.Matrix m m R} (hsplit : d₁ * sMat = 1) (hcomp : d₁ * d₂Base = 0) :
    (Function.Surjective (splitTwoPartial1 (n := n) d₁) ∧
        LinearMap.range (splitTwoPartial2 d₂ d₂Base) =
          LinearMap.ker (splitTwoPartial1 (n := n) d₁) ∧
        Function.Injective (splitTwoPartial2 d₂ d₂Base)) ↔
      IsUnit d₂.det := by
  -- Step 1: use the right-splitting `d₁ * sMat = 1` to force `d₂Base = 0`.
  have hsMat_d₁ : sMat * d₁ = 1 := mul_eq_one_comm.mp hsplit
  have hd₂Base : d₂Base = 0 := by
    rw [← _root_.Matrix.one_mul d₂Base, ← hsMat_d₁, _root_.Matrix.mul_assoc, hcomp,
      _root_.Matrix.mul_zero]
  have hbij_iff : Function.Bijective d₂.mulVecLin ↔ IsUnit d₂.det := by
    rw [← Module.End.isUnit_iff, ← isUnit_iff_isUnit_det]
    exact MulEquiv.isUnit_map (toLinAlgEquiv' (R := R) (n := n)).toMulEquiv
  refine ⟨fun ⟨_, hexact, hinj⟩ ↦ hbij_iff.mp ⟨fun z₁ z₂ hz ↦ ?_, fun x ↦ ?_⟩, fun hdet ↦ ?_⟩
  -- Step 2: deduce bijectivity of `d₂` from exactness and injectivity of `∂₂`.
  · apply hinj
    rw [splitTwoPartial2_apply, splitTwoPartial2_apply, hd₂Base, zero_mulVec, zero_mulVec]
    exact Prod.ext hz rfl
  · have hx : (x, (0 : m → R)) ∈ LinearMap.ker (splitTwoPartial1 (n := n) d₁) := by
      rw [LinearMap.mem_ker, splitTwoPartial1_apply, mulVec_zero]
    rw [← hexact, LinearMap.mem_range] at hx
    obtain ⟨z, hz⟩ := hx; exact ⟨z, congrArg Prod.fst hz⟩
  -- Step 3: conversely, unit determinant gives bijectivity of `d₂`, hence split acyclicity.
  · obtain ⟨hinj2, hsurj2⟩ := hbij_iff.mpr hdet
    have hsurj1 : Function.Surjective (splitTwoPartial1 (n := n) d₁) := fun w ↦
      ⟨splitTwoSection (n := n) sMat w, by
        rw [splitTwoSection_apply, splitTwoPartial1_apply, mulVec_mulVec, hsplit, one_mulVec]⟩
    refine ⟨hsurj1, le_antisymm ?_ ?_, fun z₁ z₂ hz ↦ hinj2 (congrArg Prod.fst hz)⟩
    · rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker, splitTwoPartial1_apply, splitTwoPartial2_apply, mulVec_mulVec,
        hcomp, zero_mulVec]
    · rintro ⟨x, y⟩ hxy
      rw [LinearMap.mem_ker, splitTwoPartial1_apply] at hxy
      have hy : y = 0 := by rw [← one_mulVec y, ← hsMat_d₁, ← mulVec_mulVec, hxy, mulVec_zero]
      obtain ⟨z, rfl⟩ := hsurj2 x
      exact ⟨z, by rw [splitTwoPartial2_apply, hd₂Base, zero_mulVec, hy]; rfl⟩

end SplitTwoComplex

/-- Twisted Seifert matrix `t • V.map Int.cast - Vᵀ.map Int.cast` over a commutative ring `R`. -/
def twistedSeifertMatrix {n R : Type*} [CommRing R] (V : _root_.Matrix n n ℤ) (t : R) :
    _root_.Matrix n n R :=
  t • V.map Int.cast - Vᵀ.map Int.cast

/-- Definitional unfolding of `PaperLib.Matrix.twistedSeifertMatrix`. -/
theorem twistedSeifertMatrix_def {n R : Type*} [CommRing R] (V : _root_.Matrix n n ℤ) (t : R) :
    twistedSeifertMatrix V t = t • V.map Int.cast - Vᵀ.map Int.cast := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.twistedSeifertMatrix V t` at `(i, j)`. -/
@[simp, grind =]
theorem twistedSeifertMatrix_apply {n R : Type*} [CommRing R] (V : _root_.Matrix n n ℤ) (t : R)
    (i j : n) : twistedSeifertMatrix V t i j = t * (V i j : R) - (V j i : R) := by
  simp [twistedSeifertMatrix_def]

/-- Indexed-product twisted Seifert matrix `((t k : R k) • V.map Int.cast - Vᵀ.map Int.cast)_{k}`
in `Matrix n n (∀ k : I, R k)` associated to `t : ∀ k : I, (R k)ˣ`. -/
def piTwistedSeifertMatrix {n I : Type*} {R : I → Type*} [∀ k, CommRing (R k)]
    (V : _root_.Matrix n n ℤ) (t : ∀ k, (R k)ˣ) : _root_.Matrix n n (∀ k, R k) :=
  twistedSeifertMatrix V (fun k ↦ (t k : R k))

/-- Definitional unfolding of `PaperLib.Matrix.piTwistedSeifertMatrix`. -/
theorem piTwistedSeifertMatrix_def {n I : Type*} {R : I → Type*} [∀ k, CommRing (R k)]
    (V : _root_.Matrix n n ℤ) (t : ∀ k, (R k)ˣ) :
    piTwistedSeifertMatrix V t = twistedSeifertMatrix V (fun k ↦ (t k : R k)) := by rfl

/-- Coordinatewise entry evaluation of `PaperLib.Matrix.piTwistedSeifertMatrix V t` at
`(i, j, k)`. -/
@[simp, grind =]
theorem piTwistedSeifertMatrix_apply {n I : Type*} {R : I → Type*} [∀ k, CommRing (R k)]
    (V : _root_.Matrix n n ℤ) (t : ∀ k, (R k)ˣ) (i j : n) (k : I) :
    piTwistedSeifertMatrix V t i j k = (t k : R k) * (V i j : R k) - (V j i : R k) := by
  simp [piTwistedSeifertMatrix_def]

/-- Projecting `PaperLib.Matrix.piTwistedSeifertMatrix V t` to coordinate `k` yields
`PaperLib.Matrix.twistedSeifertMatrix V (t k)`. -/
@[simp, grind =]
theorem map_piTwistedSeifertMatrix {n I : Type*} {R : I → Type*} [∀ k, CommRing (R k)]
    (V : _root_.Matrix n n ℤ) (t : ∀ k, (R k)ˣ) (k : I) :
    (piTwistedSeifertMatrix V t).map (Pi.evalRingHom R k) =
      twistedSeifertMatrix V (t k : R k) := by
  ext i j; simp

/-- Componentwise invertibility criterion for `piTwistedSeifertMatrix V t` over
`∀ k : I, R k`. -/
theorem isUnit_det_piTwistedSeifertMatrix_iff {n I : Type*} [DecidableEq n] [Fintype n]
    {R : I → Type*} [∀ k, CommRing (R k)] (V : _root_.Matrix n n ℤ) (t : ∀ k, (R k)ˣ) :
    IsUnit (piTwistedSeifertMatrix V t).det ↔
      ∀ k, IsUnit (((t k : R k) • V.map Int.cast - Vᵀ.map Int.cast :
        _root_.Matrix n n (R k))).det := by
  simp_rw [isUnit_det_pi_iff, RingHom.mapMatrix_apply, map_piTwistedSeifertMatrix,
    twistedSeifertMatrix_def]

/-- For any unimodular integral Seifert matrix `V` (`IsUnit (V - Vᵀ).det`), the product twisted
Seifert matrix `piTwistedSeifertMatrix V 1` at `t = 1` has unit determinant in `∀ k : I, R k`. -/
theorem isUnit_det_piTwistedSeifertMatrix_one {n I : Type*} [DecidableEq n] [Fintype n]
    {R : I → Type*} [∀ k, CommRing (R k)] {V : _root_.Matrix n n ℤ}
    (hV : IsUnit (V - Vᵀ).det) :
    IsUnit (piTwistedSeifertMatrix V (1 : ∀ k, (R k)ˣ)).det := by
  rw [isUnit_det_piTwistedSeifertMatrix_iff]
  intro k
  have hcast : ((1 : (R k)ˣ) : R k) • V.map Int.cast - Vᵀ.map Int.cast =
      (Int.castRingHom (R k)).mapMatrix (V - Vᵀ) := by ext i j; simp
  rw [Pi.one_apply, hcast, ← RingHom.map_det]
  exact hV.map (Int.castRingHom (R k))

end Matrix

namespace AddSubgroup

/-- A subgroup `B : _root_.AddSubgroup H` of an abelian group `H` is a **linking metabolizer** for
`link : H → H → A` if `H` is finite, `link` vanishes on `B × B`, and
`Nat.card B ^ 2 = Nat.card H`. -/
@[expose]
def IsLinkingMetabolizer {H A : Type*} [AddCommGroup H] [Zero A]
    (link : H → H → A) (B : _root_.AddSubgroup H) : Prop :=
  Finite H ∧ (∀ x ∈ B, ∀ y ∈ B, link x y = 0) ∧ Nat.card B ^ 2 = Nat.card H

/-- Definitional unfolding of `PaperLib.AddSubgroup.IsLinkingMetabolizer`. -/
theorem isLinkingMetabolizer_def {H A : Type*} [AddCommGroup H] [Zero A]
    (link : H → H → A) (B : _root_.AddSubgroup H) :
    IsLinkingMetabolizer link B ↔
      Finite H ∧ (∀ x ∈ B, ∀ y ∈ B, link x y = 0) ∧ Nat.card B ^ 2 = Nat.card H := Iff.rfl

/-- Characterization of `PaperLib.AddSubgroup.IsLinkingMetabolizer` when `Finite H` is already
known. -/
@[grind =]
theorem isLinkingMetabolizer_iff {H A : Type*} [AddCommGroup H] [Finite H]
    [Zero A] (link : H → H → A) (B : _root_.AddSubgroup H) :
    IsLinkingMetabolizer link B ↔
      (∀ x ∈ B, ∀ y ∈ B, link x y = 0) ∧ Nat.card B ^ 2 = Nat.card H :=
  and_iff_right ‹Finite H›

/-- Any ambient group admitting a linking metabolizer is finite. -/
theorem IsLinkingMetabolizer.finite {H A : Type*} [AddCommGroup H] [Zero A]
    {link : H → H → A} {B : _root_.AddSubgroup H} (hB : IsLinkingMetabolizer link B) :
    Finite H :=
  hB.1

/-- A linking metabolizer `B` is isotropic for the pairing `link`. -/
theorem IsLinkingMetabolizer.isotropic {H A : Type*} [AddCommGroup H] [Zero A]
    {link : H → H → A} {B : _root_.AddSubgroup H} (hB : IsLinkingMetabolizer link B)
    {x y : H} (hx : x ∈ B) (hy : y ∈ B) : link x y = 0 := hB.2.1 x hx y hy

/-- The square of the cardinality of a linking metabolizer `B` equals `Nat.card H`. -/
theorem IsLinkingMetabolizer.card_sq_eq {H A : Type*} [AddCommGroup H] [Zero A]
    {link : H → H → A} {B : _root_.AddSubgroup H} (hB : IsLinkingMetabolizer link B) :
    Nat.card B ^ 2 = Nat.card H := hB.2.2

/-- For a linking metabolizer `B : _root_.AddSubgroup H`, `Nat.card (H ⧸ B) = Nat.card B`. -/
theorem IsLinkingMetabolizer.card_quotient_eq_card {H A : Type*} [AddCommGroup H] [Zero A]
    {link : H → H → A} {B : _root_.AddSubgroup H} (hB : IsLinkingMetabolizer link B) :
    Nat.card (H ⧸ B) = Nat.card B := by
  have : Finite H := hB.finite
  have hlag := _root_.AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup B
  have hsq : Nat.card B * Nat.card B = Nat.card (H ⧸ B) * Nat.card B := by
    rw [← sq, hB.card_sq_eq, hlag]
  exact (Nat.mul_left_inj Nat.card_pos.ne').mp hsq.symm

/-- For a linking metabolizer `B : _root_.AddSubgroup H`,
`(Nat.card (H ⧸ B)) ^ 2 = Nat.card H`. -/
theorem IsLinkingMetabolizer.card_quotient_sq_eq {H A : Type*} [AddCommGroup H] [Zero A]
    {link : H → H → A} {B : _root_.AddSubgroup H} (hB : IsLinkingMetabolizer link B) :
    Nat.card (H ⧸ B) ^ 2 = Nat.card H := by rw [hB.card_quotient_eq_card, hB.card_sq_eq]

/-- Pulling back a linking metabolizer `B` along `q : G →+ H` intertwining `P : G → G → R₀` with
`link` via an injective map `ι : R₀ →+ A` yields an isotropic subgroup `B.comap q`. -/
theorem IsLinkingMetabolizer.isotropic_comap {G H R₀ A : Type*} [AddGroup G] [AddCommGroup H]
    [AddZeroClass R₀] [AddZeroClass A] {link : H → H → A} {B : _root_.AddSubgroup H}
    (hB : IsLinkingMetabolizer link B) {P : G → G → R₀} (q : G →+ H) (ι : R₀ →+ A)
    (hι : Function.Injective ι) (hcompat : ∀ x y : G, ι (P x y) = link (q x) (q y))
    {x y : G} (hx : x ∈ B.comap q) (hy : y ∈ B.comap q) : P x y = 0 :=
  hι (by rw [hcompat, map_zero]; exact hB.isotropic hx hy)

/-- Pulling back a linking metabolizer `B` along a surjective `q : G →+ H` gives a finite-index
subgroup `B.comap q` of index `Nat.card B` (hence nonzero). -/
theorem IsLinkingMetabolizer.index_comap_eq_card {G H A : Type*} [AddGroup G] [AddCommGroup H]
    [Zero A] {link : H → H → A} {B : _root_.AddSubgroup H}
    (hB : IsLinkingMetabolizer link B) {q : G →+ H} (hq : Function.Surjective q) :
    (B.comap q).index = Nat.card B ∧ (B.comap q).index ≠ 0 := by
  have : Finite H := hB.finite
  have hidx : (B.comap q).index = Nat.card B := by
    rw [B.index_comap_of_surjective hq, _root_.AddSubgroup.index, hB.card_quotient_eq_card]
  exact ⟨hidx, hidx ▸ Nat.card_pos.ne'⟩

/-- Pullback of a linking metabolizer along a surjective additive homomorphism between finite
abelian groups of equal cardinality remains a linking metabolizer. -/
theorem IsLinkingMetabolizer.comap_of_surjective {G H A : Type*} [AddCommGroup G]
    [AddCommGroup H] [Zero A] {link : H → H → A} {B : _root_.AddSubgroup H}
    (hB : IsLinkingMetabolizer link B) {q : G →+ H} (hq : Function.Surjective q)
    (hcard : Nat.card G = Nat.card H) :
    IsLinkingMetabolizer (fun x y ↦ link (q x) (q y)) (B.comap q) := by
  have : Finite H := hB.finite
  have hposG : 0 < Nat.card G := hcard ▸ Nat.card_pos
  have : Finite G := Nat.finite_of_card_ne_zero hposG.ne'
  refine ⟨inferInstance, fun x hx y hy ↦ hB.isotropic hx hy, ?_⟩
  have hlagG := _root_.AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (B.comap q)
  have hidx : Nat.card (G ⧸ B.comap q) = Nat.card B := (hB.index_comap_eq_card hq).1
  rw [hcard, ← hB.card_sq_eq, sq, hidx] at hlagG
  have hB_eq : Nat.card (B.comap q) = Nat.card B :=
    (Nat.mul_right_inj Nat.card_pos.ne').mp hlagG.symm
  rw [hB_eq, hB.card_sq_eq, hcard]

/-- Character descent: an additive character `χ : H →+ C` with `B ≤ χ.ker` descends to
`H ⧸ B →+ C`. -/
def quotientCharacter {H C : Type*} [AddCommGroup H] [AddCommGroup C]
    (B : _root_.AddSubgroup H) (χ : H →+ C) (hB : B ≤ χ.ker) : H ⧸ B →+ C :=
  QuotientAddGroup.lift B χ hB

/-- Definitional unfolding of `PaperLib.AddSubgroup.quotientCharacter`. -/
theorem quotientCharacter_def {H C : Type*} [AddCommGroup H] [AddCommGroup C]
    (B : _root_.AddSubgroup H) (χ : H →+ C) (hB : B ≤ χ.ker) :
    quotientCharacter B χ hB = QuotientAddGroup.lift B χ hB := by rfl

/-- Evaluation of `PaperLib.AddSubgroup.quotientCharacter B χ hB` on a coset
`QuotientAddGroup.mk x`. -/
@[simp, grind =]
theorem quotientCharacter_mk {H C : Type*} [AddCommGroup H] [AddCommGroup C]
    (B : _root_.AddSubgroup H) (χ : H →+ C) (hB : B ≤ χ.ker) (x : H) :
    quotientCharacter B χ hB (QuotientAddGroup.mk x) = χ x := by rfl

/-- Extending `quotientCharacter j.ker χ hB` along `QuotientAddGroup.kerLift j : H ⧸ j.ker →+ H_X`
to `χ_X : H_X →+ C` recovers `χ` along `j`. -/
theorem comp_eq_of_comp_kerLift_eq_quotientCharacter {H H_X C : Type*} [AddCommGroup H]
    [AddCommGroup H_X] [AddCommGroup C] (j : H →+ H_X) (χ : H →+ C) (hB : j.ker ≤ χ.ker)
    (χ_X : H_X →+ C)
    (hext : χ_X.comp (QuotientAddGroup.kerLift j) = quotientCharacter j.ker χ hB) :
    χ_X.comp j = χ := by ext x; exact DFunLike.congr_fun hext (QuotientAddGroup.mk x)

/-- Concrete `[Nontrivial]` positive witness: on `ZMod 2 × ZMod 2`, `(AddMonoidHom.fst _ _).ker`
is a linking metabolizer for `x₁ y₂ - x₂ y₁`. -/
theorem exists_nontrivial_isLinkingMetabolizer :
    ∃ (link : (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) → ZMod 2)
      (B : _root_.AddSubgroup (ZMod 2 × ZMod 2)),
      Nontrivial (ZMod 2 × ZMod 2) ∧ IsLinkingMetabolizer link B := by
  refine ⟨fun x y ↦ x.1 * y.2 - x.2 * y.1, (AddMonoidHom.fst (ZMod 2) (ZMod 2)).ker,
    inferInstance, inferInstance, ?_, ?_⟩
  · intro x hx y hy
    have hx0 : x.1 = 0 := AddMonoidHom.mem_ker.mp hx
    have hy0 : y.1 = 0 := AddMonoidHom.mem_ker.mp hy
    dsimp only; rw [hx0, hy0, zero_mul, mul_zero, sub_self]
  · have hlag := _root_.AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (AddMonoidHom.fst (ZMod 2) (ZMod 2)).ker
    have hcardH : Nat.card (ZMod 2 × ZMod 2) = 4 := by simp
    have hq : Nat.card ((ZMod 2 × ZMod 2) ⧸ (AddMonoidHom.fst (ZMod 2) (ZMod 2)).ker) = 2 := by
      rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
        (AddMonoidHom.fst (ZMod 2) (ZMod 2)) Prod.fst_surjective).toEquiv]
      exact Nat.card_zmod 2
    rw [hcardH, hq] at hlag
    have hcardB : Nat.card (AddMonoidHom.fst (ZMod 2) (ZMod 2)).ker = 2 := by omega
    rw [hcardB, hcardH]; norm_num

/-- Concrete `[Nontrivial]` negative witness: on `ZMod 2 × ZMod 2`, `⊥` is not a linking
metabolizer for `x₁ y₂ - x₂ y₁`. -/
theorem exists_nontrivial_not_isLinkingMetabolizer :
    ∃ (link : (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) → ZMod 2)
      (B : _root_.AddSubgroup (ZMod 2 × ZMod 2)),
      Nontrivial (ZMod 2 × ZMod 2) ∧ ¬ IsLinkingMetabolizer link B := by
  refine ⟨fun x y ↦ x.1 * y.2 - x.2 * y.1, ⊥, inferInstance, ?_⟩
  rw [isLinkingMetabolizer_def]; rintro ⟨-, -, hcard⟩
  have hcardH : Nat.card (ZMod 2 × ZMod 2) = 4 := by simp
  have hcardB : Nat.card (⊥ : _root_.AddSubgroup (ZMod 2 × ZMod 2)) = 1 := by simp
  rw [hcardH, hcardB] at hcard; omega

end AddSubgroup

namespace ReidemeisterTorsion

/-- Uniform reciprocity degree shift: if `-n i - n i = -2 * n₀` for all `i : ι`, then
`n i = n₀`. -/
theorem degreeShift_eq_of_reciprocity {ι : Type*} {n₀ : ℤ} {n : ι → ℤ}
    (hrec : ∀ i, -n i - n i = -2 * n₀) (i : ι) : n i = n₀ := by have := hrec i; omega

/-- **Coordinatewise product-ring slice norm factorization**: over `∀ i : ι, R i`, if each `i`
satisfies `4`-dimensional Poincaré–Lefschetz boundary duality (`f i = f_bdry i * f_rel i` with
`f_rel i = barU i (f i) ^ (-((-1 : ℤ) ^ 4))`), unit-involution compatibility, boundary gauge lift
`τ_M0 i = a i * t i ^ (n i) * f_bdry i`, `0`-surgery relation `Δ i = (1 - t i) * τ_M0 i`, and
uniform reciprocity `-n i - n i = -2 * n₀`, then `Δ = a * t ^ n₀ * (1 - t) * f * bar f`. -/
theorem sliceNormFactorization_of_reciprocity {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    {Δ τ_M0 : ∀ i, R i} {f f_rel f_bdry a t : ∀ i, (R i)ˣ}
    {barU : ∀ i, (R i)ˣ →* (R i)ˣ} {bar : ∀ i, R i →+* R i} {n : ι → ℤ} {n₀ : ℤ}
    (hmult : ∀ i, f i = f_bdry i * f_rel i)
    (hrel : ∀ i, f_rel i = barU i (f i) ^ (-((-1 : ℤ) ^ (4 : ℕ))))
    (hbar : ∀ i (u : (R i)ˣ), ((barU i u : (R i)ˣ) : R i) = bar i (u : R i))
    (hgauge : ∀ i, τ_M0 i = (a i : R i) * ((t i ^ n i : (R i)ˣ) : R i) * (f_bdry i : R i))
    (hsurg : ∀ i, Δ i = (1 - (t i : R i)) * τ_M0 i) (hrec : ∀ i, -n i - n i = -2 * n₀) :
    Δ = (fun i ↦ (a i : R i)) * (fun i ↦ ((t i ^ n₀ : (R i)ˣ) : R i)) *
      (1 - fun i ↦ (t i : R i)) * (fun i ↦ (f i : R i)) * (fun i ↦ bar i (f i : R i)) := by
  ext i
  have hn : n i = n₀ := degreeShift_eq_of_reciprocity hrec i
  have hbdry : f_bdry i = f i * barU i (f i) :=
    boundaryTorsion_eq_mul_bar_dim_four (hmult i) (hrel i)
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
  rw [hsurg i, hgauge i, hn, hbdry, Units.val_mul, hbar i (f i)]; ring

/-- Pushing forward the coordinatewise product-ring norm factorization along `ψ : (∀ i, R i) →+* S`
compatible with `barS : S →+* S` on `f` yields
`ψ Δ = ψ a * ψ (t ^ n₀) * (1 - ψ t) * ψ f * barS (ψ f)`. -/
theorem map_sliceNormFactorization_of_reciprocity {ι : Type*} {R : ι → Type*}
    [∀ i, CommRing (R i)] {S : Type*} [CommRing S] {Δ τ_M0 : ∀ i, R i}
    {f f_rel f_bdry a t : ∀ i, (R i)ˣ} {barU : ∀ i, (R i)ˣ →* (R i)ˣ}
    {bar : ∀ i, R i →+* R i} {n : ι → ℤ} {n₀ : ℤ}
    (hmult : ∀ i, f i = f_bdry i * f_rel i)
    (hrel : ∀ i, f_rel i = barU i (f i) ^ (-((-1 : ℤ) ^ (4 : ℕ))))
    (hbar : ∀ i (u : (R i)ˣ), ((barU i u : (R i)ˣ) : R i) = bar i (u : R i))
    (hgauge : ∀ i, τ_M0 i = (a i : R i) * ((t i ^ n i : (R i)ˣ) : R i) * (f_bdry i : R i))
    (hsurg : ∀ i, Δ i = (1 - (t i : R i)) * τ_M0 i) (hrec : ∀ i, -n i - n i = -2 * n₀)
    (ψ : (∀ i, R i) →+* S) (barS : S →+* S)
    (hψbar : barS (ψ (fun i ↦ (f i : R i))) = ψ (fun i ↦ bar i (f i : R i))) :
    ψ Δ = ψ (fun i ↦ (a i : R i)) * ψ (fun i ↦ ((t i ^ n₀ : (R i)ˣ) : R i)) *
      (1 - ψ (fun i ↦ (t i : R i))) * ψ (fun i ↦ (f i : R i)) *
      barS (ψ (fun i ↦ (f i : R i))) := by
  rw [sliceNormFactorization_of_reciprocity hmult hrel hbar hgauge hsurg hrec, hψbar]
  simp only [map_mul, map_sub, map_one]

end ReidemeisterTorsion

end PaperLib
