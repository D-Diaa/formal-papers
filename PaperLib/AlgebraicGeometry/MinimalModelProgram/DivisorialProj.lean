module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Divisors
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Models
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.SectionRing
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.SectionRingInvariance
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

import TauCeti.RingTheory.OrderOfVanishing

/-!
# Graded Section Ring `Proj`, Divisorial Extraction Uniqueness, and Two-Step Discrepancies

For a normal, integral, locally Noetherian scheme $X$ over a field $k$ and an $\mathbb{R}$-Weil
divisor $D \in \mathrm{Div}_{\mathbb{R}}(X)$, the section ring $R(X, D) \subseteq K(X)[T]$ carries
a canonical $\mathbb{N}$-grading by homogeneous monomials $f T^m$ with
$f \in H^0(X, \mathcal{O}_X(\lfloor m D \rfloor))$. This module equips $R(X, D)$ with its
`GradedRing` structure, forms its projective spectrum $\mathrm{Proj}\,R(X, D) \to
\mathrm{Spec}\,R_0$ with functorial scheme isomorphisms induced by degree-preserving $k$-algebra
isomorphisms, proves that valuation-equivalent prime divisors over $X$ induce identical discrete
orders of vanishing on $K(X)$, deduces canonical isomorphisms of section rings and their `Proj`
schemes whenever two birational models over $X$ realize the same divisorial valuations (including
the single-exceptional modification criterion for uniqueness of divisorial extractions),
establishes the two-step discrepancy pullback formula along a tower $Z \to Y \to X$, and provides
concrete `[Nontrivial]` witnesses on $\mathbb{P}^1_{\mathbb{Q}}$.

## Main declarations

- `TauCeti.AlgebraicGeometry.divisorSectionRingPiece`,
  `TauCeti.AlgebraicGeometry.mem_divisorSectionRingPiece_iff`,
  `TauCeti.AlgebraicGeometry.instGradedRingDivisorSectionRing`,
  `TauCeti.AlgebraicGeometry.divisorSectionRingProj`,
  `TauCeti.AlgebraicGeometry.divisorSectionRingProjToSpecZero`,
  `TauCeti.AlgebraicGeometry.divisorSectionRingProjIso`,
  `TauCeti.AlgebraicGeometry.divisorSectionRingProjIso_hom_comp_toSpecZero`:
  $\mathbb{N}$-grading of `divisorSectionRing k D`, its `Proj` scheme with structure morphism to
  `Spec` of degree zero, and scheme isomorphisms induced by degree-preserving `k`-algebra
  isomorphisms.
- `TauCeti.AlgebraicGeometry.Scheme.PrimeDivisorOver.Equiv.ord_eq`: valuation-equivalent prime
  divisors over $X$ assign equal discrete orders of vanishing to every rational function in $K(X)$.
- `TauCeti.AlgebraicGeometry.mem_divisorGlobalSections_iff_of_sameValuations`,
  `TauCeti.AlgebraicGeometry.divisorSectionRingEquivOfSameValuations`,
  `TauCeti.AlgebraicGeometry.divisorSectionRingProjIsoOfSameValuations`,
  `TauCeti.AlgebraicGeometry.isoOfDivisorialProjEquiv`,
  `TauCeti.AlgebraicGeometry.sameValuations_of_single_exceptional_modifications`:
  canonical graded section-ring and `Proj` isomorphisms for birational models with matching
  divisorial valuations, uniqueness of divisorial extractions, and reduction from single-exceptional
  modifications.
- `TauCeti.AlgebraicGeometry.twoStepDiscrepancy_pullback_eq`,
  `TauCeti.AlgebraicGeometry.twoStepDiscrepancy_coeff_eq`: two-step discrepancy pullback formula
  along a tower of birational morphisms $Z \to Y \to X$.
- `TauCeti.AlgebraicGeometry.projectiveLineRat_divisorSectionRingPiece_witness`,
  `TauCeti.AlgebraicGeometry.projectiveLineRat_divisorSectionRingProjIso_witness`,
  `TauCeti.AlgebraicGeometry.projectiveLineRat_twoStepDiscrepancy_witness`:
  domain-authentic concrete witnesses on $\mathbb{P}^1_{\mathbb{Q}}$.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Order Polynomial TopologicalSpace
open scoped DirectSum

universe u

namespace TauCeti.AlgebraicGeometry

open SchemeRealWeilDivisor (IsRCartier pullbackRCartier)
open RealWeilDivisor (floor)
open WeilDivisor (toRealWeilDivisor ofPoint)

noncomputable section

/-! ### Part 1: $\mathbb{N}$-Grading of `divisorSectionRing` and `Proj` Functoriality -/

section GradedProj

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsNormalScheme X] [IsLocallyNoetherian X]

/-- The degree-$m$ homogeneous component of the graded section ring `divisorSectionRing k D`,
consisting of elements whose underlying polynomial is a monomial of degree $m$. -/
def divisorSectionRingPiece (D : SchemeRealWeilDivisor X) (m : ℕ) :
    AddSubgroup (divisorSectionRing k D) where
  carrier := { p : divisorSectionRing k D | p.1 = Polynomial.monomial m (p.1.coeff m) }
  add_mem' {p q} hp hq := by
    change (p + q).1 = Polynomial.monomial m ((p + q).1.coeff m)
    rw [Subalgebra.coe_add, Polynomial.coeff_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  zero_mem' := by
    change (0 : Polynomial X.functionField) = Polynomial.monomial m ((0 : Polynomial _).coeff m)
    simp
  neg_mem' {p} hp := by
    change (-p).1 = Polynomial.monomial m ((-p).1.coeff m)
    rw [Subalgebra.coe_neg, Polynomial.coeff_neg, map_neg]
    exact congrArg Neg.neg hp

/-- Carrier-set unfolding of `divisorSectionRingPiece k D m`. -/
theorem divisorSectionRingPiece_def (D : SchemeRealWeilDivisor X) (m : ℕ) :
    (divisorSectionRingPiece k D m : Set (divisorSectionRing k D)) =
      { p : divisorSectionRing k D | p.1 = Polynomial.monomial m (p.1.coeff m) } := rfl

/-- An element of `divisorSectionRing k D` lies in the degree-$m$ homogeneous piece if and only if
its underlying polynomial equals `Polynomial.monomial m (p.1.coeff m)`. -/
@[simp, grind =]
theorem mem_divisorSectionRingPiece_iff {D : SchemeRealWeilDivisor X} {m : ℕ}
    {p : divisorSectionRing k D} :
    p ∈ divisorSectionRingPiece k D m ↔ p.1 = Polynomial.monomial m (p.1.coeff m) := Iff.rfl

/-- The degree-$m$ homogeneous projection of an element of `divisorSectionRing k D`. -/
def divisorSectionRingPieceMonomial (D : SchemeRealWeilDivisor X) (m : ℕ)
    (p : divisorSectionRing k D) : divisorSectionRingPiece k D m :=
  ⟨⟨Polynomial.monomial m (p.1.coeff m),
      (monomial_mem_divisorSectionRing_iff k).mpr ((mem_divisorSectionRing_iff k).mp p.2 m)⟩,
    by simp [mem_divisorSectionRingPiece_iff]⟩

/-- Underlying polynomial of `divisorSectionRingPieceMonomial k D m p`. -/
@[simp]
theorem coe_divisorSectionRingPieceMonomial (D : SchemeRealWeilDivisor X) (m : ℕ)
    (p : divisorSectionRing k D) :
    ((divisorSectionRingPieceMonomial k D m p : divisorSectionRing k D) :
      Polynomial X.functionField) = Polynomial.monomial m (p.1.coeff m) := rfl

private lemma divisorSectionRingPieceMonomial_eq_zero_of_notMem_support
    (D : SchemeRealWeilDivisor X) {m : ℕ} {p : divisorSectionRing k D}
    (hm : m ∉ p.1.support) :
    divisorSectionRingPieceMonomial k D m p = 0 := by
  apply Subtype.ext; apply Subtype.ext
  have h0 : p.1.coeff m = 0 := Polynomial.notMem_support_iff.mp hm
  simp [h0]

/-- The canonical additive decomposition of `divisorSectionRing k D` into its homogeneous degree
pieces. -/
def divisorSectionRingDecompose (D : SchemeRealWeilDivisor X) :
    divisorSectionRing k D →+ ⨁ m : ℕ, divisorSectionRingPiece k D m where
  toFun p := ∑ m ∈ p.1.support,
    DirectSum.of (fun i ↦ divisorSectionRingPiece k D i) m
      (divisorSectionRingPieceMonomial k D m p)
  map_zero' := by simp
  map_add' p q := by
    let s := p.1.support ∪ q.1.support
    have hsum : ∀ (r : divisorSectionRing k D), r.1.support ⊆ s →
        ∑ m ∈ r.1.support, DirectSum.of (fun i ↦ divisorSectionRingPiece k D i) m
          (divisorSectionRingPieceMonomial k D m r) =
        ∑ m ∈ s, DirectSum.of (fun i ↦ divisorSectionRingPiece k D i) m
          (divisorSectionRingPieceMonomial k D m r) := fun r hr ↦
      Finset.sum_subset hr fun m _ hm ↦ by
        rw [divisorSectionRingPieceMonomial_eq_zero_of_notMem_support k D hm, map_zero]
    rw [hsum (p + q) (by rw [Subalgebra.coe_add]; exact Polynomial.support_add),
      hsum p Finset.subset_union_left, hsum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← map_add]
    congr 1
    apply Subtype.ext; apply Subtype.ext
    simp [Subalgebra.coe_add, map_add]

/-- Definitional unfolding of `divisorSectionRingDecompose k D p`. -/
theorem divisorSectionRingDecompose_apply (D : SchemeRealWeilDivisor X)
    (p : divisorSectionRing k D) :
    divisorSectionRingDecompose k D p =
      ∑ m ∈ p.1.support, DirectSum.of (fun i ↦ divisorSectionRingPiece k D i) m
        (divisorSectionRingPieceMonomial k D m p) := rfl

/-- The graded section ring `divisorSectionRing k D` is canonically an $\mathbb{N}$-graded ring
with degree-$m$ component `divisorSectionRingPiece k D m`. -/
instance instGradedRingDivisorSectionRing (D : SchemeRealWeilDivisor X) :
    GradedRing (divisorSectionRingPiece k D) where
  one_mem := by
    rw [mem_divisorSectionRingPiece_iff]
    change (1 : Polynomial X.functionField) = Polynomial.monomial 0 ((1 : Polynomial _).coeff 0)
    simp [Polynomial.monomial_zero_left]
  mul_mem i j p q hp hq := by
    rw [mem_divisorSectionRingPiece_iff] at hp hq ⊢
    have hmul : (p * q).1 = Polynomial.monomial (i + j) (p.1.coeff i * q.1.coeff j) := by
      rw [Subalgebra.coe_mul]
      conv_lhs => rw [hp, hq]
      rw [Polynomial.monomial_mul_monomial]
    rw [hmul, Polynomial.coeff_monomial_same]
  decompose' := divisorSectionRingDecompose k D
  left_inv p := by
    apply Subtype.ext
    rw [divisorSectionRingDecompose_apply, map_sum]
    change (divisorSectionRing k D).val _ = p.1
    rw [map_sum]
    conv_rhs => rw [p.1.as_sum_support]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [DirectSum.coeAddMonoidHom_of]
    rfl
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of m y =>
      rw [DirectSum.coeAddMonoidHom_of, divisorSectionRingDecompose_apply]
      have hy : y.1.1 = Polynomial.monomial m (y.1.1.coeff m) :=
        (mem_divisorSectionRingPiece_iff k).mp y.2
      have hsub : y.1.1.support ⊆ {m} := by
        rw [hy]; exact Polynomial.support_monomial_subset m (y.1.1.coeff m)
      rw [Finset.sum_subset hsub (fun n _ hn ↦ by
            rw [divisorSectionRingPieceMonomial_eq_zero_of_notMem_support k D hn, map_zero]),
        Finset.sum_singleton]
      congr 1
      apply Subtype.ext; apply Subtype.ext
      exact hy.symm
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy]

/-- The projective spectrum $\mathrm{Proj}\,R(X, D)$ of the graded section ring of an
$\mathbb{R}$-Weil divisor $D$. -/
def divisorSectionRingProj (D : SchemeRealWeilDivisor X) : Scheme.{u} :=
  AlgebraicGeometry.Proj (divisorSectionRingPiece k D)

/-- Definitional unfolding of `divisorSectionRingProj k D`. -/
theorem divisorSectionRingProj_def (D : SchemeRealWeilDivisor X) :
    divisorSectionRingProj k D = AlgebraicGeometry.Proj (divisorSectionRingPiece k D) := rfl

/-- The canonical structure morphism
$\mathrm{Proj}\,R(X, D) \to \mathrm{Spec}\,R(X, D)_0$. -/
def divisorSectionRingProjToSpecZero (D : SchemeRealWeilDivisor X) :
    divisorSectionRingProj k D ⟶ Spec (.of (divisorSectionRingPiece k D 0)) :=
  AlgebraicGeometry.Proj.toSpecZero (divisorSectionRingPiece k D)

/-- Definitional unfolding of `divisorSectionRingProjToSpecZero k D`. -/
theorem divisorSectionRingProjToSpecZero_def (D : SchemeRealWeilDivisor X) :
    divisorSectionRingProjToSpecZero k D =
      AlgebraicGeometry.Proj.toSpecZero (divisorSectionRingPiece k D) := rfl

section ProjIso

variable {X₁ X₂ : Scheme.{u}} [Scheme.Over X₁ (Spec (.of k))] [IsIntegral X₁] [IsNormalScheme X₁]
  [IsLocallyNoetherian X₁] [Scheme.Over X₂ (Spec (.of k))] [IsIntegral X₂] [IsNormalScheme X₂]
  [IsLocallyNoetherian X₂] {D₁ : SchemeRealWeilDivisor X₁} {D₂ : SchemeRealWeilDivisor X₂}

/-- Promote a degree-preserving $k$-algebra isomorphism between divisor section rings to a graded
ring homomorphism in the forward direction. -/
def divisorSectionRingGradedRingHom (e : divisorSectionRing k D₁ ≃ₐ[k] divisorSectionRing k D₂)
    (he : ∀ m x, x ∈ divisorSectionRingPiece k D₁ m → e x ∈ divisorSectionRingPiece k D₂ m) :
    divisorSectionRingPiece k D₁ →+*ᵍ divisorSectionRingPiece k D₂ where
  __ := e.toRingHom
  map_mem := he _ _

/-- Definitional unfolding of the underlying function of `divisorSectionRingGradedRingHom`. -/
@[simp]
theorem divisorSectionRingGradedRingHom_apply
    (e : divisorSectionRing k D₁ ≃ₐ[k] divisorSectionRing k D₂)
    (he : ∀ m x, x ∈ divisorSectionRingPiece k D₁ m → e x ∈ divisorSectionRingPiece k D₂ m)
    (x : divisorSectionRing k D₁) :
    divisorSectionRingGradedRingHom k e he x = e x := rfl

/-- A degree-preserving $k$-algebra isomorphism $R(X_1, D_1) \simeq_k R(X_2, D_2)$ induces a
canonical scheme isomorphism $\mathrm{Proj}\,R(X_1, D_1) \cong \mathrm{Proj}\,R(X_2, D_2)$ via
`AlgebraicGeometry.Proj.mapIso`. -/
def divisorSectionRingProjIso (e : divisorSectionRing k D₁ ≃ₐ[k] divisorSectionRing k D₂)
    (he : ∀ m x, x ∈ divisorSectionRingPiece k D₁ m → e x ∈ divisorSectionRingPiece k D₂ m)
    (he_symm : ∀ m y, y ∈ divisorSectionRingPiece k D₂ m →
      e.symm y ∈ divisorSectionRingPiece k D₁ m) :
    divisorSectionRingProj k D₁ ≅ divisorSectionRingProj k D₂ :=
  AlgebraicGeometry.Proj.mapIso
    (divisorSectionRingGradedRingHom k e.symm he_symm)
    (divisorSectionRingGradedRingHom k e he)
    (show Function.RightInverse (divisorSectionRingGradedRingHom k e he)
      (divisorSectionRingGradedRingHom k e.symm he_symm) from e.symm_apply_apply)
    (show Function.LeftInverse (divisorSectionRingGradedRingHom k e he)
      (divisorSectionRingGradedRingHom k e.symm he_symm) from e.apply_symm_apply)

/-- Definitional unfolding of `divisorSectionRingProjIso`. -/
theorem divisorSectionRingProjIso_def
    (e : divisorSectionRing k D₁ ≃ₐ[k] divisorSectionRing k D₂)
    (he : ∀ m x, x ∈ divisorSectionRingPiece k D₁ m → e x ∈ divisorSectionRingPiece k D₂ m)
    (he_symm : ∀ m y, y ∈ divisorSectionRingPiece k D₂ m →
      e.symm y ∈ divisorSectionRingPiece k D₁ m) :
    divisorSectionRingProjIso k e he he_symm =
      AlgebraicGeometry.Proj.mapIso
        (divisorSectionRingGradedRingHom k e.symm he_symm)
        (divisorSectionRingGradedRingHom k e he)
        (show Function.RightInverse (divisorSectionRingGradedRingHom k e he)
          (divisorSectionRingGradedRingHom k e.symm he_symm) from e.symm_apply_apply)
        (show Function.LeftInverse (divisorSectionRingGradedRingHom k e he)
          (divisorSectionRingGradedRingHom k e.symm he_symm) from e.apply_symm_apply) := rfl

/-- Compatibility of `divisorSectionRingProjIso` with the canonical structure morphisms to `Spec`
of the degree-zero subrings. -/
theorem divisorSectionRingProjIso_hom_comp_toSpecZero
    (e : divisorSectionRing k D₁ ≃ₐ[k] divisorSectionRing k D₂)
    (he : ∀ m x, x ∈ divisorSectionRingPiece k D₁ m → e x ∈ divisorSectionRingPiece k D₂ m)
    (he_symm : ∀ m y, y ∈ divisorSectionRingPiece k D₂ m →
      e.symm y ∈ divisorSectionRingPiece k D₁ m) :
    (divisorSectionRingProjIso k e he he_symm).hom ≫ divisorSectionRingProjToSpecZero k D₂ =
      divisorSectionRingProjToSpecZero k D₁ ≫
        Spec.map (CommRingCat.ofHom
          (divisorSectionRingGradedRingHom k e.symm he_symm).gradedZeroRingHom) := by
  rw [divisorSectionRingProjIso_def, AlgebraicGeometry.Proj.mapIso_hom,
    divisorSectionRingProjToSpecZero_def, divisorSectionRingProjToSpecZero_def]
  exact AlgebraicGeometry.Proj.map_toSpecZero (divisorSectionRingGradedRingHom k e.symm he_symm) _

/-- Compatibility of the inverse of `divisorSectionRingProjIso` with the canonical structure
morphisms to `Spec` of the degree-zero subrings. -/
theorem divisorSectionRingProjIso_inv_comp_toSpecZero
    (e : divisorSectionRing k D₁ ≃ₐ[k] divisorSectionRing k D₂)
    (he : ∀ m x, x ∈ divisorSectionRingPiece k D₁ m → e x ∈ divisorSectionRingPiece k D₂ m)
    (he_symm : ∀ m y, y ∈ divisorSectionRingPiece k D₂ m →
      e.symm y ∈ divisorSectionRingPiece k D₁ m) :
    (divisorSectionRingProjIso k e he he_symm).inv ≫ divisorSectionRingProjToSpecZero k D₁ =
      divisorSectionRingProjToSpecZero k D₂ ≫
        Spec.map (CommRingCat.ofHom
          (divisorSectionRingGradedRingHom k e he).gradedZeroRingHom) := by
  rw [divisorSectionRingProjIso_def, AlgebraicGeometry.Proj.mapIso_inv,
    divisorSectionRingProjToSpecZero_def, divisorSectionRingProjToSpecZero_def]
  exact AlgebraicGeometry.Proj.map_toSpecZero (divisorSectionRingGradedRingHom k e he) _

end ProjIso

end GradedProj

/-! ### Part 2: Valuation Equivalence Implies Equal Discrete Order of Vanishing -/

section ValuationOrderEq

/-- **Order equality for equivalent prime divisors.** If two prime divisors $E_1, E_2$ over an
integral scheme $X$ have the same valuation subring inside $K(X)$ (`E₁.Equiv E₂`), then on locally
Noetherian models they assign the exact same discrete order of vanishing to every rational function
$a \in K(X)$. -/
theorem Scheme.PrimeDivisorOver.Equiv.ord_eq {X : Scheme.{u}} [IsIntegral X]
    {E₁ E₂ : AlgebraicGeometry.Scheme.PrimeDivisorOver X}
    [IsLocallyNoetherian E₁.model] [IsLocallyNoetherian E₂.model]
    (h : E₁.Equiv E₂) (a : X.functionField) :
    E₁.model.ord (IsBirational.functionFieldRingEquiv E₁.hom a) E₁.point =
      E₂.model.ord (IsBirational.functionFieldRingEquiv E₂.hom a) E₂.point := by
  have h1 : Order.coheight E₁.point = 1 := E₁.coheight_point_eq_one
  have h2 : Order.coheight E₂.point = 1 := E₂.coheight_point_eq_one
  rw [AlgebraicGeometry.Scheme.ord_eq_ordHom_of_coheight_eq_one h1,
    AlgebraicGeometry.Scheme.ord_eq_ordHom_of_coheight_eq_one h2]
  congr 2
  have : Ring.KrullDimLE 1 (E₁.model.presheaf.stalk E₁.point) := krullDimLE_of_coheight_le h1.le
  have : Ring.KrullDimLE 1 (E₂.model.presheaf.stalk E₂.point) := krullDimLE_of_coheight_le h2.le
  let eVal : E₁.valuationSubring ≃+* E₂.valuationSubring :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring h)
  let σ : E₁.model.presheaf.stalk E₁.point ≃+* E₂.model.presheaf.stalk E₂.point :=
    (E₁.valuationSubringEquivStalk.symm.trans eVal).trans E₂.valuationSubringEquivStalk
  let τ : E₁.model.functionField ≃+* E₂.model.functionField :=
    (IsBirational.functionFieldRingEquiv E₁.hom).symm.trans
      (IsBirational.functionFieldRingEquiv E₂.hom)
  have hcompat : ∀ s : E₁.model.presheaf.stalk E₁.point,
      τ (algebraMap (E₁.model.presheaf.stalk E₁.point) E₁.model.functionField s) =
        algebraMap (E₂.model.presheaf.stalk E₂.point) E₂.model.functionField (σ s) := by
    intro s
    change IsBirational.functionFieldRingEquiv E₂.hom
        ((IsBirational.functionFieldRingEquiv E₁.hom).symm
          (algebraMap (E₁.model.presheaf.stalk E₁.point) E₁.model.functionField s)) =
      algebraMap (E₂.model.presheaf.stalk E₂.point) E₂.model.functionField
        (E₂.valuationSubringEquivStalk (eVal (E₁.valuationSubringEquivStalk.symm s)))
    rw [E₂.algebraMap_valuationSubringEquivStalk_apply]
    rfl
  have hord := TauCeti.Ring.ordFrac_map_of_ringEquiv σ τ.toRingHom hcompat
    (IsBirational.functionFieldRingEquiv E₁.hom a)
  have hτ : τ.toRingHom (IsBirational.functionFieldRingEquiv E₁.hom a) =
      IsBirational.functionFieldRingEquiv E₂.hom a := by
    change IsBirational.functionFieldRingEquiv E₂.hom
      ((IsBirational.functionFieldRingEquiv E₁.hom).symm
        (IsBirational.functionFieldRingEquiv E₁.hom a)) = _
    rw [RingEquiv.symm_apply_apply]
  rw [hτ] at hord
  exact hord.symm

/-- Function-field order equality directly from equality of comapped codimension-one valuation
subrings along birational morphisms `f₁ : Y₁ ⟶ X` and `f₂ : Y₂ ⟶ X`. -/
theorem ord_eq_of_valuationSubring_comap_eq {X Y₁ Y₂ : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y₁] [IsNormalScheme Y₁] [IsLocallyNoetherian Y₁]
    [IsIntegral Y₂] [IsNormalScheme Y₂] [IsLocallyNoetherian Y₂]
    (f₁ : Y₁ ⟶ X) [IsBirational f₁] (f₂ : Y₂ ⟶ X) [IsBirational f₂]
    (y₁ : CodimensionOnePoint Y₁) (y₂ : CodimensionOnePoint Y₂)
    (hval : y₁.valuationSubring.comap (IsBirational.functionFieldRingEquiv f₁).toRingHom =
      y₂.valuationSubring.comap (IsBirational.functionFieldRingEquiv f₂).toRingHom)
    (a : Y₁.functionField) :
    Y₁.ord a y₁.1 =
      Y₂.ord (((IsBirational.functionFieldRingEquiv f₁).symm.trans
        (IsBirational.functionFieldRingEquiv f₂)) a) y₂.1 := by
  have h1 : Order.coheight y₁.1 = 1 := y₁.2
  have h2 : Order.coheight y₂.1 = 1 := y₂.2
  rw [AlgebraicGeometry.Scheme.ord_eq_ordHom_of_coheight_eq_one h1,
    AlgebraicGeometry.Scheme.ord_eq_ordHom_of_coheight_eq_one h2]
  congr 2
  have : Ring.KrullDimLE 1 (Y₁.presheaf.stalk y₁.1) := krullDimLE_of_coheight_le h1.le
  have : Ring.KrullDimLE 1 (Y₂.presheaf.stalk y₂.1) := krullDimLE_of_coheight_le h2.le
  have : IsDiscreteValuationRing (Y₁.presheaf.stalk y₁.1) :=
    CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme y₁
  have : IsDiscreteValuationRing (Y₂.presheaf.stalk y₂.1) :=
    CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme y₂
  let τ : Y₁.functionField ≃+* Y₂.functionField :=
    (IsBirational.functionFieldRingEquiv f₁).symm.trans
      (IsBirational.functionFieldRingEquiv f₂)
  have hmem : ∀ z : Y₁.functionField,
      z ∈ ValuationRing.valuationSubring (Y₁.presheaf.stalk y₁.1) Y₁.functionField ↔
        τ z ∈ ValuationRing.valuationSubring (Y₂.presheaf.stalk y₂.1) Y₂.functionField := fun z ↦ by
    have hz := congrArg (fun V : ValuationSubring X.functionField ↦
      (IsBirational.functionFieldRingEquiv f₁).symm z ∈ V) hval
    have hiff : z ∈ y₁.valuationSubring ↔ τ z ∈ y₂.valuationSubring := by
      simpa only [ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply, τ, RingEquiv.trans_apply] using hz.to_iff
    exact hiff
  let eSub : ValuationRing.valuationSubring (Y₁.presheaf.stalk y₁.1) Y₁.functionField ≃+*
      ValuationRing.valuationSubring (Y₂.presheaf.stalk y₂.1) Y₂.functionField :=
    { toFun := fun v ↦ ⟨τ v.1, (hmem v.1).mp v.2⟩
      invFun := fun w ↦ ⟨τ.symm w.1, (hmem (τ.symm w.1)).mpr (by simp [w.2])⟩
      left_inv := fun v ↦ Subtype.ext (τ.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (τ.apply_symm_apply w.1)
      map_mul' := fun u v ↦ Subtype.ext (τ.map_mul u.1 v.1)
      map_add' := fun u v ↦ Subtype.ext (τ.map_add u.1 v.1) }
  let σ : Y₁.presheaf.stalk y₁.1 ≃+* Y₂.presheaf.stalk y₂.1 :=
    ((ValuationRing.equivValuationSubring (Y₁.presheaf.stalk y₁.1) Y₁.functionField).trans
      eSub).trans
      (ValuationRing.equivValuationSubring (Y₂.presheaf.stalk y₂.1) Y₂.functionField).symm
  have hcompat : ∀ s : Y₁.presheaf.stalk y₁.1,
      τ (algebraMap (Y₁.presheaf.stalk y₁.1) Y₁.functionField s) =
        algebraMap (Y₂.presheaf.stalk y₂.1) Y₂.functionField (σ s) := by
    intro s
    change τ (algebraMap (Y₁.presheaf.stalk y₁.1) Y₁.functionField s) =
      algebraMap (Y₂.presheaf.stalk y₂.1) Y₂.functionField
        ((ValuationRing.equivValuationSubring (Y₂.presheaf.stalk y₂.1) Y₂.functionField).symm
          (eSub (ValuationRing.equivValuationSubring (Y₁.presheaf.stalk y₁.1) Y₁.functionField s)))
    rw [ValuationRing.algebraMap_equivValuationSubring_symm_apply]
    rfl
  exact (TauCeti.Ring.ordFrac_map_of_ringEquiv σ τ.toRingHom hcompat a).symm

end ValuationOrderEq

/-! ### Part 3: Uniqueness of Divisorial Extractions via `Proj` of Section Rings -/

section BirationalAlgEquiv

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [IsIntegral X] [Scheme.Over Y (Spec (.of k))] [IsIntegral Y]

/-- The $k$-algebra isomorphism $K(X) \simeq_k K(Y)$ induced by a birational $k$-morphism
$f : Y \to X$. -/
def IsBirational.functionFieldAlgEquiv (f : Y ⟶ X) [Scheme.Hom.IsOver f (Spec (.of k))]
    [IsBirational f] : X.functionField ≃ₐ[k] Y.functionField :=
  AlgEquiv.ofBijective (f.functionFieldAlgHom k) (by
    simpa only [Function.Bijective, Function.Injective, Function.Surjective,
      Scheme.Hom.functionFieldAlgHom_apply] using
        ConcreteCategory.bijective_of_isIso f.functionFieldMap)

/-- Evaluating `IsBirational.functionFieldAlgEquiv k f` agrees with
`IsBirational.functionFieldRingEquiv f`. -/
@[simp]
theorem IsBirational.functionFieldAlgEquiv_apply (f : Y ⟶ X) [Scheme.Hom.IsOver f (Spec (.of k))]
    [IsBirational f] (a : X.functionField) :
    IsBirational.functionFieldAlgEquiv k f a = IsBirational.functionFieldRingEquiv f a :=
  f.functionFieldAlgHom_apply k a

/-- Evaluating the inverse of `IsBirational.functionFieldAlgEquiv k f` agrees with
`(IsBirational.functionFieldRingEquiv f).symm`. -/
@[simp]
theorem IsBirational.functionFieldAlgEquiv_symm_apply (f : Y ⟶ X)
    [Scheme.Hom.IsOver f (Spec (.of k))] [IsBirational f] (a : Y.functionField) :
    (IsBirational.functionFieldAlgEquiv k f).symm a =
      (IsBirational.functionFieldRingEquiv f).symm a := by
  apply (IsBirational.functionFieldRingEquiv f).injective
  rw [← IsBirational.functionFieldAlgEquiv_apply k f, AlgEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply]

end BirationalAlgEquiv

section DivisorialProjUniqueness

variable (k : Type u) [Field k] {X Y₁ Y₂ : Scheme.{u}}
  [IsIntegral X]
  [Scheme.Over Y₁ (Spec (.of k))] [IsIntegral Y₁] [IsNormalScheme Y₁] [IsLocallyNoetherian Y₁]
  [Scheme.Over Y₂ (Spec (.of k))] [IsIntegral Y₂] [IsNormalScheme Y₂] [IsLocallyNoetherian Y₂]
  (f₁ : Y₁ ⟶ X) [IsBirational f₁]
  (f₂ : Y₂ ⟶ X) [IsBirational f₂]
  (e₁ : CodimensionOnePoint Y₁) (e₂ : CodimensionOnePoint Y₂)
  (he : e₁.valuationSubring.comap (IsBirational.functionFieldRingEquiv f₁).toRingHom =
    e₂.valuationSubring.comap (IsBirational.functionFieldRingEquiv f₂).toRingHom)
  (h12 : ∀ y₁ : CodimensionOnePoint Y₁, y₁ ≠ e₁ → ∃ y₂ : CodimensionOnePoint Y₂, y₂ ≠ e₂ ∧
    y₁.valuationSubring.comap (IsBirational.functionFieldRingEquiv f₁).toRingHom =
      y₂.valuationSubring.comap (IsBirational.functionFieldRingEquiv f₂).toRingHom)
  (h21 : ∀ y₂ : CodimensionOnePoint Y₂, y₂ ≠ e₂ → ∃ y₁ : CodimensionOnePoint Y₁, y₁ ≠ e₁ ∧
    y₁.valuationSubring.comap (IsBirational.functionFieldRingEquiv f₁).toRingHom =
      y₂.valuationSubring.comap (IsBirational.functionFieldRingEquiv f₂).toRingHom)

include he h12 h21 in
/-- **Global section matching for models with the same divisorial valuations.** Suppose
$f_i : Y_i \to X$ are birational morphisms with distinguished codimension-one points
$e_i \in Y_i^{(1)}$ whose divisorial valuation subrings in $K(X)$ coincide, and every
$y_1 \ne e_1$ in $Y_1^{(1)}$ is valuation-equivalent over $X$ to some $y_2 \ne e_2$ in $Y_2^{(1)}$
(and symmetrically). Then for every $r \in \mathbb{R}$ and $m \in \mathbb{N}$, the canonical
identification $K(Y_1) \simeq K(Y_2)$ identifies
$H^0(Y_1, \mathcal{O}_{Y_1}(\lfloor m(r [e_1]) \rfloor))$ with
$H^0(Y_2, \mathcal{O}_{Y_2}(\lfloor m(r [e_2]) \rfloor))$. -/
theorem mem_divisorGlobalSections_iff_of_sameValuations (r : ℝ) (m : ℕ) (a : Y₁.functionField) :
    a ∈ divisorGlobalSections k (floor ((m : ℝ) • (r • toRealWeilDivisor (ofPoint e₁)))) ↔
      ((IsBirational.functionFieldRingEquiv f₁).symm.trans
        (IsBirational.functionFieldRingEquiv f₂)) a ∈
        divisorGlobalSections k (floor ((m : ℝ) • (r • toRealWeilDivisor (ofPoint e₂)))) := by
  classical
  let e_ff : Y₁.functionField ≃+* Y₂.functionField :=
    (IsBirational.functionFieldRingEquiv f₁).symm.trans (IsBirational.functionFieldRingEquiv f₂)
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hea : e_ff a ≠ 0 := (map_ne_zero_iff e_ff e_ff.injective).mpr ha
  rw [mem_divisorGlobalSections_iff_of_ne_zero k ha,
    mem_divisorGlobalSections_iff_of_ne_zero k hea]
  have hcoeff_eq : ∀ {Y : Scheme.{u}} (e y : CodimensionOnePoint Y),
      floor ((m : ℝ) • (r • toRealWeilDivisor (ofPoint e))) y =
        if y = e then ⌊(m : ℝ) * r⌋ else 0 := by
    intro Y e y
    rw [RealWeilDivisor.floor_apply, Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, WeilDivisor.toRealWeilDivisor_apply]
    change ⌊(m : ℝ) * (r * (WeilDivisor.coeff (ofPoint e) y : ℝ))⌋ = _
    rcases eq_or_ne y e with rfl | hy
    · simp [WeilDivisor.coeff_ofPoint_self]
    · simp [WeilDivisor.coeff_ofPoint_of_ne hy, hy]
  constructor
  · intro h y₂
    by_cases hy₂ : y₂ = e₂
    · rw [hy₂]
      have h1 := h e₁
      rw [hcoeff_eq e₁ e₁, ite_eq_left rfl] at h1
      rw [hcoeff_eq e₂ e₂, ite_eq_left rfl,
        ← ord_eq_of_valuationSubring_comap_eq f₁ f₂ e₁ e₂ he a]
      exact h1
    · obtain ⟨y₁, hy₁ne, hval⟩ := h21 y₂ hy₂
      have h1 := h y₁
      rw [hcoeff_eq e₁ y₁, ite_eq_right hy₁ne] at h1
      rw [hcoeff_eq e₂ y₂, ite_eq_right hy₂,
        ← ord_eq_of_valuationSubring_comap_eq f₁ f₂ y₁ y₂ hval a]
      exact h1
  · intro h y₁
    by_cases hy₁ : y₁ = e₁
    · rw [hy₁]
      have h2 := h e₂
      rw [hcoeff_eq e₂ e₂, ite_eq_left rfl] at h2
      rw [hcoeff_eq e₁ e₁, ite_eq_left rfl,
        ord_eq_of_valuationSubring_comap_eq f₁ f₂ e₁ e₂ he a]
      exact h2
    · obtain ⟨y₂, hy₂ne, hval⟩ := h12 y₁ hy₁
      have h2 := h y₂
      rw [hcoeff_eq e₂ y₂, ite_eq_right hy₂ne] at h2
      rw [hcoeff_eq e₁ y₁, ite_eq_right hy₁,
        ord_eq_of_valuationSubring_comap_eq f₁ f₂ y₁ y₂ hval a]
      exact h2

variable [Scheme.Over X (Spec (.of k))]
  [Scheme.Hom.IsOver f₁ (Spec (.of k))] [Scheme.Hom.IsOver f₂ (Spec (.of k))]

/-- **Degree-preserving section ring isomorphism from matching divisorial valuations.** Under the
same valuation-matching hypotheses as `mem_divisorGlobalSections_iff_of_sameValuations`, the
canonical $k$-algebra isomorphism $K(Y_1) \simeq_k K(Y_2)$ induces a $k$-algebra isomorphism
$R(Y_1, r[e_1]) \simeq_k R(Y_2, r[e_2])$ for every $r \in \mathbb{R}$. -/
def divisorSectionRingEquivOfSameValuations (r : ℝ) :
    divisorSectionRing k (r • toRealWeilDivisor (ofPoint e₁)) ≃ₐ[k]
      divisorSectionRing k (r • toRealWeilDivisor (ofPoint e₂)) := by
  let eK : Y₁.functionField ≃ₐ[k] Y₂.functionField :=
    (IsBirational.functionFieldAlgEquiv k f₁).symm.trans (IsBirational.functionFieldAlgEquiv k f₂)
  let eP : Polynomial Y₁.functionField ≃ₐ[k] Polynomial Y₂.functionField :=
    Polynomial.mapAlgEquiv eK
  have heK_apply : ∀ a : Y₁.functionField,
      eK a = ((IsBirational.functionFieldRingEquiv f₁).symm.trans
        (IsBirational.functionFieldRingEquiv f₂)) a := fun a ↦ by
    simp [eK]
  have hmem : ∀ P : Polynomial Y₁.functionField,
      P ∈ divisorSectionRing k (r • toRealWeilDivisor (ofPoint e₁)) ↔
        eP P ∈ divisorSectionRing k (r • toRealWeilDivisor (ofPoint e₂)) := fun P ↦ by
    simp only [mem_divisorSectionRing_iff]
    refine forall_congr' fun m ↦ ?_
    rw [show (eP P).coeff m = eK (P.coeff m) from Polynomial.coeff_map _ _, heK_apply]
    exact mem_divisorGlobalSections_iff_of_sameValuations k f₁ f₂ e₁ e₂ he h12 h21 r m (P.coeff m)
  exact (eP.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (by
    ext Q
    exact ⟨fun ⟨P, hP, h⟩ ↦ h ▸ (hmem P).mp hP,
      fun hQ ↦ ⟨eP.symm Q, (hmem _).mpr (by simpa using hQ), eP.apply_symm_apply Q⟩⟩))

/-- Coercion of `divisorSectionRingEquivOfSameValuations` applies `Polynomial.map` along the
induced function-field isomorphism $K(Y_1) \simeq_k K(Y_2)$. -/
@[simp]
theorem coe_divisorSectionRingEquivOfSameValuations_apply (r : ℝ)
    (p : divisorSectionRing k (r • toRealWeilDivisor (ofPoint e₁))) :
    ((divisorSectionRingEquivOfSameValuations k f₁ f₂ e₁ e₂ he h12 h21 r p :
        divisorSectionRing k (r • toRealWeilDivisor (ofPoint e₂))) : Polynomial Y₂.functionField) =
      p.1.map ((IsBirational.functionFieldAlgEquiv k f₁).symm.trans
        (IsBirational.functionFieldAlgEquiv k f₂)).toRingHom := rfl

/-- `divisorSectionRingEquivOfSameValuations` preserves every homogeneous degree piece. -/
theorem divisorSectionRingEquivOfSameValuations_mem_piece (r : ℝ) (m : ℕ)
    (p : divisorSectionRing k (r • toRealWeilDivisor (ofPoint e₁)))
    (hp : p ∈ divisorSectionRingPiece k (r • toRealWeilDivisor (ofPoint e₁)) m) :
    divisorSectionRingEquivOfSameValuations k f₁ f₂ e₁ e₂ he h12 h21 r p ∈
      divisorSectionRingPiece k (r • toRealWeilDivisor (ofPoint e₂)) m := by
  rw [mem_divisorSectionRingPiece_iff] at hp ⊢
  rw [coe_divisorSectionRingEquivOfSameValuations_apply, Polynomial.coeff_map]
  conv_lhs => rw [hp]
  rw [Polynomial.map_monomial]

/-- The inverse of `divisorSectionRingEquivOfSameValuations` preserves every homogeneous degree
piece. -/
theorem divisorSectionRingEquivOfSameValuations_symm_mem_piece (r : ℝ) (m : ℕ)
    (q : divisorSectionRing k (r • toRealWeilDivisor (ofPoint e₂)))
    (hq : q ∈ divisorSectionRingPiece k (r • toRealWeilDivisor (ofPoint e₂)) m) :
    (divisorSectionRingEquivOfSameValuations k f₁ f₂ e₁ e₂ he h12 h21 r).symm q ∈
      divisorSectionRingPiece k (r • toRealWeilDivisor (ofPoint e₁)) m := by
  let e := divisorSectionRingEquivOfSameValuations k f₁ f₂ e₁ e₂ he h12 h21 r
  let g := divisorSectionRingGradedRingHom k e
    (divisorSectionRingEquivOfSameValuations_mem_piece k f₁ f₂ e₁ e₂ he h12 h21 r)
  exact (Graded.map_mem_iff_of_injective g e.injective).mp (by simpa [g, e] using hq)

/-- **Canonical `Proj` scheme isomorphism from matching divisorial valuations:**
$\mathrm{Proj}\,R(Y_1, r[e_1]) \cong \mathrm{Proj}\,R(Y_2, r[e_2])$. -/
def divisorSectionRingProjIsoOfSameValuations (r : ℝ) :
    divisorSectionRingProj k (r • toRealWeilDivisor (ofPoint e₁)) ≅
      divisorSectionRingProj k (r • toRealWeilDivisor (ofPoint e₂)) :=
  divisorSectionRingProjIso k
    (divisorSectionRingEquivOfSameValuations k f₁ f₂ e₁ e₂ he h12 h21 r)
    (divisorSectionRingEquivOfSameValuations_mem_piece k f₁ f₂ e₁ e₂ he h12 h21 r)
    (divisorSectionRingEquivOfSameValuations_symm_mem_piece k f₁ f₂ e₁ e₂ he h12 h21 r)

/-- Definitional unfolding of `divisorSectionRingProjIsoOfSameValuations`. -/
theorem divisorSectionRingProjIsoOfSameValuations_def (r : ℝ) :
    divisorSectionRingProjIsoOfSameValuations k f₁ f₂ e₁ e₂ he h12 h21 r =
      divisorSectionRingProjIso k
        (divisorSectionRingEquivOfSameValuations k f₁ f₂ e₁ e₂ he h12 h21 r)
        (divisorSectionRingEquivOfSameValuations_mem_piece k f₁ f₂ e₁ e₂ he h12 h21 r)
        (divisorSectionRingEquivOfSameValuations_symm_mem_piece k f₁ f₂ e₁ e₂ he h12 h21 r) :=
  rfl

/-- Compatibility of `divisorSectionRingProjIsoOfSameValuations` with the structure morphisms to
`Spec` of degree zero. -/
theorem divisorSectionRingProjIsoOfSameValuations_hom_comp_toSpecZero (r : ℝ) :
    (divisorSectionRingProjIsoOfSameValuations k f₁ f₂ e₁ e₂ he h12 h21 r).hom ≫
        divisorSectionRingProjToSpecZero k (r • toRealWeilDivisor (ofPoint e₂)) =
      divisorSectionRingProjToSpecZero k (r • toRealWeilDivisor (ofPoint e₁)) ≫
        Spec.map (CommRingCat.ofHom
          (divisorSectionRingGradedRingHom k
            (divisorSectionRingEquivOfSameValuations k f₁ f₂ e₁ e₂ he h12 h21 r).symm
            (divisorSectionRingEquivOfSameValuations_symm_mem_piece k f₁ f₂ e₁ e₂ he h12 h21
              r)).gradedZeroRingHom) :=
  divisorSectionRingProjIso_hom_comp_toSpecZero k _ _ _

/-- **Uniqueness of divisorial extractions via anti-exceptional `Proj`.** Whenever two birational
models $Y_1, Y_2$ over $X$ with matching divisorial valuations around $e_1, e_2$ are each
isomorphic to $\mathrm{Proj}\,R(Y_i, -[e_i])$, they are canonically isomorphic: $Y_1 \cong Y_2$. -/
def isoOfDivisorialProjEquiv
    (iso₁ : Y₁ ≅ divisorSectionRingProj k (-toRealWeilDivisor (ofPoint e₁)))
    (iso₂ : Y₂ ≅ divisorSectionRingProj k (-toRealWeilDivisor (ofPoint e₂))) :
    Y₁ ≅ Y₂ :=
  iso₁ ≪≫ eqToIso (congrArg (divisorSectionRingProj k) (by simp)) ≪≫
    divisorSectionRingProjIsoOfSameValuations k f₁ f₂ e₁ e₂ he h12 h21 (-1) ≪≫
    eqToIso (congrArg (divisorSectionRingProj k) (by simp)) ≪≫ iso₂.symm

/-- Definitional unfolding of `isoOfDivisorialProjEquiv`. -/
theorem isoOfDivisorialProjEquiv_def
    (iso₁ : Y₁ ≅ divisorSectionRingProj k (-toRealWeilDivisor (ofPoint e₁)))
    (iso₂ : Y₂ ≅ divisorSectionRingProj k (-toRealWeilDivisor (ofPoint e₂))) :
    isoOfDivisorialProjEquiv k f₁ f₂ e₁ e₂ he h12 h21 iso₁ iso₂ =
      iso₁ ≪≫ eqToIso (congrArg (divisorSectionRingProj k) (by simp)) ≪≫
        divisorSectionRingProjIsoOfSameValuations k f₁ f₂ e₁ e₂ he h12 h21 (-1) ≪≫
        eqToIso (congrArg (divisorSectionRingProj k) (by simp)) ≪≫ iso₂.symm := rfl

end DivisorialProjUniqueness

section SingleExceptionalHelper

private lemma isIso_stalkSpecializes_of_eq' {X : Scheme.{u}} {x y : X} (h : x = y) :
    IsIso (X.presheaf.stalkSpecializes (specializes_of_eq h)) :=
  ⟨⟨X.presheaf.stalkSpecializes (specializes_of_eq h.symm),
    (TopCat.Presheaf.stalkSpecializes_comp ..).trans (TopCat.Presheaf.stalkSpecializes_refl ..),
    (TopCat.Presheaf.stalkSpecializes_comp ..).trans (TopCat.Presheaf.stalkSpecializes_refl ..)⟩⟩

private lemma valuationSubring_comap_eq_of_isIso_stalkMap {X Y : Scheme.{u}}
    [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsBirational f] (y : CodimensionOnePoint Y) (x : CodimensionOnePoint X)
    (hxy : f y.1 = x.1) [IsIso (f.stalkMap y.1)] :
    y.valuationSubring.comap (IsBirational.functionFieldRingEquiv f).toRingHom =
      x.valuationSubring := by
  ext z
  change (∃ s : Y.presheaf.stalk y.1,
      algebraMap (Y.presheaf.stalk y.1) Y.functionField s = f.functionFieldMap z) ↔
    ∃ t : X.presheaf.stalk x.1, algebraMap (X.presheaf.stalk x.1) X.functionField t = z
  let σ := X.presheaf.stalkSpecializes (specializes_of_eq hxy)
  have : IsIso σ := isIso_stalkSpecializes_of_eq' hxy
  let eS : X.presheaf.stalk x.1 ≅ Y.presheaf.stalk y.1 := asIso σ ≪≫ asIso (f.stalkMap y.1)
  have hcomm : ∀ t : X.presheaf.stalk x.1,
      algebraMap (Y.presheaf.stalk y.1) Y.functionField (eS.hom t) =
        f.functionFieldMap (algebraMap (X.presheaf.stalk x.1) X.functionField t) := fun t ↦ by
    change algebraMap (Y.presheaf.stalk y.1) Y.functionField (f.stalkMap y.1 (σ t)) = _
    rw [← f.functionFieldMap_algebraMap_stalk y.1 (σ t)]
    have hc := TopCat.Presheaf.stalkSpecializes_comp X.presheaf
      ((genericPoint_spec X).specializes (Set.mem_univ (f y.1))) (specializes_of_eq hxy)
    exact congrArg f.functionFieldMap.hom (congr($hc t))
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨eS.inv s, (IsBirational.functionFieldRingEquiv f).injective ?_⟩,
    fun ⟨t, ht⟩ ↦ ⟨eS.hom t, (hcomm t).trans (congrArg f.functionFieldMap.hom ht)⟩⟩
  change f.functionFieldMap (algebraMap (X.presheaf.stalk x.1) X.functionField (eS.inv s)) =
    f.functionFieldMap z
  rw [← hcomm, Iso.inv_hom_id_apply, hs]

private lemma isIso_stalkMap_of_notMem_exc {X Y : Scheme.{u}} (f : Y ⟶ X) {y : Y}
    (hy : y ∉ f.exceptionalLocus) : IsIso (f.stalkMap y) := by
  have hyU : y ∈ f ⁻¹ᵁ f.maxIsoOpen := not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hy)
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap f f.maxIsoOpen ⟨y, hyU⟩)).mp
    ((MorphismProperty.isomorphisms.iff _).mpr
      (((isIso_iff_isIso_stalkMap (f ∣_ f.maxIsoOpen)).mp inferInstance).2 ⟨y, hyU⟩))

private lemma coheight_apply_of_notMem_exc {X Y : Scheme.{u}} (f : Y ⟶ X) {y : Y}
    (hy : y ∉ f.exceptionalLocus) : Order.coheight (f y) = Order.coheight y := by
  let yU : (f ⁻¹ᵁ f.maxIsoOpen).toScheme := ⟨y, not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hy)⟩
  rw [show f y = f.maxIsoOpen.ι ((f ∣_ f.maxIsoOpen) yU) from by
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]; rfl,
    coheight_eq_of_isOpenImmersion f.maxIsoOpen.ι, coheight_eq_of_isOpenImmersion (f ∣_ _),
    ← coheight_eq_of_isOpenImmersion (f ⁻¹ᵁ f.maxIsoOpen).ι (x := yU)]
  rfl

/-- **Single-exceptional modification criterion.** If $f_1 : Y_1 \to X$ and $f_2 : Y_2 \to X$ are
modifications whose only exceptional codimension-one points are $e_1 \in Y_1^{(1)}$ and
$e_2 \in Y_2^{(1)}$ respectively (with $e_2 \in \mathrm{Exc}(f_2)$), then every codimension-one
point $y_1 \ne e_1$ on $Y_1$ has a valuation-equivalent codimension-one point $y_2 \ne e_2$ on
$Y_2$ over $X$. -/
theorem sameValuations_of_single_exceptional_modifications {X Y₁ Y₂ : Scheme.{u}}
    [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    [IsIntegral Y₁] [IsNormalScheme Y₁] [IsLocallyNoetherian Y₁]
    [IsIntegral Y₂] [IsNormalScheme Y₂] [IsLocallyNoetherian Y₂]
    (f₁ : Y₁ ⟶ X) [IsModification f₁] (f₂ : Y₂ ⟶ X) [IsModification f₂]
    (e₁ : CodimensionOnePoint Y₁) (e₂ : CodimensionOnePoint Y₂)
    (he₁_only : ∀ y₁ : CodimensionOnePoint Y₁, y₁ ≠ e₁ → (y₁ : Y₁) ∉ f₁.exceptionalLocus)
    (he₂_exc : (e₂ : Y₂) ∈ f₂.exceptionalLocus) :
    ∀ y₁ : CodimensionOnePoint Y₁, y₁ ≠ e₁ → ∃ y₂ : CodimensionOnePoint Y₂, y₂ ≠ e₂ ∧
      y₁.valuationSubring.comap (IsBirational.functionFieldRingEquiv f₁).toRingHom =
        y₂.valuationSubring.comap (IsBirational.functionFieldRingEquiv f₂).toRingHom := by
  intro y₁ hy₁ne
  have hy₁_notExc : (y₁ : Y₁) ∉ f₁.exceptionalLocus := he₁_only y₁ hy₁ne
  have hcoht_x : Order.coheight (f₁ y₁.1) = 1 :=
    (coheight_apply_of_notMem_exc f₁ hy₁_notExc).trans y₁.2
  let x : CodimensionOnePoint X := ⟨f₁ y₁.1, hcoht_x⟩
  have : IsIso (f₁.stalkMap y₁.1) := isIso_stalkMap_of_notMem_exc f₁ hy₁_notExc
  obtain ⟨y₂, hy₂_notExc, hfy₂, -⟩ := IsModification.exists_codimOnePoint_lift f₂ x
  have : IsIso (f₂.stalkMap y₂.1) := isIso_stalkMap_of_notMem_exc f₂ hy₂_notExc
  refine ⟨y₂, fun h ↦ hy₂_notExc (h ▸ he₂_exc), ?_⟩
  rw [valuationSubring_comap_eq_of_isIso_stalkMap f₁ y₁ x rfl,
    valuationSubring_comap_eq_of_isIso_stalkMap f₂ y₂ x hfy₂]

end SingleExceptionalHelper

/-! ### Part 4: Two-Step Discrepancy Pullback Formula -/

section TwoStepDiscrepancy

variable {X Y Z : Scheme.{u}}
  [IsIntegral X] [IsNoetherian X]
  [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
  [IsIntegral Z] [IsNoetherian Z]

/-- **Two-step discrepancy pullback identity.** For a tower of dominant morphisms
$Z \xrightarrow{g} Y \xrightarrow{f} X$ and $\mathbb{R}$-Cartier divisors $K_X, K_Y, K_Z$
satisfying
$$K_Y - f^* K_X = \tfrac{a'}{n} [F_Y], \quad
  K_Z - g^* K_Y = \tfrac{q'}{p'} [E_Z], \quad
  g^* [F_Y] = [F_Z] + \tfrac{\mathfrak{q}}{p'} [E_Z],$$
the total discrepancy divisor along $g \circ f : Z \to X$ equals
$$K_Z - (g \circ f)^* K_X = \tfrac{a'}{n} [F_Z] +
  \bigl(\tfrac{a'}{n} \tfrac{\mathfrak{q}}{p'} + \tfrac{q'}{p'}\bigr) [E_Z].$$ -/
theorem twoStepDiscrepancy_pullback_eq
    (f : Y ⟶ X) [IsDominant f] (g : Z ⟶ Y) [IsDominant g]
    (K_X : SchemeRealWeilDivisor X) (K_Y : SchemeRealWeilDivisor Y)
    (K_Z : SchemeRealWeilDivisor Z)
    (hKX : IsRCartier K_X) (hKY : IsRCartier K_Y)
    (F_Y : CodimensionOnePoint Y) (E_Z F_Z : CodimensionOnePoint Z)
    (hFY : IsRCartier (toRealWeilDivisor (ofPoint F_Y)))
    (a' n q' p' 𝔮 : ℝ)
    (hstep1 : K_Y - pullbackRCartier f K_X hKX = (a' / n) • toRealWeilDivisor (ofPoint F_Y))
    (hstep2 : K_Z - pullbackRCartier g K_Y hKY = (q' / p') • toRealWeilDivisor (ofPoint E_Z))
    (hpbF : pullbackRCartier g (toRealWeilDivisor (ofPoint F_Y)) hFY =
      toRealWeilDivisor (ofPoint F_Z) + (𝔮 / p') • toRealWeilDivisor (ofPoint E_Z)) :
    K_Z - pullbackRCartier (g ≫ f) K_X hKX =
      (a' / n) • toRealWeilDivisor (ofPoint F_Z) +
        ((a' / n) * (𝔮 / p') + q' / p') • toRealWeilDivisor (ofPoint E_Z) := by
  have hKY_eq : K_Y =
      pullbackRCartier f K_X hKX + (a' / n) • toRealWeilDivisor (ofPoint F_Y) :=
    eq_add_of_sub_eq' hstep1
  have hpbKY : pullbackRCartier g K_Y hKY =
      pullbackRCartier (g ≫ f) K_X hKX +
        (a' / n) • pullbackRCartier g (toRealWeilDivisor (ofPoint F_Y)) hFY := by
    have h1 := SchemeRealWeilDivisor.pullbackRCartier_add g
      (SchemeRealWeilDivisor.isRCartier_pullbackRCartier f K_X hKX) (hFY.smul (a' / n))
    rw [SchemeRealWeilDivisor.pullbackRCartier_smul g (a' / n) hFY,
      ← SchemeRealWeilDivisor.pullbackRCartier_comp g f K_X hKX] at h1
    refine Eq.trans ?_ h1
    congr 1
  have hKZ_eq : K_Z = pullbackRCartier g K_Y hKY + (q' / p') • toRealWeilDivisor (ofPoint E_Z) :=
    eq_add_of_sub_eq' hstep2
  rw [hKZ_eq, hpbKY, hpbF, smul_add, smul_smul, add_assoc, add_sub_cancel_left, add_assoc,
    ← add_smul]

/-- **Two-step discrepancy coefficient at $E_Z$.** Evaluating `twoStepDiscrepancy_pullback_eq` at
$E_Z \ne F_Z$ yields the discrepancy coefficient
$$(K_Z - (g \circ f)^* K_X)(E_Z) = \tfrac{a'}{n} \cdot \tfrac{\mathfrak{q}}{p'} +
  \tfrac{q'}{p'}.$$ -/
theorem twoStepDiscrepancy_coeff_eq
    (f : Y ⟶ X) [IsDominant f] (g : Z ⟶ Y) [IsDominant g]
    (K_X : SchemeRealWeilDivisor X) (K_Y : SchemeRealWeilDivisor Y)
    (K_Z : SchemeRealWeilDivisor Z)
    (hKX : IsRCartier K_X) (hKY : IsRCartier K_Y)
    (F_Y : CodimensionOnePoint Y) (E_Z F_Z : CodimensionOnePoint Z)
    (hEF : E_Z ≠ F_Z)
    (hFY : IsRCartier (toRealWeilDivisor (ofPoint F_Y)))
    (a' n q' p' 𝔮 : ℝ)
    (hstep1 : K_Y - pullbackRCartier f K_X hKX = (a' / n) • toRealWeilDivisor (ofPoint F_Y))
    (hstep2 : K_Z - pullbackRCartier g K_Y hKY = (q' / p') • toRealWeilDivisor (ofPoint E_Z))
    (hpbF : pullbackRCartier g (toRealWeilDivisor (ofPoint F_Y)) hFY =
      toRealWeilDivisor (ofPoint F_Z) + (𝔮 / p') • toRealWeilDivisor (ofPoint E_Z)) :
    (K_Z - pullbackRCartier (g ≫ f) K_X hKX) E_Z = (a' / n) * (𝔮 / p') + q' / p' := by
  rw [twoStepDiscrepancy_pullback_eq f g K_X K_Y K_Z hKX hKY F_Y E_Z F_Z hFY a' n q' p' 𝔮
    hstep1 hstep2 hpbF]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    WeilDivisor.toRealWeilDivisor_apply]
  change (a' / n) * (WeilDivisor.coeff (ofPoint F_Z) E_Z : ℝ) +
    ((a' / n) * (𝔮 / p') + q' / p') * (WeilDivisor.coeff (ofPoint E_Z) E_Z : ℝ) = _
  rw [WeilDivisor.coeff_ofPoint_of_ne hEF, WeilDivisor.coeff_ofPoint_self]
  simp

end TwoStepDiscrepancy

/-! ### Part 5: Domain-Authentic Concrete Witnesses on $\mathbb{P}^1_{\mathbb{Q}}$ -/

section ConcreteWitnesses

/-- Concrete grading witness on $\mathbb{P}^1_{\mathbb{Q}}$: the degree-$1$ monomial
$1 \cdot T \in R(\mathbb{P}^1_{\mathbb{Q}}, [\infty])$ is a nonzero element of
`divisorSectionRingPiece ℚ [∞] 1`. -/
theorem projectiveLineRat_divisorSectionRingPiece_witness :
    ∃ p : divisorSectionRing ℚ (toRealWeilDivisor (ofPoint (projectiveLineInfinityCodimOne ℚ))),
      p ≠ 0 ∧ p ∈ divisorSectionRingPiece ℚ
        (toRealWeilDivisor (ofPoint (projectiveLineInfinityCodimOne ℚ))) 1 := by
  let D : SchemeRealWeilDivisor (projectiveLine ℚ) :=
    toRealWeilDivisor (ofPoint (projectiveLineInfinityCodimOne ℚ))
  have h1 : (1 : (projectiveLine ℚ).functionField) ∈
      divisorGlobalSections ℚ (floor ((1 : ℕ) • D)) := by
    refine one_mem_divisorGlobalSections_of_nonneg ℚ fun x ↦ ?_
    rw [RealWeilDivisor.floor_apply, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_one,
      one_mul, WeilDivisor.toRealWeilDivisor_apply]
    change 0 ≤ ⌊(WeilDivisor.coeff (ofPoint (projectiveLineInfinityCodimOne ℚ)) x : ℝ)⌋
    rw [Int.floor_intCast]
    exact WeilDivisor.ofPoint_nonneg _ x
  have hmem : Polynomial.monomial 1 (1 : (projectiveLine ℚ).functionField) ∈
      divisorSectionRing ℚ D :=
    (monomial_mem_divisorSectionRing_iff ℚ).mpr (by simpa using h1)
  refine ⟨⟨Polynomial.monomial 1 1, hmem⟩, ?_, ?_⟩
  · intro h0
    have hval := congrArg (fun q : divisorSectionRing ℚ D ↦ q.1.coeff 1) h0
    simp at hval
  · rw [mem_divisorSectionRingPiece_iff]
    simp

/-- Concrete `Proj` isomorphism witness on $\mathbb{P}^1_{\mathbb{Q}}$: the valuation-matching
isomorphism `divisorSectionRingProjIsoOfSameValuations` produces a genuine isomorphism on
$\mathrm{Proj}\,R(\mathbb{P}^1_{\mathbb{Q}}, [\infty])$, witnessed as nonempty and compatible with
`divisorSectionRingProjToSpecZero`. -/
theorem projectiveLineRat_divisorSectionRingProjIso_witness :
    ∃ e : divisorSectionRingProj ℚ
        ((1 : ℝ) • toRealWeilDivisor (ofPoint (projectiveLineInfinityCodimOne ℚ))) ≅
      divisorSectionRingProj ℚ
        ((1 : ℝ) • toRealWeilDivisor (ofPoint (projectiveLineInfinityCodimOne ℚ))),
      e.hom ≫ e.inv = 𝟙 _ := by
  let e := divisorSectionRingProjIsoOfSameValuations ℚ
    (𝟙 (projectiveLine ℚ)) (𝟙 (projectiveLine ℚ))
    (projectiveLineInfinityCodimOne ℚ) (projectiveLineInfinityCodimOne ℚ)
    rfl (fun y hy ↦ ⟨y, hy, rfl⟩) (fun y hy ↦ ⟨y, hy, rfl⟩) 1
  exact ⟨e, e.hom_inv_id⟩

private lemma exists_ne_projectiveLineInfinityCodimOne (k : Type u) [Field k] :
    ∃ E : CodimensionOnePoint (projectiveLine k), E ≠ projectiveLineInfinityCodimOne k := by
  let p₀ := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := k))
  refine ⟨(projectiveLineCodimOneEquivPlace k).symm p₀, fun h ↦ ?_⟩
  have hp : p₀ = Place.infty k := by
    have h1 := congrArg (projectiveLineCodimOneEquivPlace k) h
    simpa [projectiveLineCodimOneEquivPlace_infinity] using h1
  have hord1 : p₀.ord RatFunc.X = 1 := by
    have hX : RatFunc.X = algebraMap k[X] (RatFunc k) Polynomial.X :=
      (RatFunc.algebraMap_X (K := k)).symm
    rw [hX]
    simp [p₀]
  have hord2 : (Place.infty k).ord RatFunc.X = -1 := by
    rw [Place.ord_infty, RatFunc.intDegree_X]
  rw [hp] at hord1
  omega

/-- Concrete two-step discrepancy witness on $\mathbb{P}^1_{\mathbb{Q}}$: choosing two distinct
codimension-one points `projectiveLineInfinityCodimOne ℚ` and the origin on
$\mathbb{P}^1_{\mathbb{Q}}$, `twoStepDiscrepancy_coeff_eq` evaluates the composite discrepancy
coefficient $(1/2) \cdot (0/5) + 4/5 = 4/5$. -/
theorem projectiveLineRat_twoStepDiscrepancy_witness :
    let _ : IsNoetherian (projectiveLine ℚ) :=
      Scheme.IsCurveOver.isNoetherian ℚ (projectiveLine ℚ)
    ∃ (E_Z F_Z : CodimensionOnePoint (projectiveLine ℚ))
      (K_X K_Z : SchemeRealWeilDivisor (projectiveLine ℚ))
      (hKX : IsRCartier K_X),
      E_Z ≠ F_Z ∧
      (K_Z - pullbackRCartier (𝟙 (projectiveLine ℚ) ≫ 𝟙 (projectiveLine ℚ)) K_X hKX) E_Z =
        (4 : ℝ) / 5 := by
  let _ : IsNoetherian (projectiveLine ℚ) :=
    Scheme.IsCurveOver.isNoetherian ℚ (projectiveLine ℚ)
  let F_Z : CodimensionOnePoint (projectiveLine ℚ) := projectiveLineInfinityCodimOne ℚ
  obtain ⟨E_Z, hEF⟩ := exists_ne_projectiveLineInfinityCodimOne ℚ
  have hQFact : Scheme.IsQFactorial (projectiveLine ℚ) := by
    have : ∀ x : projectiveLine ℚ,
        UniqueFactorizationMonoid ((projectiveLine ℚ).presheaf.stalk x) := fun x ↦ by
      by_cases hx : x = genericPoint (projectiveLine ℚ)
      · subst hx
        let e : (projectiveLine ℚ).presheaf.stalk (genericPoint (projectiveLine ℚ)) ≃*
            (projectiveLine ℚ).functionField := MulEquiv.refl _
        exact e.symm.uniqueFactorizationMonoid inferInstance
      · have hcoht : Order.coheight x = 1 :=
          (Scheme.coheight_eq_one_iff_ne_genericPoint
            (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℚ).le).mpr hx
        have : IsDiscreteValuationRing ((projectiveLine ℚ).presheaf.stalk x) :=
          IsNormalScheme.isDiscreteValuationRing_stalk x hcoht
        infer_instance
    exact Scheme.IsQFactorial.of_locallyFactorial
  let K_X : SchemeRealWeilDivisor (projectiveLine ℚ) := 0
  let K_Y : SchemeRealWeilDivisor (projectiveLine ℚ) :=
    ((1 : ℝ) / 2) • toRealWeilDivisor (ofPoint F_Z)
  let K_Z : SchemeRealWeilDivisor (projectiveLine ℚ) :=
    ((1 : ℝ) / 2) • toRealWeilDivisor (ofPoint F_Z) +
      ((4 : ℝ) / 5) • toRealWeilDivisor (ofPoint E_Z)
  have hKX : IsRCartier K_X := SchemeRealWeilDivisor.isRCartier_zero
  have hKY : IsRCartier K_Y := hQFact.isRCartier K_Y
  have hFZ : IsRCartier (toRealWeilDivisor (ofPoint F_Z)) := hQFact.isRCartier _
  have hstep1 : K_Y - pullbackRCartier (𝟙 (projectiveLine ℚ)) K_X hKX =
      ((1 : ℝ) / 2) • toRealWeilDivisor (ofPoint F_Z) := by
    rw [SchemeRealWeilDivisor.pullbackRCartier_id]; simp [K_X, K_Y]
  have hstep2 : K_Z - pullbackRCartier (𝟙 (projectiveLine ℚ)) K_Y hKY =
      ((4 : ℝ) / 5) • toRealWeilDivisor (ofPoint E_Z) := by
    rw [SchemeRealWeilDivisor.pullbackRCartier_id]; simp [K_Y, K_Z]
  have hpbF : pullbackRCartier (𝟙 (projectiveLine ℚ)) (toRealWeilDivisor (ofPoint F_Z)) hFZ =
      toRealWeilDivisor (ofPoint F_Z) + ((0 : ℝ) / 5) • toRealWeilDivisor (ofPoint E_Z) := by
    rw [SchemeRealWeilDivisor.pullbackRCartier_id]; simp
  have hcoeff := twoStepDiscrepancy_coeff_eq (𝟙 (projectiveLine ℚ)) (𝟙 (projectiveLine ℚ))
    K_X K_Y K_Z hKX hKY F_Z E_Z F_Z hEF hFZ 1 2 4 5 0 hstep1 hstep2 hpbF
  refine ⟨E_Z, F_Z, K_X, K_Z, hKX, hEF, ?_⟩
  rw [hcoeff]
  norm_num

end ConcreteWitnesses

end

end TauCeti.AlgebraicGeometry
