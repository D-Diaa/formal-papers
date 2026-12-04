module

public import PaperLib.RepresentationTheory.AlgebraicGroup.Similitude
public import PaperLib.Analysis.TotalPositivity.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Geck.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Subgroup
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.SimplyConnected
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
public import TauCeti.LinearAlgebra.RootSystem.Duality
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.GeckLattice.GraphAutomorphism

import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.Flat.TensorProduct

/-!
# Projective Similitude Coinvariants, Langlands Dual Groups, and Lusztig Total Positivity

Formalizes projective similitude coordinate coinvariant sub-Hopf algebras, pinned Langlands dual
Chevalley group schemes and algebraic $L$-groups, and Lusztig nonnegative submonoids with the
Whitney–Loewner–Cauchy–Binet total positivity bridge under
standard Lean axioms:

1. **Projective similitude coordinate coinvariants (`PGSim_n(C)`, `PGO_n`, `PGSp_{2m}`)**:
   Central scalar cocharacter `HopfAlgebra.projSimilitudeScalarHom` representing
   $(g, \mu) \mapsto (\lambda g, \lambda^2 \mu)$, right $\mathbb{G}_{m,R}$-coaction
   `HopfAlgebra.projSimilitudeScalarCoaction`, projective similitude coinvariant subalgebra
   `HopfAlgebra.projSimilitudeCoinvariants` (with Hopf subalgebra theorem
   `HopfAlgebra.isHopfSubalgebra_projSimilitudeCoinvariants`, bundled commutative Hopf algebra
   `HopfAlgebra.projSimilitudeCoordHopfAlgebra`, degree-zero rational coordinate invariants
   `HopfAlgebra.mul_mul_inv_multiplier_mem_projSimilitudeCoinvariants`, and specializations
   `HopfAlgebra.projOrthogonalCoinvariants` and `HopfAlgebra.projSymplecticCoinvariants`).
2. **Pinned Langlands dual Chevalley datum, group scheme, and semidirect $L$-group**:
   Adjoint Geck–Chevalley datum `TauCeti.DynkinType.langlandsDualDatum` of the dual Dynkin type
   $t^\vee$, affine group scheme `TauCeti.DynkinType.langlandsDualGroupScheme` over $\mathbb{Z}$
   paired with `t.scChevalleyDatum`, diagram-automorphism action on dual $A$-points, and algebraic
   Langlands $L$-group `TauCeti.DynkinType.langlandsLGroup` ($G^\vee(A) \rtimes \Gamma$).
3. **Lusztig nonnegative submonoids and total positivity**:
   `TauCeti.DynkinType.ChevalleyDatum.lusztigNonnegSubmonoid` in $D(R)$ over strictly linearly
   ordered commutative rings $R$ (closed under $1$, $*$, and positive split-torus conjugation) and
   `Matrix.GeneralLinearGroup.lusztigNonnegSubmonoid` in $\mathrm{GL}_n(R)$ (closed under $1$, $*$,
   positive diagonal conjugation, and matrix transpose), the Cauchy–Binet total nonnegativity bridge
   `Matrix.GeneralLinearGroup.isTotallyNonneg_of_mem_lusztigNonnegSubmonoid`, strict total
   positivity of the rank-$2$ Lusztig positive cell (`Matrix.isTotallyPositive_lusztigCellFinTwo`),
   and sharpness witness `Matrix.not_isTotallyNonneg_one_sub_single_finTwo`.

## Main declarations

* `HopfAlgebra.projSimilitudeScalarHom`, `HopfAlgebra.projSimilitudeScalarCoaction`,
  `HopfAlgebra.projSimilitudeCoinvariants`,
  `HopfAlgebra.isHopfSubalgebra_projSimilitudeCoinvariants`,
  `HopfAlgebra.projSimilitudeCoordHopfAlgebra`,
  `HopfAlgebra.mul_mul_inv_multiplier_mem_projSimilitudeCoinvariants`,
  `HopfAlgebra.projOrthogonalCoinvariants`, `HopfAlgebra.projSymplecticCoinvariants`.
* `TauCeti.DynkinType.langlandsDualDatum`, `TauCeti.DynkinType.langlandsDualGroupScheme`,
  `TauCeti.DynkinType.langlandsDualGraphAut`, `TauCeti.DynkinType.langlandsLGroup`.
* `TauCeti.DynkinType.ChevalleyDatum.lusztigNonnegSubmonoid`,
  `TauCeti.DynkinType.ChevalleyDatum.torusPoints_conj_mem_lusztigNonnegSubmonoid`,
  `Matrix.GeneralLinearGroup.lusztigNonnegSubmonoid`,
  `Matrix.GeneralLinearGroup.transpose_mem_lusztigNonnegSubmonoid`,
  `Matrix.GeneralLinearGroup.isTotallyNonneg_of_mem_lusztigNonnegSubmonoid`,
  `Matrix.isTotallyPositive_lusztigCellFinTwo`,
  `Matrix.not_isTotallyNonneg_one_sub_single_finTwo`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Matrix WithConv
open scoped BigOperators LaurentPolynomial Matrix TensorProduct

universe u v w

/-! ### 1. Projective Similitude Coordinate Coinvariant Sub-Hopf Algebras -/

namespace HopfAlgebra

open TauCeti PaperLib.ConstantForm

section ProjectiveSimilitudes

variable (R : Type u) [CommRing R] (n : ℕ) (C : Matrix (Fin n) (Fin n) R)

/-- Squaring bialgebra endomorphism $T^k \mapsto T^{2k}$ on $R[T, T^{-1}]$, representing
$\lambda \mapsto \lambda^2$ on $\mathbb{G}_{m,R}$. -/
noncomputable def laurentSquareBialgHom : R[T;T⁻¹] →ₐc[R] R[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.mulRight (2 : ℤ))

@[simp]
theorem laurentSquareBialgHom_T (k : ℤ) :
    laurentSquareBialgHom R (LaurentPolynomial.T k) = LaurentPolynomial.T (k * 2) := by
  simp [laurentSquareBialgHom, LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T]

/-- Ambient scalar cocharacter $\mathcal{H}_{n,R} \to R[T, T^{-1}]$ representing
$\lambda \mapsto (\lambda I_n, \lambda^2)$ in $\mathrm{GL}_{n,R} \times \mathbb{G}_{m,R}$. -/
noncomputable def ambientScalarSimilitudeBialgHom :
    ambientCoordHopfAlgebra R n →ₐc[R] R[T;T⁻¹] :=
  (Bialgebra.mulBialgHom R R[T;T⁻¹]).comp
    (Bialgebra.TensorProduct.map
      (GeneralLinear.weightCocharacter (R := R) (fun _ : Fin n ↦ (1 : ℤ)))
      (laurentSquareBialgHom R))

/-- Action of `ambientScalarSimilitudeBialgHom` on $A$-points sends $\lambda \in A^\times$ to
$(\mathrm{diag}(\lambda, \dots, \lambda), \lambda^2)$. -/
theorem ambientPointsMulEquiv_mapDomain_ambientScalarSimilitudeBialgHom
    {A : Type v} [CommRing A] [Algebra R A] (f : WithConv (R[T;T⁻¹] →ₐ[R] A)) :
    ambientPointsMulEquiv R n (BialgHom.mapDomain (ambientScalarSimilitudeBialgHom R n) f) =
      (TauCeti.diagGL (fun _ : Fin n ↦ MultiplicativeGroup.pointsMulEquiv f),
        MultiplicativeGroup.pointsMulEquiv f ^ 2) := by
  let eProd := AffineGroup.Product.pointsMulEquiv (R := R)
    (H₁ := GeneralLinear.coordinateHopfAlgebra R n) (H₂ := R[T;T⁻¹]) (A := A)
  have hcomp : BialgHom.mapDomain (ambientScalarSimilitudeBialgHom R n) f =
      eProd.symm
        (BialgHom.mapDomain (GeneralLinear.weightCocharacter (R := R) (fun _ ↦ (1 : ℤ))) f,
          BialgHom.mapDomain (laurentSquareBialgHom R) f) := by
    apply WithConv.ofConv_injective
    apply Algebra.TensorProduct.ext'
    intro x y
    simp [eProd, ambientScalarSimilitudeBialgHom, BialgHom.mapDomain_apply,
      Algebra.TensorProduct.productMap_apply_tmul]
  rw [hcomp]
  apply Prod.ext
  · change GeneralLinear.pointsMulEquiv n ((eProd (eProd.symm _)).1) = _
    rw [MulEquiv.apply_symm_apply, GeneralLinear.mapDomain_weightCocharacter,
      GeneralLinear.pointsMulEquiv_weightCocharacterPoints]
    congr 1; ext i; simp
  · change MultiplicativeGroup.pointsMulEquiv ((eProd (eProd.symm _)).2) = _
    rw [MulEquiv.apply_symm_apply]
    apply Units.ext
    simp only [MultiplicativeGroup.pointsMulEquiv_apply, laurentEvalEquiv_symm_apply,
      BialgHom.mapDomain_apply, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
      laurentSquareBialgHom_T, Units.val_pow_eq_pow_val]
    rw [show (1 * 2 : ℤ) = 1 + 1 by rfl, LaurentPolynomial.T_add, map_mul, sq]

private lemma coe_diagGL_const {A : Type v} [CommRing A] (u : Aˣ) :
    (TauCeti.diagGL (fun _ : Fin n ↦ u) : Matrix (Fin n) (Fin n) A) = (u : A) • 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- `ambientScalarSimilitudeBialgHom` annihilates `similitudeHopfIdeal R n C`. -/
theorem similitudeHopfIdeal_le_ker_ambientScalarSimilitudeBialgHom :
    (similitudeHopfIdeal R n C).toIdeal ≤
      RingHom.ker (ambientScalarSimilitudeBialgHom R n).toAlgHom.toRingHom := by
  let ψ : WithConv (ambientCoordHopfAlgebra R n →ₐ[R] R[T;T⁻¹]) :=
    BialgHom.mapDomain (ambientScalarSimilitudeBialgHom R n) (toConv (AlgHom.id R R[T;T⁻¹]))
  have hmem : ambientPointsMulEquiv R n ψ ∈ similitudeSubgroup R n C R[T;T⁻¹] := by
    rw [ambientPointsMulEquiv_mapDomain_ambientScalarSimilitudeBialgHom, mem_similitudeSubgroup_iff,
      coe_diagGL_const, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, Units.val_pow_eq_pow_val, sq]
  have hq := (mem_similitudeQuotientPointsSubgroup_iff R n C ψ).mpr hmem
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hq
  intro x hx
  have hx0 := hq x (HopfIdeal.mem_toIdeal.mp hx)
  simpa [ψ, BialgHom.mapDomain_apply] using hx0

/-- Central scalar cocharacter morphism $\mathcal{O}(\mathrm{GSim}_n(C)) \to R[T, T^{-1}]$ in
`CommHopfAlgCat R` representing $\lambda \mapsto (\lambda I_n, \lambda^2)$. -/
noncomputable def projSimilitudeScalarHom :
    similitudeCoordHopfAlgebra R n C ⟶ _root_.CommHopfAlgCat.of R R[T;T⁻¹] :=
  TauCeti.CommHopfAlgCat.liftQuotient (similitudeHopfIdeal R n C)
    (_root_.CommHopfAlgCat.ofHom (ambientScalarSimilitudeBialgHom R n))
    (similitudeHopfIdeal_le_ker_ambientScalarSimilitudeBialgHom R n C)

@[simp]
theorem mkQuotient_comp_projSimilitudeScalarHom :
    similitudeCoordMap R n C ≫ projSimilitudeScalarHom R n C =
      _root_.CommHopfAlgCat.ofHom (ambientScalarSimilitudeBialgHom R n) :=
  _root_.CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- Action of `projSimilitudeScalarHom` on $A$-points sends $\lambda \in A^\times$ to the central
homothety $(\lambda I_n, \lambda^2) \in \mathrm{GSim}_n(C)(A)$. -/
theorem similitudePointsMulEquiv_mapDomain_projSimilitudeScalarHom
    {A : Type v} [CommRing A] [Algebra R A] (f : WithConv (R[T;T⁻¹] →ₐ[R] A)) :
    (similitudePointsMulEquiv R n C (BialgHom.mapDomain (projSimilitudeScalarHom R n C).hom f) :
        GL (Fin n) A × Aˣ) =
      (TauCeti.diagGL (fun _ : Fin n ↦ MultiplicativeGroup.pointsMulEquiv f),
        MultiplicativeGroup.pointsMulEquiv f ^ 2) := by
  rw [similitudePointsMulEquiv_apply]
  have hcomp : toConv (((BialgHom.mapDomain (projSimilitudeScalarHom R n C).hom f).ofConv).comp
      (similitudeCoordMap R n C).hom.toAlgHom) =
      BialgHom.mapDomain (ambientScalarSimilitudeBialgHom R n) f := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext; intro x
    have hm := congrArg (fun φ : ambientCoordHopfAlgebra R n ⟶ _ ↦ φ.hom x)
      (mkQuotient_comp_projSimilitudeScalarHom R n C)
    simp only [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom]
    exact congrArg f.ofConv hm
  rw [hcomp, ambientPointsMulEquiv_mapDomain_ambientScalarSimilitudeBialgHom]

private lemma mapDomain_projSimilitudeScalarHom_comm
    {A : Type v} [CommRing A] [Algebra R A]
    (g : WithConv (similitudeCoordHopfAlgebra R n C →ₐ[R] A))
    (f : WithConv (R[T;T⁻¹] →ₐ[R] A)) :
    BialgHom.mapDomain (projSimilitudeScalarHom R n C).hom f * g =
      g * BialgHom.mapDomain (projSimilitudeScalarHom R n C).hom f := by
  apply (similitudePointsMulEquiv R n C (A := A)).injective
  apply Subtype.ext
  rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul,
    similitudePointsMulEquiv_mapDomain_projSimilitudeScalarHom]
  set g0 := (similitudePointsMulEquiv R n C g).1.1
  set m0 := (similitudePointsMulEquiv R n C g).1.2
  set u0 := MultiplicativeGroup.pointsMulEquiv f
  refine Prod.ext (Units.ext ?_) (mul_comm (u0 ^ 2) m0)
  rw [Prod.fst_mul, Prod.fst_mul, Units.val_mul, Units.val_mul, coe_diagGL_const,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

section AbstractCentralCoaction

private lemma abstract_coaction_central {H : _root_.CommHopfAlgCat.{u} R}
    (σ : H ⟶ _root_.CommHopfAlgCat.of R R[T;T⁻¹])
    (hcent : ∀ {A : Type u} [CommRing A] [Algebra R A]
      (g : WithConv (H →ₐ[R] A)) (f : WithConv (R[T;T⁻¹] →ₐ[R] A)),
      BialgHom.mapDomain σ.hom f * g = g * BialgHom.mapDomain σ.hom f) (x : H) :
    (Algebra.TensorProduct.comm R R[T;T⁻¹] H)
        ((Algebra.TensorProduct.map σ.hom.toAlgHom (AlgHom.id R H))
          (Coalgebra.comul (R := R) x)) =
      ((Algebra.TensorProduct.map (AlgHom.id R H) σ.hom.toAlgHom).comp
        (Bialgebra.comulAlgHom R H)) x := by
  let A := ↥H ⊗[R] R[T;T⁻¹]
  let pG : WithConv (H →ₐ[R] A) :=
    toConv (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H) (B := R[T;T⁻¹]))
  let pL : WithConv (R[T;T⁻¹] →ₐ[R] A) :=
    toConv (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := R[T;T⁻¹]))
  let pZ : WithConv (H →ₐ[R] A) := BialgHom.mapDomain σ.hom pL
  have heval := congrArg (fun q : WithConv (H →ₐ[R] A) ↦ q.ofConv x) (hcent pG pL)
  have hrhs : (pG * pZ).ofConv x =
      ((Algebra.TensorProduct.map (AlgHom.id R H) σ.hom.toAlgHom).comp
        (Bialgebra.comulAlgHom R H)) x := by
    rw [AlgHom.convMul_apply]
    have hlift : Algebra.TensorProduct.lift pG.ofConv pZ.ofConv (fun _ _ ↦ .all _ _) =
        Algebra.TensorProduct.map (AlgHom.id R H) σ.hom.toAlgHom := by
      apply Algebra.TensorProduct.ext'; intro a b
      rw [Algebra.TensorProduct.map_tmul]
      simp [A, pG, pZ, pL, BialgHom.mapDomain_apply]
    rw [hlift]; rfl
  have hlhs : (pZ * pG).ofConv x =
      (Algebra.TensorProduct.comm R R[T;T⁻¹] H)
        ((Algebra.TensorProduct.map σ.hom.toAlgHom (AlgHom.id R H))
          (Coalgebra.comul (R := R) x)) := by
    rw [AlgHom.convMul_apply]
    have hlift : Algebra.TensorProduct.lift pZ.ofConv pG.ofConv (fun _ _ ↦ .all _ _) =
        (Algebra.TensorProduct.comm R R[T;T⁻¹] H).toAlgHom.comp
          (Algebra.TensorProduct.map σ.hom.toAlgHom (AlgHom.id R H)) := by
      apply Algebra.TensorProduct.ext'; intro a b
      change pZ.ofConv a * pG.ofConv b =
        (Algebra.TensorProduct.comm R R[T;T⁻¹] H)
          ((Algebra.TensorProduct.map σ.hom.toAlgHom (AlgHom.id R H)) (a ⊗ₜ[R] b))
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.comm_tmul]
      simp [A, pG, pZ, pL, BialgHom.mapDomain_apply, mul_comm]
    rw [hlift]; rfl
  exact hlhs.symm.trans (heval.trans hrhs)

private lemma abstract_ofConv_mul_eq {H : _root_.CommHopfAlgCat.{u} R}
    (σ : H ⟶ _root_.CommHopfAlgCat.of R R[T;T⁻¹])
    {A : Type v} [CommRing A] [Algebra R A]
    (g : WithConv (H →ₐ[R] A)) (f : WithConv (R[T;T⁻¹] →ₐ[R] A)) {x : H}
    (hx : ((Algebra.TensorProduct.map (AlgHom.id R H) σ.hom.toAlgHom).comp
      (Bialgebra.comulAlgHom R H)) x = x ⊗ₜ[R] (1 : R[T;T⁻¹])) :
    (g * BialgHom.mapDomain σ.hom f).ofConv x = g.ofConv x := by
  rw [AlgHom.convMul_apply]
  have hfac : Algebra.TensorProduct.lift g.ofConv
      (BialgHom.mapDomain σ.hom f).ofConv (fun _ _ ↦ .all _ _) =
      (Algebra.TensorProduct.productMap g.ofConv f.ofConv).comp
        (Algebra.TensorProduct.map (AlgHom.id R H) σ.hom.toAlgHom) := by
    apply Algebra.TensorProduct.ext'; intro a b
    simp [BialgHom.mapDomain_apply]
  rw [hfac, AlgHom.comp_apply]
  change Algebra.TensorProduct.productMap g.ofConv f.ofConv
    (((Algebra.TensorProduct.map (AlgHom.id R H) σ.hom.toAlgHom).comp
      (Bialgebra.comulAlgHom R H)) x) = g.ofConv x
  rw [hx]; simp

private lemma conv_inv_mul_comm {H : _root_.CommHopfAlgCat.{u} R}
    {A : Type u} [CommRing A] [Algebra R A]
    (σ : H ⟶ _root_.CommHopfAlgCat.of R R[T;T⁻¹])
    (pG : WithConv (H →ₐ[R] A)) (pL : WithConv (R[T;T⁻¹] →ₐ[R] A))
    (hcomm : BialgHom.mapDomain σ.hom pL⁻¹ * pG⁻¹ = pG⁻¹ * BialgHom.mapDomain σ.hom pL⁻¹) :
    (pG * BialgHom.mapDomain σ.hom pL)⁻¹ = pG⁻¹ * BialgHom.mapDomain σ.hom pL⁻¹ := by
  let φ := BialgHom.mapDomain (A := A) σ.hom
  have hφ : φ pL * φ pL⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact inv_eq_of_mul_eq_one_right <| by
    rw [← hcomm, ← mul_assoc, mul_assoc pG (φ pL), hφ, mul_one, mul_inv_cancel]

private lemma conv_conj_cancel {H : _root_.CommHopfAlgCat.{u} R}
    {A : Type u} [CommRing A] [Algebra R A]
    {a b : WithConv (H →ₐ[R] A)} (hc : a * b = b * a) :
    a * b * a⁻¹ = b := by
  rw [hc, mul_assoc, mul_inv_cancel, mul_one]

private lemma abstract_antipode_coaction {H : _root_.CommHopfAlgCat.{u} R}
    (σ : H ⟶ _root_.CommHopfAlgCat.of R R[T;T⁻¹])
    (hcent : ∀ {A : Type u} [CommRing A] [Algebra R A]
      (g : WithConv (H →ₐ[R] A)) (f : WithConv (R[T;T⁻¹] →ₐ[R] A)),
      BialgHom.mapDomain σ.hom f * g = g * BialgHom.mapDomain σ.hom f) {x : H}
    (hx : ((Algebra.TensorProduct.map (AlgHom.id R H) σ.hom.toAlgHom).comp
      (Bialgebra.comulAlgHom R H)) x = x ⊗ₜ[R] (1 : R[T;T⁻¹])) :
    ((Algebra.TensorProduct.map (AlgHom.id R H) σ.hom.toAlgHom).comp
      (Bialgebra.comulAlgHom R H)) (HopfAlgebra.antipode R x) =
      HopfAlgebra.antipode R x ⊗ₜ[R] (1 : R[T;T⁻¹]) := by
  let pG : WithConv (H →ₐ[R] ↥H ⊗[R] R[T;T⁻¹]) :=
    toConv (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H) (B := R[T;T⁻¹]))
  let pL : WithConv (R[T;T⁻¹] →ₐ[R] ↥H ⊗[R] R[T;T⁻¹]) :=
    toConv (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := R[T;T⁻¹]))
  let φ := BialgHom.mapDomain (A := ↥H ⊗[R] R[T;T⁻¹]) σ.hom
  have hinv_pt : (pG * φ pL).ofConv (HopfAlgebra.antipode R x) =
      pG.ofConv (HopfAlgebra.antipode R x) := by
    have h1 : (pG * φ pL).ofConv (HopfAlgebra.antipode R x) = ((pG * φ pL)⁻¹).ofConv x := by
      rw [WithConv.algHom_inv_apply]
    have h2 : pG.ofConv (HopfAlgebra.antipode R x) = (pG⁻¹).ofConv x := by
      rw [WithConv.algHom_inv_apply]
    have hrev : (pG * φ pL)⁻¹ = pG⁻¹ * φ pL⁻¹ :=
      conv_inv_mul_comm R σ pG pL (hcent pG⁻¹ pL⁻¹)
    rw [h1, h2, hrev]
    exact abstract_ofConv_mul_eq R σ pG⁻¹ pL⁻¹ hx
  have hlhs : (pG * φ pL).ofConv (HopfAlgebra.antipode R x) =
      ((Algebra.TensorProduct.map (AlgHom.id R H) σ.hom.toAlgHom).comp
        (Bialgebra.comulAlgHom R H)) (HopfAlgebra.antipode R x) := by
    rw [AlgHom.convMul_apply]
    have hlift : Algebra.TensorProduct.lift pG.ofConv (φ pL).ofConv (fun _ _ ↦ .all _ _) =
        Algebra.TensorProduct.map (AlgHom.id R H) σ.hom.toAlgHom := by
      apply Algebra.TensorProduct.ext'; intro a b
      rw [Algebra.TensorProduct.map_tmul]
      simp [pG, pL, φ, BialgHom.mapDomain_apply]
    rw [hlift]; rfl
  exact hlhs.symm.trans hinv_pt

private lemma abstract_isCentral_ker {H : _root_.CommHopfAlgCat.{u} R}
    (σ : H ⟶ _root_.CommHopfAlgCat.of R R[T;T⁻¹])
    [Module.Flat R H] [Module.Flat R (H ⧸ RingHom.ker σ.hom.toAlgHom)]
    (hcent : ∀ {A : Type u} [CommRing A] [Algebra R A]
      (g : WithConv (H →ₐ[R] A)) (f : WithConv (R[T;T⁻¹] →ₐ[R] A)),
      BialgHom.mapDomain σ.hom f * g = g * BialgHom.mapDomain σ.hom f) :
    (HopfIdeal.ker σ.hom).IsCentral := by
  rw [HopfIdeal.isCentral_iff_conjugation_sub_mem]
  intro x
  have hid : RingHom.ker (AlgHom.id R H) = ⊥ := by ext y; simp
  have : Module.Flat R (H ⧸ RingHom.ker (AlgHom.id R H)) :=
    Module.Flat.of_linearEquiv ((Submodule.quotEquivOfEqBot _ hid).restrictScalars R)
  have hker_eq : Ideal.leftTensorIdeal (R := R) (B := H) (HopfIdeal.ker σ.hom).toIdeal =
      RingHom.ker (Algebra.TensorProduct.map σ.hom.toAlgHom (AlgHom.id R H)).toRingHom := by
    have hmap := Algebra.TensorProduct.map_ker_of_flat_flat (R := R)
      σ.hom.toAlgHom (AlgHom.id R H)
    rw [hid, Ideal.map_bot, sup_bot_eq] at hmap
    rw [Ideal.leftTensorIdeal_def, HopfIdeal.ker_toIdeal]
    exact hmap.symm
  rw [hker_eq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, sub_eq_zero,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, map_one,
    AlgHom.id_apply]
  let pL : WithConv (R[T;T⁻¹] →ₐ[R] R[T;T⁻¹] ⊗[R] ↥H) :=
    toConv (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R[T;T⁻¹]) (B := H))
  let pZ : WithConv (H →ₐ[R] R[T;T⁻¹] ⊗[R] ↥H) := BialgHom.mapDomain σ.hom pL
  let pG : WithConv (H →ₐ[R] R[T;T⁻¹] ⊗[R] ↥H) :=
    toConv (Algebra.TensorProduct.includeRight (R := R) (A := R[T;T⁻¹]) (B := H))
  have hprod : Algebra.TensorProduct.map σ.hom.toAlgHom (AlgHom.id R H) =
      Algebra.TensorProduct.productMap pZ.ofConv pG.ofConv := by
    apply Algebra.TensorProduct.ext'; intro a b
    simp [pZ, pL, pG, BialgHom.mapDomain_apply, Algebra.TensorProduct.productMap_apply_tmul]
  have heval := AlgHom.congr_fun
    (TauCeti.HopfAlgebra.productMap_comp_conjugationAlgHom (R := R) (H := H) pZ pG) x
  have hconj : (pZ * pG * pZ⁻¹).ofConv x = pG.ofConv x :=
    congrArg (fun q : WithConv (H →ₐ[R] R[T;T⁻¹] ⊗[R] ↥H) ↦ q.ofConv x)
      (conv_conj_cancel R (hcent pG pL))
  rw [hprod, ← AlgHom.comp_apply, heval, hconj]
  rfl

private lemma abstract_mem_equalizer_of_forall_points {H : _root_.CommHopfAlgCat.{u} R}
    (σ : H ⟶ _root_.CommHopfAlgCat.of R R[T;T⁻¹]) {y : H}
    (hy : ∀ {A : Type u} [CommRing A] [Algebra R A]
      (g : WithConv (H →ₐ[R] A)) (f : WithConv (R[T;T⁻¹] →ₐ[R] A)),
      (g * BialgHom.mapDomain σ.hom f).ofConv y = g.ofConv y) :
    ((Algebra.TensorProduct.map (AlgHom.id R H) σ.hom.toAlgHom).comp
      (Bialgebra.comulAlgHom R H)) y = y ⊗ₜ[R] (1 : R[T;T⁻¹]) := by
  let A := ↥H ⊗[R] R[T;T⁻¹]
  let pG : WithConv (H →ₐ[R] A) :=
    toConv (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H) (B := R[T;T⁻¹]))
  let pL : WithConv (R[T;T⁻¹] →ₐ[R] A) :=
    toConv (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := R[T;T⁻¹]))
  have hlhs : (pG * BialgHom.mapDomain σ.hom pL).ofConv y =
      ((Algebra.TensorProduct.map (AlgHom.id R H) σ.hom.toAlgHom).comp
        (Bialgebra.comulAlgHom R H)) y := by
    rw [AlgHom.convMul_apply]
    have hlift : Algebra.TensorProduct.lift pG.ofConv
        (BialgHom.mapDomain σ.hom pL).ofConv (fun _ _ ↦ .all _ _) =
        Algebra.TensorProduct.map (AlgHom.id R H) σ.hom.toAlgHom := by
      apply Algebra.TensorProduct.ext'; intro a b
      rw [Algebra.TensorProduct.map_tmul]
      simp [A, pG, pL, BialgHom.mapDomain_apply]
    rw [hlift]; rfl
  exact hlhs.symm.trans (hy pG pL)

end AbstractCentralCoaction

/-- Right $\mathbb{G}_{m,R}$-coaction $(\mathrm{id} \otimes \sigma) \circ \Delta$ on
$\mathcal{O}(\mathrm{GSim}_n(C))$ induced by scalar multiplication
$(g, \mu) \mapsto (\lambda g, \lambda^2 \mu)$. -/
noncomputable def projSimilitudeScalarCoaction :
    similitudeCoordHopfAlgebra R n C →ₐ[R] similitudeCoordHopfAlgebra R n C ⊗[R] R[T;T⁻¹] :=
  (Algebra.TensorProduct.map (AlgHom.id R (similitudeCoordHopfAlgebra R n C))
      (projSimilitudeScalarHom R n C).hom.toAlgHom).comp
    (Bialgebra.comulAlgHom R (similitudeCoordHopfAlgebra R n C))

/-- Left $\mathbb{G}_{m,R}$-coaction $(\sigma \otimes \mathrm{id}) \circ \Delta$ equals the swapped
right coaction, reflecting centrality of $(\lambda I_n, \lambda^2)$ in $\mathrm{GSim}_n(C)$. -/
theorem projSimilitudeScalarCoaction_central (x : similitudeCoordHopfAlgebra R n C) :
    (Algebra.TensorProduct.comm R R[T;T⁻¹] (similitudeCoordHopfAlgebra R n C))
        ((Algebra.TensorProduct.map (projSimilitudeScalarHom R n C).hom.toAlgHom
            (AlgHom.id R (similitudeCoordHopfAlgebra R n C)))
          (Coalgebra.comul (R := R) x)) =
      projSimilitudeScalarCoaction R n C x :=
  abstract_coaction_central R (projSimilitudeScalarHom R n C)
    (fun g f ↦ mapDomain_projSimilitudeScalarHom_comm R n C g f) x

/-- Projective similitude coordinate coinvariant subalgebra $\mathcal{O}(\mathrm{PGSim}_n(C)) \le
\mathcal{O}(\mathrm{GSim}_n(C))$ of functions invariant under scalar multiplication
$(g, \mu) \mapsto (\lambda g, \lambda^2 \mu)$, over any commutative ring $R$. -/
noncomputable def projSimilitudeCoinvariants :
    Subalgebra R (similitudeCoordHopfAlgebra R n C) :=
  AlgHom.equalizer (projSimilitudeScalarCoaction R n C) Algebra.TensorProduct.includeLeft

theorem projSimilitudeCoinvariants_def :
    projSimilitudeCoinvariants R n C =
      AlgHom.equalizer (projSimilitudeScalarCoaction R n C) Algebra.TensorProduct.includeLeft := rfl

@[simp, grind =]
theorem mem_projSimilitudeCoinvariants_iff {x : similitudeCoordHopfAlgebra R n C} :
    x ∈ projSimilitudeCoinvariants R n C ↔
      projSimilitudeScalarCoaction R n C x = x ⊗ₜ[R] (1 : R[T;T⁻¹]) :=
  AlgHom.mem_equalizer _ _ x

/-- Functor-of-points invariance: any element of `projSimilitudeCoinvariants R n C` is invariant
under right translation by $(\lambda I_n, \lambda^2)$ on $A$-points. -/
theorem ofConv_mul_scalar_eq_of_mem_projSimilitudeCoinvariants
    {A : Type v} [CommRing A] [Algebra R A]
    (g : WithConv (similitudeCoordHopfAlgebra R n C →ₐ[R] A))
    (f : WithConv (R[T;T⁻¹] →ₐ[R] A))
    {x : similitudeCoordHopfAlgebra R n C} (hx : x ∈ projSimilitudeCoinvariants R n C) :
    (g * BialgHom.mapDomain (projSimilitudeScalarHom R n C).hom f).ofConv x = g.ofConv x :=
  abstract_ofConv_mul_eq R (projSimilitudeScalarHom R n C) g f
    ((mem_projSimilitudeCoinvariants_iff R n C).mp hx)

/-- Antipode stability of `projSimilitudeCoinvariants R n C` over any commutative ring $R$. -/
theorem antipode_mem_projSimilitudeCoinvariants
    {x : similitudeCoordHopfAlgebra R n C} (hx : x ∈ projSimilitudeCoinvariants R n C) :
    HopfAlgebra.antipode R x ∈ projSimilitudeCoinvariants R n C :=
  (mem_projSimilitudeCoinvariants_iff R n C).mpr
    (abstract_antipode_coaction R (projSimilitudeScalarHom R n C)
      (fun g f ↦ mapDomain_projSimilitudeScalarHom_comm R n C g f)
      ((mem_projSimilitudeCoinvariants_iff R n C).mp hx))

/-- Bridge to `TauCeti.HopfIdeal.coinvariants` when flat over $R$ (automatic over a field). -/
theorem projSimilitudeCoinvariants_eq_ker_coinvariants
    [Module.Flat R (similitudeCoordHopfAlgebra R n C)]
    [Module.Flat R (similitudeCoordHopfAlgebra R n C ⧸
      RingHom.ker (projSimilitudeScalarHom R n C).hom.toAlgHom)] :
    projSimilitudeCoinvariants R n C =
      (HopfIdeal.ker (projSimilitudeScalarHom R n C).hom).coinvariants := by
  ext x
  rw [mem_projSimilitudeCoinvariants_iff,
    HopfIdeal.mem_coinvariants_ker_iff (projSimilitudeScalarHom R n C).hom]
  rfl

/-- Centrality of the scalar subgroup Hopf ideal `HopfIdeal.ker (projSimilitudeScalarHom R n C).hom`
when flat (in particular over any field). -/
theorem isCentral_ker_projSimilitudeScalarHom
    [Module.Flat R (similitudeCoordHopfAlgebra R n C)]
    [Module.Flat R (similitudeCoordHopfAlgebra R n C ⧸
      RingHom.ker (projSimilitudeScalarHom R n C).hom.toAlgHom)] :
    (HopfIdeal.ker (projSimilitudeScalarHom R n C).hom).IsCentral :=
  abstract_isCentral_ker R (projSimilitudeScalarHom R n C)
    (fun g f ↦ mapDomain_projSimilitudeScalarHom_comm R n C g f)

/-- **Projective similitude coinvariants form a Hopf subalgebra** of
$\mathcal{O}(\mathrm{GSim}_n(C))$ when the ambient coordinate ring and quotients are flat over $R$
(automatic over any field $R = K$). -/
theorem isHopfSubalgebra_projSimilitudeCoinvariants
    [Module.Flat R (similitudeCoordHopfAlgebra R n C)]
    [Module.Flat R (similitudeCoordHopfAlgebra R n C ⧸
      RingHom.ker (projSimilitudeScalarHom R n C).hom.toAlgHom)]
    [Module.Flat R (similitudeCoordHopfAlgebra R n C ⧸
      Subalgebra.toSubmodule (projSimilitudeCoinvariants R n C))] :
    (projSimilitudeCoinvariants R n C).IsHopfSubalgebra := by
  have heq := projSimilitudeCoinvariants_eq_ker_coinvariants R n C
  have : Module.Flat R (similitudeCoordHopfAlgebra R n C ⧸
      Subalgebra.toSubmodule (HopfIdeal.ker (projSimilitudeScalarHom R n C).hom).coinvariants) := by
    rwa [← heq]
  rw [heq]
  exact (isCentral_ker_projSimilitudeScalarHom R n C).isNormal.isHopfSubalgebra_coinvariants

/-- Bundled commutative Hopf $R$-algebra $\mathcal{O}(\mathrm{PGSim}_n(C))$ of projective
similitudes under flatness (in particular over any field). -/
noncomputable abbrev projSimilitudeCoordHopfAlgebra
    [Module.Flat R (similitudeCoordHopfAlgebra R n C)]
    [Module.Flat R (projSimilitudeCoinvariants R n C)]
    [Module.Flat R (similitudeCoordHopfAlgebra R n C ⧸
      RingHom.ker (projSimilitudeScalarHom R n C).hom.toAlgHom)]
    [Module.Flat R (similitudeCoordHopfAlgebra R n C ⧸
      Subalgebra.toSubmodule (projSimilitudeCoinvariants R n C))] :
    _root_.CommHopfAlgCat.{u} R :=
  TauCeti.CommHopfAlgCat.ofHopfSubalgebra (isHopfSubalgebra_projSimilitudeCoinvariants R n C)

/-- Explicit degree-zero coordinate invariants: for all $i, j, k, l \in \mathrm{Fin}\, n$, the
quadratic ratio $q_C(X_{ij} X_{kl} T^{-1})$ lies in `projSimilitudeCoinvariants R n C` over any
commutative ring $R$. -/
theorem mul_mul_inv_multiplier_mem_projSimilitudeCoinvariants (i j k l : Fin n) :
    (similitudeCoordMap R n C).hom
        (ambientGenericMatrix R n i j * ambientGenericMatrix R n k l *
          (((ambientMultiplierUnit R n)⁻¹ : (ambientCoordHopfAlgebra R n)ˣ) :
            ambientCoordHopfAlgebra R n)) ∈
      projSimilitudeCoinvariants R n C := by
  rw [mem_projSimilitudeCoinvariants_iff]
  refine abstract_mem_equalizer_of_forall_points R (projSimilitudeScalarHom R n C) ?_
  intro B _ _ g f
  have heval : ∀ p : WithConv (similitudeCoordHopfAlgebra R n C →ₐ[R] B),
      p.ofConv ((similitudeCoordMap R n C).hom
        (ambientGenericMatrix R n i j * ambientGenericMatrix R n k l *
          (((ambientMultiplierUnit R n)⁻¹ : (ambientCoordHopfAlgebra R n)ˣ) :
            ambientCoordHopfAlgebra R n))) =
        ((similitudePointsMulEquiv R n C p).1.1 : Matrix (Fin n) (Fin n) B) i j *
          ((similitudePointsMulEquiv R n C p).1.1 : Matrix (Fin n) (Fin n) B) k l *
          (((similitudePointsMulEquiv R n C p).1.2⁻¹ : Bˣ) : B) := by
    intro p
    let ψ : WithConv (ambientCoordHopfAlgebra R n →ₐ[R] B) :=
      toConv (p.ofConv.comp (similitudeCoordMap R n C).hom.toAlgHom)
    have hpt : (similitudePointsMulEquiv R n C p : GL (Fin n) B × Bˣ) =
        ambientPointsMulEquiv R n ψ := similitudePointsMulEquiv_apply R n C p
    have h1 : ((similitudePointsMulEquiv R n C p).1.1 : Matrix (Fin n) (Fin n) B) =
        (ambientGenericMatrix R n).map ψ.ofConv := by
      rw [show (similitudePointsMulEquiv R n C p).1.1 =
          (ambientPointsMulEquiv R n ψ).1 from congrArg Prod.fst hpt,
        coe_fst_ambientPointsMulEquiv_apply]
    have h2 : ψ.ofConv (((ambientMultiplierUnit R n)⁻¹ : (ambientCoordHopfAlgebra R n)ˣ) :
        ambientCoordHopfAlgebra R n) =
        (((similitudePointsMulEquiv R n C p).1.2⁻¹ : Bˣ) : B) := by
      have hu : Units.map ψ.ofConv.toRingHom.toMonoidHom (ambientMultiplierUnit R n) =
          (similitudePointsMulEquiv R n C p).1.2 := by
        apply Units.ext
        have hsnd := congrArg (fun u : Bˣ ↦ (u : B)) (congrArg Prod.snd hpt)
        dsimp only at hsnd
        rw [coe_snd_ambientPointsMulEquiv_apply] at hsnd
        simpa [val_ambientMultiplierUnit] using hsnd.symm
      simpa using congrArg (fun u : Bˣ ↦ (u : B)) (congrArg Inv.inv hu)
    change ψ.ofConv (_ * _ * _) = _
    rw [map_mul, map_mul, h1, Matrix.map_apply, Matrix.map_apply, h2]
  rw [heval, heval, map_mul, Subgroup.coe_mul,
    similitudePointsMulEquiv_mapDomain_projSimilitudeScalarHom]
  set g0 := (similitudePointsMulEquiv R n C g).1.1
  set m0 := (similitudePointsMulEquiv R n C g).1.2
  set u0 := MultiplicativeGroup.pointsMulEquiv f
  rw [Prod.fst_mul, Prod.snd_mul, Units.val_mul, coe_diagGL_const, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    _root_.mul_inv_rev, sq, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  have huinv : (u0 : B) * ((u0⁻¹ : Bˣ) : B) = 1 := Units.mul_inv u0
  calc
    ((u0 : B) * (g0 : Matrix (Fin n) (Fin n) B) i j) *
        ((u0 : B) * (g0 : Matrix (Fin n) (Fin n) B) k l) *
        (((u0⁻¹ : Bˣ) : B) * ((u0⁻¹ : Bˣ) : B) * ((m0⁻¹ : Bˣ) : B))
      = (g0 : Matrix (Fin n) (Fin n) B) i j * (g0 : Matrix (Fin n) (Fin n) B) k l *
          ((u0 : B) * ((u0⁻¹ : Bˣ) : B)) * ((u0 : B) * ((u0⁻¹ : Bˣ) : B)) *
          ((m0⁻¹ : Bˣ) : B) := by ring
    _ = (g0 : Matrix (Fin n) (Fin n) B) i j * (g0 : Matrix (Fin n) (Fin n) B) k l *
          ((m0⁻¹ : Bˣ) : B) := by rw [huinv, mul_one, mul_one]

/-- Projective orthogonal coordinate coinvariant subalgebra $\mathcal{O}(\mathrm{PGO}_n) \le
\mathcal{O}(\mathrm{GO}_n)$ for the standard identity bilinear form $C = I_n$. -/
noncomputable abbrev projOrthogonalCoinvariants :
    Subalgebra R (similitudeCoordHopfAlgebra R n (1 : Matrix (Fin n) (Fin n) R)) :=
  projSimilitudeCoinvariants R n (1 : Matrix (Fin n) (Fin n) R)

/-- Projective symplectic coordinate coinvariant subalgebra $\mathcal{O}(\mathrm{PGSp}_{2m}) \le
\mathcal{O}(\mathrm{GSp}_{2m})$ for the standard alternating form $C = J_m$. -/
noncomputable abbrev projSymplecticCoinvariants (m : ℕ) :
    Subalgebra R (similitudeCoordHopfAlgebra R (m + m) (JFin m R)) :=
  projSimilitudeCoinvariants R (m + m) (JFin m R)

end ProjectiveSimilitudes

end HopfAlgebra

/-! ### 2. Pinned Langlands Dual Chevalley Datum, Group Scheme, and `L`-Group -/

namespace TauCeti.DynkinType

section LanglandsDual

/-- Pinned **Langlands dual Chevalley datum** $D_{\mathrm{ad}}(t^\vee)$ over $\mathbb{Z}$ attached
to a Dynkin type $t$ whose dual $t^\vee$ is valid, realized as the adjoint Geck–Chevalley datum of
$t^\vee$ dual to the simply connected Kostant–Chevalley datum $D_{\mathrm{sc}}(t)$. -/
noncomputable def langlandsDualDatum (t : TauCeti.DynkinType) (htd : t.dual.Valid) :
    t.dual.ChevalleyDatum htd :=
  t.dual.geckChevalleyDatum htd

theorem langlandsDualDatum_def (t : TauCeti.DynkinType) (htd : t.dual.Valid) :
    t.langlandsDualDatum htd = t.dual.geckChevalleyDatum htd := rfl

/-- Away from the low-rank coincidence $B_2 = C_2$, validity of $t$ implies validity of $t^\vee$. -/
theorem valid_dual_of_valid {t : TauCeti.DynkinType} (ht : t.Valid) (hB : t ≠ .B 2) :
    t.dual.Valid :=
  (t.valid_dual_iff hB (fun hC ↦ by subst hC; exact absurd ht (by simp [valid_C]))).mpr ht

/-- Pinned **Langlands dual affine group scheme**
$G^\vee_{\mathbb{Z}} \to \mathrm{Spec}(\mathbb{Z})$ associated to $D_{\mathrm{sc}}(t)$, realized by
the adjoint Chevalley group scheme of $t^\vee$. -/
noncomputable abbrev langlandsDualGroupScheme (t : TauCeti.DynkinType) (htd : t.dual.Valid) :
    Grp (Over (Spec (CommRingCat.of ℤ))) :=
  (t.langlandsDualDatum htd).groupScheme

/-- Weight-lattice duality between $D_{\mathrm{sc}}(t)$ (full weight lattice $\top$) and
$D_{\mathrm{ad}}(t^\vee)$ (root lattice of $t^\vee$, dual to the coroot lattice of $t$). -/
theorem langlandsDualDatum_weightLattice_duality (t : TauCeti.DynkinType) (ht : t.Valid)
    (htd : t.dual.Valid) :
    (t.scChevalleyDatum ht).weightLattice = ⊤ ∧
      (t.langlandsDualDatum htd).weightLattice =
        (t.dual.simplyConnectedRootDatum htd).rootSpan ℤ :=
  ⟨t.scChevalleyDatum_weightLattice ht, t.dual.geckChevalleyDatum_weightLattice htd⟩

/-- Transposed Cartan-matrix relation for the dual Dynkin type $t^\vee$ up to `dualNodeEquiv`. -/
theorem langlandsDual_cartanMatrix (t : TauCeti.DynkinType) (i j : Fin t.rank) :
    t.dual.cartanMatrix (t.dualNodeEquiv i) (t.dualNodeEquiv j) = t.cartanMatrix j i :=
  t.cartanMatrix_dual i j

/-- Diagram-automorphism action of $\sigma \in \mathrm{Aut}_{\mathrm{diag}}(t^\vee)$ on the
$A$-points $(D_{\mathrm{ad}}(t^\vee))(A)$ of the pinned Langlands dual group scheme. -/
noncomputable def langlandsDualGraphAut (t : TauCeti.DynkinType) (htd : t.dual.Valid)
    {σ : Equiv.Perm (Fin t.dual.rank)} (hσ : σ ∈ t.dual.diagramSymmetry)
    (A : Type v) [CommRing A] :
    MulAut ((t.langlandsDualDatum htd).points A) :=
  let e : (t.dual.geckChevalleyDatum htd).points A ≃* t.dual.geckPoints htd A :=
    @MulEquiv.subgroupCongr (GL (Fin (t.dual.geckDim htd)) A) _
      ((t.dual.geckChevalleyDatum htd).points A) (t.dual.geckPoints htd A)
      (t.dual.geckChevalleyDatum_points htd A)
  e.trans ((t.dual.geckGraphAutPoints htd hσ A).trans e.symm)

@[simp]
theorem langlandsDualGraphAut_one (t : TauCeti.DynkinType) (htd : t.dual.Valid)
    (A : Type v) [CommRing A] :
    t.langlandsDualGraphAut htd t.dual.diagramSymmetry.one_mem A = 1 := by
  ext g : 1
  apply Subtype.ext
  change (t.langlandsDualGraphAut htd t.dual.diagramSymmetry.one_mem A g).1 = g.1
  dsimp [langlandsDualGraphAut]
  rw [t.dual.geckGraphAutPoints_one htd A]
  rfl

/-- Algebraic **Langlands $L$-group** ${}^L G(A) = G^\vee(A) \rtimes_\rho \Gamma$ for any group
$\Gamma$ acting by group automorphisms $\rho : \Gamma \to \mathrm{Aut}(G^\vee(A))$ on the $A$-points
of the pinned Langlands dual group scheme. -/
abbrev langlandsLGroup (t : TauCeti.DynkinType) (htd : t.dual.Valid)
    (A : Type v) [CommRing A] (Γ : Type w) [Group Γ]
    (ρ : Γ →* MulAut ((t.langlandsDualDatum htd).points A)) : Type (max v w) :=
  (t.langlandsDualDatum htd).points A ⋊[ρ] Γ

/-- Canonical split short exact projection and embedding for `langlandsLGroup`:
$G^\vee(A) \hookrightarrow {}^L G(A) \twoheadrightarrow \Gamma$ with $\pi \circ \iota = 1$ and
$\pi \circ s = \mathrm{id}_\Gamma$. -/
theorem langlandsLGroup_splitExact (t : TauCeti.DynkinType) (htd : t.dual.Valid)
    (A : Type v) [CommRing A] (Γ : Type w) [Group Γ]
    (ρ : Γ →* MulAut ((t.langlandsDualDatum htd).points A)) :
    Function.Injective (SemidirectProduct.inl : _ → t.langlandsLGroup htd A Γ ρ) ∧
      Function.Surjective (SemidirectProduct.rightHom : t.langlandsLGroup htd A Γ ρ →* Γ) ∧
      (SemidirectProduct.rightHom : t.langlandsLGroup htd A Γ ρ →* Γ).ker =
        (SemidirectProduct.inl : _ →* t.langlandsLGroup htd A Γ ρ).range :=
  ⟨SemidirectProduct.inl_injective, SemidirectProduct.rightHom_surjective,
    SemidirectProduct.range_inl_eq_ker_rightHom.symm⟩

end LanglandsDual

end TauCeti.DynkinType

/-! ### 3. Lusztig Nonnegative Submonoids and Whitney–Loewner Total Positivity -/

namespace TauCeti.DynkinType.ChevalleyDatum

section LusztigSubmonoid

variable {t : TauCeti.DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht)
variable (R : Type v) [CommRing R] [LinearOrder R]

/-- Generating set of the **Lusztig nonnegative submonoid** $G_{\ge 0}(D, R) \subseteq D(R)$:
nonnegative simple root exponentials $x_{\pm \alpha_i}(c)$ ($c \ge 0$) together with the positive
split torus $T_{>0}(D, R) = \{D.\mathrm{torusPoints}(s) \mid \forall i,\, s_i > 0\}$. -/
def lusztigNonnegGeneratorSet : Set (D.points R) :=
  { g | ∃ (i : Fin t.rank) (c : R), 0 ≤ c ∧
      g = D.rootSubgroupPoints (t.simpleIndex ht i) R (Multiplicative.ofAdd c) } ∪
  { g | ∃ (i : Fin t.rank) (c : R), 0 ≤ c ∧
      g = D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
        (t.simpleIndex ht i) (t.simpleIndex ht i)) R (Multiplicative.ofAdd c) } ∪
  { g | ∃ s : Fin t.rank → Rˣ, (∀ i, 0 < (s i : R)) ∧ g = D.torusPoints R s }

/-- **Lusztig nonnegative submonoid** $G_{\ge 0}(D, R) \le D(R)$ generated by nonnegative simple
root exponentials $x_{\pm \alpha_i}(c)$ ($c \ge 0$) and positive torus points $T_{>0}(D, R)$. -/
noncomputable def lusztigNonnegSubmonoid : Submonoid (D.points R) :=
  Submonoid.closure (D.lusztigNonnegGeneratorSet R)

theorem lusztigNonnegSubmonoid_def :
    D.lusztigNonnegSubmonoid R = Submonoid.closure (D.lusztigNonnegGeneratorSet R) := rfl

theorem rootSubgroupPoints_pos_mem_lusztigNonnegSubmonoid (i : Fin t.rank) {c : R} (hc : 0 ≤ c) :
    D.rootSubgroupPoints (t.simpleIndex ht i) R (Multiplicative.ofAdd c) ∈
      D.lusztigNonnegSubmonoid R :=
  Submonoid.subset_closure (Or.inl (Or.inl ⟨i, c, hc, rfl⟩))

theorem rootSubgroupPoints_neg_mem_lusztigNonnegSubmonoid (i : Fin t.rank) {c : R} (hc : 0 ≤ c) :
    D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
        (t.simpleIndex ht i) (t.simpleIndex ht i)) R (Multiplicative.ofAdd c) ∈
      D.lusztigNonnegSubmonoid R :=
  Submonoid.subset_closure (Or.inl (Or.inr ⟨i, c, hc, rfl⟩))

theorem torusPoints_mem_lusztigNonnegSubmonoid {s : Fin t.rank → Rˣ}
    (hs : ∀ i, 0 < (s i : R)) :
    D.torusPoints R s ∈ D.lusztigNonnegSubmonoid R :=
  Submonoid.subset_closure (Or.inr ⟨s, hs, rfl⟩)

variable [IsStrictOrderedRing R]

private lemma zpow_unit_pos {u : Rˣ} (hu : 0 < (u : R)) (k : ℤ) : 0 < ((u ^ k : Rˣ) : R) := by
  cases k with
  | ofNat m =>
    change 0 < ((u ^ m : Rˣ) : R)
    rw [Units.val_pow_eq_pow_val]
    exact pow_pos hu m
  | negSucc m =>
    change 0 < (((u ^ (m + 1))⁻¹ : Rˣ) : R)
    have hp : 0 < ((u ^ (m + 1) : Rˣ) : R) := by
      rw [Units.val_pow_eq_pow_val]; exact pow_pos hu (m + 1)
    have hmul : ((u ^ (m + 1) : Rˣ) : R) * (((u ^ (m + 1))⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
    by_contra hle
    push Not at hle
    have hnonpos : ((u ^ (m + 1) : Rˣ) : R) * (((u ^ (m + 1))⁻¹ : Rˣ) : R) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp.le hle
    rw [hmul] at hnonpos
    exact not_lt_of_ge hnonpos zero_lt_one

private lemma torusCharacter_pos {κ : Type*} [Fintype κ] {s : κ → Rˣ}
    (hs : ∀ i, 0 < (s i : R)) (μ : κ → ℤ) :
    0 < (TauCeti.torusCharacter s μ : R) := by
  rw [TauCeti.torusCharacter_def, ← Units.coeHom_apply, map_prod]
  simp only [Units.coeHom_apply]
  exact Finset.prod_pos fun i _ ↦ zpow_unit_pos R (hs i) (μ i)

/-- Positive split-torus conjugation $h g h^{-1}$ preserves `lusztigNonnegSubmonoid`. -/
theorem torusPoints_conj_mem_lusztigNonnegSubmonoid {s : Fin t.rank → Rˣ}
    (hs : ∀ i, 0 < (s i : R)) {g : D.points R} (hg : g ∈ D.lusztigNonnegSubmonoid R) :
    D.torusPoints R s * g * (D.torusPoints R s)⁻¹ ∈ D.lusztigNonnegSubmonoid R := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with (⟨i, c, hc, rfl⟩ | ⟨i, c, hc, rfl⟩) | ⟨s', hs', rfl⟩
    · rw [D.torusPoints_conj_rootSubgroupPoints]
      exact D.rootSubgroupPoints_pos_mem_lusztigNonnegSubmonoid R i
        (mul_nonneg (torusCharacter_pos R hs _).le hc)
    · rw [D.torusPoints_conj_rootSubgroupPoints]
      exact D.rootSubgroupPoints_neg_mem_lusztigNonnegSubmonoid R i
        (mul_nonneg (torusCharacter_pos R hs _).le hc)
    · rw [← map_inv, ← map_mul, ← map_mul]
      refine D.torusPoints_mem_lusztigNonnegSubmonoid R fun i ↦ ?_
      simp only [Pi.mul_apply, Pi.inv_apply]
      have hcomm : s i * s' i * (s i)⁻¹ = s' i := by
        rw [mul_comm (s i) (s' i), mul_inv_cancel_right]
      rw [hcomm]; exact hs' i
  | one => simp [(D.lusztigNonnegSubmonoid R).one_mem]
  | mul x y _ _ ihx ihy =>
    have hconj : D.torusPoints R s * (x * y) * (D.torusPoints R s)⁻¹ =
        (D.torusPoints R s * x * (D.torusPoints R s)⁻¹) *
          (D.torusPoints R s * y * (D.torusPoints R s)⁻¹) := by group
    rw [hconj]
    exact (D.lusztigNonnegSubmonoid R).mul_mem ihx ihy

end LusztigSubmonoid

end TauCeti.DynkinType.ChevalleyDatum

namespace Matrix

section BidiagonalTotalPositivity

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Every nonnegative upper or lower adjacent transvection $I_n + c E_{i,j}$ with $|i - j| = 1$
and $c \ge 0$ is totally nonnegative (`Matrix.IsTotallyNonneg`). -/
theorem isTotallyNonneg_one_add_single_adjacent {n : ℕ} (i j : Fin n)
    (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) {c : R} (hc : 0 ≤ c) :
    (1 + Matrix.single i j c : Matrix (Fin n) (Fin n) R).IsTotallyNonneg := by
  have upper : ∀ (m : ℕ) (a b : Fin m), a.1 + 1 = b.1 →
      (1 + Matrix.single a b c : Matrix (Fin m) (Fin m) R).IsTotallyNonneg := by
    intro m a b hab k rows cols hrows hcols
    let B : Matrix (Fin k) (Fin k) R :=
      (1 + Matrix.single a b c : Matrix (Fin m) (Fin m) R).submatrix rows cols
    change 0 ≤ B.det
    by_cases hall : ∀ p : Fin k, cols p = rows p ∨ (rows p = a ∧ cols p = b)
    · have htri : B.BlockTriangular id := by
        intro p q hpq
        change ((1 : Matrix (Fin m) (Fin m) R) (rows p) (cols q) +
          Matrix.single a b c (rows p) (cols q)) = 0
        have hrp : rows q < rows p := hrows hpq
        have hne1 : rows p ≠ cols q := by
          intro heq
          have heqv : (rows p).1 = (cols q).1 := congrArg Fin.val heq
          rcases hall q with hcq | ⟨hrqa, hcqb⟩
          · rw [hcq] at heqv; exact absurd heqv (ne_of_gt hrp)
          · have hbc : b < cols p := hcqb ▸ hcols hpq
            rcases hall p with hcp | ⟨hrpa, _⟩
            · rw [hcp, heq, hcqb] at hbc; exact lt_irrefl b hbc
            · rw [hrpa] at heqv; rw [hcqb, ← hab] at heqv; omega
        have hne2 : ¬(rows p = a ∧ cols q = b) := by
          rintro ⟨hrpa, _⟩
          have : (rows q).1 < a.1 := hrpa ▸ hrp
          rcases hall q with hcq | ⟨hrqa, _⟩
          · rcases hall q with _ | ⟨_, _⟩
            · omega
            · omega
          · rw [hrqa] at this; exact lt_irrefl _ this
        rw [Matrix.one_apply_ne hne1, zero_add, Matrix.single_apply]
        exact ite_eq_right_iff.mpr fun ⟨hax, hby⟩ ↦ absurd ⟨hax.symm, hby.symm⟩ hne2
      rw [Matrix.det_of_isUpperTriangular htri]
      refine Finset.prod_nonneg fun p _ ↦ ?_
      change 0 ≤ (1 : Matrix (Fin m) (Fin m) R) (rows p) (cols p) +
        Matrix.single a b c (rows p) (cols p)
      rcases hall p with hcp | ⟨hrpa, hcpb⟩
      · rw [hcp, Matrix.one_apply_eq, Matrix.single_apply]
        have hnot : ¬(a = rows p ∧ b = rows p) := by
          rintro ⟨rfl, hba⟩
          have := congrArg Fin.val hba
          omega
        simp only [hnot, ↓reduceIte, add_zero]
        exact zero_le_one
      · have hne : rows p ≠ cols p := by intro h; rw [hrpa, hcpb] at h; subst h; omega
        rw [Matrix.one_apply_ne hne, zero_add, hrpa, hcpb, Matrix.single_apply_same]
        exact hc
    · push Not at hall
      suffices hzero : B.det = 0 by rw [hzero]
      by_cases hlt : ∃ p : Fin k, (cols p).1 < (rows p).1
      · obtain ⟨p, hp⟩ := hlt
        rw [Matrix.det_apply]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        have hex : ∃ v : Fin k, v ≤ p ∧ p ≤ σ v := by
          by_contra hcon
          push Not at hcon
          let S_dom : Finset (Fin k) := Finset.univ.filter (· ≤ p)
          let S_cod : Finset (Fin k) := Finset.univ.filter (· < p)
          have hsub : S_dom.map σ.toEmbedding ⊆ S_cod := by
            intro y hy
            rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon v (Finset.mem_filter.mp hv).2⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_map] at hcard
          have hdom : S_dom.card = p.1 + 1 := by
            have heq : S_dom = Finset.Iic p := by ext x; simp [S_dom]
            rw [heq, Fin.card_Iic]
          have hcod : S_cod.card = p.1 := by
            have heq : S_cod = Finset.Iio p := by ext x; simp [S_cod]
            rw [heq, Fin.card_Iio]
          omega
        obtain ⟨v, hvp, hpσ⟩ := hex
        have hentry : B (σ v) v = 0 := by
          change (1 : Matrix (Fin m) (Fin m) R) (rows (σ v)) (cols v) +
            Matrix.single a b c (rows (σ v)) (cols v) = 0
          have hcv : (cols v).1 ≤ (cols p).1 := hcols.monotone hvp
          have hru : (rows p).1 ≤ (rows (σ v)).1 := hrows.monotone hpσ
          have hne1 : rows (σ v) ≠ cols v := fun h ↦ by have := congrArg Fin.val h; omega
          have hne2 : ¬(a = rows (σ v) ∧ b = cols v) := by
            rintro ⟨ha, hb⟩
            have := congrArg Fin.val ha
            have := congrArg Fin.val hb
            omega
          rw [Matrix.one_apply_ne hne1, zero_add, Matrix.single_apply]
          simp only [hne2, ↓reduceIte]
        have hprod : (∏ i, B (σ i) i) = 0 := Finset.prod_eq_zero (Finset.mem_univ v) hentry
        rw [hprod, smul_zero]
      · push Not at hlt
        obtain ⟨p, hne_pr, hnot_ab⟩ := hall
        have hlt_pr : (rows p).1 < (cols p).1 :=
          lt_of_le_of_ne (hlt p) (fun h ↦ hne_pr (Fin.ext h.symm))
        rw [Matrix.det_apply]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        have hex : ∃ v : Fin k, p ≤ v ∧ σ v ≤ p := by
          by_contra hcon
          push Not at hcon
          let S_dom : Finset (Fin k) := Finset.univ.filter (p ≤ ·)
          let S_cod : Finset (Fin k) := Finset.univ.filter (p < ·)
          have hsub : S_dom.map σ.toEmbedding ⊆ S_cod := by
            intro y hy
            rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon v (Finset.mem_filter.mp hv).2⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_map] at hcard
          have hcompl : S_dom.card + (Finset.Iio p).card = k := by
            have heq : S_dom = (Finset.Iio p)ᶜ := by ext x; simp [S_dom]
            rw [heq, Finset.card_compl, Fintype.card_fin, Nat.sub_add_cancel (by
              rw [Fin.card_Iio]; exact p.2.le)]
          have hcompl2 : S_cod.card + (Finset.Iic p).card = k := by
            have heq : S_cod = (Finset.Iic p)ᶜ := by ext x; simp [S_cod]
            rw [heq, Finset.card_compl, Fintype.card_fin, Nat.sub_add_cancel (by
              rw [Fin.card_Iic]; exact p.2)]
          rw [Fin.card_Iio] at hcompl
          rw [Fin.card_Iic] at hcompl2
          omega
        obtain ⟨v, hpv, hσp⟩ := hex
        have hentry : B (σ v) v = 0 := by
          change (1 : Matrix (Fin m) (Fin m) R) (rows (σ v)) (cols v) +
            Matrix.single a b c (rows (σ v)) (cols v) = 0
          have hru : (rows (σ v)).1 ≤ (rows p).1 := hrows.monotone hσp
          have hcv : (cols p).1 ≤ (cols v).1 := hcols.monotone hpv
          have hne1 : rows (σ v) ≠ cols v := fun h ↦ by have := congrArg Fin.val h; omega
          have hne2 : ¬(a = rows (σ v) ∧ b = cols v) := by
            rintro ⟨hua, hvb⟩
            have : a.1 ≤ (rows p).1 := hua.symm ▸ hru
            have : (cols p).1 ≤ b.1 := hvb.symm ▸ hcv
            have hrpa : rows p = a := Fin.ext (by omega)
            have hcpb : cols p = b := Fin.ext (by omega)
            exact hnot_ab hrpa hcpb
          rw [Matrix.one_apply_ne hne1, zero_add, Matrix.single_apply]
          simp only [hne2, ↓reduceIte]
        have hprod : (∏ i, B (σ i) i) = 0 := Finset.prod_eq_zero (Finset.mem_univ v) hentry
        rw [hprod, smul_zero]
  rcases hadj with hij | hji
  · exact upper n i j hij
  · have htr : (1 + Matrix.single i j c : Matrix (Fin n) (Fin n) R) =
        (1 + Matrix.single j i c : Matrix (Fin n) (Fin n) R)ᵀ := by
      ext x y
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.single_apply]
      congr 1
      · exact if_congr eq_comm rfl rfl
      · exact if_congr (by tauto) rfl rfl
    rw [htr]
    exact (upper n j i hji).transpose

/-- Rank-$2$ **Lusztig positive cell** matrix
$(I_2 + c_1 E_{0,1}) \, \mathrm{diag}(d_0, d_1) \, (I_2 + c_2 E_{1,0})$ is strictly totally
positive (`Matrix.IsTotallyPositive`) whenever $c_1, c_2, d_0, d_1 > 0$. -/
theorem isTotallyPositive_lusztigCellFinTwo {c₁ c₂ d₀ d₁ : R}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) :
    ((1 + Matrix.single (0 : Fin 2) (1 : Fin 2) c₁) * Matrix.diagonal ![d₀, d₁] *
      (1 + Matrix.single (1 : Fin 2) (0 : Fin 2) c₂)).IsTotallyPositive := by
  let M := (1 + Matrix.single (0 : Fin 2) (1 : Fin 2) c₁) * Matrix.diagonal ![d₀, d₁] *
    (1 + Matrix.single (1 : Fin 2) (0 : Fin 2) c₂)
  rw [isTotallyPositive_iff_ofOrder M le_rfl]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  intro k hk rows cols hrows hcols
  have hk2 : k ≤ 2 := by simpa using hk
  interval_cases k
  · simp [det_isEmpty]
  · rw [det_fin_one]
    rcases hfin2 (rows 0) with hr | hr <;> rcases hfin2 (cols 0) with hc | hc
    · simp only [submatrix_apply, hr, hc]
      have h00 : M 0 0 = d₀ + c₁ * d₁ * c₂ := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h00]
      exact add_pos hd₀ (mul_pos (mul_pos hc₁ hd₁) hc₂)
    · simp only [submatrix_apply, hr, hc]
      have h01 : M 0 1 = c₁ * d₁ := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h01]; exact mul_pos hc₁ hd₁
    · simp only [submatrix_apply, hr, hc]
      have h10 : M 1 0 = d₁ * c₂ := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h10]; exact mul_pos hd₁ hc₂
    · simp only [submatrix_apply, hr, hc]
      have h11 : M 1 1 = d₁ := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h11]; exact hd₁
  · have hr_id : rows = id := by
      funext x
      have hlt : (rows 0).1 < (rows 1).1 := hrows (show (0 : Fin 2) < 1 by decide)
      have := (rows 0).2
      have := (rows 1).2
      rcases hfin2 x with rfl | rfl <;> (simp only [id]; exact Fin.ext (by omega))
    have hc_id : cols = id := by
      funext x
      have hlt : (cols 0).1 < (cols 1).1 := hcols (show (0 : Fin 2) < 1 by decide)
      have := (cols 0).2
      have := (cols 1).2
      rcases hfin2 x with rfl | rfl <;> (simp only [id]; exact Fin.ext (by omega))
    rw [hr_id, hc_id, submatrix_id_id]
    have hdet : M.det = d₀ * d₁ := by
      simp [M, det_mul, det_fin_two]
    rw [hdet]
    exact mul_pos hd₀ hd₁

/-- **Sharpness witness**: for negative parameter $-1 < 0$, the adjacent transvection
$I_2 - E_{0,1}$ is *not* totally nonnegative (its $(0, 1)$-entry is $-1 < 0$). -/
theorem not_isTotallyNonneg_one_sub_single_finTwo :
    ¬ ((1 - Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R) :
      Matrix (Fin 2) (Fin 2) R).IsTotallyNonneg) := by
  intro htn
  have h01 := htn.nonneg 0 1
  have hentry : (1 - Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R) :
      Matrix (Fin 2) (Fin 2) R) 0 1 = -1 := by
    simp
  rw [hentry] at h01
  exact not_lt_of_ge (neg_nonneg.mp h01) zero_lt_one

end BidiagonalTotalPositivity

namespace GeneralLinearGroup

section LusztigGL

variable (n : ℕ) (R : Type*) [CommRing R] [LinearOrder R]

/-- Generating set of the **Lusztig nonnegative submonoid** $\mathrm{GL}_n(R)_{\ge 0} \subseteq
\mathrm{GL}_n(R)$: nonnegative adjacent bidiagonal transvections $I_n + c E_{i, i+1}$ and
$I_n + c E_{i+1, i}$ ($c \ge 0$) together with positive diagonal matrices
$\mathrm{diag}(d_0, \dots, d_{n-1})$ ($d_j > 0$). -/
def lusztigNonnegGeneratorSet : Set (GL (Fin n) R) :=
  { g | ∃ (i j : Fin n) (hij : i ≠ j) (c : R),
      (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∧ 0 ≤ c ∧ g = TauCeti.transvectionUnit hij c } ∪
  { g | ∃ d : Fin n → Rˣ, (∀ i, 0 < (d i : R)) ∧ g = TauCeti.diagGL d }

/-- **Lusztig nonnegative submonoid** $\mathrm{GL}_n(R)_{\ge 0} \le \mathrm{GL}_n(R)$ generated by
nonnegative adjacent transvections and positive diagonal matrices. -/
def lusztigNonnegSubmonoid : Submonoid (GL (Fin n) R) :=
  Submonoid.closure (lusztigNonnegGeneratorSet n R)

theorem lusztigNonnegSubmonoid_def :
    lusztigNonnegSubmonoid n R = Submonoid.closure (lusztigNonnegGeneratorSet n R) := rfl

variable {n R}

theorem transvectionUnit_mem_lusztigNonnegSubmonoid {i j : Fin n} (hij : i ≠ j)
    (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) {c : R} (hc : 0 ≤ c) :
    TauCeti.transvectionUnit hij c ∈ lusztigNonnegSubmonoid n R :=
  Submonoid.subset_closure (Or.inl ⟨i, j, hij, c, hadj, hc, rfl⟩)

theorem diagGL_mem_lusztigNonnegSubmonoid {d : Fin n → Rˣ} (hd : ∀ i, 0 < (d i : R)) :
    TauCeti.diagGL d ∈ lusztigNonnegSubmonoid n R :=
  Submonoid.subset_closure (Or.inr ⟨d, hd, rfl⟩)

/-- Matrix transposition (`(transposeMulEquiv (Fin n) g).unop`, exchanging $E_{i,i+1}$ and
$E_{i+1,i}$) preserves `Matrix.GeneralLinearGroup.lusztigNonnegSubmonoid`. -/
theorem transpose_mem_lusztigNonnegSubmonoid {g : GL (Fin n) R}
    (hg : g ∈ lusztigNonnegSubmonoid n R) :
    (transposeMulEquiv (Fin n) g).unop ∈ lusztigNonnegSubmonoid n R := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, j, hij, c, hadj, hc, rfl⟩ | ⟨d, hd, rfl⟩
    · have htr : (transposeMulEquiv (Fin n) (TauCeti.transvectionUnit hij c)).unop =
          TauCeti.transvectionUnit hij.symm c := by
        apply Units.ext
        rw [coe_unop_transposeMulEquiv, TauCeti.coe_transvectionUnit_eq_one_add_single,
          TauCeti.coe_transvectionUnit_eq_one_add_single]
        ext x y
        simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
        congr 1
        · exact if_congr eq_comm rfl rfl
        · exact if_congr (by tauto) rfl rfl
      rw [htr]
      exact transvectionUnit_mem_lusztigNonnegSubmonoid hij.symm hadj.symm hc
    · have htr : (transposeMulEquiv (Fin n) (TauCeti.diagGL d)).unop = TauCeti.diagGL d := by
        apply Units.ext
        simp [TauCeti.diagGL_coe]
      rw [htr]
      exact diagGL_mem_lusztigNonnegSubmonoid hd
  | one =>
    rw [map_one, MulOpposite.unop_one]
    exact (lusztigNonnegSubmonoid n R).one_mem
  | mul x y _ _ ihx ihy =>
    rw [map_mul, MulOpposite.unop_mul]
    exact (lusztigNonnegSubmonoid n R).mul_mem ihy ihx

variable [IsStrictOrderedRing R]

/-- Positive diagonal torus conjugation preserves
`Matrix.GeneralLinearGroup.lusztigNonnegSubmonoid`. -/
theorem diagGL_conj_mem_lusztigNonnegSubmonoid {d : Fin n → Rˣ} (hd : ∀ i, 0 < (d i : R))
    {g : GL (Fin n) R} (hg : g ∈ lusztigNonnegSubmonoid n R) :
    TauCeti.diagGL d * g * (TauCeti.diagGL d)⁻¹ ∈ lusztigNonnegSubmonoid n R := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, j, hij, c, hadj, hc, rfl⟩ | ⟨d', hd', rfl⟩
    · rw [TauCeti.diagGL_mul_transvectionUnit_mul_inv]
      have hdj_inv : 0 < (((d j)⁻¹ : Rˣ) : R) := by
        have hm : (d j : R) * (((d j)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
        by_contra hle; push Not at hle
        have := mul_nonpos_of_nonneg_of_nonpos (hd j).le hle
        rw [hm] at this
        exact not_lt_of_ge this zero_lt_one
      exact transvectionUnit_mem_lusztigNonnegSubmonoid hij hadj
        (mul_nonneg (mul_nonneg (hd i).le hc) hdj_inv.le)
    · rw [← map_inv, ← map_mul, ← map_mul]
      refine diagGL_mem_lusztigNonnegSubmonoid fun i ↦ ?_
      simp only [Pi.mul_apply, Pi.inv_apply]
      have hcomm : d i * d' i * (d i)⁻¹ = d' i := by
        rw [mul_comm (d i) (d' i), mul_inv_cancel_right]
      rw [hcomm]; exact hd' i
  | one => simp [(lusztigNonnegSubmonoid n R).one_mem]
  | mul x y _ _ ihx ihy =>
    have hconj : TauCeti.diagGL d * (x * y) * (TauCeti.diagGL d)⁻¹ =
        (TauCeti.diagGL d * x * (TauCeti.diagGL d)⁻¹) *
          (TauCeti.diagGL d * y * (TauCeti.diagGL d)⁻¹) := by group
    rw [hconj]
    exact (lusztigNonnegSubmonoid n R).mul_mem ihx ihy

/-- **Whitney–Loewner–Cauchy–Binet total positivity bridge**: every matrix in the Lusztig
nonnegative submonoid $\mathrm{GL}_n(R)_{\ge 0}$ is totally nonnegative (`Matrix.IsTotallyNonneg`).
-/
theorem isTotallyNonneg_of_mem_lusztigNonnegSubmonoid {g : GL (Fin n) R}
    (hg : g ∈ lusztigNonnegSubmonoid n R) :
    (g : Matrix (Fin n) (Fin n) R).IsTotallyNonneg := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, j, hij, c, hadj, hc, rfl⟩ | ⟨d, hd, rfl⟩
    · rw [TauCeti.coe_transvectionUnit_eq_one_add_single]
      exact Matrix.isTotallyNonneg_one_add_single_adjacent i j hadj hc
    · rw [TauCeti.diagGL_coe]
      exact Matrix.IsTotallyNonneg.diagonal fun i ↦ (hd i).le
  | one =>
    rw [Units.val_one]
    exact Matrix.IsTotallyNonneg.one
  | mul x y _ _ ihx ihy =>
    rw [Units.val_mul]
    exact Matrix.IsTotallyNonneg.mul ihx ihy

end LusztigGL

end GeneralLinearGroup

end Matrix
