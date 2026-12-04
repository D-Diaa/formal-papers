module

public import PaperLib.AlgebraicGeometry.FiniteEtale.WildCurve
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.RingTheory.Etale.Idempotent
import TauCeti.RingTheory.Etale.IntegralClosure
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.Unramified.Field

/-!
# Split-Torus Normality and Idempotent Domain-Component Reduction for Tame Coverings

Foundational infrastructure for the unconditional (under standard Lean axioms) classification of
tame
finite étale
coverings of split tori:
1. **Inductive Laurent presentation, domain, and normality of `splitTorusRing R n`**: identifying
   `splitTorusRing R (n + 1)` with `LaurentPolynomial (splitTorusRing R n)`
   (`splitTorusRingSuccEquivLaurent`), proving `IsDomain` and `IsIntegrallyClosed` for all `n : ℕ`.
2. **Idempotent-summand passage to a connected normal finite étale domain**: for any nonempty
   surjective tame finite étale covering `f : Y ⟶ Spec R` of a normal domain `R`, extracting a
   finite separable field extension `F / FractionRing R` and a clopen embedding
   `Spec (integralClosure R F) ↪ Y` whose composition with `f` is a surjective tame finite étale
   covering (`exists_normal_domain_factor_of_isTameFiniteEtaleCover`).

## Main results

* `AlgebraicGeometry.FiniteEtale.splitTorusRingZeroEquiv`,
  `AlgebraicGeometry.FiniteEtale.splitTorusRingOneEquivLaurent`,
  `AlgebraicGeometry.FiniteEtale.splitTorusRingSuccEquivLaurent`: inductive Laurent presentations
  of `splitTorusRing R n`.
* `AlgebraicGeometry.FiniteEtale.isDomain_splitTorusRing`,
  `AlgebraicGeometry.FiniteEtale.isIntegrallyClosed_splitTorusRing`: domain and integral closure
  of `splitTorusRing R n`.
* `AlgebraicGeometry.FiniteEtale.isTamelyRamifiedInCodimOne_comp_of_isOpenImmersion`,
  `AlgebraicGeometry.FiniteEtale.isTameFiniteEtaleCover_comp_of_isOpenImmersion`: stability of
  tame ramification under precomposition with open immersions.
* `AlgebraicGeometry.FiniteEtale.exists_normal_domain_factor_of_isTameFiniteEtaleCover`:
  reduction of a surjective tame finite étale cover of `Spec R` (`R` a normal domain) to an
  irreducible normal finite étale domain `integralClosure R F`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
open TauCeti.AlgebraicGeometry
open scoped LaurentPolynomial TensorProduct

universe u v w u'

namespace AlgebraicGeometry.FiniteEtale

/-! ### 1. Inductive Laurent Presentation, Domain, and Normality of `splitTorusRing` -/

section SplitTorusRingStructure

/-- `splitTorusRing R 0 ≃ₐ[R] R` via the unique empty-coordinate evaluation. -/
noncomputable def splitTorusRingZeroEquiv (R : Type u) [CommRing R] :
    splitTorusRing R 0 ≃ₐ[R] R := by
  let fwd : splitTorusRing R 0 →ₐ[R] R :=
    ((TauCeti.SplitTorus.pointsMulEquiv (R := R) (A := R)).symm Fin.elim0).ofConv
  let bwd : R →ₐ[R] splitTorusRing R 0 := Algebra.ofId R (splitTorusRing R 0)
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · ext
  · exact splitTorusAlgHom_ext fun i ↦ Fin.elim0 i

/-- `splitTorusRing R 1 ≃ₐ[R] LaurentPolynomial R`, sending `torusCoordUnit R 0` to `T 1`. -/
noncomputable def splitTorusRingOneEquivLaurent (R : Type u) [CommRing R] :
    splitTorusRing R 1 ≃ₐ[R] LaurentPolynomial R := by
  let uT : (LaurentPolynomial R)ˣ :=
    Units.mkOfMulEqOne (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1)) (by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])
  let fwd : splitTorusRing R 1 →ₐ[R] LaurentPolynomial R :=
    ((TauCeti.SplitTorus.pointsMulEquiv (R := R) (A := LaurentPolynomial R)).symm
      (fun _ : Fin 1 ↦ uT)).ofConv
  let bwd : LaurentPolynomial R →ₐ[R] splitTorusRing R 1 :=
    TauCeti.laurentEval (R := R) (torusCoordUnit R (0 : Fin 1))
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply TauCeti.laurentEvalEquiv.symm.injective
    apply Units.ext
    simp only [TauCeti.laurentEvalEquiv_symm_apply, AlgHom.comp_apply, AlgHom.id_apply,
      bwd, TauCeti.laurentEval_T_one]
    rw [coe_torusCoordUnit]
    exact TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single (fun _ : Fin 1 ↦ uT) 0
  · refine splitTorusAlgHom_ext fun i ↦ ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    have hfwd : fwd ((torusCoordUnit R (0 : Fin 1) : (splitTorusRing R 1)ˣ) : splitTorusRing R 1) =
        LaurentPolynomial.T 1 := by
      rw [coe_torusCoordUnit]
      exact TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single (fun _ : Fin 1 ↦ uT) 0
    rw [hfwd]
    exact TauCeti.laurentEval_T_one (R := R) (torusCoordUnit R (0 : Fin 1))

theorem splitTorusRingOneEquivLaurent_coord (R : Type u) [CommRing R] :
    splitTorusRingOneEquivLaurent R
        ((torusCoordUnit R (0 : Fin 1) : (splitTorusRing R 1)ˣ) : splitTorusRing R 1) =
      LaurentPolynomial.T 1 := by
  change ((TauCeti.SplitTorus.pointsMulEquiv (R := R) (A := LaurentPolynomial R)).symm
    (fun _ : Fin 1 ↦ Units.mkOfMulEqOne (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))
      (by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]))).ofConv
    ((torusCoordUnit R (0 : Fin 1) : (splitTorusRing R 1)ˣ) : splitTorusRing R 1) =
    LaurentPolynomial.T 1
  rw [coe_torusCoordUnit]
  exact TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single _ 0

@[simp]
theorem splitTorusRingOneEquivLaurent_symm_T_one (R : Type u) [CommRing R] :
    (splitTorusRingOneEquivLaurent R).symm (LaurentPolynomial.T 1) =
      ((torusCoordUnit R (0 : Fin 1) : (splitTorusRing R 1)ˣ) : splitTorusRing R 1) :=
  TauCeti.laurentEval_T_one (R := R) (torusCoordUnit R (0 : Fin 1))

/-- `splitTorusRing R (n + 1) ≃ₐ[R] LaurentPolynomial (splitTorusRing R n)`, splitting off the
last coordinate `Fin.last n` as the Laurent indeterminate `T 1`. -/
noncomputable def splitTorusRingSuccEquivLaurent (R : Type u) [CommRing R] (n : ℕ) :
    splitTorusRing R (n + 1) ≃ₐ[R] LaurentPolynomial (splitTorusRing R n) := by
  let Rn := splitTorusRing R n
  let L := LaurentPolynomial Rn
  let uT : Lˣ := Units.mkOfMulEqOne (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1)) (by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])
  let c : Fin (n + 1) → Lˣ := Fin.lastCases uT
    (fun j : Fin n ↦ Units.map (LaurentPolynomial.C : Rn →+* L).toMonoidHom (torusCoordUnit R j))
  let fwd : splitTorusRing R (n + 1) →ₐ[R] L :=
    ((TauCeti.SplitTorus.pointsMulEquiv (R := R) (A := L)).symm c).ofConv
  let incl : Rn →ₐ[R] splitTorusRing R (n + 1) :=
    ((TauCeti.SplitTorus.pointsMulEquiv (R := R) (A := splitTorusRing R (n + 1))).symm
      (fun j : Fin n ↦ torusCoordUnit R j.castSucc)).ofConv
  let : Algebra Rn (splitTorusRing R (n + 1)) := incl.toRingHom.toAlgebra
  have : IsScalarTower R Rn (splitTorusRing R (n + 1)) :=
    .of_algebraMap_eq fun r ↦ (incl.commutes r).symm
  let bwdRn : L →ₐ[Rn] splitTorusRing R (n + 1) :=
    TauCeti.laurentEval (R := Rn) (torusCoordUnit R (Fin.last n))
  let bwd : L →ₐ[R] splitTorusRing R (n + 1) := bwdRn.restrictScalars R
  have hcomp_incl : fwd.comp incl = (Algebra.ofId Rn L).restrictScalars R := by
    refine splitTorusAlgHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, coe_torusCoordUnit,
      TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single]
    change fwd (torusCoordUnit R j.castSucc : splitTorusRing R (n + 1)) =
      LaurentPolynomial.C (torusCoordUnit R j : Rn)
    rw [coe_torusCoordUnit, TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single]
    simp [c]
  have hC : ∀ a : Rn, fwd (bwd (LaurentPolynomial.C a)) = LaurentPolynomial.C a := fun a ↦ by
    have hb : bwd (LaurentPolynomial.C a) = incl a := by
      change bwdRn (algebraMap Rn L a) = incl a
      rw [bwdRn.commutes]; rfl
    rw [hb]
    exact congrFun (congrArg DFunLike.coe hcomp_incl) a
  have hT1 : fwd (bwd (LaurentPolynomial.T 1)) = LaurentPolynomial.T 1 := by
    have hb : bwd (LaurentPolynomial.T 1) =
        (torusCoordUnit R (Fin.last n) : splitTorusRing R (n + 1)) :=
      TauCeti.laurentEval_T_one (R := Rn) (torusCoordUnit R (Fin.last n))
    rw [hb, coe_torusCoordUnit, TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single]
    simp [c, uT]
  have hTn : ∀ k : ℕ, fwd (bwd (LaurentPolynomial.T (k : ℤ))) = LaurentPolynomial.T (k : ℤ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Nat.cast_succ, LaurentPolynomial.T_add, map_mul, map_mul, ihk, hT1]
  have hTm : ∀ m : ℤ, fwd (bwd (LaurentPolynomial.T m)) = LaurentPolynomial.T m := by
    intro m
    cases m with
    | ofNat k => exact hTn k
    | negSucc k =>
      have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
      rw [hneg]
      have hmul : fwd (bwd (LaurentPolynomial.T ((k + 1 : ℕ) : ℤ))) *
          fwd (bwd (LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ)))) = 1 := by
        rw [← map_mul, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
          LaurentPolynomial.T_zero, map_one, map_one]
      rw [hTn (k + 1)] at hmul
      calc fwd (bwd (LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ))))
          = LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ)) *
              (LaurentPolynomial.T ((k + 1 : ℕ) : ℤ) *
                fwd (bwd (LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ))))) := by
              rw [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
                LaurentPolynomial.T_zero, one_mul]
        _ = LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ)) := by rw [hmul, mul_one]
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext; intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at ihp ihq ⊢
      rw [ihp, ihq]
    | C_mul_T m a =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul, hC, hTm]
  · refine splitTorusAlgHom_ext fun i ↦ ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hfwd : fwd (torusCoordUnit R (Fin.last n) : splitTorusRing R (n + 1)) =
          LaurentPolynomial.T 1 := by
        rw [coe_torusCoordUnit, TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single]
        simp [c, uT]
      rw [hfwd]
      exact TauCeti.laurentEval_T_one (R := Rn) (torusCoordUnit R (Fin.last n))
    · have hfwd : fwd (torusCoordUnit R j.castSucc : splitTorusRing R (n + 1)) =
          LaurentPolynomial.C (torusCoordUnit R j : Rn) := by
        rw [coe_torusCoordUnit, TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single]
        simp [c]
      rw [hfwd]
      change bwdRn (algebraMap Rn L (torusCoordUnit R j : Rn)) = _
      rw [bwdRn.commutes]
      change incl (torusCoordUnit R j : Rn) = _
      rw [coe_torusCoordUnit, TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single]

theorem splitTorusRingSuccEquivLaurent_last (R : Type u) [CommRing R] (n : ℕ) :
    splitTorusRingSuccEquivLaurent R n
        ((torusCoordUnit R (Fin.last n) : (splitTorusRing R (n + 1))ˣ) : splitTorusRing R (n + 1)) =
      LaurentPolynomial.T 1 := by
  change ((TauCeti.SplitTorus.pointsMulEquiv (R := R)
    (A := LaurentPolynomial (splitTorusRing R n))).symm _).ofConv
    ((torusCoordUnit R (Fin.last n) : (splitTorusRing R (n + 1))ˣ) : splitTorusRing R (n + 1)) = _
  rw [coe_torusCoordUnit, TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single]
  simp

theorem splitTorusRingSuccEquivLaurent_castSucc (R : Type u) [CommRing R] (n : ℕ) (j : Fin n) :
    splitTorusRingSuccEquivLaurent R n
        ((torusCoordUnit R j.castSucc : (splitTorusRing R (n + 1))ˣ) : splitTorusRing R (n + 1)) =
      LaurentPolynomial.C ((torusCoordUnit R j : (splitTorusRing R n)ˣ) : splitTorusRing R n) := by
  change ((TauCeti.SplitTorus.pointsMulEquiv (R := R)
    (A := LaurentPolynomial (splitTorusRing R n))).symm _).ofConv
    ((torusCoordUnit R j.castSucc : (splitTorusRing R (n + 1))ˣ) : splitTorusRing R (n + 1)) = _
  rw [coe_torusCoordUnit, TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single]
  simp

theorem isDomain_laurentPolynomial {R : Type u} [CommRing R] [IsDomain R] :
    IsDomain (LaurentPolynomial R) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (R := R[X])
    (M := Submonoid.powers (Polynomial.X : R[X])) (S := LaurentPolynomial R)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero (R := R))))

theorem isIntegrallyClosed_laurentPolynomial {R : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] :
    IsIntegrallyClosed (LaurentPolynomial R) := by
  have : IsDomain (LaurentPolynomial R) := isDomain_laurentPolynomial
  exact isIntegrallyClosed_of_isLocalization (LaurentPolynomial R)
    (Submonoid.powers (Polynomial.X : R[X]))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero (R := R))))

/-- For any domain `R` and `n : ℕ`, `splitTorusRing R n` is an integral domain. -/
theorem isDomain_splitTorusRing {R : Type u} [CommRing R] [IsDomain R] (n : ℕ) :
    IsDomain (splitTorusRing R n) := by
  induction n with
  | zero => exact (splitTorusRingZeroEquiv R).toMulEquiv.isDomain R
  | succ n ih =>
    have : IsDomain (LaurentPolynomial (splitTorusRing R n)) := isDomain_laurentPolynomial
    exact (splitTorusRingSuccEquivLaurent R n).toMulEquiv.isDomain
      (LaurentPolynomial (splitTorusRing R n))

/-- For any integrally closed domain `R` and `n : ℕ`, `splitTorusRing R n` is integrally closed. -/
theorem isIntegrallyClosed_splitTorusRing {R : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (n : ℕ) :
    IsIntegrallyClosed (splitTorusRing R n) := by
  induction n with
  | zero => exact IsIntegrallyClosed.of_equiv (splitTorusRingZeroEquiv R).symm.toRingEquiv
  | succ n ih =>
    have : IsDomain (splitTorusRing R n) := isDomain_splitTorusRing n
    have : IsIntegrallyClosed (LaurentPolynomial (splitTorusRing R n)) :=
      isIntegrallyClosed_laurentPolynomial
    exact IsIntegrallyClosed.of_equiv (splitTorusRingSuccEquivLaurent R n).symm.toRingEquiv

end SplitTorusRingStructure

/-! ### 2. Idempotent Passage to a Connected Normal Finite Étale Domain -/

section NormalDomainFactor

/-- Precomposing a codimension-one tamely ramified morphism with an open immersion preserves
codimension-one tame ramification. -/
theorem isTamelyRamifiedInCodimOne_comp_of_isOpenImmersion {X Y Y' : Scheme.{u}} {U : X.Opens}
    (ι : Y' ⟶ Y) [IsOpenImmersion ι] (g : Y ⟶ U.toScheme)
    (hg : g.IsTamelyRamifiedInCodimOne) :
    (ι ≫ g).IsTamelyRamifiedInCodimOne := by
  rw [Scheme.Hom.isTamelyRamifiedInCodimOne_def] at hg ⊢
  intro ξ hξ y' hy'
  have hspec : (g ≫ U.ι) (ι y') ⤳ (ξ : X) := by
    simpa only [Category.assoc, Scheme.Hom.comp_apply] using hy'
  have hg' := hg ξ hξ (ι y') hspec
  let : Algebra (X.presheaf.stalk ξ) (Y.residueField (ι y')) :=
    (X.presheaf.stalkSpecializes hspec ≫ X.residue ((g ≫ U.ι) (ι y')) ≫
      (g ≫ U.ι).residueFieldMap (ι y')).hom.toAlgebra
  let : Algebra (X.presheaf.stalk ξ) (Y'.residueField y') :=
    (X.presheaf.stalkSpecializes hy' ≫ X.residue (((ι ≫ g) ≫ U.ι) y') ≫
      ((ι ≫ g) ≫ U.ι).residueFieldMap y').hom.toAlgebra
  have hcomp :
      (X.presheaf.stalkSpecializes hspec ≫ X.residue _ ≫
          (g ≫ U.ι).residueFieldMap (ι y')) ≫ ι.residueFieldMap y' =
        X.presheaf.stalkSpecializes hy' ≫ X.residue _ ≫
          ((ι ≫ g) ≫ U.ι).residueFieldMap y' := by
    simp only [Category.assoc, ← Scheme.residueFieldMap_comp]
    rfl
  let eqv : Y.residueField (ι y') ≃ₐ[X.presheaf.stalk ξ] Y'.residueField y' :=
    AlgEquiv.ofRingEquiv (f := (asIso (ι.residueFieldMap y')).commRingCatIsoToRingEquiv)
      fun a ↦ ConcreteCategory.congr_hom hcomp a
  exact (isTamelyRamifiedWRT_iff_of_algEquiv eqv).mp hg'

/-- Precomposing a tame finite étale covering with a finite open immersion (e.g. a clopen
connected component) yields a tame finite étale covering. -/
theorem isTameFiniteEtaleCover_comp_of_isOpenImmersion {Y' Y X : Scheme.{u}}
    (ι : Y' ⟶ Y) [IsOpenImmersion ι] [IsFinite ι] {f : Y ⟶ X}
    (hf : IsTameFiniteEtaleCover f) :
    IsTameFiniteEtaleCover (ι ≫ f) := by
  rw [isTameFiniteEtaleCover_iff] at hf ⊢
  rcases hf with ⟨hfin, het, htame⟩
  refine ⟨inferInstance, inferInstance, fun Cbar U c hbd ↦ ?_⟩
  let pbMap : Limits.pullback (ι ≫ f) c ⟶ Limits.pullback f c :=
    Limits.pullback.map (ι ≫ f) c f c ι (𝟙 U.toScheme) (𝟙 X) (by simp) (by simp)
  let pbIso : Limits.pullback (ι ≫ f) c ≅ Limits.pullback ι (Limits.pullback.fst f c) :=
    (Limits.pullbackRightPullbackFstIso f c ι).symm
  have hpb_open : IsOpenImmersion pbMap := by
    have hcomp : pbIso.hom ≫ Limits.pullback.snd ι (Limits.pullback.fst f c) = pbMap := by
      apply Limits.pullback.hom_ext
      · simp [pbIso, pbMap]
      · simp [pbIso, pbMap]
    rw [← hcomp]
    infer_instance
  have hsnd : pbMap ≫ Limits.pullback.snd f c = Limits.pullback.snd (ι ≫ f) c := by
    simp [pbMap]
  rw [← hsnd]
  exact isTamelyRamifiedInCodimOne_comp_of_isOpenImmersion pbMap _ (htame Cbar U c hbd)

/-- For any surjective finite étale tame covering `f : Y ⟶ Spec R` over an integrally closed
domain `R`, there exists a finite separable field extension `F` of `FractionRing R` such that
`B₀ := integralClosure R F` is finite étale over `R`, `Spec B₀` embeds as a clopen subscheme
`ι : Spec B₀ ⟶ Y`, and `ι ≫ f = Spec.map (algebraMap R B₀)` is a surjective tame finite étale
covering. -/
theorem exists_normal_domain_factor_of_isTameFiniteEtaleCover {R : Type u} [CommRing R]
    [IsDomain R] [IsIntegrallyClosed R] {Y : Scheme.{u}} {f : Y ⟶ Spec (.of R)}
    (hf : IsTameFiniteEtaleCover f) [Surjective f] :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra R F) (_ : Algebra (FractionRing R) F)
      (_ : IsScalarTower R (FractionRing R) F) (_ : FiniteDimensional (FractionRing R) F)
      (_ : Algebra.IsSeparable (FractionRing R) F)
      (_ : Module.Finite R (integralClosure R F)) (_ : Algebra.Etale R (integralClosure R F))
      (ι : Spec (.of (integralClosure R F)) ⟶ Y),
      ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (integralClosure R F))) ∧
        IsTameFiniteEtaleCover
          (Spec.map (CommRingCat.ofHom (algebraMap R (integralClosure R F)))) ∧
        Surjective (Spec.map (CommRingCat.ofHom (algebraMap R (integralClosure R F)))) := by
  have hfin : IsFinite f := ((isTameFiniteEtaleCover_iff f).mp hf).1
  have het : Etale f := ((isTameFiniteEtaleCover_iff f).mp hf).2.1
  have haff : IsAffine Y := isAffine_of_isAffineHom f
  let B : Type u := Γ(Y, ⊤)
  let eY : Y ≅ Spec (.of B) := Y.isoSpec
  let φ : R →+* B := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  let : Algebra R B := φ.toAlgebra
  have hSpec_eq : eY.inv ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [Iso.inv_comp_eq]
    have h1 : eY.hom ≫ Spec.map f.appTop = f ≫ (Spec (.of R)).isoSpec.hom :=
      Scheme.isoSpec_hom_naturality f
    have h2 : (Spec (.of R)).isoSpec.hom ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv =
        𝟙 (Spec (.of R)) := by
      rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
    calc f = f ≫ 𝟙 (Spec (.of R)) := (Category.comp_id f).symm
      _ = f ≫ (Spec (.of R)).isoSpec.hom ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv := by rw [h2]
      _ = (eY.hom ≫ Spec.map f.appTop) ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
          rw [← Category.assoc, ← h1]
      _ = eY.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) := by
          rw [Category.assoc, ← Spec.map_comp]
  have hSpec_tame : IsTameFiniteEtaleCover (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
    rw [← hSpec_eq]
    exact (isTameFiniteEtaleCover_comp_iso_iff eY.symm f).mpr hf
  have hSpec_surj : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
    rw [← hSpec_eq]; infer_instance
  have hB_fin : Module.Finite R B := by
    have hfin' : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
      ((isTameFiniteEtaleCover_iff _).mp hSpec_tame).1
    rw [IsFinite.SpecMap_iff] at hfin'
    exact hfin'
  have hB_et : Algebra.Etale R B := by
    have het' : Etale (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
      ((isTameFiniteEtaleCover_iff _).mp hSpec_tame).2.1
    rw [HasRingHomProperty.Spec_iff (P := @Etale)] at het'
    exact het'
  let K := FractionRing R
  have hKB_nontriv : Nontrivial (K ⊗[R] B) := by
    have hinj : Function.Injective (algebraMap R B) := by
      have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R B)) := hSpec_surj.1
      rw [injective_iff_map_eq_zero]
      intro r hr
      by_contra hr0
      obtain ⟨q, hq⟩ := hsurj ⟨⊥, Ideal.isPrime_bot⟩
      have hmem : r ∈ (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R).asIdeal := by
        rw [← hq]
        change algebraMap R B r ∈ q.asIdeal
        rw [hr]; exact q.asIdeal.zero_mem
      exact hr0 (Ideal.mem_bot.mp hmem)
    have hflat : Module.Flat R B := inferInstance
    have hinjK : Function.Injective (Algebra.TensorProduct.includeLeft : K →ₐ[R] K ⊗[R] B) := by
      have h1 := Module.Flat.lTensor_preserves_injective_linearMap
        (M := K) (Algebra.linearMap R B) hinj
      intro x y hxy
      have h2 := h1 (show (LinearMap.lTensor K (Algebra.linearMap R B)) (x ⊗ₜ 1) =
          (LinearMap.lTensor K (Algebra.linearMap R B)) (y ⊗ₜ 1) by
        simpa [Algebra.TensorProduct.includeLeft_apply] using hxy)
      have h3 := congrArg (TensorProduct.rid R K) h2
      simpa using h3
    exact Function.Injective.nontrivial hinjK
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (K ⊗[R] B)
  let F : Type u := (K ⊗[R] B) ⧸ 𝔪
  let : Field F := Ideal.Quotient.field 𝔪
  let χ : K ⊗[R] B →ₐ[K] F := Ideal.Quotient.mkₐ K 𝔪
  have hχ_surj : Function.Surjective χ := Ideal.Quotient.mk_surjective
  have : Algebra.FormallyEtale K (K ⊗[R] B) := inferInstance
  have : Algebra.EssFiniteType K (K ⊗[R] B) := inferInstance
  have : Algebra.IsSeparable K F := inferInstance
  have : FiniteDimensional K F := Module.Finite.of_surjective χ.toLinearMap hχ_surj
  have : IsIntegrallyClosedIn R K := (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp ‹_›
  have hB₀_et : Algebra.Etale R (integralClosure R F) :=
    AlgHom.etale_integralClosure_of_surjective χ hχ_surj
  have hB₀_eq : integralClosure R F =
      ((χ.restrictScalars R).comp Algebra.TensorProduct.includeRight).range :=
    AlgHom.integralClosure_eq_range_of_surjective χ hχ_surj
  let ψ : B →ₐ[R] F := (χ.restrictScalars R).comp Algebra.TensorProduct.includeRight
  let ψ₀ : B →ₐ[R] integralClosure R F :=
    (Subalgebra.equivOfEq _ _ hB₀_eq.symm).toAlgHom.comp ψ.rangeRestrict
  have hψ₀_surj : Function.Surjective ψ₀ :=
    (Subalgebra.equivOfEq _ _ hB₀_eq.symm).surjective.comp ψ.rangeRestrict_surjective
  have hB₀_fin : Module.Finite R (integralClosure R F) :=
    Module.Finite.of_surjective ψ₀.toLinearMap hψ₀_surj
  have hker_idem : ∃ e : B, IsIdempotentElem e ∧ RingHom.ker ψ₀.toRingHom = Ideal.span {e} := by
    have hinj : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[R] K ⊗[R] B) :=
      Algebra.TensorProduct.includeRight_injective (isIntegrallyClosedIn_iff.mp ‹_›).1
    obtain ⟨e₀, he₀, hker⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (RingHom.ker χ)
    have heint : _root_.IsIntegral R (1 - e₀) :=
      ⟨X ^ 2 - X, monic_X_pow_sub (degree_X_le.trans_lt (by norm_num)),
        by simp [pow_two, he₀.one_sub.eq]⟩
    obtain ⟨e, he⟩ := heint.exists_includeRight_eq
    have he' : IsIdempotentElem e :=
      isIdempotentElem_iff.mpr <| hinj <| by rw [map_mul, he, he₀.one_sub.eq]
    have h1e : Algebra.TensorProduct.includeRight (1 - e) = e₀ := by
      rw [map_sub, he, map_one, sub_sub_cancel]
    refine ⟨1 - e, he'.one_sub, ?_⟩
    ext b
    have hmem_iff : b ∈ RingHom.ker ψ₀.toRingHom ↔ b ∈ RingHom.ker ψ.toRingHom := by
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ₀, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, Subalgebra.equivOfEq_apply, Subtype.ext_iff, ZeroMemClass.coe_zero]
      rfl
    rw [hmem_iff, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change (χ.restrictScalars R) (Algebra.TensorProduct.includeRight b) = 0 ↔
      b ∈ Ideal.span {1 - e}
    rw [AlgHom.restrictScalars_apply, ← RingHom.mem_ker, hker,
      Ideal.mem_span_singleton', Ideal.mem_span_singleton']
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨b, hinj ?_⟩
      rw [map_mul, h1e, ← hw, mul_assoc, he₀.eq]
    · rintro ⟨w, rfl⟩
      exact ⟨Algebra.TensorProduct.includeRight w, by rw [← h1e, map_mul]⟩
  have hψ₀_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ₀.toRingHom)) :=
    (isOpenImmersion_SpecMap_iff_of_surjective (CommRingCat.ofHom ψ₀.toRingHom) hψ₀_surj).mpr
      hker_idem
  have hψ₀_fin : IsFinite (Spec.map (CommRingCat.ofHom ψ₀.toRingHom)) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.Finite.of_surjective ψ₀.toRingHom hψ₀_surj
  have hcomp_alg : Spec.map (CommRingCat.ofHom ψ₀.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R B)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (integralClosure R F))) := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext r
    exact congrArg Subtype.val (ψ₀.commutes r)
  have hB₀_tame : IsTameFiniteEtaleCover
      (Spec.map (CommRingCat.ofHom (algebraMap R (integralClosure R F)))) := by
    rw [← hcomp_alg]
    exact isTameFiniteEtaleCover_comp_of_isOpenImmersion _ hSpec_tame
  have hB₀_surj : Surjective
      (Spec.map (CommRingCat.ofHom (algebraMap R (integralClosure R F)))) := by
    have hinj : Function.Injective (algebraMap R (integralClosure R F)) := fun x y hxy ↦
      IsFractionRing.injective R K
        ((algebraMap K F).injective (by
          have := congrArg Subtype.val hxy
          simpa [IsScalarTower.algebraMap_apply R K F] using this))
    have : FaithfulSMul R (integralClosure R F) :=
      (faithfulSMul_iff_algebraMap_injective R (integralClosure R F)).mpr hinj
    exact ⟨Algebra.IsIntegral.comap_surjective R (integralClosure R F)⟩
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hB₀_fin, hB₀_et, Spec.map (CommRingCat.ofHom ψ₀.toRingHom) ≫ eY.inv,
    ?_, hB₀_tame, hB₀_surj⟩
  rw [Category.assoc, hSpec_eq, hcomp_alg]

end NormalDomainFactor

end AlgebraicGeometry.FiniteEtale
