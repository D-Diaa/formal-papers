module

public import PaperLib.AlgebraicGeometry.UnitaryPELShimuraModuli.SimplePELDatum
public import PaperLib.AlgebraicGeometry.ShimuraVarieties.DeligneAxioms
public import PaperLib.LinearAlgebra.HodgeStructure.DeligneTorus
public import PaperLib.Analysis.SeveralComplexVariables.ComplexSphere
public import PaperLib.NumberTheory.ModularForms.UnitaryGroup
public import PaperLib.AlgebraicGeometry.ShimuraVarieties.ReflexField
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Geometry.Hodge.InternalHom.Basic
import TauCeti.Geometry.Hodge.WeightOne.Polarization
import TauCeti.Geometry.Symplectic.Complex.Complexification
import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Hodge Structures, Symmetric Domains, and Reflex Fields of Unitary PEL Shimura Data

Hodge-theoretic, archimedean, anisotropic, and arithmetic reflex-field foundations for simple
unitary PEL Shimura data of Kottwitz–Harris–Taylor (KHT) type over a CM field `F` in
`namespace UnitaryPELShimura`, proven from standard Lean axioms.

## Main declarations

* `UnitaryPELShimura.pelComplexJ`, `UnitaryPELShimura.pelComplexConjugation`,
  `UnitaryPELShimura.pelLatticeRatMap`, `UnitaryPELShimura.pelLatticeComplexMap`,
  `UnitaryPELShimura.pelLeftMulComplex`, `UnitaryPELShimura.pelComplexDeligneRep`.
* `UnitaryPELShimura.pelHodgeStructureOn`, `UnitaryPELShimura.pelLatticeHodgeStructure`,
  `UnitaryPELShimura.pelIntegralForm`, `UnitaryPELShimura.pelPolarization`,
  `UnitaryPELShimura.pelBLinearLieSubalgebra`,
  `UnitaryPELShimura.pel_bLinear_isDeligneLieSubalgebra`.
* `UnitaryPELShimura.IsKhtSignature`, `UnitaryPELShimura.posSimilitudeUnitary`,
  `UnitaryPELShimura.posSimilitudeActBall`, `UnitaryPELShimura.stabilizerUOneBaseUnitBallPtEquiv`,
  `UnitaryPELShimura.no_nonzero_nilpotent_end_of_division`.
* `UnitaryPELShimura.pelReflexChar`, `UnitaryPELShimura.pelReflexField`,
  `UnitaryPELShimura.pelReflexField_eq_fieldRange_of_kht_quad`,
  `UnitaryPELShimura.pelReflexField_eq_bot_of_n_eq_two_d_eq_one`.
-/

public section
namespace UnitaryPELShimura
open TauCeti.Hodge Complex IsBaseChange PaperLib.SeveralComplexVariables
open scoped Matrix TensorProduct
universe u v w

/-! ## Section 1: Hodge Structure and Deligne Axioms (SV1)–(SV3) -/
section PelComplexBasic
/-- Complex-linear extension `J_ℂ` of `J : End_ℝ(ℝ ⊗[ℚ] V)` to `ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)`. -/
@[expose] noncomputable def pelComplexJ {V : Type w} [AddCommGroup V] [Module ℚ V]
    (J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)) :
    (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) →ₗ[ℂ] (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) := J.baseChange ℂ
/-- Definitional unfolding of `pelComplexJ`. -/
theorem pelComplexJ_def {V : Type w} [AddCommGroup V] [Module ℚ V]
    (J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)) : pelComplexJ J = J.baseChange ℂ := rfl
/-- Action of `pelComplexJ J` on pure tensors. -/
@[simp, grind =] theorem pelComplexJ_tmul {V : Type w} [AddCommGroup V] [Module ℚ V]
    (J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)) (c : ℂ) (x : ℝ ⊗[ℚ] V) :
    pelComplexJ J (c ⊗ₜ[ℝ] x) = c ⊗ₜ[ℝ] J x := rfl
/-- Complexified identity `J_ℂ^2 = -id` from `J^2 = -id`. -/
theorem pelComplexJ_comp_self {V : Type w} [AddCommGroup V] [Module ℚ V]
    {J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)} (hJsq : J.comp J = -LinearMap.id) :
    (pelComplexJ J).comp (pelComplexJ J) = -LinearMap.id := by
  apply LinearMap.ext; intro w; induction w using TensorProduct.inductionOn with
  | tmul _ x =>
    have h : J (J x) = -x := by simpa using LinearMap.congr_fun hJsq x
    simp [pelComplexJ_tmul, h, TensorProduct.tmul_neg]
  | add _ _ hx hy => simp only [LinearMap.comp_apply, map_add, LinearMap.neg_apply,
      LinearMap.id_apply] at hx hy ⊢; rw [hx, hy]
/-- Direct-sum decomposition of `ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)` into `±i`-eigenspaces of `pelComplexJ J`. -/
theorem isCompl_eigenspace_pelComplexJ {V : Type w} [AddCommGroup V] [Module ℚ V]
    {J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)} (hJsq : J.comp J = -LinearMap.id) :
    IsCompl (Module.End.eigenspace (pelComplexJ J) Complex.I)
      (Module.End.eigenspace (pelComplexJ J) (-Complex.I)) :=
  _root_.TauCeti.AlmostComplexStructure.isCompl_eigenspace_baseChange_I_neg_I ⟨J, hJsq⟩
/-- Canonical complex conjugation on `ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)`. -/
@[expose] noncomputable def pelComplexConjugation (V : Type w) [AddCommGroup V] [Module ℚ V] :
    Conjugation (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) := complexificationConjugation (ℝ ⊗[ℚ] V)
/-- Definitional unfolding of `pelComplexConjugation`. -/
theorem pelComplexConjugation_def (V : Type w) [AddCommGroup V] [Module ℚ V] :
    pelComplexConjugation V = complexificationConjugation (ℝ ⊗[ℚ] V) := rfl
/-- Action of `pelComplexConjugation V` on pure tensors. -/
@[simp, grind =] theorem pelComplexConjugation_toEquiv_tmul {V : Type w} [AddCommGroup V]
    [Module ℚ V] (c : ℂ) (x : ℝ ⊗[ℚ] V) : (pelComplexConjugation V).toEquiv (c ⊗ₜ[ℝ] x) =
      starRingEnd ℂ c ⊗ₜ[ℝ] x := complexificationConjugation_toEquiv_tmul (ℝ ⊗[ℚ] V) c x
/-- Commutation of complex conjugation with `pelComplexJ J`. -/
theorem pelComplexConjugation_comm_pelComplexJ {V : Type w} [AddCommGroup V] [Module ℚ V]
    (J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V)) (w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :
    (pelComplexConjugation V).toEquiv (pelComplexJ J w) =
      pelComplexJ J ((pelComplexConjugation V).toEquiv w) := by
  simp only [pelComplexConjugation_def, complexificationConjugation_toEquiv_apply, pelComplexJ_def]
  exact _root_.TauCeti.tmulConj_baseChange J w
end PelComplexBasic

section LatticeMap
variable (V : Type w) [AddCommGroup V] [Module ℚ V]
/-- Finite `ℚ`-basis of `V` given `[Module.Finite ℚ V]`. -/
noncomputable def pelBasis (hfin : Module.Finite ℚ V) :
    Module.Basis (Fin (Module.finrank ℚ V)) ℚ V :=
  have : Module.Free ℚ V := Module.Free.of_divisionRing ℚ V; Module.finBasis ℚ V
/-- Rational inclusion from `Fin (Module.finrank ℚ V) → ℤ` into `V`. -/
noncomputable def pelLatticeRatMap (hfin : Module.Finite ℚ V) :
    (Fin (Module.finrank ℚ V) → ℤ) →ₗ[ℤ] V :=
  ((pelBasis V hfin).equivFun.symm.toLinearMap.restrictScalars ℤ).comp
    ((Algebra.linearMap ℤ ℚ).compLeft (Fin (Module.finrank ℚ V)))
/-- Expansion of `pelLatticeRatMap` on `pelBasis`. -/
theorem pelLatticeRatMap_apply (hfin : Module.Finite ℚ V) (c : Fin (Module.finrank ℚ V) → ℤ) :
    pelLatticeRatMap V hfin c = ∑ i, (c i : ℚ) • pelBasis V hfin i := by
  rw [pelLatticeRatMap]; simp [Module.Basis.equivFun_symm_apply]
/-- `pelLatticeRatMap` witnesses `V` as the `ℚ`-base change of `ℤⁿ`. -/
theorem pelLatticeRatMap_isBaseChange (hfin : Module.Finite ℚ V) :
    IsBaseChange ℚ (pelLatticeRatMap V hfin) := by
  rw [pelLatticeRatMap]; exact (IsBaseChange.finitePow (Fin (Module.finrank ℚ V))
    (IsBaseChange.linearMap ℤ ℚ)).comp (IsBaseChange.ofEquiv (pelBasis V hfin).equivFun.symm)
/-- Injectivity of `pelLatticeRatMap`. -/
theorem pelLatticeRatMap_injective (hfin : Module.Finite ℚ V) :
    Function.Injective (pelLatticeRatMap V hfin) := fun _ _ hc ↦ by
  rw [pelLatticeRatMap] at hc; ext i
  exact Int.cast_injective (congrFun ((pelBasis V hfin).equivFun.symm.injective hc) i)
/-- Integral lattice inclusion `(Fin (Module.finrank ℚ V) → ℤ) →ₗ[ℤ] ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)`. -/
noncomputable def pelLatticeComplexMap (hfin : Module.Finite ℚ V) :
    (Fin (Module.finrank ℚ V) → ℤ) →ₗ[ℤ] (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :=
  ((TensorProduct.mk ℝ ℂ (ℝ ⊗[ℚ] V) 1).restrictScalars ℤ).comp
    (((TensorProduct.mk ℚ ℝ V 1).restrictScalars ℤ).comp (pelLatticeRatMap V hfin))
/-- Evaluation of `pelLatticeComplexMap` via `pelLatticeRatMap`. -/
@[simp, grind =] theorem pelLatticeComplexMap_apply (hfin : Module.Finite ℚ V)
    (c : Fin (Module.finrank ℚ V) → ℤ) : pelLatticeComplexMap V hfin c =
      (1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] pelLatticeRatMap V hfin c) := by
  rw [pelLatticeComplexMap]; rfl
/-- `pelLatticeComplexMap` witnesses `ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)` as the `ℂ`-base change of `ℤⁿ`. -/
theorem pelLatticeComplexMap_isBaseChange (hfin : Module.Finite ℚ V) :
    IsBaseChange ℂ (pelLatticeComplexMap V hfin) := by
  let b := pelBasis V hfin; let bℂ := (b.baseChange ℝ).baseChange ℂ
  let e : (Fin (Module.finrank ℚ V) → ℤ) →ₗ[ℤ] (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :=
    (bℂ.equivFun.symm.toLinearMap.restrictScalars ℤ).comp
      ((Algebra.linearMap ℤ ℂ).compLeft (Fin (Module.finrank ℚ V)))
  suffices h : pelLatticeComplexMap V hfin = e from h ▸ ((IsBaseChange.finitePow
    (Fin (Module.finrank ℚ V)) (IsBaseChange.linearMap ℤ ℂ)).comp
    (IsBaseChange.ofEquiv bℂ.equivFun.symm))
  refine LinearMap.ext fun c ↦ ?_; rw [pelLatticeComplexMap_apply, pelLatticeRatMap_apply]
  simp only [e, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap, Module.Basis.equivFun_symm_apply, LinearMap.compLeft_apply,
    TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply,
    show (1 : ℝ) ⊗ₜ[ℚ] ((c i : ℚ) • b i) = ((c i : ℤ) : ℝ) • ((1 : ℝ) ⊗ₜ[ℚ] b i) by
      rw [← TensorProduct.smul_tmul (c i : ℚ), Algebra.smul_def, mul_one, eq_ratCast,
        Rat.cast_intCast, TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul ℂ ((c i : ℤ) : ℝ)]; simp [eq_intCast]
/-- Equality of `pelComplexConjugation` and the canonical lattice conjugation of
`pelLatticeComplexMap`. -/
theorem pelComplexConjugation_eq_latticeConjugation (hfin : Module.Finite ℚ V) :
    pelComplexConjugation V = latticeConjugation (pelLatticeComplexMap_isBaseChange V hfin) := by
  ext w; rw [latticeConjugation_toEquiv_apply]
  exact LinearMap.congr_fun (latticeConj_unique (pelLatticeComplexMap_isBaseChange V hfin)
    (pelComplexConjugation V).toEquiv.toLinearMap fun c ↦ by simp) w
private theorem latticeConj_pel_eq (hfin : Module.Finite ℚ V) :
    latticeConj (pelLatticeComplexMap_isBaseChange V hfin) =
      _root_.TauCeti.tmulConj (ℝ ⊗[ℚ] V) := by
  ext w; simpa [latticeConjugation_toEquiv_apply, pelComplexConjugation_def] using
    congrArg (fun ω : Conjugation _ ↦ ω.toEquiv w)
      (pelComplexConjugation_eq_latticeConjugation V hfin).symm
end LatticeMap

/-- Complexified left multiplication by `b : B` on `ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)`. -/
noncomputable def pelLeftMulComplex (B : Type v) (V : Type w) [Ring B]
    [AddCommGroup V] [Module B V] [Module ℚ V] (b : B) :
    (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) →ₗ[ℂ] (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :=
  ((leftMulRatEnd (V := V) b).baseChange ℝ).baseChange ℂ
/-- Action of `pelLeftMulComplex` on pure tensors. -/
@[simp, grind =] theorem pelLeftMulComplex_tmul {B : Type v} {V : Type w} [Ring B]
    [AddCommGroup V] [Module B V] [Module ℚ V] (b : B) (c : ℂ)
    (x : ℝ ⊗[ℚ] V) : pelLeftMulComplex B V b (c ⊗ₜ[ℝ] x) =
      c ⊗ₜ[ℝ] ((leftMulRatEnd (V := V) b).baseChange ℝ x) := by rw [pelLeftMulComplex]; rfl

section PelHodgeAndPolarization
variable (F : Type u) (B : Type v) {V : Type w} [Field F] [NumberField F]
variable [NumberField.IsCMField F] [Ring B] [StarRing B] [Algebra F B] [Algebra ℚ B]
variable [IsScalarTower ℚ F B] [Algebra.IsCentral F B] [IsSimpleRing B] [FiniteDimensional F B]
variable [AddCommGroup V] [Module B V] [Module ℚ V] [IsScalarTower ℚ B V]
variable (ψ : LinearMap.BilinForm ℚ V) (J : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V))
variable [hJ : IsPelComplexStruct F B ψ J]
/-- Complexified Deligne torus representation matching `(deligneHom F B ψ J z).baseChange ℂ`. -/
noncomputable def pelComplexDeligneRep :
    ℂˣ →* ((ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) ≃ₗ[ℂ] (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) where
  toFun z := LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] V) (ℝ ⊗[ℚ] V)
    (pelEquiv B ψ ℝ (deligneHom F B ψ J z))
  map_one' := LinearEquiv.ext fun w ↦ by
    rw [map_one, map_one]; induction w using TensorProduct.inductionOn with
    | tmul _ _ => rw [LinearEquiv.baseChange_tmul]; rfl | add _ _ hx hy => rw [map_add, hx, hy]; rfl
  map_mul' z₁ z₂ := LinearEquiv.ext fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul c x =>
      rw [map_mul, map_mul, LinearEquiv.baseChange_tmul]
      change c ⊗ₜ[ℝ] ((pelEquiv B ψ ℝ (deligneHom F B ψ J z₁))
        ((pelEquiv B ψ ℝ (deligneHom F B ψ J z₂)) x)) = _
      rw [← LinearEquiv.baseChange_tmul, ← LinearEquiv.baseChange_tmul]; rfl
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
/-- Definitional unfolding of `pelComplexDeligneRep`. -/
theorem pelComplexDeligneRep_def (z : ℂˣ) : pelComplexDeligneRep F B ψ J z =
    LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] V) (ℝ ⊗[ℚ] V)
      (pelEquiv B ψ ℝ (deligneHom F B ψ J z)) := by rw [pelComplexDeligneRep]; rfl
/-- Action of `pelComplexDeligneRep` on pure tensors. -/
@[simp, grind =] theorem pelComplexDeligneRep_tmul (z : ℂˣ) (c : ℂ) (x : ℝ ⊗[ℚ] V) :
    pelComplexDeligneRep F B ψ J z (c ⊗ₜ[ℝ] x) =
      c ⊗ₜ[ℝ] ((z : ℂ).re • x + (z : ℂ).im • J x) := by
  simp [pelComplexDeligneRep_def, LinearEquiv.baseChange_tmul, pelEquiv_deligneHom]
/-- Expansion of `pelComplexDeligneRep` in terms of `pelComplexJ J`. -/
theorem pelComplexDeligneRep_apply_vec (z : ℂˣ) (w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :
    pelComplexDeligneRep F B ψ J z w =
      ((z : ℂ).re : ℂ) • w + ((z : ℂ).im : ℂ) • pelComplexJ J w := by
  induction w using TensorProduct.inductionOn with
  | tmul _ _ => rw [pelComplexDeligneRep_tmul, TensorProduct.tmul_add, pelComplexJ_tmul,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul]; rfl
  | add _ _ hx hy => simp only [map_add, hx, hy, smul_add]; abel
/-- Action of `pelComplexDeligneRep` on the `+i`-eigenspace of `pelComplexJ J`. -/
theorem pelComplexDeligneRep_apply_of_mem_eigenspace_I (z : ℂˣ) {w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)}
    (hw : w ∈ Module.End.eigenspace (pelComplexJ J) Complex.I) :
    pelComplexDeligneRep F B ψ J z w = (z : ℂ) • w := by
  rw [pelComplexDeligneRep_apply_vec, Module.End.mem_eigenspace_iff.mp hw, smul_smul, ← add_smul]
  exact congrArg (· • w) (Complex.re_add_im (z : ℂ))
/-- Action of `pelComplexDeligneRep` on the `-i`-eigenspace of `pelComplexJ J`. -/
theorem pelComplexDeligneRep_apply_of_mem_eigenspace_neg_I (z : ℂˣ) {w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)}
    (hw : w ∈ Module.End.eigenspace (pelComplexJ J) (-Complex.I)) :
    pelComplexDeligneRep F B ψ J z w = starRingEnd ℂ (z : ℂ) • w := by
  rw [pelComplexDeligneRep_apply_vec, Module.End.mem_eigenspace_iff.mp hw, smul_smul, ← add_smul]
  congr 1; apply Complex.ext <;> simp
/-- Equivariance of `pelComplexDeligneRep` with respect to complex conjugation. -/
theorem pelComplexDeligneRep_conj_equivariant (z : ℂˣ) (w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :
    (pelComplexConjugation V).toEquiv (pelComplexDeligneRep F B ψ J z w) =
      pelComplexDeligneRep F B ψ J z ((pelComplexConjugation V).toEquiv w) := by
  induction w using TensorProduct.inductionOn with
  | tmul _ _ => simp [pelComplexDeligneRep_tmul] | add _ _ hx hy => simp only [map_add, hx, hy]
private theorem eigenspace_I_le_dws : Module.End.eigenspace (pelComplexJ J) Complex.I ≤
    deligneWeightSpace (pelComplexDeligneRep F B ψ J) 1 (1 - 1) := fun _ hw ↦
  (mem_deligneWeightSpace_iff _ _ _ _).mpr fun z ↦ by
    rw [pelComplexDeligneRep_apply_of_mem_eigenspace_I F B ψ J z hw]; simp
private theorem eigenspace_neg_I_le_dws : Module.End.eigenspace (pelComplexJ J) (-Complex.I) ≤
    deligneWeightSpace (pelComplexDeligneRep F B ψ J) 0 (1 - 0) := fun _ hw ↦
  (mem_deligneWeightSpace_iff _ _ _ _).mpr fun z ↦ by
    rw [pelComplexDeligneRep_apply_of_mem_eigenspace_neg_I F B ψ J z hw]; simp
private theorem sup_dws_zero_one_eq_top :
    deligneWeightSpace (pelComplexDeligneRep F B ψ J) 1 (1 - 1) ⊔
      deligneWeightSpace (pelComplexDeligneRep F B ψ J) 0 (1 - 0) = ⊤ :=
  eq_top_iff.mpr <| (isCompl_eigenspace_pelComplexJ hJ.sq).sup_eq_top ▸
    sup_le_sup (eigenspace_I_le_dws F B ψ J) (eigenspace_neg_I_le_dws F B ψ J)
private theorem dws_eq_bot_of_ne_zero_one {p : ℤ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    deligneWeightSpace (pelComplexDeligneRep F B ψ J) p (1 - p) = ⊥ := by
  have hle : deligneWeightSpace (pelComplexDeligneRep F B ψ J) 1 (1 - 1) ⊔
      deligneWeightSpace (pelComplexDeligneRep F B ψ J) 0 (1 - 0) ≤
      ⨆ (q : ℤ) (_ : q ≠ p), deligneWeightSpace (pelComplexDeligneRep F B ψ J) q (1 - q) :=
    sup_le (le_iSup₂_of_le 1 hp1.symm le_rfl) (le_iSup₂_of_le 0 hp0.symm le_rfl)
  exact eq_bot_iff.mpr fun _ hx ↦ Disjoint.le_bot
    (iSupIndep_deligneWeightSpace_weight (pelComplexDeligneRep F B ψ J) 1 p)
    ⟨hx, hle (sup_dws_zero_one_eq_top F B ψ J ▸ Submodule.mem_top)⟩
/-- `pelComplexDeligneRep` satisfies the Deligne torus weight-1 Hodge representation axioms. -/
theorem isDeligneTorusHodgeRep_pelComplexDeligneRep :
    IsDeligneTorusHodgeRep (pelComplexConjugation V) 1 (pelComplexDeligneRep F B ψ J) :=
  ⟨pelComplexDeligneRep_conj_equivariant F B ψ J,
    ⟨0, fun _ _ ↦ dws_eq_bot_of_ne_zero_one F B ψ J (by omega) (by omega)⟩,
    eq_top_iff.mpr <| (sup_dws_zero_one_eq_top F B ψ J).symm ▸
      sup_le (le_iSup (fun p ↦ deligneWeightSpace (pelComplexDeligneRep F B ψ J) p (1 - p)) 1)
        (le_iSup (fun p ↦ deligneWeightSpace (pelComplexDeligneRep F B ψ J) p (1 - p)) 0)⟩
/-- Weight-`1` Hodge structure on `ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)` induced by `pelComplexDeligneRep`. -/
noncomputable def pelHodgeStructureOn :
    HodgeStructureOn (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) (pelComplexConjugation V) 1 :=
  HodgeStructureOn.ofDeligneTorusRep (isDeligneTorusHodgeRep_pelComplexDeligneRep F B ψ J)
/-- Definitional unfolding of `pelHodgeStructureOn`. -/
theorem pelHodgeStructureOn_def : pelHodgeStructureOn F B ψ J = HodgeStructureOn.ofDeligneTorusRep
    (isDeligneTorusHodgeRep_pelComplexDeligneRep F B ψ J) := by rw [pelHodgeStructureOn]
/-- Recovery of `pelComplexDeligneRep` from `pelHodgeStructureOn.deligneTorusRep`. -/
@[simp, grind =] theorem pelHodgeStructureOn_deligneTorusRep :
    (pelHodgeStructureOn F B ψ J).deligneTorusRep = pelComplexDeligneRep F B ψ J := by
  rw [pelHodgeStructureOn_def, HodgeStructureOn.deligneTorusRep_ofDeligneTorusRep]
private theorem eq_of_le_of_isCompl_disjoint {W : Type*} [AddCommGroup W] [Module ℂ W]
    {A B C D : Submodule ℂ W} (hAB : A ≤ B) (hCD : C ≤ D) (hc : IsCompl A C) (hd : Disjoint B D) :
    B = A := le_antisymm (fun x hx ↦ by
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ (Submodule.mem_top : x ∈ ⊤))
  have hz0 : z = 0 := (Submodule.mem_bot ℂ).mp
    (hd.le_bot ⟨by simpa [← hyz] using B.sub_mem hx (hAB hy), hCD hz⟩)
  simpa [← hyz, hz0] using hy) hAB
/-- Explicit Hodge pieces of `pelHodgeStructureOn` (`±i`-eigenspaces at `p = 1, 0`). -/
theorem pelHodgeStructureOn_piece (p : ℤ) : (pelHodgeStructureOn F B ψ J).piece p =
    if p = 1 then Module.End.eigenspace (pelComplexJ J) Complex.I
    else if p = 0 then Module.End.eigenspace (pelComplexJ J) (-Complex.I) else ⊥ := by
  rw [pelHodgeStructureOn_def, HodgeStructureOn.ofDeligneTorusRep_piece]
  have hind :=
    (iSupIndep_deligneWeightSpace_weight (pelComplexDeligneRep F B ψ J) 1).pairwiseDisjoint
  split_ifs with h1 h0
  · subst h1; exact eq_of_le_of_isCompl_disjoint (eigenspace_I_le_dws F B ψ J)
      (eigenspace_neg_I_le_dws F B ψ J) (isCompl_eigenspace_pelComplexJ hJ.sq) (hind (by decide))
  · subst h0; exact eq_of_le_of_isCompl_disjoint (eigenspace_neg_I_le_dws F B ψ J)
      (eigenspace_I_le_dws F B ψ J) (isCompl_eigenspace_pelComplexJ hJ.sq).symm (hind (by decide))
  · exact dws_eq_bot_of_ne_zero_one F B ψ J h0 h1
/-- Effectiveness of `pelHodgeStructureOn`. -/
theorem pelHodgeStructureOn_isEffective : (pelHodgeStructureOn F B ψ J).IsEffective := by
  rw [HodgeStructureOn.isEffective_iff, pelHodgeStructureOn_def,
    HodgeStructureOn.ofDeligneTorusRep_F, eq_top_iff, ← sup_dws_zero_one_eq_top F B ψ J]
  exact sup_le (le_iSup₂_of_le 1 (by decide) le_rfl) (le_iSup₂_of_le 0 (by decide) le_rfl)
/-- Upper bound `hodgeLevel ≤ 1` for `pelHodgeStructureOn`. -/
theorem pelHodgeStructureOn_hodgeLevel_le_one :
    (pelHodgeStructureOn F B ψ J).hodgeLevel ≤ 1 := by
  rw [HodgeStructureOn.hodgeLevel_le_iff]; intro p hp
  have hp' := pelHodgeStructureOn_piece F B ψ J p
  split_ifs at hp' with h1 h0 <;> [subst h1; subst h0; exact absurd hp' hp] <;> norm_num
/-- Exact Hodge level `hodgeLevel = 1` for `pelHodgeStructureOn`. -/
theorem pelHodgeStructureOn_hodgeLevel_eq_one : (pelHodgeStructureOn F B ψ J).hodgeLevel = 1 := by
  have hntV : Nontrivial V := hJ.nontrivial
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V); obtain ⟨y₀, hy₀⟩ : ∃ y₀ : V, ψ x₀ y₀ ≠ 0 := by
    by_contra h; push Not at h; exact hx₀ (hJ.symp.nondegenerate.1 x₀ h)
  have hntC : Nontrivial (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) := ⟨⟨1 ⊗ₜ[ℝ] (1 ⊗ₜ[ℚ] x₀), 0, fun h ↦ by
    have hv := congrArg (fun z ↦ ((ψ.baseChange ℝ).baseChange ℂ) z (1 ⊗ₜ[ℝ] (1 ⊗ₜ[ℚ] y₀))) h
    simp only [map_zero, LinearMap.zero_apply, LinearMap.BilinForm.baseChange_tmul,
      Algebra.smul_def, mul_one, Complex.coe_algebraMap, eq_ratCast] at hv
    exact hy₀ (Rat.cast_eq_zero.mp (Complex.ofReal_eq_zero.mp hv))⟩⟩
  exact (HodgeStructureOn.hodgeLevel_eq_one_iff_isEffective
    (pelHodgeStructureOn F B ψ J)).mpr (pelHodgeStructureOn_isEffective F B ψ J)
/-- Weil operator of `pelHodgeStructureOn` equals `pelComplexJ J`. -/
theorem pelHodgeStructureOn_weilOperator_eq_pelComplexJ :
    (pelHodgeStructureOn F B ψ J).weilOperator = pelComplexJ J := by
  apply LinearMap.ext; intro w; rw [← HodgeStructureOn.deligneTorusEnd_deligneUnitI,
    ← HodgeStructureOn.deligneTorusRep_apply, pelHodgeStructureOn_deligneTorusRep,
    pelComplexDeligneRep_apply_vec, coe_deligneUnitI]; simp
/-- Weight-`1` Hodge structure on `ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)` relative to `ℤⁿ`. -/
noncomputable def pelLatticeHodgeStructure :
    HodgeStructure (pelLatticeComplexMap_isBaseChange V hJ.finite_rat) 1 :=
  (pelHodgeStructureOn F B ψ J).comap (LinearEquiv.refl ℂ _) fun x ↦ by
    rw [LinearEquiv.refl_apply]; exact congrArg (fun ω : Conjugation _ ↦ ω.toEquiv x)
      (pelComplexConjugation_eq_latticeConjugation V hJ.finite_rat).symm
/-- Hodge pieces of `pelLatticeHodgeStructure` match `pelHodgeStructureOn`. -/
theorem pelLatticeHodgeStructure_piece (p : ℤ) : (pelLatticeHodgeStructure F B ψ J).piece p =
    (pelHodgeStructureOn F B ψ J).piece p := by
  rw [pelLatticeHodgeStructure, HodgeStructureOn.comap_piece]; rfl
/-- Effectiveness of `pelLatticeHodgeStructure`. -/
theorem pelLatticeHodgeStructure_isEffective : (pelLatticeHodgeStructure F B ψ J).IsEffective := by
  rw [HodgeStructureOn.isEffective_iff, pelLatticeHodgeStructure, HodgeStructureOn.comap_F,
    (HodgeStructureOn.isEffective_iff _).mp (pelHodgeStructureOn_isEffective F B ψ J)]; rfl
/-- Upper bound `hodgeLevel ≤ 1` for `pelLatticeHodgeStructure`. -/
theorem pelLatticeHodgeStructure_hodgeLevel_le_one :
    (pelLatticeHodgeStructure F B ψ J).hodgeLevel ≤ 1 := by
  rw [pelLatticeHodgeStructure, HodgeStructureOn.hodgeLevel_comap]
  exact pelHodgeStructureOn_hodgeLevel_le_one F B ψ J
/-- Weil operator of `pelLatticeHodgeStructure` equals `pelComplexJ J`. -/
theorem pelLatticeHodgeStructure_weilOperator :
    (pelLatticeHodgeStructure F B ψ J).weilOperator = pelComplexJ J := by
  rw [pelLatticeHodgeStructure, HodgeStructureOn.weilOperator_comap,
    pelHodgeStructureOn_weilOperator_eq_pelComplexJ]; apply LinearMap.ext; intro w; simp
/-- Common positive denominator clearing all entries of `ψ` on `pelBasis V hJ.finite_rat`. -/
noncomputable def pelFormDenom : ℕ := ∏ p : Fin (Module.finrank ℚ V) × Fin (Module.finrank ℚ V),
  (ψ (pelBasis V hJ.finite_rat p.1) (pelBasis V hJ.finite_rat p.2)).den
/-- Positivity of `pelFormDenom`. -/
theorem pelFormDenom_pos : 0 < pelFormDenom F B ψ J := Finset.prod_pos fun _ _ ↦ (ψ _ _).pos
/-- Cleared integral entry `-pelFormDenom * ψ(eᵢ, eⱼ) ∈ ℤ`. -/
noncomputable def pelIntegralEntry (i j : Fin (Module.finrank ℚ V)) : ℤ :=
  (-((pelFormDenom F B ψ J : ℤ) : ℚ) *
    ψ (pelBasis V hJ.finite_rat i) (pelBasis V hJ.finite_rat j)).num
private theorem pelIntegralEntry_cast_rat (i j : Fin (Module.finrank ℚ V)) :
    ((pelIntegralEntry F B ψ J i j : ℤ) : ℚ) = -((pelFormDenom F B ψ J : ℤ) : ℚ) *
      ψ (pelBasis V hJ.finite_rat i) (pelBasis V hJ.finite_rat j) := by
  let q := ψ (pelBasis V hJ.finite_rat i) (pelBasis V hJ.finite_rat j)
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun p : Fin (Module.finrank ℚ V) ×
    Fin (Module.finrank ℚ V) ↦ (ψ (pelBasis V hJ.finite_rat p.1)
      (pelBasis V hJ.finite_rat p.2)).den) (Finset.mem_univ (i, j))
  have hrat : -((pelFormDenom F B ψ J : ℤ) : ℚ) * q = ((-((k : ℤ) * q.num) : ℤ) : ℚ) := by
    rw [show ((pelFormDenom F B ψ J : ℤ) : ℚ) = (q.den : ℚ) * (k : ℚ) from by exact_mod_cast hk]
    conv_lhs => rhs; rw [← Rat.num_div_den q]
    rw [neg_mul, mul_assoc, mul_comm (k : ℚ), ← mul_assoc,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)]; push_cast; ring
  rw [pelIntegralEntry]; change ((-((pelFormDenom F B ψ J : ℤ) : ℚ) * q).num : ℚ) = _
  rw [hrat, Rat.num_intCast]
/-- Integral alternating form `-pelFormDenom * ψ` on `Fin (Module.finrank ℚ V) → ℤ`. -/
noncomputable def pelIntegralForm : LinearMap.BilinForm ℤ (Fin (Module.finrank ℚ V) → ℤ) :=
  LinearMap.mk₂ ℤ (fun c₁ c₂ ↦ ∑ i, ∑ j, c₁ i * c₂ j * pelIntegralEntry F B ψ J i j)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
/-- Coordinate evaluation formula for `pelIntegralForm`. -/
@[simp, grind =] theorem pelIntegralForm_apply (c₁ c₂ : Fin (Module.finrank ℚ V) → ℤ) :
    pelIntegralForm F B ψ J c₁ c₂ = ∑ i, ∑ j, c₁ i * c₂ j * pelIntegralEntry F B ψ J i j := by
  rw [pelIntegralForm]; rfl
/-- Compatibility of `pelIntegralForm` with `-pelFormDenom * ψ` over `ℚ`. -/
theorem pelIntegralForm_cast_rat (c₁ c₂ : Fin (Module.finrank ℚ V) → ℤ) :
    ((pelIntegralForm F B ψ J c₁ c₂ : ℤ) : ℚ) = -((pelFormDenom F B ψ J : ℤ) : ℚ) *
      ψ (pelLatticeRatMap V hJ.finite_rat c₁) (pelLatticeRatMap V hJ.finite_rat c₂) := by
  rw [pelIntegralForm_apply, pelLatticeRatMap_apply, pelLatticeRatMap_apply]
  simp only [Int.cast_sum, Int.cast_mul, pelIntegralEntry_cast_rat, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Skew-symmetry of `pelIntegralForm`. -/
theorem pelIntegralForm_skew (c₁ c₂ : Fin (Module.finrank ℚ V) → ℤ) :
    pelIntegralForm F B ψ J c₂ c₁ = -pelIntegralForm F B ψ J c₁ c₂ := by
  apply Int.cast_injective (α := ℚ); push_cast
  rw [pelIntegralForm_cast_rat, pelIntegralForm_cast_rat, altForm_skew_of_isPel B ψ]; ring
/-- Nondegeneracy of `pelIntegralForm` over `ℤ`. -/
theorem pelIntegralForm_nondegenerate : (pelIntegralForm F B ψ J).Nondegenerate := by
  have hsep : (pelIntegralForm F B ψ J).SeparatingLeft := fun c₁ hc₁ ↦ by
    have hcrat (c₂) : ψ (pelLatticeRatMap V hJ.finite_rat c₁)
        (pelLatticeRatMap V hJ.finite_rat c₂) = 0 := by
      have h0 : ((pelIntegralForm F B ψ J c₁ c₂ : ℤ) : ℚ) = 0 := by exact_mod_cast hc₁ c₂
      rw [pelIntegralForm_cast_rat] at h0; exact (mul_eq_zero.mp h0).resolve_left
        (neg_ne_zero.mpr (by exact_mod_cast (pelFormDenom_pos F B ψ J).ne'))
    refine pelLatticeRatMap_injective V hJ.finite_rat
      ((hJ.symp.nondegenerate.1 _ fun y ↦ ?_).trans (map_zero _).symm)
    induction y using (pelLatticeRatMap_isBaseChange V hJ.finite_rat).inductionOn with
    | tmul c₂ => exact hcrat c₂ | smul _ _ hy => simp [hy] | add _ _ h₁ h₂ => simp [h₁, h₂]
  exact ⟨hsep, fun c₂ hc₂ ↦ hsep c₂ fun c₁ ↦ by
    have h := hc₂ c₁; rw [pelIntegralForm_skew] at h; exact neg_eq_zero.mp h⟩
/-- Complex base-change compatibility of `pelIntegralForm` with `ψ_ℂ`. -/
theorem bilinForm_pelIntegralForm_eq : IsBaseChange.bilinForm
    (pelLatticeComplexMap_isBaseChange V hJ.finite_rat) (pelIntegralForm F B ψ J) =
      (-((pelFormDenom F B ψ J : ℤ) : ℂ)) • ((ψ.baseChange ℝ).baseChange ℂ) := by
  have hℂ := pelLatticeComplexMap_isBaseChange V hJ.finite_rat
  apply LinearMap.ext; intro w₁; apply LinearMap.ext; intro w₂
  induction w₁ using hℂ.inductionOn with
  | tmul c₁ => induction w₂ using hℂ.inductionOn with
    | tmul c₂ =>
      change IsBaseChange.bilinForm hℂ (pelIntegralForm F B ψ J)
          (pelLatticeComplexMap V hJ.finite_rat c₁) (pelLatticeComplexMap V hJ.finite_rat c₂) =
        (-((pelFormDenom F B ψ J : ℤ) : ℂ)) * ((ψ.baseChange ℝ).baseChange ℂ)
          (pelLatticeComplexMap V hJ.finite_rat c₁) (pelLatticeComplexMap V hJ.finite_rat c₂)
      rw [IsBaseChange.bilinForm_apply, pelLatticeComplexMap_apply, pelLatticeComplexMap_apply,
        LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul]
      simp only [Algebra.smul_def, mul_one, eq_ratCast]
      simpa using congrArg (algebraMap ℚ ℂ) (pelIntegralForm_cast_rat F B ψ J c₁ c₂)
    | smul _ _ hy => simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hy]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul _ _ hx => simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hx]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
private theorem realPoints_latticeConj_eq_one_tmul {w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)}
    (hw : w ∈ _root_.TauCeti.realPoints
      (latticeConj (pelLatticeComplexMap_isBaseChange V hJ.finite_rat))) :
    ∃ x : ℝ ⊗[ℚ] V, w = (1 : ℂ) ⊗ₜ[ℝ] x := by
  rw [_root_.TauCeti.mem_realPoints, latticeConj_pel_eq] at hw
  exact (_root_.TauCeti.tmulConj_eq_self_iff (ℝ ⊗[ℚ] V) w).mp hw
/-- `pelIntegralForm` is a Hodge polarization of `pelLatticeHodgeStructure`. -/
theorem isPolarization_pelIntegralForm :
    IsPolarization (pelLatticeComplexMap_isBaseChange V hJ.finite_rat)
      (pelLatticeHodgeStructure F B ψ J) (pelIntegralForm F B ψ J) := by
  refine isPolarization_of_weilOperator_invariant_on_realPoints_of_pos
    (pelLatticeHodgeStructure_isEffective F B ψ J)
    (pelIntegralForm_skew F B ψ J) (pelIntegralForm_nondegenerate F B ψ J) ?_ ?_
  · intro w₁ hw₁ w₂ hw₂; obtain ⟨x₁, rfl⟩ := realPoints_latticeConj_eq_one_tmul F B ψ J hw₁
    obtain ⟨x₂, rfl⟩ := realPoints_latticeConj_eq_one_tmul F B ψ J hw₂
    simp [pelLatticeHodgeStructure_weilOperator, bilinForm_pelIntegralForm_eq,
      LinearMap.BilinForm.baseChange_tmul, hJ.isometry]
  · intro w hw hw0; obtain ⟨x, rfl⟩ := realPoints_latticeConj_eq_one_tmul F B ψ J hw
    have hx0 : x ≠ 0 := fun hx ↦ hw0 (by rw [hx, TensorProduct.tmul_zero])
    rw [pelLatticeHodgeStructure_weilOperator, pelComplexJ_tmul, bilinForm_pelIntegralForm_eq,
      show ((-((pelFormDenom F B ψ J : ℤ) : ℂ)) • ((ψ.baseChange ℝ).baseChange ℂ))
          ((1 : ℂ) ⊗ₜ[ℝ] J x) ((1 : ℂ) ⊗ₜ[ℝ] x) =
          (((pelFormDenom F B ψ J : ℝ) * ψ.baseChange ℝ x (J x) : ℝ) : ℂ) by
        simp only [LinearMap.smul_apply, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def,
          mul_one, Complex.coe_algebraMap]; rw [altForm_pelComplexStruct_left F B]; push_cast; ring]
    exact Complex.zero_lt_real.mpr (mul_pos (by exact_mod_cast pelFormDenom_pos F B ψ J)
      (hJ.pos x hx0))
/-- Canonical polarization on `pelLatticeHodgeStructure F B ψ J`. -/
noncomputable def pelPolarization : Polarization (pelLatticeComplexMap_isBaseChange V hJ.finite_rat)
    (pelLatticeHodgeStructure F B ψ J) :=
  ⟨pelIntegralForm F B ψ J, isPolarization_pelIntegralForm F B ψ J⟩
/-- Deligne's `(SV1)` for the full symplectic infinitesimal isometries of `pelPolarization`. -/
theorem pel_isDeligneLieSubalgebra : Hodge.Polarization.IsDeligneLieSubalgebra
    (pelPolarization F B ψ J) (pelPolarization F B ψ J).infinitesimalIsometries :=
  Hodge.Polarization.isDeligneLieSubalgebra_infinitesimalIsometries_of_hodgeLevel_le_one
    (pelPolarization F B ψ J) (pelLatticeHodgeStructure_hodgeLevel_le_one F B ψ J)
include F ψ hJ in
/-- Commutation of complexified `B`-action with `pelComplexJ J`. -/
theorem pelLeftMulComplex_comm_pelComplexJ (b : B) :
    pelLeftMulComplex B V b ∘ₗ pelComplexJ J = pelComplexJ J ∘ₗ pelLeftMulComplex B V b := by
  apply LinearMap.ext; intro w; induction w using TensorProduct.inductionOn with
  | tmul _ x =>
    have hc : J ((leftMulRatEnd (V := V) b).baseChange ℝ x) =
        (leftMulRatEnd (V := V) b).baseChange ℝ (J x) := LinearMap.congr_fun (hJ.comm b).eq x
    simp only [LinearMap.comp_apply, pelLeftMulComplex_tmul, pelComplexJ_tmul, hc]
  | add _ _ hx hy => simp only [LinearMap.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
/-- Commutation of complexified `B`-action with lattice conjugation. -/
theorem pelLeftMulComplex_comm_conj (b : B) (w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :
    (latticeConj (pelLatticeComplexMap_isBaseChange V hJ.finite_rat))
        (pelLeftMulComplex B V b w) = pelLeftMulComplex B V b
        ((latticeConj (pelLatticeComplexMap_isBaseChange V hJ.finite_rat)) w) := by
  rw [latticeConj_pel_eq, pelLeftMulComplex]
  exact _root_.TauCeti.tmulConj_baseChange ((leftMulRatEnd (V := V) b).baseChange ℝ) w
/-- Each `pelLeftMulComplex B V b` is a Hodge morphism of `pelLatticeHodgeStructure`. -/
theorem pelLeftMulComplex_isMorphism (b : B) :
    (pelLatticeHodgeStructure F B ψ J).IsMorphism (pelLatticeHodgeStructure F B ψ J)
      (pelLeftMulComplex B V b) := by
  refine ⟨fun w ↦ by simp only [latticeConjugation_toEquiv_apply]
                     exact (pelLeftMulComplex_comm_conj F B ψ J b w).symm, fun p _ hx ↦ ?_⟩
  rcases hx with ⟨x, hx, rfl⟩; rw [HodgeStructureOn.F_eq_iSup_piece] at hx ⊢
  have hmem : ∀ q, ∀ y ∈ (pelLatticeHodgeStructure F B ψ J).piece q,
      pelLeftMulComplex B V b y ∈ (pelLatticeHodgeStructure F B ψ J).piece q := fun q y hy ↦ by
    rw [pelLatticeHodgeStructure_piece, pelHodgeStructureOn_piece] at hy ⊢; split_ifs at hy ⊢
    all_goals try
      (rw [Module.End.mem_eigenspace_iff] at hy ⊢; rw [← LinearMap.comp_apply,
        ← pelLeftMulComplex_comm_pelComplexJ F B ψ J b, LinearMap.comp_apply, hy, map_smul])
    simp only [Submodule.mem_bot] at hy; rw [hy, map_zero]; exact Submodule.zero_mem _
  exact (Submodule.map_le_iff_le_comap.mpr <| iSup₂_le fun q hq y hy ↦ Submodule.mem_comap.mpr <|
    le_iSup₂ (f := fun r (_ : p ≤ r) ↦ (pelLatticeHodgeStructure F B ψ J).piece r) q hq
      (hmem q y hy)) (Submodule.mem_map_of_mem hx)
/-- `B`-centralizer Lie subalgebra inside `(pelPolarization F B ψ J).infinitesimalIsometries`. -/
noncomputable def pelBLinearLieSubalgebra :
    Submodule ℂ ((ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) →ₗ[ℂ] (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) where
  carrier := {X | X ∈ (pelPolarization F B ψ J).infinitesimalIsometries ∧
    ∀ b : B, X ∘ₗ pelLeftMulComplex B V b = pelLeftMulComplex B V b ∘ₗ X}
  add_mem' hX hY := ⟨Submodule.add_mem _ hX.1 hY.1, fun b ↦ by
    simp only [LinearMap.add_comp, LinearMap.comp_add, hX.2 b, hY.2 b]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ by simp⟩
  smul_mem' c _ hX := ⟨Submodule.smul_mem _ c hX.1, fun b ↦ by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, hX.2 b]⟩
/-- Membership characterization for `pelBLinearLieSubalgebra`. -/
@[simp] theorem mem_pelBLinearLieSubalgebra_iff
    {X : (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) →ₗ[ℂ] (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))} : X ∈ pelBLinearLieSubalgebra F B ψ J ↔
      X ∈ (pelPolarization F B ψ J).infinitesimalIsometries ∧
        ∀ b : B, X ∘ₗ pelLeftMulComplex B V b = pelLeftMulComplex B V b ∘ₗ X := Iff.rfl
/-- Deligne's `(SV1)` for the PEL `B`-linear Lie subalgebra `pelBLinearLieSubalgebra`. -/
theorem pel_bLinear_isDeligneLieSubalgebra : Hodge.Polarization.IsDeligneLieSubalgebra
    (pelPolarization F B ψ J) (pelBLinearLieSubalgebra F B ψ J) := by
  have hfull := pel_isDeligneLieSubalgebra F B ψ J
  rw [Hodge.Polarization.isDeligneLieSubalgebra_iff] at hfull ⊢
  let hs := pelLatticeHodgeStructure F B ψ J; let ihom := HodgeStructureOn.internalHom hs hs
  refine ⟨fun _ hX ↦ hX.1, fun X hX Y hY ↦ ⟨hfull.2.1 X hX.1 Y hY.1, fun b ↦ ?_⟩, ?_,
    fun _ hX ↦ hfull.2.2.2 hX.1⟩
  · apply LinearMap.ext; intro w; have hx := fun u ↦ LinearMap.congr_fun (hX.2 b) u
    have hy := fun u ↦ LinearMap.congr_fun (hY.2 b) u
    simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.sub_apply,
      LinearMap.comp_apply] at hx hy ⊢; rw [hy, hx, hx, hy]
  · refine HodgeStructureOn.isSubstructure_of_proj_mem (hs := ihom) ?_ ?_
    · intro X hX; refine ⟨hfull.2.2.1.conj_mem X hX.1, fun b ↦ ?_⟩; apply LinearMap.ext; intro w
      have hc := LinearMap.congr_fun (hX.2 b)
        ((latticeConj (pelLatticeComplexMap_isBaseChange V hJ.finite_rat)) w)
      simp only [LinearMap.comp_apply, Conjugation.internalHom_toEquiv_apply_apply,
        latticeConjugation_toEquiv_apply] at hc ⊢
      rw [pelLeftMulComplex_comm_conj F B ψ J b, hc, ← pelLeftMulComplex_comm_conj F B ψ J b]
    · intro r X hX; refine ⟨hfull.2.2.1.proj_mem hX.1 r, fun b ↦ ?_⟩
      have hm := pelLeftMulComplex_isMorphism F B ψ J b
      have htop : hs.piece 1 ⊔ hs.piece 0 = ⊤ := by
        simp only [hs, pelLatticeHodgeStructure_piece, pelHodgeStructureOn_piece]
        simpa using (isCompl_eigenspace_pelComplexJ hJ.sq).sup_eq_top
      apply LinearMap.ext; intro w
      obtain ⟨w₁, hw₁, w₀, hw₀, hw⟩ := Submodule.mem_sup.mp (htop ▸ (Submodule.mem_top : w ∈ ⊤))
      have hstep : ∀ (a : ℤ) {u : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)}, u ∈ hs.piece a →
          (ihom.proj r X) (pelLeftMulComplex B V b u) =
            pelLeftMulComplex B V b ((ihom.proj r X) u) := fun a u hu ↦ by
        have hXb : X (pelLeftMulComplex B V b u) = pelLeftMulComplex B V b (X u) := by
          simpa [LinearMap.comp_apply] using LinearMap.congr_fun (hX.2 b) u
        rw [HodgeStructureOn.internalHom_proj_apply_apply hs hs (r := r) X
            (hm.map_piece_le a ⟨u, hu, rfl⟩), hXb, hm.proj_apply (a + r) (X u),
          HodgeStructureOn.internalHom_proj_apply_apply hs hs (r := r) X hu]
      rw [← hw, LinearMap.comp_apply, LinearMap.comp_apply, map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) (hstep 1 hw₁) (hstep 0 hw₀)
/-- Deligne's `(SV2)`: `deligneHom` on `ℝˣ ⊆ ℂˣ` is central in `pelSimilitudeGroup`. -/
theorem deligneHom_ofReal_mem_center (r : ℝˣ) :
    deligneHom F B ψ J (Units.map Complex.ofRealHom.toMonoidHom r) ∈
      Subgroup.center (pelSimilitudeGroup B ψ ℝ) := by
  rw [Subgroup.mem_center_iff]; intro g; apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · apply LinearEquiv.ext; intro x
    change pelEquiv B ψ ℝ (g * deligneHom F B ψ J (Units.map Complex.ofRealHom.toMonoidHom r)) x =
      pelEquiv B ψ ℝ (deligneHom F B ψ J (Units.map Complex.ofRealHom.toMonoidHom r) * g) x
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, pelEquiv_deligneHom_ofReal,
      pelEquiv_deligneHom_ofReal, map_smul]
  · apply Units.ext; exact mul_comm _ _
/-- Scalar action of `pelComplexDeligneRep` on `ℝˣ ⊆ ℂˣ`. -/
theorem pelComplexDeligneRep_ofReal_apply (r : ℝˣ) (w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :
    pelComplexDeligneRep F B ψ J (Units.map Complex.ofRealHom.toMonoidHom r) w =
      ((r : ℝ) : ℂ) • w := by
  induction w using TensorProduct.inductionOn with
  | tmul _ _ => rw [pelComplexDeligneRep_tmul]; simp [TensorProduct.smul_tmul',
      Algebra.smul_def, mul_comm]
  | add _ _ hx hy => simp only [map_add, smul_add, hx, hy]
/-- Weight cocharacter of `pelLatticeHodgeStructure` acts by `z⁻¹` in weight `1`. -/
theorem pelLatticeHodgeStructure_weightCochar_apply (z : ℂˣ) (w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :
    Hodge.HodgeStructureOn.weightCochar (pelLatticeHodgeStructure F B ψ J) z w =
      (z : ℂ)⁻¹ • w := by rw [Hodge.HodgeStructureOn.weightCochar_apply, zpow_neg_one]
/-- Deligne's `(SV3)` Cartan positivity for `pelPolarization`. -/
theorem pel_cartan_positivity {X : (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) →ₗ[ℂ] (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))}
    (hX : X ∈ (pelPolarization F B ψ J).infinitesimalIsometries) :
    (∀ v : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V), (pelPolarization F B ψ J).hodgeForm v
        (-(Hodge.Polarization.cartanConj (pelPolarization F B ψ J) X (X v))) =
      (pelPolarization F B ψ J).hodgeForm (X v) (X v) ∧
      0 ≤ ((pelPolarization F B ψ J).hodgeForm v
        (-(Hodge.Polarization.cartanConj (pelPolarization F B ψ J) X (X v)))).re) ∧
    ((-(Hodge.Polarization.cartanConj (pelPolarization F B ψ J) X)) ∘ₗ X = 0 ↔ X = 0) :=
  ⟨fun v ↦ ⟨Hodge.Polarization.hodgeForm_neg_cartanConj_self _ hX v,
    Hodge.Polarization.hodgeForm_neg_cartanConj_self_re_nonneg _ hX v⟩,
   Hodge.Polarization.neg_cartanConj_comp_self_eq_zero_iff _ hX⟩
end PelHodgeAndPolarization

/-! ## Section 2: Bounded Symmetric Domain, Compact Factors, and Anisotropy (SV3) -/
section KhtSignatureAndBall
/-- Kottwitz–Harris–Taylor (KHT) signature: `(1, n - 1)` at `τ₁ ∈ Φ`, `(0, n)` elsewhere. -/
@[expose] def IsKhtSignature {F : Type u} [Field F] (Φ : Finset (F →+* ℂ))
    (τ₁ : F →+* ℂ) (n : ℕ) (p q : (F →+* ℂ) → ℕ) : Prop :=
  τ₁ ∈ Φ ∧ 1 ≤ n ∧ p τ₁ = 1 ∧ q τ₁ = n - 1 ∧ ∀ τ ∈ Φ, τ ≠ τ₁ → p τ = 0 ∧ q τ = n
/-- Definitional unfolding of `IsKhtSignature`. -/
theorem isKhtSignature_def {F : Type u} [Field F] (Φ : Finset (F →+* ℂ))
    (τ₁ : F →+* ℂ) (n : ℕ) (p q : (F →+* ℂ) → ℕ) : IsKhtSignature Φ τ₁ n p q =
      (τ₁ ∈ Φ ∧ 1 ≤ n ∧ p τ₁ = 1 ∧ q τ₁ = n - 1 ∧ ∀ τ ∈ Φ, τ ≠ τ₁ → p τ = 0 ∧ q τ = n) := rfl
/-- Equational characterization of `IsKhtSignature`. -/
@[simp, grind =] theorem isKhtSignature_iff {F : Type u} [Field F] {Φ : Finset (F →+* ℂ)}
    {τ₁ : F →+* ℂ} {n : ℕ} {p q : (F →+* ℂ) → ℕ} : IsKhtSignature Φ τ₁ n p q ↔
      τ₁ ∈ Φ ∧ 1 ≤ n ∧ p τ₁ = 1 ∧ q τ₁ = n - 1 ∧ ∀ τ ∈ Φ, τ ≠ τ₁ → p τ = 0 ∧ q τ = n := Iff.rfl
/-- Constant degree sum `p τ + q τ = n` at every `τ ∈ Φ` for a KHT signature. -/
theorem IsKhtSignature.add_eq {F : Type u} [Field F] {Φ : Finset (F →+* ℂ)}
    {τ₁ : F →+* ℂ} {n : ℕ} {p q : (F →+* ℂ) → ℕ}
    (hkht : IsKhtSignature Φ τ₁ n p q) {τ : F →+* ℂ} (hτ : τ ∈ Φ) : p τ + q τ = n := by
  rcases eq_or_ne τ τ₁ with rfl | hne
  · have := hkht.2.1; rw [hkht.2.2.1, hkht.2.2.2.1]; omega
  · obtain ⟨hp, hq⟩ := hkht.2.2.2.2 τ hτ hne; omega
/-- Definite unitary group `U(diag(-I_n))` coincides with `unitarySubgroup`. -/
theorem U_hermitianSigMatrix_zero_eq_unitarySubgroup (n : ℕ) :
    UnitarySimilitude.U (hermitianSigMatrix 0 n) = unitarySubgroup (GL (Fin (0 + n)) ℂ) := by
  rw [show hermitianSigMatrix 0 n = -(1 : Matrix (Fin (0 + n)) (Fin (0 + n)) ℂ) by
    ext i j; simp only [hermitianSigMatrix_apply, Matrix.neg_apply, Matrix.one_apply,
      Nat.not_lt_zero, ↓reduceIte]; split_ifs <;> simp,
    UnitarySimilitude.U_neg, UnitarySimilitude.U_one_eq_unitarySubgroup]
/-- Skew-Hermitian definite unitary group `U(i diag(-I_n))` coincides with `unitarySubgroup`. -/
theorem U_skewSigMatrix_zero_eq_unitarySubgroup (n : ℕ) :
    UnitarySimilitude.U (skewSigMatrix 0 n) = unitarySubgroup (GL (Fin (0 + n)) ℂ) := by
  let uI : ℂˣ := ⟨Complex.I, -Complex.I, by simp, by simp⟩
  have hskew : skewSigMatrix 0 n = (uI : ℂ) • hermitianSigMatrix 0 n := by
    ext i j; simp [skewSigMatrix_apply, uI]
  have hsmul : UnitarySimilitude.U ((uI : ℂ) • hermitianSigMatrix 0 n) =
      UnitarySimilitude.U (hermitianSigMatrix 0 n) := by
    ext g; simp only [UnitarySimilitude.mem_U_iff, Matrix.mul_smul, Matrix.smul_mul]
    exact smul_right_inj (Units.ne_zero uI)
  rw [hskew, hsmul, U_hermitianSigMatrix_zero_eq_unitarySubgroup]
/-- Compactness of the definite unitary subgroup `U(skewSigMatrix 0 n)`. -/
theorem isCompact_U_skewSigMatrix_zero (n : ℕ) :
    IsCompact ((UnitarySimilitude.U (skewSigMatrix 0 n) : Subgroup (GL (Fin (0 + n)) ℂ)) :
      Set (GL (Fin (0 + n)) ℂ)) :=
  U_skewSigMatrix_zero_eq_unitarySubgroup n ▸ Matrix.GeneralLinearGroup.isCompact_unitarySubgroup
/-- Compactness instance for `UnitarySimilitude.U (skewSigMatrix 0 n)`. -/
instance compactSpace_U_skewSigMatrix_zero (n : ℕ) :
    CompactSpace (UnitarySimilitude.U (skewSigMatrix 0 n)) :=
  isCompact_iff_compactSpace.mp (isCompact_U_skewSigMatrix_zero n)
/-- Basepoint `0` in `ComplexUnitBall d`. -/
@[expose] def baseUnitBallPt (d : ℕ) : ComplexUnitBall d := ⟨0, by simp⟩
/-- Coercion of `baseUnitBallPt d` to `EuclideanSpace ℂ (Fin d)` is `0`. -/
@[simp, grind =] theorem coe_baseUnitBallPt (d : ℕ) :
    (baseUnitBallPt d : EuclideanSpace ℂ (Fin d)) = 0 := rfl
/-- `ComplexUnitBall d` is inhabited for all `d : ℕ`. -/
theorem nonempty_complexUnitBall (d : ℕ) : Nonempty (ComplexUnitBall d) := ⟨baseUnitBallPt d⟩
/-- When `d = 0`, `ComplexUnitBall 0` is a subsingleton. -/
theorem subsingleton_complexUnitBall_zero : Subsingleton (ComplexUnitBall 0) :=
  ⟨fun _ _ ↦ ComplexUnitBall.ext (Subsingleton.elim _ _)⟩
/-- Complex dimension `n - 1` of the tangent model space for `ComplexUnitBall (n - 1)`. -/
theorem finrank_tangent_complexUnitBall (n : ℕ) :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin (n - 1))) = n - 1 := by simp

section BallAction
local instance instNeZeroOneAddPel (m : ℕ) : NeZero (1 + m) := ⟨by omega⟩
private theorem im_eq_zero_of_star_eq {z : ℂ} (hz : star z = z) : z.im = 0 := by
  have := congrArg Complex.im hz; simp only [RCLike.star_def, Complex.conj_im] at this; linarith
private theorem similitude_coe_U_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) [UnitarySimilitude.HasFaithfulSMulForm J] (g : UnitarySimilitude.U J) :
    UnitarySimilitude.similitude J ⟨g.1, UnitarySimilitude.U_le_GU J g.2⟩ = 1 :=
  (UnitarySimilitude.mem_U_iff_mem_GU_and_similitude_eq_one.mp g.2).2
/-- Subgroup of `GU J` with positive real similitude multiplier. -/
def posSimilitudeUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) [UnitarySimilitude.HasFaithfulSMulForm J] :
    Subgroup (UnitarySimilitude.GU J) where
  carrier := {g | 0 < ((UnitarySimilitude.similitude J g : ℂ)).re}
  mul_mem' {a b} ha hb := by
    change 0 < ((UnitarySimilitude.similitude J (a * b) : ℂ)).re
    rw [map_mul, Units.val_mul, Complex.mul_re,
      im_eq_zero_of_star_eq (UnitarySimilitude.star_similitude a),
      im_eq_zero_of_star_eq (UnitarySimilitude.star_similitude b), mul_zero, sub_zero]
    exact mul_pos ha hb
  one_mem' := by change 0 < ((UnitarySimilitude.similitude J 1 : ℂ)).re; simp [map_one]
  inv_mem' {a} ha := by
    change 0 < ((UnitarySimilitude.similitude J a⁻¹ : ℂ)).re
    rw [map_inv, Units.val_inv_eq_inv_val, Complex.inv_re]
    exact div_pos ha (Complex.normSq_pos.mpr (Units.ne_zero _))
/-- Membership characterization for `posSimilitudeUnitary`. -/
@[simp, grind =] theorem mem_posSimilitudeUnitary_iff {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) [UnitarySimilitude.HasFaithfulSMulForm J] (g : UnitarySimilitude.GU J) :
    g ∈ posSimilitudeUnitary J ↔ 0 < ((UnitarySimilitude.similitude J g : ℂ)).re := Iff.rfl
/-- Inclusion `U J →* posSimilitudeUnitary J`. -/
@[expose] def uToPosSimilitudeUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) [UnitarySimilitude.HasFaithfulSMulForm J] :
    UnitarySimilitude.U J →* posSimilitudeUnitary J where
  toFun g := ⟨⟨g.1, UnitarySimilitude.U_le_GU J g.2⟩, by
    change 0 < ((UnitarySimilitude.similitude J ⟨g.1, UnitarySimilitude.U_le_GU J g.2⟩ : ℂ)).re
    rw [similitude_coe_U_eq_one]; simp⟩
  map_one' := rfl; map_mul' _ _ := rfl
/-- Indefinite Hermitian quadratic form `|v₀|² - ∑ j, |v_{1+j}|²` on `ℂ^{1+m}`. -/
@[expose] def hermitianSigQuad (m : ℕ) (v : Fin (1 + m) → ℂ) : ℝ :=
  Complex.normSq (v (finSumFinEquiv (.inl 0))) -
    ∑ j : Fin m, Complex.normSq (v (finSumFinEquiv (.inr j)))
/-- Definitional unfolding of `hermitianSigQuad`. -/
theorem hermitianSigQuad_def (m : ℕ) (v : Fin (1 + m) → ℂ) :
    hermitianSigQuad m v = Complex.normSq (v (finSumFinEquiv (.inl 0))) -
      ∑ j : Fin m, Complex.normSq (v (finSumFinEquiv (.inr j))) := rfl
private theorem star_dotProduct_hermitianSigMatrix_mulVec (m : ℕ) (v : Fin (1 + m) → ℂ) :
    star v ⬝ᵥ (hermitianSigMatrix 1 m *ᵥ v) = (hermitianSigQuad m v : ℂ) := by
  have hns (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
    simpa [RCLike.star_def, mul_comm, Complex.normSq_eq_norm_sq] using Complex.mul_conj' z
  have hrow (i : Fin (1 + m)) : (hermitianSigMatrix 1 m *ᵥ v) i =
      (if i.val < 1 then (1 : ℂ) else (-1 : ℂ)) * v i := by
    simp [Matrix.mulVec, dotProduct, hermitianSigMatrix_apply]
  rw [dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, Fin.sum_univ_one]
  have h0 : (finSumFinEquiv (.inl (0 : Fin 1)) : Fin (1 + m)).val < 1 := by simp
  have hj (j : Fin m) : ¬ (finSumFinEquiv (.inr j) : Fin (1 + m)).val < 1 := by simp
  simp only [Pi.star_apply, hrow, ← mul_assoc, h0, ↓reduceIte, mul_one, hj, mul_neg, neg_mul,
    Finset.sum_neg_distrib, hns, hermitianSigQuad_def, Complex.ofReal_sub, Complex.ofReal_sum]; ring
/-- Similitude scaling of `hermitianSigQuad` under `GU(hermitianSigMatrix 1 m)`. -/
theorem hermitianSigQuad_mulVec_of_GU (m : ℕ)
    (g : UnitarySimilitude.GU (hermitianSigMatrix 1 m)) (v : Fin (1 + m) → ℂ) :
    hermitianSigQuad m ((g.1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ) *ᵥ v) =
      ((UnitarySimilitude.similitude (hermitianSigMatrix 1 m) g : ℂ)).re *
        hermitianSigQuad m v := by
  let G : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ := (g.1 : Matrix _ _ ℂ)
  let J := hermitianSigMatrix 1 m; let μ := UnitarySimilitude.similitude J g
  have hG : Gᴴ * J * G = (μ : ℂ) • J := conjTranspose_mul_form_mul_of_mul_self_eq_one
    (hermitianSigMatrix_mul_self 1 m) (UnitarySimilitude.mul_form_mul_conjTranspose g)
  have hC : ((hermitianSigQuad m (G *ᵥ v) : ℝ) : ℂ) = (μ : ℂ) * (hermitianSigQuad m v : ℂ) := by
    calc ((hermitianSigQuad m (G *ᵥ v) : ℝ) : ℂ)
        = star (G *ᵥ v) ⬝ᵥ (J *ᵥ (G *ᵥ v)) := (star_dotProduct_hermitianSigMatrix_mulVec m _).symm
      _ = star v ⬝ᵥ ((Gᴴ * J * G) *ᵥ v) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]; simp [Matrix.mul_assoc,
          Matrix.mulVec_mulVec]
      _ = (μ : ℂ) * (hermitianSigQuad m v : ℂ) := by
        rw [hG, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          star_dotProduct_hermitianSigMatrix_mulVec]
  simpa [Complex.mul_re, im_eq_zero_of_star_eq (UnitarySimilitude.star_similitude g)] using
    congrArg Complex.re hC
/-- Homogeneous lift `(1, z) ∈ ℂ^{1+m}` of `z ∈ ComplexUnitBall m`. -/
@[expose] def ballToHomog (m : ℕ) (z : ComplexUnitBall m) : Fin (1 + m) → ℂ :=
  fun i ↦ Sum.elim (fun _ ↦ (1 : ℂ)) (fun j ↦ (z : EuclideanSpace ℂ (Fin m)) j)
    (finSumFinEquiv.symm i)
/-- First coordinate `(inl 0)` of `ballToHomog m z` is `1`. -/
theorem ballToHomog_inl (m : ℕ) (z : ComplexUnitBall m) :
    ballToHomog m z (finSumFinEquiv (.inl 0)) = 1 := by simp [ballToHomog]
/-- Tail coordinates `(inr j)` of `ballToHomog m z` recover `z j`. -/
theorem ballToHomog_inr (m : ℕ) (z : ComplexUnitBall m) (j : Fin m) :
    ballToHomog m z (finSumFinEquiv (.inr j)) = (z : EuclideanSpace ℂ (Fin m)) j := by
  simp [ballToHomog]
/-- Index-cast evaluation of `ballToHomog` at `Fin.castAdd m 0`. -/
@[simp, grind =] theorem ballToHomog_castAdd (m : ℕ) (z : ComplexUnitBall m) :
    ballToHomog m z (Fin.castAdd m 0) = 1 := by simpa using ballToHomog_inl m z
/-- Index-cast evaluation of `ballToHomog` at `Fin.natAdd 1 j`. -/
@[simp, grind =] theorem ballToHomog_natAdd (m : ℕ) (z : ComplexUnitBall m) (j : Fin m) :
    ballToHomog m z (Fin.natAdd 1 j) = (z : EuclideanSpace ℂ (Fin m)) j := by
  simpa using ballToHomog_inr m z j
/-- Positivity of `hermitianSigQuad m (ballToHomog m z)` for every `z ∈ ComplexUnitBall m`. -/
theorem hermitianSigQuad_ballToHomog_pos (m : ℕ) (z : ComplexUnitBall m) :
    0 < hermitianSigQuad m (ballToHomog m z) := by
  rw [hermitianSigQuad_def, ballToHomog_inl, Complex.normSq_one]
  have hsum : ∑ j : Fin m, Complex.normSq (ballToHomog m z (finSumFinEquiv (.inr j))) =
      ‖(z : EuclideanSpace ℂ (Fin m))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ballToHomog_inr, Complex.normSq_eq_norm_sq]
  have hlt := ComplexUnitBall.norm_lt_one z
  rw [hsum, sub_pos]; nlinarith [norm_nonneg (z : EuclideanSpace ℂ (Fin m))]
private theorem posSimilitudeAct_denom_ne_zero (m : ℕ)
    (g : posSimilitudeUnitary (hermitianSigMatrix 1 m)) (z : ComplexUnitBall m) :
    ((g.1.1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ) *ᵥ ballToHomog m z)
      (finSumFinEquiv (.inl 0)) ≠ 0 := by
  set w := (g.1.1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ) *ᵥ ballToHomog m z
  have hq : 0 < hermitianSigQuad m w := by
    rw [hermitianSigQuad_mulVec_of_GU]; exact mul_pos g.2 (hermitianSigQuad_ballToHomog_pos m z)
  have hsum : 0 ≤ ∑ j : Fin m, Complex.normSq (w (finSumFinEquiv (.inr j))) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  intro hw0; rw [hermitianSigQuad_def, hw0, Complex.normSq_zero, zero_sub] at hq; linarith
/-- Fractional-linear action of `posSimilitudeUnitary (hermitianSigMatrix 1 m)`. -/
noncomputable def posSimilitudeActBall (m : ℕ)
    (g : posSimilitudeUnitary (hermitianSigMatrix 1 m)) (z : ComplexUnitBall m) :
    ComplexUnitBall m :=
  let w := (g.1.1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ) *ᵥ ballToHomog m z
  let w0 := w (finSumFinEquiv (.inl 0))
  ⟨WithLp.toLp 2 (fun j : Fin m ↦ w (finSumFinEquiv (.inr j)) / w0), by
    have hq : 0 < hermitianSigQuad m w := by
      rw [hermitianSigQuad_mulVec_of_GU]; exact mul_pos g.2 (hermitianSigQuad_ballToHomog_pos m z)
    have hw0 : 0 < Complex.normSq w0 :=
      Complex.normSq_pos.mpr (posSimilitudeAct_denom_ne_zero m g z)
    have hsq : ‖WithLp.toLp 2 (fun j : Fin m ↦ w (finSumFinEquiv (.inr j)) / w0)‖ ^ 2 < 1 := by
      rw [PiLp.norm_sq_eq_of_L2, show (∑ j : Fin m, ‖w (finSumFinEquiv (.inr j)) / w0‖ ^ 2) =
        (∑ j : Fin m, Complex.normSq (w (finSumFinEquiv (.inr j)))) / Complex.normSq w0 by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by
            simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_div], div_lt_one hw0]
      rw [hermitianSigQuad_def] at hq; linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin m ↦ w (finSumFinEquiv (.inr j)) / w0))]⟩
/-- Coordinate formula for `posSimilitudeActBall`. -/
@[simp, grind =] theorem coe_posSimilitudeActBall_apply (m : ℕ)
    (g : posSimilitudeUnitary (hermitianSigMatrix 1 m)) (z : ComplexUnitBall m) (j : Fin m) :
    ((posSimilitudeActBall m g z : EuclideanSpace ℂ (Fin m)) j) =
      (((g.1.1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ) *ᵥ ballToHomog m z)
          (finSumFinEquiv (.inr j))) /
        (((g.1.1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ) *ᵥ ballToHomog m z)
          (finSumFinEquiv (.inl 0))) := by rw [posSimilitudeActBall]
/-- Group action of `posSimilitudeUnitary (hermitianSigMatrix 1 m)` on `ComplexUnitBall m`. -/
noncomputable instance instMulActionPosSimilitudeBall (m : ℕ) :
    MulAction (posSimilitudeUnitary (hermitianSigMatrix 1 m)) (ComplexUnitBall m) where
  smul := posSimilitudeActBall m
  one_smul z := ComplexUnitBall.ext (PiLp.ext fun j ↦ by
    change (posSimilitudeActBall m 1 z : EuclideanSpace ℂ (Fin m)) j = _
    rw [coe_posSimilitudeActBall_apply, OneMemClass.coe_one, OneMemClass.coe_one, Units.val_one,
      Matrix.one_mulVec, ballToHomog_inr, ballToHomog_inl, div_one])
  mul_smul g₁ g₂ z := ComplexUnitBall.ext (PiLp.ext fun j ↦ by
    change (posSimilitudeActBall m (g₁ * g₂) z : EuclideanSpace ℂ (Fin m)) j =
      (posSimilitudeActBall m g₁ (posSimilitudeActBall m g₂ z) : EuclideanSpace ℂ (Fin m)) j
    rw [coe_posSimilitudeActBall_apply, coe_posSimilitudeActBall_apply]
    let M₁ : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ := (g₁.1.1 : Matrix _ _ ℂ)
    let M₂ : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ := (g₂.1.1 : Matrix _ _ ℂ)
    let w := M₂ *ᵥ ballToHomog m z; let w0 := w (finSumFinEquiv (.inl 0))
    have hw0 : w0 ≠ 0 := posSimilitudeAct_denom_ne_zero m g₂ z
    have hhom : ballToHomog m (posSimilitudeActBall m g₂ z) = w0⁻¹ • w := by
      ext i; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i; rcases s with a | k
      · rw [Subsingleton.elim a 0, ballToHomog_inl, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hw0]
      · rw [ballToHomog_inr, coe_posSimilitudeActBall_apply, Pi.smul_apply, smul_eq_mul,
          div_eq_inv_mul]
    have hmul : ((g₁ * g₂).1.1 : Matrix _ _ ℂ) *ᵥ ballToHomog m z = M₁ *ᵥ w := by
      change (M₁ * M₂) *ᵥ ballToHomog m z = M₁ *ᵥ (M₂ *ᵥ ballToHomog m z)
      exact (Matrix.mulVec_mulVec _ _ _).symm
    have hact : M₁ *ᵥ ballToHomog m (posSimilitudeActBall m g₂ z) = w0⁻¹ • (M₁ *ᵥ w) := by
      rw [hhom, Matrix.mulVec_smul]
    have hm0 : (M₁ *ᵥ w) (finSumFinEquiv (.inl 0)) ≠ 0 := by
      rw [← hmul]; exact posSimilitudeAct_denom_ne_zero m (g₁ * g₂) z
    rw [hmul, hact]; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hw0, hm0])
/-- Group action of `UnitarySimilitude.U (hermitianSigMatrix 1 m)` on `ComplexUnitBall m`. -/
noncomputable instance instMulActionUnitaryBall (m : ℕ) :
    MulAction (UnitarySimilitude.U (hermitianSigMatrix 1 m)) (ComplexUnitBall m) :=
  MulAction.compHom (ComplexUnitBall m) (uToPosSimilitudeUnitary (hermitianSigMatrix 1 m))
/-- Coordinate formula for the `U(1, m)` action on `ComplexUnitBall m`. -/
@[simp, grind =] theorem coe_unitaryActBall_apply (m : ℕ)
    (g : UnitarySimilitude.U (hermitianSigMatrix 1 m)) (z : ComplexUnitBall m) (j : Fin m) :
    ((g • z : ComplexUnitBall m) : EuclideanSpace ℂ (Fin m)) j =
      (((g.1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ) *ᵥ ballToHomog m z)
          (finSumFinEquiv (.inr j))) /
        (((g.1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ) *ᵥ ballToHomog m z)
          (finSumFinEquiv (.inl 0))) :=
  coe_posSimilitudeActBall_apply m (uToPosSimilitudeUnitary (hermitianSigMatrix 1 m) g) z j
private theorem mulVec_ballToHomog_zero (m : ℕ) (M : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ)
    (i : Fin (1 + m)) : (M *ᵥ ballToHomog m (baseUnitBallPt m)) i =
      M i (finSumFinEquiv (.inl 0)) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
    Fin.sum_univ_one]; simp [ballToHomog]
/-- Block-diagonal characterization of the `U(1, m)` stabilizer of `0 ∈ ComplexUnitBall m`. -/
theorem mem_stabilizer_U_baseUnitBallPt_iff (m : ℕ)
    (g : UnitarySimilitude.U (hermitianSigMatrix 1 m)) :
    g ∈ MulAction.stabilizer (UnitarySimilitude.U (hermitianSigMatrix 1 m)) (baseUnitBallPt m) ↔
      (∀ j : Fin m, (g.1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ)
        (finSumFinEquiv (.inr j)) (finSumFinEquiv (.inl 0)) = 0) ∧
      (∀ k : Fin m, (g.1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ)
        (finSumFinEquiv (.inl 0)) (finSumFinEquiv (.inr k)) = 0) := by
  let G : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ := (g.1 : Matrix _ _ ℂ)
  let J := hermitianSigMatrix 1 m; let i0 : Fin (1 + m) := finSumFinEquiv (.inl 0)
  let ir (k : Fin m) : Fin (1 + m) := finSumFinEquiv (.inr k)
  have hG : Gᴴ * J * G = J := by
    have hg := UnitarySimilitude.mul_form_mul_conjTranspose ⟨g.1, UnitarySimilitude.U_le_GU J g.2⟩
    rw [similitude_coe_U_eq_one] at hg; simpa [G, J] using
      conjTranspose_mul_form_mul_of_mul_self_eq_one (hermitianSigMatrix_mul_self 1 m) (μ := 1) hg
  constructor
  · intro hstab
    have hden : G i0 i0 ≠ 0 := by simpa [G, i0, mulVec_ballToHomog_zero, uToPosSimilitudeUnitary]
      using posSimilitudeAct_denom_ne_zero m (uToPosSimilitudeUnitary J g) (baseUnitBallPt m)
    have hcol (j : Fin m) : G (ir j) i0 = 0 := by
      have h0 : ((g • baseUnitBallPt m : ComplexUnitBall m) : EuclideanSpace ℂ (Fin m)) j = 0 := by
        rw [MulAction.mem_stabilizer_iff.mp hstab]; rfl
      rw [coe_unitaryActBall_apply, mulVec_ballToHomog_zero, mulVec_ballToHomog_zero] at h0
      exact (div_eq_zero_iff.mp h0).resolve_right hden
    refine ⟨hcol, fun k ↦ ?_⟩
    have hent := congrArg (fun M : Matrix _ _ ℂ ↦ M i0 (ir k)) hG
    have hJ0k : J i0 (ir k) = 0 := by dsimp only [J, i0, ir]; rw [hermitianSigMatrix_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (finSumFinEquiv.injective.ne Sum.inl_ne_inr)]
    have hJmul (i : Fin (1 + m)) : (Gᴴ * J) i0 i = star (G i i0) * J i i := by
      rw [Matrix.mul_apply]; simp [J, hermitianSigMatrix_apply]
    rw [hJ0k, Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
      Fin.sum_univ_one] at hent; dsimp only [i0, ir] at hcol hent hJmul
    simp only [hJmul, hcol, star_zero, zero_mul, Finset.sum_const_zero, add_zero] at hent
    have hJ00 : J (finSumFinEquiv (.inl 0)) (finSumFinEquiv (.inl 0)) = 1 := by
      simp [J, hermitianSigMatrix_apply]
    rw [hJ00, mul_one] at hent; exact (mul_eq_zero.mp hent).resolve_left (star_ne_zero.mpr hden)
  · rintro ⟨hcol, _⟩; rw [MulAction.mem_stabilizer_iff]; apply ComplexUnitBall.ext; ext j
    rw [coe_unitaryActBall_apply, mulVec_ballToHomog_zero, hcol j, zero_div]; rfl
private def blockDiagOneMatrix {m : ℕ} (u : Matrix (Fin 1) (Fin 1) ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ :=
  (Matrix.fromBlocks u 0 0 A).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
private theorem blockDiagOneMatrix_one (m : ℕ) :
    blockDiagOneMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext i j; obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨sj, rfl⟩ := finSumFinEquiv.surjective j
  rcases si with _ | _ <;> rcases sj with _ | _ <;>
    simp [blockDiagOneMatrix, Matrix.one_apply, Fin.ext_iff]; omega
private theorem blockDiagOneMatrix_mul {m : ℕ} (u₁ u₂ : Matrix (Fin 1) (Fin 1) ℂ)
    (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ) : blockDiagOneMatrix (u₁ * u₂) (A₁ * A₂) =
      blockDiagOneMatrix u₁ A₁ * blockDiagOneMatrix u₂ A₂ := by
  ext i j; simp only [blockDiagOneMatrix, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  rcases finSumFinEquiv.symm i with _ | _ <;> rcases finSumFinEquiv.symm j with _ | _ <;>
    simp [Matrix.mul_apply]
private theorem hermitianSigMatrix_eq_blockDiagOneMatrix (m : ℕ) : hermitianSigMatrix 1 m =
    blockDiagOneMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) (-1 : Matrix (Fin m) (Fin m) ℂ) := by
  ext i j; obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨sj, rfl⟩ := finSumFinEquiv.surjective j
  rcases si with i | i <;> rcases sj with j | j
  · simp [blockDiagOneMatrix, hermitianSigMatrix_apply, Matrix.one_apply, Fin.ext_iff]
  · simp [blockDiagOneMatrix, hermitianSigMatrix_apply, Fin.ext_iff]; omega
  · simp [blockDiagOneMatrix, hermitianSigMatrix_apply, Fin.ext_iff]
  · by_cases hij : i = j <;> simp [blockDiagOneMatrix, hermitianSigMatrix_apply, hij]
private theorem blockDiagOneMatrix_conj_sig {m : ℕ}
    (u : Matrix (Fin 1) (Fin 1) ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    blockDiagOneMatrix u A * hermitianSigMatrix 1 m * (blockDiagOneMatrix u A)ᴴ =
      blockDiagOneMatrix (u * uᴴ) (-(A * Aᴴ)) := by
  have hct : (blockDiagOneMatrix u A)ᴴ = blockDiagOneMatrix uᴴ Aᴴ := by
    ext i j; simp only [blockDiagOneMatrix, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm i with _ | _ <;> rcases finSumFinEquiv.symm j with _ | _ <;> simp
  rw [hermitianSigMatrix_eq_blockDiagOneMatrix, hct, ← blockDiagOneMatrix_mul,
    ← blockDiagOneMatrix_mul, mul_one, mul_neg, mul_one, neg_mul]
private theorem eq_blockDiagOneMatrix_of_mem_stab {m : ℕ}
    (g : MulAction.stabilizer (UnitarySimilitude.U (hermitianSigMatrix 1 m)) (baseUnitBallPt m)) :
    (g.1.1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ) = blockDiagOneMatrix
      (Matrix.of fun i j : Fin 1 ↦ (g.1.1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ)
        (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)))
      (Matrix.of fun i j : Fin m ↦ (g.1.1 : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ)
        (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j))) := by
  have hstab := (mem_stabilizer_U_baseUnitBallPt_iff m g.1).mp g.2
  ext x y; obtain ⟨sx, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨sy, rfl⟩ := finSumFinEquiv.surjective y
  rcases sx with i | i <;> rcases sy with j | j
  · simp [blockDiagOneMatrix]
  · simp only [blockDiagOneMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Subsingleton.elim i 0]; exact hstab.2 j
  · simp only [blockDiagOneMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Subsingleton.elim j 0]; exact hstab.1 i
  · simp [blockDiagOneMatrix]
private theorem mem_unitary_mul {k : ℕ} (U : Matrix.unitaryGroup (Fin k) ℂ) :
    (U : Matrix (Fin k) (Fin k) ℂ) * (U : Matrix (Fin k) (Fin k) ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
/-- Multiplicative isomorphism between the `U(1, m)` stabilizer of `0 ∈ ComplexUnitBall m`
and `U(1) × U(m)`. -/
noncomputable def stabilizerUOneBaseUnitBallPtEquiv (m : ℕ) :
    MulAction.stabilizer (UnitarySimilitude.U (hermitianSigMatrix 1 m)) (baseUnitBallPt m) ≃*
      Matrix.unitaryGroup (Fin 1) ℂ × Matrix.unitaryGroup (Fin m) ℂ where
  toFun g := by
    let G : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ := (g.1.1 : Matrix _ _ ℂ)
    let u := Matrix.of fun i j : Fin 1 ↦ G (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j))
    let A := Matrix.of fun i j : Fin m ↦ G (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j))
    have hblk : blockDiagOneMatrix (u * uᴴ) (-(A * Aᴴ)) = hermitianSigMatrix 1 m := by
      have hg := UnitarySimilitude.mul_form_mul_conjTranspose
        ⟨g.1.1, UnitarySimilitude.U_le_GU _ g.1.2⟩
      rw [similitude_coe_U_eq_one] at hg
      have hG2 : G * hermitianSigMatrix 1 m * Gᴴ = hermitianSigMatrix 1 m := by simpa [G] using hg
      rwa [show G = blockDiagOneMatrix u A from eq_blockDiagOneMatrix_of_mem_stab g,
        blockDiagOneMatrix_conj_sig] at hG2
    have hu : u * uᴴ = 1 := by
      ext i j; have h := congrArg (fun M : Matrix _ _ ℂ ↦
        M (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j))) hblk
      rw [hermitianSigMatrix_eq_blockDiagOneMatrix] at h; simpa [blockDiagOneMatrix] using h
    have hA : A * Aᴴ = 1 := by
      ext i j; have h := congrArg (fun M : Matrix _ _ ℂ ↦
        M (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j))) hblk
      rw [hermitianSigMatrix_eq_blockDiagOneMatrix] at h
      exact neg_inj.mp (by simpa [blockDiagOneMatrix] using h)
    exact (⟨u, Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using hu)⟩,
      ⟨A, Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using hA)⟩)
  invFun p := by
    let M := blockDiagOneMatrix p.1.1 p.2.1
    have hm1' : (p.1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ * (p.1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp p.1.2
    have hm2' : (p.2 : Matrix (Fin m) (Fin m) ℂ)ᴴ * (p.2 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp p.2.2
    let gGL : GL (Fin (1 + m)) ℂ := ⟨M, blockDiagOneMatrix p.1.1ᴴ p.2.1ᴴ,
      by rw [← blockDiagOneMatrix_mul, mem_unitary_mul p.1, mem_unitary_mul p.2,
        blockDiagOneMatrix_one],
      by rw [← blockDiagOneMatrix_mul, hm1', hm2', blockDiagOneMatrix_one]⟩
    have hgU : gGL ∈ UnitarySimilitude.U (hermitianSigMatrix 1 m) := by
      rw [UnitarySimilitude.mem_U_iff]
      change M * hermitianSigMatrix 1 m * Mᴴ = hermitianSigMatrix 1 m
      rw [blockDiagOneMatrix_conj_sig, mem_unitary_mul p.1, mem_unitary_mul p.2,
        ← hermitianSigMatrix_eq_blockDiagOneMatrix]
    exact ⟨⟨gGL, hgU⟩, (mem_stabilizer_U_baseUnitBallPt_iff m ⟨gGL, hgU⟩).mpr ⟨fun _ ↦ by
      simp [gGL, M, blockDiagOneMatrix], fun _ ↦ by simp [gGL, M, blockDiagOneMatrix]⟩⟩
  left_inv g := Subtype.ext <| Subtype.ext <| Units.ext (eq_blockDiagOneMatrix_of_mem_stab g).symm
  right_inv p := by ext i j <;> simp [blockDiagOneMatrix]
  map_mul' g₁ g₂ := by
    let hM : (g₁.1.1.val * g₂.1.1.val : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ) =
        blockDiagOneMatrix _ _ := by
      conv_lhs => rw [eq_blockDiagOneMatrix_of_mem_stab g₁, eq_blockDiagOneMatrix_of_mem_stab g₂,
        ← blockDiagOneMatrix_mul]
    ext i j
    all_goals
      change (g₁.1.1.val * g₂.1.1.val : Matrix (Fin (1 + m)) (Fin (1 + m)) ℂ) _ _ = _
      rw [hM]; simp [blockDiagOneMatrix, Matrix.mul_apply]
/-- Compactness of the stabilizer of `0` in `U(1, m)`. -/
theorem compactSpace_stabilizer_U_one_baseUnitBallPt (m : ℕ) : CompactSpace
    (MulAction.stabilizer (UnitarySimilitude.U (hermitianSigMatrix 1 m)) (baseUnitBallPt m)) := by
  let e := stabilizerUOneBaseUnitBallPtEquiv m
  let P := Matrix.unitaryGroup (Fin 1) ℂ × Matrix.unitaryGroup (Fin m) ℂ
  have hcb (f : P → Matrix (Fin 1) (Fin 1) ℂ) (g : P → Matrix (Fin m) (Fin m) ℂ)
      (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun x ↦ blockDiagOneMatrix (f x) (g x)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [blockDiagOneMatrix, Matrix.submatrix_apply, Matrix.fromBlocks]
      rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂
      · exact (continuous_apply j₁).comp ((continuous_apply i₁).comp hf)
      · exact continuous_const
      · exact continuous_const
      · exact (continuous_apply j₂).comp ((continuous_apply i₂).comp hg)
  have hf : Continuous (fun p : P ↦ p.1.1) := continuous_subtype_val.comp continuous_fst
  have hg : Continuous (fun p : P ↦ p.2.1) := continuous_subtype_val.comp continuous_snd
  have hconj {k : ℕ} {h : P → Matrix (Fin k) (Fin k) ℂ} (hh : Continuous h) :
      Continuous (fun x ↦ (h x)ᴴ) := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hh))
  have hcont : Continuous (fun p : P ↦ e.symm p) := by
    rw [continuous_induced_rng, continuous_induced_rng, Units.continuous_iff]
    exact ⟨hcb _ _ hf hg, hcb _ _ (hconj hf) (hconj hg)⟩
  refine ⟨?_⟩; rw [← Set.range_eq_univ.mpr e.symm.surjective]; exact isCompact_range hcont
end BallAction
end KhtSignatureAndBall

section DivisionAnisotropy
private def rightMulEnd {B : Type u} [Ring B] (b : B) : Module.End B B where
  toFun x := x * b; map_add' x y := add_mul x y b
  map_smul' _ _ := by simp [smul_eq_mul, mul_assoc]
/-- Left `B`-linear endomorphisms of `B` are ring-isomorphic to `Bᵐᵒᵖ`. -/
def endEquivMulOpposite (B : Type u) [Ring B] : Module.End B B ≃+* Bᵐᵒᵖ where
  toFun f := MulOpposite.op (f 1); invFun b := rightMulEnd b.unop
  left_inv f := LinearMap.ext fun x ↦ by
    have hx : f x = f (x • (1 : B)) := by simp
    change x * f 1 = f x; rw [hx, LinearMap.map_smul, smul_eq_mul]
  right_inv b := by simp [rightMulEnd]
  map_mul' f g := by
    have hg : f (g 1) = f (g 1 • (1 : B)) := by simp
    change MulOpposite.op (f (g 1)) = MulOpposite.op (f 1) * MulOpposite.op (g 1)
    rw [hg, LinearMap.map_smul, smul_eq_mul, MulOpposite.op_mul]
  map_add' _ _ := by simp
/-- Evaluation of `endEquivMulOpposite` at `1`. -/
@[simp, grind =] theorem endEquivMulOpposite_apply (B : Type u) [Ring B] (f : Module.End B B) :
    endEquivMulOpposite B f = MulOpposite.op (f 1) := by rw [endEquivMulOpposite]; rfl
/-- Every nilpotent endomorphism of a module `V ≃ₗ[B] B` over a division ring `B` vanishes. -/
theorem no_nonzero_nilpotent_end_of_linearEquiv {B : Type u} {V : Type v}
    [DivisionRing B] [AddCommGroup V] [Module B V] (e : V ≃ₗ[B] B)
    {f : Module.End B V} (hf : IsNilpotent f) : f = 0 := by
  let f' : Module.End B B := e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap
  have hf' : IsNilpotent f' := by
    obtain ⟨k, hk⟩ := hf; refine ⟨k, ?_⟩
    have hpow : ∀ n : ℕ, (f' ^ n) = e.toLinearMap ∘ₗ (f ^ n) ∘ₗ e.symm.toLinearMap := fun n ↦ by
      induction n with
      | zero => apply LinearMap.ext; intro x; simp
      | succ n ih =>
        apply LinearMap.ext; intro x; rw [pow_succ, mul_apply_eq_comp, ih]
        simp only [f', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        rw [pow_succ, mul_apply_eq_comp]
    rw [hpow k, hk]; apply LinearMap.ext; intro x; simp
  have hf'0 : f' = 0 := (endEquivMulOpposite B).injective
    (by simpa using (hf'.map (endEquivMulOpposite B).toRingHom).eq_zero)
  apply LinearMap.ext; intro v; have hv := LinearMap.congr_fun hf'0 (e v)
  simp only [f', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.zero_apply] at hv; exact e.map_eq_zero_iff.mp hv
/-- Algebraic anisotropy: over a division ring `B`, a rank-1 free left `B`-module admits no
nonzero nilpotent `B`-linear endomorphisms. -/
theorem no_nonzero_nilpotent_end_of_division {B : Type u} {V : Type v}
    [DivisionRing B] [AddCommGroup V] [Module B V]
    (hdim : Module.finrank B V = 1) {f : Module.End B V} (hf : IsNilpotent f) : f = 0 := by
  have : Module.Free B V := Module.Free.of_divisionRing B V
  obtain ⟨e⟩ := (Module.nonempty_linearEquiv_iff_finrank_eq_one (R := B) (M := V)).mpr hdim
  exact no_nonzero_nilpotent_end_of_linearEquiv e.symm hf
/-- Non-division contrast witness on `M₂(ℚ)`: right multiplication by `Matrix.single 0 1 1`. -/
theorem exists_nonzero_nilpotent_end_matrix2 :
    ∃ f : Module.End (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ),
      IsNilpotent f ∧ f ≠ 0 := by
  let E₀₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  refine ⟨rightMulEnd E₀₁, ⟨2, LinearMap.ext fun X ↦ ?_⟩, fun hf ↦ ?_⟩
  · have hE2 : E₀₁ * E₀₁ = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [E₀₁, Matrix.mul_apply, Matrix.single]
    change (X * E₀₁) * E₀₁ = 0; rw [mul_assoc, hE2, mul_zero]
  · have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) (LinearMap.congr_fun hf 1)
    simp [rightMulEnd, E₀₁] at h01
end DivisionAnisotropy

/-! ## Section 3: PEL Hodge Cocharacter and Exact KHT Reflex Field -/
section ReflexFieldTheory
open NumberField NumberField.IsCMField
section GeneralReflex
variable {F : Type u} [Field F] [NumberField F] [IsCMField F]
/-- PEL reflex character `x ↦ ∑ φ ∈ Φ, p φ * φ x + q φ * conjEmbedding F φ x`. -/
@[expose] noncomputable def pelReflexChar (Φ : Finset (F →+* ℂ)) (p q : (F →+* ℂ) → ℕ) :
    F →ₗ[ℚ] ℂ where
  toFun x := ∑ φ ∈ Φ, ((p φ : ℂ) * φ x + (q φ : ℂ) * conjEmbedding F φ x)
  map_add' _ _ := by simp only [map_add, mul_add]; rw [← Finset.sum_add_distrib]
                     exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' _ _ := by
    simp only [Algebra.smul_def, eq_ratCast, map_mul, map_ratCast, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Definitional unfolding of `pelReflexChar`. -/
theorem pelReflexChar_def (Φ : Finset (F →+* ℂ)) (p q : (F →+* ℂ) → ℕ) : pelReflexChar Φ p q =
    fun x ↦ ∑ φ ∈ Φ, ((p φ : ℂ) * φ x + (q φ : ℂ) * conjEmbedding F φ x) := rfl
/-- Evaluation of `pelReflexChar` at `x : F`. -/
@[simp, grind =] theorem pelReflexChar_apply (Φ : Finset (F →+* ℂ)) (p q : (F →+* ℂ) → ℕ)
    (x : F) : pelReflexChar Φ p q x =
      ∑ φ ∈ Φ, ((p φ : ℂ) * φ x + (q φ : ℂ) * conjEmbedding F φ x) := rfl
/-- For `(p, q) = (1, 0)`, `pelReflexChar` agrees with `cmTrace`. -/
theorem pelReflexChar_eq_cmTrace_of_one_zero (Φ : Finset (F →+* ℂ)) :
    pelReflexChar Φ (fun _ ↦ 1) (fun _ ↦ 0) = cmTrace Φ := by
  ext x; simp [pelReflexChar_apply, cmTrace_apply]
/-- PEL reflex field `E(G, X) = ℚ(range (pelReflexChar Φ p q)) ⊆ ℂ`. -/
@[expose] noncomputable def pelReflexField (Φ : Finset (F →+* ℂ)) (p q : (F →+* ℂ) → ℕ) :
    Subfield ℂ := Subfield.closure (Set.range (pelReflexChar Φ p q))
/-- Definitional unfolding of `pelReflexField`. -/
theorem pelReflexField_def (Φ : Finset (F →+* ℂ)) (p q : (F →+* ℂ) → ℕ) :
    pelReflexField Φ p q = Subfield.closure (Set.range (pelReflexChar Φ p q)) := rfl
/-- Values of `pelReflexChar` lie in `pelReflexField`. -/
theorem pelReflexChar_mem_pelReflexField (Φ : Finset (F →+* ℂ)) (p q : (F →+* ℂ) → ℕ)
    (x : F) : pelReflexChar Φ p q x ∈ pelReflexField Φ p q := Subfield.subset_closure ⟨x, rfl⟩
/-- Subfield containment characterization for `pelReflexField`. -/
theorem pelReflexField_le_iff {Φ : Finset (F →+* ℂ)} {p q : (F →+* ℂ) → ℕ} {E : Subfield ℂ} :
    pelReflexField Φ p q ≤ E ↔ ∀ x : F, pelReflexChar Φ p q x ∈ E := by
  rw [pelReflexField_def, Subfield.closure_le]
  exact ⟨fun h x ↦ h ⟨x, rfl⟩, fun h _ ⟨x, hx⟩ ↦ hx ▸ h x⟩
/-- For `(p, q) = (1, 0)`, `pelReflexField` reduces to `traceReflexSubfield`. -/
theorem pelReflexField_eq_traceReflexSubfield_of_one_zero (Φ : Finset (F →+* ℂ)) :
    pelReflexField Φ (fun _ ↦ 1) (fun _ ↦ 0) = traceReflexSubfield Φ := by
  rw [pelReflexField_def, traceReflexSubfield_def, pelReflexChar_eq_cmTrace_of_one_zero]
/-- Upper bound: `pelReflexField Φ p q` lies inside the compositum `⨆ φ ∈ Φ, φ(F)`. -/
theorem pelReflexField_le_iSup_fieldRange (Φ : Finset (F →+* ℂ)) (p q : (F →+* ℂ) → ℕ) :
    pelReflexField Φ p q ≤ ⨆ φ ∈ Φ, φ.fieldRange := by
  rw [pelReflexField_le_iff]; intro x
  refine Subfield.sum_mem _ fun φ hφ ↦ Subfield.add_mem _
    (Subfield.mul_mem _ (natCast_mem _ (p φ)) (le_iSup₂
      (f := fun ψ (_ : ψ ∈ Φ) ↦ ψ.fieldRange) φ hφ ⟨x, rfl⟩))
    (Subfield.mul_mem _ (natCast_mem _ (q φ)) ?_)
  rw [conjEmbedding_def, RingHom.comp_apply]
  exact le_iSup₂ (f := fun ψ (_ : ψ ∈ Φ) ↦ ψ.fieldRange) φ hφ ⟨complexConj F x, rfl⟩
private theorem complexConj_eq_self_of_mem_maximalRealSubfield {x : F}
    (hx : x ∈ maximalRealSubfield F) : complexConj F x = x := by
  obtain ⟨φ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  exact φ₀.injective (by
    rw [complexEmbedding_complexConj]; exact (mem_maximalRealSubfield_iff x).mp hx φ₀)
private theorem mem_maximalRealSubfield_of_complexConj_eq_self {x : F}
    (hx : complexConj F x = x) : x ∈ maximalRealSubfield F :=
  (mem_maximalRealSubfield_iff x).mpr fun φ ↦ by
    change starRingEnd ℂ (φ x) = φ x; rw [← complexEmbedding_complexConj, hx]
private theorem cmTrace_maximalRealSubfield_eq {Φ : Finset (F →+* ℂ)}
    (hΦ : IsCMType F Φ) (a : maximalRealSubfield F) :
    cmTrace Φ (a : F) = (((Algebra.trace ℚ F (a : F) / 2 : ℚ) : ℂ)) := by
  have hsum := hΦ.cmTrace_add_conj_eq_trace (a : F)
  rw [show starRingEnd ℂ (cmTrace Φ (a : F)) = cmTrace Φ (a : F) by
    rw [← cmTrace_complexConj, complexConj_eq_self_of_mem_maximalRealSubfield a.2],
    ← two_mul] at hsum
  simpa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)] using congrArg (· / (2 : ℂ)) hsum
private theorem pelReflexChar_kht_real {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ} {n : ℕ}
    {p q : (F →+* ℂ) → ℕ} (hΦ : IsCMType F Φ) (hkht : IsKhtSignature Φ τ₁ n p q)
    (a : maximalRealSubfield F) :
    pelReflexChar Φ p q (a : F) = (((n : ℚ) * (Algebra.trace ℚ F (a : F) / 2) : ℚ) : ℂ) := by
  rw [pelReflexChar_apply]; have ha := complexConj_eq_self_of_mem_maximalRealSubfield a.2
  have hterm : ∀ φ ∈ Φ, (p φ : ℂ) * φ (a : F) + (q φ : ℂ) * conjEmbedding F φ (a : F) =
      (n : ℂ) * φ (a : F) := fun φ hφ ↦ by
    rw [conjEmbedding_def, RingHom.comp_apply]; change _ + _ * φ (complexConj F (a : F)) = _
    rw [ha, ← add_mul, show (p φ : ℂ) + (q φ : ℂ) = (n : ℂ) from by exact_mod_cast hkht.add_eq hφ]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← cmTrace_apply,
    cmTrace_maximalRealSubfield_eq hΦ a]; push_cast; ring
private theorem pelReflexChar_kht_imag_mul {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ} {n : ℕ}
    {p q : (F →+* ℂ) → ℕ} (hΦ : IsCMType F Φ) (hkht : IsKhtSignature Φ τ₁ n p q)
    {u : F} (hu_conj : complexConj F u = -u) (hconst : ∀ φ ∈ Φ, φ u = τ₁ u)
    (b : maximalRealSubfield F) : pelReflexChar Φ p q ((b : F) * u) =
      (2 * τ₁ (b : F) - (((n : ℚ) * (Algebra.trace ℚ F (b : F) / 2) : ℚ) : ℂ)) * τ₁ u := by
  classical
  rw [pelReflexChar_apply]; have hb := complexConj_eq_self_of_mem_maximalRealSubfield b.2
  have hterm : ∀ φ ∈ Φ, (p φ : ℂ) * φ ((b : F) * u) + (q φ : ℂ) * conjEmbedding F φ ((b : F) * u) =
      (if φ = τ₁ then 2 * τ₁ (b : F) * τ₁ u else 0) - (n : ℂ) * (φ (b : F) * τ₁ u) := by
    intro φ hφ; rw [map_mul, conjEmbedding_def, RingHom.comp_apply]
    change _ + _ * φ (complexConj F ((b : F) * u)) = _
    rw [map_mul, hb, hu_conj, map_mul, map_neg, hconst φ hφ]; by_cases h : φ = τ₁
    · subst h
      simp only [↓reduceIte, hkht.2.2.1, hkht.2.2.2.1, Nat.cast_one, Nat.cast_sub hkht.2.1]; ring
    · obtain ⟨hp, hq⟩ := hkht.2.2.2.2 φ hφ h; simp only [h, ↓reduceIte, hp, hq]; norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [hkht.1, ↓reduceIte]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← cmTrace_apply, cmTrace_maximalRealSubfield_eq hΦ b]
  push_cast; ring
private theorem exists_maximalReal_decomp {u : F} (hu : u ≠ 0) (hu_conj : complexConj F u = -u)
    (x : F) : ∃ a b : maximalRealSubfield F, x = (a : F) + (b : F) * u := by
  have h2 : (2 : F) ≠ 0 := by norm_num
  refine ⟨⟨(x + complexConj F x) / 2, mem_maximalRealSubfield_of_complexConj_eq_self <| by
      rw [map_div₀, map_ofNat, map_add, complexConj_apply_apply, add_comm]⟩,
    ⟨(x - complexConj F x) / (2 * u), mem_maximalRealSubfield_of_complexConj_eq_self <| by
      rw [map_div₀, map_mul, map_ofNat, hu_conj, map_sub, complexConj_apply_apply]
      field_simp [h2, hu]; ring⟩, ?_⟩; field_simp [h2, hu]; ring
/-- Every quadratic CM decomposition contains a nonzero purely imaginary element. -/
theorem exists_purelyImaginary_of_cmFieldQuadDecomposition (D : CMFieldQuadDecomposition F) :
    ∃ u : F, u ∈ D.imagQuad ∧ u ≠ 0 ∧ complexConj F u = -u := by
  obtain ⟨y, hy⟩ : ∃ y : D.imagQuad, complexConj D.imagQuad y ≠ y :=
    not_forall.mp fun h ↦ (@complexConj_ne_one D.imagQuad _ _ _) (AlgEquiv.ext h)
  have hne : complexConj F (y : F) ≠ (y : F) := fun h ↦ hy (Subtype.ext (D.conj_imagQuad y ▸ h))
  refine ⟨(y : F) - complexConj F (y : F),
    D.imagQuad.sub_mem y.2 (D.conj_imagQuad y ▸ (complexConj D.imagQuad y).2),
    sub_ne_zero.mpr hne.symm, ?_⟩; rw [map_sub, complexConj_apply_apply]; ring
/-- For any KHT signature on a lifted CM type, `pelReflexField Φ p q ≤ τ₁.fieldRange`. -/
theorem pelReflexField_le_fieldRange_of_kht {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ} {n : ℕ}
    {p q : (F →+* ℂ) → ℕ} (hΦ : IsCMType F Φ) (hkht : IsKhtSignature Φ τ₁ n p q)
    {u : F} (hu : u ≠ 0) (hu_conj : complexConj F u = -u) (hconst : ∀ φ ∈ Φ, φ u = τ₁ u) :
    pelReflexField Φ p q ≤ τ₁.fieldRange := by
  rw [pelReflexField_le_iff]; intro x; obtain ⟨a, b, rfl⟩ := exists_maximalReal_decomp hu hu_conj x
  rw [map_add, pelReflexChar_kht_real hΦ hkht a,
    pelReflexChar_kht_imag_mul hΦ hkht hu_conj hconst b]
  exact Subfield.add_mem _ (SubfieldClass.ratCast_mem _ _) (Subfield.mul_mem _
    (Subfield.sub_mem _ (Subfield.mul_mem _ (natCast_mem _ 2) ⟨(b : F), rfl⟩)
      (SubfieldClass.ratCast_mem _ _)) ⟨u, rfl⟩)
/-- Reflex field inclusion `pelReflexField Φ p q ≤ τ₁.fieldRange` from a CM decomposition. -/
theorem pelReflexField_le_fieldRange_of_kht_quad (D : CMFieldQuadDecomposition F)
    {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ} {n : ℕ} {p q : (F →+* ℂ) → ℕ}
    (hΦ : IsCMType F Φ) (hkht : IsKhtSignature Φ τ₁ n p q)
    (hconst : ∀ φ ∈ Φ, ∀ z ∈ D.imagQuad, φ z = τ₁ z) : pelReflexField Φ p q ≤ τ₁.fieldRange := by
  obtain ⟨u, hu_mem, hu0, hu_conj⟩ := exists_purelyImaginary_of_cmFieldQuadDecomposition D
  exact pelReflexField_le_fieldRange_of_kht hΦ hkht hu0 hu_conj fun φ hφ ↦ hconst φ hφ u hu_mem
/-- When `n = 2` and `d = Φ.card = 1` (imaginary quadratic `F`), `pelReflexField Φ p q = ⊥`. -/
theorem pelReflexField_eq_bot_of_n_eq_two_d_eq_one {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ}
    {p q : (F →+* ℂ) → ℕ} (hΦ : IsCMType F Φ) (hkht : IsKhtSignature Φ τ₁ 2 p q)
    (hd : Φ.card = 1) : pelReflexField Φ p q = ⊥ := by
  have hfinF : Module.finrank ℚ F = 2 := by rw [← hΦ.two_mul_card, hd]
  have hfinR : Module.finrank ℚ (maximalRealSubfield F) = 1 := by
    have := finrank_cmField_eq_two_mul_finrank_maximalRealSubfield (F := F); omega
  have hsurj : Function.Surjective (Algebra.linearMap ℚ (maximalRealSubfield F)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hfinR])).mp
      (algebraMap ℚ (maximalRealSubfield F)).injective
  obtain ⟨y, hy⟩ : ∃ y : F, complexConj F y ≠ y :=
    not_forall.mp fun h ↦ (@complexConj_ne_one F _ _ _) (AlgEquiv.ext h)
  let u := y - complexConj F y; have hu : u ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have hu_conj : complexConj F u = -u := by simp only [u, map_sub, complexConj_apply_apply]; ring
  have hconst : ∀ φ ∈ Φ, φ u = τ₁ u := fun φ hφ ↦ by
    obtain ⟨φ₀, rfl⟩ := Finset.card_eq_one.mp hd
    rw [Finset.mem_singleton.mp hφ, Finset.mem_singleton.mp hkht.1]
  rw [eq_bot_iff, pelReflexField_le_iff]; intro x
  obtain ⟨a, b, rfl⟩ := exists_maximalReal_decomp hu hu_conj x; obtain ⟨r, hr⟩ := hsurj b
  have hbr : (b : F) = (r : F) := by
    have hv := congrArg Subtype.val hr; simp only [Algebra.linearMap_apply] at hv
    exact_mod_cast hv.symm
  have htr : Algebra.trace ℚ F (b : F) = 2 * r := by
    rw [hbr, show (r : F) = algebraMap ℚ F r from by simp [eq_ratCast], Algebra.trace_algebraMap,
      hfinF]
    simp
  rw [map_add, pelReflexChar_kht_real hΦ hkht a,
    pelReflexChar_kht_imag_mul hΦ hkht hu_conj hconst b,
    show (2 * τ₁ (b : F) - (((2 : ℕ) : ℚ) * (Algebra.trace ℚ F (b : F) / 2) : ℚ)) = 0 by
      rw [htr, hbr]; simp, zero_mul, add_zero]; exact SubfieldClass.ratCast_mem ⊥ _
/-- Exact KHT reflex field: whenever `n ≥ 1`, `d = Φ.card ≥ 1`, and `n * d ≠ 2`,
`pelReflexField Φ p q = τ₁.fieldRange`. -/
theorem pelReflexField_eq_fieldRange_of_kht {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ} {n : ℕ}
    {p q : (F →+* ℂ) → ℕ} (hΦ : IsCMType F Φ) (hkht : IsKhtSignature Φ τ₁ n p q)
    (hnd : n * Φ.card ≠ 2) {u : F} (hu : u ≠ 0) (hu_conj : complexConj F u = -u)
    (hconst : ∀ φ ∈ Φ, φ u = τ₁ u) : pelReflexField Φ p q = τ₁.fieldRange := by
  refine le_antisymm (pelReflexField_le_fieldRange_of_kht hΦ hkht hu hu_conj hconst) ?_
  rintro _ ⟨x, rfl⟩; let E := pelReflexField Φ p q
  have htr1 : Algebra.trace ℚ F (1 : F) = 2 * (Φ.card : ℚ) := by
    rw [← map_one (algebraMap ℚ F), Algebra.trace_algebraMap, ← hΦ.two_mul_card]; simp
  have hu_mem : τ₁ u ∈ E := by
    have h1 := pelReflexChar_mem_pelReflexField Φ p q (((1 : maximalRealSubfield F) : F) * u)
    rw [pelReflexChar_kht_imag_mul hΦ hkht hu_conj hconst 1] at h1
    simp only [OneMemClass.coe_one, map_one, htr1] at h1
    let c₀ : ℚ := 2 - (n : ℚ) * (Φ.card : ℚ)
    have hq0 : c₀ ≠ 0 := fun h ↦ hnd <| by
      exact_mod_cast (by dsimp [c₀] at h; linarith : (n : ℚ) * Φ.card = 2)
    rw [show (2 * (1 : ℂ) - (((n : ℚ) * (2 * (Φ.card : ℚ) / 2) : ℚ) : ℂ)) = (c₀ : ℂ) by
      dsimp [c₀]; push_cast; ring] at h1
    have hinv := Subfield.mul_mem _ (SubfieldClass.ratCast_mem E c₀⁻¹) h1
    rwa [← mul_assoc, ← Rat.cast_mul, inv_mul_cancel₀ hq0, Rat.cast_one, one_mul] at hinv
  have hreal_mem : ∀ c : maximalRealSubfield F, τ₁ (c : F) ∈ E := fun c ↦ by
    have hc := pelReflexChar_mem_pelReflexField Φ p q ((c : F) * u)
    rw [pelReflexChar_kht_imag_mul hΦ hkht hu_conj hconst c] at hc
    have htu0 : τ₁ u ≠ 0 := fun h ↦ hu (τ₁.injective (by simpa using h))
    have hadd := Subfield.add_mem _ (by
      have hdiv := Subfield.div_mem _ hc hu_mem; rwa [mul_div_cancel_right₀ _ htu0] at hdiv)
      (SubfieldClass.ratCast_mem E ((n : ℚ) * (Algebra.trace ℚ F (c : F) / 2)))
    have hdiv2 := Subfield.div_mem _ hadd (natCast_mem E 2)
    simpa [show (2 * τ₁ (c : F) - (((n : ℚ) * (Algebra.trace ℚ F (c : F) / 2) : ℚ) : ℂ) +
        (((n : ℚ) * (Algebra.trace ℚ F (c : F) / 2) : ℚ) : ℂ)) / 2 = τ₁ (c : F) by
      field_simp [(by norm_num : (2 : ℂ) ≠ 0)]; ring] using hdiv2
  obtain ⟨a, b, rfl⟩ := exists_maximalReal_decomp hu hu_conj x; rw [map_add, map_mul]
  exact Subfield.add_mem _ (hreal_mem a) (Subfield.mul_mem _ (hreal_mem b) hu_mem)
/-- Exact KHT reflex field `pelReflexField Φ p q = τ₁.fieldRange` from a CM decomposition. -/
theorem pelReflexField_eq_fieldRange_of_kht_quad (D : CMFieldQuadDecomposition F)
    {Φ : Finset (F →+* ℂ)} {τ₁ : F →+* ℂ} {n : ℕ} {p q : (F →+* ℂ) → ℕ}
    (hΦ : IsCMType F Φ) (hkht : IsKhtSignature Φ τ₁ n p q) (hnd : n * Φ.card ≠ 2)
    (hconst : ∀ φ ∈ Φ, ∀ z ∈ D.imagQuad, φ z = τ₁ z) : pelReflexField Φ p q = τ₁.fieldRange := by
  obtain ⟨u, hu_mem, hu0, hu_conj⟩ := exists_purelyImaginary_of_cmFieldQuadDecomposition D
  exact pelReflexField_eq_fieldRange_of_kht hΦ hkht hnd hu0 hu_conj fun φ hφ ↦ hconst φ hφ u hu_mem
end GeneralReflex

section Witnesses
open NumberField NumberField.IsCMField
private theorem sqrtTwo_mul_I_sq : ((Real.sqrt 2 : ℂ) * Complex.I) ^ 2 = (-2 : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  rw [mul_pow, h2, Complex.I_sq]; norm_num
private noncomputable def subfieldSqrtNegTwo : Subfield ℂ where
  carrier := {z : ℂ | ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * ((Real.sqrt 2 : ℂ) * Complex.I)}
  mul_mem' := by rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩; refine ⟨a₁*a₂-2*b₁*b₂, a₁*b₂+b₁*a₂, ?_⟩
                 push_cast; linear_combination (b₁ * b₂ : ℂ) * sqrtTwo_mul_I_sq
  one_mem' := ⟨1, 0, by simp⟩; zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩; exact ⟨a₁+a₂, b₁+b₂, by push_cast; ring⟩
  neg_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨-a, -b, by push_cast; ring⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩; by_cases h0 : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h0; exact ⟨0, 0, by simp⟩
    · have hd : a ^ 2 + 2 * b ^ 2 ≠ 0 := fun _ ↦ h0 ⟨by nlinarith, by nlinarith⟩
      refine ⟨a / (a ^ 2 + 2 * b ^ 2), -b / (a ^ 2 + 2 * b ^ 2), inv_eq_of_mul_eq_one_right ?_⟩
      have hdiv : ((a / (a ^ 2 + 2 * b ^ 2) : ℚ) : ℂ) +
          ((-b / (a ^ 2 + 2 * b ^ 2) : ℚ) : ℂ) * ((Real.sqrt 2 : ℂ) * Complex.I) =
          ((a : ℂ) - (b : ℂ) * ((Real.sqrt 2 : ℂ) * Complex.I)) /
            ((a ^ 2 + 2 * b ^ 2 : ℚ) : ℂ) := by push_cast; ring
      have hnum : ((a : ℂ) + (b : ℂ) * ((Real.sqrt 2 : ℂ) * Complex.I)) *
          ((a : ℂ) - (b : ℂ) * ((Real.sqrt 2 : ℂ) * Complex.I)) =
          ((a ^ 2 + 2 * b ^ 2 : ℚ) : ℂ) := by
        push_cast; linear_combination -(b : ℂ) ^ 2 * sqrtTwo_mul_I_sq
      rw [hdiv, ← mul_div_assoc, hnum, div_self (by exact_mod_cast hd)]
private theorem cyc_ext (m : ℕ) [NeZero m] :
    IsCyclotomicExtension ({m} : Set ℕ) ℚ (CyclotomicField m ℚ) := by
  convert CyclotomicField.isCyclotomicExtension m ℚ
  exact Algebra.algebra_ext _ _ fun q ↦ RingHom.congr_fun (Subsingleton.elim _ _) q
private theorem isKht_ite {F : Type*} [Field F] [DecidableEq (F →+* ℂ)] {Φ : Finset (F →+* ℂ)}
    {τ₁ : F →+* ℂ} (hτ : τ₁ ∈ Φ) (n : ℕ) (hn : 1 ≤ n) : IsKhtSignature Φ τ₁ n
      (fun φ ↦ if φ = τ₁ then 1 else 0) (fun φ ↦ if φ = τ₁ then n - 1 else n) :=
  ⟨hτ, hn, by simp, by simp, fun _ _ h ↦ by simp [h]⟩
private theorem bot_lt_fieldRange_of_sq {K : Type*} [Field K] (τ : K →+* ℂ)
    {z : K} (hz : z ^ 2 = -1) : ⊥ < τ.fieldRange := by
  rw [bot_lt_iff_ne_bot]; intro hbot
  obtain ⟨r, hr⟩ := bot_le (a := Complex.ofRealHom.fieldRange)
    (hbot ▸ show τ z ∈ τ.fieldRange from ⟨z, rfl⟩)
  have hreal : (r : ℝ) ^ 2 = -1 := by exact_mod_cast (show (r : ℂ) ^ 2 = -1 by
    rw [show (r : ℂ) = τ z from hr, ← map_pow, hz, map_neg, map_one])
  nlinarith [sq_nonneg (r : ℝ)]
/-- Explicit `(n = 1, d = 2)` counterexample AND `(n = 3, d = 2)` positive witness on
`CyclotomicField 8 ℚ = ℚ(i, √2)`. -/
theorem cyclotomicEight_kht_witness :
    let F := CyclotomicField 8 ℚ
    ∃ (_ : IsCMField F) (Φ : Finset (F →+* ℂ)) (τ₁ : F →+* ℂ) (p₁ q₁ p₃ q₃ : (F →+* ℂ) → ℕ),
      IsCMType F Φ ∧ Φ.card = 2 ∧ IsKhtSignature Φ τ₁ 1 p₁ q₁ ∧
      pelReflexField Φ p₁ q₁ < τ₁.fieldRange ∧ IsKhtSignature Φ τ₁ 3 p₃ q₃ ∧
      pelReflexField Φ p₃ q₃ = τ₁.fieldRange ∧ ⊥ < pelReflexField Φ p₃ q₃ := by
  classical
  let K := CyclotomicField 8 ℚ; have := cyc_ext 8; have hcm : IsCMField K :=
    IsCyclotomicExtension.Rat.isCMField K (S := ({8} : Set ℕ)) ⟨8, rfl, by decide⟩
  let hζ := IsCyclotomicExtension.zeta_spec 8 ℚ K; let pb := hζ.powerBasis ℚ; let ζ := pb.gen
  have hmin : minpoly ℚ ζ = 1 + Polynomial.X ^ 4 := by
    have h8 := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (n := 2) Nat.prime_two
    norm_num at h8; rw [show ζ = IsCyclotomicExtension.zeta 8 ℚ K from hζ.powerBasis_gen ℚ,
      ← hζ.minpoly_eq_cyclotomic_of_irreducible
        (Polynomial.cyclotomic.irreducible_rat (by norm_num)), h8]; ring
  let ω₁ : ℂ := ((Real.sqrt 2 : ℂ) / 2) * (1 + Complex.I); let ω₂ : ℂ := -ω₁
  have hω₁_conj : starRingEnd ℂ ω₁ = ((Real.sqrt 2 : ℂ) / 2) * (1 - Complex.I) := by
    simp only [ω₁, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat, map_add, map_one,
      Complex.conj_I]; ring
  have hω₁_sq : ω₁ ^ 2 = Complex.I := by
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    rw [show ω₁ ^ 2 = ((Real.sqrt 2 : ℂ) ^ 2 / 4) * (1 + Complex.I) ^ 2 by simp [ω₁]; ring, hsq2]
    linear_combination Complex.I_sq / 2
  have hω₁_4 : ω₁ ^ 4 = -1 := by rw [show ω₁ ^ 4 = (ω₁ ^ 2) ^ 2 by ring, hω₁_sq, Complex.I_sq]
  let τ₁ : K →+* ℂ := (pb.lift ω₁ (by rw [hmin]; simp [Polynomial.aeval_X, hω₁_4])).toRingHom
  let τ₂ : K →+* ℂ := (pb.lift ω₂ (by
    rw [hmin]; simp [Polynomial.aeval_X, show ω₂ ^ 4 = ω₁ ^ 4 by dsimp [ω₂]; ring,
      hω₁_4])).toRingHom
  have hτ₁ζ : τ₁ ζ = ω₁ := pb.lift_gen _ _; have hτ₂ζ : τ₂ ζ = ω₂ := pb.lift_gen _ _
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hne_re : ∀ {φ ψ : K →+* ℂ}, (φ ζ).re ≠ (ψ ζ).re → φ ≠ ψ :=
    fun h1 h2 ↦ h1 (congrArg (fun f ↦ (f ζ).re) h2)
  have hne₁₂ : τ₁ ≠ τ₂ := hne_re <| by rw [hτ₁ζ, hτ₂ζ]; simp [ω₁, ω₂]; linarith
  let Φ : Finset (K →+* ℂ) := {τ₁, τ₂}; have hcardΦ : Φ.card = 2 := Finset.card_pair hne₁₂
  have hc1_ne2 : conjEmbedding K τ₁ ≠ τ₂ := hne_re <| by
    rw [conjEmbedding_apply, hτ₁ζ, hτ₂ζ, hω₁_conj]; simp [ω₁, ω₂]; linarith
  have hc2_ne1 : conjEmbedding K τ₂ ≠ τ₁ := hne_re <| by
    rw [conjEmbedding_apply, hτ₁ζ, hτ₂ζ, show starRingEnd ℂ ω₂ = -starRingEnd ℂ ω₁ from
      map_neg _ _, hω₁_conj]; simp [ω₁]; linarith
  have hdisj : Disjoint Φ (Φ.image (conjEmbedding K)) := Finset.disjoint_left.mpr fun φ hφ him ↦ by
    rcases Finset.mem_image.mp him with ⟨ψ, hψ, rfl⟩
    rcases Finset.mem_insert.mp hψ with rfl | hψ <;> rcases Finset.mem_insert.mp hφ with h1 | h2
    · exact conjEmbedding_ne_self _ τ₁ h1
    · exact hc1_ne2 (Finset.mem_singleton.mp h2)
    · exact hc2_ne1 (Finset.mem_singleton.mp hψ ▸ h1)
    · obtain rfl := Finset.mem_singleton.mp hψ; exact conjEmbedding_ne_self _ τ₂
        (Finset.mem_singleton.mp h2)
  have hfinF : Module.finrank ℚ K = 4 := by rw [IsCyclotomicExtension.finrank K
    (Polynomial.cyclotomic.irreducible_rat (n := 8) (by norm_num))]; decide
  have hCM : IsCMType K Φ := (isCMType_iff).mpr ⟨hdisj, Finset.eq_univ_of_card _ <| by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _
      (conjEmbedding_injective _), hcardΦ, NumberField.Embeddings.card, hfinF]⟩
  let u : K := ζ ^ 2
  have hu4 : u ^ 2 = -1 := eq_neg_of_add_eq_zero_right <| by
    have h0 := minpoly.aeval ℚ ζ
    rwa [hmin, map_add, map_one, map_pow, Polynomial.aeval_X,
      show ζ ^ 4 = u ^ 2 by simp only [u, ← pow_mul]] at h0
  have hu0 : u ≠ 0 := fun h ↦ by rw [h] at hu4; norm_num at hu4
  have hu_conj : complexConj K u = -u := τ₁.injective <| by rw [complexEmbedding_complexConj,
    map_neg, show τ₁ u = Complex.I by simp only [u, map_pow, hτ₁ζ, hω₁_sq], Complex.conj_I]
  have hconst : ∀ φ ∈ Φ, φ u = τ₁ u := fun φ hφ ↦ by
    rcases Finset.mem_insert.mp hφ with rfl | hφ; · rfl
    · rw [Finset.mem_singleton.mp hφ]; simp only [u, map_pow, hτ₁ζ, hτ₂ζ, ω₂, neg_sq, hω₁_sq]
  let p₁ : (K →+* ℂ) → ℕ := fun φ ↦ if φ = τ₁ then 1 else 0
  let q₁ : (K →+* ℂ) → ℕ := fun φ ↦ if φ = τ₁ then 0 else 1
  let p₃ : (K →+* ℂ) → ℕ := fun φ ↦ if φ = τ₁ then 1 else 0
  let q₃ : (K →+* ℂ) → ℕ := fun φ ↦ if φ = τ₁ then 2 else 3
  have hkht₁ := isKht_ite (Finset.mem_insert_self τ₁ {τ₂}) 1 le_rfl
  have hkht₃ := isKht_ite (Finset.mem_insert_self τ₁ {τ₂}) 3 (by norm_num)
  have hle_sub : pelReflexField Φ p₁ q₁ ≤ subfieldSqrtNegTwo := by
    rw [pelReflexField_le_iff]; intro x; rw [(pb.basis.sum_equivFun x).symm, map_sum]
    refine Subfield.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, Algebra.smul_def, eq_ratCast, pb.basis_eq_pow]
    refine Subfield.mul_mem _ ⟨pb.basis.equivFun x i, 0, by simp⟩ ?_
    have hdim : pb.dim = 4 := by simpa [pb] using (pb.finrank.symm.trans hfinF)
    have hval : ∀ j < 4, pelReflexChar Φ p₁ q₁ (ζ ^ j) ∈ subfieldSqrtNegTwo := fun j _ ↦ by
      rw [pelReflexChar_apply, Finset.sum_pair hne₁₂]
      simp only [p₁, q₁, ↓reduceIte, hne₁₂.symm, Nat.cast_one, Nat.cast_zero, one_mul,
        zero_mul, add_zero, zero_add, conjEmbedding_apply, map_pow, hτ₁ζ, hτ₂ζ]
      interval_cases j
      · exact ⟨2, 0, by norm_num⟩
      · refine ⟨0, 1, ?_⟩; rw [pow_one, pow_one, show ω₂ = -ω₁ from rfl, map_neg, hω₁_conj]
        simp only [ω₁]; push_cast; ring
      · exact ⟨0, 0, by rw [← map_pow, show ω₂ ^ 2 = Complex.I by
          rw [show ω₂ = -ω₁ from rfl, neg_sq, hω₁_sq], hω₁_sq, Complex.conj_I]; simp⟩
      · refine ⟨0, 1, ?_⟩; have h3 : ω₁ ^ 3 = ω₁ * Complex.I := by rw [pow_succ', hω₁_sq]
        have h3n : ω₂ ^ 3 = -(ω₁ * Complex.I) := by
          rw [show ω₂ = -ω₁ from rfl, neg_pow]; norm_num; exact h3
        rw [h3, ← map_pow, h3n, map_neg, map_mul, Complex.conj_I, mul_neg, neg_neg, hω₁_conj]
        simp only [ω₁]; push_cast; ring
    simpa [ζ] using hval (Fin.cast hdim i).val (Fin.isLt _)
  have hnot_sqrt2 : (Real.sqrt 2 : ℂ) ∉ subfieldSqrtNegTwo := fun ⟨a, _, hab⟩ ↦
    irrational_sqrt_two ⟨a, (by simpa using (congrArg Complex.re hab).symm : (a : ℝ) = Real.sqrt 2)⟩
  have hsqrt2_mem : (Real.sqrt 2 : ℂ) ∈ τ₁.fieldRange := by
    refine ⟨ζ + ζ ^ 3 * (-1 : K), ?_⟩
    have hω_inv : ω₁ ^ 3 * (-1 : ℂ) = starRingEnd ℂ ω₁ := by
      rw [pow_succ', hω₁_sq, hω₁_conj]; simp only [ω₁]
      linear_combination -(Real.sqrt 2 : ℂ) / 2 * Complex.I_sq
    rw [map_add, map_mul, map_pow, map_neg, map_one, hτ₁ζ, hω_inv, hω₁_conj]; simp only [ω₁]; ring
  have hlt₁ : pelReflexField Φ p₁ q₁ < τ₁.fieldRange := lt_of_le_of_ne
    (pelReflexField_le_fieldRange_of_kht hCM hkht₁ hu0 hu_conj hconst)
    fun heq ↦ hnot_sqrt2 (hle_sub (heq ▸ hsqrt2_mem))
  have heq₃ : pelReflexField Φ p₃ q₃ = τ₁.fieldRange :=
    pelReflexField_eq_fieldRange_of_kht hCM hkht₃ (by rw [hcardΦ]; decide) hu0 hu_conj hconst
  exact ⟨hcm, Φ, τ₁, p₁, q₁, p₃, q₃, hCM, hcardΦ, hkht₁, hlt₁, hkht₃, heq₃,
    heq₃ ▸ bot_lt_fieldRange_of_sq τ₁ hu4⟩
/-- Positive witnesses on `CyclotomicField 4 ℚ` (`d = 1`, `n = 2` vs `n = 3`). -/
theorem cyclotomicFour_kht_witness :
    let F := CyclotomicField 4 ℚ
    ∃ (_ : IsCMField F) (Φ : Finset (F →+* ℂ)) (τ₁ : F →+* ℂ) (p₂ q₂ p₃ q₃ : (F →+* ℂ) → ℕ),
      IsCMType F Φ ∧ Φ.card = 1 ∧ IsKhtSignature Φ τ₁ 2 p₂ q₂ ∧ pelReflexField Φ p₂ q₂ = ⊥ ∧
      pelReflexField Φ p₂ q₂ < τ₁.fieldRange ∧ IsKhtSignature Φ τ₁ 3 p₃ q₃ ∧
      pelReflexField Φ p₃ q₃ = τ₁.fieldRange ∧ ⊥ < pelReflexField Φ p₃ q₃ := by
  classical
  let K := CyclotomicField 4 ℚ; have := cyc_ext 4; have hcm : IsCMField K :=
    isCMField_cyclotomicField_four
  obtain ⟨Φ, hΦ⟩ := NumberField.IsCMField.exists_isCMType (K := K)
  have hfin : Module.finrank ℚ K = 2 := by rw [IsCyclotomicExtension.finrank K
    (Polynomial.cyclotomic.irreducible_rat (n := 4) (by norm_num))]; decide
  have hcard : Φ.card = 1 := by have := hΦ.two_mul_card; omega
  obtain ⟨τ₁, hτ₁⟩ := hΦ.nonempty
  let p₂ : (K →+* ℂ) → ℕ := fun φ ↦ if φ = τ₁ then 1 else 0
  let q₂ : (K →+* ℂ) → ℕ := fun φ ↦ if φ = τ₁ then 1 else 2
  let p₃ : (K →+* ℂ) → ℕ := fun φ ↦ if φ = τ₁ then 1 else 0
  let q₃ : (K →+* ℂ) → ℕ := fun φ ↦ if φ = τ₁ then 2 else 3
  have hkht₂ := isKht_ite hτ₁ 2 (by norm_num); have hkht₃ := isKht_ite hτ₁ 3 (by norm_num)
  have heq₂ : pelReflexField Φ p₂ q₂ = ⊥ :=
    pelReflexField_eq_bot_of_n_eq_two_d_eq_one hΦ hkht₂ hcard
  let ζ := IsCyclotomicExtension.zeta 4 ℚ K; have hζ_pr := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have hζ4 : ζ ^ 4 = 1 := hζ_pr.pow_eq_one
  have hζ0 : ζ ≠ 0 := fun h ↦ by rw [h] at hζ4; norm_num at hζ4
  have hζ_sq : ζ ^ 2 = -1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by
    rw [show (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = ζ ^ 4 - 1 by ring, hζ4, sub_self])).resolve_left
    (sub_ne_zero.mpr fun h ↦ absurd ((hζ_pr.pow_eq_one_iff_dvd 2).mp h) (by norm_num)))
  have hu_conj : complexConj K ζ = -ζ := τ₁.injective <| by
    rw [complexEmbedding_complexConj, map_neg]
    have hsqC : (τ₁ ζ) ^ 2 = -1 := by rw [← map_pow, hζ_sq, map_neg, map_one]
    have hre : (τ₁ ζ).re = 0 := by
      have h1 := congrArg Complex.re hsqC; have h2 := congrArg Complex.im hsqC
      simp only [sq, Complex.mul_re, Complex.neg_re, Complex.one_re] at h1
      simp only [sq, Complex.mul_im, Complex.neg_im, Complex.one_im] at h2
      rcases mul_eq_zero.mp (by linarith : (τ₁ ζ).re * (τ₁ ζ).im = 0) with hr | hi <;>
        [exact hr; nlinarith]
    apply Complex.ext <;> simp [hre]
  have hconst : ∀ φ ∈ Φ, φ ζ = τ₁ ζ := fun φ hφ ↦ by
    obtain ⟨φ₀, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Finset.mem_singleton.mp hφ, Finset.mem_singleton.mp hτ₁]
  have heq₃ : pelReflexField Φ p₃ q₃ = τ₁.fieldRange :=
    pelReflexField_eq_fieldRange_of_kht hΦ hkht₃ (by rw [hcard]; decide) hζ0 hu_conj hconst
  have hbot_lt := bot_lt_fieldRange_of_sq τ₁ hζ_sq
  exact ⟨hcm, Φ, τ₁, p₂, q₂, p₃, q₃, hΦ, hcard, hkht₂, heq₂, heq₂ ▸ hbot_lt, hkht₃, heq₃,
    heq₃ ▸ hbot_lt⟩
end Witnesses
end ReflexFieldTheory
end UnitaryPELShimura
