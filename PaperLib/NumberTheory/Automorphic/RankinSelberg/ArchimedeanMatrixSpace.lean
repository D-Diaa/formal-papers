/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.UnitaryPeterssonSchur
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Archimedean Matrix Bump Functions, Open Compact Level Measures, and Coset $L^2$ Domination

Under standard Lean axioms, building on
`PaperLib.NumberTheory.Automorphic.RankinSelberg.UnitaryPeterssonSchur`, this module
develops archimedean
matrix bump functions on the Minkowski matrix space $\mathrm{ArchMixedMat}(F, n)$, normalized Borel
probability Haar measures on open compact finite-adele level subgroups $K_f \le
\mathrm{GL}_n(\mathbb{A}_{F, f})$ with left-, right-, and conjugation-invariance laws, compact $L^2$
domination by right-invariant coset measures, and smoothness of archimedean matrix Jacobians:

1. **Archimedean matrix test functions, open compact level subgroups, and smoothing operators**:
   `AutomorphicForm.ArchMixedMat`, `AutomorphicForm.archInfToMixedMat`,
   `AutomorphicForm.archMixedToInfGL`, `AutomorphicForm.realToInfAdele`,
   `AutomorphicForm.unipotentInfGL`, `AutomorphicForm.IsAdmissibleArchBump`,
   `AutomorphicForm.IsOpenCompactSubgroup`, `AutomorphicForm.openCompactProbMeasure`, and
   `AutomorphicForm.archCompactSmoothOp`.
2. **Invariance of compact level probability measures, coset $L^2$ domination, and matrix
   Jacobians**:
   `AutomorphicForm.openCompactProbMeasure_univ_eq_one`,
   `AutomorphicForm.openCompactProbMeasure_compl_eq_zero`,
   `AutomorphicForm.map_conj_openCompactProbMeasure`,
   `AutomorphicForm.map_mul_left_mem_openCompactProbMeasure`,
   `AutomorphicForm.map_mul_right_mem_openCompactProbMeasure`,
   `AutomorphicForm.compactL2Bound_of_rightInvariantCosetMeasure`,
   `AutomorphicForm.archGLLocus`, `AutomorphicForm.leftMulMixedLin`,
   `AutomorphicForm.leftMulMixedCLE`, and `AutomorphicForm.contDiff_det_leftMulMixedLin`.

## Main declarations

- `AutomorphicForm.ArchMixedMat`, `AutomorphicForm.archInfToMixedMat`,
  `AutomorphicForm.archMixedToInfGL`, `AutomorphicForm.realToInfAdele`,
  `AutomorphicForm.unipotentInfGL`, `AutomorphicForm.IsAdmissibleArchBump`,
  `AutomorphicForm.IsOpenCompactSubgroup`, `AutomorphicForm.openCompactProbMeasure`,
  `AutomorphicForm.archCompactSmoothOp`.
- `AutomorphicForm.openCompactProbMeasure_univ_eq_one`,
  `AutomorphicForm.openCompactProbMeasure_compl_eq_zero`,
  `AutomorphicForm.map_conj_openCompactProbMeasure`,
  `AutomorphicForm.map_mul_left_mem_openCompactProbMeasure`,
  `AutomorphicForm.map_mul_right_mem_openCompactProbMeasure`,
  `AutomorphicForm.compactL2Bound_of_rightInvariantCosetMeasure`,
  `AutomorphicForm.archGLLocus`, `AutomorphicForm.leftMulMixedLin`,
  `AutomorphicForm.leftMulMixedCLE`, `AutomorphicForm.contDiff_det_leftMulMixedLin`.

## Source clarifications

None.
-/

public noncomputable section

open Complex Filter Function IsDedekindDomain MeasureTheory Matrix NumberField Set Topology
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace Matrix
open scoped MatrixGroups NNReal NumberField nonZeroDivisors Pointwise RestrictedProduct

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg

/-- Classical `Fintype` instance on real infinite places of a number field `F`, scoped to
`AutomorphicForm`. -/
scoped instance instFintypeIsRealAMS {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of a number field `F`, scoped to
`AutomorphicForm`. -/
scoped instance instFintypeIsComplexAMS {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-! ### 1. Archimedean Matrix Space, Open Compact Subgroups, and Smoothing Operators -/

section ArchConvDefs

/-- Finite-dimensional real normed space of $n \times n$ matrices over the Minkowski mixed space
$\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}$ of a number field $F$. -/
abbrev ArchMixedMat (F : Type*) [Field F] (n : ℕ) : Type _ :=
  Fin n → Fin n → mixedEmbedding.mixedSpace F

/-- Borel measurable-space compatibility on `ArchMixedMat F n`, scoped to `AutomorphicForm`. -/
scoped instance instBorelSpaceArchMixedMat {F : Type*} [Field F] [NumberField F] {n : ℕ} :
    BorelSpace (ArchMixedMat F n) := by
  have _ : SecondCountableTopology ℂ :=
    Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology
  have _ : Countable {w : InfinitePlace F // w.IsReal} :=
    @Finite.to_countable _ (Finite.of_fintype _)
  have _ : Countable {w : InfinitePlace F // w.IsComplex} :=
    @Finite.to_countable _ (Finite.of_fintype _)
  have _ : SecondCountableTopology ({w : InfinitePlace F // w.IsReal} → ℝ) := inferInstance
  have _ : SecondCountableTopology ({w : InfinitePlace F // w.IsComplex} → ℂ) := inferInstance
  have _ : BorelSpace (mixedEmbedding.mixedSpace F) := Prod.borelSpace
  have _ : SecondCountableTopology (mixedEmbedding.mixedSpace F) := inferInstance
  have _ : BorelSpace (Fin n → mixedEmbedding.mixedSpace F) := Pi.borelSpace
  have _ : SecondCountableTopology (Fin n → mixedEmbedding.mixedSpace F) := inferInstance
  exact Pi.borelSpace

/-- Canonical embedding $g_\infty \mapsto M(g_\infty)$ of $\mathrm{GL}_n(F_\infty)$ into
`ArchMixedMat F n` via `InfiniteAdeleRing.ringEquiv_mixedSpace`. -/
def archInfToMixedMat {F : Type*} [Field F] {n : ℕ}
    (g : GL (Fin n) (InfiniteAdeleRing F)) : ArchMixedMat F n :=
  fun i j ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (g.val i j)

@[simp, grind =]
theorem archInfToMixedMat_apply {F : Type*} [Field F] {n : ℕ}
    (g : GL (Fin n) (InfiniteAdeleRing F)) (i j : Fin n) :
    archInfToMixedMat g i j = InfiniteAdeleRing.ringEquiv_mixedSpace F (g.val i j) := by
  rfl

/-- Diagonal real scalar embedding $\mathbb{R} \to F_\infty$ induced by
`InfiniteAdeleRing.ringEquiv_mixedSpace`. -/
def realToInfAdele (F : Type*) [Field F] : ℝ →+* InfiniteAdeleRing F :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm.toRingHom.comp
    (RingHom.prod (RingHom.pi fun _ ↦ RingHom.id ℝ) (RingHom.pi fun _ ↦ Complex.ofRealHom))

theorem ringEquiv_mixedSpace_realToInfAdele {F : Type*} [Field F] (t : ℝ) :
    InfiniteAdeleRing.ringEquiv_mixedSpace F (realToInfAdele F t) =
      t • (1 : mixedEmbedding.mixedSpace F) := by
  change InfiniteAdeleRing.ringEquiv_mixedSpace F
    ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
      ((RingHom.prod (RingHom.pi fun _ ↦ RingHom.id ℝ)
        (RingHom.pi fun _ ↦ Complex.ofRealHom)) t)) =
    t • (1 : mixedEmbedding.mixedSpace F)
  rw [(InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply]
  refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_)
  · change t = t * 1
    ring
  · change (t : ℂ) = (t : ℂ) * 1
    ring

/-- One-parameter archimedean unipotent subgroup element $I_n + t X \in \mathrm{GL}_n(F_\infty)$
associated to a nilpotent matrix $X \in \mathrm{Mat}_n(F_\infty)$ with $X^n = 0$ and $t \in
\mathbb{R}$. -/
def unipotentInfGL {F : Type*} [Field F] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F)) (hX : X ^ n = 0) (t : ℝ) :
    GL (Fin n) (InfiniteAdeleRing F) := by
  let c : InfiniteAdeleRing F := realToInfAdele F t
  have hpow : (-(c • X)) ^ n = 0 := by
    rw [show -(c • X) = (-c) • X from (neg_smul c X).symm, smul_pow, hX, smul_zero]
  have hm₁ : (1 + c • X) * ∑ k ∈ Finset.range n, (-(c • X)) ^ k = 1 := by
    simpa [sub_neg_eq_add, hpow] using mul_neg_geom_sum (-(c • X)) n
  have hm₂ : (∑ k ∈ Finset.range n, (-(c • X)) ^ k) * (1 + c • X) = 1 := by
    simpa [sub_neg_eq_add, hpow] using geom_sum_mul_neg (-(c • X)) n
  exact
    { val := 1 + c • X
      inv := ∑ k ∈ Finset.range n, (-(c • X)) ^ k
      val_inv := hm₁
      inv_val := hm₂ }

@[simp, grind =]
theorem coe_unipotentInfGL {F : Type*} [Field F] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F)) (hX : X ^ n = 0) (t : ℝ) :
    (unipotentInfGL X hX t).val = 1 + realToInfAdele F t • X := by
  rfl

theorem coe_inv_unipotentInfGL {F : Type*} [Field F] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F)) (hX : X ^ n = 0) (t : ℝ) :
    ((unipotentInfGL X hX t)⁻¹).val = ∑ k ∈ Finset.range n, (-(realToInfAdele F t • X)) ^ k := by
  rfl

private def mixedMatToInfMat {F : Type*} [Field F] {n : ℕ}
    (A : ArchMixedMat F n) : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F) :=
  Matrix.of fun i j ↦ (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (A i j)

/-- A function $\psi : \mathrm{ArchMixedMat}(F, n) \to \mathbb{C}$ is an admissible archimedean
bump if it is $C^\infty$-smooth over $\mathbb{R}$, compactly supported, and supported inside the
locus of invertible matrices in $\mathrm{Mat}_n(F_\infty)$. -/
def IsAdmissibleArchBump {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (ψ : ArchMixedMat F n → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧
  HasCompactSupport ψ ∧
  ∀ A ∈ tsupport ψ,
    IsUnit (Matrix.of (fun i j ↦ (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (A i j))).det

theorem isAdmissibleArchBump_iff {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {ψ : ArchMixedMat F n → ℂ} :
    IsAdmissibleArchBump ψ ↔
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      HasCompactSupport ψ ∧
      ∀ A ∈ tsupport ψ,
        IsUnit (Matrix.of (fun i j ↦
          (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (A i j))).det :=
  Iff.rfl

/-- A subgroup $K_f$ of a topological group $G$ is an open compact subgroup if its underlying
carrier is both open and compact in $G$. -/
def IsOpenCompactSubgroup {G : Type*} [TopologicalSpace G] [Group G] (K : Subgroup G) : Prop :=
  IsOpen (K : Set G) ∧ IsCompact (K : Set G)

theorem isOpenCompactSubgroup_iff {G : Type*} [TopologicalSpace G] [Group G]
    {K : Subgroup G} :
    IsOpenCompactSubgroup K ↔ IsOpen (K : Set G) ∧ IsCompact (K : Set G) :=
  Iff.rfl

/-- Totalized inverse embedding $M \mapsto g_\infty(M) \in \mathrm{GL}_n(F_\infty)$ sending every
matrix in `ArchMixedMat F n` with invertible determinant in $F_\infty^\times$ to the corresponding
unit in $\mathrm{GL}_n(F_\infty)$ (and non-invertible matrices to $1$). -/
def archMixedToInfGL {F : Type*} [Field F] {n : ℕ}
    (A : ArchMixedMat F n) : GL (Fin n) (InfiniteAdeleRing F) := by
  classical
  exact if h : IsUnit (mixedMatToInfMat A).det then
    { val := mixedMatToInfMat A
      inv := ((h.unit⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) •
        (mixedMatToInfMat A).adjugate
      val_inv := by
        have hdet : (mixedMatToInfMat A).det = (h.unit : InfiniteAdeleRing F) :=
          h.unit_spec.symm
        let u_inv : InfiniteAdeleRing F := ((h.unit⁻¹ : (InfiniteAdeleRing F)ˣ) : _)
        calc mixedMatToInfMat A * (u_inv • (mixedMatToInfMat A).adjugate)
            = u_inv • ((mixedMatToInfMat A).det •
                (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F))) := by
              rw [Matrix.mul_smul, Matrix.mul_adjugate]
          _ = u_inv • ((h.unit : InfiniteAdeleRing F) • 1) :=
              congrArg (fun d ↦ u_inv • (d • (1 : Matrix (Fin n) (Fin n) _))) hdet
          _ = 1 := by
              rw [smul_smul]
              change (((h.unit⁻¹ * h.unit : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) •
                (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F))) = 1
              rw [inv_mul_cancel, Units.val_one, one_smul]
      inv_val := by
        have hdet : (mixedMatToInfMat A).det = (h.unit : InfiniteAdeleRing F) :=
          h.unit_spec.symm
        let u_inv : InfiniteAdeleRing F := ((h.unit⁻¹ : (InfiniteAdeleRing F)ˣ) : _)
        calc (u_inv • (mixedMatToInfMat A).adjugate) * mixedMatToInfMat A
            = u_inv • ((mixedMatToInfMat A).det •
                (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F))) := by
              rw [Matrix.smul_mul, Matrix.adjugate_mul]
          _ = u_inv • ((h.unit : InfiniteAdeleRing F) • 1) :=
              congrArg (fun d ↦ u_inv • (d • (1 : Matrix (Fin n) (Fin n) _))) hdet
          _ = 1 := by
              rw [smul_smul]
              change (((h.unit⁻¹ * h.unit : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) •
                (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F))) = 1
              rw [inv_mul_cancel, Units.val_one, one_smul] }
  else 1

/-- Integral finite-adele matrix subgroup $\mathrm{GL}_n(\widehat{\mathcal{O}}_F) \le
\mathrm{GL}_n(\mathbb{A}_{F, f})$. -/
def integralFinGL (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) where
  carrier := {k | (∀ i j, k.val i j ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F) ∧
    (∀ i j, (k⁻¹).val i j ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F)}
  one_mem' := ⟨fun i j ↦ by
      by_cases h : i = j
      · subst h
        simp
      · simp [Matrix.one_apply_ne h],
    fun i j ↦ by
      rw [inv_one]
      by_cases h : i = j
      · subst h
        simp
      · simp [Matrix.one_apply_ne h]⟩
  mul_mem' := by
    rintro a b ⟨ha, hai⟩ ⟨hb, hbi⟩
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply]
      exact (FiniteAdeleRing.integralAdeles (𝓞 F) F).sum_mem
        fun l _ ↦ (FiniteAdeleRing.integralAdeles (𝓞 F) F).mul_mem (ha i l) (hb l j)
    · rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply]
      exact (FiniteAdeleRing.integralAdeles (𝓞 F) F).sum_mem
        fun l _ ↦ (FiniteAdeleRing.integralAdeles (𝓞 F) F).mul_mem (hbi i l) (hai l j)
  inv_mem' := fun ⟨ha, hai⟩ ↦ ⟨hai, ha⟩

theorem mem_integralFinGL_iff {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)} :
    k ∈ integralFinGL F n ↔
      (∀ i j, k.val i j ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F) ∧
      (∀ i j, (k⁻¹).val i j ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F) := by
  rfl

theorem isOpenCompactSubgroup_integralFinGL (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    IsOpenCompactSubgroup (integralFinGL F n) := by
  have hset : (integralFinGL F n : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) =
      (⋂ (i : Fin n) (j : Fin n),
        {k | k.val i j ∈ (FiniteAdeleRing.integralAdeles (𝓞 F) F :
          Set (FiniteAdeleRing (𝓞 F) F))}) ∩
      (⋂ (i : Fin n) (j : Fin n),
        {k | (k⁻¹).val i j ∈ (FiniteAdeleRing.integralAdeles (𝓞 F) F :
          Set (FiniteAdeleRing (𝓞 F) F))}) := by
    ext k
    simp [integralFinGL, Set.mem_inter_iff, Set.mem_iInter]
  have hc_val : ∀ i j : Fin n,
      Continuous (fun k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ↦ k.val i j) :=
    fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_val : Continuous fun k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ↦ k.val))
  have hc_inv : ∀ i j : Fin n,
      Continuous (fun k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ↦ (k⁻¹).val i j) :=
    fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_coe_inv :
        Continuous fun k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ↦ (k⁻¹).val))
  have hopen : IsOpen (integralFinGL F n : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) := by
    rw [hset]
    exact (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      (FiniteAdeleRing.isOpen_integralAdeles (𝓞 F) F).preimage (hc_val i j)).inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
        (FiniteAdeleRing.isOpen_integralAdeles (𝓞 F) F).preimage (hc_inv i j))
  refine ⟨hopen, ?_⟩
  let box : Set (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦
      (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F))
  have hbox_comp : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 F) (K := F)
  have hprod_comp : IsCompact (box ×ˢ (MulOpposite.op '' box)) :=
    hbox_comp.prod (hbox_comp.image MulOpposite.continuous_op)
  have hemb := Units.isClosedEmbedding_embedProduct
    (α := Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F))
  have hpre_eq : Units.embedProduct _ ⁻¹' (box ×ˢ (MulOpposite.op '' box)) =
      (integralFinGL F n : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) := by
    ext k
    constructor
    · rintro ⟨hk, _, hki, h_op⟩
      have hki_eq : (k⁻¹).val = _ := (MulOpposite.op_inj.mp h_op).symm
      exact ⟨fun i j ↦ hk i trivial j trivial, fun i j ↦ hki_eq ▸ hki i trivial j trivial⟩
    · rintro ⟨hk, hki⟩
      exact ⟨fun i _ j _ ↦ hk i j, (k⁻¹).val, fun i _ j _ ↦ hki i j, rfl⟩
  rw [← hpre_eq]
  exact hemb.isCompact_preimage hprod_comp

/-- Canonical left-Haar Borel measure on $\mathrm{GL}_n(\mathbb{A}_{F, f})$ normalized on
$\mathrm{GL}_n(\widehat{\mathcal{O}}_F)$, used internally to build normalized level measures and
adelic product Haar measures. -/
def finGLHaarMeasure (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    @Measure (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
      (borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) := by
  let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
  have _ : BorelSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) := ⟨rfl⟩
  have _ : LocallyCompactSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    locallyCompactSpace_finiteAdeleGL F n
  obtain ⟨hopen, hcomp⟩ := isOpenCompactSubgroup_integralFinGL F n
  let K₀ : TopologicalSpace.PositiveCompacts (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    ⟨⟨(integralFinGL F n : Set _), hcomp⟩,
      hopen.interior_eq.symm ▸ ⟨1, (integralFinGL F n).one_mem⟩⟩
  exact Measure.haarMeasure K₀

theorem isHaarMeasure_finGLHaarMeasure (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    Measure.IsHaarMeasure (finGLHaarMeasure F n) := by
  let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
  have _ : BorelSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) := ⟨rfl⟩
  have _ : LocallyCompactSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    locallyCompactSpace_finiteAdeleGL F n
  dsimp only [finGLHaarMeasure]
  infer_instance

/-- Normalized Borel probability Haar measure on an open compact subgroup $K_f \le
\mathrm{GL}_n(\mathbb{A}_{F, f})$, realized as a supported Borel measure on
$\mathrm{GL}_n(\mathbb{A}_{F, f})$. -/
def openCompactProbMeasure {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) :
    @Measure (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
      (borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) := by
  let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
  let μf := finGLHaarMeasure F n
  exact (μf (Kf : Set _))⁻¹ • μf.restrict (Kf : Set _)

theorem openCompactProbMeasure_def {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) :
    let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    openCompactProbMeasure Kf =
      (finGLHaarMeasure F n (Kf : Set _))⁻¹ • (finGLHaarMeasure F n).restrict (Kf : Set _) := by
  rfl

theorem openCompactProbMeasure_univ_eq_one {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf) :
    let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    openCompactProbMeasure Kf Set.univ = 1 := by
  let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
  have _ := isHaarMeasure_finGLHaarMeasure F n
  have hpos : finGLHaarMeasure F n (Kf : Set _) ≠ 0 :=
    (hKf.1.measure_pos (finGLHaarMeasure F n) ⟨1, Kf.one_mem⟩).ne'
  have hlt : finGLHaarMeasure F n (Kf : Set _) ≠ ⊤ := hKf.2.measure_lt_top.ne
  rw [openCompactProbMeasure_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpos hlt

theorem openCompactProbMeasure_compl_eq_zero {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf) :
    let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    openCompactProbMeasure Kf (Kf : Set _)ᶜ = 0 := by
  let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
  have _ : BorelSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) := ⟨rfl⟩
  rw [openCompactProbMeasure_def, smul_apply,
    Measure.restrict_apply hKf.1.isClosed_compl.measurableSet,
    Set.compl_inter_self, measure_empty, smul_zero]

theorem map_mul_left_mem_openCompactProbMeasure {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    {k₀ : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)} (hk₀ : k₀ ∈ Kf) :
    let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    Measure.map (k₀ * ·) (openCompactProbMeasure Kf) = openCompactProbMeasure Kf := by
  let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
  have _ : BorelSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) := ⟨rfl⟩
  have _ := isHaarMeasure_finGLHaarMeasure F n
  have hm : Measurable (k₀ * ·) := (continuous_const.mul continuous_id).measurable
  ext S hS
  rw [Measure.map_apply hm hS, openCompactProbMeasure_def, smul_apply, smul_apply,
    Measure.restrict_apply (hm hS), Measure.restrict_apply hS, smul_eq_mul, smul_eq_mul]
  have hinter : ((k₀ * ·) ⁻¹' S) ∩ (Kf : Set _) = (k₀ * ·) ⁻¹' (S ∩ (Kf : Set _)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe]
    exact ⟨fun ⟨hxS, hxK⟩ ↦ ⟨hxS, Kf.mul_mem hk₀ hxK⟩,
      fun ⟨hxS, hkxK⟩ ↦ ⟨hxS, by
        have hm' := Kf.mul_mem (Kf.inv_mem hk₀) hkxK
        rwa [inv_mul_cancel_left] at hm'⟩⟩
  rw [hinter, ← Measure.map_apply hm (hS.inter hKf.1.measurableSet),
    map_mul_left_eq_self (finGLHaarMeasure F n) k₀]


theorem map_conj_openCompactProbMeasure {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (hf : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    Measure.map (fun k ↦ hf⁻¹ * k * hf) (openCompactProbMeasure Kf) =
      openCompactProbMeasure (Kf.map (MulAut.conj hf⁻¹).toMonoidHom) := by
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_fin := borel G_fin
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : LocallyCompactSpace G_fin := locallyCompactSpace_finiteAdeleGL F n
  let μf := finGLHaarMeasure F n
  have _ : Measure.IsHaarMeasure μf := isHaarMeasure_finGLHaarMeasure F n
  let rMul : G_fin ≃ₜ G_fin := Homeomorph.mulRight hf
  let μr : Measure G_fin := Measure.map rMul μf
  have _ : Measure.IsMulLeftInvariant μr := by
    refine ⟨fun g ↦ ?_⟩
    have hm_g : Measurable (g * ·) := (continuous_const.mul continuous_id).measurable
    rw [Measure.map_map hm_g rMul.continuous.measurable]
    have hcomm : (g * ·) ∘ rMul = rMul ∘ (g * ·) := funext fun x ↦ (mul_assoc g x hf).symm
    rw [hcomm, ← Measure.map_map rMul.continuous.measurable hm_g, map_mul_left_eq_self μf g]
  have _ : Measure.IsOpenPosMeasure μr := by
    refine ⟨fun O hO hOne ↦ ?_⟩
    rw [Measure.map_apply rMul.continuous.measurable hO.measurableSet]
    exact ((hO.preimage rMul.continuous).measure_pos μf (hOne.preimage rMul.surjective)).ne'
  have _ : IsFiniteMeasureOnCompacts μr := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.map_apply rMul.continuous.measurable hK.isClosed.measurableSet]
    exact (rMul.isClosedEmbedding.isCompact_preimage hK).measure_lt_top
  have _ : Measure.IsHaarMeasure μr := ⟨⟩
  let c : ℝ≥0 := Measure.haarScalarFactor μr μf
  have hc_pos : (c : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (Measure.haarScalarFactor_pos_of_isHaarMeasure μr μf).ne'
  have hc_top : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  let Kf' : Subgroup G_fin := Kf.map (MulAut.conj hf⁻¹).toMonoidHom
  let cHom : G_fin ≃ₜ G_fin :=
    (Homeomorph.mulLeft hf⁻¹).trans (Homeomorph.mulRight hf)
  have hconj_eq : ∀ y : G_fin, MulAut.conj hf⁻¹ y = cHom y := fun y ↦ by
    change hf⁻¹ * y * (hf⁻¹)⁻¹ = hf⁻¹ * y * hf
    rw [inv_inv]
  have himg_Kf' : (Kf' : Set G_fin) = cHom '' (Kf : Set G_fin) := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (hconj_eq y).symm.trans hyx⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (hconj_eq y).trans hyx⟩⟩
  have hKf'_open : IsOpen (Kf' : Set G_fin) := himg_Kf' ▸ cHom.isOpenMap _ hKf.1
  have hKf'_comp : IsCompact (Kf' : Set G_fin) := himg_Kf' ▸ hKf.2.image cHom.continuous
  have hmap_sub : ∀ E : Set G_fin, MeasurableSet E → E ⊆ (Kf' : Set G_fin) →
      μf (cHom ⁻¹' E) = (c : ℝ≥0∞) * μf E := by
    intro E hE hE_sub
    have hpre_c : cHom ⁻¹' E = (hf⁻¹ * ·) ⁻¹' (rMul ⁻¹' E) := rfl
    have hm_l : Measurable (hf⁻¹ * ·) := (continuous_const.mul continuous_id).measurable
    have h1 : μf ((hf⁻¹ * ·) ⁻¹' (rMul ⁻¹' E)) = μf (rMul ⁻¹' E) := by
      rw [← Measure.map_apply hm_l (rMul.continuous.measurable hE), map_mul_left_eq_self μf hf⁻¹]
    have h2 : μf (rMul ⁻¹' E) = μr E :=
      (Measure.map_apply rMul.continuous.measurable hE).symm
    have hcl_comp : IsCompact (closure E) :=
      IsCompact.of_isClosed_subset hKf'_comp isClosed_closure
        (closure_minimal hE_sub hKf'_comp.isClosed)
    have h3 : μr E = (c : ℝ≥0∞) * μf E := by
      simpa only [ENNReal.smul_def, smul_eq_mul] using
        Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure μr μf hcl_comp
    rw [hpre_c, h1, h2, h3]
  have hKf_pre : cHom ⁻¹' (Kf' : Set G_fin) = (Kf : Set G_fin) := by
    rw [himg_Kf', Set.preimage_image_eq _ cHom.injective]
  have hmass : μf (Kf : Set G_fin) = (c : ℝ≥0∞) * μf (Kf' : Set G_fin) := by
    rw [← hKf_pre]
    exact hmap_sub _ hKf'_open.measurableSet Subset.rfl
  have hcHom_fun : (fun k : G_fin ↦ hf⁻¹ * k * hf) = cHom := rfl
  rw [hcHom_fun]
  ext S hS
  rw [Measure.map_apply cHom.continuous.measurable hS]
  change ((μf (Kf : Set G_fin))⁻¹ • μf.restrict (Kf : Set G_fin)) (cHom ⁻¹' S) =
    ((μf (Kf' : Set G_fin))⁻¹ • μf.restrict (Kf' : Set G_fin)) S
  rw [smul_apply, smul_apply, Measure.restrict_apply (cHom.continuous.measurable hS),
    Measure.restrict_apply hS, smul_eq_mul, smul_eq_mul]
  have hinter : cHom ⁻¹' S ∩ (Kf : Set G_fin) = cHom ⁻¹' (S ∩ (Kf' : Set G_fin)) := by
    rw [Set.preimage_inter, hKf_pre]
  rw [hinter, hmap_sub (S ∩ (Kf' : Set G_fin)) (hS.inter hKf'_open.measurableSet)
    Set.inter_subset_right, hmass, ENNReal.mul_inv (Or.inl hc_pos) (Or.inl hc_top)]
  calc (c : ℝ≥0∞)⁻¹ * (μf (Kf' : Set G_fin))⁻¹ * ((c : ℝ≥0∞) * μf (S ∩ (Kf' : Set G_fin)))
      = ((c : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞)) * ((μf (Kf' : Set G_fin))⁻¹ * μf (S ∩ (Kf' : Set G_fin))) := by
          ring
    _ = (μf (Kf' : Set G_fin))⁻¹ * μf (S ∩ (Kf' : Set G_fin)) := by
          rw [ENNReal.inv_mul_cancel hc_pos hc_top, one_mul]

theorem map_mul_right_mem_openCompactProbMeasure {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    {k₀ : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)} (hk₀ : k₀ ∈ Kf) :
    let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    Measure.map (· * k₀) (openCompactProbMeasure Kf) = openCompactProbMeasure Kf := by
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_fin := borel G_fin
  have _ : BorelSpace G_fin := ⟨rfl⟩
  dsimp only
  have hconj_k : ∀ y : G_fin, (MulAut.conj k₀⁻¹).toMonoidHom y = k₀⁻¹ * y * k₀ := fun y ↦ by
    change k₀⁻¹ * y * (k₀⁻¹)⁻¹ = k₀⁻¹ * y * k₀
    rw [inv_inv]
  have hKf_conj : Kf.map (MulAut.conj k₀⁻¹).toMonoidHom = Kf := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hconj_k]
      exact Kf.mul_mem (Kf.mul_mem (Kf.inv_mem hk₀) hy) hk₀
    · intro hx
      refine ⟨k₀ * x * k₀⁻¹, Kf.mul_mem (Kf.mul_mem hk₀ hx) (Kf.inv_mem hk₀), ?_⟩
      rw [hconj_k]
      group
  have hm_l : Measurable (k₀ * ·) := (continuous_const.mul continuous_id).measurable
  have hm_c : Measurable (fun k : G_fin ↦ k₀⁻¹ * k * k₀) :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hcomp : (· * k₀ : G_fin → G_fin) = (k₀ * ·) ∘ fun k ↦ k₀⁻¹ * k * k₀ := by
    funext k
    dsimp only [Function.comp_apply]
    group
  rw [hcomp, ← Measure.map_map hm_l hm_c, map_conj_openCompactProbMeasure hKf k₀, hKf_conj,
    map_mul_left_mem_openCompactProbMeasure hKf hk₀]

/-- Archimedean–compact smoothing operator
$T_{\psi, K_f}(x) := \int_{\mathrm{ArchMixedMat}(F, n)} \psi(M) \bigl(\int_{K_f}
\pi(g_\infty(M), k_f)\,x\,d\mu_{K_f}(k_f)\bigr)\,d\mu_\infty(M)$ on a complex Hilbert space $H$. -/
def archCompactSmoothOp {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (ψ : ArchMixedMat F n → ℂ)
    (Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) (x : H) : H := by
  let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
  let νK := openCompactProbMeasure Kf
  let μinf : Measure (ArchMixedMat F n) := Measure.addHaar
  exact ∫ A, ψ A • (∫ kf, π (glOfInfiniteAdele F n (archMixedToInfGL A) *
    glOfFiniteAdele F n kf) x ∂νK) ∂μinf

theorem archCompactSmoothOp_def {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (ψ : ArchMixedMat F n → ℂ)
    (Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) (x : H) :
    let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    archCompactSmoothOp π ψ Kf x =
      ∫ A, ψ A • (∫ kf, π (glOfInfiniteAdele F n (archMixedToInfGL A) *
        glOfFiniteAdele F n kf) x ∂openCompactProbMeasure Kf)
        ∂(Measure.addHaar : Measure (ArchMixedMat F n)) := by
  rfl

end ArchConvDefs

/-! ### 2. Coset $L^2$ Domination and Archimedean Matrix Jacobians -/

section CosetDominationAndJacobians

private lemma isOpenMap_quot_mk_rightRel_ams {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : Subgroup G) :
    IsOpenMap (Quotient.mk (QuotientGroup.rightRel P)) := by
  intro U hU
  rw [isOpen_coinduced]
  have hpre : Quotient.mk (QuotientGroup.rightRel P) ⁻¹'
      (Quotient.mk (QuotientGroup.rightRel P) '' U) = ⋃ p : P, (p.1 * ·) '' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨u, huU, hrel⟩
      have hxu : x * u⁻¹ ∈ P := (QuotientGroup.rightRel_apply).mp (Quotient.exact hrel)
      refine ⟨⟨x * u⁻¹, hxu⟩, u, huU, ?_⟩
      dsimp only
      exact inv_mul_cancel_right x u
    · rintro ⟨p, u, huU, rfl⟩
      refine ⟨u, huU, Quotient.sound ?_⟩
      change QuotientGroup.rightRel P u (p.1 * u)
      rw [QuotientGroup.rightRel_apply, mul_inv_cancel_right]
      exact p.2
  change IsOpen (Quotient.mk (QuotientGroup.rightRel P) ⁻¹'
    (Quotient.mk (QuotientGroup.rightRel P) '' U))
  rw [hpre]
  exact isOpen_iUnion fun p ↦ (Homeomorph.mulLeft p.1).isOpenMap U hU

/-- **Compact $L^2$ Domination by a Right-Invariant Coset Measure**: for any second-countable
Hausdorff topological group $G$ with left-invariant Borel measure $\mu_G$, subgroup $P \le G$,
finite open-positive right-$G$-invariant Borel measure $\mu_Q$ on $P \backslash G$, open precompact
neighborhood $U_1 \ni 1$, and compact $\Omega \subseteq G$ with $\mu_G((\overline{U_1})^{-1}
\Omega) < \infty$, every nonnegative continuous $P$-left-invariant function $\Phi : G \to
\mathbb{R}$ with $\mu_Q$-integrable quotient descent is integrable on $\Omega$ and satisfies
$\int_\Omega \Phi\,d\mu_G \le \frac{\mu_G((\overline{U_1})^{-1}\Omega)}{\mu_Q(\pi_Q(U_1))}
\int_{P \backslash G} \Phi\,d\mu_Q$. -/
theorem compactL2Bound_of_rightInvariantCosetMeasure {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    (μG : @Measure G (borel G))
    (hleft : ∀ g : G,
      @Measure.map G G (borel G) (borel G) (g * ·) μG = μG)
    (P : Subgroup G)
    (μQ : @Measure (RightCosetQuotient P) (borel (RightCosetQuotient P)))
    (hposQ : @Measure.IsOpenPosMeasure _ _ (borel (RightCosetQuotient P)) μQ)
    (hfinQ : @IsFiniteMeasure _ (borel (RightCosetQuotient P)) μQ)
    (hinvQ : @IsRightInvariantCosetMeasure G _ P (borel (RightCosetQuotient P)) μQ)
    {U₁ Ω : Set G} (hU₁_open : IsOpen U₁) (h1U₁ : (1 : G) ∈ U₁)
    (hU₁_cl_comp : IsCompact (closure U₁)) (hΩ_comp : IsCompact Ω)
    (hK₂_lt : (let _ : MeasurableSpace G := borel G
      μG ((closure U₁)⁻¹ * Ω) < ⊤))
    {Φ : G → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ x, 0 ≤ Φ x)
    (hΦ_inv : IsLeftSubgroupInvariant P Φ)
    (hΦ_int : (let _ : MeasurableSpace (RightCosetQuotient P) := borel (RightCosetQuotient P)
      Integrable (leftCosetEval P Φ) μQ)) :
    let _ : MeasurableSpace G := borel G
    let _ : MeasurableSpace (RightCosetQuotient P) := borel (RightCosetQuotient P)
    IntegrableOn Φ Ω μG ∧
      (∫ x in Ω, Φ x ∂μG) ≤
        ((μG ((closure U₁)⁻¹ * Ω)).toReal /
          (μQ (Quotient.mk (QuotientGroup.rightRel P) '' U₁)).toReal) *
          (∫ q, leftCosetEval P Φ q ∂μQ) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let Q := RightCosetQuotient P
  let _ : MeasurableSpace Q := borel Q
  have _ : BorelSpace Q := ⟨rfl⟩
  let πQ : G → Q := Quotient.mk (QuotientGroup.rightRel P)
  have hπQ_open : IsOpenMap πQ := isOpenMap_quot_mk_rightRel_ams P
  have _ : SecondCountableTopology Q :=
    Topology.IsOpenQuotientMap.secondCountableTopology
      ⟨Quotient.mk_surjective, continuous_quot_mk, hπQ_open⟩
  let K₂ : Set G := (closure U₁)⁻¹ * Ω
  have hK₂_comp : IsCompact K₂ := by
    have hinv_c : IsCompact (closure U₁)⁻¹ := by
      rw [← Set.image_inv_eq_inv]
      exact hU₁_cl_comp.image continuous_inv
    have hmul_eq : (closure U₁)⁻¹ * Ω = (fun p : G × G ↦ p.1 * p.2) '' ((closure U₁)⁻¹ ×ˢ Ω) :=
      (Set.image_prod (· * ·)).symm
    rw [show K₂ = (closure U₁)⁻¹ * Ω from rfl, hmul_eq]
    exact (hinv_c.prod hΩ_comp).image continuous_mul
  have hΩ_meas : MeasurableSet Ω := hΩ_comp.isClosed.measurableSet
  have hK₂_meas : MeasurableSet K₂ := hK₂_comp.isClosed.measurableSet
  let μK₂ : Measure G := μG.restrict K₂
  have _ : IsFiniteMeasure μK₂ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK₂_lt⟩
  let f : G → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Φ x)
  let fQ : Q → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (leftCosetEval P Φ q)
  have hf_meas : Measurable f := ENNReal.measurable_ofReal.comp hΦ_cont.measurable
  have hfQ_cont : Continuous (leftCosetEval P Φ) :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr
      (hΦ_cont.congr fun x ↦ (leftCosetEval_mk hΦ_inv x).symm)
  have hfQ_meas : Measurable fQ := ENNReal.measurable_ofReal.comp hfQ_cont.measurable
  have hact_cont : Continuous (fun p : Q × G ↦ rightMulCoset P p.2 p.1) := by
    refine continuous_def.mpr fun W hW ↦ ?_
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨q₀, h₀⟩ hmem
    obtain ⟨g₀, rfl⟩ := Quotient.exists_rep q₀
    have hg₀h₀ : g₀ * h₀ ∈ πQ ⁻¹' W := by
      change Quotient.mk (QuotientGroup.rightRel P) (g₀ * h₀) ∈ W
      rw [← rightMulCoset_mk P h₀ g₀]
      exact hmem
    have hopen_mul : IsOpen ((fun p : G × G ↦ p.1 * p.2) ⁻¹' (πQ ⁻¹' W)) :=
      (hW.preimage continuous_quot_mk).preimage continuous_mul
    have hnhds : (fun p : G × G ↦ p.1 * p.2) ⁻¹' (πQ ⁻¹' W) ∈ 𝓝 (g₀, h₀) :=
      hopen_mul.mem_nhds hg₀h₀
    rw [nhds_prod_eq] at hnhds
    obtain ⟨A₁, hA₁, A₂, hA₂, hsub⟩ := Filter.mem_prod_iff.mp hnhds
    obtain ⟨V₁, hV₁_sub, hV₁_open, hg₀V⟩ := mem_nhds_iff.mp hA₁
    obtain ⟨V₂, hV₂_sub, hV₂_open, hh₀V⟩ := mem_nhds_iff.mp hA₂
    refine ⟨(πQ '' V₁) ×ˢ V₂, ?_, (hπQ_open V₁ hV₁_open).prod hV₂_open, ⟨⟨g₀, hg₀V, rfl⟩, hh₀V⟩⟩
    rintro ⟨_, h⟩ ⟨⟨g, hgV, rfl⟩, hhV⟩
    change rightMulCoset P h (πQ g) ∈ W
    rw [rightMulCoset_mk]
    have hmem_prod : (g, h) ∈ A₁ ×ˢ A₂ := ⟨hV₁_sub hgV, hV₂_sub hhV⟩
    exact hsub hmem_prod
  have hprod_meas : Measurable (fun p : Q × G ↦ fQ (rightMulCoset P p.2 p.1)) :=
    hfQ_meas.comp hact_cont.measurable
  have hpoint_le : ∀ q ∈ πQ '' U₁,
      (∫⁻ x in Ω, f x ∂μG) ≤ ∫⁻ h, fQ (rightMulCoset P h q) ∂μK₂ := by
    rintro _ ⟨u, huU₁, rfl⟩
    have hm_left : Measurable (u * ·) := (continuous_const.mul continuous_id).measurable
    have hmap_eq : ∫⁻ x in Ω, f x ∂μG = ∫⁻ h, Ω.indicator f (u * h) ∂μG := by
      conv_lhs =>
        rw [← lintegral_indicator hΩ_meas, ← hleft u,
          lintegral_map (hf_meas.indicator hΩ_meas) hm_left]
    rw [hmap_eq, ← lintegral_indicator hK₂_meas]
    refine lintegral_mono fun h ↦ ?_
    by_cases huh : u * h ∈ Ω
    · have hhK₂ : h ∈ K₂ := by
        have hu_inv : u⁻¹ ∈ (closure U₁)⁻¹ := Set.inv_mem_inv.mpr (subset_closure huU₁)
        have hmul_mem : u⁻¹ * (u * h) ∈ (closure U₁)⁻¹ * Ω := Set.mul_mem_mul hu_inv huh
        rwa [inv_mul_cancel_left] at hmul_mem
      rw [Set.indicator_of_mem huh, Set.indicator_of_mem hhK₂]
      change ENNReal.ofReal (Φ (u * h)) ≤
        ENNReal.ofReal (leftCosetEval P Φ (rightMulCoset P h (πQ u)))
      rw [rightMulCoset_mk, leftCosetEval_mk hΦ_inv]
    · rw [Set.indicator_of_notMem huh]
      exact bot_le
  have hU₁Q_open : IsOpen (πQ '' U₁) := hπQ_open U₁ hU₁_open
  have hU₁Q_pos : 0 < μQ (πQ '' U₁) :=
    pos_iff_ne_zero.mpr
      (@Measure.IsOpenPosMeasure.open_pos _ _ _ μQ hposQ (πQ '' U₁) hU₁Q_open ⟨πQ 1, 1, h1U₁, rfl⟩)
  have hU₁Q_lt : μQ (πQ '' U₁) < ⊤ := measure_lt_top μQ (πQ '' U₁)
  have hlint_le : μQ (πQ '' U₁) * (∫⁻ x in Ω, f x ∂μG) ≤
      μG K₂ * (∫⁻ z, fQ z ∂μQ) := by
    have hconst : μQ (πQ '' U₁) * (∫⁻ x in Ω, f x ∂μG) =
        ∫⁻ _ in πQ '' U₁, (∫⁻ x in Ω, f x ∂μG) ∂μQ := by
      rw [setLIntegral_const, mul_comm]
    have hstep₁ : (∫⁻ _ in πQ '' U₁, (∫⁻ x in Ω, f x ∂μG) ∂μQ) ≤
        ∫⁻ q in πQ '' U₁, (∫⁻ h, fQ (rightMulCoset P h q) ∂μK₂) ∂μQ :=
      setLIntegral_mono' hU₁Q_open.measurableSet fun q hq ↦ hpoint_le q hq
    have hstep₂ : (∫⁻ q in πQ '' U₁, (∫⁻ h, fQ (rightMulCoset P h q) ∂μK₂) ∂μQ) ≤
        ∫⁻ q, (∫⁻ h, fQ (rightMulCoset P h q) ∂μK₂) ∂μQ :=
      setLIntegral_le_lintegral (πQ '' U₁) _
    have hswap : (∫⁻ q, (∫⁻ h, fQ (rightMulCoset P h q) ∂μK₂) ∂μQ) =
        ∫⁻ h, (∫⁻ q, fQ (rightMulCoset P h q) ∂μQ) ∂μK₂ :=
      lintegral_lintegral_swap hprod_meas.aemeasurable
    have hinner : ∀ h : G, (∫⁻ q, fQ (rightMulCoset P h q) ∂μQ) = ∫⁻ z, fQ z ∂μQ := by
      intro h
      have hrm_meas : Measurable (rightMulCoset P h) := by
        refine Continuous.measurable (isQuotientMap_quotient_mk'.continuous_iff.mpr ?_)
        exact (continuous_quot_mk.comp (continuous_id.mul continuous_const)).congr fun x ↦
          (rightMulCoset_mk P h x).symm
      rw [← lintegral_map hfQ_meas hrm_meas, hinvQ h]
    calc μQ (πQ '' U₁) * (∫⁻ x in Ω, f x ∂μG)
        = ∫⁻ _ in πQ '' U₁, (∫⁻ x in Ω, f x ∂μG) ∂μQ := hconst
      _ ≤ ∫⁻ q, (∫⁻ h, fQ (rightMulCoset P h q) ∂μK₂) ∂μQ := hstep₁.trans hstep₂
      _ = ∫⁻ h, (∫⁻ q, fQ (rightMulCoset P h q) ∂μQ) ∂μK₂ := hswap
      _ = ∫⁻ _, (∫⁻ z, fQ z ∂μQ) ∂μK₂ := lintegral_congr hinner
      _ = μG K₂ * (∫⁻ z, fQ z ∂μQ) := by
          rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
  have hfQ_nn : ∀ q : Q, 0 ≤ leftCosetEval P Φ q := fun q ↦
    Quotient.inductionOn q fun x ↦ by
      rw [leftCosetEval_mk hΦ_inv]
      exact hΦ_nn x
  have hlintQ_eq : (∫⁻ z, fQ z ∂μQ) = ENNReal.ofReal (∫ z, leftCosetEval P Φ z ∂μQ) :=
    (ofReal_integral_eq_lintegral_ofReal hΦ_int (Filter.Eventually.of_forall hfQ_nn)).symm
  have hrhs_lt : μG K₂ * (∫⁻ z, fQ z ∂μQ) < ⊤ := by
    rw [hlintQ_eq]
    exact ENNReal.mul_lt_top hK₂_lt ENNReal.ofReal_lt_top
  have hΩ_lint_lt : (∫⁻ x in Ω, f x ∂μG) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hmul_top : μQ (πQ '' U₁) * (∫⁻ x in Ω, f x ∂μG) = ⊤ := by
      rw [htop, ENNReal.mul_top hU₁Q_pos.ne']
    exact hrhs_lt.ne (top_le_iff.mp (hmul_top ▸ hlint_le))
  have hintOn : IntegrableOn Φ Ω μG := by
    refine ⟨hΦ_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∀ x : G, ‖Φ x‖ₑ = f x := fun x ↦ Real.eNorm_eq_ofReal (hΦ_nn x)
    simpa only [hcongr] using hΩ_lint_lt
  refine ⟨hintOn, ?_⟩
  have hlintΩ_eq : (∫⁻ x in Ω, f x ∂μG) = ENNReal.ofReal (∫ x in Ω, Φ x ∂μG) :=
    (ofReal_integral_eq_lintegral_ofReal hintOn (Filter.Eventually.of_forall hΦ_nn)).symm
  rw [hlintΩ_eq, hlintQ_eq] at hlint_le
  have hrhs_lt' : μG K₂ * ENNReal.ofReal (∫ z, leftCosetEval P Φ z ∂μQ) < ⊤ :=
    ENNReal.mul_lt_top hK₂_lt ENNReal.ofReal_lt_top
  have htoReal_le := ENNReal.toReal_mono hrhs_lt'.ne hlint_le
  have hΩ_int_nn : 0 ≤ ∫ x in Ω, Φ x ∂μG := integral_nonneg hΦ_nn
  have hQ_int_nn : 0 ≤ ∫ z, leftCosetEval P Φ z ∂μQ := integral_nonneg hfQ_nn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hΩ_int_nn,
    ENNReal.toReal_ofReal hQ_int_nn] at htoReal_le
  have hden_pos : 0 < (μQ (πQ '' U₁)).toReal := ENNReal.toReal_pos hU₁Q_pos.ne' hU₁Q_lt.ne
  rw [div_mul_eq_mul_div, le_div_iff₀' hden_pos]
  linarith [htoReal_le]

/-- Open locus of matrices in `ArchMixedMat F n` whose image in $\mathrm{Mat}_n(F_\infty)$ has
invertible determinant. -/
def archGLLocus (F : Type*) [Field F] (n : ℕ) :
    Set (ArchMixedMat F n) :=
  {A | IsUnit (mixedMatToInfMat A).det}

theorem mem_archGLLocus_iff {F : Type*} [Field F] {n : ℕ}
    {A : ArchMixedMat F n} :
    A ∈ archGLLocus F n ↔
      IsUnit (Matrix.of (fun i j ↦
        (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (A i j))).det := by
  rfl

private lemma continuous_mixedMatToInfMat {F : Type*} [Field F] {n : ℕ} :
    Continuous (mixedMatToInfMat (F := F) (n := n)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm F).comp
    ((continuous_apply j).comp (continuous_apply i))

private lemma isUnit_infiniteAdeleRing_iff {F : Type*} [Field F]
    (x : InfiniteAdeleRing F) :
    IsUnit x ↔ ∀ w : InfinitePlace F, x w ≠ 0 := by
  rw [Pi.isUnit_iff]
  exact forall_congr' fun _ ↦ isUnit_iff_ne_zero

private lemma isOpen_isUnit_infiniteAdeleRing (F : Type*) [Field F] [NumberField F] :
    IsOpen {x : InfiniteAdeleRing F | IsUnit x} := by
  have heq : {x : InfiniteAdeleRing F | IsUnit x} =
      ⋂ w : InfinitePlace F, {x : InfiniteAdeleRing F | x w ≠ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, isUnit_infiniteAdeleRing_iff, Set.mem_iInter]
  rw [heq]
  exact isOpen_iInter_of_finite fun w ↦ isOpen_ne.preimage (continuous_apply w)

theorem isOpen_archGLLocus (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    IsOpen (archGLLocus F n) :=
  (isOpen_isUnit_infiniteAdeleRing F).preimage (Continuous.matrix_det continuous_mixedMatToInfMat)

theorem continuous_archInfToMixedMat {F : Type*} [Field F] {n : ℕ} :
    Continuous (archInfToMixedMat (F := F) (n := n)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp
    ((continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_val : Continuous fun g : GL (Fin n) (InfiniteAdeleRing F) ↦ g.val)))

theorem archInfToMixedMat_mem_locus {F : Type*} [Field F] {n : ℕ}
    (g : GL (Fin n) (InfiniteAdeleRing F)) :
    archInfToMixedMat g ∈ archGLLocus F n := by
  have heq : mixedMatToInfMat (archInfToMixedMat g) = g.val := by
    ext i j
    change (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
      (InfiniteAdeleRing.ringEquiv_mixedSpace F (g.val i j)) = g.val i j
    exact (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm_apply_apply _
  change IsUnit (mixedMatToInfMat (archInfToMixedMat g)).det
  rw [heq]
  exact (Matrix.GeneralLinearGroup.det g).isUnit

private def invUnitInfAdele {F : Type*} [Field F]
    (x : InfiniteAdeleRing F) : InfiniteAdeleRing F :=
  fun w ↦ (x w)⁻¹

private lemma coe_archMixedToInfGL_of_mem {F : Type*} [Field F] {n : ℕ}
    {A : ArchMixedMat F n} (hA : A ∈ archGLLocus F n) :
    (archMixedToInfGL A).val = mixedMatToInfMat A ∧
      ((archMixedToInfGL A)⁻¹).val =
        Matrix.diagonal (fun _ : Fin n ↦ invUnitInfAdele (mixedMatToInfMat A).det) *
          (mixedMatToInfMat A).adjugate := by
  have hmem : IsUnit (mixedMatToInfMat A).det := hA
  dsimp only [archMixedToInfGL]
  rw [dite_eq_left_of_eq_true (eq_true hmem)]
  refine ⟨rfl, ?_⟩
  change ((hmem.unit⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) •
    (mixedMatToInfMat A).adjugate = _
  ext i j
  rw [Matrix.diagonal_mul]
  change (((hmem.unit⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) *
    (mixedMatToInfMat A).adjugate i j) = _
  congr 1
  funext w
  have hmul1 : (hmem.unit : InfiniteAdeleRing F) w *
      ((hmem.unit⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) w = 1 := by
    change ((hmem.unit * hmem.unit⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) w =
      ((1 : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) w
    rw [mul_inv_cancel]
  have hspec_w : (hmem.unit : InfiniteAdeleRing F) w = (mixedMatToInfMat A).det w :=
    congrFun hmem.unit_spec w
  rw [hspec_w] at hmul1
  have hne : (mixedMatToInfMat A).det w ≠ 0 :=
    (isUnit_infiniteAdeleRing_iff _).mp hmem w
  exact mul_left_cancel₀ hne (hmul1.trans (mul_inv_cancel₀ hne).symm)

theorem archMixedToInfGL_of_notMem {F : Type*} [Field F] {n : ℕ}
    {A : ArchMixedMat F n} (hA : A ∉ archGLLocus F n) :
    archMixedToInfGL A = 1 := by
  have hnot : ¬ IsUnit (mixedMatToInfMat A).det := hA
  dsimp only [archMixedToInfGL]
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

theorem archMixedToInfGL_archInfToMixedMat {F : Type*} [Field F] {n : ℕ}
    (g : GL (Fin n) (InfiniteAdeleRing F)) :
    archMixedToInfGL (archInfToMixedMat g) = g := by
  apply Units.ext
  rw [(coe_archMixedToInfGL_of_mem (archInfToMixedMat_mem_locus g)).1]
  ext i j
  exact (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm_apply_apply (g.val i j)

theorem archInfToMixedMat_archMixedToInfGL {F : Type*} [Field F] {n : ℕ}
    {A : ArchMixedMat F n} (hA : A ∈ archGLLocus F n) :
    archInfToMixedMat (archMixedToInfGL A) = A := by
  funext i j
  dsimp only [archInfToMixedMat]
  rw [(coe_archMixedToInfGL_of_mem hA).1]
  exact (InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply (A i j)

theorem continuousOn_archMixedToInfGL {F : Type*} [Field F] {n : ℕ} :
    ContinuousOn (archMixedToInfGL (F := F) (n := n)) (archGLLocus F n) := by
  rw [Units.isEmbedding_embedProduct.continuousOn_iff]
  have hdet_cont : Continuous (fun A : ArchMixedMat F n ↦ (mixedMatToInfMat A).det) :=
    Continuous.matrix_det continuous_mixedMatToInfMat
  have hinv_unit_cont : ContinuousOn (invUnitInfAdele (F := F))
      {x : InfiniteAdeleRing F | IsUnit x} := by
    refine continuousOn_pi.mpr fun w ↦ ContinuousOn.inv₀ (continuous_apply w).continuousOn ?_
    intro x hx
    exact (isUnit_infiniteAdeleRing_iff x).mp hx w
  have hval : ContinuousOn (fun A : ArchMixedMat F n ↦ (archMixedToInfGL A).val)
      (archGLLocus F n) :=
    continuous_mixedMatToInfMat.continuousOn.congr fun _ hA ↦
      (coe_archMixedToInfGL_of_mem hA).1
  have hinv : ContinuousOn (fun A : ArchMixedMat F n ↦
      MulOpposite.op ((archMixedToInfGL A)⁻¹).val) (archGLLocus F n) := by
    let diagInv : ArchMixedMat F n → Matrix (Fin n) (Fin n) (InfiniteAdeleRing F) :=
      fun A ↦ Matrix.diagonal (fun _ : Fin n ↦ invUnitInfAdele (mixedMatToInfMat A).det)
    have hdiag_cont : ContinuousOn diagInv (archGLLocus F n) := by
      refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
      by_cases hij : i = j
      · subst hij
        have hc : ContinuousOn (fun A : ArchMixedMat F n ↦
            invUnitInfAdele (mixedMatToInfMat A).det) (archGLLocus F n) :=
          hinv_unit_cont.comp hdet_cont.continuousOn (fun _ hA ↦ hA)
        exact hc.congr fun A _ ↦ Matrix.diagonal_apply_eq _ i
      · exact continuousOn_const.congr fun A _ ↦ Matrix.diagonal_apply_ne _ hij
    have hexp_cont : ContinuousOn (fun A ↦ MulOpposite.op
        (diagInv A * (mixedMatToInfMat A).adjugate)) (archGLLocus F n) :=
      MulOpposite.continuous_op.comp_continuousOn
        (hdiag_cont.mul (Continuous.matrix_adjugate continuous_mixedMatToInfMat).continuousOn)
    exact hexp_cont.congr fun _ hA ↦ congrArg MulOpposite.op (coe_archMixedToInfGL_of_mem hA).2
  exact hval.prodMk hinv

/-- Matrix multiplication on `ArchMixedMat F n`. -/
def mixedMatMul {F : Type*} [Field F] {n : ℕ}
    (A B : ArchMixedMat F n) : ArchMixedMat F n :=
  fun i j ↦ ∑ l : Fin n, A i l * B l j

@[simp, grind =]
theorem mixedMatMul_apply {F : Type*} [Field F] {n : ℕ}
    (A B : ArchMixedMat F n) (i j : Fin n) :
    mixedMatMul A B i j = ∑ l : Fin n, A i l * B l j := by
  rfl

theorem archInfToMixedMat_mul {F : Type*} [Field F] {n : ℕ}
    (g h : GL (Fin n) (InfiniteAdeleRing F)) :
    archInfToMixedMat (g * h) = mixedMatMul (archInfToMixedMat g) (archInfToMixedMat h) := by
  funext i j
  change InfiniteAdeleRing.ringEquiv_mixedSpace F ((g.val * h.val) i j) =
    ∑ l : Fin n, archInfToMixedMat g i l * archInfToMixedMat h l j
  rw [Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ map_mul _ _ _

private lemma mixedSpace_norm_mul_le {F : Type*} [Field F] [NumberField F]
    (x y : mixedEmbedding.mixedSpace F) :
    ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  refine max_le ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y))]
    intro w
    change ‖x.1 w * y.1 w‖ ≤ ‖x‖ * ‖y‖
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm x.1 w).trans (le_max_left _ _))
      ((norm_le_pi_norm y.1 w).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg x)
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y))]
    intro w
    change ‖x.2 w * y.2 w‖ ≤ ‖x‖ * ‖y‖
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm x.2 w).trans (le_max_right _ _))
      ((norm_le_pi_norm y.2 w).trans (le_max_right _ _)) (norm_nonneg _) (norm_nonneg x)

theorem norm_mixedMatMul_le {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (A B : ArchMixedMat F n) :
    ‖mixedMatMul A B‖ ≤ (n : ℝ) * ‖A‖ * ‖B‖ := by
  have hnn : 0 ≤ (n : ℝ) * ‖A‖ * ‖B‖ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg A)) (norm_nonneg B)
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro i
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro j
  calc ‖∑ l : Fin n, A i l * B l j‖
      ≤ ∑ l : Fin n, ‖A i l * B l j‖ := norm_sum_le _ _
    _ ≤ ∑ l : Fin n, ‖A i l‖ * ‖B l j‖ :=
        Finset.sum_le_sum fun l _ ↦ mixedSpace_norm_mul_le _ _
    _ ≤ ∑ _ : Fin n, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun l _ ↦
        mul_le_mul ((norm_le_pi_norm (A i) l).trans (norm_le_pi_norm A i))
          ((norm_le_pi_norm (B l) j).trans (norm_le_pi_norm B l))
          (norm_nonneg _) (norm_nonneg A)
    _ = (n : ℝ) * ‖A‖ * ‖B‖ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]

/-- Real-linear left matrix multiplication operator on `ArchMixedMat F n`. -/
def leftMulMixedLin {F : Type*} [Field F] {n : ℕ}
    (B : ArchMixedMat F n) : ArchMixedMat F n →ₗ[ℝ] ArchMixedMat F n where
  toFun C := mixedMatMul B C
  map_add' C₁ C₂ := by
    funext i j
    change ∑ l : Fin n, B i l * (C₁ l j + C₂ l j) =
      (∑ l : Fin n, B i l * C₁ l j) + ∑ l : Fin n, B i l * C₂ l j
    simp_rw [mul_add, Finset.sum_add_distrib]
  map_smul' r C := by
    funext i j
    dsimp only [mixedMatMul, RingHom.id_apply, Pi.smul_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
    · change (B i l).1 w * (r * (C l j).1 w) = r * ((B i l).1 w * (C l j).1 w)
      ring
    · change (B i l).2 w * ((r : ℂ) * (C l j).2 w) = (r : ℂ) * ((B i l).2 w * (C l j).2 w)
      ring

@[simp, grind =]
theorem leftMulMixedLin_apply {F : Type*} [Field F] {n : ℕ}
    (B C : ArchMixedMat F n) :
    leftMulMixedLin B C = mixedMatMul B C := by
  rfl

theorem leftMulMixedLin_comp {F : Type*} [Field F] {n : ℕ}
    (A B : ArchMixedMat F n) :
    (leftMulMixedLin A).comp (leftMulMixedLin B) = leftMulMixedLin (mixedMatMul A B) := by
  apply LinearMap.ext
  intro C
  funext i j
  dsimp only [LinearMap.comp_apply, leftMulMixedLin, LinearMap.coe_mk, AddHom.coe_mk, mixedMatMul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem leftMulMixedLin_one {F : Type*} [Field F] {n : ℕ} :
    leftMulMixedLin (archInfToMixedMat (1 : GL (Fin n) (InfiniteAdeleRing F))) = LinearMap.id := by
  apply LinearMap.ext
  intro C
  funext i j
  dsimp only [leftMulMixedLin, LinearMap.coe_mk, AddHom.coe_mk, mixedMatMul, LinearMap.id_apply]
  rw [Finset.sum_eq_single i]
  · change InfiniteAdeleRing.ringEquiv_mixedSpace F
      ((1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F)) i i) * C i j = C i j
    rw [Matrix.one_apply_eq, map_one, one_mul]
  · intro l _ hli
    change InfiniteAdeleRing.ringEquiv_mixedSpace F
      ((1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F)) i l) * C l j = 0
    rw [Matrix.one_apply_ne hli.symm, map_zero, zero_mul]
  · intro habs
    exact absurd (Finset.mem_univ i) habs

/-- Continuous real-linear equivalence on `ArchMixedMat F n` given by left multiplication by
$g \in \mathrm{GL}_n(F_\infty)$. -/
def leftMulMixedCLE {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (InfiniteAdeleRing F)) :
    ArchMixedMat F n ≃L[ℝ] ArchMixedMat F n := by
  let leq : ArchMixedMat F n ≃ₗ[ℝ] ArchMixedMat F n :=
    { toLinearMap := leftMulMixedLin (archInfToMixedMat g)
      invFun := leftMulMixedLin (archInfToMixedMat g⁻¹)
      left_inv := fun C ↦ by
        have hc := congrArg (fun L ↦ L C)
          (leftMulMixedLin_comp (archInfToMixedMat g⁻¹) (archInfToMixedMat g))
        rwa [← archInfToMixedMat_mul, inv_mul_cancel, leftMulMixedLin_one] at hc
      right_inv := fun C ↦ by
        have hc := congrArg (fun L ↦ L C)
          (leftMulMixedLin_comp (archInfToMixedMat g) (archInfToMixedMat g⁻¹))
        rwa [← archInfToMixedMat_mul, mul_inv_cancel, leftMulMixedLin_one] at hc }
  exact leq.toContinuousLinearEquiv

@[simp, grind =]
theorem leftMulMixedCLE_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (InfiniteAdeleRing F)) (C : ArchMixedMat F n) :
    leftMulMixedCLE g C = mixedMatMul (archInfToMixedMat g) C := by
  rfl

@[simp, grind =]
theorem leftMulMixedCLE_symm_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (InfiniteAdeleRing F)) (C : ArchMixedMat F n) :
    (leftMulMixedCLE g).symm C = mixedMatMul (archInfToMixedMat g⁻¹) C := by
  rfl

theorem coe_leftMulMixedCLE_symm {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (InfiniteAdeleRing F)) :
    ((leftMulMixedCLE g).symm : ArchMixedMat F n →ₗ[ℝ] ArchMixedMat F n) =
      leftMulMixedLin (archInfToMixedMat g⁻¹) := by
  apply LinearMap.ext
  intro C
  rfl

theorem contDiff_det_leftMulMixedLin {F : Type*} [Field F] [NumberField F] {n : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (fun B : ArchMixedMat F n ↦ LinearMap.det (leftMulMixedLin B)) := by
  let b := Module.finBasis ℝ (ArchMixedMat F n)
  let bil : ArchMixedMat F n →ₗ[ℝ] ArchMixedMat F n →ₗ[ℝ] ArchMixedMat F n :=
    { toFun := leftMulMixedLin
      map_add' := fun A₁ A₂ ↦ by
        apply LinearMap.ext
        intro C
        funext i j
        change ∑ l : Fin n, (A₁ i l + A₂ i l) * C l j =
          (∑ l : Fin n, A₁ i l * C l j) + ∑ l : Fin n, A₂ i l * C l j
        simp_rw [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r A ↦ by
        apply LinearMap.ext
        intro C
        funext i j
        dsimp only [leftMulMixedLin, LinearMap.coe_mk, AddHom.coe_mk, mixedMatMul,
          RingHom.id_apply, LinearMap.smul_apply, Pi.smul_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
        · change (r * (A i l).1 w) * (C l j).1 w = r * ((A i l).1 w * (C l j).1 w)
          ring
        · change ((r : ℂ) * (A i l).2 w) * (C l j).2 w = (r : ℂ) * ((A i l).2 w * (C l j).2 w)
          ring }
  have hentry : ∀ p q : Fin (Module.finrank ℝ (ArchMixedMat F n)), ContDiff ℝ (⊤ : ℕ∞)
      (fun B : ArchMixedMat F n ↦ LinearMap.toMatrix b b (leftMulMixedLin B) p q) := by
    intro p q
    let proj_p : (Fin (Module.finrank ℝ (ArchMixedMat F n)) → ℝ) →ₗ[ℝ] ℝ :=
      LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p
    let linEntry : ArchMixedMat F n →ₗ[ℝ] ℝ :=
      proj_p.comp (b.equivFun.toLinearMap.comp (bil.flip (b q)))
    have hfun_eq : (fun B : ArchMixedMat F n ↦
        LinearMap.toMatrix b b (leftMulMixedLin B) p q) =
        fun B ↦ linEntry.toContinuousLinearMap B := by
      funext B
      simp [linEntry, proj_p, bil, LinearMap.toMatrix_apply]
    rw [hfun_eq]
    exact linEntry.toContinuousLinearMap.contDiff
  have hprod_cd : ∀ (σ : Equiv.Perm (Fin (Module.finrank ℝ (ArchMixedMat F n))))
      (s : Finset (Fin (Module.finrank ℝ (ArchMixedMat F n)))),
      ContDiff ℝ (⊤ : ℕ∞)
        (fun B : ArchMixedMat F n ↦ ∏ i ∈ s, LinearMap.toMatrix b b (leftMulMixedLin B) (σ i) i) :=
    fun σ s ↦ s.induction_on contDiff_const fun i t hit ih ↦ by
      have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun B : ArchMixedMat F n ↦
          LinearMap.toMatrix b b (leftMulMixedLin B) (σ i) i *
            ∏ j ∈ t, LinearMap.toMatrix b b (leftMulMixedLin B) (σ j) j) :=
        (hentry (σ i) i).mul ih
      simpa only [Finset.prod_insert hit] using hmul
  have hdet_eq : (fun B : ArchMixedMat F n ↦ LinearMap.det (leftMulMixedLin B)) =
      fun B ↦ ∑ σ : Equiv.Perm _, (Equiv.Perm.sign σ : ℝ) *
        ∏ i, LinearMap.toMatrix b b (leftMulMixedLin B) (σ i) i := by
    funext B
    rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (hprod_cd σ Finset.univ)

end CosetDominationAndJacobians

end AutomorphicForm.RankinSelberg
end PaperLib
