/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SphericalEigenvector
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicVectorPoisson
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.Whittaker

import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adelic Linear Haar Scaling and Twisted Vector Poisson Summation

Building on `PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicVectorPoisson`, this
module establishes the exact Haar scaling of `adelicVecHaar F m` under right linear multiplication
by $g \in \mathrm{GL}_m(\mathbb{A}_F)$, constructs the right $\mathrm{GL}_m(\mathbb{A}_F)$ action
`AutomorphicForm.RankinSelberg.CuspidalStandardL.AdelicVecSchwartz.mulVecAction` on
`AdelicVecSchwartz F m`, and
proves the $\mathrm{GL}_m(\mathbb{A}_F)$-twisted vector Poisson summation formula
`AutomorphicForm.RankinSelberg.CuspidalStandardL.adelic_vec_poisson_summation`.

## Main declarations

- `AutomorphicForm.RankinSelberg.CuspidalStandardL.glAdelicNorm`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.AdelicVecSchwartz.mulVecAction`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.map_mulVec_adelicVecHaar`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.integral_mulVec_adelicVecHaar`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.adelicVecFourier_mulVecAction`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.adelic_vec_poisson_summation`

## Source clarifications

None.
-/

public noncomputable section

open Complex Filter IsDedekindDomain Matrix MeasureTheory Measure Module NumberField
open NumberField.AdelicTheta.Global NumberField.InfinitePlace NumberField.mixedEmbedding Set
open TauCeti TauCeti.GlobalNumberFields Topology
open scoped BigOperators ENNReal MatrixGroups NNReal NumberField NumberField.AdeleRing
open scoped NumberField.AdelicTheta.Global Pointwise Real SchwartzMap nonZeroDivisors

open AutomorphicForm
namespace PaperLib
open AutomorphicForm.RankinSelberg

namespace AutomorphicForm.RankinSelberg.CuspidalStandardL

/-- Fintype instance on real infinite places of $F$. -/
noncomputable local instance instFintypeIsRealAMP {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Fintype instance on complex infinite places of $F$. -/
noncomputable local instance instFintypeIsComplexAMP {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical decidable equality on infinite places of $F$. -/
noncomputable local instance instDecidableEqInfPlaceAMP {F : Type*} [Field F] :
    DecidableEq (InfinitePlace F) :=
  Classical.typeDecidableEq _

section LinearAndMatrixPoisson

variable (F : Type*) [Field F] [NumberField F]

/-- Adelic determinant norm homomorphism $\nu_m(g) = \|\det g\|_{\mathbb{A}}$ on
$\mathrm{GL}_m(\mathbb{A}_F)$. -/
def glAdelicNorm (m : ℕ) : GL (Fin m) (AdeleRing (𝓞 F) F) →* ℝ≥0ˣ :=
  TauCeti.GlobalNumberFields.ideleNorm.comp Matrix.GeneralLinearGroup.det

/-- Defining formula for `glAdelicNorm`. -/
theorem glAdelicNorm_apply {m : ℕ} (g : GL (Fin m) (AdeleRing (𝓞 F) F)) :
    glAdelicNorm F m g =
      TauCeti.GlobalNumberFields.ideleNorm (Matrix.GeneralLinearGroup.det g) := by
  rfl

/-- By the Artin product formula, every principal rational matrix $\gamma \in \mathrm{GL}_m(F)$ has
adelic determinant norm $1$. -/
@[simp]
theorem glAdelicNorm_rationalGL {m : ℕ} (γ : GL (Fin m) F) :
    glAdelicNorm F m (rationalGLHom (𝓞 F) F m γ) = 1 := by
  rw [glAdelicNorm_apply]
  have hdet : Matrix.GeneralLinearGroup.det (rationalGLHom (𝓞 F) F m γ) =
      IdeleGroup.unitEmbedding (𝓞 F) F (Matrix.GeneralLinearGroup.det γ) := by
    apply Units.ext
    change Matrix.det ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix γ.val) =
      algebraMap F (AdeleRing (𝓞 F) F) (Matrix.det γ.val)
    exact (RingHom.map_det (algebraMap F (AdeleRing (𝓞 F) F)) γ.val).symm
  rw [hdet, ideleNorm_unitEmbedding]

variable {F}

private lemma continuous_vecMul_adele {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    Continuous (fun x : Fin m → R ↦ x ᵥ* M) := by
  refine continuous_pi fun j ↦ ?_
  have hsum : ∀ s : Finset (Fin m), Continuous (fun x : Fin m → R ↦ ∑ i ∈ s, x i * M i j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_apply a).mul continuous_const).add ih
  exact hsum Finset.univ

private def mulVecHomeo {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {m : ℕ} (g : GL (Fin m) R) : (Fin m → R) ≃ₜ (Fin m → R) where
  toFun x := x ᵥ* g.val
  invFun x := x ᵥ* (g⁻¹).val
  left_inv x := by
    dsimp only
    rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  right_inv x := by
    dsimp only
    rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
  continuous_toFun := continuous_vecMul_adele g.val
  continuous_invFun := continuous_vecMul_adele (g⁻¹).val

omit [NumberField F] in
private lemma smul_mul_mixedSpace (r : ℝ) (u b : mixedSpace F) :
    (r • u) * b = r • (u * b) := by
  refine Prod.ext (funext fun w ↦ mul_assoc r (u.1 w) (b.1 w)) (funext fun w ↦ ?_)
  change ((r : ℂ) * u.2 w) * b.2 w = (r : ℂ) * (u.2 w * b.2 w)
  exact mul_assoc _ _ _

private def archMulVecCLE {m : ℕ} (g : GL (Fin m) (AdeleRing (𝓞 F) F)) :
    (Fin m → mixedSpace F) ≃L[ℝ] (Fin m → mixedSpace F) :=
  let φ : AdeleRing (𝓞 F) F →+* mixedSpace F :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp
      (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
  let M : Matrix (Fin m) (Fin m) (mixedSpace F) := φ.mapMatrix g.val
  let Minv : Matrix (Fin m) (Fin m) (mixedSpace F) := φ.mapMatrix (g⁻¹).val
  have hMM : M * Minv = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hmM : Minv * M = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  { toFun := fun u ↦ u ᵥ* M
    invFun := fun u ↦ u ᵥ* Minv
    map_add' := fun u v ↦ Matrix.add_vecMul M u v
    map_smul' := fun r u ↦ by
      funext j
      dsimp only [RingHom.id_apply, Pi.smul_apply, Matrix.vecMul, dotProduct]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_mul_mixedSpace r (u i) (M i j)
    left_inv := fun u ↦ by
      dsimp only
      rw [Matrix.vecMul_vecMul, hMM, Matrix.vecMul_one]
    right_inv := fun u ↦ by
      dsimp only
      rw [Matrix.vecMul_vecMul, hmM, Matrix.vecMul_one]
    continuous_toFun := continuous_vecMul_adele M
    continuous_invFun := continuous_vecMul_adele Minv }

private abbrev mkAdele (a : InfiniteAdeleRing F) (b : FiniteAdeleRing (𝓞 F) F) :
    AdeleRing (𝓞 F) F := (a, b)

/-- Right linear action of `g : GL (Fin m) (AdeleRing (𝓞 F) F)` on `AdelicVecSchwartz F m`,
sending `Φ` to `x ↦ Φ (x ᵥ* g.val)`. -/
def AdelicVecSchwartz.mulVecAction {m : ℕ} (g : GL (Fin m) (AdeleRing (𝓞 F) F))
    (Φ : AdelicVecSchwartz F m) : AdelicVecSchwartz F m where
  toFun x := Φ (x ᵥ* g.val)
  exists_level := by
    obtain ⟨I, J, h⟩ := Φ.exists_hasLevel
    rcases (AdelicVecSchwartz.hasLevel_iff Φ I J).mp h with ⟨_, hsupp, htrans⟩
    let g_fin : Matrix (Fin m) (Fin m) (FiniteAdeleRing (𝓞 F) F) := g.val.map Prod.snd
    let ginv_fin : Matrix (Fin m) (Fin m) (FiniteAdeleRing (𝓞 F) F) := (g⁻¹).val.map Prod.snd
    have hginv : g_fin * ginv_fin = 1 := by
      change (RingHom.snd _ _).mapMatrix g.val * (RingHom.snd _ _).mapMatrix (g⁻¹).val = 1
      rw [← map_mul, Units.mul_inv, map_one]
    have hopen_nhd : (⋂ p : Fin m × Fin m,
        (fun z : FiniteAdeleRing (𝓞 F) F ↦ z * g_fin p.1 p.2) ⁻¹'
          (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))) ∈
        𝓝 (0 : FiniteAdeleRing (𝓞 F) F) := by
      refine Filter.iInter_mem.mpr fun p ↦ ?_
      refine ((isOpen_finiteIdealSubgroup F I).preimage (continuous_mul_const _)).mem_nhds ?_
      simp [(finiteIdealSubgroup F I).zero_mem]
    obtain ⟨I₀, hI₀⟩ := exists_finiteIdealSubgroup_subset_of_mem_nhds_zero F hopen_nhd
    let K_box : Set (Fin m → FiniteAdeleRing (𝓞 F) F) :=
      Set.univ.pi fun _ : Fin m ↦ (finiteIdealSubgroup F J : Set (FiniteAdeleRing (𝓞 F) F))
    have hK_comp : IsCompact K_box :=
      isCompact_univ_pi fun _ ↦ isCompact_finiteIdealSubgroup F J
    have himg_comp : IsCompact ((fun z : Fin m → FiniteAdeleRing (𝓞 F) F ↦ z ᵥ* ginv_fin) ''
        K_box) :=
      hK_comp.image (continuous_vecMul_adele ginv_fin)
    have hunion_comp : IsCompact
        ((finiteIdealSubgroup F I₀ : Set (FiniteAdeleRing (𝓞 F) F)) ∪
          ⋃ k : Fin m, (fun u : Fin m → FiniteAdeleRing (𝓞 F) F ↦ u k) ''
            ((fun z ↦ z ᵥ* ginv_fin) '' K_box)) :=
      (isCompact_finiteIdealSubgroup F I₀).union
        (isCompact_iUnion fun k ↦ himg_comp.image (continuous_apply k))
    obtain ⟨J₀, hJ₀⟩ := exists_subset_finiteIdealSubgroup_of_isCompact F hunion_comp
    have hI₀J₀ : (I₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ J₀ := fun q hq ↦
      (algebraMap_mem_finiteIdealSubgroup_iff F q J₀).mp
        (hJ₀ (Set.mem_union_left _ ((algebraMap_mem_finiteIdealSubgroup_iff F q I₀).mpr hq)))
    refine ⟨I₀, J₀, hI₀J₀, fun x ⟨k, hk⟩ ↦ ?_, fun x y hy ↦ ?_⟩
    · refine hsupp (x ᵥ* g.val) ?_
      by_contra hall
      push Not at hall
      have hmemK : (fun j ↦ ((x ᵥ* g.val) j).2) ∈ K_box := fun j _ ↦ hall j
      have hrec : ((fun j ↦ ((x ᵥ* g.val) j).2) ᵥ* ginv_fin) = fun i ↦ (x i).2 := by
        have h1 : (fun j ↦ ((x ᵥ* g.val) j).2) = (fun i ↦ (x i).2) ᵥ* g_fin := by
          funext j
          change (∑ i : Fin m, x i * g.val i j).2 = ∑ i : Fin m, (x i).2 * (g.val i j).2
          rw [Prod.snd_sum]
          rfl
        rw [h1, Matrix.vecMul_vecMul, hginv, Matrix.vecMul_one]
      have hxk : (x k).2 ∈ finiteIdealSubgroup F J₀ := by
        refine hJ₀ (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k, ?_⟩))
        exact ⟨fun i ↦ (x i).2, ⟨fun j ↦ ((x ᵥ* g.val) j).2, hmemK, hrec⟩, rfl⟩
      exact hk hxk
    · have hy_vec : ∀ j : Fin m, (y ᵥ* g_fin) j ∈ finiteIdealSubgroup F I := fun j ↦ by
        change (∑ i : Fin m, y i * g_fin i j) ∈ finiteIdealSubgroup F I
        refine AddSubgroup.sum_mem (finiteIdealSubgroup F I) fun i _ ↦ ?_
        have hi := hI₀ (hy i)
        exact Set.mem_iInter.mp hi (i, j)
      have hsplit : ((fun i ↦ mkAdele (x i).1 ((x i).2 + y i)) ᵥ* g.val) =
          fun j ↦ mkAdele ((x ᵥ* g.val) j).1 (((x ᵥ* g.val) j).2 + (y ᵥ* g_fin) j) := by
        funext j
        refine Prod.ext ?_ ?_
        · change (∑ i : Fin m, mkAdele (x i).1 ((x i).2 + y i) * g.val i j).1 =
            (∑ i : Fin m, x i * g.val i j).1
          rw [Prod.fst_sum, Prod.fst_sum]
          rfl
        · change (∑ i : Fin m, mkAdele (x i).1 ((x i).2 + y i) * g.val i j).2 =
            (∑ i : Fin m, x i * g.val i j).2 + ∑ i : Fin m, y i * (g.val i j).2
          rw [Prod.snd_sum, Prod.snd_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ add_mul ((x i).2) (y i) ((g.val i j).2)
      exact (congrArg Φ hsplit).trans (htrans (x ᵥ* g.val) (y ᵥ* g_fin) hy_vec)
  exists_archSlice a := by
    let a' : Fin m → FiniteAdeleRing (𝓞 F) F := fun j ↦ ∑ i : Fin m, a i * (g.val i j).2
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (archMulVecCLE g) (Φ.archSlice a'),
      fun x_inf ↦ ?_⟩
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
    have heq_arg : (archMulVecCLE g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (x_inf i))) =
        fun j ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F
          (∑ i : Fin m, x_inf i * (g.val i j).1) := by
      funext j
      dsimp only [archMulVecCLE, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, dotProduct]
      rw [_root_.map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (map_mul _ _ _).symm
    rw [heq_arg, Φ.archSlice_apply]
    congr 1
    funext j
    refine Prod.ext ?_ ?_
    · change (∑ i : Fin m, mkAdele (x_inf i) (a i) * g.val i j).1 =
        ∑ i : Fin m, x_inf i * (g.val i j).1
      rw [Prod.fst_sum]
      rfl
    · change (∑ i : Fin m, mkAdele (x_inf i) (a i) * g.val i j).2 =
        ∑ i : Fin m, a i * (g.val i j).2
      rw [Prod.snd_sum]
      rfl

/-- Pointwise evaluation of `Φ.mulVecAction g`. -/
@[simp]
theorem AdelicVecSchwartz.mulVecAction_apply {m : ℕ} (g : GL (Fin m) (AdeleRing (𝓞 F) F))
    (Φ : AdelicVecSchwartz F m) (x : Fin m → AdeleRing (𝓞 F) F) :
    Φ.mulVecAction g x = Φ (x ᵥ* g.val) := by
  rfl

/-- `1 ∈ GL_m(𝔸_F)` acts trivially on `AdelicVecSchwartz F m`. -/
@[simp]
theorem AdelicVecSchwartz.mulVecAction_one {m : ℕ} (Φ : AdelicVecSchwartz F m) :
    Φ.mulVecAction 1 = Φ := by
  ext x
  simp [AdelicVecSchwartz.mulVecAction_apply]

/-- Composition law for `AdelicVecSchwartz.mulVecAction`. -/
theorem AdelicVecSchwartz.mulVecAction_mul {m : ℕ} (g₁ g₂ : GL (Fin m) (AdeleRing (𝓞 F) F))
    (Φ : AdelicVecSchwartz F m) :
    (Φ.mulVecAction g₂).mulVecAction g₁ = Φ.mulVecAction (g₁ * g₂) := by
  ext x
  simp [AdelicVecSchwartz.mulVecAction_apply, Matrix.vecMul_vecMul]

private def HaarGood {m : ℕ} (g : GL (Fin m) (AdeleRing (𝓞 F) F)) : Prop :=
  Measure.map (fun x : Fin m → AdeleRing (𝓞 F) F ↦ x ᵥ* g.val) (adelicVecHaar F m) =
    ((glAdelicNorm F m g : ℝ≥0) : ℝ≥0∞)⁻¹ • adelicVecHaar F m

private lemma haarGood_one {m : ℕ} : HaarGood (1 : GL (Fin m) (AdeleRing (𝓞 F) F)) := by
  dsimp only [HaarGood]
  have hid : (fun x : Fin m → AdeleRing (𝓞 F) F ↦ x ᵥ* (1 : GL (Fin m) _).val) = id := by
    funext x
    exact Matrix.vecMul_one x
  rw [hid, Measure.map_id, map_one, Units.val_one, ENNReal.coe_one, inv_one, one_smul]

private lemma haarGood_mul {m : ℕ} {g₁ g₂ : GL (Fin m) (AdeleRing (𝓞 F) F)}
    (h₁ : HaarGood g₁) (h₂ : HaarGood g₂) : HaarGood (g₁ * g₂) := by
  dsimp only [HaarGood] at h₁ h₂ ⊢
  have hcomp : (fun x : Fin m → AdeleRing (𝓞 F) F ↦ x ᵥ* (g₁ * g₂).val) =
      (fun x ↦ x ᵥ* g₂.val) ∘ (fun x ↦ x ᵥ* g₁.val) := by
    funext x
    exact (Matrix.vecMul_vecMul x g₁.val g₂.val).symm
  rw [hcomp, ← Measure.map_map (continuous_vecMul_adele g₂.val).measurable
    (continuous_vecMul_adele g₁.val).measurable, h₁,
    Measure.map_smul (hf := (continuous_vecMul_adele g₂.val).measurable.aemeasurable),
    h₂, smul_smul, map_mul, Units.val_mul, ENNReal.coe_mul, ENNReal.mul_inv (Or.inl
      (ENNReal.coe_ne_zero.mpr (Units.ne_zero _))) (Or.inl ENNReal.coe_ne_top)]

private lemma haarGood_diagonalGL :
    ∀ {m : ℕ} (d : Fin m → IdeleGroup (𝓞 F) F), HaarGood (diagonalGL d)
  | 0, d => by
    dsimp only [HaarGood]
    have hid : (fun x : Fin 0 → AdeleRing (𝓞 F) F ↦ x ᵥ* (diagonalGL d).val) = id := by
      funext x
      exact Subsingleton.elim _ _
    have hdet1 : Matrix.GeneralLinearGroup.det (diagonalGL d) = 1 := by
      apply Units.ext
      change Matrix.det (diagonalGL d).val = 1
      rw [coe_diagonalGL, Matrix.det_diagonal]
      simp
    rw [hid, Measure.map_id, glAdelicNorm_apply, hdet1, map_one, Units.val_one,
      ENNReal.coe_one, inv_one, one_smul]
  | m + 1, d => by
    dsimp only [HaarGood]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ AdeleRing (𝓞 F) F) 0
    have hmp : MeasurePreserving e (adelicVecHaar F (m + 1))
        ((adelicHaar F).prod (adelicVecHaar F m)) := by
      rw [adelicVecHaar_def, adelicVecHaar_def]
      exact MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ adelicHaar F) 0
    refine e.map_measurableEquiv_injective ?_
    have hcomm : (e ∘ fun x : Fin (m + 1) → AdeleRing (𝓞 F) F ↦ x ᵥ* (diagonalGL d).val) =
        Prod.map (fun a : AdeleRing (𝓞 F) F ↦ a * (d 0 : AdeleRing (𝓞 F) F))
          (fun u : Fin m → AdeleRing (𝓞 F) F ↦ u ᵥ* (diagonalGL (Fin.tail d)).val) ∘ e := by
      funext x
      refine Prod.ext ?_ (funext fun i ↦ ?_)
      · change (x ᵥ* (diagonalGL d).val) 0 = x 0 * (d 0 : AdeleRing (𝓞 F) F)
        rw [coe_diagonalGL, Matrix.vecMul_diagonal]
      · change (x ᵥ* (diagonalGL d).val) (Fin.succAbove 0 i) =
          ((fun k ↦ x (Fin.succAbove 0 k)) ᵥ* (diagonalGL (Fin.tail d)).val) i
        rw [coe_diagonalGL, coe_diagonalGL, Matrix.vecMul_diagonal, Matrix.vecMul_diagonal,
          Fin.succAbove_zero]
        rfl
    have hih := haarGood_diagonalGL (Fin.tail d)
    dsimp only [HaarGood] at hih
    have hdet_succ : Matrix.GeneralLinearGroup.det (diagonalGL d) =
        d 0 * Matrix.GeneralLinearGroup.det (diagonalGL (Fin.tail d)) := by
      apply Units.ext
      change Matrix.det (diagonalGL d).val =
        (d 0 : AdeleRing (𝓞 F) F) * Matrix.det (diagonalGL (Fin.tail d)).val
      rw [coe_diagonalGL, coe_diagonalGL, Matrix.det_diagonal, Matrix.det_diagonal,
        Fin.prod_univ_succ]
      rfl
    rw [Measure.map_map e.measurable (continuous_vecMul_adele _).measurable, hcomm,
      ← Measure.map_map
        ((continuous_mul_const _).prodMap (continuous_vecMul_adele _)).measurable e.measurable,
      hmp.map_eq, ← Measure.map_prod_map (adelicHaar F) (adelicVecHaar F m)
        (continuous_mul_const _).measurable (continuous_vecMul_adele _).measurable,
      map_mul_right_adelicHaar F (d 0), hih, Measure.prod_smul_left, Measure.prod_smul_right,
      smul_smul, Measure.map_smul (hf := e.measurable.aemeasurable), hmp.map_eq]
    congr 1
    simp only [glAdelicNorm_apply, hdet_succ, map_mul, Units.val_mul, ENNReal.coe_mul]
    exact (ENNReal.mul_inv (Or.inl (ENNReal.coe_ne_zero.mpr (Units.ne_zero _)))
      (Or.inl ENNReal.coe_ne_top)).symm

private lemma measurePreserving_prod_shear {k : ℕ}
    (f : (Fin k → AdeleRing (𝓞 F) F) → AdeleRing (𝓞 F) F) (hf : Continuous f) :
    MeasurePreserving
      (fun p : (Fin k → AdeleRing (𝓞 F) F) × AdeleRing (𝓞 F) F ↦ (p.1, p.2 + f p.1))
      ((adelicVecHaar F k).prod (adelicHaar F))
      ((adelicVecHaar F k).prod (adelicHaar F)) := by
  let sh : (Fin k → AdeleRing (𝓞 F) F) × AdeleRing (𝓞 F) F →
      (Fin k → AdeleRing (𝓞 F) F) × AdeleRing (𝓞 F) F :=
    fun p ↦ (p.1, p.2 + f p.1)
  have hsh_meas : Measurable sh :=
    continuous_fst.prodMk (continuous_snd.add (hf.comp continuous_fst)) |>.measurable
  refine ⟨hsh_meas, (MeasureTheory.Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply hsh_meas (hs.prod ht),
    Measure.prod_apply (hsh_meas (hs.prod ht))]
  have hslice (u : Fin k → AdeleRing (𝓞 F) F) :
      adelicHaar F (Prod.mk u ⁻¹' (sh ⁻¹' (s ×ˢ t))) =
        s.indicator (fun _ ↦ adelicHaar F t) u := by
    by_cases hu : u ∈ s
    · rw [Set.indicator_of_mem hu]
      have hpre : Prod.mk u ⁻¹' (sh ⁻¹' (s ×ˢ t)) = (· + f u) ⁻¹' t := by
        ext a
        simp [sh, hu]
      rw [hpre, measure_preimage_add_right]
    · rw [Set.indicator_of_notMem hu]
      have hpre : Prod.mk u ⁻¹' (sh ⁻¹' (s ×ˢ t)) = ∅ := by
        ext a
        simp [sh, hu]
      rw [hpre, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator hs, setLIntegral_const, mul_comm]

private lemma haarGood_transvection {m : ℕ} (i j : Fin m) (hij : i ≠ j)
    (r : AdeleRing (𝓞 F) F) :
    HaarGood (Matrix.GeneralLinearGroup.transvection i j hij r) := by
  rcases m with _ | k
  · exact Fin.elim0 i
  dsimp only [HaarGood]
  have hdet1 : Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.transvection i j hij r) = 1 := by
    apply Units.ext
    exact Matrix.det_transvection_of_ne i j hij r
  rw [glAdelicNorm_apply, hdet1, map_one, Units.val_one, ENNReal.coe_one, inv_one, one_smul]
  obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hij
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ AdeleRing (𝓞 F) F) j
  let e := e₁.trans (MeasurableEquiv.prodComm)
  have hmp₁ := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) ↦ adelicHaar F) j
  have hmp : MeasurePreserving e (adelicVecHaar F (k + 1))
      ((adelicVecHaar F k).prod (adelicHaar F)) := by
    rw [adelicVecHaar_def, adelicVecHaar_def]
    exact Measure.measurePreserving_swap.comp hmp₁
  let sh : (Fin k → AdeleRing (𝓞 F) F) × AdeleRing (𝓞 F) F →
      (Fin k → AdeleRing (𝓞 F) F) × AdeleRing (𝓞 F) F :=
    fun p ↦ (p.1, p.2 + p.1 i' * r)
  have hsh_mp := measurePreserving_prod_shear (fun u ↦ u i' * r)
    ((continuous_apply i').mul continuous_const)
  refine e.map_measurableEquiv_injective ?_
  have hcomm : (e ∘ fun x : Fin (k + 1) → AdeleRing (𝓞 F) F ↦
        x ᵥ* (Matrix.GeneralLinearGroup.transvection (j.succAbove i') j hij r).val) =
      sh ∘ e := by
    funext x
    have hvec (b : Fin (k + 1)) :
        (x ᵥ* Matrix.transvection (j.succAbove i') j r) b =
          x b + if b = j then x (j.succAbove i') * r else 0 := by
      change (x ᵥ* (1 + Matrix.single (j.succAbove i') j r)) b = _
      rw [Matrix.vecMul_add, Matrix.vecMul_one, Pi.add_apply]
      congr 1
      change ∑ a : Fin (k + 1), x a * Matrix.single (j.succAbove i') j r a b = _
      by_cases hbj : b = j
      · subst hbj
        rw [ite_eq_left rfl, Finset.sum_eq_single (b.succAbove i')]
        · rw [Matrix.single_apply_same]
        · intro a _ ha
          rw [Matrix.single_apply_of_row_ne (Ne.symm ha), mul_zero]
        · intro habs
          exact (habs (Finset.mem_univ _)).elim
      · rw [ite_eq_right hbj]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hbj), mul_zero]
    refine Prod.ext (funext fun t ↦ ?_) ?_
    · change (x ᵥ* Matrix.transvection (j.succAbove i') j r) (j.succAbove t) = x (j.succAbove t)
      rw [hvec, ite_eq_right (Fin.succAbove_ne j t), add_zero]
    · change (x ᵥ* Matrix.transvection (j.succAbove i') j r) j = x j + x (j.succAbove i') * r
      rw [hvec, ite_eq_left rfl]
  have hsh_meas : Measurable sh := hsh_mp.measurable
  rw [Measure.map_map e.measurable (continuous_vecMul_adele _).measurable, hcomm,
    ← Measure.map_map hsh_meas e.measurable, hmp.map_eq, hsh_mp.map_eq]

private lemma haarGood_of_fieldHom {L : Type*} [Field L] {m : ℕ}
    (φ : GL (Fin m) L →* GL (Fin m) (AdeleRing (𝓞 F) F))
    (hdiag : ∀ d : Fin m → Lˣ, HaarGood (φ (diagonalGL d)))
    (htrans : ∀ (i j : Fin m) (hij : i ≠ j) (c : L),
      HaarGood (φ (Matrix.GeneralLinearGroup.transvection i j hij c)))
    (g : GL (Fin m) L) :
    HaarGood (φ g) := by
  let P : Matrix (Fin m) (Fin m) L → Prop :=
    fun M ↦ ∀ h : GL (Fin m) L, h.val = M → HaarGood (φ h)
  have hdet : Matrix.det g.val ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit |>.ne_zero
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero P g.val hdet ?_ ?_ ?_ g rfl
  · intro D hD h hval
    rw [Matrix.det_diagonal] at hD
    let d : Fin m → Lˣ := fun i ↦
      Units.mk0 (D i) (Finset.prod_ne_zero_iff.mp hD i (Finset.mem_univ i))
    have h_eq : h = diagonalGL d := by
      apply Units.ext
      rw [hval, coe_diagonalGL]
      rfl
    rw [h_eq]
    exact hdiag d
  · intro t h hval
    have h_eq : h = Matrix.GeneralLinearGroup.transvection t.i t.j t.hij t.c := by
      apply Units.ext
      exact hval
    rw [h_eq]
    exact htrans t.i t.j t.hij t.c
  · intro A B hAdet hBdet hPA hPB h hval
    let hA : GL (Fin m) L :=
      { val := A
        inv := A⁻¹
        val_inv := Matrix.mul_nonsing_inv A (IsUnit.mk0 _ hAdet)
        inv_val := Matrix.nonsing_inv_mul A (IsUnit.mk0 _ hAdet) }
    let hB : GL (Fin m) L :=
      { val := B
        inv := B⁻¹
        val_inv := Matrix.mul_nonsing_inv B (IsUnit.mk0 _ hBdet)
        inv_val := Matrix.nonsing_inv_mul B (IsUnit.mk0 _ hBdet) }
    have h_eq : h = hA * hB := Units.ext hval
    rw [h_eq, map_mul]
    exact haarGood_mul (hPA hA rfl) (hPB hB rfl)

private lemma map_one_add_single_eq {m : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (i j : Fin m) (c : R) :
    (1 + Matrix.single i j c).map f = 1 + Matrix.single i j (f c) := by
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, map_add]
  congr 1
  · by_cases hd : a = b
    · subst hd
      simp
    · simp [Matrix.one_apply_ne hd]
  · by_cases hab : i = a ∧ j = b
    · rcases hab with ⟨rfl, rfl⟩
      simp
    · rw [Matrix.single_apply, Matrix.single_apply, ite_eq_right hab, ite_eq_right hab, map_zero]

private lemma map_diagonal_eq {m : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (d : Fin m → R) :
    (Matrix.diagonal d).map f = Matrix.diagonal (fun k ↦ f (d k)) := by
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.map_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · simp [Matrix.diagonal_apply_ne _ hab]

private lemma fst_ofComp_apply_same' (w : InfinitePlace F) (y : w.Completion) :
    (AdeleRing.ofCompletion (𝓞 F) F w y).1 w = y := by
  change (InfiniteAdeleRing.ofCompletion w y) w = y
  rw [InfiniteAdeleRing.ofCompletion_apply, Pi.mulSingle_eq_same]

private lemma fst_ofComp_apply_of_ne' {w w' : InfinitePlace F} (hw : w' ≠ w) (y : w.Completion) :
    (AdeleRing.ofCompletion (𝓞 F) F w y).1 w' = 1 := by
  classical
  change (InfiniteAdeleRing.ofCompletion w y) w' = 1
  simp [InfiniteAdeleRing.ofCompletion_apply, hw]

private lemma snd_ofAdic_apply_same' (v : HeightOneSpectrum (𝓞 F)) (y : v.adicCompletion F) :
    (AdeleRing.ofAdicCompletion (𝓞 F) F v y).2 v = y :=
  @RestrictedProduct.mulSingle_eq_same _ _ _ _ (fun u ↦ u.adicCompletionIntegers F)
    (Classical.decEq _) _ _ v y

private lemma snd_ofAdic_apply_of_ne' {v w : HeightOneSpectrum (𝓞 F)} (hw : w ≠ v)
    (y : v.adicCompletion F) :
    (AdeleRing.ofAdicCompletion (𝓞 F) F v y).2 w = 1 :=
  @RestrictedProduct.mulSingle_eq_of_ne _ _ _ _ (fun u ↦ u.adicCompletionIntegers F)
    (Classical.decEq _) _ _ v w y hw

private lemma haarGood_glOfCompletion {m : ℕ} (w : InfinitePlace F)
    (g : GL (Fin m) w.Completion) :
    HaarGood (glOfCompletion F m w g) := by
  let evalInf (w' : InfinitePlace F) : AdeleRing (𝓞 F) F →+* w'.Completion :=
    (Pi.evalRingHom (fun u : InfinitePlace F ↦ u.Completion) w').comp
      (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
  refine haarGood_of_fieldHom (glOfCompletion F m w) (fun d ↦ ?_) (fun i j hij c ↦ ?_) g
  · let d' : Fin m → IdeleGroup (𝓞 F) F := fun k ↦ IdeleGroup.ofCompletion (𝓞 F) F w (d k)
    have heq : glOfCompletion F m w (diagonalGL d) = diagonalGL d' := by
      apply Units.ext
      have hfst (w' : InfinitePlace F) :
          (glOfCompletion F m w (diagonalGL d)).val.map (evalInf w') =
            (diagonalGL d').val.map (evalInf w') := by
        by_cases hw : w' = w
        · subst hw
          change (glOfCompletion F m w' (diagonalGL d)).val.map (fun a ↦ a.1 w') = _
          rw [(glOfCompletion_def F m w' (diagonalGL d)).1, coe_diagonalGL, coe_diagonalGL,
            map_diagonal_eq]
          exact congrArg Matrix.diagonal (funext fun k ↦ (fst_ofComp_apply_same' w' (d k)).symm)
        · change (glOfCompletion F m w (diagonalGL d)).val.map (fun a ↦ a.1 w') = _
          rw [glOfCompletion_val_fst_of_ne F m hw, coe_diagonalGL, map_diagonal_eq]
          have h1 : (fun k ↦ evalInf w' (d' k : AdeleRing (𝓞 F) F)) = 1 :=
            funext fun k ↦ fst_ofComp_apply_of_ne' hw (d k)
          simp only [h1, Pi.one_def, Matrix.diagonal_one]
      have hsnd : (glOfCompletion F m w (diagonalGL d)).val.map Prod.snd =
          (diagonalGL d').val.map Prod.snd := by
        rw [(glOfCompletion_def F m w (diagonalGL d)).2, coe_diagonalGL,
          show (Matrix.diagonal fun k ↦ (d' k : AdeleRing (𝓞 F) F)).map Prod.snd =
            (Matrix.diagonal fun k ↦ (d' k : AdeleRing (𝓞 F) F)).map (RingHom.snd _ _) from rfl,
          map_diagonal_eq]
        have h1 : (fun k ↦ (RingHom.snd _ _) (d' k : AdeleRing (𝓞 F) F)) = 1 :=
          funext fun _ ↦ rfl
        simp only [h1, Pi.one_def, Matrix.diagonal_one]
      refine Matrix.ext fun a b ↦ Prod.ext (funext fun w' ↦ ?_) ?_
      · exact congrArg (fun M : Matrix _ _ _ ↦ M a b) (hfst w')
      · exact congrArg (fun M : Matrix _ _ _ ↦ M a b) hsnd
    rw [heq]
    exact haarGood_diagonalGL d'
  · let c' : AdeleRing (𝓞 F) F := AdeleRing.ofCompletion (𝓞 F) F w (c + 1) - 1
    have heq : glOfCompletion F m w (Matrix.GeneralLinearGroup.transvection i j hij c) =
        Matrix.GeneralLinearGroup.transvection i j hij c' := by
      apply Units.ext
      have hfst (w' : InfinitePlace F) :
          (glOfCompletion F m w
            (Matrix.GeneralLinearGroup.transvection i j hij c)).val.map (evalInf w') =
            (1 + Matrix.single i j c').map (evalInf w') := by
        rw [map_one_add_single_eq]
        by_cases hw : w' = w
        · subst hw
          change (glOfCompletion F m w' _).val.map (fun a ↦ a.1 w') = _
          rw [(glOfCompletion_def F m w' _).1]
          have hc : evalInf w' c' = c := by
            change (AdeleRing.ofCompletion (𝓞 F) F w' (c + 1)).1 w' - 1 = c
            rw [fst_ofComp_apply_same', add_sub_cancel_right]
          rw [hc]
          rfl
        · change (glOfCompletion F m w _).val.map (fun a ↦ a.1 w') = _
          rw [glOfCompletion_val_fst_of_ne F m hw]
          have hc0 : evalInf w' c' = 0 := by
            change (AdeleRing.ofCompletion (𝓞 F) F w (c + 1)).1 w' - 1 = 0
            rw [fst_ofComp_apply_of_ne' hw, sub_self]
          rw [hc0, Matrix.single_zero, add_zero]
      have hsnd : (glOfCompletion F m w
          (Matrix.GeneralLinearGroup.transvection i j hij c)).val.map Prod.snd =
          (1 + Matrix.single i j c').map Prod.snd := by
        rw [(glOfCompletion_def F m w _).2,
          show (1 + Matrix.single i j c').map Prod.snd =
            (1 + Matrix.single i j c').map (RingHom.snd _ _) from rfl,
          map_one_add_single_eq]
        have hc0 : RingHom.snd _ _ c' = 0 := sub_self 1
        rw [hc0, Matrix.single_zero, add_zero]
      refine Matrix.ext fun a b ↦ Prod.ext (funext fun w' ↦ ?_) ?_
      · exact congrArg (fun M : Matrix _ _ _ ↦ M a b) (hfst w')
      · exact congrArg (fun M : Matrix _ _ _ ↦ M a b) hsnd
    rw [heq]
    exact haarGood_transvection i j hij c'

private lemma haarGood_glOfAdicCompletion {m : ℕ} (v : HeightOneSpectrum (𝓞 F))
    (g : GL (Fin m) (v.adicCompletion F)) :
    HaarGood (glOfAdicCompletion F m v g) := by
  let evalFin (v' : HeightOneSpectrum (𝓞 F)) : AdeleRing (𝓞 F) F →+* v'.adicCompletion F :=
    { toFun := fun a ↦ a.2 v'
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine haarGood_of_fieldHom (glOfAdicCompletion F m v) (fun d ↦ ?_) (fun i j hij c ↦ ?_) g
  · let d' : Fin m → IdeleGroup (𝓞 F) F := fun k ↦ IdeleGroup.ofAdicCompletion (𝓞 F) F v (d k)
    have heq : glOfAdicCompletion F m v (diagonalGL d) = diagonalGL d' := by
      apply Units.ext
      have hfst : (glOfAdicCompletion F m v (diagonalGL d)).val.map Prod.fst =
          (diagonalGL d').val.map Prod.fst := by
        rw [(glOfAdicCompletion_def F m v (diagonalGL d)).1, coe_diagonalGL,
          show (Matrix.diagonal fun k ↦ (d' k : AdeleRing (𝓞 F) F)).map Prod.fst =
            (Matrix.diagonal fun k ↦ (d' k : AdeleRing (𝓞 F) F)).map (RingHom.fst _ _) from rfl,
          map_diagonal_eq]
        have h1 : (fun k ↦ (RingHom.fst _ _) (d' k : AdeleRing (𝓞 F) F)) = 1 :=
          funext fun _ ↦ rfl
        simp only [h1, Pi.one_def, Matrix.diagonal_one]
      have hsnd (v' : HeightOneSpectrum (𝓞 F)) :
          (glOfAdicCompletion F m v (diagonalGL d)).val.map (evalFin v') =
            (diagonalGL d').val.map (evalFin v') := by
        by_cases hv : v' = v
        · subst hv
          change (glOfAdicCompletion F m v' (diagonalGL d)).val.map (fun a ↦ a.2 v') = _
          rw [(glOfAdicCompletion_def F m v' (diagonalGL d)).2, coe_diagonalGL, coe_diagonalGL,
            map_diagonal_eq]
          exact congrArg Matrix.diagonal (funext fun k ↦ (snd_ofAdic_apply_same' v' (d k)).symm)
        · change (glOfAdicCompletion F m v (diagonalGL d)).val.map (fun a ↦ a.2 v') = _
          rw [glOfAdicCompletion_val_snd_of_ne F m hv, coe_diagonalGL, map_diagonal_eq]
          have h1 : (fun k ↦ evalFin v' (d' k : AdeleRing (𝓞 F) F)) = 1 :=
            funext fun k ↦ snd_ofAdic_apply_of_ne' hv (d k)
          simp only [h1, Pi.one_def, Matrix.diagonal_one]
      refine Matrix.ext fun a b ↦ Prod.ext ?_ (FiniteAdeleRing.ext F fun v' ↦ ?_)
      · exact congrArg (fun M : Matrix _ _ _ ↦ M a b) hfst
      · exact congrArg (fun M : Matrix _ _ _ ↦ M a b) (hsnd v')
    rw [heq]
    exact haarGood_diagonalGL d'
  · let c' : AdeleRing (𝓞 F) F := AdeleRing.ofAdicCompletion (𝓞 F) F v (c + 1) - 1
    have heq : glOfAdicCompletion F m v (Matrix.GeneralLinearGroup.transvection i j hij c) =
        Matrix.GeneralLinearGroup.transvection i j hij c' := by
      apply Units.ext
      have hfst : (glOfAdicCompletion F m v
          (Matrix.GeneralLinearGroup.transvection i j hij c)).val.map Prod.fst =
          (1 + Matrix.single i j c').map Prod.fst := by
        rw [(glOfAdicCompletion_def F m v _).1,
          show (1 + Matrix.single i j c').map Prod.fst =
            (1 + Matrix.single i j c').map (RingHom.fst _ _) from rfl,
          map_one_add_single_eq]
        have hc0 : RingHom.fst _ _ c' = 0 := sub_self 1
        rw [hc0, Matrix.single_zero, add_zero]
      have hsnd (v' : HeightOneSpectrum (𝓞 F)) :
          (glOfAdicCompletion F m v
            (Matrix.GeneralLinearGroup.transvection i j hij c)).val.map (evalFin v') =
            (1 + Matrix.single i j c').map (evalFin v') := by
        rw [map_one_add_single_eq]
        by_cases hv : v' = v
        · subst hv
          change (glOfAdicCompletion F m v' _).val.map (fun a ↦ a.2 v') = _
          rw [(glOfAdicCompletion_def F m v' _).2]
          have hc : evalFin v' c' = c := by
            change (AdeleRing.ofAdicCompletion (𝓞 F) F v' (c + 1)).2 v' - 1 = c
            rw [snd_ofAdic_apply_same', add_sub_cancel_right]
          rw [hc]
          rfl
        · change (glOfAdicCompletion F m v _).val.map (fun a ↦ a.2 v') = _
          rw [glOfAdicCompletion_val_snd_of_ne F m hv]
          have hc0 : evalFin v' c' = 0 := by
            change (AdeleRing.ofAdicCompletion (𝓞 F) F v (c + 1)).2 v' - 1 = 0
            rw [snd_ofAdic_apply_of_ne' hv, sub_self]
          rw [hc0, Matrix.single_zero, add_zero]
      refine Matrix.ext fun a b ↦ Prod.ext ?_ (FiniteAdeleRing.ext F fun v' ↦ ?_)
      · exact congrArg (fun M : Matrix _ _ _ ↦ M a b) hfst
      · exact congrArg (fun M : Matrix _ _ _ ↦ M a b) (hsnd v')
    rw [heq]
    exact haarGood_transvection i j hij c'

private lemma haarGood_integralTail {m : ℕ} (g : GL (Fin m) (AdeleRing (𝓞 F) F))
    (hfst : g.val.map Prod.fst = 1)
    (hint : ∀ i j : Fin m, (g.val i j).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F)
    (hint_inv : ∀ i j : Fin m, ((g⁻¹).val i j).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F) :
    HaarGood g := by
  dsimp only [HaarGood]
  have hfst_inv : (g⁻¹).val.map Prod.fst = 1 := by
    have hmul : (RingHom.fst _ _).mapMatrix g.val *
        (RingHom.fst _ _).mapMatrix (g⁻¹).val = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h1 : (RingHom.fst _ _).mapMatrix g.val = 1 := hfst
    rwa [h1, one_mul] at hmul
  have hnorm1 : glAdelicNorm F m g = 1 := by
    rw [glAdelicNorm_apply]
    let z : IdeleGroup (𝓞 F) F := Matrix.GeneralLinearGroup.det g
    have hz_fst : (z : AdeleRing (𝓞 F) F).1 = 1 := by
      change (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) (Matrix.det g.val) = 1
      rw [RingHom.map_det]
      change Matrix.det (g.val.map Prod.fst) = 1
      rw [hfst, Matrix.det_one]
    have hmat_int : ∀ (M : Matrix (Fin m) (Fin m) (AdeleRing (𝓞 F) F)),
        (∀ i j, (M i j).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F) →
        (Matrix.det M).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F := fun M hM ↦ by
      change (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) (Matrix.det M) ∈ _
      rw [RingHom.map_det, Matrix.det_apply']
      refine sum_mem fun σ _ ↦ ?_
      exact mul_mem (intCast_mem _ _) (prod_mem fun i _ ↦ hM (σ i) i)
    have hz_fin : IdeleGroup.toFiniteIdele (𝓞 F) F z ∈ FiniteAdeleRing.integralUnits (𝓞 F) F := by
      rw [FiniteAdeleRing.mem_integralUnits_iff_forall_mem_adicCompletionIntegers]
      have h1 := FiniteAdeleRing.mem_integralAdeles.mp (hmat_int g.val hint)
      have h2 := FiniteAdeleRing.mem_integralAdeles.mp (hmat_int (g⁻¹).val hint_inv)
      intro v
      refine ⟨?_, ?_⟩
      · rw [IdeleGroup.coe_toFiniteIdele]
        exact h1 v
      · have hinv_eq : (((IdeleGroup.toFiniteIdele (𝓞 F) F z)⁻¹ :
            (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) =
            (Matrix.det (g⁻¹).val).2 := by
          rw [← map_inv, IdeleGroup.coe_toFiniteIdele]
          change ((z⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F).2 = _
          rw [← map_inv]
          rfl
        rw [hinv_eq]
        exact h2 v
    have hnorm_eq := mixedEmbedding_norm_eq_ideleNorm hz_fin
    rw [hz_fst, map_one, map_one] at hnorm_eq
    apply Units.ext
    ext
    exact hnorm_eq.symm
  rw [hnorm1, Units.val_one, ENNReal.coe_one, inv_one, one_smul]
  let eAdd : (Fin m → AdeleRing (𝓞 F) F) ≃+ (Fin m → AdeleRing (𝓞 F) F) :=
    { toFun := fun x ↦ x ᵥ* g.val
      invFun := fun x ↦ x ᵥ* (g⁻¹).val
      left_inv := fun x ↦ by
        dsimp only
        rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
      right_inv := fun x ↦ by
        dsimp only
        rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
      map_add' := fun x y ↦ Matrix.add_vecMul g.val x y }
  have : IsAddHaarMeasure (Measure.map eAdd (adelicVecHaar F m)) :=
    AddEquiv.isAddHaarMeasure_map (adelicVecHaar F m) eAdd
      (continuous_vecMul_adele g.val) (continuous_vecMul_adele (g⁻¹).val)
  set c : ℝ≥0 := addHaarScalarFactor (Measure.map eAdd (adelicVecHaar F m)) (adelicVecHaar F m)
  have hc : Measure.map eAdd (adelicVecHaar F m) = (c : ℝ≥0∞) • adelicVecHaar F m :=
    isAddLeftInvariant_eq_smul _ _
  let U_mix : Set (mixedSpace F) :=
    (Set.univ.pi fun _ : {w : InfinitePlace F // w.IsReal} ↦ Metric.ball (0 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : {w : InfinitePlace F // w.IsComplex} ↦ Metric.ball (0 : ℂ) 1)
  let K_mix : Set (mixedSpace F) :=
    (Set.univ.pi fun _ : {w : InfinitePlace F // w.IsReal} ↦ Metric.closedBall (0 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : {w : InfinitePlace F // w.IsComplex} ↦ Metric.closedBall (0 : ℂ) 1)
  have hU_open : IsOpen U_mix :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball).prod
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball)
  have hK_comp : IsCompact K_mix :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℝ) 1).prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1)
  have hUK : U_mix ⊆ K_mix :=
    Set.prod_mono (Set.pi_mono fun _ _ ↦ Metric.ball_subset_closedBall)
      (Set.pi_mono fun _ _ ↦ Metric.ball_subset_closedBall)
  let U_inf : Set (InfiniteAdeleRing F) :=
    (InfiniteAdeleRing.homeomorphMixedSpace F).symm '' U_mix
  let K_inf : Set (InfiniteAdeleRing F) :=
    (InfiniteAdeleRing.homeomorphMixedSpace F).symm '' K_mix
  let B₀ : Set (AdeleRing (𝓞 F) F) :=
    U_inf ×ˢ (finiteIdealSubgroup F 1 : Set (FiniteAdeleRing (𝓞 F) F))
  let B : Set (Fin m → AdeleRing (𝓞 F) F) := Set.univ.pi fun _ : Fin m ↦ B₀
  have hB_open : IsOpen B :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦
      ((InfiniteAdeleRing.homeomorphMixedSpace F).symm.isOpenMap U_mix hU_open).prod
        (isOpen_finiteIdealSubgroup F 1)
  have hB_ne : B.Nonempty :=
    ⟨fun _ ↦ ((InfiniteAdeleRing.homeomorphMixedSpace F).symm 0, 0),
      fun _ _ ↦ ⟨⟨0, ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩, rfl⟩,
        (finiteIdealSubgroup F 1).zero_mem⟩⟩
  have hB_pos : adelicVecHaar F m B ≠ 0 :=
    (hB_open.measure_pos (adelicVecHaar F m) hB_ne).ne'
  have hB_lt_top : adelicVecHaar F m B ≠ ∞ := by
    have : IsAddHaarMeasure (adelicHaar F) := inferInstance
    rw [adelicVecHaar_def]
    dsimp only [B]
    rw [Measure.pi_pi]
    refine (ENNReal.prod_lt_top fun _ _ ↦ ?_).ne
    have hB₀_sub : B₀ ⊆ K_inf ×ˢ (finiteIdealSubgroup F 1 : Set (FiniteAdeleRing (𝓞 F) F)) :=
      Set.prod_mono (Set.image_mono hUK) Set.Subset.rfl
    have hcomp_prod : IsCompact
        (K_inf ×ˢ (finiteIdealSubgroup F 1 : Set (FiniteAdeleRing (𝓞 F) F))) :=
      (hK_comp.image (InfiniteAdeleRing.homeomorphMixedSpace F).symm.continuous).prod
        (isCompact_finiteIdealSubgroup F 1)
    exact (measure_mono hB₀_sub).trans_lt hcomp_prod.measure_lt_top
  have hvec_mem : ∀ (M : Matrix (Fin m) (Fin m) (AdeleRing (𝓞 F) F)),
      M.map Prod.fst = 1 →
      (∀ i j, (M i j).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F) →
      ∀ x ∈ B, (x ᵥ* M) ∈ B := fun M hMfst hMint x hx j _ ↦ by
    have hfst_j : ((x ᵥ* M) j).1 = (x j).1 := by
      change (∑ i : Fin m, x i * M i j).1 = (x j).1
      rw [Prod.fst_sum]
      have h1 (i : Fin m) : (M i j).1 = (1 : Matrix (Fin m) (Fin m) (InfiniteAdeleRing F)) i j :=
        congrArg (fun N : Matrix _ _ _ ↦ N i j) hMfst
      exact (Finset.sum_congr rfl fun i _ ↦
        show (x i * M i j).1 = (x i).1 * (1 : Matrix (Fin m) (Fin m) (InfiniteAdeleRing F)) i j
          from congrArg ((x i).1 * ·) (h1 i)).trans
        (congrFun (Matrix.vecMul_one (fun i ↦ (x i).1)) j)
    have hsnd_j : ((x ᵥ* M) j).2 ∈ finiteIdealSubgroup F 1 := by
      rw [← SetLike.mem_coe, finiteIdealSubgroup_one]
      change (∑ i : Fin m, x i * M i j).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F
      rw [Prod.snd_sum]
      refine sum_mem fun i _ ↦ mul_mem ?_ (hMint i j)
      have hxi := (hx i trivial).2
      rw [← SetLike.mem_coe, ← finiteIdealSubgroup_one]
      exact hxi
    exact ⟨hfst_j ▸ (hx j trivial).1, hsnd_j⟩
  have hpre : eAdd ⁻¹' B = B := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hvec_mem g.val hfst hint x hx⟩
    have hx' := hvec_mem (g⁻¹).val hfst_inv hint_inv (x ᵥ* g.val) hx
    rwa [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one] at hx'
  have heval := congrArg (fun ν : Measure _ ↦ ν B) hc
  rw [Measure.map_apply (show Measurable ⇑eAdd from (continuous_vecMul_adele g.val).measurable)
      hB_open.measurableSet, hpre, _root_.smul_apply, smul_eq_mul] at heval
  have heval1 : 1 * adelicVecHaar F m B = (c : ℝ≥0∞) * adelicVecHaar F m B := by
    rw [one_mul]
    exact heval
  have hc1 : (c : ℝ≥0∞) = 1 :=
    ((ENNReal.mul_left_inj hB_pos hB_lt_top).mp heval1).symm
  rw [hc1, one_smul] at hc
  change Measure.map (fun x ↦ x ᵥ* g.val) (adelicVecHaar F m) = adelicVecHaar F m at hc
  exact hc

private lemma haarGood_list_prod {m : ℕ} {α : Type*} (l : List α)
    (f : α → GL (Fin m) (AdeleRing (𝓞 F) F)) (hf : ∀ a ∈ l, HaarGood (f a)) :
    HaarGood (l.map f).prod := by
  induction l with
  | nil => exact haarGood_one
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons]
    exact haarGood_mul (hf a List.mem_cons_self) (ih fun b hb ↦ hf b (List.mem_cons_of_mem _ hb))

private lemma exists_arch_factor_fst_eq {m : ℕ} (g : GL (Fin m) (AdeleRing (𝓞 F) F)) :
    ∃ g_arch : GL (Fin m) (AdeleRing (𝓞 F) F),
      HaarGood g_arch ∧
      (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).mapMatrix g_arch.val =
        (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).mapMatrix g.val := by
  classical
  let evalInf (w : InfinitePlace F) : AdeleRing (𝓞 F) F →+* w.Completion :=
    (Pi.evalRingHom (fun u : InfinitePlace F ↦ u.Completion) w).comp
      (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
  let g_w (w : InfinitePlace F) : GL (Fin m) w.Completion :=
    Matrix.GeneralLinearGroup.map (evalInf w) g
  refine ⟨((Finset.univ : Finset (InfinitePlace F)).toList.map fun w ↦
      glOfCompletion F m w (g_w w)).prod,
    haarGood_list_prod _ _ fun w _ ↦ haarGood_glOfCompletion w (g_w w), ?_⟩
  have hprod : ∀ (l : List (InfinitePlace F)), l.Nodup →
      ∀ w' : InfinitePlace F,
        (evalInf w').mapMatrix
          (l.map fun w ↦ glOfCompletion F m w (g_w w)).prod.val =
          if w' ∈ l then (evalInf w').mapMatrix g.val else 1 := by
    intro l hl w'
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ↓reduceIte, Units.val_one, map_one]
    | cons w₀ t ih =>
      rcases List.nodup_cons.mp hl with ⟨hw₀, hlt⟩
      rw [List.map_cons, List.prod_cons, Units.val_mul, map_mul, ih hlt]
      by_cases hw' : w' = w₀
      · subst hw'
        rw [ite_eq_left List.mem_cons_self, ite_eq_right hw₀, mul_one]
        exact Matrix.ext fun i j ↦
          congrArg (fun N : Matrix _ _ _ ↦ N i j) (glOfCompletion_def F m w' (g_w w')).1
      · simp only [List.mem_cons, hw', false_or]
        have h1 : (evalInf w').mapMatrix (glOfCompletion F m w₀ (g_w w₀)).val = 1 :=
          Matrix.ext fun i j ↦
            congrArg (fun N : Matrix _ _ _ ↦ N i j) (glOfCompletion_val_fst_of_ne F m hw' (g_w w₀))
        rw [h1, one_mul]
  refine Matrix.ext fun i j ↦ funext fun w' ↦ ?_
  have hw' := congrArg (fun M : Matrix (Fin m) (Fin m) w'.Completion ↦ M i j)
    (hprod (Finset.univ : Finset (InfinitePlace F)).toList (Finset.nodup_toList _) w')
  rw [ite_eq_left (Finset.mem_toList.mpr (Finset.mem_univ w'))] at hw'
  exact hw'

private abbrev evalAdicFin (v : HeightOneSpectrum (𝓞 F)) :
    AdeleRing (𝓞 F) F →+* v.adicCompletion F :=
  (RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)

private lemma exists_fin_factor_on_finset [DecidableEq (HeightOneSpectrum (𝓞 F))] {m : ℕ}
    (g₁ : GL (Fin m) (AdeleRing (𝓞 F) F)) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ g_fin_S : GL (Fin m) (AdeleRing (𝓞 F) F),
      HaarGood g_fin_S ∧
      (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).mapMatrix g_fin_S.val = 1 ∧
      ∀ v' : HeightOneSpectrum (𝓞 F),
        (evalAdicFin v').mapMatrix g_fin_S.val =
          if v' ∈ S then (evalAdicFin v').mapMatrix g₁.val else 1 := by
  let g_v (v : HeightOneSpectrum (𝓞 F)) : GL (Fin m) (v.adicCompletion F) :=
    Matrix.GeneralLinearGroup.map (evalAdicFin v) g₁
  refine ⟨(S.toList.map fun v ↦ glOfAdicCompletion F m v (g_v v)).prod,
    haarGood_list_prod _ _ fun v _ ↦ haarGood_glOfAdicCompletion v (g_v v), ?_, ?_⟩
  · have hprod : ∀ (l : List (HeightOneSpectrum (𝓞 F))),
        (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).mapMatrix
          (l.map fun v ↦ glOfAdicCompletion F m v (g_v v)).prod.val = 1 := by
      intro l
      induction l with
      | nil => simp
      | cons v₀ u ih =>
        rw [List.map_cons, List.prod_cons, Units.val_mul, map_mul, ih, mul_one]
        exact Matrix.ext fun i j ↦
          congrArg (fun N : Matrix _ _ _ ↦ N i j) (glOfAdicCompletion_def F m v₀ (g_v v₀)).1
    exact hprod S.toList
  · intro v'
    have hprod : ∀ (l : List (HeightOneSpectrum (𝓞 F))), l.Nodup →
        (evalAdicFin v').mapMatrix (l.map fun v ↦ glOfAdicCompletion F m v (g_v v)).prod.val =
          if v' ∈ l then (evalAdicFin v').mapMatrix g₁.val else 1 := by
      intro l hl
      induction l with
      | nil =>
        simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ↓reduceIte, Units.val_one,
          map_one]
      | cons v₀ u ih =>
        rcases List.nodup_cons.mp hl with ⟨hv₀, hlu⟩
        rw [List.map_cons, List.prod_cons, Units.val_mul, map_mul, ih hlu]
        by_cases hv' : v' = v₀
        · subst hv'
          rw [ite_eq_left List.mem_cons_self, ite_eq_right hv₀, mul_one]
          exact Matrix.ext fun i j ↦
            congrArg (fun N : Matrix _ _ _ ↦ N i j) (glOfAdicCompletion_def F m v' (g_v v')).2
        · simp only [List.mem_cons, hv', false_or]
          have h1 : (evalAdicFin v').mapMatrix (glOfAdicCompletion F m v₀ (g_v v₀)).val = 1 :=
            Matrix.ext fun i j ↦
              congrArg (fun N : Matrix _ _ _ ↦ N i j)
                (glOfAdicCompletion_val_snd_of_ne F m hv' (g_v v₀))
          rw [h1, one_mul]
    simpa only [Finset.mem_toList] using hprod S.toList S.nodup_toList

/-- **$\mathrm{GL}_m(\mathbb{A}_F)$ Haar Measure Scaling**: right multiplication $x \mapsto x g$
scales `adelicVecHaar F m` by $\|\det g\|_{\mathbb{A}}^{-1}$. -/
theorem map_mulVec_adelicVecHaar {m : ℕ} (g : GL (Fin m) (AdeleRing (𝓞 F) F)) :
    Measure.map (fun x : Fin m → AdeleRing (𝓞 F) F ↦ x ᵥ* g.val) (adelicVecHaar F m) =
      ((glAdelicNorm F m g : ℝ≥0) : ℝ≥0∞)⁻¹ • adelicVecHaar F m := by
  change HaarGood g
  classical
  obtain ⟨g_arch, hgood_arch, harch_fst⟩ := exists_arch_factor_fst_eq g
  set g₁ : GL (Fin m) (AdeleRing (𝓞 F) F) := g_arch⁻¹ * g with hg₁_def
  have hg₁_fst : (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).mapMatrix g₁.val =
      1 := by
    rw [hg₁_def, Units.val_mul, map_mul, ← harch_fst, ← map_mul, Units.inv_mul, map_one]
  have hex_S (p : Fin m × Fin m) : ∃ Sp : Finset (HeightOneSpectrum (𝓞 F)),
      (g₁.val p.1 p.2).2 ∈ FiniteAdeleRing.sIntegralAdeles (𝓞 F) F (Sp : Set _) ∧
      ((g₁⁻¹).val p.1 p.2).2 ∈ FiniteAdeleRing.sIntegralAdeles (𝓞 F) F (Sp : Set _) := by
    obtain ⟨S₁, hS₁⟩ := FiniteAdeleRing.exists_finset_mem_sIntegralAdeles (g₁.val p.1 p.2).2
    obtain ⟨S₂, hS₂⟩ := FiniteAdeleRing.exists_finset_mem_sIntegralAdeles ((g₁⁻¹).val p.1 p.2).2
    refine ⟨S₁ ∪ S₂, ?_, ?_⟩
    · exact FiniteAdeleRing.sIntegralAdeles_mono (𝓞 F) F
        (Finset.coe_subset.mpr Finset.subset_union_left) hS₁
    · exact FiniteAdeleRing.sIntegralAdeles_mono (𝓞 F) F
        (Finset.coe_subset.mpr Finset.subset_union_right) hS₂
  choose Sp hSp using hex_S
  let S : Finset (HeightOneSpectrum (𝓞 F)) := Finset.univ.biUnion Sp
  obtain ⟨g_fin_S, hgood_fin_S, hfin_S_fst, hfin_S_snd⟩ := exists_fin_factor_on_finset g₁ S
  let evalFin := @evalAdicFin F _ _
  set g_tail : GL (Fin m) (AdeleRing (𝓞 F) F) := g_fin_S⁻¹ * g₁ with hgtail_def
  have htail_fst : g_tail.val.map Prod.fst = 1 := by
    have hinv_fst : (RingHom.fst _ _).mapMatrix (g_fin_S⁻¹).val = 1 := by
      have hmul : (RingHom.fst _ _).mapMatrix (g_fin_S⁻¹).val *
          (RingHom.fst _ _).mapMatrix g_fin_S.val = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      rwa [hfin_S_fst, mul_one] at hmul
    have h1 : (RingHom.fst _ _).mapMatrix g_tail.val = 1 := by
      rw [hgtail_def, Units.val_mul, map_mul, hinv_fst, hg₁_fst, one_mul]
    exact Matrix.ext fun i j ↦ congrArg (fun N : Matrix _ _ _ ↦ N i j) h1
  have htail_snd (v' : HeightOneSpectrum (𝓞 F)) :
      (evalFin v').mapMatrix g_tail.val =
        if v' ∈ S then 1 else (evalFin v').mapMatrix g₁.val := by
    rw [hgtail_def, Units.val_mul, map_mul]
    have hmul : (evalFin v').mapMatrix (g_fin_S⁻¹).val *
        (evalFin v').mapMatrix g_fin_S.val = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have heqS := hfin_S_snd v'
    change (evalFin v').mapMatrix g_fin_S.val = _ at heqS
    by_cases hv' : v' ∈ S
    · rw [ite_eq_left hv'] at heqS ⊢
      rwa [heqS] at hmul
    · rw [ite_eq_right hv'] at heqS ⊢
      rw [heqS, mul_one] at hmul
      rw [hmul, one_mul]
  have htail_inv_snd (v' : HeightOneSpectrum (𝓞 F)) :
      (evalFin v').mapMatrix (g_tail⁻¹).val =
        if v' ∈ S then 1 else (evalFin v').mapMatrix (g₁⁻¹).val := by
    have hmul : (evalFin v').mapMatrix g_tail.val *
        (evalFin v').mapMatrix (g_tail⁻¹).val = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [htail_snd v'] at hmul
    by_cases hv' : v' ∈ S
    · rw [ite_eq_left hv'] at hmul ⊢
      rwa [one_mul] at hmul
    · rw [ite_eq_right hv'] at hmul ⊢
      have hmul₁ : (evalFin v').mapMatrix (g₁⁻¹).val *
          (evalFin v').mapMatrix g₁.val = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      have h1 := congrArg ((evalFin v').mapMatrix (g₁⁻¹).val * ·) hmul
      rwa [← Matrix.mul_assoc, hmul₁, one_mul, mul_one] at h1
  have hone_int (v' : HeightOneSpectrum (𝓞 F)) (i j : Fin m) :
      ((1 : Matrix (Fin m) (Fin m) (v'.adicCompletion F)) i j) ∈
        v'.adicCompletionIntegers F := by
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  have hmem_int (h : GL (Fin m) (AdeleRing (𝓞 F) F)) (h₀ : GL (Fin m) (AdeleRing (𝓞 F) F))
      (hsnd_eq : ∀ v', (evalFin v').mapMatrix h.val =
        if v' ∈ S then 1 else (evalFin v').mapMatrix h₀.val)
      (hh₀ : ∀ i j v', v' ∉ Sp (i, j) → (h₀.val i j).2 v' ∈ v'.adicCompletionIntegers F)
      (i j : Fin m) : (h.val i j).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F := by
    rw [FiniteAdeleRing.mem_integralAdeles]
    intro v'
    have hv := congrArg (fun M : Matrix _ _ _ ↦ M i j) (hsnd_eq v')
    change (evalFin v').mapMatrix h.val i j ∈ _
    rw [hv]
    by_cases hv' : v' ∈ S
    · rw [ite_eq_left hv']
      exact hone_int v' i j
    · rw [ite_eq_right hv']
      exact hh₀ i j v' fun hmem ↦
        hv' (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hmem⟩)
  have hgood_tail : HaarGood g_tail :=
    haarGood_integralTail g_tail htail_fst
      (hmem_int g_tail g₁ htail_snd fun i j v' hnot ↦
        (FiniteAdeleRing.mem_sIntegralAdeles.mp (hSp (i, j)).1) v' hnot)
      (hmem_int g_tail⁻¹ g₁⁻¹ htail_inv_snd fun i j v' hnot ↦
        (FiniteAdeleRing.mem_sIntegralAdeles.mp (hSp (i, j)).2) v' hnot)
  have hg_decomp : g = g_arch * (g_fin_S * g_tail) := by
    rw [hgtail_def, hg₁_def]
    simp
  rw [hg_decomp]
  exact haarGood_mul hgood_arch (haarGood_mul hgood_fin_S hgood_tail)

/-- Linear change of variables in Bochner integrals against `adelicVecHaar F m`. -/
theorem integral_mulVec_adelicVecHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (f : (Fin m → AdeleRing (𝓞 F) F) → E) (g : GL (Fin m) (AdeleRing (𝓞 F) F)) :
    (∫ x : Fin m → AdeleRing (𝓞 F) F, f (x ᵥ* g.val) ∂(adelicVecHaar F m)) =
      (((glAdelicNorm F m g : ℝ≥0) : ℝ)⁻¹) •
        ∫ x : Fin m → AdeleRing (𝓞 F) F, f x ∂(adelicVecHaar F m) := by
  have h := (mulVecHomeo g).measurableEmbedding.integral_map (μ := adelicVecHaar F m) f
  change (∫ y, f y ∂Measure.map (fun x ↦ x ᵥ* g.val) (adelicVecHaar F m)) =
    ∫ x, f (x ᵥ* g.val) ∂(adelicVecHaar F m) at h
  rw [map_mulVec_adelicVecHaar g, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.coe_toReal] at h
  exact h.symm

/-- Fourier transform covariance under `AdelicVecSchwartz.mulVecAction`. -/
theorem adelicVecFourier_mulVecAction {m : ℕ} (g : GL (Fin m) (AdeleRing (𝓞 F) F))
    (Φ : AdelicVecSchwartz F m) (y : Fin m → AdeleRing (𝓞 F) F) :
    adelicVecFourier (Φ.mulVecAction g) y =
      (((glAdelicNorm F m g : ℝ≥0) : ℝ)⁻¹ : ℂ) * adelicVecFourier Φ ((g⁻¹).val *ᵥ y) := by
  rw [adelicVecFourier_apply, adelicVecFourier_apply]
  have hrew (x : Fin m → AdeleRing (𝓞 F) F) :
      adelicChar F (-(∑ i : Fin m, x i * y i)) * Φ.mulVecAction g x =
        adelicChar F (-(∑ i : Fin m, (x ᵥ* g.val) i * ((g⁻¹).val *ᵥ y) i)) * Φ (x ᵥ* g.val) := by
    rw [AdelicVecSchwartz.mulVecAction_apply]
    refine congrArg (· * Φ (x ᵥ* g.val)) (congrArg (adelicChar F) (congrArg Neg.neg ?_))
    have h1 : x = (x ᵥ* g.val) ᵥ* (g⁻¹).val := by
      rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
    conv_lhs => rw [h1]
    change ((x ᵥ* g.val) ᵥ* (g⁻¹).val) ⬝ᵥ y = (x ᵥ* g.val) ⬝ᵥ ((g⁻¹).val *ᵥ y)
    exact (Matrix.dotProduct_mulVec (x ᵥ* g.val) (g⁻¹).val y).symm
  simp_rw [hrew]
  rw [integral_mulVec_adelicVecHaar
    (fun z : Fin m → AdeleRing (𝓞 F) F ↦
      adelicChar F (-(∑ i : Fin m, z i * ((g⁻¹).val *ᵥ y) i)) * Φ z) g,
    Complex.real_smul, Complex.ofReal_inv]

/-- Absolute summability of `x ↦ ‖Φ (x ᵥ* g.val)‖` over $F^m$. -/
theorem summable_norm_adelicVecSchwartz_mulVec {m : ℕ} (Φ : AdelicVecSchwartz F m)
    (g : GL (Fin m) (AdeleRing (𝓞 F) F)) :
    Summable (fun x : Fin m → F ↦
      ‖Φ ((fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (x i)) ᵥ* g.val)‖) :=
  summable_norm_adelicVecSchwartz (Φ.mulVecAction g)

/-- **Twisted Multivariate Adelic Poisson Summation Formula**:
$\sum_{x \in F^m} \Phi(x g) = \|\det g\|_{\mathbb{A}}^{-1}
\sum_{y \in F^m} \widehat{\Phi}(g^{-1} y)$. -/
theorem adelic_vec_poisson_summation {m : ℕ} (Φ : AdelicVecSchwartz F m)
    (g : GL (Fin m) (AdeleRing (𝓞 F) F)) :
    (∑' x : Fin m → F, Φ ((fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (x i)) ᵥ* g.val)) =
      (((glAdelicNorm F m g : ℝ≥0) : ℝ)⁻¹ : ℂ) *
        ∑' y : Fin m → F,
          adelicVecFourier Φ ((g⁻¹).val *ᵥ fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (y i)) := by
  have hp := adelic_vec_poisson_summation_one (Φ.mulVecAction g)
  simp only [AdelicVecSchwartz.mulVecAction_apply, adelicVecFourier_mulVecAction] at hp
  rw [hp, tsum_mul_left]

end LinearAndMatrixPoisson

end AutomorphicForm.RankinSelberg.CuspidalStandardL
end PaperLib
