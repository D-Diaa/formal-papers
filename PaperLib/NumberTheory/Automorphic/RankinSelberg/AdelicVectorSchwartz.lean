/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.TensorProduct
public import PaperLib.NumberTheory.AdelicTheta.SchwartzBruhat

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate Global Adelic Schwartz–Bruhat Spaces and Factorized Tensors

For a number field $F$ and $m \in \mathbb{N}$, this module constructs the $m$-variable global adelic
Schwartz–Bruhat space `AutomorphicForm.CuspidalStandardL.AdelicVecSchwartz F m` on
$\mathbb{A}_F^m = (\mathrm{Fin}\,m \to \mathrm{AdeleRing}\,(\mathcal{O}_F)\,F)$, pure coset tensors
`AutomorphicForm.CuspidalStandardL.AdelicVecSchwartz.pureTensor`, factorized tensor products
`AutomorphicForm.CuspidalStandardL.AdelicVecSchwartz.piProd`, finite global coset decompositions,
continuity, and Bochner integrability with respect to the product additive Haar measure
`AutomorphicForm.CuspidalStandardL.adelicVecHaar`.

## Main declarations

- `AutomorphicForm.CuspidalStandardL.adelicVecHaar`
- `AutomorphicForm.CuspidalStandardL.AdelicVecSchwartz`
- `AutomorphicForm.CuspidalStandardL.AdelicVecSchwartz.pureTensor`
- `AutomorphicForm.CuspidalStandardL.AdelicVecSchwartz.piProd`
- `AutomorphicForm.CuspidalStandardL.AdelicVecSchwartz.exists_finite_coset_decomp`
- `AutomorphicForm.CuspidalStandardL.AdelicVecSchwartz.continuous`
- `AutomorphicForm.CuspidalStandardL.AdelicVecSchwartz.integrable`

## Source clarifications

None.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Measure Module NumberField
open NumberField.AdelicTheta.Global NumberField.InfinitePlace NumberField.mixedEmbedding Set
open TauCeti TauCeti.GlobalNumberFields Topology
open scoped BigOperators ContDiff ENNReal NNReal NumberField NumberField.AdeleRing
open scoped NumberField.AdelicTheta.Global Pointwise Real RealInnerProductSpace SchwartzMap
open scoped nonZeroDivisors

namespace PaperLib
namespace AutomorphicForm.RankinSelberg.CuspidalStandardL

/-- Local `Fintype` instance on real infinite places of $F$. -/
noncomputable local instance instFintypeIsRealAVS {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Local `Fintype` instance on complex infinite places of $F$. -/
noncomputable local instance instFintypeIsComplexAVS {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Local `DecidableEq` instance on `InfinitePlace F`. -/
noncomputable local instance instDecidableEqInfPlaceAVS {F : Type*} [Field F] :
    DecidableEq (InfinitePlace F) :=
  Classical.typeDecidableEq _

/-- Local `SecondCountableTopology` instance on $\mathbb{C}$. -/
noncomputable local instance instSecondCountableComplexAVS :
    SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology

section VecSchwartz

variable (F : Type*) [Field F] [NumberField F]

/-- Product additive Haar measure $\mu_F^{\otimes m}$ on $\mathbb{A}_F^m$. -/
def adelicVecHaar (m : ℕ) : Measure (Fin m → AdeleRing (𝓞 F) F) :=
  Measure.pi fun _ : Fin m ↦ adelicHaar F

/-- Defining formula for `adelicVecHaar`. -/
theorem adelicVecHaar_def (m : ℕ) :
    adelicVecHaar F m = Measure.pi fun _ : Fin m ↦ adelicHaar F := by
  rfl

instance instIsAddHaarMeasureAdelicVecHaar (m : ℕ) : IsAddHaarMeasure (adelicVecHaar F m) := by
  dsimp only [adelicVecHaar]
  infer_instance

/-- The $m$-variable global adelic Schwartz–Bruhat space $\mathcal{S}(\mathbb{A}_F^m)$. -/
structure AdelicVecSchwartz (m : ℕ) where
  /-- Underlying complex-valued function on $\mathbb{A}_F^m$. -/
  toFun : (Fin m → AdeleRing (𝓞 F) F) → ℂ
  /-- Finite-adelic compact support in $\widehat{J}^m$ and translation invariance by
  $\widehat{I}^m$ for invertible fractional ideals $I \le J$. -/
  exists_level : ∃ I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ, (I : FractionalIdeal (𝓞 F)⁰ F) ≤ J ∧
    (∀ x : Fin m → AdeleRing (𝓞 F) F,
      (∃ i : Fin m, (x i).2 ∉ finiteIdealSubgroup F J) → toFun x = 0) ∧
    (∀ (x : Fin m → AdeleRing (𝓞 F) F) (y : Fin m → FiniteAdeleRing (𝓞 F) F),
      (∀ i : Fin m, y i ∈ finiteIdealSubgroup F I) →
      toFun (fun i ↦ ((x i).1, (x i).2 + y i)) = toFun x)
  /-- Every archimedean slice at a fixed finite-adele vector lies in
  `𝓢(Fin m → mixedSpace F, ℂ)`. -/
  exists_archSlice : ∀ a : Fin m → FiniteAdeleRing (𝓞 F) F,
    ∃ g : 𝓢(Fin m → mixedSpace F, ℂ),
      ∀ x_inf : Fin m → InfiniteAdeleRing F,
        toFun (fun i ↦ (x_inf i, a i)) =
          g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (x_inf i))

variable {F}

instance instFunLikeAdelicVecSchwartz {m : ℕ} :
    FunLike (AdelicVecSchwartz F m) (Fin m → AdeleRing (𝓞 F) F) ℂ where
  coe Φ := Φ.toFun
  coe_injective Φ Ψ h := by
    cases Φ
    cases Ψ
    congr

@[ext]
theorem AdelicVecSchwartz.ext {m : ℕ} {Φ Ψ : AdelicVecSchwartz F m}
    (h : ∀ x, Φ x = Ψ x) : Φ = Ψ :=
  DFunLike.ext Φ Ψ h

/-- Level predicate `(I, J)` for `Φ : AdelicVecSchwartz F m`. -/
def AdelicVecSchwartz.HasLevel {m : ℕ} (Φ : AdelicVecSchwartz F m)
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Prop :=
  (I : FractionalIdeal (𝓞 F)⁰ F) ≤ J ∧
  (∀ x : Fin m → AdeleRing (𝓞 F) F,
    (∃ i : Fin m, (x i).2 ∉ finiteIdealSubgroup F J) → Φ x = 0) ∧
  (∀ (x : Fin m → AdeleRing (𝓞 F) F) (y : Fin m → FiniteAdeleRing (𝓞 F) F),
    (∀ i : Fin m, y i ∈ finiteIdealSubgroup F I) →
    Φ (fun i ↦ ((x i).1, (x i).2 + y i)) = Φ x)

/-- Unfolding equivalence for `AdelicVecSchwartz.HasLevel`. -/
theorem AdelicVecSchwartz.hasLevel_iff {m : ℕ} (Φ : AdelicVecSchwartz F m)
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Φ.HasLevel I J ↔
      (I : FractionalIdeal (𝓞 F)⁰ F) ≤ J ∧
      (∀ x : Fin m → AdeleRing (𝓞 F) F,
        (∃ i : Fin m, (x i).2 ∉ finiteIdealSubgroup F J) → Φ x = 0) ∧
      (∀ (x : Fin m → AdeleRing (𝓞 F) F) (y : Fin m → FiniteAdeleRing (𝓞 F) F),
        (∀ i : Fin m, y i ∈ finiteIdealSubgroup F I) →
        Φ (fun i ↦ ((x i).1, (x i).2 + y i)) = Φ x) :=
  Iff.rfl

/-- Every `Φ : AdelicVecSchwartz F m` admits a fractional-ideal level `(I, J)`. -/
theorem AdelicVecSchwartz.exists_hasLevel {m : ℕ} (Φ : AdelicVecSchwartz F m) :
    ∃ I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ, Φ.HasLevel I J :=
  Φ.exists_level

/-- Monotonicity of `AdelicVecSchwartz.HasLevel` upon shrinking `I` and enlarging `J`. -/
theorem AdelicVecSchwartz.hasLevel_mono {m : ℕ} {Φ : AdelicVecSchwartz F m}
    {I J I' J' : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (h : Φ.HasLevel I J)
    (hI : (I' : FractionalIdeal (𝓞 F)⁰ F) ≤ I)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) ≤ J') :
    Φ.HasLevel I' J' :=
  ⟨(hI.trans h.1).trans hJ,
    fun x ⟨i, hi⟩ ↦ h.2.1 x ⟨i, fun hmem ↦ hi (finiteIdealSubgroup_mono F hJ hmem)⟩,
    fun x y hy ↦ h.2.2 x y (fun i ↦ finiteIdealSubgroup_mono F hI (hy i))⟩

private lemma exists_common_vec_level {I₁ J₁ I₂ J₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (h₁ : (I₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ J₁) :
    ∃ I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ, (I : FractionalIdeal (𝓞 F)⁰ F) ≤ J ∧
      (I : FractionalIdeal (𝓞 F)⁰ F) ≤ I₁ ∧ (I : FractionalIdeal (𝓞 F)⁰ F) ≤ I₂ ∧
      (J₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ J ∧ (J₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ J := by
  have hle_of_sub {A B : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
      (h : (finiteIdealSubgroup F A : Set (FiniteAdeleRing (𝓞 F) F)) ⊆
        (finiteIdealSubgroup F B : Set (FiniteAdeleRing (𝓞 F) F))) :
      (A : FractionalIdeal (𝓞 F)⁰ F) ≤ B := fun q hq ↦
    (algebraMap_mem_finiteIdealSubgroup_iff F q B).mp
      (h ((algebraMap_mem_finiteIdealSubgroup_iff F q A).mpr hq))
  obtain ⟨I, hI⟩ := exists_finiteIdealSubgroup_subset_of_mem_nhds_zero F
    (((isOpen_finiteIdealSubgroup F I₁).inter (isOpen_finiteIdealSubgroup F I₂)).mem_nhds
      ⟨(finiteIdealSubgroup F I₁).zero_mem, (finiteIdealSubgroup F I₂).zero_mem⟩)
  obtain ⟨J, hJ⟩ := exists_subset_finiteIdealSubgroup_of_isCompact F
    ((isCompact_finiteIdealSubgroup F J₁).union (isCompact_finiteIdealSubgroup F J₂))
  have hII₁ := hle_of_sub (hI.trans Set.inter_subset_left)
  have hJ₁J := hle_of_sub (Set.subset_union_left.trans hJ)
  exact ⟨I, J, (hII₁.trans h₁).trans hJ₁J, hII₁,
    hle_of_sub (hI.trans Set.inter_subset_right), hJ₁J,
    hle_of_sub (Set.subset_union_right.trans hJ)⟩

/-- Archimedean Schwartz slice of `Φ : AdelicVecSchwartz F m` at `a`. -/
def AdelicVecSchwartz.archSlice {m : ℕ} (Φ : AdelicVecSchwartz F m)
    (a : Fin m → FiniteAdeleRing (𝓞 F) F) : 𝓢(Fin m → mixedSpace F, ℂ) :=
  (Φ.exists_archSlice a).choose

/-- Pointwise evaluation of `Φ.archSlice a` along `ringEquiv_mixedSpace`. -/
theorem AdelicVecSchwartz.archSlice_apply {m : ℕ} (Φ : AdelicVecSchwartz F m)
    (a : Fin m → FiniteAdeleRing (𝓞 F) F) (x_inf : Fin m → InfiniteAdeleRing F) :
    Φ.archSlice a (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (x_inf i)) =
      Φ (fun i ↦ (x_inf i, a i)) :=
  ((Φ.exists_archSlice a).choose_spec x_inf).symm

/-- Pointwise evaluation of `Φ.archSlice a` on `Fin m → mixedSpace F`. -/
theorem AdelicVecSchwartz.archSlice_apply_mixed {m : ℕ} (Φ : AdelicVecSchwartz F m)
    (a : Fin m → FiniteAdeleRing (𝓞 F) F) (u : Fin m → mixedSpace F) :
    Φ.archSlice a u =
      Φ (fun i ↦ ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (u i), a i)) := by
  have h := Φ.archSlice_apply a (fun i ↦ (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (u i))
  simpa only [RingEquiv.apply_symm_apply] using h

instance instZeroAdelicVecSchwartz {m : ℕ} : Zero (AdelicVecSchwartz F m) where
  zero :=
    ⟨0, ⟨1, 1, le_rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
      fun _ ↦ ⟨0, fun _ ↦ rfl⟩⟩

instance instAddAdelicVecSchwartz {m : ℕ} : Add (AdelicVecSchwartz F m) where
  add Φ Ψ :=
    ⟨fun x ↦ Φ x + Ψ x, by
      obtain ⟨I₁, J₁, h₁⟩ := Φ.exists_hasLevel
      obtain ⟨I₂, J₂, h₂⟩ := Ψ.exists_hasLevel
      obtain ⟨I, J, hIJ, hI₁, hI₂, hJ₁, hJ₂⟩ := exists_common_vec_level h₁.1
      have hΦ := Φ.hasLevel_mono h₁ hI₁ hJ₁
      have hΨ := Ψ.hasLevel_mono h₂ hI₂ hJ₂
      exact ⟨I, J, hIJ,
        fun x hx ↦ by rw [hΦ.2.1 x hx, hΨ.2.1 x hx, add_zero],
        fun x y hy ↦ by rw [hΦ.2.2 x y hy, hΨ.2.2 x y hy]⟩,
      fun a ↦ ⟨Φ.archSlice a + Ψ.archSlice a, fun x_inf ↦ by
        rw [add_apply, Φ.archSlice_apply, Ψ.archSlice_apply]⟩⟩

instance instNegAdelicVecSchwartz {m : ℕ} : Neg (AdelicVecSchwartz F m) where
  neg Φ :=
    ⟨fun x ↦ -Φ x, by
      obtain ⟨I, J, h⟩ := Φ.exists_hasLevel
      exact ⟨I, J, h.1,
        fun x hx ↦ by rw [h.2.1 x hx, neg_zero],
        fun x y hy ↦ by rw [h.2.2 x y hy]⟩,
      fun a ↦ ⟨-Φ.archSlice a, fun x_inf ↦ by
        rw [_root_.neg_apply, Φ.archSlice_apply]⟩⟩

instance instSMulComplexAdelicVecSchwartz {m : ℕ} : SMul ℂ (AdelicVecSchwartz F m) where
  smul c Φ :=
    ⟨fun x ↦ c * Φ x, by
      obtain ⟨I, J, h⟩ := Φ.exists_hasLevel
      exact ⟨I, J, h.1,
        fun x hx ↦ by rw [h.2.1 x hx, mul_zero],
        fun x y hy ↦ by rw [h.2.2 x y hy]⟩,
      fun a ↦ ⟨c • Φ.archSlice a, fun x_inf ↦ by
        rw [_root_.smul_apply, smul_eq_mul, Φ.archSlice_apply]⟩⟩

instance instAddCommGroupAdelicVecSchwartz {m : ℕ} : AddCommGroup (AdelicVecSchwartz F m) where
  add_assoc _ _ _ := AdelicVecSchwartz.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := AdelicVecSchwartz.ext fun _ ↦ zero_add _
  add_zero _ := AdelicVecSchwartz.ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := AdelicVecSchwartz.ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := AdelicVecSchwartz.ext fun _ ↦ add_comm _ _

instance instModuleComplexAdelicVecSchwartz {m : ℕ} : Module ℂ (AdelicVecSchwartz F m) where
  one_smul _ := AdelicVecSchwartz.ext fun _ ↦ one_mul _
  mul_smul _ _ _ := AdelicVecSchwartz.ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := AdelicVecSchwartz.ext fun _ ↦ mul_zero _
  smul_add _ _ _ := AdelicVecSchwartz.ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := AdelicVecSchwartz.ext fun _ ↦ add_mul _ _ _
  zero_smul _ := AdelicVecSchwartz.ext fun _ ↦ zero_mul _

@[simp]
theorem AdelicVecSchwartz.zero_apply {m : ℕ} (x : Fin m → AdeleRing (𝓞 F) F) :
    (0 : AdelicVecSchwartz F m) x = 0 := by
  rfl

@[simp]
theorem AdelicVecSchwartz.add_apply {m : ℕ} (Φ Ψ : AdelicVecSchwartz F m)
    (x : Fin m → AdeleRing (𝓞 F) F) : (Φ + Ψ) x = Φ x + Ψ x := by
  rfl

@[simp]
theorem AdelicVecSchwartz.smul_apply {m : ℕ} (c : ℂ) (Φ : AdelicVecSchwartz F m)
    (x : Fin m → AdeleRing (𝓞 F) F) : (c • Φ) x = c * Φ x := by
  rfl

@[simp]
theorem AdelicVecSchwartz.sum_apply {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → AdelicVecSchwartz F m) (x : Fin m → AdeleRing (𝓞 F) F) :
    (∑ r ∈ s, f r) x = ∑ r ∈ s, f r x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private abbrev vecCosetSet {m : ℕ} (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (c : Fin m → FiniteAdeleRing (𝓞 F) F) : Set (Fin m → FiniteAdeleRing (𝓞 F) F) :=
  Set.univ.pi fun i ↦
    c i +ᵥ (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))

private lemma mem_vecCosetSet_iff {m : ℕ} (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (c a : Fin m → FiniteAdeleRing (𝓞 F) F) :
    a ∈ vecCosetSet I c ↔ ∀ i : Fin m, a i - c i ∈ finiteIdealSubgroup F I := by
  rw [Set.mem_univ_pi]
  refine forall_congr' fun i ↦ ⟨fun ⟨z, hz, hza⟩ ↦ ?_, fun hi ↦ ?_⟩
  · rw [← hza]
    simpa only [vadd_eq_add, add_sub_cancel_left] using SetLike.mem_coe.mp hz
  · exact ⟨a i - c i, SetLike.mem_coe.mpr hi, by simp [vadd_eq_add]⟩

/-- Pure coset tensor in `AdelicVecSchwartz F m` associated to `g : 𝓢(Fin m → mixedSpace F, ℂ)`,
fractional ideal `I`, and finite-adele shift `c`. -/
def AdelicVecSchwartz.pureTensor {m : ℕ} (g : 𝓢(Fin m → mixedSpace F, ℂ))
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (c : Fin m → FiniteAdeleRing (𝓞 F) F) :
    AdelicVecSchwartz F m where
  toFun x :=
    g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (x i).1) *
      (vecCosetSet I c).indicator (1 : (Fin m → FiniteAdeleRing (𝓞 F) F) → ℂ) (fun i ↦ (x i).2)
  exists_level := by
    have hcomp : IsCompact (Set.range c ∪
        (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))) :=
      (Set.finite_range c).isCompact.union (isCompact_finiteIdealSubgroup F I)
    obtain ⟨J₀, hJ₀⟩ := exists_subset_finiteIdealSubgroup_of_isCompact F hcomp
    obtain ⟨J, hJ⟩ := exists_subset_finiteIdealSubgroup_of_isCompact F
      ((isCompact_finiteIdealSubgroup F J₀).add (isCompact_finiteIdealSubgroup F J₀))
    have hcJ₀ (i : Fin m) : c i ∈ finiteIdealSubgroup F J₀ :=
      hJ₀ (Set.mem_union_left _ (Set.mem_range_self i))
    have hIJ₀ : (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F)) ⊆
        (finiteIdealSubgroup F J₀ : Set (FiniteAdeleRing (𝓞 F) F)) :=
      fun z hz ↦ hJ₀ (Set.mem_union_right _ hz)
    have hJ₀J : (finiteIdealSubgroup F J₀ : Set (FiniteAdeleRing (𝓞 F) F)) ⊆
        (finiteIdealSubgroup F J : Set (FiniteAdeleRing (𝓞 F) F)) :=
      fun z hz ↦ hJ ⟨z, hz, 0, (finiteIdealSubgroup F J₀).zero_mem, add_zero z⟩
    have hIJ : (I : FractionalIdeal (𝓞 F)⁰ F) ≤ J := fun q hq ↦
      (algebraMap_mem_finiteIdealSubgroup_iff F q J).mp
        (hJ₀J (hIJ₀ ((algebraMap_mem_finiteIdealSubgroup_iff F q I).mpr hq)))
    refine ⟨I, J, hIJ, fun x ⟨i, hi⟩ ↦ ?_, fun x y hy ↦ ?_⟩
    · rw [Set.indicator_of_notMem, mul_zero]
      intro hmem
      have hsub := (mem_vecCosetSet_iff I c _).mp hmem i
      have hsum : (x i).2 = c i + ((x i).2 - c i) := by abel
      apply hi
      rw [hsum]
      exact hJ ⟨c i, hcJ₀ i, (x i).2 - c i, hIJ₀ hsub, rfl⟩
    · have hiff : (fun i ↦ (x i).2 + y i) ∈ vecCosetSet I c ↔
          (fun i ↦ (x i).2) ∈ vecCosetSet I c := by
        rw [mem_vecCosetSet_iff, mem_vecCosetSet_iff]
        refine forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have heq : (x i).2 - c i = ((x i).2 + y i - c i) - y i := by abel
          rw [heq]
          exact (finiteIdealSubgroup F I).sub_mem h (hy i)
        · have heq : (x i).2 + y i - c i = ((x i).2 - c i) + y i := by abel
          rw [heq]
          exact (finiteIdealSubgroup F I).add_mem h (hy i)
      by_cases hx : (fun i ↦ (x i).2) ∈ vecCosetSet I c
      · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx,
          Pi.one_apply, Pi.one_apply]
      · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx, mul_zero]
  exists_archSlice a := by
    by_cases ha : a ∈ vecCosetSet I c
    · exact ⟨g, fun x_inf ↦ by simp [Set.indicator_of_mem ha]⟩
    · exact ⟨0, fun x_inf ↦ by simp [Set.indicator_of_notMem ha]⟩

/-- Pointwise formula for `AdelicVecSchwartz.pureTensor`. -/
theorem AdelicVecSchwartz.pureTensor_apply {m : ℕ} (g : 𝓢(Fin m → mixedSpace F, ℂ))
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (c : Fin m → FiniteAdeleRing (𝓞 F) F)
    (x : Fin m → AdeleRing (𝓞 F) F) :
    AdelicVecSchwartz.pureTensor g I c x =
      g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (x i).1) *
        (Set.univ.pi fun i ↦
          c i +ᵥ (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))).indicator
            (1 : (Fin m → FiniteAdeleRing (𝓞 F) F) → ℂ) (fun i ↦ (x i).2) := by
  rfl

private def piSchwartzConstOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    𝓢(Fin 0 → E, ℂ) where
  toFun _ := 1
  smooth' := contDiff_const
  decay' k n := by
    refine ⟨1, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx, norm_zero]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [norm_iteratedFDeriv_zero, norm_one, mul_one]
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · rw [zero_pow hk]
        exact zero_le_one
    · rw [iteratedFDeriv_const_of_ne hn, Pi.zero_apply, norm_zero, mul_zero]
      exact zero_le_one

private def consPiCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :
    (Fin (m + 1) → E) ≃L[ℝ] E × (Fin m → E) where
  toFun u := (u 0, Fin.tail u)
  invFun p := Fin.cons p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := Fin.cons_self_tail u
  right_inv := fun ⟨a, b⟩ ↦ by
    dsimp only
    rw [Fin.cons_zero, Fin.tail_cons]
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
  continuous_invFun :=
    continuous_pi (Fin.cases continuous_fst fun i ↦ (continuous_apply i).comp continuous_snd)

private def piSchwartzProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {m : ℕ}, (Fin m → 𝓢(E, ℂ)) → 𝓢(Fin m → E, ℂ)
  | 0, _ => piSchwartzConstOne
  | m + 1, f =>
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (consPiCLE E m)
      (SchwartzMap.prodMul (f 0) (piSchwartzProd (Fin.tail f)))

private lemma piSchwartzProd_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {m : ℕ} (f : Fin m → 𝓢(E, ℂ)) (u : Fin m → E),
      piSchwartzProd f u = ∏ i : Fin m, f i (u i)
  | 0, _, _ => by
    change (1 : ℂ) = _
    simp
  | m + 1, f, u => by
    rw [piSchwartzProd, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      SchwartzMap.prodMul_apply]
    change f 0 (u 0) * piSchwartzProd (Fin.tail f) (Fin.tail u) = ∏ i : Fin (m + 1), f i (u i)
    rw [piSchwartzProd_apply, Fin.prod_univ_succ]
    rfl

private lemma exists_common_fin_level :
    ∀ {m : ℕ} (φ : Fin m → AdelicSchwartz F),
      ∃ I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ, (I : FractionalIdeal (𝓞 F)⁰ F) ≤ J ∧
        ∀ i : Fin m, (φ i).HasLevel I J
  | 0, _ => ⟨1, 1, le_rfl, fun i ↦ Fin.elim0 i⟩
  | m + 1, φ => by
    obtain ⟨I₀, J₀, h₀⟩ := (φ 0).exists_hasLevel
    obtain ⟨I', J', _, htail⟩ := exists_common_fin_level (Fin.tail φ)
    obtain ⟨I, J, hIJ, hI₀, hI', hJ₀, hJ'⟩ := exists_common_vec_level (I₂ := I') (J₂ := J') h₀.1
    refine ⟨I, J, hIJ, Fin.cases ((φ 0).hasLevel_mono h₀ hI₀ hJ₀) fun i ↦
      (φ i.succ).hasLevel_mono (htail i) hI' hJ'⟩

/-- Factorized product $\bigotimes_{i = 0}^{m - 1} \phi_i \in \mathcal{S}(\mathbb{A}_F^m)$ of $m$
one-variable adelic Schwartz–Bruhat functions. -/
def AdelicVecSchwartz.piProd {m : ℕ} (φ : Fin m → AdelicSchwartz F) : AdelicVecSchwartz F m where
  toFun x := ∏ i : Fin m, φ i (x i)
  exists_level := by
    obtain ⟨I, J, hIJ, hlev⟩ := exists_common_fin_level φ
    refine ⟨I, J, hIJ, fun x ⟨i, hi⟩ ↦ ?_, fun x y hy ↦ ?_⟩
    · exact Finset.prod_eq_zero (Finset.mem_univ i) ((hlev i).2.1 (x i) hi)
    · exact Finset.prod_congr rfl fun i _ ↦ (hlev i).2.2 (x i) (y i) (hy i)
  exists_archSlice a :=
    ⟨piSchwartzProd (fun i ↦ (φ i).archSlice (a i)), fun x_inf ↦ by
      rw [piSchwartzProd_apply]
      exact Finset.prod_congr rfl fun i _ ↦ ((φ i).archSlice_apply (a i) (x_inf i)).symm⟩

/-- Pointwise evaluation of `AdelicVecSchwartz.piProd`. -/
@[simp, grind =]
theorem AdelicVecSchwartz.piProd_apply {m : ℕ} (φ : Fin m → AdelicSchwartz F)
    (x : Fin m → AdeleRing (𝓞 F) F) :
    AdelicVecSchwartz.piProd φ x = ∏ i : Fin m, φ i (x i) := by
  rfl

/-- Finite global coset decomposition of `Φ : AdelicVecSchwartz F m` at level `(I, J)`. -/
theorem AdelicVecSchwartz.exists_finite_coset_decomp {m : ℕ} (Φ : AdelicVecSchwartz F m)
    {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (h : Φ.HasLevel I J) :
    ∃ R : Finset (Fin m → F),
      (∀ q ∈ R, ∀ i : Fin m, q i ∈ (J : Set F)) ∧
      (R : Set (Fin m → F)).PairwiseDisjoint
        (fun q ↦ Set.univ.pi fun i ↦
          algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i) +ᵥ
            (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))) ∧
      (⋃ q ∈ R, Set.univ.pi fun i ↦
          algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i) +ᵥ
            (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))) =
        (Set.univ.pi fun _ : Fin m ↦
          (finiteIdealSubgroup F J : Set (FiniteAdeleRing (𝓞 F) F))) ∧
      Φ = ∑ q ∈ R, AdelicVecSchwartz.pureTensor
        (Φ.archSlice (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))) I
        (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i)) := by
  classical
  obtain ⟨R₁, hR₁J, hR₁disj, hR₁cov⟩ := exists_finset_coset_reps h.1
  let R : Finset (Fin m → F) := Fintype.piFinset fun _ : Fin m ↦ R₁
  have hdisj : (R : Set (Fin m → F)).PairwiseDisjoint
      (fun q ↦ vecCosetSet I (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))) := by
    intro q₁ hq₁ q₂ hq₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro a ha₁ ha₂
    apply hne
    funext i
    by_contra hi
    have hdi := hR₁disj ((Fintype.mem_piFinset.mp hq₁) i) ((Fintype.mem_piFinset.mp hq₂) i) hi
    exact Set.disjoint_left.mp hdi (ha₁ i trivial) (ha₂ i trivial)
  have hcov : (⋃ q ∈ R, vecCosetSet I (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))) =
      (Set.univ.pi fun _ : Fin m ↦
        (finiteIdealSubgroup F J : Set (FiniteAdeleRing (𝓞 F) F))) := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_univ_pi]
    constructor
    · rintro ⟨q, hq, ha⟩ i
      have hqi : q i ∈ R₁ := (Fintype.mem_piFinset.mp hq) i
      rw [← hR₁cov]
      exact Set.mem_biUnion hqi (ha i)
    · intro ha
      have hex (i : Fin m) : ∃ r ∈ R₁, a i ∈
          algebraMap F (FiniteAdeleRing (𝓞 F) F) r +ᵥ
            (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F)) := by
        have hai := ha i
        rw [← hR₁cov] at hai
        simpa using hai
      choose q hqR₁ hqa using hex
      exact ⟨q, Fintype.mem_piFinset.mpr hqR₁, fun i ↦ hqa i⟩
  refine ⟨R, fun q hq i ↦ hR₁J (q i) ((Fintype.mem_piFinset.mp hq) i), hdisj, hcov, ?_⟩
  ext x
  rw [AdelicVecSchwartz.sum_apply]
  by_cases hxJ : ∀ i : Fin m, (x i).2 ∈ finiteIdealSubgroup F J
  · have hxmem : (fun i ↦ (x i).2) ∈
        (Set.univ.pi fun _ : Fin m ↦
          (finiteIdealSubgroup F J : Set (FiniteAdeleRing (𝓞 F) F))) :=
      fun i _ ↦ hxJ i
    rw [← hcov] at hxmem
    obtain ⟨q₀, hq₀R, hxq₀⟩ := Set.mem_iUnion₂.mp hxmem
    rw [Finset.sum_eq_single q₀]
    · rw [AdelicVecSchwartz.pureTensor_apply, Set.indicator_of_mem hxq₀, Pi.one_apply, mul_one]
      have hy : ∀ i : Fin m, (x i).2 - algebraMap F (FiniteAdeleRing (𝓞 F) F) (q₀ i) ∈
          finiteIdealSubgroup F I :=
        (mem_vecCosetSet_iff I _ _).mp hxq₀
      have htrans := h.2.2
        (fun i ↦ ((x i).1, algebraMap F (FiniteAdeleRing (𝓞 F) F) (q₀ i)))
        (fun i ↦ (x i).2 - algebraMap F (FiniteAdeleRing (𝓞 F) F) (q₀ i)) hy
      have hx_eq : (fun i ↦ ((x i).1,
          algebraMap F (FiniteAdeleRing (𝓞 F) F) (q₀ i) +
            ((x i).2 - algebraMap F (FiniteAdeleRing (𝓞 F) F) (q₀ i)))) = x := by
        funext i
        exact Prod.ext rfl (add_sub_cancel _ _)
      rw [hx_eq] at htrans
      rw [htrans, ← Φ.archSlice_apply]
    · intro q hqR hne
      have hnot : (fun i ↦ (x i).2) ∉
          vecCosetSet I (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i)) :=
        Set.disjoint_left.mp (hdisj hq₀R hqR hne.symm) hxq₀
      rw [AdelicVecSchwartz.pureTensor_apply, Set.indicator_of_notMem hnot, mul_zero]
    · intro habs
      exact (habs hq₀R).elim
  · push Not at hxJ
    rw [h.2.1 x hxJ]
    symm
    refine Finset.sum_eq_zero fun q hqR ↦ ?_
    have hnot : (fun i ↦ (x i).2) ∉
        vecCosetSet I (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i)) := by
      intro hmem
      have hmemJ : (fun i ↦ (x i).2) ∈
          (Set.univ.pi fun _ : Fin m ↦
            (finiteIdealSubgroup F J : Set (FiniteAdeleRing (𝓞 F) F))) := by
        rw [← hcov]
        exact Set.mem_biUnion hqR hmem
      obtain ⟨i, hi⟩ := hxJ
      exact hi (hmemJ i trivial)
    rw [AdelicVecSchwartz.pureTensor_apply, Set.indicator_of_notMem hnot, mul_zero]

/-- Every `Φ : AdelicVecSchwartz F m` is continuous on $\mathbb{A}_F^m$. -/
theorem AdelicVecSchwartz.continuous {m : ℕ} (Φ : AdelicVecSchwartz F m) :
    Continuous Φ := by
  obtain ⟨I, J, h⟩ := Φ.exists_hasLevel
  obtain ⟨R, -, -, -, hΦ⟩ := Φ.exists_finite_coset_decomp h
  have hcont_pure (g : 𝓢(Fin m → mixedSpace F, ℂ)) (c : Fin m → FiniteAdeleRing (𝓞 F) F) :
      Continuous (AdelicVecSchwartz.pureTensor g I c) := by
    have hopen : IsOpen (vecCosetSet I c) :=
      isOpen_set_pi Set.finite_univ fun i _ ↦ (isOpen_finiteIdealSubgroup F I).vadd (c i)
    have hclosed : IsClosed (vecCosetSet I c) :=
      isClosed_set_pi fun i _ ↦
        ((finiteIdealSubgroup F I).isClosed_of_isOpen (isOpen_finiteIdealSubgroup F I)).vadd (c i)
    have hclopen : IsClopen (vecCosetSet I c) := ⟨hclosed, hopen⟩
    have hind_cont : Continuous ((vecCosetSet I c).indicator
        (1 : (Fin m → FiniteAdeleRing (𝓞 F) F) → ℂ)) :=
      hclopen.continuous_indicator continuous_const
    have hinf_cont : Continuous (fun x : Fin m → AdeleRing (𝓞 F) F ↦
        g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (x i).1)) :=
      g.continuous.comp (continuous_pi fun i ↦
        (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp
          (continuous_fst.comp (continuous_apply i)))
    have hfin_cont : Continuous (fun x : Fin m → AdeleRing (𝓞 F) F ↦ fun i ↦ (x i).2) :=
      continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i)
    exact hinf_cont.mul (hind_cont.comp hfin_cont)
  have hsum_eq : (Φ : (Fin m → AdeleRing (𝓞 F) F) → ℂ) =
      ∑ q ∈ R, (AdelicVecSchwartz.pureTensor
        (Φ.archSlice (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))) I
        (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i)) :
          (Fin m → AdeleRing (𝓞 F) F) → ℂ) := by
    funext x
    rw [Finset.sum_apply]
    conv_lhs => rw [hΦ]
    exact AdelicVecSchwartz.sum_apply R _ x
  rw [hsum_eq]
  exact Finset.sum_induction _ (fun fn : (Fin m → AdeleRing (𝓞 F) F) → ℂ ↦ Continuous fn)
    (fun _ _ ha hb ↦ ha.add hb) continuous_const fun q _ ↦ hcont_pure _ _

variable (F) in
/-- Scaling of the product archimedean Haar measure `(infAdeleHaar F)^m` relative to `volume` on
`Fin m → mixedSpace F`. -/
theorem pi_infAdeleHaar_eq_smul_map :
    ∀ (m : ℕ),
      (Measure.pi fun _ : Fin m ↦ infAdeleHaar F) =
        (((2 : ℝ≥0∞) ^ nrComplexPlaces F) ^ m) •
          Measure.map (Homeomorph.piCongrRight fun _ : Fin m ↦
            (InfiniteAdeleRing.homeomorphMixedSpace F).symm) volume
  | 0 => by
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | hne
    · simp
    · have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun x ↦ by
        obtain ⟨y, hy⟩ := hne
        rwa [Subsingleton.elim x y]
      subst hs_univ
      have h1 : Set.univ = Set.univ.pi fun _ : Fin 0 ↦ (Set.univ : Set (InfiniteAdeleRing F)) := by
        ext
        simp
      have h2 : (Set.univ : Set (Fin 0 → mixedSpace F)) =
          Set.univ.pi fun _ : Fin 0 ↦ (Set.univ : Set (mixedSpace F)) := by
        ext
        simp
      rw [_root_.smul_apply, pow_zero, one_smul,
        Measure.map_apply (Homeomorph.continuous _).measurable MeasurableSet.univ,
        Set.preimage_univ]
      conv_lhs => rw [h1, Measure.pi_pi]
      conv_rhs => rw [h2, volume_pi_pi]
      simp
  | m + 1 => by
    let eI := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ InfiniteAdeleRing F) 0
    let eM := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ mixedSpace F) 0
    let h_m := Homeomorph.piCongrRight fun _ : Fin m ↦
      (InfiniteAdeleRing.homeomorphMixedSpace F).symm
    let h_succ := Homeomorph.piCongrRight fun _ : Fin (m + 1) ↦
      (InfiniteAdeleRing.homeomorphMixedSpace F).symm
    have : SigmaFinite (infAdeleHaar F) := inferInstance
    have : IsAddHaarMeasure (volume : Measure ℂ) := inferInstance
    have hAH₁ : IsAddHaarMeasure (volume : Measure (mixedSpace F)) := inferInstance
    have : ∀ _ : Fin m, SigmaFinite (volume : Measure (mixedSpace F)) := fun _ ↦ inferInstance
    have : SigmaFinite (volume : Measure (Fin m → mixedSpace F)) := inferInstance
    have hmpI := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ infAdeleHaar F) 0
    have hmpM := MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ mixedSpace F) 0
    refine eI.map_measurableEquiv_injective ?_
    rw [hmpI.map_eq, Measure.map_smul (hf := eI.measurable.aemeasurable),
      Measure.map_map eI.measurable h_succ.continuous.measurable]
    have hcomm : (eI ∘ h_succ) =
        Prod.map (InfiniteAdeleRing.homeomorphMixedSpace F).symm h_m ∘ eM := by
      funext u
      exact Prod.ext rfl (funext fun _ ↦ rfl)
    have h1D : infAdeleHaar F =
        ((2 : ℝ≥0∞) ^ nrComplexPlaces F) •
          Measure.map (InfiniteAdeleRing.homeomorphMixedSpace F).symm volume := rfl
    rw [hcomm, ← Measure.map_map
      ((InfiniteAdeleRing.homeomorphMixedSpace F).symm.continuous.prodMap
        h_m.continuous).measurable eM.measurable,
      hmpM.map_eq,
      show (volume : Measure (mixedSpace F × (Fin m → mixedSpace F))) = volume.prod volume from rfl,
      ← Measure.map_prod_map volume volume
        (InfiniteAdeleRing.homeomorphMixedSpace F).symm.continuous.measurable
        h_m.continuous.measurable,
      pi_infAdeleHaar_eq_smul_map m, h1D, Measure.prod_smul_left, Measure.prod_smul_right,
      smul_smul, pow_succ']

private lemma integrable_infVecHaar_schwartz {m : ℕ} (g : 𝓢(Fin m → mixedSpace F, ℂ)) :
    Integrable (fun x_inf : Fin m → InfiniteAdeleRing F ↦
      g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (x_inf i)))
      (Measure.pi fun _ : Fin m ↦ infAdeleHaar F) := by
  have : IsAddHaarMeasure (volume : Measure ℂ) := inferInstance
  have hAH₁ : IsAddHaarMeasure (volume : Measure (mixedSpace F)) := inferInstance
  have hMA₁ : MeasurableAdd (mixedSpace F) := inferInstance
  have hBS₁ : BorelSpace (mixedSpace F) := inferInstance
  have hSC₁ : SecondCountableTopology (mixedSpace F) := inferInstance
  have : ∀ _ : Fin m, MeasurableAdd (mixedSpace F) := fun _ ↦ hMA₁
  have : ∀ _ : Fin m, IsAddHaarMeasure (volume : Measure (mixedSpace F)) := fun _ ↦ hAH₁
  have : ∀ _ : Fin m, SigmaFinite (volume : Measure (mixedSpace F)) := fun _ ↦ inferInstance
  have : ∀ _ : Fin m, BorelSpace (mixedSpace F) := fun _ ↦ hBS₁
  have : ∀ _ : Fin m, SecondCountableTopology (mixedSpace F) := fun _ ↦ hSC₁
  have : BorelSpace (Fin m → mixedSpace F) := inferInstance
  have : IsAddHaarMeasure (volume : Measure (Fin m → mixedSpace F)) :=
    Measure.pi.isAddHaarMeasure fun _ : Fin m ↦ (volume : Measure (mixedSpace F))
  have hvol_int : Integrable g (volume : Measure (Fin m → mixedSpace F)) := g.integrable
  let hhomeo : (Fin m → mixedSpace F) ≃ₜ (Fin m → InfiniteAdeleRing F) :=
    Homeomorph.piCongrRight fun _ : Fin m ↦ (InfiniteAdeleRing.homeomorphMixedSpace F).symm
  have hpush_int : Integrable (fun x_inf : Fin m → InfiniteAdeleRing F ↦
      g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (x_inf i)))
      (Measure.map hhomeo volume) := by
    refine hhomeo.measurableEmbedding.integrable_map_iff.mpr ?_
    refine hvol_int.congr (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [Function.comp_apply]
    symm
    congr 1
    funext i
    change InfiniteAdeleRing.ringEquiv_mixedSpace F
      ((InfiniteAdeleRing.homeomorphMixedSpace F).symm (u i)) = u i
    rw [InfiniteAdeleRing.homeomorphMixedSpace_symm_apply, RingEquiv.apply_symm_apply]
  rw [pi_infAdeleHaar_eq_smul_map F m]
  exact hpush_int.smul_measure (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))

/-- Every `Φ : AdelicVecSchwartz F m` is Bochner integrable with respect to `adelicVecHaar F m`. -/
theorem AdelicVecSchwartz.integrable {m : ℕ} (Φ : AdelicVecSchwartz F m) :
    Integrable Φ (adelicVecHaar F m) := by
  obtain ⟨I, J, h⟩ := Φ.exists_hasLevel
  obtain ⟨R, -, -, -, hΦ⟩ := Φ.exists_finite_coset_decomp h
  have hint_pure (g : 𝓢(Fin m → mixedSpace F, ℂ)) (c : Fin m → FiniteAdeleRing (𝓞 F) F) :
      Integrable (AdelicVecSchwartz.pureTensor g I c) (adelicVecHaar F m) := by
    let splitEquiv :=
      MeasurableEquiv.arrowProdEquivProdArrow
        (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F) (Fin m)
    have hmp : MeasurePreserving splitEquiv (adelicVecHaar F m)
        ((Measure.pi fun _ : Fin m ↦ infAdeleHaar F).prod
          (Measure.pi fun _ : Fin m ↦ finAdeleHaar F)) := by
      have : SigmaFinite (infAdeleHaar F) := inferInstance
      have : SigmaFinite (finAdeleHaar F) := inferInstance
      exact MeasureTheory.measurePreserving_arrowProdEquivProdArrow
        (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F) (Fin m)
        (fun _ : Fin m ↦ infAdeleHaar F) (fun _ : Fin m ↦ finAdeleHaar F)
    have hfin_int : Integrable
        ((vecCosetSet I c).indicator (1 : (Fin m → FiniteAdeleRing (𝓞 F) F) → ℂ))
        (Measure.pi fun _ : Fin m ↦ finAdeleHaar F) := by
      refine IntegrableOn.integrable_indicator (integrableOn_const (hs := ?_)) ?_
      · rw [Measure.pi_pi]
        refine (ENNReal.prod_lt_top fun i _ ↦ ?_).ne
        rw [measure_vadd]
        exact (isCompact_finiteIdealSubgroup F I).measure_lt_top
      · exact (isOpen_set_pi Set.finite_univ fun i _ ↦
          (isOpen_finiteIdealSubgroup F I).vadd (c i)).measurableSet
    have hprod_int := (integrable_infVecHaar_schwartz g).mul_prod hfin_int
    have hcomp_int := (hmp.integrable_comp_emb splitEquiv.measurableEmbedding).mpr hprod_int
    exact hcomp_int
  have hsum_eq : (Φ : (Fin m → AdeleRing (𝓞 F) F) → ℂ) =
      fun x ↦ ∑ q ∈ R, AdelicVecSchwartz.pureTensor
        (Φ.archSlice (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))) I
        (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i)) x := by
    funext x
    conv_lhs => rw [hΦ]
    exact AdelicVecSchwartz.sum_apply R _ x
  rw [hsum_eq]
  exact integrable_finsetSum R fun q _ ↦ hint_pure _ _

/-- Exponential-like homomorphism turns negated finite sums into finite products. -/
theorem map_neg_sum_eq_prod {R : Type*} [AddCommGroup R] {φ : R → ℂ}
    (h0 : φ 0 = 1) (hadd : ∀ a b : R, φ (a + b) = φ a * φ b) :
    ∀ {k : ℕ} (f : Fin k → R), φ (-(∑ i : Fin k, f i)) = ∏ i : Fin k, φ (-(f i))
  | 0, _ => by
    rw [Fin.sum_univ_zero, neg_zero, Fin.prod_univ_zero, h0]
  | k + 1, f => by
    rw [Fin.sum_univ_succ, neg_add, hadd, Fin.prod_univ_succ,
      show (∑ i : Fin k, f i.succ) = ∑ i : Fin k, Fin.tail f i from rfl,
      map_neg_sum_eq_prod h0 hadd (Fin.tail f)]
    rfl

/-- Factorized `tsum` over `Fin m → α` equals the $m$-th power of the one-variable `tsum`. -/
theorem tsum_pi_prod_eq_pow {α : Type*} {φ : α → ℂ} (hφ : Summable (fun a ↦ ‖φ a‖)) :
    ∀ (m : ℕ), ∑' f : Fin m → α, (∏ i : Fin m, φ (f i)) = (∑' a : α, φ a) ^ m
  | 0 => by
    rw [pow_zero, tsum_eq_single default]
    · simp
    · intro f hf
      exact (hf (Subsingleton.elim f default)).elim
  | m + 1 => by
    have hsum_tail : Summable (fun g : Fin m → α ↦ ‖∏ i : Fin m, φ (g i)‖) := by
      induction m with
      | zero =>
        exact summable_of_ne_finset_zero (s := {default}) fun f hf ↦
          (hf (Finset.mem_singleton.mpr (Subsingleton.elim f default))).elim
      | succ k ih =>
        let ek : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
          { toFun := fun f ↦ (f 0, Fin.tail f)
            invFun := fun p ↦ Fin.cons (α := fun _ ↦ α) p.1 p.2
            left_inv := Fin.cons_self_tail
            right_inv := fun ⟨a, b⟩ ↦ by
              dsimp only
              ext <;> simp }
        rw [← ek.symm.summable_iff]
        have heq : (fun p : α × (Fin k → α) ↦
            ‖∏ i : Fin (k + 1), φ (ek.symm p i)‖) =
            fun p ↦ ‖φ p.1‖ * ‖∏ i : Fin k, φ (p.2 i)‖ := by
          funext p
          rw [Fin.prod_univ_succ, norm_mul]
          rfl
        change Summable fun p : α × (Fin k → α) ↦ ‖∏ i : Fin (k + 1), φ (ek.symm p i)‖
        rw [heq]
        exact hφ.mul_of_nonneg ih (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    let e : α × (Fin m → α) ≃ (Fin (m + 1) → α) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ α) p.1 p.2
        invFun := fun f ↦ (f 0, Fin.tail f)
        left_inv := fun ⟨a, b⟩ ↦ by
          dsimp only
          ext <;> simp
        right_inv := Fin.cons_self_tail }
    rw [← e.tsum_eq]
    have hfun (p : α × (Fin m → α)) :
        (∏ i : Fin (m + 1), φ (e p i)) = φ p.1 * ∏ i : Fin m, φ (p.2 i) := by
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hfun]
    rw [← tsum_mul_tsum_of_summable_norm hφ hsum_tail, tsum_pi_prod_eq_pow hφ m, pow_succ']

end VecSchwartz

end AutomorphicForm.RankinSelberg.CuspidalStandardL
end PaperLib
