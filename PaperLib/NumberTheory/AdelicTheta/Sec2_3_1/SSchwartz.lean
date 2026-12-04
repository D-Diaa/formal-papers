/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_3_1.SIdeleNorm
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4.SAdelicGroup
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Topology.LocallyConstant.Basic

import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas

/-!
# $S$-Local Schwartz–Bruhat Spaces $\mathcal{S}(A_{F, S})$

For a number field $F$ and a finite set $S$ of finite places of $F$, this module constructs the
$S$-local Schwartz–Bruhat space $\mathcal{S}(A_{F, S})$ on the $S$-adele ring
$A_{F, S} = A_{F, \infty} \times \prod_{v \in S} F_v$:

- `ArchSchwartz F := 𝓢(mixedEmbedding.mixedSpace F, ℂ)`: the archimedean Schwartz space, evaluated
  on `InfiniteAdeleRing F` via `InfiniteAdeleRing.homeomorphMixedSpace F`.
- `SFiniteSchwartz F S := TauCeti.localSchwartz (SFiniteAdeleRing F S)`: locally constant
  compactly supported functions on $A_{F, S_f}$.
- `SAdeleSchwartz F S`: the $\mathbb{C}$-linear span of pure tensors $f_\infty \otimes f_f$ inside
  `SAdeleRing F S → ℂ`, equipped with the canonical locally convex final topology induced by the
  pure-tensor inclusions $f_\infty \mapsto f_\infty \otimes f_f$.

We prove the locally convex topological vector space structure (over both `ℝ` and `ℂ`), the
Hausdorff property (`T2Space`), the universal criterion `continuous_seminorm_sAdeleSchwartz_iff`
for continuity of a $\mathbb{C}$-seminorm, uniform boundedness of continuous seminorms on
von Neumann bounded subsets, and uniform support/amplitude bounds for nonarchimedean factors.

## Main declarations

- `NumberField.AdelicTheta.ArchSchwartz`, `NumberField.AdelicTheta.archSchwartzEval`,
  `NumberField.AdelicTheta.SFiniteSchwartz`.
- `NumberField.AdelicTheta.SAdeleSchwartz`, `NumberField.AdelicTheta.pureTensor`,
  `NumberField.AdelicTheta.pureTensorLinearMap`,
  `NumberField.AdelicTheta.exists_finset_sum_pureTensor`.
- `NumberField.AdelicTheta.instTopologicalSpaceSAdeleSchwartz`,
  `NumberField.AdelicTheta.continuous_seminorm_sAdeleSchwartz_iff`,
  `NumberField.AdelicTheta.bddAbove_image_of_isVonNBounded_of_continuous_seminorm`.
- `NumberField.AdelicTheta.exists_bound_and_radius_of_mem_sFiniteSchwartz`.
-/

public section
noncomputable section

open Bornology Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  NumberField.InfinitePlace NumberField.mixedEmbedding Set TauCeti TauCeti.GlobalNumberFields
  Topology
open scoped ComplexOrder NNReal Pointwise SchwartzMap

namespace NumberField.AdelicTheta

open NumberField.AdelicTheta.SUnitDecay (SFiniteAdeleRing SAdeleRing SIdeleGroup)
open scoped NumberField.AdelicTheta.SUnitDecay

variable {F : Type*} [Field F] [NumberField F]

/-! ### Archimedean and finite $S$-local Schwartz–Bruhat factors -/

section Factors

variable (F) (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- The archimedean Schwartz space $\mathcal{S}(A_{F, \infty}) = \mathcal{S}(F_\infty, \mathbb{C})$,
carried on Mathlib's `mixedEmbedding.mixedSpace F` (which is canonically homeomorphic as a ring to
`InfiniteAdeleRing F` via `InfiniteAdeleRing.homeomorphMixedSpace F`). -/
abbrev ArchSchwartz : Type _ :=
  𝓢(mixedEmbedding.mixedSpace F, ℂ)

/-- Evaluation of an archimedean Schwartz function on `InfiniteAdeleRing F` via the canonical
homeomorphism `InfiniteAdeleRing.homeomorphMixedSpace F`. -/
def archSchwartzEval (f : ArchSchwartz F) (x : InfiniteAdeleRing F) : ℂ :=
  f (InfiniteAdeleRing.homeomorphMixedSpace F x)

@[simp, grind =]
theorem archSchwartzEval_apply (f : ArchSchwartz F) (x : InfiniteAdeleRing F) :
    archSchwartzEval F f x = f (InfiniteAdeleRing.homeomorphMixedSpace F x) :=
  (rfl)

/-- The archimedean Schwartz function `archSchwartzEval F f` is continuous on
`InfiniteAdeleRing F`. -/
@[continuity, fun_prop]
theorem continuous_archSchwartzEval (f : ArchSchwartz F) :
    Continuous (archSchwartzEval F f) :=
  f.continuous.comp (InfiniteAdeleRing.homeomorphMixedSpace F).continuous

/-- Rapid decay estimate for an archimedean Schwartz function in terms of the $(k, 0)$ Schwartz
seminorm: `‖f x‖ * ‖x‖ ^ k ≤ SchwartzMap.seminorm ℂ k 0 f`. -/
theorem norm_archSchwartz_mul_norm_pow_le (f : ArchSchwartz F) (k : ℕ)
    (x : mixedEmbedding.mixedSpace F) :
    ‖f x‖ * ‖x‖ ^ k ≤ SchwartzMap.seminorm ℂ k 0 f := by
  have h := f.le_seminorm ℂ k 0 x
  simpa [mul_comm] using h

/-- The nonarchimedean $S$-local Schwartz–Bruhat space
$\mathcal{S}(A_{F, S_f}) = C_c^\infty(\prod_{v \in S} F_v, \mathbb{C})$ of locally constant
compactly supported complex-valued functions on $A_{F, S_f}$, reusing `TauCeti.localSchwartz`. -/
abbrev SFiniteSchwartz : Type _ :=
  TauCeti.localSchwartz (SFiniteAdeleRing F S)

/-- Every nonarchimedean Schwartz–Bruhat function $f_f \in \mathcal{S}(A_{F, S_f})$ is globally
bounded and vanishes outside a finite box $\prod_{v \in S} \{|x_v|_v \le R\}$. -/
theorem exists_bound_and_radius_of_mem_sFiniteSchwartz (f_fin : SFiniteSchwartz F S) :
    ∃ (M R : ℝ), 0 ≤ M ∧ 0 ≤ R ∧
      (∀ x : SFiniteAdeleRing F S, ‖f_fin.1 x‖ ≤ M) ∧
      (∀ x : SFiniteAdeleRing F S, f_fin.1 x ≠ 0 → ∀ v : S, ‖x v‖ ≤ R) := by
  have hK : IsCompact (tsupport f_fin.1) := f_fin.2.2
  have hcont : Continuous f_fin.1 := f_fin.2.1.continuous
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : SFiniteAdeleRing F S, ‖f_fin.1 x‖ ≤ M := by
    by_cases hne : (tsupport f_fin.1).Nonempty
    · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne hcont.norm.continuousOn
      refine ⟨‖f_fin.1 x₀‖, norm_nonneg _, fun x ↦ ?_⟩
      by_cases hx : x ∈ tsupport f_fin.1
      · exact hx₀ hx
      · have h0 : f_fin.1 x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [h0, norm_zero]
        exact norm_nonneg _
    · refine ⟨0, le_rfl, fun x ↦ ?_⟩
      have hx : x ∉ tsupport f_fin.1 := fun hx ↦ hne ⟨x, hx⟩
      rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
  obtain ⟨R, hR0, hR⟩ :
      ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ tsupport f_fin.1, ∀ v : S, ‖x v‖ ≤ R := by
    by_cases hne : (tsupport f_fin.1).Nonempty
    · have hbd (v : S) : ∃ Rv : ℝ, 0 ≤ Rv ∧ ∀ x ∈ tsupport f_fin.1, ‖x v‖ ≤ Rv := by
        obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne
          (continuous_norm.comp (continuous_apply v)).continuousOn
        exact ⟨‖x₀ v‖, norm_nonneg _, fun x hx ↦ hx₀ hx⟩
      choose Rv _ hRv using hbd
      let g : Option S → ℝ := fun i ↦ i.elim 0 Rv
      refine ⟨Finset.univ.sup' ⟨none, Finset.mem_univ none⟩ g, ?_, fun x hx v ↦ ?_⟩
      · exact Finset.le_sup' (f := g) (Finset.mem_univ none)
      · exact (hRv v x hx).trans (Finset.le_sup' (f := g) (Finset.mem_univ (some v)))
    · refine ⟨0, le_rfl, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  exact ⟨M, R, hM0, hR0, hM, fun x hx v ↦ hR x (subset_tsupport f_fin.1 hx) v⟩

end Factors

/-! ### The $S$-local Schwartz–Bruhat space and its locally convex topology -/

section SAdeleSchwartz

variable (F) (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- Pure-tensor function $(f_\infty \otimes f_f)(x_\infty, x_f) = f_\infty(x_\infty) f_f(x_f)$
on the $S$-adele ring $A_{F, S} = A_{F, \infty} \times A_{F, S_f}$. -/
def pureTensorFun (f_inf : ArchSchwartz F) (f_fin : SFiniteSchwartz F S) :
    SAdeleRing F S → ℂ :=
  fun x ↦ archSchwartzEval F f_inf x.1 * f_fin.1 x.2

@[simp, grind =]
theorem pureTensorFun_apply (f_inf : ArchSchwartz F) (f_fin : SFiniteSchwartz F S)
    (x : SAdeleRing F S) :
    pureTensorFun F S f_inf f_fin x = archSchwartzEval F f_inf x.1 * f_fin.1 x.2 :=
  (rfl)

/-- Pure-tensor functions are continuous on $A_{F, S}$. -/
@[continuity, fun_prop]
theorem continuous_pureTensorFun (f_inf : ArchSchwartz F) (f_fin : SFiniteSchwartz F S) :
    Continuous (pureTensorFun F S f_inf f_fin) :=
  ((continuous_archSchwartzEval F f_inf).comp continuous_fst).mul
    (f_fin.2.1.continuous.comp continuous_snd)

/-- The $S$-local Schwartz–Bruhat space $\mathcal{S}(A_{F, S})$ as a $\mathbb{C}$-submodule of
functions $A_{F, S} \to \mathbb{C}$: the algebraic linear span of all pure tensors
$f_\infty \otimes f_f$ with $f_\infty \in \mathcal{S}(A_{F, \infty})$ and
$f_f \in \mathcal{S}(A_{F, S_f})$. -/
def sAdeleSchwartzSubmodule : Submodule ℂ (SAdeleRing F S → ℂ) :=
  Submodule.span ℂ
    {h : SAdeleRing F S → ℂ | ∃ (f_inf : ArchSchwartz F) (f_fin : SFiniteSchwartz F S),
      h = pureTensorFun F S f_inf f_fin}

/-- Carrier type of the $S$-local Schwartz–Bruhat space $\mathcal{S}(A_{F, S})$, wrapped as a
dedicated type so its canonical locally convex inductive-limit topology is a global diamond-free
`TopologicalSpace` instance rather than the subspace topology of `SAdeleRing F S → ℂ`. -/
@[ext]
structure SAdeleSchwartz : Type _ where
  /-- The underlying function in `sAdeleSchwartzSubmodule F S`. -/
  toSubmodule : sAdeleSchwartzSubmodule F S

namespace SAdeleSchwartz

instance instFunLike : FunLike (SAdeleSchwartz F S) (SAdeleRing F S) ℂ where
  coe f x := f.toSubmodule.1 x
  coe_injective f g h := by
    cases f; cases g
    congr 1
    exact Subtype.ext (funext fun x ↦ congrFun h x)

@[simp, grind =]
theorem coe_mk (f : sAdeleSchwartzSubmodule F S) (x : SAdeleRing F S) :
    (SAdeleSchwartz.mk f : SAdeleRing F S → ℂ) x = f.1 x :=
  rfl

instance instAddCommGroup : AddCommGroup (SAdeleSchwartz F S) where
  add f g := ⟨f.toSubmodule + g.toSubmodule⟩
  zero := ⟨0⟩
  neg f := ⟨-f.toSubmodule⟩
  sub f g := ⟨f.toSubmodule - g.toSubmodule⟩
  nsmul n f := ⟨n • f.toSubmodule⟩
  zsmul n f := ⟨n • f.toSubmodule⟩
  add_assoc a b c :=
    congrArg SAdeleSchwartz.mk (add_assoc a.toSubmodule b.toSubmodule c.toSubmodule)
  zero_add a := congrArg SAdeleSchwartz.mk (zero_add a.toSubmodule)
  add_zero a := congrArg SAdeleSchwartz.mk (add_zero a.toSubmodule)
  nsmul_zero a := congrArg SAdeleSchwartz.mk (zero_nsmul a.toSubmodule)
  nsmul_succ n a := congrArg SAdeleSchwartz.mk (succ_nsmul a.toSubmodule n)
  zsmul_zero' a := congrArg SAdeleSchwartz.mk (zero_zsmul a.toSubmodule)
  zsmul_succ' n a := congrArg SAdeleSchwartz.mk (SubNegMonoid.zsmul_succ' n a.toSubmodule)
  zsmul_neg' n a := congrArg SAdeleSchwartz.mk (SubNegMonoid.zsmul_neg' n a.toSubmodule)
  neg_add_cancel a := congrArg SAdeleSchwartz.mk (neg_add_cancel a.toSubmodule)
  add_comm a b := congrArg SAdeleSchwartz.mk (add_comm a.toSubmodule b.toSubmodule)
  sub_eq_add_neg a b := congrArg SAdeleSchwartz.mk (sub_eq_add_neg a.toSubmodule b.toSubmodule)

instance instModuleComplex : Module ℂ (SAdeleSchwartz F S) where
  smul c f := ⟨c • f.toSubmodule⟩
  one_smul f := congrArg SAdeleSchwartz.mk (one_smul ℂ f.toSubmodule)
  mul_smul c₁ c₂ f := congrArg SAdeleSchwartz.mk (mul_smul c₁ c₂ f.toSubmodule)
  smul_zero c := congrArg SAdeleSchwartz.mk (smul_zero c)
  smul_add c f g := congrArg SAdeleSchwartz.mk (smul_add c f.toSubmodule g.toSubmodule)
  add_smul c₁ c₂ f := congrArg SAdeleSchwartz.mk (add_smul c₁ c₂ f.toSubmodule)
  zero_smul f := congrArg SAdeleSchwartz.mk (zero_smul ℂ f.toSubmodule)

instance instModuleReal : Module ℝ (SAdeleSchwartz F S) where
  smul r f := ⟨r • f.toSubmodule⟩
  one_smul f := congrArg SAdeleSchwartz.mk (one_smul ℝ f.toSubmodule)
  mul_smul r₁ r₂ f := congrArg SAdeleSchwartz.mk (mul_smul r₁ r₂ f.toSubmodule)
  smul_zero r := congrArg SAdeleSchwartz.mk (smul_zero r)
  smul_add r f g := congrArg SAdeleSchwartz.mk (smul_add r f.toSubmodule g.toSubmodule)
  add_smul r₁ r₂ f := congrArg SAdeleSchwartz.mk (add_smul r₁ r₂ f.toSubmodule)
  zero_smul f := congrArg SAdeleSchwartz.mk (zero_smul ℝ f.toSubmodule)

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (SAdeleSchwartz F S) where
  smul_assoc r c f := congrArg SAdeleSchwartz.mk (smul_assoc r c f.toSubmodule)

@[simp]
theorem add_apply (f g : SAdeleSchwartz F S) (x : SAdeleRing F S) :
    (f + g) x = f x + g x :=
  rfl

@[simp]
theorem zero_apply (x : SAdeleRing F S) : (0 : SAdeleSchwartz F S) x = 0 :=
  rfl

@[simp]
theorem neg_apply (f : SAdeleSchwartz F S) (x : SAdeleRing F S) :
    (-f) x = -f x :=
  rfl

@[simp]
theorem sub_apply (f g : SAdeleSchwartz F S) (x : SAdeleRing F S) :
    (f - g) x = f x - g x :=
  rfl

@[simp]
theorem smul_apply (c : ℂ) (f : SAdeleSchwartz F S) (x : SAdeleRing F S) :
    (c • f) x = c * f x :=
  rfl

@[simp]
theorem real_smul_apply (r : ℝ) (f : SAdeleSchwartz F S) (x : SAdeleRing F S) :
    (r • f) x = (r : ℂ) * f x := by
  change (r • f.toSubmodule).1 x = (r : ℂ) * f.toSubmodule.1 x
  simp [Complex.real_smul]

@[simp]
theorem sum_apply {ι : Type*} (t : Finset ι) (f : ι → SAdeleSchwartz F S) (x : SAdeleRing F S) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end SAdeleSchwartz

/-- Pure tensor $f_\infty \otimes f_f$ as an element of `SAdeleSchwartz F S`. -/
def pureTensor (f_inf : ArchSchwartz F) (f_fin : SFiniteSchwartz F S) : SAdeleSchwartz F S :=
  ⟨⟨pureTensorFun F S f_inf f_fin, Submodule.subset_span ⟨f_inf, f_fin, rfl⟩⟩⟩

@[simp, grind =]
theorem coe_pureTensor (f_inf : ArchSchwartz F) (f_fin : SFiniteSchwartz F S)
    (x : SAdeleRing F S) :
    pureTensor F S f_inf f_fin x = archSchwartzEval F f_inf x.1 * f_fin.1 x.2 :=
  (rfl)

/-- Fixing a nonarchimedean Schwartz–Bruhat function $f_f$, the map
$f_\infty \mapsto f_\infty \otimes f_f$ is a $\mathbb{C}$-linear map
$\mathcal{S}(A_{F,\infty}) \to \mathcal{S}(A_{F,S})$. -/
def pureTensorLinearMap (f_fin : SFiniteSchwartz F S) :
    ArchSchwartz F →ₗ[ℂ] SAdeleSchwartz F S where
  toFun f_inf := pureTensor F S f_inf f_fin
  map_add' f₁ f₂ := by
    apply DFunLike.ext; intro x
    simp [pureTensor, pureTensorFun, archSchwartzEval, add_mul]
  map_smul' c f := by
    apply DFunLike.ext; intro x
    simp [pureTensor, pureTensorFun, archSchwartzEval, mul_assoc]

@[simp, grind =]
theorem pureTensorLinearMap_apply (f_fin : SFiniteSchwartz F S) (f_inf : ArchSchwartz F) :
    pureTensorLinearMap F S f_fin f_inf = pureTensor F S f_inf f_fin :=
  (rfl)

/-- Every $S$-local Schwartz–Bruhat function is a finite sum of pure tensors. -/
theorem exists_finset_sum_pureTensor (f : SAdeleSchwartz F S) :
    ∃ (m : ℕ) (f_inf : Fin m → ArchSchwartz F) (f_fin : Fin m → SFiniteSchwartz F S),
      f = ∑ k : Fin m, pureTensor F S (f_inf k) (f_fin k) := by
  rcases f with ⟨⟨f, hf⟩⟩
  induction hf using Submodule.span_induction with
  | mem h hh =>
    rcases hh with ⟨f_inf, f_fin, rfl⟩
    refine ⟨1, fun _ ↦ f_inf, fun _ ↦ f_fin, ?_⟩
    apply DFunLike.ext; intro x
    simp [pureTensor]
  | zero =>
    refine ⟨0, Fin.elim0, Fin.elim0, ?_⟩
    apply DFunLike.ext; intro x
    simp
  | add x y hx hy ihx ihy =>
    obtain ⟨m₁, fi₁, ff₁, h₁⟩ := ihx
    obtain ⟨m₂, fi₂, ff₂, h₂⟩ := ihy
    refine ⟨m₁ + m₂, Fin.append fi₁ fi₂, Fin.append ff₁ ff₂, ?_⟩
    apply DFunLike.ext; intro a
    have h₁a := congrFun (congrArg DFunLike.coe h₁) a
    have h₂a := congrFun (congrArg DFunLike.coe h₂) a
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, SAdeleSchwartz.add_apply,
      SAdeleSchwartz.sum_apply]
    simp only [SAdeleSchwartz.sum_apply] at h₁a h₂a
    change x a + y a = _
    rw [← h₁a, ← h₂a]
    rfl
  | smul c x hx ihx =>
    obtain ⟨m, fi, ff, hm⟩ := ihx
    refine ⟨m, fun k ↦ c • fi k, ff, ?_⟩
    apply DFunLike.ext; intro a
    have hma := congrFun (congrArg DFunLike.coe hm) a
    simp only [SAdeleSchwartz.sum_apply, coe_pureTensor, archSchwartzEval_apply,
      _root_.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    simp only [SAdeleSchwartz.sum_apply, coe_pureTensor, archSchwartzEval_apply] at hma
    change c * x a = _
    rw [← hma]
    rfl

/-- Every $S$-local Schwartz–Bruhat function is continuous on $A_{F, S}$. -/
@[continuity, fun_prop]
theorem continuous_sAdeleSchwartz (f : SAdeleSchwartz F S) :
    Continuous (f : SAdeleRing F S → ℂ) := by
  obtain ⟨m, f_inf, f_fin, hf⟩ := exists_finset_sum_pureTensor F S f
  rw [hf]
  have heq : (⇑(∑ k : Fin m, pureTensor F S (f_inf k) (f_fin k))) =
      fun x ↦ ∑ k : Fin m, pureTensorFun F S (f_inf k) (f_fin k) x := by
    funext x
    simp
  rw [heq]
  exact continuous_finsetSum _ fun k _ ↦ continuous_pureTensorFun F S (f_inf k) (f_fin k)

/-- The canonical locally convex inductive-limit topology on $\mathcal{S}(A_{F, S})$: the finest
locally convex topology making every pure-tensor inclusion
$f_\infty \mapsto f_\infty \otimes f_f$ continuous from the Fréchet space
$\mathcal{S}(A_{F,\infty})$. -/
instance instTopologicalSpaceSAdeleSchwartz : TopologicalSpace (SAdeleSchwartz F S) :=
  TauCeti.finalLocallyConvexTopology fun f_fin : SFiniteSchwartz F S ↦
    (pureTensorLinearMap F S f_fin).restrictScalars ℝ

/-- `SAdeleSchwartz F S` is a topological additive group under the inductive-limit topology. -/
instance instIsTopologicalAddGroupSAdeleSchwartz :
    IsTopologicalAddGroup (SAdeleSchwartz F S) := by
  change @IsTopologicalAddGroup (SAdeleSchwartz F S)
    (TauCeti.finalLocallyConvexTopology fun f_fin : SFiniteSchwartz F S ↦
      (pureTensorLinearMap F S f_fin).restrictScalars ℝ) _
  infer_instance

/-- `SAdeleSchwartz F S` has continuous `ℝ`-scalar multiplication under the inductive-limit
topology. -/
instance instContinuousSMulRealSAdeleSchwartz :
    ContinuousSMul ℝ (SAdeleSchwartz F S) := by
  change @ContinuousSMul ℝ (SAdeleSchwartz F S) _ _
    (TauCeti.finalLocallyConvexTopology fun f_fin : SFiniteSchwartz F S ↦
      (pureTensorLinearMap F S f_fin).restrictScalars ℝ)
  infer_instance

/-- `SAdeleSchwartz F S` is a locally convex `ℝ`-vector space under the inductive-limit
topology. -/
instance instLocallyConvexSpaceRealSAdeleSchwartz :
    LocallyConvexSpace ℝ (SAdeleSchwartz F S) := by
  change @LocallyConvexSpace ℝ (SAdeleSchwartz F S) _ _ _ _
    (TauCeti.finalLocallyConvexTopology fun f_fin : SFiniteSchwartz F S ↦
      (pureTensorLinearMap F S f_fin).restrictScalars ℝ)
  infer_instance

/-- `SAdeleSchwartz F S` has continuous $\mathbb{C}$-scalar multiplication under the
inductive-limit topology. -/
instance instContinuousSMulComplexSAdeleSchwartz :
    ContinuousSMul ℂ (SAdeleSchwartz F S) := by
  let mulI : SAdeleSchwartz F S →ₗ[ℝ] SAdeleSchwartz F S :=
    { toFun x := Complex.I • x
      map_add' x y := smul_add _ x y
      map_smul' r x := by
        simp only [RingHom.id_apply]
        exact smul_comm Complex.I r x }
  have hmulI : Continuous mulI := by
    rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun g : SFiniteSchwartz F S ↦ (pureTensorLinearMap F S g).restrictScalars ℝ) mulI]
    intro f_fin
    have hi : Continuous (fun y : ArchSchwartz F ↦ Complex.I • y) :=
      continuous_const_smul Complex.I
    simpa [mulI, Function.comp_def, (pureTensorLinearMap F S f_fin).map_smul] using
      (TauCeti.FinalLocallyConvexTopology.continuous
        (fun g : SFiniteSchwartz F S ↦ (pureTensorLinearMap F S g).restrictScalars ℝ) f_fin).comp hi
  refine ⟨?_⟩
  have hdecomp : (fun p : ℂ × SAdeleSchwartz F S ↦ p.1 • p.2) =
      fun p : ℂ × SAdeleSchwartz F S ↦ p.1.re • p.2 + p.1.im • mulI p.2 := by
    funext ⟨c, x⟩
    apply DFunLike.ext; intro a
    simp only [mulI, LinearMap.coe_mk, AddHom.coe_mk, SAdeleSchwartz.add_apply,
      SAdeleSchwartz.smul_apply, SAdeleSchwartz.real_smul_apply]
    rw [← mul_assoc, ← add_mul, Complex.re_add_im]
  rw [hdecomp]
  exact ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((Complex.continuous_im.comp continuous_fst).smul (hmulI.comp continuous_snd))

/-- `SAdeleSchwartz F S` is a locally convex $\mathbb{C}$-vector space under the inductive-limit
topology. -/
instance instLocallyConvexSpaceComplexSAdeleSchwartz :
    LocallyConvexSpace ℂ (SAdeleSchwartz F S) :=
  (locallyConvexSpace_iff_exists_convex_subset ℂ (SAdeleSchwartz F S)).mpr fun x U hU ↦
    let ⟨V, hV, hVc, hVU⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset ℝ (SAdeleSchwartz F S)).mp inferInstance x U hU
    ⟨V, hV, convex_RCLike_iff_convex_real.mpr hVc, hVU⟩

/-- Every pure-tensor inclusion $f_\infty \mapsto f_\infty \otimes f_f$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_pureTensorLinearMap (f_fin : SFiniteSchwartz F S) :
    Continuous (pureTensorLinearMap F S f_fin) :=
  TauCeti.FinalLocallyConvexTopology.continuous
    (fun g : SFiniteSchwartz F S ↦ (pureTensorLinearMap F S g).restrictScalars ℝ) f_fin

/-- Evaluation at any point `x : SAdeleRing F S` is continuous on `SAdeleSchwartz F S`. -/
@[continuity, fun_prop]
theorem continuous_eval_sAdeleSchwartz (x : SAdeleRing F S) :
    Continuous (fun f : SAdeleSchwartz F S ↦ f x) := by
  let ev : SAdeleSchwartz F S →ₗ[ℂ] ℂ :=
    { toFun f := f x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  change Continuous ev
  rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun g : SFiniteSchwartz F S ↦ (pureTensorLinearMap F S g).restrictScalars ℝ) ev]
  intro f_fin
  have hev_arch : Continuous fun f_inf : ArchSchwartz F ↦
      f_inf (InfiniteAdeleRing.homeomorphMixedSpace F x.1) := by
    let e : ArchSchwartz F →ₗ[ℂ] ℂ :=
      { toFun f_inf := f_inf (InfiniteAdeleRing.homeomorphMixedSpace F x.1)
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have hbd : ∀ f_inf : ArchSchwartz F,
        ‖e f_inf‖ ≤ SchwartzMap.seminorm ℂ 0 0 f_inf := fun f_inf ↦ by
      have h := f_inf.le_seminorm ℂ 0 0 (InfiniteAdeleRing.homeomorphMixedSpace F x.1)
      simpa only [e, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_mul,
        norm_iteratedFDeriv_zero] using h
    exact (schwartz_withSeminorms ℂ (mixedEmbedding.mixedSpace F) ℂ).continuous_normedSpace_rng
      ℂ e ⟨{(0, 0)}, 1, fun f_inf ↦ by simpa using hbd f_inf⟩
  exact hev_arch.mul continuous_const

/-- Any $\mathbb{C}$-seminorm on $\mathcal{S}(F_\infty, \mathbb{C})$ bounded by a scalar multiple
of a Schwartz seminorm `SchwartzMap.seminorm ℂ k 0` is continuous. -/
theorem continuous_seminorm_of_le_schwartzSeminorm
    {q : Seminorm ℂ (ArchSchwartz F)} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hle : ∀ f_inf : ArchSchwartz F, q f_inf ≤ C * SchwartzMap.seminorm ℂ k 0 f_inf) :
    Continuous q := by
  have hp : Continuous (SchwartzMap.seminorm ℂ k 0 : ArchSchwartz F → ℝ) :=
    (schwartz_withSeminorms ℂ (mixedEmbedding.mixedSpace F) ℂ).continuous_seminorm (k, 0)
  rw [continuous_iff_continuousAt]
  intro f₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hC1 : 0 < C + 1 := by linarith
  have hball : (SchwartzMap.seminorm ℂ k 0).ball 0 (ε / (C + 1)) ∈ 𝓝 (0 : ArchSchwartz F) :=
    Seminorm.ball_mem_nhds hp (div_pos hε hC1)
  have hnhds : (fun f : ArchSchwartz F ↦ f - f₀) ⁻¹'
      (SchwartzMap.seminorm ℂ k 0).ball 0 (ε / (C + 1)) ∈ 𝓝 f₀ := by
    refine (continuous_sub_right f₀).continuousAt.preimage_mem_nhds ?_
    simpa [sub_self] using hball
  filter_upwards [hnhds] with f hf
  rw [Real.dist_eq]
  have hdiff : |q f - q f₀| ≤ q (f - f₀) := by
    rw [abs_sub_le_iff]
    constructor
    · have := map_add_le_add q (f - f₀) f₀
      rw [sub_add_cancel] at this
      linarith
    · have := map_add_le_add q (f₀ - f) f
      rw [sub_add_cancel, ← neg_sub f f₀, map_neg_eq_map] at this
      linarith
  have hlt : SchwartzMap.seminorm ℂ k 0 (f - f₀) < ε / (C + 1) :=
    (SchwartzMap.seminorm ℂ k 0).mem_ball_zero.mp hf
  have h1 : q (f - f₀) ≤ C * SchwartzMap.seminorm ℂ k 0 (f - f₀) := hle (f - f₀)
  have h2 : C * SchwartzMap.seminorm ℂ k 0 (f - f₀) ≤ C * (ε / (C + 1)) :=
    mul_le_mul_of_nonneg_left hlt.le hC
  have h3 : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hC1]
    nlinarith
  linarith

/-- `SAdeleSchwartz F S` is Hausdorff under its locally convex inductive-limit topology. -/
instance instT2SpaceSAdeleSchwartz : T2Space (SAdeleSchwartz F S) := by
  refine ⟨fun f₁ f₂ hne ↦ ?_⟩
  have hex : ∃ x : SAdeleRing F S, f₁ x ≠ f₂ x := by
    by_contra! hall
    exact hne (DFunLike.ext f₁ f₂ hall)
  obtain ⟨x, hx⟩ := hex
  obtain ⟨U, V, hUo, hVo, h1U, h2V, hdisj⟩ := t2_separation hx
  exact ⟨(fun f : SAdeleSchwartz F S ↦ f x) ⁻¹' U,
    (fun f : SAdeleSchwartz F S ↦ f x) ⁻¹' V,
    hUo.preimage (continuous_eval_sAdeleSchwartz F S x),
    hVo.preimage (continuous_eval_sAdeleSchwartz F S x),
    h1U, h2V, hdisj.preimage _⟩

/-- A $\mathbb{C}$-seminorm $q$ on $\mathcal{S}(A_{F, S})$ is continuous iff its pullback to
$\mathcal{S}(A_{F, \infty})$ along every pure-tensor inclusion
$f_\infty \mapsto f_\infty \otimes f_f$ is continuous. -/
theorem continuous_seminorm_sAdeleSchwartz_iff (q : Seminorm ℂ (SAdeleSchwartz F S)) :
    Continuous q ↔ ∀ f_fin : SFiniteSchwartz F S,
      Continuous (q.comp (pureTensorLinearMap F S f_fin)) := by
  refine ⟨fun hq f_fin ↦ hq.comp (continuous_pureTensorLinearMap F S f_fin), fun hq ↦ ?_⟩
  let qFam : SeminormFamily ℂ (SAdeleSchwartz F S) Unit := fun _ ↦ q
  let tq : TopologicalSpace (SAdeleSchwartz F S) := qFam.moduleFilterBasis.topology
  have hle : instTopologicalSpaceSAdeleSchwartz F S ≤ tq := by
    let _ : TopologicalSpace (SAdeleSchwartz F S) := tq
    have hw : WithSeminorms qFam := ⟨rfl⟩
    have : IsTopologicalAddGroup (SAdeleSchwartz F S) := hw.isTopologicalAddGroup
    have : ContinuousSMul ℂ (SAdeleSchwartz F S) := hw.continuousSMul
    have : ContinuousSMul ℝ (SAdeleSchwartz F S) := IsScalarTower.continuousSMul ℂ
    have : LocallyConvexSpace ℝ (SAdeleSchwartz F S) := hw.toLocallyConvexSpace
    change TauCeti.finalLocallyConvexTopology
      (fun f_fin : SFiniteSchwartz F S ↦ (pureTensorLinearMap F S f_fin).restrictScalars ℝ) ≤ tq
    rw [TauCeti.FinalLocallyConvexTopology.le_iff _ tq]
    intro f_fin
    refine continuous_of_continuousAt_zero (pureTensorLinearMap F S f_fin) ?_
    rw [ContinuousAt, map_zero, hw.hasBasis_zero_ball.tendsto_right_iff]
    rintro ⟨s, r⟩ (hr : 0 < r)
    refine Filter.mem_of_superset (Seminorm.ball_mem_nhds (hq f_fin) hr) fun x hx ↦ ?_
    have hsup_le : s.sup qFam ≤ q := Finset.sup_le fun _ _ ↦ le_rfl
    exact (s.sup qFam).mem_ball_zero.mpr
      ((hsup_le (pureTensorLinearMap F S f_fin x)).trans_lt
        ((q.comp (pureTensorLinearMap F S f_fin)).mem_ball_zero.mp hx))
  have hq_cont_tq : @Continuous (SAdeleSchwartz F S) ℝ tq _ q := by
    let _ : TopologicalSpace (SAdeleSchwartz F S) := tq
    have hw : WithSeminorms qFam := ⟨rfl⟩
    exact hw.continuous_seminorm ()
  exact continuous_le_dom hle hq_cont_tq

/-- Any continuous $\mathbb{C}$-seminorm on $\mathcal{S}(A_{F, S})$ is bounded on every
von Neumann bounded subset $B \subseteq \mathcal{S}(A_{F, S})$. -/
theorem bddAbove_image_of_isVonNBounded_of_continuous_seminorm
    {B : Set (SAdeleSchwartz F S)} (hB : IsVonNBounded ℂ B)
    {q : Seminorm ℂ (SAdeleSchwartz F S)} (hq : Continuous q) :
    ∃ M : ℝ, 0 < M ∧ ∀ f ∈ B, q f ≤ M := by
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 one_pos
  have hU : q ⁻¹' Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : SAdeleSchwartz F S) := by
    refine hq.continuousAt.preimage_mem_nhds ?_
    simpa [map_zero] using hball
  obtain ⟨r, hr_pos, hr⟩ := (hB hU).exists_pos
  refine ⟨r, hr_pos, fun f hf ↦ ?_⟩
  have hsub : B ⊆ (r : ℂ) • (q ⁻¹' Metric.ball (0 : ℝ) 1) :=
    hr (r : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le])
  rcases hsub hf with ⟨g, hg, rfl⟩
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (apply_nonneg q g)] at hg
  rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  nlinarith

end SAdeleSchwartz

end NumberField.AdelicTheta
