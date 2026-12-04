/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P1.TorusOperators

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Schwartz–Bruhat Spaces $\mathcal{S}(K)$ on Compact Hausdorff Abelian Groups

This module constructs the canonical Schwartz–Bruhat space $\mathcal{S}(K)$
(`SchwartzBruhatCompact K`) on any compact commutative topological group $K$ as the locally convex
inductive limit (`TauCeti.finalLocallyConvexTopology`) of smooth functions $C^\infty(\mathbb{T}^d)$
pulled back along continuous torus homomorphisms $K \to_t \mathbb{T}^d$ (`TorusHom K`).

## Main declarations

- `TorusHom`: continuous homomorphisms $K \to_t \mathbb{T}^d$
  (`Multiplicative (UnitAddTorus (Fin d))`), with product, composition, and single-character
  constructors.
- `SchwartzBruhatCompact`, `SchwartzBruhatCompact.stepCLM`,
  `SchwartzBruhatCompact.instTopologicalSpace`, `SchwartzBruhatCompact.instT2Space`:
  the Hausdorff locally convex inductive limit $\mathcal{S}(K)$.
- `SchwartzBruhatCompact.eq_countable_finalTopology`,
  `SchwartzBruhatCompact.webbedSpace_of_secondCountable`: countable LF-space presentation and
  De Wilde webbedness when $K$ is compact and second-countable.
- `SchwartzBruhatCompact.pullbackCLM`, `SchwartzBruhatCompact.leftTranslateCLM`: continuous
  functorial pullbacks and left translations.
- `schwartzBruhatCircleEquiv`: linear topological isomorphism
  $\mathcal{S}(\mathbb{S}^1) \simeq_L C^\infty(\mathbb{T}^1)$ for the compact Lie circle.
- `cantorStep`, `cantorStrictLFSequence`, `cantorStrictLFSequence_topology_eq`,
  `isClosed_cantorStep`: concrete strict LF defining sequence on the non-Lie profinite group
  $\prod_{\mathbb{N}} (\mathbb{Z}/2\mathbb{Z})$.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function Set Topology
open scoped ComplexOrder ContDiff NNReal Uniformity

namespace PeriodicSchauder

open ModulatedBruhat

/-! ### Coordinate projection CLMs on `Fin d → ℝ` -/

/-- Coordinate pullback linear map `z ↦ fun i ↦ z (idx i)` on real Euclidean tuples. -/
def finIndexProjCLM {N d : ℕ} (idx : Fin d → Fin N) : (Fin N → ℝ) →L[ℝ] (Fin d → ℝ) where
  toFun z i := z (idx i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (idx i)

@[simp] theorem finIndexProjCLM_apply {N d : ℕ} (idx : Fin d → Fin N) (z : Fin N → ℝ) (i : Fin d) :
    finIndexProjCLM idx z i = z (idx i) := rfl

theorem finIndexProjCLM_maps_int {N d : ℕ} (idx : Fin d → Fin N) (k : Fin N → ℤ) :
    ∃ k' : Fin d → ℤ, finIndexProjCLM idx (fun j ↦ (k j : ℝ)) = fun i ↦ (k' i : ℝ) :=
  ⟨fun i ↦ k (idx i), rfl⟩

/-! ### Continuous torus homomorphisms `TorusHom K` -/

/-- A continuous homomorphism from a commutative topological group `K` into a finite-dimensional
unit torus `Multiplicative (UnitAddTorus (Fin dim))`. -/
structure TorusHom (K : Type*) [CommGroup K] [TopologicalSpace K] where
  /-- Dimension `d` of the target torus $\mathbb{T}^d$. -/
  dim : ℕ
  /-- Continuous group homomorphism $K \to_t \mathbb{T}^d$. -/
  proj : K →ₜ* Multiplicative (UnitAddTorus (Fin dim))

namespace TorusHom

/-- The trivial torus homomorphism $K \to \mathbb{T}^0$. -/
def trivial (K : Type*) [CommGroup K] [TopologicalSpace K] : TorusHom K where
  dim := 0
  proj := 1

section Basic

variable {K : Type*} [CommGroup K] [TopologicalSpace K]

/-- Convert a single continuous circle character `χ : K →ₜ* Circle` into a 1-dimensional torus
homomorphism $K \to \mathbb{T}^1$. -/
def ofChar (χ : K →ₜ* Circle) : TorusHom K where
  dim := 1
  proj :=
    { toFun := fun k ↦ Multiplicative.ofAdd fun _ ↦
        Multiplicative.toAdd (circleMulEquivUnitAddCircle (χ k))
      map_one' := by
        change Multiplicative.ofAdd (fun _ : Fin 1 ↦
          Multiplicative.toAdd (circleMulEquivUnitAddCircle (χ 1))) = Multiplicative.ofAdd 0
        congr 1; ext _; simp
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd (fun _ : Fin 1 ↦
          Multiplicative.toAdd (circleMulEquivUnitAddCircle (χ (x * y)))) =
          Multiplicative.ofAdd (fun _ : Fin 1 ↦
            Multiplicative.toAdd (circleMulEquivUnitAddCircle (χ x)) +
            Multiplicative.toAdd (circleMulEquivUnitAddCircle (χ y)))
        congr 1; ext _; simp [map_mul]
      continuous_toFun := continuous_pi fun _ ↦
        circleMulEquivUnitAddCircle.continuous.comp χ.continuous }

/-- Extract the `i`-th coordinate character `K →ₜ* Circle` of a `TorusHom K`. -/
def coordChar (L : TorusHom K) (i : Fin L.dim) : K →ₜ* Circle where
  toFun k := AddCircle.toCircle ((Multiplicative.toAdd (L.proj k)) i)
  map_one' := by simp
  map_mul' x y := by simp [map_mul, AddCircle.toCircle_add]
  continuous_toFun := AddCircle.continuous_toCircle.comp
    ((continuous_apply i).comp L.proj.continuous)

/-- Construct a `TorusHom K` of dimension `d` from a `d`-tuple of continuous characters
`K →ₜ* Circle`. -/
def ofChars {d : ℕ} (χ : Fin d → (K →ₜ* Circle)) : TorusHom K where
  dim := d
  proj :=
    { toFun := fun k ↦ Multiplicative.ofAdd fun i ↦
        Multiplicative.toAdd (circleMulEquivUnitAddCircle (χ i k))
      map_one' := by
        change Multiplicative.ofAdd (fun i : Fin d ↦
          Multiplicative.toAdd (circleMulEquivUnitAddCircle (χ i 1))) = Multiplicative.ofAdd 0
        congr 1; ext i; simp
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd (fun i : Fin d ↦
          Multiplicative.toAdd (circleMulEquivUnitAddCircle (χ i (x * y)))) =
          Multiplicative.ofAdd (fun i : Fin d ↦
            Multiplicative.toAdd (circleMulEquivUnitAddCircle (χ i x)) +
            Multiplicative.toAdd (circleMulEquivUnitAddCircle (χ i y)))
        congr 1; ext i; simp [map_mul]
      continuous_toFun := continuous_pi fun i ↦
        circleMulEquivUnitAddCircle.continuous.comp (χ i).continuous }

/-- Product of two torus homomorphisms $K \to \mathbb{T}^{d_1}$ and $K \to \mathbb{T}^{d_2}$
yielding $K \to \mathbb{T}^{d_1 + d_2}$. -/
def prod (L₁ L₂ : TorusHom K) : TorusHom K :=
  ofChars (Fin.addCases (motive := fun _ ↦ K →ₜ* Circle) L₁.coordChar L₂.coordChar)

/-- Precompose a torus homomorphism `L : TorusHom K₂` with a continuous homomorphism
`φ : K₁ →ₜ* K₂`. -/
def comp {K₁ K₂ : Type*} [CommGroup K₁] [TopologicalSpace K₁] [CommGroup K₂] [TopologicalSpace K₂]
    (L : TorusHom K₂) (φ : K₁ →ₜ* K₂) : TorusHom K₁ where
  dim := L.dim
  proj := L.proj.comp φ

@[simp] theorem prod_proj_castAdd (L₁ L₂ : TorusHom K) (k : K) (i : Fin L₁.dim) :
    (Multiplicative.toAdd ((L₁.prod L₂).proj k)) (Fin.castAdd L₂.dim i) =
      (Multiplicative.toAdd (L₁.proj k)) i := by
  change Multiplicative.toAdd (circleMulEquivUnitAddCircle
    (Fin.addCases (motive := fun _ ↦ K →ₜ* Circle) L₁.coordChar L₂.coordChar
      (Fin.castAdd L₂.dim i) k)) = _
  rw [Fin.addCases_left]
  change Multiplicative.toAdd (circleMulEquivUnitAddCircle
    (AddCircle.toCircle ((Multiplicative.toAdd (L₁.proj k)) i))) = _
  rw [circleMulEquivUnitAddCircle_toCircle, toAdd_ofAdd]

@[simp] theorem prod_proj_natAdd (L₁ L₂ : TorusHom K) (k : K) (i : Fin L₂.dim) :
    (Multiplicative.toAdd ((L₁.prod L₂).proj k)) (Fin.natAdd L₁.dim i) =
      (Multiplicative.toAdd (L₂.proj k)) i := by
  change Multiplicative.toAdd (circleMulEquivUnitAddCircle
    (Fin.addCases (motive := fun _ ↦ K →ₜ* Circle) L₁.coordChar L₂.coordChar
      (Fin.natAdd L₁.dim i) k)) = _
  rw [Fin.addCases_right]
  change Multiplicative.toAdd (circleMulEquivUnitAddCircle
    (AddCircle.toCircle ((Multiplicative.toAdd (L₂.proj k)) i))) = _
  rw [circleMulEquivUnitAddCircle_toCircle, toAdd_ofAdd]

/-- Pullback of `F : SmoothTorusFin L.dim Unit` along `L : TorusHom K` as a function `K → ℂ`. -/
def pullFun (L : TorusHom K) (F : SmoothTorusFin L.dim Unit) (k : K) : ℂ :=
  F.evalTorus (L.proj k, ())

theorem pullFun_prod_left (L₁ L₂ : TorusHom K) (F : SmoothTorusFin L₁.dim Unit) (k : K) :
    (L₁.prod L₂).pullFun
        (SmoothTorusFin.pullbackAffineCLM (finIndexProjCLM (Fin.castAdd L₂.dim))
          (finIndexProjCLM_maps_int _) 0 id F) k =
      L₁.pullFun F k := by
  let z : Fin (L₁.dim + L₂.dim) → ℝ := torusLift ((L₁.prod L₂).proj k)
  have hmk : (L₁.prod L₂).proj k = Multiplicative.ofAdd (fun i ↦ (z i : UnitAddCircle)) :=
    (mk_torusLift _).symm
  have hmk1 : L₁.proj k =
      Multiplicative.ofAdd (fun i ↦ (z (Fin.castAdd L₂.dim i) : UnitAddCircle)) := by
    apply Multiplicative.toAdd.injective
    ext i
    have hi := congrArg (fun t ↦ (Multiplicative.toAdd t) (Fin.castAdd L₂.dim i)) hmk
    rw [prod_proj_castAdd] at hi
    exact hi
  let G : SmoothTorusFin (L₁.dim + L₂.dim) Unit :=
    SmoothTorusFin.pullbackAffineCLM (finIndexProjCLM (Fin.castAdd L₂.dim))
      (finIndexProjCLM_maps_int _) 0 id F
  change G.evalTorus ((L₁.prod L₂).proj k, ()) = F.evalTorus (L₁.proj k, ())
  rw [hmk, hmk1, SmoothTorusFin.evalTorus_mk, SmoothTorusFin.evalTorus_mk]
  simp [G, finIndexProjCLM]

theorem pullFun_prod_right (L₁ L₂ : TorusHom K) (F : SmoothTorusFin L₂.dim Unit) (k : K) :
    (L₁.prod L₂).pullFun
        (SmoothTorusFin.pullbackAffineCLM (finIndexProjCLM (Fin.natAdd L₁.dim))
          (finIndexProjCLM_maps_int _) 0 id F) k =
      L₂.pullFun F k := by
  let z : Fin (L₁.dim + L₂.dim) → ℝ := torusLift ((L₁.prod L₂).proj k)
  have hmk : (L₁.prod L₂).proj k = Multiplicative.ofAdd (fun i ↦ (z i : UnitAddCircle)) :=
    (mk_torusLift _).symm
  have hmk2 : L₂.proj k =
      Multiplicative.ofAdd (fun i ↦ (z (Fin.natAdd L₁.dim i) : UnitAddCircle)) := by
    apply Multiplicative.toAdd.injective
    ext i
    have hi := congrArg (fun t ↦ (Multiplicative.toAdd t) (Fin.natAdd L₁.dim i)) hmk
    rw [prod_proj_natAdd] at hi
    exact hi
  let G : SmoothTorusFin (L₁.dim + L₂.dim) Unit :=
    SmoothTorusFin.pullbackAffineCLM (finIndexProjCLM (Fin.natAdd L₁.dim))
      (finIndexProjCLM_maps_int _) 0 id F
  change G.evalTorus ((L₁.prod L₂).proj k, ()) = F.evalTorus (L₂.proj k, ())
  rw [hmk, hmk2, SmoothTorusFin.evalTorus_mk, SmoothTorusFin.evalTorus_mk]
  simp [G, finIndexProjCLM]

end Basic

end TorusHom

/-! ### The Schwartz–Bruhat space $\mathcal{S}(K)$ on a compact commutative group $K$ -/

/-- The Schwartz–Bruhat space $\mathcal{S}(K)$ on a compact commutative topological group $K$,
consisting of functions `K → ℂ` that factor smoothly through a continuous torus homomorphism
$K \to_t \mathbb{T}^d$. -/
structure SchwartzBruhatCompact (K : Type*) [CommGroup K] [TopologicalSpace K] where
  /-- Underlying complex-valued function on `K`. -/
  toFun : K → ℂ
  /-- Smooth factorization through a continuous torus homomorphism. -/
  exists_factor' : ∃ (L : TorusHom K) (F : SmoothTorusFin L.dim Unit),
    ∀ k : K, toFun k = L.pullFun F k

namespace SchwartzBruhatCompact

section AlgebraAndTopology

variable {K : Type*} [CommGroup K] [TopologicalSpace K]

@[ext]
theorem ext {f g : SchwartzBruhatCompact K} (h : ∀ k : K, f.toFun k = g.toFun k) : f = g := by
  cases f; cases g; congr; funext k; exact h k

/-- Embed `F : SmoothTorusFin L.dim Unit` into `SchwartzBruhatCompact K` via pullback along `L`. -/
def ofSmooth (L : TorusHom K) (F : SmoothTorusFin L.dim Unit) : SchwartzBruhatCompact K where
  toFun := L.pullFun F
  exists_factor' := ⟨L, F, fun _ ↦ rfl⟩

@[simp] theorem ofSmooth_toFun (L : TorusHom K) (F : SmoothTorusFin L.dim Unit) (k : K) :
    (ofSmooth L F).toFun k = L.pullFun F k := rfl

instance instZero : Zero (SchwartzBruhatCompact K) where
  zero :=
    { toFun := fun _ ↦ 0
      exists_factor' := ⟨TorusHom.trivial K, 0, fun _ ↦ rfl⟩ }

instance instInhabited : Inhabited (SchwartzBruhatCompact K) := ⟨0⟩

@[simp] theorem zero_toFun (k : K) : (0 : SchwartzBruhatCompact K).toFun k = 0 := rfl

instance instAdd : Add (SchwartzBruhatCompact K) where
  add f g :=
    { toFun := fun k ↦ f.toFun k + g.toFun k
      exists_factor' := by
        obtain ⟨L₁, F₁, h₁⟩ := f.exists_factor'
        obtain ⟨L₂, F₂, h₂⟩ := g.exists_factor'
        refine ⟨L₁.prod L₂,
          SmoothTorusFin.pullbackAffineCLM (finIndexProjCLM (Fin.castAdd L₂.dim))
            (finIndexProjCLM_maps_int _) 0 id F₁ +
          SmoothTorusFin.pullbackAffineCLM (finIndexProjCLM (Fin.natAdd L₁.dim))
            (finIndexProjCLM_maps_int _) 0 id F₂, fun k ↦ ?_⟩
        rw [h₁ k, h₂ k, ← TorusHom.pullFun_prod_left L₁ L₂ F₁ k,
          ← TorusHom.pullFun_prod_right L₁ L₂ F₂ k]
        rfl }

@[simp] theorem add_toFun (f g : SchwartzBruhatCompact K) (k : K) :
    (f + g).toFun k = f.toFun k + g.toFun k := rfl

instance instNeg : Neg (SchwartzBruhatCompact K) where
  neg f :=
    { toFun := fun k ↦ -f.toFun k
      exists_factor' := by
        obtain ⟨L, F, hF⟩ := f.exists_factor'
        exact ⟨L, -F, fun k ↦ by rw [hF k]; rfl⟩ }

@[simp] theorem neg_toFun (f : SchwartzBruhatCompact K) (k : K) :
    (-f).toFun k = -f.toFun k := rfl

instance instSub : Sub (SchwartzBruhatCompact K) where
  sub f g :=
    { toFun := fun k ↦ f.toFun k - g.toFun k
      exists_factor' := by
        obtain ⟨L₁, F₁, h₁⟩ := f.exists_factor'
        obtain ⟨L₂, F₂, h₂⟩ := g.exists_factor'
        refine ⟨L₁.prod L₂,
          SmoothTorusFin.pullbackAffineCLM (finIndexProjCLM (Fin.castAdd L₂.dim))
            (finIndexProjCLM_maps_int _) 0 id F₁ -
          SmoothTorusFin.pullbackAffineCLM (finIndexProjCLM (Fin.natAdd L₁.dim))
            (finIndexProjCLM_maps_int _) 0 id F₂, fun k ↦ ?_⟩
        rw [h₁ k, h₂ k, ← TorusHom.pullFun_prod_left L₁ L₂ F₁ k,
          ← TorusHom.pullFun_prod_right L₁ L₂ F₂ k]
        rfl }

@[simp] theorem sub_toFun (f g : SchwartzBruhatCompact K) (k : K) :
    (f - g).toFun k = f.toFun k - g.toFun k := rfl

instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    SMul 𝕜 (SchwartzBruhatCompact K) where
  smul c f :=
    { toFun := fun k ↦ c • f.toFun k
      exists_factor' := by
        obtain ⟨L, F, hF⟩ := f.exists_factor'
        exact ⟨L, c • F, fun k ↦ by rw [hF k]; rfl⟩ }

@[simp] theorem smul_toFun {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (c : 𝕜) (f : SchwartzBruhatCompact K) (k : K) :
    (c • f).toFun k = c • f.toFun k := rfl

instance instNSMul : SMul ℕ (SchwartzBruhatCompact K) where
  smul n f :=
    { toFun := fun k ↦ n • f.toFun k
      exists_factor' := by
        obtain ⟨L, F, hF⟩ := f.exists_factor'
        exact ⟨L, n • F, fun k ↦ by rw [hF k]; rfl⟩ }

instance instZSMul : SMul ℤ (SchwartzBruhatCompact K) where
  smul n f :=
    { toFun := fun k ↦ n • f.toFun k
      exists_factor' := by
        obtain ⟨L, F, hF⟩ := f.exists_factor'
        exact ⟨L, n • F, fun k ↦ by rw [hF k]; rfl⟩ }

theorem toFun_injective : Function.Injective (toFun : SchwartzBruhatCompact K → _) :=
  fun _ _ h ↦ ext fun k ↦ congrFun h k

instance instAddCommGroup : AddCommGroup (SchwartzBruhatCompact K) :=
  toFun_injective.addCommGroup toFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    Module 𝕜 (SchwartzBruhatCompact K) :=
  toFun_injective.module 𝕜
    { toFun := toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

instance instIsScalarTower {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    [NormedField 𝕜'] [NormedSpace 𝕜' ℂ] [SMulCommClass ℝ 𝕜' ℂ] [SMul 𝕜 𝕜']
    [IsScalarTower 𝕜 𝕜' ℂ] : IsScalarTower 𝕜 𝕜' (SchwartzBruhatCompact K) where
  smul_assoc a b f := ext fun k ↦ smul_assoc a b (f.toFun k)

/-- Step pullback linear map `SmoothTorusFin L.dim Unit →ₗ[ℂ] SchwartzBruhatCompact K`. -/
def stepMap (L : TorusHom K) : SmoothTorusFin L.dim Unit →ₗ[ℂ] SchwartzBruhatCompact K where
  toFun := ofSmooth L
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl

@[simp] theorem stepMap_apply (L : TorusHom K) (F : SmoothTorusFin L.dim Unit) (k : K) :
    (stepMap L F).toFun k = L.pullFun F k := rfl

/-- The canonical locally convex inductive limit topology on `SchwartzBruhatCompact K`. -/
@[instance_reducible]
instance instTopologicalSpace : TopologicalSpace (SchwartzBruhatCompact K) :=
  TauCeti.finalLocallyConvexTopology
    (fun L : TorusHom K ↦ (stepMap L).restrictScalars ℝ)

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SchwartzBruhatCompact K) :=
  inferInstance

instance instContinuousSMulReal : ContinuousSMul ℝ (SchwartzBruhatCompact K) :=
  inferInstance

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (SchwartzBruhatCompact K) :=
  inferInstance

instance instContinuousSMulComplex : ContinuousSMul ℂ (SchwartzBruhatCompact K) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul (𝕜 := ℂ) (fun L : TorusHom K ↦ stepMap L)

instance instPolynormableSpaceComplex : PolynormableSpace ℂ (SchwartzBruhatCompact K) :=
  TauCeti.FinalLocallyConvexTopology.polynormableSpace (𝕜 := ℂ) (fun L : TorusHom K ↦ stepMap L)

/-- The continuous linear step map `SmoothTorusFin L.dim Unit →L[ℂ] SchwartzBruhatCompact K`. -/
def stepCLM (L : TorusHom K) : SmoothTorusFin L.dim Unit →L[ℂ] SchwartzBruhatCompact K where
  toLinearMap := stepMap L
  cont := TauCeti.FinalLocallyConvexTopology.continuous
    (fun L' : TorusHom K ↦ (stepMap L').restrictScalars ℝ) L

@[simp] theorem stepCLM_apply (L : TorusHom K) (F : SmoothTorusFin L.dim Unit) (k : K) :
    (stepCLM L F).toFun k = L.pullFun F k := rfl

/-- Point evaluation at `k : K` is continuous on `SchwartzBruhatCompact K`. -/
theorem continuous_eval (k : K) : Continuous (fun f : SchwartzBruhatCompact K ↦ f.toFun k) := by
  let ev : SchwartzBruhatCompact K →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f.toFun k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun L : TorusHom K ↦ (stepMap L).restrictScalars ℝ) ev).mpr fun L ↦
    SmoothTorusFin.continuous_evalTorus (L.proj k, ())

instance instT2Space : T2Space (SchwartzBruhatCompact K) := by
  refine ⟨fun f g hfg ↦ ?_⟩
  have hne : ∃ k : K, f.toFun k ≠ g.toFun k := by
    by_contra! hall; exact hfg (ext hall)
  obtain ⟨k, hk⟩ := hne
  obtain ⟨U, V, hU, hV, hfU, hgV, hdisj⟩ := t2_separation hk
  exact ⟨_, _, hU.preimage (continuous_eval k), hV.preimage (continuous_eval k),
    hfU, hgV, hdisj.preimage _⟩

/-- Every `f : SchwartzBruhatCompact K` is continuous as a function `K → ℂ`. -/
theorem continuous_toFun (f : SchwartzBruhatCompact K) : Continuous f.toFun := by
  obtain ⟨L, F, hF⟩ := f.exists_factor'
  have hdesc : ∃ g : UnitAddTorus (Fin L.dim) → ℂ, Continuous g ∧
      ∀ z : Fin L.dim → ℝ, g (fun i ↦ (z i : UnitAddCircle)) = F.toFun z () :=
    TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq (F.smooth' ()).continuous
      fun m z ↦ F.periodic' z m ()
  obtain ⟨g, hg_cont, hg_eq⟩ := hdesc
  have heq : f.toFun = fun k ↦ g (Multiplicative.toAdd (L.proj k)) := funext fun k ↦ by
    rw [hF k, TorusHom.pullFun]
    let z : Fin L.dim → ℝ := torusLift (L.proj k)
    have hmk : L.proj k = Multiplicative.ofAdd (fun i ↦ (z i : UnitAddCircle)) :=
      (mk_torusLift _).symm
    rw [hmk, SmoothTorusFin.evalTorus_mk, toAdd_ofAdd, hg_eq z]
  rw [heq]
  exact hg_cont.comp L.proj.continuous

/-- Continuous linear pullback `SchwartzBruhatCompact K₂ →L[ℂ] SchwartzBruhatCompact K₁` along
any continuous group homomorphism `φ : K₁ →ₜ* K₂`. -/
def pullbackCLM {K₁ K₂ : Type*} [CommGroup K₁] [TopologicalSpace K₁]
    [CommGroup K₂] [TopologicalSpace K₂] (φ : K₁ →ₜ* K₂) :
    SchwartzBruhatCompact K₂ →L[ℂ] SchwartzBruhatCompact K₁ := by
  let lm : SchwartzBruhatCompact K₂ →ₗ[ℂ] SchwartzBruhatCompact K₁ :=
    { toFun := fun f ↦
        { toFun := fun k ↦ f.toFun (φ k)
          exists_factor' := by
            obtain ⟨L, F, hF⟩ := f.exists_factor'
            exact ⟨L.comp φ, F, fun k ↦ hF (φ k)⟩ }
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
  refine ContinuousLinearMap.mk lm ?_
  exact (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun L : TorusHom K₂ ↦ (stepMap L).restrictScalars ℝ) lm).mpr fun L ↦ by
    have hEq : (lm ∘ fun F : SmoothTorusFin L.dim Unit ↦ stepMap L F) = stepCLM (L.comp φ) :=
      funext fun F ↦ ext fun k ↦ rfl
    change Continuous (lm ∘ fun F : SmoothTorusFin L.dim Unit ↦ stepMap L F)
    rw [hEq]
    exact (stepCLM (L.comp φ)).continuous

@[simp] theorem pullbackCLM_toFun {K₁ K₂ : Type*} [CommGroup K₁] [TopologicalSpace K₁]
    [CommGroup K₂] [TopologicalSpace K₂] (φ : K₁ →ₜ* K₂) (f : SchwartzBruhatCompact K₂) (k : K₁) :
    (pullbackCLM φ f).toFun k = f.toFun (φ k) := rfl

/-- Left translation operator `f ↦ (k ↦ f (a * k))` on `SchwartzBruhatCompact K`. -/
def leftTranslateCLM (a : K) : SchwartzBruhatCompact K →L[ℂ] SchwartzBruhatCompact K := by
  let lm : SchwartzBruhatCompact K →ₗ[ℂ] SchwartzBruhatCompact K :=
    { toFun := fun f ↦
        { toFun := fun k ↦ f.toFun (a * k)
          exists_factor' := by
            obtain ⟨L, F, hF⟩ := f.exists_factor'
            let aL : Fin L.dim → ℝ := torusLift (L.proj a)
            refine ⟨L, SmoothTorusFin.pullbackAffineCLM
              (ContinuousLinearMap.id ℝ (Fin L.dim → ℝ)) (fun k ↦ ⟨k, rfl⟩) aL id F, fun k ↦ ?_⟩
            rw [hF (a * k), TorusHom.pullFun, TorusHom.pullFun]
            let z : Fin L.dim → ℝ := torusLift (L.proj k)
            have hmk_k : L.proj k = Multiplicative.ofAdd (fun i ↦ (z i : UnitAddCircle)) :=
              (mk_torusLift _).symm
            have hmk_a : L.proj a = Multiplicative.ofAdd (fun i ↦ (aL i : UnitAddCircle)) :=
              (mk_torusLift _).symm
            have hmk_ak : L.proj (a * k) =
                Multiplicative.ofAdd (fun i ↦ ((z + aL) i : UnitAddCircle)) := by
              rw [map_mul, hmk_a, hmk_k]
              change Multiplicative.ofAdd (fun i ↦ (aL i : UnitAddCircle) + (z i : UnitAddCircle)) =
                _
              congr 1; ext i
              rw [Pi.add_apply, add_comm, QuotientAddGroup.mk_add]
            rw [hmk_ak, hmk_k, SmoothTorusFin.evalTorus_mk, SmoothTorusFin.evalTorus_mk]
            simp }
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
  refine ContinuousLinearMap.mk lm ?_
  exact (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun L : TorusHom K ↦ (stepMap L).restrictScalars ℝ) lm).mpr fun L ↦ by
    let aL : Fin L.dim → ℝ := torusLift (L.proj a)
    let sh := SmoothTorusFin.pullbackAffineCLM (ContinuousLinearMap.id ℝ (Fin L.dim → ℝ))
      (fun k ↦ ⟨k, rfl⟩) aL (id : Unit → Unit)
    have hEq : (lm ∘ fun F : SmoothTorusFin L.dim Unit ↦ stepMap L F) = (stepCLM L).comp sh :=
      funext fun F ↦ ext fun k ↦ by
        change L.pullFun F (a * k) = L.pullFun (sh F) k
        rw [TorusHom.pullFun, TorusHom.pullFun]
        let z : Fin L.dim → ℝ := torusLift (L.proj k)
        have hmk_k : L.proj k = Multiplicative.ofAdd (fun i ↦ (z i : UnitAddCircle)) :=
          (mk_torusLift _).symm
        have hmk_a : L.proj a = Multiplicative.ofAdd (fun i ↦ (aL i : UnitAddCircle)) :=
          (mk_torusLift _).symm
        have hmk_ak : L.proj (a * k) =
            Multiplicative.ofAdd (fun i ↦ ((z + aL) i : UnitAddCircle)) := by
          rw [map_mul, hmk_a, hmk_k]
          change Multiplicative.ofAdd (fun i ↦ (aL i : UnitAddCircle) + (z i : UnitAddCircle)) = _
          congr 1; ext i; rw [Pi.add_apply, add_comm, QuotientAddGroup.mk_add]
        rw [hmk_ak, hmk_k, SmoothTorusFin.evalTorus_mk, SmoothTorusFin.evalTorus_mk]
        simp [sh]
    change Continuous (lm ∘ fun F : SmoothTorusFin L.dim Unit ↦ stepMap L F)
    rw [hEq]
    exact ((stepCLM L).comp sh).continuous

@[simp] theorem leftTranslateCLM_toFun (a : K) (f : SchwartzBruhatCompact K) (k : K) :
    (leftTranslateCLM a f).toFun k = f.toFun (a * k) := rfl

end AlgebraAndTopology

/-! ### Countable LF-space presentation and webbedness when $K$ is second-countable -/

section SecondCountable

variable (K : Type*) [CommGroup K] [TopologicalSpace K] [CompactSpace K]
  [SecondCountableTopology K]

/-- Countable enumeration of the Pontryagin dual `K →ₜ* Circle` for compact second-countable `K`. -/
def dualEnum : ℕ → (K →ₜ* Circle) := by
  have hcount : Countable (K →ₜ* Circle) := countable_continuousMonoidHom_circle K
  have hne : Nonempty (K →ₜ* Circle) := ⟨1⟩
  exact (exists_surjective_nat (K →ₜ* Circle)).choose

theorem surjective_dualEnum : Function.Surjective (dualEnum K) := by
  have hcount : Countable (K →ₜ* Circle) := countable_continuousMonoidHom_circle K
  have hne : Nonempty (K →ₜ* Circle) := ⟨1⟩
  exact (exists_surjective_nat (K →ₜ* Circle)).choose_spec

/-- The `N`-th torus homomorphism `(χ_0, ..., χ_{N-1}) : K →ₜ* 𝕋^N` along `dualEnum K`. -/
def enumTorusHom (N : ℕ) : TorusHom K :=
  TorusHom.ofChars fun i : Fin N ↦ dualEnum K i.1

/-- Every `L : TorusHom K` factors through `enumTorusHom K N` via a coordinate projection matrix. -/
theorem exists_factor_enumTorusHom (L : TorusHom K) :
    ∃ (N : ℕ) (idx : Fin L.dim → Fin N),
      stepMap L = (stepMap (enumTorusHom K N)).comp
        (SmoothTorusFin.pullbackAffineCLM (finIndexProjCLM idx)
          (finIndexProjCLM_maps_int idx) 0 id).toLinearMap := by
  choose m hm using fun i : Fin L.dim ↦ surjective_dualEnum K (L.coordChar i)
  let N : ℕ := (Finset.univ.sup m) + 1
  let idx : Fin L.dim → Fin N := fun i ↦
    ⟨m i, Nat.lt_succ_of_le (Finset.le_sup (f := m) (Finset.mem_univ i))⟩
  refine ⟨N, idx, LinearMap.ext fun F ↦ ext fun k ↦ ?_⟩
  dsimp only [LinearMap.comp_apply, stepMap_apply, ContinuousLinearMap.coe_coe, TorusHom.pullFun]
  let z : Fin N → ℝ := torusLift ((enumTorusHom K N).proj k)
  have hmkN : (enumTorusHom K N).proj k = Multiplicative.ofAdd (fun j ↦ (z j : UnitAddCircle)) :=
    (mk_torusLift _).symm
  have hmkL : L.proj k = Multiplicative.ofAdd (fun i ↦ (z (idx i) : UnitAddCircle)) := by
    apply Multiplicative.toAdd.injective
    ext i
    have hcoord := congrArg (fun t ↦ (Multiplicative.toAdd t) (idx i)) hmkN
    have hchar : dualEnum K (m i) k = L.coordChar i k := congrArg (fun χ ↦ χ k) (hm i)
    have hval : (Multiplicative.toAdd ((enumTorusHom K N).proj k)) (idx i) =
        (Multiplicative.toAdd (L.proj k)) i := by
      change Multiplicative.toAdd (circleMulEquivUnitAddCircle (dualEnum K (m i) k)) = _
      rw [hchar]
      change Multiplicative.toAdd (circleMulEquivUnitAddCircle
        (AddCircle.toCircle ((Multiplicative.toAdd (L.proj k)) i))) = _
      rw [circleMulEquivUnitAddCircle_toCircle, toAdd_ofAdd]
    rw [hval] at hcoord
    exact hcoord
  let G : SmoothTorusFin N Unit :=
    SmoothTorusFin.pullbackAffineCLM (finIndexProjCLM idx) (finIndexProjCLM_maps_int idx) 0 id F
  change F.evalTorus (L.proj k, ()) = G.evalTorus ((enumTorusHom K N).proj k, ())
  rw [hmkN, hmkL, SmoothTorusFin.evalTorus_mk, SmoothTorusFin.evalTorus_mk]
  simp [G, finIndexProjCLM]

/-- For compact second-countable `K`, the topology of `SchwartzBruhatCompact K` coincides with
the countable locally convex inductive limit over the Fréchet spaces
`SmoothTorusFin N Unit` along `enumTorusHom K N`. -/
theorem eq_countable_finalTopology :
    (instTopologicalSpace (K := K)) =
      TauCeti.finalLocallyConvexTopology
        (fun N : ℕ ↦ (stepMap (enumTorusHom K N)).restrictScalars ℝ) := by
  classical
  refine TauCeti.FinalLocallyConvexTopology.eq_of_sum_factor _ _ ?_ ?_
  · intro L
    obtain ⟨N, idx, hfac⟩ := exists_factor_enumTorusHom K L
    let a : ∀ n : ℕ, SmoothTorusFin L.dim Unit →ₗ[ℝ] SmoothTorusFin n Unit := fun n ↦
      if h : n = N then
        h ▸ (SmoothTorusFin.pullbackAffineCLM (finIndexProjCLM idx)
          (finIndexProjCLM_maps_int idx) 0 id).toLinearMap.restrictScalars ℝ
      else 0
    refine ⟨{N}, a, fun j hj ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton] at hj
      subst hj
      simp only [a, ↓reduceDIte]
      exact (SmoothTorusFin.pullbackAffineCLM (finIndexProjCLM idx)
        (finIndexProjCLM_maps_int idx) 0 id).continuous
    · rw [Finset.sum_singleton]
      simp only [a, ↓reduceDIte]
      ext F k
      exact congrArg (fun φ ↦ (φ F).toFun k) hfac.symm
  · intro N
    let L₀ : TorusHom K := enumTorusHom K N
    let a : ∀ L : TorusHom K, SmoothTorusFin N Unit →ₗ[ℝ] SmoothTorusFin L.dim Unit := fun L ↦
      if h : L = L₀ then h ▸ LinearMap.id else 0
    refine ⟨{L₀}, a, fun L hL ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton] at hL; subst hL
      simp only [a, ↓reduceDIte]
      exact continuous_id
    · rw [Finset.sum_singleton]
      simp only [a, ↓reduceDIte]
      rfl

/-- `SchwartzBruhatCompact K` is a De Wilde webbed space whenever `K` is compact and
second-countable. -/
theorem webbedSpace_of_secondCountable : WebbedSpace ℂ (SchwartzBruhatCompact K) := by
  refine WebbedSpace.of_iUnion_range_eq_univ (fun N : ℕ ↦ stepCLM (enumTorusHom K N)) ?_
  ext f
  refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  obtain ⟨L, F, hF⟩ := f.exists_factor'
  obtain ⟨N, idx, hfac⟩ := exists_factor_enumTorusHom K L
  refine Set.mem_iUnion.mpr ⟨N, SmoothTorusFin.pullbackAffineCLM (finIndexProjCLM idx)
    (finIndexProjCLM_maps_int idx) 0 id F, ?_⟩
  have h1 := congrArg (fun φ ↦ φ F) hfac
  ext k
  exact (congrArg (fun g : SchwartzBruhatCompact K ↦ g.toFun k) h1.symm).trans (hF k).symm

end SecondCountable

/-! ### Concrete Lie specialization: $\mathcal{S}(\mathbb{S}^1) \simeq_L C^\infty(\mathbb{T}^1)$ -/

/-- Canonical continuous linear equivalence
$\mathcal{S}(\mathbb{S}^1) \simeq_L C^\infty(\mathbb{T}^1)$. -/
def schwartzBruhatCircleEquiv :
    SchwartzBruhatCompact Circle ≃L[ℂ] SmoothTorusFin 1 Unit := by
  let L₁ : TorusHom Circle := TorusHom.ofChar (ContinuousMonoidHom.id Circle)
  have hfactor : ∀ L : TorusHom Circle, ∃ A : (Fin 1 → ℝ) →L[ℝ] (Fin L.dim → ℝ),
      (∀ k : Fin 1 → ℤ, ∃ k' : Fin L.dim → ℤ, A (fun i ↦ (k i : ℝ)) = fun j ↦ (k' j : ℝ)) ∧
      ∀ (F : SmoothTorusFin L.dim Unit) (t : Fin 1 → ℝ),
        L.pullFun F (AddCircle.toCircle (t 0 : UnitAddCircle)) = F.toFun (A t) () := by
    intro L
    choose m hm using fun j : Fin L.dim ↦ (L.coordChar j).existsUnique_circle_eq_zpow.exists
    let A : (Fin 1 → ℝ) →L[ℝ] (Fin L.dim → ℝ) :=
      { toFun := fun t j ↦ (m j : ℝ) * t 0
        map_add' := fun _ _ ↦ funext fun j ↦ by simp [mul_add]
        map_smul' := fun c t ↦ funext fun j ↦ by simp [smul_eq_mul]; ring
        cont := continuous_pi fun j ↦ continuous_const.mul (continuous_apply 0) }
    refine ⟨A, fun k ↦ ⟨fun j ↦ m j * k 0, funext fun j ↦ by simp [A]⟩, fun F t ↦ ?_⟩
    rw [TorusHom.pullFun]
    have hproj : L.proj (AddCircle.toCircle (t 0 : UnitAddCircle)) =
        Multiplicative.ofAdd (fun j ↦ (A t j : UnitAddCircle)) := by
      apply Multiplicative.toAdd.injective
      ext j
      have h1 := hm j (AddCircle.toCircle (t 0 : UnitAddCircle))
      have h2 : AddCircle.toCircle ((Multiplicative.toAdd
          (L.proj (AddCircle.toCircle (t 0 : UnitAddCircle)))) j) =
          AddCircle.toCircle (A t j : UnitAddCircle) := by
        change L.coordChar j (AddCircle.toCircle (t 0 : UnitAddCircle)) = _
        rw [h1, ← AddCircle.toCircle_zsmul, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
        rfl
      have h3 : (Multiplicative.toAdd (L.proj (AddCircle.toCircle (t 0 : UnitAddCircle)))) j =
          (A t j : UnitAddCircle) :=
        (AddCircle.homeomorphCircle one_ne_zero).injective (by
          simpa only [AddCircle.homeomorphCircle_apply] using h2)
      simpa only [toAdd_ofAdd] using h3
    rw [hproj, SmoothTorusFin.evalTorus_mk]
  let toSmoothLM : SchwartzBruhatCompact Circle →ₗ[ℂ] SmoothTorusFin 1 Unit :=
    { toFun := fun f ↦
        { toFun := fun t _ ↦ f.toFun (AddCircle.toCircle (t 0 : UnitAddCircle))
          periodic' := fun t k _ ↦ by
            have hmk : ((t 0 + (k 0 : ℝ) : ℝ) : UnitAddCircle) = (t 0 : UnitAddCircle) :=
              QuotientAddGroup.eq.mpr ⟨-k 0, by simp⟩
            exact congrArg (fun x ↦ f.toFun (AddCircle.toCircle x)) hmk
          smooth' := fun _ ↦ by
            obtain ⟨L, F, hF⟩ := f.exists_factor'
            obtain ⟨A, _, hA⟩ := hfactor L
            have heq : (fun t : Fin 1 → ℝ ↦ f.toFun (AddCircle.toCircle (t 0 : UnitAddCircle))) =
                fun t ↦ F.slice () (A t) := funext fun t ↦ by
              rw [hF, hA F t]
            rw [heq]
            exact (F.smooth' ()).comp A.contDiff }
      map_add' := fun _ _ ↦ SmoothTorusFin.ext fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ SmoothTorusFin.ext fun _ _ ↦ rfl }
  have hcont : Continuous toSmoothLM :=
    (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun L : TorusHom Circle ↦ (stepMap L).restrictScalars ℝ) toSmoothLM).mpr fun L ↦ by
      obtain ⟨A, hA_int, hA⟩ := hfactor L
      have hEq : (toSmoothLM ∘ fun F : SmoothTorusFin L.dim Unit ↦ stepMap L F) =
          SmoothTorusFin.pullbackAffineCLM A hA_int 0 id := funext fun F ↦
        SmoothTorusFin.ext fun t u ↦ by
          cases u
          change L.pullFun F (AddCircle.toCircle (t 0 : UnitAddCircle)) = F.toFun (A t + 0) ()
          rw [add_zero]
          exact hA F t
      change Continuous (toSmoothLM ∘ fun F : SmoothTorusFin L.dim Unit ↦ stepMap L F)
      rw [hEq]
      exact (SmoothTorusFin.pullbackAffineCLM A hA_int 0 id).continuous
  let toSmoothCLM : SchwartzBruhatCompact Circle →L[ℂ] SmoothTorusFin 1 Unit := ⟨toSmoothLM, hcont⟩
  refine ContinuousLinearEquiv.equivOfInverse toSmoothCLM (stepCLM L₁) (fun f ↦ ext fun z ↦ ?_)
    (fun F ↦ SmoothTorusFin.ext fun t u ↦ ?_)
  · change (toSmoothCLM f).evalTorus (L₁.proj z, ()) = f.toFun z
    let r : ℝ := ((AddCircle.homeomorphCircle one_ne_zero).symm z).out
    have hzr : AddCircle.toCircle (r : UnitAddCircle) = z := by
      have hr : (r : UnitAddCircle) = (AddCircle.homeomorphCircle one_ne_zero).symm z :=
        QuotientAddGroup.out_eq' _
      rw [hr, ← AddCircle.homeomorphCircle_apply one_ne_zero]
      exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply z
    have hL1 : L₁.proj z = Multiplicative.ofAdd (fun _ : Fin 1 ↦ (r : UnitAddCircle)) := by
      apply Multiplicative.toAdd.injective
      ext _
      rw [← hzr]
      change Multiplicative.toAdd
        (circleMulEquivUnitAddCircle (AddCircle.toCircle (r : UnitAddCircle))) =
        (r : UnitAddCircle)
      rw [circleMulEquivUnitAddCircle_toCircle, toAdd_ofAdd]
    rw [hL1, SmoothTorusFin.evalTorus_mk]
    exact congrArg f.toFun hzr
  · cases u
    change F.evalTorus (L₁.proj (AddCircle.toCircle (t 0 : UnitAddCircle)), ()) = F.toFun t ()
    have hL1 : L₁.proj (AddCircle.toCircle (t 0 : UnitAddCircle)) =
        Multiplicative.ofAdd (fun i : Fin 1 ↦ (t i : UnitAddCircle)) := by
      apply Multiplicative.toAdd.injective
      change (fun i : Fin 1 ↦
          Multiplicative.toAdd (L₁.proj (AddCircle.toCircle (t 0 : UnitAddCircle))) i) =
        (fun i : Fin 1 ↦ (t i : UnitAddCircle))
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      change Multiplicative.toAdd (circleMulEquivUnitAddCircle
        (AddCircle.toCircle (t 0 : UnitAddCircle))) = _
      rw [circleMulEquivUnitAddCircle_toCircle, toAdd_ofAdd]
    rw [hL1, SmoothTorusFin.evalTorus_mk]

/-! ### Concrete non-Lie profinite strict LF specialization on `ℕ → DiscreteZMod2` -/

/-- The `m`-th finite-dimensional cylinder step of
$\mathcal{S}(\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z})$: functions depending only on the first `m`
coordinates. -/
def cantorStep (m : ℕ) : Submodule ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) where
  carrier := {f | ∀ x y : ℕ → DiscreteZMod2, (∀ i < m, x i = y i) → f.toFun x = f.toFun y}
  add_mem' {f g} hf hg x y hxy := by simp [hf x y hxy, hg x y hxy]
  zero_mem' _ _ _ := rfl
  smul_mem' c {f} hf x y hxy := by simp [hf x y hxy]

/-- Every continuous character of `ℕ → DiscreteZMod2` depends on only finitely many coordinates. -/
theorem exists_coord_bound_cantor_char (χ : (ℕ → DiscreteZMod2) →ₜ* Circle) :
    ∃ m : ℕ, ∀ x y : ℕ → DiscreteZMod2, (∀ i < m, x i = y i) → χ x = χ y := by
  let U : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (-1 / 3 : ℝ) (1 / 3)
  have hU_open : IsOpen U :=
    (QuotientAddGroup.isOpenQuotientMap_mk).isOpenMap _ isOpen_Ioo
  have hU0 : (0 : UnitAddCircle) ∈ U := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  let ψ : (ℕ → DiscreteZMod2) →* Multiplicative UnitAddCircle :=
    circleMulEquivUnitAddCircle.toMonoidHom.comp χ.toMonoidHom
  have hψ_cont : Continuous (fun g ↦ Multiplicative.toAdd (ψ g)) :=
    circleMulEquivUnitAddCircle.continuous.comp χ.continuous
  have hpre : (fun g ↦ Multiplicative.toAdd (ψ g)) ⁻¹' U ∈ 𝓝 (1 : ℕ → DiscreteZMod2) :=
    (hU_open.preimage hψ_cont).mem_nhds (by simpa [ψ] using hU0)
  rw [nhds_pi, Filter.mem_pi'] at hpre
  obtain ⟨I, t, ht, hsub⟩ := hpre
  let m : ℕ := (I.sup id) + 1
  let H : AddSubgroup UnitAddCircle :=
    { carrier := {z | ∃ g : ℕ → DiscreteZMod2, (∀ i < m, g i = 1) ∧ Multiplicative.toAdd (ψ g) = z}
      zero_mem' := ⟨1, fun _ _ ↦ rfl, by simp [ψ]⟩
      add_mem' := by
        rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
        exact ⟨g₁ * g₂, fun i hi ↦ by simp [hg₁ i hi, hg₂ i hi], by simp [map_mul]⟩
      neg_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        exact ⟨g⁻¹, fun i hi ↦ by simp [hg i hi], by simp [map_inv]⟩ }
  have hH_sub : (H : Set UnitAddCircle) ⊆ U := by
    rintro _ ⟨g, hg, rfl⟩
    refine hsub (fun i hi ↦ ?_)
    have him : i < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hgi : g i = 1 := hg i him
    rw [hgi]
    exact mem_of_mem_nhds (ht i)
  have hH_bot : H = ⊥ := no_small_subgroups_unitAddCircle H hH_sub
  refine ⟨m, fun x y hxy ↦ ?_⟩
  have hdiv : ∀ i < m, (x * y⁻¹) i = 1 := fun i hi ↦ by
    simp [Pi.mul_apply, hxy i hi]
  have hmem : Multiplicative.toAdd (ψ (x * y⁻¹)) ∈ H := ⟨x * y⁻¹, hdiv, rfl⟩
  rw [hH_bot, AddSubgroup.mem_bot] at hmem
  have hψ1 : ψ (x * y⁻¹) = 1 := hmem
  have hχ1 : χ (x * y⁻¹) = 1 :=
    circleMulEquivUnitAddCircle.injective (hψ1.trans (map_one _).symm)
  have hmul : χ x * (χ y)⁻¹ = 1 := by simpa [map_mul, map_inv] using hχ1
  exact eq_of_mul_inv_eq_one hmul

/-- The `i`-th coordinate parity character `g ↦ (-1)^{g i}` on `ℕ → DiscreteZMod2`. -/
def cantorCoordChar (i : ℕ) : (ℕ → DiscreteZMod2) →ₜ* Circle where
  toFun g := AddCircle.toCircle
    (((ZMod.val (Multiplicative.toAdd (g i)) : ℝ) / 2 : ℝ) : UnitAddCircle)
  map_one' := by
    change AddCircle.toCircle (((ZMod.val (0 : ZMod 2) : ℝ) / 2 : ℝ) : UnitAddCircle) = 1
    simp
  map_mul' x y := by
    rw [← AddCircle.toCircle_add, ← QuotientAddGroup.mk_add]
    congr 1
    rw [QuotientAddGroup.eq_iff_sub_mem]
    have hadd : (Multiplicative.toAdd ((x * y) i) : ZMod 2) =
        Multiplicative.toAdd (x i) + Multiplicative.toAdd (y i) := rfl
    rw [hadd]
    generalize Multiplicative.toAdd (x i) = a
    generalize Multiplicative.toAdd (y i) = b
    fin_cases a <;> fin_cases b
    · refine ⟨0, ?_⟩
      change ((0 : ℤ) • (1 : ℝ)) =
        ((ZMod.val ((0 : ZMod 2) + 0) : ℝ) / 2) -
          (((ZMod.val (0 : ZMod 2) : ℝ) / 2) + ((ZMod.val (0 : ZMod 2) : ℝ) / 2))
      rw [add_zero, ZMod.val_zero]; norm_num
    · refine ⟨0, ?_⟩
      change ((0 : ℤ) • (1 : ℝ)) =
        ((ZMod.val ((0 : ZMod 2) + 1) : ℝ) / 2) -
          (((ZMod.val (0 : ZMod 2) : ℝ) / 2) + ((ZMod.val (1 : ZMod 2) : ℝ) / 2))
      rw [zero_add, ZMod.val_zero, ZMod.val_one]; norm_num
    · refine ⟨0, ?_⟩
      change ((0 : ℤ) • (1 : ℝ)) =
        ((ZMod.val ((1 : ZMod 2) + 0) : ℝ) / 2) -
          (((ZMod.val (1 : ZMod 2) : ℝ) / 2) + ((ZMod.val (0 : ZMod 2) : ℝ) / 2))
      rw [add_zero, ZMod.val_zero, ZMod.val_one]; norm_num
    · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      refine ⟨-1, ?_⟩
      change ((-1 : ℤ) • (1 : ℝ)) =
        ((ZMod.val ((1 : ZMod 2) + 1) : ℝ) / 2) -
          (((ZMod.val (1 : ZMod 2) : ℝ) / 2) + ((ZMod.val (1 : ZMod 2) : ℝ) / 2))
      rw [h11, ZMod.val_zero, ZMod.val_one]
      norm_num
  continuous_toFun := by
    let φ : DiscreteZMod2 → Circle := fun g ↦
      AddCircle.toCircle (((ZMod.val (Multiplicative.toAdd g) : ℝ) / 2 : ℝ) : UnitAddCircle)
    exact (continuous_of_discreteTopology (f := φ)).comp (continuous_apply i)

/-- Explicit smooth function on $\mathbb{T}^1$ evaluating to `exp (2π i z)` on `Fin 1 → ℝ`. -/
def expCharSmooth1D : SmoothTorusFin 1 Unit where
  toFun z _ := Complex.exp ((2 * Real.pi * z 0 : ℝ) * Complex.I)
  periodic' z k _ := by
    have hadd : ((2 * Real.pi * (z 0 + (k 0 : ℝ)) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * z 0 : ℝ) : ℂ) * Complex.I + (k 0 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  smooth' _ := Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)))).mul contDiff_const)

/-- The `m`-th coordinate parity function `g ↦ (-1)^{g m}` as an element of
`SchwartzBruhatCompact (ℕ → DiscreteZMod2)`. -/
def cantorCoordFun (m : ℕ) : SchwartzBruhatCompact (ℕ → DiscreteZMod2) :=
  ofSmooth (TorusHom.ofChar (cantorCoordChar m)) expCharSmooth1D

theorem cantorCoordFun_eval (m : ℕ) (g : ℕ → DiscreteZMod2) :
    (cantorCoordFun m).toFun g = (cantorCoordChar m g : ℂ) := by
  change expCharSmooth1D.evalTorus ((TorusHom.ofChar (cantorCoordChar m)).proj g, ()) = _
  let t : UnitAddCircle := ((ZMod.val (Multiplicative.toAdd (g m)) : ℝ) / 2 : ℝ)
  have hproj : (TorusHom.ofChar (cantorCoordChar m)).proj g =
      Multiplicative.ofAdd (fun _ : Fin 1 ↦ t) := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    congr 1; ext _
    change Multiplicative.toAdd (circleMulEquivUnitAddCircle (AddCircle.toCircle t)) = t
    rw [circleMulEquivUnitAddCircle_toCircle, toAdd_ofAdd]
  rw [hproj]
  change expCharSmooth1D.evalTorus (Multiplicative.ofAdd (fun _ : Fin 1 ↦
    (((ZMod.val (Multiplicative.toAdd (g m)) : ℝ) / 2 : ℝ) : UnitAddCircle)), ()) = _
  rw [SmoothTorusFin.evalTorus_mk]
  have htc := fourier_coe_apply (T := (1 : ℝ)) (n := 1)
    (x := (ZMod.val (Multiplicative.toAdd (g m)) : ℝ) / 2)
  rw [fourier_one] at htc
  change Complex.exp _ = (AddCircle.toCircle _ : ℂ)
  rw [htc]
  congr 1; push_cast; ring

theorem cantorStep_strictMono (m : ℕ) : cantorStep m < cantorStep (m + 1) := by
  refine lt_of_le_of_ne (fun f hf x y hxy ↦ hf x y fun i hi ↦ hxy i (Nat.lt_succ_of_lt hi)) ?_
  intro hEq
  have hmem1 : cantorCoordFun m ∈ cantorStep (m + 1) := fun x y hxy ↦ by
    rw [cantorCoordFun_eval, cantorCoordFun_eval]
    congr 1
    change AddCircle.toCircle
      (((ZMod.val (Multiplicative.toAdd (x m)) : ℝ) / 2 : ℝ) : UnitAddCircle) =
      AddCircle.toCircle (((ZMod.val (Multiplicative.toAdd (y m)) : ℝ) / 2 : ℝ) : UnitAddCircle)
    rw [hxy m (Nat.lt_succ_self m)]
  have hmem0 : cantorCoordFun m ∈ cantorStep m := hEq ▸ hmem1
  let x₀ : ℕ → DiscreteZMod2 := 1
  let y₀ : ℕ → DiscreteZMod2 := fun i ↦ if i = m then Multiplicative.ofAdd (1 : ZMod 2) else 1
  have heq_val := hmem0 x₀ y₀ fun i hi ↦ by simp [x₀, y₀, hi.ne]
  rw [cantorCoordFun_eval, cantorCoordFun_eval] at heq_val
  have hx : (cantorCoordChar m x₀ : ℂ) = 1 := by simp [x₀]
  have hy : (cantorCoordChar m y₀ : ℂ) = -1 := by
    have htc := fourier_coe_apply (T := (1 : ℝ)) (n := 1) (x := (1 : ℝ) / 2)
    rw [fourier_one] at htc
    have hval : (cantorCoordChar m y₀ : ℂ) =
        (AddCircle.toCircle (((1 : ℝ) / 2 : ℝ) : UnitAddCircle) : ℂ) := by
      change (AddCircle.toCircle (((ZMod.val (Multiplicative.toAdd (y₀ m)) : ℝ) / 2 : ℝ) :
        UnitAddCircle) : ℂ) = _
      have hy0m : Multiplicative.toAdd (y₀ m) = (1 : ZMod 2) := by simp [y₀]
      rw [hy0m, ZMod.val_one]
      norm_num
    rw [hval, htc]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (((1 : ℝ) / 2 : ℝ) : ℂ) /
        ((1 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_pi_mul_I]
  rw [hx, hy] at heq_val
  norm_num at heq_val

/-- Every element of `SchwartzBruhatCompact (ℕ → DiscreteZMod2)` lies in some `cantorStep m`. -/
theorem iUnion_cantorStep :
    (⋃ m : ℕ, (cantorStep m : Set (SchwartzBruhatCompact (ℕ → DiscreteZMod2)))) = Set.univ := by
  ext f
  refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  obtain ⟨L, F, hF⟩ := f.exists_factor'
  choose M hM using fun i : Fin L.dim ↦ exists_coord_bound_cantor_char (L.coordChar i)
  let m : ℕ := Finset.univ.sup M
  refine Set.mem_iUnion.mpr ⟨m, fun x y hxy ↦ ?_⟩
  rw [hF x, hF y, TorusHom.pullFun, TorusHom.pullFun]
  have hproj : L.proj x = L.proj y := by
    apply Multiplicative.toAdd.injective
    ext i
    have hMi : M i ≤ m := Finset.le_sup (f := M) (Finset.mem_univ i)
    have hc : AddCircle.toCircle ((Multiplicative.toAdd (L.proj x)) i) =
        AddCircle.toCircle ((Multiplicative.toAdd (L.proj y)) i) :=
      hM i x y fun j hj ↦ hxy j (lt_of_lt_of_le hj hMi)
    exact (AddCircle.homeomorphCircle one_ne_zero).injective (by
      simpa only [AddCircle.homeomorphCircle_apply] using hc)
  rw [hproj]

/-- Linear restriction map `cantorStep m →ₗ[ℂ] ((Fin m → DiscreteZMod2) → ℂ)`. -/
def cantorStepEvalLM (m : ℕ) :
    cantorStep m →ₗ[ℂ] ((Fin m → DiscreteZMod2) → ℂ) where
  toFun f v := f.1.toFun fun i ↦ if h : i < m then v ⟨i, h⟩ else 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective_cantorStepEvalLM (m : ℕ) : Function.Injective (cantorStepEvalLM m) := by
  intro f g hfg
  apply Subtype.ext; apply ext; intro x
  let v : Fin m → DiscreteZMod2 := fun i ↦ x i.1
  have h1 := congrFun hfg v
  have hx : ∀ i < m, x i = (if h : i < m then v ⟨i, h⟩ else 1) := fun i hi ↦ by simp [v, hi]
  rw [f.2 x _ hx, g.2 x _ hx]
  exact h1

/-- Each `cantorStep m` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_cantorStep (m : ℕ) : FiniteDimensional ℂ (cantorStep m) :=
  FiniteDimensional.of_injective (cantorStepEvalLM m) (injective_cantorStepEvalLM m)

/-- Uniform structure on `cantorStep m` pulled back from the finite-dimensional Banach space
`(Fin m → DiscreteZMod2) → ℂ`. -/
@[instance_reducible]
def cantorStepUniform (m : ℕ) : UniformSpace (cantorStep m) :=
  UniformSpace.comap (cantorStepEvalLM m) inferInstance

/-- Each `cantorStep m` is closed in `SchwartzBruhatCompact (ℕ → DiscreteZMod2)`. -/
theorem isClosed_cantorStep (m : ℕ) :
    IsClosed (cantorStep m : Set (SchwartzBruhatCompact (ℕ → DiscreteZMod2))) := by
  have hEq : (cantorStep m : Set (SchwartzBruhatCompact (ℕ → DiscreteZMod2))) =
      ⋂ (x : ℕ → DiscreteZMod2) (y : ℕ → DiscreteZMod2) (_ : ∀ i < m, x i = y i),
        {f | f.toFun x = f.toFun y} := by
    ext f; simp [cantorStep]
  rw [hEq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_eval x) (continuous_eval y)

private theorem cantorStep_withSeminorms (m : ℕ) :
    let _ : TopologicalSpace (cantorStep m) := (cantorStepUniform m).toTopologicalSpace
    WithSeminorms (fun _ : Unit ↦
      (normSeminorm ℂ ((Fin m → DiscreteZMod2) → ℂ)).comp (cantorStepEvalLM m)) := by
  let _ : UniformSpace (cantorStep m) := cantorStepUniform m
  let _ : TopologicalSpace (cantorStep m) := (cantorStepUniform m).toTopologicalSpace
  have hUAG : IsUniformAddGroup (cantorStep m) :=
    IsUniformAddGroup.comap (cantorStepEvalLM m).toAddMonoidHom
  have _ : IsTopologicalAddGroup (cantorStep m) := hUAG.isTopologicalAddGroup
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  have h0 : cantorStepEvalLM m 0 = 0 := map_zero _
  have hnhds : 𝓝 (0 : cantorStep m) =
      Filter.comap (cantorStepEvalLM m) (𝓝 (0 : (Fin m → DiscreteZMod2) → ℂ)) := by
    rw [← h0]; exact nhds_induced _ 0
  have hnorm := (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp
    (norm_withSeminorms ℂ ((Fin m → DiscreteZMod2) → ℂ))
  rw [hnhds, hnorm, iInf_const, iInf_const, Filter.comap_comap]
  rfl

private theorem cantorStep_t2Space (m : ℕ) :
    @T2Space (cantorStep m) (cantorStepUniform m).toTopologicalSpace := by
  let _ : TopologicalSpace (cantorStep m) := (cantorStepUniform m).toTopologicalSpace
  refine ⟨fun f g hfg ↦ ?_⟩
  obtain ⟨U, V, hU, hV, hfU, hgV, hdisj⟩ := t2_separation ((injective_cantorStepEvalLM m).ne hfg)
  exact ⟨_, _, hU.preimage continuous_induced_dom, hV.preimage continuous_induced_dom,
    hfU, hgV, hdisj.preimage _⟩

private theorem cantorStep_completeSpace (m : ℕ) :
    @CompleteSpace (cantorStep m) (cantorStepUniform m) := by
  let _ : UniformSpace (cantorStep m) := cantorStepUniform m
  let _ : TopologicalSpace (cantorStep m) := (cantorStepUniform m).toTopologicalSpace
  refine ⟨fun {l} hl ↦ ?_⟩
  have huni : IsUniformInducing (cantorStepEvalLM m) := ⟨rfl⟩
  obtain ⟨y, hy⟩ := CompleteSpace.complete (hl.map huni.uniformContinuous)
  have hclosed : IsClosed
      (LinearMap.range (cantorStepEvalLM m) : Set ((Fin m → DiscreteZMod2) → ℂ)) :=
    have _ : FiniteDimensional ℂ (cantorStep m) := finiteDimensional_cantorStep m
    have _ : FiniteDimensional ℂ (LinearMap.range (cantorStepEvalLM m)) :=
      Module.Finite.range (cantorStepEvalLM m)
    (LinearMap.range (cantorStepEvalLM m)).isClosed_of_finiteDimensional
  have hy_mem : y ∈ (LinearMap.range (cantorStepEvalLM m) : Set ((Fin m → DiscreteZMod2) → ℂ)) := by
    have _ := hl.1
    exact hclosed.mem_of_tendsto hy (Eventually.of_forall fun f ↦ ⟨f, rfl⟩)
  obtain ⟨f₀, hf₀⟩ := hy_mem
  refine ⟨f₀, huni.isInducing.tendsto_nhds_iff.2 ?_⟩
  rw [hf₀]
  exact hy

/-- The canonical strict LF defining sequence on
`SchwartzBruhatCompact (ℕ → DiscreteZMod2)`. -/
def cantorStrictLFSequence :
    StrictLFSequence ℂ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) where
  step := cantorStep
  stepUniform := cantorStepUniform
  stepFrechet m := by
    let _ : UniformSpace (cantorStep m) := cantorStepUniform m
    let _ : TopologicalSpace (cantorStep m) := (cantorStepUniform m).toTopologicalSpace
    have hUAG : IsUniformAddGroup (cantorStep m) :=
      IsUniformAddGroup.comap (cantorStepEvalLM m).toAddMonoidHom
    have _ : IsTopologicalAddGroup (cantorStep m) := hUAG.isTopologicalAddGroup
    have hp := cantorStep_withSeminorms m
    have _ : ContinuousSMul ℂ (cantorStep m) := hp.continuousSMul
    have _ : FirstCountableTopology (cantorStep m) := hp.firstCountableTopology
    have _ : T2Space (cantorStep m) := cantorStep_t2Space m
    have _ : CompleteSpace (cantorStep m) := cantorStep_completeSpace m
    exact IsFrechetSpace.of_withSeminorms hp
  mono _ _ hmn f hf x y hxy := hf x y fun i hi ↦ hxy i (lt_of_lt_of_le hi hmn)
  strictMono := cantorStep_strictMono
  iUnion_eq := iUnion_cantorStep
  isEmbedding_step m := by
    let _ : TopologicalSpace (cantorStep m) := (cantorStepUniform m).toTopologicalSpace
    let _ : TopologicalSpace (cantorStep (m + 1)) := (cantorStepUniform (m + 1)).toTopologicalSpace
    have h1 : Topology.IsInducing (cantorStepEvalLM m) := ⟨rfl⟩
    have h2 : Topology.IsInducing (cantorStepEvalLM (m + 1)) := ⟨rfl⟩
    have hle : cantorStep m ≤ cantorStep (m + 1) := fun f hf x y hxy ↦
      hf x y fun i hi ↦ hxy i (Nat.lt_succ_of_lt hi)
    let res : ((Fin (m + 1) → DiscreteZMod2) → ℂ) → ((Fin m → DiscreteZMod2) → ℂ) :=
      fun F v ↦ F fun i ↦ if h : i.1 < m then v ⟨i.1, h⟩ else 1
    let lift : ((Fin m → DiscreteZMod2) → ℂ) → ((Fin (m + 1) → DiscreteZMod2) → ℂ) :=
      fun F v ↦ F fun i ↦ v ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    have hcomp_lift :
        cantorStepEvalLM (m + 1) ∘ Submodule.inclusion hle = lift ∘ cantorStepEvalLM m :=
      funext fun f ↦ funext fun v ↦ by
        apply f.2
        intro i hi
        simp [hi, Nat.lt_succ_of_lt hi]
    have hleft_inv : res ∘ lift = id := funext fun F ↦ funext fun v ↦ by
      simp only [Function.comp_apply, res, lift, id_eq]
      congr 1; ext i; simp [i.2]
    have hlift_cont : Continuous lift :=
      continuous_pi fun v ↦ continuous_apply (fun i : Fin m ↦ v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    have hres_cont : Continuous res :=
      continuous_pi fun v ↦ continuous_apply
        (fun i : Fin (m + 1) ↦ if h : i.1 < m then v ⟨i.1, h⟩ else 1)
    have hlift_emb : Topology.IsEmbedding lift :=
      Function.LeftInverse.isEmbedding (congrFun hleft_inv) hres_cont hlift_cont
    have hind : Topology.IsInducing (Submodule.inclusion hle) :=
      ⟨by
        rw [h1.eq_induced, h2.eq_induced, induced_compose, hcomp_lift, ← induced_compose,
          ← hlift_emb.isInducing.eq_induced]⟩
    exact ⟨hind, Submodule.inclusion_injective hle⟩

/-- The strict LF topology of `cantorStrictLFSequence` coincides with the canonical Schwartz–Bruhat
topology on `SchwartzBruhatCompact (ℕ → DiscreteZMod2)`. -/
theorem cantorStrictLFSequence_topology_eq :
    cantorStrictLFSequence.topology =
      (instTopologicalSpace (K := ℕ → DiscreteZMod2)) := by
  apply le_antisymm
  · refine (@TauCeti.FinalLocallyConvexTopology.le_iff ℕ
      (fun m ↦ cantorStrictLFSequence.step m) (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
      _ _ (fun m ↦ (cantorStrictLFSequence.stepUniform m).toTopologicalSpace) _ _
      (fun m ↦ (cantorStrictLFSequence.incl m).restrictScalars ℝ)
      instTopologicalSpace inferInstance inferInstance inferInstance).mpr fun m ↦ ?_
    let _ : UniformSpace (cantorStep m) := cantorStepUniform m
    let _ : TopologicalSpace (cantorStep m) := (cantorStepUniform m).toTopologicalSpace
    have hUAG : IsUniformAddGroup (cantorStep m) :=
      IsUniformAddGroup.comap (cantorStepEvalLM m).toAddMonoidHom
    have _ : IsTopologicalAddGroup (cantorStep m) := hUAG.isTopologicalAddGroup
    have hp := cantorStep_withSeminorms m
    have _ : ContinuousSMul ℂ (cantorStep m) := hp.continuousSMul
    have _ : ContinuousSMul ℝ (cantorStep m) := IsScalarTower.continuousSMul ℂ
    have _ : T2Space (cantorStep m) := cantorStep_t2Space m
    have _ : FiniteDimensional ℂ (cantorStep m) := finiteDimensional_cantorStep m
    exact (cantorStep m).subtype.continuous_of_finiteDimensional
  · let _ : TopologicalSpace (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) :=
      cantorStrictLFSequence.topology
    have _ : IsTopologicalAddGroup (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) := inferInstance
    have _ : ContinuousSMul ℝ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) := inferInstance
    have _ : LocallyConvexSpace ℝ (SchwartzBruhatCompact (ℕ → DiscreteZMod2)) := inferInstance
    dsimp only [instTopologicalSpace]
    rw [TauCeti.FinalLocallyConvexTopology.le_iff]
    intro L
    choose M hM using fun i : Fin L.dim ↦ exists_coord_bound_cantor_char (L.coordChar i)
    let m : ℕ := Finset.univ.sup M
    have hmem : ∀ F : SmoothTorusFin L.dim Unit, stepMap L F ∈ cantorStep m := fun F x y hxy ↦ by
      change L.pullFun F x = L.pullFun F y
      rw [TorusHom.pullFun, TorusHom.pullFun]
      have hproj : L.proj x = L.proj y := by
        apply Multiplicative.toAdd.injective
        ext i
        have hMi : M i ≤ m := Finset.le_sup (f := M) (Finset.mem_univ i)
        have hc : AddCircle.toCircle ((Multiplicative.toAdd (L.proj x)) i) =
            AddCircle.toCircle ((Multiplicative.toAdd (L.proj y)) i) :=
          hM i x y fun j hj ↦ hxy j (lt_of_lt_of_le hj hMi)
        exact (AddCircle.homeomorphCircle one_ne_zero).injective (by
          simpa only [AddCircle.homeomorphCircle_apply] using hc)
      rw [hproj]
    let toStep : SmoothTorusFin L.dim Unit → cantorStep m := fun F ↦ ⟨stepMap L F, hmem F⟩
    have htoStep_cont : @Continuous (SmoothTorusFin L.dim Unit) (cantorStep m)
        inferInstance (cantorStepUniform m).toTopologicalSpace toStep := by
      let _ : TopologicalSpace (cantorStep m) := (cantorStepUniform m).toTopologicalSpace
      rw [continuous_induced_rng]
      refine continuous_pi fun v ↦ ?_
      exact SmoothTorusFin.continuous_evalTorus
        (L.proj (fun i ↦ if h : i < m then v ⟨i, h⟩ else 1), ())
    have hincl_cont : @Continuous (cantorStep m) (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
        (cantorStepUniform m).toTopologicalSpace cantorStrictLFSequence.topology
        (cantorStep m).subtype :=
      @TauCeti.FinalLocallyConvexTopology.continuous ℕ
        (fun k ↦ cantorStrictLFSequence.step k) (SchwartzBruhatCompact (ℕ → DiscreteZMod2))
        _ _ (fun k ↦ (cantorStrictLFSequence.stepUniform k).toTopologicalSpace) _ _
        (fun k ↦ (cantorStrictLFSequence.incl k).restrictScalars ℝ) m
    exact @Continuous.comp _ _ _ inferInstance (cantorStepUniform m).toTopologicalSpace
      cantorStrictLFSequence.topology _ _ hincl_cont htoStep_cont

end SchwartzBruhatCompact

end PeriodicSchauder
