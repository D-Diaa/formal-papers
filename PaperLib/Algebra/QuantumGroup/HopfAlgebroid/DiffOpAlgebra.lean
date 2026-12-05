/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.HopfAlgebroid.ShiftAlgebra
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Weight-Graded Modules and the Difference-Operator $\mathcal{H}$-Algebra $\mathcal{D}_{H, V}$

This module develops Etingof–Varchenko's difference-operator $\mathcal{H}$-algebra
$\mathcal{D}_{H, V}$ associated to a $W$-weight-graded $R$-module $V = \bigoplus_{\omega \in W}
V[\omega]$ and an action $T \colon \mathrm{Multiplicative}\,W \to^* (M \simeq_{\mathrm{Alg}_R} M)$
on a base algebra $M$.

Elements of $\mathcal{D}_{H, V}$ are finite sums of operators $L \cdot T_{-\beta}$ of bidegree
$(\alpha, \beta) \in W \times W$, where $L \colon M \otimes_R V \to_M M \otimes_R V$ is an
$M$-linear map of weight shift $\alpha - \beta$. Over a base field $M$ with nontrivial
$M \otimes_R V$, $\mathcal{D}_{H, V}$ is canonically an $\mathcal{H}$-algebra whose left moment
map acts on $V[\omega]$ by $T_\omega(f)$ and whose right moment map acts by scalar multiplication
by $f$.

## Main declarations

* `HopfAlgebroid.WeightGraded`: an internal $W$-weight-space decomposition
  $V = \bigoplus_{\omega \in W} V[\omega]$ of an $R$-module $V$, together with its trivial
  instance on $R$ and tensor product instance on $V \otimes_R U$.
* `HopfAlgebroid.DiffOpAlgebra`: the difference-operator algebra $\mathcal{D}_{H, V}$ with its
  `Ring`, `Algebra R`, evaluation homomorphism `evalHom : 𝒟_{H, V} →ₐ[R] End_R(M ⊗_R V)`, and
  `HAlgebra` instance over a base field $M$.
* `HopfAlgebroid.DiffOpAlgebra.ofShiftAlgebra`: the canonical $\mathcal{H}$-algebra morphism
  $\mathcal{D} \to_{\mathcal{H}} \mathcal{D}_{H, R}$.
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace HopfAlgebroid

/-! ### Weight-Graded Modules -/

/-- An internal $W$-weight-space decomposition $V = \bigoplus_{\omega \in W} V[\omega]$ of an
$R$-module $V$. -/
class WeightGraded (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (V : Type*) [AddCommGroup V] [Module R V] where
  /-- The weight subspace $V[\omega]$ for $\omega \in W$. -/
  weight : W → Submodule R V
  /-- $V$ is the internal direct sum of its weight subspaces. -/
  isInternal : DirectSum.IsInternal weight

namespace WeightGraded

/-- The canonical decomposition isomorphism $V \simeq_R \bigoplus_{\omega \in W} V[\omega]$. -/
noncomputable def decompose (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (V : Type*) [AddCommGroup V] [Module R V] [WeightGraded R W V] :
    V ≃ₗ[R] ⨁ ω : W, weight (R := R) (W := W) (V := V) ω :=
  (LinearEquiv.ofBijective
    (DirectSum.coeLinearMap (weight (R := R) (W := W) (V := V)))
    (isInternal (R := R) (W := W) (V := V))).symm

section Basic

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V]

@[simp, grind =]
theorem decompose_symm_lof (ω : W) (v : weight (R := R) (W := W) (V := V) ω) :
    (decompose R W V).symm
      (DirectSum.lof R W (fun ω ↦ weight (R := R) (W := W) (V := V) ω) ω v) = (v : V) := by
  change DirectSum.coeLinearMap _ _ = _
  exact DirectSum.coeLinearMap_lof _ ω v

theorem decompose_of_mem {ω : W} {v : V} (hv : v ∈ weight (R := R) (W := W) (V := V) ω) :
    decompose R W V v =
      DirectSum.lof R W (fun ω ↦ weight (R := R) (W := W) (V := V) ω) ω ⟨v, hv⟩ := by
  apply (decompose R W V).symm.injective
  rw [LinearEquiv.symm_apply_apply, decompose_symm_lof]

end Basic

/-- Induction principle for elements of a weight-graded module by homogeneous weight vectors. -/
theorem induction_on (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V]
    {P : V → Prop} (h0 : P 0)
    (hweight : ∀ (ω : W) (v : V), v ∈ weight (R := R) (W := W) (V := V) ω → P v)
    (hadd : ∀ v₁ v₂ : V, P v₁ → P v₂ → P (v₁ + v₂)) (v : V) : P v := by
  have hv : v = (decompose R W V).symm (decompose R W V v) :=
    ((decompose R W V).symm_apply_apply v).symm
  rw [hv]
  induction decompose R W V v using DirectSum.induction_on with
  | zero => rw [map_zero]; exact h0
  | of ω x =>
    have hcoe : (decompose R W V).symm
        (DirectSum.of (fun ω ↦ weight (R := R) (W := W) (V := V) ω) ω x) = (x : V) := by
      change DirectSum.coeLinearMap _ _ = _
      exact DirectSum.coeLinearMap_of _ ω x
    rw [hcoe]
    exact hweight ω x.1 x.2
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy

/-- The trivial weight grading on the base ring `R`, concentrated in weight `0`. -/
def trivialWeight (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (ω : W) : Submodule R R :=
  if ω = 0 then ⊤ else ⊥

instance instTrivial (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W] :
    WeightGraded R W R where
  weight := trivialWeight R W
  isInternal := by
    let decomp : R →ₗ[R] ⨁ ω : W, trivialWeight R W ω :=
      { toFun := fun r ↦ DirectSum.lof R W (fun ω ↦ trivialWeight R W ω) 0
          ⟨r, by simp [trivialWeight]⟩
        map_add' := fun r s ↦ by rw [← map_add]; rfl
        map_smul' := fun r s ↦ by rw [← map_smul]; rfl }
    have hleft : Function.LeftInverse decomp (DirectSum.coeLinearMap (trivialWeight R W)) := by
      intro d
      induction d using DirectSum.induction_on with
      | zero => simp
      | of ω x =>
        rw [DirectSum.coeLinearMap_of]
        by_cases h : ω = 0
        · subst h; rfl
        · have hx0 : x = 0 := by simpa [trivialWeight, h] using x.2
          subst hx0; simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    have hright : Function.RightInverse decomp (DirectSum.coeLinearMap (trivialWeight R W)) := by
      intro r
      exact DirectSum.coeLinearMap_lof (trivialWeight R W) 0 ⟨r, by simp [trivialWeight]⟩
    exact ⟨hleft.injective, hright.surjective⟩

@[simp]
theorem mem_weight_trivial_zero {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] (r : R) : r ∈ weight (R := R) (W := W) (V := R) (0 : W) := by
  change r ∈ trivialWeight R W 0
  simp [trivialWeight]

/-- The weight-$\omega$ subspace of $V \otimes_R U$, spanned by pure tensors $v \otimes u$ with
$v \in V[\omega_1]$, $u \in U[\omega_2]$, and $\omega_1 + \omega_2 = \omega$. -/
def tensorWeight {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
    (V : Type*) [AddCommGroup V] [Module R V] [WeightGraded R W V]
    (U : Type*) [AddCommGroup U] [Module R U] [WeightGraded R W U] (ω : W) :
    Submodule R (V ⊗[R] U) :=
  Submodule.span R
    { x : V ⊗[R] U | ∃ (ω₁ ω₂ : W) (v : V) (u : U),
      ω₁ + ω₂ = ω ∧ v ∈ weight (R := R) (W := W) (V := V) ω₁ ∧
      u ∈ weight (R := R) (W := W) (V := U) ω₂ ∧ x = v ⊗ₜ[R] u }

theorem tmul_mem_tensorWeight {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
    {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V]
    {U : Type*} [AddCommGroup U] [Module R U] [WeightGraded R W U]
    {ω₁ ω₂ : W} {v : V} {u : U}
    (hv : v ∈ weight (R := R) (W := W) (V := V) ω₁)
    (hu : u ∈ weight (R := R) (W := W) (V := U) ω₂) :
    v ⊗ₜ[R] u ∈ tensorWeight (R := R) (W := W) V U (ω₁ + ω₂) :=
  Submodule.subset_span ⟨ω₁, ω₂, v, u, rfl, hv, hu, rfl⟩

private theorem isInternal_tensorWeight {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    [DecidableEq W] {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V]
    {U : Type*} [AddCommGroup U] [Module R U] [WeightGraded R W U] :
    DirectSum.IsInternal (tensorWeight (R := R) (W := W) V U) := by
  let inner (ω₁ : W) (v : weight (R := R) (W := W) (V := V) ω₁) :
      U →ₗ[R] ⨁ ω : W, tensorWeight (R := R) (W := W) V U ω :=
    (DirectSum.toModule R W (⨁ ω : W, tensorWeight (R := R) (W := W) V U ω) fun ω₂ ↦
      { toFun := fun u ↦ DirectSum.lof R W (fun ω ↦ tensorWeight (R := R) (W := W) V U ω)
          (ω₁ + ω₂) ⟨v.1 ⊗ₜ[R] u.1, tmul_mem_tensorWeight v.2 u.2⟩
        map_add' := fun u₁ u₂ ↦ by
          rw [← map_add]; congr 1; apply Subtype.ext; exact TensorProduct.tmul_add _ _ _
        map_smul' := fun r u ↦ by
          rw [← map_smul]; congr 1; apply Subtype.ext
          exact TensorProduct.tmul_smul r _ _ }).comp
      (decompose R W U).toLinearMap
  have hinner : ∀ (ω₁ : W) (v : weight (R := R) (W := W) (V := V) ω₁) {ω₂ : W} {u : U}
      (hu : u ∈ weight (R := R) (W := W) (V := U) ω₂),
      inner ω₁ v u = DirectSum.lof R W (fun ω ↦ tensorWeight (R := R) (W := W) V U ω)
        (ω₁ + ω₂) ⟨v.1 ⊗ₜ[R] u, tmul_mem_tensorWeight v.2 hu⟩ := by
    intro ω₁ v ω₂ u hu
    simp only [inner, LinearMap.comp_apply, LinearEquiv.coe_coe, decompose_of_mem hu,
      DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
  let bilin : V →ₗ[R] U →ₗ[R] ⨁ ω : W, tensorWeight (R := R) (W := W) V U ω :=
    (DirectSum.toModule R W (U →ₗ[R] ⨁ ω : W, tensorWeight (R := R) (W := W) V U ω) fun ω₁ ↦
      { toFun := inner ω₁
        map_add' := fun v₁ v₂ ↦ by
          apply LinearMap.ext; intro u
          refine induction_on R W
            (P := fun u ↦ inner ω₁ (v₁ + v₂) u = inner ω₁ v₁ u + inner ω₁ v₂ u)
            (by simp) ?_ (fun u₁ u₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]; abel) u
          intro ω₂ u hu
          rw [hinner ω₁ (v₁ + v₂) hu, hinner ω₁ v₁ hu, hinner ω₁ v₂ hu, ← map_add]
          congr 1; apply Subtype.ext; exact TensorProduct.add_tmul _ _ _
        map_smul' := fun r v ↦ by
          apply LinearMap.ext; intro u
          refine induction_on R W
            (P := fun u ↦ inner ω₁ (r • v) u = r • inner ω₁ v u)
            (by simp) ?_ (fun u₁ u₂ h₁ h₂ ↦ by simp only [map_add, smul_add, h₁, h₂]) u
          intro ω₂ u hu
          rw [hinner ω₁ (r • v) hu, hinner ω₁ v hu, ← map_smul]
          congr 1 }).comp
      (decompose R W V).toLinearMap
  let decomp : (V ⊗[R] U) →ₗ[R] ⨁ ω : W, tensorWeight (R := R) (W := W) V U ω :=
    TensorProduct.lift bilin
  have hdecomp_tmul : ∀ {ω₁ ω₂ : W} {v : V} {u : U}
      (hv : v ∈ weight (R := R) (W := W) (V := V) ω₁)
      (hu : u ∈ weight (R := R) (W := W) (V := U) ω₂),
      decomp (v ⊗ₜ[R] u) = DirectSum.lof R W (fun ω ↦ tensorWeight (R := R) (W := W) V U ω)
        (ω₁ + ω₂) ⟨v ⊗ₜ[R] u, tmul_mem_tensorWeight hv hu⟩ := by
    intro ω₁ ω₂ v u hv hu
    simp only [decomp, TensorProduct.lift.tmul, bilin, LinearMap.comp_apply, LinearEquiv.coe_coe,
      decompose_of_mem hv, DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
    exact hinner ω₁ ⟨v, hv⟩ hu
  have hleft : Function.LeftInverse decomp
      (DirectSum.coeLinearMap (tensorWeight (R := R) (W := W) V U)) := by
    intro d
    induction d using DirectSum.induction_on with
    | zero => simp
    | of ω x =>
      rcases x with ⟨x, hx⟩
      rw [DirectSum.coeLinearMap_of]
      refine Submodule.span_induction
        (p := fun y hy ↦ decomp y =
          DirectSum.lof R W (fun ω ↦ tensorWeight (R := R) (W := W) V U ω) ω ⟨y, hy⟩)
        ?_ ?_ ?_ ?_ (show x ∈ Submodule.span R _ from hx)
      · rintro _ ⟨ω₁, ω₂, v, u, rfl, hv, hu, rfl⟩
        exact hdecomp_tmul hv hu
      · rw [map_zero]
        exact (map_zero (DirectSum.lof R W (fun ω ↦ tensorWeight (R := R) (W := W) V U ω) ω)).symm
      · intro y₁ y₂ hy₁ hy₂ h₁ h₂
        rw [map_add, h₁, h₂, ← map_add]; rfl
      · intro r y hy h
        rw [map_smul, h, ← map_smul]; rfl
    | add d₁ d₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hright : Function.RightInverse decomp
      (DirectSum.coeLinearMap (tensorWeight (R := R) (W := W) V U)) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul v u =>
      refine induction_on R W
        (P := fun v ↦ DirectSum.coeLinearMap (tensorWeight (R := R) (W := W) V U)
          (decomp (v ⊗ₜ[R] u)) = v ⊗ₜ[R] u)
        (by simp) ?_
        (fun v₁ v₂ h₁ h₂ ↦ by rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]) v
      intro ω₁ v hv
      refine induction_on R W
        (P := fun u ↦ DirectSum.coeLinearMap (tensorWeight (R := R) (W := W) V U)
          (decomp (v ⊗ₜ[R] u)) = v ⊗ₜ[R] u)
        (by simp) ?_
        (fun u₁ u₂ h₁ h₂ ↦ by rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]) u
      intro ω₂ u hu
      rw [hdecomp_tmul hv hu, DirectSum.coeLinearMap_lof]
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  exact ⟨hleft.injective, hright.surjective⟩

instance instTensor {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
    (V : Type*) [AddCommGroup V] [Module R V] [WeightGraded R W V]
    (U : Type*) [AddCommGroup U] [Module R U] [WeightGraded R W U] :
    WeightGraded R W (V ⊗[R] U) where
  weight := tensorWeight V U
  isInternal := by exact isInternal_tensorWeight

end WeightGraded

/-! ### Weight Spaces, Shift Automorphisms, and Weight-Shifting $M$-Endomorphisms on
$M \otimes_R V$ -/

namespace DiffOpAlgebra

/-- The $M$-weight subspace $(M \otimes_R V)[\omega] = M \cdot (1 \otimes V[\omega])$. -/
def weightSpace (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [CommRing M] [Algebra R M]
    (V : Type*) [AddCommGroup V] [Module R V] [WeightGraded R W V] (ω : W) :
    Submodule M (M ⊗[R] V) :=
  Submodule.span M
    { x : M ⊗[R] V | ∃ v : V, v ∈ WeightGraded.weight (R := R) (W := W) (V := V) ω ∧
      x = (1 : M) ⊗ₜ[R] v }

theorem tmul_mem_weightSpace {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
    {M : Type*} [CommRing M] [Algebra R M]
    {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V]
    {ω : W} {v : V} (g : M) (hv : v ∈ WeightGraded.weight (R := R) (W := W) (V := V) ω) :
    g ⊗ₜ[R] v ∈ weightSpace R W M V ω := by
  have h : g ⊗ₜ[R] v = g • ((1 : M) ⊗ₜ[R] v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h]
  exact Submodule.smul_mem _ g (Submodule.subset_span ⟨v, hv, rfl⟩)

/-- The $R$-linear shift automorphism $T_\gamma \otimes \mathrm{id}_V$ on $M \otimes_R V$. -/
noncomputable def shiftMap {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
    {M : Type*} [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (V : Type*) [AddCommGroup V] [Module R V] (γ : W) :
    (M ⊗[R] V) ≃ₗ[R] (M ⊗[R] V) :=
  TensorProduct.congr (shift T γ).toLinearEquiv (LinearEquiv.refl R V)

section ShiftMapLemmas

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
  {M : Type*} [CommRing M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {V : Type*} [AddCommGroup V] [Module R V]

@[simp, grind =]
theorem shiftMap_tmul (γ : W) (g : M) (v : V) :
    shiftMap T V γ (g ⊗ₜ[R] v) = shift T γ g ⊗ₜ[R] v := rfl

theorem shiftMap_smul (γ : W) (f : M) (x : M ⊗[R] V) :
    shiftMap T V γ (f • x) = shift T γ f • shiftMap T V γ x := by
  induction x using TensorProduct.inductionOn with
  | tmul g v =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, shiftMap_tmul, map_mul, shiftMap_tmul,
      TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

@[simp, grind =]
theorem shiftMap_zero (x : M ⊗[R] V) : shiftMap T V 0 x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul g v => simp
  | add x y hx hy => rw [map_add, hx, hy]

theorem shiftMap_add (γ₁ γ₂ : W) (x : M ⊗[R] V) :
    shiftMap T V (γ₁ + γ₂) x = shiftMap T V γ₁ (shiftMap T V γ₂ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul g v => simp [shift_add]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem shiftMap_mem_weightSpace [DecidableEq W] [WeightGraded R W V] (γ ω : W) {x : M ⊗[R] V}
    (hx : x ∈ weightSpace R W M V ω) :
    shiftMap T V γ x ∈ weightSpace R W M V ω := by
  refine Submodule.span_induction
    (p := fun y _ ↦ shiftMap T V γ y ∈ weightSpace R W M V ω) ?_ ?_ ?_ ?_
    (show x ∈ Submodule.span M _ from hx)
  · rintro _ ⟨v, hv, rfl⟩
    rw [shiftMap_tmul, map_one]
    exact tmul_mem_weightSpace 1 hv
  · rw [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro f y _ hy; rw [shiftMap_smul]; exact Submodule.smul_mem _ _ hy

end ShiftMapLemmas

/-- An $M$-linear endomorphism of $M \otimes_R V$ of weight shift $\delta \in W$. -/
@[ext]
structure HomShift (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [CommRing M] [Algebra R M]
    (V : Type*) [AddCommGroup V] [Module R V] [WeightGraded R W V] (δ : W) where
  /-- The underlying $M$-linear endomorphism of $M \otimes_R V$. -/
  toLinearMap : (M ⊗[R] V) →ₗ[M] (M ⊗[R] V)
  /-- Weight-shifting property: maps $(M \otimes_R V)[\omega]$ into
  $(M \otimes_R V)[\omega + \delta]$. -/
  maps_weight : ∀ (ω : W) (x : M ⊗[R] V),
    x ∈ weightSpace R W M V ω → toLinearMap x ∈ weightSpace R W M V (ω + δ)

namespace HomShift

section ModuleStructure

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [CommRing M] [Algebra R M]
  {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V] {δ : W}

instance : Zero (HomShift R W M V δ) := ⟨⟨0, fun _ _ _ ↦ zero_mem _⟩⟩

instance : Add (HomShift R W M V δ) :=
  ⟨fun L₁ L₂ ↦ ⟨L₁.toLinearMap + L₂.toLinearMap,
    fun ω x hx ↦ add_mem (L₁.maps_weight ω x hx) (L₂.maps_weight ω x hx)⟩⟩

instance : Neg (HomShift R W M V δ) :=
  ⟨fun L ↦ ⟨-L.toLinearMap, fun ω x hx ↦ neg_mem (L.maps_weight ω x hx)⟩⟩

instance : Sub (HomShift R W M V δ) :=
  ⟨fun L₁ L₂ ↦ ⟨L₁.toLinearMap - L₂.toLinearMap,
    fun ω x hx ↦ sub_mem (L₁.maps_weight ω x hx) (L₂.maps_weight ω x hx)⟩⟩

instance : SMul ℕ (HomShift R W M V δ) :=
  ⟨fun n L ↦ ⟨n • L.toLinearMap, fun ω x hx ↦ nsmul_mem (L.maps_weight ω x hx) n⟩⟩

instance : SMul ℤ (HomShift R W M V δ) :=
  ⟨fun n L ↦ ⟨n • L.toLinearMap, fun ω x hx ↦ zsmul_mem (L.maps_weight ω x hx) n⟩⟩

instance : SMul M (HomShift R W M V δ) :=
  ⟨fun f L ↦ ⟨f • L.toLinearMap, fun ω x hx ↦ Submodule.smul_mem _ f (L.maps_weight ω x hx)⟩⟩

instance : SMul R (HomShift R W M V δ) :=
  ⟨fun r L ↦ ⟨algebraMap R M r • L.toLinearMap,
    fun ω x hx ↦ Submodule.smul_mem _ (algebraMap R M r) (L.maps_weight ω x hx)⟩⟩

@[simp, grind =] theorem toLinearMap_zero : (0 : HomShift R W M V δ).toLinearMap = 0 := rfl

@[simp, grind =] theorem toLinearMap_add (L₁ L₂ : HomShift R W M V δ) :
    (L₁ + L₂).toLinearMap = L₁.toLinearMap + L₂.toLinearMap := rfl

@[simp, grind =] theorem toLinearMap_neg (L : HomShift R W M V δ) :
    (-L).toLinearMap = -L.toLinearMap := rfl

@[simp, grind =] theorem toLinearMap_sub (L₁ L₂ : HomShift R W M V δ) :
    (L₁ - L₂).toLinearMap = L₁.toLinearMap - L₂.toLinearMap := rfl

@[simp, grind =] theorem toLinearMap_smul_M (f : M) (L : HomShift R W M V δ) :
    (f • L).toLinearMap = f • L.toLinearMap := rfl

@[simp, grind =] theorem toLinearMap_smul_R (r : R) (L : HomShift R W M V δ) :
    (r • L).toLinearMap = algebraMap R M r • L.toLinearMap := rfl

instance : AddCommGroup (HomShift R W M V δ) where
  add_assoc a b c := by ext x; exact add_assoc _ _ _
  zero_add a := by ext x; exact zero_add _
  add_zero a := by ext x; exact add_zero _
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg _ _
  nsmul n a := n • a
  nsmul_zero a := by ext x; exact zero_nsmul _
  nsmul_succ n a := by ext x; exact succ_nsmul _ _
  zsmul n a := n • a
  zsmul_zero' a := by ext x; exact zero_zsmul _
  zsmul_succ' n a := by
    ext x
    change ((n.succ : ℕ) : ℤ) • a.toLinearMap x = ((n : ℕ) : ℤ) • a.toLinearMap x + a.toLinearMap x
    push_cast; rw [add_smul, one_smul]
  zsmul_neg' n a := by
    ext x
    change Int.negSucc n • a.toLinearMap x = -(((n.succ : ℕ) : ℤ) • a.toLinearMap x)
    rw [Int.negSucc_eq, neg_smul]; rfl
  neg_add_cancel a := by ext x; exact neg_add_cancel _
  add_comm a b := by ext x; exact add_comm _ _

instance : Module M (HomShift R W M V δ) where
  one_smul a := by ext x; exact one_smul M _
  mul_smul f g a := by ext x; exact mul_smul f g _
  smul_zero f := by ext x; exact smul_zero f
  smul_add f a b := by ext x; exact smul_add f _ _
  add_smul f g a := by ext x; exact add_smul f g _
  zero_smul a := by ext x; exact zero_smul M _

instance : Module R (HomShift R W M V δ) where
  one_smul a := by ext x; simp
  mul_smul r s a := by ext x; simp [map_mul, mul_smul]
  smul_zero r := by ext x; simp
  smul_add r a b := by ext x; simp [smul_add]
  add_smul r s a := by ext x; simp [map_add, add_smul]
  zero_smul a := by ext x; simp

/-- Cast a weight-shifting operator along an equality of weight shifts without changing its
underlying linear map. -/
def cast {δ₁ δ₂ : W} (h : δ₁ = δ₂) (L : HomShift R W M V δ₁) : HomShift R W M V δ₂ where
  toLinearMap := L.toLinearMap
  maps_weight ω x hx := h ▸ L.maps_weight ω x hx

@[simp, grind =]
theorem toLinearMap_cast {δ₁ δ₂ : W} (h : δ₁ = δ₂) (L : HomShift R W M V δ₁) :
    (cast h L).toLinearMap = L.toLinearMap := rfl

/-- The identity weight-0 operator on $M \otimes_R V$. -/
def id : HomShift R W M V 0 where
  toLinearMap := LinearMap.id
  maps_weight ω _ hx := by simpa only [LinearMap.id_apply, add_zero] using hx

@[simp, grind =]
theorem toLinearMap_id : (id (R := R) (W := W) (M := M) (V := V)).toLinearMap = LinearMap.id := rfl

/-- Composition of weight-shifting operators adds their weight shifts. -/
def comp {δ₁ δ₂ : W} (L₁ : HomShift R W M V δ₁) (L₂ : HomShift R W M V δ₂) :
    HomShift R W M V (δ₁ + δ₂) where
  toLinearMap := L₁.toLinearMap.comp L₂.toLinearMap
  maps_weight ω x hx := by
    have h2 : L₂.toLinearMap x ∈ weightSpace R W M V (ω + δ₂) := L₂.maps_weight ω x hx
    have h1 : L₁.toLinearMap (L₂.toLinearMap x) ∈ weightSpace R W M V (ω + δ₂ + δ₁) :=
      L₁.maps_weight (ω + δ₂) _ h2
    have hEq : ω + δ₂ + δ₁ = ω + (δ₁ + δ₂) := by abel
    exact hEq ▸ h1

@[simp, grind =]
theorem toLinearMap_comp {δ₁ δ₂ : W} (L₁ : HomShift R W M V δ₁) (L₂ : HomShift R W M V δ₂) :
    (L₁.comp L₂).toLinearMap = L₁.toLinearMap.comp L₂.toLinearMap := rfl

/-- Conjugation of an $M$-linear weight-shifting operator by `shiftMap T γ`. -/
noncomputable def shiftConj (T : Multiplicative W →* (M ≃ₐ[R] M)) (γ : W)
    (L : HomShift R W M V δ) : HomShift R W M V δ where
  toLinearMap :=
    { toFun := fun x ↦ shiftMap T V γ (L.toLinearMap (shiftMap T V (-γ) x))
      map_add' := fun x y ↦ by simp only [map_add]
      map_smul' := fun f x ↦ by
        simp only [RingHom.id_apply, shiftMap_smul, map_smul]
        rw [← shift_add_apply, add_neg_cancel, shift_zero, AlgEquiv.one_apply] }
  maps_weight ω x hx :=
    shiftMap_mem_weightSpace γ (ω + δ)
      (L.maps_weight ω _ (shiftMap_mem_weightSpace (-γ) ω hx))

@[simp, grind =]
theorem shiftConj_apply (T : Multiplicative W →* (M ≃ₐ[R] M)) (γ : W)
    (L : HomShift R W M V δ) (x : M ⊗[R] V) :
    (shiftConj T γ L).toLinearMap x = shiftMap T V γ (L.toLinearMap (shiftMap T V (-γ) x)) := rfl

theorem shiftConj_zero (T : Multiplicative W →* (M ≃ₐ[R] M)) (L : HomShift R W M V δ) :
    shiftConj T 0 L = L := by
  ext x; simp

theorem shiftConj_add (T : Multiplicative W →* (M ≃ₐ[R] M)) (γ₁ γ₂ : W)
    (L : HomShift R W M V δ) :
    shiftConj T (γ₁ + γ₂) L = shiftConj T γ₁ (shiftConj T γ₂ L) := by
  ext x
  simp only [shiftConj_apply]
  rw [shiftMap_add, neg_add, add_comm (-γ₁) (-γ₂), shiftMap_add]

theorem shiftConj_comp (T : Multiplicative W →* (M ≃ₐ[R] M)) (γ : W)
    {δ₁ δ₂ : W} (L₁ : HomShift R W M V δ₁) (L₂ : HomShift R W M V δ₂) :
    shiftConj T γ (L₁.comp L₂) = (shiftConj T γ L₁).comp (shiftConj T γ L₂) := by
  ext x
  simp only [shiftConj_apply, toLinearMap_comp, LinearMap.comp_apply, ← shiftMap_add,
    neg_add_cancel, shiftMap_zero]

theorem shiftConj_id (T : Multiplicative W →* (M ≃ₐ[R] M)) (γ : W) :
    shiftConj T γ (id (R := R) (W := W) (M := M) (V := V)) = id := by
  ext x
  simp only [shiftConj_apply, toLinearMap_id, LinearMap.id_apply, ← shiftMap_add,
    add_neg_cancel, shiftMap_zero]

theorem shiftConj_smul_M (T : Multiplicative W →* (M ≃ₐ[R] M)) (γ : W) (f : M)
    (L : HomShift R W M V δ) :
    shiftConj T γ (f • L) = shift T γ f • shiftConj T γ L := by
  ext x
  simp only [shiftConj_apply, toLinearMap_smul_M, LinearMap.smul_apply, shiftMap_smul]

/-- The left moment-map endomorphism $\mu_l(f)$ acting on $g \otimes v$ ($v \in V[\omega]$) by
$(T_\omega(f) g) \otimes v$. -/
noncomputable def μLEnd (T : Multiplicative W →* (M ≃ₐ[R] M)) (f : M) : HomShift R W M V 0 :=
  let evalV (g : M) : V →ₗ[R] (M ⊗[R] V) :=
    (DirectSum.toModule R W (M ⊗[R] V) fun ω ↦
      { toFun := fun (w : WeightGraded.weight (R := R) (W := W) (V := V) ω) ↦
          (shift T ω f * g) ⊗ₜ[R] w.1
        map_add' := fun w₁ w₂ ↦ TensorProduct.tmul_add _ _ _
        map_smul' := fun r w ↦ TensorProduct.tmul_smul r _ _ }).comp
      (WeightGraded.decompose R W V).toLinearMap
  have hevalV : ∀ (g : M) {ω : W} {v : V},
      v ∈ WeightGraded.weight (R := R) (W := W) (V := V) ω →
      evalV g v = (shift T ω f * g) ⊗ₜ[R] v := by
    intro g ω v hv
    simp only [evalV, LinearMap.comp_apply, LinearEquiv.coe_coe, WeightGraded.decompose_of_mem hv,
      DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
  let toR : (M ⊗[R] V) →ₗ[R] (M ⊗[R] V) :=
    TensorProduct.lift
      (LinearMap.mk₂ R
        (fun g v ↦ evalV g v)
        (fun g₁ g₂ v ↦ by
          refine WeightGraded.induction_on R W
            (P := fun v ↦ evalV (g₁ + g₂) v = evalV g₁ v + evalV g₂ v)
            (by simp) ?_ (fun v₁ v₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]; abel) v
          intro ω v hv
          rw [hevalV _ hv, hevalV _ hv, hevalV _ hv, mul_add, TensorProduct.add_tmul])
        (fun r g v ↦ by
          refine WeightGraded.induction_on R W
            (P := fun v ↦ evalV (r • g) v = r • evalV g v)
            (by simp) ?_ (fun v₁ v₂ h₁ h₂ ↦ by simp only [map_add, smul_add, h₁, h₂]) v
          intro ω v hv
          rw [hevalV _ hv, hevalV _ hv, mul_smul_comm, TensorProduct.smul_tmul'])
        (fun g v₁ v₂ ↦ map_add (evalV g) v₁ v₂)
        (fun r g v ↦ map_smul (evalV g) r v))
  have htmul : ∀ {ω : W} {v : V} (g : M),
      v ∈ WeightGraded.weight (R := R) (W := W) (V := V) ω →
      toR (g ⊗ₜ[R] v) = (shift T ω f * g) ⊗ₜ[R] v := by
    intro ω v g hv
    simp only [toR, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    exact hevalV g hv
  have hsmul : ∀ (h : M) (x : M ⊗[R] V), toR (h • x) = h • toR x := by
    intro h x
    induction x using TensorProduct.inductionOn with
    | tmul g v =>
      refine WeightGraded.induction_on R W
        (P := fun v ↦ toR (h • (g ⊗ₜ[R] v)) = h • toR (g ⊗ₜ[R] v)) (by simp) ?_
        (fun v₁ v₂ h₁ h₂ ↦ by
          rw [TensorProduct.tmul_add, smul_add, map_add, map_add, smul_add, h₁, h₂]) v
      intro ω v hv
      rw [TensorProduct.smul_tmul', smul_eq_mul, htmul _ hv, htmul _ hv,
        TensorProduct.smul_tmul', smul_eq_mul, mul_left_comm]
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  { toLinearMap :=
      { toFun := toR
        map_add' := map_add toR
        map_smul' := hsmul }
    maps_weight := fun ω x hx ↦ by
      refine Submodule.span_induction
        (p := fun y _ ↦ toR y ∈ weightSpace R W M V (ω + 0)) ?_ ?_ ?_ ?_
        (show x ∈ Submodule.span M _ from hx)
      · rintro _ ⟨v, hv, rfl⟩
        rw [add_zero, htmul 1 hv]
        exact tmul_mem_weightSpace _ hv
      · rw [map_zero]; exact zero_mem _
      · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
      · intro h y _ hy; rw [hsmul]; exact Submodule.smul_mem _ h hy }

theorem μLEnd_tmul (T : Multiplicative W →* (M ≃ₐ[R] M)) (f g : M) {ω : W} {v : V}
    (hv : v ∈ WeightGraded.weight (R := R) (W := W) (V := V) ω) :
    (μLEnd (R := R) (W := W) (M := M) (V := V) T f).toLinearMap (g ⊗ₜ[R] v) =
      (shift T ω f * g) ⊗ₜ[R] v := by
  dsimp only [μLEnd]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, WeightGraded.decompose_of_mem hv,
    DirectSum.toModule_lof]

theorem μLEnd_apply_of_mem (T : Multiplicative W →* (M ≃ₐ[R] M)) (f : M) {ω : W}
    {x : M ⊗[R] V} (hx : x ∈ weightSpace R W M V ω) :
    (μLEnd (R := R) (W := W) (M := M) (V := V) T f).toLinearMap x = shift T ω f • x := by
  refine Submodule.span_induction
    (p := fun y _ ↦ (μLEnd (R := R) (W := W) (M := M) (V := V) T f).toLinearMap y =
      shift T ω f • y) ?_ ?_ ?_ ?_ (show x ∈ Submodule.span M _ from hx)
  · rintro _ ⟨v, hv, rfl⟩
    rw [μLEnd_tmul T f 1 hv, TensorProduct.smul_tmul', smul_eq_mul]
  · simp
  · intro x y _ _ hx hy; rw [map_add, smul_add, hx, hy]
  · intro h y _ hy; rw [map_smul, hy, smul_comm]

theorem μLEnd_comm_homShift (T : Multiplicative W →* (M ≃ₐ[R] M)) {α β : W}
    (L : HomShift R W M V (α - β)) (f : M) :
    (μLEnd T f).comp L =
      cast (by abel) (L.comp (shiftConj T (-β) (μLEnd T (shift T α f)))) := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul g v =>
    refine WeightGraded.induction_on R W
      (P := fun v ↦ (μLEnd T f).toLinearMap (L.toLinearMap (g ⊗ₜ[R] v)) =
        L.toLinearMap (shiftMap T V (-β)
          ((μLEnd T (shift T α f)).toLinearMap (shiftMap T V (-(-β)) (g ⊗ₜ[R] v)))))
      (by simp) ?_
      (fun v₁ v₂ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂]) v
    intro ω v hv
    have hLmem : L.toLinearMap (g ⊗ₜ[R] v) ∈ weightSpace R W M V (ω + (α - β)) :=
      L.maps_weight ω _ (tmul_mem_weightSpace g hv)
    rw [μLEnd_apply_of_mem T f hLmem]
    simp only [neg_neg, shiftMap_tmul, μLEnd_tmul T _ _ hv, map_mul, ← shift_add_apply]
    have h1 : -β + (ω + α) = ω + (α - β) := by abel
    have h2 : -β + β = 0 := neg_add_cancel β
    rw [h1, h2, shift_zero, AlgEquiv.one_apply,
      show shift T (ω + (α - β)) f * g = shift T (ω + (α - β)) f • g from rfl,
      ← TensorProduct.smul_tmul', map_smul]
  | add x y hx hy =>
    simp only [toLinearMap_comp, toLinearMap_cast, LinearMap.comp_apply, map_add] at hx hy ⊢
    rw [hx, hy]

end ModuleStructure

end HomShift

end DiffOpAlgebra

/-! ### The Difference-Operator $\mathcal{H}$-Algebra $\mathcal{D}_{H, V}$ -/

/-- The Etingof–Varchenko difference-operator algebra $\mathcal{D}_{H, V}$, consisting of finite
sums of operators $L \cdot T_{-\beta}$ of bidegree $(\alpha, \beta)$ where
$L \in \mathrm{HomShift}(M \otimes_R V, \alpha - \beta)$. -/
@[ext]
structure DiffOpAlgebra (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (V : Type*) [AddCommGroup V] [Module R V] [WeightGraded R W V] where
  /-- The underlying direct sum over `(α, β) : W × W`. -/
  toDirectSum : ⨁ p : W × W, DiffOpAlgebra.HomShift R W M V (p.1 - p.2)

namespace DiffOpAlgebra

section RingStructure

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [CommRing M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V]

instance : Zero (DiffOpAlgebra R W M T V) := ⟨⟨0⟩⟩

noncomputable instance : Add (DiffOpAlgebra R W M T V) :=
  ⟨fun x y ↦ ⟨x.toDirectSum + y.toDirectSum⟩⟩

noncomputable instance : Neg (DiffOpAlgebra R W M T V) := ⟨fun x ↦ ⟨-x.toDirectSum⟩⟩

noncomputable instance : Sub (DiffOpAlgebra R W M T V) :=
  ⟨fun x y ↦ ⟨x.toDirectSum - y.toDirectSum⟩⟩

noncomputable instance : SMul ℕ (DiffOpAlgebra R W M T V) := ⟨fun n x ↦ ⟨n • x.toDirectSum⟩⟩

noncomputable instance : SMul ℤ (DiffOpAlgebra R W M T V) := ⟨fun n x ↦ ⟨n • x.toDirectSum⟩⟩

noncomputable instance : SMul R (DiffOpAlgebra R W M T V) := ⟨fun r x ↦ ⟨r • x.toDirectSum⟩⟩

@[simp, grind =] theorem toDirectSum_zero : (0 : DiffOpAlgebra R W M T V).toDirectSum = 0 := rfl

@[simp, grind =] theorem toDirectSum_add (x y : DiffOpAlgebra R W M T V) :
    (x + y).toDirectSum = x.toDirectSum + y.toDirectSum := rfl

@[simp, grind =] theorem toDirectSum_neg (x : DiffOpAlgebra R W M T V) :
    (-x).toDirectSum = -x.toDirectSum := rfl

@[simp, grind =] theorem toDirectSum_sub (x y : DiffOpAlgebra R W M T V) :
    (x - y).toDirectSum = x.toDirectSum - y.toDirectSum := rfl

@[simp, grind =] theorem toDirectSum_smul (r : R) (x : DiffOpAlgebra R W M T V) :
    (r • x).toDirectSum = r • x.toDirectSum := rfl

noncomputable instance : AddCommGroup (DiffOpAlgebra R W M T V) where
  add_assoc x y z := by apply DiffOpAlgebra.ext; exact add_assoc _ _ _
  zero_add x := by apply DiffOpAlgebra.ext; exact zero_add _
  add_zero x := by apply DiffOpAlgebra.ext; exact add_zero _
  sub_eq_add_neg x y := by apply DiffOpAlgebra.ext; exact sub_eq_add_neg _ _
  nsmul n x := n • x
  nsmul_zero x := by apply DiffOpAlgebra.ext; exact zero_nsmul _
  nsmul_succ n x := by apply DiffOpAlgebra.ext; exact succ_nsmul _ _
  zsmul n x := n • x
  zsmul_zero' x := by apply DiffOpAlgebra.ext; exact zero_zsmul _
  zsmul_succ' n x := by
    apply DiffOpAlgebra.ext
    apply DFinsupp.ext; intro p
    change ((n.succ : ℕ) : ℤ) • x.toDirectSum p =
      ((n : ℕ) : ℤ) • x.toDirectSum p + x.toDirectSum p
    push_cast; rw [add_smul, one_smul]
  zsmul_neg' n x := by
    apply DiffOpAlgebra.ext
    apply DFinsupp.ext; intro p
    change Int.negSucc n • x.toDirectSum p = -(((n.succ : ℕ) : ℤ) • x.toDirectSum p)
    rw [Int.negSucc_eq, neg_smul]; rfl
  neg_add_cancel x := by apply DiffOpAlgebra.ext; exact neg_add_cancel _
  add_comm x y := by apply DiffOpAlgebra.ext; exact add_comm _ _

noncomputable instance : Module R (DiffOpAlgebra R W M T V) where
  one_smul x := by apply DiffOpAlgebra.ext; exact one_smul R _
  mul_smul r s x := by apply DiffOpAlgebra.ext; exact mul_smul r s _
  smul_zero r := by apply DiffOpAlgebra.ext; exact smul_zero r
  smul_add r x y := by apply DiffOpAlgebra.ext; exact smul_add r _ _
  add_smul r s x := by apply DiffOpAlgebra.ext; exact add_smul r s _
  zero_smul x := by apply DiffOpAlgebra.ext; exact zero_smul R _

/-- The elementary difference operator $L \cdot T_{-\beta}$ in bidegree $(\alpha, \beta)$. -/
noncomputable def single (α β : W) (L : HomShift R W M V (α - β)) : DiffOpAlgebra R W M T V :=
  ⟨DirectSum.lof R (W × W) (fun p : W × W ↦ HomShift R W M V (p.1 - p.2)) (α, β) L⟩

/-- Extract the $(\alpha, \beta)$-component of a difference operator. -/
def coeff (X : DiffOpAlgebra R W M T V) (α β : W) : HomShift R W M V (α - β) :=
  X.toDirectSum (α, β)

theorem single_eq_single_of_eq {α₁ β₁ α₂ β₂ : W} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    (L₁ : HomShift R W M V (α₁ - β₁)) (L₂ : HomShift R W M V (α₂ - β₂))
    (hL : L₁.toLinearMap = L₂.toLinearMap) :
    single (T := T) α₁ β₁ L₁ = single (T := T) α₂ β₂ L₂ := by
  subst hα; subst hβ; congr 1; exact HomShift.ext hL

@[simp, grind =]
theorem single_zero (α β : W) :
    single (R := R) (W := W) (M := M) (T := T) (V := V) α β 0 = 0 := by
  apply DiffOpAlgebra.ext; exact map_zero _

@[simp, grind =]
theorem single_add (α β : W) (L₁ L₂ : HomShift R W M V (α - β)) :
    single (T := T) α β (L₁ + L₂) = single α β L₁ + single α β L₂ := by
  apply DiffOpAlgebra.ext; exact map_add _ L₁ L₂

@[simp, grind =]
theorem single_smul (α β : W) (r : R) (L : HomShift R W M V (α - β)) :
    single (T := T) α β (r • L) = r • single α β L := by
  apply DiffOpAlgebra.ext; exact map_smul _ r L

@[simp, grind =]
theorem coeff_single_same (α β : W) (L : HomShift R W M V (α - β)) :
    (single (T := T) α β L).coeff α β = L :=
  DirectSum.of_eq_same (β := fun p : W × W ↦ HomShift R W M V (p.1 - p.2)) (α, β) L

theorem coeff_single_ne {α β α' β' : W} (h : (α', β') ≠ (α, β))
    (L : HomShift R W M V (α - β)) :
    (single (T := T) α β L).coeff α' β' = 0 :=
  DirectSum.of_eq_of_ne (β := fun p : W × W ↦ HomShift R W M V (p.1 - p.2)) (α, β) (α', β') L h

/-- Induction principle on `DiffOpAlgebra R W M T V` via elementary operators `single α β L`. -/
@[elab_as_elim]
theorem induction_on {P : DiffOpAlgebra R W M T V → Prop} (h0 : P 0)
    (hsingle : ∀ (α β : W) (L : HomShift R W M V (α - β)), P (single (T := T) α β L))
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : DiffOpAlgebra R W M T V) : P x := by
  rcases x with ⟨d⟩
  induction d using DirectSum.induction_on with
  | zero => exact h0
  | of p L => exact hsingle p.1 p.2 L
  | add d₁ d₂ h₁ h₂ => exact hadd ⟨d₁⟩ ⟨d₂⟩ h₁ h₂

/-- `R`-bilinear multiplication on `DiffOpAlgebra R W M T V`. -/
noncomputable def mulBilin :
    DiffOpAlgebra R W M T V →ₗ[R] DiffOpAlgebra R W M T V →ₗ[R] DiffOpAlgebra R W M T V :=
  let mulSingle (p₁ : W × W) (L₁ : HomShift R W M V (p₁.1 - p₁.2)) :
      DiffOpAlgebra R W M T V →ₗ[R] DiffOpAlgebra R W M T V :=
    let inner : (⨁ p : W × W, HomShift R W M V (p.1 - p.2)) →ₗ[R]
        DiffOpAlgebra R W M T V :=
      DirectSum.toModule R (W × W) (DiffOpAlgebra R W M T V)
        (fun p₂ ↦
          { toFun := fun L₂ ↦
              single (p₁.1 + p₂.1) (p₁.2 + p₂.2)
                (HomShift.cast (by abel) (L₁.comp (HomShift.shiftConj T (-p₁.2) L₂)))
            map_add' := fun L₂ L₂' ↦ by
              rw [← single_add]; congr 1; ext z; simp [map_add]
            map_smul' := fun r L₂ ↦ by
              rw [← single_smul]; congr 1; ext z
              simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_comp,
                LinearMap.comp_apply, HomShift.shiftConj_apply, HomShift.toLinearMap_smul_R,
                LinearMap.smul_apply, RingHom.id_apply, shiftMap_smul, map_smul,
                AlgEquiv.commutes] })
    { toFun := fun y ↦ inner y.toDirectSum
      map_add' := fun y₁ y₂ ↦ inner.map_add y₁.toDirectSum y₂.toDirectSum
      map_smul' := fun r y ↦ by rw [toDirectSum_smul, inner.map_smul]; rfl }
  have hmulSingle : ∀ (p₁ : W × W) (L₁ : HomShift R W M V (p₁.1 - p₁.2))
      (α₂ β₂ : W) (L₂ : HomShift R W M V (α₂ - β₂)),
      mulSingle p₁ L₁ (single α₂ β₂ L₂) =
        single (p₁.1 + α₂) (p₁.2 + β₂)
          (HomShift.cast (by abel) (L₁.comp (HomShift.shiftConj T (-p₁.2) L₂))) := by
    intro p₁ L₁ α₂ β₂ L₂
    simp only [mulSingle, single, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.toModule_lof]
  let outer : (⨁ p : W × W, HomShift R W M V (p.1 - p.2)) →ₗ[R]
      (DiffOpAlgebra R W M T V →ₗ[R] DiffOpAlgebra R W M T V) :=
    DirectSum.toModule R (W × W) (DiffOpAlgebra R W M T V →ₗ[R] DiffOpAlgebra R W M T V)
      (fun p₁ ↦
        { toFun := mulSingle p₁
          map_add' := fun L₁ L₁' ↦ by
            apply LinearMap.ext; intro y
            induction y using induction_on with
            | h0 => simp
            | hadd y₁ y₂ h₁ h₂ =>
              simp only [LinearMap.add_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
            | hsingle α₂ β₂ L₂ =>
              simp only [LinearMap.add_apply, hmulSingle, ← single_add]
              congr 1
          map_smul' := fun r L₁ ↦ by
            apply LinearMap.ext; intro y
            induction y using induction_on with
            | h0 => simp
            | hadd y₁ y₂ h₁ h₂ =>
              simp only [LinearMap.smul_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
            | hsingle α₂ β₂ L₂ =>
              simp only [LinearMap.smul_apply, RingHom.id_apply, hmulSingle, ← single_smul]
              congr 1 })
  { toFun := fun x ↦ outer x.toDirectSum
    map_add' := fun x₁ x₂ ↦ outer.map_add x₁.toDirectSum x₂.toDirectSum
    map_smul' := fun r x ↦ by rw [toDirectSum_smul, outer.map_smul]; rfl }

noncomputable instance : Mul (DiffOpAlgebra R W M T V) := ⟨fun x y ↦ mulBilin x y⟩

noncomputable instance : One (DiffOpAlgebra R W M T V) :=
  ⟨single 0 0 (HomShift.cast (sub_zero 0).symm HomShift.id)⟩

@[simp, grind =]
theorem one_eq_single :
    (1 : DiffOpAlgebra R W M T V) = single 0 0 (HomShift.cast (sub_zero 0).symm HomShift.id) := rfl

@[simp, grind =]
theorem single_mul_single (α₁ β₁ α₂ β₂ : W)
    (L₁ : HomShift R W M V (α₁ - β₁)) (L₂ : HomShift R W M V (α₂ - β₂)) :
    single (T := T) α₁ β₁ L₁ * single α₂ β₂ L₂ =
      single (α₁ + α₂) (β₁ + β₂)
        (HomShift.cast (by abel) (L₁.comp (HomShift.shiftConj T (-β₁) L₂))) := by
  change mulBilin (single α₁ β₁ L₁) (single α₂ β₂ L₂) = _
  simp only [mulBilin, single, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.toModule_lof]

noncomputable instance : Ring (DiffOpAlgebra R W M T V) where
  left_distrib x y z := map_add (mulBilin x) y z
  right_distrib x y z := by change mulBilin (x + y) z = mulBilin x z + mulBilin y z; simp
  zero_mul x := by change mulBilin 0 x = 0; simp
  mul_zero x := map_zero (mulBilin x)
  mul_assoc x y z := by
    induction x using induction_on with
    | h0 => change mulBilin (mulBilin 0 y) z = mulBilin 0 (mulBilin y z); simp
    | hadd x₁ x₂ h₁ h₂ =>
      change mulBilin (mulBilin (x₁ + x₂) y) z = mulBilin (x₁ + x₂) (mulBilin y z)
      simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂
    | hsingle α₁ β₁ L₁ =>
      induction y using induction_on with
      | h0 => change mulBilin (mulBilin _ 0) z = mulBilin _ (mulBilin 0 z); simp
      | hadd y₁ y₂ h₁ h₂ =>
        change mulBilin (mulBilin _ (y₁ + y₂)) z = mulBilin _ (mulBilin (y₁ + y₂) z)
        simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂
      | hsingle α₂ β₂ L₂ =>
        induction z using induction_on with
        | h0 => change mulBilin (mulBilin _ _) 0 = mulBilin _ (mulBilin _ 0); simp
        | hadd z₁ z₂ h₁ h₂ =>
          change mulBilin (mulBilin _ _) (z₁ + z₂) = mulBilin _ (mulBilin _ (z₁ + z₂))
          simp only [map_add]; exact congrArg₂ (· + ·) h₁ h₂
        | hsingle α₃ β₃ L₃ =>
          simp only [single_mul_single]
          apply single_eq_single_of_eq (add_assoc _ _ _) (add_assoc _ _ _)
          ext w
          simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_comp, LinearMap.comp_apply,
            HomShift.shiftConj_apply, ← shiftMap_add]
          have h1 : -(-β₁) + -(β₁ + β₂) = -β₂ := by abel
          have h2 : -(-β₂) + -(-β₁) = -(-(β₁ + β₂)) := by abel
          rw [h1, h2]
  one_mul x := by
    induction x using induction_on with
    | h0 => change mulBilin 1 0 = 0; simp
    | hadd x₁ x₂ h₁ h₂ =>
      change mulBilin 1 (x₁ + x₂) = x₁ + x₂; rw [map_add]; exact congrArg₂ (· + ·) h₁ h₂
    | hsingle α β L =>
      rw [one_eq_single, single_mul_single]
      apply single_eq_single_of_eq (zero_add α) (zero_add β)
      ext w; simp
  mul_one x := by
    induction x using induction_on with
    | h0 => change mulBilin 0 1 = 0; simp
    | hadd x₁ x₂ h₁ h₂ =>
      change mulBilin (x₁ + x₂) 1 = x₁ + x₂
      simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂
    | hsingle α β L =>
      rw [one_eq_single, single_mul_single]
      apply single_eq_single_of_eq (add_zero α) (add_zero β)
      ext w
      simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_comp, LinearMap.comp_apply,
        HomShift.shiftConj_apply, HomShift.toLinearMap_id, LinearMap.id_apply, ← shiftMap_add]
      have hβ : -β + -(-β) = 0 := by abel
      rw [hβ, shiftMap_zero]

noncomputable instance : Algebra R (DiffOpAlgebra R W M T V) where
  algebraMap :=
    { toFun := fun r ↦ r • (1 : DiffOpAlgebra R W M T V)
      map_one' := one_smul R _
      map_mul' := fun r s ↦ by
        change (r * s) • (1 : DiffOpAlgebra R W M T V) = mulBilin (r • 1) (s • 1)
        rw [map_smul, map_smul, LinearMap.smul_apply,
          show mulBilin (1 : DiffOpAlgebra R W M T V) 1 = 1 from mul_one 1, ← mul_smul, mul_comm]
      map_zero' := zero_smul R _
      map_add' := fun r s ↦ add_smul r s _ }
  commutes' r x := by
    change mulBilin (r • 1) x = mulBilin x (r • 1)
    rw [map_smul, LinearMap.smul_apply, map_smul,
      show mulBilin (1 : DiffOpAlgebra R W M T V) x = x from one_mul x,
      show mulBilin x (1 : DiffOpAlgebra R W M T V) = x from mul_one x]
  smul_def' r x := by
    change r • x = mulBilin (r • 1) x
    rw [map_smul, LinearMap.smul_apply,
      show mulBilin (1 : DiffOpAlgebra R W M T V) x = x from one_mul x]

/-- Evaluation homomorphism `evalHom : 𝒟_{H, V} →ₐ[R] End_R(M ⊗_R V)` sending
`single α β L` to `x ↦ L (shiftMap (-β) x)`. -/
noncomputable def evalHom : DiffOpAlgebra R W M T V →ₐ[R] Module.End R (M ⊗[R] V) :=
  let toMod : (⨁ p : W × W, HomShift R W M V (p.1 - p.2)) →ₗ[R] Module.End R (M ⊗[R] V) :=
    DirectSum.toModule R (W × W) (Module.End R (M ⊗[R] V))
      (fun p ↦
        { toFun := fun L ↦ (L.toLinearMap.restrictScalars R).comp (shiftMap T V (-p.2)).toLinearMap
          map_add' := fun L₁ L₂ ↦ by ext x; simp
          map_smul' := fun r L ↦ by
            ext x
            change algebraMap R M r • L.toLinearMap _ = r • L.toLinearMap _
            rw [algebraMap_smul] })
  let lm : DiffOpAlgebra R W M T V →ₗ[R] Module.End R (M ⊗[R] V) :=
    { toFun := fun X ↦ toMod X.toDirectSum
      map_add' := fun X Y ↦ toMod.map_add X.toDirectSum Y.toDirectSum
      map_smul' := fun r X ↦ by rw [toDirectSum_smul, toMod.map_smul]; rfl }
  { toFun := lm
    map_one' := by
      ext x
      change lm (single 0 0 _) x = x
      simp [lm, toMod, single]
    map_mul' := fun X Y ↦ by
      induction X using induction_on with
      | h0 => simp
      | hadd X₁ X₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
      | hsingle α₁ β₁ L₁ =>
        induction Y using induction_on with
        | h0 => simp
        | hadd Y₁ Y₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
        | hsingle α₂ β₂ L₂ =>
          ext x
          rw [single_mul_single]
          simp only [lm, toMod, single, LinearMap.coe_mk, AddHom.coe_mk,
            DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearMap.coe_restrictScalars, HomShift.toLinearMap_cast, HomShift.toLinearMap_comp,
            HomShift.shiftConj_apply, mul_apply_eq_comp, ← shiftMap_add]
          have hβ : -(-β₁) + -(β₁ + β₂) = -β₂ := by abel
          rw [hβ]
    map_zero' := map_zero lm
    map_add' := map_add lm
    commutes' := fun r ↦ by
      ext x
      change lm (r • 1) x = r • x
      rw [map_smul]
      simp [lm, toMod, single] }

@[simp, grind =]
theorem evalHom_single (α β : W) (L : HomShift R W M V (α - β)) (x : M ⊗[R] V) :
    evalHom (single (T := T) α β L) x = L.toLinearMap (shiftMap T V (-β) x) := by
  change DirectSum.toModule R (W × W) (Module.End R (M ⊗[R] V)) _
    (DirectSum.lof R (W × W) (fun p : W × W ↦ HomShift R W M V (p.1 - p.2)) (α, β) L) x = _
  rw [DirectSum.toModule_lof]; rfl

/-- The `(α, β)`-graded submodule of `DiffOpAlgebra R W M T V`. -/
def grade (α β : W) : Submodule R (DiffOpAlgebra R W M T V) where
  carrier := { X | ∀ p : W × W, p ≠ (α, β) → X.toDirectSum p = 0 }
  zero_mem' _ _ := rfl
  add_mem' hx hy p hp := by simp [hx p hp, hy p hp]
  smul_mem' r x hx p hp := by
    change (r • x.toDirectSum) p = 0
    rw [DFinsupp.smul_apply, hx p hp, smul_zero]

theorem single_mem_grade (α β : W) (L : HomShift R W M V (α - β)) :
    single (T := T) α β L ∈ grade (R := R) (W := W) (M := M) (T := T) (V := V) α β := by
  intro p hp
  exact DirectSum.of_eq_of_ne (β := fun p : W × W ↦ HomShift R W M V (p.1 - p.2)) (α, β) p L hp

theorem mem_grade_iff (α β : W) (X : DiffOpAlgebra R W M T V) :
    X ∈ grade (R := R) (W := W) (M := M) (T := T) (V := V) α β ↔
      ∃ L : HomShift R W M V (α - β), X = single (T := T) α β L := by
  constructor
  · intro hX
    refine ⟨X.coeff α β, ?_⟩
    apply DiffOpAlgebra.ext; apply DFinsupp.ext; intro p
    by_cases hp : p = (α, β)
    · subst hp
      exact (DirectSum.of_eq_same (β := fun p : W × W ↦ HomShift R W M V (p.1 - p.2))
        (α, β) (X.coeff α β)).symm
    · rw [hX p hp, single, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne (β := fun p : W × W ↦ HomShift R W M V (p.1 - p.2)) (α, β) p _ hp]
  · rintro ⟨L, rfl⟩
    exact single_mem_grade α β L

private theorem isInternal_grade :
    DirectSum.IsInternal (Function.uncurry
      (grade (R := R) (W := W) (M := M) (T := T) (V := V))) := by
  let toMod : (⨁ p : W × W, HomShift R W M V (p.1 - p.2)) →ₗ[R]
      ⨁ p : W × W, ↥(Function.uncurry
        (grade (R := R) (W := W) (M := M) (T := T) (V := V)) p) :=
    DirectSum.toModule R (W × W) _
      (fun p ↦
        { toFun := fun L ↦ DirectSum.lof R (W × W)
            (fun q : W × W ↦ ↥(Function.uncurry
              (grade (R := R) (W := W) (M := M) (T := T) (V := V)) q))
            p ⟨single p.1 p.2 L, single_mem_grade p.1 p.2 L⟩
          map_add' := fun L₁ L₂ ↦ by
            rw [← map_add]; congr 1; apply Subtype.ext; exact single_add p.1 p.2 L₁ L₂
          map_smul' := fun r L ↦ by
            rw [← map_smul]; congr 1; apply Subtype.ext; exact single_smul p.1 p.2 r L })
  let decomp : DiffOpAlgebra R W M T V →ₗ[R]
      ⨁ p : W × W, ↥(Function.uncurry
        (grade (R := R) (W := W) (M := M) (T := T) (V := V)) p) :=
    { toFun := fun X ↦ toMod X.toDirectSum
      map_add' := fun X Y ↦ toMod.map_add X.toDirectSum Y.toDirectSum
      map_smul' := fun r X ↦ by rw [toDirectSum_smul, toMod.map_smul]; rfl }
  have hleft : Function.LeftInverse decomp
      (DirectSum.coeLinearMap (Function.uncurry
        (grade (R := R) (W := W) (M := M) (T := T) (V := V)))) := by
    intro d
    induction d using DirectSum.induction_on with
    | zero => simp
    | of p x =>
      rcases p with ⟨α, β⟩
      rcases x with ⟨X, hX⟩
      rw [DirectSum.coeLinearMap_of]
      obtain ⟨L, rfl⟩ := (mem_grade_iff α β X).mp hX
      change toMod (DirectSum.lof R (W × W)
        (fun p : W × W ↦ HomShift R W M V (p.1 - p.2)) (α, β) L) = _
      rw [DirectSum.toModule_lof]; rfl
    | add d₁ d₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hright : Function.RightInverse decomp
      (DirectSum.coeLinearMap (Function.uncurry
        (grade (R := R) (W := W) (M := M) (T := T) (V := V)))) := by
    intro X
    induction X using induction_on with
    | h0 => simp
    | hsingle α β L =>
      change DirectSum.coeLinearMap _
        (toMod (DirectSum.lof R (W × W)
          (fun p : W × W ↦ HomShift R W M V (p.1 - p.2)) (α, β) L)) = _
      rw [DirectSum.toModule_lof]
      exact DirectSum.coeLinearMap_lof _ (α, β) ⟨single α β L, single_mem_grade α β L⟩
    | hadd X₁ X₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  exact ⟨hleft.injective, hright.surjective⟩

/-- The left moment map `μ_l(f) = single 0 0 (μLEnd f)` on `DiffOpAlgebra R W M T V`. -/
noncomputable def μL : M →ₐ[R] DiffOpAlgebra R W M T V where
  toFun f := single 0 0 (HomShift.cast (sub_zero 0).symm (HomShift.μLEnd T f))
  map_one' := by
    rw [one_eq_single]; congr 1; ext x
    induction x using TensorProduct.inductionOn with
    | tmul g v =>
      refine WeightGraded.induction_on R W
        (P := fun v ↦ (HomShift.μLEnd T (1 : M)).toLinearMap (g ⊗ₜ[R] v) = g ⊗ₜ[R] v)
        (by simp) ?_ (fun v₁ v₂ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂]) v
      intro ω v hv
      rw [HomShift.μLEnd_tmul T 1 g hv, map_one, one_mul]
    | add x y hx hy =>
      simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_id, LinearMap.id_apply,
        map_add] at hx hy ⊢
      rw [hx, hy]
  map_mul' f g := by
    rw [single_mul_single]
    apply single_eq_single_of_eq (add_zero (0 : W)).symm (add_zero (0 : W)).symm
    ext x
    induction x using TensorProduct.inductionOn with
    | tmul h v =>
      refine WeightGraded.induction_on R W
        (P := fun v ↦ (HomShift.μLEnd T (f * g)).toLinearMap (h ⊗ₜ[R] v) =
          (HomShift.μLEnd T f).toLinearMap
            (shiftMap T V (-0)
              ((HomShift.μLEnd T g).toLinearMap (shiftMap T V (-(-0)) (h ⊗ₜ[R] v)))))
        (by simp) ?_ (fun v₁ v₂ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂]) v
      intro ω v hv
      simp only [neg_zero, shiftMap_zero, HomShift.μLEnd_tmul T _ _ hv, map_mul, mul_assoc]
    | add x y hx hy =>
      simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_comp, LinearMap.comp_apply,
        HomShift.shiftConj_apply, map_add] at hx hy ⊢
      rw [hx, hy]
  map_zero' := by
    rw [← single_zero (T := T) 0 0]; congr 1; ext x
    induction x using TensorProduct.inductionOn with
    | tmul g v =>
      refine WeightGraded.induction_on R W
        (P := fun v ↦ (HomShift.μLEnd T (0 : M)).toLinearMap (g ⊗ₜ[R] v) = 0)
        (by simp) ?_
        (fun v₁ v₂ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂, add_zero]) v
      intro ω v hv
      rw [HomShift.μLEnd_tmul T 0 g hv, map_zero, zero_mul, TensorProduct.zero_tmul]
    | add x y hx hy =>
      simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_zero, LinearMap.zero_apply,
        map_add] at hx hy ⊢
      rw [hx, hy, add_zero]
  map_add' f g := by
    rw [← single_add]; congr 1; ext x
    induction x using TensorProduct.inductionOn with
    | tmul h v =>
      refine WeightGraded.induction_on R W
        (P := fun v ↦ (HomShift.μLEnd T (f + g)).toLinearMap (h ⊗ₜ[R] v) =
          (HomShift.μLEnd T f).toLinearMap (h ⊗ₜ[R] v) +
            (HomShift.μLEnd T g).toLinearMap (h ⊗ₜ[R] v))
        (by simp) ?_
        (fun v₁ v₂ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂]; abel) v
      intro ω v hv
      simp only [HomShift.μLEnd_tmul T _ _ hv, map_add, add_mul, TensorProduct.add_tmul]
    | add x y hx hy =>
      simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_add, LinearMap.add_apply,
        map_add] at hx hy ⊢
      rw [hx, hy]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one (A := DiffOpAlgebra R W M T V), one_eq_single, ← single_smul]
    congr 1; ext x
    induction x using TensorProduct.inductionOn with
    | tmul g v =>
      refine WeightGraded.induction_on R W
        (P := fun v ↦ (HomShift.μLEnd T (algebraMap R M r)).toLinearMap (g ⊗ₜ[R] v) =
          algebraMap R M r • (g ⊗ₜ[R] v))
        (by simp) ?_
        (fun v₁ v₂ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, smul_add, h₁, h₂]) v
      intro ω v hv
      rw [HomShift.μLEnd_tmul T _ _ hv, AlgEquiv.commutes, TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy =>
      simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_smul_R, HomShift.toLinearMap_id,
        LinearMap.smul_apply, LinearMap.id_apply, map_add] at hx hy ⊢
      rw [hx, hy]

/-- The right moment map `μ_r(f) = single 0 0 (f • id)` on `DiffOpAlgebra R W M T V`. -/
noncomputable def μR : M →ₐ[R] DiffOpAlgebra R W M T V where
  toFun f := single 0 0 (HomShift.cast (sub_zero 0).symm (f • HomShift.id))
  map_one' := by rw [one_eq_single]; congr 1; ext x; simp
  map_mul' f g := by
    rw [single_mul_single]
    apply single_eq_single_of_eq (add_zero (0 : W)).symm (add_zero (0 : W)).symm
    ext x; simp [mul_smul]
  map_zero' := by rw [← single_zero (T := T) 0 0]; congr 1; ext x; simp
  map_add' f g := by rw [← single_add]; congr 1; ext x; simp [add_smul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one (A := DiffOpAlgebra R W M T V), one_eq_single, ← single_smul]
    congr 1

@[simp, grind =]
theorem μL_apply (f : M) :
    μL (R := R) (W := W) (M := M) (T := T) (V := V) f =
      single 0 0 (HomShift.cast (sub_zero 0).symm (HomShift.μLEnd T f)) := rfl

@[simp, grind =]
theorem μR_apply (f : M) :
    μR (R := R) (W := W) (M := M) (T := T) (V := V) f =
      single 0 0 (HomShift.cast (sub_zero 0).symm (f • HomShift.id)) := rfl

private theorem mul_mem_grade_aux {α₁ β₁ α₂ β₂ : W} {X Y : DiffOpAlgebra R W M T V}
    (hX : X ∈ grade (R := R) (W := W) (M := M) (T := T) (V := V) α₁ β₁)
    (hY : Y ∈ grade (R := R) (W := W) (M := M) (T := T) (V := V) α₂ β₂) :
    X * Y ∈ grade (R := R) (W := W) (M := M) (T := T) (V := V) (α₁ + α₂) (β₁ + β₂) := by
  obtain ⟨L₁, rfl⟩ := (mem_grade_iff α₁ β₁ X).mp hX
  obtain ⟨L₂, rfl⟩ := (mem_grade_iff α₂ β₂ Y).mp hY
  rw [single_mul_single]
  exact single_mem_grade _ _ _

private theorem μL_mul_eq_aux {α β : W} {X : DiffOpAlgebra R W M T V}
    (hX : X ∈ grade (R := R) (W := W) (M := M) (T := T) (V := V) α β) (f : M) :
    μL (R := R) (W := W) (M := M) (T := T) (V := V) f * X =
      X * μL (R := R) (W := W) (M := M) (T := T) (V := V) (shift T α f) := by
  obtain ⟨L, rfl⟩ := (mem_grade_iff α β X).mp hX
  simp only [μL_apply, single_mul_single]
  apply single_eq_single_of_eq (by abel) (by abel)
  have hcomm := HomShift.μLEnd_comm_homShift T L f
  ext x
  have hcomm_x := congrArg (fun K : HomShift R W M V (0 + (α - β)) ↦ K.toLinearMap x) hcomm
  simpa only [HomShift.toLinearMap_cast, HomShift.toLinearMap_comp, LinearMap.comp_apply,
    HomShift.shiftConj_zero, HomShift.shiftConj_apply, neg_zero, shiftMap_zero] using hcomm_x

private theorem μR_mul_eq_aux {α β : W} {X : DiffOpAlgebra R W M T V}
    (hX : X ∈ grade (R := R) (W := W) (M := M) (T := T) (V := V) α β) (f : M) :
    μR (R := R) (W := W) (M := M) (T := T) (V := V) f * X =
      X * μR (R := R) (W := W) (M := M) (T := T) (V := V) (shift T β f) := by
  obtain ⟨L, rfl⟩ := (mem_grade_iff α β X).mp hX
  simp only [μR_apply, single_mul_single]
  apply single_eq_single_of_eq (by abel) (by abel)
  ext x
  simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_comp, LinearMap.comp_apply,
    HomShift.toLinearMap_smul_M, HomShift.toLinearMap_id, LinearMap.smul_apply,
    LinearMap.id_apply, HomShift.shiftConj_apply, neg_zero, shiftMap_zero, shiftMap_smul,
    map_smul, neg_neg]
  rw [← shift_add_apply, neg_add_cancel, shift_zero, AlgEquiv.one_apply, ← shiftMap_add,
    neg_add_cancel, shiftMap_zero]

end RingStructure

section FieldBase

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [Field M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {V : Type*} [AddCommGroup V] [Module R V] [WeightGraded R W V]

instance instNontrivial [Nontrivial (M ⊗[R] V)] : Nontrivial (DiffOpAlgebra R W M T V) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M ⊗[R] V)
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have hval := congrArg (fun X : DiffOpAlgebra R W M T V ↦ evalHom X x) h
  simp only [map_one, map_zero, one_apply_eq_self, LinearMap.zero_apply] at hval
  exact hx hval

private theorem algHom_injective_of_field {S : Type*} [Ring S] [Algebra R S] [Nontrivial S]
    (φ : M →ₐ[R] S) : Function.Injective φ := by
  intro f g hfg
  by_contra hne
  have h0 : φ (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  have h1 : (1 : S) = 0 := by
    calc (1 : S) = φ ((f - g) * (f - g)⁻¹) := by rw [mul_inv_cancel₀ (sub_ne_zero.mpr hne), map_one]
      _ = φ (f - g) * φ (f - g)⁻¹ := map_mul φ _ _
      _ = 0 := by rw [h0, zero_mul]
  exact one_ne_zero h1

/-- Over a base field `M` with nontrivial `M ⊗[R] V`, `DiffOpAlgebra R W M T V` is canonically an
`H`-algebra. -/
noncomputable instance instHAlgebra [Nontrivial (M ⊗[R] V)] :
    HAlgebra R W M T (DiffOpAlgebra R W M T V) where
  grade := grade
  isInternal := by exact isInternal_grade
  one_mem_grade := single_mem_grade 0 0 _
  mul_mem_grade := by exact mul_mem_grade_aux
  μL := μL
  μR := μR
  μL_injective := by exact algHom_injective_of_field μL
  μR_injective := by exact algHom_injective_of_field μR
  μL_mem_grade f := single_mem_grade 0 0 _
  μR_mem_grade f := single_mem_grade 0 0 _
  μL_mul_eq := by exact μL_mul_eq_aux
  μR_mul_eq := by exact μR_mul_eq_aux

instance instNontrivialBase : Nontrivial (M ⊗[R] R) :=
  (TensorProduct.rid R M).toEquiv.nontrivial

end FieldBase

/-- The canonical `H`-algebra morphism `𝒟 →_H 𝒟_{H, R}` into the difference-operator algebra on
the trivial weight-0 module `R`. -/
noncomputable def ofShiftAlgebra (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    [DecidableEq W] (M : Type*) [Field M] [Algebra R M]
    (T : Multiplicative W →* (M ≃ₐ[R] M)) :
    HAlgebraHom R W M T (ShiftAlgebra R W M T) (DiffOpAlgebra R W M T R) :=
  have hzero : ∀ α : W,
      single (R := R) (W := W) (M := M) (T := T) (V := R) α α
        (HomShift.cast (sub_self α).symm ((0 : M) • HomShift.id)) = 0 := by
    intro α
    rw [← single_zero (R := R) (W := W) (M := M) (T := T) (V := R) α α]
    congr 1; ext x; simp
  let lm : ShiftAlgebra R W M T →ₗ[R] DiffOpAlgebra R W M T R :=
    { toFun := fun d ↦ d.toFinsupp.sum fun α f ↦
        single α α (HomShift.cast (sub_self α).symm (f • HomShift.id))
      map_add' := fun d₁ d₂ ↦ by
        change (d₁.toFinsupp + d₂.toFinsupp).sum _ = _
        rw [Finsupp.sum_add_index']
        · exact hzero
        · intro α f g
          rw [← single_add]; congr 1; ext x; simp [add_smul]
      map_smul' := fun r d ↦ by
        change (r • d.toFinsupp).sum _ = r • d.toFinsupp.sum _
        rw [Finsupp.sum_smul_index' hzero, Finsupp.sum, Finsupp.sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [← single_smul]; congr 1; ext x; simp [Algebra.smul_def, mul_smul] }
  have hsingle : ∀ (α : W) (f : M),
      lm (ShiftAlgebra.single (R := R) (T := T) α f) =
        single α α (HomShift.cast (sub_self α).symm (f • HomShift.id)) := by
    intro α f
    change (Finsupp.single α f).sum
      (fun α f ↦ single (T := T) α α (HomShift.cast (sub_self α).symm (f • HomShift.id))) = _
    exact Finsupp.sum_single_index (hzero α)
  { toAlgHom :=
      { toFun := lm
        map_one' := by
          rw [ShiftAlgebra.one_eq_single, hsingle, one_eq_single]; congr 1; ext x; simp
        map_mul' := fun d₁ d₂ ↦ by
          refine ShiftAlgebra.induction_on (P := fun d₁ ↦ lm (d₁ * d₂) = lm d₁ * lm d₂)
            (by simp) ?_ (fun a b ha hb ↦ by rw [add_mul, map_add, map_add, add_mul, ha, hb]) d₁
          intro α f
          refine ShiftAlgebra.induction_on (P := fun d₂ ↦ lm (ShiftAlgebra.single α f * d₂) =
              lm (ShiftAlgebra.single α f) * lm d₂)
            (by simp) ?_ (fun a b ha hb ↦ by rw [mul_add, map_add, map_add, mul_add, ha, hb]) d₂
          intro β g
          rw [ShiftAlgebra.single_mul_single, hsingle, hsingle, hsingle, single_mul_single]
          congr 1; ext x
          simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_smul_M,
            HomShift.toLinearMap_id, HomShift.toLinearMap_comp, LinearMap.smul_apply,
            LinearMap.id_apply, LinearMap.comp_apply, HomShift.shiftConj_apply, shiftMap_smul,
            ← shiftMap_add, mul_smul]
          have hα : -α + -(-α) = 0 := by abel
          rw [hα, shiftMap_zero]
        map_zero' := map_zero lm
        map_add' := map_add lm
        commutes' := fun r ↦ by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
            ShiftAlgebra.one_eq_single, hsingle, one_eq_single]
          congr 2; ext x; simp }
    map_grade' := fun {α β d} hd ↦ by
      by_cases h : α = β
      · subst h
        obtain ⟨f, rfl⟩ := (ShiftAlgebra.mem_grade_self_iff α d).mp hd
        change lm (ShiftAlgebra.single α f) ∈ grade α α
        rw [hsingle]
        exact single_mem_grade α α _
      · have h0 : d = 0 := (ShiftAlgebra.mem_grade_of_ne_iff h d).mp hd
        subst h0
        change lm 0 ∈ grade α β; rw [map_zero]; exact zero_mem _
    map_μL' := fun f ↦ by
      change lm (ShiftAlgebra.single 0 f) = μL f
      rw [hsingle, μL_apply]; congr 1; ext x
      induction x using TensorProduct.inductionOn with
      | tmul g r =>
        have hr : r ∈ WeightGraded.weight (R := R) (W := W) (V := R) (0 : W) :=
          WeightGraded.mem_weight_trivial_zero r
        simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_smul_M, HomShift.toLinearMap_id,
          LinearMap.smul_apply, LinearMap.id_apply, HomShift.μLEnd_tmul T f g hr, shift_zero,
          AlgEquiv.one_apply, TensorProduct.smul_tmul', smul_eq_mul]
      | add x y hx hy =>
        simp only [HomShift.toLinearMap_cast, HomShift.toLinearMap_smul_M, HomShift.toLinearMap_id,
          LinearMap.smul_apply, LinearMap.id_apply, map_add] at hx hy ⊢
        rw [hx, hy]
    map_μR' := fun f ↦ by
      change lm (ShiftAlgebra.single 0 f) = μR f
      rw [hsingle, μR_apply] }

section OfShiftAlgebraLemmas

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [Field M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}

@[simp, grind =]
theorem ofShiftAlgebra_single (α : W) (f : M) :
    ofShiftAlgebra R W M T (ShiftAlgebra.single (R := R) (T := T) α f) =
      single α α (HomShift.cast (sub_self α).symm (f • HomShift.id)) := by
  change (ofShiftAlgebra R W M T).toAlgHom (ShiftAlgebra.single α f) = _
  dsimp only [ofShiftAlgebra]
  change (Finsupp.single α f).sum
    (fun α f ↦ single (R := R) (W := W) (M := M) (T := T) (V := R) α α
      (HomShift.cast (sub_self α).symm (f • HomShift.id))) = _
  refine Finsupp.sum_single_index ?_
  rw [← single_zero (R := R) (W := W) (M := M) (T := T) (V := R) α α]
  congr 1; ext x; simp

end OfShiftAlgebraLemmas

end DiffOpAlgebra

end HopfAlgebroid
