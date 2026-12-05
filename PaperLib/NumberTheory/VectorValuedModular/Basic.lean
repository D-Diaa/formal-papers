module

public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.RepresentationTheory.Invariants

import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Vector-Valued Modular and Cusp Forms for $\mathrm{SL}_2(\mathbb{Z})$

For a complex vector space $V$ and representation $\rho : \mathrm{SL}_2(\mathbb{Z}) \to
\mathrm{End}_{\mathbb{C}}(V)$, a holomorphic vector-valued modular form of weight $k \in
\mathbb{Z}$ is a map $F : \mathbb{H} \to V$ satisfying $F(M \cdot \tau) = (c\tau + d)^k
\rho(M)(F(\tau))$ for all $M \in \mathrm{SL}_2(\mathbb{Z})$ and $\tau \in \mathbb{H}$ such that
every scalar pairing $\tau \mapsto \ell(F(\tau))$ ($\ell \in V^*$) is holomorphic on $\mathbb{H}$
and bounded as $\mathrm{Im}(\tau) \to \infty$ (or vanishes as $\mathrm{Im}(\tau) \to \infty$ for
cusp forms). Slashing $\ell \circ F$ by $M$ pulls $\ell$ back along $\rho(M)$, so growth at
$\infty$ controls every cusp, yielding equivariant functoriality, level-one scalar equivalences,
descent to $\ker \rho$, finite-dimensionality for finite-image $\rho$ on finite-dimensional $V$,
low-weight classification ($M_k(\rho) = 0$ for $k < 0$, $M_0(\rho) \simeq_{\mathbb{C}} V^\rho$,
$S_0(\rho) = 0$), and central parity reduction onto $\ker(\rho(-I) - (-1)^k \mathrm{id}_V)$.

## Main declarations

* `ModularForm.VectorValuedModularForm`, `ModularForm.VectorValuedCuspForm`,
  `ModularForm.VectorValuedCuspForm.toModularFormₗ`, `ModularForm.forall_dual_mdiff_iff`,
  `ModularForm.forall_dual_isBoundedAtImInfty_iff`, `ModularForm.forall_dual_isZeroAtImInfty_iff`,
  `ModularForm.VectorValuedModularForm.ofPi`, `ModularForm.VectorValuedCuspForm.ofPi`.
* `ModularForm.VectorValuedModularForm.mapₗ`, `ModularForm.VectorValuedCuspForm.mapₗ`,
  `ModularForm.VectorValuedModularForm.mapLinearEquiv`,
  `ModularForm.VectorValuedCuspForm.mapLinearEquiv`, `ModularForm.vectorValuedModularFormOneEquiv`,
  `ModularForm.vectorValuedCuspFormOneEquiv`, `ModularForm.finiteIndex_ker_of_finite_range`,
  `ModularForm.VectorValuedModularForm.dualComponent`,
  `ModularForm.VectorValuedCuspForm.dualComponent`,
  `ModularForm.finiteDimensional_vectorValuedModularForm`,
  `ModularForm.finiteDimensional_vectorValuedCuspForm`.
* `ModularForm.eq_zero_of_forall_dual_eq_zero`,
  `ModularForm.subsingleton_vectorValuedModularForm_of_neg`,
  `ModularForm.vectorValuedModularFormZeroEquiv`,
  `ModularForm.subsingleton_vectorValuedCuspForm_zero`,
  `ModularForm.VectorValuedModularForm.central_parity`, `ModularForm.centralParitySubmodule`,
  `ModularForm.centralParityRep`, `ModularForm.centralParityModularFormEquiv`,
  `ModularForm.centralParityCuspFormEquiv`,
  `ModularForm.subsingleton_vectorValuedModularForm_of_neg_central`.
-/

public noncomputable section

universe u v

open Complex UpperHalfPlane Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Topology Manifold

namespace ModularForm

/-! ### 1. Core Structures and Coordinatewise Characterizations -/

section CoreStructures

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- A holomorphic vector-valued modular form of weight `k : ℤ` and representation `ρ` on `ℍ`. -/
structure VectorValuedModularForm (ρ : SL(2, ℤ) →* Module.End ℂ V) (k : ℤ) : Type u where
  /-- The underlying vector-valued function `ℍ → V`. -/
  toFun : ℍ → V
  /-- Weight-`k` equivariance under the Möbius action of `SL(2, ℤ)` on `ℍ`. -/
  slash_action_eq' :
    ∀ (M : SL(2, ℤ)) (τ : ℍ), toFun (M • τ) = (UpperHalfPlane.denom M τ ^ k) • ρ M (toFun τ)
  /-- Weak holomorphicity on `ℍ` tested against every `ℓ : Module.Dual ℂ V`. -/
  holo' : ∀ ℓ : Module.Dual ℂ V, MDiff (fun τ ↦ ℓ (toFun τ))
  /-- Boundedness as `im τ → ∞` tested against every `ℓ : Module.Dual ℂ V`. -/
  bdd_at_infty' : ∀ ℓ : Module.Dual ℂ V, UpperHalfPlane.IsBoundedAtImInfty (fun τ ↦ ℓ (toFun τ))

/-- A holomorphic vector-valued cusp form of weight `k : ℤ` and representation `ρ` on `ℍ`. -/
structure VectorValuedCuspForm (ρ : SL(2, ℤ) →* Module.End ℂ V) (k : ℤ) : Type u where
  /-- The underlying vector-valued function `ℍ → V`. -/
  toFun : ℍ → V
  /-- Weight-`k` equivariance under the Möbius action of `SL(2, ℤ)` on `ℍ`. -/
  slash_action_eq' :
    ∀ (M : SL(2, ℤ)) (τ : ℍ), toFun (M • τ) = (UpperHalfPlane.denom M τ ^ k) • ρ M (toFun τ)
  /-- Weak holomorphicity on `ℍ` tested against every `ℓ : Module.Dual ℂ V`. -/
  holo' : ∀ ℓ : Module.Dual ℂ V, MDiff (fun τ ↦ ℓ (toFun τ))
  /-- Vanishing as `im τ → ∞` tested against every `ℓ : Module.Dual ℂ V`. -/
  zero_at_infty' : ∀ ℓ : Module.Dual ℂ V, UpperHalfPlane.IsZeroAtImInfty (fun τ ↦ ℓ (toFun τ))

namespace VectorValuedModularForm

variable {ρ : SL(2, ℤ) →* Module.End ℂ V} {k : ℤ}

/-- `FunLike` coercion of a `VectorValuedModularForm` to `ℍ → V`. -/
instance instFunLike : FunLike (VectorValuedModularForm ρ k) ℍ V where
  coe F := F.toFun
  coe_injective F G h := by cases F; cases G; congr

@[simp, grind =] theorem toFun_eq_coe (F : VectorValuedModularForm ρ k) : F.toFun = ⇑F := by rfl

@[simp, grind =] theorem coe_mk (f : ℍ → V)
    (hs : ∀ (M : SL(2, ℤ)) (τ : ℍ), f (M • τ) = (UpperHalfPlane.denom M τ ^ k) • ρ M (f τ))
    (hh : ∀ ℓ : Module.Dual ℂ V, MDiff (fun τ ↦ ℓ (f τ)))
    (hb : ∀ ℓ : Module.Dual ℂ V, UpperHalfPlane.IsBoundedAtImInfty (fun τ ↦ ℓ (f τ))) :
    ⇑(mk f hs hh hb) = f := by rfl

/-- Pointwise extensionality for `VectorValuedModularForm`. -/
@[ext] theorem ext {F G : VectorValuedModularForm ρ k} (h : ∀ τ : ℍ, F τ = G τ) : F = G :=
  DFunLike.ext F G h

/-- Equivariance of a vector-valued modular form under `mapGL ℝ M` on `ℍ`. -/
@[simp, grind =] theorem apply_mapGL_smul (F : VectorValuedModularForm ρ k) (M : SL(2, ℤ))
    (τ : ℍ) : F ((mapGL ℝ M) • τ) = (UpperHalfPlane.denom M τ ^ k) • ρ M (F τ) :=
  F.slash_action_eq' M τ

/-- Equivariance of a vector-valued modular form under the Möbius action of `SL(2, ℤ)`. -/
@[grind =] theorem apply_smul (F : VectorValuedModularForm ρ k) (M : SL(2, ℤ)) (τ : ℍ) :
    F (M • τ) = (UpperHalfPlane.denom M τ ^ k) • ρ M (F τ) := F.slash_action_eq' M τ

/-- Every dual pairing `τ ↦ ℓ (F τ)` is holomorphic on `ℍ`. -/
theorem holo (F : VectorValuedModularForm ρ k) (ℓ : Module.Dual ℂ V) : MDiff (fun τ ↦ ℓ (F τ)) :=
  F.holo' ℓ

/-- Every dual pairing `τ ↦ ℓ (F τ)` is bounded at `i∞`. -/
theorem bdd_at_infty (F : VectorValuedModularForm ρ k) (ℓ : Module.Dual ℂ V) :
    UpperHalfPlane.IsBoundedAtImInfty (fun τ ↦ ℓ (F τ)) := F.bdd_at_infty' ℓ

/-- Slashing a dual component `τ ↦ ℓ (F τ)` by `M ∈ SL(2, ℤ)` pulls `ℓ` back along `ρ M`. -/
@[simp] theorem slash_comp_dual (F : VectorValuedModularForm ρ k) (ℓ : Module.Dual ℂ V)
    (M : SL(2, ℤ)) : ((fun τ ↦ ℓ (F τ)) ∣[k] M) = fun τ ↦ (ℓ.comp (ρ M)) (F τ) := by
  ext τ
  rw [SL_slash_apply, F.apply_smul, map_smul, smul_eq_mul, LinearMap.comp_apply, mul_right_comm,
    ← zpow_add₀ (UpperHalfPlane.denom_ne_zero M τ), add_neg_cancel, zpow_zero, one_mul]

/-- Slashing a dual component `τ ↦ ℓ (F τ)` by `mapGL ℝ M` pulls `ℓ` back along `ρ M`. -/
@[simp] theorem slash_mapGL_comp_dual (F : VectorValuedModularForm ρ k) (ℓ : Module.Dual ℂ V)
    (M : SL(2, ℤ)) : ((fun τ ↦ ℓ (F τ)) ∣[k] mapGL ℝ M) = fun τ ↦ (ℓ.comp (ρ M)) (F τ) :=
  F.slash_comp_dual ℓ M

/-- The zero vector-valued modular form. -/
instance instZero : Zero (VectorValuedModularForm ρ k) where
  zero := ⟨0, fun _ _ ↦ by simp,
    fun ℓ ↦ (funext fun _ : ℍ ↦ (map_zero ℓ).symm) ▸ mdifferentiable_const,
    fun ℓ ↦ (funext fun _ : ℍ ↦ (map_zero ℓ).symm) ▸ UpperHalfPlane.zero_form_isBoundedAtImInfty⟩

/-- Default inhabited instance via `0`. -/
instance instInhabited : Inhabited (VectorValuedModularForm ρ k) := ⟨0⟩

/-- Pointwise addition of vector-valued modular forms. -/
instance instAdd : Add (VectorValuedModularForm ρ k) where
  add F G := ⟨⇑F + ⇑G,
    fun M τ ↦ by simp only [Pi.add_apply, F.apply_smul, G.apply_smul, map_add, smul_add],
    fun ℓ ↦ (funext fun τ ↦ (map_add ℓ (F τ) (G τ)).symm) ▸ (F.holo ℓ).add (G.holo ℓ),
    fun ℓ ↦ (funext fun τ ↦ (map_add ℓ (F τ) (G τ)).symm) ▸
      (F.bdd_at_infty ℓ).add (G.bdd_at_infty ℓ)⟩

/-- Pointwise negation of vector-valued modular forms. -/
instance instNeg : Neg (VectorValuedModularForm ρ k) where
  neg F := ⟨-⇑F, fun M τ ↦ by simp only [Pi.neg_apply, F.apply_smul, map_neg, smul_neg],
    fun ℓ ↦ (funext fun τ ↦ (map_neg ℓ (F τ)).symm) ▸ (F.holo ℓ).neg,
    fun ℓ ↦ (funext fun τ ↦ (map_neg ℓ (F τ)).symm) ▸ (F.bdd_at_infty ℓ).neg⟩

/-- Pointwise subtraction of vector-valued modular forms. -/
instance instSub : Sub (VectorValuedModularForm ρ k) where
  sub F G := ⟨⇑F - ⇑G,
    fun M τ ↦ by simp only [Pi.sub_apply, F.apply_smul, G.apply_smul, map_sub, smul_sub],
    fun ℓ ↦ (funext fun τ ↦ (map_sub ℓ (F τ) (G τ)).symm) ▸ (F.holo ℓ).sub (G.holo ℓ),
    fun ℓ ↦ (show (fun τ ↦ ℓ (F τ) + -ℓ (G τ)) = fun τ ↦ ℓ ((⇑F - ⇑G) τ) from
      funext fun τ ↦ by simp [Pi.sub_apply, sub_eq_add_neg]) ▸
      (F.bdd_at_infty ℓ).add (G.bdd_at_infty ℓ).neg⟩

/-- Pointwise scalar multiplication of vector-valued modular forms. -/
instance instSMul {α : Type*} [SMul α ℂ] [SMul α V] [IsScalarTower α ℂ V] :
    SMul α (VectorValuedModularForm ρ k) where
  smul c F := ⟨c • ⇑F, fun M τ ↦ by
      simp only [Pi.smul_apply]
      rw [← smul_one_smul ℂ c (F (M • τ)), ← smul_one_smul ℂ c (F τ),
        F.apply_smul, map_smul, smul_comm],
    fun ℓ ↦ (show ((c • (1 : ℂ)) • fun τ ↦ ℓ (F τ)) = fun τ ↦ ℓ ((c • ⇑F) τ) from
      funext fun τ ↦ by rw [Pi.smul_apply, Pi.smul_apply, ← smul_one_smul ℂ c (F τ), map_smul]) ▸
      (F.holo ℓ).const_smul (c • (1 : ℂ)),
    fun ℓ ↦ (show ((c • (1 : ℂ)) • fun τ ↦ ℓ (F τ)) = fun τ ↦ ℓ ((c • ⇑F) τ) from
      funext fun τ ↦ by rw [Pi.smul_apply, Pi.smul_apply, ← smul_one_smul ℂ c (F τ), map_smul]) ▸
      (F.bdd_at_infty ℓ).smul (c • (1 : ℂ))⟩

@[simp, grind =] theorem zero_apply (τ : ℍ) : (0 : VectorValuedModularForm ρ k) τ = 0 := by rfl

@[simp, grind =] theorem add_apply (F G : VectorValuedModularForm ρ k) (τ : ℍ) :
    (F + G) τ = F τ + G τ := by rfl

@[simp, grind =] theorem neg_apply (F : VectorValuedModularForm ρ k) (τ : ℍ) :
    (-F) τ = -F τ := by rfl

@[simp, grind =] theorem sub_apply (F G : VectorValuedModularForm ρ k) (τ : ℍ) :
    (F - G) τ = F τ - G τ := by rfl

@[simp, grind =] theorem smul_apply {α : Type*} [SMul α ℂ] [SMul α V] [IsScalarTower α ℂ V]
    (c : α) (F : VectorValuedModularForm ρ k) (τ : ℍ) : (c • F) τ = c • F τ := by rfl

/-- Additive commutative group structure on `VectorValuedModularForm ρ k`. -/
instance instAddCommGroup : AddCommGroup (VectorValuedModularForm ρ k) :=
  DFunLike.coe_injective.addCommGroup _ (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

/-- Complex vector space structure on `VectorValuedModularForm ρ k`. -/
instance instModule : Module ℂ (VectorValuedModularForm ρ k) :=
  DFunLike.coe_injective.module ℂ
    { toFun := DFunLike.coe, map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl } fun _ _ ↦ by rfl

@[simp, grind =] theorem sum_apply {ι : Type*} (s : Finset ι)
    (F : ι → VectorValuedModularForm ρ k) (τ : ℍ) : (∑ i ∈ s, F i) τ = ∑ i ∈ s, F i τ := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert i s hi ih => simp [hi, ih]
end VectorValuedModularForm

namespace VectorValuedCuspForm

variable {ρ : SL(2, ℤ) →* Module.End ℂ V} {k : ℤ}

/-- `FunLike` coercion of a `VectorValuedCuspForm` to `ℍ → V`. -/
instance instFunLike : FunLike (VectorValuedCuspForm ρ k) ℍ V where
  coe F := F.toFun
  coe_injective F G h := by cases F; cases G; congr

@[simp, grind =] theorem toFun_eq_coe (F : VectorValuedCuspForm ρ k) : F.toFun = ⇑F := by rfl

@[simp, grind =] theorem coe_mk (f : ℍ → V)
    (hs : ∀ (M : SL(2, ℤ)) (τ : ℍ), f (M • τ) = (UpperHalfPlane.denom M τ ^ k) • ρ M (f τ))
    (hh : ∀ ℓ : Module.Dual ℂ V, MDiff (fun τ ↦ ℓ (f τ)))
    (hz : ∀ ℓ : Module.Dual ℂ V, UpperHalfPlane.IsZeroAtImInfty (fun τ ↦ ℓ (f τ))) :
    ⇑(mk f hs hh hz) = f := by rfl

/-- Pointwise extensionality for `VectorValuedCuspForm`. -/
@[ext] theorem ext {F G : VectorValuedCuspForm ρ k} (h : ∀ τ : ℍ, F τ = G τ) : F = G :=
  DFunLike.ext F G h

/-- Equivariance of a vector-valued cusp form under `mapGL ℝ M` on `ℍ`. -/
@[simp, grind =] theorem apply_mapGL_smul (F : VectorValuedCuspForm ρ k) (M : SL(2, ℤ)) (τ : ℍ) :
    F ((mapGL ℝ M) • τ) = (UpperHalfPlane.denom M τ ^ k) • ρ M (F τ) := F.slash_action_eq' M τ

/-- Equivariance of a vector-valued cusp form under the Möbius action of `SL(2, ℤ)`. -/
@[grind =] theorem apply_smul (F : VectorValuedCuspForm ρ k) (M : SL(2, ℤ)) (τ : ℍ) :
    F (M • τ) = (UpperHalfPlane.denom M τ ^ k) • ρ M (F τ) := F.slash_action_eq' M τ

/-- Every dual pairing `τ ↦ ℓ (F τ)` is holomorphic on `ℍ`. -/
theorem holo (F : VectorValuedCuspForm ρ k) (ℓ : Module.Dual ℂ V) : MDiff (fun τ ↦ ℓ (F τ)) :=
  F.holo' ℓ

/-- Every dual pairing `τ ↦ ℓ (F τ)` vanishes at `i∞`. -/
theorem zero_at_infty (F : VectorValuedCuspForm ρ k) (ℓ : Module.Dual ℂ V) :
    UpperHalfPlane.IsZeroAtImInfty (fun τ ↦ ℓ (F τ)) := F.zero_at_infty' ℓ

/-- Forgetful coercion of a vector-valued cusp form to a vector-valued modular form. -/
def toModularForm (F : VectorValuedCuspForm ρ k) : VectorValuedModularForm ρ k :=
  ⟨F, F.slash_action_eq', F.holo', fun ℓ ↦ (F.zero_at_infty ℓ).isBoundedAtImInfty⟩

theorem toModularForm_def (F : VectorValuedCuspForm ρ k) :
    F.toModularForm =
      ⟨F, F.slash_action_eq', F.holo', fun ℓ ↦ (F.zero_at_infty ℓ).isBoundedAtImInfty⟩ := by rfl

@[simp, grind =] theorem toModularForm_apply (F : VectorValuedCuspForm ρ k) (τ : ℍ) :
    F.toModularForm τ = F τ := by rfl

/-- The forgetful inclusion `VectorValuedCuspForm.toModularForm` is injective. -/
theorem toModularForm_injective :
    Function.Injective (toModularForm (V := V) (ρ := ρ) (k := k)) :=
  fun _ _ h ↦ ext fun τ ↦ by simpa using congr($h τ)

/-- Slashing a dual component `τ ↦ ℓ (F τ)` of a cusp form by `M ∈ SL(2, ℤ)` pulls `ℓ` back along
`ρ M`. -/
@[simp] theorem slash_comp_dual (F : VectorValuedCuspForm ρ k) (ℓ : Module.Dual ℂ V)
    (M : SL(2, ℤ)) : ((fun τ ↦ ℓ (F τ)) ∣[k] M) = fun τ ↦ (ℓ.comp (ρ M)) (F τ) :=
  F.toModularForm.slash_comp_dual ℓ M

/-- Slashing a dual component `τ ↦ ℓ (F τ)` of a cusp form by `mapGL ℝ M` pulls `ℓ` back along
`ρ M`. -/
@[simp] theorem slash_mapGL_comp_dual (F : VectorValuedCuspForm ρ k) (ℓ : Module.Dual ℂ V)
    (M : SL(2, ℤ)) : ((fun τ ↦ ℓ (F τ)) ∣[k] mapGL ℝ M) = fun τ ↦ (ℓ.comp (ρ M)) (F τ) :=
  F.slash_comp_dual ℓ M

/-- The zero vector-valued cusp form. -/
instance instZero : Zero (VectorValuedCuspForm ρ k) where
  zero := ⟨0, fun _ _ ↦ by simp,
    fun ℓ ↦ (funext fun _ : ℍ ↦ (map_zero ℓ).symm) ▸ mdifferentiable_const,
    fun ℓ ↦ (funext fun _ : ℍ ↦ (map_zero ℓ).symm) ▸ Filter.zero_zeroAtFilter _⟩

/-- Default inhabited instance via `0`. -/
instance instInhabited : Inhabited (VectorValuedCuspForm ρ k) := ⟨0⟩

/-- Pointwise addition of vector-valued cusp forms. -/
instance instAdd : Add (VectorValuedCuspForm ρ k) where
  add F G := ⟨⇑F + ⇑G,
    fun M τ ↦ by simp only [Pi.add_apply, F.apply_smul, G.apply_smul, map_add, smul_add],
    fun ℓ ↦ (funext fun τ ↦ (map_add ℓ (F τ) (G τ)).symm) ▸ (F.holo ℓ).add (G.holo ℓ),
    fun ℓ ↦ (funext fun τ ↦ (map_add ℓ (F τ) (G τ)).symm) ▸
      (F.zero_at_infty ℓ).add (G.zero_at_infty ℓ)⟩

/-- Pointwise negation of vector-valued cusp forms. -/
instance instNeg : Neg (VectorValuedCuspForm ρ k) where
  neg F := ⟨-⇑F, fun M τ ↦ by simp only [Pi.neg_apply, F.apply_smul, map_neg, smul_neg],
    fun ℓ ↦ (funext fun τ ↦ (map_neg ℓ (F τ)).symm) ▸ (F.holo ℓ).neg,
    fun ℓ ↦ (funext fun τ ↦ (map_neg ℓ (F τ)).symm) ▸ (F.zero_at_infty ℓ).neg⟩

/-- Pointwise subtraction of vector-valued cusp forms. -/
instance instSub : Sub (VectorValuedCuspForm ρ k) where
  sub F G := ⟨⇑F - ⇑G,
    fun M τ ↦ by simp only [Pi.sub_apply, F.apply_smul, G.apply_smul, map_sub, smul_sub],
    fun ℓ ↦ (funext fun τ ↦ (map_sub ℓ (F τ) (G τ)).symm) ▸ (F.holo ℓ).sub (G.holo ℓ),
    fun ℓ ↦ (show (fun τ ↦ ℓ (F τ) + -ℓ (G τ)) = fun τ ↦ ℓ ((⇑F - ⇑G) τ) from
      funext fun τ ↦ by simp [Pi.sub_apply, sub_eq_add_neg]) ▸
      (F.zero_at_infty ℓ).add (G.zero_at_infty ℓ).neg⟩

/-- Pointwise scalar multiplication of vector-valued cusp forms. -/
instance instSMul {α : Type*} [SMul α ℂ] [SMul α V] [IsScalarTower α ℂ V] :
    SMul α (VectorValuedCuspForm ρ k) where
  smul c F := ⟨c • ⇑F, fun M τ ↦ by
      simp only [Pi.smul_apply]
      rw [← smul_one_smul ℂ c (F (M • τ)), ← smul_one_smul ℂ c (F τ),
        F.apply_smul, map_smul, smul_comm],
    fun ℓ ↦ (show ((c • (1 : ℂ)) • fun τ ↦ ℓ (F τ)) = fun τ ↦ ℓ ((c • ⇑F) τ) from
      funext fun τ ↦ by rw [Pi.smul_apply, Pi.smul_apply, ← smul_one_smul ℂ c (F τ), map_smul]) ▸
      (F.holo ℓ).const_smul (c • (1 : ℂ)),
    fun ℓ ↦ (show ((c • (1 : ℂ)) • fun τ ↦ ℓ (F τ)) = fun τ ↦ ℓ ((c • ⇑F) τ) from
      funext fun τ ↦ by rw [Pi.smul_apply, Pi.smul_apply, ← smul_one_smul ℂ c (F τ), map_smul]) ▸
      (F.zero_at_infty ℓ).smul (c • (1 : ℂ))⟩

@[simp, grind =] theorem zero_apply (τ : ℍ) : (0 : VectorValuedCuspForm ρ k) τ = 0 := by rfl

@[simp, grind =] theorem add_apply (F G : VectorValuedCuspForm ρ k) (τ : ℍ) :
    (F + G) τ = F τ + G τ := by rfl

@[simp, grind =] theorem neg_apply (F : VectorValuedCuspForm ρ k) (τ : ℍ) :
    (-F) τ = -F τ := by rfl

@[simp, grind =] theorem sub_apply (F G : VectorValuedCuspForm ρ k) (τ : ℍ) :
    (F - G) τ = F τ - G τ := by rfl

@[simp, grind =] theorem smul_apply {α : Type*} [SMul α ℂ] [SMul α V] [IsScalarTower α ℂ V]
    (c : α) (F : VectorValuedCuspForm ρ k) (τ : ℍ) : (c • F) τ = c • F τ := by rfl

/-- Additive commutative group structure on `VectorValuedCuspForm ρ k`. -/
instance instAddCommGroup : AddCommGroup (VectorValuedCuspForm ρ k) :=
  DFunLike.coe_injective.addCommGroup _ (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

/-- Complex vector space structure on `VectorValuedCuspForm ρ k`. -/
instance instModule : Module ℂ (VectorValuedCuspForm ρ k) :=
  DFunLike.coe_injective.module ℂ
    { toFun := DFunLike.coe, map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl } fun _ _ ↦ by rfl

@[simp, grind =] theorem sum_apply {ι : Type*} (s : Finset ι)
    (F : ι → VectorValuedCuspForm ρ k) (τ : ℍ) : (∑ i ∈ s, F i) τ = ∑ i ∈ s, F i τ := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert i s hi ih => simp [hi, ih]

/-- Canonical `ℂ`-linear inclusion of vector-valued cusp forms into vector-valued modular forms. -/
def toModularFormₗ : VectorValuedCuspForm ρ k →ₗ[ℂ] VectorValuedModularForm ρ k where
  toFun := toModularForm
  map_add' _ _ := by ext τ; rfl
  map_smul' _ _ := by ext τ; rfl

theorem toModularFormₗ_def :
    (toModularFormₗ (V := V) (ρ := ρ) (k := k)).toFun = toModularForm := by rfl

@[simp, grind =] theorem toModularFormₗ_apply (F : VectorValuedCuspForm ρ k) (τ : ℍ) :
    toModularFormₗ F τ = F τ := by rfl

/-- The `ℂ`-linear inclusion `VectorValuedCuspForm.toModularFormₗ` is injective. -/
theorem toModularFormₗ_injective :
    Function.Injective (toModularFormₗ (V := V) (ρ := ρ) (k := k)) := toModularForm_injective
end VectorValuedCuspForm
end CoreStructures

section Coordinatewise
private lemma dual_pi_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ : Module.Dual ℂ (ι → ℂ)) (v : ι → ℂ) : ℓ v = ∑ i : ι, ℓ (Pi.single i 1) * v i := by
  have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]; rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

variable {ι : Type*} [Finite ι] {ρ : SL(2, ℤ) →* Module.End ℂ (ι → ℂ)} {k : ℤ}

/-- On `ι → ℂ` (`Finite ι`), weak holomorphicity is equivalent to coordinatewise holomorphicity. -/
theorem forall_dual_mdiff_iff {f : ℍ → ι → ℂ} :
    (∀ ℓ : Module.Dual ℂ (ι → ℂ), MDiff (fun τ ↦ ℓ (f τ))) ↔ ∀ i : ι, MDiff (fun τ ↦ f τ i) := by
  refine ⟨fun h i ↦ h (LinearMap.proj i), fun h ℓ ↦ ?_⟩; cases nonempty_fintype ι
  classical
  rw [show (fun τ ↦ ℓ (f τ)) = ∑ i : ι, (ℓ (Pi.single i 1)) • fun τ ↦ f τ i from
    funext fun τ ↦ by simpa [Finset.sum_apply, Pi.smul_apply] using dual_pi_apply_eq_sum ℓ (f τ)]
  exact MDifferentiable.sum fun i _ ↦ (h i).const_smul (ℓ (Pi.single i 1))

/-- On `ι → ℂ` (`Finite ι`), weak `i∞`-boundedness equals coordinatewise `i∞`-boundedness. -/
theorem forall_dual_isBoundedAtImInfty_iff {f : ℍ → ι → ℂ} :
    (∀ ℓ : Module.Dual ℂ (ι → ℂ), UpperHalfPlane.IsBoundedAtImInfty (fun τ ↦ ℓ (f τ))) ↔
      ∀ i : ι, UpperHalfPlane.IsBoundedAtImInfty (fun τ ↦ f τ i) := by
  refine ⟨fun h i ↦ h (LinearMap.proj i), fun h ℓ ↦ ?_⟩; cases nonempty_fintype ι
  classical
  rw [show (fun τ ↦ ℓ (f τ)) = ∑ i : ι, (ℓ (Pi.single i 1)) • fun τ ↦ f τ i from
    funext fun τ ↦ by simpa [Finset.sum_apply, Pi.smul_apply] using dual_pi_apply_eq_sum ℓ (f τ)]
  exact Finset.sum_induction _ (fun g ↦ UpperHalfPlane.IsBoundedAtImInfty g)
    (fun _ _ hf hg ↦ hf.add hg) UpperHalfPlane.zero_form_isBoundedAtImInfty
    fun i _ ↦ (h i).smul (ℓ (Pi.single i 1))

/-- On `ι → ℂ` (`Finite ι`), weak `i∞`-vanishing equals coordinatewise `i∞`-vanishing. -/
theorem forall_dual_isZeroAtImInfty_iff {f : ℍ → ι → ℂ} :
    (∀ ℓ : Module.Dual ℂ (ι → ℂ), UpperHalfPlane.IsZeroAtImInfty (fun τ ↦ ℓ (f τ))) ↔
      ∀ i : ι, UpperHalfPlane.IsZeroAtImInfty (fun τ ↦ f τ i) := by
  refine ⟨fun h i ↦ h (LinearMap.proj i), fun h ℓ ↦ ?_⟩; cases nonempty_fintype ι
  classical
  rw [show (fun τ ↦ ℓ (f τ)) = ∑ i : ι, (ℓ (Pi.single i 1)) • fun τ ↦ f τ i from
    funext fun τ ↦ by simpa [Finset.sum_apply, Pi.smul_apply] using dual_pi_apply_eq_sum ℓ (f τ)]
  exact Finset.sum_induction _ (fun g ↦ UpperHalfPlane.IsZeroAtImInfty g)
    (fun _ _ hf hg ↦ hf.add hg) (Filter.zero_zeroAtFilter _)
    fun i _ ↦ (h i).smul (ℓ (Pi.single i 1))

/-- Coordinatewise constructor for `VectorValuedModularForm` on `ι → ℂ` (`Finite ι`). -/
def VectorValuedModularForm.ofPi (f : ℍ → ι → ℂ)
    (hs : ∀ (M : SL(2, ℤ)) (τ : ℍ), f (M • τ) = (UpperHalfPlane.denom M τ ^ k) • ρ M (f τ))
    (hh : ∀ i : ι, MDiff (fun τ ↦ f τ i))
    (hb : ∀ i : ι, UpperHalfPlane.IsBoundedAtImInfty (fun τ ↦ f τ i)) :
    VectorValuedModularForm ρ k :=
  ⟨f, hs, forall_dual_mdiff_iff.mpr hh, forall_dual_isBoundedAtImInfty_iff.mpr hb⟩

theorem VectorValuedModularForm.ofPi_def (f : ℍ → ι → ℂ)
    (hs : ∀ (M : SL(2, ℤ)) (τ : ℍ), f (M • τ) = (UpperHalfPlane.denom M τ ^ k) • ρ M (f τ))
    (hh : ∀ i : ι, MDiff (fun τ ↦ f τ i))
    (hb : ∀ i : ι, UpperHalfPlane.IsBoundedAtImInfty (fun τ ↦ f τ i)) :
    ⇑(VectorValuedModularForm.ofPi f hs hh hb) = f := by rfl

@[simp, grind =] theorem VectorValuedModularForm.ofPi_apply (f : ℍ → ι → ℂ)
    (hs : ∀ (M : SL(2, ℤ)) (τ : ℍ), f (M • τ) = (UpperHalfPlane.denom M τ ^ k) • ρ M (f τ))
    (hh : ∀ i : ι, MDiff (fun τ ↦ f τ i))
    (hb : ∀ i : ι, UpperHalfPlane.IsBoundedAtImInfty (fun τ ↦ f τ i)) (τ : ℍ) :
    VectorValuedModularForm.ofPi f hs hh hb τ = f τ := by rfl

/-- Coordinatewise constructor for `VectorValuedCuspForm` on `ι → ℂ` (`Finite ι`). -/
def VectorValuedCuspForm.ofPi (f : ℍ → ι → ℂ)
    (hs : ∀ (M : SL(2, ℤ)) (τ : ℍ), f (M • τ) = (UpperHalfPlane.denom M τ ^ k) • ρ M (f τ))
    (hh : ∀ i : ι, MDiff (fun τ ↦ f τ i))
    (hz : ∀ i : ι, UpperHalfPlane.IsZeroAtImInfty (fun τ ↦ f τ i)) :
    VectorValuedCuspForm ρ k :=
  ⟨f, hs, forall_dual_mdiff_iff.mpr hh, forall_dual_isZeroAtImInfty_iff.mpr hz⟩

theorem VectorValuedCuspForm.ofPi_def (f : ℍ → ι → ℂ)
    (hs : ∀ (M : SL(2, ℤ)) (τ : ℍ), f (M • τ) = (UpperHalfPlane.denom M τ ^ k) • ρ M (f τ))
    (hh : ∀ i : ι, MDiff (fun τ ↦ f τ i))
    (hz : ∀ i : ι, UpperHalfPlane.IsZeroAtImInfty (fun τ ↦ f τ i)) :
    ⇑(VectorValuedCuspForm.ofPi f hs hh hz) = f := by rfl

@[simp, grind =] theorem VectorValuedCuspForm.ofPi_apply (f : ℍ → ι → ℂ)
    (hs : ∀ (M : SL(2, ℤ)) (τ : ℍ), f (M • τ) = (UpperHalfPlane.denom M τ ^ k) • ρ M (f τ))
    (hh : ∀ i : ι, MDiff (fun τ ↦ f τ i))
    (hz : ∀ i : ι, UpperHalfPlane.IsZeroAtImInfty (fun τ ↦ f τ i)) (τ : ℍ) :
    VectorValuedCuspForm.ofPi f hs hh hz τ = f τ := by rfl
end Coordinatewise

/-! ### 2. Intertwining Functoriality, Scalar Descent, and Finite-Dimensionality -/

section Intertwining
variable {V : Type u} {W : Type v} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {ρ : SL(2, ℤ) →* Module.End ℂ V} {ρ' : SL(2, ℤ) →* Module.End ℂ W} {k : ℤ}

private lemma symm_intertwining (e : V ≃ₗ[ℂ] W)
    (he : ∀ M : SL(2, ℤ), e.toLinearMap ∘ₗ ρ M = ρ' M ∘ₗ e.toLinearMap) (M : SL(2, ℤ)) :
    e.symm.toLinearMap ∘ₗ ρ' M = ρ M ∘ₗ e.symm.toLinearMap := by
  ext w; exact e.injective (by simpa using (LinearMap.congr_fun (he M) (e.symm w)).symm)

/-- Equivariant `ℂ`-linear map `f : V →ₗ[ℂ] W` induced on `VectorValuedModularForm`. -/
def VectorValuedModularForm.mapₗ (f : V →ₗ[ℂ] W)
    (hf : ∀ M : SL(2, ℤ), f ∘ₗ ρ M = ρ' M ∘ₗ f) :
    VectorValuedModularForm ρ k →ₗ[ℂ] VectorValuedModularForm ρ' k where
  toFun F := ⟨fun τ ↦ f (F τ),
    fun M τ ↦ by rw [F.apply_smul, map_smul, ← LinearMap.comp_apply, hf M, LinearMap.comp_apply],
    fun ℓ ↦ F.holo (ℓ.comp f), fun ℓ ↦ F.bdd_at_infty (ℓ.comp f)⟩
  map_add' F G := by ext τ; exact map_add f (F τ) (G τ)
  map_smul' c F := by ext τ; exact map_smul f c (F τ)

theorem VectorValuedModularForm.mapₗ_def (f : V →ₗ[ℂ] W)
    (hf : ∀ M : SL(2, ℤ), f ∘ₗ ρ M = ρ' M ∘ₗ f) (F : VectorValuedModularForm ρ k) :
    ⇑(VectorValuedModularForm.mapₗ f hf F) = fun τ ↦ f (F τ) := by rfl

@[simp, grind =] theorem VectorValuedModularForm.mapₗ_apply (f : V →ₗ[ℂ] W)
    (hf : ∀ M : SL(2, ℤ), f ∘ₗ ρ M = ρ' M ∘ₗ f) (F : VectorValuedModularForm ρ k) (τ : ℍ) :
    VectorValuedModularForm.mapₗ f hf F τ = f (F τ) := by rfl

/-- Equivariant `ℂ`-linear equivalence `e : V ≃ₗ[ℂ] W` induced on `VectorValuedModularForm`. -/
def VectorValuedModularForm.mapLinearEquiv (e : V ≃ₗ[ℂ] W)
    (he : ∀ M : SL(2, ℤ), e.toLinearMap ∘ₗ ρ M = ρ' M ∘ₗ e.toLinearMap) :
    VectorValuedModularForm ρ k ≃ₗ[ℂ] VectorValuedModularForm ρ' k where
  __ := VectorValuedModularForm.mapₗ e.toLinearMap he
  invFun := VectorValuedModularForm.mapₗ e.symm.toLinearMap (symm_intertwining e he)
  left_inv _ := by ext τ; exact e.symm_apply_apply _
  right_inv _ := by ext τ; exact e.apply_symm_apply _

theorem VectorValuedModularForm.mapLinearEquiv_def (e : V ≃ₗ[ℂ] W)
    (he : ∀ M : SL(2, ℤ), e.toLinearMap ∘ₗ ρ M = ρ' M ∘ₗ e.toLinearMap)
    (F : VectorValuedModularForm ρ k) :
    ⇑(VectorValuedModularForm.mapLinearEquiv e he F) = fun τ ↦ e (F τ) := by rfl

@[simp, grind =] theorem VectorValuedModularForm.mapLinearEquiv_apply (e : V ≃ₗ[ℂ] W)
    (he : ∀ M : SL(2, ℤ), e.toLinearMap ∘ₗ ρ M = ρ' M ∘ₗ e.toLinearMap)
    (F : VectorValuedModularForm ρ k) (τ : ℍ) :
    VectorValuedModularForm.mapLinearEquiv e he F τ = e (F τ) := by rfl

@[simp, grind =] theorem VectorValuedModularForm.mapLinearEquiv_symm_apply (e : V ≃ₗ[ℂ] W)
    (he : ∀ M : SL(2, ℤ), e.toLinearMap ∘ₗ ρ M = ρ' M ∘ₗ e.toLinearMap)
    (F : VectorValuedModularForm ρ' k) (τ : ℍ) :
    (VectorValuedModularForm.mapLinearEquiv e he).symm F τ = e.symm (F τ) := by rfl

/-- Equivariant `ℂ`-linear map `f : V →ₗ[ℂ] W` induced on `VectorValuedCuspForm`. -/
def VectorValuedCuspForm.mapₗ (f : V →ₗ[ℂ] W)
    (hf : ∀ M : SL(2, ℤ), f ∘ₗ ρ M = ρ' M ∘ₗ f) :
    VectorValuedCuspForm ρ k →ₗ[ℂ] VectorValuedCuspForm ρ' k where
  toFun F := ⟨fun τ ↦ f (F τ),
    fun M τ ↦ by rw [F.apply_smul, map_smul, ← LinearMap.comp_apply, hf M, LinearMap.comp_apply],
    fun ℓ ↦ F.holo (ℓ.comp f), fun ℓ ↦ F.zero_at_infty (ℓ.comp f)⟩
  map_add' F G := by ext τ; exact map_add f (F τ) (G τ)
  map_smul' c F := by ext τ; exact map_smul f c (F τ)

theorem VectorValuedCuspForm.mapₗ_def (f : V →ₗ[ℂ] W)
    (hf : ∀ M : SL(2, ℤ), f ∘ₗ ρ M = ρ' M ∘ₗ f) (F : VectorValuedCuspForm ρ k) :
    ⇑(VectorValuedCuspForm.mapₗ f hf F) = fun τ ↦ f (F τ) := by rfl

@[simp, grind =] theorem VectorValuedCuspForm.mapₗ_apply (f : V →ₗ[ℂ] W)
    (hf : ∀ M : SL(2, ℤ), f ∘ₗ ρ M = ρ' M ∘ₗ f) (F : VectorValuedCuspForm ρ k) (τ : ℍ) :
    VectorValuedCuspForm.mapₗ f hf F τ = f (F τ) := by rfl

/-- Equivariant `ℂ`-linear equivalence `e : V ≃ₗ[ℂ] W` induced on `VectorValuedCuspForm`. -/
def VectorValuedCuspForm.mapLinearEquiv (e : V ≃ₗ[ℂ] W)
    (he : ∀ M : SL(2, ℤ), e.toLinearMap ∘ₗ ρ M = ρ' M ∘ₗ e.toLinearMap) :
    VectorValuedCuspForm ρ k ≃ₗ[ℂ] VectorValuedCuspForm ρ' k where
  __ := VectorValuedCuspForm.mapₗ e.toLinearMap he
  invFun := VectorValuedCuspForm.mapₗ e.symm.toLinearMap (symm_intertwining e he)
  left_inv _ := by ext τ; exact e.symm_apply_apply _
  right_inv _ := by ext τ; exact e.apply_symm_apply _

theorem VectorValuedCuspForm.mapLinearEquiv_def (e : V ≃ₗ[ℂ] W)
    (he : ∀ M : SL(2, ℤ), e.toLinearMap ∘ₗ ρ M = ρ' M ∘ₗ e.toLinearMap)
    (F : VectorValuedCuspForm ρ k) :
    ⇑(VectorValuedCuspForm.mapLinearEquiv e he F) = fun τ ↦ e (F τ) := by rfl

@[simp, grind =] theorem VectorValuedCuspForm.mapLinearEquiv_apply (e : V ≃ₗ[ℂ] W)
    (he : ∀ M : SL(2, ℤ), e.toLinearMap ∘ₗ ρ M = ρ' M ∘ₗ e.toLinearMap)
    (F : VectorValuedCuspForm ρ k) (τ : ℍ) :
    VectorValuedCuspForm.mapLinearEquiv e he F τ = e (F τ) := by rfl

@[simp, grind =] theorem VectorValuedCuspForm.mapLinearEquiv_symm_apply (e : V ≃ₗ[ℂ] W)
    (he : ∀ M : SL(2, ℤ), e.toLinearMap ∘ₗ ρ M = ρ' M ∘ₗ e.toLinearMap)
    (F : VectorValuedCuspForm ρ' k) (τ : ℍ) :
    (VectorValuedCuspForm.mapLinearEquiv e he).symm F τ = e.symm (F τ) := by rfl
end Intertwining

section ScalarLevelOne
variable {k : ℤ}
private lemma dual_complex_eq_mul (ℓ : Module.Dual ℂ ℂ) (z : ℂ) : ℓ z = ℓ 1 * z := by
  simpa [mul_comm] using ℓ.map_smul z 1

/-- Canonical `ℂ`-linear equivalence `VectorValuedModularForm 1 k ≃ₗ[ℂ] ModularForm 𝒮ℒ k`. -/
def vectorValuedModularFormOneEquiv :
    VectorValuedModularForm (1 : SL(2, ℤ) →* Module.End ℂ ℂ) k ≃ₗ[ℂ] ModularForm 𝒮ℒ k where
  toFun F := ⟨⟨⇑F, by rintro _ ⟨M, rfl⟩; simpa using F.slash_mapGL_comp_dual LinearMap.id M⟩,
    F.holo LinearMap.id, fun hc ↦ (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun M _ ↦ by
      rw [show (⇑F ∣[k] M) = ((fun τ ↦ (LinearMap.id : Module.Dual ℂ ℂ) (F τ)) ∣[k] M) from rfl,
        F.slash_comp_dual (LinearMap.id : Module.Dual ℂ ℂ) M]
      exact F.bdd_at_infty ((LinearMap.id : Module.Dual ℂ ℂ).comp
        ((1 : SL(2, ℤ) →* Module.End ℂ ℂ) M))⟩
  invFun f := ⟨⇑f, fun M τ ↦ by
      have hsl : (⇑f ∣[k] M) τ = f τ := congr_fun (f.slash_action_eq' _ ⟨M, rfl⟩) τ
      simpa [UpperHalfPlane.denom] using (slash_action_eq'_iff k (⇑f) M τ).mp hsl,
    fun ℓ ↦ (funext fun τ ↦ (dual_complex_eq_mul ℓ (f τ)).symm) ▸ mdifferentiable_const.mul f.holo',
    fun ℓ ↦ (funext fun τ ↦ (dual_complex_eq_mul ℓ (f τ)).symm) ▸
      (ModularFormClass.bdd_at_infty f).smul (ℓ 1)⟩
  left_inv _ := by ext τ; rfl
  right_inv _ := by ext τ; rfl
  map_add' _ _ := by ext τ; rfl
  map_smul' _ _ := by ext τ; rfl

theorem vectorValuedModularFormOneEquiv_def
    (F : VectorValuedModularForm (1 : SL(2, ℤ) →* Module.End ℂ ℂ) k) :
    ⇑(vectorValuedModularFormOneEquiv F) = ⇑F := by rfl

@[simp, grind =] theorem vectorValuedModularFormOneEquiv_apply
    (F : VectorValuedModularForm (1 : SL(2, ℤ) →* Module.End ℂ ℂ) k) (τ : ℍ) :
    vectorValuedModularFormOneEquiv F τ = F τ := by rfl

@[simp, grind =] theorem vectorValuedModularFormOneEquiv_symm_apply (f : ModularForm 𝒮ℒ k) (τ : ℍ) :
    vectorValuedModularFormOneEquiv.symm f τ = f τ := by rfl

/-- Canonical `ℂ`-linear equivalence `VectorValuedCuspForm 1 k ≃ₗ[ℂ] CuspForm 𝒮ℒ k`. -/
def vectorValuedCuspFormOneEquiv :
    VectorValuedCuspForm (1 : SL(2, ℤ) →* Module.End ℂ ℂ) k ≃ₗ[ℂ] CuspForm 𝒮ℒ k where
  toFun F := ⟨⟨⇑F, by rintro _ ⟨M, rfl⟩; simpa using F.slash_mapGL_comp_dual LinearMap.id M⟩,
    F.holo LinearMap.id, fun hc ↦ (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr fun M _ ↦ by
      rw [show (⇑F ∣[k] M) = ((fun τ ↦ (LinearMap.id : Module.Dual ℂ ℂ) (F τ)) ∣[k] M) from rfl,
        F.slash_comp_dual (LinearMap.id : Module.Dual ℂ ℂ) M]
      exact F.zero_at_infty ((LinearMap.id : Module.Dual ℂ ℂ).comp
        ((1 : SL(2, ℤ) →* Module.End ℂ ℂ) M))⟩
  invFun f := ⟨⇑f, fun M τ ↦ by
      have hsl : (⇑f ∣[k] M) τ = f τ := congr_fun (f.slash_action_eq' _ ⟨M, rfl⟩) τ
      simpa [UpperHalfPlane.denom] using (slash_action_eq'_iff k (⇑f) M τ).mp hsl,
    fun ℓ ↦ (funext fun τ ↦ (dual_complex_eq_mul ℓ (f τ)).symm) ▸ mdifferentiable_const.mul f.holo',
    fun ℓ ↦ (funext fun τ ↦ (dual_complex_eq_mul ℓ (f τ)).symm) ▸
      (CuspFormClass.zero_at_infty f).smul (ℓ 1)⟩
  left_inv _ := by ext τ; rfl
  right_inv _ := by ext τ; rfl
  map_add' _ _ := by ext τ; rfl
  map_smul' _ _ := by ext τ; rfl

theorem vectorValuedCuspFormOneEquiv_def
    (F : VectorValuedCuspForm (1 : SL(2, ℤ) →* Module.End ℂ ℂ) k) :
    ⇑(vectorValuedCuspFormOneEquiv F) = ⇑F := by rfl

@[simp, grind =] theorem vectorValuedCuspFormOneEquiv_apply
    (F : VectorValuedCuspForm (1 : SL(2, ℤ) →* Module.End ℂ ℂ) k) (τ : ℍ) :
    vectorValuedCuspFormOneEquiv F τ = F τ := by rfl

@[simp, grind =] theorem vectorValuedCuspFormOneEquiv_symm_apply (f : CuspForm 𝒮ℒ k) (τ : ℍ) :
    vectorValuedCuspFormOneEquiv.symm f τ = f τ := by rfl
end ScalarLevelOne

section DescentAndFiniteDimensional
variable {V : Type u} [AddCommGroup V] [Module ℂ V]
variable {ρ : SL(2, ℤ) →* Module.End ℂ V} {k : ℤ}
private def quotientKerToRange (ρ : SL(2, ℤ) →* Module.End ℂ V) :
    SL(2, ℤ) ⧸ ρ.ker → Set.range ρ :=
  Quotient.lift (fun g ↦ ⟨ρ g, g, rfl⟩) fun a b hab ↦ by
    have hker : a⁻¹ * b ∈ ρ.ker := QuotientGroup.leftRel_apply.mp hab; ext1
    calc
      ρ a = ρ a * 1 := (mul_one _).symm
      _ = ρ a * ρ (a⁻¹ * b) := by rw [MonoidHom.mem_ker.mp hker]
      _ = ρ b := by rw [← map_mul, mul_inv_cancel_left]

private lemma quotientKerToRange_bijective (ρ : SL(2, ℤ) →* Module.End ℂ V) :
    Function.Bijective (quotientKerToRange ρ) := by
  refine ⟨?_, fun ⟨y, g, hg⟩ ↦ ⟨⟦g⟧, Subtype.ext hg⟩⟩
  refine Quotient.ind₂ fun a b h ↦ Quotient.sound <| QuotientGroup.leftRel_apply.mpr ?_
  have hab : ρ a = ρ b := congr_arg Subtype.val h
  rw [MonoidHom.mem_ker, map_mul, ← hab, ← map_mul, inv_mul_cancel, map_one]

/-- If `ρ : SL(2, ℤ) →* Module.End ℂ V` has finite image, then `ρ.ker` has finite index. -/
theorem finiteIndex_ker_of_finite_range (hfin : (Set.range ρ).Finite) : ρ.ker.FiniteIndex := by
  have : Finite (Set.range ρ) := hfin.to_subtype
  have : Finite (SL(2, ℤ) ⧸ ρ.ker) :=
    Finite.of_injective (quotientKerToRange ρ) (quotientKerToRange_bijective ρ).1
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The kernel `ρ.ker` has finite index in `SL(2, ℤ)` if and only if `ρ` has finite image. -/
theorem ker_finiteIndex_iff_finite_range : ρ.ker.FiniteIndex ↔ (Set.range ρ).Finite := by
  refine ⟨fun _ ↦ ?_, finiteIndex_ker_of_finite_range⟩
  have : Finite (SL(2, ℤ) ⧸ ρ.ker) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (Set.range ρ) :=
    Finite.of_surjective (quotientKerToRange ρ) (quotientKerToRange_bijective ρ).2
  exact Set.toFinite (Set.range ρ)

/-- Typeclass instance witnessing `ρ.ker.FiniteIndex` whenever `Set.range ρ` is `Finite`. -/
instance instFiniteIndexKer [Finite (Set.range ρ)] : ρ.ker.FiniteIndex :=
  finiteIndex_ker_of_finite_range (Set.toFinite (Set.range ρ))

/-- Pairing `F : VectorValuedModularForm ρ k` with `ℓ` yields a scalar modular form on `ρ.ker`. -/
def VectorValuedModularForm.dualComponent (ℓ : Module.Dual ℂ V)
    (F : VectorValuedModularForm ρ k) : ModularForm (ρ.ker.map (mapGL ℝ)) k where
  toFun τ := ℓ (F τ)
  slash_action_eq' := by
    rintro _ ⟨M, hM, rfl⟩; rw [F.slash_mapGL_comp_dual ℓ M, MonoidHom.mem_ker.mp hM]; rfl
  holo' := F.holo ℓ
  bdd_at_cusps' hc :=
    (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range (mapGL ℝ) ρ.ker))).mpr
      fun M _ ↦ F.slash_comp_dual ℓ M ▸ F.bdd_at_infty (ℓ.comp (ρ M))

theorem VectorValuedModularForm.dualComponent_def (ℓ : Module.Dual ℂ V)
    (F : VectorValuedModularForm ρ k) : ⇑(F.dualComponent ℓ) = fun τ ↦ ℓ (F τ) := by rfl

@[simp, grind =] theorem VectorValuedModularForm.dualComponent_apply (ℓ : Module.Dual ℂ V)
    (F : VectorValuedModularForm ρ k) (τ : ℍ) : F.dualComponent ℓ τ = ℓ (F τ) := by rfl

/-- Pairing `F : VectorValuedCuspForm ρ k` with `ℓ` yields a scalar cusp form on `ρ.ker`. -/
def VectorValuedCuspForm.dualComponent (ℓ : Module.Dual ℂ V)
    (F : VectorValuedCuspForm ρ k) : CuspForm (ρ.ker.map (mapGL ℝ)) k where
  toFun τ := ℓ (F τ)
  slash_action_eq' := by
    rintro _ ⟨M, hM, rfl⟩; rw [F.slash_mapGL_comp_dual ℓ M, MonoidHom.mem_ker.mp hM]; rfl
  holo' := F.holo ℓ
  zero_at_cusps' hc :=
    (OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range (mapGL ℝ) ρ.ker))).mpr
      fun M _ ↦ F.slash_comp_dual ℓ M ▸ F.zero_at_infty (ℓ.comp (ρ M))

theorem VectorValuedCuspForm.dualComponent_def (ℓ : Module.Dual ℂ V)
    (F : VectorValuedCuspForm ρ k) : ⇑(F.dualComponent ℓ) = fun τ ↦ ℓ (F τ) := by rfl

@[simp, grind =] theorem VectorValuedCuspForm.dualComponent_apply (ℓ : Module.Dual ℂ V)
    (F : VectorValuedCuspForm ρ k) (τ : ℍ) : F.dualComponent ℓ τ = ℓ (F τ) := by rfl

/-- Finite-dimensionality of `VectorValuedModularForm ρ k` for finite-image `ρ` and
finite-dimensional `V`. -/
theorem finiteDimensional_vectorValuedModularForm [FiniteDimensional ℂ V]
    (hfin : (Set.range ρ).Finite) : FiniteDimensional ℂ (VectorValuedModularForm ρ k) := by
  have : ρ.ker.FiniteIndex := finiteIndex_ker_of_finite_range hfin
  let b := Module.finBasis ℂ V
  let Φ : VectorValuedModularForm ρ k →ₗ[ℂ]
      Fin (Module.finrank ℂ V) → ModularForm (ρ.ker.map (mapGL ℝ)) k :=
    LinearMap.pi fun i ↦
      { toFun := VectorValuedModularForm.dualComponent (b.coord i)
        map_add' := fun F G ↦ by ext τ; exact map_add (b.coord i) (F τ) (G τ)
        map_smul' := fun c F ↦ by ext τ; exact map_smul (b.coord i) c (F τ) }
  refine FiniteDimensional.of_injective Φ fun F G hFG ↦ ?_
  ext τ; exact b.ext_elem fun i ↦ by
    simpa [Φ, Module.Basis.coord_apply] using DFunLike.congr_fun (congr_fun hFG i) τ

/-- Finite-dimensionality of `VectorValuedCuspForm ρ k` for finite-image `ρ` and
finite-dimensional `V`. -/
theorem finiteDimensional_vectorValuedCuspForm [FiniteDimensional ℂ V]
    (hfin : (Set.range ρ).Finite) : FiniteDimensional ℂ (VectorValuedCuspForm ρ k) := by
  have := finiteDimensional_vectorValuedModularForm (k := k) hfin
  exact FiniteDimensional.of_injective VectorValuedCuspForm.toModularFormₗ
    VectorValuedCuspForm.toModularFormₗ_injective

/-- Finite-dimensionality instance for `VectorValuedModularForm ρ k`. -/
instance instFiniteDimensionalVectorValuedModularForm [FiniteDimensional ℂ V]
    [Finite (Set.range ρ)] : FiniteDimensional ℂ (VectorValuedModularForm ρ k) :=
  finiteDimensional_vectorValuedModularForm (Set.toFinite (Set.range ρ))

/-- Finite-dimensionality instance for `VectorValuedCuspForm ρ k`. -/
instance instFiniteDimensionalVectorValuedCuspForm [FiniteDimensional ℂ V]
    [Finite (Set.range ρ)] : FiniteDimensional ℂ (VectorValuedCuspForm ρ k) :=
  finiteDimensional_vectorValuedCuspForm (Set.toFinite (Set.range ρ))
end DescentAndFiniteDimensional

/-! ### 3. Dual Separation, Low Weights, and Central Parity Decomposition -/

section LowWeights
variable {V : Type u} [AddCommGroup V] [Module ℂ V]
variable {ρ : SL(2, ℤ) →* Module.End ℂ V} {k : ℤ}

/-- Complex linear functionals separate points on any `ℂ`-vector space `V`. -/
theorem eq_zero_of_forall_dual_eq_zero {v : V} (h : ∀ ℓ : Module.Dual ℂ V, ℓ v = 0) : v = 0 := by
  let b := Module.Basis.ofVectorSpace ℂ V
  exact b.ext_elem fun i ↦ by simpa [Module.Basis.coord_apply] using h (b.coord i)

/-- Two vector-valued modular forms coincide if all of their dual pairings agree pointwise. -/
theorem VectorValuedModularForm.ext_dual {F G : VectorValuedModularForm ρ k}
    (h : ∀ (ℓ : Module.Dual ℂ V) (τ : ℍ), ℓ (F τ) = ℓ (G τ)) : F = G :=
  VectorValuedModularForm.ext fun τ ↦ sub_eq_zero.mp <| eq_zero_of_forall_dual_eq_zero fun ℓ ↦ by
    rw [map_sub, sub_eq_zero]; exact h ℓ τ

/-- Two vector-valued cusp forms coincide if all of their dual pairings agree pointwise. -/
theorem VectorValuedCuspForm.ext_dual {F G : VectorValuedCuspForm ρ k}
    (h : ∀ (ℓ : Module.Dual ℂ V) (τ : ℍ), ℓ (F τ) = ℓ (G τ)) : F = G :=
  VectorValuedCuspForm.toModularForm_injective (VectorValuedModularForm.ext_dual h)

/-- Every negative-weight vector-valued modular form for a finite-image representation vanishes. -/
theorem VectorValuedModularForm.eq_zero_of_neg_weight (hfin : (Set.range ρ).Finite) (hk : k < 0)
    (F : VectorValuedModularForm ρ k) : F = 0 := by
  have : ρ.ker.FiniteIndex := finiteIndex_ker_of_finite_range hfin
  refine VectorValuedModularForm.ext_dual fun ℓ τ ↦ ?_
  have hzero : F.dualComponent ℓ = 0 := ModularForm.isZero_of_neg_weight hk (F.dualComponent ℓ)
  simpa using DFunLike.congr_fun hzero τ

/-- For finite-image `ρ` and `k < 0`, `VectorValuedModularForm ρ k` is a subsingleton. -/
theorem subsingleton_vectorValuedModularForm_of_neg (hfin : (Set.range ρ).Finite) (hk : k < 0) :
    Subsingleton (VectorValuedModularForm ρ k) :=
  ⟨fun F G ↦ by rw [F.eq_zero_of_neg_weight hfin hk, G.eq_zero_of_neg_weight hfin hk]⟩

/-- Every negative-weight vector-valued cusp form for a finite-image representation vanishes. -/
theorem VectorValuedCuspForm.eq_zero_of_neg_weight (hfin : (Set.range ρ).Finite) (hk : k < 0)
    (F : VectorValuedCuspForm ρ k) : F = 0 :=
  VectorValuedCuspForm.toModularForm_injective (F.toModularForm.eq_zero_of_neg_weight hfin hk)

/-- For finite-image `ρ` and `k < 0`, `VectorValuedCuspForm ρ k` is a subsingleton. -/
theorem subsingleton_vectorValuedCuspForm_of_neg (hfin : (Set.range ρ).Finite) (hk : k < 0) :
    Subsingleton (VectorValuedCuspForm ρ k) :=
  ⟨fun F G ↦ by rw [F.eq_zero_of_neg_weight hfin hk, G.eq_zero_of_neg_weight hfin hk]⟩

/-- Every weight-`0` vector-valued modular form for a finite-image representation is constant. -/
theorem VectorValuedModularForm.apply_eq_of_weight_zero (hfin : (Set.range ρ).Finite)
    (F : VectorValuedModularForm ρ 0) (τ₁ τ₂ : ℍ) : F τ₁ = F τ₂ := by
  have : ρ.ker.FiniteIndex := finiteIndex_ker_of_finite_range hfin
  refine sub_eq_zero.mp (eq_zero_of_forall_dual_eq_zero fun ℓ ↦ ?_)
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero (F.dualComponent ℓ)
  rw [map_sub, show ℓ (F τ₁) = c from congr_fun hc τ₁, show ℓ (F τ₂) = c from congr_fun hc τ₂,
    sub_self]

/-- Values of weight-`0` vector-valued modular forms for finite-image `ρ` lie in
`Representation.invariants ρ`. -/
theorem VectorValuedModularForm.apply_mem_invariants_of_weight_zero (hfin : (Set.range ρ).Finite)
    (F : VectorValuedModularForm ρ 0) (τ : ℍ) : F τ ∈ Representation.invariants ρ :=
  Representation.mem_invariants _ _ |>.mpr fun M ↦ by
    have hsmul := F.apply_smul M τ
    rw [zpow_zero, one_smul, F.apply_eq_of_weight_zero hfin (M • τ) τ] at hsmul; exact hsmul.symm

private def constWeightZero (v : Representation.invariants ρ) : VectorValuedModularForm ρ 0 :=
  ⟨fun _ ↦ (v : V), fun M _ ↦ by have hv : ρ M (v : V) = (v : V) := v.2 M; simp [hv],
    fun _ ↦ mdifferentiable_const,
    fun ℓ ↦ Filter.const_boundedAtFilter UpperHalfPlane.atImInfty (ℓ (v : V))⟩

/-- For finite-image `ρ`, evaluation at `UpperHalfPlane.I` identifies `VectorValuedModularForm ρ 0`
`ℂ`-linearly with `Representation.invariants ρ`. -/
def vectorValuedModularFormZeroEquiv (hfin : (Set.range ρ).Finite) :
    VectorValuedModularForm ρ 0 ≃ₗ[ℂ] Representation.invariants ρ where
  toFun F := ⟨F UpperHalfPlane.I, F.apply_mem_invariants_of_weight_zero hfin UpperHalfPlane.I⟩
  invFun := constWeightZero
  left_inv F := by ext τ; exact F.apply_eq_of_weight_zero hfin UpperHalfPlane.I τ
  right_inv _ := by ext1; rfl
  map_add' _ _ := by ext1; rfl
  map_smul' _ _ := by ext1; rfl

theorem vectorValuedModularFormZeroEquiv_def (hfin : (Set.range ρ).Finite)
    (F : VectorValuedModularForm ρ 0) :
    (vectorValuedModularFormZeroEquiv hfin F : V) = F UpperHalfPlane.I := by rfl

@[simp, grind =] theorem coe_vectorValuedModularFormZeroEquiv_apply (hfin : (Set.range ρ).Finite)
    (F : VectorValuedModularForm ρ 0) :
    (vectorValuedModularFormZeroEquiv hfin F : V) = F UpperHalfPlane.I := by rfl

/-- For any `τ : ℍ`, `vectorValuedModularFormZeroEquiv hfin F` agrees in `V` with `F τ`. -/
theorem coe_vectorValuedModularFormZeroEquiv_eq_apply (hfin : (Set.range ρ).Finite)
    (F : VectorValuedModularForm ρ 0) (τ : ℍ) :
    (vectorValuedModularFormZeroEquiv hfin F : V) = F τ :=
  F.apply_eq_of_weight_zero hfin UpperHalfPlane.I τ

@[simp, grind =] theorem vectorValuedModularFormZeroEquiv_symm_apply (hfin : (Set.range ρ).Finite)
    (v : Representation.invariants ρ) (τ : ℍ) :
    (vectorValuedModularFormZeroEquiv hfin).symm v τ = (v : V) := by rfl

/-- Every weight-`0` vector-valued cusp form for a finite-image representation vanishes. -/
theorem VectorValuedCuspForm.eq_zero_of_weight_zero (hfin : (Set.range ρ).Finite)
    (F : VectorValuedCuspForm ρ 0) : F = 0 := by
  ext τ; rw [zero_apply, ← F.toModularForm_apply,
    ← F.toModularForm.apply_eq_of_weight_zero hfin UpperHalfPlane.I τ]
  refine eq_zero_of_forall_dual_eq_zero fun ℓ ↦ ?_
  have hconst : (fun z : ℍ ↦ ℓ (F z)) = fun _ ↦ ℓ (F UpperHalfPlane.I) :=
    funext fun z ↦ congr_arg ℓ (F.toModularForm.apply_eq_of_weight_zero hfin z UpperHalfPlane.I)
  exact tendsto_nhds_unique tendsto_const_nhds (hconst ▸ F.zero_at_infty ℓ)

/-- For a finite-image representation `ρ`, `VectorValuedCuspForm ρ 0` is a subsingleton. -/
theorem subsingleton_vectorValuedCuspForm_zero (hfin : (Set.range ρ).Finite) :
    Subsingleton (VectorValuedCuspForm ρ 0) :=
  ⟨fun F G ↦ by rw [F.eq_zero_of_weight_zero hfin, G.eq_zero_of_weight_zero hfin]⟩

/-- Typeclass instance witnessing `Subsingleton (VectorValuedCuspForm ρ 0)`. -/
instance instSubsingletonVectorValuedCuspFormZero [Finite (Set.range ρ)] :
    Subsingleton (VectorValuedCuspForm ρ 0) :=
  subsingleton_vectorValuedCuspForm_zero (Set.toFinite (Set.range ρ))
end LowWeights

section CentralParity
variable {V : Type u} [AddCommGroup V] [Module ℂ V]
variable {ρ : SL(2, ℤ) →* Module.End ℂ V} {k : ℤ}
private lemma neg_one_zpow_mul_self (k : ℤ) : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
  rw [← mul_zpow]; norm_num

private lemma denom_neg_one_SL2Z (τ : ℍ) : UpperHalfPlane.denom (-1 : SL(2, ℤ)) τ = -1 := by
  have hneg : ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) = -1 := by ext i j; simp [toGL]
  rw [show UpperHalfPlane.denom (-1 : SL(2, ℤ)) τ =
      UpperHalfPlane.denom ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) τ from rfl,
    hneg, denom_neg, denom_one]

/-- Central parity identity for vector-valued modular forms: `-1` acts on `F τ` as `(-1)^k`. -/
theorem VectorValuedModularForm.central_parity (F : VectorValuedModularForm ρ k) (τ : ℍ) :
    ρ (-1 : SL(2, ℤ)) (F τ) = ((-1 : ℂ) ^ k) • F τ := by
  have h := F.apply_smul (-1 : SL(2, ℤ)) τ
  rw [ModularGroup.SL_neg_smul, one_smul, denom_neg_one_SL2Z] at h
  calc
    ρ (-1 : SL(2, ℤ)) (F τ) = (1 : ℂ) • ρ (-1 : SL(2, ℤ)) (F τ) := (one_smul _ _).symm
    _ = (((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k)) • ρ (-1 : SL(2, ℤ)) (F τ) := by
        rw [neg_one_zpow_mul_self]
    _ = ((-1 : ℂ) ^ k) • (((-1 : ℂ) ^ k) • ρ (-1 : SL(2, ℤ)) (F τ)) := mul_smul _ _ _
    _ = ((-1 : ℂ) ^ k) • F τ := by rw [← h]

/-- Central parity identity for vector-valued cusp forms. -/
theorem VectorValuedCuspForm.central_parity (F : VectorValuedCuspForm ρ k) (τ : ℍ) :
    ρ (-1 : SL(2, ℤ)) (F τ) = ((-1 : ℂ) ^ k) • F τ := F.toModularForm.central_parity τ

/-- The central parity eigenspace `ker (ρ (-1) - (-1)^k • 1) ≤ V`. -/
def centralParitySubmodule (ρ : SL(2, ℤ) →* Module.End ℂ V) (k : ℤ) : Submodule ℂ V :=
  LinearMap.ker (ρ (-1 : SL(2, ℤ)) - ((-1 : ℂ) ^ k) • (1 : Module.End ℂ V))

theorem centralParitySubmodule_def (ρ : SL(2, ℤ) →* Module.End ℂ V) (k : ℤ) :
    centralParitySubmodule ρ k =
      LinearMap.ker (ρ (-1 : SL(2, ℤ)) - ((-1 : ℂ) ^ k) • (1 : Module.End ℂ V)) := by rfl

@[simp, grind =] theorem mem_centralParitySubmodule_iff {v : V} :
    v ∈ centralParitySubmodule ρ k ↔ ρ (-1 : SL(2, ℤ)) v = ((-1 : ℂ) ^ k) • v := by
  rw [centralParitySubmodule_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, sub_eq_zero]

/-- Values of any vector-valued modular form of weight `k` lie in `centralParitySubmodule ρ k`. -/
theorem VectorValuedModularForm.apply_mem_centralParitySubmodule
    (F : VectorValuedModularForm ρ k) (τ : ℍ) : F τ ∈ centralParitySubmodule ρ k :=
  mem_centralParitySubmodule_iff.mpr (F.central_parity τ)

/-- Values of any vector-valued cusp form of weight `k` lie in `centralParitySubmodule ρ k`. -/
theorem VectorValuedCuspForm.apply_mem_centralParitySubmodule
    (F : VectorValuedCuspForm ρ k) (τ : ℍ) : F τ ∈ centralParitySubmodule ρ k :=
  mem_centralParitySubmodule_iff.mpr (F.central_parity τ)

/-- The eigenspace `centralParitySubmodule ρ k` is invariant under `ρ M` for all `M ∈ SL(2, ℤ)`. -/
theorem mem_centralParitySubmodule_map (ρ : SL(2, ℤ) →* Module.End ℂ V) (k : ℤ) (M : SL(2, ℤ)) :
    ∀ v ∈ centralParitySubmodule ρ k, ρ M v ∈ centralParitySubmodule ρ k := fun v hv ↦ by
  rw [mem_centralParitySubmodule_iff] at hv ⊢
  rw [← mul_apply_eq_comp, ← map_mul, neg_one_mul, ← mul_neg_one M, map_mul, mul_apply_eq_comp,
    hv, map_smul]

/-- The subrepresentation of `ρ` restricted to `centralParitySubmodule ρ k`. -/
def centralParityRep (ρ : SL(2, ℤ) →* Module.End ℂ V) (k : ℤ) :
    SL(2, ℤ) →* Module.End ℂ (centralParitySubmodule ρ k) where
  toFun M := LinearMap.restrict (ρ M) (mem_centralParitySubmodule_map ρ k M)
  map_one' := by ext v; simp
  map_mul' _ _ := by ext v; simp

theorem centralParityRep_def (ρ : SL(2, ℤ) →* Module.End ℂ V) (k : ℤ) (M : SL(2, ℤ)) :
    centralParityRep ρ k M =
      LinearMap.restrict (ρ M) (mem_centralParitySubmodule_map ρ k M) := by rfl

@[simp, grind =] theorem coe_centralParityRep_apply (ρ : SL(2, ℤ) →* Module.End ℂ V) (k : ℤ)
    (M : SL(2, ℤ)) (v : centralParitySubmodule ρ k) :
    (centralParityRep ρ k M v : V) = ρ M (v : V) := by rfl

/-- On `centralParitySubmodule ρ k`, `-1 : SL(2, ℤ)` acts as `((-1 : ℂ) ^ k) • 1`. -/
@[simp, grind =] theorem centralParityRep_neg_one (ρ : SL(2, ℤ) →* Module.End ℂ V) (k : ℤ) :
    centralParityRep ρ k (-1 : SL(2, ℤ)) =
      ((-1 : ℂ) ^ k) • (1 : Module.End ℂ (centralParitySubmodule ρ k)) := by
  ext ⟨v, hv⟩; exact mem_centralParitySubmodule_iff.mp hv

/-- If `ρ` has finite image, then so does `centralParityRep ρ k`. -/
theorem finite_range_centralParityRep (k : ℤ) (hfin : (Set.range ρ).Finite) :
    (Set.range (centralParityRep ρ k)).Finite := by
  have hker : ρ.ker ≤ (centralParityRep ρ k).ker := fun M hM ↦ by
    rw [MonoidHom.mem_ker] at hM ⊢; ext v; simp [hM]
  have : ρ.ker.FiniteIndex := finiteIndex_ker_of_finite_range hfin
  have : (centralParityRep ρ k).ker.FiniteIndex := Subgroup.finiteIndex_of_le hker
  exact ker_finiteIndex_iff_finite_range.mp inferInstance

/-- Typeclass instance witnessing `Finite (Set.range (centralParityRep ρ k))`. -/
instance instFiniteRangeCentralParityRep [Finite (Set.range ρ)] :
    Finite (Set.range (centralParityRep ρ k)) :=
  (finite_range_centralParityRep k (Set.toFinite (Set.range ρ))).to_subtype

private def centralParityProj (ρ : SL(2, ℤ) →* Module.End ℂ V) (k : ℤ) :
    V →ₗ[ℂ] centralParitySubmodule ρ k :=
  LinearMap.codRestrict (centralParitySubmodule ρ k)
    ((2⁻¹ : ℂ) • ((1 : Module.End ℂ V) + ((-1 : ℂ) ^ k) • ρ (-1 : SL(2, ℤ)))) fun v ↦ by
      rw [mem_centralParitySubmodule_iff]
      have hinv : ρ (-1 : SL(2, ℤ)) (ρ (-1 : SL(2, ℤ)) v) = v := by
        rw [← mul_apply_eq_comp, ← map_mul, show (-1 : SL(2, ℤ)) * -1 = 1 by simp, map_one,
          one_apply_eq_self]
      rw [LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply,
        map_smul, map_add, map_smul, hinv, smul_comm ((-1 : ℂ) ^ k) (2⁻¹ : ℂ)]
      congr 1; rw [smul_add, smul_smul, neg_one_zpow_mul_self, one_smul, add_comm]

private lemma centralParityProj_apply_coe (ρ : SL(2, ℤ) →* Module.End ℂ V) (k : ℤ)
    (v : centralParitySubmodule ρ k) : centralParityProj ρ k (v : V) = v := by
  ext1
  rw [centralParityProj, LinearMap.codRestrict_apply, LinearMap.smul_apply, LinearMap.add_apply,
    one_apply_eq_self, LinearMap.smul_apply, mem_centralParitySubmodule_iff.mp v.2, smul_smul,
    neg_one_zpow_mul_self, one_smul, ← two_smul ℂ (v : V), smul_smul]
  norm_num

/-- Canonical `ℂ`-linear equivalence identifying `VectorValuedModularForm ρ k` with
`VectorValuedModularForm (centralParityRep ρ k) k` in arbitrary dimension. -/
def centralParityModularFormEquiv :
    VectorValuedModularForm ρ k ≃ₗ[ℂ] VectorValuedModularForm (centralParityRep ρ k) k where
  toFun F := ⟨fun τ ↦ ⟨F τ, F.apply_mem_centralParitySubmodule τ⟩,
    fun M τ ↦ Subtype.ext (F.apply_smul M τ),
    fun ℓ₀ ↦ (funext fun τ ↦ congr_arg ℓ₀ (centralParityProj_apply_coe ρ k _)) ▸
      F.holo (ℓ₀.comp (centralParityProj ρ k)),
    fun ℓ₀ ↦ (funext fun τ ↦ congr_arg ℓ₀ (centralParityProj_apply_coe ρ k _)) ▸
      F.bdd_at_infty (ℓ₀.comp (centralParityProj ρ k))⟩
  invFun G := ⟨fun τ ↦ (G τ : V), fun M τ ↦ congr_arg Subtype.val (G.apply_smul M τ),
    fun ℓ ↦ G.holo (ℓ.comp (centralParitySubmodule ρ k).subtype),
    fun ℓ ↦ G.bdd_at_infty (ℓ.comp (centralParitySubmodule ρ k).subtype)⟩
  left_inv _ := by ext τ; rfl
  right_inv _ := by ext τ; rfl
  map_add' _ _ := by ext τ; rfl
  map_smul' _ _ := by ext τ; rfl

theorem centralParityModularFormEquiv_def (F : VectorValuedModularForm ρ k) (τ : ℍ) :
    (centralParityModularFormEquiv F τ : V) = F τ := by rfl

@[simp, grind =] theorem coe_centralParityModularFormEquiv_apply (F : VectorValuedModularForm ρ k)
    (τ : ℍ) : (centralParityModularFormEquiv F τ : V) = F τ := by rfl

@[simp, grind =] theorem centralParityModularFormEquiv_symm_apply
    (G : VectorValuedModularForm (centralParityRep ρ k) k) (τ : ℍ) :
    centralParityModularFormEquiv.symm G τ = (G τ : V) := by rfl

/-- Canonical `ℂ`-linear equivalence identifying `VectorValuedCuspForm ρ k` with
`VectorValuedCuspForm (centralParityRep ρ k) k` in arbitrary dimension. -/
def centralParityCuspFormEquiv :
    VectorValuedCuspForm ρ k ≃ₗ[ℂ] VectorValuedCuspForm (centralParityRep ρ k) k where
  toFun F := ⟨fun τ ↦ ⟨F τ, F.apply_mem_centralParitySubmodule τ⟩,
    fun M τ ↦ Subtype.ext (F.apply_smul M τ),
    fun ℓ₀ ↦ (funext fun τ ↦ congr_arg ℓ₀ (centralParityProj_apply_coe ρ k _)) ▸
      F.holo (ℓ₀.comp (centralParityProj ρ k)),
    fun ℓ₀ ↦ (funext fun τ ↦ congr_arg ℓ₀ (centralParityProj_apply_coe ρ k _)) ▸
      F.zero_at_infty (ℓ₀.comp (centralParityProj ρ k))⟩
  invFun G := ⟨fun τ ↦ (G τ : V), fun M τ ↦ congr_arg Subtype.val (G.apply_smul M τ),
    fun ℓ ↦ G.holo (ℓ.comp (centralParitySubmodule ρ k).subtype),
    fun ℓ ↦ G.zero_at_infty (ℓ.comp (centralParitySubmodule ρ k).subtype)⟩
  left_inv _ := by ext τ; rfl
  right_inv _ := by ext τ; rfl
  map_add' _ _ := by ext τ; rfl
  map_smul' _ _ := by ext τ; rfl

theorem centralParityCuspFormEquiv_def (F : VectorValuedCuspForm ρ k) (τ : ℍ) :
    (centralParityCuspFormEquiv F τ : V) = F τ := by rfl

@[simp, grind =] theorem coe_centralParityCuspFormEquiv_apply (F : VectorValuedCuspForm ρ k)
    (τ : ℍ) : (centralParityCuspFormEquiv F τ : V) = F τ := by rfl

@[simp, grind =] theorem centralParityCuspFormEquiv_symm_apply
    (G : VectorValuedCuspForm (centralParityRep ρ k) k) (τ : ℍ) :
    centralParityCuspFormEquiv.symm G τ = (G τ : V) := by rfl

/-- If `ρ (-1) = -((-1 : ℂ) ^ k) • 1`, then `centralParitySubmodule ρ k` is trivial. -/
theorem centralParitySubmodule_eq_bot_of_neg_central
    (h : ρ (-1 : SL(2, ℤ)) = -(((-1 : ℂ) ^ k) • (1 : Module.End ℂ V))) :
    centralParitySubmodule ρ k = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv
  have hv1 := mem_centralParitySubmodule_iff.mp hv
  rw [h, LinearMap.neg_apply, LinearMap.smul_apply, one_apply_eq_self] at hv1
  have hsum : ((2 : ℂ) * ((-1 : ℂ) ^ k)) • v = 0 := by
    rw [mul_smul, two_smul]; nth_rw 1 [← hv1]; exact neg_add_cancel _
  exact (smul_eq_zero.mp hsum).resolve_left <|
    mul_ne_zero two_ne_zero (zpow_ne_zero k (by norm_num))

/-- If `ρ (-1) = -((-1 : ℂ) ^ k) • 1`, then `VectorValuedModularForm ρ k` is a subsingleton. -/
theorem subsingleton_vectorValuedModularForm_of_neg_central
    (h : ρ (-1 : SL(2, ℤ)) = -(((-1 : ℂ) ^ k) • (1 : Module.End ℂ V))) :
    Subsingleton (VectorValuedModularForm ρ k) := by
  have hbot := centralParitySubmodule_eq_bot_of_neg_central h
  refine ⟨fun F G ↦ ?_⟩; ext τ
  have hF : F τ ∈ (⊥ : Submodule ℂ V) := hbot ▸ F.apply_mem_centralParitySubmodule τ
  have hG : G τ ∈ (⊥ : Submodule ℂ V) := hbot ▸ G.apply_mem_centralParitySubmodule τ
  rw [Submodule.mem_bot] at hF hG; rw [hF, hG]

/-- If `ρ (-1) = -((-1 : ℂ) ^ k) • 1`, then `VectorValuedCuspForm ρ k` is a subsingleton. -/
theorem subsingleton_vectorValuedCuspForm_of_neg_central
    (h : ρ (-1 : SL(2, ℤ)) = -(((-1 : ℂ) ^ k) • (1 : Module.End ℂ V))) :
    Subsingleton (VectorValuedCuspForm ρ k) := by
  have := subsingleton_vectorValuedModularForm_of_neg_central h
  exact VectorValuedCuspForm.toModularForm_injective.subsingleton
end CentralParity
end ModularForm
