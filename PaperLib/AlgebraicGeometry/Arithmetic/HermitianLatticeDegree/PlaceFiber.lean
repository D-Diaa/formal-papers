/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.TransferInstance
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.ExteriorPower.BaseChange

/-!
# Diamond-Free Archimedean Base Change for Number Field Vector Spaces

When $K$ is a number field and $\varphi : K \hookrightarrow \mathbb{K}$ ranges over distinct real
or complex archimedean embeddings ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$), direct tensor
products $\mathbb{K} \otimes_{K, \varphi} V$ cannot share a single `Algebra K 𝕜` instance without
typeclass diamonds. Packaging $\mathbb{K}$ via the thin wrapper `ScalarLift φ` equips each
embedding $\varphi : K \to+* \mathbb{K}$ with an isolated `Algebra K (ScalarLift φ)` instance while
preserving a canonical `𝕜`-algebra isomorphism `ScalarLift φ ≃ₐ[𝕜] 𝕜`.

On the resulting fiber `PlaceFiber φ V := ScalarLift φ ⊗[K] V`, this module establishes
finite-dimensionality, base-change functoriality, exactness on subspaces and quotients, and
canonical `𝕜`-linear isomorphisms for `K`, `ι → K`, products, duals, tensor products, and exterior
powers.

## Main definitions

- `PaperLib.AlgebraicGeometry.Hermitian.ScalarLift`,
  `PaperLib.AlgebraicGeometry.Hermitian.ScalarLift.algEquiv`: diamond-free scalar wrapper for a ring
  homomorphism `φ : K →+* 𝕜`.
- `PaperLib.AlgebraicGeometry.Hermitian.PlaceFiber`,
  `PaperLib.AlgebraicGeometry.Hermitian.placeFiberMap`,
  `PaperLib.AlgebraicGeometry.Hermitian.placeFiberEquiv`: base-changed fibers and linear
  functoriality.
- Canonical `𝕜`-linear identifications: `placeFiberSelf`, `placeFiberPi`, `placeFiberProd`,
  `placeFiberDual`, `placeFiberTensor`, `placeFiberExteriorPower`, and `placeFiberQuotient`.

## Main results

- `PaperLib.AlgebraicGeometry.Hermitian.finrank_placeFiber`: dimension preservation under base
  change.
- Functorial preservation of injectivity, surjectivity, and exactness: `placeFiberMap_injective`,
  `placeFiberMap_surjective`, and `ker_placeFiberMap_mkQ`.
- Evaluation identities on pure tensors and exterior blades for the canonical fiber
  identifications.

## References

* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

public section

open Module
open scoped TensorProduct

namespace PaperLib.AlgebraicGeometry.Hermitian

section ScalarLift

/-- Wrapper around `𝕜` carrying an explicit `K`-algebra structure via a ring homomorphism
`φ : K →+* 𝕜`, preventing `Algebra K ℝ` / `Algebra K ℂ` typeclass diamonds. -/
@[ext]
structure ScalarLift {K 𝕜 : Type*} [CommRing K] [CommRing 𝕜] (φ : K →+* 𝕜) : Type _ where
  /-- Construct a lifted scalar from an element of `𝕜`. -/
  of ::
  /-- Underlying scalar value in `𝕜`. -/
  val : 𝕜

namespace ScalarLift

section CommRing

variable {K 𝕜 : Type*} [CommRing K] [CommRing 𝕜] {φ : K →+* 𝕜}

/-- Equivalence between `ScalarLift φ` and `𝕜`. -/
@[expose]
def equivFun : ScalarLift φ ≃ 𝕜 where
  toFun := val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl

end CommRing

section Field

variable {K 𝕜 : Type*} [CommRing K] [Field 𝕜] {φ : K →+* 𝕜}

/-- Field structure on `ScalarLift φ` transferred along `equivFun : ScalarLift φ ≃ 𝕜`. -/
instance instField : Field (ScalarLift φ) :=
  fast_instance% (equivFun (φ := φ)).field

/-- Ring isomorphism between `ScalarLift φ` and `𝕜`. -/
@[expose]
def ringEquiv : ScalarLift φ ≃+* 𝕜 where
  toFun := val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
lemma of_val (x : ScalarLift φ) : of x.val = x := rfl

@[simp]
lemma val_of (c : 𝕜) : (of (φ := φ) c).val = c := rfl

@[simp]
lemma ringEquiv_apply (x : ScalarLift φ) : ringEquiv x = x.val := rfl

@[simp]
lemma ringEquiv_symm_apply (c : 𝕜) : (ringEquiv (φ := φ)).symm c = of c := rfl

@[simp]
lemma val_zero : (0 : ScalarLift φ).val = 0 := rfl

@[simp]
lemma val_one : (1 : ScalarLift φ).val = 1 := rfl

@[simp]
lemma val_add (x y : ScalarLift φ) : (x + y).val = x.val + y.val := rfl

@[simp]
lemma val_mul (x y : ScalarLift φ) : (x * y).val = x.val * y.val := rfl

@[simp]
lemma val_neg (x : ScalarLift φ) : (-x).val = -x.val := rfl

@[simp]
lemma val_sub (x y : ScalarLift φ) : (x - y).val = x.val - y.val := rfl

end Field

section NumberField

/-- `K`-algebra structure on `ScalarLift φ` induced by `φ : K →+* 𝕜` for a number field `K`. -/
instance instAlgebraK {K 𝕜 : Type*} [Field K] [NumberField K] [Field 𝕜] {φ : K →+* 𝕜} :
    Algebra K (ScalarLift φ) :=
  ((ringEquiv (φ := φ)).symm.toRingHom.comp φ).toAlgebra' fun _ _ ↦
    (fun _ : NumberField K ↦ mul_comm _ _) ‹NumberField K›

@[simp]
lemma algebraMap_K_val {K 𝕜 : Type*} [Field K] [NumberField K] [Field 𝕜] {φ : K →+* 𝕜}
    (k : K) : (algebraMap K (ScalarLift φ) k).val = φ k := rfl

end NumberField

section RCLike

variable {K 𝕜 : Type*} [CommRing K] [RCLike 𝕜] {φ : K →+* 𝕜}

/-- `𝕜`-algebra structure on `ScalarLift φ` via `ringEquiv.symm : 𝕜 →+* ScalarLift φ`. -/
instance instAlgebraScalar : Algebra 𝕜 (ScalarLift φ) :=
  (ringEquiv (φ := φ)).symm.toRingHom.toAlgebra

/-- `𝕜`-algebra isomorphism `ScalarLift φ ≃ₐ[𝕜] 𝕜`. -/
@[expose]
def algEquiv : ScalarLift φ ≃ₐ[𝕜] 𝕜 where
  toRingEquiv := ringEquiv
  commutes' _ := rfl

@[simp]
lemma algEquiv_apply (x : ScalarLift φ) : algEquiv x = x.val := rfl

@[simp]
lemma algEquiv_symm_apply (c : 𝕜) : (algEquiv (φ := φ)).symm c = of c := rfl

@[simp]
lemma algebraMap_scalar_val (c : 𝕜) : (algebraMap 𝕜 (ScalarLift φ) c).val = c := rfl

@[simp]
lemma val_smul_eq (c : 𝕜) (x : ScalarLift φ) : (c • x).val = c * x.val := rfl

lemma smul_module_eq_val_smul {M : Type*} [AddCommMonoid M] [Module (ScalarLift φ) M]
    [Module 𝕜 M] [IsScalarTower 𝕜 (ScalarLift φ) M] (s : ScalarLift φ) (m : M) :
    s • m = s.val • m := by
  have hs : s = algebraMap 𝕜 (ScalarLift φ) s.val := by ext; simp
  conv_lhs => rw [hs, algebraMap_smul]

end RCLike

section ComplexReal

variable {K : Type*} [CommRing K]

/-- Real algebra structure on `ScalarLift φ` for a complex embedding `φ : K →+* ℂ`. -/
noncomputable instance instAlgebraReal {φ : K →+* ℂ} : Algebra ℝ (ScalarLift φ) :=
  ((ringEquiv (φ := φ)).symm.toRingHom.comp (algebraMap ℝ ℂ)).toAlgebra

/-- Scalar tower `ℝ → ℂ → ScalarLift φ` for a complex embedding `φ : K →+* ℂ`. -/
instance instIsScalarTowerReal {φ : K →+* ℂ} : IsScalarTower ℝ ℂ (ScalarLift φ) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

end ComplexReal

end ScalarLift

end ScalarLift

/-- The archimedean base-changed fiber `𝕜 ⊗[K, φ] V`, realized via `ScalarLift φ` so distinct
field embeddings `φ : K →+* 𝕜` never create `Algebra K 𝕜` instance diamonds. -/
abbrev PlaceFiber {K 𝕜 : Type*} [Field K] [NumberField K] [RCLike 𝕜] (φ : K →+* 𝕜) (V : Type*)
    [AddCommGroup V] [Module K V] : Type _ :=
  ScalarLift φ ⊗[K] V

section PlaceFiber

variable {K 𝕜 V W V₁ V₂ : Type*} [Field K] [NumberField K] [RCLike 𝕜] (φ : K →+* 𝕜)
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]

/-- Finite dimensionality of `PlaceFiber φ V` over `𝕜` when `V` is finite-dimensional over `K`. -/
instance instFiniteDimensionalPlaceFiber [FiniteDimensional K V] :
    FiniteDimensional 𝕜 (PlaceFiber φ V) := by
  classical
  have _ : FiniteDimensional (ScalarLift φ) (PlaceFiber φ V) :=
    Module.Finite.of_basis ((Module.finBasis K V).baseChange (ScalarLift φ))
  have hcard : Module.finrank 𝕜 (ScalarLift φ) = 1 :=
    (ScalarLift.algEquiv (φ := φ)).toLinearEquiv.finrank_eq.trans (Module.finrank_self 𝕜)
  have _ : Module.Finite 𝕜 (ScalarLift φ) :=
    Module.finite_of_rank_eq_one (by rw [← Module.finrank_eq_rank, hcard]; simp)
  exact Module.Finite.trans (ScalarLift φ) (PlaceFiber φ V)

/-- Dimension equality `Module.finrank 𝕜 (PlaceFiber φ V) = Module.finrank K V` for
finite-dimensional `K`-vector spaces `V`. -/
theorem finrank_placeFiber [FiniteDimensional K V] :
    Module.finrank 𝕜 (PlaceFiber φ V) = Module.finrank K V := by
  have hcard : Module.finrank 𝕜 (ScalarLift φ) = 1 :=
    (ScalarLift.algEquiv (φ := φ)).toLinearEquiv.finrank_eq.trans (Module.finrank_self 𝕜)
  have hbase : Module.finrank (ScalarLift φ) (PlaceFiber φ V) = Module.finrank K V := by
    rw [Module.finrank_eq_card_basis ((Module.finBasis K V).baseChange (ScalarLift φ)),
      Fintype.card_fin]
  rw [← Module.finrank_mul_finrank 𝕜 (ScalarLift φ) (PlaceFiber φ V), hcard, one_mul, hbase]

/-- Base change of a `K`-linear map `f : V →ₗ[K] W` to a `𝕜`-linear map on `PlaceFiber`. -/
noncomputable def placeFiberMap (f : V →ₗ[K] W) : PlaceFiber φ V →ₗ[𝕜] PlaceFiber φ W :=
  (f.baseChange (ScalarLift φ)).restrictScalars 𝕜

@[simp]
lemma placeFiberMap_tmul (f : V →ₗ[K] W) (a : ScalarLift φ) (v : V) :
    placeFiberMap φ f (a ⊗ₜ[K] v) = a ⊗ₜ[K] f v := by
  dsimp only [placeFiberMap]
  rfl

@[simp]
lemma placeFiberMap_id : placeFiberMap φ (LinearMap.id : V →ₗ[K] V) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a v => simp
  | add x y hx hy => simp [map_add, hx, hy]

@[simp]
lemma placeFiberMap_zero : placeFiberMap φ (0 : V →ₗ[K] W) = 0 := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a v => simp
  | add x y hx hy => simp [map_add, hx, hy]

lemma placeFiberMap_comp {U : Type*} [AddCommGroup U] [Module K U]
    (g : W →ₗ[K] U) (f : V →ₗ[K] W) :
    placeFiberMap φ (g.comp f) = (placeFiberMap φ g).comp (placeFiberMap φ f) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a v => simp
  | add x y hx hy => simp [map_add, hx, hy]

/-- Base change `placeFiberMap φ f` preserves injectivity. -/
lemma placeFiberMap_injective {f : V →ₗ[K] W} (hf : Function.Injective f) :
    Function.Injective (placeFiberMap φ f) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine Function.LeftInverse.injective (g := placeFiberMap φ g) fun x ↦ ?_
  change ((placeFiberMap φ g).comp (placeFiberMap φ f)) x = x
  rw [← placeFiberMap_comp, hg, placeFiberMap_id, LinearMap.id_apply]

/-- Base change `placeFiberMap φ f` preserves surjectivity. -/
lemma placeFiberMap_surjective {f : V →ₗ[K] W} (hf : Function.Surjective f) :
    Function.Surjective (placeFiberMap φ f) := by
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  refine Function.RightInverse.surjective (g := placeFiberMap φ g) fun y ↦ ?_
  change ((placeFiberMap φ f).comp (placeFiberMap φ g)) y = y
  rw [← placeFiberMap_comp, hg, placeFiberMap_id, LinearMap.id_apply]

/-- Base change preserves exactness of `0 → S → V → V ⧸ S → 0`:
`ker (placeFiberMap φ S.mkQ) = range (placeFiberMap φ S.subtype)`. -/
lemma ker_placeFiberMap_mkQ (S : Submodule K V) :
    LinearMap.ker (placeFiberMap φ S.mkQ) = LinearMap.range (placeFiberMap φ S.subtype) := by
  apply le_antisymm
  · obtain ⟨T, hcompl⟩ := Submodule.exists_isCompl S
    let projS : V →ₗ[K] S :=
      (LinearMap.fst K S T).comp (S.prodEquivOfIsCompl T hcompl).symm.toLinearMap
    let secQ : (V ⧸ S) →ₗ[K] V := T.subtype.comp (S.quotientEquivOfIsCompl T hcompl).toLinearMap
    have hdecomp (v : V) : v = S.subtype (projS v) + secQ (S.mkQ v) := by
      have hv := (S.prodEquivOfIsCompl T hcompl).apply_symm_apply v
      set p := (S.prodEquivOfIsCompl T hcompl).symm v
      have hsec : secQ (S.mkQ v) = (p.2 : V) := by
        have hmk : S.mkQ v = S.mkQ (p.2 : V) := by
          have : v = (p.1 : V) + (p.2 : V) := hv.symm
          rw [this, map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr p.1.2,
            zero_add]
        rw [hmk]
        simp [secQ, Submodule.quotientEquivOfIsCompl]
      change v = (p.1 : V) + secQ (S.mkQ v)
      rw [hsec]; exact hv.symm
    have hsplit : ∀ z : PlaceFiber φ V,
        z = placeFiberMap φ S.subtype (placeFiberMap φ projS z) +
          placeFiberMap φ secQ (placeFiberMap φ S.mkQ z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a v =>
        simp only [placeFiberMap_tmul, Submodule.subtype_apply]
        rw [← TensorProduct.tmul_add]
        congr 1
        exact hdecomp v
      | add x y hx' hy' =>
        simp only [map_add]
        conv_lhs => rw [hx', hy']
        abel
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hx' := hsplit x
    rw [hx, map_zero, add_zero] at hx'
    exact ⟨placeFiberMap φ projS x, hx'.symm⟩
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change ((placeFiberMap φ S.mkQ).comp (placeFiberMap φ S.subtype)) x = 0
    have hz : (S.mkQ).comp S.subtype = 0 := by
      ext ⟨v, hv⟩
      exact (Submodule.Quotient.mk_eq_zero S).mpr hv
    rw [← placeFiberMap_comp, hz, placeFiberMap_zero, LinearMap.zero_apply]

/-- Base change of a `K`-linear equivalence `e : V ≃ₗ[K] W` to `PlaceFiber`. -/
noncomputable def placeFiberEquiv (e : V ≃ₗ[K] W) : PlaceFiber φ V ≃ₗ[𝕜] PlaceFiber φ W :=
  LinearEquiv.ofLinearMap (placeFiberMap φ e.toLinearMap) (placeFiberMap φ e.symm.toLinearMap)
    (by rw [← placeFiberMap_comp]; simp) (by rw [← placeFiberMap_comp]; simp)

@[simp]
lemma placeFiberEquiv_tmul (e : V ≃ₗ[K] W) (a : ScalarLift φ) (v : V) :
    placeFiberEquiv φ e (a ⊗ₜ[K] v) = a ⊗ₜ[K] e v := by
  dsimp only [placeFiberEquiv]
  simp

@[simp]
lemma placeFiberEquiv_symm_tmul (e : V ≃ₗ[K] W) (a : ScalarLift φ) (w : W) :
    (placeFiberEquiv φ e).symm (a ⊗ₜ[K] w) = a ⊗ₜ[K] e.symm w := by
  dsimp only [placeFiberEquiv]
  simp

private noncomputable def placeFiberSelfTo : PlaceFiber φ K →ₗ[𝕜] 𝕜 :=
  let toK : PlaceFiber φ K →ₗ[K] ScalarLift φ :=
    TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun k ↦ algebraMap K (ScalarLift φ) k * a
            map_add' := fun k₁ k₂ ↦ by rw [map_add, add_mul]
            map_smul' := fun r k ↦ by
              simp only [RingHom.id_apply, smul_eq_mul, map_mul, Algebra.smul_def]
              ring }
        map_add' := fun a₁ a₂ ↦ by apply LinearMap.ext; intro k; simp [mul_add]
        map_smul' := fun r a ↦ by
          apply LinearMap.ext; intro k
          simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            Algebra.smul_def]
          ring }
  { toFun := fun x ↦ ScalarLift.ringEquiv (toK x)
    map_add' := fun x y ↦ by rw [map_add, map_add]
    map_smul' := fun c x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul a k =>
        have hc : c • (a ⊗ₜ[K] k) = (c • a) ⊗ₜ[K] k := by
          rw [← TensorProduct.smul_tmul']
        rw [hc]
        simp only [RingHom.id_apply, toK, TensorProduct.lift.tmul, LinearMap.coe_mk,
          AddHom.coe_mk, ScalarLift.ringEquiv_apply, ScalarLift.val_mul, ScalarLift.val_smul_eq,
          smul_eq_mul]
        ring
      | add x y hx hy =>
        simp only [smul_add, map_add, smul_eq_mul] at hx hy ⊢
        rw [hx, hy, mul_add] }

private noncomputable def placeFiberSelfInv : 𝕜 →ₗ[𝕜] PlaceFiber φ K where
  toFun c := ScalarLift.of c ⊗ₜ[K] 1
  map_add' c₁ c₂ := by
    have : ScalarLift.of (φ := φ) (c₁ + c₂) = ScalarLift.of c₁ + ScalarLift.of c₂ := by ext; simp
    rw [this, TensorProduct.add_tmul]
  map_smul' c₁ c₂ := by
    simp only [RingHom.id_apply, smul_eq_mul]
    have h1 : ScalarLift.of (φ := φ) (c₁ * c₂) =
        (algebraMap 𝕜 (ScalarLift φ) c₁) • ScalarLift.of c₂ := by ext; simp
    rw [h1, ← TensorProduct.smul_tmul', algebraMap_smul]

/-- Canonical `𝕜`-linear isomorphism `PlaceFiber φ K ≃ₗ[𝕜] 𝕜`. -/
noncomputable def placeFiberSelf : PlaceFiber φ K ≃ₗ[𝕜] 𝕜 :=
  LinearEquiv.ofLinearMap (placeFiberSelfTo φ) (placeFiberSelfInv φ)
    (by
      apply LinearMap.ext
      intro c
      simp [placeFiberSelfTo, placeFiberSelfInv])
    (by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a k =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, placeFiberSelfTo,
          placeFiberSelfInv, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          ScalarLift.ringEquiv_apply, ScalarLift.val_mul, ScalarLift.algebraMap_K_val]
        have ha : ScalarLift.of (φ := φ) (φ k * a.val) = k • a := by
          ext; simp [Algebra.smul_def]
        rw [ha, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      | add x y hx hy =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at hx hy ⊢
        rw [hx, hy])

@[simp]
lemma placeFiberSelf_tmul (a : ScalarLift φ) (k : K) :
    placeFiberSelf φ (a ⊗ₜ[K] k) = a.val * φ k := by
  dsimp only [placeFiberSelf, placeFiberSelfTo]
  simp [mul_comm]

@[simp]
lemma placeFiberSelf_symm_apply (c : 𝕜) :
    (placeFiberSelf φ).symm c = ScalarLift.of c ⊗ₜ[K] 1 := by
  dsimp only [placeFiberSelf, placeFiberSelfInv]
  rfl

private noncomputable def placeFiberPiTo {ι : Type*} :
    PlaceFiber φ (ι → K) →ₗ[𝕜] (ι → 𝕜) :=
  let toK : PlaceFiber φ (ι → K) →ₗ[K] (ι → ScalarLift φ) :=
    TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun f i ↦ algebraMap K (ScalarLift φ) (f i) * a
            map_add' := fun f₁ f₂ ↦ by ext i; simp [add_mul]
            map_smul' := fun r f ↦ by
              ext i
              simp only [RingHom.id_apply]
              rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, Algebra.smul_def, mul_assoc] }
        map_add' := fun a₁ a₂ ↦ by apply LinearMap.ext; intro f; ext i; simp [mul_add]
        map_smul' := fun r a ↦ by
          apply LinearMap.ext; intro f; ext i
          simp only [RingHom.id_apply]
          rw [LinearMap.smul_apply, Pi.smul_apply]
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm] }
  { toFun := fun x i ↦ ScalarLift.ringEquiv (toK x i)
    map_add' := fun x y ↦ by ext i; simp [map_add]
    map_smul' := fun c x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul a f =>
        have hc : c • (a ⊗ₜ[K] f) = (c • a) ⊗ₜ[K] f := by
          rw [← TensorProduct.smul_tmul']
        rw [hc]
        ext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, toK, TensorProduct.lift.tmul,
          LinearMap.coe_mk, AddHom.coe_mk, ScalarLift.ringEquiv_apply, ScalarLift.val_mul,
          ScalarLift.val_smul_eq]
        ring
      | add x y hx hy =>
        simp only [smul_add, map_add] at hx hy ⊢
        ext i
        have hxi := congrFun hx i
        have hyi := congrFun hy i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hxi hyi ⊢
        rw [map_add, map_add, hxi, hyi, mul_add] }

private noncomputable def placeFiberPiInv {ι : Type*} [Fintype ι] :
    (ι → 𝕜) →ₗ[𝕜] PlaceFiber φ (ι → K) := by
  classical
  exact
    { toFun := fun g ↦ ∑ i : ι, ScalarLift.of (g i) ⊗ₜ[K] Pi.single i (1 : K)
      map_add' := fun g₁ g₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h : ScalarLift.of (φ := φ) (g₁ i + g₂ i) =
            ScalarLift.of (g₁ i) + ScalarLift.of (g₂ i) := by ext; simp
        rw [Pi.add_apply, h, TensorProduct.add_tmul]
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h : ScalarLift.of (φ := φ) ((c • g) i) =
            (algebraMap 𝕜 (ScalarLift φ) c) • ScalarLift.of (g i) := by ext; simp
        rw [h, ← TensorProduct.smul_tmul', algebraMap_smul] }

/-- Canonical `𝕜`-linear isomorphism `PlaceFiber φ (ι → K) ≃ₗ[𝕜] (ι → 𝕜)` for finite `ι`. -/
noncomputable def placeFiberPi {ι : Type*} [Fintype ι] :
    PlaceFiber φ (ι → K) ≃ₗ[𝕜] (ι → 𝕜) :=
  LinearEquiv.ofLinearMap (placeFiberPiTo φ) (placeFiberPiInv φ)
    (by
      classical
      apply LinearMap.ext
      intro g
      ext j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, placeFiberPiTo, placeFiberPiInv,
        LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply, TensorProduct.lift.tmul,
        ScalarLift.ringEquiv_apply, ScalarLift.val_mul, ScalarLift.algebraMap_K_val]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj)
    (by
      classical
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a f =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, placeFiberPiTo, placeFiberPiInv,
          LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul, ScalarLift.ringEquiv_apply,
          ScalarLift.val_mul, ScalarLift.algebraMap_K_val]
        have hf : f = ∑ i : ι, f i • Pi.single i (1 : K) := by
          ext j
          simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hf, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfi : ScalarLift.of (φ := φ) (φ (f i) * a.val) = f i • a := by
          ext; simp [Algebra.smul_def]
        rw [hfi, TensorProduct.smul_tmul]
      | add x y hx hy =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at hx hy ⊢
        rw [hx, hy])

@[simp]
lemma placeFiberPi_tmul {ι : Type*} [Fintype ι] (a : ScalarLift φ) (f : ι → K) (i : ι) :
    placeFiberPi φ (a ⊗ₜ[K] f) i = a.val * φ (f i) := by
  dsimp only [placeFiberPi, placeFiberPiTo]
  simp [mul_comm]

/-- Canonical `𝕜`-linear isomorphism
`PlaceFiber φ (V₁ × V₂) ≃ₗ[𝕜] PlaceFiber φ V₁ × PlaceFiber φ V₂`. -/
noncomputable def placeFiberProd :
    PlaceFiber φ (V₁ × V₂) ≃ₗ[𝕜] PlaceFiber φ V₁ × PlaceFiber φ V₂ :=
  LinearEquiv.ofLinearMap
    ((placeFiberMap φ (LinearMap.fst K V₁ V₂)).prod (placeFiberMap φ (LinearMap.snd K V₁ V₂)))
    ((placeFiberMap φ (LinearMap.inl K V₁ V₂)).coprod (placeFiberMap φ (LinearMap.inr K V₁ V₂)))
    (by
      apply LinearMap.ext
      rintro ⟨x₁, x₂⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.prod_apply,
        LinearMap.coprod_apply, map_add]
      have h1 : placeFiberMap φ (LinearMap.fst K V₁ V₂)
          (placeFiberMap φ (LinearMap.inl K V₁ V₂) x₁) = x₁ := by
        rw [← LinearMap.comp_apply, ← placeFiberMap_comp]; simp
      have h2 : placeFiberMap φ (LinearMap.fst K V₁ V₂)
          (placeFiberMap φ (LinearMap.inr K V₁ V₂) x₂) = 0 := by
        rw [← LinearMap.comp_apply, ← placeFiberMap_comp]
        have hz : (LinearMap.fst K V₁ V₂).comp (LinearMap.inr K V₁ V₂) = 0 := by ext; simp
        rw [hz, placeFiberMap_zero, LinearMap.zero_apply]
      have h3 : placeFiberMap φ (LinearMap.snd K V₁ V₂)
          (placeFiberMap φ (LinearMap.inl K V₁ V₂) x₁) = 0 := by
        rw [← LinearMap.comp_apply, ← placeFiberMap_comp]
        have hz : (LinearMap.snd K V₁ V₂).comp (LinearMap.inl K V₁ V₂) = 0 := by ext; simp
        rw [hz, placeFiberMap_zero, LinearMap.zero_apply]
      have h4 : placeFiberMap φ (LinearMap.snd K V₁ V₂)
          (placeFiberMap φ (LinearMap.inr K V₁ V₂) x₂) = x₂ := by
        rw [← LinearMap.comp_apply, ← placeFiberMap_comp]; simp
      simp only [Function.prod, h1, h2, h3, h4, Prod.mk_add_mk, add_zero, zero_add])
    (by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a v =>
        simp [← TensorProduct.tmul_add]
      | add x y hx hy =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at hx hy ⊢
        rw [hx, hy])

@[simp]
lemma placeFiberProd_tmul (a : ScalarLift φ) (v₁ : V₁) (v₂ : V₂) :
    placeFiberProd φ (a ⊗ₜ[K] (v₁, v₂)) = (a ⊗ₜ[K] v₁, a ⊗ₜ[K] v₂) := by
  dsimp only [placeFiberProd]
  simp

@[simp]
lemma placeFiberProd_symm_pair (x₁ : PlaceFiber φ V₁) (x₂ : PlaceFiber φ V₂) :
    (placeFiberProd φ).symm (x₁, x₂) =
      placeFiberMap φ (LinearMap.inl K V₁ V₂) x₁ + placeFiberMap φ (LinearMap.inr K V₁ V₂) x₂ := by
  dsimp only [placeFiberProd]
  simp [LinearMap.coprod_apply]

private noncomputable def dualScalarLiftEquiv :
    Module.Dual (ScalarLift φ) (PlaceFiber φ V) ≃ₗ[𝕜] Module.Dual 𝕜 (PlaceFiber φ V) where
  toFun f :=
    { toFun := fun x ↦ ScalarLift.ringEquiv (f x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        have hc : c • x = (algebraMap 𝕜 (ScalarLift φ) c) • x := by rw [algebraMap_smul]
        rw [hc, map_smul, smul_eq_mul, map_mul, RingHom.id_apply, ScalarLift.ringEquiv_apply,
          ScalarLift.algebraMap_scalar_val, ← smul_eq_mul] }
  invFun g :=
    { toFun := fun x ↦ ScalarLift.ringEquiv.symm (g x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        have hc : c • x = c.val • x := ScalarLift.smul_module_eq_val_smul c x
        rw [hc, map_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
        ext; simp }
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp
  map_add' f g := by ext x; simp
  map_smul' c f := by
    ext x
    change ScalarLift.ringEquiv ((c • f) x) = c * ScalarLift.ringEquiv (f x)
    have hsmul : (c • f) x = (algebraMap 𝕜 (ScalarLift φ) c) * f x := by
      rw [LinearMap.smul_apply, Algebra.smul_def]
    rw [hsmul, map_mul, ScalarLift.ringEquiv_apply, ScalarLift.algebraMap_scalar_val]

private lemma dualScalarLiftEquiv_apply (f : Module.Dual (ScalarLift φ) (PlaceFiber φ V))
    (x : PlaceFiber φ V) :
    dualScalarLiftEquiv φ f x = (f x).val := by
  simp [dualScalarLiftEquiv]

/-- Canonical `𝕜`-linear isomorphism
`PlaceFiber φ (Module.Dual K V) ≃ₗ[𝕜] Module.Dual 𝕜 (PlaceFiber φ V)`. -/
noncomputable def placeFiberDual [FiniteDimensional K V] :
    PlaceFiber φ (Module.Dual K V) ≃ₗ[𝕜] Module.Dual 𝕜 (PlaceFiber φ V) :=
  ((TensorProduct.isBaseChange K V (ScalarLift φ)).toDualBaseChange.restrictScalars 𝕜).trans
    (dualScalarLiftEquiv φ)

@[simp]
lemma placeFiberDual_tmul_tmul [FiniteDimensional K V] (a b : ScalarLift φ)
    (f : Module.Dual K V) (v : V) :
    placeFiberDual φ (a ⊗ₜ[K] f) (b ⊗ₜ[K] v) = a.val * b.val * φ (f v) := by
  have hb : b ⊗ₜ[K] v = b • (TensorProduct.mk K (ScalarLift φ) V 1 v) := by
    rw [TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  dsimp only [placeFiberDual]
  rw [LinearEquiv.trans_apply, dualScalarLiftEquiv_apply, LinearEquiv.restrictScalars_apply,
    hb, map_smul, smul_eq_mul, IsBaseChange.toDualBaseChange_tmul, ScalarLift.val_mul,
    ScalarLift.val_mul, ScalarLift.algebraMap_K_val]
  ring

private noncomputable def changeBaseTensorEquiv (A B : Type*) [AddCommGroup A]
    [Module (ScalarLift φ) A] [Module 𝕜 A] [IsScalarTower 𝕜 (ScalarLift φ) A]
    [AddCommGroup B] [Module (ScalarLift φ) B] [Module 𝕜 B] [IsScalarTower 𝕜 (ScalarLift φ) B] :
    A ⊗[ScalarLift φ] B ≃ₗ[𝕜] A ⊗[𝕜] B :=
  LinearEquiv.ofLinearMap
    ((TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun b ↦ a ⊗ₜ[𝕜] b
            map_add' := fun b₁ b₂ ↦ by simp [TensorProduct.tmul_add]
            map_smul' := fun s b ↦ by
              simp only [RingHom.id_apply, ScalarLift.smul_module_eq_val_smul,
                TensorProduct.tmul_smul] }
        map_add' := fun a₁ a₂ ↦ by
          apply LinearMap.ext; intro b; simp [TensorProduct.add_tmul]
        map_smul' := fun s a ↦ by
          apply LinearMap.ext; intro b
          simp only [RingHom.id_apply]
          rw [LinearMap.smul_apply]
          simp only [LinearMap.coe_mk, AddHom.coe_mk, ScalarLift.smul_module_eq_val_smul]
          rw [← TensorProduct.smul_tmul'] }).restrictScalars 𝕜)
    (TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun b ↦ a ⊗ₜ[ScalarLift φ] b
            map_add' := fun b₁ b₂ ↦ by simp [TensorProduct.tmul_add]
            map_smul' := fun c b ↦ by
              have hb : c • b = (algebraMap 𝕜 (ScalarLift φ) c) • b := by rw [algebraMap_smul]
              simp only [RingHom.id_apply]
              rw [hb, TensorProduct.tmul_smul, algebraMap_smul] }
        map_add' := fun a₁ a₂ ↦ by
          apply LinearMap.ext; intro b; simp [TensorProduct.add_tmul]
        map_smul' := fun c a ↦ by
          apply LinearMap.ext; intro b
          have ha : c • a = (algebraMap 𝕜 (ScalarLift φ) c) • a := by rw [algebraMap_smul]
          simp only [RingHom.id_apply]
          rw [LinearMap.smul_apply]
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [ha, ← TensorProduct.smul_tmul', algebraMap_smul] })
    (by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add x y hx hy =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at hx hy ⊢
        rw [hx, hy])
    (by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add x y hx hy =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at hx hy ⊢
        rw [hx, hy])

omit [NumberField K] in
private lemma changeBaseTensorEquiv_tmul (A B : Type*) [AddCommGroup A]
    [Module (ScalarLift φ) A] [Module 𝕜 A] [IsScalarTower 𝕜 (ScalarLift φ) A]
    [AddCommGroup B] [Module (ScalarLift φ) B] [Module 𝕜 B] [IsScalarTower 𝕜 (ScalarLift φ) B]
    (a : A) (b : B) :
    changeBaseTensorEquiv φ A B (a ⊗ₜ[ScalarLift φ] b) = a ⊗ₜ[𝕜] b := by
  dsimp only [changeBaseTensorEquiv]
  rfl

/-- Canonical `𝕜`-linear isomorphism
`PlaceFiber φ (V₁ ⊗[K] V₂) ≃ₗ[𝕜] PlaceFiber φ V₁ ⊗[𝕜] PlaceFiber φ V₂`. -/
noncomputable def placeFiberTensor :
    PlaceFiber φ (V₁ ⊗[K] V₂) ≃ₗ[𝕜] PlaceFiber φ V₁ ⊗[𝕜] PlaceFiber φ V₂ :=
  let e₁ : PlaceFiber φ (V₁ ⊗[K] V₂) ≃ₗ[𝕜]
      (PlaceFiber φ V₁) ⊗[ScalarLift φ] (PlaceFiber φ V₂) :=
    ((TensorProduct.AlgebraTensorModule.assoc K K (ScalarLift φ) (ScalarLift φ)
      V₁ V₂).symm.trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange K (ScalarLift φ) (ScalarLift φ)
        (PlaceFiber φ V₁) V₂).symm).restrictScalars 𝕜
  e₁.trans (changeBaseTensorEquiv φ (PlaceFiber φ V₁) (PlaceFiber φ V₂))

@[simp]
lemma placeFiberTensor_tmul_tmul (a : ScalarLift φ) (v₁ : V₁) (v₂ : V₂) :
    placeFiberTensor φ (a ⊗ₜ[K] (v₁ ⊗ₜ[K] v₂)) = (a ⊗ₜ[K] v₁) ⊗ₜ[𝕜] (1 ⊗ₜ[K] v₂) := by
  dsimp only [placeFiberTensor]
  rw [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.assoc_symm_tmul]
  change changeBaseTensorEquiv φ (PlaceFiber φ V₁) (PlaceFiber φ V₂)
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange K (ScalarLift φ) (ScalarLift φ)
      (PlaceFiber φ V₁) V₂).symm ((a ⊗ₜ[K] v₁) ⊗ₜ[K] v₂)) = _
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, changeBaseTensorEquiv_tmul]

@[simp]
lemma placeFiberTensor_symm_tmul_tmul (a b : ScalarLift φ) (v₁ : V₁) (v₂ : V₂) :
    (placeFiberTensor φ).symm ((a ⊗ₜ[K] v₁) ⊗ₜ[𝕜] (b ⊗ₜ[K] v₂)) =
      (a * b) ⊗ₜ[K] (v₁ ⊗ₜ[K] v₂) := by
  apply (placeFiberTensor φ).injective
  rw [LinearEquiv.apply_symm_apply, placeFiberTensor_tmul_tmul]
  have hab : a * b = (algebraMap 𝕜 (ScalarLift φ) b.val) • a := by
    ext; simp [mul_comm]
  have hb : b = (algebraMap 𝕜 (ScalarLift φ) b.val) • (1 : ScalarLift φ) := by
    ext; simp
  have hL : (a * b) ⊗ₜ[K] v₁ = b.val • (a ⊗ₜ[K] v₁) := by
    rw [hab, ← TensorProduct.smul_tmul', algebraMap_smul]
  have hR : b ⊗ₜ[K] v₂ = b.val • ((1 : ScalarLift φ) ⊗ₜ[K] v₂) := by
    conv_lhs => rw [hb]
    rw [← TensorProduct.smul_tmul', algebraMap_smul]
  rw [hL, hR, TensorProduct.smul_tmul, TensorProduct.tmul_smul]

end PlaceFiber

section ExteriorWrapSection

variable {K 𝕜 : Type*} [Field K] [NumberField K] [RCLike 𝕜]

private structure ExteriorWrap (φ : K →+* 𝕜) (V : Type*) [AddCommGroup V] [Module K V]
    (n : ℕ) where
  of ::
  val : ⋀[𝕜]^n (PlaceFiber φ V)

namespace ExteriorWrap

variable {φ : K →+* 𝕜} {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ}

private def equivFun : ExteriorWrap φ V n ≃ ⋀[𝕜]^n (PlaceFiber φ V) where
  toFun := val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl

private instance : AddCommGroup (ExteriorWrap φ V n) :=
  fast_instance% (equivFun (φ := φ) (V := V) (n := n)).addCommGroup

private lemma val_add (x y : ExteriorWrap φ V n) : (x + y).val = x.val + y.val := rfl

private instance : Module 𝕜 (ExteriorWrap φ V n) where
  smul c x := of (c • x.val)
  one_smul x := congrArg of (one_smul 𝕜 x.val)
  mul_smul c₁ c₂ x := congrArg of (mul_smul c₁ c₂ x.val)
  smul_zero c := congrArg of (smul_zero c)
  smul_add c x y := congrArg of (smul_add c x.val y.val)
  add_smul c₁ c₂ x := congrArg of (add_smul c₁ c₂ x.val)
  zero_smul x := congrArg of (zero_smul 𝕜 x.val)

private instance : Module (ScalarLift φ) (ExteriorWrap φ V n) where
  smul s x := of (s.val • x.val)
  one_smul x := congrArg of (by simp)
  mul_smul s₁ s₂ x := congrArg of (by simp [mul_smul]; rfl)
  smul_zero s := congrArg of (smul_zero s.val)
  smul_add s x y := congrArg of (smul_add s.val x.val y.val)
  add_smul s₁ s₂ x := congrArg of (by rw [ScalarLift.val_add, add_smul]; rfl)
  zero_smul x := congrArg of (by simp)

private instance : IsScalarTower 𝕜 (ScalarLift φ) (ExteriorWrap φ V n) where
  smul_assoc c s x := congrArg of (by rw [ScalarLift.val_smul_eq, mul_smul]; rfl)

private def toKLinear : ExteriorWrap φ V n ≃ₗ[𝕜] ⋀[𝕜]^n (PlaceFiber φ V) where
  toFun := val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end ExteriorWrap

end ExteriorWrapSection

section Exterior

variable {K 𝕜 V : Type*} [Field K] [NumberField K] [RCLike 𝕜] (φ : K →+* 𝕜)
variable [AddCommGroup V] [Module K V]

private noncomputable def exteriorFromK (n : ℕ) :
    ⋀[𝕜]^n (PlaceFiber φ V) →ₗ[𝕜] ⋀[ScalarLift φ]^n (PlaceFiber φ V) :=
  _root_.exteriorPower.alternatingMapLinearEquiv
    { toFun := _root_.exteriorPower.ιMulti (ScalarLift φ) n
      map_update_add' := fun m i x y ↦
        (_root_.exteriorPower.ιMulti (ScalarLift φ) n).map_update_add m i x y
      map_update_smul' := fun m i c x ↦ by
        have hc : c • x = (algebraMap 𝕜 (ScalarLift φ) c) • x := by rw [algebraMap_smul]
        rw [hc, (_root_.exteriorPower.ιMulti (ScalarLift φ) n).map_update_smul,
          RingHom.id_apply, algebraMap_smul]
      map_eq_zero_of_eq' := fun v i j hm hij ↦
        (_root_.exteriorPower.ιMulti (ScalarLift φ) n).map_eq_zero_of_eq v hm hij }

private lemma exteriorFromK_ιMulti (n : ℕ) (v : Fin n → PlaceFiber φ V) :
    exteriorFromK φ n (_root_.exteriorPower.ιMulti 𝕜 n v) =
      _root_.exteriorPower.ιMulti (ScalarLift φ) n v :=
  _root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

private noncomputable def exteriorToWrap (n : ℕ) :
    ⋀[ScalarLift φ]^n (PlaceFiber φ V) →ₗ[ScalarLift φ] ExteriorWrap φ V n :=
  _root_.exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v ↦ ExteriorWrap.of (_root_.exteriorPower.ιMulti 𝕜 n v)
      map_update_add' := fun m i x y ↦
        congrArg ExteriorWrap.of
          ((_root_.exteriorPower.ιMulti 𝕜 n).map_update_add m i x y)
      map_update_smul' := fun m i s x ↦ by
        rw [ScalarLift.smul_module_eq_val_smul]
        exact congrArg ExteriorWrap.of
          ((_root_.exteriorPower.ιMulti 𝕜 n).map_update_smul m i s.val x)
      map_eq_zero_of_eq' := fun v i j hm hij ↦
        congrArg ExteriorWrap.of
          ((_root_.exteriorPower.ιMulti 𝕜 n).map_eq_zero_of_eq v hm hij) }

private lemma exteriorToWrap_ιMulti (n : ℕ) (v : Fin n → PlaceFiber φ V) :
    exteriorToWrap φ n (_root_.exteriorPower.ιMulti (ScalarLift φ) n v) =
      ExteriorWrap.of (_root_.exteriorPower.ιMulti 𝕜 n v) :=
  _root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

private noncomputable def exteriorToK (n : ℕ) :
    ⋀[ScalarLift φ]^n (PlaceFiber φ V) →ₗ[𝕜] ⋀[𝕜]^n (PlaceFiber φ V) :=
  ExteriorWrap.toKLinear.toLinearMap.comp ((exteriorToWrap φ n).restrictScalars 𝕜)

private lemma exteriorToK_ιMulti (n : ℕ) (v : Fin n → PlaceFiber φ V) :
    exteriorToK φ n (_root_.exteriorPower.ιMulti (ScalarLift φ) n v) =
      _root_.exteriorPower.ιMulti 𝕜 n v := by
  dsimp only [exteriorToK]
  rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, exteriorToWrap_ιMulti]
  rfl

/-- Canonical `𝕜`-linear isomorphism `PlaceFiber φ (⋀[K]^n V) ≃ₗ[𝕜] ⋀[𝕜]^n (PlaceFiber φ V)`. -/
noncomputable def placeFiberExteriorPower (n : ℕ) :
    PlaceFiber φ (⋀[K]^n V) ≃ₗ[𝕜] ⋀[𝕜]^n (PlaceFiber φ V) :=
  let eS : PlaceFiber φ (⋀[K]^n V) ≃ₗ[𝕜] ⋀[ScalarLift φ]^n (PlaceFiber φ V) :=
    (TauCeti.exteriorPower.equivBaseChange (ScalarLift φ) n).symm.restrictScalars 𝕜
  have hleft : (exteriorToK φ n).comp (exteriorFromK φ n) = LinearMap.id := by
    apply _root_.exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
      LinearMap.comp_apply, LinearMap.id_apply, exteriorFromK_ιMulti, exteriorToK_ιMulti]
  have hright : (exteriorFromK φ n).comp (exteriorToK φ n) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hx : x ∈ (⊤ : Submodule (ScalarLift φ) (⋀[ScalarLift φ]^n (PlaceFiber φ V))) := trivial
    rw [← _root_.exteriorPower.ιMulti_span (ScalarLift φ) n (PlaceFiber φ V)] at hx
    induction hx using Submodule.span_induction with
    | mem _ hv =>
      obtain ⟨v, rfl⟩ := hv
      rw [LinearMap.comp_apply, LinearMap.id_apply, exteriorToK_ιMulti, exteriorFromK_ιMulti]
    | zero => simp
    | add _ _ _ _ ha hb =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at ha hb ⊢
      rw [map_add, map_add, ha, hb]
    | smul s y _ hy =>
      rw [ScalarLift.smul_module_eq_val_smul, LinearMap.comp_apply, map_smul, map_smul,
        ← LinearMap.comp_apply, hy, LinearMap.id_apply, LinearMap.id_apply]
  let eR : ⋀[ScalarLift φ]^n (PlaceFiber φ V) ≃ₗ[𝕜] ⋀[𝕜]^n (PlaceFiber φ V) :=
    { toLinearMap := exteriorToK φ n
      invFun := exteriorFromK φ n
      left_inv := fun x ↦ LinearMap.congr_fun hright x
      right_inv := fun y ↦ LinearMap.congr_fun hleft y }
  eS.trans eR

@[simp]
lemma placeFiberExteriorPower_tmul_ιMulti (n : ℕ) (a : ScalarLift φ) (v : Fin n → V) :
    placeFiberExteriorPower φ n (a ⊗ₜ[K] _root_.exteriorPower.ιMulti K n v) =
      a.val • _root_.exteriorPower.ιMulti 𝕜 n (fun i ↦ (1 : ScalarLift φ) ⊗ₜ[K] v i) := by
  dsimp only [placeFiberExteriorPower]
  rw [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, ScalarLift.smul_module_eq_val_smul,
    map_smul]
  change a.val • exteriorToK φ n (_root_.exteriorPower.ιMulti (ScalarLift φ) n _) = _
  rw [exteriorToK_ιMulti]

/-- Canonical `𝕜`-linear isomorphism
`PlaceFiber φ (V ⧸ S) ≃ₗ[𝕜] PlaceFiber φ V ⧸ range (S.subtype)`. -/
noncomputable def placeFiberQuotient (S : Submodule K V) :
    PlaceFiber φ (V ⧸ S) ≃ₗ[𝕜] PlaceFiber φ V ⧸ LinearMap.range (placeFiberMap φ S.subtype) :=
  (LinearMap.quotKerEquivOfSurjective (placeFiberMap φ S.mkQ)
    (placeFiberMap_surjective φ S.mkQ_surjective)).symm.trans
    (Submodule.quotEquivOfEq _ _ (ker_placeFiberMap_mkQ φ S))

@[simp]
lemma placeFiberQuotient_tmul_mk (S : Submodule K V) (a : ScalarLift φ) (v : V) :
    placeFiberQuotient φ S (a ⊗ₜ[K] Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (a ⊗ₜ[K] v) := by
  dsimp only [placeFiberQuotient]
  rw [LinearEquiv.trans_apply, ← Submodule.mkQ_apply S v, ← placeFiberMap_tmul φ S.mkQ a v,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk]

end Exterior

/-- Real finite dimensionality of `PlaceFiber φ V` for a complex embedding `φ : K →+* ℂ`. -/
instance instFiniteDimensionalPlaceFiberReal {K V : Type*} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (φ : K →+* ℂ) :
    FiniteDimensional ℝ (PlaceFiber φ V) := by
  have _ : FiniteDimensional ℂ (PlaceFiber φ V) := instFiniteDimensionalPlaceFiber φ
  exact Module.Finite.trans ℂ (PlaceFiber φ V)

end PaperLib.AlgebraicGeometry.Hermitian
