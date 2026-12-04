module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Topology.VectorBundle.IdempotentRange

import PaperLib.Topology.VectorBundle.Eigenbundle
import TauCeti.RingTheory.Idempotents.SquareRootOne

/-!
# Topological Eigenbundles of Continuous Banach-Space Involutions

Given a continuous family `T : B → F →L[𝕜] F` of bounded linear involutions (`T x * T x = 1`) on a
Banach space `F` over a nontrivially normed field `𝕜` in which `2` is invertible, the even and odd
spectral projections `evenProjCLM T x = ⅟2 • (1 + T x)` and `oddProjCLM T x = ⅟2 • (1 - T x)` are
continuous families of bounded idempotents with ranges equal to the `+1`- and `-1`-eigenspaces of
`T x`. Without any finite-dimensionality assumption on `F`, Kato's intertwining operators furnish
local continuous linear equivalences between nearby eigenspaces, automatic local constancy of their
finite dimensions, topological fiber and vector bundle structures on `(evenProjCLM T x).range` and
`(oddProjCLM T x).range` (unconditionally over any preconnected base `B`), and a total-space
Whitney sum homeomorphism `evenOddEigenHomeomorph` onto `B × F`.

## Main declarations

* `Bundle.evenProjCLM`, `Bundle.oddProjCLM`, `Bundle.evenOddEigenHomeomorph`: continuous even and
  odd spectral projections on `F` and the total-space Whitney sum homeomorphism onto `B × F`.
* `ContinuousLinearMap.isLocallyConstant_nonempty_continuousLinearEquiv_range`,
  `ContinuousLinearMap.nonempty_continuousLinearEquiv_range_of_preconnected`: local constancy and
  preconnected global existence of range continuous linear equivalences for continuous idempotent
  families on Banach spaces.
* `Bundle.isLocallyConstant_finrank_evenProjCLM_range`,
  `Bundle.isLocallyConstant_finrank_oddProjCLM_range`: automatic local constancy of `±1`-eigenspace
  finite dimensions without finite-dimensionality of `F`.
* `Bundle.evenEigenFiberBundle`, `Bundle.evenEigenVectorBundle`, `Bundle.oddEigenFiberBundle`,
  `Bundle.oddEigenVectorBundle`, `Bundle.evenEigenFiberBundleOfPreconnected`,
  `Bundle.evenEigenVectorBundleOfPreconnected`, `Bundle.oddEigenFiberBundleOfPreconnected`,
  `Bundle.oddEigenVectorBundleOfPreconnected`: topological fiber and vector bundle structures on the
  `+1`- and `-1`-eigenbundles.
* `Bundle.shearInvolutionCLM`, `Bundle.evenEigenVectorBundle_shearInvolutionCLM`: non-constant
  moving shear-reflection family on `ℝ × ℝ` with moving rank-one `+1`-eigenbundle `ℝ ∙ (x, 1)`.
-/

@[expose] public section

open Filter Set Topology

namespace ContinuousLinearMap

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Existence of `(p x₀).range ≃L[𝕜] (p x).range` is locally constant on `B` for any continuous
family `p` of idempotents on a Banach space `F`. -/
theorem isLocallyConstant_nonempty_continuousLinearEquiv_range {p : B → F →L[𝕜] F}
    (hp : Continuous p) (hidem : ∀ x, IsIdempotentElem (p x)) (x₀ : B) :
    IsLocallyConstant fun x : B ↦ Nonempty ((p x₀).range ≃L[𝕜] (p x).range) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  filter_upwards [TauCeti.eventually_nonempty_continuousLinearEquiv_range hp hidem y] with x ⟨e⟩
  exact propext ⟨fun ⟨φ⟩ ↦ ⟨φ.trans e.symm⟩, fun ⟨ψ⟩ ↦ ⟨ψ.trans e⟩⟩

/-- Over preconnected `B`, every `(p x).range` of a continuous idempotent family on `F` is
continuously `𝕜`-linearly isomorphic to `(p x₀).range`. -/
theorem nonempty_continuousLinearEquiv_range_of_preconnected [PreconnectedSpace B]
    {p : B → F →L[𝕜] F} (hp : Continuous p) (hidem : ∀ x, IsIdempotentElem (p x)) (x₀ x : B) :
    Nonempty ((p x₀).range ≃L[𝕜] (p x).range) :=
  ((isLocallyConstant_nonempty_continuousLinearEquiv_range hp hidem x₀
    |>.apply_eq_of_preconnectedSpace x x₀)).mpr ⟨ContinuousLinearEquiv.refl 𝕜 (p x₀).range⟩

end ContinuousLinearMap

namespace Bundle

section BanachInvolutionProjections

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [Invertible (2 : 𝕜)]

/-- Even continuous linear projection `⅟2 • (1 + T x)` of `T : B → F →L[𝕜] F`. -/
def evenProjCLM (T : B → F →L[𝕜] F) (x : B) : F →L[𝕜] F := (⅟(2 : 𝕜)) • (1 + T x)

/-- Odd continuous linear projection `⅟2 • (1 - T x)` of `T : B → F →L[𝕜] F`. -/
def oddProjCLM (T : B → F →L[𝕜] F) (x : B) : F →L[𝕜] F := (⅟(2 : 𝕜)) • (1 - T x)

/-- Definitional formula for `Bundle.evenProjCLM`. -/
theorem evenProjCLM_def (T : B → F →L[𝕜] F) (x : B) :
    evenProjCLM T x = (⅟(2 : 𝕜)) • (1 + T x) := rfl

/-- Definitional formula for `Bundle.oddProjCLM`. -/
theorem oddProjCLM_def (T : B → F →L[𝕜] F) (x : B) :
    oddProjCLM T x = (⅟(2 : 𝕜)) • (1 - T x) := rfl

/-- Pointwise evaluation of `Bundle.evenProjCLM T x` on `v : F`. -/
@[simp, grind =] theorem evenProjCLM_apply (T : B → F →L[𝕜] F) (x : B) (v : F) :
    evenProjCLM T x v = (⅟(2 : 𝕜)) • (v + T x v) := rfl

/-- Pointwise evaluation of `Bundle.oddProjCLM T x` on `v : F`. -/
@[simp, grind =] theorem oddProjCLM_apply (T : B → F →L[𝕜] F) (x : B) (v : F) :
    oddProjCLM T x v = (⅟(2 : 𝕜)) • (v - T x v) := rfl

/-- Pointwise partition of unity `evenProjCLM T x + oddProjCLM T x = 1`. -/
@[simp] theorem evenProjCLM_add_oddProjCLM (T : B → F →L[𝕜] F) (x : B) :
    evenProjCLM T x + oddProjCLM T x = 1 := by
  rw [evenProjCLM_def, oddProjCLM_def, sub_eq_add_neg, ← TauCeti.halfOneAdd_def,
    ← TauCeti.halfOneAdd_def]
  exact TauCeti.halfOneAdd_add_halfOneAdd_neg 𝕜 (T x)

/-- `oddProjCLM T x` equals `1 - evenProjCLM T x`. -/
theorem oddProjCLM_eq_one_sub_evenProjCLM (T : B → F →L[𝕜] F) (x : B) :
    oddProjCLM T x = 1 - evenProjCLM T x := eq_sub_of_add_eq' (evenProjCLM_add_oddProjCLM T x)

/-- If `T x * T x = 1` for all `x`, then `evenProjCLM T x` is idempotent. -/
theorem isIdempotentElem_evenProjCLM {T : B → F →L[𝕜] F} (hsq : ∀ x, T x * T x = 1) (x : B) :
    IsIdempotentElem (evenProjCLM T x) := by
  rw [evenProjCLM_def, ← TauCeti.halfOneAdd_def]
  exact TauCeti.isIdempotentElem_halfOneAdd 𝕜 (hsq x)

/-- If `T x * T x = 1` for all `x`, then `oddProjCLM T x` is idempotent. -/
theorem isIdempotentElem_oddProjCLM {T : B → F →L[𝕜] F} (hsq : ∀ x, T x * T x = 1) (x : B) :
    IsIdempotentElem (oddProjCLM T x) := by
  rw [oddProjCLM_eq_one_sub_evenProjCLM]
  exact (isIdempotentElem_evenProjCLM hsq x).one_sub

/-- When `T x * T x = 1`, `(evenProjCLM T x).range = Module.End.eigenspace (T x).toLinearMap 1`. -/
theorem range_evenProjCLM {T : B → F →L[𝕜] F} (hsq : ∀ x, T x * T x = 1) (x : B) :
    (evenProjCLM T x).range = Module.End.eigenspace (T x).toLinearMap 1 := by
  have heq : (evenProjCLM T x).toLinearMap = Module.End.evenProj (T x).toLinearMap := rfl
  rw [heq, Module.End.range_evenProj (by
      change ContinuousLinearMap.toLinearMapRingHom (T x) ^ 2 = 1
      rw [sq, ← map_mul, hsq x, map_one]),
    Module.End.eigenspace_one_eq_ker_sub_one]

/-- When `T x * T x = 1`, `(oddProjCLM T x).range = Module.End.eigenspace (T x).toLinearMap (-1)`.
-/
theorem range_oddProjCLM {T : B → F →L[𝕜] F} (hsq : ∀ x, T x * T x = 1) (x : B) :
    (oddProjCLM T x).range = Module.End.eigenspace (T x).toLinearMap (-1) := by
  have heq : (oddProjCLM T x).toLinearMap = Module.End.oddProj (T x).toLinearMap := rfl
  rw [heq, Module.End.range_oddProj (by
      change ContinuousLinearMap.toLinearMapRingHom (T x) ^ 2 = 1
      rw [sq, ← map_mul, hsq x, map_one]),
    Module.End.eigenspace_neg_one_eq_ker_add_one]

/-- When `T x * T x = 1`, `(evenProjCLM T x).range = (T x - 1).ker`. -/
theorem range_evenProjCLM_eq_ker {T : B → F →L[𝕜] F} (hsq : ∀ x, T x * T x = 1) (x : B) :
    (evenProjCLM T x).range = (T x - 1).ker := by
  rw [range_evenProjCLM hsq x, Module.End.eigenspace_one_eq_ker_sub_one]; rfl

/-- When `T x * T x = 1`, `(oddProjCLM T x).range = (T x + 1).ker`. -/
theorem range_oddProjCLM_eq_ker {T : B → F →L[𝕜] F} (hsq : ∀ x, T x * T x = 1) (x : B) :
    (oddProjCLM T x).range = (T x + 1).ker := by
  rw [range_oddProjCLM hsq x, Module.End.eigenspace_neg_one_eq_ker_add_one]; rfl

end BanachInvolutionProjections

section BanachInvolutionSubbundles

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [Invertible (2 : 𝕜)]
  [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Continuity of `evenProjCLM T` from operator-norm continuity of `T`. -/
theorem continuous_evenProjCLM {T : B → F →L[𝕜] F} (hT : Continuous T) :
    Continuous (evenProjCLM T) :=
  ((continuous_const : Continuous fun _ : B ↦ (1 : F →L[𝕜] F)).add hT).const_smul (⅟(2 : 𝕜))

/-- Continuity of `oddProjCLM T` from operator-norm continuity of `T`. -/
theorem continuous_oddProjCLM {T : B → F →L[𝕜] F} (hT : Continuous T) :
    Continuous (oddProjCLM T) :=
  ((continuous_const : Continuous fun _ : B ↦ (1 : F →L[𝕜] F)).sub hT).const_smul (⅟(2 : 𝕜))

/-- Total-space Whitney sum homeomorphism identifying the direct sum of the even and odd
eigenbundles `(evenProjCLM T x).range × (oddProjCLM T x).range` with `B × F`. -/
def evenOddEigenHomeomorph (F₁ F₂ : Type*) {T : B → F →L[𝕜] F} (hT : Continuous T)
    (hsq : ∀ x, T x * T x = 1) :
    TotalSpace (F₁ × F₂)
      ((fun x ↦ (evenProjCLM T x).range) ×ᵇ fun x ↦ (oddProjCLM T x).range) ≃ₜ B × F where
  toFun v := (v.proj, (v.2.1 : F) + v.2.2)
  invFun q :=
    ⟨q.1, ((evenProjCLM T q.1).rangeRestrict q.2, (oddProjCLM T q.1).rangeRestrict q.2)⟩
  left_inv := by
    have hodd : oddProjCLM T = fun x ↦ 1 - evenProjCLM T x :=
      funext (oddProjCLM_eq_one_sub_evenProjCLM T)
    generalize oddProjCLM T = q at hodd ⊢
    subst hodd
    intro v
    have h1 := TauCeti.rangeProdRangeOneSubHomeomorph_apply F₁ F₂ (continuous_evenProjCLM hT)
      (isIdempotentElem_evenProjCLM hsq) v
    have h2 := TauCeti.rangeProdRangeOneSubHomeomorph_symm_apply F₁ F₂ (continuous_evenProjCLM hT)
      (isIdempotentElem_evenProjCLM hsq) (v.proj, (v.2.1 : F) + v.2.2)
    dsimp only at h2 ⊢
    rw [← h2, ← h1]
    exact (TauCeti.rangeProdRangeOneSubHomeomorph F₁ F₂ (continuous_evenProjCLM hT)
      (isIdempotentElem_evenProjCLM hsq)).left_inv v
  right_inv := fun ⟨x, w⟩ ↦ Prod.ext rfl <| by
    simpa only [ContinuousLinearMap.coe_codRestrict_apply, add_apply, one_apply_eq_self] using
      DFunLike.congr_fun (evenProjCLM_add_oddProjCLM T x) w
  continuous_toFun := by
    have hodd : oddProjCLM T = fun x ↦ 1 - evenProjCLM T x :=
      funext (oddProjCLM_eq_one_sub_evenProjCLM T)
    generalize oddProjCLM T = q at hodd ⊢
    subst hodd
    exact (TauCeti.rangeProdRangeOneSubHomeomorph F₁ F₂ (continuous_evenProjCLM hT)
      (isIdempotentElem_evenProjCLM hsq)).continuous.congr
      (TauCeti.rangeProdRangeOneSubHomeomorph_apply F₁ F₂ (continuous_evenProjCLM hT)
        (isIdempotentElem_evenProjCLM hsq))
  continuous_invFun := by
    have hodd : oddProjCLM T = fun x ↦ 1 - evenProjCLM T x :=
      funext (oddProjCLM_eq_one_sub_evenProjCLM T)
    generalize oddProjCLM T = q at hodd ⊢
    subst hodd
    exact (TauCeti.rangeProdRangeOneSubHomeomorph F₁ F₂ (continuous_evenProjCLM hT)
      (isIdempotentElem_evenProjCLM hsq)).symm.continuous.congr
      (TauCeti.rangeProdRangeOneSubHomeomorph_symm_apply F₁ F₂ (continuous_evenProjCLM hT)
        (isIdempotentElem_evenProjCLM hsq))

/-- Forward evaluation of `Bundle.evenOddEigenHomeomorph`, summing the even and odd components. -/
@[simp, grind =] theorem evenOddEigenHomeomorph_apply (F₁ F₂ : Type*) {T : B → F →L[𝕜] F}
    (hT : Continuous T) (hsq : ∀ x, T x * T x = 1)
    (v : TotalSpace (F₁ × F₂)
      ((fun x ↦ (evenProjCLM T x).range) ×ᵇ fun x ↦ (oddProjCLM T x).range)) :
    evenOddEigenHomeomorph F₁ F₂ hT hsq v = (v.proj, (v.2.1 : F) + v.2.2) := rfl

/-- Inverse evaluation of `Bundle.evenOddEigenHomeomorph` via `evenProjCLM` and `oddProjCLM`. -/
@[simp, grind =] theorem evenOddEigenHomeomorph_symm_apply (F₁ F₂ : Type*) {T : B → F →L[𝕜] F}
    (hT : Continuous T) (hsq : ∀ x, T x * T x = 1) (q : B × F) :
    (evenOddEigenHomeomorph F₁ F₂ hT hsq).symm q =
      ⟨q.1, ((evenProjCLM T q.1).rangeRestrict q.2, (oddProjCLM T q.1).rangeRestrict q.2)⟩ := rfl

end BanachInvolutionSubbundles

section CompleteBanachInvolutionSubbundles

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

variable [Invertible (2 : 𝕜)] {T : B → F →L[𝕜] F}

/-- Nearby `+1`-eigenbundle fibers `(evenProjCLM T x).range` are continuously isomorphic. -/
theorem eventually_nonempty_continuousLinearEquiv_evenProjCLM_range (hT : Continuous T)
    (hsq : ∀ x, T x * T x = 1) (x₀ : B) :
    ∀ᶠ x in 𝓝 x₀, Nonempty ((evenProjCLM T x₀).range ≃L[𝕜] (evenProjCLM T x).range) :=
  TauCeti.eventually_nonempty_continuousLinearEquiv_range (continuous_evenProjCLM hT)
    (isIdempotentElem_evenProjCLM hsq) x₀

/-- Nearby `-1`-eigenbundle fibers `(oddProjCLM T x).range` are continuously isomorphic. -/
theorem eventually_nonempty_continuousLinearEquiv_oddProjCLM_range (hT : Continuous T)
    (hsq : ∀ x, T x * T x = 1) (x₀ : B) :
    ∀ᶠ x in 𝓝 x₀, Nonempty ((oddProjCLM T x₀).range ≃L[𝕜] (oddProjCLM T x).range) :=
  TauCeti.eventually_nonempty_continuousLinearEquiv_range (continuous_oddProjCLM hT)
    (isIdempotentElem_oddProjCLM hsq) x₀

/-- Local constancy of `x ↦ finrank 𝕜 (evenProjCLM T x).range` without finite-dimensionality. -/
theorem isLocallyConstant_finrank_evenProjCLM_range (hT : Continuous T)
    (hsq : ∀ x, T x * T x = 1) :
    IsLocallyConstant fun x : B ↦ Module.finrank 𝕜 (evenProjCLM T x).range :=
  TauCeti.isLocallyConstant_finrank_range (continuous_evenProjCLM hT)
    (isIdempotentElem_evenProjCLM hsq)

/-- Local constancy of `x ↦ finrank 𝕜 (oddProjCLM T x).range` without finite-dimensionality. -/
theorem isLocallyConstant_finrank_oddProjCLM_range (hT : Continuous T)
    (hsq : ∀ x, T x * T x = 1) :
    IsLocallyConstant fun x : B ↦ Module.finrank 𝕜 (oddProjCLM T x).range :=
  TauCeti.isLocallyConstant_finrank_range (continuous_oddProjCLM hT)
    (isIdempotentElem_oddProjCLM hsq)

/-- Fiber bundle structure on `(evenProjCLM T x).range` with model fiber `F₁`. -/
@[instance_reducible] noncomputable def evenEigenFiberBundle {F₁ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace 𝕜 F₁] (hT : Continuous T) (hsq : ∀ x, T x * T x = 1)
    (hF₁ : ∀ x, Nonempty (F₁ ≃L[𝕜] (evenProjCLM T x).range)) :
    FiberBundle F₁ fun x ↦ (evenProjCLM T x).range :=
  TauCeti.rangeFiberBundle (continuous_evenProjCLM hT) (isIdempotentElem_evenProjCLM hsq) hF₁

/-- Topological vector bundle structure on `(evenProjCLM T x).range` with model fiber `F₁`. -/
theorem evenEigenVectorBundle {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
    (hT : Continuous T) (hsq : ∀ x, T x * T x = 1)
    (hF₁ : ∀ x, Nonempty (F₁ ≃L[𝕜] (evenProjCLM T x).range)) :
    let _ := evenEigenFiberBundle hT hsq hF₁
    VectorBundle 𝕜 F₁ fun x ↦ (evenProjCLM T x).range :=
  TauCeti.rangeVectorBundle (continuous_evenProjCLM hT) (isIdempotentElem_evenProjCLM hsq) hF₁

/-- Fiber bundle structure on `(oddProjCLM T x).range` with model fiber `F₂`. -/
@[instance_reducible] noncomputable def oddEigenFiberBundle {F₂ : Type*} [NormedAddCommGroup F₂]
    [NormedSpace 𝕜 F₂] (hT : Continuous T) (hsq : ∀ x, T x * T x = 1)
    (hF₂ : ∀ x, Nonempty (F₂ ≃L[𝕜] (oddProjCLM T x).range)) :
    FiberBundle F₂ fun x ↦ (oddProjCLM T x).range :=
  TauCeti.rangeFiberBundle (continuous_oddProjCLM hT) (isIdempotentElem_oddProjCLM hsq) hF₂

/-- Topological vector bundle structure on `(oddProjCLM T x).range` with model fiber `F₂`. -/
theorem oddEigenVectorBundle {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    (hT : Continuous T) (hsq : ∀ x, T x * T x = 1)
    (hF₂ : ∀ x, Nonempty (F₂ ≃L[𝕜] (oddProjCLM T x).range)) :
    let _ := oddEigenFiberBundle hT hsq hF₂
    VectorBundle 𝕜 F₂ fun x ↦ (oddProjCLM T x).range :=
  TauCeti.rangeVectorBundle (continuous_oddProjCLM hT) (isIdempotentElem_oddProjCLM hsq) hF₂

/-- Unconditional fiber bundle structure on `(evenProjCLM T x).range` over preconnected `B`. -/
@[instance_reducible] noncomputable def evenEigenFiberBundleOfPreconnected [PreconnectedSpace B]
    (hT : Continuous T) (hsq : ∀ x, T x * T x = 1) (x₀ : B) :
    FiberBundle (evenProjCLM T x₀).range fun x ↦ (evenProjCLM T x).range :=
  evenEigenFiberBundle hT hsq
    (ContinuousLinearMap.nonempty_continuousLinearEquiv_range_of_preconnected
    (continuous_evenProjCLM hT) (isIdempotentElem_evenProjCLM hsq) x₀)

/-- Unconditional vector bundle structure on `(evenProjCLM T x).range` over preconnected `B`. -/
theorem evenEigenVectorBundleOfPreconnected [PreconnectedSpace B] (hT : Continuous T)
    (hsq : ∀ x, T x * T x = 1) (x₀ : B) :
    let _ := evenEigenFiberBundleOfPreconnected hT hsq x₀
    VectorBundle 𝕜 (evenProjCLM T x₀).range fun x ↦ (evenProjCLM T x).range :=
  evenEigenVectorBundle hT hsq
    (ContinuousLinearMap.nonempty_continuousLinearEquiv_range_of_preconnected
    (continuous_evenProjCLM hT) (isIdempotentElem_evenProjCLM hsq) x₀)

/-- Unconditional fiber bundle structure on `(oddProjCLM T x).range` over preconnected `B`. -/
@[instance_reducible] noncomputable def oddEigenFiberBundleOfPreconnected [PreconnectedSpace B]
    (hT : Continuous T) (hsq : ∀ x, T x * T x = 1) (x₀ : B) :
    FiberBundle (oddProjCLM T x₀).range fun x ↦ (oddProjCLM T x).range :=
  oddEigenFiberBundle hT hsq
    (ContinuousLinearMap.nonempty_continuousLinearEquiv_range_of_preconnected
    (continuous_oddProjCLM hT) (isIdempotentElem_oddProjCLM hsq) x₀)

/-- Unconditional vector bundle structure on `(oddProjCLM T x).range` over preconnected `B`. -/
theorem oddEigenVectorBundleOfPreconnected [PreconnectedSpace B] (hT : Continuous T)
    (hsq : ∀ x, T x * T x = 1) (x₀ : B) :
    let _ := oddEigenFiberBundleOfPreconnected hT hsq x₀
    VectorBundle 𝕜 (oddProjCLM T x₀).range fun x ↦ (oddProjCLM T x).range :=
  oddEigenVectorBundle hT hsq
    (ContinuousLinearMap.nonempty_continuousLinearEquiv_range_of_preconnected
    (continuous_oddProjCLM hT) (isIdempotentElem_oddProjCLM hsq) x₀)

end CompleteBanachInvolutionSubbundles

section ShearWitness

/-- Moving shear-reflection family `S_x(a, b) = (2 x b - a, b)` on `ℝ × ℝ` over `x : ℝ`. -/
noncomputable def shearInvolutionCLM (x : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (2 * x) • (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0 +
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Definitional decomposition of `Bundle.shearInvolutionCLM`. -/
theorem shearInvolutionCLM_def (x : ℝ) :
    shearInvolutionCLM x =
      (2 * x) • (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0 +
        (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl

/-- Pointwise evaluation of `Bundle.shearInvolutionCLM x` on `p : ℝ × ℝ`. -/
@[simp, grind =] theorem shearInvolutionCLM_apply (x : ℝ) (p : ℝ × ℝ) :
    shearInvolutionCLM x p = (2 * x * p.2 - p.1, p.2) := by
  ext <;> simp [shearInvolutionCLM, sub_eq_add_neg]

/-- `Bundle.shearInvolutionCLM` varies continuously in operator norm over `ℝ`. -/
theorem continuous_shearInvolutionCLM : Continuous shearInvolutionCLM :=
  ((continuous_const.mul continuous_id).smul continuous_const).add continuous_const

/-- Every `shearInvolutionCLM x` is a bounded linear involution (`S_x ^ 2 = id`). -/
theorem shearInvolutionCLM_mul_self (x : ℝ) : shearInvolutionCLM x * shearInvolutionCLM x = 1 :=
  ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by ext <;> simp [mul_apply_eq_comp]

/-- `Bundle.shearInvolutionCLM` is genuinely non-constant (`S_0 ≠ S_1`). -/
theorem shearInvolutionCLM_zero_ne_one : shearInvolutionCLM 0 ≠ shearInvolutionCLM 1 := fun h ↦ by
  have h01 := congrArg Prod.fst (DFunLike.congr_fun h (0, 1))
  norm_num [shearInvolutionCLM_apply] at h01

/-- At every `x : ℝ`, `(evenProjCLM shearInvolutionCLM x).range = ℝ ∙ (x, 1)`. -/
theorem range_evenProjCLM_shearInvolutionCLM (x : ℝ) :
    (evenProjCLM shearInvolutionCLM x).range = Submodule.span ℝ {(x, (1 : ℝ))} := by
  rw [range_evenProjCLM shearInvolutionCLM_mul_self x]
  ext ⟨a, b⟩
  rw [Module.End.mem_eigenspace_iff, one_smul, Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ⟨b, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have h1 : 2 * x * b - a = a := congrArg Prod.fst h
    ext
    · simp only [Prod.smul_mk, smul_eq_mul]; linarith
    · simp
  · have ha : c * x = a := congrArg Prod.fst hc
    have hb : c = b := by simpa using congrArg Prod.snd hc
    change shearInvolutionCLM x (a, b) = (a, b)
    rw [shearInvolutionCLM_apply, ← ha, hb]
    ext
    · dsimp only; ring
    · rfl

/-- Every `+1`-eigenbundle fiber of `shearInvolutionCLM` has dimension `1`. -/
theorem finrank_evenProjCLM_shearInvolutionCLM (x : ℝ) :
    Module.finrank ℝ (evenProjCLM shearInvolutionCLM x).range = 1 := by
  rw [range_evenProjCLM_shearInvolutionCLM, finrank_span_singleton]
  exact fun h ↦ one_ne_zero (congrArg Prod.snd h)

/-- At every `x : ℝ`, `shearInvolutionCLM x` has trace `0`. -/
theorem trace_shearInvolutionCLM (x : ℝ) :
    LinearMap.trace ℝ (ℝ × ℝ) (shearInvolutionCLM x).toLinearMap = 0 := by
  have hsq : (shearInvolutionCLM x).toLinearMap ^ 2 = 1 := by
    change ContinuousLinearMap.toLinearMapRingHom (shearInvolutionCLM x) ^ 2 = 1
    rw [sq, ← map_mul, shearInvolutionCLM_mul_self x, map_one]
  have hpos :
      Module.finrank ℝ (Module.End.eigenspace (shearInvolutionCLM x).toLinearMap 1) = 1 := by
    rw [← (LinearEquiv.ofEq _ _ (range_evenProjCLM shearInvolutionCLM_mul_self x)).finrank_eq]
    exact finrank_evenProjCLM_shearInvolutionCLM x
  have hneg :
      Module.finrank ℝ (Module.End.eigenspace (shearInvolutionCLM x).toLinearMap (-1)) = 1 := by
    rw [Module.End.finrank_eigenspace_neg_one_eq_sub hsq, hpos, Module.finrank_prod,
      Module.finrank_self]
  rw [Module.End.trace_eq_finrank_eigenspace_one_sub_neg_one hsq, hpos, hneg, sub_self]

/-- Active non-vacuity witness: `(evenProjCLM shearInvolutionCLM x).range` forms a rank-one
topological vector bundle over `ℝ`. -/
theorem evenEigenVectorBundle_shearInvolutionCLM :
    let _ := evenEigenFiberBundleOfPreconnected continuous_shearInvolutionCLM
      shearInvolutionCLM_mul_self 0
    VectorBundle ℝ (evenProjCLM shearInvolutionCLM 0).range
      fun x ↦ (evenProjCLM shearInvolutionCLM x).range :=
  evenEigenVectorBundleOfPreconnected continuous_shearInvolutionCLM shearInvolutionCLM_mul_self 0

/-- Every `-1`-eigenbundle fiber of `shearInvolutionCLM` has dimension `1`. -/
theorem finrank_oddProjCLM_shearInvolutionCLM (x : ℝ) :
    Module.finrank ℝ (oddProjCLM shearInvolutionCLM x).range = 1 := by
  have hsq : (shearInvolutionCLM x).toLinearMap ^ 2 = 1 := by
    change ContinuousLinearMap.toLinearMapRingHom (shearInvolutionCLM x) ^ 2 = 1
    rw [sq, ← map_mul, shearInvolutionCLM_mul_self x, map_one]
  have hpos :
      Module.finrank ℝ (Module.End.eigenspace (shearInvolutionCLM x).toLinearMap 1) = 1 := by
    rw [← (LinearEquiv.ofEq _ _ (range_evenProjCLM shearInvolutionCLM_mul_self x)).finrank_eq]
    exact finrank_evenProjCLM_shearInvolutionCLM x
  rw [(LinearEquiv.ofEq _ _ (range_oddProjCLM shearInvolutionCLM_mul_self x)).finrank_eq,
    Module.End.finrank_eigenspace_neg_one_eq_sub hsq, hpos, Module.finrank_prod,
    Module.finrank_self]

/-- Non-vacuity witness: every `+1`-eigenbundle fiber of `shearInvolutionCLM` is nontrivial. -/
theorem nontrivial_evenProjCLM_range_shearInvolutionCLM (x : ℝ) :
    Nontrivial (evenProjCLM shearInvolutionCLM x).range :=
  Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_evenProjCLM_shearInvolutionCLM]; exact Nat.one_pos)

/-- Non-vacuity witness: every `-1`-eigenbundle fiber of `shearInvolutionCLM` is nontrivial. -/
theorem nontrivial_oddProjCLM_range_shearInvolutionCLM (x : ℝ) :
    Nontrivial (oddProjCLM shearInvolutionCLM x).range :=
  Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_oddProjCLM_shearInvolutionCLM]; exact Nat.one_pos)

/-- Active non-vacuity witness: `(oddProjCLM shearInvolutionCLM x).range` forms a rank-one
topological vector bundle over `ℝ`. -/
theorem oddEigenVectorBundle_shearInvolutionCLM :
    let _ := oddEigenFiberBundleOfPreconnected continuous_shearInvolutionCLM
      shearInvolutionCLM_mul_self 0
    VectorBundle ℝ (oddProjCLM shearInvolutionCLM 0).range
      fun x ↦ (oddProjCLM shearInvolutionCLM x).range :=
  oddEigenVectorBundleOfPreconnected continuous_shearInvolutionCLM shearInvolutionCLM_mul_self 0

end ShearWitness

end Bundle
