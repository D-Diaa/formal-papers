module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.SpectralTriple.Commutator

import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TorusDirac.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Twisted Operator-Lipschitz Pairs and Extended Twisted Commutators

Twisted `D`-Lipschitz pairs `(T, T')` of bounded operators on a complex normed or Hilbert space,
unique continuous extension of the twisted commutator `x ↦ D (T x) - T' (D x)` to a bounded
operator `[D, T]_{T'}`, algebraic calculus and the twisted Leibniz rule, the twisted resolvent
identity, the Hilbert-space adjoint rule (`((T')^*, T^*)` without any prior domain assumption on
`T'`), permanence under unitary conjugation and bounded additive perturbations, and an
infinite-dimensional separation witness on the flat torus spinor Dirac operator.

## Main declarations

* `LinearPMap.IsTwistedOperatorLipschitz`, `LinearPMap.isTwistedOperatorLipschitz_self_iff`,
  `LinearPMap.twistedCommutatorCLM`, `LinearPMap.twistedCommutatorCLM_self`
* `LinearPMap.IsTwistedOperatorLipschitz.zero`, `LinearPMap.IsTwistedOperatorLipschitz.one`,
  `LinearPMap.IsTwistedOperatorLipschitz.toPMap_top`,
  `LinearPMap.IsTwistedOperatorLipschitz.of_intertwines`,
  `LinearPMap.IsTwistedOperatorLipschitz.add`, `LinearPMap.IsTwistedOperatorLipschitz.smul`,
  `LinearPMap.IsTwistedOperatorLipschitz.neg`, `LinearPMap.IsTwistedOperatorLipschitz.sub`,
  `LinearPMap.IsTwistedOperatorLipschitz.mul`
* `LinearPMap.twistedCommutatorCLM_mul`, `LinearPMap.resolvent_mul_sub_mul_resolvent_twisted`
* `LinearPMap.IsTwistedOperatorLipschitz.star`, `LinearPMap.twistedCommutatorCLM_star`,
  `LinearPMap.star_twistedCommutatorCLM`, `LinearPMap.norm_twistedCommutatorCLM_star`
* `LinearPMap.IsTwistedOperatorLipschitz.unitaryConj`,
  `LinearPMap.twistedCommutatorCLM_unitaryConj`, `LinearPMap.IsTwistedOperatorLipschitz.vadd`,
  `LinearPMap.twistedCommutatorCLM_vadd`
* `LinearPMap.exists_isSelfAdjoint_isTwistedOperatorLipschitz_not_isOperatorLipschitz`
-/

public section
noncomputable section
open Complex Filter
open scoped ENNReal Topology InnerProductSpace ComplexStarModule lp

namespace LinearPMap
section TwistedOperatorLipschitz
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- An ordered pair `(T, T')` of bounded operators on `H` is **twisted `D`-Lipschitz** if
`T (dom D) ⊆ dom D` and `x ↦ D (T x) - T' (D x)` is bounded on `dom D`. -/
@[expose] def IsTwistedOperatorLipschitz (D : H →ₗ.[ℂ] H) (T T' : H →L[ℂ] H) : Prop :=
  ∃ (hdom : ∀ x : D.domain, T x ∈ D.domain) (C : ℝ),
    0 ≤ C ∧ ∀ x : D.domain, ‖D ⟨T x, hdom x⟩ - T' (D x)‖ ≤ C * ‖(x : H)‖

/-- Characterization of `D.IsTwistedOperatorLipschitz T T'` via domain invariance and a uniform
twisted-commutator norm bound on `D.domain`. -/
@[grind =] theorem isTwistedOperatorLipschitz_iff {D : H →ₗ.[ℂ] H} {T T' : H →L[ℂ] H} :
    D.IsTwistedOperatorLipschitz T T' ↔
      ∃ (hdom : ∀ x : D.domain, T x ∈ D.domain) (C : ℝ),
        0 ≤ C ∧ ∀ x : D.domain, ‖D ⟨T x, hdom x⟩ - T' (D x)‖ ≤ C * ‖(x : H)‖ := Iff.rfl

/-- For a twisted `D`-Lipschitz pair `(T, T')`, `T` maps `D.domain` into `D.domain`. -/
theorem IsTwistedOperatorLipschitz.map_mem_domain {D : H →ₗ.[ℂ] H} {T T' : H →L[ℂ] H}
    (hT : D.IsTwistedOperatorLipschitz T T') (x : D.domain) : T x ∈ D.domain := hT.choose x

/-- A twisted `D`-Lipschitz pair `(T, T')` admits a nonnegative twisted-commutator norm bound on
`D.domain`. -/
theorem IsTwistedOperatorLipschitz.exists_norm_sub_le {D : H →ₗ.[ℂ] H} {T T' : H →L[ℂ] H}
    (hT : D.IsTwistedOperatorLipschitz T T') :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : D.domain, ‖D ⟨T x, hT.map_mem_domain x⟩ - T' (D x)‖ ≤ C * ‖(x : H)‖ :=
  hT.choose_spec

/-- Untwisted bridge: `(T, T)` is twisted `D`-Lipschitz iff `T` is `D`-Lipschitz. -/
@[simp, grind =] theorem isTwistedOperatorLipschitz_self_iff {D : H →ₗ.[ℂ] H}
    {T : H →L[ℂ] H} : D.IsTwistedOperatorLipschitz T T ↔ D.IsOperatorLipschitz T := by
  rw [isTwistedOperatorLipschitz_iff, isOperatorLipschitz_iff]

private def twistedCommutatorDomainCLM {D : H →ₗ.[ℂ] H} {T T' : H →L[ℂ] H}
    (hT : D.IsTwistedOperatorLipschitz T T') : D.domain →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun x := D ⟨T x, hT.map_mem_domain x⟩ - T' (D x)
      map_add' x y := by
        rw [show (⟨T (x + y : D.domain), _⟩ : D.domain) = ⟨T x, hT.map_mem_domain x⟩ +
          ⟨T y, hT.map_mem_domain y⟩ from Subtype.ext (by simp), D.map_add, D.map_add, T'.map_add]
        abel
      map_smul' c x := by
        rw [show (⟨T (c • x : D.domain), _⟩ : D.domain) = c • ⟨T x, hT.map_mem_domain x⟩ from
          Subtype.ext (by simp), D.map_smul, D.map_smul, T'.map_smul, RingHom.id_apply, smul_sub] }
    hT.exists_norm_sub_le.choose hT.exists_norm_sub_le.choose_spec.2

/-- The unique continuous linear extension `[D, T]_{T'} : H →L[ℂ] H` of `x ↦ D(T x) - T'(D x)`
from a dense domain `D.domain`. -/
def twistedCommutatorCLM [CompleteSpace H] (D : H →ₗ.[ℂ] H) {T T' : H →L[ℂ] H}
    (hdense : Dense (D.domain : Set H)) (hT : D.IsTwistedOperatorLipschitz T T') :
    H →L[ℂ] H := by
  classical exact if h : Dense (D.domain : Set H) then
    (twistedCommutatorDomainCLM hT).extend (Submodule.subtypeL D.domain) else False.elim (h hdense)

private theorem twistedCommutatorCLM_eq_extend [CompleteSpace H] (D : H →ₗ.[ℂ] H)
    {T T' : H →L[ℂ] H} (hd : Dense (D.domain : Set H)) (hT : D.IsTwistedOperatorLipschitz T T') :
    D.twistedCommutatorCLM hd hT =
      (twistedCommutatorDomainCLM hT).extend (Submodule.subtypeL D.domain) := by
  classical dsimp [twistedCommutatorCLM]; split_ifs; rfl

/-- On `x : D.domain`, `D.twistedCommutatorCLM hd hT` evaluates to
`D ⟨T x, hT.map_mem_domain x⟩ - T' (D x)`. -/
@[simp, grind =] theorem twistedCommutatorCLM_apply_coe [CompleteSpace H] (D : H →ₗ.[ℂ] H)
    {T T' : H →L[ℂ] H} (hd : Dense (D.domain : Set H)) (hT : D.IsTwistedOperatorLipschitz T T')
    (x : D.domain) :
    D.twistedCommutatorCLM hd hT (x : H) = D ⟨T x, hT.map_mem_domain x⟩ - T' (D x) := by
  rw [twistedCommutatorCLM_eq_extend]; exact ContinuousLinearMap.extend_eq
    (twistedCommutatorDomainCLM hT) hd.denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing x

/-- Uniqueness of `D.twistedCommutatorCLM hd hT` on a dense domain `D.domain`. -/
theorem twistedCommutatorCLM_unique [CompleteSpace H] (D : H →ₗ.[ℂ] H) {T T' K : H →L[ℂ] H}
    (hd : Dense (D.domain : Set H)) (hT : D.IsTwistedOperatorLipschitz T T')
    (hK : ∀ x : D.domain, K (x : H) = D ⟨T x, hT.map_mem_domain x⟩ - T' (D x)) :
    D.twistedCommutatorCLM hd hT = K := by
  rw [twistedCommutatorCLM_eq_extend]; exact ContinuousLinearMap.extend_unique
    (twistedCommutatorDomainCLM hT) hd.denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing K (by ext x; exact hK x)

/-- Congruence of `D.twistedCommutatorCLM` in both bounded operator arguments. -/
theorem twistedCommutatorCLM_congr [CompleteSpace H] {D : H →ₗ.[ℂ] H} {S₁ S₂ T₁ T₂ : H →L[ℂ] H}
    (hd : Dense (D.domain : Set H)) (hS : D.IsTwistedOperatorLipschitz S₁ S₂)
    (hT : D.IsTwistedOperatorLipschitz T₁ T₂) (h₁ : S₁ = T₁) (h₂ : S₂ = T₂) :
    D.twistedCommutatorCLM hd hS = D.twistedCommutatorCLM hd hT := by
  subst h₁ h₂; rfl

/-- Operator-norm bound for `D.twistedCommutatorCLM hd hT` from a pointwise bound on `D.domain`. -/
theorem norm_twistedCommutatorCLM_le_of_bound [CompleteSpace H] {D : H →ₗ.[ℂ] H}
    {T T' : H →L[ℂ] H} (hd : Dense (D.domain : Set H)) (hT : D.IsTwistedOperatorLipschitz T T')
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x : D.domain, ‖D ⟨T x, hT.map_mem_domain x⟩ - T' (D x)‖ ≤ C * ‖(x : H)‖) :
    ‖D.twistedCommutatorCLM hd hT‖ ≤ C :=
  (D.twistedCommutatorCLM hd hT).opNorm_le_bound hC <| isClosed_property hd.denseRange_val
    (isClosed_le (by fun_prop) (by fun_prop)) fun x ↦ by simpa using hb x

/-- Untwisted bridge: `[D, T]_T = [D, T]` on a dense domain. -/
@[simp] theorem twistedCommutatorCLM_self [CompleteSpace H] {D : H →ₗ.[ℂ] H} {T : H →L[ℂ] H}
    (hd : Dense (D.domain : Set H)) (hT : D.IsTwistedOperatorLipschitz T T) :
    D.twistedCommutatorCLM hd hT = D.commutatorCLM hd (isTwistedOperatorLipschitz_self_iff.mp hT) :=
  D.twistedCommutatorCLM_unique hd hT fun x ↦ by
    rw [D.commutatorCLM_apply_coe hd (isTwistedOperatorLipschitz_self_iff.mp hT) x]

/-- The zero pair `(0, 0)` is twisted `D`-Lipschitz. -/
theorem IsTwistedOperatorLipschitz.zero (D : H →ₗ.[ℂ] H) :
    D.IsTwistedOperatorLipschitz (0 : H →L[ℂ] H) 0 :=
  isTwistedOperatorLipschitz_self_iff.mpr (IsOperatorLipschitz.zero D)

/-- The identity pair `(1, 1)` is twisted `D`-Lipschitz. -/
theorem IsTwistedOperatorLipschitz.one (D : H →ₗ.[ℂ] H) :
    D.IsTwistedOperatorLipschitz (1 : H →L[ℂ] H) 1 :=
  isTwistedOperatorLipschitz_self_iff.mpr (IsOperatorLipschitz.one D)

/-- The identity pair `(id, id)` is twisted `D`-Lipschitz. -/
theorem IsTwistedOperatorLipschitz.id (D : H →ₗ.[ℂ] H) :
    D.IsTwistedOperatorLipschitz (ContinuousLinearMap.id ℂ H) (ContinuousLinearMap.id ℂ H) :=
  IsTwistedOperatorLipschitz.one D

/-- Every pair `(T, T')` is twisted `D`-Lipschitz when `D = (F : H →ₗ[ℂ] H).toPMap ⊤`. -/
theorem IsTwistedOperatorLipschitz.toPMap_top (F T T' : H →L[ℂ] H) :
    ((F : H →ₗ[ℂ] H).toPMap ⊤).IsTwistedOperatorLipschitz T T' :=
  ⟨fun _ ↦ Submodule.mem_top, ‖F * T - T' * F‖, norm_nonneg _, fun ⟨x, _⟩ ↦ by
    simpa [_root_.sub_apply, mul_apply_eq_comp] using (F * T - T' * F).le_opNorm x⟩

/-- Any pair `(T, T')` satisfying `T (dom D) ⊆ dom D` and `D (T x) = T' (D x)` is twisted
`D`-Lipschitz. -/
theorem IsTwistedOperatorLipschitz.of_intertwines {D : H →ₗ.[ℂ] H} {T T' : H →L[ℂ] H}
    (hdom : ∀ x : D.domain, T x ∈ D.domain)
    (hi : ∀ x : D.domain, D ⟨T x, hdom x⟩ = T' (D x)) :
    D.IsTwistedOperatorLipschitz T T' :=
  ⟨hdom, 0, le_rfl, fun x ↦ by rw [hi x, sub_self, norm_zero, zero_mul]⟩

/-- Sum of twisted `D`-Lipschitz pairs is twisted `D`-Lipschitz. -/
theorem IsTwistedOperatorLipschitz.add {D : H →ₗ.[ℂ] H} {S₁ S₂ T₁ T₂ : H →L[ℂ] H}
    (hS : D.IsTwistedOperatorLipschitz S₁ S₂) (hT : D.IsTwistedOperatorLipschitz T₁ T₂) :
    D.IsTwistedOperatorLipschitz (S₁ + T₁) (S₂ + T₂) := by
  obtain ⟨CS, hCS0, hCS⟩ := hS.exists_norm_sub_le; obtain ⟨CT, hCT0, hCT⟩ := hT.exists_norm_sub_le
  refine ⟨fun x ↦ D.domain.add_mem (hS.map_mem_domain x) (hT.map_mem_domain x), CS + CT,
    add_nonneg hCS0 hCT0, fun x ↦ ?_⟩
  rw [show D ⟨(S₁ + T₁) x, _⟩ - (S₂ + T₂) (D x) =
      (D ⟨S₁ x, hS.map_mem_domain x⟩ - S₂ (D x)) + (D ⟨T₁ x, hT.map_mem_domain x⟩ - T₂ (D x)) by
    rw [show (⟨(S₁ + T₁) x, _⟩ : D.domain) =
      ⟨S₁ x, hS.map_mem_domain x⟩ + ⟨T₁ x, hT.map_mem_domain x⟩ from Subtype.ext (by simp),
      D.map_add, _root_.add_apply]; abel, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hCS x) (hCT x))

/-- Scalar multiple of a twisted `D`-Lipschitz pair is twisted `D`-Lipschitz. -/
theorem IsTwistedOperatorLipschitz.smul {D : H →ₗ.[ℂ] H} {T T' : H →L[ℂ] H} (c : ℂ)
    (hT : D.IsTwistedOperatorLipschitz T T') : D.IsTwistedOperatorLipschitz (c • T) (c • T') := by
  obtain ⟨C, hC0, hC⟩ := hT.exists_norm_sub_le
  refine ⟨fun x ↦ D.domain.smul_mem c (hT.map_mem_domain x), ‖c‖ * C,
    mul_nonneg (norm_nonneg c) hC0, fun x ↦ ?_⟩
  rw [show (⟨(c • T) x, _⟩ : D.domain) = c • ⟨T x, hT.map_mem_domain x⟩ from Subtype.ext (by simp),
    D.map_smul, _root_.smul_apply, ← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

/-- Negation of a twisted `D`-Lipschitz pair is twisted `D`-Lipschitz. -/
theorem IsTwistedOperatorLipschitz.neg {D : H →ₗ.[ℂ] H} {T T' : H →L[ℂ] H}
    (hT : D.IsTwistedOperatorLipschitz T T') : D.IsTwistedOperatorLipschitz (-T) (-T') := by
  simpa using hT.smul (-1 : ℂ)

/-- Difference of twisted `D`-Lipschitz pairs is twisted `D`-Lipschitz. -/
theorem IsTwistedOperatorLipschitz.sub {D : H →ₗ.[ℂ] H} {S₁ S₂ T₁ T₂ : H →L[ℂ] H}
    (hS : D.IsTwistedOperatorLipschitz S₁ S₂) (hT : D.IsTwistedOperatorLipschitz T₁ T₂) :
    D.IsTwistedOperatorLipschitz (S₁ - T₁) (S₂ - T₂) :=
  sub_eq_add_neg S₁ T₁ ▸ sub_eq_add_neg S₂ T₂ ▸ hS.add hT.neg

/-- Product `(S₁ * T₁, S₂ * T₂)` of twisted `D`-Lipschitz pairs is twisted `D`-Lipschitz. -/
theorem IsTwistedOperatorLipschitz.mul {D : H →ₗ.[ℂ] H} {S₁ S₂ T₁ T₂ : H →L[ℂ] H}
    (hS : D.IsTwistedOperatorLipschitz S₁ S₂) (hT : D.IsTwistedOperatorLipschitz T₁ T₂) :
    D.IsTwistedOperatorLipschitz (S₁ * T₁) (S₂ * T₂) := by
  obtain ⟨CS, hCS0, hCS⟩ := hS.exists_norm_sub_le; obtain ⟨CT, hCT0, hCT⟩ := hT.exists_norm_sub_le
  have hdom (x : D.domain) : (S₁ * T₁) x ∈ D.domain :=
    hS.map_mem_domain ⟨T₁ x, hT.map_mem_domain x⟩
  refine ⟨hdom, CS * ‖T₁‖ + ‖S₂‖ * CT,
    add_nonneg (mul_nonneg hCS0 (norm_nonneg T₁)) (mul_nonneg (norm_nonneg S₂) hCT0), fun x ↦ ?_⟩
  set tx : D.domain := ⟨T₁ x, hT.map_mem_domain x⟩
  rw [show D ⟨(S₁ * T₁) x, hdom x⟩ - (S₂ * T₂) (D x) =
      (D ⟨S₁ tx, hS.map_mem_domain tx⟩ - S₂ (D tx)) + S₂ (D tx - T₂ (D x)) by
    rw [show (⟨(S₁ * T₁) x, hdom x⟩ : D.domain) = ⟨S₁ tx, hS.map_mem_domain tx⟩ from rfl,
      mul_apply_eq_comp, S₂.map_sub]; abel, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hCS tx).trans
      ((mul_le_mul_of_nonneg_left (T₁.le_opNorm x) hCS0).trans_eq (mul_assoc ..).symm))
    ((S₂.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hCT x) (norm_nonneg S₂)).trans_eq (mul_assoc ..).symm)))

section CompleteSpace
variable [CompleteSpace H] {D : H →ₗ.[ℂ] H} {S₁ S₂ T T' T₁ T₂ : H →L[ℂ] H}

/-- The extended twisted commutator `[D, 0]_0` vanishes. -/
theorem twistedCommutatorCLM_zero (hd : Dense (D.domain : Set H))
    (h0 : D.IsTwistedOperatorLipschitz (0 : H →L[ℂ] H) 0) :
    D.twistedCommutatorCLM hd h0 = 0 := by
  rw [twistedCommutatorCLM_self, commutatorCLM_zero]

/-- The extended twisted commutator `[D, 1]_1` vanishes. -/
theorem twistedCommutatorCLM_one (hd : Dense (D.domain : Set H))
    (h1 : D.IsTwistedOperatorLipschitz (1 : H →L[ℂ] H) 1) :
    D.twistedCommutatorCLM hd h1 = 0 := by
  rw [twistedCommutatorCLM_self, commutatorCLM_one]

/-- The extended twisted commutator `[D, id]_id` vanishes. -/
theorem twistedCommutatorCLM_id (hd : Dense (D.domain : Set H))
    (h1 : D.IsTwistedOperatorLipschitz (ContinuousLinearMap.id ℂ H) (ContinuousLinearMap.id ℂ H)) :
    D.twistedCommutatorCLM hd h1 = 0 :=
  twistedCommutatorCLM_one hd h1

/-- For an everywhere-defined bounded operator `F : H →L[ℂ] H`, `[F, T]_{T'} = F * T - T' * F`. -/
@[simp] theorem twistedCommutatorCLM_toPMap_top (F T T' : H →L[ℂ] H)
    (hd : Dense (((F : H →ₗ[ℂ] H).toPMap ⊤).domain : Set H))
    (hT : ((F : H →ₗ[ℂ] H).toPMap ⊤).IsTwistedOperatorLipschitz T T') :
    ((F : H →ₗ[ℂ] H).toPMap ⊤).twistedCommutatorCLM hd hT = F * T - T' * F :=
  ((F : H →ₗ[ℂ] H).toPMap ⊤).twistedCommutatorCLM_unique hd hT fun x ↦ by
    rw [_root_.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]; rfl

/-- If `D (T x) = T' (D x)` for every `x ∈ D.domain`, then `[D, T]_{T'} = 0`. -/
theorem twistedCommutatorCLM_eq_zero_of_intertwines (hd : Dense (D.domain : Set H))
    (hT : D.IsTwistedOperatorLipschitz T T')
    (hi : ∀ x : D.domain, D ⟨T x, hT.map_mem_domain x⟩ = T' (D x)) :
    D.twistedCommutatorCLM hd hT = 0 :=
  D.twistedCommutatorCLM_unique hd hT fun x ↦ by rw [hi x, sub_self, _root_.zero_apply]

/-- Additivity: `[D, S₁ + T₁]_{S₂ + T₂} = [D, S₁]_{S₂} + [D, T₁]_{T₂}`. -/
@[simp] theorem twistedCommutatorCLM_add (hd : Dense (D.domain : Set H))
    (hS : D.IsTwistedOperatorLipschitz S₁ S₂) (hT : D.IsTwistedOperatorLipschitz T₁ T₂)
    (hST : D.IsTwistedOperatorLipschitz (S₁ + T₁) (S₂ + T₂)) :
    D.twistedCommutatorCLM hd hST =
      D.twistedCommutatorCLM hd hS + D.twistedCommutatorCLM hd hT :=
  D.twistedCommutatorCLM_unique hd hST fun x ↦ by
    rw [_root_.add_apply, twistedCommutatorCLM_apply_coe, twistedCommutatorCLM_apply_coe,
      show (⟨(S₁ + T₁) x, _⟩ : D.domain) =
        ⟨S₁ x, hS.map_mem_domain x⟩ + ⟨T₁ x, hT.map_mem_domain x⟩ from Subtype.ext (by simp),
      D.map_add, _root_.add_apply]
    abel

/-- Complex scalar homogeneity: `[D, c • T]_{c • T'} = c • [D, T]_{T'}`. -/
@[simp] theorem twistedCommutatorCLM_smul (hd : Dense (D.domain : Set H)) (c : ℂ)
    (hT : D.IsTwistedOperatorLipschitz T T') (hcT : D.IsTwistedOperatorLipschitz (c • T) (c • T')) :
    D.twistedCommutatorCLM hd hcT = c • D.twistedCommutatorCLM hd hT :=
  D.twistedCommutatorCLM_unique hd hcT fun x ↦ by
    rw [_root_.smul_apply, twistedCommutatorCLM_apply_coe,
      show (⟨(c • T) x, _⟩ : D.domain) = c • ⟨T x, hT.map_mem_domain x⟩ from
        Subtype.ext (by simp),
      D.map_smul, _root_.smul_apply, smul_sub]

/-- Negation rule: `[D, -T]_{-T'} = -[D, T]_{T'}`. -/
@[simp] theorem twistedCommutatorCLM_neg (hd : Dense (D.domain : Set H))
    (hT : D.IsTwistedOperatorLipschitz T T') (hneg : D.IsTwistedOperatorLipschitz (-T) (-T')) :
    D.twistedCommutatorCLM hd hneg = -D.twistedCommutatorCLM hd hT := by
  simpa using D.twistedCommutatorCLM_smul hd (-1 : ℂ) hT (by simpa using hneg)

/-- Subtraction rule: `[D, S₁ - T₁]_{S₂ - T₂} = [D, S₁]_{S₂} - [D, T₁]_{T₂}`. -/
@[simp] theorem twistedCommutatorCLM_sub (hd : Dense (D.domain : Set H))
    (hS : D.IsTwistedOperatorLipschitz S₁ S₂) (hT : D.IsTwistedOperatorLipschitz T₁ T₂)
    (hST : D.IsTwistedOperatorLipschitz (S₁ - T₁) (S₂ - T₂)) :
    D.twistedCommutatorCLM hd hST =
      D.twistedCommutatorCLM hd hS - D.twistedCommutatorCLM hd hT := by
  rw [twistedCommutatorCLM_congr hd hST (hS.add hT.neg) (sub_eq_add_neg S₁ T₁)
      (sub_eq_add_neg S₂ T₂),
    D.twistedCommutatorCLM_add hd hS hT.neg, D.twistedCommutatorCLM_neg hd hT, sub_eq_add_neg]

/-- **Twisted Leibniz rule**: `[D, S₁ * T₁]_{S₂ * T₂} = [D, S₁]_{S₂} * T₁ + S₂ * [D, T₁]_{T₂}`. -/
@[simp] theorem twistedCommutatorCLM_mul (hd : Dense (D.domain : Set H))
    (hS : D.IsTwistedOperatorLipschitz S₁ S₂) (hT : D.IsTwistedOperatorLipschitz T₁ T₂)
    (hST : D.IsTwistedOperatorLipschitz (S₁ * T₁) (S₂ * T₂)) :
    D.twistedCommutatorCLM hd hST =
      D.twistedCommutatorCLM hd hS * T₁ + S₂ * D.twistedCommutatorCLM hd hT :=
  D.twistedCommutatorCLM_unique hd hST fun x ↦ by
    set tx : D.domain := ⟨T₁ x, hT.map_mem_domain x⟩
    rw [_root_.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      D.twistedCommutatorCLM_apply_coe hd hS tx, D.twistedCommutatorCLM_apply_coe hd hT x,
      S₂.map_sub, show (⟨(S₁ * T₁) x, hST.map_mem_domain x⟩ : D.domain) =
        ⟨S₁ tx, hS.map_mem_domain tx⟩ from rfl]
    abel

/-- **Twisted resolvent identity**:
`R_z(D) T' - T R_z(D) = R_z(D) ([D, T]_{T'} - z (T - T')) R_z(D)`. -/
theorem resolvent_mul_sub_mul_resolvent_twisted (hd : Dense (D.domain : Set H))
    (hT : D.IsTwistedOperatorLipschitz T T') {z : ℂ} (hz : z ∈ D.resolventSet) :
    D.resolvent z * T' - T * D.resolvent z =
      D.resolvent z * (D.twistedCommutatorCLM hd hT - z • (T - T')) * D.resolvent z := by
  ext y
  set x : D.domain := ⟨D.resolvent z y, D.resolvent_mem_domain hz y⟩
  have hleft := D.resolvent_smul_sub_apply hz ⟨T x, hT.map_mem_domain x⟩
  change D.resolvent z (z • T (x : H) - D ⟨T x, hT.map_mem_domain x⟩) = T (x : H) at hleft
  have hrhs : z • T (x : H) - D ⟨T x, hT.map_mem_domain x⟩ =
      T' y - (D.twistedCommutatorCLM hd hT - z • (T - T')) (x : H) := by
    have hdx : D x = z • (x : H) - y := D.apply_resolvent hz y
    rw [_root_.sub_apply, twistedCommutatorCLM_apply_coe, _root_.smul_apply, _root_.sub_apply,
      hdx, T'.map_sub, T'.map_smul, smul_sub]
    abel
  rw [hrhs, ContinuousLinearMap.map_sub, show (x : H) = D.resolvent z y from rfl] at hleft
  simp only [_root_.sub_apply, mul_apply_eq_comp]
  rw [← hleft]
  abel

/-- Opposite-sign **twisted resolvent identity**:
`T R_z(D) - R_z(D) T' = -R_z(D) ([D, T]_{T'} - z (T - T')) R_z(D)`. -/
theorem mul_resolvent_sub_resolvent_mul_twisted (hd : Dense (D.domain : Set H))
    (hT : D.IsTwistedOperatorLipschitz T T') {z : ℂ} (hz : z ∈ D.resolventSet) :
    T * D.resolvent z - D.resolvent z * T' =
      -(D.resolvent z * (D.twistedCommutatorCLM hd hT - z • (T - T')) * D.resolvent z) := by
  rw [← neg_sub, resolvent_mul_sub_mul_resolvent_twisted hd hT hz]

end CompleteSpace
end TwistedOperatorLipschitz

section SelfAdjointCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : H →ₗ.[ℂ] H} {T T' : H →L[ℂ] H}

private theorem isTwistedOperatorLipschitz_of_inner_pair (hD : IsSelfAdjoint D)
    (B B' W : H →L[ℂ] H)
    (hpair : ∀ y x : D.domain, ⟪B' (D y) - W (y : H), (x : H)⟫_ℂ = ⟪B (y : H), D x⟫_ℂ) :
    D.IsTwistedOperatorLipschitz B B' ∧ ∀ hB : D.IsTwistedOperatorLipschitz B B',
      D.twistedCommutatorCLM hD.dense_domain hB = -W := by
  have hdom (y : D.domain) : B y ∈ D.domain := by
    have hm := D.mem_adjoint_domain_of_exists _ ⟨B' (D y) - W (y : H), hpair y⟩
    rwa [LinearPMap.isSelfAdjoint_def.mp hD] at hm
  have heval (hdom' : ∀ y : D.domain, B y ∈ D.domain) (y : D.domain) :
      D ⟨B y, hdom' y⟩ = B' (D y) - W (y : H) := by
    have hm : B (y : H) ∈ D†.domain := (LinearPMap.isSelfAdjoint_def.mp hD).symm ▸ hdom' y
    exact (LinearPMap.congr_fun (LinearPMap.isSelfAdjoint_def.mp hD) hm (hdom' y)).symm.trans
      (D.adjoint_apply_eq hD.dense_domain ⟨B y, hm⟩ (hpair y))
  refine ⟨⟨hdom, ‖W‖, norm_nonneg _, fun y ↦ ?_⟩, fun hB ↦
    D.twistedCommutatorCLM_unique hD.dense_domain hB fun y ↦ by
      rw [heval hB.map_mem_domain y, _root_.neg_apply]; abel⟩
  rw [heval hdom y, sub_sub_cancel_left, norm_neg]; exact W.le_opNorm (y : H)

private theorem inner_star_twistedCommutator_pair (hD : IsSelfAdjoint D)
    (hT : D.IsTwistedOperatorLipschitz T T') (y x : D.domain) :
    ⟪(Star.star T) (D y) - (Star.star (D.twistedCommutatorCLM hD.dense_domain hT)) (y : H),
        (x : H)⟫_ℂ =
      ⟪(Star.star T') (y : H), D x⟫_ℂ := by
  simp_rw [ContinuousLinearMap.star_eq_adjoint]
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left,
    hD.isFormalAdjoint y ⟨T x, hT.map_mem_domain x⟩, ← inner_sub_right,
    twistedCommutatorCLM_apply_coe, sub_sub_cancel, ContinuousLinearMap.adjoint_inner_left]

/-- **Hilbert-space adjoint rule**: if `D` is self-adjoint and `(T, T')` is twisted `D`-Lipschitz,
then `((T')^*, T^*)` is automatically twisted `D`-Lipschitz (without prior domain assumptions on
`T'`). -/
protected theorem IsTwistedOperatorLipschitz.star (hD : IsSelfAdjoint D)
    (hT : D.IsTwistedOperatorLipschitz T T') :
    D.IsTwistedOperatorLipschitz (Star.star T') (Star.star T) :=
  (isTwistedOperatorLipschitz_of_inner_pair hD _ _ _ (inner_star_twistedCommutator_pair hD hT)).1

/-- For self-adjoint `D`, `[D, (T')^*]_{T^*} = -([D, T]_{T'})^*`. -/
@[simp] theorem twistedCommutatorCLM_star (hD : IsSelfAdjoint D)
    (hT : D.IsTwistedOperatorLipschitz T T')
    (hTs : D.IsTwistedOperatorLipschitz (Star.star T') (Star.star T)) :
    D.twistedCommutatorCLM hD.dense_domain hTs =
      -Star.star (D.twistedCommutatorCLM hD.dense_domain hT) :=
  (isTwistedOperatorLipschitz_of_inner_pair hD _ _ _
    (inner_star_twistedCommutator_pair hD hT)).2 hTs

/-- Taking the Hilbert-space adjoint of `[D, T]_{T'}` negates `[D, (T')^*]_{T^*}`. -/
theorem star_twistedCommutatorCLM (hD : IsSelfAdjoint D)
    (hT : D.IsTwistedOperatorLipschitz T T') :
    Star.star (D.twistedCommutatorCLM hD.dense_domain hT) =
      -D.twistedCommutatorCLM hD.dense_domain (hT.star hD) := by
  rw [twistedCommutatorCLM_star hD hT (hT.star hD), neg_neg]

/-- Taking the Hilbert-space adjoint preserves the operator norm of `[D, T]_{T'}`. -/
theorem norm_twistedCommutatorCLM_star (hD : IsSelfAdjoint D)
    (hT : D.IsTwistedOperatorLipschitz T T')
    (hTs : D.IsTwistedOperatorLipschitz (Star.star T') (Star.star T)) :
    ‖D.twistedCommutatorCLM hD.dense_domain hTs‖ =
      ‖D.twistedCommutatorCLM hD.dense_domain hT‖ := by
  rw [twistedCommutatorCLM_star hD hT hTs, norm_neg, norm_star]

end SelfAdjointCalculus

section PermanenceHelpers
variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

private theorem unitaryConj_apply_conjStarAlgEquiv {D : H →ₗ.[ℂ] H} {T : H →L[ℂ] H}
    (U : H ≃ₗᵢ[ℂ] H') (x : H') (hx : U.conjStarAlgEquiv T x ∈ (LinearPMap.unitaryConj U D).domain)
    (hy : T (U.symm x) ∈ D.domain) :
    LinearPMap.unitaryConj U D ⟨U.conjStarAlgEquiv T x, hx⟩ = U (D ⟨T (U.symm x), hy⟩) := by
  rw [unitaryConj_apply]; exact congrArg U (congrArg D (Subtype.ext (by simp)))

/-- Unitary conjugation transports `IsTwistedOperatorLipschitz` along `U : H ≃ₗᵢ[ℂ] H'`. -/
theorem IsTwistedOperatorLipschitz.unitaryConj {D : H →ₗ.[ℂ] H} {T T' : H →L[ℂ] H}
    (U : H ≃ₗᵢ[ℂ] H') (hT : D.IsTwistedOperatorLipschitz T T') :
    (LinearPMap.unitaryConj U D).IsTwistedOperatorLipschitz
      (U.conjStarAlgEquiv T) (U.conjStarAlgEquiv T') := by
  obtain ⟨C, hC0, hC⟩ := hT.exists_norm_sub_le
  have hdom (x : (LinearPMap.unitaryConj U D).domain) :
      U.conjStarAlgEquiv T x ∈ (LinearPMap.unitaryConj U D).domain := by
    rw [mem_unitaryConj_domain_iff, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      U.symm_apply_apply]
    exact hT.map_mem_domain ⟨U.symm x, (mem_unitaryConj_domain_iff).mp x.2⟩
  refine ⟨hdom, C, hC0, fun x ↦ ?_⟩
  set y : D.domain := ⟨U.symm x, (mem_unitaryConj_domain_iff).mp x.2⟩
  rw [unitaryConj_apply_conjStarAlgEquiv U x (hdom x) (hT.map_mem_domain y), unitaryConj_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply, ← U.map_sub, U.norm_map]
  simpa [y] using hC y

/-- Unitary conjugation transports the extended twisted commutator:
`[U D U⁻¹, U T U⁻¹]_{U T' U⁻¹} = U [D, T]_{T'} U⁻¹`. -/
theorem twistedCommutatorCLM_unitaryConj {D : H →ₗ.[ℂ] H} {T T' : H →L[ℂ] H}
    (U : H ≃ₗᵢ[ℂ] H') (hd : Dense (D.domain : Set H))
    (hd' : Dense ((LinearPMap.unitaryConj U D).domain : Set H'))
    (hT : D.IsTwistedOperatorLipschitz T T')
    (hUT : (LinearPMap.unitaryConj U D).IsTwistedOperatorLipschitz
      (U.conjStarAlgEquiv T) (U.conjStarAlgEquiv T')) :
    (LinearPMap.unitaryConj U D).twistedCommutatorCLM hd' hUT =
      U.conjStarAlgEquiv (D.twistedCommutatorCLM hd hT) :=
  (LinearPMap.unitaryConj U D).twistedCommutatorCLM_unique hd' hUT fun x ↦ by
    set y : D.domain := ⟨U.symm x, (mem_unitaryConj_domain_iff).mp x.2⟩
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, D.twistedCommutatorCLM_apply_coe hd hT y,
      U.map_sub, unitaryConj_apply_conjStarAlgEquiv U x (hUT.map_mem_domain x)
        (hT.map_mem_domain y),
      unitaryConj_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply]

end PermanenceHelpers

section VaddPermanence
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Adding a bounded operator `(V : H →ₗ[ℂ] H) +ᵥ D` preserves `IsTwistedOperatorLipschitz`. -/
theorem IsTwistedOperatorLipschitz.vadd {D : H →ₗ.[ℂ] H} {T T' : H →L[ℂ] H} (V : H →L[ℂ] H)
    (hT : D.IsTwistedOperatorLipschitz T T') :
    ((V : H →ₗ[ℂ] H) +ᵥ D).IsTwistedOperatorLipschitz T T' := by
  obtain ⟨C, hC0, hC⟩ := hT.exists_norm_sub_le
  refine ⟨hT.map_mem_domain, C + ‖V * T - T' * V‖, add_nonneg hC0 (norm_nonneg _), fun x ↦ ?_⟩
  rw [show ((V : H →ₗ[ℂ] H) +ᵥ D) ⟨T x, hT.map_mem_domain x⟩ -
        T' (((V : H →ₗ[ℂ] H) +ᵥ D) x) =
      (D ⟨T x, hT.map_mem_domain x⟩ - T' (D x)) + (V * T - T' * V) x by
    rw [LinearPMap.vadd_apply (V : H →ₗ[ℂ] H) D ⟨T x, hT.map_mem_domain x⟩,
      LinearPMap.vadd_apply (V : H →ₗ[ℂ] H) D x, T'.map_add, _root_.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp]
    simp only [ContinuousLinearMap.coe_coe]; abel, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC x) ((V * T - T' * V).le_opNorm x))

/-- Bounded additive perturbation formula:
`[V + D, T]_{T'} = [D, T]_{T'} + (V * T - T' * V)`. -/
theorem twistedCommutatorCLM_vadd [CompleteSpace H] {D : H →ₗ.[ℂ] H} {T T' : H →L[ℂ] H}
    (V : H →L[ℂ] H) (hd : Dense (D.domain : Set H)) (hT : D.IsTwistedOperatorLipschitz T T')
    (hVT : ((V : H →ₗ[ℂ] H) +ᵥ D).IsTwistedOperatorLipschitz T T') :
    ((V : H →ₗ[ℂ] H) +ᵥ D).twistedCommutatorCLM hd hVT =
      D.twistedCommutatorCLM hd hT + (V * T - T' * V) :=
  ((V : H →ₗ[ℂ] H) +ᵥ D).twistedCommutatorCLM_unique hd hVT fun x ↦ by
    rw [LinearPMap.vadd_apply (V : H →ₗ[ℂ] H) D ⟨T x, hVT.map_mem_domain x⟩,
      LinearPMap.vadd_apply (V : H →ₗ[ℂ] H) D x, T'.map_add, _root_.add_apply,
      D.twistedCommutatorCLM_apply_coe hd hT x, _root_.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp]
    abel

end VaddPermanence

section SeparationWitness
open TauCeti.SmoothNoncommutativeTorus

private def singlePosMode (n : ℕ) : SpinorHilbert :=
  WithLp.toLp 2 (lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 ((n : ℤ), (0 : ℤ)) (1 : ℂ), 0)

private lemma singlePosMode_fst_self (n : ℕ) :
    (singlePosMode n).fst ((n : ℤ), (0 : ℤ)) = 1 := by
  simp [singlePosMode]

private lemma singlePosMode_fst_ne (n : ℕ) {p : ℤ × ℤ} (hp : p ≠ ((n : ℤ), (0 : ℤ))) :
    (singlePosMode n).fst p = 0 := by
  simp [singlePosMode, hp]

private lemma singlePosMode_snd (n : ℕ) : (singlePosMode n).snd = 0 := by
  simp [singlePosMode]

private lemma singlePosMode_mem_domain (n : ℕ) : singlePosMode n ∈ flatDirac.domain := by
  rw [mem_flatDirac_domain_iff]
  refine summable_of_ne_finset_zero (s := {((n : ℤ), (0 : ℤ))}) fun p hp ↦ ?_
  have hne : p ≠ ((n : ℤ), (0 : ℤ)) := by simpa using hp
  rw [singlePosMode_fst_ne n hne, singlePosMode_snd, lp.coeFn_zero, Pi.zero_apply, norm_zero,
    zero_pow two_ne_zero, add_zero, mul_zero]

private lemma norm_singlePosMode_le (n : ℕ) : ‖singlePosMode n‖ ≤ 1 := by
  refine (WithLp.prod_norm_le_norm_fst_add_norm_snd (singlePosMode n)).trans ?_
  rw [singlePosMode_snd, norm_zero, add_zero]
  simp [singlePosMode, lp.norm_single]

/-- **Infinite-dimensional separation witness**: on `SpinorHilbert` (which is infinite-dimensional),
the self-adjoint flat Dirac operator `flatDirac` and chiral grading `spinorGrading` form a twisted
`flatDirac`-Lipschitz pair `(spinorGrading, -spinorGrading)` with vanishing twisted commutator,
whereas `spinorGrading` is not untwisted `flatDirac`-Lipschitz. -/
theorem exists_isSelfAdjoint_isTwistedOperatorLipschitz_not_isOperatorLipschitz :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (D : H →ₗ.[ℂ] H) (T T' : H →L[ℂ] H),
      ¬ FiniteDimensional ℂ H ∧ IsSelfAdjoint D ∧
        D.IsTwistedOperatorLipschitz T T' ∧ ¬ D.IsOperatorLipschitz T := by
  refine ⟨SpinorHilbert, inferInstance, inferInstance, inferInstance, flatDirac, spinorGrading,
    -spinorGrading, ?_, isSelfAdjoint_flatDirac, ?_, ?_⟩
  · intro hfin
    have hli : LinearIndependent ℂ singlePosMode := by
      refine linearIndependent_iff'.2 fun s g hsum n hn ↦ ?_
      have h0 := congr_arg (fun ξ : SpinorHilbert ↦ ξ.fst ((n : ℤ), (0 : ℤ))) hsum
      rw [WithLp.zero_fst, lp.coeFn_zero, Pi.zero_apply] at h0
      have hsum_eval :
          (∑ k ∈ s, g k • singlePosMode k).fst ((n : ℤ), (0 : ℤ)) = g n := by
        change ((WithLp.fstL 2 ℂ ℓ^2(ℤ × ℤ, ℂ) ℓ^2(ℤ × ℤ, ℂ)) (∑ k ∈ s, g k • singlePosMode k))
            ((n : ℤ), (0 : ℤ)) = g n
        rw [map_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single n]
        · simp [singlePosMode_fst_self]
        · intro k _ hk
          have hne : ((n : ℤ), (0 : ℤ)) ≠ ((k : ℤ), (0 : ℤ)) := fun h ↦
            hk (Int.natCast_inj.mp (congrArg Prod.fst h)).symm
          simp [singlePosMode_fst_ne k hne]
        · intro hn'; exact False.elim (hn' hn)
      exact hsum_eval ▸ h0
    exact Module.Finite.not_linearIndependent_of_infinite _ hli
  · exact IsTwistedOperatorLipschitz.of_intertwines grading_mem_flatDirac_domain fun ξ ↦ by
      rw [flatDirac_spinorGrading, _root_.neg_apply]
  · intro hlip
    obtain ⟨C, _, hC⟩ := hlip.exists_norm_sub_le
    obtain ⟨n, hn⟩ := exists_nat_gt (C / (4 * Real.pi))
    have hbound := hC ⟨singlePosMode n, singlePosMode_mem_domain n⟩
    have hcomm : flatDirac ⟨spinorGrading (singlePosMode n),
          hlip.map_mem_domain ⟨singlePosMode n, singlePosMode_mem_domain n⟩⟩ -
        spinorGrading (flatDirac ⟨singlePosMode n, singlePosMode_mem_domain n⟩) =
        -((2 : ℂ) • spinorGrading (flatDirac ⟨singlePosMode n, singlePosMode_mem_domain n⟩)) := by
      have hsg := flatDirac_spinorGrading ⟨singlePosMode n, singlePosMode_mem_domain n⟩
      dsimp only at hsg
      rw [show (⟨spinorGrading (singlePosMode n),
            hlip.map_mem_domain ⟨singlePosMode n, singlePosMode_mem_domain n⟩⟩ :
            flatDirac.domain) =
          ⟨spinorGrading (singlePosMode n),
            grading_mem_flatDirac_domain ⟨singlePosMode n, singlePosMode_mem_domain n⟩⟩ from rfl,
        hsg, two_smul]
      abel
    have hcoeff : ‖(spinorGrading (flatDirac ⟨singlePosMode n, singlePosMode_mem_domain n⟩)).snd
        ((n : ℤ), (0 : ℤ))‖ = 2 * Real.pi * (n : ℝ) := by
      rw [spinorGrading_snd, lp.coeFn_neg, Pi.neg_apply, norm_neg, flatDirac_apply_snd,
        singlePosMode_fst_self, mul_one]
      norm_cast
      simp [abs_of_nonneg Real.pi_pos.le]
    have hle1 : 2 * (2 * Real.pi * (n : ℝ)) ≤
        ‖-((2 : ℂ) • spinorGrading (flatDirac ⟨singlePosMode n, singlePosMode_mem_domain n⟩))‖ := by
      rw [norm_neg, norm_smul, Complex.norm_ofNat, ← hcoeff]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (lp.norm_apply_le_norm (by norm_num) _ _).trans (WithLp.norm_snd_le (x := _))
    have hle2 :
        ‖-((2 : ℂ) • spinorGrading (flatDirac ⟨singlePosMode n, singlePosMode_mem_domain n⟩))‖ ≤
          C := by
      rw [← hcomm]
      exact hbound.trans (mul_le_of_le_one_right (by positivity) (norm_singlePosMode_le n))
    have hpi : 0 < 4 * Real.pi := by positivity
    have hlt : C < 4 * Real.pi * (n : ℝ) := by
      calc C = (4 * Real.pi) * (C / (4 * Real.pi)) := by field_simp
        _ < (4 * Real.pi) * (n : ℝ) := mul_lt_mul_of_pos_left hn hpi
        _ = 4 * Real.pi * (n : ℝ) := by ring
    linarith

end SeparationWitness
end LinearPMap
end
