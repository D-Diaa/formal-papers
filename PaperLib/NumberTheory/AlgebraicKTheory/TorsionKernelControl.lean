module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Vanishing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Quillen--Borel Rank Matching and Torsion Control of Etale Chern Kernels

Given a prime $p$, an abelian group $K$, and a $\mathbb{Z}_p$-module $M$, an additive homomorphism
$ch_0 : K \to M$ induces a $\mathbb{Z}_p$-linear map
$ch_p : \mathbb{Z}_p \otimes_{\mathbb{Z}} K \to M$ and a rationalized $\mathbb{Q}_p$-linear map
$ch_{\mathbb{Q}_p} : \mathbb{Q}_p \otimes_{\mathbb{Z}} K \to \mathbb{Q}_p \otimes_{\mathbb{Z}_p} M$.
Following Quillen (1973) and Soulé (1979), we establish under standard Lean axioms:
1. **Dimension-matching bijectivity and torsion containment**: surjectivity of $ch_{\mathbb{Q}_p}$
   under bounded $\mathbb{Q}_p$-dimension forces equal $\mathbb{Q}_p$-dimensions and bijectivity of
   $ch_{\mathbb{Q}_p}$, while injectivity of $ch_{\mathbb{Q}_p}$ forces
   $\ker(ch_0) \le K_{\mathrm{tors}}$.
2. **Quillen finite generation and kernel finiteness**: when $K$ is finitely generated over
   $\mathbb{Z}$, $K_{\mathrm{tors}}$ is finite of bounded positive exponent, and injectivity of
   $ch_{\mathbb{Q}_p}$ makes both $\ker(ch_0)$ and $\ker(ch_p)$ finite with bounded $p^e$-exponent
   on $\ker(ch_p)$.
3. **Soulé's prime-to-$p$ versus $p$-primary splitting**: $K_{\mathrm{tors}}^{(p')} \le \ker(ch_0)$
   unconditionally, flatness of $\mathbb{Z}_p$ over $\mathbb{Z}$ identifies the kernel of
   $x \mapsto 1 \otimes x \in \mathbb{Z}_p \otimes_{\mathbb{Z}} K$ with $K_{\mathrm{tors}}^{(p')}$,
   $\ker(ch_0)[p^\infty]$ injects into $\ker(ch_p)$, and rational injectivity splits
   $\ker(ch_0) \simeq \ker(ch_0)[p^\infty] \times K_{\mathrm{tors}}^{(p')}$.
4. **Concrete ground producers and sharpness counterexamples**: explicit models on $\mathbb{Z}$,
   $\mathbb{Z} \times \mathbb{Z}/(pq)\mathbb{Z}$, $\mathbb{Z}/48\mathbb{Z}$, and
   $\mathbb{Z}/p^{k+d}\mathbb{Z}$, plus counterexamples showing sharpness of the rank bound and of
   finite generation over $\mathbb{Z}$.

## Main declarations

* `AlgebraicKTheory.ChernKernelHom`: bundled Chern homomorphism wrapping `toAddMonoidHom : K →+ M`.
* `AlgebraicKTheory.ChernKernelHom.bijective_rationalMap_of_surjective_of_finrank_le`,
  `AlgebraicKTheory.ChernKernelHom.finrank_eq_of_surjective_of_finrank_le`,
  `AlgebraicKTheory.ChernKernelHom.rationalLinearEquivOfSurjectiveOfFinrankLe`: dimension-matching
  bijectivity over `ℚ_[p]`.
* `AlgebraicKTheory.chernKernel_one_tmul_padic_eq_zero_iff`,
  `AlgebraicKTheory.ChernKernelHom.ker_le_torsion_of_injective_rationalMap`: rational pure-tensor
  vanishing and integral torsion containment.
* `AlgebraicKTheory.chernKernel_finite_torsion_of_finite`,
  `AlgebraicKTheory.ChernKernelHom.finite_ker_of_injective_rationalMap`,
  `AlgebraicKTheory.ChernKernelHom.exists_uniform_padicPow_exponent_ker_padicMap`,
  `AlgebraicKTheory.ChernKernelHom.finite_ker_padicMap_of_injective_rationalMap`: finiteness and
  bounded exponent of integral and $p$-adic Chern kernels.
* `AlgebraicKTheory.primeToPKernelSubgroup`, `AlgebraicKTheory.padicKernelPrimarySubgroup`,
  `AlgebraicKTheory.chernKernel_one_tmul_padicInt_eq_zero_iff`,
  `AlgebraicKTheory.ChernKernelHom.injective_pPrimaryKerToPadicKer`,
  `AlgebraicKTheory.ChernKernelHom.ker_eq_primeToPKernel_of_ker_padicMap_eq_bot`,
  `AlgebraicKTheory.ChernKernelHom.kerSplittingEquiv`: Soulé's prime-to-$p$ annihilation and
  canonical torsion splitting of $\ker(ch_0)$.
* `AlgebraicKTheory.chernKernelIntCast`, `AlgebraicKTheory.chernKernelMixedZMod`,
  `AlgebraicKTheory.chernKernelZMod48`, `AlgebraicKTheory.chernKernelPrimePowTorsion`,
  `AlgebraicKTheory.chernKernelRankTwoCounterexample`,
  `AlgebraicKTheory.chernKernelInfiniteTorsionCounterexample`: concrete ground producers and
  sharpness counterexamples.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct nonZeroDivisors

universe u v

namespace AlgebraicKTheory

/-! ### Section 1: Bundled Chern Kernel Homomorphisms and Scalar-Extension Diagrams -/

section KernelHomAPI

/-- The $\mathbb{Z}_p$-linear map $(\mathbb{Z}_p \otimes_{\mathbb{Z}} K) \to M$ induced by
$ch_0 : K \to M$, sending $a \otimes x$ to $a \cdot ch_0(x)$.
See `\label{def:tors-chern-kernel-hom}`. -/
def chernKernelPadicMap (p : ℕ) [Fact p.Prime] {K : Type u} {M : Type v}
    [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M] (ch₀ : K →+ M) :
    (ℤ_[p] ⊗[ℤ] K) →ₗ[ℤ_[p]] M :=
  LinearMap.liftBaseChange ℤ_[p] ch₀.toIntLinearMap

/-- Evaluation of `chernKernelPadicMap` on `a ⊗ₜ x`. -/
theorem chernKernelPadicMap_tmul (p : ℕ) [Fact p.Prime] {K : Type u} {M : Type v}
    [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M] (ch₀ : K →+ M) (a : ℤ_[p]) (x : K) :
    chernKernelPadicMap p ch₀ (a ⊗ₜ[ℤ] x) = a • ch₀ x := rfl

/-- Evaluation of `chernKernelPadicMap` on `1 ⊗ₜ x` recovers `ch₀ x`. -/
theorem chernKernelPadicMap_one_tmul (p : ℕ) [Fact p.Prime] {K : Type u} {M : Type v}
    [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M] (ch₀ : K →+ M) (x : K) :
    chernKernelPadicMap p ch₀ ((1 : ℤ_[p]) ⊗ₜ[ℤ] x) = ch₀ x := by
  rw [chernKernelPadicMap_tmul, one_smul]

/-- The rationalized $\mathbb{Q}_p$-linear map $(\mathbb{Q}_p \otimes_{\mathbb{Z}} K) \to
(\mathbb{Q}_p \otimes_{\mathbb{Z}_p} M)$ sending $q \otimes x$ to $q \otimes ch_0(x)$.
See `\label{def:tors-chern-kernel-hom}`. -/
def chernKernelRationalMap (p : ℕ) [Fact p.Prime] {K : Type u} {M : Type v}
    [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M] (ch₀ : K →+ M) :
    (ℚ_[p] ⊗[ℤ] K) →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] M) :=
  LinearMap.liftBaseChange ℚ_[p]
    (((TensorProduct.mk ℤ_[p] ℚ_[p] M (1 : ℚ_[p])).restrictScalars ℤ).comp ch₀.toIntLinearMap)

/-- Evaluation of `chernKernelRationalMap` on `q ⊗ₜ x`. -/
theorem chernKernelRationalMap_tmul (p : ℕ) [Fact p.Prime] {K : Type u} {M : Type v}
    [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M] (ch₀ : K →+ M) (q : ℚ_[p]) (x : K) :
    chernKernelRationalMap p ch₀ (q ⊗ₜ[ℤ] x) = q ⊗ₜ[ℤ_[p]] ch₀ x := by
  change q • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ch₀ x) = q ⊗ₜ[ℤ_[p]] ch₀ x
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Evaluation of `chernKernelRationalMap` on `1 ⊗ₜ x`. -/
theorem chernKernelRationalMap_one_tmul (p : ℕ) [Fact p.Prime] {K : Type u} {M : Type v}
    [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M] (ch₀ : K →+ M) (x : K) :
    chernKernelRationalMap p ch₀ ((1 : ℚ_[p]) ⊗ₜ[ℤ] x) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ch₀ x :=
  chernKernelRationalMap_tmul p ch₀ 1 x

/-- A bundled integral-to-$p$-adic Chern kernel homomorphism from `K` into a $\mathbb{Z}_p$-module
`M`. See `\label{def:tors-chern-kernel-hom}`. -/
structure ChernKernelHom (p : ℕ) [Fact p.Prime] (K : Type u) (M : Type v)
    [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M] where
  /-- The underlying additive group homomorphism `K →+ M`. -/
  toAddMonoidHom : K →+ M

/-- Construct a `ChernKernelHom` from an additive group homomorphism `K →+ M`. -/
def chernKernelOfAddMonoidHom (p : ℕ) [Fact p.Prime] {K : Type u} {M : Type v}
    [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M] (ch₀ : K →+ M) : ChernKernelHom p K M :=
  ⟨ch₀⟩

/-- Projection `toAddMonoidHom` of `chernKernelOfAddMonoidHom p ch₀`. -/
@[scoped simp]
theorem chernKernelOfAddMonoidHom_toAddMonoidHom (p : ℕ) [Fact p.Prime] {K : Type u} {M : Type v}
    [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M] (ch₀ : K →+ M) :
    (chernKernelOfAddMonoidHom p ch₀).toAddMonoidHom = ch₀ := rfl

namespace ChernKernelHom

variable {p : ℕ} [Fact p.Prime] {K : Type u} {M : Type v}
variable [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M]

/-- `FunLike` instance evaluating a `ChernKernelHom` via `toAddMonoidHom`. -/
scoped instance instFunLike : FunLike (ChernKernelHom p K M) K M where
  coe ch := ch.toAddMonoidHom
  coe_injective | ⟨_⟩, ⟨_⟩, h => congrArg mk (DFunLike.coe_injective h)

/-- `AddMonoidHomClass` instance for `ChernKernelHom`. -/
scoped instance instAddMonoidHomClass :
    AddMonoidHomClass (ChernKernelHom p K M) K M where
  map_add ch := ch.toAddMonoidHom.map_add
  map_zero ch := ch.toAddMonoidHom.map_zero

/-- Pointwise extensionality for `ChernKernelHom`. -/
theorem ext {ch₁ ch₂ : ChernKernelHom p K M} (h : ∀ x : K, ch₁ x = ch₂ x) : ch₁ = ch₂ :=
  DFunLike.ext ch₁ ch₂ h

/-- Applying `toAddMonoidHom` agrees with coercion to a function. -/
theorem toAddMonoidHom_apply (ch : ChernKernelHom p K M) (x : K) : ch.toAddMonoidHom x = ch x := rfl

/-- Zero `ChernKernelHom`. -/
scoped instance instZero : Zero (ChernKernelHom p K M) := ⟨⟨0⟩⟩

/-- Default `Inhabited` instance on `ChernKernelHom p K M`. -/
scoped instance instInhabited : Inhabited (ChernKernelHom p K M) := ⟨0⟩

/-- Underlying additive homomorphism of `0 : ChernKernelHom p K M`. -/
@[scoped simp]
theorem toAddMonoidHom_zero : (0 : ChernKernelHom p K M).toAddMonoidHom = 0 := rfl

/-- The induced $\mathbb{Z}_p$-linear map $(\mathbb{Z}_p \otimes_{\mathbb{Z}} K) \to M$.
See `\label{def:tors-chern-kernel-hom}`. -/
def padicMap (ch : ChernKernelHom p K M) : (ℤ_[p] ⊗[ℤ] K) →ₗ[ℤ_[p]] M :=
  chernKernelPadicMap p ch.toAddMonoidHom

/-- Unfolding `padicMap` on a constructed `ChernKernelHom`. -/
@[scoped simp]
theorem padicMap_mk (ch₀ : K →+ M) :
    (⟨ch₀⟩ : ChernKernelHom p K M).padicMap = chernKernelPadicMap p ch₀ := rfl

/-- Evaluation of `ch.padicMap` on `a ⊗ₜ x`. -/
theorem padicMap_tmul (ch : ChernKernelHom p K M) (a : ℤ_[p]) (x : K) :
    ch.padicMap (a ⊗ₜ[ℤ] x) = a • ch x := rfl

/-- Evaluation of `ch.padicMap` on `1 ⊗ₜ x`. -/
theorem padicMap_one_tmul (ch : ChernKernelHom p K M) (x : K) :
    ch.padicMap ((1 : ℤ_[p]) ⊗ₜ[ℤ] x) = ch x := chernKernelPadicMap_one_tmul p ch.toAddMonoidHom x

/-- The induced $\mathbb{Q}_p$-linear comparison map $(\mathbb{Q}_p \otimes_{\mathbb{Z}} K) \to
(\mathbb{Q}_p \otimes_{\mathbb{Z}_p} M)$. See `\label{def:tors-chern-kernel-hom}`. -/
def rationalMap (ch : ChernKernelHom p K M) : (ℚ_[p] ⊗[ℤ] K) →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] M) :=
  chernKernelRationalMap p ch.toAddMonoidHom

/-- Unfolding `rationalMap` on a constructed `ChernKernelHom`. -/
@[scoped simp]
theorem rationalMap_mk (ch₀ : K →+ M) :
    (⟨ch₀⟩ : ChernKernelHom p K M).rationalMap = chernKernelRationalMap p ch₀ := rfl

/-- Evaluation of `ch.rationalMap` on `q ⊗ₜ x`. -/
theorem rationalMap_tmul (ch : ChernKernelHom p K M) (q : ℚ_[p]) (x : K) :
    ch.rationalMap (q ⊗ₜ[ℤ] x) = q ⊗ₜ[ℤ_[p]] ch x :=
  chernKernelRationalMap_tmul p ch.toAddMonoidHom q x

/-- Evaluation of `ch.rationalMap` on `1 ⊗ₜ x`. -/
theorem rationalMap_one_tmul (ch : ChernKernelHom p K M) (x : K) :
    ch.rationalMap ((1 : ℚ_[p]) ⊗ₜ[ℤ] x) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ch x :=
  chernKernelRationalMap_one_tmul p ch.toAddMonoidHom x

/-- The `padicMap` of `0 : ChernKernelHom p K M` is `0`. -/
@[scoped simp]
theorem padicMap_zero : (0 : ChernKernelHom p K M).padicMap = 0 :=
  TensorProduct.AlgebraTensorModule.ext fun a _ ↦ smul_zero a

/-- The `rationalMap` of `0 : ChernKernelHom p K M` is `0`. -/
@[scoped simp]
theorem rationalMap_zero : (0 : ChernKernelHom p K M).rationalMap = 0 :=
  TensorProduct.AlgebraTensorModule.ext fun q x ↦
    (rationalMap_tmul 0 q x).trans (TensorProduct.tmul_zero M q)

/-- Scalar extension of `ch.padicMap` to `ℚ_[p]` factors `ch.rationalMap` across `cancelBaseChange`.
See `\label{prop:tors-base-change-diagram}`. -/
theorem baseChange_padicMap_eq (ch : ChernKernelHom p K M) :
    LinearMap.baseChange ℚ_[p] ch.padicMap = ch.rationalMap.comp
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℤ_[p] ℚ_[p] ℚ_[p] K).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro q z
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, padicMap_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, rationalMap_tmul]
    exact (TensorProduct.smul_tmul a q (ch x)).symm
  | add _ _ hz₁ hz₂ => rw [TensorProduct.tmul_add, map_add, map_add, hz₁, hz₂]

/-- Evaluating `ch.rationalMap` after `cancelBaseChange` on `1 ⊗ₜ z` gives `1 ⊗ₜ ch.padicMap z`.
See `\label{prop:tors-base-change-diagram}`. -/
theorem rationalMap_cancelBaseChange_one_tmul (ch : ChernKernelHom p K M) (z : ℤ_[p] ⊗[ℤ] K) :
    ch.rationalMap (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℤ_[p] ℚ_[p] ℚ_[p] K
      ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z)) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ch.padicMap z := by
  have h := LinearMap.congr_fun ch.baseChange_padicMap_eq ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z)
  rw [LinearMap.baseChange_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
  exact h.symm

/-- Injectivity of `LinearMap.baseChange ℚ_[p] ch.padicMap` iff injectivity of `ch.rationalMap`.
See `\label{prop:tors-base-change-diagram}`. -/
theorem injective_baseChange_padicMap_iff (ch : ChernKernelHom p K M) :
    Function.Injective (LinearMap.baseChange ℚ_[p] ch.padicMap) ↔
      Function.Injective ch.rationalMap := by
  rw [ch.baseChange_padicMap_eq, LinearMap.coe_comp, LinearEquiv.coe_coe]
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange
    ℤ ℤ_[p] ℚ_[p] ℚ_[p] K).toEquiv.injective_comp ch.rationalMap

/-- Bijectivity of `LinearMap.baseChange ℚ_[p] ch.padicMap` iff bijectivity of `ch.rationalMap`. -/
theorem bijective_baseChange_padicMap_iff (ch : ChernKernelHom p K M) :
    Function.Bijective (LinearMap.baseChange ℚ_[p] ch.padicMap) ↔
      Function.Bijective ch.rationalMap := by
  have hsurj : Function.Surjective (LinearMap.baseChange ℚ_[p] ch.padicMap) ↔
      Function.Surjective ch.rationalMap := by
    rw [ch.baseChange_padicMap_eq, LinearMap.coe_comp, LinearEquiv.coe_coe]
    exact (TensorProduct.AlgebraTensorModule.cancelBaseChange
      ℤ ℤ_[p] ℚ_[p] ℚ_[p] K).surjective.of_comp_iff ch.rationalMap
  rw [Function.Bijective, Function.Bijective, ch.injective_baseChange_padicMap_iff, hsurj]

end ChernKernelHom

end KernelHomAPI

open scoped ChernKernelHom

/-! ### Section 2: Equal-or-Bounded Dimension Bijectivity and Integral Torsion Containment -/

section DimensionAndTorsion

private lemma module_finite_baseChange_ring {R : Type*} (A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (N : Type*) [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Module.Finite A (A ⊗[R] N) := by
  classical
  obtain ⟨S, hS⟩ := ‹Module.Finite R N›.fg_top
  refine ⟨⟨S.image (fun x : N ↦ (1 : A) ⊗ₜ[R] x), eq_top_iff.mpr ?_⟩⟩
  let spanSet : Submodule A (A ⊗[R] N) :=
    Submodule.span A ((S.image (fun y : N ↦ (1 : A) ⊗ₜ[R] y) : Finset (A ⊗[R] N)) : Set (A ⊗[R] N))
  suffices hall : ∀ z : A ⊗[R] N, z ∈ spanSet from fun z _ ↦ hall z
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    have h1x : (1 : A) ⊗ₜ[R] x ∈ spanSet := by
      refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))) ?_ ?_ ?_
        (hS.ge (Submodule.mem_top : x ∈ ⊤))
      · rw [TensorProduct.tmul_zero]
        exact Submodule.zero_mem spanSet
      · intro _ _ _ _ hy₁ hy₂
        rw [TensorProduct.tmul_add]
        exact Submodule.add_mem spanSet hy₁ hy₂
      · intro r _ _ hy
        rw [TensorProduct.tmul_smul, ← algebraMap_smul A r]
        exact Submodule.smul_mem spanSet (algebraMap R A r) hy
    have hsmul : a • ((1 : A) ⊗ₜ[R] x) = a ⊗ₜ[R] x := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← hsmul]
    exact Submodule.smul_mem spanSet a h1x
  | add _ _ hz₁ hz₂ => exact Submodule.add_mem spanSet hz₁ hz₂

/-- If `K` is finitely generated over `ℤ`, `ℚ_[p] ⊗[ℤ] K` is finite-dimensional over `ℚ_[p]`. -/
theorem chernKernel_finiteDimensional_padicTensor (p : ℕ) [Fact p.Prime] (K : Type u)
    [AddCommGroup K] [Module.Finite ℤ K] : FiniteDimensional ℚ_[p] (ℚ_[p] ⊗[ℤ] K) :=
  module_finite_baseChange_ring ℚ_[p] K

private lemma exists_trivial_relation_of_one_tmul_eq_zero (R : Type*) [CommRing R] [Module.Flat ℤ R]
    {K : Type u} [AddCommGroup K] {x : K} (h0 : ((1 : R) ⊗ₜ[ℤ] x : R ⊗[ℤ] K) = 0) :
    ∃ (k : ℕ) (a : Fin 1 → Fin k → ℤ) (y : Fin k → R),
      (1 : R) = ∑ j : Fin k, a 0 j • y j ∧ ∀ j : Fin k, a 0 j • x = 0 := by
  have hcomm : (x ⊗ₜ[ℤ] (1 : R) : K ⊗[ℤ] R) = 0 := by
    simpa using congrArg (TensorProduct.comm ℤ R K) h0
  let m : Fin 1 → K := fun _ ↦ x
  have hsum : ∑ i : Fin 1, m i ⊗ₜ[ℤ] (fun _ : Fin 1 ↦ (1 : R)) i = (0 : K ⊗[ℤ] R) := by
    rw [Fin.sum_univ_one]
    exact hcomm
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap
    (M := R) (Submodule.span ℤ (Set.range m)).subtype (Submodule.injective_subtype _)
  obtain ⟨k, a, y, hay, hax⟩ :=
    TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective ℤ hinj hsum
  refine ⟨k, a, y, hay 0, fun j ↦ ?_⟩
  have h := hax j
  rwa [Fin.sum_univ_one] at h

private lemma one_tmul_charZero_field_eq_zero_iff (F : Type*) [Field F] [CharZero F]
    {K : Type u} [AddCommGroup K] (x : K) :
    ((1 : F) ⊗ₜ[ℤ] x : F ⊗[ℤ] K) = 0 ↔ IsOfFinAddOrder x := by
  constructor
  · intro h0
    obtain ⟨k, a, y, hay0, hax⟩ := exists_trivial_relation_of_one_tmul_eq_zero F h0
    have hex : ∃ j : Fin k, a 0 j ≠ 0 := by
      by_contra hall
      push Not at hall
      refine one_ne_zero (hay0.trans (Finset.sum_eq_zero fun j _ ↦ ?_))
      rw [hall j, zero_smul]
    obtain ⟨j, hj⟩ := hex
    exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨a 0 j, hj, hax j⟩
  · intro hx
    obtain ⟨n, hn_pos, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
    have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hnsmul : (n : F) • ((1 : F) ⊗ₜ[ℤ] x : F ⊗[ℤ] K) = 0 := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← Nat.cast_smul_eq_nsmul ℤ n x] at *
      rw [← Int.cast_natCast n, ← zsmul_one (n : ℤ), TensorProduct.smul_tmul, hnx,
        TensorProduct.tmul_zero]
    calc
      ((1 : F) ⊗ₜ[ℤ] x : F ⊗[ℤ] K) = ((n : F)⁻¹ * (n : F)) • ((1 : F) ⊗ₜ[ℤ] x) := by
        rw [inv_mul_cancel₀ hnF, one_smul]
      _ = (n : F)⁻¹ • ((n : F) • ((1 : F) ⊗ₜ[ℤ] x)) := mul_smul (n : F)⁻¹ (n : F) _
      _ = 0 := by rw [hnsmul, smul_zero]

/-- In `ℚ ⊗[ℤ] K`, the pure tensor `1 ⊗ₜ x` vanishes iff `x` has finite additive order. -/
theorem chernKernel_one_tmul_rat_eq_zero_iff {K : Type u} [AddCommGroup K] (x : K) :
    ((1 : ℚ) ⊗ₜ[ℤ] x : ℚ ⊗[ℤ] K) = 0 ↔ IsOfFinAddOrder x :=
  one_tmul_charZero_field_eq_zero_iff ℚ x

/-- In `ℚ_[p] ⊗[ℤ] K`, the pure tensor `1 ⊗ₜ x` vanishes iff `x` has finite additive order.
See `\label{thm:tors-integral-torsion-containment}`. -/
theorem chernKernel_one_tmul_padic_eq_zero_iff (p : ℕ) [Fact p.Prime] {K : Type u}
    [AddCommGroup K] (x : K) :
    ((1 : ℚ_[p]) ⊗ₜ[ℤ] x : ℚ_[p] ⊗[ℤ] K) = 0 ↔ IsOfFinAddOrder x :=
  one_tmul_charZero_field_eq_zero_iff ℚ_[p] x

namespace ChernKernelHom

variable {p : ℕ} [Fact p.Prime] {K : Type u} {M : Type v}
variable [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M]

/-- **Quillen--Borel Dimension Equality**: if `ch.rationalMap` is surjective under bounded
`ℚ_[p]`-dimension, both `ℚ_[p]`-dimensions agree. See `\label{thm:tors-dimension-bijectivity}`. -/
theorem finrank_eq_of_surjective_of_finrank_le (ch : ChernKernelHom p K M)
    [FiniteDimensional ℚ_[p] (ℚ_[p] ⊗[ℤ] K)] (hsurj : Function.Surjective ch.rationalMap)
    (hle : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] K) ≤ Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M)) :
    Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] K) = Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M) := by
  have hquot := LinearEquiv.finrank_eq (ch.rationalMap.quotKerEquivOfSurjective hsurj)
  have hrn := Submodule.finrank_quotient_add_finrank (LinearMap.ker ch.rationalMap)
  omega

/-- Surjectivity of `ch.rationalMap` under bounded `ℚ_[p]`-dimension implies injectivity. -/
theorem injective_rationalMap_of_surjective_of_finrank_le (ch : ChernKernelHom p K M)
    [FiniteDimensional ℚ_[p] (ℚ_[p] ⊗[ℤ] K)] (hsurj : Function.Surjective ch.rationalMap)
    (hle : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] K) ≤ Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M)) :
    Function.Injective ch.rationalMap := by
  have hquot := LinearEquiv.finrank_eq (ch.rationalMap.quotKerEquivOfSurjective hsurj)
  have hrn := Submodule.finrank_quotient_add_finrank (LinearMap.ker ch.rationalMap)
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

/-- **Quillen--Borel Dimension-Matching Bijectivity**: surjectivity of `ch.rationalMap` with
`finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] K) ≤ finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M)` implies bijectivity.
See `\label{thm:tors-dimension-bijectivity}`. -/
theorem bijective_rationalMap_of_surjective_of_finrank_le (ch : ChernKernelHom p K M)
    [FiniteDimensional ℚ_[p] (ℚ_[p] ⊗[ℤ] K)] (hsurj : Function.Surjective ch.rationalMap)
    (hle : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] K) ≤ Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M)) :
    Function.Bijective ch.rationalMap :=
  ⟨ch.injective_rationalMap_of_surjective_of_finrank_le hsurj hle, hsurj⟩

/-- Bundled `ℚ_[p]`-linear isomorphism `(ℚ_[p] ⊗[ℤ] K) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] M)` from
surjectivity and bounded `ℚ_[p]`-dimension. See `\label{thm:tors-dimension-bijectivity}`. -/
def rationalLinearEquivOfSurjectiveOfFinrankLe (ch : ChernKernelHom p K M)
    [FiniteDimensional ℚ_[p] (ℚ_[p] ⊗[ℤ] K)] (hsurj : Function.Surjective ch.rationalMap)
    (hle : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] K) ≤ Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M)) :
    (ℚ_[p] ⊗[ℤ] K) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] M) :=
  LinearEquiv.ofBijective ch.rationalMap
    (ch.bijective_rationalMap_of_surjective_of_finrank_le hsurj hle)

/-- **Integral Torsion Containment**: whenever `ch.rationalMap` is injective, every element in
`AddMonoidHom.ker ch.toAddMonoidHom` has finite additive order.
See `\label{thm:tors-integral-torsion-containment}`. -/
theorem isOfFinAddOrder_of_mem_ker (ch : ChernKernelHom p K M)
    (hinj : Function.Injective ch.rationalMap) {x : K}
    (hx : x ∈ AddMonoidHom.ker ch.toAddMonoidHom) : IsOfFinAddOrder x := by
  rw [← chernKernel_one_tmul_padic_eq_zero_iff p x]
  apply hinj
  rw [ch.rationalMap_one_tmul, ← ch.toAddMonoidHom_apply x, AddMonoidHom.mem_ker.mp hx,
    TensorProduct.tmul_zero, map_zero]

/-- **Integral Torsion Containment (Subgroup Form)**: injectivity of `ch.rationalMap` implies
`AddMonoidHom.ker ch.toAddMonoidHom ≤ AddCommGroup.torsion K`.
See `\label{thm:tors-integral-torsion-containment}`. -/
theorem ker_le_torsion_of_injective_rationalMap (ch : ChernKernelHom p K M)
    (hinj : Function.Injective ch.rationalMap) :
    AddMonoidHom.ker ch.toAddMonoidHom ≤ AddCommGroup.torsion K :=
  fun _ hx ↦ ch.isOfFinAddOrder_of_mem_ker hinj hx

/-- When `K` is `ℤ`-torsion-free and `ch.rationalMap` is injective, `ker ch.toAddMonoidHom = ⊥`. -/
theorem ker_eq_bot_of_torsionFree_of_injective_rationalMap (ch : ChernKernelHom p K M)
    [Module.IsTorsionFree ℤ K] (hinj : Function.Injective ch.rationalMap) :
    AddMonoidHom.ker ch.toAddMonoidHom = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have htor : x ∈ (Submodule.torsion ℤ K).toAddSubgroup := by
    rw [Submodule.torsion_int]
    exact ch.isOfFinAddOrder_of_mem_ker hinj hx
  have hbot : Submodule.torsion ℤ K = ⊥ :=
    (Submodule.isTorsionFree_iff_torsion_eq_bot (R := ℤ) (M := K)).mp inferInstance
  simpa [hbot] using htor

end ChernKernelHom

/-- Standalone dimension-matching bijectivity for an unbundled additive homomorphism `ch₀ : K →+ M`.
See `\label{thm:tors-dimension-bijectivity}`. -/
theorem chernKernel_bijective_of_surjective_of_finrank_le (p : ℕ) [Fact p.Prime]
    {K : Type u} {M : Type v} [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M] (ch₀ : K →+ M)
    [FiniteDimensional ℚ_[p] (ℚ_[p] ⊗[ℤ] K)]
    (hsurj : Function.Surjective (chernKernelRationalMap p ch₀))
    (hle : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] K) ≤ Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M)) :
    Function.Bijective (chernKernelRationalMap p ch₀) ∧
      Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] K) = Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] M) :=
  ⟨(chernKernelOfAddMonoidHom p ch₀).bijective_rationalMap_of_surjective_of_finrank_le hsurj hle,
    (chernKernelOfAddMonoidHom p ch₀).finrank_eq_of_surjective_of_finrank_le hsurj hle⟩

end DimensionAndTorsion

/-! ### Section 3: Quillen Finite Generation and Finiteness of Integral and $p$-adic Kernels -/

section KernelFiniteness

private lemma mem_torsion_iff_mem_submodule {K : Type u} [AddCommGroup K] {x : K} :
    x ∈ AddCommGroup.torsion K ↔ x ∈ Submodule.torsion ℤ K := by
  rw [← Submodule.torsion_int]
  rfl

/-- For any finitely generated abelian group `K` (`[Module.Finite ℤ K]`), `AddCommGroup.torsion K`
is annihilated by a uniform positive integer exponent `D > 0`.
See `\label{thm:tors-quillen-fg-torsion-finite}`. -/
theorem chernKernel_exists_exponent_torsion_of_finite (K : Type u)
    [AddCommGroup K] [Module.Finite ℤ K] :
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ AddCommGroup.torsion K, D • x = 0 := by
  classical
  let T : Submodule ℤ K := Submodule.torsion ℤ K
  obtain ⟨S, hS⟩ := (Module.Finite.of_fg (IsNoetherian.noetherian T)).fg_top
  have hord : ∀ g : T, ∃ n : ℕ, 0 < n ∧ n • (g : K) = 0 := fun g ↦
    isOfFinAddOrder_iff_nsmul_eq_zero.mp (mem_torsion_iff_mem_submodule.mpr g.2)
  let ordOf : T → ℕ := fun g ↦ Classical.choose (hord g)
  have hord_pos : ∀ g : T, 0 < ordOf g := fun g ↦ (Classical.choose_spec (hord g)).1
  have hord_smul : ∀ g : T, ordOf g • g = 0 := fun g ↦
    Subtype.ext (Classical.choose_spec (hord g)).2
  refine ⟨∏ g ∈ S, ordOf g, Finset.prod_pos fun g _ ↦ hord_pos g, fun x hx ↦ ?_⟩
  let xt : T := ⟨x, mem_torsion_iff_mem_submodule.mp hx⟩
  suffices hsub : (∏ g ∈ S, ordOf g) • xt = 0 from congrArg Subtype.val hsub
  refine Submodule.span_induction ?_ (smul_zero _) ?_ ?_ (hS.ge (Submodule.mem_top : xt ∈ ⊤))
  · intro g hg
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem ordOf hg
    rw [hq, mul_comm, mul_smul, hord_smul g, smul_zero]
  · intro _ _ _ _ hy₁ hy₂
    rw [smul_add, hy₁, hy₂, add_zero]
  · intro _ _ _ hy
    rw [smul_comm, hy, smul_zero]

/-- **Quillen Torsion Finiteness**: for any finitely generated abelian group `K`
(`[Module.Finite ℤ K]`), `AddCommGroup.torsion K` is `Finite`.
See `\label{thm:tors-quillen-fg-torsion-finite}`. -/
theorem chernKernel_finite_torsion_of_finite (K : Type u) [AddCommGroup K] [Module.Finite ℤ K] :
    Finite (AddCommGroup.torsion K) := by
  classical
  obtain ⟨D, hD_pos, hD_kill⟩ := chernKernel_exists_exponent_torsion_of_finite K
  let T : Submodule ℤ K := Submodule.torsion ℤ K
  obtain ⟨S, hS⟩ := (Module.Finite.of_fg (IsNoetherian.noetherian T)).fg_top
  have _hne : NeZero D := ⟨hD_pos.ne'⟩
  have hFinIdx : Finite (S → Fin D) := inferInstance
  let Φ : (S → Fin D) → AddCommGroup.torsion K := fun c ↦
    ⟨∑ g ∈ S.attach, (c g).val • (g.1 : K), AddSubgroup.sum_mem _ fun g _ ↦
      AddSubgroup.nsmul_mem _ (mem_torsion_iff_mem_submodule.mpr g.1.2) (c g).val⟩
  have hsurj : Function.Surjective Φ := by
    rintro ⟨x, hx⟩
    obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp
      (hS.ge (Submodule.mem_top : (⟨x, mem_torsion_iff_mem_submodule.mp hx⟩ : T) ∈ ⊤))
    let c : S → Fin D := fun g ↦ ⟨(f g.1 % (D : ℤ)).toNat, by
      have h0 := Int.emod_nonneg (f g.1) (Int.natCast_ne_zero.mpr hD_pos.ne')
      have h1 := Int.emod_lt_of_pos (f g.1) (Int.natCast_pos.mpr hD_pos)
      omega⟩
    refine ⟨c, Subtype.ext ?_⟩
    change ∑ g ∈ S.attach, (c g).val • (g.1 : K) = x
    have hf_val : ∑ g ∈ S, f g • (g : K) = x := by simpa using congrArg Subtype.val hf
    rw [← hf_val, ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hD_g : (D : ℤ) • (g.1 : K) = 0 := by
      rw [natCast_zsmul]
      exact hD_kill (g.1 : K) (mem_torsion_iff_mem_submodule.mpr g.1.2)
    have hdiv := (Int.mul_ediv_add_emod (f g.1) (D : ℤ)).symm
    have hc_eq : ((c g).val : ℤ) = f g.1 % (D : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg (f g.1) (Int.natCast_ne_zero.mpr hD_pos.ne'))
    calc
      (c g).val • (g.1 : K) = (f g.1 % (D : ℤ)) • (g.1 : K) := by rw [← natCast_zsmul, hc_eq]
      _ = ((D : ℤ) * (f g.1 / (D : ℤ))) • (g.1 : K) + (f g.1 % (D : ℤ)) • (g.1 : K) := by
        rw [mul_comm, mul_smul, hD_g, smul_zero, zero_add]
      _ = f g.1 • (g.1 : K) := by rw [← add_smul, ← hdiv]
  exact @Finite.of_surjective _ _ hFinIdx Φ hsurj

/-- In `ℚ_[p] ⊗[ℤ_[p]] N` for any `ℤ_[p]`-module `N`, `1 ⊗ₜ z = 0` iff `((p : ℤ_[p]) ^ k) • z = 0`
for some `k : ℕ`. See `\label{thm:tors-padic-kernel-finiteness}`. -/
theorem padicKernel_one_tmul_eq_zero_iff_exists_pow_smul (p : ℕ) [Fact p.Prime]
    {N : Type u} [AddCommGroup N] [Module ℤ_[p] N] (z : N) :
    ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z : ℚ_[p] ⊗[ℤ_[p]] N) = 0 ↔ ∃ k : ℕ, ((p : ℤ_[p]) ^ k) • z = 0 := by
  constructor
  · intro hz
    have hmk : TensorProduct.mk ℤ_[p] ℚ_[p] N (1 : ℚ_[p]) z =
        TensorProduct.mk ℤ_[p] ℚ_[p] N (1 : ℚ_[p]) 0 := by simpa using hz
    obtain ⟨a, ha⟩ :=
      (IsLocalizedModule.eq_iff_exists (ℤ_[p]⁰) (TensorProduct.mk ℤ_[p] ℚ_[p] N 1)).mp hmk
    have ha_smul : (a : ℤ_[p]) • z = 0 := by simpa [Submonoid.smul_def] using ha
    have ha_ne : (a : ℤ_[p]) ≠ 0 := nonZeroDivisors.coe_ne_zero a
    let u : ℤ_[p]ˣ := PadicInt.unitCoeff ha_ne
    let k : ℕ := (a : ℤ_[p]).valuation
    have hu_smul : (u : ℤ_[p]) • (((p : ℤ_[p]) ^ k) • z) = 0 := by
      rw [← mul_smul, ← PadicInt.unitCoeff_spec ha_ne]
      exact ha_smul
    refine ⟨k, ?_⟩
    calc
      ((p : ℤ_[p]) ^ k) • z = ((↑u⁻¹ : ℤ_[p]) * (u : ℤ_[p])) • (((p : ℤ_[p]) ^ k) • z) := by
        rw [Units.inv_mul, one_smul]
      _ = (↑u⁻¹ : ℤ_[p]) • ((u : ℤ_[p]) • (((p : ℤ_[p]) ^ k) • z)) := mul_smul _ _ _
      _ = 0 := by rw [hu_smul, smul_zero]
  · rintro ⟨k, hk⟩
    have hp_ne : ((p : ℚ_[p]) ^ k) ≠ 0 :=
      pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hq_smul : ((p : ℚ_[p]) ^ k) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z : ℚ_[p] ⊗[ℤ_[p]] N) = 0 := by
      have hcast : ((p : ℚ_[p]) ^ k) = ((p : ℤ_[p]) ^ k) • (1 : ℚ_[p]) := by
        rw [Algebra.smul_def, mul_one, PadicInt.algebraMap_apply]
        rfl
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, hcast, TensorProduct.smul_tmul, hk,
        TensorProduct.tmul_zero]
    calc
      ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z : ℚ_[p] ⊗[ℤ_[p]] N) =
          (((p : ℚ_[p]) ^ k)⁻¹ * ((p : ℚ_[p]) ^ k)) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z) := by
        rw [inv_mul_cancel₀ hp_ne, one_smul]
      _ = ((p : ℚ_[p]) ^ k)⁻¹ • (((p : ℚ_[p]) ^ k) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z)) := mul_smul _ _ _
      _ = 0 := by rw [hq_smul, smul_zero]

namespace ChernKernelHom

variable {p : ℕ} [Fact p.Prime] {K : Type u} {M : Type v}
variable [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M]

/-- **Integral Chern Kernel Finiteness**: when `[Module.Finite ℤ K]` and `ch.rationalMap` is
injective, `AddMonoidHom.ker ch.toAddMonoidHom` is `Finite`.
See `\label{thm:tors-quillen-fg-torsion-finite}`. -/
theorem finite_ker_of_injective_rationalMap (ch : ChernKernelHom p K M)
    [Module.Finite ℤ K] (hinj : Function.Injective ch.rationalMap) :
    Finite (AddMonoidHom.ker ch.toAddMonoidHom) := by
  have hfin_tors : Finite (AddCommGroup.torsion K) := chernKernel_finite_torsion_of_finite K
  have hle : (AddMonoidHom.ker ch.toAddMonoidHom : Set K) ⊆ (AddCommGroup.torsion K : Set K) :=
    ch.ker_le_torsion_of_injective_rationalMap hinj
  exact @Finite.of_injective _ _ hfin_tors (Set.inclusion hle) (Set.inclusion_injective hle)

/-- Whenever `ch.rationalMap` is injective, every `z ∈ LinearMap.ker ch.padicMap` is annihilated by
some power `(p : ℤ_[p]) ^ k`. See `\label{thm:tors-padic-kernel-finiteness}`. -/
theorem exists_padicPow_smul_eq_zero_of_mem_ker_padicMap (ch : ChernKernelHom p K M)
    (hinj : Function.Injective ch.rationalMap) {z : ℤ_[p] ⊗[ℤ] K}
    (hz : z ∈ LinearMap.ker ch.padicMap) : ∃ k : ℕ, ((p : ℤ_[p]) ^ k) • z = 0 := by
  rw [← padicKernel_one_tmul_eq_zero_iff_exists_pow_smul p z]
  apply ch.injective_baseChange_padicMap_iff.mpr hinj
  rw [LinearMap.baseChange_tmul, LinearMap.mem_ker.mp hz, TensorProduct.tmul_zero, map_zero]

/-- Whenever `K` is finitely generated over `ℤ`, `LinearMap.ker ch.padicMap` is FG over `ℤ_[p]`. -/
theorem fg_ker_padicMap_of_finite (ch : ChernKernelHom p K M) [Module.Finite ℤ K] :
    (LinearMap.ker ch.padicMap).FG := by
  have hfin_tp : Module.Finite ℤ_[p] (ℤ_[p] ⊗[ℤ] K) := module_finite_baseChange_ring ℤ_[p] K
  have hnoeth : IsNoetherian ℤ_[p] (ℤ_[p] ⊗[ℤ] K) :=
    @isNoetherian_of_isNoetherianRing_of_finite ℤ_[p] (ℤ_[p] ⊗[ℤ] K) _ _ _ _ hfin_tp
  exact @IsNoetherian.noetherian _ _ _ _ _ hnoeth (LinearMap.ker ch.padicMap)

/-- **Uniform $p^e$-Exponent of the $p$-adic Chern Kernel**: when `[Module.Finite ℤ K]` and
`Function.Injective ch.rationalMap`, a uniform power `(p : ℤ_[p]) ^ e` annihilates
`LinearMap.ker ch.padicMap`. See `\label{thm:tors-padic-kernel-finiteness}`. -/
theorem exists_uniform_padicPow_exponent_ker_padicMap (ch : ChernKernelHom p K M)
    [Module.Finite ℤ K] (hinj : Function.Injective ch.rationalMap) :
    ∃ e : ℕ, ∀ z ∈ LinearMap.ker ch.padicMap, ((p : ℤ_[p]) ^ e) • z = 0 := by
  classical
  let P : Submodule ℤ_[p] (ℤ_[p] ⊗[ℤ] K) := LinearMap.ker ch.padicMap
  obtain ⟨S, hS⟩ := (Module.Finite.of_fg ch.fg_ker_padicMap_of_finite).fg_top
  have hpow : ∀ g : P, ∃ k : ℕ, ((p : ℤ_[p]) ^ k) • (g : ℤ_[p] ⊗[ℤ] K) = 0 :=
    fun g ↦ ch.exists_padicPow_smul_eq_zero_of_mem_ker_padicMap hinj g.2
  let expOf : P → ℕ := fun g ↦ Classical.choose (hpow g)
  have hexp_spec : ∀ g : P, ((p : ℤ_[p]) ^ expOf g) • g = 0 := fun g ↦
    Subtype.ext (Classical.choose_spec (hpow g))
  let e : ℕ := S.sup expOf
  refine ⟨e, fun z hz ↦ ?_⟩
  suffices hsub : ((p : ℤ_[p]) ^ e) • (⟨z, hz⟩ : P) = 0 from congrArg Subtype.val hsub
  refine Submodule.span_induction ?_ (smul_zero _) ?_ ?_
    (hS.ge (Submodule.mem_top : (⟨z, hz⟩ : P) ∈ ⊤))
  · intro g hg
    have hle : expOf g ≤ e := Finset.le_sup (f := expOf) hg
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hexp_spec g, smul_zero]
  · intro _ _ _ _ hy₁ hy₂
    rw [smul_add, hy₁, hy₂, add_zero]
  · intro _ _ _ hy
    rw [smul_comm, hy, smul_zero]

/-- **Finiteness of the $p$-adic Chern Kernel**: when `[Module.Finite ℤ K]` and
`Function.Injective ch.rationalMap`, `LinearMap.ker ch.padicMap` is `Finite`.
See `\label{thm:tors-padic-kernel-finiteness}`. -/
theorem finite_ker_padicMap_of_injective_rationalMap (ch : ChernKernelHom p K M)
    [Module.Finite ℤ K] (hinj : Function.Injective ch.rationalMap) :
    Finite (LinearMap.ker ch.padicMap) := by
  classical
  obtain ⟨e, he_kill⟩ := ch.exists_uniform_padicPow_exponent_ker_padicMap hinj
  let P : Submodule ℤ_[p] (ℤ_[p] ⊗[ℤ] K) := LinearMap.ker ch.padicMap
  obtain ⟨S, hS⟩ := (Module.Finite.of_fg ch.fg_ker_padicMap_of_finite).fg_top
  have _hne : NeZero (p ^ e) := ⟨(pow_pos (Fact.out : p.Prime).pos e).ne'⟩
  have hFinIdx : Finite (S → Fin (p ^ e)) := inferInstance
  let Ψ : (S → Fin (p ^ e)) → P := fun c ↦ ∑ g ∈ S.attach, ((c g).val : ℤ_[p]) • g.1
  have hsurj : Function.Surjective Ψ := by
    intro w
    obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp (hS.ge (Submodule.mem_top : w ∈ ⊤))
    use fun g ↦ ⟨(f g.1).appr e, PadicInt.appr_lt (f g.1) e⟩
    rw [← hf, ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec e (f g.1))
    have hfg : f g.1 = ((f g.1).appr e : ℤ_[p]) + (p : ℤ_[p]) ^ e * q := by linear_combination hq
    have hg_kill : ((p : ℤ_[p]) ^ e) • g.1 = 0 := Subtype.ext (he_kill g.1.1 g.1.2)
    change ((f g.1).appr e : ℤ_[p]) • g.1 = f g.1 • g.1
    symm
    calc
      f g.1 • g.1 = (((f g.1).appr e : ℤ_[p]) + (p : ℤ_[p]) ^ e * q) • g.1 := by rw [← hfg]
      _ = ((f g.1).appr e : ℤ_[p]) • g.1 + ((p : ℤ_[p]) ^ e * q) • g.1 := add_smul _ _ _
      _ = ((f g.1).appr e : ℤ_[p]) • g.1 := by
        rw [mul_comm, mul_smul, hg_kill, smul_zero, add_zero]
  exact @Finite.of_surjective _ _ hFinIdx Ψ hsurj

end ChernKernelHom

/-- Standalone finiteness of `LinearMap.ker (chernKernelPadicMap p ch₀)` for `ch₀ : K →+ M`.
See `\label{thm:tors-padic-kernel-finiteness}`. -/
theorem padicKernel_finite_of_injective_rationalMap (p : ℕ) [Fact p.Prime] {K : Type u}
    {M : Type v} [AddCommGroup K] [Module.Finite ℤ K] [AddCommGroup M] [Module ℤ_[p] M]
    (ch₀ : K →+ M) (hinj : Function.Injective (chernKernelRationalMap p ch₀)) :
    Finite (LinearMap.ker (chernKernelPadicMap p ch₀)) :=
  (chernKernelOfAddMonoidHom p ch₀).finite_ker_padicMap_of_injective_rationalMap hinj

end KernelFiniteness

/-! ### Section 4: Prime-to-$p$ vs $p$-Primary Torsion Splitting of $\ker(ch_0)$ -/

section PrimeToPSplitting

/-- The prime-to-$p$ torsion subgroup $K_{\mathrm{tors}}^{(p')}$ of elements annihilated by an
integer coprime to `p`. See `\label{def:tors-primary-subgroups}`. -/
def primeToPKernelSubgroup (p : ℕ) (K : Type u) [AddCommGroup K] : AddSubgroup K where
  carrier := { x : K | ∃ n : ℕ, n.Coprime p ∧ n • x = 0 }
  zero_mem' := ⟨1, Nat.coprime_one_left p, one_nsmul 0⟩
  add_mem' := by
    rintro x y ⟨m, hm, hmx⟩ ⟨n, hn, hny⟩
    refine ⟨m * n, hm.mul_left hn, ?_⟩
    rw [smul_add, mul_comm m n, mul_smul, hmx, smul_zero, mul_comm n m, mul_smul, hny, smul_zero,
      add_zero]
  neg_mem' := fun ⟨n, hn, hnx⟩ ↦ ⟨n, hn, by rw [smul_neg, hnx, neg_zero]⟩

/-- The $p$-primary torsion subgroup $K[p^\infty]$ of elements annihilated by a power $p^k$.
See `\label{def:tors-primary-subgroups}`. -/
def padicKernelPrimarySubgroup (p : ℕ) (K : Type u) [AddCommGroup K] : AddSubgroup K where
  carrier := { x : K | ∃ k : ℕ, (p ^ k) • x = 0 }
  zero_mem' := ⟨0, by rw [pow_zero, one_smul]⟩
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [smul_add, pow_add, mul_comm (p ^ k) (p ^ l), mul_smul, hk, smul_zero,
      mul_comm (p ^ l) (p ^ k), mul_smul, hl, smul_zero, add_zero]
  neg_mem' := fun ⟨k, hk⟩ ↦ ⟨k, by rw [smul_neg, hk, neg_zero]⟩

private lemma eq_zero_of_coprime_nsmul {K : Type u} [AddCommGroup K] {m n : ℕ}
    (hmn : m.Coprime n) {x : K} (hmx : m • x = 0) (hnx : n • x = 0) : x = 0 := by
  have hbez := Nat.gcd_eq_gcd_ab m n
  rw [hmn.gcd_eq_one, Nat.cast_one] at hbez
  have hmz : (m : ℤ) • x = 0 := by rwa [natCast_zsmul]
  have hnz : (n : ℤ) • x = 0 := by rwa [natCast_zsmul]
  calc
    x = ((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n) • x := by rw [← hbez, one_smul]
    _ = Nat.gcdA m n • ((m : ℤ) • x) + Nat.gcdB m n • ((n : ℤ) • x) := by
      rw [add_smul, mul_comm (m : ℤ), mul_smul, mul_comm (n : ℤ), mul_smul]
    _ = 0 := by rw [hmz, hnz, smul_zero, smul_zero, add_zero]

private lemma exists_pow_mul_coprime (p : ℕ) [Fact p.Prime] :
    ∀ d : ℕ, 0 < d → ∃ k m : ℕ, d = p ^ k * m ∧ m.Coprime p := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    have hp : p.Prime := Fact.out
    by_cases hdiv : p ∣ d
    · obtain ⟨q, rfl⟩ := hdiv
      have hq_pos : 0 < q := Nat.pos_of_mul_pos_left hd
      obtain ⟨k, m, rfl, hm⟩ := ih q (lt_mul_of_one_lt_left hq_pos hp.one_lt) hq_pos
      exact ⟨k + 1, m, by rw [pow_succ', mul_assoc], hm⟩
    · exact ⟨0, d, by rw [pow_zero, one_mul], (hp.coprime_iff_not_dvd.mpr hdiv).symm⟩

/-- Every prime-to-$p$ torsion element belongs to `AddCommGroup.torsion K`. -/
theorem primeToPKernel_le_torsion (p : ℕ) [Fact p.Prime] (K : Type u) [AddCommGroup K] :
    primeToPKernelSubgroup p K ≤ AddCommGroup.torsion K := by
  rintro x ⟨n, hn, hnx⟩
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero fun h0 ↦ ?_, hnx⟩
  exact (Fact.out : p.Prime).ne_one (by rwa [h0, Nat.coprime_zero_left] at hn)

/-- Every $p$-primary torsion element belongs to `AddCommGroup.torsion K`. -/
theorem padicKernelPrimary_le_torsion (p : ℕ) [Fact p.Prime] (K : Type u) [AddCommGroup K] :
    padicKernelPrimarySubgroup p K ≤ AddCommGroup.torsion K := fun _ ⟨k, hk⟩ ↦
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ k, pow_pos (Fact.out : p.Prime).pos k, hk⟩

/-- The $p$-primary and prime-to-$p$ torsion subgroups of `K` have trivial intersection. -/
theorem primeToPKernel_disjoint_padicKernelPrimary (p : ℕ) (K : Type u) [AddCommGroup K] :
    Disjoint (padicKernelPrimarySubgroup p K) (primeToPKernelSubgroup p K) :=
  disjoint_iff_inf_le.mpr fun _ ⟨⟨k, hk⟩, ⟨_, hn, hnx⟩⟩ ↦
    eq_zero_of_coprime_nsmul (hn.pow_right k).symm hk hnx

/-- `AddCommGroup.torsion K` is the supremum of its $p$-primary and prime-to-$p$ subgroups. -/
theorem chernKernel_torsion_eq_sup_primary_primeToP (p : ℕ) [Fact p.Prime] (K : Type u)
    [AddCommGroup K] :
    AddCommGroup.torsion K = padicKernelPrimarySubgroup p K ⊔ primeToPKernelSubgroup p K := by
  apply le_antisymm _ (sup_le (padicKernelPrimary_le_torsion p K) (primeToPKernel_le_torsion p K))
  intro x hx
  obtain ⟨d, hd_pos, hdx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  obtain ⟨k, m, rfl, hm_cop⟩ := exists_pow_mul_coprime p d hd_pos
  have hbez := Nat.gcd_eq_gcd_ab (p ^ k) m
  rw [((hm_cop.pow_right k).symm).gcd_eq_one, Nat.cast_one] at hbez
  let u : K := ((m : ℤ) * Nat.gcdB (p ^ k) m) • x
  let v : K := ((p ^ k : ℕ) * Nat.gcdA (p ^ k) m) • x
  have hdz : ((p ^ k : ℕ) * (m : ℤ)) • x = 0 := by
    rw [← Nat.cast_mul, natCast_zsmul]
    exact hdx
  have hu : u ∈ padicKernelPrimarySubgroup p K := ⟨k, by
    rw [← natCast_zsmul, ← mul_smul]
    have hmul : (p ^ k : ℕ) * ((m : ℤ) * Nat.gcdB (p ^ k) m) =
        Nat.gcdB (p ^ k) m * ((p ^ k : ℕ) * (m : ℤ)) := by ring
    rw [hmul, mul_smul, hdz, smul_zero]⟩
  have hv : v ∈ primeToPKernelSubgroup p K := ⟨m, hm_cop, by
    rw [← natCast_zsmul, ← mul_smul]
    have hmul : (m : ℤ) * ((p ^ k : ℕ) * Nat.gcdA (p ^ k) m) =
        Nat.gcdA (p ^ k) m * ((p ^ k : ℕ) * (m : ℤ)) := by ring
    rw [hmul, mul_smul, hdz, smul_zero]⟩
  have hx_eq : x = u + v := by
    calc
      x = (((p ^ k : ℕ) * Nat.gcdA (p ^ k) m) + ((m : ℤ) * Nat.gcdB (p ^ k) m)) • x := by
        rw [← hbez, one_smul]
      _ = u + v := by rw [add_comm, add_smul]
  rw [hx_eq]
  exact AddSubgroup.add_mem_sup hu hv

/-- **Automatic Prime-to-$p$ Annihilation**: any additive homomorphism into a `ℤ_[p]`-module kills
elements of order coprime to `p`. See `\label{thm:tors-soule-prime-to-p-splitting}`. -/
theorem primeToPKernel_apply_eq_zero_of_coprime (p : ℕ) [Fact p.Prime]
    {K : Type u} {M : Type v} [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M]
    (ch₀ : K →+ M) {n : ℕ} (hn : n.Coprime p) {x : K} (hx : n • x = 0) : ch₀ x = 0 := by
  obtain ⟨u, hu⟩ := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hn.symm)
  have husmul : (u : ℤ_[p]) • ch₀ x = 0 := by
    rw [hu, Nat.cast_smul_eq_nsmul ℤ_[p] n (ch₀ x), ← map_nsmul, hx, map_zero]
  calc
    ch₀ x = ((↑u⁻¹ : ℤ_[p]) * (u : ℤ_[p])) • ch₀ x := by rw [Units.inv_mul, one_smul]
    _ = (↑u⁻¹ : ℤ_[p]) • ((u : ℤ_[p]) • ch₀ x) := mul_smul _ _ _
    _ = 0 := by rw [husmul, smul_zero]

/-- **Flatness Criterion for $\mathbb{Z}_p \otimes_{\mathbb{Z}} K$**: `1 ⊗ₜ x = 0` in `ℤ_[p] ⊗[ℤ] K`
iff `x ∈ primeToPKernelSubgroup p K`. See `\label{thm:tors-soule-prime-to-p-splitting}`. -/
theorem chernKernel_one_tmul_padicInt_eq_zero_iff (p : ℕ) [Fact p.Prime] {K : Type u}
    [AddCommGroup K] (x : K) :
    ((1 : ℤ_[p]) ⊗ₜ[ℤ] x : ℤ_[p] ⊗[ℤ] K) = 0 ↔ x ∈ primeToPKernelSubgroup p K := by
  constructor
  · intro h0
    obtain ⟨k, a, y, hay0, hax⟩ := exists_trivial_relation_of_one_tmul_eq_zero ℤ_[p] h0
    have hex : ∃ j : Fin k, (a 0 j : ZMod p) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hmap := congrArg (PadicInt.toZMod (p := p)) hay0
      rw [map_one, map_sum] at hmap
      refine one_ne_zero (hmap.trans (Finset.sum_eq_zero fun j _ ↦ ?_))
      rw [zsmul_eq_mul, map_mul, map_intCast, hall j, zero_mul]
    obtain ⟨j, hj⟩ := hex
    have hnot_dvd : ¬ ((p : ℤ) ∣ a 0 j) := by rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hnot_dvd_nat : ¬ (p ∣ (a 0 j).natAbs) := fun hdvd ↦
      hnot_dvd (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
    exact ⟨(a 0 j).natAbs, ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hnot_dvd_nat).symm,
      natAbs_nsmul_eq_zero.mpr (hax j)⟩
  · rintro ⟨n, hn, hnx⟩
    exact primeToPKernel_apply_eq_zero_of_coprime p
      (TensorProduct.mk ℤ ℤ_[p] K (1 : ℤ_[p])).toAddMonoidHom hn hnx

/-- If `(p ^ k) • x = 0` and `1 ⊗ₜ x = 0` in `ℤ_[p] ⊗[ℤ] K`, then `x = 0`. -/
theorem padicKernelPrimary_eq_zero_of_one_tmul_eq_zero (p : ℕ) [Fact p.Prime]
    {K : Type u} [AddCommGroup K] {k : ℕ} {x : K}
    (hpk : (p ^ k) • x = 0) (htmul : ((1 : ℤ_[p]) ⊗ₜ[ℤ] x : ℤ_[p] ⊗[ℤ] K) = 0) : x = 0 := by
  obtain ⟨n, hn, hnx⟩ := (chernKernel_one_tmul_padicInt_eq_zero_iff p x).mp htmul
  exact eq_zero_of_coprime_nsmul (hn.pow_right k).symm hpk hnx

namespace ChernKernelHom

variable {p : ℕ} [Fact p.Prime] {K : Type u} {M : Type v}
variable [AddCommGroup K] [AddCommGroup M] [Module ℤ_[p] M]

/-- Every prime-to-$p$ torsion element of `K` lies in `AddMonoidHom.ker ch.toAddMonoidHom`.
See `\label{thm:tors-soule-prime-to-p-splitting}`. -/
theorem primeToPKernel_le_ker (ch : ChernKernelHom p K M) :
    primeToPKernelSubgroup p K ≤ AddMonoidHom.ker ch.toAddMonoidHom :=
  fun _ ⟨_, hn, hnx⟩ ↦ primeToPKernel_apply_eq_zero_of_coprime p ch.toAddMonoidHom hn hnx

/-- The $p$-primary part $\ker(ch_0)[p^\infty]$ of the integral Chern kernel. -/
def pPrimaryKer (ch : ChernKernelHom p K M) : AddSubgroup K :=
  AddMonoidHom.ker ch.toAddMonoidHom ⊓ padicKernelPrimarySubgroup p K

/-- The canonical additive homomorphism `x ↦ 1 ⊗ₜ x` from `ch.pPrimaryKer` to `ker(ch.padicMap)`. -/
def pPrimaryKerToPadicKer (ch : ChernKernelHom p K M) :
    ↥ch.pPrimaryKer →+ ↥(LinearMap.ker ch.padicMap) where
  toFun x := ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x.1, by
    rw [LinearMap.mem_ker, ch.padicMap_one_tmul, ← ch.toAddMonoidHom_apply]
    exact AddMonoidHom.mem_ker.mp x.2.1⟩
  map_zero' := Subtype.ext (TensorProduct.tmul_zero K (1 : ℤ_[p]))
  map_add' x y := Subtype.ext (TensorProduct.tmul_add (1 : ℤ_[p]) x.1 y.1)

/-- **$p$-Primary Injection into $\ker(ch_p)$**: `ch.pPrimaryKerToPadicKer` is injective.
See `\label{thm:tors-soule-prime-to-p-splitting}`. -/
theorem injective_pPrimaryKerToPadicKer (ch : ChernKernelHom p K M) :
    Function.Injective ch.pPrimaryKerToPadicKer := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, _, ⟨k, hk⟩⟩ hx0
  apply Subtype.ext
  have hval : ((1 : ℤ_[p]) ⊗ₜ[ℤ] x : ℤ_[p] ⊗[ℤ] K) = 0 := congrArg Subtype.val hx0
  exact padicKernelPrimary_eq_zero_of_one_tmul_eq_zero p hk hval

/-- **Exact Prime-to-$p$ Kernel Identification**: if `LinearMap.ker ch.padicMap = ⊥`, then
`AddMonoidHom.ker ch.toAddMonoidHom = primeToPKernelSubgroup p K`.
See `\label{thm:tors-soule-prime-to-p-splitting}`. -/
theorem ker_eq_primeToPKernel_of_ker_padicMap_eq_bot (ch : ChernKernelHom p K M)
    (hbot : LinearMap.ker ch.padicMap = ⊥) :
    AddMonoidHom.ker ch.toAddMonoidHom = primeToPKernelSubgroup p K := by
  apply le_antisymm _ ch.primeToPKernel_le_ker
  intro x hx
  rw [← chernKernel_one_tmul_padicInt_eq_zero_iff p x]
  have hmem : ((1 : ℤ_[p]) ⊗ₜ[ℤ] x : ℤ_[p] ⊗[ℤ] K) ∈ LinearMap.ker ch.padicMap := by
    rw [LinearMap.mem_ker, ch.padicMap_one_tmul, ← ch.toAddMonoidHom_apply]
    exact AddMonoidHom.mem_ker.mp hx
  rwa [hbot, Submodule.mem_bot] at hmem

/-- When `LinearMap.ker ch.padicMap = ⊥`, any $p$-power torsion element in `ker(ch₀)` vanishes. -/
theorem eq_zero_of_mem_ker_of_pow_smul_of_ker_padicMap_eq_bot (ch : ChernKernelHom p K M)
    (hbot : LinearMap.ker ch.padicMap = ⊥) {x : K}
    (hx : x ∈ AddMonoidHom.ker ch.toAddMonoidHom) {k : ℕ} (hpk : (p ^ k) • x = 0) : x = 0 := by
  have hp' : x ∈ primeToPKernelSubgroup p K := by
    rwa [← ch.ker_eq_primeToPKernel_of_ker_padicMap_eq_bot hbot]
  obtain ⟨n, hn, hnx⟩ := hp'
  exact eq_zero_of_coprime_nsmul (hn.pow_right k).symm hpk hnx

/-- **Soulé's Torsion Kernel Splitting**: whenever `ch.rationalMap` is injective, `ker(ch₀)` splits
canonically as `ch.pPrimaryKer × primeToPKernelSubgroup p K`.
See `\label{thm:tors-soule-prime-to-p-splitting}`. -/
def kerSplittingEquiv (ch : ChernKernelHom p K M) (hinj : Function.Injective ch.rationalMap) :
    ↥(AddMonoidHom.ker ch.toAddMonoidHom) ≃+ ↥ch.pPrimaryKer × ↥(primeToPKernelSubgroup p K) := by
  let sumHom : (↥ch.pPrimaryKer × ↥(primeToPKernelSubgroup p K)) →+
      ↥(AddMonoidHom.ker ch.toAddMonoidHom) :=
    { toFun := fun uv ↦
        ⟨uv.1.1 + uv.2.1, AddSubgroup.add_mem _ uv.1.2.1 (ch.primeToPKernel_le_ker uv.2.2)⟩
      map_zero' := Subtype.ext (add_zero 0)
      map_add' := fun a b ↦ Subtype.ext (add_add_add_comm a.1.1 b.1.1 a.2.1 b.2.1) }
  have hbij : Function.Bijective sumHom := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨⟨u, _, hu_p⟩, ⟨v, hv_p'⟩⟩ huv
      have hsum0 : u + v = 0 := congrArg Subtype.val huv
      have hu_in_p' : u ∈ primeToPKernelSubgroup p K := by
        rw [eq_neg_of_add_eq_zero_left hsum0]
        exact (primeToPKernelSubgroup p K).neg_mem hv_p'
      have hu0 : u = 0 :=
        (disjoint_iff_inf_le.mp (primeToPKernel_disjoint_padicKernelPrimary p K)) ⟨hu_p, hu_in_p'⟩
      exact Prod.ext (Subtype.ext hu0) (Subtype.ext (by simpa [hu0] using hsum0))
    · rintro ⟨x, hx⟩
      have hx_sup : x ∈ padicKernelPrimarySubgroup p K ⊔ primeToPKernelSubgroup p K := by
        rw [← chernKernel_torsion_eq_sup_primary_primeToP p K]
        exact ch.ker_le_torsion_of_injective_rationalMap hinj hx
      obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hx_sup
      have hu_ker : u ∈ AddMonoidHom.ker ch.toAddMonoidHom := by
        have hsub := AddSubgroup.sub_mem _ hx (ch.primeToPKernel_le_ker hv)
        rwa [add_sub_cancel_right] at hsub
      exact ⟨(⟨u, hu_ker, hu⟩, ⟨v, hv⟩), rfl⟩
  exact (AddEquiv.ofBijective sumHom hbij).symm

end ChernKernelHom

end PrimeToPSplitting

/-! ### Section 5: Concrete Ground Producers and Sharpness Counterexamples -/

section ProducersAndSharpness

/-- Ring isomorphism identifying `ZMod (p ^ k)` with `ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ k}`. -/
def padicKernelQuotModEquiv (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ZMod (p ^ k) ≃+* (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ k}) :=
  ((Ideal.quotEquivOfEq (PadicInt.ker_toZModPow k).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (ZMod.ringHom_surjective (PadicInt.toZModPow k)))).symm

/-- Ring isomorphism identifying `ZMod p` with `ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}`. -/
def padicKernelResidueEquiv (p : ℕ) [Fact p.Prime] :
    ZMod p ≃+* (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) :=
  (PadicInt.residueField (p := p)).symm.trans (Ideal.quotEquivOfEq PadicInt.maximalIdeal_eq_span_p)

private lemma subsingleton_padic_tensor_of_torsion (p : ℕ) [Fact p.Prime] {G : Type u}
    [AddCommGroup G] (htors : ∀ c : G, IsOfFinAddOrder c) : Subsingleton (ℚ_[p] ⊗[ℤ] G) := by
  refine Subsingleton.intro fun x y ↦ ?_
  suffices h0 : ∀ w : ℚ_[p] ⊗[ℤ] G, w = 0 by rw [h0 x, h0 y]
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul q c =>
    have h1 : ((1 : ℚ_[p]) ⊗ₜ[ℤ] c : ℚ_[p] ⊗[ℤ] G) = 0 :=
      (chernKernel_one_tmul_padic_eq_zero_iff p c).mpr (htors c)
    have hq : q • ((1 : ℚ_[p]) ⊗ₜ[ℤ] c : ℚ_[p] ⊗[ℤ] G) = q ⊗ₜ[ℤ] c := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← hq, h1, smul_zero]
  | add _ _ h₁ h₂ => rw [h₁, h₂, add_zero]

private lemma subsingleton_padic_tensor_quot_pow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Subsingleton (ℚ_[p] ⊗[ℤ_[p]] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ k})) := by
  refine Subsingleton.intro fun x y ↦ ?_
  suffices h0 : ∀ w : ℚ_[p] ⊗[ℤ_[p]] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ k}), w = 0 by
    rw [h0 x, h0 y]
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul q m =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
    have hkill : ((p : ℤ_[p]) ^ k) • (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ k}) r) = 0 := by
      change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ k}) ((p : ℤ_[p]) ^ k * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    have h1 := (padicKernel_one_tmul_eq_zero_iff_exists_pow_smul p _).mpr ⟨k, hkill⟩
    have hq : q • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ k}) r) =
        q ⊗ₜ[ℤ_[p]] Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ k}) r := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← hq, h1, smul_zero]
  | add _ _ h₁ h₂ => rw [h₁, h₂, add_zero]

/-- **Ground Producer 1**: the canonical rank-1 Chern homomorphism `ℤ →+ ℤ_[p]`.
See `\label{prop:tors-ground-producers}`. -/
def chernKernelIntCast (p : ℕ) [Fact p.Prime] : ChernKernelHom p ℤ ℤ_[p] := ⟨Int.castAddHom ℤ_[p]⟩

/-- `chernKernelIntCast p` induces bijective $p$-adic and rational maps of `ℚ_[p]`-dimension `1`
and has trivial integral kernel. See `\label{prop:tors-ground-producers}`. -/
theorem chernKernelIntCast_properties (p : ℕ) [Fact p.Prime] :
    Function.Bijective (chernKernelIntCast p).padicMap ∧
      Function.Bijective (chernKernelIntCast p).rationalMap ∧
      Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] ℤ) = 1 ∧
      AddMonoidHom.ker (chernKernelIntCast p).toAddMonoidHom = ⊥ := by
  have hpadic_eq : (chernKernelIntCast p).padicMap =
      (TensorProduct.AlgebraTensorModule.rid ℤ ℤ_[p] ℤ_[p]).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a n
    change a • (n : ℤ_[p]) = n • a
    rw [smul_eq_mul, zsmul_eq_mul, mul_comm]
  have hbij_p : Function.Bijective (chernKernelIntCast p).padicMap := by
    rw [hpadic_eq]
    exact (TensorProduct.AlgebraTensorModule.rid ℤ ℤ_[p] ℤ_[p]).bijective
  have hbij_q : Function.Bijective (chernKernelIntCast p).rationalMap :=
    (chernKernelIntCast p).bijective_baseChange_padicMap_iff.mp
      (LinearEquiv.baseChange ℤ_[p] ℚ_[p] _ _ (LinearEquiv.ofBijective _ hbij_p)).bijective
  have hfin : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] ℤ) = 1 := by
    rw [LinearEquiv.finrank_eq (TensorProduct.AlgebraTensorModule.rid ℤ ℚ_[p] ℚ_[p])]
    exact Module.finrank_self ℚ_[p]
  exact ⟨hbij_p, hbij_q, hfin,
    (chernKernelIntCast p).ker_eq_bot_of_torsionFree_of_injective_rationalMap hbij_q.1⟩

/-- **Ground Producer 2**: the mixed rank-1 plus split-torsion Chern homomorphism
`ℤ × ZMod (p * q) →+ ℤ_[p] × (ℤ_[p] ⧸ Ideal.span {p})`. See `\label{prop:tors-ground-producers}`. -/
def chernKernelMixedZMod (p q : ℕ) [Fact p.Prime] :
    ChernKernelHom p (ℤ × ZMod (p * q)) (ℤ_[p] × (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})) :=
  ⟨(Int.castAddHom ℤ_[p]).prodMap
    (((padicKernelResidueEquiv p).toRingHom.comp
      (ZMod.castHom (dvd_mul_right p q) (ZMod p)))).toAddMonoidHom⟩

/-- Distinct primes `q ≠ p` are coprime. -/
theorem chernKernelMixedZMod_coprime {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hqp : q ≠ p) :
    p.Coprime q :=
  (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd ↦
    hqp (((Fact.out : q.Prime).eq_one_or_self_of_dvd p hdvd).resolve_left
      (Fact.out : p.Prime).ne_one).symm

/-- Bijectivity of the CRT projection from `ker (chernKernelMixedZMod p q)` to `ZMod q`. -/
theorem chernKernelMixedZMod_fwd_bijective (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hqp : q ≠ p) :
    Function.Bijective (fun x : ↥(AddMonoidHom.ker (chernKernelMixedZMod p q).toAddMonoidHom) ↦
      (ZMod.chineseRemainder (chernKernelMixedZMod_coprime hqp) x.1.2).2) := by
  let crt := ZMod.chineseRemainder (chernKernelMixedZMod_coprime hqp)
  have hfst_eq : ∀ d : ZMod (p * q),
      (crt d).1 = ZMod.castHom (dvd_mul_right p q) (ZMod p) d := fun d ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val d]
    conv_rhs => rw [← ZMod.natCast_zmod_val d]
    rw [map_natCast, Prod.fst_natCast, map_natCast]
  constructor
  · rintro ⟨⟨n₁, c₁⟩, hker₁⟩ ⟨⟨n₂, c₂⟩, hker₂⟩ h2
    have hp1 := Prod.mk.inj (AddMonoidHom.mem_ker.mp hker₁)
    have hp2 := Prod.mk.inj (AddMonoidHom.mem_ker.mp hker₂)
    have hn : n₁ = n₂ := (Int.cast_eq_zero.mp hp1.1).trans (Int.cast_eq_zero.mp hp2.1).symm
    have hc1_eq : ZMod.castHom (dvd_mul_right p q) (ZMod p) c₁ =
        ZMod.castHom (dvd_mul_right p q) (ZMod p) c₂ :=
      (padicKernelResidueEquiv p).injective (hp1.2.trans hp2.2.symm)
    have h1 : (crt c₁).1 = (crt c₂).1 := by rw [hfst_eq c₁, hfst_eq c₂, hc1_eq]
    exact Subtype.ext (Prod.ext hn (crt.injective (Prod.ext h1 h2)))
  · intro z
    let c : ZMod (p * q) := crt.symm (0, z)
    have hc_ker : ((0 : ℤ), c) ∈ AddMonoidHom.ker (chernKernelMixedZMod p q).toAddMonoidHom := by
      rw [AddMonoidHom.mem_ker]
      refine Prod.ext Int.cast_zero ?_
      have hc1 : ZMod.castHom (dvd_mul_right p q) (ZMod p) c = 0 := by
        rw [← hfst_eq c]
        exact congrArg Prod.fst (crt.apply_symm_apply (0, z))
      change padicKernelResidueEquiv p (ZMod.castHom (dvd_mul_right p q) (ZMod p) c) = 0
      rw [hc1, map_zero]
    exact ⟨⟨(0, c), hc_ker⟩, congrArg Prod.snd (crt.apply_symm_apply (0, z))⟩

/-- For distinct primes `q ≠ p`, `chernKernelMixedZMod p q` has exact integral kernel `≃+ ZMod q`.
See `\label{prop:tors-ground-producers}`. -/
def chernKernelMixedZModKerEquiv (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hqp : q ≠ p) :
    ↥(AddMonoidHom.ker (chernKernelMixedZMod p q).toAddMonoidHom) ≃+ ZMod q :=
  AddEquiv.ofBijective
    ({ toFun := fun x ↦ (ZMod.chineseRemainder (chernKernelMixedZMod_coprime hqp) x.1.2).2
       map_zero' := by
         change (ZMod.chineseRemainder (chernKernelMixedZMod_coprime hqp) 0).2 = 0
         rw [map_zero, Prod.snd_zero]
       map_add' := fun x y ↦ by
         change (ZMod.chineseRemainder (chernKernelMixedZMod_coprime hqp) (x.1.2 + y.1.2)).2 = _
         rw [map_add, Prod.snd_add] } :
      ↥(AddMonoidHom.ker (chernKernelMixedZMod p q).toAddMonoidHom) →+ ZMod q)
    (chernKernelMixedZMod_fwd_bijective p q hqp)

/-- **Ground Producer 3**: pure composite torsion `ZMod 48 →+ ℤ_[2] ⧸ Ideal.span {2 ^ 2}`.
See `\label{prop:tors-ground-producers}`. -/
def chernKernelZMod48 :
    have _hp2 : Fact (Nat.Prime 2) := Nat.fact_prime_two
    ChernKernelHom 2 (ZMod 48) (ℤ_[2] ⧸ Ideal.span {(2 : ℤ_[2]) ^ 2}) :=
  let _hp2 : Fact (Nat.Prime 2) := Nat.fact_prime_two
  ⟨((padicKernelQuotModEquiv 2 2).toRingHom.comp
    (ZMod.castHom (by decide : 2 ^ 2 ∣ 48) (ZMod (2 ^ 2)))).toAddMonoidHom⟩

/-- On `chernKernelZMod48`, `rationalMap` is bijective while `pPrimaryKer`, `ker padicMap`, and
`primeToPKernelSubgroup` are all non-trivial. See `\label{prop:tors-ground-producers}`. -/
theorem chernKernelZMod48_nontrivial_splitting :
    let _hp2 : Fact (Nat.Prime 2) := Nat.fact_prime_two
    Function.Bijective chernKernelZMod48.rationalMap ∧ chernKernelZMod48.pPrimaryKer ≠ ⊥ ∧
      LinearMap.ker chernKernelZMod48.padicMap ≠ ⊥ ∧ primeToPKernelSubgroup 2 (ZMod 48) ≠ ⊥ := by
  let _hp2 : Fact (Nat.Prime 2) := Nat.fact_prime_two
  have _hsubK :=
    subsingleton_padic_tensor_of_torsion 2 (fun c : ZMod 48 ↦ isOfFinAddOrder_of_finite c)
  have _hsubM := subsingleton_padic_tensor_quot_pow 2 2
  have hbij : Function.Bijective chernKernelZMod48.rationalMap :=
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  have h12_ker0 : (12 : ZMod 48) ∈ AddMonoidHom.ker chernKernelZMod48.toAddMonoidHom := by
    change (padicKernelQuotModEquiv 2 2)
      (ZMod.castHom (by decide : 2 ^ 2 ∣ 48) (ZMod (2 ^ 2)) (12 : ZMod 48)) = 0
    have hcast0 : ZMod.castHom (by decide : 2 ^ 2 ∣ 48) (ZMod (2 ^ 2)) (12 : ZMod 48) = 0 := by
      decide
    rw [hcast0, map_zero]
  have h12_pow : (2 ^ 4) • (12 : ZMod 48) = 0 := by decide
  have h12_ne : (12 : ZMod 48) ≠ 0 := by decide
  have hp_ne_bot : chernKernelZMod48.pPrimaryKer ≠ ⊥ := fun hbot ↦ by
    have hmem : (12 : ZMod 48) ∈ chernKernelZMod48.pPrimaryKer := ⟨h12_ker0, ⟨4, h12_pow⟩⟩
    rw [hbot, AddSubgroup.mem_bot] at hmem
    exact h12_ne hmem
  have hpadic_ne_bot : LinearMap.ker chernKernelZMod48.padicMap ≠ ⊥ := fun hbot ↦
    h12_ne (chernKernelZMod48.eq_zero_of_mem_ker_of_pow_smul_of_ker_padicMap_eq_bot
      hbot h12_ker0 h12_pow)
  have hp'_ne_bot : primeToPKernelSubgroup 2 (ZMod 48) ≠ ⊥ := fun hbot ↦ by
    have h16 : (16 : ZMod 48) ∈ primeToPKernelSubgroup 2 (ZMod 48) := ⟨3, by decide, by decide⟩
    rw [hbot, AddSubgroup.mem_bot] at h16
    exact (by decide : (16 : ZMod 48) ≠ 0) h16
  exact ⟨hbij, hp_ne_bot, hpadic_ne_bot, hp'_ne_bot⟩

/-- **Ground Producer 4**: pure prime-power torsion `ZMod (p ^ (k + d)) →+ ℤ_[p] ⧸ (p ^ k)` for
arbitrary prime `p`. See `\label{prop:tors-ground-producers}`. -/
def chernKernelPrimePowTorsion (p : ℕ) [Fact p.Prime] (k d : ℕ) :
    ChernKernelHom p (ZMod (p ^ (k + d))) (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ k}) :=
  ⟨((padicKernelQuotModEquiv p k).toRingHom.comp
    (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k d)) (ZMod (p ^ k)))).toAddMonoidHom⟩

/-- For `0 < d`, `chernKernelPrimePowTorsion p k d` has bijective `rationalMap` and
`LinearMap.ker padicMap ≠ ⊥`. See `\label{prop:tors-ground-producers}`. -/
theorem chernKernelPrimePowTorsion_ker_padicMap_ne_bot (p : ℕ) [Fact p.Prime] (k : ℕ)
    {d : ℕ} (hd : 0 < d) :
    Function.Bijective (chernKernelPrimePowTorsion p k d).rationalMap ∧
      LinearMap.ker (chernKernelPrimePowTorsion p k d).padicMap ≠ ⊥ := by
  have _hne : NeZero (p ^ (k + d)) := ⟨(pow_pos (Fact.out : p.Prime).pos (k + d)).ne'⟩
  have _hsubK := subsingleton_padic_tensor_of_torsion p
    (fun c : ZMod (p ^ (k + d)) ↦ isOfFinAddOrder_of_finite c)
  have _hsubM := subsingleton_padic_tensor_quot_pow p k
  have hbij : Function.Bijective (chernKernelPrimePowTorsion p k d).rationalMap :=
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  refine ⟨hbij, fun hbot ↦ ?_⟩
  let g : ZMod (p ^ (k + d)) := ((p ^ k : ℕ) : ZMod (p ^ (k + d)))
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have hdvd := (ZMod.natCast_eq_zero_iff (p ^ k) (p ^ (k + d))).mp hg0
    exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt
      (Nat.lt_add_of_pos_right hd)) (Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos k) hdvd)
  have hg_ker : g ∈ AddMonoidHom.ker (chernKernelPrimePowTorsion p k d).toAddMonoidHom := by
    change (padicKernelQuotModEquiv p k) (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k d))
      (ZMod (p ^ k)) ((p ^ k : ℕ) : ZMod (p ^ (k + d)))) = 0
    rw [map_natCast, ZMod.natCast_self, map_zero]
  have hg_pow : (p ^ (k + d)) • g = 0 := by simp
  exact hg_ne
    ((chernKernelPrimePowTorsion p k d).eq_zero_of_mem_ker_of_pow_smul_of_ker_padicMap_eq_bot
      hbot hg_ker hg_pow)

/-- **Sharpness Counterexample 1 (Strict Rank Inequality)**: `ℤ × ℤ →+ ℤ_[p]` via first projection.
See `\label{thm:tors-sharpness-counterexamples}`. -/
def chernKernelRankTwoCounterexample (p : ℕ) [Fact p.Prime] : ChernKernelHom p (ℤ × ℤ) ℤ_[p] :=
  ⟨(Int.castAddHom ℤ_[p]).comp (AddMonoidHom.fst ℤ ℤ)⟩

/-- On `chernKernelRankTwoCounterexample p`, `rationalMap` is surjective, yet `rationalMap` is not
injective and `AddMonoidHom.ker` is `Infinite`. See `\label{thm:tors-sharpness-counterexamples}`. -/
theorem chernKernelRankTwoCounterexample_infinite_ker (p : ℕ) [Fact p.Prime] :
    Function.Surjective (chernKernelRankTwoCounterexample p).rationalMap ∧
      ¬ Function.Injective (chernKernelRankTwoCounterexample p).rationalMap ∧
      ¬ IsOfFinAddOrder ((0, 1) : ℤ × ℤ) ∧
      Infinite (AddMonoidHom.ker (chernKernelRankTwoCounterexample p).toAddMonoidHom) := by
  have hsurj : Function.Surjective (chernKernelRankTwoCounterexample p).rationalMap := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul q a =>
      refine ⟨(q * (a : ℚ_[p])) ⊗ₜ[ℤ] (1, 0), ?_⟩
      rw [ChernKernelHom.rationalMap_tmul]
      change (q * (a : ℚ_[p])) ⊗ₜ[ℤ_[p]] (1 : ℤ_[p]) = q ⊗ₜ[ℤ_[p]] a
      have ha : (a : ℚ_[p]) = a • (1 : ℚ_[p]) := by
        rw [Algebra.smul_def, mul_one, PadicInt.algebraMap_apply]
      rw [ha, mul_comm q, smul_mul_assoc, one_mul, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    | add _ _ h₁ h₂ =>
      obtain ⟨u₁, rfl⟩ := h₁
      obtain ⟨u₂, rfl⟩ := h₂
      exact ⟨u₁ + u₂, map_add _ u₁ u₂⟩
  have hnot_tors : ¬ IsOfFinAddOrder ((0, 1) : ℤ × ℤ) := fun hfin ↦ by
    obtain ⟨n, hn_pos, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    have h1 : n • (1 : ℤ) = 0 := (Prod.mk.inj hnx).2
    rw [nsmul_one] at h1
    exact hn_pos.ne' (Int.natCast_eq_zero.mp h1)
  have h01_ker : ((0, 1) : ℤ × ℤ) ∈
      AddMonoidHom.ker (chernKernelRankTwoCounterexample p).toAddMonoidHom :=
    map_zero (Int.castAddHom ℤ_[p])
  have hnot_inj : ¬ Function.Injective (chernKernelRankTwoCounterexample p).rationalMap :=
    fun hinj ↦ hnot_tors
      ((chernKernelRankTwoCounterexample p).isOfFinAddOrder_of_mem_ker hinj h01_ker)
  have hinf : Infinite (AddMonoidHom.ker (chernKernelRankTwoCounterexample p).toAddMonoidHom) :=
    Infinite.of_injective
      (fun n : ℤ ↦ (⟨(0, n), map_zero (Int.castAddHom ℤ_[p])⟩ :
        AddMonoidHom.ker (chernKernelRankTwoCounterexample p).toAddMonoidHom))
      (fun _ _ hmn ↦ (Prod.mk.inj (congrArg Subtype.val hmn)).2)
  exact ⟨hsurj, hnot_inj, hnot_tors, hinf⟩

/-- **Sharpness Counterexample 2 (Failure of Quillen Finite Generation)**: `0` on
`Π₀ k : ℕ, ZMod (p ^ (k + 1))`. See `\label{thm:tors-sharpness-counterexamples}`. -/
def chernKernelInfiniteTorsionCounterexample (p : ℕ) [Fact p.Prime] :
    ChernKernelHom p (Π₀ k : ℕ, ZMod (p ^ (k + 1))) ↥(⊥ : Submodule ℤ_[p] ℤ_[p]) := 0

private lemma single_one_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective
      (fun k : ℕ ↦ DFinsupp.single (β := fun i : ℕ ↦ ZMod (p ^ (i + 1))) k 1) := by
  intro j k hjk
  by_contra hne
  have heval := congrArg (fun f : Π₀ i : ℕ, ZMod (p ^ (i + 1)) ↦ f j) hjk
  change (DFinsupp.single (β := fun i : ℕ ↦ ZMod (p ^ (i + 1))) j 1) j =
    (DFinsupp.single (β := fun i : ℕ ↦ ZMod (p ^ (i + 1))) k 1) j at heval
  rw [DFinsupp.single_eq_same, DFinsupp.single_eq_of_ne hne] at heval
  have _hfact : Fact (1 < p ^ (j + 1)) :=
    ⟨Nat.one_lt_pow (Nat.succ_ne_zero j) (Fact.out : p.Prime).one_lt⟩
  exact one_ne_zero heval

private lemma pow_smul_single_one_eq_zero (p k : ℕ) :
    (p ^ (k + 1)) • DFinsupp.single (β := fun i : ℕ ↦ ZMod (p ^ (i + 1))) k 1 = 0 := by
  ext i
  rw [DFinsupp.nsmul_apply, DFinsupp.zero_apply]
  by_cases hik : i = k
  · subst hik
    rw [DFinsupp.single_eq_same]
    simp
  · rw [DFinsupp.single_eq_of_ne hik, smul_zero]

private lemma bijective_rationalMap_infiniteTorsion (p : ℕ) [Fact p.Prime] :
    Function.Bijective (chernKernelInfiniteTorsionCounterexample p).rationalMap := by
  have _hsubK : Subsingleton (ℚ_[p] ⊗[ℤ] (Π₀ k : ℕ, ZMod (p ^ (k + 1)))) := by
    refine subsingleton_padic_tensor_of_torsion p fun f ↦ ?_
    classical
    let N : ℕ := f.support.sup (fun k ↦ k + 1)
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ N, pow_pos (Fact.out : p.Prime).pos N, ?_⟩
    ext k
    rw [DFinsupp.nsmul_apply, DFinsupp.zero_apply]
    by_cases hk : f k = 0
    · rw [hk, smul_zero]
    · have hle : k + 1 ≤ N :=
        Finset.le_sup (f := fun i ↦ i + 1) (DFinsupp.mem_support_iff.mpr hk)
      have hpow_eq : p ^ N = p ^ (N - (k + 1)) * p ^ (k + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have hkill : (p ^ (k + 1)) • f k = 0 := by simp
      rw [hpow_eq, mul_smul, hkill, smul_zero]
  have _hsubM : Subsingleton (ℚ_[p] ⊗[ℤ_[p]] ↥(⊥ : Submodule ℤ_[p] ℤ_[p])) := by
    refine Subsingleton.intro fun x y ↦ ?_
    suffices h0 : ∀ w : ℚ_[p] ⊗[ℤ_[p]] ↥(⊥ : Submodule ℤ_[p] ℤ_[p]), w = 0 by rw [h0 x, h0 y]
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul q m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add _ _ h₁ h₂ => rw [h₁, h₂, add_zero]
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- On `chernKernelInfiniteTorsionCounterexample p`, `rationalMap` is bijective, yet
`AddMonoidHom.ker` is `Infinite` and the source fails `[Module.Finite ℤ _]`.
See `\label{thm:tors-sharpness-counterexamples}`. -/
theorem chernKernelInfiniteTorsionCounterexample_infinite_ker (p : ℕ) [Fact p.Prime] :
    Function.Bijective (chernKernelInfiniteTorsionCounterexample p).rationalMap ∧
      Infinite (AddMonoidHom.ker (chernKernelInfiniteTorsionCounterexample p).toAddMonoidHom) ∧
      ¬ Module.Finite ℤ (Π₀ k : ℕ, ZMod (p ^ (k + 1))) := by
  have hbij := bijective_rationalMap_infiniteTorsion p
  have hinf : Infinite
      (AddMonoidHom.ker (chernKernelInfiniteTorsionCounterexample p).toAddMonoidHom) :=
    Infinite.of_injective
      (fun k : ℕ ↦ (⟨DFinsupp.single (β := fun i : ℕ ↦ ZMod (p ^ (i + 1))) k 1, rfl⟩ :
        AddMonoidHom.ker (chernKernelInfiniteTorsionCounterexample p).toAddMonoidHom))
      (fun _ _ hjk ↦ single_one_injective p (congrArg Subtype.val hjk))
  have hnot_fin : ¬ Module.Finite ℤ (Π₀ k : ℕ, ZMod (p ^ (k + 1))) := fun hfin ↦
    @not_finite _ hinf (@ChernKernelHom.finite_ker_of_injective_rationalMap
      p _ _ _ _ _ _ (chernKernelInfiniteTorsionCounterexample p) hfin hbij.1)
  exact ⟨hbij, hinf, hnot_fin⟩

/-- On `chernKernelInfiniteTorsionCounterexample p`, `LinearMap.ker padicMap` is `Infinite`.
See `\label{thm:tors-sharpness-counterexamples}`. -/
theorem chernKernelInfiniteTorsionCounterexample_infinite_ker_padicMap (p : ℕ) [Fact p.Prime] :
    Infinite (LinearMap.ker (chernKernelInfiniteTorsionCounterexample p).padicMap) := by
  let emb : ℕ → (chernKernelInfiniteTorsionCounterexample p).pPrimaryKer := fun k ↦
    ⟨DFinsupp.single (β := fun i : ℕ ↦ ZMod (p ^ (i + 1))) k 1,
      ⟨rfl, ⟨k + 1, pow_smul_single_one_eq_zero p k⟩⟩⟩
  have hemb_inj : Function.Injective emb := fun _ _ hjk ↦
    single_one_injective p (congrArg Subtype.val hjk)
  exact Infinite.of_injective
    ((chernKernelInfiniteTorsionCounterexample p).pPrimaryKerToPadicKer ∘ emb)
    ((chernKernelInfiniteTorsionCounterexample p).injective_pPrimaryKerToPadicKer.comp hemb_inj)

/-- On `chernKernelInfiniteTorsionCounterexample p`, no uniform power `(p : ℤ_[p]) ^ e` annihilates
`LinearMap.ker padicMap`. See `\label{thm:tors-sharpness-counterexamples}`. -/
theorem chernKernelInfiniteTorsionCounterexample_unbounded_padicExponent (p : ℕ) [Fact p.Prime] :
    ¬ ∃ e : ℕ, ∀ z ∈ LinearMap.ker (chernKernelInfiniteTorsionCounterexample p).padicMap,
      ((p : ℤ_[p]) ^ e) • z = 0 := by
  rintro ⟨e, he⟩
  let x : Π₀ k : ℕ, ZMod (p ^ (k + 1)) :=
    DFinsupp.single (β := fun i : ℕ ↦ ZMod (p ^ (i + 1))) e 1
  have hpow : (p ^ 1) • ((p ^ e) • x) = 0 := by
    rw [pow_one, ← mul_smul, ← pow_succ']
    exact pow_smul_single_one_eq_zero p e
  have hx_ne : (p ^ e) • x ≠ 0 := fun h0 ↦ by
    have heval := congrArg (fun f : Π₀ i : ℕ, ZMod (p ^ (i + 1)) ↦ f e) h0
    rw [DFinsupp.nsmul_apply, DFinsupp.single_eq_same, nsmul_one, DFinsupp.zero_apply] at heval
    have hdvd := (ZMod.natCast_eq_zero_iff (p ^ e) (p ^ (e + 1))).mp heval
    exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.lt_succ_self e))
      (Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos e) hdvd)
  have hz_mem : ((1 : ℤ_[p]) ⊗ₜ[ℤ] x : ℤ_[p] ⊗[ℤ] (Π₀ k : ℕ, ZMod (p ^ (k + 1)))) ∈
      LinearMap.ker (chernKernelInfiniteTorsionCounterexample p).padicMap := by
    rw [LinearMap.mem_ker]
    change (0 : ChernKernelHom p _ _).padicMap ((1 : ℤ_[p]) ⊗ₜ[ℤ] x) = 0
    rw [ChernKernelHom.padicMap_zero, LinearMap.zero_apply]
  have hz_kill := he _ hz_mem
  have hsmul_eq : ((p : ℤ_[p]) ^ e) • ((1 : ℤ_[p]) ⊗ₜ[ℤ] x) = (1 : ℤ_[p]) ⊗ₜ[ℤ] ((p ^ e) • x) := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← TensorProduct.tmul_smul]
  rw [hsmul_eq] at hz_kill
  exact hx_ne (padicKernelPrimary_eq_zero_of_one_tmul_eq_zero p hpow hz_kill)

end ProducersAndSharpness

end AlgebraicKTheory
