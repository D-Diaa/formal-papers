module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension

import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Hermitian Spaces over Quadratic Fields, Induced Rational Forms, and Self-Dual Lattices

Algebraic and arithmetic foundations of nondegenerate Hermitian spaces over quadratic extensions
$K/\mathbb{Q}$ equipped with a nontrivial $\mathbb{Q}$-automorphism $\sigma$: fixed-field and norm
identities, orthogonal complements, rational scaling, subspace restriction, induced symmetric,
quadratic, and alternating $\mathbb{Q}$-forms, rank-one $\mathrm{Hom}_K(W_0, W)$ Hermitian spaces,
isometry and strict similarity, full $\mathcal{O}_K$-lattices, Hermitian and trace dual lattices,
self-duality, relevance, and the inverse-different comparison between Hermitian and symplectic
self-duality when $d \equiv 1 \pmod 4$.

## Main declarations

* `UnitaryShimura.trace_conj_eq`, `UnitaryShimura.toRatOfFixed`,
  `UnitaryShimura.involutive_of_ne_one`, `UnitaryShimura.algebraMap_norm_eq_mul_conj`,
  `UnitaryShimura.norm_ne_zero_of_ne_zero`: Galois-involution trace, fixed-element rationality, and
  norm identities for quadratic extensions $K/\mathbb{Q}$.
* `UnitaryShimura.HermitianSpace`, `UnitaryShimura.HermitianSpace.orthoCompl`,
  `UnitaryShimura.HermitianSpace.scale`, `UnitaryShimura.HermitianSpace.restrict`,
  `UnitaryShimura.HermitianSpace.symmQForm`, `UnitaryShimura.HermitianSpace.quadForm`,
  `UnitaryShimura.HermitianSpace.altQForm`, `UnitaryShimura.HermitianSpace.homHermitianSpace`:
  Hermitian spaces over $(K, \sigma)$, orthogonal complements, scaling, restriction, induced
  rational forms, and the rank-one `Hom` Hermitian space.
* `UnitaryShimura.AreIsometric`, `UnitaryShimura.AreStrictlySimilar`: isometry and positive
  rational strict similarity of Hermitian spaces.
* `UnitaryShimura.IsFullLattice`, `UnitaryShimura.hermitianDual`, `UnitaryShimura.IsSelfDual`,
  `UnitaryShimura.IsRelevant`, `UnitaryShimura.traceDual`,
  `UnitaryShimura.forall_trace_mul_mem_int_iff_mul_gen_mem_ringOfIntegers`,
  `UnitaryShimura.traceDual_eq_inv_smul_of_isSelfDual`,
  `UnitaryShimura.isSelfDual_altQForm_of_isSelfDual`: full $\mathcal{O}_K$-lattices, Hermitian and
  trace duals, self-duality, relevance, and symplectic self-duality for $e_\theta$.
-/

@[expose] public section

open scoped NumberField

namespace UnitaryShimura

/-! ### Quadratic Involution and Fixed-Element Helpers -/

section QuadraticInvolution
variable {K : Type*} [Field K] [Algebra ℚ K]

/-- For any $\mathbb{Q}$-automorphism $\sigma$ of $K$,
$\mathrm{Tr}_{K/\mathbb{Q}}(\sigma x) = \mathrm{Tr}_{K/\mathbb{Q}}(x)$. -/
theorem trace_conj_eq {σ : K ≃ₐ[ℚ] K} (x : K) : Algebra.trace ℚ K (σ x) = Algebra.trace ℚ K x :=
  Algebra.trace_eq_of_algEquiv σ x

variable [Algebra.IsQuadraticExtension ℚ K]

/-- The unique rational number whose image in $K$ is $x$ when $\sigma(x) = x$. -/
noncomputable def toRatOfFixed {σ : K ≃ₐ[ℚ] K} (_hσ : σ ≠ 1) {x : K} (_hx : σ x = x) : ℚ :=
  Algebra.trace ℚ K x / 2

theorem algebraMap_toRatOfFixed {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) {x : K} (hx : σ x = x) :
    algebraMap ℚ K (toRatOfFixed hσ hx) = x := by
  have h2 : (2 : K) ≠ 0 := by
    simpa using (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr
      (by norm_num : (2 : ℚ) ≠ 0)
  rw [toRatOfFixed, map_div₀, map_ofNat,
    Algebra.IsQuadraticExtension.algebraMap_trace_eq_add ℚ K hσ x, hx, ← two_mul]
  field_simp [h2]

/-- Every element of a quadratic extension $K/\mathbb{Q}$ fixed by a nontrivial $\sigma$ is
rational. -/
theorem mem_range_algebraMap_of_fixed {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) {x : K}
    (hx : σ x = x) : x ∈ Set.range (algebraMap ℚ K) :=
  ⟨toRatOfFixed hσ hx, algebraMap_toRatOfFixed hσ hx⟩

theorem toRatOfFixed_algebraMap {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) (q : ℚ) :
    toRatOfFixed hσ (σ.commutes q) = q :=
  (algebraMap ℚ K).injective (algebraMap_toRatOfFixed hσ (σ.commutes q))

/-- Every nontrivial $\mathbb{Q}$-automorphism of a quadratic extension $K/\mathbb{Q}$ is an
involution. -/
theorem involutive_of_ne_one {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) : Function.Involutive σ := fun x ↦ by
  have htr := Algebra.IsQuadraticExtension.algebraMap_trace_eq_add ℚ K hσ x
  have h1 := congrArg σ htr; rw [σ.commutes, map_add] at h1
  linear_combination -(htr.symm.trans h1)

/-- For a nontrivial automorphism $\sigma$ of $K/\mathbb{Q}$,
$\mathrm{algebraMap}(N_{K/\mathbb{Q}}(x)) = x \cdot \sigma(x)$. -/
theorem algebraMap_norm_eq_mul_conj {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) (x : K) :
    algebraMap ℚ K (Algebra.norm ℚ x) = x * σ x :=
  Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul ℚ K hσ x

/-- The field norm of a nonzero element in a quadratic extension is nonzero. -/
theorem norm_ne_zero_of_ne_zero {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) {u : K} (hu : u ≠ 0) :
    Algebra.norm ℚ u ≠ 0 := fun h0 ↦ by
  have hm := algebraMap_norm_eq_mul_conj hσ u; rw [h0, map_zero] at hm
  rcases mul_eq_zero.mp hm.symm with h | h
  · exact hu h
  · exact hu (σ.injective (by rw [h, map_zero]))

end QuadraticInvolution

/-! ### Hermitian Spaces over $(K, \sigma)$ and Induced Rational Forms -/

section HermitianSpaceDef

/-- A nondegenerate Hermitian space over a field $K$ equipped with a $\mathbb{Q}$-automorphism
$\sigma$, $K$-linear in the first variable and $\sigma$-semilinear in the second variable. -/
@[ext]
structure HermitianSpace (K : Type*) [Field K] [Algebra ℚ K] (σ : K ≃ₐ[ℚ] K)
    (V : Type*) [AddCommGroup V] [Module K V] where
  /-- The Hermitian sesquilinear form. -/
  form : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K
  /-- Hermitian symmetry: $h(y, x) = \sigma(h(x, y))$. -/
  symm : ∀ x y : V, form y x = σ (form x y)
  /-- Left nondegeneracy of the Hermitian form. -/
  nondegenerate : ∀ x : V, (∀ y : V, form x y = 0) → x = 0

namespace HermitianSpace
variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V]

theorem form_smul_left (H : HermitianSpace K σ V) (a : K) (x y : V) :
    H.form (a • x) y = a * H.form x y := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem form_smul_right (H : HermitianSpace K σ V) (a : K) (x y : V) :
    H.form x (a • y) = σ a * H.form x y := by rw [map_smulₛₗ, smul_eq_mul]; rfl

theorem form_zero_left (H : HermitianSpace K σ V) (y : V) : H.form 0 y = 0 := by
  rw [map_zero, LinearMap.zero_apply]

@[simp] theorem form_zero_right (H : HermitianSpace K σ V) (x : V) : H.form x 0 = 0 :=
  map_zero (H.form x)

/-- Right nondegeneracy follows from Hermitian symmetry and left nondegeneracy. -/
theorem nondegenerate_right (H : HermitianSpace K σ V) {y : V}
    (hy : ∀ x : V, H.form x y = 0) : y = 0 :=
  H.nondegenerate y fun x ↦ by rw [H.symm x y, hy x, map_zero]

/-- Diagonal values $h(x, x)$ are fixed by $\sigma$. -/
theorem conj_form_self (H : HermitianSpace K σ V) (x : V) :
    σ (H.form x x) = H.form x x := (H.symm x x).symm

/-- The Hermitian orthogonal complement
$W^\perp = \{v \in V \mid \forall w \in W, h(w, v) = 0\}$. -/
def orthoCompl (H : HermitianSpace K σ V) (W : Submodule K V) : Submodule K V where
  carrier := {v : V | ∀ w ∈ W, H.form w v = 0}
  zero_mem' := by intro w _; exact H.form_zero_right w
  add_mem' := fun {u v} hu hv w hw ↦ by rw [map_add, hu w hw, hv w hw, add_zero]
  smul_mem' := fun c {v} hv w hw ↦ by rw [H.form_smul_right, hv w hw, mul_zero]

@[simp, grind =] theorem mem_orthoCompl_iff (H : HermitianSpace K σ V) {W : Submodule K V}
    {v : V} : v ∈ H.orthoCompl W ↔ ∀ w ∈ W, H.form w v = 0 := Iff.rfl

/-- Orthogonality is symmetric: $v \in W^\perp \iff \forall w \in W, h(v, w) = 0$. -/
theorem mem_orthoCompl_iff_left (H : HermitianSpace K σ V) {W : Submodule K V} {v : V} :
    v ∈ H.orthoCompl W ↔ ∀ w ∈ W, H.form v w = 0 :=
  ⟨fun hv w hw ↦ by rw [H.symm, hv w hw, map_zero],
   fun hv w hw ↦ σ.injective (by rw [← H.symm, hv w hw, map_zero])⟩

/-- Rational rescaling $c \cdot H$ of a Hermitian space for $c \in \mathbb{Q}^\times$. -/
def scale (H : HermitianSpace K σ V) (c : ℚ) (hc : c ≠ 0) : HermitianSpace K σ V where
  form :=
    { toFun := fun x ↦
        { toFun := fun y ↦ algebraMap ℚ K c * H.form x y
          map_add' := fun y₁ y₂ ↦ by rw [map_add, mul_add]
          map_smul' := fun a y ↦ by
            rw [H.form_smul_right, smul_eq_mul]
            change algebraMap ℚ K c * (σ a * H.form x y) = σ a * (algebraMap ℚ K c * H.form x y)
            ring }
      map_add' := fun x₁ x₂ ↦ by
        ext y; change algebraMap ℚ K c * H.form (x₁ + x₂) y =
          algebraMap ℚ K c * H.form x₁ y + algebraMap ℚ K c * H.form x₂ y
        rw [map_add, LinearMap.add_apply, mul_add]
      map_smul' := fun a x ↦ by
        ext y; change algebraMap ℚ K c * H.form (a • x) y = a * (algebraMap ℚ K c * H.form x y)
        rw [H.form_smul_left]; ring }
  symm := fun x y ↦ by
    change algebraMap ℚ K c * H.form y x = σ (algebraMap ℚ K c * H.form x y)
    rw [map_mul, σ.commutes, H.symm]
  nondegenerate := by
    intro x hx
    exact H.nondegenerate x fun y ↦
      (mul_eq_zero.mp (hx y)).resolve_left ((map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hc)

@[simp, grind =] theorem scale_form (H : HermitianSpace K σ V) {c : ℚ} (hc : c ≠ 0) (x y : V) :
    (H.scale c hc).form x y = algebraMap ℚ K c * H.form x y := rfl

/-- Restriction of a Hermitian space to a nondegenerate $K$-subspace $W \le V$. -/
def restrict (H : HermitianSpace K σ V) (W : Submodule K V)
    (hW : ∀ x : W, (∀ y : W, H.form x y = 0) → x = 0) : HermitianSpace K σ W where
  form :=
    { toFun := fun x ↦
        { toFun := fun y ↦ H.form x.1 y.1
          map_add' := by intro y₁ y₂; exact map_add (H.form x.1) y₁.1 y₂.1
          map_smul' := by intro a y; exact H.form_smul_right a x.1 y.1 }
      map_add' := fun x₁ x₂ ↦ by
        ext y; change H.form (x₁.1 + x₂.1) y.1 = H.form x₁.1 y.1 + H.form x₂.1 y.1
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun a x ↦ by
        ext y; change H.form (a • x.1) y.1 = a * H.form x.1 y.1; exact H.form_smul_left a x.1 y.1 }
  symm := by intro x y; exact H.symm x.1 y.1
  nondegenerate := by exact hW

@[simp, grind =] theorem restrict_form (H : HermitianSpace K σ V) (W : Submodule K V)
    (hW : ∀ x : W, (∀ y : W, H.form x y = 0) → x = 0) (x y : W) :
    (H.restrict W hW).form x y = H.form x.1 y.1 := rfl

/-- If $W \oplus W^\perp = V$, the restriction of $H$ to $W^\perp$ is nondegenerate. -/
theorem nondegenerate_orthoCompl (H : HermitianSpace K σ V) {W : Submodule K V}
    (hcompl : IsCompl W (H.orthoCompl W)) :
    ∀ x : H.orthoCompl W, (∀ y : H.orthoCompl W, H.form x y = 0) → x = 0 := fun x hx ↦
  Subtype.ext <| H.nondegenerate x.1 fun z ↦ by
    have hz : z ∈ W ⊔ H.orthoCompl W := hcompl.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add, (H.mem_orthoCompl_iff_left).mp x.2 w hw, hx ⟨u, hu⟩, add_zero]

/-- If $W \oplus W^\perp = V$, the restriction of $H$ to $W$ is nondegenerate. -/
theorem nondegenerate_of_isCompl_orthoCompl (H : HermitianSpace K σ V) {W : Submodule K V}
    (hcompl : IsCompl W (H.orthoCompl W)) :
    ∀ x : W, (∀ y : W, H.form x y = 0) → x = 0 := fun x hx ↦
  Subtype.ext <| H.nondegenerate x.1 fun z ↦ by
    have hz : z ∈ W ⊔ H.orthoCompl W := hcompl.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add, hx ⟨w, hw⟩, hu x.1 x.2, add_zero]

/-- Orthogonal splitting $V = (K \cdot v) \oplus (K \cdot v)^\perp$ for anisotropic $v \in V$. -/
theorem isCompl_span_singleton_orthoCompl (H : HermitianSpace K σ V) {v : V}
    (hv : H.form v v ≠ 0) :
    IsCompl (Submodule.span K {v}) (H.orthoCompl (Submodule.span K {v})) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
    have h0 : σ c * H.form v v = 0 := by
      rw [← H.form_smul_right]; exact hx2 v (Submodule.mem_span_singleton_self v)
    have hσc : σ c = 0 := (mul_eq_zero.mp h0).resolve_right hv
    have hc : c = 0 := σ.injective (hσc.trans (map_zero σ).symm)
    simp [hc]
  · let c : K := H.form x v / H.form v v
    have hcv : c • v ∈ Submodule.span K {v} :=
      Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)
    have hu : x - c • v ∈ H.orthoCompl (Submodule.span K {v}) := by
      rw [H.mem_orthoCompl_iff_left]
      intro w hw; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [H.form_smul_right, map_sub, LinearMap.sub_apply, H.form_smul_left]
      have hsub : H.form x v - c * H.form v v = 0 := by
        dsimp only [c]; rw [div_mul_cancel₀ _ hv, sub_self]
      rw [hsub, mul_zero]
    rw [show x = c • v + (x - c • v) by abel]; exact Submodule.add_mem_sup hcv hu

/-- Underlying symmetric $\mathbb{Q}$-bilinear form
$[x, y] = \mathrm{Tr}_{K/\mathbb{Q}}(h(x, y))$. -/
noncomputable def symmQForm [Module ℚ V] [IsScalarTower ℚ K V] (H : HermitianSpace K σ V) :
    V →ₗ[ℚ] V →ₗ[ℚ] ℚ where
  toFun x :=
    { toFun := fun y ↦ Algebra.trace ℚ K (H.form x y)
      map_add' := fun y₁ y₂ ↦ by rw [map_add, map_add]
      map_smul' := fun q y ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← algebraMap_smul K q y, H.form_smul_right, σ.commutes, ← Algebra.smul_def,
          map_smul, smul_eq_mul] }
  map_add' x₁ x₂ := by
    ext y
    change Algebra.trace ℚ K (H.form (x₁ + x₂) y) =
      Algebra.trace ℚ K (H.form x₁ y) + Algebra.trace ℚ K (H.form x₂ y)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' q x := by
    ext y
    change Algebra.trace ℚ K (H.form (q • x) y) = q * Algebra.trace ℚ K (H.form x y)
    rw [← algebraMap_smul K q x, H.form_smul_left, ← Algebra.smul_def, map_smul, smul_eq_mul]

@[simp, grind =] theorem symmQForm_apply [Module ℚ V] [IsScalarTower ℚ K V]
    (H : HermitianSpace K σ V) (x y : V) :
    H.symmQForm x y = Algebra.trace ℚ K (H.form x y) := rfl

/-- The rational bilinear form $[x, y] = \mathrm{Tr}_{K/\mathbb{Q}}(h(x, y))$ is symmetric. -/
theorem symmQForm_symm [Module ℚ V] [IsScalarTower ℚ K V] (H : HermitianSpace K σ V) (x y : V) :
    H.symmQForm y x = H.symmQForm x y := by
  rw [symmQForm_apply, symmQForm_apply, H.symm x y, trace_conj_eq]

/-- The underlying $\mathbb{Q}$-quadratic form
$Q(x) = \frac{1}{2} \mathrm{Tr}_{K/\mathbb{Q}}(h(x, x))$. -/
noncomputable def quadForm [Module ℚ V] [IsScalarTower ℚ K V] (H : HermitianSpace K σ V) :
    QuadraticForm ℚ V :=
  LinearMap.BilinMap.toQuadraticMap ((1 / 2 : ℚ) • H.symmQForm)

@[simp, grind =] theorem quadForm_apply [Module ℚ V] [IsScalarTower ℚ K V]
    (H : HermitianSpace K σ V) (x : V) :
    H.quadForm x = (1 / 2 : ℚ) * Algebra.trace ℚ K (H.form x x) := rfl

/-- On a quadratic extension $K/\mathbb{Q}$, $Q(x) = h(x, x)$ viewed inside $K$. -/
theorem algebraMap_quadForm [Algebra.IsQuadraticExtension ℚ K] [Module ℚ V]
    [IsScalarTower ℚ K V] (H : HermitianSpace K σ V) (hσ : σ ≠ 1) (x : V) :
    algebraMap ℚ K (H.quadForm x) = H.form x x := by
  have h2 : (2 : K) ≠ 0 := by
    simpa using (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr
      (by norm_num : (2 : ℚ) ≠ 0)
  rw [quadForm_apply, map_mul,
    Algebra.IsQuadraticExtension.algebraMap_trace_eq_add ℚ K hσ (H.form x x),
    H.conj_form_self x]
  simp only [one_div, map_inv₀, map_ofNat]; field_simp [h2]; ring

/-- The alternating $\mathbb{Q}$-bilinear form
$e_\delta(x, y) = \mathrm{Tr}_{K/\mathbb{Q}}(h(x, y) / \delta)$. -/
noncomputable def altQForm [Module ℚ V] [IsScalarTower ℚ K V] (H : HermitianSpace K σ V)
    (δ : K) : V →ₗ[ℚ] V →ₗ[ℚ] ℚ where
  toFun x :=
    { toFun := fun y ↦ Algebra.trace ℚ K (H.form x y / δ)
      map_add' := fun y₁ y₂ ↦ by rw [map_add, add_div, map_add]
      map_smul' := fun q y ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← algebraMap_smul K q y, H.form_smul_right, σ.commutes, mul_div_assoc,
          ← Algebra.smul_def, map_smul, smul_eq_mul] }
  map_add' x₁ x₂ := by
    ext y; change Algebra.trace ℚ K (H.form (x₁ + x₂) y / δ) =
      Algebra.trace ℚ K (H.form x₁ y / δ) + Algebra.trace ℚ K (H.form x₂ y / δ)
    rw [map_add, LinearMap.add_apply, add_div, map_add]
  map_smul' q x := by
    ext y
    change Algebra.trace ℚ K (H.form (q • x) y / δ) = q * Algebra.trace ℚ K (H.form x y / δ)
    rw [← algebraMap_smul K q x, H.form_smul_left, mul_div_assoc, ← Algebra.smul_def,
      map_smul, smul_eq_mul]

@[simp, grind =] theorem altQForm_apply [Module ℚ V] [IsScalarTower ℚ K V]
    (H : HermitianSpace K σ V) (δ : K) (x y : V) :
    H.altQForm δ x y = Algebra.trace ℚ K (H.form x y / δ) := rfl

/-- When $\sigma(\delta) = -\delta$, $e_\delta$ is skew-symmetric. -/
theorem altQForm_skew [Module ℚ V] [IsScalarTower ℚ K V] (H : HermitianSpace K σ V)
    {δ : K} (hδ : σ δ = -δ) (x y : V) : H.altQForm δ y x = -H.altQForm δ x y := by
  have h1 : σ (H.form x y / δ) = -(H.form y x / δ) := by rw [map_div₀, H.symm x y, hδ, div_neg]
  have h2 := trace_conj_eq (σ := σ) (H.form x y / δ); rw [h1, map_neg] at h2
  change Algebra.trace ℚ K (H.form y x / δ) = -Algebra.trace ℚ K (H.form x y / δ); linarith

/-- When $\sigma(\delta) = -\delta$, $e_\delta$ is alternating: $e_\delta(x, x) = 0$. -/
theorem altQForm_self [Module ℚ V] [IsScalarTower ℚ K V] (H : HermitianSpace K σ V)
    {δ : K} (hδ : σ δ = -δ) (x : V) : H.altQForm δ x x = 0 := by linarith [H.altQForm_skew hδ x x]

/-- The `Hom` Hermitian space on $\mathrm{Hom}_K(W_0, W)$ when $W_0$ has rank $1$ with anisotropic
generator $w_0$, satisfying $\langle x, y \rangle \cdot h_0(w, w') = h(x(w), y(w'))$. -/
noncomputable def homHermitianSpace {V₀ : Type*} [AddCommGroup V₀] [Module K V₀]
    (H₀ : HermitianSpace K σ V₀) (H : HermitianSpace K σ V)
    {w₀ : V₀} (hw₀ : H₀.form w₀ w₀ ≠ 0) (hspan : Submodule.span K {w₀} = ⊤) :
    HermitianSpace K σ (V₀ →ₗ[K] V) where
  form :=
    { toFun := fun x ↦
        { toFun := fun y ↦ H.form (x w₀) (y w₀) / H₀.form w₀ w₀
          map_add' := fun y₁ y₂ ↦ by
            change H.form (x w₀) (y₁ w₀ + y₂ w₀) / H₀.form w₀ w₀ =
              H.form (x w₀) (y₁ w₀) / H₀.form w₀ w₀ + H.form (x w₀) (y₂ w₀) / H₀.form w₀ w₀
            rw [map_add, add_div]
          map_smul' := fun a y ↦ by
            change H.form (x w₀) (a • y w₀) / H₀.form w₀ w₀ =
              σ a * (H.form (x w₀) (y w₀) / H₀.form w₀ w₀)
            rw [H.form_smul_right, mul_div_assoc] }
      map_add' := fun x₁ x₂ ↦ by
        ext y; change H.form (x₁ w₀ + x₂ w₀) (y w₀) / H₀.form w₀ w₀ =
          H.form (x₁ w₀) (y w₀) / H₀.form w₀ w₀ + H.form (x₂ w₀) (y w₀) / H₀.form w₀ w₀
        rw [map_add, LinearMap.add_apply, add_div]
      map_smul' := fun a x ↦ by
        ext y; change H.form (a • x w₀) (y w₀) / H₀.form w₀ w₀ =
          a * (H.form (x w₀) (y w₀) / H₀.form w₀ w₀)
        rw [H.form_smul_left, mul_div_assoc] }
  symm := fun x y ↦ by
    change H.form (y w₀) (x w₀) / H₀.form w₀ w₀ = σ (H.form (x w₀) (y w₀) / H₀.form w₀ w₀)
    rw [map_div₀, H.symm (x w₀) (y w₀), H₀.conj_form_self w₀]
  nondegenerate := fun x hx ↦ by
    have hxw0 : x w₀ = 0 := H.nondegenerate (x w₀) fun v ↦ by
      let b0 : V₀ →ₗ[K] K :=
        { toFun := fun u ↦ H₀.form u w₀ / H₀.form w₀ w₀
          map_add' := fun u₁ u₂ ↦ by rw [map_add, LinearMap.add_apply, add_div]
          map_smul' := fun a u ↦ by
            change H₀.form (a • u) w₀ / H₀.form w₀ w₀ = a * (H₀.form u w₀ / H₀.form w₀ w₀)
            rw [H₀.form_smul_left, mul_div_assoc] }
      let y : V₀ →ₗ[K] V := b0.smulRight v
      have hyw0 : y w₀ = v := by
        change (H₀.form w₀ w₀ / H₀.form w₀ w₀) • v = v; rw [div_self hw₀, one_smul]
      have h0 : H.form (x w₀) (y w₀) / H₀.form w₀ w₀ = 0 := hx y
      rw [hyw0, div_eq_zero_iff] at h0; exact h0.resolve_right hw₀
    ext u
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : u ∈ _)
    simp [hxw0]

/-- The defining equation of `homHermitianSpace`:
$\langle x, y \rangle \cdot h_0(w, w') = h(x(w), y(w'))$. -/
theorem homHermitianSpace_form_mul {V₀ : Type*} [AddCommGroup V₀] [Module K V₀]
    (H₀ : HermitianSpace K σ V₀) (H : HermitianSpace K σ V)
    {w₀ : V₀} (hw₀ : H₀.form w₀ w₀ ≠ 0) (hspan : Submodule.span K {w₀} = ⊤)
    (x y : V₀ →ₗ[K] V) (w w' : V₀) :
    (homHermitianSpace H₀ H hw₀ hspan).form x y * H₀.form w w' = H.form (x w) (y w') := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : w ∈ _)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : w' ∈ _)
  change (H.form (x w₀) (y w₀) / H₀.form w₀ w₀) * H₀.form (a • w₀) (b • w₀) =
    H.form (x (a • w₀)) (y (b • w₀))
  rw [H₀.form_smul_left, H₀.form_smul_right, x.map_smul, y.map_smul, H.form_smul_left,
    H.form_smul_right]
  field_simp [hw₀]

end HermitianSpace
end HermitianSpaceDef

/-! ### Full $\mathcal{O}_K$-Lattices, Duals, Relevance, Isometry, and Strict Similarity -/

section IsometrySimilarity
variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}

/-- Two Hermitian spaces over $(K, \sigma)$ are **isometric** if a $K$-linear equivalence
preserves their Hermitian forms. -/
def AreIsometric {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    (H₁ : HermitianSpace K σ V₁) (H₂ : HermitianSpace K σ V₂) : Prop :=
  ∃ f : V₁ ≃ₗ[K] V₂, ∀ x y : V₁, H₂.form (f x) (f y) = H₁.form x y

theorem areIsometric_def {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    (H₁ : HermitianSpace K σ V₁) (H₂ : HermitianSpace K σ V₂) :
    AreIsometric H₁ H₂ =
      ∃ f : V₁ ≃ₗ[K] V₂, ∀ x y : V₁, H₂.form (f x) (f y) = H₁.form x y := rfl

/-- Two Hermitian spaces over $(K, \sigma)$ are **strictly similar** if a $K$-linear equivalence
identifies their forms up to a positive rational scalar $c > 0$. -/
def AreStrictlySimilar {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    (H₁ : HermitianSpace K σ V₁) (H₂ : HermitianSpace K σ V₂) : Prop :=
  ∃ c : ℚ, 0 < c ∧ ∃ f : V₁ ≃ₗ[K] V₂,
    ∀ x y : V₁, H₂.form (f x) (f y) = algebraMap ℚ K c * H₁.form x y

theorem areStrictlySimilar_def {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    (H₁ : HermitianSpace K σ V₁) (H₂ : HermitianSpace K σ V₂) :
    AreStrictlySimilar H₁ H₂ =
      ∃ c : ℚ, 0 < c ∧ ∃ f : V₁ ≃ₗ[K] V₂,
        ∀ x y : V₁, H₂.form (f x) (f y) = algebraMap ℚ K c * H₁.form x y := rfl

/-- Isometry implies strict similarity ($c = 1$). -/
theorem AreIsometric.areStrictlySimilar {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    {H₁ : HermitianSpace K σ V₁} {H₂ : HermitianSpace K σ V₂}
    (h : AreIsometric H₁ H₂) : AreStrictlySimilar H₁ H₂ :=
  let ⟨f, hf⟩ := h; ⟨1, one_pos, f, fun x y ↦ by rw [map_one, one_mul, hf]⟩

/-- Strict similarity is reflexive. -/
theorem AreStrictlySimilar.refl {V : Type*} [AddCommGroup V] [Module K V]
    (H : HermitianSpace K σ V) : AreStrictlySimilar H H :=
  ⟨1, one_pos, LinearEquiv.refl K V, fun x y ↦ by simp⟩

/-- Strict similarity is symmetric. -/
theorem AreStrictlySimilar.symm {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    {H₁ : HermitianSpace K σ V₁} {H₂ : HermitianSpace K σ V₂}
    (h : AreStrictlySimilar H₁ H₂) : AreStrictlySimilar H₂ H₁ := by
  obtain ⟨c, hc, f, hf⟩ := h
  refine ⟨c⁻¹, inv_pos.mpr hc, f.symm, fun x y ↦ ?_⟩
  have h1 := hf (f.symm x) (f.symm y); simp only [LinearEquiv.apply_symm_apply] at h1
  have hcK : algebraMap ℚ K c ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hc.ne'
  rw [h1, map_inv₀, ← mul_assoc, inv_mul_cancel₀ hcK, one_mul]

/-- Strict similarity is transitive. -/
theorem AreStrictlySimilar.trans {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
    {H₁ : HermitianSpace K σ V₁} {H₂ : HermitianSpace K σ V₂} {H₃ : HermitianSpace K σ V₃}
    (h₁₂ : AreStrictlySimilar H₁ H₂) (h₂₃ : AreStrictlySimilar H₂ H₃) :
    AreStrictlySimilar H₁ H₃ := by
  obtain ⟨c₁, hc₁, f₁, hf₁⟩ := h₁₂; obtain ⟨c₂, hc₂, f₂, hf₂⟩ := h₂₃
  exact ⟨c₂ * c₁, mul_pos hc₂ hc₁, f₁.trans f₂, fun x y ↦ by
    simp only [LinearEquiv.trans_apply, hf₂, hf₁, map_mul, mul_assoc]⟩

end IsometrySimilarity

section LatticesAndDuals
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- A full $\mathcal{O}_K$-lattice in $V$ is a finitely generated $\mathcal{O}_K$-submodule
spanning $V$ over $K$. -/
def IsFullLattice [Module (𝓞 K) V] (L : Submodule (𝓞 K) V) : Prop :=
  Submodule.span K (L : Set V) = ⊤ ∧ Module.Finite (𝓞 K) L

theorem isFullLattice_def [Module (𝓞 K) V] (L : Submodule (𝓞 K) V) :
    IsFullLattice (K := K) L = (Submodule.span K (L : Set V) = ⊤ ∧ Module.Finite (𝓞 K) L) := rfl

variable [NumberField K] {σ : K ≃ₐ[ℚ] K}

/-- The Hermitian dual lattice
$L^\vee = \{x \in V \mid \forall y \in L, h(x, y) \in \mathcal{O}_K\}$. -/
def hermitianDual [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (H : HermitianSpace K σ V) (L : Submodule (𝓞 K) V) : Submodule (𝓞 K) V where
  carrier := {x : V | ∀ y ∈ L, H.form x y ∈ Set.range (algebraMap (𝓞 K) K)}
  zero_mem' := fun _ _ ↦ by exact ⟨0, by rw [map_zero, H.form_zero_left]⟩
  add_mem' := fun {x₁ x₂} hx₁ hx₂ y hy ↦ by
    obtain ⟨a₁, ha₁⟩ := hx₁ y hy; obtain ⟨a₂, ha₂⟩ := hx₂ y hy
    exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂, map_add, LinearMap.add_apply]⟩
  smul_mem' := fun c {x} hx y hy ↦ by
    obtain ⟨a, ha⟩ := hx y hy
    exact ⟨c * a, by rw [map_mul, ha, ← algebraMap_smul K c x, H.form_smul_left]⟩

@[simp, grind =] theorem mem_hermitianDual_iff [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (H : HermitianSpace K σ V) {L : Submodule (𝓞 K) V} {x : V} :
    x ∈ hermitianDual H L ↔ ∀ y ∈ L, H.form x y ∈ Set.range (algebraMap (𝓞 K) K) := Iff.rfl

/-- Antitonicity of the Hermitian dual. -/
theorem hermitianDual_antitone [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (H : HermitianSpace K σ V) : Antitone (hermitianDual H) :=
  fun _ _ hle _ hx y hy ↦ hx y (hle hy)

/-- An $\mathcal{O}_K$-submodule $L \le V$ is **self-dual** for $H$ if $L^\vee = L$. -/
def IsSelfDual [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (H : HermitianSpace K σ V) (L : Submodule (𝓞 K) V) : Prop :=
  hermitianDual H L = L

theorem isSelfDual_def [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (H : HermitianSpace K σ V) (L : Submodule (𝓞 K) V) :
    IsSelfDual H L = (hermitianDual H L = L) := rfl

@[simp, grind =] theorem isSelfDual_iff [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    {H : HermitianSpace K σ V} {L : Submodule (𝓞 K) V} :
    IsSelfDual H L ↔ hermitianDual H L = L := Iff.rfl

/-- A Hermitian space is **relevant** if it admits a full self-dual $\mathcal{O}_K$-lattice. -/
def IsRelevant [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (H : HermitianSpace K σ V) : Prop :=
  ∃ L : Submodule (𝓞 K) V, IsFullLattice (K := K) L ∧ IsSelfDual H L

theorem isRelevant_def [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (H : HermitianSpace K σ V) :
    IsRelevant H = ∃ L : Submodule (𝓞 K) V, IsFullLattice (K := K) L ∧ IsSelfDual H L := rfl

/-- The trace dual lattice $L' = \{x \in V \mid \forall y \in L, [x, y] \in \mathbb{Z}\}$. -/
noncomputable def traceDual [Algebra.IsQuadraticExtension ℚ K] [Module ℚ V] [IsScalarTower ℚ K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (H : HermitianSpace K σ V) (hσ : σ ≠ 1) (L : Submodule (𝓞 K) V) : Submodule (𝓞 K) V where
  carrier := {x : V | ∀ y ∈ L, H.symmQForm x y ∈ Set.range (Int.cast : ℤ → ℚ)}
  zero_mem' := fun _ _ ↦ by exact ⟨0, by simp⟩
  add_mem' := fun {x₁ x₂} hx₁ hx₂ y hy ↦ by
    obtain ⟨m₁, hm₁⟩ := hx₁ y hy; obtain ⟨m₂, hm₂⟩ := hx₂ y hy
    exact ⟨m₁ + m₂, by simp [map_add, hm₁, hm₂]⟩
  smul_mem' := fun c {x} hx y hy ↦ by
    let σO : 𝓞 K ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
    have hσc : algebraMap (𝓞 K) K (σO c) = σ (algebraMap (𝓞 K) K c) := by
      change (σO c : K) = σ (c : K); simp [σO]
    have hmem := hx (σO c • y) (L.smul_mem (σO c) hy)
    have heq : H.symmQForm (c • x) y = H.symmQForm x (σO c • y) := by
      simp only [HermitianSpace.symmQForm_apply]
      rw [← algebraMap_smul K c x, ← algebraMap_smul K (σO c) y, H.form_smul_left,
        H.form_smul_right, hσc, involutive_of_ne_one hσ]
    rwa [heq]

@[simp, grind =] theorem mem_traceDual_iff [Algebra.IsQuadraticExtension ℚ K] [Module ℚ V]
    [IsScalarTower ℚ K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (H : HermitianSpace K σ V) (hσ : σ ≠ 1) {L : Submodule (𝓞 K) V} {x : V} :
    x ∈ traceDual H hσ L ↔ ∀ y ∈ L, H.symmQForm x y ∈ Set.range (Int.cast : ℤ → ℚ) := Iff.rfl

/-- Inverse different characterization for $d \equiv 1 \pmod 4$:
$\mathrm{Tr}_{K/\mathbb{Q}}(z \cdot \mathcal{O}_K) \subseteq \mathbb{Z} \iff
\theta z \in \mathcal{O}_K$. -/
theorem forall_trace_mul_mem_int_iff_mul_gen_mem_ringOfIntegers {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 = 1) (z : K) :
    (∀ a : 𝓞 K, Algebra.trace ℚ K (z * algebraMap (𝓞 K) K a) ∈
        Set.range (Int.cast : ℤ → ℚ)) ↔
      (θ : K) * z ∈ Set.range (algebraMap (𝓞 K) K) := by
  let ω : 𝓞 K := NumberField.halfGen hmin hd4
  have hω_coe : algebraMap (𝓞 K) K ω = (1 + (θ : K)) / 2 := NumberField.coe_halfGen hmin hd4
  have hθ2 : (θ : K) ^ 2 = algebraMap ℚ K (d : ℚ) := NumberField.coe_gen_sq_ratCast hmin
  have hθ0 : (θ : K) ≠ 0 := NumberField.coe_gen_ne_zero hmin
  have htr1 : Algebra.trace ℚ K (1 : K) = 2 := by
    rw [Algebra.trace_eq_matrix_trace (Module.finBasis ℚ K),
      show Algebra.leftMulMatrix (Module.finBasis ℚ K) (1 : K) = 1 from map_one _]
    simp [NumberField.finrank_rat_eq_two hmin hgen]
  have htr_mul (a b : ℚ) :
      Algebra.trace ℚ K (algebraMap ℚ K a + algebraMap ℚ K b * (θ : K)) = 2 * a := by
    rw [map_add, show algebraMap ℚ K a = a • (1 : K) by rw [Algebra.smul_def, mul_one],
      map_smul, htr1, smul_eq_mul, mul_comm, ← Algebra.smul_def, map_smul,
      NumberField.trace_gen_eq_zero hmin, smul_zero, add_zero]
  have hd0 : (d : ℚ) ≠ 0 := fun h0 ↦ by
    have : (d : ℤ) = 0 := by exact_mod_cast h0
    rw [this] at hd4; norm_num at hd4
  constructor
  · intro hz
    obtain ⟨B, A, hθz⟩ := NumberField.exists_eq_add_mul_gen hmin hgen ((θ : K) * z)
    have hz_eq : z = algebraMap ℚ K B + algebraMap ℚ K (A / d) * (θ : K) := by
      apply mul_left_cancel₀ hθ0
      rw [hθz, mul_add, ← mul_assoc, mul_comm (θ : K) (algebraMap ℚ K (A / d)), mul_assoc,
        ← sq, hθ2, ← map_mul, div_mul_cancel₀ _ hd0]; ring
    obtain ⟨m, hm⟩ := hz 1; rw [map_one, mul_one, hz_eq, htr_mul] at hm
    obtain ⟨k, hk⟩ := hz ω
    have hzω : z * algebraMap (𝓞 K) K ω =
        algebraMap ℚ K ((B + A) / 2) + algebraMap ℚ K ((B + A / d) / 2) * (θ : K) := by
      rw [hz_eq, hω_coe,
        show (algebraMap ℚ K B + algebraMap ℚ K (A / d) * (θ : K)) * ((1 + (θ : K)) / 2) =
          (algebraMap ℚ K B + algebraMap ℚ K (A / d) * (θ : K) ^ 2) / 2 +
            ((algebraMap ℚ K B + algebraMap ℚ K (A / d)) / 2) * (θ : K) by ring,
        hθ2, ← map_mul, div_mul_cancel₀ _ hd0]
      simp only [map_div₀, map_add, map_ofNat]
    rw [hzω, htr_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℚ) ≠ 0)] at hk
    refine ⟨algebraMap ℤ (𝓞 K) (k - m) + algebraMap ℤ (𝓞 K) m * ω, ?_⟩
    rw [map_add, map_mul, hω_coe, hθz, show A = (k : ℚ) - (m : ℚ) / 2 by linarith,
      show B = (m : ℚ) / 2 by linarith]
    simp only [map_sub, map_div₀, map_ofNat, eq_intCast, map_intCast]; ring
  · rintro ⟨u, hu⟩ a
    have hadj := NumberField.adjoin_halfGen_eq_top_of_mod_four_eq_one hmin hgen hsf hd4
    have hω_sq : ω ^ 2 = ω + algebraMap ℤ (𝓞 K) ((d - 1) / 4) := by
      apply NumberField.RingOfIntegers.coe_injective
      rw [map_pow, map_add, hω_coe, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K]
      have h4z : (4 : ℤ) * ((d - 1) / 4) = d - 1 := by omega
      have h4 : (4 : K) * algebraMap ℤ K ((d - 1) / 4) = algebraMap ℤ K d - 1 := by
        simpa [map_mul, map_sub] using congrArg (algebraMap ℤ K) h4z
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      field_simp [h2]; linear_combination NumberField.coe_gen_sq hmin - h4
    have hex_rs : ∀ v : 𝓞 K, ∃ r s : ℤ, v = algebraMap ℤ (𝓞 K) r + algebraMap ℤ (𝓞 K) s * ω := by
      intro v; have hv : v ∈ Algebra.adjoin ℤ {ω} := hadj.symm ▸ Algebra.mem_top
      induction hv using Algebra.adjoin_induction with
      | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact ⟨0, 1, by simp⟩
      | algebraMap r => exact ⟨r, 0, by simp⟩
      | add x y _ _ hx hy =>
        rcases hx with ⟨r₁, s₁, rfl⟩; rcases hy with ⟨r₂, s₂, rfl⟩
        exact ⟨r₁ + r₂, s₁ + s₂, by simp only [map_add]; ring⟩
      | mul x y _ _ hx hy =>
        rcases hx with ⟨r₁, s₁, rfl⟩; rcases hy with ⟨r₂, s₂, rfl⟩
        refine ⟨r₁ * r₂ + s₁ * s₂ * ((d - 1) / 4), r₁ * s₂ + s₁ * r₂ + s₁ * s₂, ?_⟩
        simp only [map_add, map_mul]
        linear_combination (algebraMap ℤ (𝓞 K) s₁ * algebraMap ℤ (𝓞 K) s₂) * hω_sq
    obtain ⟨r, s, hrs⟩ := hex_rs (u * a)
    have hza : z * algebraMap (𝓞 K) K a =
        algebraMap ℚ K ((s : ℚ) / 2) +
          algebraMap ℚ K (((r : ℚ) + (s : ℚ) / 2) / d) * (θ : K) := by
      apply mul_left_cancel₀ hθ0
      have hlhs : (θ : K) * (z * algebraMap (𝓞 K) K a) = algebraMap (𝓞 K) K (u * a) := by
        rw [map_mul, hu, mul_assoc]
      rw [hlhs, hrs, map_add, map_mul, hω_coe, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K,
        ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K,
        show (θ : K) * (algebraMap ℚ K ((s : ℚ) / 2) +
          algebraMap ℚ K (((r : ℚ) + (s : ℚ) / 2) / d) * (θ : K)) =
          algebraMap ℚ K ((s : ℚ) / 2) * (θ : K) +
          algebraMap ℚ K (((r : ℚ) + (s : ℚ) / 2) / d) * (θ : K) ^ 2 by ring,
        hθ2, ← map_mul, div_mul_cancel₀ _ hd0]
      simp only [map_add, map_div₀, map_ofNat, eq_intCast, map_intCast]; ring
    exact ⟨s, by rw [hza, htr_mul]; ring⟩

/-- **Trace dual of a self-dual lattice**: $L' = \theta^{-1} \cdot L$ when $d \equiv 1 \pmod 4$. -/
theorem traceDual_eq_inv_smul_of_isSelfDual [Algebra.IsQuadraticExtension ℚ K]
    [Module ℚ V] [IsScalarTower ℚ K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 = 1)
    (H : HermitianSpace K σ V) (hσ : σ ≠ 1) {L : Submodule (𝓞 K) V} (hL : IsSelfDual H L)
    (x : V) : x ∈ traceDual H hσ L ↔ (θ : K) • x ∈ L := by
  rw [mem_traceDual_iff]
  have hθL : (θ : K) • x ∈ L ↔ ∀ y ∈ L, (θ : K) * H.form x y ∈ Set.range (algebraMap (𝓞 K) K) := by
    have hmem : (θ : K) • x ∈ L ↔ (θ : K) • x ∈ hermitianDual H L := by rw [hL]
    rw [hmem, mem_hermitianDual_iff]
    exact forall₂_congr fun y _ ↦ by rw [H.form_smul_left]
  rw [hθL]
  refine ⟨fun hx y hy ↦ (forall_trace_mul_mem_int_iff_mul_gen_mem_ringOfIntegers hmin hgen hsf hd4
      (H.form x y)).mp fun a ↦ ?_,
    fun hx y hy ↦ by
      simpa [HermitianSpace.symmQForm_apply] using
        (forall_trace_mul_mem_int_iff_mul_gen_mem_ringOfIntegers hmin hgen hsf hd4
          (H.form x y)).mpr (hx y hy) 1⟩
  let σO : 𝓞 K ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hσa : algebraMap (𝓞 K) K (σO a) = σ (algebraMap (𝓞 K) K a) := by
    change (σO a : K) = σ (a : K); simp [σO]
  have hmem := hx (σO a • y) (L.smul_mem (σO a) hy)
  rwa [HermitianSpace.symmQForm_apply, ← algebraMap_smul K (σO a) y, H.form_smul_right,
    hσa, involutive_of_ne_one hσ, mul_comm] at hmem

/-- **Self-duality for the alternating form $e_\theta$**: a self-dual $\mathcal{O}_K$-lattice $L$
for $H$ is $\mathbb{Z}$-self-dual for $e_\theta$ when $d \equiv 1 \pmod 4$. -/
theorem isSelfDual_altQForm_of_isSelfDual [Algebra.IsQuadraticExtension ℚ K]
    [Module ℚ V] [IsScalarTower ℚ K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 = 1)
    (H : HermitianSpace K σ V) (hσ : σ ≠ 1) {L : Submodule (𝓞 K) V} (hL : IsSelfDual H L)
    (x : V) :
    (∀ y ∈ L, H.altQForm (θ : K) x y ∈ Set.range (Int.cast : ℤ → ℚ)) ↔ x ∈ L := by
  have hθ0 : (θ : K) ≠ 0 := NumberField.coe_gen_ne_zero hmin
  have h1 : (∀ y ∈ L, H.altQForm (θ : K) x y ∈ Set.range (Int.cast : ℤ → ℚ)) ↔
      (θ : K)⁻¹ • x ∈ traceDual H hσ L := by
    rw [mem_traceDual_iff]
    exact forall₂_congr fun y _ ↦ by
      simp only [HermitianSpace.altQForm_apply, HermitianSpace.symmQForm_apply, H.form_smul_left,
        div_eq_inv_mul]
  rw [h1, traceDual_eq_inv_smul_of_isSelfDual hmin hgen hsf hd4 H hσ hL, smul_smul,
    mul_inv_cancel₀ hθ0, one_smul]

end LatticesAndDuals

end UnitaryShimura
