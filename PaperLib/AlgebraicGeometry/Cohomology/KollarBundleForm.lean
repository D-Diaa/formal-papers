module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Holomorphic
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Holomorphic Line Bundles and Twisted Dolbeault Complexes

This module defines holomorphic line bundles on complex manifolds via trivializing open covers
and holomorphic transition cocycles, their global holomorphic sections and morphisms (including
multiplication by global sections), smooth bundle-valued `(p, q)`-forms with the twisted
Dolbeault differential `∂̄_L`, the resulting global Dolbeault cochain complex
`dolbeaultBundleComplex` and cohomology `dolbeaultBundleCohomology`, and the canonical
comparison with `TauCeti.dolbeaultCohomology` for the trivial line bundle `𝒪_M`.

## Main declarations

* `AlgebraicGeometry.Kollar.HolomorphicLineBundle`: holomorphic line bundle with `trivial`,
  `tensor`, `dual`, and `npow`.
* `AlgebraicGeometry.Kollar.HolomorphicSection`: global holomorphic sections of a line bundle.
* `AlgebraicGeometry.Kollar.HolomorphicLineBundleHom`: morphisms of holomorphic line bundles,
  including `mulSectionHom` and `mulNpowSectionHom`.
* `AlgebraicGeometry.Kollar.BundleDolbeaultForm`: smooth `L`-valued `(p, q)`-forms on an open
  subset `W`, with `restrict`, `delBarBundle`, and functorial action `mapHom`.
* `AlgebraicGeometry.Kollar.dolbeaultBundleComplex` and
  `AlgebraicGeometry.Kollar.dolbeaultBundleCohomology`: the global twisted Dolbeault complex
  and cohomology, with trivial-bundle equivalence `dolbeaultBundleCohomologyTrivialEquiv`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology Opposite TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate

namespace AlgebraicGeometry.Kollar

/-! ### 1. Holomorphic line bundles, sections, and morphisms -/

section LineBundles

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A holomorphic line bundle on a complex manifold `M`, specified by a trivializing open cover
and a nonvanishing holomorphic transition cocycle `g_{ij}` on `U_i ∩ U_j`. -/
structure HolomorphicLineBundle where
  /-- Index type of the trivializing open cover. -/
  ι : Type
  /-- Trivializing open cover of `M`. -/
  cover : ι → Opens M
  /-- The trivializing opens cover `M`. -/
  iSup_cover : ⨆ i, cover i = ⊤
  /-- Transition functions `g_{ij} : M → ℂ`, used on `cover i ⊓ cover j`. -/
  cocycle : ι → ι → M → ℂ
  /-- Each transition function is holomorphic on `cover i ⊓ cover j`. -/
  holomorphic_cocycle : ∀ i j,
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x : (cover i ⊓ cover j : Opens M) ↦ cocycle i j x.1)
  /-- Transition functions do not vanish on overlaps. -/
  cocycle_ne_zero : ∀ i j (x : M), x ∈ cover i → x ∈ cover j → cocycle i j x ≠ 0
  /-- Reflexivity of the transition cocycle: `g_{ii}(x) = 1` on `cover i`. -/
  cocycle_self : ∀ i (x : M), x ∈ cover i → cocycle i i x = 1
  /-- Cocycle condition: `g_{ij}(x) * g_{jk}(x) = g_{ik}(x)` on triple overlaps. -/
  cocycle_mul : ∀ i j k (x : M), x ∈ cover i → x ∈ cover j → x ∈ cover k →
    cocycle i j x * cocycle j k x = cocycle i k x

variable {E M}

namespace HolomorphicLineBundle

/-- Every point of `M` lies in some trivializing open of `L`. -/
theorem exists_mem_cover (L : HolomorphicLineBundle E M) (x : M) : ∃ i, x ∈ L.cover i := by
  have hx : x ∈ (⨆ i, L.cover i : Opens M) := by rw [L.iSup_cover]; trivial
  exact Opens.mem_iSup.mp hx

/-- On an overlap `cover i ⊓ cover j`, `g_{ij}(x) * g_{ji}(x) = 1`. -/
@[simp]
theorem cocycle_mul_symm (L : HolomorphicLineBundle E M) (i j : L.ι) (x : M)
    (hi : x ∈ L.cover i) (hj : x ∈ L.cover j) : L.cocycle i j x * L.cocycle j i x = 1 :=
  (L.cocycle_mul i j i x hi hj hi).trans (L.cocycle_self i x hi)

variable (E M) in
/-- The trivial holomorphic line bundle on `M`, with a single chart `⊤` and cocycle `1`. -/
def trivial : HolomorphicLineBundle E M where
  ι := PUnit
  cover _ := ⊤
  iSup_cover := le_antisymm le_top (le_iSup (fun _ : PUnit ↦ (⊤ : Opens M)) PUnit.unit)
  cocycle _ _ _ := 1
  holomorphic_cocycle _ _ := contMDiff_const
  cocycle_ne_zero _ _ _ _ _ := one_ne_zero
  cocycle_self _ _ _ := rfl
  cocycle_mul _ _ _ _ _ _ _ := one_mul 1

/-- The trivializing open of the trivial line bundle is `⊤`. -/
@[simp] theorem trivial_cover (i : PUnit) : (trivial E M).cover i = ⊤ := rfl

/-- The transition cocycle of the trivial line bundle is identically `1`. -/
@[simp] theorem trivial_cocycle (i j : PUnit) (x : M) : (trivial E M).cocycle i j x = 1 := rfl

/-- Tensor product of two holomorphic line bundles, trivialized on pairwise intersections. -/
def tensor (L₁ L₂ : HolomorphicLineBundle E M) : HolomorphicLineBundle E M where
  ι := L₁.ι × L₂.ι
  cover p := L₁.cover p.1 ⊓ L₂.cover p.2
  iSup_cover := le_antisymm le_top fun x _ ↦ by
    obtain ⟨i, hi⟩ := L₁.exists_mem_cover x
    obtain ⟨j, hj⟩ := L₂.exists_mem_cover x
    exact Opens.mem_iSup.mpr ⟨(i, j), hi, hj⟩
  cocycle p q x := L₁.cocycle p.1 q.1 x * L₂.cocycle p.2 q.2 x
  holomorphic_cocycle p q := by
    have h1 : (L₁.cover p.1 ⊓ L₂.cover p.2) ⊓ (L₁.cover q.1 ⊓ L₂.cover q.2) ≤
        L₁.cover p.1 ⊓ L₁.cover q.1 := fun _ hx ↦ ⟨hx.1.1, hx.2.1⟩
    have h2 : (L₁.cover p.1 ⊓ L₂.cover p.2) ⊓ (L₁.cover q.1 ⊓ L₂.cover q.2) ≤
        L₂.cover p.2 ⊓ L₂.cover q.2 := fun _ hx ↦ ⟨hx.1.2, hx.2.2⟩
    exact ((L₁.holomorphic_cocycle p.1 q.1).comp (contMDiff_inclusion h1)).mul
      ((L₂.holomorphic_cocycle p.2 q.2).comp (contMDiff_inclusion h2))
  cocycle_ne_zero p q x hp hq :=
    mul_ne_zero (L₁.cocycle_ne_zero p.1 q.1 x hp.1 hq.1) (L₂.cocycle_ne_zero p.2 q.2 x hp.2 hq.2)
  cocycle_self p x hp := by rw [L₁.cocycle_self p.1 x hp.1, L₂.cocycle_self p.2 x hp.2, one_mul]
  cocycle_mul p q r x hp hq hr := by
    rw [← L₁.cocycle_mul p.1 q.1 r.1 x hp.1 hq.1 hr.1,
      ← L₂.cocycle_mul p.2 q.2 r.2 x hp.2 hq.2 hr.2]; ring

/-- The trivializing cover of a tensor product is the pairwise intersection of covers. -/
@[simp] theorem tensor_cover (L₁ L₂ : HolomorphicLineBundle E M) (p : L₁.ι × L₂.ι) :
    (L₁.tensor L₂).cover p = L₁.cover p.1 ⊓ L₂.cover p.2 := rfl

/-- The cocycle of a tensor product is the pointwise product of cocycles. -/
@[simp] theorem tensor_cocycle (L₁ L₂ : HolomorphicLineBundle E M) (p q : L₁.ι × L₂.ι) (x : M) :
    (L₁.tensor L₂).cocycle p q x = L₁.cocycle p.1 q.1 x * L₂.cocycle p.2 q.2 x := rfl

/-- The dual holomorphic line bundle `L⁻¹`, with transition cocycle `g_{ji} = g_{ij}⁻¹`. -/
def dual (L : HolomorphicLineBundle E M) : HolomorphicLineBundle E M where
  ι := L.ι
  cover := L.cover
  iSup_cover := L.iSup_cover
  cocycle i j x := L.cocycle j i x
  holomorphic_cocycle i j := by
    have hswap : L.cover i ⊓ L.cover j ≤ L.cover j ⊓ L.cover i := fun _ hx ↦ ⟨hx.2, hx.1⟩
    exact (L.holomorphic_cocycle j i).comp (contMDiff_inclusion hswap)
  cocycle_ne_zero i j x hi hj := L.cocycle_ne_zero j i x hj hi
  cocycle_self i x hi := L.cocycle_self i x hi
  cocycle_mul i j k x hi hj hk := (mul_comm _ _).trans (L.cocycle_mul k j i x hk hj hi)

/-- The dual bundle has the same trivializing cover as `L`. -/
@[simp] theorem dual_cover (L : HolomorphicLineBundle E M) (i : L.ι) : L.dual.cover i = L.cover i :=
  rfl

/-- The transition cocycle of the dual bundle reverses indices. -/
@[simp] theorem dual_cocycle (L : HolomorphicLineBundle E M) (i j : L.ι) (x : M) :
    L.dual.cocycle i j x = L.cocycle j i x := rfl

/-- The `m`-th tensor power `L^{⊗ m}` on the same trivializing cover, with cocycle `g_{ij}^m`. -/
def npow (L : HolomorphicLineBundle E M) (m : ℕ) : HolomorphicLineBundle E M where
  ι := L.ι
  cover := L.cover
  iSup_cover := L.iSup_cover
  cocycle i j x := L.cocycle i j x ^ m
  holomorphic_cocycle i j := (L.holomorphic_cocycle i j).pow m
  cocycle_ne_zero i j x hi hj := pow_ne_zero m (L.cocycle_ne_zero i j x hi hj)
  cocycle_self i x hi := by rw [L.cocycle_self i x hi, one_pow]
  cocycle_mul i j k x hi hj hk := by rw [← mul_pow, L.cocycle_mul i j k x hi hj hk]

/-- The tensor power `L.npow m` has the same trivializing cover as `L`. -/
@[simp] theorem npow_cover (L : HolomorphicLineBundle E M) (m : ℕ) (i : L.ι) :
    (L.npow m).cover i = L.cover i := rfl

/-- The transition cocycle of `L.npow m` is the `m`-th power of the cocycle of `L`. -/
@[simp] theorem npow_cocycle (L : HolomorphicLineBundle E M) (m : ℕ) (i j : L.ι) (x : M) :
    (L.npow m).cocycle i j x = L.cocycle i j x ^ m := rfl

end HolomorphicLineBundle

/-- The `ℂ`-submodule of global holomorphic sections of a holomorphic line bundle `L`, given by
compatible local holomorphic functions on the trivializing open cover. -/
def holomorphicSections (L : HolomorphicLineBundle E M) :
    Submodule ℂ (∀ i : L.ι, L.cover i → ℂ) where
  carrier := {s | (∀ i, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (s i)) ∧
    ∀ i j (x : M) (hi : x ∈ L.cover i) (hj : x ∈ L.cover j),
      s i ⟨x, hi⟩ = L.cocycle i j x * s j ⟨x, hj⟩}
  zero_mem' := ⟨fun _ ↦ contMDiff_const, fun _ _ _ _ _ ↦ (mul_zero _).symm⟩
  add_mem' ha hb := ⟨fun i ↦ (ha.1 i).add (hb.1 i), fun i j x hi hj ↦ by
    change _ + _ = L.cocycle i j x * (_ + _); rw [ha.2 i j x hi hj, hb.2 i j x hi hj, mul_add]⟩
  smul_mem' c _ ha := ⟨fun i ↦ contMDiff_const.mul (ha.1 i), fun i j x hi hj ↦ by
    change c * _ = L.cocycle i j x * (c * _); rw [ha.2 i j x hi hj]; ring⟩

/-- A global holomorphic section of a holomorphic line bundle `L`. -/
abbrev HolomorphicSection (L : HolomorphicLineBundle E M) : Type := holomorphicSections L

namespace HolomorphicSection

variable {L : HolomorphicLineBundle E M}

/-- Local holomorphic representative of a global section on `L.cover i`. -/
abbrev sec (s : HolomorphicSection L) (i : L.ι) : L.cover i → ℂ := s.1 i

/-- Holomorphicity of each local representative of a global section. -/
theorem holomorphic (s : HolomorphicSection L) (i : L.ι) : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (s.sec i) :=
  s.2.1 i

/-- Cocycle compatibility of a global holomorphic section on overlaps. -/
theorem compat (s : HolomorphicSection L) (i j : L.ι) (x : M)
    (hi : x ∈ L.cover i) (hj : x ∈ L.cover j) :
    s.sec i ⟨x, hi⟩ = L.cocycle i j x * s.sec j ⟨x, hj⟩ :=
  s.2.2 i j x hi hj

/-- Total evaluation helper extending `s.sec i` by zero outside `L.cover i`. -/
def eval (s : HolomorphicSection L) (i : L.ι) (x : M) : ℂ := by
  classical
  exact if hx : x ∈ L.cover i then s.sec i ⟨x, hx⟩ else 0

/-- Evaluating `s.eval i` at a point in `L.cover i` agrees with `s.sec i`. -/
@[simp]
theorem eval_of_mem (s : HolomorphicSection L) (i : L.ι) {x : M} (hx : x ∈ L.cover i) :
    s.eval i x = s.sec i ⟨x, hx⟩ := by
  classical
  simp only [eval, dite_eq_left hx]

end HolomorphicSection

/-- A morphism of holomorphic line bundles `L₁ ⟶ L₂`, given in local trivializations by
holomorphic transition matrices `φ_{ji}` on `L₂.cover j ∩ L₁.cover i`. -/
structure HolomorphicLineBundleHom (L₁ L₂ : HolomorphicLineBundle E M) where
  /-- Local matrix entry `map j i x` on `L₂.cover j ⊓ L₁.cover i`. -/
  map : L₂.ι → L₁.ι → M → ℂ
  /-- Holomorphicity of each local matrix entry on `L₂.cover j ⊓ L₁.cover i`. -/
  holomorphic : ∀ j i,
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x : (L₂.cover j ⊓ L₁.cover i : Opens M) ↦ map j i x.1)
  /-- Compatibility with the transition cocycles of `L₁` and `L₂`. -/
  compat : ∀ j j' i i' (x : M),
    x ∈ L₂.cover j → x ∈ L₂.cover j' → x ∈ L₁.cover i → x ∈ L₁.cover i' →
    map j i x * L₁.cocycle i i' x = L₂.cocycle j j' x * map j' i' x

namespace HolomorphicLineBundleHom

/-- Identity morphism of a holomorphic line bundle. -/
def id (L : HolomorphicLineBundle E M) : HolomorphicLineBundleHom L L where
  map := L.cocycle
  holomorphic := L.holomorphic_cocycle
  compat j j' i i' x hj hj' hi hi' := by
    rw [L.cocycle_mul j i i' x hj hi hi', L.cocycle_mul j j' i' x hj hj' hi']

/-- The local matrix of the identity morphism is the transition cocycle. -/
@[simp] theorem id_map (L : HolomorphicLineBundle E M) (j i : L.ι) (x : M) :
    (id L).map j i x = L.cocycle j i x := rfl

/-- Multiplication by a global holomorphic section `s` of `L₂`, as a morphism `L₁ ⟶ L₁ ⊗ L₂`. -/
def mulSectionHom (L₁ L₂ : HolomorphicLineBundle E M) (s : HolomorphicSection L₂) :
    HolomorphicLineBundleHom L₁ (L₁.tensor L₂) where
  map p i x := L₁.cocycle p.1 i x * s.eval p.2 x
  holomorphic p i := by
    have h1 : (L₁.cover p.1 ⊓ L₂.cover p.2) ⊓ L₁.cover i ≤ L₁.cover p.1 ⊓ L₁.cover i :=
      fun _ hx ↦ ⟨hx.1.1, hx.2⟩
    have h2 : (L₁.cover p.1 ⊓ L₂.cover p.2) ⊓ L₁.cover i ≤ L₂.cover p.2 := fun _ hx ↦ hx.1.2
    have hfun : (fun x : ((L₁.tensor L₂).cover p ⊓ L₁.cover i : Opens M) ↦
        L₁.cocycle p.1 i x.1 * s.eval p.2 x.1) =
        fun x ↦ L₁.cocycle p.1 i (Opens.inclusion h1 x).1 * s.sec p.2 (Opens.inclusion h2 x) :=
      funext fun x ↦ by rw [s.eval_of_mem p.2 x.2.1.2]
    rw [hfun]
    exact ((L₁.holomorphic_cocycle p.1 i).comp (contMDiff_inclusion h1)).mul
      ((s.holomorphic p.2).comp (contMDiff_inclusion h2))
  compat p p' i i' x hp hp' hi hi' := by
    rw [s.eval_of_mem p.2 hp.2, s.eval_of_mem p'.2 hp'.2, s.compat p.2 p'.2 x hp.2 hp'.2]
    have hm : L₁.cocycle p.1 i x * L₁.cocycle i i' x =
        L₁.cocycle p.1 p'.1 x * L₁.cocycle p'.1 i' x :=
      (L₁.cocycle_mul p.1 i i' x hp.1 hi hi').trans
        (L₁.cocycle_mul p.1 p'.1 i' x hp.1 hp'.1 hi').symm
    calc L₁.cocycle p.1 i x * (L₂.cocycle p.2 p'.2 x * s.sec p'.2 ⟨x, hp'.2⟩) *
            L₁.cocycle i i' x
        = (L₁.cocycle p.1 i x * L₁.cocycle i i' x) *
            (L₂.cocycle p.2 p'.2 x * s.sec p'.2 ⟨x, hp'.2⟩) := by ring
      _ = L₁.cocycle p.1 p'.1 x * L₂.cocycle p.2 p'.2 x *
            (L₁.cocycle p'.1 i' x * s.sec p'.2 ⟨x, hp'.2⟩) := by rw [hm]; ring

/-- Local matrix of multiplication by a global section of `L₂`. -/
@[simp] theorem mulSectionHom_map (L₁ L₂ : HolomorphicLineBundle E M) (s : HolomorphicSection L₂)
    (p : L₁.ι × L₂.ι) (i : L₁.ι) (x : M) :
    (mulSectionHom L₁ L₂ s).map p i x = L₁.cocycle p.1 i x * s.eval p.2 x := rfl

/-- Multiplication by a global holomorphic section `s` of `L^{⊗ m}`, as `L ⟶ L^{⊗ (m + 1)}`. -/
def mulNpowSectionHom (L : HolomorphicLineBundle E M) (m : ℕ)
    (s : HolomorphicSection (L.npow m)) : HolomorphicLineBundleHom L (L.npow (m + 1)) where
  map j i x := L.cocycle j i x * s.eval j x
  holomorphic j i := by
    have hfun : (fun x : ((L.npow (m + 1)).cover j ⊓ L.cover i : Opens M) ↦
        L.cocycle j i x.1 * s.eval j x.1) =
        fun x ↦ L.cocycle j i x.1 * s.sec j (Opens.inclusion inf_le_left x) :=
      funext fun x ↦ by rw [s.eval_of_mem j x.2.1]
    rw [hfun]
    exact (L.holomorphic_cocycle j i).mul ((s.holomorphic j).comp (contMDiff_inclusion inf_le_left))
  compat j j' i i' x hj hj' hi hi' := by
    rw [s.eval_of_mem j hj, s.eval_of_mem j' hj', s.compat j j' x hj hj']
    have hm : L.cocycle j i x * L.cocycle i i' x = L.cocycle j j' x * L.cocycle j' i' x :=
      (L.cocycle_mul j i i' x hj hi hi').trans (L.cocycle_mul j j' i' x hj hj' hi').symm
    calc L.cocycle j i x * (L.cocycle j j' x ^ m * s.sec j' ⟨x, hj'⟩) * L.cocycle i i' x
        = (L.cocycle j i x * L.cocycle i i' x) * (L.cocycle j j' x ^ m * s.sec j' ⟨x, hj'⟩) := by
          ring
      _ = L.cocycle j j' x ^ (m + 1) * (L.cocycle j' i' x * s.sec j' ⟨x, hj'⟩) := by
          rw [hm, pow_succ']; ring

/-- Local matrix of multiplication by a global section of `L^{⊗ m}`. -/
@[simp] theorem mulNpowSectionHom_map (L : HolomorphicLineBundle E M) (m : ℕ)
    (s : HolomorphicSection (L.npow m)) (j i : L.ι) (x : M) :
    (mulNpowSectionHom L m s).map j i x = L.cocycle j i x * s.eval j x := rfl

end HolomorphicLineBundleHom

end LineBundles

/-! ### 2. Smooth `L`-valued `(p, q)`-forms and the twisted Dolbeault complex -/

section BundleForms

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Multiplying a smooth `(p, q)`-form on an open set `U` by a smooth function `g : U → ℂ`
as a `(p, q)`-form, using the paired wedge with the `0`-form of `g`. -/
def smulSmoothTypeForm {U : Opens M} {p q : ℕ}
    (g : U → ℂ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    (ofComplexManifold E U).typeForms (F := ℂ) p q :=
  let g0 : SmoothForm 𝓘(ℝ, E) U ℂ 0 :=
    ⟨RoughForm.ofFunction 𝓘(ℝ, E) g, (isSmoothForm_ofFunction_iff.mpr hg).mem_smoothBundleForms⟩
  ⟨SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) φ.1 g0,
    ((ofComplexManifold E U).mem_typeForms p q _).mpr <|
      (((ofComplexManifold E U).mem_typeForms p q _).mp φ.2).wedgeWith
        (fun c a b ↦ mul_assoc c a b) (fun c a b ↦ mul_left_comm a c b)
        (SmoothForm.isOfType_zero_zero g0 (ofComplexManifold E U))⟩

/-- Pointwise evaluation of `smulSmoothTypeForm`. -/
@[simp]
theorem smulSmoothTypeForm_apply {U : Opens M} {p q : ℕ}
    (g : U → ℂ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U) (v : Fin (p + q) → E) :
    (smulSmoothTypeForm g hg φ).1.1 x v = g x * φ.1.1 x v := by
  let g0 : SmoothForm 𝓘(ℝ, E) U ℂ 0 :=
    ⟨RoughForm.ofFunction 𝓘(ℝ, E) g, (isSmoothForm_ofFunction_iff.mpr hg).mem_smoothBundleForms⟩
  refine (SmoothForm.wedgeWith_apply_zero_right
    ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) φ.1 g0 x v).trans ?_
  change φ.1.1 x v * RoughForm.ofFunction 𝓘(ℝ, E) g x 0 = g x * φ.1.1 x v
  rw [RoughForm.ofFunction_apply, mul_comm]

/-- `∂bar` commutes with multiplication by a holomorphic function on `(p, q)`-forms. -/
theorem delBar_smulSmoothTypeForm_holomorphic {U : Opens M} {p q : ℕ}
    (g : U → ℂ) (hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ g)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U) (v : Fin (p + (q + 1)) → E) :
    ((ofComplexManifold E U).delBarType p q
      (smulSmoothTypeForm g (by
        simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ) φ)).1.1 x v =
      g x * ((ofComplexManifold E U).delBarType p q φ).1.1 x v := by
  have hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g := by
    simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ
  let g0 : SmoothForm 𝓘(ℝ, E) U ℂ 0 :=
    ⟨RoughForm.ofFunction 𝓘(ℝ, E) g, (isSmoothForm_ofFunction_iff.mpr hgR).mem_smoothBundleForms⟩
  let μ := (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ
  have hμ₁ : ∀ (c : ℂ) a b, μ (c • a) b = c • μ a b := fun c a b ↦ mul_assoc c a b
  have hμ₂ : ∀ (c : ℂ) a b, μ a (c • b) = c • μ a b := fun c a b ↦ mul_left_comm a c b
  have hg0 : (ofComplexManifold E U).delBar g0 = 0 :=
    (delBar_ofComplexManifold_eq_zero_iff g0).mpr <| by
      simpa only [g0, RoughForm.ofFunction_apply] using hg.mdifferentiable (by simp)
  have hφ : φ.1.IsOfType (ofComplexManifold E U) p q :=
    ((ofComplexManifold E U).mem_typeForms p q _).mp φ.2
  have hg0T : g0.IsOfType (ofComplexManifold E U) 0 0 :=
    SmoothForm.isOfType_zero_zero g0 (ofComplexManifold E U)
  have hprod : (SmoothForm.wedgeWith μ φ.1 g0).IsOfType (ofComplexManifold E U) p q := by
    simpa using hφ.wedgeWith hμ₁ hμ₂ hg0T
  have hleib : (ofComplexManifold E U).delBar (SmoothForm.wedgeWith μ φ.1 g0) =
      SmoothForm.wedgeWith μ ((ofComplexManifold E U).delBar φ.1) g0 := by
    rw [hprod.delBar_eq, SmoothForm.mextDerivₗ_wedgeWith]
    simp only [map_add, LinearMap.map_smul_of_tower, (ofComplexManifold E U).typeProjection_cast]
    have hL := hg0T.typeProjection_wedgeWith_left hμ₁ hμ₂ (p := p) (q := q + 1) (by omega)
      (mextDerivₗ 𝓘(ℝ, E) (p + q) φ.1)
    have hR := hφ.typeProjection_wedgeWith_right hμ₁ hμ₂ (p' := 0) (q' := 1) rfl
      (mextDerivₗ 𝓘(ℝ, E) 0 g0)
    simp only [Nat.add_zero] at hL hR
    rw [hL, hR, ← hφ.delBar_eq, ← hg0T.delBar_eq, hg0, map_zero, map_zero, smul_zero]
    refine (add_zero _).trans ?_
    ext y v'
    exact SmoothForm.cast_apply _ _ y v'
  simp only [coe_delBarType, smulSmoothTypeForm]
  change ((ofComplexManifold E U).delBar (SmoothForm.wedgeWith μ φ.1 g0)).1 x v =
    g x * ((ofComplexManifold E U).delBar φ.1).1 x v
  rw [hleib]
  refine (SmoothForm.wedgeWith_apply_zero_right μ ((ofComplexManifold E U).delBar φ.1) g0 x v).trans
    ?_
  change ((ofComplexManifold E U).delBar φ.1).1 x v * RoughForm.ofFunction 𝓘(ℝ, E) g x 0 =
    g x * ((ofComplexManifold E U).delBar φ.1).1 x v
  rw [RoughForm.ofFunction_apply, mul_comm]

/-- Restrict a smooth type-`(p, q)` form along an inclusion of open subsets `U ≤ V`. -/
def restrictTypeForm {U V : Opens M} (h : U ≤ V) {p q : ℕ}
    (φ : (ofComplexManifold E V).typeForms (F := ℂ) p q) :
    (ofComplexManifold E U).typeForms (F := ℂ) p q :=
  ⟨SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) φ.1,
    ((ofComplexManifold E U).mem_typeForms p q _).mpr <|
      (((ofComplexManifold E V).mem_typeForms p q _).mp φ.2).mpullback
        (contMDiff_inclusion h)
        (isPseudoholomorphic_ofComplexManifold_iff.mpr
          ((contMDiff_inclusion (I := 𝓘(ℂ, E)) (n := ∞) h).mdifferentiable (by simp)))⟩

/-- Pointwise evaluation of a restricted type-`(p, q)` form. -/
@[simp]
theorem restrictTypeForm_apply {U V : Opens M} (h : U ≤ V) {p q : ℕ}
    (φ : (ofComplexManifold E V).typeForms (F := ℂ) p q) (x : U) (v : Fin (p + q) → E) :
    (restrictTypeForm h φ).1.1 x v = φ.1.1 (Opens.inclusion h x) v := by
  simp only [restrictTypeForm, SmoothForm.coe_mpullback]
  exact congrFun (congrArg DFunLike.coe (mpullback_inclusion_apply h φ.1.1 x)) v

/-- Restriction of type-`(p, q)` forms commutes with `∂bar`. -/
theorem delBar_restrictTypeForm {U V : Opens M} (h : U ≤ V) {p q : ℕ}
    (φ : (ofComplexManifold E V).typeForms (F := ℂ) p q) :
    (ofComplexManifold E U).delBarType p q (restrictTypeForm h φ) =
      restrictTypeForm h ((ofComplexManifold E V).delBarType p q φ) := by
  apply Subtype.ext
  simp only [coe_delBarType, restrictTypeForm]
  exact ((ofComplexManifold E U).mpullback_delBar (contMDiff_inclusion h)
    (isPseudoholomorphic_ofComplexManifold_iff.mpr
      ((contMDiff_inclusion (I := 𝓘(ℂ, E)) (n := ∞) h).mdifferentiable (by simp))) φ.1).symm

/-- The `ℂ`-submodule of smooth `L`-valued `(p, q)`-forms on an open subset `W` of `M`,
defined as compatible tuples of smooth scalar `(p, q)`-forms on `W ⊓ L.cover i`. -/
def bundleDolbeaultForms (L : HolomorphicLineBundle E M) (W : Opens M) (p q : ℕ) :
    Submodule ℂ (∀ i : L.ι, (ofComplexManifold E (W ⊓ L.cover i : Opens M)).typeForms (F := ℂ) p q)
    where
  carrier := {α | ∀ (i j : L.ι) (x : M) (hxW : x ∈ W) (hi : x ∈ L.cover i) (hj : x ∈ L.cover j)
    (v : Fin (p + q) → E),
    (α i).1.1 ⟨x, hxW, hi⟩ v = L.cocycle i j x * (α j).1.1 ⟨x, hxW, hj⟩ v}
  zero_mem' _ _ _ _ _ _ _ := (mul_zero _).symm
  add_mem' ha hb i j x hxW hi hj v :=
    (congrArg₂ (· + ·) (ha i j x hxW hi hj v) (hb i j x hxW hi hj v)).trans (mul_add _ _ _).symm
  smul_mem' c _ ha i j x hxW hi hj v := by
    have h1 := congrArg (c * ·) (ha i j x hxW hi hj v)
    exact h1.trans (mul_left_comm _ _ _)

/-- Smooth `L`-valued `(p, q)`-forms on an open subset `W` of `M`. -/
abbrev BundleDolbeaultForm (L : HolomorphicLineBundle E M) (W : Opens M) (p q : ℕ) : Type :=
  bundleDolbeaultForms L W p q

namespace BundleDolbeaultForm

variable {L : HolomorphicLineBundle E M} {W : Opens M} {p q : ℕ}

/-- Local scalar `(p, q)`-form on `W ⊓ L.cover i`. -/
abbrev localForm (α : BundleDolbeaultForm L W p q) (i : L.ι) :
    (ofComplexManifold E (W ⊓ L.cover i : Opens M)).typeForms (F := ℂ) p q := α.1 i

/-- Cocycle compatibility on overlaps: `α_i = g_{ij} · α_j`. -/
theorem compat (α : BundleDolbeaultForm L W p q) (i j : L.ι) (x : M)
    (hxW : x ∈ W) (hi : x ∈ L.cover i) (hj : x ∈ L.cover j) (v : Fin (p + q) → E) :
    (α.localForm i).1.1 ⟨x, hxW, hi⟩ v = L.cocycle i j x * (α.localForm j).1.1 ⟨x, hxW, hj⟩ v :=
  α.2 i j x hxW hi hj v

/-- Pointwise extensionality for smooth `L`-valued `(p, q)`-forms. -/
@[ext]
theorem ext {α β : BundleDolbeaultForm L W p q}
    (h : ∀ (i : L.ι) (x : (W ⊓ L.cover i : Opens M)) (v : Fin (p + q) → E),
      (α.localForm i).1.1 x v = (β.localForm i).1.1 x v) : α = β :=
  Subtype.ext <| funext fun i ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦
    ContinuousAlternatingMap.ext (h i x)

/-- Restriction of a smooth `L`-valued `(p, q)`-form from `W` to a smaller open `V ≤ W`. -/
def restrict {V W : Opens M} (h : V ≤ W) (p q : ℕ) :
    BundleDolbeaultForm L W p q →ₗ[ℂ] BundleDolbeaultForm L V p q where
  toFun α :=
    ⟨fun i ↦ restrictTypeForm (inf_le_inf_right (L.cover i) h) (α.localForm i),
      fun i j x hxV hi hj v ↦ by
        rw [restrictTypeForm_apply, restrictTypeForm_apply]
        exact α.compat i j x (h hxV) hi hj v⟩
  map_add' α β := by
    ext i x v
    exact (restrictTypeForm_apply (inf_le_inf_right (L.cover i) h) ((α + β).localForm i) x v).trans
      (congrArg₂ (· + ·)
        (restrictTypeForm_apply (inf_le_inf_right (L.cover i) h) (α.localForm i) x v).symm
        (restrictTypeForm_apply (inf_le_inf_right (L.cover i) h) (β.localForm i) x v).symm)
  map_smul' c α := by
    ext i x v
    exact (restrictTypeForm_apply (inf_le_inf_right (L.cover i) h) ((c • α).localForm i) x v).trans
      (congrArg (c * ·)
        (restrictTypeForm_apply (inf_le_inf_right (L.cover i) h) (α.localForm i) x v).symm)

/-- Pointwise evaluation of a restricted bundle form. -/
@[simp]
theorem restrict_apply {V W : Opens M} (h : V ≤ W) (α : BundleDolbeaultForm L W p q)
    (i : L.ι) (x : (V ⊓ L.cover i : Opens M)) (v : Fin (p + q) → E) :
    ((restrict h p q α).localForm i).1.1 x v = (α.localForm i).1.1 ⟨x.1, h x.2.1, x.2.2⟩ v :=
  restrictTypeForm_apply (inf_le_inf_right (L.cover i) h) (α.localForm i) x v

/-- Restricting along the reflexive inclusion is the identity. -/
@[simp] theorem restrict_refl (α : BundleDolbeaultForm L W p q) : restrict (le_refl W) p q α = α :=
  by ext i x v; rw [restrict_apply]

/-- Restriction of bundle forms is functorial under nested inclusions. -/
@[simp] theorem restrict_comp {U V W : Opens M} (hUV : U ≤ V) (hVW : V ≤ W)
    (α : BundleDolbeaultForm L W p q) :
    restrict hUV p q (restrict hVW p q α) = restrict (hUV.trans hVW) p q α := by
  ext i x v; rw [restrict_apply, restrict_apply, restrict_apply]

/-- The twisted Dolbeault differential `∂̄_L : A^{p,q}(W, L) →ₗ[ℂ] A^{p,q+1}(W, L)`. -/
def delBarBundle (L : HolomorphicLineBundle E M) (W : Opens M) (p q : ℕ) :
    BundleDolbeaultForm L W p q →ₗ[ℂ] BundleDolbeaultForm L W p (q + 1) where
  toFun α :=
    ⟨fun i ↦ (ofComplexManifold E _).delBarType p q (α.localForm i),
      fun i j x hxW hi hj v ↦ by
        let O : Opens M := W ⊓ (L.cover i ⊓ L.cover j)
        have hOi : O ≤ W ⊓ L.cover i := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
        have hOj : O ≤ W ⊓ L.cover j := fun _ hx ↦ ⟨hx.1, hx.2.2⟩
        let g : O → ℂ := fun y ↦ L.cocycle i j y.1
        have hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ g :=
          (L.holomorphic_cocycle i j).comp (contMDiff_inclusion inf_le_right)
        have hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g := by
          simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ
        have heq : restrictTypeForm hOi (α.localForm i) =
            smulSmoothTypeForm g hgR (restrictTypeForm hOj (α.localForm j)) := by
          apply Subtype.ext; apply Subtype.ext
          funext y; apply ContinuousAlternatingMap.ext; intro (w : Fin (p + q) → E)
          rw [restrictTypeForm_apply, smulSmoothTypeForm_apply, restrictTypeForm_apply]
          exact α.compat i j y.1 y.2.1 y.2.2.1 y.2.2.2 w
        have hdel := congrArg (fun β ↦ ((ofComplexManifold E O).delBarType p q β).1.1
          ⟨x, hxW, hi, hj⟩ v) heq
        rw [delBar_restrictTypeForm hOi, restrictTypeForm_apply] at hdel
        refine hdel.trans ?_
        rw [delBar_smulSmoothTypeForm_holomorphic g hg (restrictTypeForm hOj (α.localForm j))]
        have hdelj := congrArg (fun β ↦ β.1.1 ⟨x, hxW, hi, hj⟩ v)
          (delBar_restrictTypeForm hOj (α.localForm j))
        rw [restrictTypeForm_apply] at hdelj
        exact congrArg (L.cocycle i j x * ·) hdelj⟩
  map_add' α β := by
    ext i x v
    exact congrArg (fun γ ↦ γ.1.1 x v)
      (map_add ((ofComplexManifold E _).delBarType p q) (α.localForm i) (β.localForm i))
  map_smul' c α := by
    ext i x v
    exact congrArg (fun γ ↦ γ.1.1 x v)
      (map_smul ((ofComplexManifold E _).delBarType p q) c (α.localForm i))

/-- Local representative of `delBarBundle L W p q α`. -/
@[simp] theorem delBarBundle_localForm (L : HolomorphicLineBundle E M) (W : Opens M) (p q : ℕ)
    (α : BundleDolbeaultForm L W p q) (i : L.ι) :
    (delBarBundle L W p q α).localForm i =
      (ofComplexManifold E _).delBarType p q (α.localForm i) := rfl

/-- `∂̄_L ∘ ∂̄_L = 0` on smooth `L`-valued `(p, q)`-forms. -/
@[simp] theorem delBarBundle_delBarBundle (L : HolomorphicLineBundle E M) (W : Opens M) (p q : ℕ)
    (α : BundleDolbeaultForm L W p q) :
    delBarBundle L W p (q + 1) (delBarBundle L W p q α) = 0 := by
  ext i x v
  simp only [delBarBundle_localForm, coe_delBarType, delBar_delBar_ofComplexManifold]
  rfl

/-- Restriction of `L`-valued forms commutes with `∂̄_L`. -/
theorem restrict_delBarBundle {V W : Opens M} (h : V ≤ W) (p q : ℕ)
    (α : BundleDolbeaultForm L W p q) :
    restrict h p (q + 1) (delBarBundle L W p q α) =
      delBarBundle L V p q (restrict h p q α) := by
  ext i x v
  exact (congrArg (fun β ↦ β.1.1 x v)
    (delBar_restrictTypeForm (inf_le_inf_right (L.cover i) h) (α.localForm i))).symm

/-- Functorial action of a holomorphic line bundle morphism `φ : L₁ ⟶ L₂` on smooth
`(p, q)`-forms over an open `W`. -/
def mapHom {L₁ L₂ : HolomorphicLineBundle E M} (φ : HolomorphicLineBundleHom L₁ L₂)
    (W : Opens M) (p q : ℕ) :
    BundleDolbeaultForm L₁ W p q →ₗ[ℂ] BundleDolbeaultForm L₂ W p q where
  toFun α :=
    ⟨fun j ↦
      let raw : RoughForm 𝓘(ℝ, E) (W ⊓ L₂.cover j : Opens M) ℂ (p + q) := fun x ↦
        let i := Classical.choose (L₁.exists_mem_cover x.1)
        φ.map j i x.1 •
          (α.localForm i).1.1 ⟨x.1, x.2.1, Classical.choose_spec (L₁.exists_mem_cover x.1)⟩
      have hraw_eq : ∀ (i : L₁.ι) (x : (W ⊓ L₂.cover j : Opens M)) (hi : x.1 ∈ L₁.cover i),
          raw x = φ.map j i x.1 • (α.localForm i).1.1 ⟨x.1, x.2.1, hi⟩ := by
        intro i x hi
        set i₀ := Classical.choose (L₁.exists_mem_cover x.1)
        have hi₀ : x.1 ∈ L₁.cover i₀ := Classical.choose_spec (L₁.exists_mem_cover x.1)
        apply ContinuousAlternatingMap.ext; intro v
        change φ.map j i₀ x.1 * (α.localForm i₀).1.1 ⟨x.1, x.2.1, hi₀⟩ v =
          φ.map j i x.1 * (α.localForm i).1.1 ⟨x.1, x.2.1, hi⟩ v
        rw [α.compat i₀ i x.1 x.2.1 hi₀ hi v, ← mul_assoc,
          φ.compat j j i₀ i x.1 x.2.2 x.2.2 hi₀ hi, L₂.cocycle_self j x.1 x.2.2, one_mul]
      have hsmooth : IsSmoothForm 𝓘(ℝ, E) ∞ raw := by
        rw [isSmoothForm_def]; intro x
        obtain ⟨i, hi⟩ := L₁.exists_mem_cover x.1
        let O : Opens M := (W ⊓ L₂.cover j) ⊓ L₁.cover i
        have hO : O ≤ W ⊓ L₂.cover j := inf_le_left
        have hO1 : O ≤ W ⊓ L₁.cover i := fun _ hx ↦ ⟨hx.1.1, hx.2⟩
        have hO2 : O ≤ L₂.cover j ⊓ L₁.cover i := fun _ hx ↦ ⟨hx.1.2, hx.2⟩
        let g : O → ℂ := (fun y : (L₂.cover j ⊓ L₁.cover i : Opens M) ↦ φ.map j i y.1) ∘
          Opens.inclusion hO2
        have hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g := by
          simpa only [modelWithCornersSelf_restrictScalars] using
            ((φ.holomorphic j i).comp (contMDiff_inclusion hO2)).restrictScalars ℝ
        let loc := smulSmoothTypeForm g hgR (restrictTypeForm hO1 (α.localForm i))
        have hpb : mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Opens.inclusion hO) raw = loc.1.1 := by
          funext y; apply ContinuousAlternatingMap.ext; intro (v : Fin (p + q) → E)
          have h1 := congrFun (congrArg DFunLike.coe (mpullback_inclusion_apply hO raw y)) v
          have h2 := congrFun (congrArg DFunLike.coe (hraw_eq i (Opens.inclusion hO y) y.2.2)) v
          have h3 : (loc.1.1 y) v = g y * (α.localForm i).1.1 ⟨y.1, y.2.1.1, y.2.2⟩ v := by
            rw [smulSmoothTypeForm_apply, restrictTypeForm_apply]
          exact (h1.trans h2).trans h3.symm
        exact (contMDiffAt_mpullback_inclusion_iff hO raw ⟨x.1, x.2, hi⟩).mp
          (hpb ▸ loc.1.isSmoothForm.contMDiff ⟨x.1, x.2, hi⟩)
      ⟨⟨raw, hsmooth.mem_smoothBundleForms⟩,
        ((ofComplexManifold E _).mem_typeForms p q _).mpr <|
          SmoothForm.isOfType_iff_forall.mpr ⟨rfl, fun x ↦ by
            obtain ⟨i, hi⟩ := L₁.exists_mem_cover x.1
            change (raw x).IsOfType ((ofComplexManifold E _).toEndomorphism x) p q
            rw [hraw_eq i x hi]
            have hti := (((ofComplexManifold E _).mem_typeForms p q _).mp
              (α.localForm i).2).apply ⟨x.1, x.2.1, hi⟩
            rw [toEndomorphism_ofComplexManifold] at hti ⊢
            exact hti.smul (φ.map j i x.1)⟩⟩,
      fun j j' x hxW hj hj' v ↦ by
        set i₁ := Classical.choose (L₁.exists_mem_cover x)
        have hi₁ : x ∈ L₁.cover i₁ := Classical.choose_spec (L₁.exists_mem_cover x)
        change φ.map j i₁ x * (α.localForm i₁).1.1 ⟨x, hxW, hi₁⟩ v =
          L₂.cocycle j j' x * (φ.map j' i₁ x * (α.localForm i₁).1.1 ⟨x, hxW, hi₁⟩ v)
        have hc := φ.compat j j' i₁ i₁ x hj hj' hi₁ hi₁
        rw [L₁.cocycle_self i₁ x hi₁, mul_one] at hc
        rw [hc, mul_assoc]⟩
  map_add' α β := by
    ext j x v
    set i := Classical.choose (L₁.exists_mem_cover x.1)
    change φ.map j i x.1 * (_ + _) = φ.map j i x.1 * _ + φ.map j i x.1 * _; exact mul_add _ _ _
  map_smul' c α := by
    ext j x v
    set i := Classical.choose (L₁.exists_mem_cover x.1)
    change φ.map j i x.1 * (c * _) = c * (φ.map j i x.1 * _); ring

/-- Pointwise evaluation of `mapHom φ` on any trivializing open `L₁.cover i` containing `x`. -/
theorem mapHom_apply_of_mem {L₁ L₂ : HolomorphicLineBundle E M}
    (φ : HolomorphicLineBundleHom L₁ L₂) (W : Opens M) (p q : ℕ)
    (α : BundleDolbeaultForm L₁ W p q) (j : L₂.ι) (i : L₁.ι)
    (x : (W ⊓ L₂.cover j : Opens M)) (hi : x.1 ∈ L₁.cover i) (v : Fin (p + q) → E) :
    ((mapHom φ W p q α).localForm j).1.1 x v =
      φ.map j i x.1 * (α.localForm i).1.1 ⟨x.1, x.2.1, hi⟩ v := by
  set i₀ := Classical.choose (L₁.exists_mem_cover x.1)
  have hi₀ : x.1 ∈ L₁.cover i₀ := Classical.choose_spec (L₁.exists_mem_cover x.1)
  change φ.map j i₀ x.1 * (α.localForm i₀).1.1 ⟨x.1, x.2.1, hi₀⟩ v =
    φ.map j i x.1 * (α.localForm i).1.1 ⟨x.1, x.2.1, hi⟩ v
  rw [α.compat i₀ i x.1 x.2.1 hi₀ hi v, ← mul_assoc,
    φ.compat j j i₀ i x.1 x.2.2 x.2.2 hi₀ hi, L₂.cocycle_self j x.1 x.2.2, one_mul]

/-- `mapHom φ` commutes with restriction to smaller open subsets. -/
theorem restrict_mapHom {L₁ L₂ : HolomorphicLineBundle E M}
    (φ : HolomorphicLineBundleHom L₁ L₂) {V W : Opens M} (h : V ≤ W) (p q : ℕ)
    (α : BundleDolbeaultForm L₁ W p q) :
    restrict h p q (mapHom φ W p q α) = mapHom φ V p q (restrict h p q α) := by
  ext j x v
  obtain ⟨i, hi⟩ := L₁.exists_mem_cover x.1
  rw [restrict_apply, mapHom_apply_of_mem φ W p q α j i ⟨x.1, h x.2.1, x.2.2⟩ hi v,
    mapHom_apply_of_mem φ V p q _ j i x hi v, restrict_apply]

/-- `mapHom φ` commutes with the twisted Dolbeault differential `∂̄_L`. -/
theorem delBarBundle_mapHom {L₁ L₂ : HolomorphicLineBundle E M}
    (φ : HolomorphicLineBundleHom L₁ L₂) (W : Opens M) (p q : ℕ)
    (α : BundleDolbeaultForm L₁ W p q) :
    delBarBundle L₂ W p q (mapHom φ W p q α) =
      mapHom φ W p (q + 1) (delBarBundle L₁ W p q α) := by
  ext j x v
  obtain ⟨i, hi⟩ := L₁.exists_mem_cover x.1
  rw [delBarBundle_localForm, mapHom_apply_of_mem φ W p (q + 1) _ j i x hi v,
    delBarBundle_localForm]
  let O : Opens M := W ⊓ (L₂.cover j ⊓ L₁.cover i)
  have hO2 : O ≤ W ⊓ L₂.cover j := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  have hO1 : O ≤ W ⊓ L₁.cover i := fun _ hx ↦ ⟨hx.1, hx.2.2⟩
  let g : O → ℂ := fun y ↦ φ.map j i y.1
  have hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ g :=
    (φ.holomorphic j i).comp (contMDiff_inclusion inf_le_right)
  have hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g := by
    simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ
  have heq : restrictTypeForm hO2 ((mapHom φ W p q α).localForm j) =
      smulSmoothTypeForm g hgR (restrictTypeForm hO1 (α.localForm i)) := by
    apply Subtype.ext; apply Subtype.ext
    funext y; apply ContinuousAlternatingMap.ext; intro (w : Fin (p + q) → E)
    rw [restrictTypeForm_apply, smulSmoothTypeForm_apply, restrictTypeForm_apply]
    exact mapHom_apply_of_mem φ W p q α j i ⟨y.1, y.2.1, y.2.2.1⟩ y.2.2.2 w
  have hdel := congrArg (fun β ↦ ((ofComplexManifold E O).delBarType p q β).1.1
    ⟨x.1, x.2.1, x.2.2, hi⟩ v) heq
  rw [delBar_restrictTypeForm hO2] at hdel
  have hdel2 := (restrictTypeForm_apply hO2 _ ⟨x.1, x.2.1, x.2.2, hi⟩ v).symm.trans hdel
  refine hdel2.trans ?_
  rw [delBar_smulSmoothTypeForm_holomorphic g hg (restrictTypeForm hO1 (α.localForm i))]
  have hdeli := congrArg (fun β ↦ β.1.1 ⟨x.1, x.2.1, x.2.2, hi⟩ v)
    (delBar_restrictTypeForm hO1 (α.localForm i))
  rw [restrictTypeForm_apply] at hdeli
  exact congrArg (φ.map j i x.1 * ·) hdeli

end BundleDolbeaultForm

/-- The global Dolbeault cochain complex of smooth `L`-valued `(p, •)`-forms in `ModuleCat ℂ`. -/
def dolbeaultBundleComplex (L : HolomorphicLineBundle E M) (p : ℕ) :
    CochainComplex (ModuleCat.{0} ℂ) ℕ :=
  CochainComplex.of
    (fun q ↦ ModuleCat.of ℂ (BundleDolbeaultForm L ⊤ p q))
    (fun q ↦ ModuleCat.ofHom (BundleDolbeaultForm.delBarBundle L ⊤ p q))
    (fun q ↦ ModuleCat.hom_ext <| LinearMap.ext fun α ↦
      BundleDolbeaultForm.delBarBundle_delBarBundle L ⊤ p q α)

/-- The Dolbeault cohomology `H^{p, q}(M, L)` of a holomorphic line bundle `L`, defined as the
degree-`q` homology of `dolbeaultBundleComplex L p`. -/
abbrev dolbeaultBundleCohomology (L : HolomorphicLineBundle E M) (p q : ℕ) : Type :=
  (dolbeaultBundleComplex L p).homology q

/-- The degree-`q` object of `dolbeaultBundleComplex L p`. -/
def dolbeaultBundleComplexXIso (L : HolomorphicLineBundle E M) (p q : ℕ) :
    (dolbeaultBundleComplex L p).X q ≅ ModuleCat.of ℂ (BundleDolbeaultForm L ⊤ p q) :=
  Iso.refl _

/-- Differential of `dolbeaultBundleComplex L p` under `dolbeaultBundleComplexXIso`. -/
theorem dolbeaultBundleComplex_d (L : HolomorphicLineBundle E M) (p q : ℕ) :
    (dolbeaultBundleComplex L p).d q (q + 1) ≫ (dolbeaultBundleComplexXIso L p (q + 1)).hom =
      (dolbeaultBundleComplexXIso L p q).hom ≫
        ModuleCat.ofHom (BundleDolbeaultForm.delBarBundle L ⊤ p q) := by
  simp [dolbeaultBundleComplex, dolbeaultBundleComplexXIso, CochainComplex.of_d]

/-- Chain map on global Dolbeault complexes induced by a holomorphic line bundle morphism. -/
def dolbeaultBundleComplexMap {L₁ L₂ : HolomorphicLineBundle E M}
    (φ : HolomorphicLineBundleHom L₁ L₂) (p : ℕ) :
    dolbeaultBundleComplex L₁ p ⟶ dolbeaultBundleComplex L₂ p where
  f q := ModuleCat.ofHom (BundleDolbeaultForm.mapHom φ ⊤ p q)
  comm' q q' h := by
    obtain rfl : q + 1 = q' := h
    simp only [dolbeaultBundleComplex, CochainComplex.of_d]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
    exact BundleDolbeaultForm.delBarBundle_mapHom φ ⊤ p q α

/-- The `ℂ`-linear map on Dolbeault cohomology induced by a holomorphic line bundle morphism. -/
def dolbeaultBundleCohomologyMap {L₁ L₂ : HolomorphicLineBundle E M}
    (φ : HolomorphicLineBundleHom L₁ L₂) (p q : ℕ) :
    dolbeaultBundleCohomology L₁ p q →ₗ[ℂ] dolbeaultBundleCohomology L₂ p q :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map
    (dolbeaultBundleComplexMap φ p)).hom

end BundleForms

section TrivialComparison

/-- The canonical embedding `M → (⊤ ⊓ ⊤ : Opens M)` for trivial-bundle identifications. -/
def trivialTopInv (M : Type) [TopologicalSpace M] :
    M → (⊤ ⊓ (⊤ : Opens M) : Opens M) :=
  fun x ↦ ⟨x, trivial, trivial⟩

/-- The canonical embedding `trivialTopInv M` is smooth. -/
theorem contMDiff_trivialTopInv (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (trivialTopInv M) := by
  rw [← ContMDiff.subtypeVal_comp_iff]; exact contMDiff_id

/-- The canonical embedding `trivialTopInv M` is pseudoholomorphic. -/
theorem isPseudoholomorphic_trivialTopInv (E M : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    IsPseudoholomorphic (ofComplexManifold E M)
      (ofComplexManifold E (⊤ ⊓ (⊤ : Opens M) : Opens M)) (trivialTopInv M) :=
  isPseudoholomorphic_ofComplexManifold_iff.mpr <| by
    have h : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (trivialTopInv M) := by
      rw [← ContMDiff.subtypeVal_comp_iff]; exact contMDiff_id
    exact h.mdifferentiable (by simp)

/-- For the trivial line bundle, smooth `L`-valued `(p, q)`-forms on `⊤` are canonically
equivalent to global `(p, q)`-forms on `M`. -/
def bundleDolbeaultFormTrivialEquiv (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] (p q : ℕ) :
    BundleDolbeaultForm (HolomorphicLineBundle.trivial E M) ⊤ p q ≃ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) p q :=
  let e : (⊤ ⊓ (⊤ : Opens M) : Opens M) → M := Subtype.val
  have he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e := contMDiff_subtype_val
  have heInv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (trivialTopInv M) := contMDiff_trivialTopInv E M
  have hJ : IsPseudoholomorphic (ofComplexManifold E (⊤ ⊓ (⊤ : Opens M) : Opens M))
      (ofComplexManifold E M) e :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr
      ((contMDiff_subtype_val (I := 𝓘(ℂ, E)) (n := ∞)).mdifferentiable (by simp))
  have hJInv := isPseudoholomorphic_trivialTopInv E M
  { toFun := fun α ↦
      ⟨SmoothForm.mpullback (trivialTopInv M) heInv (α.localForm PUnit.unit).1,
        ((ofComplexManifold E M).mem_typeForms p q _).mpr <|
          (((ofComplexManifold E _).mem_typeForms p q _).mp
            (α.localForm PUnit.unit).2).mpullback heInv hJInv⟩
    invFun := fun α ↦
      ⟨fun _ ↦ ⟨SmoothForm.mpullback e he α.1,
          ((ofComplexManifold E _).mem_typeForms p q _).mpr <|
            (((ofComplexManifold E M).mem_typeForms p q _).mp α.2).mpullback he hJ⟩,
        fun i j x _ _ _ v ↦ by
          cases i; cases j
          change _ = 1 * _
          rw [one_mul]⟩
    map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
    map_smul' := fun c α ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦
      ContinuousAlternatingMap.ext fun v ↦ by
        let β : SmoothForm 𝓘(ℝ, E) (⊤ ⊓ (⊤ : Opens M) : Opens M) ℂ (p + q) :=
          (α.localForm PUnit.unit).1
        have h1 : (SmoothForm.mpullback (trivialTopInv M) heInv (c • β)).1 x v =
            c * (SmoothForm.mpullback (trivialTopInv M) heInv β).1 x v := by
          rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, mpullback_apply, mpullback_apply]
          rfl
        exact h1
    left_inv := fun α ↦ by
      ext i x v
      cases i
      let β : SmoothForm 𝓘(ℝ, E) (⊤ ⊓ (⊤ : Opens M) : Opens M) ℂ (p + q) :=
        (α.localForm PUnit.unit).1
      have hcomp := LinearMap.congr_fun
        (SmoothForm.mpullback_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
          e (trivialTopInv M) he heInv) β
      have hfn : trivialTopInv M ∘ e = _root_.id := funext fun _ ↦ rfl
      have hid : SmoothForm.mpullback (trivialTopInv M ∘ e) (heInv.comp he) β =
          SmoothForm.mpullback _root_.id contMDiff_id β :=
        Subtype.ext (by rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, hfn])
      have h1 : SmoothForm.mpullback e he (SmoothForm.mpullback (trivialTopInv M) heInv β) = β :=
        hcomp.symm.trans (hid.trans
          (LinearMap.congr_fun (SmoothForm.mpullback_id (I := 𝓘(ℝ, E))) β))
      exact congrArg (fun f : SmoothForm 𝓘(ℝ, E) (⊤ ⊓ (⊤ : Opens M) : Opens M) ℂ (p + q) ↦
        f.1 x v) h1
    right_inv := fun α ↦ by
      apply Subtype.ext
      have hcomp := LinearMap.congr_fun
        (SmoothForm.mpullback_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
          (trivialTopInv M) e heInv he) α.1
      have hfn : e ∘ trivialTopInv M = _root_.id := funext fun _ ↦ rfl
      have hid : SmoothForm.mpullback (e ∘ trivialTopInv M) (he.comp heInv) α.1 =
          SmoothForm.mpullback _root_.id contMDiff_id α.1 :=
        Subtype.ext (by rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, hfn])
      exact hcomp.symm.trans (hid.trans
        (LinearMap.congr_fun (SmoothForm.mpullback_id (I := 𝓘(ℝ, E))) α.1)) }

/-- Underlying smooth form of `bundleDolbeaultFormTrivialEquiv`. -/
@[simp]
theorem bundleDolbeaultFormTrivialEquiv_coe (E M : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (p q : ℕ) (α : BundleDolbeaultForm (HolomorphicLineBundle.trivial E M) ⊤ p q) :
    (bundleDolbeaultFormTrivialEquiv E M p q α).1 =
      SmoothForm.mpullback (trivialTopInv M) (contMDiff_trivialTopInv E M)
        (α.localForm PUnit.unit).1 := rfl

/-- Naturality of `bundleDolbeaultFormTrivialEquiv` with respect to `∂bar`. -/
theorem bundleDolbeaultFormTrivialEquiv_delBar (E M : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (p q : ℕ) :
    (bundleDolbeaultFormTrivialEquiv E M p q).toModuleIso.hom ≫
        ModuleCat.ofHom ((ofComplexManifold E M).delBarType p q) =
      ModuleCat.ofHom (BundleDolbeaultForm.delBarBundle
          (HolomorphicLineBundle.trivial E M) ⊤ p q) ≫
        (bundleDolbeaultFormTrivialEquiv E M p (q + 1)).toModuleIso.hom := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro α; apply Subtype.ext
  change ((ofComplexManifold E M).delBarType p q
      (bundleDolbeaultFormTrivialEquiv E M p q α)).1 =
    (bundleDolbeaultFormTrivialEquiv E M p (q + 1)
      (BundleDolbeaultForm.delBarBundle (HolomorphicLineBundle.trivial E M) ⊤ p q α)).1
  rw [coe_delBarType, bundleDolbeaultFormTrivialEquiv_coe, bundleDolbeaultFormTrivialEquiv_coe]
  let β : SmoothForm 𝓘(ℝ, E) (⊤ ⊓ (⊤ : Opens M) : Opens M) ℂ (p + q) :=
    (α.localForm PUnit.unit).1
  have hrhs : ((BundleDolbeaultForm.delBarBundle
      (HolomorphicLineBundle.trivial E M) ⊤ p q α).localForm PUnit.unit).1 =
      (ofComplexManifold E (⊤ ⊓ (⊤ : Opens M) : Opens M)).delBar β :=
    coe_delBarType _ _ _ _
  rw [hrhs]
  exact ((ofComplexManifold E M).mpullback_delBar (contMDiff_trivialTopInv E M)
    (isPseudoholomorphic_trivialTopInv E M) β).symm

private lemma tripleIso_square_comm {C : Type*} [Category C]
    {A₁ A₂ B₁ B₂ D₁ D₂ E₁ E₂ : C}
    (e₁ : A₁ ≅ B₁) (e₁' : A₂ ≅ B₂) (e₂ : B₁ ≅ D₁) (e₂' : B₂ ≅ D₂)
    (e₃ : E₁ ≅ D₁) (e₃' : E₂ ≅ D₂)
    {dA : A₁ ⟶ A₂} {dB : B₁ ⟶ B₂} {dD : D₁ ⟶ D₂} {dE : E₁ ⟶ E₂}
    (h₁ : dA ≫ e₁'.hom = e₁.hom ≫ dB)
    (h₂ : e₂.hom ≫ dD = dB ≫ e₂'.hom)
    (h₃ : dE ≫ e₃'.hom = e₃.hom ≫ dD) :
    (e₁ ≪≫ e₂ ≪≫ e₃.symm).hom ≫ dE = dA ≫ (e₁' ≪≫ e₂' ≪≫ e₃'.symm).hom := by
  have h₃' : dE = (e₃.hom ≫ dD) ≫ e₃'.inv := (Iso.eq_comp_inv e₃').mpr h₃
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [h₃', Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc e₃.inv, Iso.inv_hom_id, Category.id_comp,
    ← Category.assoc e₂.hom, h₂, Category.assoc, ← Category.assoc e₁.hom, ← h₁]
  simp only [Category.assoc]

/-- Canonical isomorphism of cochain complexes identifying the trivial-bundle Dolbeault complex
with `TauCeti.dolbeaultComplex E M ℂ p`. -/
def dolbeaultBundleComplexTrivialIso (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] (p : ℕ) :
    dolbeaultBundleComplex (HolomorphicLineBundle.trivial E M) p ≅
      TauCeti.dolbeaultComplex E M ℂ p :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q ↦ dolbeaultBundleComplexXIso (HolomorphicLineBundle.trivial E M) p q ≪≫
      (bundleDolbeaultFormTrivialEquiv E M p q).toModuleIso ≪≫
      (TauCeti.dolbeaultComplexXIso (E := E) (M := M) (F := ℂ) p q).symm)
    (fun q q' h ↦ by
      obtain rfl : q + 1 = q' := h
      exact tripleIso_square_comm _ _ _ _ _ _
        (dolbeaultBundleComplex_d (HolomorphicLineBundle.trivial E M) p q)
        (bundleDolbeaultFormTrivialEquiv_delBar E M p q)
        (TauCeti.dolbeaultComplex_d (E := E) (M := M) (F := ℂ) p q))

/-- Canonical `ℂ`-linear isomorphism between trivial-bundle Dolbeault cohomology and
`TauCeti.dolbeaultCohomology E M ℂ p q`. -/
def dolbeaultBundleCohomologyTrivialEquiv (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] (p q : ℕ) :
    dolbeaultBundleCohomology (HolomorphicLineBundle.trivial E M) p q ≃ₗ[ℂ]
      TauCeti.dolbeaultCohomology E M ℂ p q :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).mapIso
    (dolbeaultBundleComplexTrivialIso E M p)).toLinearEquiv

end TrivialComparison

/-- Direct formula for the degree-`q` differential of `dolbeaultBundleComplex L p`. -/
@[simp]
theorem dolbeaultBundleComplex_d_succ {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (L : HolomorphicLineBundle E M) (p q : ℕ) :
    (dolbeaultBundleComplex L p).d q (q + 1) =
      ModuleCat.ofHom (BundleDolbeaultForm.delBarBundle L ⊤ p q) := by
  simp [dolbeaultBundleComplex, CochainComplex.of_d]

/-- Direct formula for the degree-`q` component of `dolbeaultBundleComplexMap φ p`. -/
@[simp]
theorem dolbeaultBundleComplexMap_f {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {L₁ L₂ : HolomorphicLineBundle E M} (φ : HolomorphicLineBundleHom L₁ L₂) (p q : ℕ) :
    (dolbeaultBundleComplexMap φ p).f q =
      ModuleCat.ofHom (BundleDolbeaultForm.mapHom φ ⊤ p q) :=
  rfl

end AlgebraicGeometry.Kollar

end

end
