module

public import PaperLib.LinearAlgebra.Dual.SplitExact
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.LinearAlgebra.LinearMap.Coprod

import TauCeti.LinearAlgebra.LinearMap.PseudoInverse

/-!
# Generalized Inverses, Von Neumann Regularity, and Coproduct Splittings of Linear Maps

This module develops inner inverses, reflexive generalized inverses, von Neumann regularity,
direct-sum complement parametrizations, coproduct splittings, and dual biproduct equivalences for
linear maps, bridging `TauCeti.LinearAlgebra.LinearMap.PseudoInverse`,
`TauCeti.LinearAlgebra.LinearMap.Coprod`, and `PaperLib.LinearAlgebra.Dual.SplitExact`.

## Main declarations

- `LinearMap.IsInnerInverse`, `LinearMap.IsReflexiveInverse`, `LinearMap.IsVonNeumannRegular`,
  `LinearMap.reflexiveSandwich`, `LinearMap.reflexiveInverseOfIsCompl`,
  `LinearMap.reflexiveInverseEquivIsComplPair`, `LinearMap.coprodEquivOfIsCompl`,
  `LinearMap.dualProdEquiv`, `LinearMap.fstProjEnd`.
-/

@[expose] public section

open scoped TensorProduct

namespace LinearMap

section SemiringDefs

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Over a semiring $R$, $g : N \to M$ is an inner inverse (pseudo-inverse) of $f : M \to N$ if
$f \circ g \circ f = f$. -/
def IsInnerInverse (f : M →ₗ[R] N) (g : N →ₗ[R] M) : Prop := f ∘ₗ g ∘ₗ f = f

/-- Unfolding characterization of `LinearMap.IsInnerInverse`. -/
theorem isInnerInverse_def (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    f.IsInnerInverse g ↔ f ∘ₗ g ∘ₗ f = f := Iff.rfl

/-- Equational characterization of `LinearMap.IsInnerInverse` for implicit linear maps. -/
@[simp, grind =]
theorem isInnerInverse_iff {f : M →ₗ[R] N} {g : N →ₗ[R] M} :
    f.IsInnerInverse g ↔ f ∘ₗ g ∘ₗ f = f := Iff.rfl

/-- Pointwise characterization of `LinearMap.IsInnerInverse` over a semiring $R$. -/
theorem isInnerInverse_iff_forall {f : M →ₗ[R] N} {g : N →ₗ[R] M} :
    f.IsInnerInverse g ↔ ∀ x : M, f (g (f x)) = f x := LinearMap.ext_iff

/-- Unpacks `f.IsInnerInverse g` as the composition identity $f \circ g \circ f = f$. -/
theorem IsInnerInverse.comp_comp_eq_self {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : f ∘ₗ g ∘ₗ f = f := h

/-- Pointwise evaluation $f(g(f(x))) = f(x)$ of an inner inverse $g$ of $f$. -/
theorem IsInnerInverse.apply_apply_apply {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) (x : M) : f (g (f x)) = f x := LinearMap.congr_fun h x

/-- Every $R$-linear map $g : N \to M$ is an inner inverse of $0 : M \to N$. -/
theorem IsInnerInverse.zero (g : N →ₗ[R] M) : (0 : M →ₗ[R] N).IsInnerInverse g := by ext; simp

/-- The identity map $\mathrm{id}_M$ is an inner inverse of itself. -/
theorem IsInnerInverse.id : (LinearMap.id : M →ₗ[R] M).IsInnerInverse LinearMap.id := rfl

/-- Over a semiring $R$, $g : N \to M$ is a reflexive generalized inverse of $f : M \to N$ if
$f \circ g \circ f = f$ and $g \circ f \circ g = g$. -/
def IsReflexiveInverse (f : M →ₗ[R] N) (g : N →ₗ[R] M) : Prop :=
  f.IsInnerInverse g ∧ g.IsInnerInverse f

/-- Unfolding characterization of `LinearMap.IsReflexiveInverse` in terms of
`LinearMap.IsInnerInverse`. -/
theorem isReflexiveInverse_def (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    f.IsReflexiveInverse g ↔ f.IsInnerInverse g ∧ g.IsInnerInverse f := Iff.rfl

/-- Equational characterization of `LinearMap.IsReflexiveInverse`: $g$ is a reflexive generalized
inverse of $f$ if and only if $f \circ g \circ f = f$ and $g \circ f \circ g = g$. -/
@[grind =]
theorem isReflexiveInverse_iff {f : M →ₗ[R] N} {g : N →ₗ[R] M} :
    f.IsReflexiveInverse g ↔ f ∘ₗ g ∘ₗ f = f ∧ g ∘ₗ f ∘ₗ g = g := Iff.rfl

/-- Every reflexive generalized inverse $g$ of $f$ is an inner inverse of $f$. -/
theorem IsReflexiveInverse.toIsInnerInverse {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsReflexiveInverse g) : f.IsInnerInverse g := h.1

/-- If $g$ is a reflexive generalized inverse of $f$, then $f$ is an inner inverse of $g$. -/
theorem IsReflexiveInverse.toIsInnerInverse_symm {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsReflexiveInverse g) : g.IsInnerInverse f := h.2

/-- Symmetry of `LinearMap.IsReflexiveInverse`. -/
theorem IsReflexiveInverse.symm {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsReflexiveInverse g) : g.IsReflexiveInverse f := ⟨h.2, h.1⟩

/-- Logical symmetry of `LinearMap.IsReflexiveInverse`. -/
theorem isReflexiveInverse_comm {f : M →ₗ[R] N} {g : N →ₗ[R] M} :
    f.IsReflexiveInverse g ↔ g.IsReflexiveInverse f :=
  ⟨IsReflexiveInverse.symm, IsReflexiveInverse.symm⟩

/-- The zero map $0 : N \to M$ is a reflexive generalized inverse of $0 : M \to N$. -/
theorem IsReflexiveInverse.zero : (0 : M →ₗ[R] N).IsReflexiveInverse (0 : N →ₗ[R] M) :=
  ⟨IsInnerInverse.zero 0, IsInnerInverse.zero 0⟩

/-- The identity map $\mathrm{id}_M$ is a reflexive generalized inverse of itself. -/
theorem IsReflexiveInverse.id : (LinearMap.id : M →ₗ[R] M).IsReflexiveInverse LinearMap.id :=
  ⟨IsInnerInverse.id, IsInnerInverse.id⟩

/-- Over a semiring $R$, $f : M \to N$ is von Neumann regular if it admits an inner inverse
$g : N \to M$ satisfying $f \circ g \circ f = f$. -/
def IsVonNeumannRegular (f : M →ₗ[R] N) : Prop := ∃ g : N →ₗ[R] M, f.IsInnerInverse g

/-- Unfolding characterization of `LinearMap.IsVonNeumannRegular` in terms of
`LinearMap.IsInnerInverse`. -/
theorem isVonNeumannRegular_def (f : M →ₗ[R] N) :
    f.IsVonNeumannRegular ↔ ∃ g : N →ₗ[R] M, f.IsInnerInverse g := Iff.rfl

/-- Existential equational characterization of `LinearMap.IsVonNeumannRegular`. -/
@[grind =]
theorem isVonNeumannRegular_iff {f : M →ₗ[R] N} :
    f.IsVonNeumannRegular ↔ ∃ g : N →ₗ[R] M, f ∘ₗ g ∘ₗ f = f := Iff.rfl

/-- Any $R$-linear map admitting an inner inverse is von Neumann regular. -/
theorem IsInnerInverse.isVonNeumannRegular {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : f.IsVonNeumannRegular := ⟨g, h⟩

/-- Any $R$-linear map admitting a reflexive generalized inverse is von Neumann regular. -/
theorem IsReflexiveInverse.isVonNeumannRegular {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsReflexiveInverse g) : f.IsVonNeumannRegular := ⟨g, h.1⟩

/-- The zero map $0 : M \to N$ is von Neumann regular over any semiring $R$. -/
theorem IsVonNeumannRegular.zero : (0 : M →ₗ[R] N).IsVonNeumannRegular := ⟨0, IsInnerInverse.zero 0⟩

/-- The identity map $\mathrm{id}_M$ is von Neumann regular over any semiring $R$. -/
theorem IsVonNeumannRegular.id : (LinearMap.id : M →ₗ[R] M).IsVonNeumannRegular :=
  ⟨LinearMap.id, IsInnerInverse.id⟩

/-- Chosen inner inverse $g : N \to M$ of a von Neumann regular $R$-linear map $f : M \to N$. -/
noncomputable def IsVonNeumannRegular.innerInverse {f : M →ₗ[R] N}
    (hf : f.IsVonNeumannRegular) : N →ₗ[R] M := hf.choose

/-- Explicit definition of `LinearMap.IsVonNeumannRegular.innerInverse` as `hf.choose`. -/
theorem IsVonNeumannRegular.innerInverse_def {f : M →ₗ[R] N}
    (hf : f.IsVonNeumannRegular) : hf.innerInverse = hf.choose := rfl

/-- Specification of `LinearMap.IsVonNeumannRegular.innerInverse`. -/
theorem IsVonNeumannRegular.isInnerInverse_innerInverse {f : M →ₗ[R] N}
    (hf : f.IsVonNeumannRegular) : f.IsInnerInverse hf.innerInverse := hf.choose_spec

/-- Over a semiring $R$, if $g$ is an inner inverse of $f$, then
$(g \circ f) \circ (g \circ f) = g \circ f$. -/
theorem IsInnerInverse.comp_self_comp_eq {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : (g ∘ₗ f) ∘ₗ (g ∘ₗ f) = g ∘ₗ f :=
  LinearMap.ext fun x ↦ congrArg g (h.apply_apply_apply x)

/-- Over a semiring $R$, if $g$ is an inner inverse of $f$, then $g \circ f$ is idempotent. -/
theorem IsInnerInverse.isIdempotentElem_comp_self {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : IsIdempotentElem (g ∘ₗ f) := h.comp_self_comp_eq

/-- Over a semiring $R$, if $g$ is an inner inverse of $f$, then
$(f \circ g) \circ (f \circ g) = f \circ g$. -/
theorem IsInnerInverse.self_comp_comp_eq {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : (f ∘ₗ g) ∘ₗ (f ∘ₗ g) = f ∘ₗ g :=
  LinearMap.ext fun y ↦ h.apply_apply_apply (g y)

/-- Over a semiring $R$, if $g$ is an inner inverse of $f$, then $f \circ g$ is idempotent. -/
theorem IsInnerInverse.isIdempotentElem_self_comp {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : IsIdempotentElem (f ∘ₗ g) := h.self_comp_comp_eq

/-- Over a semiring $R$, if $g$ is an inner inverse of $f$, then $\ker(g \circ f) = \ker(f)$. -/
theorem IsInnerInverse.ker_comp_self {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : ker (g ∘ₗ f) = ker f := by
  ext x; simp only [mem_ker, comp_apply]
  exact ⟨fun hgf ↦ by rw [← h.apply_apply_apply x, hgf, map_zero], fun hf ↦ by rw [hf, map_zero]⟩

/-- Over a semiring $R$, if $g$ is an inner inverse of $f$, then
$\mathrm{im}(f \circ g) = \mathrm{im}(f)$. -/
theorem IsInnerInverse.range_self_comp {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : range (f ∘ₗ g) = range f := by
  ext y; simp only [mem_range, comp_apply]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨g z, hz⟩, fun ⟨x, hx⟩ ↦ ⟨f x, (h.apply_apply_apply x).trans hx⟩⟩

/-- Given an inner inverse $g$ of $f$ over a semiring $R$, $f$ is injective iff
$g \circ f = \mathrm{id}_M$. -/
theorem IsInnerInverse.injective_iff {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : Function.Injective f ↔ g ∘ₗ f = LinearMap.id :=
  ⟨fun hf ↦ LinearMap.ext fun x ↦ hf (h.apply_apply_apply x),
    fun hgf ↦ Function.LeftInverse.injective (LinearMap.congr_fun hgf)⟩

/-- Given an inner inverse $g$ of $f$ over a semiring $R$, $f$ is surjective iff
$f \circ g = \mathrm{id}_N$. -/
theorem IsInnerInverse.surjective_iff {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : Function.Surjective f ↔ f ∘ₗ g = LinearMap.id :=
  ⟨fun hf ↦ LinearMap.ext fun y ↦ by obtain ⟨x, rfl⟩ := hf y; exact h.apply_apply_apply x,
    fun hfg ↦ Function.RightInverse.surjective (LinearMap.congr_fun hfg)⟩

/-- Given an inner inverse $g$ of $f$ over a semiring $R$, $f$ is bijective iff
$g \circ f = \mathrm{id}_M$ and $f \circ g = \mathrm{id}_N$. -/
theorem IsInnerInverse.bijective_iff {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) :
    Function.Bijective f ↔ g ∘ₗ f = LinearMap.id ∧ f ∘ₗ g = LinearMap.id :=
  ⟨fun hb ↦ ⟨h.injective_iff.mp hb.1, h.surjective_iff.mp hb.2⟩,
    fun ⟨hgf, hfg⟩ ↦ ⟨h.injective_iff.mpr hgf, h.surjective_iff.mpr hfg⟩⟩

/-- The sandwich map $\tilde{g} = g \circ f \circ g : N \to M$, refining any inner inverse $g$ of
$f$ to a reflexive generalized inverse. -/
def reflexiveSandwich (f : M →ₗ[R] N) (g : N →ₗ[R] M) : N →ₗ[R] M := g ∘ₗ f ∘ₗ g

/-- Explicit definition of `LinearMap.reflexiveSandwich` as `g ∘ₗ f ∘ₗ g`. -/
theorem reflexiveSandwich_def (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    f.reflexiveSandwich g = g ∘ₗ f ∘ₗ g := rfl

/-- Pointwise evaluation of `LinearMap.reflexiveSandwich f g` sends $y$ to $g(f(g(y)))$. -/
@[simp, grind =]
theorem reflexiveSandwich_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) (y : N) :
    f.reflexiveSandwich g y = g (f (g y)) := rfl

/-- Over a semiring $R$, if $g$ is an inner inverse of $f$, then
$(g \circ f \circ g) \circ f = g \circ f$. -/
theorem IsInnerInverse.reflexiveSandwich_comp {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : f.reflexiveSandwich g ∘ₗ f = g ∘ₗ f :=
  LinearMap.ext fun x ↦ congrArg g (h.apply_apply_apply x)

/-- Over a semiring $R$, if $g$ is an inner inverse of $f$, then
$f \circ (g \circ f \circ g) = f \circ g$. -/
theorem IsInnerInverse.comp_reflexiveSandwich {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : f ∘ₗ f.reflexiveSandwich g = f ∘ₗ g :=
  LinearMap.ext fun y ↦ h.apply_apply_apply (g y)

/-- Over a semiring $R$, for any inner inverse $g$ of $f$, $\tilde{g} = g \circ f \circ g$ is a
reflexive generalized inverse of $f$. -/
theorem IsInnerInverse.isReflexiveInverse_reflexiveSandwich {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : f.IsReflexiveInverse (f.reflexiveSandwich g) := by
  refine ⟨?_, ?_⟩
  · rw [isInnerInverse_iff, h.reflexiveSandwich_comp]; exact h.comp_comp_eq_self
  · rw [isInnerInverse_iff, h.comp_reflexiveSandwich]
    exact LinearMap.ext fun y ↦ congrArg g (h.apply_apply_apply (g y))

/-- Over a semiring $R$, if $g$ is an inner inverse of $f$, then
$\mathrm{im}(g \circ f \circ g) = \mathrm{im}(g \circ f)$. -/
theorem IsInnerInverse.range_reflexiveSandwich {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : range (f.reflexiveSandwich g) = range (g ∘ₗ f) := by
  ext m; simp only [mem_range, reflexiveSandwich_apply, comp_apply]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨g y, hy⟩,
    fun ⟨x, hx⟩ ↦ ⟨f x, (congrArg g (h.apply_apply_apply x)).trans hx⟩⟩

/-- Over a semiring $R$, if $g$ is an inner inverse of $f$, then
$\ker(g \circ f \circ g) = \ker(f \circ g)$. -/
theorem IsInnerInverse.ker_reflexiveSandwich {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : ker (f.reflexiveSandwich g) = ker (f ∘ₗ g) := by
  ext y; simp only [mem_ker, reflexiveSandwich_apply, comp_apply]
  exact ⟨fun htilde ↦ by rw [← h.apply_apply_apply (g y), htilde, map_zero],
    fun hfg ↦ by rw [hfg, map_zero]⟩

/-- Over a semiring $R$, if $g$ is a reflexive generalized inverse of $f$, then
$\mathrm{im}(g \circ f) = \mathrm{im}(g)$. -/
theorem IsReflexiveInverse.range_comp_self {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsReflexiveInverse g) : range (g ∘ₗ f) = range g :=
  h.toIsInnerInverse_symm.range_self_comp

/-- Over a semiring $R$, if $g$ is a reflexive generalized inverse of $f$, then
$\ker(f \circ g) = \ker(g)$. -/
theorem IsReflexiveInverse.ker_self_comp {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsReflexiveInverse g) : ker (f ∘ₗ g) = ker g := h.toIsInnerInverse_symm.ker_comp_self

/-- Chosen reflexive generalized inverse of a von Neumann regular $R$-linear map $f : M \to N$. -/
noncomputable def IsVonNeumannRegular.reflexiveInverse {f : M →ₗ[R] N}
    (hf : f.IsVonNeumannRegular) : N →ₗ[R] M := f.reflexiveSandwich hf.innerInverse

/-- Explicit definition of `LinearMap.IsVonNeumannRegular.reflexiveInverse` as the reflexive
sandwich of `hf.innerInverse`. -/
theorem IsVonNeumannRegular.reflexiveInverse_def {f : M →ₗ[R] N}
    (hf : f.IsVonNeumannRegular) : hf.reflexiveInverse = f.reflexiveSandwich hf.innerInverse := rfl

/-- Specification of `LinearMap.IsVonNeumannRegular.reflexiveInverse`. -/
theorem IsVonNeumannRegular.isReflexiveInverse_reflexiveInverse {f : M →ₗ[R] N}
    (hf : f.IsVonNeumannRegular) : f.IsReflexiveInverse hf.reflexiveInverse :=
  hf.isInnerInverse_innerInverse.isReflexiveInverse_reflexiveSandwich

/-- Over any semiring $R$, $f : M \to N$ is von Neumann regular iff $f$ admits a reflexive
generalized inverse. -/
theorem isVonNeumannRegular_iff_exists_isReflexiveInverse {f : M →ₗ[R] N} :
    f.IsVonNeumannRegular ↔ ∃ g : N →ₗ[R] M, f.IsReflexiveInverse g :=
  ⟨fun hf ↦ ⟨hf.reflexiveInverse, hf.isReflexiveInverse_reflexiveInverse⟩,
    fun ⟨_, hg⟩ ↦ hg.isVonNeumannRegular⟩

/-- Over any semiring $R$, a reflexive generalized inverse $g : N \to M$ of $f : M \to N$ restricts
to an $R$-linear equivalence $\mathrm{im}(g) \simeq_R \mathrm{im}(f)$. -/
def IsReflexiveInverse.rangeEquiv {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsReflexiveInverse g) : range g ≃ₗ[R] range f :=
  LinearEquiv.ofLinearMap
    ((f ∘ₗ (range g).subtype).codRestrict (range f) fun x ↦ mem_range_self f x.1)
    ((g ∘ₗ (range f).subtype).codRestrict (range g) fun y ↦ mem_range_self g y.1)
    (LinearMap.ext fun ⟨_, x, rfl⟩ ↦ Subtype.ext (h.1.apply_apply_apply x))
    (LinearMap.ext fun ⟨_, y, rfl⟩ ↦ Subtype.ext (h.2.apply_apply_apply y))

/-- Explicit underlying linear map of `LinearMap.IsReflexiveInverse.rangeEquiv`. -/
theorem IsReflexiveInverse.rangeEquiv_def {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsReflexiveInverse g) :
    h.rangeEquiv.toLinearMap =
      (f ∘ₗ (range g).subtype).codRestrict (range f) fun x ↦ mem_range_self f x.1 := rfl

/-- Forward evaluation of `LinearMap.IsReflexiveInverse.rangeEquiv` in $N$ agrees with $f$. -/
@[simp, grind =]
theorem IsReflexiveInverse.coe_rangeEquiv_apply {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsReflexiveInverse g) (x : range g) : (h.rangeEquiv x : N) = f x := rfl

/-- Inverse evaluation of `LinearMap.IsReflexiveInverse.rangeEquiv` in $M$ agrees with $g$. -/
@[simp, grind =]
theorem IsReflexiveInverse.coe_rangeEquiv_symm_apply
    {f : M →ₗ[R] N} {g : N →ₗ[R] M} (h : f.IsReflexiveInverse g) (y : range f) :
    (h.rangeEquiv.symm y : M) = g y := rfl

/-- Over any semiring $R$, `LinearMap.rangeSection f g : range f →ₗ[R] M` restricts $g : N \to M$
to $\mathrm{im}(f)$. -/
def rangeSection (f : M →ₗ[R] N) (g : N →ₗ[R] M) : range f →ₗ[R] M := g ∘ₗ (range f).subtype

/-- Explicit composition formula for `LinearMap.rangeSection`. -/
theorem rangeSection_def (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    f.rangeSection g = g ∘ₗ (range f).subtype := rfl

/-- Pointwise evaluation of `LinearMap.rangeSection f g` at $y \in \mathrm{im}(f)$ yields $g(y)$. -/
@[simp, grind =]
theorem rangeSection_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) (y : range f) :
    f.rangeSection g y = g y := rfl

end SemiringDefs

section SemiringProdMap

variable {R M₁ M₂ N₁ N₂ : Type*} [Semiring R]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]

/-- Over a semiring $R$, $g_1 \times g_2$ is an inner inverse of $f_1 \times f_2$ iff $g_1$ is an
inner inverse of $f_1$ and $g_2$ is an inner inverse of $f_2$. -/
theorem isInnerInverse_prodMap_iff {f₁ : M₁ →ₗ[R] N₁} {f₂ : M₂ →ₗ[R] N₂}
    {g₁ : N₁ →ₗ[R] M₁} {g₂ : N₂ →ₗ[R] M₂} :
    (f₁.prodMap f₂).IsInnerInverse (g₁.prodMap g₂) ↔
      f₁.IsInnerInverse g₁ ∧ f₂.IsInnerInverse g₂ :=
  ⟨fun h ↦ ⟨LinearMap.ext fun x₁ ↦ congrArg Prod.fst (h.apply_apply_apply (x₁, 0)),
      LinearMap.ext fun x₂ ↦ congrArg Prod.snd (h.apply_apply_apply (0, x₂))⟩,
    fun ⟨h₁, h₂⟩ ↦ LinearMap.ext fun p ↦
      Prod.ext (h₁.apply_apply_apply p.1) (h₂.apply_apply_apply p.2)⟩

/-- Binary products of inner inverses are inner inverses of `LinearMap.prodMap`. -/
theorem IsInnerInverse.prodMap {f₁ : M₁ →ₗ[R] N₁} {f₂ : M₂ →ₗ[R] N₂}
    {g₁ : N₁ →ₗ[R] M₁} {g₂ : N₂ →ₗ[R] M₂} (h₁ : f₁.IsInnerInverse g₁)
    (h₂ : f₂.IsInnerInverse g₂) : (f₁.prodMap f₂).IsInnerInverse (g₁.prodMap g₂) :=
  isInnerInverse_prodMap_iff.mpr ⟨h₁, h₂⟩

/-- Over a semiring $R$, $g_1 \times g_2$ is a reflexive generalized inverse of $f_1 \times f_2$
iff $g_1$ and $g_2$ are reflexive generalized inverses of $f_1$ and $f_2$. -/
theorem isReflexiveInverse_prodMap_iff {f₁ : M₁ →ₗ[R] N₁} {f₂ : M₂ →ₗ[R] N₂}
    {g₁ : N₁ →ₗ[R] M₁} {g₂ : N₂ →ₗ[R] M₂} :
    (f₁.prodMap f₂).IsReflexiveInverse (g₁.prodMap g₂) ↔
      f₁.IsReflexiveInverse g₁ ∧ f₂.IsReflexiveInverse g₂ := by
  rw [isReflexiveInverse_def, isReflexiveInverse_def, isReflexiveInverse_def,
    isInnerInverse_prodMap_iff, isInnerInverse_prodMap_iff]; tauto

/-- Binary products of reflexive generalized inverses are reflexive generalized inverses. -/
theorem IsReflexiveInverse.prodMap {f₁ : M₁ →ₗ[R] N₁} {f₂ : M₂ →ₗ[R] N₂}
    {g₁ : N₁ →ₗ[R] M₁} {g₂ : N₂ →ₗ[R] M₂} (h₁ : f₁.IsReflexiveInverse g₁)
    (h₂ : f₂.IsReflexiveInverse g₂) : (f₁.prodMap f₂).IsReflexiveInverse (g₁.prodMap g₂) :=
  isReflexiveInverse_prodMap_iff.mpr ⟨h₁, h₂⟩

/-- Over a semiring $R$, $f_1 \times f_2$ is von Neumann regular iff both $f_1$ and $f_2$ are von
Neumann regular. -/
theorem isVonNeumannRegular_prodMap_iff {f₁ : M₁ →ₗ[R] N₁} {f₂ : M₂ →ₗ[R] N₂} :
    (f₁.prodMap f₂).IsVonNeumannRegular ↔
      f₁.IsVonNeumannRegular ∧ f₂.IsVonNeumannRegular := by
  refine ⟨fun ⟨G, hG⟩ ↦ ⟨⟨fst R M₁ M₂ ∘ₗ G ∘ₗ inl R N₁ N₂, LinearMap.ext fun x₁ ↦ ?_⟩,
      ⟨snd R M₁ M₂ ∘ₗ G ∘ₗ inr R N₁ N₂, LinearMap.ext fun x₂ ↦ ?_⟩⟩,
    fun ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ ↦ ⟨g₁.prodMap g₂, hg₁.prodMap hg₂⟩⟩
  · simpa using congrArg Prod.fst (hG.apply_apply_apply (x₁, 0))
  · simpa using congrArg Prod.snd (hG.apply_apply_apply (0, x₂))

/-- Binary products of von Neumann regular linear maps are von Neumann regular. -/
theorem IsVonNeumannRegular.prodMap {f₁ : M₁ →ₗ[R] N₁} {f₂ : M₂ →ₗ[R] N₂}
    (hf₁ : f₁.IsVonNeumannRegular) (hf₂ : f₂.IsVonNeumannRegular) :
    (f₁.prodMap f₂).IsVonNeumannRegular := isVonNeumannRegular_prodMap_iff.mpr ⟨hf₁, hf₂⟩

end SemiringProdMap

section SemiringFunctorial

variable {R : Type*} [Semiring R]

/-- Precomposing $f : M \to N$ with an $R$-linear equivalence $e : M' \simeq_R M$ preserves von
Neumann regularity over any semiring $R$. -/
theorem isVonNeumannRegular_comp_equiv_iff {M M' N : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (e : M' ≃ₗ[R] M) :
    (f ∘ₗ e.toLinearMap).IsVonNeumannRegular ↔ f.IsVonNeumannRegular :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨e.toLinearMap ∘ₗ g, LinearMap.ext fun x ↦ by
      simpa using hg.apply_apply_apply (e.symm x)⟩,
    fun ⟨g, hg⟩ ↦ ⟨e.symm.toLinearMap ∘ₗ g, LinearMap.ext fun x' ↦ by
      simpa using hg.apply_apply_apply (e x')⟩⟩

/-- Postcomposing $f : M \to N$ with an $R$-linear equivalence $e : N \simeq_R N'$ preserves von
Neumann regularity over any semiring $R$. -/
theorem isVonNeumannRegular_equiv_comp_iff {M N N' : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid N'] [Module R N'] (e : N ≃ₗ[R] N') (f : M →ₗ[R] N) :
    (e.toLinearMap ∘ₗ f).IsVonNeumannRegular ↔ f.IsVonNeumannRegular :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g ∘ₗ e.toLinearMap, LinearMap.ext fun x ↦ e.injective (hg.apply_apply_apply x)⟩,
    fun ⟨g, hg⟩ ↦ ⟨g ∘ₗ e.symm.toLinearMap, LinearMap.ext fun x ↦ by
      simpa using congrArg e (hg.apply_apply_apply x)⟩⟩

/-- Over any semiring $R$, the coproduct map $f \oplus g : M_1 \times M_2 \to M$ is surjective iff
$\mathrm{im}(f) + \mathrm{im}(g) = M$. -/
theorem surjective_coprod_iff {M₁ M₂ M : Type*}
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid M] [Module R M] {f : M₁ →ₗ[R] M} {g : M₂ →ₗ[R] M} :
    Function.Surjective (f.coprod g) ↔ range f ⊔ range g = ⊤ := by
  rw [← range_eq_top, range_coprod]

end SemiringFunctorial

end LinearMap

namespace LinearEquiv

section SemiringEquiv

variable {R M N M' N' : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']

/-- The inverse of an $R$-linear equivalence $e : M \simeq_R N$ is a reflexive generalized inverse
of $e$ over any semiring $R$. -/
theorem isReflexiveInverse_symm (e : M ≃ₗ[R] N) :
    e.toLinearMap.IsReflexiveInverse e.symm.toLinearMap :=
  ⟨LinearMap.ext fun _ ↦ by simp, LinearMap.ext fun _ ↦ by simp⟩

/-- The inverse of an $R$-linear equivalence $e : M \simeq_R N$ is an inner inverse of $e$. -/
theorem isInnerInverse_symm (e : M ≃ₗ[R] N) :
    e.toLinearMap.IsInnerInverse e.symm.toLinearMap := e.isReflexiveInverse_symm.1

/-- Every $R$-linear equivalence $e : M \simeq_R N$ is von Neumann regular as an $R$-linear map. -/
theorem isVonNeumannRegular (e : M ≃ₗ[R] N) : e.toLinearMap.IsVonNeumannRegular :=
  ⟨e.symm.toLinearMap, e.isInnerInverse_symm⟩

/-- Over any semiring $R$, transporting $f : M \to N$ and $g : N \to M$ across $R$-linear
equivalences via `LinearEquiv.arrowCongrAddEquiv` preserves `LinearMap.IsInnerInverse`. -/
theorem isInnerInverse_arrowCongrAddEquiv_iff (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    {f : M →ₗ[R] N} {g : N →ₗ[R] M} :
    (e₁.arrowCongrAddEquiv e₂ f : M' →ₗ[R] N').IsInnerInverse
      (e₂.arrowCongrAddEquiv e₁ g : N' →ₗ[R] M') ↔ f.IsInnerInverse g := by
  refine ⟨fun h ↦ LinearMap.ext fun x ↦ e₂.injective ?_, fun h ↦ LinearMap.ext fun x' ↦ ?_⟩
  · simpa [arrowCongrAddEquiv_apply] using h.apply_apply_apply (e₁ x)
  · simpa [arrowCongrAddEquiv_apply] using congrArg e₂ (h.apply_apply_apply (e₁.symm x'))

/-- Over any semiring $R$, transporting $f : M \to N$ and $g : N \to M$ across $R$-linear
equivalences via `LinearEquiv.arrowCongrAddEquiv` preserves `LinearMap.IsReflexiveInverse`. -/
theorem isReflexiveInverse_arrowCongrAddEquiv_iff (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    {f : M →ₗ[R] N} {g : N →ₗ[R] M} :
    (e₁.arrowCongrAddEquiv e₂ f : M' →ₗ[R] N').IsReflexiveInverse
      (e₂.arrowCongrAddEquiv e₁ g : N' →ₗ[R] M') ↔ f.IsReflexiveInverse g := by
  rw [LinearMap.isReflexiveInverse_def, LinearMap.isReflexiveInverse_def,
    e₁.isInnerInverse_arrowCongrAddEquiv_iff e₂, e₂.isInnerInverse_arrowCongrAddEquiv_iff e₁]

/-- Over any semiring $R$, transporting $f : M \to N$ across $R$-linear equivalences via
`LinearEquiv.arrowCongrAddEquiv` preserves `LinearMap.IsVonNeumannRegular`. -/
theorem isVonNeumannRegular_arrowCongrAddEquiv_iff (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    {f : M →ₗ[R] N} :
    (e₁.arrowCongrAddEquiv e₂ f : M' →ₗ[R] N').IsVonNeumannRegular ↔ f.IsVonNeumannRegular := by
  constructor
  · rintro ⟨g', hg'⟩
    refine ⟨(e₂.symm.arrowCongrAddEquiv e₁.symm g' : N →ₗ[R] M), ?_⟩
    rw [← e₁.isInnerInverse_arrowCongrAddEquiv_iff e₂]
    convert hg' using 1; ext y'; simp [arrowCongrAddEquiv_apply]
  · rintro ⟨g, hg⟩
    exact ⟨(e₂.arrowCongrAddEquiv e₁ g : N' →ₗ[R] M'),
      (e₁.isInnerInverse_arrowCongrAddEquiv_iff e₂).mpr hg⟩

end SemiringEquiv

end LinearEquiv

namespace LinearMap

section CommSemiringFunctorial

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Over a commutative semiring $R$, `Module.Dual.transpose` preserves inner inverses. -/
theorem IsInnerInverse.transpose {f : M →ₗ[R] N} {g : N →ₗ[R] M} (h : f.IsInnerInverse g) :
    (Module.Dual.transpose (R := R) f).IsInnerInverse (Module.Dual.transpose (R := R) g) :=
  LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ congrArg φ (h.apply_apply_apply x)

/-- Over a commutative semiring $R$, `Module.Dual.transpose` preserves `IsReflexiveInverse`. -/
theorem IsReflexiveInverse.transpose {f : M →ₗ[R] N} {g : N →ₗ[R] M} (h : f.IsReflexiveInverse g) :
    (Module.Dual.transpose (R := R) f).IsReflexiveInverse (Module.Dual.transpose (R := R) g) :=
  ⟨h.1.transpose, h.2.transpose⟩

/-- Over a commutative semiring $R$, `Module.Dual.transpose` preserves von Neumann regularity. -/
theorem IsVonNeumannRegular.transpose {f : M →ₗ[R] N} (hf : f.IsVonNeumannRegular) :
    (Module.Dual.transpose (R := R) f).IsVonNeumannRegular :=
  let ⟨g, hg⟩ := hf; ⟨Module.Dual.transpose (R := R) g, hg.transpose⟩

/-- Over a commutative semiring $R$ and $R$-algebra $A$, `baseChange` preserves inner inverses. -/
theorem IsInnerInverse.baseChange (A : Type*) [Semiring A] [Algebra R A]
    {f : M →ₗ[R] N} {g : N →ₗ[R] M} (h : f.IsInnerInverse g) :
    (f.baseChange A).IsInnerInverse (g.baseChange A) := by
  rw [isInnerInverse_iff, ← baseChange_comp, ← baseChange_comp, h.comp_comp_eq_self]

/-- Over a commutative semiring $R$ and $R$-algebra $A$, `baseChange` preserves
`IsReflexiveInverse`. -/
theorem IsReflexiveInverse.baseChange (A : Type*) [Semiring A] [Algebra R A]
    {f : M →ₗ[R] N} {g : N →ₗ[R] M} (h : f.IsReflexiveInverse g) :
    (f.baseChange A).IsReflexiveInverse (g.baseChange A) :=
  ⟨h.1.baseChange A, h.2.baseChange A⟩

/-- Over a commutative semiring $R$ and $R$-algebra $A$, `baseChange` preserves
`IsVonNeumannRegular`. -/
theorem IsVonNeumannRegular.baseChange (A : Type*) [Semiring A] [Algebra R A]
    {f : M →ₗ[R] N} (hf : f.IsVonNeumannRegular) :
    (f.baseChange A).IsVonNeumannRegular :=
  let ⟨g, hg⟩ := hf; ⟨g.baseChange A, hg.baseChange A⟩

end CommSemiringFunctorial

section AddCommGroupCoprod

variable {R M₁ M₂ M : Type*} [Semiring R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M] [Module R M]

/-- For left $R$-modules whose additive monoids are abelian groups (in particular over any ring
$R$), $f \oplus g : M_1 \times M_2 \to M$ is injective iff $f$ and $g$ are injective and
$\mathrm{im}(f) \cap \mathrm{im}(g) = \{0\}$. -/
theorem injective_coprod_iff {f : M₁ →ₗ[R] M} {g : M₂ →ₗ[R] M} :
    Function.Injective (f.coprod g) ↔
      Function.Injective f ∧ Function.Injective g ∧ Disjoint (range f) (range g) := by
  refine ⟨fun h ↦ ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_, ?_⟩, fun ⟨hf, hg, hd⟩ ↦ ?_⟩
  · simpa using congrArg Prod.fst (h (a₁ := (a, 0)) (a₂ := (b, 0)) (by simpa using hab))
  · simpa using congrArg Prod.snd (h (a₁ := (0, a)) (a₂ := (0, b)) (by simpa using hab))
  · rw [Submodule.disjoint_def]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have ha : a = 0 := congrArg Prod.fst (h (a₁ := (a, -b)) (a₂ := 0) (by simp [hb]))
    simp [ha]
  · rw [injective_iff_map_eq_zero]; rintro ⟨a, b⟩ hab
    have hk : (a, b) ∈ ker (f.coprod g) := hab
    rw [ker_coprod_of_disjoint_range f g hd] at hk
    exact Prod.ext ((injective_iff_map_eq_zero f).mp hf a hk.1)
      ((injective_iff_map_eq_zero g).mp hg b hk.2)

/-- When $f : M_1 \to M$ and $g : M_2 \to M$ are injective $R$-linear maps between additive group
modules with complementary images, `f.coprod g` upgrades to $M_1 \times M_2 \simeq_R M$. -/
noncomputable def coprodEquivOfIsCompl {f : M₁ →ₗ[R] M} {g : M₂ →ₗ[R] M}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : IsCompl (range f) (range g)) : (M₁ × M₂) ≃ₗ[R] M :=
  LinearEquiv.ofBijective (f.coprod g) (bijective_coprod_iff.mpr ⟨hf, hg, h⟩)

/-- Explicit definition of `LinearMap.coprodEquivOfIsCompl` via `LinearEquiv.ofBijective`. -/
theorem coprodEquivOfIsCompl_def {f : M₁ →ₗ[R] M} {g : M₂ →ₗ[R] M}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : IsCompl (range f) (range g)) :
    coprodEquivOfIsCompl hf hg h =
      LinearEquiv.ofBijective (f.coprod g) (bijective_coprod_iff.mpr ⟨hf, hg, h⟩) := rfl

/-- Forward evaluation of `LinearMap.coprodEquivOfIsCompl` sends `(x₁, x₂)` to `f x₁ + g x₂`. -/
@[simp, grind =]
theorem coprodEquivOfIsCompl_apply {f : M₁ →ₗ[R] M} {g : M₂ →ₗ[R] M}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : IsCompl (range f) (range g))
    (p : M₁ × M₂) : coprodEquivOfIsCompl hf hg h p = f p.1 + g p.2 := rfl

/-- The underlying linear map of `LinearMap.coprodEquivOfIsCompl` is `f.coprod g`. -/
@[simp, grind =]
theorem toLinearMap_coprodEquivOfIsCompl {f : M₁ →ₗ[R] M} {g : M₂ →ₗ[R] M}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : IsCompl (range f) (range g)) :
    (coprodEquivOfIsCompl hf hg h).toLinearMap = f.coprod g := rfl

/-- The inverse of `LinearMap.coprodEquivOfIsCompl` maps `f x₁` to `(x₁, 0)`. -/
@[simp, grind =]
theorem coprodEquivOfIsCompl_symm_apply_left {f : M₁ →ₗ[R] M} {g : M₂ →ₗ[R] M}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : IsCompl (range f) (range g))
    (x₁ : M₁) : (coprodEquivOfIsCompl hf hg h).symm (f x₁) = (x₁, 0) :=
  (coprodEquivOfIsCompl hf hg h).symm_apply_eq.mpr (by simp)

/-- The inverse of `LinearMap.coprodEquivOfIsCompl` maps `g x₂` to `(0, x₂)`. -/
@[simp, grind =]
theorem coprodEquivOfIsCompl_symm_apply_right {f : M₁ →ₗ[R] M} {g : M₂ →ₗ[R] M}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : IsCompl (range f) (range g))
    (x₂ : M₂) : (coprodEquivOfIsCompl hf hg h).symm (g x₂) = (0, x₂) :=
  (coprodEquivOfIsCompl hf hg h).symm_apply_eq.mpr (by simp)

end AddCommGroupCoprod

section RingComplement

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Over any ring $R$, every linear map between semisimple $R$-modules is von Neumann regular. -/
theorem IsVonNeumannRegular.of_isSemisimpleModule
    [IsSemisimpleModule R M] [IsSemisimpleModule R N] (f : M →ₗ[R] N) :
    f.IsVonNeumannRegular := f.exists_comp_comp_eq_self

/-- Over a ring $R$, if $g$ is an inner inverse of $f$, then $\ker(f) \oplus \mathrm{im}(g \circ f)
= M$. -/
theorem IsInnerInverse.isCompl_ker_range_comp {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : IsCompl (ker f) (range (g ∘ₗ f)) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]; rintro z ⟨hzker, x, rfl⟩
    have hfx : f (g (f x)) = 0 := hzker
    calc g (f x) = g (f (g (f x))) := by rw [h.apply_apply_apply x]
      _ = g 0 := congrArg g hfx
      _ = 0 := map_zero g
  · rw [eq_top_iff]; intro x _
    have hmem₁ : x - g (f x) ∈ ker f := by rw [mem_ker, map_sub, h.apply_apply_apply x, sub_self]
    simpa [sub_add_cancel] using Submodule.add_mem_sup hmem₁ (mem_range_self (g ∘ₗ f) x)

/-- Over a ring $R$, if $g$ is an inner inverse of $f$, then $\mathrm{im}(f) \oplus \ker(f \circ g)
= N$. -/
theorem IsInnerInverse.isCompl_range_ker_comp {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsInnerInverse g) : IsCompl (range f) (ker (f ∘ₗ g)) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]; rintro y ⟨⟨x, rfl⟩, hyker⟩
    have hfg : f (g (f x)) = 0 := hyker
    rw [← h.apply_apply_apply x, hfg]; exact Submodule.zero_mem ⊥
  · rw [eq_top_iff]; intro y _
    have hmem₂ : y - f (g y) ∈ ker (f ∘ₗ g) := by
      rw [mem_ker, comp_apply, map_sub, map_sub, h.apply_apply_apply (g y), sub_self]
    simpa [add_sub_cancel] using Submodule.add_mem_sup (mem_range_self f (g y)) hmem₂

/-- Over a ring $R$, if $g$ is a reflexive generalized inverse of $f$, then $\ker(f) \oplus
\mathrm{im}(g) = M$. -/
theorem IsReflexiveInverse.isCompl_ker_range {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsReflexiveInverse g) : IsCompl (ker f) (range g) := by
  rw [← h.range_comp_self]; exact h.toIsInnerInverse.isCompl_ker_range_comp

/-- Over a ring $R$, if $g$ is a reflexive generalized inverse of $f$, then $\mathrm{im}(f) \oplus
\ker(g) = N$. -/
theorem IsReflexiveInverse.isCompl_range_ker {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : f.IsReflexiveInverse g) : IsCompl (range f) (ker g) := by
  rw [← h.ker_self_comp]; exact h.toIsInnerInverse.isCompl_range_ker_comp

private lemma apply_kerComplementEquivRange_symm (f : M →ₗ[R] N)
    {K' : Submodule R M} (hK' : IsCompl (ker f) K') (z : range f) :
    f ((f.kerComplementEquivRange hK'.symm).symm z : M) = (z : N) :=
  congrArg Subtype.val ((f.kerComplementEquivRange hK'.symm).apply_symm_apply z)

private lemma kerComplementEquivRange_symm_rangeRestrict (f : M →ₗ[R] N)
    {K' : Submodule R M} (hK' : IsCompl (ker f) K') (x : K') :
    (f.kerComplementEquivRange hK'.symm).symm (f.rangeRestrict (x : M)) = x := by
  let e := f.kerComplementEquivRange hK'.symm
  have hx : f.rangeRestrict (x : M) = e x := Subtype.ext rfl
  rw [hx]; exact e.symm_apply_apply x

/-- Given complements $K' \le M$ of $\ker(f)$ and $R' \le N$ of $\mathrm{im}(f)$ over a ring $R$,
`LinearMap.reflexiveInverseOfIsCompl f hK' hR'` is the reflexive generalized inverse
$g_{K', R'} = \iota_{K'} \circ (f|_{K'})^{-1} \circ \mathrm{pr}_{\mathrm{im}(f), R'} : N \to M$. -/
noncomputable def reflexiveInverseOfIsCompl (f : M →ₗ[R] N)
    {K' : Submodule R M} {R' : Submodule R N}
    (hK' : IsCompl (ker f) K') (hR' : IsCompl (range f) R') : N →ₗ[R] M :=
  K'.subtype ∘ₗ (f.kerComplementEquivRange hK'.symm).symm.toLinearMap ∘ₗ
    (range f).projectionOnto R' hR'

/-- Explicit composition formula for `LinearMap.reflexiveInverseOfIsCompl`. -/
theorem reflexiveInverseOfIsCompl_def (f : M →ₗ[R] N)
    {K' : Submodule R M} {R' : Submodule R N}
    (hK' : IsCompl (ker f) K') (hR' : IsCompl (range f) R') :
    f.reflexiveInverseOfIsCompl hK' hR' =
      K'.subtype ∘ₗ (f.kerComplementEquivRange hK'.symm).symm.toLinearMap ∘ₗ
        (range f).projectionOnto R' hR' := rfl

/-- `LinearMap.reflexiveInverseOfIsCompl f hK' hR'` vanishes on the complement $R'$ of
$\mathrm{im}(f)$. -/
theorem reflexiveInverseOfIsCompl_apply_of_mem_right (f : M →ₗ[R] N)
    {K' : Submodule R M} {R' : Submodule R N}
    (hK' : IsCompl (ker f) K') (hR' : IsCompl (range f) R') {y : N} (hy : y ∈ R') :
    f.reflexiveInverseOfIsCompl hK' hR' y = 0 := by
  rw [reflexiveInverseOfIsCompl_def, comp_apply, comp_apply,
    Submodule.projectionOnto_apply_of_mem_right hR' hy, map_zero, map_zero]

/-- `LinearMap.reflexiveInverseOfIsCompl f hK' hR'` sends $f(x)$ back to $x$ for every
$x \in K'$. -/
theorem reflexiveInverseOfIsCompl_apply_of_mem_left (f : M →ₗ[R] N)
    {K' : Submodule R M} {R' : Submodule R N}
    (hK' : IsCompl (ker f) K') (hR' : IsCompl (range f) R') {x : M} (hx : x ∈ K') :
    f.reflexiveInverseOfIsCompl hK' hR' (f x) = x := by
  have hproj : (range f).projectionOnto R' hR' (f x) = f.rangeRestrict x :=
    Submodule.projectionOnto_apply_of_mem_left hR' (mem_range_self f x)
  rw [reflexiveInverseOfIsCompl_def, comp_apply, comp_apply, hproj]
  exact congrArg Subtype.val (kerComplementEquivRange_symm_rangeRestrict f hK' ⟨x, hx⟩)

/-- Postcomposing `LinearMap.reflexiveInverseOfIsCompl` with $f$ yields the projection onto
$\mathrm{im}(f)$ along $R'$. -/
theorem comp_reflexiveInverseOfIsCompl (f : M →ₗ[R] N)
    {K' : Submodule R M} {R' : Submodule R N}
    (hK' : IsCompl (ker f) K') (hR' : IsCompl (range f) R') :
    f ∘ₗ f.reflexiveInverseOfIsCompl hK' hR' = (range f).projection R' hR' :=
  LinearMap.ext fun y ↦ apply_kerComplementEquivRange_symm f hK'
    ((range f).projectionOnto R' hR' y)

/-- Precomposing `LinearMap.reflexiveInverseOfIsCompl` with $f$ yields the projection onto $K'$
along $\ker(f)$. -/
theorem reflexiveInverseOfIsCompl_comp (f : M →ₗ[R] N)
    {K' : Submodule R M} {R' : Submodule R N}
    (hK' : IsCompl (ker f) K') (hR' : IsCompl (range f) R') :
    f.reflexiveInverseOfIsCompl hK' hR' ∘ₗ f = K'.projection (ker f) hK'.symm := by
  ext m
  rcases Submodule.mem_sup.mp (hK'.sup_eq_top.symm ▸ Submodule.mem_top : m ∈ ker f ⊔ K') with
    ⟨k, hk, x, hx, rfl⟩
  have hfk : f k = 0 := hk
  simp only [comp_apply, map_add, hfk, map_zero, zero_add]
  rw [reflexiveInverseOfIsCompl_apply_of_mem_left f hK' hR' hx,
    Submodule.projection_apply_of_mem_right hK'.symm hk,
    Submodule.projection_apply_of_mem_left hK'.symm hx, zero_add]

/-- `LinearMap.reflexiveInverseOfIsCompl f hK' hR'` is a reflexive generalized inverse of $f$. -/
theorem isReflexiveInverse_reflexiveInverseOfIsCompl (f : M →ₗ[R] N)
    {K' : Submodule R M} {R' : Submodule R N}
    (hK' : IsCompl (ker f) K') (hR' : IsCompl (range f) R') :
    f.IsReflexiveInverse (f.reflexiveInverseOfIsCompl hK' hR') := by
  refine ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun y ↦ ?_⟩
  · have hcomp := LinearMap.congr_fun (comp_reflexiveInverseOfIsCompl f hK' hR') (f x)
    simpa [Submodule.projection_apply_of_mem_left hR' (mem_range_self f x)] using hcomp
  · have hmem : f.reflexiveInverseOfIsCompl hK' hR' y ∈ K' :=
      ((f.kerComplementEquivRange hK'.symm).symm ((range f).projectionOnto R' hR' y)).2
    have hcomp := LinearMap.congr_fun (reflexiveInverseOfIsCompl_comp f hK' hR')
      (f.reflexiveInverseOfIsCompl hK' hR' y)
    simpa [Submodule.projection_apply_of_mem_left hK'.symm hmem] using hcomp

/-- The range of `LinearMap.reflexiveInverseOfIsCompl f hK' hR'` is the chosen complement $K'$ of
$\ker(f)$. -/
@[simp, grind =]
theorem range_reflexiveInverseOfIsCompl (f : M →ₗ[R] N)
    {K' : Submodule R M} {R' : Submodule R N}
    (hK' : IsCompl (ker f) K') (hR' : IsCompl (range f) R') :
    range (f.reflexiveInverseOfIsCompl hK' hR') = K' :=
  le_antisymm
    (by rintro _ ⟨y, rfl⟩
        exact ((f.kerComplementEquivRange hK'.symm).symm ((range f).projectionOnto R' hR' y)).2)
    (fun x hx ↦ ⟨f x, reflexiveInverseOfIsCompl_apply_of_mem_left f hK' hR' hx⟩)

/-- The kernel of `LinearMap.reflexiveInverseOfIsCompl f hK' hR'` is the chosen complement $R'$ of
$\mathrm{im}(f)$. -/
@[simp, grind =]
theorem ker_reflexiveInverseOfIsCompl (f : M →ₗ[R] N)
    {K' : Submodule R M} {R' : Submodule R N}
    (hK' : IsCompl (ker f) K') (hR' : IsCompl (range f) R') :
    ker (f.reflexiveInverseOfIsCompl hK' hR') = R' := by
  ext y
  rw [mem_ker, reflexiveInverseOfIsCompl_def, comp_apply, comp_apply,
    Submodule.subtype_apply, Submodule.coe_eq_zero, LinearEquiv.coe_toLinearMap,
    LinearEquiv.map_eq_zero_iff, Submodule.projectionOnto_apply_eq_zero_iff]

/-- Any inner inverse $g$ of $f$ with $\mathrm{im}(g) \le K'$ and $R' \le \ker(g)$ equals
`LinearMap.reflexiveInverseOfIsCompl f hK' hR'`. -/
theorem eq_reflexiveInverseOfIsCompl_of_isInnerInverse {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    {K' : Submodule R M} {R' : Submodule R N}
    (hK' : IsCompl (ker f) K') (hR' : IsCompl (range f) R')
    (hg : f.IsInnerInverse g) (hK : range g ≤ K') (hR : R' ≤ ker g) :
    g = f.reflexiveInverseOfIsCompl hK' hR' := by
  ext y
  rcases Submodule.mem_sup.mp (hR'.sup_eq_top.symm ▸ Submodule.mem_top : y ∈ range f ⊔ R') with
    ⟨_, ⟨m, rfl⟩, r', hr', rfl⟩
  rcases Submodule.mem_sup.mp (hK'.sup_eq_top.symm ▸ Submodule.mem_top : m ∈ ker f ⊔ K') with
    ⟨k, hk, x, hx, rfl⟩
  have hfk : f k = 0 := hk
  have hgr' : g r' = 0 := hR hr'
  have hker : g (f x) - x ∈ ker f := by rw [mem_ker, map_sub, hg.apply_apply_apply x, sub_self]
  have hgfx_sub : g (f x) - x ∈ ker f ⊓ K' := ⟨hker, K'.sub_mem (hK (mem_range_self g (f x))) hx⟩
  rw [hK'.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hgfx_sub
  rw [map_add, map_add, hfk, zero_add, map_add, hgr', add_zero, hgfx_sub,
    reflexiveInverseOfIsCompl_apply_of_mem_left f hK' hR' hx,
    reflexiveInverseOfIsCompl_apply_of_mem_right f hK' hR' hr', add_zero]

/-- Uniqueness of the reflexive generalized inverse attached to complements $(K', R')$ of
$(\ker(f), \mathrm{im}(f))$. -/
theorem eq_reflexiveInverseOfIsCompl_of_isReflexiveInverse {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    {K' : Submodule R M} {R' : Submodule R N}
    (hK' : IsCompl (ker f) K') (hR' : IsCompl (range f) R')
    (hg : f.IsReflexiveInverse g) (hK : range g = K') (hR : ker g = R') :
    g = f.reflexiveInverseOfIsCompl hK' hR' :=
  eq_reflexiveInverseOfIsCompl_of_isInnerInverse hK' hR' hg.toIsInnerInverse hK.le hR.ge

/-- Given complements $K' \le M$ of $\ker(f)$ and $R' \le N$ of $\mathrm{im}(f)$, there exists a
unique reflexive generalized inverse $g$ of $f$ with $\mathrm{im}(g) = K'$ and $\ker(g) = R'$. -/
theorem existsUnique_isReflexiveInverse_of_isCompl (f : M →ₗ[R] N)
    {K' : Submodule R M} {R' : Submodule R N}
    (hK' : IsCompl (ker f) K') (hR' : IsCompl (range f) R') :
    ∃! g : N →ₗ[R] M, f.IsReflexiveInverse g ∧ range g = K' ∧ ker g = R' :=
  ⟨f.reflexiveInverseOfIsCompl hK' hR',
    ⟨f.isReflexiveInverse_reflexiveInverseOfIsCompl hK' hR',
      f.range_reflexiveInverseOfIsCompl hK' hR', f.ker_reflexiveInverseOfIsCompl hK' hR'⟩,
    fun _ ⟨hg, hK, hR⟩ ↦ eq_reflexiveInverseOfIsCompl_of_isReflexiveInverse hK' hR' hg hK hR⟩

/-- Over any ring $R$, $f : M \to N$ is von Neumann regular iff both $\ker(f)$ and $\mathrm{im}(f)$
admit direct-sum complements. -/
theorem isVonNeumannRegular_iff_exists_isCompl {f : M →ₗ[R] N} :
    f.IsVonNeumannRegular ↔
      (∃ K' : Submodule R M, IsCompl (ker f) K') ∧ ∃ R' : Submodule R N, IsCompl (range f) R' :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨⟨range (g ∘ₗ f), hg.isCompl_ker_range_comp⟩,
      ⟨ker (f ∘ₗ g), hg.isCompl_range_ker_comp⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.elim fun _ hK' ↦ h₂.elim fun _ hR' ↦
      (f.isReflexiveInverse_reflexiveInverseOfIsCompl hK' hR').isVonNeumannRegular⟩

/-- Canonical bijection $g \mapsto (\mathrm{im}(g), \ker(g))$ between reflexive generalized
inverses of $f$ and pairs of direct-sum complements of $(\ker(f), \mathrm{im}(f))$. -/
noncomputable def reflexiveInverseEquivIsComplPair (f : M →ₗ[R] N) :
    {g : N →ₗ[R] M // f.IsReflexiveInverse g} ≃
      ({K' : Submodule R M // IsCompl (ker f) K'} ×
        {R' : Submodule R N // IsCompl (range f) R'}) where
  toFun g := (⟨range g.1, g.2.isCompl_ker_range⟩, ⟨ker g.1, g.2.isCompl_range_ker⟩)
  invFun p := ⟨f.reflexiveInverseOfIsCompl p.1.2 p.2.2,
    f.isReflexiveInverse_reflexiveInverseOfIsCompl p.1.2 p.2.2⟩
  left_inv g := Subtype.ext
    (eq_reflexiveInverseOfIsCompl_of_isReflexiveInverse
      g.2.isCompl_ker_range g.2.isCompl_range_ker g.2 rfl rfl).symm
  right_inv p := Prod.ext (Subtype.ext (f.range_reflexiveInverseOfIsCompl p.1.2 p.2.2))
    (Subtype.ext (f.ker_reflexiveInverseOfIsCompl p.1.2 p.2.2))

/-- Explicit forward action of `LinearMap.reflexiveInverseEquivIsComplPair`. -/
theorem reflexiveInverseEquivIsComplPair_def (f : M →ₗ[R] N) :
    f.reflexiveInverseEquivIsComplPair.toFun =
      fun g ↦ (⟨range g.1, g.2.isCompl_ker_range⟩, ⟨ker g.1, g.2.isCompl_range_ker⟩) := rfl

/-- The first component of `LinearMap.reflexiveInverseEquivIsComplPair f g` is $\mathrm{im}(g)$. -/
@[simp, grind =]
theorem reflexiveInverseEquivIsComplPair_apply_fst_coe (f : M →ₗ[R] N)
    (g : {g : N →ₗ[R] M // f.IsReflexiveInverse g}) :
    ((f.reflexiveInverseEquivIsComplPair g).1 : Submodule R M) = range g.1 := rfl

/-- The second component of `LinearMap.reflexiveInverseEquivIsComplPair f g` is $\ker(g)$. -/
@[simp, grind =]
theorem reflexiveInverseEquivIsComplPair_apply_snd_coe (f : M →ₗ[R] N)
    (g : {g : N →ₗ[R] M // f.IsReflexiveInverse g}) :
    ((f.reflexiveInverseEquivIsComplPair g).2 : Submodule R N) = ker g.1 := rfl

/-- The inverse of `LinearMap.reflexiveInverseEquivIsComplPair f` sends a complement pair
`(K', R')` to `LinearMap.reflexiveInverseOfIsCompl f hK' hR'`. -/
@[simp, grind =]
theorem coe_reflexiveInverseEquivIsComplPair_symm_apply (f : M →ₗ[R] N)
    (p : {K' : Submodule R M // IsCompl (ker f) K'} ×
      {R' : Submodule R N // IsCompl (range f) R'}) :
    ((f.reflexiveInverseEquivIsComplPair.symm p) : N →ₗ[R] M) =
      f.reflexiveInverseOfIsCompl p.1.2 p.2.2 := rfl

/-- Over a ring $R$, the kernel retraction $\tau_g : M \to \ker(f)$ sending $x \mapsto x - g(f(x))$
induced by an inner inverse $g$ of $f$. -/
def IsInnerInverse.kerRetraction {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (hg : f.IsInnerInverse g) : M →ₗ[R] ker f :=
  (LinearMap.id - g ∘ₗ f).codRestrict (ker f) fun x ↦ by
    rw [mem_ker, LinearMap.sub_apply, id_apply, comp_apply, map_sub,
      hg.apply_apply_apply x, sub_self]

/-- Composing `LinearMap.IsInnerInverse.kerRetraction` with `(ker f).subtype` recovers
$\mathrm{id}_M - g \circ f$. -/
theorem IsInnerInverse.kerRetraction_def {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (hg : f.IsInnerInverse g) :
    (ker f).subtype ∘ₗ hg.kerRetraction = LinearMap.id - g ∘ₗ f := rfl

/-- Pointwise evaluation of `LinearMap.IsInnerInverse.kerRetraction` in $M$ sends $x$ to
$x - g(f(x))$. -/
@[simp, grind =]
theorem IsInnerInverse.coe_kerRetraction_apply {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (hg : f.IsInnerInverse g) (x : M) : (hg.kerRetraction x : M) = x - g (f x) := rfl

/-- Over any ring $R$, an inner inverse $g$ of $f : M \to N$ equips
$0 \to \ker(f) \to M \to \mathrm{im}(f) \to 0$ with an orthogonal split short exact structure. -/
theorem IsInnerInverse.isOrthogonalSplitShortExact {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (hg : f.IsInnerInverse g) :
    PaperLib.Module.Dual.IsOrthogonalSplitShortExact (ker f).subtype f.rangeRestrict
      hg.kerRetraction (f.rangeSection g) where
  retraction_comp_inclusion := LinearMap.ext fun ⟨k, hk⟩ ↦ Subtype.ext <| by
    have hfk : f k = 0 := hk; simp [hfk]
  projection_comp_section := LinearMap.ext fun ⟨_, x, rfl⟩ ↦ Subtype.ext (hg.apply_apply_apply x)
  projection_comp_inclusion := fun ⟨k, hk⟩ ↦ Subtype.ext hk
  inclusion_retraction_add_section_projection x := by simp [sub_add_cancel]
  retraction_comp_section := fun ⟨_, x, rfl⟩ ↦ Subtype.ext <| by simp [hg.apply_apply_apply x]

/-- Over any ring $R$, an inner inverse $g$ of $f : M \to N$ equips
$0 \to \ker(f) \to M \to \mathrm{im}(f) \to 0$ with a split short exact structure. -/
theorem IsInnerInverse.isSplitShortExact {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (hg : f.IsInnerInverse g) :
    PaperLib.Module.Dual.IsSplitShortExact (ker f).subtype f.rangeRestrict
      hg.kerRetraction (f.rangeSection g) :=
  hg.isOrthogonalSplitShortExact.toIsSplitShortExact

end RingComplement

section CommRingDualSplit

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Over a commutative ring $R$, any inner inverse $g : N \to M$ of $f : M \to N$ induces an
$R$-linear dual biproduct equivalence $M^\vee \simeq_R \mathrm{im}(f)^\vee \times \ker(f)^\vee$. -/
def dualProdEquiv {f : M →ₗ[R] N} {g : N →ₗ[R] M} (hg : f.IsInnerInverse g) :
    Module.Dual R M ≃ₗ[R] Module.Dual R (range f) × Module.Dual R (ker f) :=
  have := hg.isOrthogonalSplitShortExact
  PaperLib.Module.Dual.splitDualProdEquiv (ker f).subtype f.rangeRestrict
    hg.kerRetraction (f.rangeSection g)

/-- Explicit definition of `LinearMap.dualProdEquiv` via
`PaperLib.Module.Dual.splitDualProdEquiv`. -/
theorem dualProdEquiv_def {f : M →ₗ[R] N} {g : N →ₗ[R] M} (hg : f.IsInnerInverse g) :
    dualProdEquiv hg =
      @PaperLib.Module.Dual.splitDualProdEquiv R _ (ker f) M (range f) _ _ _ _ _ _
        (ker f).subtype f.rangeRestrict hg.kerRetraction (f.rangeSection g)
        hg.isOrthogonalSplitShortExact := rfl

/-- Forward evaluation of `LinearMap.dualProdEquiv` restricts a functional $\varphi \in M^\vee$
along the section $g|_{\mathrm{im}(f)}$ and the inclusion $\ker(f) \hookrightarrow M$. -/
@[simp, grind =]
theorem dualProdEquiv_apply {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (hg : f.IsInnerInverse g) (φ : Module.Dual R M) :
    dualProdEquiv hg φ =
      (Module.Dual.transpose (R := R) (f.rangeSection g) φ,
        Module.Dual.transpose (R := R) (ker f).subtype φ) := rfl

/-- Inverse evaluation of `LinearMap.dualProdEquiv` pulls back and adds functionals on
$\mathrm{im}(f)$ and $\ker(f)$ along `f.rangeRestrict` and `hg.kerRetraction`. -/
@[simp, grind =]
theorem dualProdEquiv_symm_apply {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (hg : f.IsInnerInverse g) (p : Module.Dual R (range f) × Module.Dual R (ker f)) :
    (dualProdEquiv hg).symm p =
      Module.Dual.transpose (R := R) f.rangeRestrict p.1 +
        Module.Dual.transpose (R := R) hg.kerRetraction p.2 := rfl

end CommRingDualSplit

section Witnesses

/-- Over any semiring $R$, `LinearMap.fstProjEnd R` is the projection endomorphism
$(x, y) \mapsto (x, 0)$ on $R \times R$. -/
def fstProjEnd (R : Type*) [Semiring R] : (R × R) →ₗ[R] (R × R) := inl R R R ∘ₗ fst R R R

/-- Explicit composition formula for `LinearMap.fstProjEnd`. -/
theorem fstProjEnd_def (R : Type*) [Semiring R] : fstProjEnd R = inl R R R ∘ₗ fst R R R := rfl

/-- Pointwise evaluation of `LinearMap.fstProjEnd R` sends `(x, y)` to `(x, 0)`. -/
@[simp, grind =]
theorem fstProjEnd_apply (R : Type*) [Semiring R] (p : R × R) :
    fstProjEnd R p = (p.1, 0) := rfl

/-- Over any semiring $R$, `LinearMap.fstProjEnd R` is its own reflexive generalized inverse. -/
theorem isReflexiveInverse_fstProjEnd (R : Type*) [Semiring R] :
    (fstProjEnd R).IsReflexiveInverse (fstProjEnd R) :=
  ⟨LinearMap.ext fun _ ↦ rfl, LinearMap.ext fun _ ↦ rfl⟩

/-- Over any semiring $R$, `LinearMap.fstProjEnd R` is an inner inverse of itself. -/
theorem isInnerInverse_fstProjEnd (R : Type*) [Semiring R] :
    (fstProjEnd R).IsInnerInverse (fstProjEnd R) := (isReflexiveInverse_fstProjEnd R).1

/-- Over any semiring $R$, $(x, y) \mapsto (x, 0)$ on $R \times R$ is von Neumann regular. -/
theorem isVonNeumannRegular_fstProjEnd (R : Type*) [Semiring R] :
    (fstProjEnd R).IsVonNeumannRegular := ⟨fstProjEnd R, isInnerInverse_fstProjEnd R⟩

/-- Over any nontrivial semiring $R$, `LinearMap.fstProjEnd R` is nonzero. -/
theorem fstProjEnd_ne_zero (R : Type*) [Semiring R] [Nontrivial R] : fstProjEnd R ≠ 0 := fun h ↦
  one_ne_zero (congrArg Prod.fst (LinearMap.congr_fun h (1, 0)))

/-- Over any nontrivial semiring $R$, `LinearMap.fstProjEnd R` is not injective. -/
theorem not_injective_fstProjEnd (R : Type*) [Semiring R] [Nontrivial R] :
    ¬ Function.Injective (fstProjEnd R) := fun hinj ↦
  one_ne_zero (congrArg Prod.snd (hinj (a₁ := (0, 1)) (a₂ := (0, 0)) rfl))

/-- Over any nontrivial semiring $R$, `LinearMap.fstProjEnd R` is not surjective. -/
theorem not_surjective_fstProjEnd (R : Type*) [Semiring R] [Nontrivial R] :
    ¬ Function.Surjective (fstProjEnd R) := by
  intro hsurj; obtain ⟨_, hp⟩ := hsurj (0, 1); exact zero_ne_one (congrArg Prod.snd hp)

/-- Over any nontrivial semiring $R$, $0$ is not an inner inverse of `LinearMap.fstProjEnd R`. -/
theorem not_isInnerInverse_fstProjEnd_zero (R : Type*) [Semiring R] [Nontrivial R] :
    ¬ (fstProjEnd R).IsInnerInverse 0 := fun h ↦
  zero_ne_one (congrArg Prod.fst (h.apply_apply_apply (1, 0)))

/-- Over any nontrivial semiring $R$, $\mathrm{id}_{R \times R}$ is not a reflexive generalized
inverse of $0$. -/
theorem not_isReflexiveInverse_zero_id (R : Type*) [Semiring R] [Nontrivial R] :
    ¬ (0 : (R × R) →ₗ[R] (R × R)).IsReflexiveInverse LinearMap.id := fun h ↦
  zero_ne_one (congrArg Prod.fst (h.2.apply_apply_apply (1, 0)))

/-- Over any nontrivial semiring $R$, there exists an endomorphism of $R \times R$ that is von
Neumann regular yet neither injective nor surjective. -/
theorem exists_isVonNeumannRegular_not_injective_not_surjective
    (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ f : (R × R) →ₗ[R] (R × R),
      f.IsVonNeumannRegular ∧ ¬ Function.Injective f ∧ ¬ Function.Surjective f :=
  ⟨fstProjEnd R, isVonNeumannRegular_fstProjEnd R,
    not_injective_fstProjEnd R, not_surjective_fstProjEnd R⟩

/-- Non-tautology witness: multiplication by $2$ on $\mathbb{Z}$ (`LinearMap.lsmul ℤ ℤ 2`) is not
von Neumann regular. -/
theorem not_isVonNeumannRegular_lsmul_int_two :
    ¬ (LinearMap.lsmul ℤ ℤ (2 : ℤ)).IsVonNeumannRegular := by
  rintro ⟨g, hg⟩
  have h1 := hg.apply_apply_apply (1 : ℤ)
  have hg2 : g ((2 : ℤ) • (1 : ℤ)) = (2 : ℤ) • g 1 := g.map_smul 2 1
  simp only [lsmul_apply, smul_eq_mul, mul_one] at h1 hg2
  omega

/-- Over $\mathbb{Z}$, there exists a nonzero $\mathbb{Z}$-linear endomorphism of $\mathbb{Z}$
that is not von Neumann regular. -/
theorem exists_not_isVonNeumannRegular_int :
    ∃ f : ℤ →ₗ[ℤ] ℤ, f ≠ 0 ∧ ¬ f.IsVonNeumannRegular := by
  refine ⟨LinearMap.lsmul ℤ ℤ (2 : ℤ), fun h0 ↦ ?_, not_isVonNeumannRegular_lsmul_int_two⟩
  have h1 : LinearMap.lsmul ℤ ℤ (2 : ℤ) 1 = 0 := LinearMap.congr_fun h0 1
  simp at h1

end Witnesses

end LinearMap
