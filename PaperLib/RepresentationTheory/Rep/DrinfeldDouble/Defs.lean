module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.RepresentationTheory.FDRep.Basic

import Mathlib.LinearAlgebra.TensorProduct.Basic
import TauCeti.Algebra.Category.FGModuleCat.Basic

/-!
# Representations of the Drinfeld Double $D(G)$: Definitions and Category Structure

For a field `k` and a finite group `G`, a finite-dimensional representation of the Drinfeld double
$D(G)$ (equivalently, a finite-dimensional Yetter--Drinfeld module over $k[G]$) is a
finite-dimensional $k$-linear $G$-representation `rep : FDRep k G` equipped with a $G$-grading
given by a complete family of orthogonal projection idempotents `proj : G → (rep →ₗ[k] rep)`
satisfying:

* `proj_comp_self`: $p_g \circ p_g = p_g$,
* `proj_comp_of_ne`: $p_g \circ p_h = 0$ for $g \ne h$,
* `sum_proj`: $\sum_{g \in G} p_g = \mathrm{id}$,
* `proj_conj`: $\rho(x) \circ p_h = p_{x h x^{-1}} \circ \rho(x)$ for all $x, h \in G$,

which is equivalent to an internal direct sum decomposition $V = \bigoplus_{g \in G} V_g$
(`gradeSubmodule V g := LinearMap.range (V.proj g)`) with $x \cdot V_h \subseteq V_{x h x^{-1}}$.

Morphisms are $G$-equivariant $k$-linear maps commuting with every degree projection $p_g$
(equivalently, preserving each homogeneous component $V_g$).

## Main declarations

* `FDRep.DrinfeldDoubleRep`: finite-dimensional $G$-graded $G$-representations with conjugation
  compatibility $x \cdot V_h \subseteq V_{x h x^{-1}}$.
* `FDRep.DrinfeldDoubleRep.gradeSubmodule`, `FDRep.DrinfeldDoubleRep.mem_gradeSubmodule_iff`,
  `FDRep.DrinfeldDoubleRep.ρ_mem_gradeSubmodule`, `FDRep.DrinfeldDoubleRep.sum_proj_apply`:
  homogeneous subspaces $V_g$ and grading API.
* `FDRep.DrinfeldDoubleRep.Hom`, `FDRep.DrinfeldDoubleRep.instCategory`,
  `FDRep.DrinfeldDoubleRep.isoMk`, `FDRep.DrinfeldDoubleRep.forget`: category structure,
  isomorphism constructor, and faithful forgetful functor to `FDRep k G`.
* `FDRep.DrinfeldDoubleRep.instPreadditive`, `FDRep.DrinfeldDoubleRep.instLinear`,
  `FDRep.DrinfeldDoubleRep.instFiniteDimensionalHom`: preadditive and $k$-linear structures with
  finite-dimensional morphism spaces.
* `FDRep.DrinfeldDoubleRep.instMonoidalCategory`, `FDRep.DrinfeldDoubleRep.instMonoidalPreadditive`,
  `FDRep.DrinfeldDoubleRep.instMonoidalLinear`, `FDRep.DrinfeldDoubleRep.instBraidedCategory`:
  convolution-graded tensor product, trivial-degree unit, and braided category structure
  $c_{V, W}(v \otimes w) = (g \cdot w) \otimes v$ for $v \in V_g$.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory
open scoped TensorProduct BigOperators

universe u v

namespace FDRep

section Defs

variable (k : Type u) (G : Type v) [Field k] [Group G] [Fintype G]

/-- A finite-dimensional representation of the Drinfeld double $D(G)$ of a finite group $G$ over a
field $k$: a finite-dimensional $G$-representation `rep : FDRep k G` equipped with a $G$-grading
given by a complete orthogonal family of degree projections `proj g : rep →ₗ[k] rep` satisfying the
Yetter--Drinfeld conjugation compatibility $\rho(x) \circ p_h = p_{x h x^{-1}} \circ \rho(x)$. -/
structure DrinfeldDoubleRep where
  /-- The underlying finite-dimensional $G$-representation. -/
  rep : FDRep k G
  /-- The degree-$g$ projection idempotent onto the homogeneous component $V_g$. -/
  proj : G → (rep →ₗ[k] rep)
  /-- Each degree projection is idempotent: $p_g^2 = p_g$. -/
  proj_comp_self : ∀ g : G, proj g ∘ₗ proj g = proj g
  /-- Distinct degree projections are orthogonal: $p_g \circ p_h = 0$ for $g \ne h$. -/
  proj_comp_of_ne : ∀ ⦃g h : G⦄, g ≠ h → proj g ∘ₗ proj h = 0
  /-- The degree projections form a partition of unity: $\sum_g p_g = \mathrm{id}$. -/
  sum_proj : ∑ g : G, proj g = LinearMap.id
  /-- Conjugation compatibility: $\rho(x) \circ p_h = p_{x h x^{-1}} \circ \rho(x)$. -/
  proj_conj : ∀ x h : G, rep.ρ x ∘ₗ proj h = proj (x * h * x⁻¹) ∘ₗ rep.ρ x

namespace DrinfeldDoubleRep

variable {k G}

instance : CoeSort (DrinfeldDoubleRep k G) (Type u) :=
  ⟨fun V ↦ (V.rep : Type u)⟩

/-- Underlying action homomorphism of a $D(G)$-representation. -/
noncomputable abbrev ρ (V : DrinfeldDoubleRep k G) : G →* (V →ₗ[k] V) :=
  V.rep.ρ

/-- The degree-$g$ homogeneous subspace $V_g = \mathrm{im}(p_g) \le V$. -/
def gradeSubmodule (V : DrinfeldDoubleRep k G) (g : G) : Submodule k V :=
  LinearMap.range (V.proj g)

/-- Definitional unfolding of `gradeSubmodule`. -/
theorem gradeSubmodule_def (V : DrinfeldDoubleRep k G) (g : G) :
    V.gradeSubmodule g = LinearMap.range (V.proj g) := rfl

@[simp, grind =]
theorem proj_proj_apply (V : DrinfeldDoubleRep k G) (g : G) (v : V) :
    V.proj g (V.proj g v) = V.proj g v :=
  LinearMap.congr_fun (V.proj_comp_self g) v

@[simp, grind =]
theorem proj_proj_apply_of_ne (V : DrinfeldDoubleRep k G) {g h : G} (hgh : g ≠ h) (v : V) :
    V.proj g (V.proj h v) = 0 :=
  LinearMap.congr_fun (V.proj_comp_of_ne hgh) v

@[simp]
theorem sum_proj_apply (V : DrinfeldDoubleRep k G) (v : V) :
    ∑ g : G, V.proj g v = v := by
  have h := LinearMap.congr_fun V.sum_proj v
  simpa only [LinearMap.sum_apply, LinearMap.id_apply] using h

/-- Pointwise conjugation compatibility: $\rho(x)(p_h(v)) = p_{x h x^{-1}}(\rho(x)(v))$. -/
@[simp, grind =]
theorem ρ_proj_apply (V : DrinfeldDoubleRep k G) (x h : G) (v : V) :
    V.rep.ρ x (V.proj h v) = V.proj (x * h * x⁻¹) (V.rep.ρ x v) :=
  LinearMap.congr_fun (V.proj_conj x h) v

/-- Inverse conjugation compatibility: $p_h(\rho(x)(v)) = \rho(x)(p_{x^{-1} h x}(v))$. -/
theorem proj_ρ_apply (V : DrinfeldDoubleRep k G) (x h : G) (v : V) :
    V.proj h (V.rep.ρ x v) = V.rep.ρ x (V.proj (x⁻¹ * h * x) v) := by
  rw [V.ρ_proj_apply]
  congr 1
  group

/-- A vector lies in the homogeneous component $V_g$ if and only if $p_g(v) = v$. -/
@[simp, grind =]
theorem mem_gradeSubmodule_iff (V : DrinfeldDoubleRep k G) (g : G) (v : V) :
    v ∈ V.gradeSubmodule g ↔ V.proj g v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    exact V.proj_proj_apply g w
  · intro hv
    exact ⟨v, hv⟩

/-- A vector in $V_g$ is annihilated by $p_h$ for every $h \ne g$. -/
theorem proj_apply_eq_zero_of_mem_gradeSubmodule (V : DrinfeldDoubleRep k G)
    {g h : G} (hgh : h ≠ g) {v : V} (hv : v ∈ V.gradeSubmodule g) :
    V.proj h v = 0 := by
  rw [← (V.mem_gradeSubmodule_iff g v).mp hv]
  exact V.proj_proj_apply_of_ne hgh v

/-- Every projection `V.proj g v` lies in the homogeneous component $V_g$. -/
theorem proj_mem_gradeSubmodule (V : DrinfeldDoubleRep k G) (g : G) (v : V) :
    V.proj g v ∈ V.gradeSubmodule g :=
  ⟨v, rfl⟩

/-- Conjugation stability of homogeneous components: $x \cdot V_h \subseteq V_{x h x^{-1}}$. -/
theorem ρ_mem_gradeSubmodule (V : DrinfeldDoubleRep k G) (x h : G) {v : V}
    (hv : v ∈ V.gradeSubmodule h) :
    V.rep.ρ x v ∈ V.gradeSubmodule (x * h * x⁻¹) := by
  rw [mem_gradeSubmodule_iff] at hv ⊢
  rw [← V.ρ_proj_apply, hv]

/-- Extensionality for objects of `DrinfeldDoubleRep k G`. -/
@[ext]
theorem ext {V W : DrinfeldDoubleRep k G} (hrep : V.rep = W.rep)
    (hproj : ∀ g : G, HEq (V.proj g) (W.proj g)) : V = W := by
  cases V
  cases W
  dsimp only at hrep hproj
  subst hrep
  congr
  funext g
  exact eq_of_heq (hproj g)

/-! ### Morphisms and Category Structure -/

/-- A morphism in `DrinfeldDoubleRep k G`: a morphism of underlying finite-dimensional
$G$-representations commuting with every degree projection $p_g$. -/
@[ext]
structure Hom (V W : DrinfeldDoubleRep k G) where
  /-- The underlying morphism in `FDRep k G`. -/
  f : V.rep ⟶ W.rep
  /-- Compatibility with the $G$-grading projections. -/
  comm_proj : ∀ g : G, f.hom.hom.hom ∘ₗ V.proj g = W.proj g ∘ₗ f.hom.hom.hom := by
    intro g; ext v; simp

/-- Category structure on `DrinfeldDoubleRep k G`. -/
instance instCategory : Category (DrinfeldDoubleRep k G) where
  Hom := Hom
  id V :=
    { f := 𝟙 V.rep
      comm_proj := fun _ ↦ rfl }
  comp φ ψ :=
    { f := φ.f ≫ ψ.f
      comm_proj := fun g ↦ by
        ext v
        simp only [LinearMap.comp_apply, Action.comp_hom, FGModuleCat.hom_hom_comp]
        have h1 := LinearMap.congr_fun (φ.comm_proj g) v
        have h2 := LinearMap.congr_fun (ψ.comm_proj g) (φ.f.hom.hom.hom v)
        simp only [LinearMap.comp_apply] at h1 h2
        rw [h1, h2] }

/-- Extensionality for morphisms in `DrinfeldDoubleRep k G`. -/
@[ext]
theorem hom_ext {V W : DrinfeldDoubleRep k G} {φ ψ : V ⟶ W} (h : φ.f = ψ.f) : φ = ψ :=
  Hom.ext h

/-- Pointwise extensionality for morphisms in `DrinfeldDoubleRep k G`. -/
theorem hom_ext_apply {V W : DrinfeldDoubleRep k G} {φ ψ : V ⟶ W}
    (h : ∀ v : V, φ.f.hom.hom.hom v = ψ.f.hom.hom.hom v) : φ = ψ :=
  hom_ext (Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext h)))

@[simp]
theorem id_f (V : DrinfeldDoubleRep k G) : (𝟙 V : V ⟶ V).f = 𝟙 V.rep := rfl

@[simp]
theorem comp_f {U V W : DrinfeldDoubleRep k G} (φ : U ⟶ V) (ψ : V ⟶ W) :
    (φ ≫ ψ).f = φ.f ≫ ψ.f := rfl

/-- Pointwise grading compatibility of a morphism in `DrinfeldDoubleRep k G`. -/
@[simp, grind =]
theorem Hom.comm_proj_apply {V W : DrinfeldDoubleRep k G} (φ : V ⟶ W) (g : G) (v : V) :
    φ.f.hom.hom.hom (V.proj g v) = W.proj g (φ.f.hom.hom.hom v) :=
  LinearMap.congr_fun (φ.comm_proj g) v

/-- Pointwise $G$-equivariance of a morphism in `DrinfeldDoubleRep k G`. -/
theorem Hom.comm_ρ_apply {V W : DrinfeldDoubleRep k G} (φ : V ⟶ W) (g : G) (v : V) :
    φ.f.hom.hom.hom (V.rep.ρ g v) = W.rep.ρ g (φ.f.hom.hom.hom v) :=
  LinearMap.congr_fun (FDRep.hom_hom_hom_comm φ.f g) v

/-- A morphism of $D(G)$-representations maps each homogeneous component $V_g$ into $W_g$. -/
theorem Hom.map_mem_gradeSubmodule {V W : DrinfeldDoubleRep k G} (φ : V ⟶ W) (g : G) {v : V}
    (hv : v ∈ V.gradeSubmodule g) : φ.f.hom.hom.hom v ∈ W.gradeSubmodule g := by
  rw [mem_gradeSubmodule_iff] at hv ⊢
  rw [← φ.comm_proj_apply, hv]

/-- Construct an isomorphism in `DrinfeldDoubleRep k G` from an isomorphism of underlying
$G$-representations whose forward map commutes with every degree projection. -/
def isoMk {V W : DrinfeldDoubleRep k G} (e : V.rep ≅ W.rep)
    (he : ∀ g : G, e.hom.hom.hom.hom ∘ₗ V.proj g = W.proj g ∘ₗ e.hom.hom.hom.hom) : V ≅ W where
  hom := { f := e.hom, comm_proj := he }
  inv :=
    { f := e.inv
      comm_proj := fun g ↦ by
        ext w
        have hcomp : e.hom.hom.hom.hom (e.inv.hom.hom.hom w) = w := by
          have h := congrArg (fun t : W.rep ⟶ W.rep ↦ t.hom.hom.hom w) e.inv_hom_id
          simpa only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
            Action.id_hom, FGModuleCat.hom_hom_id, LinearMap.id_apply] using h
        have hcomp' : ∀ v : V, e.inv.hom.hom.hom (e.hom.hom.hom.hom v) = v := fun v ↦ by
          have h := congrArg (fun t : V.rep ⟶ V.rep ↦ t.hom.hom.hom v) e.hom_inv_id
          simpa only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
            Action.id_hom, FGModuleCat.hom_hom_id, LinearMap.id_apply] using h
        have h := LinearMap.congr_fun (he g) (e.inv.hom.hom.hom w)
        simp only [LinearMap.comp_apply, hcomp] at h
        simpa [hcomp'] using congrArg e.inv.hom.hom.hom h.symm }
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

@[simp, grind =]
theorem isoMk_hom_f {V W : DrinfeldDoubleRep k G} (e : V.rep ≅ W.rep) (he) :
    (isoMk e he).hom.f = e.hom := rfl

@[simp, grind =]
theorem isoMk_inv_f {V W : DrinfeldDoubleRep k G} (e : V.rep ≅ W.rep) (he) :
    (isoMk e he).inv.f = e.inv := rfl

/-- Construct a morphism in `DrinfeldDoubleRep k G` directly from a $G$-equivariant
grading-preserving $k$-linear map. -/
def homMk {V W : DrinfeldDoubleRep k G} (L : V →ₗ[k] W)
    (hρ : ∀ (g : G) (v : V), L (V.rep.ρ g v) = W.rep.ρ g (L v))
    (hproj : ∀ (g : G) (v : V), L (V.proj g v) = W.proj g (L v)) : V ⟶ W where
  f :=
    { hom := FGModuleCat.ofHom L
      comm := fun g ↦ FGModuleCat.hom_ext (LinearMap.ext fun v ↦ by
        simp only [FGModuleCat.hom_hom_comp, LinearMap.comp_apply, FDRep.hom_hom_action_ρ]
        exact hρ g v) }
  comm_proj := fun g ↦ LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply]
    exact hproj g v

@[simp, grind =]
theorem homMk_f_apply {V W : DrinfeldDoubleRep k G} (L : V →ₗ[k] W) (hρ hproj) (v : V) :
    (homMk L hρ hproj).f.hom.hom.hom v = L v := rfl

/-- Construct an isomorphism in `DrinfeldDoubleRep k G` directly from a $G$-equivariant,
grading-preserving $k$-linear equivalence. -/
noncomputable def isoMkOfLinearEquiv {V W : DrinfeldDoubleRep k G} (e : V ≃ₗ[k] W)
    (hρ : ∀ (g : G) (v : V), e (V.rep.ρ g v) = W.rep.ρ g (e v))
    (hproj : ∀ (g : G) (v : V), e (V.proj g v) = W.proj g (e v)) : V ≅ W where
  hom := homMk e.toLinearMap hρ hproj
  inv := homMk e.symm.toLinearMap
    (fun g w ↦ e.injective (by simp [hρ g (e.symm w)]))
    (fun g w ↦ e.injective (by simp [hproj g (e.symm w)]))
  hom_inv_id := hom_ext_apply fun v ↦ by simp
  inv_hom_id := hom_ext_apply fun w ↦ by simp

@[simp, grind =]
theorem isoMkOfLinearEquiv_hom_apply {V W : DrinfeldDoubleRep k G} (e : V ≃ₗ[k] W)
    (hρ hproj) (v : V) :
    (isoMkOfLinearEquiv e hρ hproj).hom.f.hom.hom.hom v = e v := by
  simp [isoMkOfLinearEquiv]

@[simp, grind =]
theorem isoMkOfLinearEquiv_inv_apply {V W : DrinfeldDoubleRep k G} (e : V ≃ₗ[k] W)
    (hρ hproj) (w : W) :
    (isoMkOfLinearEquiv e hρ hproj).inv.f.hom.hom.hom w = e.symm w := by
  simp [isoMkOfLinearEquiv]

variable (k G) in
/-- The forgetful functor `DrinfeldDoubleRep k G ⥤ FDRep k G` forgetting the $G$-grading. -/
def forget : DrinfeldDoubleRep k G ⥤ FDRep k G where
  obj V := V.rep
  map φ := φ.f
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp, grind =]
theorem forget_obj (V : DrinfeldDoubleRep k G) : (forget k G).obj V = V.rep := rfl

@[simp, grind =]
theorem forget_map {V W : DrinfeldDoubleRep k G} (φ : V ⟶ W) : (forget k G).map φ = φ.f := rfl

/-- The forgetful functor `DrinfeldDoubleRep k G ⥤ FDRep k G` is faithful. -/
instance instFaithfulForget : (forget k G).Faithful where
  map_injective h := hom_ext h

/-- The forgetful functor `DrinfeldDoubleRep k G ⥤ FDRep k G` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget k G).ReflectsIsomorphisms where
  reflects {V W} φ hφ := by
    have : IsIso φ.f := hφ
    have hiso : (isoMk (asIso φ.f) φ.comm_proj).hom = φ := rfl
    rw [← hiso]
    exact (isoMk (asIso φ.f) φ.comm_proj).isIso_hom

/-! ### Preadditive and $k$-Linear Structures -/

section PreadditiveLinear

instance instZeroHom (V W : DrinfeldDoubleRep k G) : Zero (V ⟶ W) where
  zero := { f := 0, comm_proj := fun _ ↦ by ext v; simp }

instance instAddHom (V W : DrinfeldDoubleRep k G) : Add (V ⟶ W) where
  add φ ψ :=
    { f := φ.f + ψ.f
      comm_proj := fun g ↦ by
        ext v
        change φ.f.hom.hom.hom (V.proj g v) + ψ.f.hom.hom.hom (V.proj g v) =
          W.proj g (φ.f.hom.hom.hom v + ψ.f.hom.hom.hom v)
        rw [map_add, φ.comm_proj_apply, ψ.comm_proj_apply] }

instance instNegHom (V W : DrinfeldDoubleRep k G) : Neg (V ⟶ W) where
  neg φ :=
    { f := -φ.f
      comm_proj := fun g ↦ by
        ext v
        change -φ.f.hom.hom.hom (V.proj g v) = W.proj g (-φ.f.hom.hom.hom v)
        rw [map_neg, φ.comm_proj_apply] }

instance instSubHom (V W : DrinfeldDoubleRep k G) : Sub (V ⟶ W) where
  sub φ ψ :=
    { f := φ.f - ψ.f
      comm_proj := fun g ↦ by
        ext v
        change φ.f.hom.hom.hom (V.proj g v) - ψ.f.hom.hom.hom (V.proj g v) =
          W.proj g (φ.f.hom.hom.hom v - ψ.f.hom.hom.hom v)
        rw [map_sub, φ.comm_proj_apply, ψ.comm_proj_apply] }

instance instSMulNatHom (V W : DrinfeldDoubleRep k G) : SMul ℕ (V ⟶ W) where
  smul n φ :=
    { f := n • φ.f
      comm_proj := fun g ↦ by
        ext v
        change n • φ.f.hom.hom.hom (V.proj g v) = W.proj g (n • φ.f.hom.hom.hom v)
        rw [map_nsmul, φ.comm_proj_apply] }

instance instSMulIntHom (V W : DrinfeldDoubleRep k G) : SMul ℤ (V ⟶ W) where
  smul n φ :=
    { f := n • φ.f
      comm_proj := fun g ↦ by
        ext v
        change n • φ.f.hom.hom.hom (V.proj g v) = W.proj g (n • φ.f.hom.hom.hom v)
        rw [map_zsmul, φ.comm_proj_apply] }

@[simp] theorem zero_f {V W : DrinfeldDoubleRep k G} : (0 : V ⟶ W).f = 0 := rfl

@[simp] theorem add_f {V W : DrinfeldDoubleRep k G} (φ ψ : V ⟶ W) :
    (φ + ψ).f = φ.f + ψ.f := rfl

@[simp] theorem neg_f {V W : DrinfeldDoubleRep k G} (φ : V ⟶ W) : (-φ).f = -φ.f := rfl

@[simp] theorem sub_f {V W : DrinfeldDoubleRep k G} (φ ψ : V ⟶ W) :
    (φ - ψ).f = φ.f - ψ.f := rfl

@[simp] theorem nsmul_f {V W : DrinfeldDoubleRep k G} (n : ℕ) (φ : V ⟶ W) :
    (n • φ).f = n • φ.f := rfl

@[simp] theorem zsmul_f {V W : DrinfeldDoubleRep k G} (n : ℤ) (φ : V ⟶ W) :
    (n • φ).f = n • φ.f := rfl

/-- Preadditive structure on `DrinfeldDoubleRep k G` induced from `FDRep k G`. -/
instance instPreadditive : Preadditive (DrinfeldDoubleRep k G) where
  homGroup _ _ :=
    (forget k G).map_injective.addCommGroup _ zero_f add_f neg_f sub_f (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add _ _ _ _ _ _)

/-- The forgetful functor `DrinfeldDoubleRep k G ⥤ FDRep k G` is additive. -/
instance instAdditiveForget : (forget k G).Additive where

@[simp]
theorem sum_f {V W : DrinfeldDoubleRep k G} {ι : Type*} (s : Finset ι) (φ : ι → (V ⟶ W)) :
    (∑ i ∈ s, φ i).f = ∑ i ∈ s, (φ i).f :=
  (forget k G).map_sum φ s

/-- $k$-linear structure on `DrinfeldDoubleRep k G` induced from `FDRep k G`. -/
instance instLinear : Linear k (DrinfeldDoubleRep k G) where
  homModule V W :=
    { smul c φ :=
        { f := c • φ.f
          comm_proj := fun g ↦ by
            ext v
            change c • φ.f.hom.hom.hom (V.proj g v) = W.proj g (c • φ.f.hom.hom.hom v)
            rw [map_smul, φ.comm_proj_apply] }
      one_smul _ := hom_ext (one_smul _ _)
      mul_smul _ _ _ := hom_ext (mul_smul _ _ _)
      smul_zero _ := hom_ext (smul_zero _)
      smul_add _ _ _ := hom_ext (smul_add _ _ _)
      add_smul _ _ _ := hom_ext (add_smul _ _ _)
      zero_smul _ := hom_ext (zero_smul _ _) }
  smul_comp _ _ _ _ _ _ := hom_ext (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext (Linear.comp_smul _ _ _ _ _ _)

@[simp]
theorem smul_f {V W : DrinfeldDoubleRep k G} (c : k) (φ : V ⟶ W) : (c • φ).f = c • φ.f := rfl

/-- The forgetful functor `DrinfeldDoubleRep k G ⥤ FDRep k G` is $k$-linear. -/
instance instLinearForget : (forget k G).Linear k where

/-- Every morphism space in `DrinfeldDoubleRep k G` is finite-dimensional over $k$. -/
instance instFiniteDimensionalHom (V W : DrinfeldDoubleRep k G) :
    FiniteDimensional k (V ⟶ W) :=
  FiniteDimensional.of_injective ((forget k G).mapLinearMap k) (forget k G).map_injective

end PreadditiveLinear

/-! ### Monoidal Structure -/

section Monoidal

/-- The convolution degree-$g$ projection on $V \otimes W$:
$\sum_{a \in G} p_a^V \otimes p_{a^{-1} g}^W$. -/
noncomputable def tensorProj (V W : DrinfeldDoubleRep k G) (g : G) :
    (V.rep ⊗ W.rep : FDRep k G) →ₗ[k] (V.rep ⊗ W.rep : FDRep k G) :=
  ∑ a : G, TensorProduct.map (V.proj a) (W.proj (a⁻¹ * g))

theorem tensorProj_tmul (V W : DrinfeldDoubleRep k G) (g : G) (v : V) (w : W) :
    tensorProj V W g (v ⊗ₜ[k] w) = ∑ a : G, V.proj a v ⊗ₜ[k] W.proj (a⁻¹ * g) w := by
  change (∑ a : G, TensorProduct.map (V.proj a) (W.proj (a⁻¹ * g))) (v ⊗ₜ[k] w) = _
  simp only [LinearMap.sum_apply, TensorProduct.map_tmul]

omit [Fintype G] in
/-- The degree-$g$ projection on the monoidal unit: $\mathrm{id}$ for $g = 1$ and $0$ otherwise. -/
noncomputable def unitProj (g : G) :
    (𝟙_ (FDRep k G) : FDRep k G) →ₗ[k] (𝟙_ (FDRep k G) : FDRep k G) := by
  classical
  exact if g = 1 then LinearMap.id else 0

omit [Fintype G] in
theorem unitProj_apply (g : G) (c : k) :
    unitProj (k := k) g c =
      let _ := Classical.dec (g = 1)
      if g = 1 then c else 0 := by
  classical
  change (if g = 1 then LinearMap.id else 0) c = _
  split_ifs <;> rfl

/-- The convolution-graded tensor product $V \otimes W$ in `DrinfeldDoubleRep k G`, with degree-$g$
projection $\sum_{a \in G} p_a^V \otimes p_{a^{-1} g}^W$. -/
noncomputable def tensorObj (V W : DrinfeldDoubleRep k G) : DrinfeldDoubleRep k G where
  rep := V.rep ⊗ W.rep
  proj := tensorProj V W
  proj_comp_self g := TensorProduct.ext' (R := k) (M := V.rep) (N := W.rep) fun v w ↦ by
    change tensorProj V W g (tensorProj V W g (v ⊗ₜ[k] w)) = tensorProj V W g (v ⊗ₜ[k] w)
    rw [tensorProj_tmul, map_sum]
    have hinner : ∀ x : G, tensorProj V W g (V.proj x v ⊗ₜ[k] W.proj (x⁻¹ * g) w) =
        ∑ a : G, V.proj a (V.proj x v) ⊗ₜ[k] W.proj (a⁻¹ * g) (W.proj (x⁻¹ * g) w) :=
      fun x ↦ tensorProj_tmul V W g (V.proj x v) (W.proj (x⁻¹ * g) w)
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · rw [V.proj_proj_apply, W.proj_proj_apply]
    · intro b _ hba
      rw [V.proj_proj_apply_of_ne (Ne.symm hba), TensorProduct.zero_tmul]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  proj_comp_of_ne g h hgh := TensorProduct.ext' (R := k) (M := V.rep) (N := W.rep) fun v w ↦ by
    change tensorProj V W g (tensorProj V W h (v ⊗ₜ[k] w)) = 0
    rw [tensorProj_tmul, map_sum]
    have hinner : ∀ x : G, tensorProj V W g (V.proj x v ⊗ₜ[k] W.proj (x⁻¹ * h) w) =
        ∑ a : G, V.proj a (V.proj x v) ⊗ₜ[k] W.proj (a⁻¹ * g) (W.proj (x⁻¹ * h) w) :=
      fun x ↦ tensorProj_tmul V W g (V.proj x v) (W.proj (x⁻¹ * h) w)
    simp_rw [hinner]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hab : b = a
    · subst hab
      have hne : b⁻¹ * g ≠ b⁻¹ * h := fun heq ↦ hgh (mul_left_cancel heq)
      rw [W.proj_proj_apply_of_ne hne, TensorProduct.tmul_zero]
    · rw [V.proj_proj_apply_of_ne hab, TensorProduct.zero_tmul]
  sum_proj := TensorProduct.ext' (R := k) (M := V.rep) (N := W.rep) fun v w ↦ by
    rw [LinearMap.sum_apply, LinearMap.id_apply]
    have hterm : ∀ g : G, tensorProj V W g (v ⊗ₜ[k] w) =
        ∑ a : G, V.proj a v ⊗ₜ[k] W.proj (a⁻¹ * g) w := fun g ↦ tensorProj_tmul V W g v w
    simp_rw [hterm]
    rw [Finset.sum_comm]
    calc
      ∑ a : G, ∑ g : G, V.proj a v ⊗ₜ[k] W.proj (a⁻¹ * g) w
        = ∑ a : G, V.proj a v ⊗ₜ[k] ∑ g : G, W.proj (a⁻¹ * g) w := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [TensorProduct.tmul_sum]
      _ = ∑ a : G, V.proj a v ⊗ₜ[k] w := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have hbij : ∑ g : G, W.proj (a⁻¹ * g) w = ∑ b : G, W.proj b w :=
              Equiv.sum_comp (Equiv.mulLeft a⁻¹) (fun b ↦ W.proj b w)
            rw [hbij, W.sum_proj_apply]
      _ = (∑ a : G, V.proj a v) ⊗ₜ[k] w := by rw [TensorProduct.sum_tmul]
      _ = v ⊗ₜ[k] w := by rw [V.sum_proj_apply]
  proj_conj x h := TensorProduct.ext' (R := k) (M := V.rep) (N := W.rep) fun v w ↦ by
    change (V.rep ⊗ W.rep : FDRep k G).ρ x (tensorProj V W h (v ⊗ₜ[k] w)) =
      tensorProj V W (x * h * x⁻¹) ((V.rep ⊗ W.rep : FDRep k G).ρ x (v ⊗ₜ[k] w))
    rw [tensorProj_tmul, map_sum, FDRep.tensor_ρ, TensorProduct.map_tmul, tensorProj_tmul]
    have hstep : ∀ a : G,
        (V.rep ⊗ W.rep : FDRep k G).ρ x (V.proj a v ⊗ₜ[k] W.proj (a⁻¹ * h) w) =
          V.proj (x * a * x⁻¹) (V.rep.ρ x v) ⊗ₜ[k]
            W.proj ((x * a * x⁻¹)⁻¹ * (x * h * x⁻¹)) (W.rep.ρ x w) := fun a ↦ by
      rw [FDRep.tensor_ρ, TensorProduct.map_tmul, V.ρ_proj_apply, W.ρ_proj_apply]
      congr 2
      group
    refine (Finset.sum_congr rfl fun a _ ↦ hstep a).trans ?_
    exact (Equiv.sum_comp (MulAut.conj x).toEquiv fun b ↦
      V.proj b (V.rep.ρ x v) ⊗ₜ[k] W.proj (b⁻¹ * (x * h * x⁻¹)) (W.rep.ρ x w))

/-- The monoidal unit of `DrinfeldDoubleRep k G`: the trivial one-dimensional representation
concentrated in degree $1 \in G$. -/
noncomputable def tensorUnit : DrinfeldDoubleRep k G where
  rep := 𝟙_ (FDRep k G)
  proj := unitProj
  proj_comp_self g := by
    classical
    simp only [unitProj]
    split_ifs <;> simp
  proj_comp_of_ne g h hgh := by
    classical
    simp only [unitProj]
    split_ifs with hg hh
    · exact absurd (hg.trans hh.symm) hgh
    · simp
    · simp
    · simp
  sum_proj := by
    classical
    simp [unitProj]
  proj_conj x h := by
    classical
    have hiff : x * h * x⁻¹ = 1 ↔ h = 1 := by
      constructor
      · intro hx
        have := congrArg (fun y ↦ x⁻¹ * y * x) hx
        simpa [mul_assoc] using this
      · rintro rfl; simp
    simp only [unitProj, FDRep.tensorUnit_ρ, hiff, LinearMap.comp_id, LinearMap.id_comp]

/-- Left whiskering in `DrinfeldDoubleRep k G`. -/
noncomputable def whiskerLeft (V : DrinfeldDoubleRep k G) {W₁ W₂ : DrinfeldDoubleRep k G}
    (φ : W₁ ⟶ W₂) : tensorObj V W₁ ⟶ tensorObj V W₂ where
  f := V.rep ◁ φ.f
  comm_proj g := TensorProduct.ext' (R := k) (M := V.rep) (N := W₁.rep) fun v w ↦ by
    change (V.rep ◁ φ.f).hom.hom.hom (tensorProj V W₁ g (v ⊗ₜ[k] w)) =
      tensorProj V W₂ g ((V.rep ◁ φ.f).hom.hom.hom (v ⊗ₜ[k] w))
    have hwl : ∀ (x : V) (y : W₁),
        (V.rep ◁ φ.f).hom.hom.hom (x ⊗ₜ[k] y) = x ⊗ₜ[k] φ.f.hom.hom.hom y := fun _ _ ↦ rfl
    rw [tensorProj_tmul, hwl, tensorProj_tmul, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hwl, φ.comm_proj_apply]

/-- Right whiskering in `DrinfeldDoubleRep k G`. -/
noncomputable def whiskerRight {V₁ V₂ : DrinfeldDoubleRep k G} (φ : V₁ ⟶ V₂)
    (W : DrinfeldDoubleRep k G) : tensorObj V₁ W ⟶ tensorObj V₂ W where
  f := φ.f ▷ W.rep
  comm_proj g := TensorProduct.ext' (R := k) (M := V₁.rep) (N := W.rep) fun v w ↦ by
    change (φ.f ▷ W.rep).hom.hom.hom (tensorProj V₁ W g (v ⊗ₜ[k] w)) =
      tensorProj V₂ W g ((φ.f ▷ W.rep).hom.hom.hom (v ⊗ₜ[k] w))
    have hwr : ∀ (x : V₁) (y : W),
        (φ.f ▷ W.rep).hom.hom.hom (x ⊗ₜ[k] y) = φ.f.hom.hom.hom x ⊗ₜ[k] y := fun _ _ ↦ rfl
    rw [tensorProj_tmul, hwr, tensorProj_tmul, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hwr, φ.comm_proj_apply]

/-- Tensor product of morphisms in `DrinfeldDoubleRep k G`. -/
noncomputable def tensorHom {V₁ V₂ W₁ W₂ : DrinfeldDoubleRep k G}
    (φ : V₁ ⟶ V₂) (ψ : W₁ ⟶ W₂) : tensorObj V₁ W₁ ⟶ tensorObj V₂ W₂ where
  f := φ.f ⊗ₘ ψ.f
  comm_proj g := TensorProduct.ext' (R := k) (M := V₁.rep) (N := W₁.rep) fun v w ↦ by
    change (φ.f ⊗ₘ ψ.f).hom.hom.hom (tensorProj V₁ W₁ g (v ⊗ₜ[k] w)) =
      tensorProj V₂ W₂ g ((φ.f ⊗ₘ ψ.f).hom.hom.hom (v ⊗ₜ[k] w))
    have hth : ∀ (x : V₁) (y : W₁),
        (φ.f ⊗ₘ ψ.f).hom.hom.hom (x ⊗ₜ[k] y) =
          φ.f.hom.hom.hom x ⊗ₜ[k] ψ.f.hom.hom.hom y := fun _ _ ↦ rfl
    rw [tensorProj_tmul, hth, tensorProj_tmul, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hth, φ.comm_proj_apply, ψ.comm_proj_apply]

/-- Associator isomorphism in `DrinfeldDoubleRep k G`. -/
noncomputable def associator (U V W : DrinfeldDoubleRep k G) :
    tensorObj (tensorObj U V) W ≅ tensorObj U (tensorObj V W) :=
  isoMk (α_ U.rep V.rep W.rep) fun g ↦
    TensorProduct.ext' (R := k) (M := (U.rep ⊗ V.rep : FDRep k G)) (N := W.rep) fun uv w ↦ by
      induction uv using TensorProduct.inductionOn with
      | add x y hx hy =>
        have hadd : ((x + y) ⊗ₜ[k] w : ↑(U.rep ⊗ V.rep : FDRep k G).V ⊗[k] ↑W.rep.V) =
            (x ⊗ₜ[k] w) + (y ⊗ₜ[k] w) := TensorProduct.add_tmul x y w
        let fL : (↑(U.rep ⊗ V.rep : FDRep k G).V ⊗[k] ↑W.rep.V) →ₗ[k]
            ↑(U.rep ⊗ (V.rep ⊗ W.rep) : FDRep k G).V :=
          (α_ U.rep V.rep W.rep).hom.hom.hom.hom ∘ₗ tensorProj (tensorObj U V) W g
        let fR : (↑(U.rep ⊗ V.rep : FDRep k G).V ⊗[k] ↑W.rep.V) →ₗ[k]
            ↑(U.rep ⊗ (V.rep ⊗ W.rep) : FDRep k G).V :=
          tensorProj U (tensorObj V W) g ∘ₗ (α_ U.rep V.rep W.rep).hom.hom.hom.hom
        change fL ((x + y) ⊗ₜ[k] w) = fR ((x + y) ⊗ₜ[k] w)
        rw [hadd, map_add, map_add]
        exact congrArg₂ (· + ·) hx hy
      | tmul u v =>
        have ha : ∀ (x : U) (y : V) (z : W),
            (α_ U.rep V.rep W.rep).hom.hom.hom.hom ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
              x ⊗ₜ[k] (y ⊗ₜ[k] z) := fun _ _ _ ↦ rfl
        have hL : tensorProj (tensorObj U V) W g ((u ⊗ₜ[k] v) ⊗ₜ[k] w) =
            ∑ a : G, tensorProj U V a (u ⊗ₜ[k] v) ⊗ₜ[k] W.proj (a⁻¹ * g) w :=
          tensorProj_tmul (tensorObj U V) W g (u ⊗ₜ[k] v) w
        have hR : tensorProj U (tensorObj V W) g (u ⊗ₜ[k] (v ⊗ₜ[k] w)) =
            ∑ a : G, U.proj a u ⊗ₜ[k] tensorProj V W (a⁻¹ * g) (v ⊗ₜ[k] w) :=
          tensorProj_tmul U (tensorObj V W) g u (v ⊗ₜ[k] w)
        change (α_ U.rep V.rep W.rep).hom.hom.hom.hom
            (tensorProj (tensorObj U V) W g ((u ⊗ₜ[k] v) ⊗ₜ[k] w)) =
          tensorProj U (tensorObj V W) g
            ((α_ U.rep V.rep W.rep).hom.hom.hom.hom ((u ⊗ₜ[k] v) ⊗ₜ[k] w))
        rw [hL, ha, map_sum]
        refine Eq.trans ?_ hR.symm
        have hinnerL : ∀ a : G,
            (α_ U.rep V.rep W.rep).hom.hom.hom.hom
              (tensorProj U V a (u ⊗ₜ[k] v) ⊗ₜ[k] W.proj (a⁻¹ * g) w) =
              ∑ b : G, U.proj b u ⊗ₜ[k] (V.proj (b⁻¹ * a) v ⊗ₜ[k] W.proj (a⁻¹ * g) w) := fun a ↦ by
          rw [tensorProj_tmul, TensorProduct.sum_tmul, map_sum]
          exact Finset.sum_congr rfl fun b _ ↦ ha ..
        have hinnerR : ∀ a : G,
            U.proj a u ⊗ₜ[k] tensorProj V W (a⁻¹ * g) (v ⊗ₜ[k] w) =
              ∑ c : G, U.proj a u ⊗ₜ[k] (V.proj c v ⊗ₜ[k] W.proj (c⁻¹ * (a⁻¹ * g)) w) := fun a ↦ by
          rw [tensorProj_tmul, TensorProduct.tmul_sum]
        simp_rw [hinnerL, hinnerR]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        refine (Equiv.sum_comp (Equiv.mulLeft b) fun a ↦
          U.proj b u ⊗ₜ[k] (V.proj (b⁻¹ * a) v ⊗ₜ[k] W.proj (a⁻¹ * g) w)).symm.trans ?_
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp [mul_assoc]

/-- Left unitor isomorphism in `DrinfeldDoubleRep k G`. -/
noncomputable def leftUnitor (V : DrinfeldDoubleRep k G) :
    tensorObj (tensorUnit (k := k) (G := G)) V ≅ V :=
  isoMk (λ_ V.rep) fun g ↦
    TensorProduct.ext' (R := k) (M := (𝟙_ (FDRep k G) : FDRep k G)) (N := V.rep) fun c v ↦ by
      classical
      change (λ_ V.rep).hom.hom.hom.hom (tensorProj tensorUnit V g (c ⊗ₜ[k] v)) =
        V.proj g ((λ_ V.rep).hom.hom.hom.hom (c ⊗ₜ[k] v))
      have hc : ∀ (x : k) (w : V),
          (λ_ V.rep).hom.hom.hom.hom (x ⊗ₜ[k] w) = x • w := fun _ _ ↦ rfl
      have hL : tensorProj tensorUnit V g (c ⊗ₜ[k] v) =
          ∑ a : G, unitProj (k := k) a c ⊗ₜ[k] V.proj (a⁻¹ * g) v :=
        tensorProj_tmul tensorUnit V g c v
      rw [hL, map_sum, hc]
      simp_rw [hc, unitProj_apply]
      rw [Finset.sum_eq_single (1 : G)]
      · simp [map_smul]
      · intro a _ ha
        simp [ha]
      · intro h1; exact absurd (Finset.mem_univ 1) h1

/-- Right unitor isomorphism in `DrinfeldDoubleRep k G`. -/
noncomputable def rightUnitor (V : DrinfeldDoubleRep k G) :
    tensorObj V (tensorUnit (k := k) (G := G)) ≅ V :=
  isoMk (ρ_ V.rep) fun g ↦
    TensorProduct.ext' (R := k) (M := V.rep) (N := (𝟙_ (FDRep k G) : FDRep k G)) fun v c ↦ by
      classical
      change (ρ_ V.rep).hom.hom.hom.hom (tensorProj V tensorUnit g (v ⊗ₜ[k] c)) =
        V.proj g ((ρ_ V.rep).hom.hom.hom.hom (v ⊗ₜ[k] c))
      have hc : ∀ (w : V) (x : k),
          (ρ_ V.rep).hom.hom.hom.hom (w ⊗ₜ[k] x) = x • w := fun _ _ ↦ rfl
      have hL : tensorProj V tensorUnit g (v ⊗ₜ[k] c) =
          ∑ a : G, V.proj a v ⊗ₜ[k] unitProj (k := k) (a⁻¹ * g) c :=
        tensorProj_tmul V tensorUnit g v c
      rw [hL, map_sum, hc]
      simp_rw [hc, unitProj_apply]
      rw [Finset.sum_eq_single g]
      · simp [map_smul]
      · intro a _ ha
        have hne : a⁻¹ * g ≠ 1 := fun h ↦ ha (by
          have := congrArg (a * ·) h
          simpa [mul_assoc] using this.symm)
        simp [hne]
      · intro hg; exact absurd (Finset.mem_univ g) hg

/-- Monoidal category structure on `DrinfeldDoubleRep k G`. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (DrinfeldDoubleRep k G) where
  tensorObj := tensorObj
  whiskerLeft V _ _ φ := whiskerLeft V φ
  whiskerRight φ W := whiskerRight φ W
  tensorHom φ ψ := tensorHom φ ψ
  tensorUnit := tensorUnit
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  tensorHom_def φ ψ := hom_ext (MonoidalCategory.tensorHom_def φ.f ψ.f)
  id_tensorHom_id V W := hom_ext (MonoidalCategory.id_tensorHom_id V.rep W.rep)
  tensorHom_comp_tensorHom φ₁ ψ₁ φ₂ ψ₂ :=
    hom_ext (MonoidalCategory.tensorHom_comp_tensorHom φ₁.f ψ₁.f φ₂.f ψ₂.f)
  whiskerLeft_id V W := hom_ext (MonoidalCategory.whiskerLeft_id V.rep W.rep)
  id_whiskerRight V W := hom_ext (MonoidalCategory.id_whiskerRight V.rep W.rep)
  associator_naturality φ₁ φ₂ φ₃ :=
    hom_ext (MonoidalCategory.associator_naturality φ₁.f φ₂.f φ₃.f)
  leftUnitor_naturality φ := hom_ext (MonoidalCategory.leftUnitor_naturality φ.f)
  rightUnitor_naturality φ := hom_ext (MonoidalCategory.rightUnitor_naturality φ.f)
  pentagon W X Y Z := hom_ext (MonoidalCategory.pentagon W.rep X.rep Y.rep Z.rep)
  triangle X Y := hom_ext (MonoidalCategory.triangle X.rep Y.rep)

@[simp]
theorem tensor_rep (V W : DrinfeldDoubleRep k G) : (V ⊗ W).rep = V.rep ⊗ W.rep := rfl

@[simp]
theorem tensorUnit_rep : (𝟙_ (DrinfeldDoubleRep k G)).rep = 𝟙_ (FDRep k G) := rfl

@[simp]
theorem whiskerLeft_f (V : DrinfeldDoubleRep k G) {W₁ W₂ : DrinfeldDoubleRep k G} (φ : W₁ ⟶ W₂) :
    (V ◁ φ).f = V.rep ◁ φ.f := rfl

@[simp]
theorem whiskerRight_f {V₁ V₂ : DrinfeldDoubleRep k G} (φ : V₁ ⟶ V₂) (W : DrinfeldDoubleRep k G) :
    (φ ▷ W).f = φ.f ▷ W.rep := rfl

@[simp]
theorem tensorHom_f {V₁ V₂ W₁ W₂ : DrinfeldDoubleRep k G} (φ : V₁ ⟶ V₂) (ψ : W₁ ⟶ W₂) :
    (φ ⊗ₘ ψ).f = φ.f ⊗ₘ ψ.f := rfl

@[simp]
theorem associator_hom_f (U V W : DrinfeldDoubleRep k G) :
    (α_ U V W).hom.f = (α_ U.rep V.rep W.rep).hom := rfl

@[simp]
theorem associator_inv_f (U V W : DrinfeldDoubleRep k G) :
    (α_ U V W).inv.f = (α_ U.rep V.rep W.rep).inv := rfl

@[simp]
theorem leftUnitor_hom_f (V : DrinfeldDoubleRep k G) :
    (λ_ V).hom.f = (λ_ V.rep).hom := rfl

@[simp]
theorem leftUnitor_inv_f (V : DrinfeldDoubleRep k G) :
    (λ_ V).inv.f = (λ_ V.rep).inv := rfl

@[simp]
theorem rightUnitor_hom_f (V : DrinfeldDoubleRep k G) :
    (ρ_ V).hom.f = (ρ_ V.rep).hom := rfl

@[simp]
theorem rightUnitor_inv_f (V : DrinfeldDoubleRep k G) :
    (ρ_ V).inv.f = (ρ_ V.rep).inv := rfl

/-- Convolution projection formula on pure tensors in `V ⊗ W`. -/
@[grind =]
theorem tensor_proj_tmul (V W : DrinfeldDoubleRep k G) (g : G) (v : V) (w : W) :
    (V ⊗ W).proj g (v ⊗ₜ[k] w) = ∑ a : G, V.proj a v ⊗ₜ[k] W.proj (a⁻¹ * g) w :=
  tensorProj_tmul V W g v w

/-- Degree projection on the monoidal unit `𝟙_ (DrinfeldDoubleRep k G)`. -/
@[grind =]
theorem tensorUnit_proj_apply (g : G) (c : k) :
    (𝟙_ (DrinfeldDoubleRep k G)).proj g c =
      let _ := Classical.dec (g = 1)
      if g = 1 then c else 0 :=
  unitProj_apply g c

/-- Strong monoidal structure on the forgetful functor `DrinfeldDoubleRep k G ⥤ FDRep k G`. -/
noncomputable instance instMonoidalForget : (forget k G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _ }

@[simp]
theorem forget_ε : Functor.LaxMonoidal.ε (forget k G) = 𝟙 (𝟙_ (FDRep k G)) := rfl

@[simp]
theorem forget_μ (V W : DrinfeldDoubleRep k G) :
    Functor.LaxMonoidal.μ (forget k G) V W = 𝟙 (V.rep ⊗ W.rep) := rfl

/-- `DrinfeldDoubleRep k G` is monoidal preadditive. -/
instance instMonoidalPreadditive : MonoidalPreadditive (DrinfeldDoubleRep k G) :=
  monoidalPreadditive_of_faithful (forget k G)

/-- `DrinfeldDoubleRep k G` is monoidal $k$-linear. -/
instance instMonoidalLinear : MonoidalLinear k (DrinfeldDoubleRep k G) :=
  MonoidalLinear.ofFaithful k (forget k G)

end Monoidal

/-! ### Braided Structure -/

section Braided

/-- The Yetter--Drinfeld braiding linear map $c_{V, W} : V \otimes_k W \to W \otimes_k V$ sending
$v \otimes w \mapsto \sum_{g \in G} (\rho_W(g)(w)) \otimes p_g(v)$. -/
noncomputable def braidLinear (V : DrinfeldDoubleRep k G) (W : FDRep k G) :
    (V.rep ⊗ W : FDRep k G) →ₗ[k] (W ⊗ V.rep : FDRep k G) :=
  ∑ g : G, (_root_.TensorProduct.comm k V W).toLinearMap ∘ₗ
    TensorProduct.map (V.proj g) (W.ρ g)

/-- The inverse Yetter--Drinfeld braiding linear map
$c_{V, W}^{-1} : W \otimes_k V \to V \otimes_k W$ sending
$w \otimes v \mapsto \sum_{g \in G} p_g(v) \otimes (\rho_W(g^{-1})(w))$. -/
noncomputable def braidInvLinear (V : DrinfeldDoubleRep k G) (W : FDRep k G) :
    (W ⊗ V.rep : FDRep k G) →ₗ[k] (V.rep ⊗ W : FDRep k G) :=
  ∑ g : G, (_root_.TensorProduct.comm k W V).toLinearMap ∘ₗ
    TensorProduct.map (W.ρ g⁻¹) (V.proj g)

@[grind =]
theorem braidLinear_tmul (V : DrinfeldDoubleRep k G) (W : FDRep k G) (v : V) (w : W) :
    braidLinear V W (v ⊗ₜ[k] w) = ∑ g : G, W.ρ g w ⊗ₜ[k] V.proj g v := by
  simp only [braidLinear, LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  refine Finset.sum_congr rfl fun g _ ↦ rfl

@[grind =]
theorem braidInvLinear_tmul (V : DrinfeldDoubleRep k G) (W : FDRep k G) (w : W) (v : V) :
    braidInvLinear V W (w ⊗ₜ[k] v) = ∑ g : G, V.proj g v ⊗ₜ[k] W.ρ g⁻¹ w := by
  simp only [braidInvLinear, LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  refine Finset.sum_congr rfl fun g _ ↦ rfl

/-- For a homogeneous vector $v \in V_g$, the braiding acts as
$v \otimes w \mapsto (g \cdot w) \otimes v$. -/
theorem braidLinear_tmul_of_mem (V : DrinfeldDoubleRep k G) (W : FDRep k G)
    {g : G} {v : V} (hv : v ∈ V.gradeSubmodule g) (w : W) :
    braidLinear V W (v ⊗ₜ[k] w) = W.ρ g w ⊗ₜ[k] v := by
  rw [braidLinear_tmul, Finset.sum_eq_single g]
  · rw [(V.mem_gradeSubmodule_iff g v).mp hv]
  · intro h _ hhg
    rw [V.proj_apply_eq_zero_of_mem_gradeSubmodule hhg hv, TensorProduct.tmul_zero]
  · intro hg; exact absurd (Finset.mem_univ g) hg

/-- For a homogeneous vector $v \in V_g$, the inverse braiding acts as
$w \otimes v \mapsto v \otimes (g^{-1} \cdot w)$. -/
theorem braidInvLinear_tmul_of_mem (V : DrinfeldDoubleRep k G) (W : FDRep k G)
    {g : G} {v : V} (hv : v ∈ V.gradeSubmodule g) (w : W) :
    braidInvLinear V W (w ⊗ₜ[k] v) = v ⊗ₜ[k] W.ρ g⁻¹ w := by
  rw [braidInvLinear_tmul, Finset.sum_eq_single g]
  · rw [(V.mem_gradeSubmodule_iff g v).mp hv]
  · intro h _ hhg
    rw [V.proj_apply_eq_zero_of_mem_gradeSubmodule hhg hv, TensorProduct.zero_tmul]
  · intro hg; exact absurd (Finset.mem_univ g) hg

theorem braidLinear_comp_braidInvLinear (V : DrinfeldDoubleRep k G) (W : FDRep k G) :
    braidLinear V W ∘ₗ braidInvLinear V W = LinearMap.id :=
  TensorProduct.ext' (R := k) (M := W) (N := V.rep) fun w v ↦ by
    change braidLinear V W (braidInvLinear V W (w ⊗ₜ[k] v)) = w ⊗ₜ[k] v
    rw [braidInvLinear_tmul, map_sum]
    simp_rw [braidLinear_tmul]
    calc
      ∑ g : G, ∑ h : G, W.ρ h (W.ρ g⁻¹ w) ⊗ₜ[k] V.proj h (V.proj g v)
        = ∑ g : G, W.ρ g (W.ρ g⁻¹ w) ⊗ₜ[k] V.proj g (V.proj g v) := by
            refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_eq_single g ?_ ?_
            · intro h _ hhg
              rw [V.proj_proj_apply_of_ne hhg, TensorProduct.tmul_zero]
            · intro hg; exact absurd (Finset.mem_univ g) hg
      _ = ∑ g : G, w ⊗ₜ[k] V.proj g v := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [V.proj_proj_apply, ← mul_apply_eq_comp (W.ρ g), ← map_mul, mul_inv_cancel, map_one,
              one_apply_eq_self]
      _ = w ⊗ₜ[k] ∑ g : G, V.proj g v := by rw [TensorProduct.tmul_sum]
      _ = w ⊗ₜ[k] v := by rw [V.sum_proj_apply]

theorem braidInvLinear_comp_braidLinear (V : DrinfeldDoubleRep k G) (W : FDRep k G) :
    braidInvLinear V W ∘ₗ braidLinear V W = LinearMap.id :=
  TensorProduct.ext' (R := k) (M := V.rep) (N := W) fun v w ↦ by
    change braidInvLinear V W (braidLinear V W (v ⊗ₜ[k] w)) = v ⊗ₜ[k] w
    rw [braidLinear_tmul, map_sum]
    simp_rw [braidInvLinear_tmul]
    calc
      ∑ g : G, ∑ h : G, V.proj h (V.proj g v) ⊗ₜ[k] W.ρ h⁻¹ (W.ρ g w)
        = ∑ g : G, V.proj g (V.proj g v) ⊗ₜ[k] W.ρ g⁻¹ (W.ρ g w) := by
            refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_eq_single g ?_ ?_
            · intro h _ hhg
              rw [V.proj_proj_apply_of_ne hhg, TensorProduct.zero_tmul]
            · intro hg; exact absurd (Finset.mem_univ g) hg
      _ = ∑ g : G, V.proj g v ⊗ₜ[k] w := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [V.proj_proj_apply, ← mul_apply_eq_comp (W.ρ g⁻¹), ← map_mul, inv_mul_cancel,
              map_one, one_apply_eq_self]
      _ = (∑ g : G, V.proj g v) ⊗ₜ[k] w := by rw [TensorProduct.sum_tmul]
      _ = v ⊗ₜ[k] w := by rw [V.sum_proj_apply]

/-- The Yetter--Drinfeld half-braiding isomorphism $V \otimes W \cong W \otimes V$ in `FDRep k G`
for any `V : DrinfeldDoubleRep k G` and `W : FDRep k G`. -/
noncomputable def halfBraidingIso (V : DrinfeldDoubleRep k G) (W : FDRep k G) :
    V.rep ⊗ W ≅ W ⊗ V.rep where
  hom :=
    { hom := ⟨ModuleCat.ofHom (braidLinear V W)⟩
      comm := fun x ↦ FGModuleCat.hom_ext <|
        TensorProduct.ext' (R := k) (M := V.rep) (N := W) fun v w ↦ by
          simp only [FGModuleCat.hom_hom_comp, LinearMap.comp_apply, FDRep.hom_hom_action_ρ]
          change braidLinear V W ((V.rep ⊗ W : FDRep k G).ρ x (v ⊗ₜ[k] w)) =
            (W ⊗ V.rep : FDRep k G).ρ x (braidLinear V W (v ⊗ₜ[k] w))
          rw [braidLinear_tmul, map_sum, FDRep.tensor_ρ, TensorProduct.map_tmul, braidLinear_tmul]
          have hstep : ∀ g : G,
              (W ⊗ V.rep : FDRep k G).ρ x (W.ρ g w ⊗ₜ[k] V.proj g v) =
                W.ρ (x * g * x⁻¹) (W.ρ x w) ⊗ₜ[k] V.proj (x * g * x⁻¹) (V.rep.ρ x v) := fun g ↦ by
            rw [FDRep.tensor_ρ, TensorProduct.map_tmul, V.ρ_proj_apply]
            congr 1
            rw [← mul_apply_eq_comp (W.ρ x), ← mul_apply_eq_comp (W.ρ (x * g * x⁻¹)),
              ← map_mul, ← map_mul]
            congr 2
            group
          simp_rw [hstep]
          exact (Equiv.sum_comp (MulAut.conj x).toEquiv fun h ↦
            W.ρ h (W.ρ x w) ⊗ₜ[k] V.proj h (V.rep.ρ x v)).symm }
  inv :=
    { hom := ⟨ModuleCat.ofHom (braidInvLinear V W)⟩
      comm := fun x ↦ FGModuleCat.hom_ext <|
        TensorProduct.ext' (R := k) (M := W) (N := V.rep) fun w v ↦ by
          simp only [FGModuleCat.hom_hom_comp, LinearMap.comp_apply, FDRep.hom_hom_action_ρ]
          change braidInvLinear V W ((W ⊗ V.rep : FDRep k G).ρ x (w ⊗ₜ[k] v)) =
            (V.rep ⊗ W : FDRep k G).ρ x (braidInvLinear V W (w ⊗ₜ[k] v))
          rw [braidInvLinear_tmul, map_sum, FDRep.tensor_ρ, TensorProduct.map_tmul,
            braidInvLinear_tmul]
          have hstep : ∀ g : G,
              (V.rep ⊗ W : FDRep k G).ρ x (V.proj g v ⊗ₜ[k] W.ρ g⁻¹ w) =
                V.proj (x * g * x⁻¹) (V.rep.ρ x v) ⊗ₜ[k]
                  W.ρ (x * g * x⁻¹)⁻¹ (W.ρ x w) := fun g ↦ by
            rw [FDRep.tensor_ρ, TensorProduct.map_tmul, V.ρ_proj_apply]
            congr 1
            rw [← mul_apply_eq_comp (W.ρ x), ← mul_apply_eq_comp (W.ρ (x * g * x⁻¹)⁻¹),
              ← map_mul, ← map_mul]
            congr 2
            group
          simp_rw [hstep]
          exact (Equiv.sum_comp (MulAut.conj x).toEquiv fun h ↦
            V.proj h (V.rep.ρ x v) ⊗ₜ[k] W.ρ h⁻¹ (W.ρ x w)).symm }
  hom_inv_id := Action.Hom.ext <| FGModuleCat.hom_ext <| braidInvLinear_comp_braidLinear V W
  inv_hom_id := Action.Hom.ext <| FGModuleCat.hom_ext <| braidLinear_comp_braidInvLinear V W

@[grind =]
theorem halfBraidingIso_hom_tmul (V : DrinfeldDoubleRep k G) (W : FDRep k G) (v : V) (w : W) :
    (halfBraidingIso V W).hom.hom.hom.hom (v ⊗ₜ[k] w) = ∑ g : G, W.ρ g w ⊗ₜ[k] V.proj g v :=
  braidLinear_tmul V W v w

@[grind =]
theorem halfBraidingIso_inv_tmul (V : DrinfeldDoubleRep k G) (W : FDRep k G) (w : W) (v : V) :
    (halfBraidingIso V W).inv.hom.hom.hom (w ⊗ₜ[k] v) = ∑ g : G, V.proj g v ⊗ₜ[k] W.ρ g⁻¹ w :=
  braidInvLinear_tmul V W w v

/-- The Yetter--Drinfeld braiding isomorphism $V \otimes W \cong W \otimes V$ in
`DrinfeldDoubleRep k G`. -/
noncomputable def braidingIso (V W : DrinfeldDoubleRep k G) : V ⊗ W ≅ W ⊗ V :=
  isoMk (halfBraidingIso V W.rep) fun h ↦
    TensorProduct.ext' (R := k) (M := V.rep) (N := W.rep) fun v w ↦ by
      change (halfBraidingIso V W.rep).hom.hom.hom.hom (tensorProj V W h (v ⊗ₜ[k] w)) =
        tensorProj W V h ((halfBraidingIso V W.rep).hom.hom.hom.hom (v ⊗ₜ[k] w))
      rw [tensorProj_tmul, halfBraidingIso_hom_tmul, map_sum, map_sum]
      simp_rw [halfBraidingIso_hom_tmul, tensorProj_tmul]
      calc
        ∑ a : G, ∑ g : G, W.rep.ρ g (W.proj (a⁻¹ * h) w) ⊗ₜ[k] V.proj g (V.proj a v)
          = ∑ a : G, W.rep.ρ a (W.proj (a⁻¹ * h) w) ⊗ₜ[k] V.proj a (V.proj a v) := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_eq_single a ?_ ?_
              · intro g _ hga
                rw [V.proj_proj_apply_of_ne hga, TensorProduct.tmul_zero]
              · intro ha; exact absurd (Finset.mem_univ a) ha
        _ = ∑ a : G, W.proj (h * a⁻¹) (W.rep.ρ a w) ⊗ₜ[k] V.proj a v := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [W.ρ_proj_apply, V.proj_proj_apply]
              congr 2
              group
        _ = ∑ b : G, W.proj b (W.rep.ρ (b⁻¹ * h) w) ⊗ₜ[k] V.proj (b⁻¹ * h) v := by
              refine Eq.trans ?_ (Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft h)) fun b ↦
                W.proj b (W.rep.ρ (b⁻¹ * h) w) ⊗ₜ[k] V.proj (b⁻¹ * h) v)
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              simp
        _ = ∑ b : G, ∑ g : G, W.proj b (W.rep.ρ g w) ⊗ₜ[k] V.proj (b⁻¹ * h) (V.proj g v) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              symm
              rw [Finset.sum_eq_single (b⁻¹ * h)]
              · rw [V.proj_proj_apply]
              · intro g _ hgb
                rw [V.proj_proj_apply_of_ne (Ne.symm hgb), TensorProduct.tmul_zero]
              · intro hb; exact absurd (Finset.mem_univ (b⁻¹ * h)) hb
        _ = ∑ g : G, ∑ b : G, W.proj b (W.rep.ρ g w) ⊗ₜ[k] V.proj (b⁻¹ * h) (V.proj g v) :=
              Finset.sum_comm

/-- Braided monoidal category structure on `DrinfeldDoubleRep k G`. -/
noncomputable instance instBraidedCategory : BraidedCategory (DrinfeldDoubleRep k G) where
  braiding := braidingIso
  braiding_naturality_right V W₁ W₂ φ := hom_ext <| Action.Hom.ext <| FGModuleCat.hom_ext <|
    TensorProduct.ext' (R := k) (M := V.rep) (N := W₁.rep) fun v w ↦ by
      have hwl : ∀ (x : V) (y : W₁),
          (V.rep ◁ φ.f).hom.hom.hom (x ⊗ₜ[k] y) = x ⊗ₜ[k] φ.f.hom.hom.hom y := fun _ _ ↦ rfl
      have hwr : ∀ (x : W₁) (y : V),
          (φ.f ▷ V.rep).hom.hom.hom (x ⊗ₜ[k] y) = φ.f.hom.hom.hom x ⊗ₜ[k] y := fun _ _ ↦ rfl
      change (halfBraidingIso V W₂.rep).hom.hom.hom.hom
          ((V.rep ◁ φ.f).hom.hom.hom (v ⊗ₜ[k] w)) =
        (φ.f ▷ V.rep).hom.hom.hom
          ((halfBraidingIso V W₁.rep).hom.hom.hom.hom (v ⊗ₜ[k] w))
      rw [hwl, halfBraidingIso_hom_tmul, halfBraidingIso_hom_tmul, map_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [hwr, φ.comm_ρ_apply]
  braiding_naturality_left {V₁ V₂} φ W := hom_ext <| Action.Hom.ext <| FGModuleCat.hom_ext <|
    TensorProduct.ext' (R := k) (M := V₁.rep) (N := W.rep) fun v w ↦ by
      have hwr : ∀ (x : V₁) (y : W),
          (φ.f ▷ W.rep).hom.hom.hom (x ⊗ₜ[k] y) = φ.f.hom.hom.hom x ⊗ₜ[k] y := fun _ _ ↦ rfl
      have hwl : ∀ (x : W) (y : V₁),
          (W.rep ◁ φ.f).hom.hom.hom (x ⊗ₜ[k] y) = x ⊗ₜ[k] φ.f.hom.hom.hom y := fun _ _ ↦ rfl
      change (halfBraidingIso V₂ W.rep).hom.hom.hom.hom
          ((φ.f ▷ W.rep).hom.hom.hom (v ⊗ₜ[k] w)) =
        (W.rep ◁ φ.f).hom.hom.hom
          ((halfBraidingIso V₁ W.rep).hom.hom.hom.hom (v ⊗ₜ[k] w))
      rw [hwr, halfBraidingIso_hom_tmul, halfBraidingIso_hom_tmul, map_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [hwl, φ.comm_proj_apply]
  hexagon_forward U V W := hom_ext <| Action.Hom.ext <| FGModuleCat.hom_ext <|
    TensorProduct.ext' (R := k) (M := (U.rep ⊗ V.rep : FDRep k G)) (N := W.rep) fun uv w ↦ by
      induction uv using TensorProduct.inductionOn with
      | add x y hx hy =>
        have hadd : ((x + y) ⊗ₜ[k] w : ↑(U.rep ⊗ V.rep : FDRep k G).V ⊗[k] ↑W.rep.V) =
            (x ⊗ₜ[k] w) + (y ⊗ₜ[k] w) := TensorProduct.add_tmul x y w
        let fL : (↑(U.rep ⊗ V.rep : FDRep k G).V ⊗[k] ↑W.rep.V) →ₗ[k]
            ↑(V.rep ⊗ (W.rep ⊗ U.rep) : FDRep k G).V :=
          ((α_ U V W).hom ≫ (braidingIso U (V ⊗ W)).hom ≫ (α_ V W U).hom).f.hom.hom.hom
        let fR : (↑(U.rep ⊗ V.rep : FDRep k G).V ⊗[k] ↑W.rep.V) →ₗ[k]
            ↑(V.rep ⊗ (W.rep ⊗ U.rep) : FDRep k G).V :=
          ((braidingIso U V).hom ▷ W ≫ (α_ V U W).hom ≫ V ◁ (braidingIso U W).hom).f.hom.hom.hom
        change fL ((x + y) ⊗ₜ[k] w) = fR ((x + y) ⊗ₜ[k] w)
        rw [hadd, map_add, map_add]
        exact congrArg₂ (· + ·) hx hy
      | tmul u v =>
        have ha1 : ∀ (x : U) (y : V) (z : W),
            (α_ U.rep V.rep W.rep).hom.hom.hom.hom ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
              x ⊗ₜ[k] (y ⊗ₜ[k] z) := fun _ _ _ ↦ rfl
        have ha2 : ∀ (x : V) (y : W) (z : U),
            (α_ V.rep W.rep U.rep).hom.hom.hom.hom ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
              x ⊗ₜ[k] (y ⊗ₜ[k] z) := fun _ _ _ ↦ rfl
        have ha3 : ∀ (x : V) (y : U) (z : W),
            (α_ V.rep U.rep W.rep).hom.hom.hom.hom ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
              x ⊗ₜ[k] (y ⊗ₜ[k] z) := fun _ _ _ ↦ rfl
        have hwr : ∀ (x : (U.rep ⊗ V.rep : FDRep k G)) (z : W),
            ((halfBraidingIso U V.rep).hom ▷ W.rep).hom.hom.hom (x ⊗ₜ[k] z) =
              (halfBraidingIso U V.rep).hom.hom.hom.hom x ⊗ₜ[k] z := fun _ _ ↦ rfl
        have hwl : ∀ (x : V) (y : (U.rep ⊗ W.rep : FDRep k G)),
            (V.rep ◁ (halfBraidingIso U W.rep).hom).hom.hom.hom (x ⊗ₜ[k] y) =
              x ⊗ₜ[k] (halfBraidingIso U W.rep).hom.hom.hom.hom y := fun _ _ ↦ rfl
        change (α_ V.rep W.rep U.rep).hom.hom.hom.hom
            ((halfBraidingIso U (V.rep ⊗ W.rep)).hom.hom.hom.hom
              ((α_ U.rep V.rep W.rep).hom.hom.hom.hom ((u ⊗ₜ[k] v) ⊗ₜ[k] w))) =
          (V.rep ◁ (halfBraidingIso U W.rep).hom).hom.hom.hom
            ((α_ V.rep U.rep W.rep).hom.hom.hom.hom
              (((halfBraidingIso U V.rep).hom ▷ W.rep).hom.hom.hom ((u ⊗ₜ[k] v) ⊗ₜ[k] w)))
        rw [ha1, halfBraidingIso_hom_tmul, map_sum, hwr, halfBraidingIso_hom_tmul,
          TensorProduct.sum_tmul, map_sum, map_sum]
        have hstep1 : ∀ g : G,
            (α_ V.rep W.rep U.rep).hom.hom.hom.hom
              (((V.rep ⊗ W.rep : FDRep k G).ρ g (v ⊗ₜ[k] w)) ⊗ₜ[k] U.proj g u) =
              V.rep.ρ g v ⊗ₜ[k] (W.rep.ρ g w ⊗ₜ[k] U.proj g u) := fun g ↦ by
          rw [FDRep.tensor_ρ, TensorProduct.map_tmul, ha2]
        have hstep2 : ∀ g : G,
            (V.rep ◁ (halfBraidingIso U W.rep).hom).hom.hom.hom
              ((α_ V.rep U.rep W.rep).hom.hom.hom.hom
                ((V.rep.ρ g v ⊗ₜ[k] U.proj g u) ⊗ₜ[k] w)) =
              V.rep.ρ g v ⊗ₜ[k] ∑ h : G, W.rep.ρ h w ⊗ₜ[k] U.proj h (U.proj g u) := fun g ↦ by
          rw [ha3, hwl, halfBraidingIso_hom_tmul]
        simp_rw [hstep1, hstep2]
        calc
          ∑ g : G, V.rep.ρ g v ⊗ₜ[k] (W.rep.ρ g w ⊗ₜ[k] U.proj g u)
            = ∑ g : G, V.rep.ρ g v ⊗ₜ[k] (W.rep.ρ g w ⊗ₜ[k] U.proj g (U.proj g u)) := by
                refine Finset.sum_congr rfl fun g _ ↦ by rw [U.proj_proj_apply]
          _ = ∑ g : G, ∑ h : G, V.rep.ρ g v ⊗ₜ[k] (W.rep.ρ h w ⊗ₜ[k] U.proj h (U.proj g u)) := by
                refine Finset.sum_congr rfl fun g _ ↦ ?_
                symm
                rw [Finset.sum_eq_single g]
                · intro h _ hhg
                  rw [U.proj_proj_apply_of_ne hhg, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
                · intro hg; exact absurd (Finset.mem_univ g) hg
          _ = ∑ g : G, V.rep.ρ g v ⊗ₜ[k] ∑ h : G, W.rep.ρ h w ⊗ₜ[k] U.proj h (U.proj g u) := by
                refine Finset.sum_congr rfl fun g _ ↦ (TensorProduct.tmul_sum ..).symm
  hexagon_reverse U V W := hom_ext <| Action.Hom.ext <| FGModuleCat.hom_ext <|
    TensorProduct.ext' (R := k) (M := U.rep) (N := (V.rep ⊗ W.rep : FDRep k G)) fun u vw ↦ by
      induction vw using TensorProduct.inductionOn with
      | add x y hx hy =>
        have hadd : (u ⊗ₜ[k] (x + y) : ↑U.rep.V ⊗[k] ↑(V.rep ⊗ W.rep : FDRep k G).V) =
            (u ⊗ₜ[k] x) + (u ⊗ₜ[k] y) := TensorProduct.tmul_add u x y
        let fL : (↑U.rep.V ⊗[k] ↑(V.rep ⊗ W.rep : FDRep k G).V) →ₗ[k]
            ↑((W.rep ⊗ U.rep) ⊗ V.rep : FDRep k G).V :=
          ((α_ U V W).inv ≫ (braidingIso (U ⊗ V) W).hom ≫ (α_ W U V).inv).f.hom.hom.hom
        let fR : (↑U.rep.V ⊗[k] ↑(V.rep ⊗ W.rep : FDRep k G).V) →ₗ[k]
            ↑((W.rep ⊗ U.rep) ⊗ V.rep : FDRep k G).V :=
          (U ◁ (braidingIso V W).hom ≫ (α_ U W V).inv ≫ (braidingIso U W).hom ▷ V).f.hom.hom.hom
        change fL (u ⊗ₜ[k] (x + y)) = fR (u ⊗ₜ[k] (x + y))
        rw [hadd, map_add, map_add]
        exact congrArg₂ (· + ·) hx hy
      | tmul v w =>
        have hai1 : ∀ (x : U) (y : V) (z : W),
            (α_ U.rep V.rep W.rep).inv.hom.hom.hom (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
              (x ⊗ₜ[k] y) ⊗ₜ[k] z := fun _ _ _ ↦ rfl
        have hai2 : ∀ (x : W) (y : U) (z : V),
            (α_ W.rep U.rep V.rep).inv.hom.hom.hom (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
              (x ⊗ₜ[k] y) ⊗ₜ[k] z := fun _ _ _ ↦ rfl
        have hai3 : ∀ (x : U) (y : W) (z : V),
            (α_ U.rep W.rep V.rep).inv.hom.hom.hom (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
              (x ⊗ₜ[k] y) ⊗ₜ[k] z := fun _ _ _ ↦ rfl
        have hwl : ∀ (x : U) (y : (V.rep ⊗ W.rep : FDRep k G)),
            (U.rep ◁ (halfBraidingIso V W.rep).hom).hom.hom.hom (x ⊗ₜ[k] y) =
              x ⊗ₜ[k] (halfBraidingIso V W.rep).hom.hom.hom.hom y := fun _ _ ↦ rfl
        have hwr : ∀ (x : (U.rep ⊗ W.rep : FDRep k G)) (z : V),
            ((halfBraidingIso U W.rep).hom ▷ V.rep).hom.hom.hom (x ⊗ₜ[k] z) =
              (halfBraidingIso U W.rep).hom.hom.hom.hom x ⊗ₜ[k] z := fun _ _ ↦ rfl
        change (α_ W.rep U.rep V.rep).inv.hom.hom.hom
            ((halfBraidingIso (U ⊗ V) W.rep).hom.hom.hom.hom
              ((α_ U.rep V.rep W.rep).inv.hom.hom.hom (u ⊗ₜ[k] (v ⊗ₜ[k] w)))) =
          ((halfBraidingIso U W.rep).hom ▷ V.rep).hom.hom.hom
            ((α_ U.rep W.rep V.rep).inv.hom.hom.hom
              ((U.rep ◁ (halfBraidingIso V W.rep).hom).hom.hom.hom (u ⊗ₜ[k] (v ⊗ₜ[k] w))))
        rw [hai1, hwl, halfBraidingIso_hom_tmul, TensorProduct.tmul_sum, map_sum, map_sum]
        have hstepL : (halfBraidingIso (U ⊗ V) W.rep).hom.hom.hom.hom
              ((u ⊗ₜ[k] v : ↑(U ⊗ V : DrinfeldDoubleRep k G).rep.V) ⊗ₜ[k] w) =
            ∑ g : G, W.rep.ρ g w ⊗ₜ[k] ∑ a : G, U.proj a u ⊗ₜ[k] V.proj (a⁻¹ * g) v := by
          refine (halfBraidingIso_hom_tmul (U ⊗ V) W.rep
            (u ⊗ₜ[k] v : ↑(U ⊗ V : DrinfeldDoubleRep k G).rep.V) w).trans ?_
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [tensor_proj_tmul]
          rfl
        change (α_ W.rep U.rep V.rep).inv.hom.hom.hom
            ((halfBraidingIso (U ⊗ V) W.rep).hom.hom.hom.hom
              (((u ⊗ₜ[k] v : ↑(U ⊗ V : DrinfeldDoubleRep k G).rep.V) ⊗ₜ[k] w))) = _
        rw [hstepL, map_sum]
        have hstep1 : ∀ g : G,
            (α_ W.rep U.rep V.rep).inv.hom.hom.hom
              (W.rep.ρ g w ⊗ₜ[k] ∑ a : G, U.proj a u ⊗ₜ[k] V.proj (a⁻¹ * g) v) =
              ∑ a : G, (W.rep.ρ g w ⊗ₜ[k] U.proj a u) ⊗ₜ[k] V.proj (a⁻¹ * g) v := fun g ↦ by
          rw [TensorProduct.tmul_sum, map_sum]
          refine Finset.sum_congr rfl fun a _ ↦ hai2 ..
        have hstep2 : ∀ b : G,
            ((halfBraidingIso U W.rep).hom ▷ V.rep).hom.hom.hom
              ((α_ U.rep W.rep V.rep).inv.hom.hom.hom
                (u ⊗ₜ[k] (W.rep.ρ b w ⊗ₜ[k] V.proj b v))) =
              (∑ a : G, W.rep.ρ a (W.rep.ρ b w) ⊗ₜ[k] U.proj a u) ⊗ₜ[k] V.proj b v := fun b ↦ by
          rw [hai3, hwr, halfBraidingIso_hom_tmul]
        simp_rw [hstep1, hstep2]
        calc
          ∑ g : G, ∑ a : G, (W.rep.ρ g w ⊗ₜ[k] U.proj a u) ⊗ₜ[k] V.proj (a⁻¹ * g) v
            = ∑ a : G, ∑ g : G, (W.rep.ρ g w ⊗ₜ[k] U.proj a u) ⊗ₜ[k] V.proj (a⁻¹ * g) v :=
                Finset.sum_comm
          _ = ∑ a : G, ∑ b : G, (W.rep.ρ (a * b) w ⊗ₜ[k] U.proj a u) ⊗ₜ[k] V.proj b v := by
                refine Finset.sum_congr rfl fun a _ ↦
                  (Equiv.sum_comp (Equiv.mulLeft a) fun g ↦
                    (W.rep.ρ g w ⊗ₜ[k] U.proj a u) ⊗ₜ[k] V.proj (a⁻¹ * g) v).symm.trans ?_
                refine Finset.sum_congr rfl fun b _ ↦ by simp
          _ = ∑ b : G, ∑ a : G, (W.rep.ρ a (W.rep.ρ b w) ⊗ₜ[k] U.proj a u) ⊗ₜ[k] V.proj b v := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
                  rw [map_mul, mul_apply_eq_comp]
          _ = ∑ b : G, (∑ a : G, W.rep.ρ a (W.rep.ρ b w) ⊗ₜ[k] U.proj a u) ⊗ₜ[k] V.proj b v := by
                refine Finset.sum_congr rfl fun b _ ↦ (TensorProduct.sum_tmul ..).symm

@[grind =]
theorem braiding_hom_tmul (V W : DrinfeldDoubleRep k G) (v : V) (w : W) :
    ((β_ V W).hom.f : V.rep ⊗ W.rep ⟶ W.rep ⊗ V.rep).hom.hom.hom (v ⊗ₜ[k] w) =
      ∑ g : G, W.rep.ρ g w ⊗ₜ[k] V.proj g v :=
  halfBraidingIso_hom_tmul V W.rep v w

@[grind =]
theorem braiding_inv_tmul (V W : DrinfeldDoubleRep k G) (w : W) (v : V) :
    ((β_ V W).inv.f : W.rep ⊗ V.rep ⟶ V.rep ⊗ W.rep).hom.hom.hom (w ⊗ₜ[k] v) =
      ∑ g : G, V.proj g v ⊗ₜ[k] W.rep.ρ g⁻¹ w :=
  halfBraidingIso_inv_tmul V W.rep w v

/-- On a homogeneous vector $v \in V_g$, the braiding in `DrinfeldDoubleRep k G` acts as
$(β_ V W)(v \otimes w) = (g \cdot w) \otimes v$. -/
theorem braiding_hom_tmul_of_mem (V W : DrinfeldDoubleRep k G) {g : G} {v : V}
    (hv : v ∈ V.gradeSubmodule g) (w : W) :
    ((β_ V W).hom.f : V.rep ⊗ W.rep ⟶ W.rep ⊗ V.rep).hom.hom.hom (v ⊗ₜ[k] w) =
      W.rep.ρ g w ⊗ₜ[k] v := by
  rw [braiding_hom_tmul, ← braidLinear_tmul]
  exact braidLinear_tmul_of_mem V W.rep hv w

end Braided

end DrinfeldDoubleRep

end Defs

end FDRep
