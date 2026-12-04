/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import PaperLib.RepresentationTheory.Rep.DrinfeldDouble.Center
public import TauCeti.Algebra.Category.FGModuleCat.Semisimple
public import TauCeti.CategoryTheory.Semisimple.Split
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Induced Irreducible Representations and Finite Semisimplicity of `DrinfeldDoubleRep k G`

This file constructs the induced representations $\mathrm{Ind}_{C_G(g)}^G W$ of the Drinfeld double
$D(G)$ from finite-dimensional representations $W$ of the centralizer $C_G(g)$, establishes
Frobenius reciprocity, classifies all simple objects of `FDRep.DrinfeldDoubleRep k G`, and proves
Maschke's finite semisimplicity theorem when $|G| \ne 0$ in $k$.

## Main definitions

* `FDRep.DrinfeldDoubleRep.gradeRep`: the degree-$g$ component $V_g$ as an object of
  `FDRep k (Subgroup.centralizer {g})`.
* `FDRep.DrinfeldDoubleRep.IndSubmodule`: the space of $C_G(g)$-equivariant functions
  $\varphi : G \to W$ realizing $\mathrm{Ind}_{C_G(g)}^G W$.
* `FDRep.DrinfeldDoubleRep.induced`: the induced $D(G)$-representation
  $\mathrm{Ind}_{C_G(g)}^G W$ with $x \otimes w$ in homogeneous degree $x g x^{-1}$.
* `FDRep.DrinfeldDoubleRep.inducedElem`: the generator $x \otimes w \in \mathrm{Ind}_{C_G(g)}^G W$.
* `FDRep.DrinfeldDoubleRep.inducedHomEquiv`: Frobenius reciprocity
  `Hom_{D(G)}(induced g W, V) ≃ₗ[k] Hom_{C_G(g)}(W, gradeRep V g)`.

## Main results

* `FDRep.DrinfeldDoubleRep.instSimpleInduced`: if `W` is simple over $C_G(g)$, then `induced g W`
  is simple in `DrinfeldDoubleRep k G`.
* `FDRep.DrinfeldDoubleRep.exists_iso_induced`: every simple object of `DrinfeldDoubleRep k G` is
  isomorphic to `induced g W` for some $g \in G$ and simple $W$ over $C_G(g)$.
* `FDRep.DrinfeldDoubleRep.instSplitMonoCategory`: Maschke splitting of monomorphisms when
  `[NeZero (Nat.card G : k)]`.
* `FDRep.DrinfeldDoubleRep.instIsFiniteSemisimpleCategory`: finite semisimplicity of
  `DrinfeldDoubleRep k G` when `[NeZero (Nat.card G : k)]`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace FDRep

namespace DrinfeldDoubleRep

section GroupHelpers

variable {G : Type v} [Group G]

/-- Membership in `Subgroup.centralizer ({g} : Set G)` is commutation with `g`. -/
theorem mem_centralizer_singleton_iff {g x : G} :
    x ∈ Subgroup.centralizer ({g} : Set G) ↔ x * g * x⁻¹ = g := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    have h1 := h g rfl
    calc x * g * x⁻¹ = g * x * x⁻¹ := by rw [h1]
      _ = g := by group
  · intro h y hy
    have hy' : y = g := Set.mem_singleton_iff.mp hy
    rw [hy']
    calc g * x = x * g * x⁻¹ * x := by rw [h]
      _ = x * g := by group

/-- Conjugating `g` by two elements produces the same result iff their ratio centralizes `g`. -/
theorem conj_eq_conj_iff_mem_centralizer {g x y : G} :
    x * g * x⁻¹ = y * g * y⁻¹ ↔ x⁻¹ * y ∈ Subgroup.centralizer ({g} : Set G) := by
  rw [mem_centralizer_singleton_iff]
  constructor
  · intro h
    calc x⁻¹ * y * g * (x⁻¹ * y)⁻¹ = x⁻¹ * (y * g * y⁻¹) * x := by group
      _ = x⁻¹ * (x * g * x⁻¹) * x := by rw [← h]
      _ = g := by group
  · intro h
    calc x * g * x⁻¹ = x * (x⁻¹ * y * g * (x⁻¹ * y)⁻¹) * x⁻¹ := by rw [h]
      _ = y * g * y⁻¹ := by group

/-- Pointwise equivariance of a morphism in `FDRep k G`. -/
private lemma fdrep_hom_comm_apply {k : Type u} [Field k] {A B : FDRep k G} (φ : A ⟶ B) (x : G)
    (a : A) :
    φ.hom.hom.hom (A.ρ x a) = B.ρ x (φ.hom.hom.hom a) :=
  LinearMap.congr_fun (FDRep.hom_hom_hom_comm φ x) a

end GroupHelpers

variable {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]

section CentralizerHelpers

/-- Action of `x` preserves `V.gradeSubmodule g` when `x ∈ C_G(g)`. -/
theorem ρ_mem_gradeSubmodule_of_mem_centralizer (V : DrinfeldDoubleRep k G) {g : G}
    (s : Subgroup.centralizer ({g} : Set G)) {v : V} (hv : v ∈ V.gradeSubmodule g) :
    V.rep.ρ s.1 v ∈ V.gradeSubmodule g := by
  have h1 := V.ρ_mem_gradeSubmodule s.1 g hv
  rwa [mem_centralizer_singleton_iff.mp s.2] at h1

/-- Monomorphisms in `DrinfeldDoubleRep k G` have injective underlying linear maps. -/
theorem injective_of_mono {U V : DrinfeldDoubleRep k G} (f : U ⟶ V) [Mono f] :
    Function.Injective f.f.hom.hom.hom := by
  have hmf : Mono f.f := Functor.map_mono (forget k G) f
  have h0 : ∀ u : U, f.f.hom.hom.hom u = 0 → u = 0 := by
    intro u hu
    let kerRep : Representation k G (LinearMap.ker f.f.hom.hom.hom) :=
      { toFun := fun x ↦
          { toFun := fun z ↦ ⟨U.rep.ρ x z.1, by
              rw [LinearMap.mem_ker, fdrep_hom_comm_apply f.f x z.1,
                LinearMap.mem_ker.mp z.2, map_zero]⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
        map_one' := LinearMap.ext fun _ ↦ Subtype.ext (by simp)
        map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp) }
    let K : FDRep k G := FDRep.ofShrink kerRep
    let eK : Representation.Equiv K.ρ kerRep := FDRep.ofShrinkEquiv kerRep
    let incl : K ⟶ U.rep :=
      { hom := ⟨ModuleCat.ofHom ((LinearMap.ker f.f.hom.hom.hom).subtype ∘ₗ
          eK.toLinearEquiv.toLinearMap)⟩
        comm := fun x ↦ FGModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
          change (eK (K.ρ x z)).1 = U.rep.ρ x (eK z).1
          have h := Representation.IntertwiningMap.isIntertwining
            K.ρ kerRep eK.toIntertwiningMap x z
          exact congrArg Subtype.val h }
    have hcomp : incl ≫ f.f = 0 := Action.Hom.ext <| FGModuleCat.hom_ext <|
      LinearMap.ext fun z ↦ LinearMap.mem_ker.mp (eK z).2
    have hzero : incl = 0 := (cancel_mono f.f).mp (hcomp.trans (Limits.zero_comp.symm))
    have hval := congrArg (fun m : K ⟶ U.rep ↦ m.hom.hom.hom (eK.symm ⟨u, hu⟩)) hzero
    change (eK (eK.symm ⟨u, hu⟩)).1 = 0 at hval
    simpa using hval
  intro a b hab
  have hsub : f.f.hom.hom.hom (a - b) = 0 := by rw [map_sub, hab, sub_self]
  exact sub_eq_zero.mp (h0 (a - b) hsub)

/-- A morphism in `DrinfeldDoubleRep k G` is an isomorphism iff its underlying linear map is
bijective. -/
theorem isIso_iff_bijective {U V : DrinfeldDoubleRep k G} (f : U ⟶ V) :
    IsIso f ↔ Function.Bijective f.f.hom.hom.hom := by
  constructor
  · intro hf
    let e : U ≅ V := asIso f
    have hleft : ∀ u : U, e.inv.f.hom.hom.hom (f.f.hom.hom.hom u) = u := fun u ↦ by
      have hc := congrArg (fun m : U ⟶ U ↦ m.f.hom.hom.hom u) e.hom_inv_id
      exact hc
    have hright : ∀ v : V, f.f.hom.hom.hom (e.inv.f.hom.hom.hom v) = v := fun v ↦ by
      have hc := congrArg (fun m : V ⟶ V ↦ m.f.hom.hom.hom v) e.inv_hom_id
      exact hc
    exact ⟨fun a b h ↦ by rw [← hleft a, ← hleft b, h], fun v ↦ ⟨e.inv.f.hom.hom.hom v, hright v⟩⟩
  · intro hbij
    let eLin : U ≃ₗ[k] V := LinearEquiv.ofBijective f.f.hom.hom.hom hbij
    let eIso : U ≅ V := isoMkOfLinearEquiv eLin
      (fun x u ↦ fdrep_hom_comm_apply f.f x u)
      (fun g u ↦ congrArg (fun m : U →ₗ[k] V ↦ m u) (f.comm_proj g))
    have hfe : f = eIso.hom := hom_ext <| Action.Hom.ext <| FGModuleCat.hom_ext <|
      LinearMap.ext fun _ ↦ rfl
    rw [hfe]
    infer_instance

end CentralizerHelpers

section GradeRep

/-- The `C_G(g)`-representation on the homogeneous degree-$g$ subspace `V.gradeSubmodule g`. -/
noncomputable def gradeSubRep (V : DrinfeldDoubleRep k G) (g : G) :
    Representation k (Subgroup.centralizer ({g} : Set G)) (V.gradeSubmodule g) where
  toFun s :=
    { toFun := fun v ↦ ⟨V.rep.ρ s.1 v.1, ρ_mem_gradeSubmodule_of_mem_centralizer V s v.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  map_one' := LinearMap.ext fun _ ↦ Subtype.ext (by simp)
  map_mul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (by simp)

/-- The homogeneous degree-$g$ component $V_g$ as an object of `FDRep k (Subgroup.centralizer {g})`.
-/
noncomputable def gradeRep (V : DrinfeldDoubleRep k G) (g : G) :
    FDRep k (Subgroup.centralizer ({g} : Set G)) :=
  FDRep.ofShrink (gradeSubRep V g)

/-- Equivalence of `C_G(g)`-representations between `gradeRep V g` and `gradeSubRep V g`. -/
noncomputable def gradeRepEquiv (V : DrinfeldDoubleRep k G) (g : G) :
    Representation.Equiv (gradeRep V g).ρ (gradeSubRep V g) :=
  FDRep.ofShrinkEquiv (gradeSubRep V g)

theorem gradeRepEquiv_apply_symm (V : DrinfeldDoubleRep k G) (g : G)
    (u : V.gradeSubmodule g) :
    gradeRepEquiv V g ((gradeRepEquiv V g).symm u) = u :=
  (gradeRepEquiv V g).toLinearEquiv.apply_symm_apply u

theorem gradeRepEquiv_ρ (V : DrinfeldDoubleRep k G) (g : G)
    (s : Subgroup.centralizer ({g} : Set G)) (w : gradeRep V g) :
    (gradeRepEquiv V g ((gradeRep V g).ρ s w)).1 = V.rep.ρ s.1 (gradeRepEquiv V g w).1 :=
  congrArg Subtype.val
    (Representation.IntertwiningMap.isIntertwining
      (gradeRep V g).ρ (gradeSubRep V g) (gradeRepEquiv V g).toIntertwiningMap s w)

/-- Helper linear map restricting `φ : U ⟶ V` to degree-$g$ submodules. -/
noncomputable def gradeSubMap {U V : DrinfeldDoubleRep k G} (φ : U ⟶ V) (g : G) :
    U.gradeSubmodule g →ₗ[k] V.gradeSubmodule g where
  toFun u := ⟨φ.f.hom.hom.hom u.1, by
    rw [mem_gradeSubmodule_iff]
    have hu : U.proj g u.1 = u.1 := (mem_gradeSubmodule_iff U g u.1).mp u.2
    have hc := congrArg (fun m : U →ₗ[k] V ↦ m u.1) (φ.comm_proj g)
    change φ.f.hom.hom.hom (U.proj g u.1) = V.proj g (φ.f.hom.hom.hom u.1) at hc
    rw [← hc, hu]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Functoriality of `gradeRep _ g` on morphisms of `DrinfeldDoubleRep k G`. -/
noncomputable def gradeRepMap {U V : DrinfeldDoubleRep k G} (φ : U ⟶ V) (g : G) :
    gradeRep U g ⟶ gradeRep V g where
  hom := ⟨ModuleCat.ofHom
    ((gradeRepEquiv V g).symm.toLinearEquiv.toLinearMap ∘ₗ
      gradeSubMap φ g ∘ₗ (gradeRepEquiv U g).toLinearEquiv.toLinearMap)⟩
  comm s := FGModuleCat.hom_ext <| LinearMap.ext fun w ↦ (gradeRepEquiv V g).injective <|
    Subtype.ext <| by
      change (gradeRepEquiv V g ((gradeRepEquiv V g).symm
          (gradeSubMap φ g (gradeRepEquiv U g ((gradeRep U g).ρ s w))))).1 =
        (gradeRepEquiv V g ((gradeRep V g).ρ s ((gradeRepEquiv V g).symm
          (gradeSubMap φ g (gradeRepEquiv U g w))))).1
      rw [gradeRepEquiv_apply_symm, gradeRepEquiv_ρ, gradeRepEquiv_apply_symm]
      change φ.f.hom.hom.hom (gradeRepEquiv U g ((gradeRep U g).ρ s w)).1 =
        V.rep.ρ s.1 (φ.f.hom.hom.hom (gradeRepEquiv U g w).1)
      rw [gradeRepEquiv_ρ, fdrep_hom_comm_apply]

theorem gradeRepMap_apply {U V : DrinfeldDoubleRep k G} (φ : U ⟶ V) (g : G) (w : gradeRep U g) :
    (gradeRepEquiv V g ((gradeRepMap φ g).hom.hom.hom w)).1 =
      φ.f.hom.hom.hom (gradeRepEquiv U g w).1 := by
  change (gradeRepEquiv V g ((gradeRepEquiv V g).symm
    (gradeSubMap φ g (gradeRepEquiv U g w)))).1 = _
  rw [gradeRepEquiv_apply_symm]
  rfl

@[simp]
theorem gradeRepMap_id (V : DrinfeldDoubleRep k G) (g : G) :
    gradeRepMap (𝟙 V) g = 𝟙 (gradeRep V g) :=
  Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun w ↦
    (gradeRepEquiv V g).injective <| Subtype.ext <| by
      change (gradeRepEquiv V g ((gradeRepMap (𝟙 V) g).hom.hom.hom w)).1 = (gradeRepEquiv V g w).1
      rw [gradeRepMap_apply]
      rfl

@[simp]
theorem gradeRepMap_comp {U V W : DrinfeldDoubleRep k G} (φ : U ⟶ V) (ψ : V ⟶ W) (g : G) :
    gradeRepMap (φ ≫ ψ) g = gradeRepMap φ g ≫ gradeRepMap ψ g :=
  Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun w ↦
    (gradeRepEquiv W g).injective <| Subtype.ext <| by
      change (gradeRepEquiv W g ((gradeRepMap (φ ≫ ψ) g).hom.hom.hom w)).1 =
        (gradeRepEquiv W g ((gradeRepMap φ g ≫ gradeRepMap ψ g).hom.hom.hom w)).1
      rw [gradeRepMap_apply, Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
        gradeRepMap_apply, gradeRepMap_apply]
      rfl

@[simp]
theorem gradeRepMap_zero {U V : DrinfeldDoubleRep k G} (g : G) :
    gradeRepMap (0 : U ⟶ V) g = 0 :=
  Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun w ↦
    (gradeRepEquiv V g).injective <| Subtype.ext <| by
      change (gradeRepEquiv V g ((gradeRepMap (0 : U ⟶ V) g).hom.hom.hom w)).1 =
        (gradeRepEquiv V g 0).1
      rw [gradeRepMap_apply, map_zero]
      rfl

@[simp]
theorem gradeRepMap_add {U V : DrinfeldDoubleRep k G} (φ₁ φ₂ : U ⟶ V) (g : G) :
    gradeRepMap (φ₁ + φ₂) g = gradeRepMap φ₁ g + gradeRepMap φ₂ g :=
  Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun w ↦
    (gradeRepEquiv V g).injective <| Subtype.ext <| by
      change (gradeRepEquiv V g ((gradeRepMap (φ₁ + φ₂) g).hom.hom.hom w)).1 =
        (gradeRepEquiv V g ((gradeRepMap φ₁ g).hom.hom.hom w + (gradeRepMap φ₂ g).hom.hom.hom w)).1
      rw [gradeRepMap_apply, map_add, Submodule.coe_add, gradeRepMap_apply, gradeRepMap_apply]
      rfl

@[simp]
theorem gradeRepMap_smul {U V : DrinfeldDoubleRep k G} (c : k) (φ : U ⟶ V) (g : G) :
    gradeRepMap (c • φ) g = c • gradeRepMap φ g :=
  Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun w ↦
    (gradeRepEquiv V g).injective <| Subtype.ext <| by
      change (gradeRepEquiv V g ((gradeRepMap (c • φ) g).hom.hom.hom w)).1 =
        (gradeRepEquiv V g (c • (gradeRepMap φ g).hom.hom.hom w)).1
      rw [gradeRepMap_apply, map_smul, Submodule.coe_smul, gradeRepMap_apply]
      rfl

end GradeRep

section Induced

variable (g : G) (W : FDRep k (Subgroup.centralizer ({g} : Set G)))

/-- Submodule of $C_G(g)$-equivariant functions $\varphi : G \to W$ satisfying
$\varphi(x s) = s^{-1} \cdot \varphi(x)$ for $s \in C_G(g)$, realizing the induced module
$k[G] \otimes_{k[C_G(g)]} W$. -/
def IndSubmodule : Submodule k (G → W) where
  carrier := {φ | ∀ (x : G) (s : Subgroup.centralizer ({g} : Set G)), φ (x * s.1) = W.ρ s⁻¹ (φ x)}
  add_mem' {φ₁ φ₂} h₁ h₂ x s := by
    simp only [Pi.add_apply, h₁ x s, h₂ x s, map_add]
  zero_mem' _ _ := by simp
  smul_mem' c {φ} h x s := by
    simp only [Pi.smul_apply, h x s, map_smul]

omit [Fintype G] in
@[simp]
theorem mem_indSubmodule_iff (φ : G → W) :
    φ ∈ IndSubmodule g W ↔
      ∀ (x : G) (s : Subgroup.centralizer ({g} : Set G)), φ (x * s.1) = W.ρ s⁻¹ (φ x) :=
  Iff.rfl

/-- Left $G$-representation on `IndSubmodule g W` by left translation `(y • φ)(z) = φ(y⁻¹ z)`. -/
def indRep : Representation k G (IndSubmodule g W) where
  toFun y :=
    { toFun := fun φ ↦ ⟨fun z ↦ φ.1 (y⁻¹ * z), fun x s ↦ by
        have := φ.2 (y⁻¹ * x) s
        simpa [mul_assoc] using this⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := LinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ by simp [mul_assoc]

/-- The degree-$t$ projection on `IndSubmodule g W`, restricting support to
$\{z \in G \mid z g z^{-1} = t\}$. -/
noncomputable def indSubProj (t : G) : IndSubmodule g W →ₗ[k] IndSubmodule g W where
  toFun φ :=
    let _ := Classical.decEq G
    ⟨fun z ↦ if z * g * z⁻¹ = t then φ.1 z else 0, fun x s ↦ by
      dsimp only
      have hconj : (x * s.1) * g * (x * s.1)⁻¹ = x * g * x⁻¹ := by
        have hs := mem_centralizer_singleton_iff.mp s.2
        calc x * s.1 * g * (x * s.1)⁻¹ = x * (s.1 * g * s.1⁻¹) * x⁻¹ := by group
          _ = x * g * x⁻¹ := by rw [hs]
      rw [hconj]
      split_ifs with h
      · exact φ.2 x s
      · simp⟩
  map_add' φ₁ φ₂ := by
    classical
    refine Subtype.ext (funext fun z ↦ ?_)
    change (if z * g * z⁻¹ = t then φ₁.1 z + φ₂.1 z else 0) =
      (if z * g * z⁻¹ = t then φ₁.1 z else 0) + (if z * g * z⁻¹ = t then φ₂.1 z else 0)
    split_ifs <;> simp
  map_smul' c φ := by
    classical
    refine Subtype.ext (funext fun z ↦ ?_)
    change (if z * g * z⁻¹ = t then c • φ.1 z else 0) =
      c • (if z * g * z⁻¹ = t then φ.1 z else 0)
    split_ifs <;> simp

omit [Fintype G] in
theorem indSubProj_apply (t : G) (φ : IndSubmodule g W) (z : G) :
    (indSubProj g W t φ).1 z =
      let _ := Classical.decEq G
      if z * g * z⁻¹ = t then φ.1 z else 0 := rfl

/-- Underlying `FDRep k G` of the induced representation `induced g W`. -/
noncomputable def indFDRep : FDRep k G := FDRep.ofShrink (indRep g W)

/-- Underlying equivalence of `G`-representations between `indFDRep g W` and `indRep g W`. -/
noncomputable def indFDRepEquiv : Representation.Equiv (indFDRep g W).ρ (indRep g W) :=
  FDRep.ofShrinkEquiv (indRep g W)

private theorem indFDRepEquiv_apply_symm (φ : IndSubmodule g W) :
    indFDRepEquiv g W ((indFDRepEquiv g W).symm φ) = φ :=
  (indFDRepEquiv g W).toLinearEquiv.apply_symm_apply φ

private theorem indFDRepEquiv_ρ (y : G) (v : indFDRep g W) (z : G) :
    (indFDRepEquiv g W ((indFDRep g W).ρ y v)).1 z = (indFDRepEquiv g W v).1 (y⁻¹ * z) :=
  congrFun (congrArg Subtype.val
    (Representation.IntertwiningMap.isIntertwining
      (indFDRep g W).ρ (indRep g W) (indFDRepEquiv g W).toIntertwiningMap y v)) z

/-- Transported projection on `indFDRep g W`. -/
noncomputable def indProjLin (t : G) : indFDRep g W →ₗ[k] indFDRep g W :=
  (indFDRepEquiv g W).symm.toLinearEquiv.toLinearMap ∘ₗ indSubProj g W t ∘ₗ
    (indFDRepEquiv g W).toLinearEquiv.toLinearMap

private theorem indFDRepEquiv_indProjLin (t : G) (v : indFDRep g W) (z : G) :
    (indFDRepEquiv g W (indProjLin g W t v)).1 z =
      let _ := Classical.decEq G
      if z * g * z⁻¹ = t then (indFDRepEquiv g W v).1 z else 0 := by
  classical
  change (indFDRepEquiv g W ((indFDRepEquiv g W).symm
    (indSubProj g W t (indFDRepEquiv g W v)))).1 z = _
  rw [indFDRepEquiv_apply_symm, indSubProj_apply]

/-- The induced $D(G)$-representation $\mathrm{Ind}_{C_G(g)}^G W$ with $x \otimes w$ in
homogeneous degree $x g x^{-1}$. -/
noncomputable def induced : DrinfeldDoubleRep k G where
  rep := indFDRep g W
  proj := indProjLin g W
  proj_comp_self t := LinearMap.ext fun v ↦ (indFDRepEquiv g W).injective <| Subtype.ext <|
    funext fun z ↦ by
      classical
      change (indFDRepEquiv g W (indProjLin g W t (indProjLin g W t v))).1 z =
        (indFDRepEquiv g W (indProjLin g W t v)).1 z
      rw [indFDRepEquiv_indProjLin, indFDRepEquiv_indProjLin]
      split_ifs <;> rfl
  proj_comp_of_ne t₁ t₂ hne := LinearMap.ext fun v ↦ (indFDRepEquiv g W).injective <|
    Subtype.ext <| funext fun z ↦ by
      classical
      change (indFDRepEquiv g W (indProjLin g W t₁ (indProjLin g W t₂ v))).1 z =
        (indFDRepEquiv g W 0).1 z
      rw [indFDRepEquiv_indProjLin, indFDRepEquiv_indProjLin, map_zero]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hne
      · rfl
      · rfl
  sum_proj := LinearMap.ext fun v ↦ (indFDRepEquiv g W).injective <| Subtype.ext <|
    funext fun z ↦ by
      classical
      rw [LinearMap.sum_apply, LinearMap.id_apply, map_sum, Submodule.coe_sum, Finset.sum_apply]
      change (∑ t : G, (indFDRepEquiv g W (indProjLin g W t v)).1 z) = (indFDRepEquiv g W v).1 z
      simp_rw [indFDRepEquiv_indProjLin]
      rw [Finset.sum_eq_single (z * g * z⁻¹)]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  proj_conj x t := LinearMap.ext fun v ↦ (indFDRepEquiv g W).injective <| Subtype.ext <|
    funext fun z ↦ by
      classical
      change (indFDRepEquiv g W ((indFDRep g W).ρ x (indProjLin g W t v))).1 z =
        (indFDRepEquiv g W (indProjLin g W (x * t * x⁻¹) ((indFDRep g W).ρ x v))).1 z
      rw [indFDRepEquiv_ρ, indFDRepEquiv_indProjLin, indFDRepEquiv_indProjLin, indFDRepEquiv_ρ]
      have hiff : (x⁻¹ * z) * g * (x⁻¹ * z)⁻¹ = t ↔ z * g * z⁻¹ = x * t * x⁻¹ := by
        constructor
        · intro h
          calc z * g * z⁻¹ = x * ((x⁻¹ * z) * g * (x⁻¹ * z)⁻¹) * x⁻¹ := by group
            _ = x * t * x⁻¹ := by rw [h]
        · intro h
          calc (x⁻¹ * z) * g * (x⁻¹ * z)⁻¹ = x⁻¹ * (z * g * z⁻¹) * x := by group
            _ = x⁻¹ * (x * t * x⁻¹) * x := by rw [h]
            _ = t := by group
      simp only [hiff]

/-- Equivalence of `G`-representations between `(induced g W).rep` and `indRep g W`. -/
noncomputable def indEquiv : Representation.Equiv (induced g W).rep.ρ (indRep g W) :=
  indFDRepEquiv g W

theorem indEquiv_apply_symm (φ : IndSubmodule g W) :
    indEquiv g W ((indEquiv g W).symm φ) = φ :=
  (indEquiv g W).toLinearEquiv.apply_symm_apply φ

theorem indEquiv_ρ (y : G) (v : induced g W) (z : G) :
    (indEquiv g W ((induced g W).rep.ρ y v)).1 z = (indEquiv g W v).1 (y⁻¹ * z) :=
  indFDRepEquiv_ρ g W y v z

theorem induced_proj_apply (t : G) (v : induced g W) (z : G) :
    (indEquiv g W ((induced g W).proj t v)).1 z =
      let _ := Classical.decEq G
      if z * g * z⁻¹ = t then (indEquiv g W v).1 z else 0 :=
  indFDRepEquiv_indProjLin g W t v z

/-- Elementary tensor $x \otimes w \in \mathrm{Ind}_{C_G(g)}^G W$ supported on the coset
$x C_G(g)$, taking value $s^{-1} \cdot w$ at $x s$. -/
noncomputable def inducedElem (x : G) (w : W) : induced g W :=
  (indEquiv g W).symm <|
    ⟨fun z ↦
      let _ := Classical.decPred (· ∈ Subgroup.centralizer ({g} : Set G))
      if h : x⁻¹ * z ∈ Subgroup.centralizer ({g} : Set G) then
        W.ρ ⟨x⁻¹ * z, h⟩⁻¹ w
      else 0,
    fun y s ↦ by
      classical
      have hiff : x⁻¹ * (y * s.1) ∈ Subgroup.centralizer ({g} : Set G) ↔
          x⁻¹ * y ∈ Subgroup.centralizer ({g} : Set G) := by
        rw [← mul_assoc]
        exact Subgroup.mul_mem_cancel_right _ s.2
      by_cases hy : x⁻¹ * y ∈ Subgroup.centralizer ({g} : Set G)
      · have hys : x⁻¹ * (y * s.1) ∈ Subgroup.centralizer ({g} : Set G) := hiff.mpr hy
        simp only [hy, hys, ↓reduceDIte]
        have heq : (⟨x⁻¹ * (y * s.1), hys⟩ : Subgroup.centralizer ({g} : Set G))⁻¹ =
            s⁻¹ * ⟨x⁻¹ * y, hy⟩⁻¹ := by
          apply Subtype.ext
          change (x⁻¹ * (y * s.1))⁻¹ = s.1⁻¹ * (x⁻¹ * y)⁻¹
          group
        rw [heq, map_mul, mul_apply_eq_comp]
      · have hys : x⁻¹ * (y * s.1) ∉ Subgroup.centralizer ({g} : Set G) := mt hiff.mp hy
        simp only [hy, hys, ↓reduceDIte, map_zero]⟩

theorem indEquiv_inducedElem (x : G) (w : W) (z : G) :
    (indEquiv g W (inducedElem g W x w)).1 z =
      let _ := Classical.decPred (· ∈ Subgroup.centralizer ({g} : Set G))
      if h : x⁻¹ * z ∈ Subgroup.centralizer ({g} : Set G) then
        W.ρ ⟨x⁻¹ * z, h⟩⁻¹ w
      else 0 := by
  classical
  change (indEquiv g W ((indEquiv g W).symm _)).1 z = _
  rw [indEquiv_apply_symm]

theorem indEquiv_inducedElem_self (x : G) (w : W) :
    (indEquiv g W (inducedElem g W x w)).1 x = w := by
  classical
  rw [indEquiv_inducedElem]
  have h1 : x⁻¹ * x ∈ Subgroup.centralizer ({g} : Set G) := by
    rw [inv_mul_cancel]; exact Subgroup.one_mem _
  simp only [h1, ↓reduceDIte]
  have heq : (⟨x⁻¹ * x, h1⟩ : Subgroup.centralizer ({g} : Set G))⁻¹ = 1 :=
    Subtype.ext (by simp)
  rw [heq, map_one, one_apply_eq_self]

@[simp]
theorem inducedElem_zero (x : G) : inducedElem g W x 0 = 0 := by
  classical
  apply (indEquiv g W).injective
  refine Subtype.ext (funext fun z ↦ ?_)
  change (indEquiv g W (inducedElem g W x 0)).1 z = (indEquiv g W 0).1 z
  rw [indEquiv_inducedElem, map_zero]
  split_ifs <;> simp

theorem inducedElem_add (x : G) (w₁ w₂ : W) :
    inducedElem g W x (w₁ + w₂) = inducedElem g W x w₁ + inducedElem g W x w₂ := by
  classical
  apply (indEquiv g W).injective
  refine Subtype.ext (funext fun z ↦ ?_)
  rw [map_add]
  change (indEquiv g W (inducedElem g W x (w₁ + w₂))).1 z =
    (indEquiv g W (inducedElem g W x w₁)).1 z + (indEquiv g W (inducedElem g W x w₂)).1 z
  simp only [indEquiv_inducedElem]
  split_ifs <;> simp

theorem inducedElem_smul (x : G) (c : k) (w : W) :
    inducedElem g W x (c • w) = c • inducedElem g W x w := by
  classical
  apply (indEquiv g W).injective
  refine Subtype.ext (funext fun z ↦ ?_)
  rw [map_smul]
  change (indEquiv g W (inducedElem g W x (c • w))).1 z =
    c • (indEquiv g W (inducedElem g W x w)).1 z
  simp only [indEquiv_inducedElem]
  split_ifs <;> simp

/-- Equivariance over the centralizer: $(x s) \otimes w = x \otimes (s \cdot w)$ for
$s \in C_G(g)$. -/
theorem inducedElem_mul_centralizer (x : G) (s : Subgroup.centralizer ({g} : Set G)) (w : W) :
    inducedElem g W (x * s.1) w = inducedElem g W x (W.ρ s w) := by
  classical
  apply (indEquiv g W).injective
  refine Subtype.ext (funext fun z ↦ ?_)
  change (indEquiv g W (inducedElem g W (x * s.1) w)).1 z =
    (indEquiv g W (inducedElem g W x (W.ρ s w))).1 z
  simp only [indEquiv_inducedElem]
  have hiff : (x * s.1)⁻¹ * z ∈ Subgroup.centralizer ({g} : Set G) ↔
      x⁻¹ * z ∈ Subgroup.centralizer ({g} : Set G) := by
    have hmul : (x * s.1)⁻¹ * z = s.1⁻¹ * (x⁻¹ * z) := by group
    rw [hmul]
    exact Subgroup.mul_mem_cancel_left _ (Subgroup.inv_mem _ s.2)
  by_cases hz : x⁻¹ * z ∈ Subgroup.centralizer ({g} : Set G)
  · have hzs : (x * s.1)⁻¹ * z ∈ Subgroup.centralizer ({g} : Set G) := hiff.mpr hz
    simp only [hz, hzs, ↓reduceDIte]
    have heq : (⟨(x * s.1)⁻¹ * z, hzs⟩ : Subgroup.centralizer ({g} : Set G))⁻¹ =
        ⟨x⁻¹ * z, hz⟩⁻¹ * s := by
      apply Subtype.ext
      change ((x * s.1)⁻¹ * z)⁻¹ = (x⁻¹ * z)⁻¹ * s.1
      group
    rw [heq, map_mul, mul_apply_eq_comp]
  · have hzs : (x * s.1)⁻¹ * z ∉ Subgroup.centralizer ({g} : Set G) := mt hiff.mp hz
    simp only [hz, hzs, ↓reduceDIte]

/-- Left $G$-action on generators: $y \cdot (x \otimes w) = (y x) \otimes w$. -/
theorem induced_ρ_inducedElem (y x : G) (w : W) :
    (induced g W).rep.ρ y (inducedElem g W x w) = inducedElem g W (y * x) w := by
  classical
  apply (indEquiv g W).injective
  refine Subtype.ext (funext fun z ↦ ?_)
  change (indEquiv g W ((induced g W).rep.ρ y (inducedElem g W x w))).1 z =
    (indEquiv g W (inducedElem g W (y * x) w)).1 z
  rw [indEquiv_ρ, indEquiv_inducedElem, indEquiv_inducedElem]
  have heq : x⁻¹ * (y⁻¹ * z) = (y * x)⁻¹ * z := by group
  by_cases h1 : x⁻¹ * (y⁻¹ * z) ∈ Subgroup.centralizer ({g} : Set G)
  · have h2 : (y * x)⁻¹ * z ∈ Subgroup.centralizer ({g} : Set G) := heq ▸ h1
    simp only [h1, h2, ↓reduceDIte]
    have hsub : (⟨x⁻¹ * (y⁻¹ * z), h1⟩ : Subgroup.centralizer ({g} : Set G)) =
        ⟨(y * x)⁻¹ * z, h2⟩ := Subtype.ext heq
    rw [hsub]
  · have h2 : (y * x)⁻¹ * z ∉ Subgroup.centralizer ({g} : Set G) := heq ▸ h1
    simp only [h1, h2, ↓reduceDIte]

/-- Homogeneous grading of generators: $x \otimes w$ lies in degree $x g x^{-1}$. -/
theorem induced_proj_inducedElem (t x : G) (w : W) :
    (induced g W).proj t (inducedElem g W x w) =
      let _ := Classical.decEq G
      if x * g * x⁻¹ = t then inducedElem g W x w else 0 := by
  classical
  apply (indEquiv g W).injective
  refine Subtype.ext (funext fun z ↦ ?_)
  change (indEquiv g W ((induced g W).proj t (inducedElem g W x w))).1 z =
    (indEquiv g W (if x * g * x⁻¹ = t then inducedElem g W x w else 0)).1 z
  rw [induced_proj_apply, indEquiv_inducedElem]
  by_cases h : x⁻¹ * z ∈ Subgroup.centralizer ({g} : Set G)
  · have hconj : z * g * z⁻¹ = x * g * x⁻¹ :=
      (conj_eq_conj_iff_mem_centralizer.mpr h).symm
    simp only [h, ↓reduceDIte, hconj]
    split_ifs with ht
    · rw [indEquiv_inducedElem]; simp [h]
    · simp
  · simp only [h, ↓reduceDIte, ite_self]
    split_ifs with ht
    · rw [indEquiv_inducedElem]; simp [h]
    · simp

theorem inducedElem_mem_gradeSubmodule (x : G) (w : W) :
    inducedElem g W x w ∈ (induced g W).gradeSubmodule (x * g * x⁻¹) := by
  classical
  rw [mem_gradeSubmodule_iff, induced_proj_inducedElem]
  simp

/-- Coset decomposition of any element of `induced g W`. -/
theorem induced_sum_cosets (v : induced g W) :
    let _ : Fintype (G ⧸ Subgroup.centralizer ({g} : Set G)) := Fintype.ofFinite _
    ∑ q : G ⧸ Subgroup.centralizer ({g} : Set G),
      inducedElem g W q.out ((indEquiv g W v).1 q.out) = v := by
  classical
  let _ : Fintype (G ⧸ Subgroup.centralizer ({g} : Set G)) := Fintype.ofFinite _
  apply (indEquiv g W).injective
  rw [map_sum]
  refine Subtype.ext (funext fun z ↦ ?_)
  rw [Submodule.coe_sum, Finset.sum_apply]
  change (∑ q : G ⧸ Subgroup.centralizer ({g} : Set G),
      (indEquiv g W (inducedElem g W q.out ((indEquiv g W v).1 q.out))).1 z) =
    (indEquiv g W v).1 z
  rw [Finset.sum_eq_single (QuotientGroup.mk z)]
  · rw [indEquiv_inducedElem]
    set x := (QuotientGroup.mk z : G ⧸ Subgroup.centralizer ({g} : Set G)).out
    have hq : (QuotientGroup.mk x : G ⧸ Subgroup.centralizer ({g} : Set G)) =
        QuotientGroup.mk z := QuotientGroup.out_eq' _
    have hmem : x⁻¹ * z ∈ Subgroup.centralizer ({g} : Set G) :=
      (QuotientGroup.eq).mp hq
    simp only [hmem, ↓reduceDIte]
    have hmul : x * (x⁻¹ * z) = z := by group
    have h2 := (indEquiv g W v).2 x ⟨x⁻¹ * z, hmem⟩
    rw [hmul] at h2
    exact h2.symm
  · intro q _ hq
    rw [indEquiv_inducedElem]
    have hnot : q.out⁻¹ * z ∉ Subgroup.centralizer ({g} : Set G) := by
      intro hmem
      apply hq
      have h1 : (QuotientGroup.mk q.out : G ⧸ Subgroup.centralizer ({g} : Set G)) =
          QuotientGroup.mk z := QuotientGroup.eq.mpr hmem
      rwa [QuotientGroup.out_eq'] at h1
    simp [hnot]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Two linear maps out of `induced g W` agreeing on all generators `inducedElem g W x w` are
equal. -/
theorem induced_linearMap_ext {M : Type*} [AddCommGroup M] [Module k M]
    {φ₁ φ₂ : induced g W →ₗ[k] M}
    (h : ∀ (x : G) (w : W), φ₁ (inducedElem g W x w) = φ₂ (inducedElem g W x w)) :
    φ₁ = φ₂ := by
  let _ : Fintype (G ⧸ Subgroup.centralizer ({g} : Set G)) := Fintype.ofFinite _
  apply LinearMap.ext
  intro v
  rw [← induced_sum_cosets g W v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ h q.out _

/-- Helper linear map `W →ₗ[k] gradeRep (induced g W) g` sending `w ↦ 1 ⊗ w`. -/
noncomputable def toGradeRepInducedLin : W →ₗ[k] gradeRep (induced g W) g :=
  (gradeRepEquiv (induced g W) g).symm.toLinearEquiv.toLinearMap ∘ₗ
    { toFun := fun w ↦ ⟨inducedElem g W 1 w, by
        simpa using inducedElem_mem_gradeSubmodule g W 1 w⟩
      map_add' := fun _ _ ↦ Subtype.ext (inducedElem_add g W 1 _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (inducedElem_smul g W 1 _ _) }

/-- The canonical isomorphism `W ≅ gradeRep (induced g W) g`. -/
noncomputable def gradeRepInducedIso : W ≅ gradeRep (induced g W) g :=
  let e : W ≃ₗ[k] gradeRep (induced g W) g :=
    LinearEquiv.ofBijective (toGradeRepInducedLin g W)
      ⟨fun w₁ w₂ heq ↦ by
        have h1 := congrArg (fun z ↦ (indEquiv g W (gradeRepEquiv (induced g W) g z).1).1 1) heq
        change (indEquiv g W (gradeRepEquiv (induced g W) g
            ((gradeRepEquiv (induced g W) g).symm ⟨inducedElem g W 1 w₁, _⟩)).1).1 1 =
          (indEquiv g W (gradeRepEquiv (induced g W) g
            ((gradeRepEquiv (induced g W) g).symm ⟨inducedElem g W 1 w₂, _⟩)).1).1 1 at h1
        rw [gradeRepEquiv_apply_symm, gradeRepEquiv_apply_symm,
          indEquiv_inducedElem_self, indEquiv_inducedElem_self] at h1
        exact h1,
       fun u ↦ by
        classical
        refine ⟨(indEquiv g W (gradeRepEquiv (induced g W) g u).1).1 1, ?_⟩
        apply (gradeRepEquiv (induced g W) g).injective
        change gradeRepEquiv (induced g W) g
            ((gradeRepEquiv (induced g W) g).symm ⟨inducedElem g W 1 _, _⟩) = _
        rw [gradeRepEquiv_apply_symm]
        apply Subtype.ext
        apply (indEquiv g W).injective
        refine Subtype.ext (funext fun z ↦ ?_)
        change (indEquiv g W (inducedElem g W 1
            ((indEquiv g W (gradeRepEquiv (induced g W) g u).1).1 1))).1 z =
          (indEquiv g W (gradeRepEquiv (induced g W) g u).1).1 z
        rw [indEquiv_inducedElem]
        have hu := (mem_gradeSubmodule_iff (induced g W) g
          (gradeRepEquiv (induced g W) g u).1).mp (gradeRepEquiv (induced g W) g u).2
        have hproj : (indEquiv g W (gradeRepEquiv (induced g W) g u).1).1 z =
            if z * g * z⁻¹ = g then
              (indEquiv g W (gradeRepEquiv (induced g W) g u).1).1 z else 0 := by
          rw [← induced_proj_apply, hu]
        by_cases hz : (1 : G)⁻¹ * z ∈ Subgroup.centralizer ({g} : Set G)
        · simp only [hz, ↓reduceDIte]
          have h2 := (indEquiv g W (gradeRepEquiv (induced g W) g u).1).2 1 ⟨(1 : G)⁻¹ * z, hz⟩
          simpa using h2.symm
        · simp only [hz, ↓reduceDIte]
          have hz' : z ∉ Subgroup.centralizer ({g} : Set G) := by simpa using hz
          have hne : z * g * z⁻¹ ≠ g := fun heq ↦ hz' (mem_centralizer_singleton_iff.mpr heq)
          rw [hproj]
          simp [hne]⟩
  have hcomm : ∀ (s : Subgroup.centralizer ({g} : Set G)) (w : W),
      e (W.ρ s w) = (gradeRep (induced g W) g).ρ s (e w) := fun s w ↦
    (gradeRepEquiv (induced g W) g).injective <| Subtype.ext <| by
      change (gradeRepEquiv (induced g W) g ((gradeRepEquiv (induced g W) g).symm
          ⟨inducedElem g W 1 (W.ρ s w), _⟩)).1 =
        (gradeRepEquiv (induced g W) g ((gradeRep (induced g W) g).ρ s
          ((gradeRepEquiv (induced g W) g).symm ⟨inducedElem g W 1 w, _⟩))).1
      rw [gradeRepEquiv_apply_symm, gradeRepEquiv_ρ, gradeRepEquiv_apply_symm,
        induced_ρ_inducedElem, mul_one, ← one_mul s.1, inducedElem_mul_centralizer]
  { hom :=
      { hom := ⟨ModuleCat.ofHom e.toLinearMap⟩
        comm := fun s ↦ FGModuleCat.hom_ext <| LinearMap.ext fun w ↦ hcomm s w }
    inv :=
      { hom := ⟨ModuleCat.ofHom e.symm.toLinearMap⟩
        comm := fun s ↦ FGModuleCat.hom_ext <| LinearMap.ext fun u ↦ e.injective <| by
          change e (e.symm ((gradeRep (induced g W) g).ρ s u)) =
            e (W.ρ s (e.symm u))
          rw [LinearEquiv.apply_symm_apply, hcomm, LinearEquiv.apply_symm_apply] }
    hom_inv_id := Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun w ↦
      e.symm_apply_apply w
    inv_hom_id := Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun u ↦
      e.apply_symm_apply u }

theorem gradeRepEquiv_gradeRepInducedIso_hom (w : W) :
    (gradeRepEquiv (induced g W) g ((gradeRepInducedIso g W).hom.hom.hom.hom w)).1 =
      inducedElem g W 1 w := by
  change (gradeRepEquiv (induced g W) g
    ((gradeRepEquiv (induced g W) g).symm ⟨inducedElem g W 1 w, _⟩)).1 = _
  rw [gradeRepEquiv_apply_symm]

/-- Helper linear map for Frobenius reciprocity inverse `induced g W →ₗ[k] V`. -/
noncomputable def inducedFromGradeLin (V : DrinfeldDoubleRep k G) (ψ : W ⟶ gradeRep V g) :
    induced g W →ₗ[k] V :=
  let _ : Fintype (G ⧸ Subgroup.centralizer ({g} : Set G)) := Fintype.ofFinite _
  ∑ q : G ⧸ Subgroup.centralizer ({g} : Set G),
    V.rep.ρ q.out ∘ₗ (V.gradeSubmodule g).subtype ∘ₗ
      (gradeRepEquiv V g).toLinearEquiv.toLinearMap ∘ₗ ψ.hom.hom.hom ∘ₗ
      LinearMap.proj (R := k) (φ := fun _ : G ↦ W) q.out ∘ₗ
      (IndSubmodule g W).subtype ∘ₗ (indEquiv g W).toLinearEquiv.toLinearMap

theorem inducedFromGradeLin_inducedElem (V : DrinfeldDoubleRep k G) (ψ : W ⟶ gradeRep V g)
    (x : G) (w : W) :
    inducedFromGradeLin g W V ψ (inducedElem g W x w) =
      V.rep.ρ x (gradeRepEquiv V g (ψ.hom.hom.hom w)).1 := by
  classical
  let _ : Fintype (G ⧸ Subgroup.centralizer ({g} : Set G)) := Fintype.ofFinite _
  unfold inducedFromGradeLin
  rw [LinearMap.sum_apply]
  change (∑ q : G ⧸ Subgroup.centralizer ({g} : Set G),
      V.rep.ρ q.out (gradeRepEquiv V g
        (ψ.hom.hom.hom ((indEquiv g W (inducedElem g W x w)).1 q.out))).1) = _
  rw [Finset.sum_eq_single (QuotientGroup.mk x)]
  · rw [indEquiv_inducedElem]
    set y := (QuotientGroup.mk x : G ⧸ Subgroup.centralizer ({g} : Set G)).out
    have hq : (QuotientGroup.mk x : G ⧸ Subgroup.centralizer ({g} : Set G)) =
        QuotientGroup.mk y := (QuotientGroup.out_eq' _).symm
    have hmem : x⁻¹ * y ∈ Subgroup.centralizer ({g} : Set G) := QuotientGroup.eq.mp hq
    simp only [hmem, ↓reduceDIte]
    rw [fdrep_hom_comm_apply ψ _ w, gradeRepEquiv_ρ, ← mul_apply_eq_comp, ← map_mul]
    have hmul : y * (⟨x⁻¹ * y, hmem⟩ : Subgroup.centralizer ({g} : Set G))⁻¹.1 = x := by
      change y * (x⁻¹ * y)⁻¹ = x
      group
    rw [hmul]
  · intro q _ hq
    rw [indEquiv_inducedElem]
    have hnot : x⁻¹ * q.out ∉ Subgroup.centralizer ({g} : Set G) := by
      intro hmem
      apply hq
      have h1 : (QuotientGroup.mk x : G ⧸ Subgroup.centralizer ({g} : Set G)) =
          QuotientGroup.mk q.out := QuotientGroup.eq.mpr hmem
      rw [QuotientGroup.out_eq'] at h1
      exact h1.symm
    simp [hnot]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Frobenius reciprocity: $D(G)$-morphisms from `induced g W` to `V` correspond linearly to
$C_G(g)$-morphisms from `W` to `gradeRep V g`. -/
noncomputable def inducedHomEquiv (V : DrinfeldDoubleRep k G) :
    (induced g W ⟶ V) ≃ₗ[k] (W ⟶ gradeRep V g) where
  toFun φ := (gradeRepInducedIso g W).hom ≫ gradeRepMap φ g
  map_add' φ₁ φ₂ := by
    rw [gradeRepMap_add, Preadditive.comp_add]
  map_smul' c φ := by
    change (gradeRepInducedIso g W).hom ≫ gradeRepMap (c • φ) g =
      c • ((gradeRepInducedIso g W).hom ≫ gradeRepMap φ g)
    rw [gradeRepMap_smul, Linear.comp_smul]
  invFun ψ :=
    { f :=
        { hom := ⟨ModuleCat.ofHom (inducedFromGradeLin g W V ψ)⟩
          comm := fun y ↦ FGModuleCat.hom_ext <| induced_linearMap_ext g W fun x w ↦ by
            change inducedFromGradeLin g W V ψ ((induced g W).rep.ρ y (inducedElem g W x w)) =
              V.rep.ρ y (inducedFromGradeLin g W V ψ (inducedElem g W x w))
            rw [induced_ρ_inducedElem, inducedFromGradeLin_inducedElem,
              inducedFromGradeLin_inducedElem, map_mul, mul_apply_eq_comp] }
      comm_proj := fun t ↦ induced_linearMap_ext g W fun x w ↦ by
        classical
        change inducedFromGradeLin g W V ψ ((induced g W).proj t (inducedElem g W x w)) =
          V.proj t (inducedFromGradeLin g W V ψ (inducedElem g W x w))
        rw [inducedFromGradeLin_inducedElem, induced_proj_inducedElem]
        have hmem : V.rep.ρ x (gradeRepEquiv V g (ψ.hom.hom.hom w)).1 ∈
            V.gradeSubmodule (x * g * x⁻¹) :=
          V.ρ_mem_gradeSubmodule x g (gradeRepEquiv V g (ψ.hom.hom.hom w)).2
        split_ifs with ht
        · subst ht
          rw [inducedFromGradeLin_inducedElem]
          exact ((mem_gradeSubmodule_iff V (x * g * x⁻¹) _).mp hmem).symm
        · rw [map_zero]
          exact (V.proj_apply_eq_zero_of_mem_gradeSubmodule (Ne.symm ht) hmem).symm }
  left_inv φ := hom_ext <| Action.Hom.ext <| FGModuleCat.hom_ext <|
    induced_linearMap_ext g W fun x w ↦ by
      change inducedFromGradeLin g W V ((gradeRepInducedIso g W).hom ≫ gradeRepMap φ g)
          (inducedElem g W x w) = φ.f.hom.hom.hom (inducedElem g W x w)
      rw [inducedFromGradeLin_inducedElem, Action.comp_hom, FGModuleCat.hom_hom_comp,
        LinearMap.comp_apply, gradeRepMap_apply, gradeRepEquiv_gradeRepInducedIso_hom,
        ← fdrep_hom_comm_apply φ.f x, induced_ρ_inducedElem, mul_one]
  right_inv ψ := Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun w ↦
    (gradeRepEquiv V g).injective <| Subtype.ext <| by
      rw [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
      change (gradeRepEquiv V g ((gradeRepMap _ g).hom.hom.hom
          ((gradeRepInducedIso g W).hom.hom.hom.hom w))).1 =
        (gradeRepEquiv V g (ψ.hom.hom.hom w)).1
      rw [gradeRepMap_apply, gradeRepEquiv_gradeRepInducedIso_hom]
      exact (inducedFromGradeLin_inducedElem g W V ψ 1 w).trans (by rw [map_one, one_apply_eq_self])

@[simp]
theorem inducedHomEquiv_apply (V : DrinfeldDoubleRep k G) (φ : induced g W ⟶ V) :
    inducedHomEquiv g W V φ = (gradeRepInducedIso g W).hom ≫ gradeRepMap φ g := rfl

theorem inducedHomEquiv_symm_apply (V : DrinfeldDoubleRep k G) (ψ : W ⟶ gradeRep V g)
    (x : G) (w : W) :
    ((inducedHomEquiv g W V).symm ψ).f.hom.hom.hom (inducedElem g W x w) =
      V.rep.ρ x (gradeRepEquiv V g (ψ.hom.hom.hom w)).1 :=
  inducedFromGradeLin_inducedElem g W V ψ x w

end Induced

section Classification

/-- If `W` is a simple `C_G(g)`-representation, then `induced g W` is a simple object of
`DrinfeldDoubleRep k G`. -/
instance instSimpleInduced (g : G) (W : FDRep k (Subgroup.centralizer ({g} : Set G)))
    [Simple W] : Simple (induced g W) := by
  have hIrr := FDRep.isIrreducible_of_simple W
  have hNontrivW : Nontrivial W := hIrr.nontrivial
  have hNotZero : ¬Limits.IsZero (induced g W) := by
    intro hZ
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hid : 𝟙 (induced g W) = 0 := hZ.eq_of_src _ _
    have h0 := congrArg (fun m : induced g W ⟶ induced g W ↦
      (indEquiv g W (m.f.hom.hom.hom (inducedElem g W 1 w))).1 1) hid
    change (indEquiv g W (inducedElem g W 1 w)).1 1 = (indEquiv g W 0).1 1 at h0
    rw [indEquiv_inducedElem_self, map_zero] at h0
    exact hw h0
  refine ⟨fun {U} ι hι ↦ ⟨fun _ h0 ↦ hNotZero (Limits.IsZero.of_epi_eq_zero ι h0),
    fun hne ↦ ?_⟩⟩
  have hinj : Function.Injective ι.f.hom.hom.hom := injective_of_mono ι
  have hexU : ∃ u : U, ι.f.hom.hom.hom u ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (hom_ext <| Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext h)
  obtain ⟨u₀, hu₀⟩ := hexU
  have hexT : ∃ t : G, (indEquiv g W (ι.f.hom.hom.hom u₀)).1 t ≠ 0 := by
    by_contra h
    push Not at h
    exact hu₀ ((indEquiv g W).injective (by
      rw [map_zero]
      exact Subtype.ext (funext h)))
  obtain ⟨x₀, hx₀⟩ := hexT
  let ι_g : gradeRep U g ⟶ W := gradeRepMap ι g ≫ (gradeRepInducedIso g W).inv
  have hιg_ne : ι_g ≠ 0 := by
    intro hzero
    let u₁ : gradeRep U g := (gradeRepEquiv U g).symm
      ⟨U.proj g (U.rep.ρ x₀⁻¹ u₀), U.proj_mem_gradeSubmodule g _⟩
    have hval := congrArg (fun m : gradeRep U g ⟶ W ↦
      (indEquiv g W (gradeRepEquiv (induced g W) g
        ((gradeRepInducedIso g W).hom.hom.hom.hom (m.hom.hom.hom u₁))).1).1 1) hzero
    have hL : (gradeRepInducedIso g W).hom.hom.hom.hom (ι_g.hom.hom.hom u₁) =
        (gradeRepMap ι g).hom.hom.hom u₁ :=
      congrArg (fun m : gradeRep U g ⟶ gradeRep (induced g W) g ↦ m.hom.hom.hom u₁)
        (show ι_g ≫ (gradeRepInducedIso g W).hom = gradeRepMap ι g by simp [ι_g])
    rw [hL, gradeRepMap_apply] at hval
    change (indEquiv g W (ι.f.hom.hom.hom (gradeRepEquiv U g u₁).1)).1 1 =
      (indEquiv g W (gradeRepEquiv (induced g W) g
        ((gradeRepInducedIso g W).hom.hom.hom.hom 0)).1).1 1 at hval
    rw [map_zero, map_zero, Submodule.coe_zero, map_zero] at hval
    have hu1 : (gradeRepEquiv U g u₁).1 = U.proj g (U.rep.ρ x₀⁻¹ u₀) := by
      dsimp only [u₁]
      rw [gradeRepEquiv_apply_symm]
    rw [hu1] at hval
    have hcomm := congrArg (fun m : U →ₗ[k] induced g W ↦ m (U.rep.ρ x₀⁻¹ u₀)) (ι.comm_proj g)
    change ι.f.hom.hom.hom (U.proj g (U.rep.ρ x₀⁻¹ u₀)) =
      (induced g W).proj g (ι.f.hom.hom.hom (U.rep.ρ x₀⁻¹ u₀)) at hcomm
    rw [hcomm, induced_proj_apply] at hval
    simp only [one_mul, inv_one, mul_one, ↓reduceIte] at hval
    rw [fdrep_hom_comm_apply ι.f x₀⁻¹ u₀, indEquiv_ρ, inv_inv, mul_one] at hval
    exact hx₀ hval
  let imW : Subrepresentation W.ρ :=
    ⟨LinearMap.range ι_g.hom.hom.hom, fun s v hv ↦ by
      rcases hv with ⟨a, rfl⟩
      exact ⟨(gradeRep U g).ρ s a, fdrep_hom_comm_apply ι_g s a⟩⟩
  have him_ne : imW ≠ ⊥ := by
    intro hbot
    apply hιg_ne
    apply Action.Hom.ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro a
    have hmem : ι_g.hom.hom.hom a ∈ imW.toSubmodule := ⟨a, rfl⟩
    rw [hbot] at hmem
    exact hmem
  have him_top : imW = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top imW).resolve_left him_ne
  have hsurj : Function.Surjective ι.f.hom.hom.hom := by
    let _ : Fintype (G ⧸ Subgroup.centralizer ({g} : Set G)) := Fintype.ofFinite _
    have hgen : ∀ (x : G) (w : W), ∃ u : U, ι.f.hom.hom.hom u = inducedElem g W x w := by
      intro x w
      have hmem : w ∈ imW.toSubmodule := by rw [him_top]; trivial
      rcases hmem with ⟨a, ha⟩
      refine ⟨U.rep.ρ x (gradeRepEquiv U g a).1, ?_⟩
      rw [fdrep_hom_comm_apply ι.f x, ← gradeRepMap_apply ι g a]
      have ha' : (gradeRepMap ι g).hom.hom.hom a = (gradeRepInducedIso g W).hom.hom.hom.hom w := by
        rw [← ha]
        have hc := congrArg (fun m : gradeRep U g ⟶ gradeRep (induced g W) g ↦ m.hom.hom.hom a)
          (show ι_g ≫ (gradeRepInducedIso g W).hom = gradeRepMap ι g by simp [ι_g])
        exact hc.symm
      rw [ha', gradeRepEquiv_gradeRepInducedIso_hom, induced_ρ_inducedElem, mul_one]
    intro v
    rw [← induced_sum_cosets g W v]
    choose f hf using fun q : G ⧸ Subgroup.centralizer ({g} : Set G) ↦
      hgen q.out ((indEquiv g W v).1 q.out)
    exact ⟨∑ q, f q, by rw [map_sum]; exact Finset.sum_congr rfl fun q _ ↦ hf q⟩
  exact (isIso_iff_bijective ι).mpr ⟨hinj, hsurj⟩

/-- Every simple object of `DrinfeldDoubleRep k G` is isomorphic to `induced g W` for some
$g \in G$ and simple $C_G(g)$-representation `W`. -/
theorem exists_iso_induced (V : DrinfeldDoubleRep k G) [Simple V] :
    ∃ (g : G) (W : FDRep k (Subgroup.centralizer ({g} : Set G))),
      Simple W ∧ Nonempty (V ≅ induced g W) := by
  have hNotZero : ¬Limits.IsZero V := Simple.not_isZero V
  have hNontrivV : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    apply hNotZero
    rw [Limits.IsZero.iff_id_eq_zero]
    exact hom_ext <| Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun _ ↦
      Subsingleton.elim _ _
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hexG : ∃ g : G, V.proj g v₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hsum := V.sum_proj_apply v₀
    rw [Finset.sum_eq_zero fun g _ ↦ h g] at hsum
    exact hv₀ hsum.symm
  obtain ⟨g, hg⟩ := hexG
  have hNontrivVg : Nontrivial (gradeRep V g) := by
    refine ⟨⟨(gradeRepEquiv V g).symm ⟨V.proj g v₀, V.proj_mem_gradeSubmodule g v₀⟩, 0, ?_⟩⟩
    intro heq
    have h1 := congrArg (fun z ↦ (gradeRepEquiv V g z).1) heq
    rw [gradeRepEquiv_apply_symm, map_zero] at h1
    exact hg h1
  obtain ⟨σ, _, hσirr⟩ := Representation.exists_isIrreducible_subrepresentation (gradeRep V g).ρ
  let W : FDRep k (Subgroup.centralizer ({g} : Set G)) := FDRep.ofShrink σ.toRepresentation
  let eW : Representation.Equiv W.ρ σ.toRepresentation := FDRep.ofShrinkEquiv σ.toRepresentation
  have hWirr : Representation.IsIrreducible W.ρ :=
    Representation.isIrreducible_of_linearEquiv eW.symm.toLinearEquiv
      (fun s x ↦ Representation.IntertwiningMap.isIntertwining
        σ.toRepresentation W.ρ eW.symm.toIntertwiningMap s x) hσirr
  have hSimpleW : Simple W := FDRep.simple_of_isIrreducible W
  let ψ : W ⟶ gradeRep V g :=
    { hom := ⟨ModuleCat.ofHom (σ.toSubmodule.subtype ∘ₗ eW.toLinearEquiv.toLinearMap)⟩
      comm := fun s ↦ FGModuleCat.hom_ext <| LinearMap.ext fun w ↦ by
        change (eW (W.ρ s w)).1 = (gradeRep V g).ρ s (eW w).1
        exact congrArg Subtype.val
          (Representation.IntertwiningMap.isIntertwining
            W.ρ σ.toRepresentation eW.toIntertwiningMap s w) }
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hNontrivW : Nontrivial W := hWirr.nontrivial
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have h1 := congrArg (fun m : W ⟶ gradeRep V g ↦ m.hom.hom.hom w) h0
    change (eW w).1 = 0 at h1
    exact hw (eW.injective (by
      apply Subtype.ext
      rw [map_zero]
      exact h1))
  let φ : induced g W ⟶ V := (inducedHomEquiv g W V).symm ψ
  have hφ_ne : φ ≠ 0 := fun h0 ↦ hψ_ne (by
    have := congrArg (inducedHomEquiv g W V) h0
    simpa [φ] using this)
  have hIso : IsIso φ := isIso_of_hom_simple hφ_ne
  exact ⟨g, W, hSimpleW, ⟨(asIso φ).symm⟩⟩

end Classification

section Semisimple

/-- Maschke's theorem for `DrinfeldDoubleRep k G`: when $|G| \ne 0$ in $k$, every monomorphism in
`DrinfeldDoubleRep k G` splits. -/
instance instSplitMonoCategory [NeZero (Nat.card G : k)] :
    SplitMonoCategory (DrinfeldDoubleRep k G) where
  isSplitMono_of_mono {U V} ι _ := by
    classical
    have hinj : Function.Injective ι.f.hom.hom.hom := injective_of_mono ι
    have hlinj : LinearMap.ker ι.f.hom.hom.hom = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    obtain ⟨r₀, hr₀⟩ := ι.f.hom.hom.hom.exists_leftInverse_of_injective hlinj
    let r₁ : V →ₗ[k] U := ∑ g : G, U.proj g ∘ₗ r₀ ∘ₗ V.proj g
    have hr₁_apply : ∀ v : V, r₁ v = ∑ g : G, U.proj g (r₀ (V.proj g v)) := fun v ↦ by
      dsimp only [r₁]
      rw [LinearMap.sum_apply]
      rfl
    have hr₁_left : r₁ ∘ₗ ι.f.hom.hom.hom = LinearMap.id := by
      apply LinearMap.ext; intro u
      rw [LinearMap.comp_apply, LinearMap.id_apply, hr₁_apply]
      have hterm : ∀ g : G, U.proj g (r₀ (V.proj g (ι.f.hom.hom.hom u))) = U.proj g u := fun g ↦ by
        have hc := congrArg (fun m : U →ₗ[k] V ↦ m u) (ι.comm_proj g)
        change ι.f.hom.hom.hom (U.proj g u) = V.proj g (ι.f.hom.hom.hom u) at hc
        have hl := congrArg (fun m : U →ₗ[k] U ↦ m (U.proj g u)) hr₀
        rw [← hc]
        change U.proj g ((r₀ ∘ₗ ι.f.hom.hom.hom) (U.proj g u)) = U.proj g u
        rw [hl, LinearMap.id_apply, U.proj_proj_apply]
      simp_rw [hterm]
      exact U.sum_proj_apply u
    have hr₁_proj : ∀ h : G, r₁ ∘ₗ V.proj h = U.proj h ∘ₗ r₁ := fun h ↦ by
      apply LinearMap.ext; intro v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hr₁_apply, hr₁_apply, map_sum,
        Finset.sum_eq_single h, Finset.sum_eq_single h]
      · rw [U.proj_proj_apply, V.proj_proj_apply]
      · intro g _ hgh; rw [U.proj_proj_apply_of_ne (Ne.symm hgh)]
      · intro hh; exact absurd (Finset.mem_univ h) hh
      · intro g _ hgh; rw [V.proj_proj_apply_of_ne hgh, map_zero, map_zero]
      · intro hh; exact absurd (Finset.mem_univ h) hh
    let c : k := (Nat.card G : k)⁻¹
    let rLin : V →ₗ[k] U := c • ∑ x : G, U.rep.ρ x ∘ₗ r₁ ∘ₗ V.rep.ρ x⁻¹
    have hrLin_apply : ∀ v : V, rLin v = c • ∑ x : G, U.rep.ρ x (r₁ (V.rep.ρ x⁻¹ v)) := fun v ↦ by
      dsimp only [rLin]
      rw [LinearMap.smul_apply, LinearMap.sum_apply]
      rfl
    have hr_comm : ∀ y : G, rLin ∘ₗ V.rep.ρ y = U.rep.ρ y ∘ₗ rLin := fun y ↦ by
      apply LinearMap.ext; intro v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hrLin_apply, hrLin_apply, map_smul, map_sum]
      congr 1
      have hterm : ∀ x : G, U.rep.ρ y (U.rep.ρ x (r₁ (V.rep.ρ x⁻¹ v))) =
          U.rep.ρ (y * x) (r₁ (V.rep.ρ (y * x)⁻¹ (V.rep.ρ y v))) := fun x ↦ by
        rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp (V.rep.ρ (y * x)⁻¹), ← map_mul]
        have hmul : (y * x)⁻¹ * y = x⁻¹ := by group
        rw [hmul]
      simp_rw [hterm]
      exact (Equiv.sum_comp (Equiv.mulLeft y) fun x ↦
        U.rep.ρ x (r₁ (V.rep.ρ x⁻¹ (V.rep.ρ y v)))).symm
    have hr_proj : ∀ h : G, rLin ∘ₗ V.proj h = U.proj h ∘ₗ rLin := fun h ↦ by
      apply LinearMap.ext; intro v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hrLin_apply, hrLin_apply, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h1 : U.proj h (U.rep.ρ x (r₁ (V.rep.ρ x⁻¹ v))) =
          U.rep.ρ x (U.proj (x⁻¹ * h * x) (r₁ (V.rep.ρ x⁻¹ v))) := by
        have hp := U.ρ_proj_apply x (x⁻¹ * h * x) (r₁ (V.rep.ρ x⁻¹ v))
        have hmul : x * (x⁻¹ * h * x) * x⁻¹ = h := by group
        rw [hmul] at hp
        exact hp.symm
      rw [h1]
      have h2 := congrArg (fun m : V →ₗ[k] U ↦ m (V.rep.ρ x⁻¹ v)) (hr₁_proj (x⁻¹ * h * x))
      change r₁ (V.proj (x⁻¹ * h * x) (V.rep.ρ x⁻¹ v)) =
        U.proj (x⁻¹ * h * x) (r₁ (V.rep.ρ x⁻¹ v)) at h2
      rw [← h2, V.ρ_proj_apply]
      have hmul : x⁻¹ * h * x⁻¹⁻¹ = x⁻¹ * h * x := by group
      rw [hmul]
    let r : V ⟶ U :=
      { f :=
          { hom := ⟨ModuleCat.ofHom rLin⟩
            comm := fun y ↦ FGModuleCat.hom_ext (hr_comm y) }
        comm_proj := hr_proj }
    refine IsSplitMono.mk' ⟨r, hom_ext <| Action.Hom.ext <| FGModuleCat.hom_ext <|
      LinearMap.ext fun u ↦ ?_⟩
    change rLin (ι.f.hom.hom.hom u) = u
    rw [hrLin_apply]
    have hterm : ∀ x : G, U.rep.ρ x (r₁ (V.rep.ρ x⁻¹ (ι.f.hom.hom.hom u))) = u := fun x ↦ by
      rw [← fdrep_hom_comm_apply ι.f x⁻¹ u]
      have hl := congrArg (fun m : U →ₗ[k] U ↦ m (U.rep.ρ x⁻¹ u)) hr₁_left
      change U.rep.ρ x ((r₁ ∘ₗ ι.f.hom.hom.hom) (U.rep.ρ x⁻¹ u)) = u
      rw [hl, LinearMap.id_apply, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
        one_apply_eq_self]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul]
    have hcard : (Fintype.card G : k) = (Nat.card G : k) := by rw [Nat.card_eq_fintype_card]
    rw [hcard, inv_mul_cancel₀ (NeZero.ne (Nat.card G : k)), one_smul]

/-- When $|G| \ne 0$ in $k$, `DrinfeldDoubleRep k G` is a finite semisimple abelian category. -/
instance instIsFiniteSemisimpleCategory [NeZero (Nat.card G : k)] :
    TauCeti.IsFiniteSemisimpleCategory (DrinfeldDoubleRep k G) :=
  TauCeti.IsFiniteSemisimpleCategory.of_faithful
    (forget k G ⋙ Action.forget (FGModuleCat k) G)

end Semisimple

end DrinfeldDoubleRep

end FDRep
