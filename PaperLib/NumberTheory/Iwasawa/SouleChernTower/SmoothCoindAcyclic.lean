/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.CompactOpen
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivGaloisMonoidal
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic
public import TauCeti.Topology.CompactOpen

import Mathlib.Topology.Algebra.Group.Basic

/-!
# Smooth Coinduced Modules, Prism Acyclicity, and Injectivity on Equivariant Galois Topoi

Following J. Neukirch, A. Schmidt, and K. Wingberg (*Cohomology of Number Fields*, 2nd ed.,
Springer, 2008, Ch. I, §3) and A. Grothendieck (SGA 4, Exposé V), this module establishes the
homological acyclicity and injectivity engine for products `H × G` of an arbitrary (possibly
infinite) discrete group `H` and a profinite group `G` (ZERO uninstantiated hypotheses, ZERO
`sorry`, ZERO `axiom`, ZERO `import all`):

1. **Smooth Coinduced Modules `SmoothCoind H G A`**:
   the locally constant maps `C(G, H → A)` into the discrete abelian group `H → A`, equipped with
   the right-translation `(H × G)`-action, discrete compact-open topology, continuous action,
   natural `Λ`-module structure, canonical equivariant embedding `toSmoothCoind`, and exact
   quotient sequence `smoothCoindShortExact`.
2. **Simplicial Prism Acyclicity (`subsingleton_continuousCohomology_smoothCoind`)**:
   identifies Mathlib's iterated coinduced resolution `TopRep.resolutionX X n` with `C(Fin n → Γ,
   X.V)` over any locally compact group `Γ` (`uncurryResFun` / `curryResFun`), establishes the
   general simplicial prism homotopy identity (`coboundary_prismHomotopy_add`), and combines the
   `G`-prism homotopy with the discrete `H`-contraction to prove
   `H^{n+1}_cont(H × G, SmoothCoind H G A) = 0` for every `n ≥ 0` and every abelian group `A`
   (without requiring `H` to be compact or finite!).
3. **Abelian Fiber Adjunction and Injectivity (`equivGaloisPointFiberAdjSmoothCoind`,
   `injective_smoothCoindAbSheaf`, `shortExact_discreteToEquivGaloisAbSheaf`)**:
   proves that `discreteToEquivGaloisAbSheaf H G (smoothCoindAbRep H G E)` is right adjoint to
   the exact stalk functor `(equivGaloisPoint H G).sheafFiber`, hence injective in
   `Sheaf (equivGaloisTopology H G) AddCommGrpCat.{u}` whenever `E` is injective, and proves that
   `discreteToEquivGaloisAbSheaf H G` preserves short exact sequences.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Topology
open TauCeti TauCeti.ContCohomology FintypeCatDiscrete
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProfiniteGaloisTopos
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivGaloisSheaf
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivGaloisMonoidal
open scoped BigOperators ZeroObject

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.SmoothCoindAcyclic

universe u

/-! ### 1. Smooth Coinduced `(H × G)`-Modules -/

section SmoothCoindDef

/-- Wrapper equipping the function space `H → A` with the discrete topology
(`\label{def:sct-sca-coind}`). -/
@[ext]
structure DiscreteFun (H A : Type u) where
  /-- Underlying function `H → A`. -/
  toFun : H → A

instance instAddCommGroupDiscreteFun (H A : Type u) [AddCommGroup A] :
    AddCommGroup (DiscreteFun H A) :=
  Equiv.addCommGroup
    { toFun := DiscreteFun.toFun
      invFun := DiscreteFun.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp] theorem DiscreteFun.zero_toFun {H A : Type u} [AddCommGroup A] (h : H) :
    (0 : DiscreteFun H A).toFun h = 0 := rfl

@[simp] theorem DiscreteFun.add_toFun {H A : Type u} [AddCommGroup A] (f g : DiscreteFun H A)
    (h : H) : (f + g).toFun h = f.toFun h + g.toFun h := rfl

@[simp] theorem DiscreteFun.sub_toFun {H A : Type u} [AddCommGroup A] (f g : DiscreteFun H A)
    (h : H) : (f - g).toFun h = f.toFun h - g.toFun h := rfl

@[simp] theorem DiscreteFun.neg_toFun {H A : Type u} [AddCommGroup A] (f : DiscreteFun H A)
    (h : H) : (-f).toFun h = -(f.toFun h) := rfl

instance instModuleDiscreteFun (Λ H A : Type u) [Semiring Λ] [AddCommGroup A] [Module Λ A] :
    Module Λ (DiscreteFun H A) where
  smul c f := ⟨fun h ↦ c • f.toFun h⟩
  one_smul f := DiscreteFun.ext (funext fun h ↦ one_smul Λ (f.toFun h))
  mul_smul c₁ c₂ f := DiscreteFun.ext (funext fun h ↦ mul_smul c₁ c₂ (f.toFun h))
  smul_zero c := DiscreteFun.ext (funext fun _ ↦ smul_zero c)
  smul_add c f g := DiscreteFun.ext (funext fun h ↦ smul_add c (f.toFun h) (g.toFun h))
  add_smul c₁ c₂ f := DiscreteFun.ext (funext fun h ↦ add_smul c₁ c₂ (f.toFun h))
  zero_smul f := DiscreteFun.ext (funext fun h ↦ zero_smul Λ (f.toFun h))

@[simp]
theorem DiscreteFun.smul_toFun {Λ H A : Type u} [Semiring Λ] [AddCommGroup A] [Module Λ A]
    (c : Λ) (f : DiscreteFun H A) (h : H) :
    (c • f).toFun h = c • f.toFun h := rfl

instance instTopologicalSpaceDiscreteFun (H A : Type u) : TopologicalSpace (DiscreteFun H A) := ⊥

instance instDiscreteTopologyDiscreteFun (H A : Type u) :
    DiscreteTopology (DiscreteFun H A) := ⟨rfl⟩

/-- **Smooth Coinduced Module** `C(G, H → A)` with the compact-open (hence discrete for compact
`G`) topology and right-translation action of `H × G` (`\label{def:sct-sca-coind}`). -/
@[ext]
structure SmoothCoind (H G A : Type u) [TopologicalSpace G] where
  /-- Underlying continuous map `G → DiscreteFun H A`. -/
  toContinuousMap : C(G, DiscreteFun H A)

/-- Evaluate `f : SmoothCoind H G A` at `(g, h) : G × H` (`\label{def:sct-sca-coind}`). -/
@[expose] def SmoothCoind.eval {H G A : Type u} [TopologicalSpace G]
    (f : SmoothCoind H G A) (g : G) (h : H) : A :=
  (f.toContinuousMap g).toFun h

theorem SmoothCoind.ext_eval {H G A : Type u} [TopologicalSpace G]
    {f₁ f₂ : SmoothCoind H G A} (h : ∀ g h', f₁.eval g h' = f₂.eval g h') : f₁ = f₂ :=
  SmoothCoind.ext (ContinuousMap.ext fun g ↦ DiscreteFun.ext (funext fun h' ↦ h g h'))

instance instAddCommGroupSmoothCoind (H G A : Type u) [TopologicalSpace G] [AddCommGroup A] :
    AddCommGroup (SmoothCoind H G A) :=
  Equiv.addCommGroup
    { toFun := SmoothCoind.toContinuousMap
      invFun := SmoothCoind.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp] theorem SmoothCoind.zero_eval {H G A : Type u} [TopologicalSpace G] [AddCommGroup A]
    (g : G) (h : H) : (0 : SmoothCoind H G A).eval g h = 0 := rfl

@[simp] theorem SmoothCoind.add_eval {H G A : Type u} [TopologicalSpace G] [AddCommGroup A]
    (f₁ f₂ : SmoothCoind H G A) (g : G) (h : H) :
    (f₁ + f₂).eval g h = f₁.eval g h + f₂.eval g h := rfl

@[simp] theorem SmoothCoind.sub_eval {H G A : Type u} [TopologicalSpace G] [AddCommGroup A]
    (f₁ f₂ : SmoothCoind H G A) (g : G) (h : H) :
    (f₁ - f₂).eval g h = f₁.eval g h - f₂.eval g h := rfl

@[simp] theorem SmoothCoind.neg_eval {H G A : Type u} [TopologicalSpace G] [AddCommGroup A]
    (f : SmoothCoind H G A) (g : G) (h : H) : (-f).eval g h = -(f.eval g h) := rfl

/-- Evaluation at `(g, h)` as an additive homomorphism `SmoothCoind H G A →+ A`. -/
@[expose] def SmoothCoind.evalAddHom {H G A : Type u} [TopologicalSpace G] [AddCommGroup A]
    (g : G) (h : H) : SmoothCoind H G A →+ A where
  toFun f := f.eval g h
  map_zero' := rfl
  map_add' _ _ := rfl

theorem SmoothCoind.zsmul_eval {H G A : Type u} [TopologicalSpace G] [AddCommGroup A]
    (k : ℤ) (f : SmoothCoind H G A) (g : G) (h : H) :
    (k • f).eval g h = k • f.eval g h :=
  map_zsmul (SmoothCoind.evalAddHom g h) k f

theorem SmoothCoind.sum_eval {ι : Type*} {H G A : Type u} [TopologicalSpace G] [AddCommGroup A]
    (s : Finset ι) (f : ι → SmoothCoind H G A) (g : G) (h : H) :
    (∑ i ∈ s, f i).eval g h = ∑ i ∈ s, (f i).eval g h :=
  map_sum (SmoothCoind.evalAddHom g h) f s

instance instModuleSmoothCoind (Λ H G A : Type u) [Semiring Λ] [TopologicalSpace G]
    [AddCommGroup A] [Module Λ A] : Module Λ (SmoothCoind H G A) where
  smul c f := ⟨⟨fun g ↦ c • f.toContinuousMap g,
    continuous_of_discreteTopology.comp f.toContinuousMap.continuous⟩⟩
  one_smul f := SmoothCoind.ext_eval fun g h ↦ one_smul Λ (f.eval g h)
  mul_smul c₁ c₂ f := SmoothCoind.ext_eval fun g h ↦ mul_smul c₁ c₂ (f.eval g h)
  smul_zero c := SmoothCoind.ext_eval fun _ _ ↦ smul_zero c
  smul_add c f₁ f₂ := SmoothCoind.ext_eval fun g h ↦ smul_add c (f₁.eval g h) (f₂.eval g h)
  add_smul c₁ c₂ f := SmoothCoind.ext_eval fun g h ↦ add_smul c₁ c₂ (f.eval g h)
  zero_smul f := SmoothCoind.ext_eval fun g h ↦ zero_smul Λ (f.eval g h)

@[simp]
theorem SmoothCoind.smul_eval {Λ H G A : Type u} [Semiring Λ] [TopologicalSpace G]
    [AddCommGroup A] [Module Λ A] (c : Λ) (f : SmoothCoind H G A) (g : G) (h : H) :
    (c • f).eval g h = c • f.eval g h := rfl

instance instTopologicalSpaceSmoothCoind (H G A : Type u) [TopologicalSpace G] :
    TopologicalSpace (SmoothCoind H G A) :=
  TopologicalSpace.induced SmoothCoind.toContinuousMap inferInstance

instance instDiscreteTopologySmoothCoind (H G A : Type u) [TopologicalSpace G] [CompactSpace G] :
    DiscreteTopology (SmoothCoind H G A) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro f
  have h1 : ({f} : Set (SmoothCoind H G A)) =
      SmoothCoind.toContinuousMap ⁻¹' {f.toContinuousMap} := by
    ext f'
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun h ↦ congrArg SmoothCoind.toContinuousMap h, SmoothCoind.ext⟩
  rw [h1]
  exact isOpen_induced (isOpen_discrete _)

instance instDistribMulActionSmoothCoind (H G A : Type u) [Group H] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup A] :
    DistribMulAction (H × G) (SmoothCoind H G A) where
  smul p f :=
    ⟨⟨fun g' ↦ ⟨fun h' ↦ f.eval (g' * p.2) (h' * p.1)⟩,
      (continuous_of_discreteTopology (f := fun α : DiscreteFun H A ↦
        (⟨fun h' ↦ α.toFun (h' * p.1)⟩ : DiscreteFun H A))).comp
        (f.toContinuousMap.continuous.comp (continuous_id.mul continuous_const))⟩⟩
  one_smul f := SmoothCoind.ext_eval fun g' h' ↦ by
    change f.eval (g' * 1) (h' * 1) = f.eval g' h'
    rw [mul_one, mul_one]
  mul_smul p₁ p₂ f := SmoothCoind.ext_eval fun g' h' ↦ by
    change f.eval (g' * (p₁.2 * p₂.2)) (h' * (p₁.1 * p₂.1)) =
      f.eval ((g' * p₁.2) * p₂.2) ((h' * p₁.1) * p₂.1)
    rw [mul_assoc, mul_assoc]
  smul_zero p := SmoothCoind.ext_eval fun _ _ ↦ rfl
  smul_add p f₁ f₂ := SmoothCoind.ext_eval fun _ _ ↦ rfl

@[simp]
theorem SmoothCoind.prod_smul_eval {H G A : Type u} [Group H] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup A]
    (p : H × G) (f : SmoothCoind H G A) (g' : G) (h' : H) :
    (p • f).eval g' h' = f.eval (g' * p.2) (h' * p.1) := rfl

instance instSMulCommClassSmoothCoind (Λ H G A : Type u) [Semiring Λ] [Group H] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup A] [Module Λ A] :
    SMulCommClass (H × G) Λ (SmoothCoind H G A) where
  smul_comm _ _ _ := SmoothCoind.ext_eval fun _ _ ↦ rfl

instance instContinuousSMulSmoothCoind (H G A : Type u) [Group H] [TopologicalSpace H]
    [DiscreteTopology H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [AddCommGroup A] :
    ContinuousSMul (H × G) (SmoothCoind H G A) where
  continuous_smul := by
    rw [continuous_induced_rng]
    apply ContinuousMap.continuous_of_continuous_uncurry
    have htoC : Continuous (fun q : ((H × G) × SmoothCoind H G A) × G ↦
        q.1.2.toContinuousMap) :=
      (continuous_induced_dom (f := SmoothCoind.toContinuousMap (H := H) (G := G) (A := A))).comp
        (continuous_snd.comp continuous_fst)
    have hmul : Continuous (fun q : ((H × G) × SmoothCoind H G A) × G ↦
        q.2 * q.1.1.2) :=
      continuous_snd.mul (continuous_snd.comp (continuous_fst.comp continuous_fst))
    have heval : Continuous (fun q : ((H × G) × SmoothCoind H G A) × G ↦
        q.1.2.toContinuousMap (q.2 * q.1.1.2)) :=
      continuous_eval.comp (htoC.prodMk hmul)
    have hcont1 : Continuous (fun q : ((H × G) × SmoothCoind H G A) × G ↦
        (q.1.1.1, q.1.2.toContinuousMap (q.2 * q.1.1.2))) :=
      (continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk heval
    exact (continuous_of_discreteTopology (f := fun x : H × DiscreteFun H A ↦
      (⟨fun h' ↦ x.2.toFun (h' * x.1)⟩ : DiscreteFun H A))).comp hcont1

/-- Canonical `DiscreteRep ℤ (H × G)` wrapper for an abelian group `M` with continuous discrete
`(H × G)`-action (`\label{def:sct-sca-coind}`). -/
@[expose] def mkDiscreteAbRep (H G : Type u) [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G]
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M] :
    DiscreteRep.{0, u, u} ℤ (H × G) where
  V := M
  addCommGroup := inferInstance
  module := AddCommGroup.toIntModule M
  topologicalSpace := inferInstance
  discreteTopology := inferInstance
  distribMulAction := inferInstance
  smulCommClass := ⟨fun g k x ↦ by
    change g • (k • x) = k • (g • x)
    exact smul_comm g k x⟩
  continuousSMulRing := ⟨continuous_of_discreteTopology⟩
  continuousSMul := inferInstance

/-- `SmoothCoind H G A` packaged as a `DiscreteRep ℤ (H × G)` (`\label{def:sct-sca-coind}`). -/
@[expose] def smoothCoindAbRep (H G : Type u) [Group H] [TopologicalSpace H] [DiscreteTopology H]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (A : Type u) [AddCommGroup A] : DiscreteRep.{0, u, u} ℤ (H × G) :=
  mkDiscreteAbRep H G (SmoothCoind H G A)

/-- Evaluation at `(1, 1)` on `SmoothCoind H G A` (`\label{def:sct-sca-coind}`). -/
@[expose] def smoothCoindEvalOne {H G A : Type u} [Group H] [Group G] [TopologicalSpace G]
    [AddCommGroup A] : SmoothCoind H G A →+ A where
  toFun f := f.eval 1 1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Underlying element of `SmoothCoind H G A` attached to `f : M →+ A` and `m : M`. -/
@[expose] def toSmoothCoindFun {H G M A : Type u} [Group H] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M]
    [AddCommGroup A] (f : M →+ A) (m : M) : SmoothCoind H G A :=
  ⟨⟨fun g' ↦ ⟨fun h' ↦ f ((h', g') • m)⟩, by
    rw [continuous_iff_continuousAt]
    intro g₀
    have hact : Continuous (fun g : G ↦ ((1 : H), g) • m) :=
      continuous_smul.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    have hU : IsOpen {g : G | ((1 : H), g) • m = m} :=
      hact.isOpen_preimage {m} (isOpen_discrete _)
    have hV : IsOpen {g' : G | g₀⁻¹ * g' ∈ {g : G | ((1 : H), g) • m = m}} :=
      (continuous_const.mul continuous_id).isOpen_preimage _ hU
    have hg₀V : g₀ ∈ {g' : G | g₀⁻¹ * g' ∈ {g : G | ((1 : H), g) • m = m}} := by
      change ((1 : H), g₀⁻¹ * g₀) • m = m
      rw [inv_mul_cancel]
      exact one_smul (H × G) m
    have hnhd : 𝓝 (⟨fun h' ↦ f ((h', g₀) • m)⟩ : DiscreteFun H A) =
        pure ⟨fun h' ↦ f ((h', g₀) • m)⟩ :=
      congrFun (nhds_discrete (DiscreteFun H A)) _
    rw [ContinuousAt, hnhd, Filter.tendsto_pure]
    refine Filter.mem_of_superset (hV.mem_nhds hg₀V) fun g' hg' ↦
      DiscreteFun.ext (funext fun h' ↦ ?_)
    dsimp only []
    have hmul : (h', g') = (h', g₀) * ((1 : H), g₀⁻¹ * g') := by
      ext
      · exact (mul_one h').symm
      · exact (mul_inv_cancel_left g₀ g').symm
    rw [hmul, mul_smul]
    exact congrArg (fun x ↦ f ((h', g₀) • x)) hg'⟩⟩

/-- Equivariant map `M →+[H × G] SmoothCoind H G A` adjoint to an additive map `f : M →+ A`
(`\label{def:sct-sca-coind}`). -/
@[expose] def toSmoothCoind {H G M A : Type u} [Group H] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M]
    [AddCommGroup A] (f : M →+ A) : M →+[H × G] SmoothCoind H G A where
  toFun := toSmoothCoindFun f
  map_zero' := SmoothCoind.ext_eval fun g' h' ↦ by
    change f ((h', g') • (0 : M)) = 0
    rw [smul_zero, map_zero]
  map_add' m₁ m₂ := SmoothCoind.ext_eval fun g' h' ↦ by
    change f ((h', g') • (m₁ + m₂)) = f ((h', g') • m₁) + f ((h', g') • m₂)
    rw [smul_add, map_add]
  map_smul' p m := SmoothCoind.ext_eval fun g' h' ↦ by
    change f ((h', g') • (p • m)) = f ((h' * p.1, g' * p.2) • m)
    rw [← mul_smul]
    rfl

@[simp]
theorem toSmoothCoind_eval {H G M A : Type u} [Group H] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M]
    [AddCommGroup A] (f : M →+ A) (m : M) (g' : G) (h' : H) :
    (toSmoothCoind f m).eval g' h' = f ((h', g') • m) := rfl

theorem toSmoothCoind_injective {H G M A : Type u} [Group H] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M]
    [AddCommGroup A] {f : M →+ A} (hf : Function.Injective f) :
    Function.Injective (toSmoothCoind (H := H) (G := G) f) := by
  intro m₁ m₂ h
  have h1 := congrArg (fun x : SmoothCoind H G A ↦ x.eval 1 1) h
  simp only [toSmoothCoind_eval] at h1
  have h1' : f m₁ = f m₂ := by
    have hone : ((1 : H), (1 : G)) = (1 : H × G) := rfl
    rw [hone, one_smul, one_smul] at h1
    exact h1
  exact hf h1'

/-- Quotient of `SmoothCoind H G A` by the image of `toSmoothCoind f`, equipped with the discrete
topology and continuous `(H × G)`-action (`\label{def:sct-sca-coind}`). -/
structure SmoothCoindQuot {H G M A : Type u} [Group H] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M]
    [AddCommGroup A] (f : M →+ A) where
  /-- Underlying coset in the quotient group. -/
  toQuot : SmoothCoind H G A ⧸ (toSmoothCoind (H := H) (G := G) f).toAddMonoidHom.range

namespace SmoothCoindQuot

variable {H G M A : Type u} [Group H] [TopologicalSpace H] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M]
  [AddCommGroup A] (f : M →+ A)

instance instAddCommGroup : AddCommGroup (SmoothCoindQuot (H := H) (G := G) f) :=
  Equiv.addCommGroup
    { toFun := SmoothCoindQuot.toQuot
      invFun := SmoothCoindQuot.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instTopologicalSpace : TopologicalSpace (SmoothCoindQuot (H := H) (G := G) f) := ⊥

instance instDiscreteTopology : DiscreteTopology (SmoothCoindQuot (H := H) (G := G) f) := ⟨rfl⟩

/-- Quotient projection `SmoothCoind H G A →+ SmoothCoindQuot f`. -/
@[expose] def mkHom : SmoothCoind H G A →+ SmoothCoindQuot (H := H) (G := G) f where
  toFun x := ⟨QuotientAddGroup.mk x⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem mkHom_surjective : Function.Surjective (mkHom (H := H) (G := G) f) := fun ⟨q⟩ ↦ by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact ⟨x, rfl⟩

instance instDistribMulAction : DistribMulAction (H × G) (SmoothCoindQuot (H := H) (G := G) f) where
  smul p q := ⟨QuotientAddGroup.lift _
    ((QuotientAddGroup.mk' _).comp
      ({ toFun := fun x : SmoothCoind H G A ↦ p • x
         map_zero' := smul_zero p
         map_add' := smul_add p } : SmoothCoind H G A →+ SmoothCoind H G A))
    (fun x hx ↦ (QuotientAddGroup.eq_zero_iff _).mpr (by
      obtain ⟨m, rfl⟩ := hx
      exact ⟨p • m, map_smul (toSmoothCoind (H := H) (G := G) f) p m⟩)) q.toQuot⟩
  one_smul q := by
    rcases q with ⟨q⟩; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact congrArg (SmoothCoindQuot.mk ∘ QuotientAddGroup.mk) (one_smul (H × G) x)
  mul_smul p₁ p₂ q := by
    rcases q with ⟨q⟩; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact congrArg (SmoothCoindQuot.mk ∘ QuotientAddGroup.mk) (mul_smul p₁ p₂ x)
  smul_zero p := congrArg (SmoothCoindQuot.mk ∘ QuotientAddGroup.mk) (smul_zero p)
  smul_add p q₁ q₂ := by
    rcases q₁ with ⟨q₁⟩; rcases q₂ with ⟨q₂⟩
    obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    exact congrArg (SmoothCoindQuot.mk ∘ QuotientAddGroup.mk) (smul_add p x₁ x₂)

@[simp]
theorem mkHom_smul (p : H × G) (x : SmoothCoind H G A) :
    mkHom (H := H) (G := G) f (p • x) = p • mkHom (H := H) (G := G) f x := rfl

instance instContinuousSMul [DiscreteTopology H] [CompactSpace G] :
    ContinuousSMul (H × G) (SmoothCoindQuot (H := H) (G := G) f) where
  continuous_smul := by
    let s := Function.surjInv (mkHom_surjective (H := H) (G := G) f)
    have heq : (fun p : (H × G) × SmoothCoindQuot (H := H) (G := G) f ↦ p.1 • p.2) =
        fun p ↦ mkHom (H := H) (G := G) f (p.1 • s p.2) := by
      funext ⟨p, q⟩
      rw [mkHom_smul, Function.surjInv_eq (mkHom_surjective (H := H) (G := G) f) q]
    rw [heq]
    exact continuous_of_discreteTopology.comp
      (continuous_fst.smul ((continuous_of_discreteTopology (f := s)).comp continuous_snd))

end SmoothCoindQuot

/-- Canonical short exact sequence `0 → M → SmoothCoind H G A → SmoothCoindQuot f → 0` for any
injective additive map `f : M →+ A` (`\label{def:sct-sca-coind}`). -/
@[expose] def smoothCoindShortExact {H G M A : Type u} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M]
    [AddCommGroup A] (f : M →+ A) (hf : Function.Injective f) :
    DiscreteShortExact (H × G) M (SmoothCoind H G A) (SmoothCoindQuot (H := H) (G := G) f) where
  incl := (toSmoothCoind (H := H) (G := G) f).toAddMonoidHom
  proj := SmoothCoindQuot.mkHom (H := H) (G := G) f
  incl_equivariant := fun p m ↦ map_smul (toSmoothCoind (H := H) (G := G) f) p m
  proj_equivariant := fun p x ↦ SmoothCoindQuot.mkHom_smul f p x
  incl_injective := toSmoothCoind_injective hf
  proj_surjective := SmoothCoindQuot.mkHom_surjective f
  exact := fun x ↦ by
    change (⟨QuotientAddGroup.mk x⟩ : SmoothCoindQuot f) = ⟨0⟩ ↔
      x ∈ (toSmoothCoind (H := H) (G := G) f).toAddMonoidHom.range
    constructor
    · intro h
      exact (QuotientAddGroup.eq_zero_iff x).mp (congrArg SmoothCoindQuot.toQuot h)
    · intro hx
      exact congrArg SmoothCoindQuot.mk ((QuotientAddGroup.eq_zero_iff x).mpr hx)

end SmoothCoindDef

/-! ### 2. Uncurrying the Coinduced Resolution and Simplicial Prism Acyclicity -/

section PrismAcyclicity

section UncurryResolution

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] (X : TopRep.{u} ℤ Γ)

omit [Group Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] in
theorem continuous_finCons (n : ℕ) :
    Continuous (fun p : Γ × (Fin n → Γ) ↦ Fin.cons (α := fun _ ↦ Γ) p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ ?_ i
  · exact continuous_fst
  · intro j
    exact (continuous_apply j).comp continuous_snd

/-- Continuous uncurrying `TopRep.resolutionX X n → C(Fin n → Γ, X.V)`
(`\label{def:sct-sca-uncurry}`). -/
@[expose] def uncurryRes : (n : ℕ) → C((TopRep.resolutionX X n).V, C(Fin n → Γ, X.V))
  | 0 =>
      ⟨fun x ↦ ContinuousMap.const (Fin 0 → Γ) x,
        ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst⟩
  | n + 1 =>
      ⟨fun F ↦ ⟨fun v ↦ uncurryRes n (F (v 0)) (Fin.tail v),
          continuous_eval.comp
            (((uncurryRes n).continuous.comp (F.continuous.comp (continuous_apply 0))).prodMk
              (continuous_pi fun i ↦ continuous_apply i.succ))⟩,
        ContinuousMap.continuous_of_continuous_uncurry _ (by
          have h1 : Continuous (fun p : (TopRep.resolutionX X (n + 1)).V × (Fin (n + 1) → Γ) ↦
              p.1 (p.2 0)) :=
            continuous_eval.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))
          have h2 : Continuous (fun p : (TopRep.resolutionX X (n + 1)).V × (Fin (n + 1) → Γ) ↦
              Fin.tail p.2) :=
            continuous_pi fun i ↦ (continuous_apply i.succ).comp continuous_snd
          exact continuous_eval.comp (((uncurryRes n).continuous.comp h1).prodMk h2))⟩

/-- Uncurried form of `TopRep.resolutionX X n` as `C(Fin n → Γ, X.V)`
(`\label{def:sct-sca-uncurry}`). -/
@[expose] def uncurryResFun (n : ℕ) (F : (TopRep.resolutionX X n).V) : C(Fin n → Γ, X.V) :=
  uncurryRes X n F

/-- Continuous curried inverse `C(Fin n → Γ, X.V) → TopRep.resolutionX X n`
(`\label{def:sct-sca-uncurry}`). -/
@[expose] def curryRes : (n : ℕ) → C(C(Fin n → Γ, X.V), (TopRep.resolutionX X n).V)
  | 0 => ⟨fun f ↦ f Fin.elim0, continuous_eval_const Fin.elim0⟩
  | n + 1 =>
      ⟨fun f ↦ ⟨fun x ↦ curryRes n (f.comp ⟨Fin.cons (α := fun _ ↦ Γ) x,
            (continuous_finCons (Γ := Γ) n).comp (continuous_const.prodMk continuous_id)⟩),
          (curryRes n).continuous.comp (ContinuousMap.continuous_of_continuous_uncurry _
            (f.continuous.comp (continuous_finCons (Γ := Γ) n)))⟩,
        ContinuousMap.continuous_of_continuous_uncurry _ (by
          have h1 : Continuous (fun p : C(Fin (n + 1) → Γ, X.V) × Γ ↦
              p.1.comp ⟨Fin.cons (α := fun _ ↦ Γ) p.2,
                (continuous_finCons (Γ := Γ) n).comp (continuous_const.prodMk continuous_id)⟩) := by
            apply ContinuousMap.continuous_of_continuous_uncurry
            exact continuous_eval.comp
              ((continuous_fst.comp continuous_fst).prodMk
                ((continuous_finCons (Γ := Γ) n).comp
                  ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
          exact (curryRes n).continuous.comp h1)⟩

/-- Curried inverse `C(Fin n → Γ, X.V) → (TopRep.resolutionX X n).V`
(`\label{def:sct-sca-uncurry}`). -/
@[expose] def curryResFun (n : ℕ) (f : C(Fin n → Γ, X.V)) : (TopRep.resolutionX X n).V :=
  curryRes X n f

@[simp]
theorem uncurryResFun_zero (x : X.V) (v : Fin 0 → Γ) :
    uncurryResFun X 0 x v = x := rfl

@[simp]
theorem uncurryResFun_succ (n : ℕ) (F : (TopRep.resolutionX X (n + 1)).V) (v : Fin (n + 1) → Γ) :
    uncurryResFun X (n + 1) F v = uncurryResFun X n (F (v 0)) (Fin.tail v) := rfl

theorem uncurryResFun_curryResFun : ∀ (n : ℕ) (f : C(Fin n → Γ, X.V)),
    uncurryResFun X n (curryResFun X n f) = f
  | 0, f => ContinuousMap.ext fun v ↦ congrArg f (Subsingleton.elim Fin.elim0 v)
  | n + 1, f => ContinuousMap.ext fun v ↦ by
      rw [uncurryResFun_succ]
      change uncurryResFun X n (curryResFun X n _) (Fin.tail v) = f v
      rw [uncurryResFun_curryResFun n]
      exact congrArg f (Fin.cons_self_tail v)

theorem curryResFun_uncurryResFun : ∀ (n : ℕ) (F : (TopRep.resolutionX X n).V),
    curryResFun X n (uncurryResFun X n F) = F
  | 0, _ => rfl
  | n + 1, F => ContinuousMap.ext fun x ↦ by
      change curryResFun X n ((uncurryResFun X (n + 1) F).comp _) = F x
      have heq : (uncurryResFun X (n + 1) F).comp
          ⟨Fin.cons (α := fun _ ↦ Γ) x,
            (continuous_finCons (Γ := Γ) n).comp (continuous_const.prodMk continuous_id)⟩ =
          uncurryResFun X n (F x) :=
        ContinuousMap.ext fun w ↦ by
          change uncurryResFun X n (F (Fin.cons (α := fun _ ↦ Γ) x w 0))
            (Fin.tail (Fin.cons (α := fun _ ↦ Γ) x w)) = _
          rw [Fin.cons_zero, Fin.tail_cons]
      rw [heq, curryResFun_uncurryResFun n]

theorem uncurryResFun_zero_map : ∀ (n : ℕ), uncurryResFun X n 0 = 0
  | 0 => ContinuousMap.ext fun _ ↦ rfl
  | n + 1 => ContinuousMap.ext fun v ↦ by
      rw [uncurryResFun_succ]
      change uncurryResFun X n 0 (Fin.tail v) = 0
      rw [uncurryResFun_zero_map n]; rfl

theorem uncurryResFun_add : ∀ (n : ℕ) (F₁ F₂ : (TopRep.resolutionX X n).V),
    uncurryResFun X n (F₁ + F₂) = uncurryResFun X n F₁ + uncurryResFun X n F₂
  | 0, _, _ => ContinuousMap.ext fun _ ↦ rfl
  | n + 1, F₁, F₂ => ContinuousMap.ext fun v ↦ by
      rw [uncurryResFun_succ]
      change uncurryResFun X n (F₁ (v 0) + F₂ (v 0)) (Fin.tail v) = _
      rw [uncurryResFun_add n]; rfl

theorem uncurryResFun_sub : ∀ (n : ℕ) (F₁ F₂ : (TopRep.resolutionX X n).V),
    uncurryResFun X n (F₁ - F₂) = uncurryResFun X n F₁ - uncurryResFun X n F₂
  | 0, _, _ => ContinuousMap.ext fun _ ↦ rfl
  | n + 1, F₁, F₂ => ContinuousMap.ext fun v ↦ by
      rw [uncurryResFun_succ]
      change uncurryResFun X n (F₁ (v 0) - F₂ (v 0)) (Fin.tail v) = _
      rw [uncurryResFun_sub n]; rfl

theorem uncurryResFun_ρ : ∀ (n : ℕ) (g : Γ) (F : (TopRep.resolutionX X n).V) (v : Fin n → Γ),
    uncurryResFun X n ((TopRep.resolutionX X n).ρ g F) v =
      X.ρ g (uncurryResFun X n F (fun i ↦ g⁻¹ * v i))
  | 0, g, x, v => by simp only [uncurryResFun_zero]
  | n + 1, g, F, v => by
      rw [uncurryResFun_succ, TopRep.resolutionX_succ_ρ_apply_apply, uncurryResFun_ρ n]
      rfl

/-- Simplicial coboundary operator on functions `(Fin n → α) → M` (`\label{def:sct-sca-prism}`). -/
@[expose] def coboundary {α M : Type*} [AddCommGroup M] {n : ℕ}
    (f : (Fin n → α) → M) (v : Fin (n + 1) → α) : M :=
  ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val • f (v ∘ j.succAbove)

private lemma fin_val_succAbove {m : ℕ} (p : Fin (m + 1)) (x : Fin m) :
    (p.succAbove x).val = if x.val < p.val then x.val else x.val + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt p x (Fin.mk_lt_mk.mpr h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc p x (Fin.mk_le_mk.mpr (by omega))]; rfl

theorem uncurryResFun_d : ∀ (n : ℕ) (F : (TopRep.resolutionX X n).V) (v : Fin (n + 1) → Γ),
    uncurryResFun X (n + 1) ((TopRep.d X n).hom F) v =
      coboundary (uncurryResFun X n F) v
  | 0, x, v => by
      change x = ∑ j : Fin 1, (-1 : ℤ) ^ j.val • x
      simp
  | n + 1, F, v => by
      rw [uncurryResFun_succ, TopRep.hom_d_succ_apply_apply, uncurryResFun_sub,
        ContinuousMap.sub_apply, uncurryResFun_d n (F (v 0)) (Fin.tail v), coboundary]
      conv_rhs => rw [coboundary, Fin.sum_univ_succ]
      have h0 : (-1 : ℤ) ^ (0 : Fin (n + 2)).val •
          uncurryResFun X (n + 1) F (v ∘ (0 : Fin (n + 2)).succAbove) =
          uncurryResFun X (n + 1) F (Fin.tail v) := by
        simp only [Fin.val_zero, pow_zero, one_zsmul]
        rfl
      rw [h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : v ∘ j.succ.succAbove =
          Fin.cons (α := fun _ ↦ Γ) (v 0) (Fin.tail v ∘ j.succAbove) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [Fin.succAbove]
        · intro k
          change v (j.succ.succAbove k.succ) = v (j.succAbove k).succ
          congr 1
          apply Fin.ext
          simp only [fin_val_succAbove, Fin.val_succ]
          split_ifs <;> omega
      have hval : uncurryResFun X (n + 1) F (v ∘ j.succ.succAbove) =
          uncurryResFun X n (F (v 0)) (Fin.tail v ∘ j.succAbove) := by
        rw [harg, uncurryResFun_succ, Fin.cons_zero, Fin.tail_cons]
      rw [hval, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul]

end UncurryResolution

section SimplicialPrism

/-- `i`-th prism tuple interpolating between `p₀` (indices `≤ i`) and `p₁` (indices `≥ i`)
(`\label{def:sct-sca-prism}`). -/
@[expose] def prismVec {α : Type*} {k : ℕ} (p₀ p₁ : α → α) (i : Fin k) (v : Fin k → α) :
    Fin (k + 1) → α :=
  fun r ↦ if h : r.val ≤ i.val then p₀ (v ⟨r.val, by omega⟩) else p₁ (v ⟨r.val - 1, by omega⟩)

/-- Simplicial prism homotopy `s f v = ∑ i, (-1)^i • f (prismVec p₀ p₁ i v)`
(`\label{def:sct-sca-prism}`). -/
@[expose] def prismHomotopy {α M : Type*} [AddCommGroup M] {k : ℕ} (p₀ p₁ : α → α)
    (f : (Fin (k + 1) → α) → M) (v : Fin k → α) : M :=
  ∑ i : Fin k, (-1 : ℤ) ^ i.val • f (prismVec p₀ p₁ i v)

private lemma prismVec_comp_succAbove_lt {α : Type*} {k : ℕ} (p₀ p₁ : α → α)
    (a : Fin (k + 1)) (b : Fin (k + 2)) (hba : b.val < a.val) (v : Fin (k + 1) → α) :
    prismVec p₀ p₁ a v ∘ b.succAbove =
      prismVec p₀ p₁ ⟨a.val - 1, by omega⟩ (v ∘ (⟨b.val, by omega⟩ : Fin (k + 1)).succAbove) := by
  funext r
  simp only [Function.comp_apply, prismVec]
  have hb := fin_val_succAbove b r
  split_ifs at hb with hrb <;> split_ifs with h1 h2
  · congr 1; congr 1; apply Fin.ext; simp only [fin_val_succAbove]
  · omega
  · omega
  · congr 1; congr 1; apply Fin.ext; simp only [fin_val_succAbove]; split_ifs <;> omega
  · congr 1; congr 1; apply Fin.ext; simp only [fin_val_succAbove]
  · omega
  · omega
  · congr 1; congr 1; apply Fin.ext; simp only [fin_val_succAbove]; split_ifs <;> omega

private lemma prismVec_comp_succAbove_gt {α : Type*} {k : ℕ} (p₀ p₁ : α → α)
    (a : Fin (k + 1)) (b : Fin (k + 2)) (hab : a.val + 1 < b.val) (v : Fin (k + 1) → α) :
    prismVec p₀ p₁ a v ∘ b.succAbove =
      prismVec p₀ p₁ ⟨a.val, by omega⟩ (v ∘ (⟨b.val - 1, by omega⟩ : Fin (k + 1)).succAbove) := by
  funext r
  simp only [Function.comp_apply, prismVec]
  have hb := fin_val_succAbove b r
  split_ifs at hb with hrb <;> split_ifs with h1 h2
  · congr 1; congr 1; apply Fin.ext; simp only [fin_val_succAbove]; split_ifs <;> omega
  · omega
  · omega
  · congr 1; congr 1; apply Fin.ext; simp only [fin_val_succAbove]; split_ifs <;> omega
  · congr 1; congr 1; apply Fin.ext; simp only [fin_val_succAbove]; split_ifs <;> omega
  · omega
  · omega
  · congr 1; congr 1; apply Fin.ext; simp only [fin_val_succAbove]; split_ifs <;> omega

private def stepVec {α : Type*} {k : ℕ} (p₀ p₁ : α → α) (t : ℕ) (v : Fin (k + 1) → α) :
    Fin (k + 1) → α :=
  fun r ↦ if r.val < t then p₀ (v r) else p₁ (v r)

private lemma prismVec_comp_succAbove_eq {α : Type*} {k : ℕ} (p₀ p₁ : α → α)
    (a : Fin (k + 1)) (v : Fin (k + 1) → α) :
    prismVec p₀ p₁ a v ∘ a.castSucc.succAbove = stepVec p₀ p₁ a.val v := by
  funext r
  simp only [Function.comp_apply, prismVec, stepVec]
  have ha := fin_val_succAbove a.castSucc r
  simp only [Fin.val_castSucc] at ha
  split_ifs at ha with hra <;> split_ifs with h1
  · congr 1; congr 1; exact Fin.ext ha
  · omega
  · omega
  · congr 1; congr 1; exact Fin.ext (by change (a.castSucc.succAbove r).val - 1 = r.val; omega)

private lemma prismVec_comp_succAbove_succ {α : Type*} {k : ℕ} (p₀ p₁ : α → α)
    (a : Fin (k + 1)) (v : Fin (k + 1) → α) :
    prismVec p₀ p₁ a v ∘ a.succ.succAbove = stepVec p₀ p₁ (a.val + 1) v := by
  funext r
  simp only [Function.comp_apply, prismVec, stepVec]
  have ha := fin_val_succAbove a.succ r
  simp only [Fin.val_succ] at ha
  split_ifs at ha with hra <;> split_ifs with h1
  · congr 1; congr 1; exact Fin.ext ha
  · omega
  · omega
  · congr 1; congr 1; exact Fin.ext (by change (a.succ.succAbove r).val - 1 = r.val; omega)

/-- **Simplicial Prism Homotopy Identity**: `d (s f) + s (d f) = p₁* f - p₀* f` in every degree
`k ≥ 0` (`\label{thm:sct-sca-prism}`). -/
theorem coboundary_prismHomotopy_add {α M : Type*} [AddCommGroup M] (p₀ p₁ : α → α)
    (k : ℕ) (f : (Fin (k + 1) → α) → M) (v : Fin (k + 1) → α) :
    coboundary (prismHomotopy p₀ p₁ f) v + prismHomotopy p₀ p₁ (coboundary f) v =
      f (p₁ ∘ v) - f (p₀ ∘ v) := by
  classical
  -- Rewrite both double sums over `Fin × Fin` with combined signs.
  have h1 : coboundary (prismHomotopy p₀ p₁ f) v =
      ∑ q : Fin (k + 1) × Fin k,
        (-1 : ℤ) ^ (q.1.val + q.2.val) • f (prismVec p₀ p₁ q.2 (v ∘ q.1.succAbove)) := by
    simp only [coboundary, prismHomotopy, Finset.smul_sum, smul_smul, ← pow_add]
    exact (Fintype.sum_prod_type (fun q : Fin (k + 1) × Fin k ↦
      (-1 : ℤ) ^ (q.1.val + q.2.val) • f (prismVec p₀ p₁ q.2 (v ∘ q.1.succAbove)))).symm
  have h2 : prismHomotopy p₀ p₁ (coboundary f) v =
      ∑ q : Fin (k + 1) × Fin (k + 2),
        (-1 : ℤ) ^ (q.1.val + q.2.val) • f (prismVec p₀ p₁ q.1 v ∘ q.2.succAbove) := by
    simp only [coboundary, prismHomotopy, Finset.smul_sum, smul_smul, ← pow_add]
    exact (Fintype.sum_prod_type (fun q : Fin (k + 1) × Fin (k + 2) ↦
      (-1 : ℤ) ^ (q.1.val + q.2.val) • f (prismVec p₀ p₁ q.1 v ∘ q.2.succAbove))).symm
  rw [h1, h2]
  -- Split `Fin (k + 1) × Fin k` into `j ≤ i` and `i < j`.
  let T₁ : Finset (Fin (k + 1) × Fin k) := Finset.univ.filter fun q ↦ q.1.val ≤ q.2.val
  let T₂ : Finset (Fin (k + 1) × Fin k) := Finset.univ.filter fun q ↦ q.2.val < q.1.val
  have hsplit1 : (∑ q : Fin (k + 1) × Fin k,
      (-1 : ℤ) ^ (q.1.val + q.2.val) • f (prismVec p₀ p₁ q.2 (v ∘ q.1.succAbove))) =
      (∑ q ∈ T₁, (-1 : ℤ) ^ (q.1.val + q.2.val) • f (prismVec p₀ p₁ q.2 (v ∘ q.1.succAbove))) +
      (∑ q ∈ T₂, (-1 : ℤ) ^ (q.1.val + q.2.val) • f (prismVec p₀ p₁ q.2 (v ∘ q.1.succAbove))) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : Fin (k + 1) × Fin k ↦ q.1.val ≤ q.2.val)]
    congr 1; exact Finset.sum_congr (by ext q; simp [T₂, not_le]) fun _ _ ↦ rfl
  -- Split `Fin (k + 1) × Fin (k + 2)` into `b < a`, `a + 1 < b`, and `b ∈ {a, a + 1}`.
  let Slt : Finset (Fin (k + 1) × Fin (k + 2)) := Finset.univ.filter fun q ↦ q.2.val < q.1.val
  let Sgt : Finset (Fin (k + 1) × Fin (k + 2)) := Finset.univ.filter fun q ↦ q.1.val + 1 < q.2.val
  let Sdiag : Finset (Fin (k + 1) × Fin (k + 2)) :=
    Finset.univ.filter fun q ↦ q.2.val = q.1.val ∨ q.2.val = q.1.val + 1
  have hsplit2 : (∑ q : Fin (k + 1) × Fin (k + 2),
      (-1 : ℤ) ^ (q.1.val + q.2.val) • f (prismVec p₀ p₁ q.1 v ∘ q.2.succAbove)) =
      (∑ q ∈ Slt, (-1 : ℤ) ^ (q.1.val + q.2.val) • f (prismVec p₀ p₁ q.1 v ∘ q.2.succAbove)) +
      (∑ q ∈ Sgt, (-1 : ℤ) ^ (q.1.val + q.2.val) • f (prismVec p₀ p₁ q.1 v ∘ q.2.succAbove)) +
      (∑ q ∈ Sdiag, (-1 : ℤ) ^ (q.1.val + q.2.val) • f (prismVec p₀ p₁ q.1 v ∘ q.2.succAbove)) := by
    have hdisj1 : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hdisj2 : Disjoint (Slt ∪ Sgt) Sdiag := Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Slt, Sgt,
        Sdiag] at hq1 hq2; omega
    have hunion : Slt ∪ Sgt ∪ Sdiag = Finset.univ := by
      ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        Slt, Sgt, Sdiag]; omega
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  -- Cancel `T₁` with `Slt` via `(j, i) ↦ (i + 1, j)`.
  have hcancel1 : (∑ q ∈ Slt, (-1 : ℤ) ^ (q.1.val + q.2.val) •
        f (prismVec p₀ p₁ q.1 v ∘ q.2.succAbove)) =
      -(∑ q ∈ T₁, (-1 : ℤ) ^ (q.1.val + q.2.val) •
        f (prismVec p₀ p₁ q.2 (v ∘ q.1.succAbove))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun q hq ↦
      let hlt : q.2.val < q.1.val := (Finset.mem_filter.mp hq).2
      (⟨q.2.val, by omega⟩, ⟨q.1.val - 1, by omega⟩)) ?_ ?_ ?_ ?_
    · intro q hq; have := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      have h1 : q₁.2.val < q₁.1.val := (Finset.mem_filter.mp hq₁).2
      have h2 : q₂.2.val < q₂.1.val := (Finset.mem_filter.mp hq₂).2
      have hfst := congrArg (fun p : Fin (k + 1) × Fin k ↦ p.1.val) heq
      have hsnd := congrArg (fun p : Fin (k + 1) × Fin k ↦ p.2.val) heq
      dsimp at hfst hsnd; exact Prod.ext (Fin.ext (by omega)) (Fin.ext hfst)
    · intro p hp; have hle : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
      exact ⟨(⟨p.2.val + 1, by omega⟩, ⟨p.1.val, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp))⟩
    · intro q hq; have hlt : q.2.val < q.1.val := (Finset.mem_filter.mp hq).2
      dsimp only []; rw [prismVec_comp_succAbove_lt p₀ p₁ q.1 q.2 hlt v]
      have hexp : q.1.val + q.2.val = (q.2.val + (q.1.val - 1)) + 1 := by omega
      rw [hexp, pow_succ, mul_neg_one, neg_zsmul]
  -- Cancel `T₂` with `Sgt` via `(j, i) ↦ (i, j + 1)`.
  have hcancel2 : (∑ q ∈ Sgt, (-1 : ℤ) ^ (q.1.val + q.2.val) •
        f (prismVec p₀ p₁ q.1 v ∘ q.2.succAbove)) =
      -(∑ q ∈ T₂, (-1 : ℤ) ^ (q.1.val + q.2.val) •
        f (prismVec p₀ p₁ q.2 (v ∘ q.1.succAbove))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun q hq ↦
      let hgt : q.1.val + 1 < q.2.val := (Finset.mem_filter.mp hq).2
      (⟨q.2.val - 1, by omega⟩, ⟨q.1.val, by omega⟩)) ?_ ?_ ?_ ?_
    · intro q hq; have := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      have h1 : q₁.1.val + 1 < q₁.2.val := (Finset.mem_filter.mp hq₁).2
      have h2 : q₂.1.val + 1 < q₂.2.val := (Finset.mem_filter.mp hq₂).2
      have hfst := congrArg (fun p : Fin (k + 1) × Fin k ↦ p.1.val) heq
      have hsnd := congrArg (fun p : Fin (k + 1) × Fin k ↦ p.2.val) heq
      dsimp at hfst hsnd; exact Prod.ext (Fin.ext hsnd) (Fin.ext (by omega))
    · intro p hp; have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
      exact ⟨(⟨p.2.val, by omega⟩, ⟨p.1.val + 1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Prod.ext (Fin.ext (by dsimp)) (Fin.ext rfl)⟩
    · intro q hq; have hgt : q.1.val + 1 < q.2.val := (Finset.mem_filter.mp hq).2
      dsimp only []; rw [prismVec_comp_succAbove_gt p₀ p₁ q.1 q.2 hgt v]
      have hexp : q.1.val + q.2.val = ((q.2.val - 1) + q.1.val) + 1 := by omega
      rw [hexp, pow_succ, mul_neg_one, neg_zsmul]
  -- Telescope `Sdiag`.
  have hdiag : (∑ q ∈ Sdiag, (-1 : ℤ) ^ (q.1.val + q.2.val) •
        f (prismVec p₀ p₁ q.1 v ∘ q.2.succAbove)) =
      f (p₁ ∘ v) - f (p₀ ∘ v) := by
    let D0 : Finset (Fin (k + 1) × Fin (k + 2)) := Finset.univ.filter fun q ↦ q.2.val = q.1.val
    let D1 : Finset (Fin (k + 1) × Fin (k + 2)) := Finset.univ.filter fun q ↦ q.2.val = q.1.val + 1
    have hdisj : Disjoint D0 D1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hu : D0 ∪ D1 = Sdiag := by ext q; simp [D0, D1, Sdiag]
    rw [← hu, Finset.sum_union hdisj]
    have hD0 : (∑ q ∈ D0, (-1 : ℤ) ^ (q.1.val + q.2.val) •
          f (prismVec p₀ p₁ q.1 v ∘ q.2.succAbove)) =
        ∑ a : Fin (k + 1), f (stepVec p₀ p₁ a.val v) := by
      refine Finset.sum_bij (fun q _ ↦ q.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun q₁ hq₁ q₂ hq₂ h ↦ Prod.ext h (Fin.ext (by
          rw [(Finset.mem_filter.mp hq₁).2, (Finset.mem_filter.mp hq₂).2, h])))
        (fun a _ ↦ ⟨(a, a.castSucc), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun q hq ↦ by
          have eq2 : q.2 = q.1.castSucc := Fin.ext (Finset.mem_filter.mp hq).2
          rw [eq2, prismVec_comp_succAbove_eq]
          have heven : (-1 : ℤ) ^ (q.1.val + q.1.castSucc.val) = 1 := by
            rw [Fin.val_castSucc, ← two_mul, pow_mul]; norm_num
          rw [heven, one_zsmul])
    have hD1 : (∑ q ∈ D1, (-1 : ℤ) ^ (q.1.val + q.2.val) •
          f (prismVec p₀ p₁ q.1 v ∘ q.2.succAbove)) =
        -(∑ a : Fin (k + 1), f (stepVec p₀ p₁ (a.val + 1) v)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun q _ ↦ q.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun q₁ hq₁ q₂ hq₂ h ↦ Prod.ext h (Fin.ext (by
          rw [(Finset.mem_filter.mp hq₁).2, (Finset.mem_filter.mp hq₂).2, h])))
        (fun a _ ↦ ⟨(a, a.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun q hq ↦ by
          have eq2 : q.2 = q.1.succ := Fin.ext (Finset.mem_filter.mp hq).2
          rw [eq2, prismVec_comp_succAbove_succ]
          have hodd : (-1 : ℤ) ^ (q.1.val + q.1.succ.val) = -1 := by
            rw [Fin.val_succ, ← add_assoc, ← two_mul, pow_succ, pow_mul]; norm_num
          rw [hodd, neg_one_zsmul])
    rw [hD0, hD1, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range
      (fun t ↦ f (stepVec p₀ p₁ t v) - f (stepVec p₀ p₁ (t + 1) v)), Finset.sum_range_sub']
    have hstep0 : stepVec p₀ p₁ 0 v = p₁ ∘ v := funext fun r ↦ by simp [stepVec]
    have hstepk : stepVec p₀ p₁ (k + 1) v = p₀ ∘ v := funext fun r ↦ by simp [stepVec, r.isLt]
    rw [hstep0, hstepk]
  rw [hsplit1, hsplit2, hcancel1, hcancel2, hdiag]; abel

end SimplicialPrism

section SmoothCoindVanishing

variable (H G : Type u) [Group H] [TopologicalSpace H] [DiscreteTopology H]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (A : Type u) [AddCommGroup A]

/-- **All-Degree Acyclicity of `SmoothCoind H G A`**: for any (possibly infinite) discrete group
`H`, any compact group `G`, and any abelian group `A`,
`H^{n + 1}_cont(H × G, SmoothCoind H G A) = 0` for all `n ≥ 0` (`\label{thm:sct-sca-acyclic}`). -/
theorem subsingleton_continuousCohomology_smoothCoind (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ (H × G) (SmoothCoind H G A))) := by
  have : LocallyCompactSpace H :=
    ⟨fun x U hU ↦ ⟨{x}, (isOpen_discrete _).mem_nhds rfl,
      Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU), isCompact_singleton⟩⟩
  have : LocallyCompactSpace G := WeaklyLocallyCompactSpace.locallyCompactSpace
  have : LocallyCompactSpace (H × G) := Prod.locallyCompactSpace H G
  let X : TopRep.{u} ℤ (H × G) := ofDiscreteModule ℤ (H × G) (SmoothCoind H G A)
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨z, rfl⟩ := (TopRep.homogeneousCochains X).homologyπ_surjective (n + 1) c
  rw [HomologicalComplex.homologyπ_eq_zero_iff _ (n + 1) (CochainComplex.prev_nat_succ n)]
  let F : (TopRep.homogeneousCochains X).X (n + 1) :=
    (TopRep.homogeneousCochains X).iCycles (n + 1) z
  have hF_inv : ∀ p : H × G, (TopRep.resolutionX X (n + 2)).ρ p F.1 = F.1 := fun p ↦ F.2 p
  have hdF : ((TopRep.homogeneousCochains X).d (n + 1) (n + 2)).hom F = 0 :=
    (TopRep.homogeneousCochains X).d_iCycles_apply (n + 2) z
  let f : C(Fin (n + 2) → H × G, SmoothCoind H G A) := uncurryResFun X (n + 2) F.1
  have hf_inv : ∀ (p : H × G) (v : Fin (n + 2) → H × G) (g' : G) (h' : H),
      (f (fun i ↦ p⁻¹ * v i)).eval (g' * p.2) (h' * p.1) = (f v).eval g' h' := fun p v g' h' ↦ by
    have h1 := congrArg (fun u ↦ (uncurryResFun X (n + 2) u v).eval g' h') (hF_inv p)
    rw [uncurryResFun_ρ] at h1
    exact h1
  have hdf : ∀ v : Fin (n + 3) → H × G, coboundary f v = 0 := fun v ↦ by
    have h1 : (TopRep.d X (n + 2)).hom F.1 = 0 :=
      (TopRep.homogeneousCochains.d_apply X (n + 1) F).symm.trans (congrArg Subtype.val hdF)
    have h2 := congrArg (fun u ↦ uncurryResFun X (n + 3) u v) h1
    rw [uncurryResFun_d, uncurryResFun_zero_map] at h2
    exact h2
  -- Step 1: Discrete `H`-contraction `k_H` killing the `G`-independent projection `f_H`.
  let kH : C(Fin (n + 1) → H × G, SmoothCoind H G A) :=
    ⟨fun v ↦ ⟨ContinuousMap.const G
      ⟨fun h' ↦ (f (Fin.cons (α := fun _ ↦ H × G) (h'⁻¹, (1 : G))
        (fun i ↦ ((v i).1, (1 : G))))).eval 1 h'⟩⟩, by
      have hfst : Continuous (fun v : Fin (n + 1) → H × G ↦ fun i ↦ (v i).1) :=
        continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)
      exact (continuous_of_discreteTopology (f := fun w : Fin (n + 1) → H ↦
        (⟨ContinuousMap.const G ⟨fun h' ↦ (f (Fin.cons (α := fun _ ↦ H × G) (h'⁻¹, (1 : G))
          (fun i ↦ (w i, (1 : G))))).eval 1 h'⟩⟩ : SmoothCoind H G A))).comp hfst⟩
  -- Step 2: `G`-prism homotopy `kG` interpolating `(h, g) ↦ (h, g'⁻¹)`.
  let p_term (i : Fin (n + 1)) : C(Fin (n + 1) → H × G, SmoothCoind H G A) :=
    ⟨fun v ↦ ⟨⟨fun g' ↦ ⟨fun h' ↦
        (f (prismVec id (fun x : H × G ↦ (x.1, g'⁻¹)) i v)).eval g' h'⟩, by
      have harg : Continuous (fun g' : G ↦ prismVec id (fun x : H × G ↦ (x.1, g'⁻¹)) i v) := by
        refine continuous_pi fun r ↦ ?_
        dsimp only [prismVec]
        split_ifs
        · exact continuous_const
        · exact continuous_const.prodMk continuous_inv
      have h1 : Continuous (fun g' : G ↦
          (f (prismVec id (fun x : H × G ↦ (x.1, g'⁻¹)) i v)).toContinuousMap) :=
        (continuous_induced_dom (f := SmoothCoind.toContinuousMap)).comp (f.continuous.comp harg)
      exact continuous_eval.comp (h1.prodMk continuous_id)⟩⟩, by
      rw [continuous_induced_rng]
      apply ContinuousMap.continuous_of_continuous_uncurry
      have harg : Continuous (fun q : (Fin (n + 1) → H × G) × G ↦
          prismVec id (fun x : H × G ↦ (x.1, q.2⁻¹)) i q.1) := by
        refine continuous_pi fun r ↦ ?_
        dsimp only [prismVec]
        split_ifs
        · exact (continuous_apply _).comp continuous_fst
        · exact (continuous_fst.comp ((continuous_apply _).comp continuous_fst)).prodMk
            (continuous_inv.comp continuous_snd)
      have h1 : Continuous (fun q : (Fin (n + 1) → H × G) × G ↦
          (f (prismVec id (fun x : H × G ↦ (x.1, q.2⁻¹)) i q.1)).toContinuousMap) :=
        (continuous_induced_dom (f := SmoothCoind.toContinuousMap)).comp (f.continuous.comp harg)
      exact continuous_eval.comp (h1.prodMk continuous_snd)⟩
  let k : C(Fin (n + 1) → H × G, SmoothCoind H G A) :=
    kH - ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • p_term i
  have hk_eval : ∀ (v : Fin (n + 1) → H × G) (g' : G) (h' : H),
      (k v).eval g' h' =
        (f (Fin.cons (α := fun _ ↦ H × G) (h'⁻¹, (1 : G)) (fun i ↦ ((v i).1, (1 : G))))).eval 1 h' -
        prismHomotopy id (fun x : H × G ↦ (x.1, g'⁻¹))
          (fun w ↦ (f w).eval g' h') v := fun v g' h' ↦ by
    change (kH v - (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • p_term i) v).eval g' h' = _
    rw [SmoothCoind.sub_eval]
    congr 1
    have hsum : ((∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • p_term i) v).eval g' h' =
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • (p_term i v).eval g' h' := by
      rw [ContinuousMap.coe_sum, Finset.sum_apply, SmoothCoind.sum_eval]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((-1 : ℤ) ^ i.val • p_term i v).eval g' h' = _
      exact SmoothCoind.zsmul_eval _ _ _ _
    exact hsum
  -- Equivariance of `k`.
  have hk_inv : ∀ (p : H × G) (v : Fin (n + 1) → H × G) (g' : G) (h' : H),
      (k (fun i ↦ p⁻¹ * v i)).eval (g' * p.2) (h' * p.1) = (k v).eval g' h' := fun p v g' h' ↦ by
    rw [hk_eval, hk_eval]
    congr 1
    · have h1 := hf_inv (p.1, (1 : G))
        (Fin.cons (α := fun _ ↦ H × G) (h'⁻¹, (1 : G)) (fun i ↦ ((v i).1, (1 : G)))) 1 h'
      rw [mul_one] at h1
      have harg : (fun j : Fin (n + 2) ↦ (p.1, (1 : G))⁻¹ *
          Fin.cons (α := fun _ ↦ H × G) (h'⁻¹, (1 : G)) (fun i ↦ ((v i).1, (1 : G))) j) =
          Fin.cons (α := fun _ ↦ H × G) ((h' * p.1)⁻¹, (1 : G))
            (fun i ↦ ((p⁻¹ * v i).1, (1 : G))) := by
        funext j
        refine Fin.cases ?_ ?_ j
        · ext
          · change p.1⁻¹ * h'⁻¹ = (h' * p.1)⁻¹
            exact (mul_inv_rev h' p.1).symm
          · change (1 : G)⁻¹ * 1 = 1
            rw [inv_one, mul_one]
        · intro i
          ext
          · rfl
          · change (1 : G)⁻¹ * 1 = 1
            rw [inv_one, mul_one]
      rwa [harg] at h1
    · simp only [prismHomotopy]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg ((-1 : ℤ) ^ i.val • ·) ?_
      have harg : prismVec id (fun x : H × G ↦ (x.1, (g' * p.2)⁻¹)) i (fun j ↦ p⁻¹ * v j) =
          fun r ↦ p⁻¹ * prismVec id (fun x : H × G ↦ (x.1, g'⁻¹)) i v r := by
        funext r
        simp only [prismVec]
        split_ifs
        · rfl
        · ext
          · rfl
          · change (g' * p.2)⁻¹ = p.2⁻¹ * g'⁻¹
            exact mul_inv_rev g' p.2
      rw [harg]
      exact hf_inv p _ g' h'
  -- Assemble the invariant homogeneous `n`-cochain `K`.
  let K0 : (TopRep.resolutionX X (n + 1)).V := curryResFun X (n + 1) k
  have hK0_un : uncurryResFun X (n + 1) K0 = k := uncurryResFun_curryResFun X (n + 1) k
  have hK0_inv : ∀ p : H × G, (TopRep.resolutionX X (n + 1)).ρ p K0 = K0 := fun p ↦ by
    rw [← curryResFun_uncurryResFun X (n + 1) ((TopRep.resolutionX X (n + 1)).ρ p K0)]
    congr 1
    refine ContinuousMap.ext fun v ↦ SmoothCoind.ext_eval fun g' h' ↦ ?_
    rw [uncurryResFun_ρ, hK0_un]
    exact hk_inv p v g' h'
  let K : (TopRep.homogeneousCochains X).X n := ⟨K0, hK0_inv⟩
  refine ⟨K, (TopRep.homogeneousCochains X).iCycles_injective (n + 1) ?_⟩
  rw [HomologicalComplex.iCycles_toCycles_apply]
  have hcur : curryResFun X (n + 2) (uncurryResFun X (n + 2) ((TopRep.d X (n + 1)).hom K0)) =
      curryResFun X (n + 2) f := by
    congr 1
    refine ContinuousMap.ext fun v ↦ SmoothCoind.ext_eval fun g' h' ↦ ?_
    rw [uncurryResFun_d, coboundary, hK0_un]
    have hsum : (∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • k (v ∘ j.succAbove)).eval g' h' =
        coboundary (fun w ↦ (k w).eval g' h') v := by
      rw [SmoothCoind.sum_eval]
      refine Finset.sum_congr rfl fun j _ ↦ SmoothCoind.zsmul_eval _ _ _ _
    change (∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • k (v ∘ j.succAbove)).eval g' h' = _
    rw [hsum]
    have hsplit : coboundary (fun w ↦ (k w).eval g' h') v =
        coboundary (fun w ↦ (f (Fin.cons (α := fun _ ↦ H × G) (h'⁻¹, (1 : G))
          (fun i ↦ ((w i).1, (1 : G))))).eval 1 h') v -
        coboundary (prismHomotopy id (fun x : H × G ↦ (x.1, g'⁻¹))
          (fun w ↦ (f w).eval g' h')) v := by
      simp only [coboundary, hk_eval, smul_sub, Finset.sum_sub_distrib]
    rw [hsplit]
    -- Part A: `coboundary kH = f_H` from `coboundary f = 0`.
    have hkH_cob : coboundary (fun w ↦ (f (Fin.cons (α := fun _ ↦ H × G) (h'⁻¹, (1 : G))
          (fun i ↦ ((w i).1, (1 : G))))).eval 1 h') v =
        (f (fun i ↦ ((v i).1, (1 : G)))).eval 1 h' := by
      have hdf0 := congrArg (fun u : SmoothCoind H G A ↦ u.eval 1 h')
        (hdf (Fin.cons (α := fun _ ↦ H × G) (h'⁻¹, (1 : G)) (fun i ↦ ((v i).1, (1 : G)))))
      rw [SmoothCoind.zero_eval, coboundary, SmoothCoind.sum_eval, Fin.sum_univ_succ] at hdf0
      have hhead : ((-1 : ℤ) ^ (0 : Fin (n + 3)).val •
          f (Fin.cons (α := fun _ ↦ H × G) (h'⁻¹, (1 : G)) (fun i ↦ ((v i).1, (1 : G))) ∘
            (0 : Fin (n + 3)).succAbove)).eval 1 h' =
          (f (fun i ↦ ((v i).1, (1 : G)))).eval 1 h' := by
        simp only [Fin.val_zero, pow_zero, one_zsmul]
        exact congrArg (fun u ↦ (f u).eval 1 h') (funext fun _ ↦ rfl)
      have htail : ∑ j : Fin (n + 2), ((-1 : ℤ) ^ j.succ.val •
          f (Fin.cons (α := fun _ ↦ H × G) (h'⁻¹, (1 : G)) (fun i ↦ ((v i).1, (1 : G))) ∘
            j.succ.succAbove)).eval 1 h' =
          -(coboundary (fun w ↦ (f (Fin.cons (α := fun _ ↦ H × G) (h'⁻¹, (1 : G))
            (fun i ↦ ((w i).1, (1 : G))))).eval 1 h') v) := by
        rw [coboundary, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [SmoothCoind.zsmul_eval, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul]
        refine congrArg (fun u ↦ -((-1 : ℤ) ^ j.val • (f u).eval 1 h')) (funext fun i ↦ ?_)
        refine Fin.cases (by simp [Fin.succAbove]) (fun r ↦ ?_) i
        have hs : j.succ.succAbove r.succ = (j.succAbove r).succ := by
          apply Fin.ext; simp only [fin_val_succAbove, Fin.val_succ]; split_ifs <;> omega
        simp only [Function.comp_apply, hs, Fin.cons_succ]
      rw [hhead, htail, ← sub_eq_add_neg, sub_eq_zero] at hdf0
      exact hdf0.symm
    -- Part B: `coboundary (prismHomotopy ...) = f_H - f`.
    have hprism := coboundary_prismHomotopy_add id (fun x : H × G ↦ (x.1, g'⁻¹)) (n + 1)
      (fun w ↦ (f w).eval g' h') v
    have hsd : prismHomotopy id (fun x : H × G ↦ (x.1, g'⁻¹))
        (coboundary (fun w ↦ (f w).eval g' h')) v = 0 := by
      simp only [prismHomotopy]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 : coboundary (fun w ↦ (f w).eval g' h')
          (prismVec id (fun x : H × G ↦ (x.1, g'⁻¹)) i v) = 0 := by
        have h1 := congrArg (fun u : SmoothCoind H G A ↦ u.eval g' h')
          (hdf (prismVec id (fun x : H × G ↦ (x.1, g'⁻¹)) i v))
        rw [SmoothCoind.zero_eval, coboundary, SmoothCoind.sum_eval] at h1
        simpa only [coboundary, SmoothCoind.zsmul_eval] using h1
      rw [h0, smul_zero]
    rw [hsd, add_zero] at hprism
    -- Part C: `f (fun i ↦ ((v i).1, g'⁻¹)) g' h' = f (fun i ↦ ((v i).1, 1)) 1 h'` by `(1, g')`-inv.
    have hfH : (f ((fun x : H × G ↦ (x.1, g'⁻¹)) ∘ v)).eval g' h' =
        (f (fun i ↦ ((v i).1, (1 : G)))).eval 1 h' := by
      have h1 := hf_inv ((1 : H), g') (fun i ↦ ((v i).1, (1 : G))) 1 h'
      rw [one_mul, mul_one] at h1
      have harg : (fun i ↦ ((1 : H), g')⁻¹ * ((v i).1, (1 : G))) =
          (fun x : H × G ↦ (x.1, g'⁻¹)) ∘ v := by
        funext i; ext
        · change (1 : H)⁻¹ * (v i).1 = (v i).1; rw [inv_one, one_mul]
        · exact mul_one _
      rwa [harg] at h1
    rw [hkH_cob, hprism, hfH]
    change _ = (f v).eval g' h'
    abel
  rw [curryResFun_uncurryResFun, curryResFun_uncurryResFun] at hcur
  exact Subtype.ext ((TopRep.homogeneousCochains.d_apply X n K).trans hcur)

end SmoothCoindVanishing

end PrismAcyclicity

/-! ### 3. Abelian Fiber Adjunction, Injectivity of `SmoothCoind`, and Exactness -/

section AbelianFiberAndInjectivity

variable (H G : Type u) [Group H] [TopologicalSpace H] [DiscreteTopology H]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Lift a `DiscreteRep ℤ (H × G)` to a `DiscreteRep (ULift.{u} ℤ) (H × G)` with the discrete
topology on `ULift.{u} ℤ`. -/
private abbrev uliftIntRep (M : DiscreteRep.{0, u, u} ℤ (H × G)) :
    let : TopologicalSpace (ULift.{u} ℤ) := ⊥
    DiscreteRep.{u, u, u} (ULift.{u} ℤ) (H × G) := by
  let : TopologicalSpace (ULift.{u} ℤ) := ⊥
  let : DiscreteTopology (ULift.{u} ℤ) := ⟨rfl⟩
  let downHom : ULift.{u} ℤ →+* ℤ :=
    { toFun := ULift.down, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let : Module ℤ M.V := M.module
  let mULift : Module (ULift.{u} ℤ) M.V := Module.compHom M.V downHom
  exact
    { V := M.V
      addCommGroup := M.addCommGroup
      module := mULift
      topologicalSpace := M.topologicalSpace
      discreteTopology := M.discreteTopology
      distribMulAction := M.distribMulAction
      smulCommClass := @SMulCommClass.mk _ _ _ M.distribMulAction.toSMul mULift.toSMul
        fun p c x ↦ by
          change p • @HSMul.hSMul ℤ M.V M.V (@instHSMul ℤ M.V M.module.toSMul) c.down x =
            @HSMul.hSMul ℤ M.V M.V (@instHSMul ℤ M.V M.module.toSMul) c.down (p • x)
          exact @SMulCommClass.smul_comm _ _ _ M.distribMulAction.toSMul M.module.toSMul
            M.smulCommClass p c.down x
      continuousSMulRing := @ContinuousSMul.mk _ _ mULift.toSMul _ M.topologicalSpace
        continuous_of_discreteTopology
      continuousSMul := M.continuousSMul }

/-- Evaluation at the distinguished point `equivGaloisPoint H G` for abelian sheaves
`discreteToEquivGaloisAbSheaf H G M` (`\label{def:sct-sca-abfiber}`). -/
@[expose] def equivGaloisPointAbFiberHom (M : DiscreteRep.{0, u, u} ℤ (H × G)) :
    ((equivGaloisPoint H G).sheafFiber (A := AddCommGrpCat.{u})).obj
      ((discreteToEquivGaloisAbSheaf H G).obj M) ⟶ AddCommGrpCat.of M.V :=
  (equivGaloisPoint H G).presheafFiberDesc
    (P := ((discreteToEquivGaloisAbSheaf H G).obj M).obj)
    (T := AddCommGrpCat.of M.V)
    (fun T x ↦ AddCommGrpCat.ofHom
      { toFun := fun φ ↦ (x.1⁻¹, (1 : G)) • (φ : EquivGaloisAbSections H G M T).1 x.2
        map_zero' := smul_zero _
        map_add' := fun _ _ ↦ smul_add _ _ _ })
    (fun {T₁ T₂} f x ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ ↦ by
      change (x.1⁻¹, (1 : G)) • ((f.groupElem⁻¹, (1 : G)) • φ.1 (f.hom.hom.hom x.2)) =
        ((f.groupElem * x.1)⁻¹, (1 : G)) • φ.1 (f.hom.hom.hom x.2)
      rw [← mul_smul]
      congr 1
      exact Prod.ext (mul_inv_rev f.groupElem x.1).symm (mul_one (1 : G))))

omit [DiscreteTopology H] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
@[simp]
theorem toPresheafFiber_equivGaloisPointAbFiberHom (M : DiscreteRep.{0, u, u} ℤ (H × G))
    (T : EquivGaloisSite H G) (x : (equivGaloisPoint H G).fiber.obj T)
    (φ : EquivGaloisAbSections H G M T) :
    equivGaloisPointAbFiberHom H G M
        ((equivGaloisPoint H G).toPresheafFiber T x
          ((discreteToEquivGaloisAbSheaf H G).obj M).obj φ) =
      (x.1⁻¹, (1 : G)) • φ.1 x.2 :=
  ConcreteCategory.congr_hom
    ((equivGaloisPoint H G).toPresheafFiber_presheafFiberDesc
      (P := ((discreteToEquivGaloisAbSheaf H G).obj M).obj)
      (T := AddCommGrpCat.of M.V)
      (fun T x ↦ AddCommGrpCat.ofHom
        { toFun := fun φ ↦ (x.1⁻¹, (1 : G)) • (φ : EquivGaloisAbSections H G M T).1 x.2
          map_zero' := smul_zero _
          map_add' := fun _ _ ↦ smul_add _ _ _ })
      _ T x) φ

/-- Canonical abelian-group fiber isomorphism
`Φ.sheafFiber (discreteToEquivGaloisAbSheaf H G M) ≅ M.V` (`\label{thm:sct-sca-abfiber}`). -/
def equivGaloisPointAbFiberIso (M : DiscreteRep.{0, u, u} ℤ (H × G)) :
    ((equivGaloisPoint H G).sheafFiber (A := AddCommGrpCat.{u})).obj
      ((discreteToEquivGaloisAbSheaf H G).obj M) ≅ AddCommGrpCat.of M.V := by
  let : TopologicalSpace (ULift.{u} ℤ) := ⊥
  let : DiscreteTopology (ULift.{u} ℤ) := ⟨rfl⟩
  let M' := uliftIntRep H G M
  let U : ModuleCat.{u} (ULift.{u} ℤ) ⥤ AddCommGrpCat.{u} :=
    forget₂ (ModuleCat.{u} (ULift.{u} ℤ)) AddCommGrpCat.{u}
  let eNat : ((discreteToEquivGaloisAbSheaf H G).obj M).obj ≅
      ((sheafCompose (equivGaloisTopology H G) U).obj
        ((discreteToEquivGaloisSheaf H G (ULift.{u} ℤ)).obj M')).obj :=
    NatIso.ofComponents (fun T ↦
      { hom := AddCommGrpCat.ofHom
          { toFun := fun φ ↦ ⟨φ.1, φ.2⟩
            map_zero' := Subtype.ext (funext fun _ ↦ rfl)
            map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
        inv := AddCommGrpCat.ofHom
          { toFun := fun φ ↦ ⟨φ.1, φ.2⟩
            map_zero' := Subtype.ext (funext fun _ ↦ rfl)
            map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
        hom_inv_id := AddCommGrpCat.hom_ext
          (AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl))
        inv_hom_id := AddCommGrpCat.hom_ext
          (AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)) })
      fun _ ↦ AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl))
  let eSh : (discreteToEquivGaloisAbSheaf H G).obj M ≅
      (sheafCompose (equivGaloisTopology H G) U).obj
        ((discreteToEquivGaloisSheaf H G (ULift.{u} ℤ)).obj M') :=
    { hom := ⟨eNat.hom⟩, inv := ⟨eNat.inv⟩,
      hom_inv_id := Sheaf.hom_ext eNat.hom_inv_id, inv_hom_id := Sheaf.hom_ext eNat.inv_hom_id }
  let eComp : ((equivGaloisPoint H G).sheafFiber (A := AddCommGrpCat.{u})).obj
        ((discreteToEquivGaloisAbSheaf H G).obj M) ≅ AddCommGrpCat.of M.V :=
    ((equivGaloisPoint H G).sheafFiber (A := AddCommGrpCat.{u})).mapIso eSh ≪≫
      ((equivGaloisPoint H G).sheafFiberCompIso U).app _ ≪≫
      U.mapIso (equivGaloisPointFiberIso H G (ULift.{u} ℤ) M')
  have hHomEq : eComp.hom = equivGaloisPointAbFiberHom H G M := by
    refine (equivGaloisPoint H G).presheafFiber_hom_ext fun T x ↦
      AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ ↦ ?_)
    have h1 := ConcreteCategory.congr_hom
      ((equivGaloisPoint H G).toPresheafFiber_naturality eSh.hom.hom T x) φ
    have h2 := ConcreteCategory.congr_hom
      ((equivGaloisPoint H G).toPresheafFiber_presheafFiberCompIso_hom_app U T x
        ((discreteToEquivGaloisSheaf H G (ULift.{u} ℤ)).obj M').obj) (eSh.hom.hom.app (op T) φ)
    simp only [ConcreteCategory.comp_apply] at h1 h2
    have hs1 := congrArg (fun u ↦ (equivGaloisPointFiberHom H G (ULift.{u} ℤ) M').hom
      (((equivGaloisPoint H G).presheafFiberCompIso U).hom.app _ u)) h1
    have hs2 := congrArg (equivGaloisPointFiberHom H G (ULift.{u} ℤ) M').hom h2
    exact hs1.trans (hs2.trans
      ((toPresheafFiber_equivGaloisPointFiberHom H G (ULift.{u} ℤ) M' T x
        (eSh.hom.hom.app (op T) φ)).trans
        (toPresheafFiber_equivGaloisPointAbFiberHom H G M T x φ).symm))
  exact
    { hom := equivGaloisPointAbFiberHom H G M
      inv := eComp.inv
      hom_inv_id := by rw [← hHomEq]; exact eComp.hom_inv_id
      inv_hom_id := by rw [← hHomEq]; exact eComp.inv_hom_id }

omit [TopologicalSpace H] [DiscreteTopology H] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
/-- Conservativity of `(equivGaloisPoint H G).sheafFiber` on abelian sheaves
(`\label{thm:sct-sca-abfiber}`). -/
theorem isIso_of_isIso_equivGaloisPoint_ab
    {F₁ F₂ : Sheaf (equivGaloisTopology H G) AddCommGrpCat.{u}} (α : F₁ ⟶ F₂)
    (h : IsIso (((equivGaloisPoint H G).sheafFiber (A := AddCommGrpCat.{u})).map α)) :
    IsIso α := by
  have : (equivGaloisTopology H G).HasSheafCompose (forget AddCommGrpCat.{u}) :=
    hasSheafCompose_of_preservesMulticospan _ _
  have hJ := (isConservativeFamilyOfPoints_equivGaloisPoint H G).jointlyReflectIsomorphisms
    AddCommGrpCat.{u}
  have : ∀ Φ : (ObjectProperty.singleton (equivGaloisPoint H G)).FullSubcategory,
      IsIso ((Φ.obj.sheafFiber (A := AddCommGrpCat.{u})).map α) := fun Φ ↦ by
    have hΦ : equivGaloisPoint H G = Φ.obj := (ObjectProperty.singleton_iff _ _).mp Φ.property
    rw [← hΦ]
    exact h
  exact hJ.isIso α

/-- Functor `AddCommGrpCat.{u} ⥤ Sheaf (equivGaloisTopology H G) AddCommGrpCat.{u}` taking `A` to
the sheaf of `SmoothCoind H G A` (`\label{def:sct-sca-adj}`). -/
@[expose] def smoothCoindAbSheafFunctor :
    AddCommGrpCat.{u} ⥤ Sheaf (equivGaloisTopology H G) AddCommGrpCat.{u} where
  obj A := (discreteToEquivGaloisAbSheaf H G).obj (smoothCoindAbRep H G A)
  map {A B} f := (discreteToEquivGaloisAbSheaf H G).map
    (@Representation.IntertwiningMap.mk ℤ (H × G) (SmoothCoind H G A) (SmoothCoind H G B)
      _ _ _ _ (AddCommGroup.toIntModule _) (AddCommGroup.toIntModule _) _ _
      (AddMonoidHom.toIntLinearMap
        { toFun := fun φ ↦ ⟨⟨fun g ↦ ⟨fun h ↦ f.hom (φ.eval g h)⟩,
            (continuous_of_discreteTopology (f := fun α : DiscreteFun H A ↦
              (⟨fun h ↦ f.hom (α.toFun h)⟩ : DiscreteFun H B))).comp
              φ.toContinuousMap.continuous⟩⟩
          map_zero' := SmoothCoind.ext_eval fun _ _ ↦ map_zero f.hom
          map_add' := fun _ _ ↦ SmoothCoind.ext_eval fun _ _ ↦ map_add f.hom _ _ })
      (fun _ ↦ LinearMap.ext fun _ ↦ SmoothCoind.ext_eval fun _ _ ↦ rfl))
  map_id _ := Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦
    AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦
      Subtype.ext (funext fun _ ↦ SmoothCoind.ext_eval fun _ _ ↦ rfl))))
  map_comp _ _ := Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦
    AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦
      Subtype.ext (funext fun _ ↦ SmoothCoind.ext_eval fun _ _ ↦ rfl))))

private def adjSmoothCoindToFun (F : Sheaf (equivGaloisTopology H G) AddCommGrpCat.{u})
    (A : AddCommGrpCat.{u})
    (β : ((equivGaloisPoint H G).sheafFiber (A := AddCommGrpCat.{u})).obj F ⟶ A) :
    F ⟶ (smoothCoindAbSheafFunctor H G).obj A :=
  ⟨{ app := fun T ↦ AddCommGrpCat.ofHom
      { toFun := fun s ↦
          ⟨fun t ↦ ⟨⟨fun g' ↦ ⟨fun h' ↦
              β ((equivGaloisPoint H G).toPresheafFiber T.unop
                ((h'⁻¹, g' • t) : (equivGaloisPoint H G).fiber.obj T.unop) F.obj s)⟩,
            by
              obtain ⟨W, hW⟩ := Action.exists_openSubgroup_of_isContinuous_of_finite
                (J := PUnit.{1}) (fun _ ↦ T.unop.toAction.obj) (fun _ ↦ T.unop.toAction.property)
              rw [continuous_iff_continuousAt]
              intro g₀
              have hV : IsOpen {g' : G | g₀⁻¹ * g' ∈ W.toSubgroup} :=
                (continuous_const.mul continuous_id).isOpen_preimage _ W.isOpen
              have hg₀ : g₀ ∈ {g' : G | g₀⁻¹ * g' ∈ W.toSubgroup} := by
                change g₀⁻¹ * g₀ ∈ W.toSubgroup
                rw [inv_mul_cancel]; exact W.toSubgroup.one_mem
              have hnhd := congrFun (nhds_discrete (DiscreteFun H A))
                ⟨fun h' ↦ β ((equivGaloisPoint H G).toPresheafFiber T.unop
                  ((h'⁻¹, g₀ • t) : (equivGaloisPoint H G).fiber.obj T.unop) F.obj s)⟩
              rw [ContinuousAt, hnhd, Filter.tendsto_pure]
              refine Filter.mem_of_superset (hV.mem_nhds hg₀) fun g' hg' ↦
                DiscreteFun.ext (funext fun h' ↦ ?_)
              have hfix : (g₀⁻¹ * g') • t = t :=
                ConcreteCategory.congr_hom (congrArg End.asHom (hW PUnit.unit _ hg')) t
              have hact : g' • t = g₀ • t := by
                calc g' • t = (g₀ * (g₀⁻¹ * g')) • t := by rw [mul_inv_cancel_left]
                  _ = g₀ • ((g₀⁻¹ * g') • t) := mul_smul _ _ _
                  _ = g₀ • t := by rw [hfix]
              dsimp only []
              rw [hact]⟩⟩,
          fun g t ↦ SmoothCoind.ext_eval fun g' h' ↦ by
            change β ((equivGaloisPoint H G).toPresheafFiber T.unop
                ((h'⁻¹, g' • (g • t)) : (equivGaloisPoint H G).fiber.obj T.unop) F.obj s) =
              β ((equivGaloisPoint H G).toPresheafFiber T.unop
                (((h' * 1)⁻¹, (g' * g) • t) : (equivGaloisPoint H G).fiber.obj T.unop) F.obj s)
            rw [mul_one, mul_smul]⟩
        map_zero' := Subtype.ext (funext fun _ ↦ SmoothCoind.ext_eval fun _ _ ↦
          (congrArg β.hom (map_zero _)).trans (map_zero β.hom))
        map_add' := fun s₁ s₂ ↦ Subtype.ext (funext fun _ ↦ SmoothCoind.ext_eval fun _ _ ↦
          (congrArg β.hom (map_add _ s₁ s₂)).trans (map_add β.hom _ _)) }
     naturality := fun {T₂ T₁} f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦
      Subtype.ext (funext fun t ↦ SmoothCoind.ext_eval fun g' h' ↦ by
        let pt : (equivGaloisPoint H G).fiber.obj T₁.unop := (h'⁻¹, g' • t)
        have hw := ConcreteCategory.congr_hom
          ((equivGaloisPoint H G).toPresheafFiber_w f.unop pt F.obj) s
        simp only [ConcreteCategory.comp_apply] at hw
        have hmap : (equivGaloisPoint H G).fiber.map f.unop pt =
            ((h' * f.unop.groupElem⁻¹)⁻¹, g' • f.unop.hom.hom.hom t) := by
          refine Prod.ext ?_ ?_
          · change f.unop.groupElem * h'⁻¹ = (h' * f.unop.groupElem⁻¹)⁻¹
            rw [mul_inv_rev, inv_inv]
          · have hc := ConcreteCategory.congr_hom (f.unop.hom.hom.comm g') t
            simp only [ConcreteCategory.comp_apply] at hc
            exact hc
        rw [hmap] at hw
        change β ((equivGaloisPoint H G).toPresheafFiber T₁.unop pt F.obj (F.obj.map f s)) =
          β ((equivGaloisPoint H G).toPresheafFiber T₂.unop
            (((h' * f.unop.groupElem⁻¹)⁻¹, (g' * 1) • f.unop.hom.hom.hom t) :
              (equivGaloisPoint H G).fiber.obj T₂.unop) F.obj s)
        rw [mul_one]; exact congrArg β hw)) }⟩

/-- **Abelian Fiber–SmoothCoind Adjunction**: `(equivGaloisPoint H G).sheafFiber ⊣
smoothCoindAbSheafFunctor H G` (`\label{thm:sct-sca-adj}`). -/
def equivGaloisPointFiberAdjSmoothCoind :
    (equivGaloisPoint H G).sheafFiber (A := AddCommGrpCat.{u}) ⊣
      smoothCoindAbSheafFunctor H G :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F A ↦
        { toFun := adjSmoothCoindToFun H G F A
          invFun := fun α ↦
            ((equivGaloisPoint H G).sheafFiber (A := AddCommGrpCat.{u})).map α ≫
              equivGaloisPointAbFiberHom H G (smoothCoindAbRep H G A) ≫
              AddCommGrpCat.ofHom smoothCoindEvalOne
          left_inv := fun β ↦ (equivGaloisPoint H G).presheafFiber_hom_ext fun T x ↦
            AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ by
              have hnat := ConcreteCategory.congr_hom
                ((equivGaloisPoint H G).toPresheafFiber_naturality
                  (adjSmoothCoindToFun H G F A β).hom T x) s
              simp only [ConcreteCategory.comp_apply] at hnat
              have h1 := congrArg (fun u ↦ smoothCoindEvalOne
                (equivGaloisPointAbFiberHom H G (smoothCoindAbRep H G A) u)) hnat
              have h2 := congrArg smoothCoindEvalOne
                (toPresheafFiber_equivGaloisPointAbFiberHom H G (smoothCoindAbRep H G A) T x
                  ((adjSmoothCoindToFun H G F A β).hom.app (op T) s))
              refine h1.trans (h2.trans ?_)
              change β ((equivGaloisPoint H G).toPresheafFiber T
                ((((1 * x.1⁻¹)⁻¹), (1 * (1 : G)) • x.2) : (equivGaloisPoint H G).fiber.obj T)
                F.obj s) = _
              rw [one_mul, inv_inv, mul_one, one_smul]; rfl)
          right_inv := fun α ↦ Sheaf.hom_ext (NatTrans.ext (funext fun T ↦
            AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦
              Subtype.ext (funext fun t ↦ SmoothCoind.ext_eval fun g' h' ↦ by
                let pt : (equivGaloisPoint H G).fiber.obj T.unop := (h'⁻¹, g' • t)
                have hnat := ConcreteCategory.congr_hom
                  ((equivGaloisPoint H G).toPresheafFiber_naturality α.hom T.unop pt) s
                simp only [ConcreteCategory.comp_apply] at hnat
                have h1 := congrArg (fun u ↦ smoothCoindEvalOne
                  (equivGaloisPointAbFiberHom H G (smoothCoindAbRep H G A) u)) hnat
                have h2 := congrArg smoothCoindEvalOne
                  (toPresheafFiber_equivGaloisPointAbFiberHom H G (smoothCoindAbRep H G A) T.unop
                    pt (α.hom.app T s))
                refine h1.trans (h2.trans ?_)
                have hG := (α.hom.app T s).2 g' t
                change ((((h'⁻¹)⁻¹, (1 : G)) • (α.hom.app T s).1 (g' • t))).eval 1 1 = _
                rw [inv_inv, hG, ← mul_smul]
                change ((α.hom.app T s).1 t).eval (1 * (1 * g')) (1 * (h' * 1)) = _
                rw [one_mul, one_mul, mul_one, one_mul])))) }
      homEquiv_naturality_left_symm := fun {X' X Y} f g ↦
        let ψ := equivGaloisPointAbFiberHom H G (smoothCoindAbRep H G Y) ≫
          AddCommGrpCat.ofHom smoothCoindEvalOne
        (congrArg (fun u ↦ u ≫ ψ)
          (((equivGaloisPoint H G).sheafFiber (A := AddCommGrpCat.{u})).map_comp f g)).trans
          (Category.assoc _ _ ψ)
      homEquiv_naturality_right := fun _ _ ↦
        Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦
          AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦
            Subtype.ext (funext fun _ ↦ SmoothCoind.ext_eval fun _ _ ↦ rfl)))) }

/-- For every injective abelian group `E`,
`discreteToEquivGaloisAbSheaf H G (smoothCoindAbRep H G E)` is an **injective sheaf** in
`Sheaf (equivGaloisTopology H G) AddCommGrpCat.{u}` (`\label{thm:sct-sca-inj}`). -/
instance injective_smoothCoindAbSheaf (E : AddCommGrpCat.{u}) [Injective E] :
    Injective ((discreteToEquivGaloisAbSheaf H G).obj (smoothCoindAbRep H G E)) :=
  Injective.injective_of_adjoint (equivGaloisPointFiberAdjSmoothCoind H G) E

/-- Image short complex of a `DiscreteShortExact (H × G) A B C` under
`discreteToEquivGaloisAbSheaf H G` (`\label{def:sct-sca-exact}`). -/
@[expose] def discreteShortExactToAbSheafShortComplex {A B C : Type u}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (H × G) A] [ContinuousSMul (H × G) A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction (H × G) B] [ContinuousSMul (H × G) B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction (H × G) C] [ContinuousSMul (H × G) C]
    (S : DiscreteShortExact (H × G) A B C) :
    ShortComplex (Sheaf (equivGaloisTopology H G) AddCommGrpCat.{u}) :=
  let fRep : mkDiscreteAbRep H G A ⟶ mkDiscreteAbRep H G B :=
    @Representation.IntertwiningMap.mk ℤ (H × G) A B _ _ _ _
      (AddCommGroup.toIntModule A) (AddCommGroup.toIntModule B) _ _
      S.incl.toIntLinearMap fun p ↦ LinearMap.ext fun a ↦ S.incl_equivariant p a
  let gRep : mkDiscreteAbRep H G B ⟶ mkDiscreteAbRep H G C :=
    @Representation.IntertwiningMap.mk ℤ (H × G) B C _ _ _ _
      (AddCommGroup.toIntModule B) (AddCommGroup.toIntModule C) _ _
      S.proj.toIntLinearMap fun p ↦ LinearMap.ext fun b ↦ S.proj_equivariant p b
  ShortComplex.mk
    ((discreteToEquivGaloisAbSheaf H G).map fRep)
    ((discreteToEquivGaloisAbSheaf H G).map gRep)
    (Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦
      AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦
        Subtype.ext (funext fun t ↦ by
          change S.proj (S.incl (s.1 t)) = 0
          exact (S.exact _).mpr ⟨s.1 t, rfl⟩)))))

omit [DiscreteTopology H] in
/-- `discreteToEquivGaloisAbSheaf H G` preserves short exact sequences of discrete `(H × G)`-modules
(`\label{thm:sct-sca-exact}`). -/
theorem shortExact_discreteToEquivGaloisAbSheaf {A B C : Type u}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (H × G) A] [ContinuousSMul (H × G) A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction (H × G) B] [ContinuousSMul (H × G) B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction (H × G) C] [ContinuousSMul (H × G) C]
    (S : DiscreteShortExact (H × G) A B C) :
    (discreteShortExactToAbSheafShortComplex H G S).ShortExact := by
  let Φ := equivGaloisPoint H G
  let SC := discreteShortExactToAbSheafShortComplex H G S
  let SC_ab : ShortComplex AddCommGrpCat.{u} :=
    ShortComplex.mk (AddCommGrpCat.ofHom S.incl) (AddCommGrpCat.ofHom S.proj)
      (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a ↦ (S.exact _).mpr ⟨a, rfl⟩))
  have hSC_ab : SC_ab.ShortExact :=
    ShortComplex.ShortExact.mk'
      ((ShortComplex.ab_exact_iff_function_exact SC_ab).mpr S.exact)
      ((AddCommGrpCat.mono_iff_injective _).mpr S.incl_injective)
      ((AddCommGrpCat.epi_iff_surjective _).mpr S.proj_surjective)
  let e : SC.map (Φ.sheafFiber (A := AddCommGrpCat.{u})) ≅ SC_ab :=
    ShortComplex.isoMk
      (equivGaloisPointAbFiberIso H G (mkDiscreteAbRep H G A))
      (equivGaloisPointAbFiberIso H G (mkDiscreteAbRep H G B))
      (equivGaloisPointAbFiberIso H G (mkDiscreteAbRep H G C))
      (Φ.presheafFiber_hom_ext fun T x ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ ↦ by
        have hnat := ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality SC.f.hom T x) φ
        simp only [ConcreteCategory.comp_apply] at hnat
        have h1 := congrArg S.incl
          (toPresheafFiber_equivGaloisPointAbFiberHom H G (mkDiscreteAbRep H G A) T x φ)
        have h2 := congrArg (equivGaloisPointAbFiberHom H G (mkDiscreteAbRep H G B)) hnat
        have h3 := toPresheafFiber_equivGaloisPointAbFiberHom H G (mkDiscreteAbRep H G B) T x
          (SC.f.hom.app (op T) φ)
        exact h1.trans ((S.incl_equivariant (x.1⁻¹, (1 : G)) (φ.1 x.2)).trans (h2.trans h3).symm)))
      (Φ.presheafFiber_hom_ext fun T x ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ ↦ by
        have hnat := ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality SC.g.hom T x) φ
        simp only [ConcreteCategory.comp_apply] at hnat
        have h1 := congrArg S.proj
          (toPresheafFiber_equivGaloisPointAbFiberHom H G (mkDiscreteAbRep H G B) T x φ)
        have h2 := congrArg (equivGaloisPointAbFiberHom H G (mkDiscreteAbRep H G C)) hnat
        have h3 := toPresheafFiber_equivGaloisPointAbFiberHom H G (mkDiscreteAbRep H G C) T x
          (SC.g.hom.app (op T) φ)
        exact h1.trans ((S.proj_equivariant (x.1⁻¹, (1 : G)) (φ.1 x.2)).trans (h2.trans h3).symm)))
  have hMapSE : (SC.map (Φ.sheafFiber (A := AddCommGrpCat.{u}))).ShortExact :=
    ShortComplex.shortExact_of_iso e.symm hSC_ab
  have hRefl : (Φ.sheafFiber (A := AddCommGrpCat.{u})).ReflectsIsomorphisms :=
    ⟨fun f hf ↦ isIso_of_isIso_equivGaloisPoint_ab H G f hf⟩
  have hMono : Mono SC.f :=
    Functor.mono_of_mono_map (Φ.sheafFiber (A := AddCommGrpCat.{u}))
      (show Mono ((Φ.sheafFiber (A := AddCommGrpCat.{u})).map SC.f) from hMapSE.mono_f)
  have hEpi : Epi SC.g :=
    Functor.epi_of_epi_map (Φ.sheafFiber (A := AddCommGrpCat.{u}))
      (show Epi ((Φ.sheafFiber (A := AddCommGrpCat.{u})).map SC.g) from hMapSE.epi_g)
  have hEx : SC.Exact := by
    rw [ShortComplex.exact_iff_isZero_homology]
    have hMapZero : IsZero (SC.map (Φ.sheafFiber (A := AddCommGrpCat.{u}))).homology :=
      (ShortComplex.exact_iff_isZero_homology _).mp hMapSE.exact
    have hFibZero : IsZero ((Φ.sheafFiber (A := AddCommGrpCat.{u})).obj SC.homology) :=
      hMapZero.of_iso (SC.mapHomologyIso (Φ.sheafFiber (A := AddCommGrpCat.{u}))).symm
    have hIso0 : IsIso (0 : SC.homology ⟶
        (0 : Sheaf (equivGaloisTopology H G) AddCommGrpCat.{u})) := by
      apply isIso_of_isIso_equivGaloisPoint_ab H G
      rw [Functor.map_zero]
      have h0 : IsZero ((Φ.sheafFiber (A := AddCommGrpCat.{u})).obj
          (0 : Sheaf (equivGaloisTopology H G) AddCommGrpCat.{u})) :=
        Functor.map_isZero _ (Limits.isZero_zero _)
      have heq : (0 : (Φ.sheafFiber (A := AddCommGrpCat.{u})).obj SC.homology ⟶ _) =
          (hFibZero.iso h0).hom := hFibZero.eq_of_src _ _
      rw [heq]
      exact (hFibZero.iso h0).isIso_hom
    exact (Limits.isZero_zero _).of_iso (asIso (0 : SC.homology ⟶ 0))
  exact ShortComplex.ShortExact.mk' hEx hMono hEpi

end AbelianFiberAndInjectivity

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.SmoothCoindAcyclic
